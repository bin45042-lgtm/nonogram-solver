// Nonogram solver for make.fun nonogram-solver-01: root line solving (exact DP), belief-propagation decimation,
// a CDCL SAT finish from its partial grids, then a full SAT search, all budgeted by work counts, never the clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { readPuzzle, F } from './solver.mjs';
import { Job } from './nono.mjs';
import { bpSolve } from './bp.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 8e6; // total propagation budget for stage 3 (puzzles stages 1 and 2 left open)
const BP_WORK = 30000; // line DPs per puzzle for belief-propagation decimation

const ids = readdirSync(I).sort();
const write = (id, pz, g) => {
  const lines = [];
  for (let y = 0; y < pz.H; y++) {
    let r = '';
    for (let x = 0; x < pz.W; x++) r += g && g[y * pz.W + x] === F ? '#' : '.';
    lines.push(r);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
};
const puzzles = ids.map((id) => readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')));
// Write a valid placeholder for every instance first, so nothing is ever unanswered.
ids.forEach((id, k) => write(id, puzzles[k], null));

// Stage 1, belief-propagation decimation: it finishes most big random puzzles in a few seconds.
// Stage 2, where it stalls: the SAT search finishes from BP's partial grids, latest first, backing off
// exponentially to earlier (less committed) snapshots when a partial grid proves unsatisfiable.
const open = new Set(ids.map((_, k) => k));
for (const k of [...open]) {
  const pz = puzzles[k];
  let g = null;
  const snapsOut = [];
  try { g = bpSolve(pz, BP_WORK, { snapsOut, attempts: 3 }); } catch { g = null; }
  for (let back = 0, s = snapsOut.length - 1; !g && s >= 0; back = back * 2 + 2, s = snapsOut.length - 1 - back) {
    try {
      const openCells = snapsOut[s].reduce((c, v) => c + (v === 0), 0);
      const job = new Job(pz, { grid: snapsOut[s] });
      if (!job.dead) job.run(2e5 + 300 * openCells);
      g = job.result;
    } catch { g = null; }
  }
  if (g) { write(ids[k], pz, g); open.delete(k); }
}

// Stage 3, the full SAT search for what is still open, smallest first. Each puzzle gets a share of what is left
// of the budget, weighted toward the mid-size tier; one solver is alive at a time to stay well inside 512 MB.
const order = [...open].sort((a, b) => puzzles[a].W * puzzles[a].H - puzzles[b].W * puzzles[b].H || a - b);
const weight = (pz) => (pz.W * pz.H <= 1200 ? 0.25 : pz.W * pz.H <= 2600 ? 2 : 1);
let left = TOTAL;
for (let n = 0; n < order.length; n++) {
  const k = order[n];
  let wsum = 0;
  for (let m = n; m < order.length; m++) wsum += weight(puzzles[order[m]]);
  const share = Math.max(1e6, Math.floor((left * weight(puzzles[k])) / wsum));
  let job = null;
  let used = share;
  try {
    job = new Job(puzzles[k]);
    job.run(share);
    used = job.used;
  } catch (e) {
    job = null; // keep the placeholder answer
  }
  left = Math.max(0, left - Math.min(used, share));
  if (job && job.result) write(ids[k], puzzles[k], job.result);
  job = null;
}
