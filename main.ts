// Nonogram solver for make.fun nonogram-solver-01: root line solving (exact DP), then a CDCL SAT search over a
// block-start encoding, scheduled across the set by propagation counts (never the clock), so runs are deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { readPuzzle, F } from './solver.mjs';
import { Job } from './nono.mjs';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const TOTAL = 6.5e7; // total propagation budget for the hard phase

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

// Smallest first. Each puzzle that line solving leaves open gets a share of what is left of the budget, weighted
// toward the mid-size tier (more likely to fall); one solver is alive at a time to stay well inside 512 MB.
const order = ids.map((_, k) => k).sort((a, b) => puzzles[a].W * puzzles[a].H - puzzles[b].W * puzzles[b].H || a - b);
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
