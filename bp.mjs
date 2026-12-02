// Belief-propagation decimation for big random nonograms.
// Rows and columns exchange soft fill probabilities: each line runs a weighted DP over its clue's
// automaton (cell priors from the crossing lines) and sends back the extrinsic marginal. Then the
// cells the two directions agree on most are fixed in a batch and exact line solving propagates.
// On a contradiction the run restarts from the root with a smaller batch. Deterministic: work is
// counted in line DPs, never the clock.
import { Solver, U, F, E } from './solver.mjs';

const MAXS = 260, MAXL = 130;
const pat = new Uint8Array(MAXS), loop = new Uint8Array(MAXS);
const al = new Float64Array(MAXL * MAXS), be = new Float64Array(MAXL * MAXS);

/**
 * Weighted line DP. prior[c]: P(filled) for each cell (0 or 1 for known cells). Writes the posterior
 * P(filled) into post. Returns false when no arrangement has weight.
 */
function lineMarginals(L, clue, prior, post) {
  // automaton: gap*, then per block: c filled states, gap+ (last: gap*)
  let S = 0;
  pat[S] = 0; loop[S] = 1; S++;
  for (let j = 0; j < clue.length; j++) {
    for (let t = 0; t < clue[j]; t++) { pat[S] = 1; loop[S] = 0; S++; }
    pat[S] = 0; loop[S] = 1; S++;
  }
  const k = clue.length;
  // forward
  for (let s = 0; s < S; s++) al[s] = 0;
  const e0 = (s) => (pat[s] ? prior[0] : 1 - prior[0]);
  al[0] = e0(0);
  if (k > 0) al[1] = e0(1);
  let z = 0;
  for (let s = 0; s < S; s++) z += al[s];
  if (!(z > 0)) return false;
  for (let s = 0; s < S; s++) al[s] /= z;
  for (let i = 1; i < L; i++) {
    const o = i * S, p = (i - 1) * S, pr = prior[i];
    z = 0;
    for (let s = 0; s < S; s++) {
      let v = loop[s] ? al[p + s] : 0;
      if (s > 0) {
        // s-1 -> s is allowed unless s-1 is a gap+ that has not yet... gaps always may advance
        v += al[p + s - 1];
      }
      // a block's first filled state may also be entered straight from the gap before it (covered by s-1)
      v *= pat[s] ? pr : 1 - pr;
      al[o + s] = v;
      z += v;
    }
    if (!(z > 0)) return false;
    for (let s = 0; s < S; s++) al[o + s] /= z;
  }
  // backward
  const last = (L - 1) * S;
  for (let s = 0; s < S; s++) be[last + s] = 0;
  be[last + S - 1] = 1;
  if (k > 0) be[last + S - 2] = 1;
  for (let i = L - 2; i >= 0; i--) {
    const o = i * S, n = (i + 1) * S, pr = prior[i + 1];
    z = 0;
    for (let s = 0; s < S; s++) {
      let v = loop[s] ? be[n + s] * (pat[s] ? pr : 1 - pr) : 0;
      if (s + 1 < S) v += be[n + s + 1] * (pat[s + 1] ? pr : 1 - pr);
      be[o + s] = v;
      z += v;
    }
    if (!(z > 0)) return false;
    for (let s = 0; s < S; s++) be[o + s] /= z;
  }
  for (let i = 0; i < L; i++) {
    const o = i * S;
    let f = 0, t = 0;
    for (let s = 0; s < S; s++) {
      const w = al[o + s] * be[o + s];
      t += w;
      if (pat[s]) f += w;
    }
    if (!(t > 0)) return false;
    post[i] = f / t;
  }
  return true;
}

const clamp = (p) => (p < 1e-6 ? 1e-6 : p > 1 - 1e-6 ? 1 - 1e-6 : p);
const extrinsic = (m, p) => clamp((m * (1 - p)) / (m * (1 - p) + (1 - m) * p));

/**
 * Tries to solve pz within `budget` line DPs; returns a grid of F/E or null. opt: frac0, sweeps, damp,
 * attempts, shrink tune the decimation; snapsOut collects the first attempt's grid after each batch;
 * beliefOut receives the root beliefs.
 */
export function bpSolve(pz, budget, opt = {}) {
  const { frac0 = 0.04, sweeps = 6, damp = 0.5, attempts = 6, shrink = 2 } = opt;
  const { W, H } = pz;
  const N = W * H;
  const ls = new Solver(pz);
  const root = new Int8Array(N);
  if (!ls.propagate(root, true)) return null;
  const prior = new Float64Array(Math.max(W, H));
  const post = new Float64Array(Math.max(W, H));
  let work = 0;
  for (let attempt = 0, frac = frac0; attempt < attempts && work < budget; attempt++, frac /= shrink) {
    const grid = root.slice();
    const rowM = new Float64Array(N).fill(0.5); // row -> cell messages
    const colM = new Float64Array(N).fill(0.5); // column -> cell messages
    const hard = (i) => (grid[i] === F ? 1 : grid[i] === E ? 0 : -1);
    let failed = false;
    while (!failed && work < budget) {
      // a few BP sweeps
      for (let sweep = 0; sweep < sweeps; sweep++) {
        for (let y = 0; y < H; y++) {
          for (let x = 0; x < W; x++) { const i = y * W + x, h = hard(i); prior[x] = h >= 0 ? h : clamp(colM[i]); }
          work++;
          if (!lineMarginals(W, pz.rows[y], prior, post)) { failed = true; break; }
          for (let x = 0; x < W; x++) { const i = y * W + x; if (hard(i) < 0) rowM[i] = damp * rowM[i] + (1 - damp) * extrinsic(post[x], prior[x]); }
        }
        if (failed) break;
        for (let x = 0; x < W; x++) {
          for (let y = 0; y < H; y++) { const i = y * W + x, h = hard(i); prior[y] = h >= 0 ? h : clamp(rowM[i]); }
          work++;
          if (!lineMarginals(H, pz.cols[x], prior, post)) { failed = true; break; }
          for (let y = 0; y < H; y++) { const i = y * W + x; if (hard(i) < 0) colM[i] = damp * colM[i] + (1 - damp) * extrinsic(post[y], prior[y]); }
        }
        if (failed) break;
      }
      if (failed) break;
      // decimate: fix the most certain unknown cells
      const open = [];
      for (let i = 0; i < N; i++) if (grid[i] === U) open.push(i);
      if (open.length === 0) return grid;
      const belief = (i) => { const a = rowM[i], b = colM[i]; return (a * b) / (a * b + (1 - a) * (1 - b)); };
      // the root beliefs (first round of the first attempt) become the SAT search's phase if BP fails
      if (opt.beliefOut && attempt === 0 && !opt.beliefOut.done) {
        for (let i = 0; i < N; i++) opt.beliefOut[i] = grid[i] === U ? belief(i) : grid[i] === F ? 1 : 0;
        opt.beliefOut.done = true;
      }
      open.sort((p, q) => Math.abs(belief(q) - 0.5) - Math.abs(belief(p) - 0.5) || p - q);
      const take = Math.max(1, Math.floor(open.length * frac));
      ls.rowDirty.fill(0); ls.colDirty.fill(0);
      for (let n = 0; n < take; n++) {
        const i = open[n];
        grid[i] = belief(i) > 0.5 ? F : E;
        ls.rowDirty[(i / W) | 0] = 1; ls.colDirty[i % W] = 1;
      }
      const before = ls.work;
      if (!ls.propagate(grid, false)) failed = true;
      if (!failed && opt.snapsOut && attempt === 0) opt.snapsOut.push(grid.slice());
      work += ls.work - before;
    }
  }
  return null;
}
