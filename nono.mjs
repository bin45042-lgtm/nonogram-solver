// Nonogram -> CNF, solved by the CDCL solver; root line solving supplies forced cells and phase hints.
import { Sat } from './sat.mjs';
import { Solver, U, F, E } from './solver.mjs';

export function encode(pz, grid) {
  const { W, H, rows, cols } = pz;
  let nv = W * H;
  const clauses = [];
  const pos = (v) => 2 * v, neg = (v) => 2 * v + 1;
  const line = (cells, clue) => {
    const L = cells.length, k = clue.length;
    if (k === 0) { for (const c of cells) clauses.push([neg(c)]); return; }
    const es = new Array(k), ls = new Array(k);
    let p = 0;
    for (let j = 0; j < k; j++) { es[j] = p; p += clue[j] + 1; }
    p = L;
    for (let j = k - 1; j >= 0; j--) { p -= clue[j]; ls[j] = p; p -= 1; }
    const S = [];
    for (let j = 0; j < k; j++) {
      const m = new Map();
      for (let q = es[j]; q <= ls[j]; q++) {
        // prune starts contradicting known cells
        let ok = true;
        for (let x = q; x < q + clue[j]; x++) if (grid[cells[x]] === E) { ok = false; break; }
        if (ok && q - 1 >= 0 && grid[cells[q - 1]] === F) ok = false;
        if (ok && q + clue[j] < L && grid[cells[q + clue[j]]] === F) ok = false;
        if (ok) m.set(q, nv++);
      }
      S.push(m);
      const vs = [...m.values()];
      clauses.push(vs.map(pos));
      // at most one: sequential (ladder) when long, pairwise when short
      if (vs.length <= 6) {
        for (let a = 0; a < vs.length; a++) for (let b = a + 1; b < vs.length; b++) clauses.push([neg(vs[a]), neg(vs[b])]);
      } else {
        // r_i: some of vs[0..i] true
        let prev = -1;
        for (let i = 0; i < vs.length; i++) {
          const r = nv++;
          clauses.push([neg(vs[i]), pos(r)]);
          if (prev >= 0) { clauses.push([neg(prev), pos(r)]); clauses.push([neg(prev), neg(vs[i])]); }
          prev = r;
        }
      }
    }
    for (let j = 0; j < k - 1; j++) {
      for (const [q, v] of S[j]) {
        const nxt = [];
        for (const [q2, w] of S[j + 1]) if (q2 >= q + clue[j] + 1) nxt.push(pos(w));
        clauses.push([neg(v), ...nxt]);
      }
      // and reverse: block j+1 at q2 needs block j ending before
      for (const [q2, w] of S[j + 1]) {
        const prv = [];
        for (const [q, v] of S[j]) if (q + clue[j] + 1 <= q2) prv.push(pos(v));
        clauses.push([neg(w), ...prv]);
      }
    }
    const cover = Array.from({ length: L }, () => []);
    for (let j = 0; j < k; j++) {
      for (const [q, v] of S[j]) {
        for (let x = q; x < q + clue[j]; x++) { clauses.push([neg(v), pos(cells[x])]); cover[x].push(pos(v)); }
        if (q - 1 >= 0) clauses.push([neg(v), neg(cells[q - 1])]);
        if (q + clue[j] < L) clauses.push([neg(v), neg(cells[q + clue[j]])]);
      }
    }
    for (let x = 0; x < L; x++) clauses.push([neg(cells[x]), ...cover[x]]);
  };
  for (let y = 0; y < H; y++) line(Array.from({ length: W }, (_, x) => y * W + x), rows[y]);
  for (let x = 0; x < W; x++) line(Array.from({ length: H }, (_, y) => y * W + x), cols[x]);
  for (let i = 0; i < W * H; i++) if (grid[i] === F) clauses.push([pos(i)]); else if (grid[i] === E) clauses.push([neg(i)]);
  return { nv, clauses };
}

// Returns grid (Int8Array of F/E) or null. budget in propagations.
export function solveNono(pz, budget, opts = {}) {
  const N = pz.W * pz.H;
  const ls = new Solver(pz);
  const grid = new Int8Array(N);
  if (!ls.propagate(grid, true)) return null;
  let done = true;
  for (let i = 0; i < N; i++) if (grid[i] === U) { done = false; break; }
  if (done) return grid;
  const { nv, clauses } = encode(pz, grid);
  const s = new Sat(nv);
  for (const c of clauses) s.addClause(c);
  if (opts.phase !== false) {
    for (let i = 0; i < N; i++) {
      const a = ls.rowP[i], b = ls.colP[i];
      const q = a * b / (a * b + (1 - a) * (1 - b));
      s.polarity[i] = q > 0.5 ? 1 : -1;
      if (opts.actInit) s.act[i] = opts.actInit * Math.abs(q - 0.5);
    }
  }
  if (opts.cellsOnly) s.decN = N;
  const r = s.solve(budget);
  if (r !== 1) return null;
  const out = new Int8Array(N);
  for (let i = 0; i < N; i++) out[i] = s.val[i] === 1 ? F : E;
  return out;
}

// Resumable job for scheduling across a set.
export class Job {
  constructor(pz, opts = {}) {
    this.pz = pz; const N = pz.W * pz.H; this.N = N;
    const ls = new Solver(pz);
    const grid = opts.grid ? opts.grid.slice() : new Int8Array(N);
    this.result = null; this.dead = false; this.used = 0;
    if (!ls.propagate(grid, true)) { this.dead = true; return; }
    let done = true;
    for (let i = 0; i < N; i++) if (grid[i] === U) { done = false; break; }
    if (done) { this.result = grid; return; }
    const { nv, clauses } = encode(pz, grid);
    const s = new Sat(nv);
    for (const c of clauses) s.addClause(c);
    for (let i = 0; i < N; i++) {
      const a = ls.rowP[i], b = ls.colP[i];
      const q = a * b / (a * b + (1 - a) * (1 - b));
      s.polarity[i] = q > 0.5 ? 1 : -1;
    }
    if (opts.phase) for (let i = 0; i < N; i++) if (grid[i] === U) s.polarity[i] = opts.phase[i] > 0.5 ? 1 : -1;
    if (opts.cellsOnly) s.decN = N;
    this.s = s;
  }
  get finished() { return this.dead || this.result !== null; }
  get work() { return this.s ? this.s.props : 0; }
  // run until the solver's cumulative propagation count reaches `upTo`
  run(upTo) {
    if (this.finished) return;
    const r = this.s.solve(upTo);
    this.used = this.s.props;
    if (r === 0) { this.dead = true; this.s = null; return; }
    if (r === 1) {
      const out = new Int8Array(this.N);
      for (let i = 0; i < this.N; i++) out[i] = this.s.val[i] === 1 ? F : E;
      this.result = out; this.s = null;
    }
  }
}
