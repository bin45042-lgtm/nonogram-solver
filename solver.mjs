// Nonogram solver core: exact line DP with arrangement counts, propagation, probability-guided DFS.
// Grid cells: 0 unknown, 1 filled, 2 empty.
export const U = 0, F = 1, E = 2;

export function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) };
}

// Scratch buffers sized for the max line length.
const MAXL = 128, MAXK = 70;
const eB = new Int32Array(MAXL + 2), fB = new Int32Array(MAXL + 2);
const fw = new Float64Array((MAXK + 1) * (MAXL + 2));
const bw = new Float64Array((MAXK + 1) * (MAXL + 3));
const diffD = new Float64Array(MAXL + 2);
const diffI = new Int32Array(MAXL + 2);

// Solve one line. line: Int8Array view values; clue: array. Writes forced values into out (U if free) and
// fill probability into prob. Returns false on contradiction.
export function solveLine(line, L, clue, out, prob) {
  const k = clue.length;
  eB[0] = 0; fB[0] = 0;
  for (let i = 0; i < L; i++) {
    eB[i + 1] = eB[i] + (line[i] === E ? 1 : 0);
    fB[i + 1] = fB[i] + (line[i] === F ? 1 : 0);
  }
  const W1 = L + 1;
  for (let i = 0; i <= L; i++) fw[i] = fB[i] === 0 ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1, pb = (j - 1) * W1;
    fw[base] = 0;
    for (let i = 1; i <= L; i++) {
      let v = line[i - 1] !== F ? fw[base + i - 1] : 0;
      const s = i - len;
      if (s >= 0 && eB[i] - eB[s] === 0) {
        if (j === 1) v += fw[s];
        else if (s >= 1 && line[s - 1] !== F) v += fw[pb + s - 1];
      }
      fw[base + i] = v;
    }
  }
  const total = fw[k * W1 + L];
  if (!(total > 0)) return false;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bw[k * W2 + i] = fB[L] - fB[i] === 0 ? 1 : 0;
  bw[k * W2 + L + 1] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2, nb = (j + 1) * W2;
    bw[base + L] = 0; bw[base + L + 1] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== F ? bw[base + i + 1] : 0;
      const e = i + len;
      if (e <= L && eB[e] - eB[i] === 0) {
        if (j === k - 1) v += bw[k * W2 + e];
        else if (e < L && line[e] !== F) v += bw[nb + e + 1];
      }
      bw[base + i] = v;
    }
  }
  for (let i = 0; i <= L; i++) { diffD[i] = 0; diffI[i] = 0; }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      const e = s + len;
      if (eB[e] - eB[s] !== 0) continue;
      let left;
      if (j === 0) left = fw[s];
      else left = s >= 1 && line[s - 1] !== F ? fw[j * W1 + s - 1] : 0;
      if (left === 0) continue;
      let right;
      if (j === k - 1) right = bw[k * W2 + e];
      else right = e < L && line[e] !== F ? bw[(j + 1) * W2 + e + 1] : 0;
      if (right === 0) continue;
      const w = left * right;
      diffD[s] += w; diffD[e] -= w;
      diffI[s]++; diffI[e]--;
    }
  }
  // canEmpty: exists j with fw[j][c] and bw[j][c+1] (cell c empty between block j-1 and j)
  let runD = 0, runI = 0;
  for (let c = 0; c < L; c++) {
    runD += diffD[c]; runI += diffI[c];
    let canF = runI > 0;
    let canE = false;
    if (line[c] !== F) {
      for (let j = 0; j <= k; j++) {
        if (fw[j * W1 + c] > 0 && bw[j * W2 + c + 1] > 0) { canE = true; break; }
      }
    }
    if (!canF && !canE) return false;
    if (canF && canE) {
      out[c] = U;
      let p = runD / total;
      if (p < 1e-9) p = 1e-9; else if (p > 1 - 1e-9) p = 1 - 1e-9;
      prob[c] = p;
    } else {
      out[c] = canF ? F : E;
      prob[c] = canF ? 1 : 0;
    }
  }
  return true;
}

export class Solver {
  constructor(pz) {
    this.pz = pz;
    const { W, H } = pz;
    this.W = W; this.H = H; this.N = W * H;
    this.rowBuf = new Int8Array(W); this.rowOut = new Int8Array(W);
    this.colBuf = new Int8Array(H); this.colOut = new Int8Array(H);
    this.rowP = new Float64Array(W * H); // prob by row lines, indexed cell
    this.colP = new Float64Array(W * H);
    this.tmpP = new Float64Array(Math.max(W, H));
    this.rowDirty = new Uint8Array(H); this.colDirty = new Uint8Array(W);
    this.work = 0;
  }
  // propagate on grid in place; returns 0 contradiction, 1 ok (stuck or solved)
  propagate(g, allDirty) {
    const { W, H, pz } = this;
    const rd = this.rowDirty, cd = this.colDirty;
    if (allDirty) { rd.fill(1); cd.fill(1); }
    const rb = this.rowBuf, ro = this.rowOut, cb = this.colBuf, co = this.colOut, tp = this.tmpP;
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rd[y]) continue;
        rd[y] = 0;
        const o = y * W;
        for (let x = 0; x < W; x++) rb[x] = g[o + x];
        this.work++;
        if (!solveLine(rb, W, pz.rows[y], ro, tp)) return 0;
        for (let x = 0; x < W; x++) {
          this.rowP[o + x] = tp[x];
          if (rb[x] === U && ro[x] !== U) { g[o + x] = ro[x]; cd[x] = 1; more = true; }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!cd[x]) continue;
        cd[x] = 0;
        for (let y = 0; y < H; y++) cb[y] = g[y * W + x];
        this.work++;
        if (!solveLine(cb, H, pz.cols[x], co, tp)) return 0;
        for (let y = 0; y < H; y++) {
          this.colP[y * W + x] = tp[y];
          if (cb[y] === U && co[y] !== U) { g[y * W + x] = co[y]; rd[y] = 1; more = true; }
        }
      }
    }
    return 1;
  }
  // set one cell and propagate
  assign(g, cell, v) {
    g[cell] = v;
    this.rowDirty.fill(0); this.colDirty.fill(0);
    this.rowDirty[(cell / this.W) | 0] = 1; this.colDirty[cell % this.W] = 1;
    return this.propagate(g, false);
  }
}
