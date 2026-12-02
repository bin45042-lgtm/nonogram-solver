// Compact CDCL SAT solver (MiniSat style): 2-watched literals with blockers, implicit binary clauses,
// VSIDS with a binary heap, 1-UIP learning with local minimisation, phase saving, Luby restarts and
// LBD-based learnt clause reduction. Deterministic: work is counted in propagations, never the clock.
// Literals: 2*v for v true, 2*v+1 for v false (v 0-based).

export class Sat {
  constructor(nVars) {
    this.n = nVars;
    this.val = new Int8Array(nVars); // 0 undef, 1 true, -1 false
    this.lv = new Int8Array(2 * nVars); // value per literal
    this.level = new Int32Array(nVars);
    this.reason = new Int32Array(nVars).fill(-1); // >=0 cref, <=-2 binary: -2-otherLit, -1 none
    this.trail = new Int32Array(nVars);
    this.tsize = 0;
    this.qhead = 0;
    this.trailLim = [];
    this.polarity = new Int8Array(nVars).fill(-1); // saved phase: 1 true, -1 false
    this.act = new Float64Array(nVars);
    this.varInc = 1;
    this.varDecay = 0.8;
    this.seen = new Uint8Array(nVars);
    this.bin = Array.from({ length: 2 * nVars }, () => []);
    this.watches = Array.from({ length: 2 * nVars }, () => []);
    // clause arena
    this.lits = new Int32Array(1 << 20);
    this.litTop = 0;
    this.cStart = []; this.cSize = []; this.cLearnt = []; this.cLbd = []; this.cAct = []; this.cDel = [];
    this.learnts = [];
    this.claInc = 1;
    this.ok = true;
    this.props = 0;
    this.conflicts = 0;
    // heap
    this.heap = [];
    this.hidx = new Int32Array(nVars).fill(-1);
    this.units = [];
    this.decN = nVars;
    this.bconf0 = 0; this.bconf1 = 0;
    this.lbdStamp = 0; this.lbdMark = new Int32Array(nVars + 2);
    this.restart = -1; this.maxLearnts = 0;
    this.glucose = true;
    this.lbdQ = new Int32Array(50); this.lbdQn = 0; this.lbdQi = 0; this.lbdQsum = 0;
    this.trQ = new Int32Array(5000); this.trQn = 0; this.trQi = 0; this.trQsum = 0;
    this.lbdAll = 0; this.nextReduce = 2000; this.reduceInc = 300;
    this.levelSeen = new Int32Array(1);
  }
  litVal(l) { return this.lv[l]; }

  // ---- heap ----
  hLess(a, b) { return this.act[a] > this.act[b]; }
  hUp(i) {
    const h = this.heap, x = h[i];
    while (i > 0) { const p = (i - 1) >> 1; if (!this.hLess(x, h[p])) break; h[i] = h[p]; this.hidx[h[i]] = i; i = p; }
    h[i] = x; this.hidx[x] = i;
  }
  hDown(i) {
    const h = this.heap, x = h[i], n = h.length;
    for (;;) {
      let c = 2 * i + 1; if (c >= n) break;
      if (c + 1 < n && this.hLess(h[c + 1], h[c])) c++;
      if (!this.hLess(h[c], x)) break;
      h[i] = h[c]; this.hidx[h[i]] = i; i = c;
    }
    h[i] = x; this.hidx[x] = i;
  }
  hInsert(v) { if (this.hidx[v] >= 0) return; this.heap.push(v); this.hidx[v] = this.heap.length - 1; this.hUp(this.heap.length - 1); }
  hPop() {
    const h = this.heap, top = h[0], last = h.pop(); this.hidx[top] = -1;
    if (h.length > 0) { h[0] = last; this.hidx[last] = 0; this.hDown(0); }
    return top;
  }
  bump(v) {
    if ((this.act[v] += this.varInc) > 1e100) {
      for (let i = 0; i < this.n; i++) this.act[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.hidx[v] >= 0) this.hUp(this.hidx[v]);
  }

  // ---- clauses ----
  addClause(cl) {
    if (!this.ok) return;
    // dedupe / tautology / remove false-at-0
    const c = [];
    for (const l of cl) {
      if (c.includes(l)) continue;
      if (c.includes(l ^ 1)) return;
      c.push(l);
    }
    if (c.length === 0) { this.ok = false; return; }
    if (c.length === 1) { this.units.push(c[0]); return; }
    if (c.length === 2) { this.bin[c[0] ^ 1].push(c[1]); this.bin[c[1] ^ 1].push(c[0]); return; }
    this.attach(c, false, 0);
  }
  attach(c, learnt, lbd) {
    const need = this.litTop + c.length;
    if (need > this.lits.length) { let m = this.lits.length; while (m < need) m *= 2; const nl = new Int32Array(m); nl.set(this.lits.subarray(0, this.litTop)); this.lits = nl; }
    const cr = this.cStart.length;
    this.cStart.push(this.litTop); this.cSize.push(c.length); this.cLearnt.push(learnt ? 1 : 0); this.cLbd.push(lbd); this.cAct.push(0); this.cDel.push(0);
    for (let i = 0; i < c.length; i++) this.lits[this.litTop++] = c[i];
    // watch lists indexed by the literal whose falsification triggers: watch c[0], c[1]
    this.watches[c[0]].push(cr, c[1]);
    this.watches[c[1]].push(cr, c[0]);
    if (learnt) this.learnts.push(cr);
    return cr;
  }

  enqueue(l, r) {
    const v = l >> 1;
    this.val[v] = (l & 1) ? -1 : 1;
    this.lv[l] = 1; this.lv[l ^ 1] = -1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = r;
    this.trail[this.tsize++] = l;
  }

  // returns -1 no conflict; otherwise conflict code: cref >= 0, or stores binary conflict in this.bconf and returns -2
  propagate() {
    const lits = this.lits, lv = this.lv, cStart = this.cStart, cSize = this.cSize, cDel = this.cDel, watches = this.watches;
    while (this.qhead < this.tsize) {
      const p = this.trail[this.qhead++];
      const fl = p ^ 1; // literal now false
      this.props++;
      // binary: clauses (fl ∨ q): bin[p] holds q? we stored bin[c0^1].push(c1): when c0 false -> c1. c0 false means (c0^1) true = p.
      const bl = this.bin[p];
      for (let i = 0; i < bl.length; i++) {
        const q = bl[i];
        const vq = lv[q];
        if (vq === 1) continue;
        if (vq === -1) { this.bconf0 = fl; this.bconf1 = q; this.qhead = this.tsize; return -2; }
        this.enqueue(q, -2 - fl);
      }
      const ws = watches[fl];
      let i = 0, j = 0;
      const n = ws.length;
      let confl = -1;
      while (i < n) {
        const cr = ws[i], blocker = ws[i + 1];
        i += 2;
        if (lv[blocker] === 1) { ws[j++] = cr; ws[j++] = blocker; continue; }
        if (cDel[cr]) continue;
        const s = cStart[cr], sz = cSize[cr];
        if (lits[s] === fl) { lits[s] = lits[s + 1]; lits[s + 1] = fl; }
        const first = lits[s];
        if (first !== blocker && lv[first] === 1) { ws[j++] = cr; ws[j++] = first; continue; }
        let found = false;
        for (let k = s + 2; k < s + sz; k++) {
          const lk = lits[k];
          if (lv[lk] !== -1) {
            lits[s + 1] = lk; lits[k] = fl;
            watches[lk].push(cr, first);
            found = true; break;
          }
        }
        if (found) continue;
        ws[j++] = cr; ws[j++] = first;
        if (lv[first] === -1) {
          confl = cr; this.qhead = this.tsize;
          while (i < n) { ws[j++] = ws[i++]; }
          break;
        }
        this.enqueue(first, cr);
      }
      ws.length = j;
      if (confl >= 0) return confl;
    }
    return -1;
  }

  // iterate the literals of a reason/conflict excluding none
  analyze(confl) {
    const learnt = [0];
    let pathC = 0;
    let p = -1;
    let idx = this.tsize - 1;
    const seen = this.seen;
    const dl = this.trailLim.length;
    const toClear = [];
    const visit = (q) => {
      const v = q >> 1;
      if (seen[v] || this.level[v] === 0) return;
      seen[v] = 1; toClear.push(v);
      this.bump(v);
      if (this.level[v] >= dl) pathC++;
      else learnt.push(q);
    };
    let c = confl; // cref, or -2 for bconf, or binary reason code
    let first = true;
    for (;;) {
      if (first && c === -2) { visit(this.bconf0); visit(this.bconf1); }
      else if (c >= 0) {
        if (this.cLearnt[c]) this.claBump(c);
        const s = this.cStart[c], sz = this.cSize[c];
        for (let k = s; k < s + sz; k++) { const q = this.lits[k]; if (q !== p) visit(q); }
      } else { // binary reason: -2-other
        visit(-2 - c);
      }
      first = false;
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx]; idx--;
      const v = p >> 1;
      c = this.reason[v];
      seen[v] = 0;
      pathC--;
      if (pathC <= 0) break;
    }
    learnt[0] = p ^ 1;
    // local minimisation
    const out = [learnt[0]];
    for (let i = 1; i < learnt.length; i++) {
      const v = learnt[i] >> 1;
      const r = this.reason[v];
      if (r === -1) { out.push(learnt[i]); continue; }
      let redundant = true;
      if (r >= 0) {
        const s = this.cStart[r], sz = this.cSize[r];
        for (let k = s; k < s + sz; k++) { const u = this.lits[k] >> 1; if (u !== v && !seen[u] && this.level[u] > 0) { redundant = false; break; } }
      } else {
        const u = (-2 - r) >> 1; if (!seen[u] && this.level[u] > 0) redundant = false;
      }
      if (!redundant) out.push(learnt[i]);
    }
    for (const v of toClear) seen[v] = 0;
    // backtrack level: max level among out[1..]
    let bt = 0, bi = 1;
    for (let i = 1; i < out.length; i++) { const lv = this.level[out[i] >> 1]; if (lv > bt) { bt = lv; bi = i; } }
    if (out.length > 1) { const t = out[1]; out[1] = out[bi]; out[bi] = t; }
    // LBD
    let lbd = 0;
    this.lbdStamp++;
    for (const l of out) { const lv = this.level[l >> 1]; if (this.lbdMark[lv] !== this.lbdStamp) { this.lbdMark[lv] = this.lbdStamp; lbd++; } }
    return { out, bt, lbd };
  }
  claBump(c) {
    if ((this.cAct[c] += this.claInc) > 1e20) { for (const l of this.learnts) this.cAct[l] *= 1e-20; this.claInc *= 1e-20; }
  }

  cancelUntil(lv) {
    if (this.trailLim.length <= lv) return;
    const lim = this.trailLim[lv];
    for (let i = this.tsize - 1; i >= lim; i--) {
      const l = this.trail[i], v = l >> 1;
      this.polarity[v] = (l & 1) ? -1 : 1;
      this.val[v] = 0; this.lv[l] = 0; this.lv[l ^ 1] = 0; this.reason[v] = -1;
      if (v < this.decN) this.hInsert(v);
    }
    this.tsize = lim; this.qhead = lim;
    this.trailLim.length = lv;
  }

  locked(c) {
    const l = this.lits[this.cStart[c]], v = l >> 1;
    return this.val[v] !== 0 && this.reason[v] === c && this.litVal(l) === 1;
  }
  reduceDB() {
    const L = this.learnts.filter((c) => !this.cDel[c]);
    L.sort((a, b) => (this.cLbd[a] - this.cLbd[b]) || (this.cAct[b] - this.cAct[a]) || (a - b));
    const keep = [];
    const half = L.length >> 1;
    for (let i = 0; i < L.length; i++) {
      const c = L[i];
      if (i >= half && this.cLbd[c] > 2 && this.cSize[c] > 2 && !this.locked(c)) this.cDel[c] = 1;
      else keep.push(c);
    }
    this.learnts = keep;
    // purge deleted from watch lists
    for (let l = 0; l < this.watches.length; l++) {
      const ws = this.watches[l]; let j = 0;
      for (let i = 0; i < ws.length; i += 2) if (!this.cDel[ws[i]]) { ws[j++] = ws[i]; ws[j++] = ws[i + 1]; }
      ws.length = j;
    }
  }

  static luby(y, x) {
    let size = 1, seq = 0;
    while (size < x + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 !== x) { size = (size - 1) >> 1; seq--; x = x % size; }
    return Math.pow(y, seq);
  }

  // solve within a propagation budget. returns 1 sat, 0 unsat, -1 unknown
  solve(budget) {
    if (!this.ok) return 0;
    for (const u of this.units) {
      const vv = this.litVal(u);
      if (vv === -1) { this.ok = false; return 0; }
      if (vv === 0) this.enqueue(u, -1);
    }
    if (this.propagate() !== -1) { this.ok = false; return 0; }
    for (let v = 0; v < this.decN; v++) if (this.val[v] === 0) this.hInsert(v);
    if (this.restart < 0) { this.restart = 0; this.maxLearnts = Math.max(2000, (this.cStart.length / 3) | 0); }
    for (;;) {
      const limit = this.glucose ? Infinity : Sat.luby(2, this.restart++) * 100;
      let cc = 0;
      for (;;) {
        const confl = this.propagate();
        if (confl !== -1) {
          this.conflicts++; cc++;
          if (this.trailLim.length === 0) { this.ok = false; return 0; }
          if (this.glucose) {
            // blocking restarts
            const t = this.tsize;
            if (this.trQn === 5000) this.trQsum -= this.trQ[this.trQi]; else this.trQn++;
            this.trQ[this.trQi] = t; this.trQsum += t; this.trQi = (this.trQi + 1) % 5000;
            if (this.conflicts > 10000 && this.lbdQn === 50 && t > 1.4 * (this.trQsum / this.trQn)) { this.lbdQn = 0; this.lbdQi = 0; this.lbdQsum = 0; }
          }
          const { out, bt, lbd } = this.analyze(confl);
          if (this.glucose) {
            if (this.lbdQn === 50) this.lbdQsum -= this.lbdQ[this.lbdQi]; else this.lbdQn++;
            this.lbdQ[this.lbdQi] = lbd; this.lbdQsum += lbd; this.lbdQi = (this.lbdQi + 1) % 50;
            this.lbdAll += lbd;
          }
          this.cancelUntil(bt);
          if (out.length === 1) this.enqueue(out[0], -1);
          else if (out.length === 2) {
            this.bin[out[0] ^ 1].push(out[1]); this.bin[out[1] ^ 1].push(out[0]);
            this.enqueue(out[0], -2 - out[1]);
          } else {
            const cr = this.attach(out, true, lbd);
            this.claBump(cr);
            this.enqueue(out[0], cr);
          }
          this.varInc /= this.varDecay;
          this.claInc /= 0.999;
          if (this.glucose && this.varDecay < 0.95 && this.conflicts % 5000 === 0) this.varDecay += 0.01;
        } else {
          if (this.props > budget) { this.cancelUntil(0); return -1; }
          if (cc >= limit) { this.cancelUntil(0); break; }
          if (this.glucose) {
            if (this.lbdQn === 50 && (this.lbdQsum / 50) * 0.8 > this.lbdAll / this.conflicts) {
              this.lbdQn = 0; this.lbdQi = 0; this.lbdQsum = 0; this.cancelUntil(0); this.restart++; continue;
            }
            if (this.conflicts >= this.nextReduce) { this.reduceDB(); this.reduceInc += 300; this.nextReduce = this.conflicts + this.reduceInc + 2000; }
          } else if (this.learnts.length - this.tsize >= this.maxLearnts) { this.reduceDB(); this.maxLearnts = (this.maxLearnts * 1.1) | 0; }
          // decide
          let v = -1;
          while (this.heap.length > 0) { const x = this.hPop(); if (this.val[x] === 0) { v = x; break; } }
          if (v < 0) {
            if (this.decN < this.n) { this.decN = this.n; for (let x = 0; x < this.n; x++) if (this.val[x] === 0) this.hInsert(x); continue; }
            return 1;
          }
          this.trailLim.push(this.tsize);
          this.enqueue(2 * v + (this.polarity[v] === 1 ? 0 : 1), -1);
        }
      }
    }
  }
  value(v) { return this.val[v]; }
}
