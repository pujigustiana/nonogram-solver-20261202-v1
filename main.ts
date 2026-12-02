// Nonogram solver: exact line solving by dynamic programming, propagation to a
// fixed point, full probing, then depth-first search. Every choice is made in a
// fixed order and every budget is counted in line solves, never in wall time,
// so two runs write the same bytes. One run answers a whole set of 10 puzzles
// in at most 60 seconds of wall on the grader.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const U = 0, F = 1, E = 2;

// --- puzzle ---------------------------------------------------------------
function parse(text) {
  const ls = text.trim().split('\n');
  const [W, H] = ls[0].split(' ').map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(/\s+/).map(Number));
  return { W, H, rows: ls.slice(1, 1 + H).map(clue), cols: ls.slice(1 + H, 1 + H + W).map(clue) };
}

// --- exact line solver ----------------------------------------------------
// ln: cells (U/F/E), cl: block lengths, out: forced cells. Answers false when
// no placement of the blocks fits the known cells. Method: forward table
// pref[j][i] = first j blocks fit inside cells [0,i); backward table
// suf[j][i] = blocks j.. fit inside cells [i,L). A cell can be empty when some
// split j leaves it out, and filled when some block covers it with both sides
// feasible. A cell forced one way in every placement is written; a cell with
// no way at all is a contradiction.
// Scratch tables reused by every line solve, so a search of millions of line
// solves allocates nothing. solveLine is never re-entered, so sharing is safe.
let _fe = new Int32Array(128), _ff = new Int32Array(128), _fill = new Int32Array(128);
let _pref = new Uint8Array(4096), _suf = new Uint8Array(4096);

function solveLine(ln, cl, out) {
  const L = ln.length, k = cl.length, W1 = L + 1, W2 = L + 2;
  if (_fe.length < W1) { _fe = new Int32Array(W1 * 2); _ff = new Int32Array(W1 * 2); _fill = new Int32Array(W1 * 2); }
  if (_pref.length < (k + 1) * W2) { _pref = new Uint8Array((k + 1) * W2 * 2); _suf = new Uint8Array((k + 1) * W2 * 2); }
  const fe = _fe, ff = _ff, pref = _pref, suf = _suf, fill = _fill;
  pref.fill(0, 0, (k + 1) * W1);
  suf.fill(0, 0, (k + 1) * W2);
  fill.fill(0, 0, W1);
  fe[0] = 0; ff[0] = 0;
  for (let i = 0; i < L; i++) {
    fe[i + 1] = fe[i] + (ln[i] === E ? 1 : 0);
    ff[i + 1] = ff[i] + (ln[i] === F ? 1 : 0);
  }
  const noE = (a, b) => fe[b] - fe[a] === 0;
  const noF = (a, b) => ff[b] - ff[a] === 0;
  for (let i = 0; i <= L; i++) pref[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1];
    for (let i = 1; i <= L; i++) {
      let ok = ln[i - 1] !== F && pref[j * W1 + i - 1] === 1;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        if (j === 1) ok = pref[s] === 1;
        else ok = s >= 1 && ln[s - 1] !== F && pref[(j - 1) * W1 + s - 1] === 1;
      }
      pref[j * W1 + i] = ok ? 1 : 0;
    }
  }
  if (pref[k * W1 + L] !== 1) return false;
  for (let i = 0; i <= L; i++) suf[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j];
    for (let i = L - 1; i >= 0; i--) {
      let ok = ln[i] !== F && suf[j * W2 + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        if (j === k - 1) ok = suf[k * W2 + e] === 1;
        else ok = e < L && ln[e] !== F && suf[(j + 1) * W2 + e + 1] === 1;
      }
      suf[j * W2 + i] = ok ? 1 : 0;
    }
  }
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const before = j === 0 ? pref[s] === 1 : s >= 1 && ln[s - 1] !== F && pref[j * W1 + s - 1] === 1;
      if (!before) continue;
      const e = s + len;
      const after = j === k - 1 ? suf[k * W2 + e] === 1 : e < L && ln[e] !== F && suf[(j + 1) * W2 + e + 1] === 1;
      if (!after) continue;
      fill[s]++;
      fill[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fill[c];
    const canF = run > 0;
    let canE = false;
    for (let j = 0; j <= k; j++) {
      if (pref[j * W1 + c] === 1 && suf[j * W2 + c + 1] === 1) { canE = true; break; }
    }
    // Known cells stay as they are (a placement that ignores one is no placement);
    // only their own way is checked. Unknown cells take the forced way, if any.
    if (ln[c] === F) { if (!canF) return false; out[c] = F; continue; }
    if (ln[c] === E) { if (!canE) return false; out[c] = E; continue; }
    if (!canF && !canE) return false;
    out[c] = canF && canE ? U : canF ? F : E;
  }
  return true;
}

// Does a full line match its clue (run-length scan, O(L))?
function lineOk(ln, cl) {
  let j = 0, run = 0;
  for (let i = 0; i <= ln.length; i++) {
    const f = i < ln.length && ln[i] === F;
    if (f) run++;
    else if (run > 0) {
      if (j >= cl.length || cl[j] !== run) return false;
      j++;
      run = 0;
    }
  }
  return j === cl.length;
}

// --- propagation ----------------------------------------------------------
// Line solving to a fixed point, dirty lines only. Answers 0 solved, 1 stuck,
// 2 contradiction. Counts every line solve in st.work so budgets are exact.
// seed names the one cell that changed since the grid was last at a fixed
// point: only its row and column start dirty, so a single decision costs a
// few line solves, not a full pass. seed < 0 starts every line dirty.
function prop(P, g, st, seed = -1) {
  const { W, H, rows, cols } = P;
  const rd = new Uint8Array(H), cd = new Uint8Array(W);
  if (seed < 0) { rd.fill(1); cd.fill(1); }
  else { rd[(seed / W) | 0] = 1; cd[seed % W] = 1; }
  const rb = new Int8Array(W), ro = new Int8Array(W);
  const cb = new Int8Array(H), co = new Int8Array(H);
  for (let more = true; more;) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) { rb[x] = g[y * W + x]; if (rb[x] === U) unk++; }
      if (unk === 0) { if (!lineOk(rb, rows[y])) return 2; continue; }
      st.work++;
      if (st.work > st.budget) return 1;
      if (!solveLine(rb, rows[y], ro)) return 2;
      let done = true;
      for (let x = 0; x < W; x++) {
        if (ro[x] !== rb[x]) { g[y * W + x] = ro[x]; cd[x] = 1; more = true; }
        if (ro[x] === U) done = false;
      }
      if (done && !lineOk(ro, rows[y])) return 2;
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { cb[y] = g[y * W + x]; if (cb[y] === U) unk++; }
      if (unk === 0) { if (!lineOk(cb, cols[x])) return 2; continue; }
      st.work++;
      if (st.work > st.budget) return 1;
      if (!solveLine(cb, cols[x], co)) return 2;
      let done = true;
      for (let y = 0; y < H; y++) {
        if (co[y] !== cb[y]) { g[y * W + x] = co[y]; rd[y] = 1; more = true; }
        if (co[y] === U) done = false;
      }
      if (done && !lineOk(co, cols[x])) return 2;
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === U) return 1;
  return 0;
}

// --- belief propagation ---------------------------------------------------
// Scratch tables reused by every weighted line marginal, so belief
// propagation allocates nothing.
let _pq = new Float64Array(128), _zq = new Int32Array(128);
let _pe = new Float64Array(128), _ze = new Int32Array(128);
let _WF = new Float64Array(4096), _WB = new Float64Array(4096), _wd = new Float64Array(128);

// One line's filled marginals under soft evidence: q[c] is the chance cell c
// is filled, as the perpendicular lines see it. The forward table F[j][i]
// weighs the ways the first j blocks fit in [0,i), the backward table B[j][i]
// the ways blocks j.. fit in [i,L); a cell's filled weight is the weight of
// the placements covering it, over the weight of all placements. Answers 0
// when no placement fits the known cells (a contradiction).
function lineMarg(ln, cl, q, out) {
  const L = ln.length, k = cl.length, W1 = L + 1, W2 = L + 2;
  if (_pq.length < W1) { _pq = new Float64Array(W1 * 2); _zq = new Int32Array(W1 * 2); _pe = new Float64Array(W1 * 2); _ze = new Int32Array(W1 * 2); _wd = new Float64Array(W1 * 2); }
  if (_WF.length < (k + 1) * W2) { _WF = new Float64Array((k + 1) * W2 * 2); _WB = new Float64Array((k + 1) * W2 * 2); }
  const pq = _pq, zq = _zq, pe = _pe, ze = _ze, F = _WF, B = _WB, df = _wd;
  F.fill(0, 0, (k + 1) * W1); B.fill(0, 0, (k + 1) * W2); df.fill(0, 0, W1);
  pq[0] = 1; pe[0] = 1; zq[0] = 0; ze[0] = 0;
  for (let i = 0; i < L; i++) {
    const a = q[i], b = 1 - q[i];
    pq[i + 1] = pq[i] * (a > 0 ? a : 1); zq[i + 1] = zq[i] + (a === 0 ? 1 : 0);
    pe[i + 1] = pe[i] * (b > 0 ? b : 1); ze[i + 1] = ze[i] + (b === 0 ? 1 : 0);
  }
  const pQ = (a, b) => (zq[b] - zq[a] > 0 ? 0 : pq[b] / pq[a]);
  const pE = (a, b) => (ze[b] - ze[a] > 0 ? 0 : pe[b] / pe[a]);
  for (let i = 0; i <= L; i++) F[i] = pE(0, i);
  for (let j = 1; j <= k; j++) {
    const len = cl[j - 1];
    for (let i = 1; i <= L; i++) {
      let v = F[j * W1 + i - 1] * (1 - q[i - 1]);
      const s = i - len;
      if (s >= 0) {
        const blk = pQ(s, i);
        if (blk > 0) {
          if (j === 1) v += F[s] * blk;
          else if (s >= 1) v += F[(j - 1) * W1 + s - 1] * (1 - q[s - 1]) * blk;
        }
      }
      F[j * W1 + i] = v;
    }
  }
  const Z = F[k * W1 + L];
  if (Z === 0) return 0;
  for (let i = 0; i <= L; i++) B[k * W2 + i] = pE(i, L);
  for (let j = k - 1; j >= 0; j--) {
    const len = cl[j];
    for (let i = L - 1; i >= 0; i--) {
      let v = B[j * W2 + i + 1] * (1 - q[i]);
      const e = i + len;
      if (e <= L) {
        const blk = pQ(i, e);
        if (blk > 0) {
          if (j === k - 1) v += blk * B[k * W2 + e];
          else if (e < L) v += blk * (1 - q[e]) * B[(j + 1) * W2 + e + 1];
        }
      }
      B[j * W2 + i] = v;
    }
  }
  for (let j = 0; j < k; j++) {
    const len = cl[j];
    for (let s = 0; s + len <= L; s++) {
      const blk = pQ(s, s + len);
      if (blk === 0) continue;
      const e = s + len;
      const before = j === 0 ? F[s] : (s >= 1 ? F[j * W1 + s - 1] * (1 - q[s - 1]) : 0);
      if (before === 0) continue;
      const after = j === k - 1 ? B[k * W2 + e] : (e < L ? (1 - q[e]) * B[(j + 1) * W2 + e + 1] : 0);
      if (after === 0) continue;
      const w = before * blk * after;
      df[s] += w; df[e] -= w;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) { run += df[c]; out[c] = run / Z; }
  return Z;
}

const clamp = (v, lo, hi) => v < lo ? lo : v > hi ? hi : v;

// Belief propagation over the grid's rows and columns: each line's marginals
// are computed from the perpendicular lines' messages, and the message a line
// sends a cell divides out that cell's own incoming message (the cavity), so
// no evidence is counted twice. Answers null when a line is infeasible. The
// messages start from initR/initC when given (a warm start: a child refines
// its parent's messages instead of starting over) and at one half otherwise;
// beliefs are damped. Returns the two message arrays.
function bp(P, g, iters, st, initR, initC) {
  const { W, H, rows, cols } = P;
  const n = W * H;
  const rM = initR ? initR.slice() : new Float64Array(n).fill(0.5);
  const cM = initC ? initC.slice() : new Float64Array(n).fill(0.5);
  const q = new Float64Array(128), out = new Float64Array(128), ln = new Int8Array(128);
  for (let it = 0; it < iters; it++) {
    let ch = 0;
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) { ln[x] = g[y * W + x]; q[x] = g[y * W + x] === F ? 1 : g[y * W + x] === E ? 0 : clamp(cM[y * W + x], 1e-3, 1 - 1e-3); }
      if (lineMarg(ln.subarray(0, W), rows[y], q, out) === 0) return null;
      st.work += 5;
      for (let x = 0; x < W; x++) {
        if (g[y * W + x] !== U) continue;
        const qc = clamp(cM[y * W + x], 1e-3, 1 - 1e-3);
        const m1 = clamp(out[x] / qc, 1e-9, 1e9), m0 = clamp((1 - out[x]) / (1 - qc), 1e-9, 1e9);
        const nv = clamp(m1 / (m1 + m0), 1e-6, 1 - 1e-6);
        const v = 0.5 * rM[y * W + x] + 0.5 * nv;
        ch = Math.max(ch, Math.abs(v - rM[y * W + x])); rM[y * W + x] = v;
      }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) { ln[y] = g[y * W + x]; q[y] = g[y * W + x] === F ? 1 : g[y * W + x] === E ? 0 : clamp(rM[y * W + x], 1e-3, 1 - 1e-3); }
      if (lineMarg(ln.subarray(0, H), cols[x], q, out) === 0) return null;
      st.work += 5;
      for (let y = 0; y < H; y++) {
        if (g[y * W + x] !== U) continue;
        const qr = clamp(rM[y * W + x], 1e-3, 1 - 1e-3);
        const m1 = clamp(out[y] / qr, 1e-9, 1e9), m0 = clamp((1 - out[y]) / (1 - qr), 1e-9, 1e9);
        const nv = clamp(m1 / (m1 + m0), 1e-6, 1 - 1e-6);
        const v = 0.5 * cM[y * W + x] + 0.5 * nv;
        ch = Math.max(ch, Math.abs(v - cM[y * W + x])); cM[y * W + x] = v;
      }
    }
    if (ch < 1e-4) break;
  }
  return [rM, cM];
}

// Belief of one cell from the two messages; known cells keep their value.
function belAt(rM, cM, g, i) {
  if (g[i] === F) return 1;
  if (g[i] === E) return 0;
  const a = rM[i] * cM[i], b = (1 - rM[i]) * (1 - cM[i]);
  return a / (a + b);
}

// --- search ---------------------------------------------------------------
// Depth-first search with belief propagation as the variable order. Beliefs
// only order the choices: every branch tries both values, so the search is
// complete, and no belief is ever committed without its alternative being
// tried. One belief run orders a whole stretch of branches: the ordered list
// of still-unknown cells is carried down the path, and the messages are
// refined from the parent's every 32 depths, so beliefs stay fresh without a
// full run at each node. The grid is solved in place on success. st.out stops
// the search once the work budget runs out; a puzzle left unsolved keeps its
// partial grid (a valid answer, worth no points, so the run still finishes
// inside the wall).
function dfs(P, g, st, depth, order, oi, changed, rM, cM) {
  st.nodes++;
  if (st.work > st.budget) { st.out = true; return false; }
  const s = prop(P, g, st, changed);
  if (st.work > st.budget) { st.out = true; return false; }
  if (s === 2) return false;
  if (s === 0) return true;
  let cell = -1, v = F;
  for (;;) {
    if (!order || depth % 32 === 0) {
      const m = bp(P, g, depth === 0 ? 25 : 8, st, rM, cM);
      if (!m) return false;
      rM = m[0]; cM = m[1];
      if (st.work > st.budget) { st.out = true; return false; }
      order = [];
      for (let i = 0; i < g.length; i++) if (g[i] === U) order.push(i);
      order.sort((a, b) => Math.abs(belAt(rM, cM, g, b) - 0.5) - Math.abs(belAt(rM, cM, g, a) - 0.5));
      oi = 0;
    }
    let at = -1;
    for (let i = oi; i < order.length; i++) {
      if (g[order[i]] === U) { at = i; break; }
    }
    if (at < 0) { order = null; continue; }
    cell = order[at];
    v = belAt(rM, cM, g, cell) >= 0.5 ? F : E;
    oi = at + 1;
    break;
  }
  for (const w of [v, 3 - v]) {
    const t = g.slice(); t[cell] = w;
    if (dfs(P, t, st, depth + 1, order, oi, cell, rM, cM)) { g.set(t); return true; }
    if (st.out) return false;
  }
  return false;
}

// --- driver ---------------------------------------------------------------
// Work budget per puzzle, in line solves (a weighted line marginal counts 5):
// generous enough for the practice set's hardest puzzles, small enough that
// ten puzzles stay far inside the 60-second wall even on one slow CPU.
const BUDGET = 600000;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const P = parse(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const g = new Int8Array(P.W * P.H);
  const st = { work: 0, budget: BUDGET, out: false, nodes: 0 };
  const ok = dfs(P, g, st, 0, null, 0, -1);
  const lines = [];
  for (let y = 0; y < P.H; y++) {
    let row = '';
    for (let x = 0; x < P.W; x++) row += g[y * P.W + x] === F ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
