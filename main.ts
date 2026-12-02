// Nonogram solver — my own implementation, written for this bounty.
//
// Approach: exact line solving by forward/backward dynamic programming over
// each line's clue runs, constraint propagation to a fixpoint over rows and
// columns, then depth-first search that branches on the line with the fewest
// consistent completions (enumerating them), falling back to branching on a
// single cell when a line has too many completions. All search is bounded by
// a deterministic work counter (line analyses), never by the wall clock, so
// reruns are byte-identical.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Deterministic work budget: one unit per line analysis / completion count.
// No clock is ever read, so the budget (and therefore the output) is identical
// on every run.
let work = 0;
const WORK_TOTAL = 700000; // global deterministic work ceiling for the set

// Scratch buffers, reused across calls (single-threaded; a line analysis is
// never re-entered while its buffers are live).
const MAXN = 80;
const MAXK = 40;
const pref = new Uint8Array((MAXN + 1) * (MAXK + 1));
const suff = new Uint8Array((MAXN + 1) * (MAXK + 1));
const cnt = new Uint32Array((MAXN + 1) * (MAXK + 1));
const badPref = new Uint16Array(MAXN + 1);
const fillPref = new Uint16Array(MAXN + 1);
const canEmpty = new Uint8Array(MAXN);
const canFill = new Uint8Array(MAXN);
const diff = new Int16Array(MAXN + 1);
const cntPre = new Float64Array((MAXN + 1) * (MAXK + 1));
const cntSuf = new Float64Array((MAXN + 1) * (MAXK + 1));
const diffF = new Float64Array(MAXN + 1);
const cellFill = new Float64Array(MAXN);
const CAPC = 1e9; // counts are capped; only relative balance is used
const lineBuf = new Int8Array(MAXN);
const changed = new Int32Array(MAXN);

// pref[i][j]: the first j runs fit inside the first i cells, covering every
// filled cell there (a filled cell can never be skipped by the "cell empty"
// step, so coverage is enforced by the recurrence itself).
// suff[i][j]: runs j.. fit inside cells [i, n), covering every filled cell.
function analyzeLine(n, clues, k, cells) {
  work++;
  if (work > WORK_TOTAL) return false;
  badPref[0] = 0;
  fillPref[0] = 0;
  for (let i = 0; i < n; i++) {
    badPref[i + 1] = badPref[i] + (cells[i] === EMPTY ? 1 : 0);
    fillPref[i + 1] = fillPref[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const w = k + 1;
  pref.fill(0, 0, (n + 1) * w);
  suff.fill(0, 0, (n + 1) * w);
  pref[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * w;
    const prev = (i - 1) * w;
    const cellEmpty = cells[i - 1] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = 0;
      if (cellEmpty && pref[prev + j]) v = 1;
      if (j > 0) {
        const L = clues[j - 1];
        if (i >= L && badPref[i] - badPref[i - L] === 0) {
          if (i - L === 0) {
            if (pref[j - 1]) v = 1;
          } else if (cells[i - L - 1] !== FILLED && pref[(i - L - 1) * w + j - 1]) {
            v = 1;
          }
        }
      }
      pref[row + j] = v;
    }
  }
  if (!pref[n * w + k]) return false;
  suff[n * w + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * w;
    const next = (i + 1) * w;
    const cellEmpty = cells[i] !== FILLED;
    for (let j = k; j >= 0; j--) {
      let v = 0;
      if (cellEmpty && suff[next + j]) v = 1;
      if (j < k) {
        const L = clues[j];
        if (i + L <= n && badPref[i + L] - badPref[i] === 0) {
          if (i + L === n) {
            if (suff[n * w + j + 1]) v = 1;
          } else if (cells[i + L] !== FILLED && suff[(i + L + 1) * w + j + 1]) {
            v = 1;
          }
        }
      }
      suff[row + j] = v;
    }
  }
  return true;
}

// Using the pref/suff tables analyzeLine just built, force every cell whose
// value is the same in all consistent completions. Writes forced values into
// `cells`, records changed indices in `changed`, returns the changed count,
// or -1 on contradiction.
function forceLine(n, clues, k, cells) {
  const w = k + 1;
  canEmpty.fill(0, 0, n);
  canFill.fill(0, 0, n);
  diff.fill(0, 0, n + 1);
  for (let p = 0; p < n; p++) {
    if (cells[p] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (pref[p * w + j] && suff[(p + 1) * w + j]) {
        canEmpty[p] = 1;
        break;
      }
    }
  }
  for (let j = 0; j < k; j++) {
    const L = clues[j];
    for (let s = 0; s + L <= n; s++) {
      if (badPref[s + L] - badPref[s] !== 0) continue;
      const preOk =
        s === 0 ? j === 0 : cells[s - 1] !== FILLED && pref[(s - 1) * w + j];
      if (!preOk) continue;
      const sufOk =
        s + L === n
          ? j + 1 === k
          : cells[s + L] !== FILLED && suff[(s + L + 1) * w + j + 1];
      if (!sufOk) continue;
      diff[s]++;
      diff[s + L]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (run > 0) canFill[p] = 1;
  }
  let nc = 0;
  for (let p = 0; p < n; p++) {
    if (cells[p] !== UNKNOWN) continue;
    if (!canEmpty[p] && !canFill[p]) return -1;
    if (!canEmpty[p]) {
      cells[p] = FILLED;
      changed[nc++] = p;
    } else if (!canFill[p]) {
      cells[p] = EMPTY;
      changed[nc++] = p;
    }
  }
  return nc;
}

// Number of consistent completions of a line, capped at `cap`.
function countCompletions(n, clues, k, cells, cap) {
  work++;
  const w = k + 1;
  cnt.fill(0, 0, (n + 1) * w);
  cnt[0] = 1;
  const bad = badPref; // recompute prefix sums of forced-empty cells
  bad[0] = 0;
  for (let i = 0; i < n; i++) bad[i + 1] = bad[i] + (cells[i] === EMPTY ? 1 : 0);
  for (let i = 1; i <= n; i++) {
    const row = i * w;
    const prev = (i - 1) * w;
    const cellEmpty = cells[i - 1] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = cellEmpty ? cnt[prev + j] : 0;
      if (j > 0) {
        const L = clues[j - 1];
        if (i >= L && bad[i] - bad[i - L] === 0) {
          if (i - L === 0) {
            v += cnt[j - 1];
          } else if (cells[i - L - 1] !== FILLED) {
            v += cnt[(i - L - 1) * w + j - 1];
          }
        }
      }
      cnt[row + j] = v > cap ? cap : v;
    }
  }
  return cnt[n * w + k];
}

// Prefix/suffix completion counts for a line (same recurrence as
// countCompletions, both directions), capped at CAPC. Returns the total
// number of consistent completions (capped).
function lineCounts(n, clues, k, cells) {
  work++;
  const w = k + 1;
  badPref[0] = 0;
  for (let i = 0; i < n; i++) badPref[i + 1] = badPref[i] + (cells[i] === EMPTY ? 1 : 0);
  cntPre.fill(0, 0, (n + 1) * w);
  cntSuf.fill(0, 0, (n + 1) * w);
  cntPre[0] = 1;
  for (let i = 1; i <= n; i++) {
    const row = i * w;
    const prev = (i - 1) * w;
    const cellEmpty = cells[i - 1] !== FILLED;
    for (let j = 0; j <= k; j++) {
      let v = cellEmpty ? cntPre[prev + j] : 0;
      if (j > 0) {
        const L = clues[j - 1];
        if (i >= L && badPref[i] - badPref[i - L] === 0) {
          if (i - L === 0) {
            v += cntPre[j - 1];
          } else if (cells[i - L - 1] !== FILLED) {
            v += cntPre[(i - L - 1) * w + j - 1];
          }
        }
      }
      cntPre[row + j] = v > CAPC ? CAPC : v;
    }
  }
  cntSuf[n * w + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const row = i * w;
    const next = (i + 1) * w;
    const cellEmpty = cells[i] !== FILLED;
    for (let j = k; j >= 0; j--) {
      let v = cellEmpty ? cntSuf[next + j] : 0;
      if (j < k) {
        const L = clues[j];
        if (i + L <= n && badPref[i + L] - badPref[i] === 0) {
          if (i + L === n) {
            v += cntSuf[n * w + j + 1];
          } else if (cells[i + L] !== FILLED) {
            v += cntSuf[(i + L + 1) * w + j + 1];
          }
        }
      }
      cntSuf[row + j] = v > CAPC ? CAPC : v;
    }
  }
  return cntPre[n * w + k];
}

// The unknown cell of a line whose filled/empty split over the line's
// completions is closest to even. Returns { p, filled, total } or null when
// the line has fewer than 2 completions.
function bestSplitCell(n, clues, k, cells) {
  const total = lineCounts(n, clues, k, cells);
  if (total < 2) return null;
  const w = k + 1;
  diffF.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const L = clues[j];
    for (let s = 0; s + L <= n; s++) {
      if (badPref[s + L] - badPref[s] !== 0) continue;
      let pre;
      if (s === 0) {
        if (j !== 0) continue;
        pre = 1;
      } else {
        if (cells[s - 1] === FILLED) continue;
        pre = cntPre[(s - 1) * w + j];
      }
      if (pre === 0) continue;
      let suf;
      if (s + L === n) {
        if (j + 1 !== k) continue;
        suf = 1;
      } else {
        if (cells[s + L] === FILLED) continue;
        suf = cntSuf[(s + L + 1) * w + j + 1];
      }
      if (suf === 0) continue;
      let ways = pre * suf;
      if (ways > CAPC) ways = CAPC;
      diffF[s] += ways;
      diffF[s + L] -= ways;
    }
  }
  let run = 0;
  let bestP = -1;
  let bestDiff = Infinity;
  let bestFilled = 0;
  for (let p = 0; p < n; p++) {
    run += diffF[p];
    cellFill[p] = run > CAPC ? CAPC : run;
    if (cells[p] !== UNKNOWN) continue;
    const d = Math.abs(cellFill[p] - total / 2);
    if (d < bestDiff) {
      bestDiff = d;
      bestP = p;
      bestFilled = cellFill[p];
    }
  }
  if (bestP < 0) return null;
  return { p: bestP, filled: bestFilled, total };
}

// Enumerate up to `cap` consistent completions of a line (pref/suff tables
// from analyzeLine must be current). Each completion is an Int8Array of
// EMPTY/FILLED values. Deterministic: run starts ascending.
function enumCompletions(n, clues, k, cells, cap, out) {
  const placed = [];
  const assign = new Int8Array(n);
  function rec(j, start) {
    if (out.length >= cap) return;
    if (j === k) {
      // No filled cell may remain uncovered past the last run. Note start
      // can be n+1 when the last run ends exactly at the line's end, so
      // clamp the range: there is nothing left to check then.
      if (start < n && fillPref[n] - fillPref[start] !== 0) return;
      assign.fill(EMPTY);
      for (const [s, L] of placed) {
        for (let p = s; p < s + L; p++) assign[p] = FILLED;
      }
      out.push(assign.slice());
      return;
    }
    const L = clues[j];
    for (let s = start; s + L <= n; s++) {
      if (out.length >= cap) return;
      if (badPref[s + L] - badPref[s] !== 0) continue;
      if (fillPref[s] - fillPref[start] !== 0) continue;
      if (s > 0 && cells[s - 1] === FILLED) continue;
      const sufOk =
        s + L === n
          ? j + 1 === k
          : cells[s + L] !== FILLED && suff[(s + L + 1) * (k + 1) + j + 1];
      if (!sufOk) continue;
      placed.push([s, L]);
      rec(j + 1, s + L + 1);
      placed.pop();
    }
  }
  rec(0, 0);
}

// Propagate constraints to a fixpoint. `seedR`/`seedC` are the initially
// dirty rows/columns. Returns 1 solved, 0 stuck, -1 contradiction or abort.
function propagate(grid, W, H, rowClues, colClues, seedR, seedC) {
  const queue = [];
  const inQR = new Uint8Array(H);
  const inQC = new Uint8Array(W);
  for (const r of seedR) {
    if (!inQR[r]) {
      inQR[r] = 1;
      queue.push(r);
    }
  }
  for (const c of seedC) {
    if (!inQC[c]) {
      inQC[c] = 1;
      queue.push(H + c);
    }
  }
  let head = 0;
  while (head < queue.length) {
    if (work > WORK_TOTAL) return -2; // work abort, distinct from contradiction
    const id = queue[head++];
    if (id < H) {
      const r = id;
      inQR[r] = 0; // clear so a later change can re-queue this row
      const clues = rowClues[r];
      const k = clues.length;
      for (let c = 0; c < W; c++) lineBuf[c] = grid[r * W + c];
      if (!analyzeLine(W, clues, k, lineBuf)) return -1;
      const nc = forceLine(W, clues, k, lineBuf);
      if (nc < 0) return -1;
      for (let i = 0; i < nc; i++) {
        const c = changed[i];
        grid[r * W + c] = lineBuf[c];
        if (!inQC[c]) {
          inQC[c] = 1;
          queue.push(H + c);
        }
      }
    } else {
      const c = id - H;
      inQC[c] = 0; // clear so a later change can re-queue this column
      const clues = colClues[c];
      const k = clues.length;
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + c];
      if (!analyzeLine(H, clues, k, lineBuf)) return -1;
      const nc = forceLine(H, clues, k, lineBuf);
      if (nc < 0) return -1;
      for (let i = 0; i < nc; i++) {
        const r = changed[i];
        grid[r * W + c] = lineBuf[r];
        if (!inQR[r]) {
          inQR[r] = 1;
          queue.push(r);
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 0;
  return 1;
}

function allRows(H) {
  const a = new Array(H);
  for (let i = 0; i < H; i++) a[i] = i;
  return a;
}
function allCols(W) {
  const a = new Array(W);
  for (let i = 0; i < W; i++) a[i] = i;
  return a;
}

// Single-cell probing ("fully probing"): for each unknown cell, try both
// values with propagation on a trial copy. A value that contradicts forces
// the other value in the real grid; a value that completes the puzzle is
// adopted. Repeats until a whole pass forces nothing. The grid must be at a
// propagation fixpoint on entry, and stays so: every forced cell is
// re-propagated in the real grid. Returns 1 solved, 0 stuck (including
// unproductive or out of work), -1 contradiction.
// The first round is a spread sample: at most 300 unknown cells evenly
// spaced over the whole grid are probed, and probing is abandoned for this
// puzzle if fewer than 3 are forced — on puzzles where single-cell probes
// never cascade, full rounds are pure cost (measured: a 61x66 puzzle forced
// 1 cell in a whole round). A prefix sample was tried first and misjudged
// puzzles whose forced cells sit outside the first rows, so the sample is
// spread over the grid.
function probe(grid, W, H, rowClues, colClues, limit) {
  let round = 0;
  while (true) {
    round++;
    let forcedThisRound = 0;
    if (round === 1) {
      const cells = [];
      for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) cells.push(i);
      const stride = Math.max(1, Math.floor(cells.length / 300));
      let probed = 0;
      for (let i = 0; i < cells.length && probed < 300; i += stride) {
        if (work > limit) return 0;
        const cell = cells[i];
        if (grid[cell] !== UNKNOWN) continue;
        probed++;
        const r = Math.floor(cell / W);
        const c = cell % W;
        const f = probeCell(grid, W, H, rowClues, colClues, cell, r, c);
        if (f === 1) return 1;
        if (f === -1) return -1;
        if (f === -2) return 0;
        if (f === 2) forcedThisRound++;
      }
    } else {
      for (let r = 0; r < H; r++) {
        for (let c = 0; c < W; c++) {
          if (grid[r * W + c] !== UNKNOWN) continue;
          if (work > limit) return 0;
          const f = probeCell(grid, W, H, rowClues, colClues, r * W + c, r, c);
          if (f === 1) return 1;
          if (f === -1) return -1;
          if (f === -2) return 0;
          if (f === 2) forcedThisRound++;
        }
      }
    }
    if (round === 1 && forcedThisRound < 3) return 0; // probing unproductive
    if (forcedThisRound === 0) return 0;
    if (round > 12) return 0;
  }
}

// Probe one cell: try FILLED, then EMPTY, each with propagation on a trial
// copy. Returns 1 if a trial solved the puzzle (adopted into grid), 2 if a
// value was forced into the grid, 0 if neither value refuted the other,
// -1 on contradiction, -2 on work abort.
function probeCell(grid, W, H, rowClues, colClues, cell, r, c) {
  const t1 = grid.slice();
  t1[cell] = FILLED;
  const s1 = propagate(t1, W, H, rowClues, colClues, [r], [c]);
  if (s1 === -2) return -2;
  if (s1 === 1) {
    grid.set(t1);
    return 1;
  }
  if (s1 === -1) {
    grid[cell] = EMPTY;
    const sp = propagate(grid, W, H, rowClues, colClues, [r], [c]);
    if (sp === -1) return -1;
    if (sp === 1) return 1;
    return 2;
  }
  const t2 = grid.slice();
  t2[cell] = EMPTY;
  const s2 = propagate(t2, W, H, rowClues, colClues, [r], [c]);
  if (s2 === -2) return -2;
  if (s2 === 1) {
    grid.set(t2);
    return 1;
  }
  if (s2 === -1) {
    grid[cell] = FILLED;
    const sp = propagate(grid, W, H, rowClues, colClues, [r], [c]);
    if (sp === -1) return -1;
    if (sp === 1) return 1;
    return 2;
  }
  return 0;
}

// Depth-first search. `seedR`/`seedC` are the dirty lines for the first
// propagation. Returns true when `grid` holds a complete solution.
function search(grid, W, H, rowClues, colClues, seedR, seedC, limit) {
  const st = propagate(grid, W, H, rowClues, colClues, seedR, seedC);
  if (st === 1) return true;
  if (st !== 0) return false; // contradiction (-1) or work abort (-2)
  if (work > limit) return false;

  // Pick the branch line: among the lines with the fewest unknown cells
  // (a cheap proxy for fewest completions), count completions for the best
  // few and take the minimum. Counting every line at every node was the
  // dominant cost; the proxy keeps node cost ~20x lower.
  const cands = [];
  for (let r = 0; r < H; r++) {
    let unk = 0;
    for (let c = 0; c < W; c++) if (grid[r * W + c] === UNKNOWN) unk++;
    if (unk > 0) cands.push([unk, 0, r]);
  }
  for (let c = 0; c < W; c++) {
    let unk = 0;
    for (let r = 0; r < H; r++) if (grid[r * W + c] === UNKNOWN) unk++;
    if (unk > 0) cands.push([unk, 1, c]);
  }
  cands.sort((a, b) => a[0] - b[0] || a[1] - b[1] || a[2] - b[2]);
  const shortlist = cands.slice(0, 6);
  let bestCount = Infinity;
  let bestIsRow = true;
  let bestIdx = -1;
  for (const [, isCol, idx] of shortlist) {
    let cc;
    if (isCol === 0) {
      for (let c = 0; c < W; c++) lineBuf[c] = grid[idx * W + c];
      cc = countCompletions(W, rowClues[idx], rowClues[idx].length, lineBuf, 65);
    } else {
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + idx];
      cc = countCompletions(H, colClues[idx], colClues[idx].length, lineBuf, 65);
    }
    if (cc < 2) return false; // line infeasible (propagation missed it)
    if (cc < bestCount) {
      bestCount = cc;
      bestIsRow = isCol === 0;
      bestIdx = idx;
    }
    if (work > limit) return false;
  }
  if (bestIdx < 0) return false;

  if (bestCount <= 48) {
    // Branch on whole-line completions.
    let n, clues, k;
    if (bestIsRow) {
      n = W;
      clues = rowClues[bestIdx];
      for (let c = 0; c < W; c++) lineBuf[c] = grid[bestIdx * W + c];
    } else {
      n = H;
      clues = colClues[bestIdx];
      for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + bestIdx];
    }
    k = clues.length;
    if (!analyzeLine(n, clues, k, lineBuf)) return false;
    const completions = [];
    enumCompletions(n, clues, k, lineBuf, 49, completions);
    for (const comp of completions) {
      const child = grid.slice();
      const seedR2 = [];
      const seedC2 = [];
      if (bestIsRow) {
        for (let c = 0; c < W; c++) {
          if (child[bestIdx * W + c] === UNKNOWN) {
            child[bestIdx * W + c] = comp[c];
            seedC2.push(c);
          }
        }
      } else {
        for (let r = 0; r < H; r++) {
          if (child[r * W + bestIdx] === UNKNOWN) {
            child[r * W + bestIdx] = comp[r];
            seedR2.push(r);
          }
        }
      }
      if (search(child, W, H, rowClues, colClues, seedR2, seedC2, limit)) {
        grid.set(child);
        return true;
      }
      if (work > limit) return false;
    }
    return false;
  }

  // Too many completions to enumerate: branch on the single most balanced
  // cell of the chosen line — the unknown cell whose filled/empty split
  // over the line's completions is closest to even (counted exactly by a
  // prefix/suffix counting DP), trying the majority value first. Branching
  // on the first unknown cell instead thrashed: on the 60-70 tiers every
  // line has 1000+ completions, so an arbitrary cell barely constrains
  // anything, while a balanced cell roughly halves the line's space.
  let n2, clues2, k2;
  if (bestIsRow) {
    n2 = W;
    clues2 = rowClues[bestIdx];
    for (let c = 0; c < W; c++) lineBuf[c] = grid[bestIdx * W + c];
  } else {
    n2 = H;
    clues2 = colClues[bestIdx];
    for (let r = 0; r < H; r++) lineBuf[r] = grid[r * W + bestIdx];
  }
  k2 = clues2.length;
  const split = bestSplitCell(n2, clues2, k2, lineBuf);
  if (!split) return false;
  const cell = bestIsRow
    ? bestIdx * W + split.p
    : split.p * W + bestIdx;
  const order =
    split.filled >= split.total / 2 ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const v of order) {
    const child = grid.slice();
    child[cell] = v;
    const r = Math.floor(cell / W);
    const c = cell % W;
    if (search(child, W, H, rowClues, colClues, [r], [c], limit)) {
      grid.set(child);
      return true;
    }
    if (work > limit) return false;
  }
  return false;
}

function parsePuzzle(text) {
  const lines = text
    .split('\n')
    .map((s) => s.trim())
    .filter((s) => s.length > 0);
  const [W, H] = lines[0].split(/\s+/).map(Number);
  const rowClues = [];
  const colClues = [];
  for (let r = 0; r < H; r++) {
    const nums = lines[1 + r].split(/\s+/).map(Number);
    rowClues.push(nums.length === 1 && nums[0] === 0 ? [] : nums);
  }
  for (let c = 0; c < W; c++) {
    const nums = lines[1 + H + c].split(/\s+/).map(Number);
    colClues.push(nums.length === 1 && nums[0] === 0 ? [] : nums);
  }
  return { W, H, rowClues, colClues };
}

function render(grid, W, H) {
  const out = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === FILLED ? '#' : '.';
    out.push(s);
  }
  return out.join('\n') + '\n';
}

function solvePuzzle(puzzle) {
  const { W, H, rowClues, colClues } = puzzle;
  const grid = new Int8Array(W * H); // all UNKNOWN
  const startWork = work;
  const st0 = propagate(grid, W, H, rowClues, colClues, allRows(H), allCols(W));
  if (st0 === 1) return render(grid, W, H);
  let unknowns = 0;
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) unknowns++;
  // Large ambiguous cores (the 60-70 tiers) get a small budget: single-cell
  // probing does not cascade there and deep search thrashes, so the work is
  // better spent keeping the whole set inside the wall. Smaller puzzles get
  // a generous budget: they are the ones this solver actually finishes.
  const hard = unknowns > 3000;
  const probeLimit = Math.min(startWork + (hard ? 60000 : 120000), WORK_TOTAL);
  const pst = probe(grid, W, H, rowClues, colClues, probeLimit);
  if (pst === 1) return render(grid, W, H);
  const dfsLimit = Math.min(work + (hard ? 20000 : 150000), WORK_TOTAL);
  search(grid, W, H, rowClues, colClues, allRows(H), allCols(W), dfsLimit);
  return render(grid, W, H);
}

for (const id of readdirSync(INPUT).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8'));
  const solution = solvePuzzle(puzzle);
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), solution);
}
