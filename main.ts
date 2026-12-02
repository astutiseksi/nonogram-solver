// Nonogram solver: exact line deduction (forward/backward placement DP per line), queue-driven
// propagation to a fixed point, full probing (each unknown cell tried both ways; contradictions and
// shared conclusions are folded back), and depth-first search on top. All cutoffs are counted in
// line solves, never in time, so two executions of this program on the same input write the same
// bytes. Node built-in modules only.
//
// Input:  /input/<id>/puzzle.txt  "<width> <height>", then one clue line per row, then one per
//         column; a clue line is the block lengths separated by spaces, "0" for an empty line.
// Output: /output/<id>/solution.txt, one line per row of '#' (filled) and '.' (empty).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Exact line solving.
//
// solveLine(cells, L, clue, k, out) weighs every placement of the clue's blocks that is consistent
// with the partial line `cells` and writes into `out` the value every consistent placement agrees
// on (UNKNOWN where placements disagree). It answers false when no placement fits.
//
// Method: forward table fwd[j][i] = the first j blocks can tile the first i cells; backward table
// bwd[j][i] = blocks j..k-1 can tile cells [i, L). A cell can be empty when some split j puts it
// between the prefix tiled by j blocks and the suffix tiled by the rest; it can be filled when
// some block placement covers it with both sides tileable. Prefix sums of filled/empty cells make
// every range test O(1), so one line costs O(k * L) plus the placements' coverage, marked with a
// difference array.
// ---------------------------------------------------------------------------

const MAXL = 256; // a line is at most max(width, height) cells; sets are at most 70 a side
const filledPref = new Int32Array(MAXL + 1);
const emptyPref = new Int32Array(MAXL + 1);
const fwdT = new Uint8Array((MAXL + 1) * (MAXL + 1));
const bwdT = new Uint8Array((MAXL + 1) * (MAXL + 2));
const fillMark = new Int32Array(MAXL + 2);
const lineCells = new Int8Array(MAXL);
const lineOut = new Int8Array(MAXL);

function solveLine(cells, L, clue, k, out) {
  for (let i = 0; i < L; i++) {
    filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
  }
  const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
  const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
  const W1 = L + 1;
  // forward
  for (let i = 0; i <= L; i++) fwdT[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const rowJ = j * W1;
    const rowP = (j - 1) * W1;
    fwdT[rowJ] = 0;
    for (let i = 1; i <= L; i++) {
      let ok = fwdT[rowJ + i - 1] === 1 && cells[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwdT[s] === 1;
          else ok = s >= 1 && cells[s - 1] !== FILLED && fwdT[rowP + s - 1] === 1;
        }
      }
      fwdT[rowJ + i] = ok ? 1 : 0;
    }
  }
  if (fwdT[k * W1 + L] !== 1) return false;
  // backward
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) bwdT[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = 0; j < k; j++) bwdT[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const rowJ = j * W2;
    const rowN = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = cells[i] !== FILLED && bwdT[rowJ + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwdT[k * W2 + e] === 1;
          else ok = e < L && cells[e] !== FILLED && bwdT[rowN + e + 1] === 1;
        }
      }
      bwdT[rowJ + i] = ok ? 1 : 0;
    }
  }
  // which cells some placement covers with a block
  fillMark.fill(0, 0, L + 1);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    const rowJ = j * W1;
    const rowN = (j + 1) * W2;
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = s === 0 ? j === 0 : cells[s - 1] !== FILLED && fwdT[rowJ + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? bwdT[k * W2 + e] === 1 : e < L && cells[e] !== FILLED && bwdT[rowN + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    let e = false;
    if (cells[c] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwdT[j * W1 + c] === 1 && bwdT[j * W2 + c + 1] === 1) {
          e = true;
          break;
        }
      }
    }
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Propagation: solve dirty lines exactly, apply what they force, dirty the crossing lines, repeat
// to a fixed point. Work is counted in line solves (state.work) and checked against a budget.
// ---------------------------------------------------------------------------

const BUDGET_EXCEEDED = { budget: true };

function makeState(puzzle) {
  return {
    puzzle,
    work: 0,
    budget: Infinity,
    rowQueue: [],
    colQueue: [],
    rowIn: new Uint8Array(puzzle.height),
    colIn: new Uint8Array(puzzle.width),
  };
}

function pushRow(st, y) {
  if (!st.rowIn[y]) {
    st.rowIn[y] = 1;
    st.rowQueue.push(y);
  }
}

function pushCol(st, x) {
  if (!st.colIn[x]) {
    st.colIn[x] = 1;
    st.colQueue.push(x);
  }
}

// Propagate `grid` (mutated in place). seedCell >= 0 restricts the initial dirty set to that
// cell's row and column (used right after setting one cell); seedCell < 0 dirties every line.
// Returns 'solved' | 'stuck' | 'contradiction'. Throws BUDGET_EXCEEDED past the work budget.
function propagate(st, grid, seedCell) {
  const { width: W, height: H, rows, cols } = st.puzzle;
  st.rowQueue.length = 0;
  st.colQueue.length = 0;
  st.rowIn.fill(0);
  st.colIn.fill(0);
  if (seedCell >= 0) {
    pushRow(st, (seedCell / W) | 0);
    pushCol(st, seedCell % W);
  } else {
    for (let y = 0; y < H; y++) pushRow(st, y);
    for (let x = 0; x < W; x++) pushCol(st, x);
  }
  let ri = 0;
  let ci = 0;
  while (ri < st.rowQueue.length || ci < st.colQueue.length) {
    while (ri < st.rowQueue.length) {
      const y = st.rowQueue[ri++];
      st.rowIn[y] = 0;
      const base = y * W;
      let unknown = 0;
      for (let x = 0; x < W; x++) {
        lineCells[x] = grid[base + x];
        if (lineCells[x] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++st.work > st.budget) throw BUDGET_EXCEEDED;
      if (!solveLine(lineCells, W, rows[y], rows[y].length, lineOut)) return 'contradiction';
      for (let x = 0; x < W; x++) {
        if (lineOut[x] !== lineCells[x]) {
          grid[base + x] = lineOut[x];
          pushCol(st, x);
        }
      }
    }
    while (ci < st.colQueue.length) {
      const x = st.colQueue[ci++];
      st.colIn[x] = 0;
      let unknown = 0;
      for (let y = 0; y < H; y++) {
        lineCells[y] = grid[y * W + x];
        if (lineCells[y] === UNKNOWN) unknown++;
      }
      if (unknown === 0) continue;
      if (++st.work > st.budget) throw BUDGET_EXCEEDED;
      if (!solveLine(lineCells, H, cols[x], cols[x].length, lineOut)) return 'contradiction';
      for (let y = 0; y < H; y++) {
        if (lineOut[y] !== lineCells[y]) {
          grid[y * W + x] = lineOut[y];
          pushRow(st, y);
        }
      }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// ---------------------------------------------------------------------------
// Probing: try every unknown cell both ways on copies of the grid. A value whose trial contradicts
// is ruled out; cells both trials settle the same way are settled too. Folds everything learned
// back into `grid` and re-propagates, until a full pass teaches nothing new.
// Returns 'solved' | 'stuck' | 'contradiction'.
// ---------------------------------------------------------------------------

function probe(st, grid) {
  let status = propagate(st, grid, -1);
  if (status !== 'stuck') return status;
  const n = grid.length;
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < n; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      const a = grid.slice();
      a[cell] = FILLED;
      const sa = propagate(st, a, cell);
      if (sa === 'solved') {
        grid.set(a);
        return 'solved';
      }
      const b = grid.slice();
      b[cell] = EMPTY;
      const sb = propagate(st, b, cell);
      if (sb === 'solved' && sa === 'contradiction') {
        grid.set(b);
        return 'solved';
      }
      if (sa === 'contradiction' && sb === 'contradiction') return 'contradiction';
      let changed = false;
      if (sa === 'contradiction') {
        grid.set(b);
        changed = true;
      } else if (sb === 'contradiction') {
        grid.set(a);
        changed = true;
      } else {
        for (let i = 0; i < n; i++) {
          if (grid[i] === UNKNOWN && a[i] !== UNKNOWN && a[i] === b[i]) {
            grid[i] = a[i];
            changed = true;
          }
        }
        if (changed) {
          status = propagate(st, grid, -1);
          if (status !== 'stuck') return status;
        }
      }
      if (changed) moved = true;
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Search: depth-first over propagation + probing. The branch cell is the first unknown cell of
// the line (row or column) holding the fewest unknown cells, which keeps the tree narrow.
// ---------------------------------------------------------------------------

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
  return n;
}

function branchCell(st, grid) {
  const { width: W, height: H } = st.puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let cnt = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        cnt++;
        if (first < 0) first = y * W + x;
      }
    }
    if (cnt > 0 && cnt < bestCount) {
      bestCount = cnt;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let cnt = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        cnt++;
        if (first < 0) first = y * W + x;
      }
    }
    if (cnt > 0 && cnt < bestCount) {
      bestCount = cnt;
      best = first;
    }
  }
  return best;
}

function searchNode(st, grid, seedCell, depth) {
  let status = propagate(st, grid, seedCell);
  if (status !== 'stuck') return status === 'solved' ? grid : null;
  // Probing is the expensive strength; spend it at the root and wherever the grid is nearly done.
  if (depth === 0 || countUnknown(grid) <= st.probeBelow) {
    status = probe(st, grid);
    if (status !== 'stuck') return status === 'solved' ? grid : null;
  }
  const cell = branchCell(st, grid);
  for (const v of [FILLED, EMPTY]) {
    const g = grid.slice();
    g[cell] = v;
    const r = searchNode(st, g, cell, depth + 1);
    if (r !== null) return r;
  }
  return null;
}

// Solve one puzzle; on budget exhaustion or (impossibly) contradiction, answer with the grid that
// plain propagation reached, unknowns empty: always in format, deterministic either way.
function solvePuzzle(puzzle, budget, probeBelow) {
  const st = makeState(puzzle);
  st.budget = budget;
  st.probeBelow = probeBelow;
  const grid = new Int8Array(puzzle.width * puzzle.height);
  let partial = grid.slice();
  try {
    const status = propagate(st, grid, -1);
    partial = grid.slice();
    if (status === 'solved') return { grid, work: st.work, solved: true };
    if (status === 'contradiction') return { grid: partial, work: st.work, solved: false };
    const r = searchNode(st, grid, -1, 0);
    if (r !== null) return { grid: r, work: st.work, solved: true };
    return { grid: partial, work: st.work, solved: false };
  } catch (e) {
    if (e !== BUDGET_EXCEEDED) throw e;
    return { grid: partial, work: st.work, solved: false };
  }
}

// ---------------------------------------------------------------------------
// The set: read every instance under the input dir (sorted, so the order is fixed), solve each
// with its own deterministic work budget, write its grid. The budgets are counted in line solves,
// so the whole run is a pure function of the input files.
// ---------------------------------------------------------------------------

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

// The probing threshold: probe at a search node when at most this many cells are still unknown.
// Sized from the practice set: see STATUS.md.
const PROBE_BELOW = 900;

// Per-instance work budgets in line solves, plus one budget shared by the whole set. The six
// smaller practice instances solve in at most ~76k line solves; the caps give a harder draw of
// those tiers several times that room, give each large instance a bounded search of its own, and
// keep the whole set's worst case near a third of the 60 s wall on this machine (~19 s at the
// measured ~50k line solves/s). All cutoffs are work counts, so the run stays a pure function of
// the input files however fast the machine is.
const GLOBAL_BUDGET = 850000;
const CAP_SMALL = 400000; // instances up to 2500 cells (the 15-30 and 40-50 tiers)
const CAP_LARGE = 150000; // the 60-70 tier

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let globalLeft = GLOBAL_BUDGET;
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const cap = puzzle.width * puzzle.height <= 2500 ? CAP_SMALL : CAP_LARGE;
  const { grid, work } = solvePuzzle(puzzle, Math.min(cap, globalLeft), PROBE_BELOW);
  globalLeft -= work;
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
