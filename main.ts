// Nonogram solver: exact line DP (automaton forward/backward reachability) +
// constraint propagation + probing + depth-first search.
//
// Determinism: the program never reads the clock or any random source. All
// budgets are counted in work units (line solves and search nodes), so two
// executions on the same set write byte-identical outputs.
//
// Scoring is all-or-nothing per instance: a grid earns its points only when
// it satisfies every clue. Any instance the search cannot finish inside its
// work budget is still answered with a correctly formatted grid (the partial
// grid left by propagation, unknown cells empty), so the entry always passes
// the format gate.
import { mkdirSync, readdirSync, readFileSync, renameSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// A single probe's propagation may spend at most this many line solves;
// past that the probe is judged unusable (its result is discarded, but the
// work it spent stays counted — probing never refunds the budget).
const PROBE_WORK_CAP = 800;

// Set-wide work pool (line solves) shared by all instances of a run, on top
// of each instance's own budget: the largest instances cannot be solved by
// this search inside any safe budget, so the pool stops them from burning
// the whole 60-second wall and starving nothing else — instances run
// smallest first (see the main loop), and anything left unspent rolls
// forward. Counted in work, never in time, so runs stay deterministic.
const SET_WORK_POOL = 480000;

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

// ---------------------------------------------------------------------------
// Line model. A line's placements are walks through an automaton whose state
// is (j, r): j blocks fully placed, and a current open run of r filled cells
// belonging to block j (0 <= r <= blocks[j]). nextE/nextF give the state after
// an empty/filled cell, or -1 when the move is impossible. A state is
// accepting when every block is placed: (k, 0), or (k-1, blocks[k-1]) when
// the last block runs to the end of the line.
// ---------------------------------------------------------------------------
function makeLine(cells, clue) {
  const k = clue.length;
  const off = new Int32Array(k + 1);
  for (let j = 0; j < k; j++) off[j + 1] = off[j] + clue[j] + 1;
  const S = off[k] + 1;
  const nextE = new Int32Array(S).fill(-1);
  const nextF = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let j = 0; j <= k; j++) {
    const maxR = j < k ? clue[j] : 0;
    for (let r = 0; r <= maxR; r++) {
      const s = off[j] + r;
      if (r === 0) nextE[s] = s; // stay in the gap before block j
      else if (r === clue[j]) nextE[s] = off[j + 1]; // block done, separator
      if (j < k && r < clue[j]) nextF[s] = s + 1;
    }
  }
  accept[off[k]] = 1;
  if (k > 0) accept[off[k - 1] + clue[k - 1]] = 1;
  return { cells, clue, k, S, nextE, nextF, accept };
}

class Solver {
  constructor(puzzle) {
    this.W = puzzle.width;
    this.H = puzzle.height;
    this.lines = [];
    // Rows first (ids 0..H-1), then columns (ids H..H+W-1).
    for (let y = 0; y < this.H; y++) {
      const cells = new Int32Array(this.W);
      for (let x = 0; x < this.W; x++) cells[x] = y * this.W + x;
      this.lines.push(makeLine(cells, puzzle.rows[y]));
    }
    for (let x = 0; x < this.W; x++) {
      const cells = new Int32Array(this.H);
      for (let y = 0; y < this.H; y++) cells[y] = y * this.W + x;
      this.lines.push(makeLine(cells, puzzle.cols[x]));
    }
    // cross[cell] = the two line ids through that cell.
    this.cross = new Int32Array(this.W * this.H * 2);
    for (let y = 0; y < this.H; y++)
      for (let x = 0; x < this.W; x++) {
        const c = y * this.W + x;
        this.cross[2 * c] = y;
        this.cross[2 * c + 1] = this.H + x;
      }
    let maxN = 0;
    let maxS = 0;
    for (const L of this.lines) {
      if (L.cells.length > maxN) maxN = L.cells.length;
      if (L.S > maxS) maxS = L.S;
    }
    this.F = new Uint8Array((maxN + 1) * maxS);
    this.B = new Uint8Array((maxN + 1) * maxS);
    this.maxS = maxS;
    // Ring buffer for the propagation queue. inQ guarantees a line is queued
    // at most once at any moment, so occupancy never exceeds the line count;
    // the head/tail counters wrap modulo the capacity (kept above the line
    // count so full and empty stay distinguishable).
    this.queue = new Int32Array(this.lines.length + 1);
    this.qCap = this.queue.length;
    this.inQ = new Uint8Array(this.lines.length);
    this.work = 0; // line solves performed
    this.nodes = 0; // search nodes expanded
    this.maxWork = Infinity;
    this.maxNodes = Infinity;
  }

  // Exact line deduction: with the forward/backward reachable states, a cell
  // is forced when only one of its two values appears in some complete walk.
  // Returns -1 on contradiction, else the number of cells newly set (their
  // indices are appended to `changed`).
  solveLine(L, grid, changed) {
    this.work++;
    const n = L.cells.length;
    const S = L.S;
    const F = this.F;
    const B = this.B;
    F.fill(0, 0, (n + 1) * S);
    F[0] = 1; // state (0,0) at offset off[0] = 0
    for (let i = 0; i < n; i++) {
      const cellVal = grid[L.cells[i]];
      const rowBase = i * S;
      const nextBase = (i + 1) * S;
      for (let s = 0; s < S; s++) {
        if (!F[rowBase + s]) continue;
        if (cellVal !== FILLED) {
          const t = L.nextE[s];
          if (t >= 0) F[nextBase + t] = 1;
        }
        if (cellVal !== EMPTY) {
          const t = L.nextF[s];
          if (t >= 0) F[nextBase + t] = 1;
        }
      }
    }
    const lastBase = n * S;
    let anyAccept = 0;
    for (let s = 0; s < S; s++) {
      B[lastBase + s] = L.accept[s];
      if (L.accept[s] && F[lastBase + s]) anyAccept = 1;
    }
    if (!anyAccept) return -1;
    for (let i = n - 1; i >= 0; i--) {
      const cellVal = grid[L.cells[i]];
      const rowBase = i * S;
      const nextBase = (i + 1) * S;
      for (let s = 0; s < S; s++) {
        let ok = 0;
        if (cellVal !== FILLED) {
          const t = L.nextE[s];
          if (t >= 0 && B[nextBase + t]) ok = 1;
        }
        if (!ok && cellVal !== EMPTY) {
          const t = L.nextF[s];
          if (t >= 0 && B[nextBase + t]) ok = 1;
        }
        B[rowBase + s] = ok;
      }
    }
    let set = 0;
    for (let i = 0; i < n; i++) {
      const idx = L.cells[i];
      if (grid[idx] !== UNKNOWN) continue;
      const rowBase = i * S;
      const nextBase = (i + 1) * S;
      let canE = 0;
      let canF = 0;
      for (let s = 0; s < S; s++) {
        if (!F[rowBase + s]) continue;
        if (!canE) {
          const t = L.nextE[s];
          if (t >= 0 && B[nextBase + t]) canE = 1;
        }
        if (!canF) {
          const t = L.nextF[s];
          if (t >= 0 && B[nextBase + t]) canF = 1;
        }
        if (canE && canF) break;
      }
      if (!canE && !canF) return -1;
      if (canE && !canF) {
        grid[idx] = EMPTY;
        changed.push(idx);
        set++;
      } else if (canF && !canE) {
        grid[idx] = FILLED;
        changed.push(idx);
        set++;
      }
    }
    return set;
  }

  // Propagate from a seed set of line ids (or all lines when seed is null).
  // Returns -1 on contradiction, -2 when the work spent passes workCap
  // (default: the instance budget), else 0. Mutates grid.
  propagate(grid, seed, workCap = this.maxWork) {
    const q = this.queue;
    const cap = this.qCap;
    const inQ = this.inQ;
    let head = 0;
    let tail = 0;
    inQ.fill(0);
    const push = (id) => {
      q[tail] = id;
      tail = (tail + 1) % cap;
      inQ[id] = 1;
    };
    if (seed === null) {
      for (let i = 0; i < this.lines.length; i++) push(i);
    } else {
      for (const id of seed) if (!inQ[id]) push(id);
    }
    const changed = [];
    while (head !== tail) {
      const id = q[head];
      head = (head + 1) % cap;
      inQ[id] = 0;
      changed.length = 0;
      const r = this.solveLine(this.lines[id], grid, changed);
      if (r < 0) return -1;
      for (const cell of changed) {
        const a = this.cross[2 * cell];
        const b = this.cross[2 * cell + 1];
        if (!inQ[a]) push(a);
        if (!inQ[b]) push(b);
      }
      if (this.work > workCap) return -2; // budget exhausted
    }
    return 0;
  }

  unknownCount(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // One probing round on `grid` (already propagated, no contradiction):
  // for each candidate cell, tentatively set each value on a copy and
  // propagate. A value that contradicts is impossible, so the cell takes the
  // other value on the real grid; cells set the same way by both probes are
  // forced too. Returns 1 when the real grid gained a cell, 0 when a round
  // changed nothing, -1 when the real grid itself contradicts.
  probeRound(grid, candidates, probeWorkCap) {
    let gained = 0;
    for (const cell of candidates) {
      if (grid[cell] !== UNKNOWN) continue;
      if (this.work > probeWorkCap) break;
      const results = [];
      let contradictionValue = 0;
      for (const v of [FILLED, EMPTY]) {
        const copy = grid.slice();
        copy[cell] = v;
        // Each probe gets its own sub-budget on top of the instance cap.
        // Work a probe spends is never rolled back: an over-budget probe is
        // simply unusable, so repeated probing on the hardest instances
        // cannot burn unbounded unaccounted work at the tail of a run.
        const cap = Math.min(this.maxWork, this.work + PROBE_WORK_CAP);
        const r = this.propagate(copy, [this.cross[2 * cell], this.cross[2 * cell + 1]], cap);
        if (r === -1) {
          contradictionValue = v;
          results.push(null);
        } else if (r === -2) {
          results.push(undefined); // probe over its sub-budget: unusable
        } else {
          results.push(copy);
        }
      }
      if (contradictionValue !== 0) {
        const forced = contradictionValue === FILLED ? EMPTY : FILLED;
        grid[cell] = forced;
        const r = this.propagate(grid, [this.cross[2 * cell], this.cross[2 * cell + 1]]);
        if (r < 0) return -1;
        gained = 1;
      } else if (results[0] && results[1]) {
        // Common deductions of both probes hold on the real grid.
        const a = results[0];
        const b = results[1];
        const seeds = [];
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && a[i] !== UNKNOWN && a[i] === b[i]) {
            grid[i] = a[i];
            seeds.push(this.cross[2 * i], this.cross[2 * i + 1]);
          }
        }
        if (seeds.length) {
          const r = this.propagate(grid, seeds);
          if (r < 0) return -1;
          gained = 1;
        }
      }
    }
    return gained;
  }

  // Frontier cells: unknown cells sharing a row or column with a known cell,
  // in index order (deterministic). Capped for probing.
  frontier(grid, cap) {
    const out = [];
    const W = this.W;
    for (let i = 0; i < grid.length && out.length < cap; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const x = i % W;
      const y = (i / W) | 0;
      let near = false;
      if (x > 0 && grid[i - 1] !== UNKNOWN) near = true;
      else if (x < W - 1 && grid[i + 1] !== UNKNOWN) near = true;
      else if (y > 0 && grid[i - W] !== UNKNOWN) near = true;
      else if (y < this.H - 1 && grid[i + W] !== UNKNOWN) near = true;
      if (near) out.push(i);
    }
    return out;
  }

  // Improve a propagated grid with probing rounds. Returns the grid, or null
  // on contradiction.
  improve(grid) {
    for (let round = 0; round < 8; round++) {
      if (this.unknownCount(grid) === 0) return grid;
      const cand = this.frontier(grid, 200);
      if (cand.length === 0) return grid;
      const r = this.probeRound(grid, cand, this.work + 12000);
      if (r < 0) return null;
      if (r === 0) return grid;
      if (this.work > this.maxWork) return grid;
    }
    return grid;
  }

  chooseCell(grid) {
    // Most constrained unknown cell: minimise the unknowns left in its row
    // plus its column; ties go to the lowest index.
    const W = this.W;
    const H = this.H;
    const rowU = new Int32Array(H);
    const colU = new Int32Array(W);
    for (let y = 0; y < H; y++)
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          rowU[y]++;
          colU[x]++;
        }
      }
    let best = -1;
    let bestScore = Infinity;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const s = rowU[(i / W) | 0] + colU[i % W];
      if (s < bestScore) {
        bestScore = s;
        best = i;
      }
    }
    return best;
  }

  dfs(grid) {
    // grid: propagated, consistent, has unknowns.
    if (this.nodes > this.maxNodes || this.work > this.maxWork) return null;
    const cell = this.chooseCell(grid);
    if (cell < 0) return grid;
    for (const v of this.valueOrder) {
      const copy = grid.slice();
      copy[cell] = v;
      this.nodes++;
      const r = this.propagate(copy, [this.cross[2 * cell], this.cross[2 * cell + 1]]);
      if (r === -1) continue;
      if (r === -2) return null;
      if (this.unknownCount(copy) === 0) return copy;
      const improved = this.improve(copy);
      if (improved === null) continue;
      if (this.unknownCount(improved) === 0) return improved;
      const solved = this.dfs(improved);
      if (solved) return solved;
      if (this.nodes > this.maxNodes || this.work > this.maxWork) return null;
    }
    return null;
  }

  solve(puzzle) {
    const totalFilled = puzzle.rows.flat().reduce((a, b) => a + b, 0);
    const density = totalFilled / (this.W * this.H);
    this.valueOrder = density >= 0.5 ? [FILLED, EMPTY] : [EMPTY, FILLED];
    const grid = new Int8Array(this.W * this.H);
    const r = this.propagate(grid, null);
    const partial = grid.slice(); // fallback answer if the search runs dry
    if (r === -1) return { grid: partial, solved: false };
    if (this.unknownCount(grid) === 0) return { grid, solved: true };
    const improved = this.improve(grid);
    if (improved === null) return { grid: partial, solved: false };
    if (this.unknownCount(improved) === 0) return { grid: improved, solved: true };
    const solved = this.dfs(improved);
    if (solved) return { grid: solved, solved: true };
    return { grid: partial, solved: false };
  }
}

function gridText(puzzle, grid) {
  const rows = [];
  for (let y = 0; y < puzzle.height; y++) {
    let s = '';
    for (let x = 0; x < puzzle.width; x++) {
      s += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    }
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let poolLeft = SET_WORK_POOL;
// Parse every instance first, then run smallest first (cell count, ties by
// id): the bankable instances are solved and written out before the largest
// ones start spending from the shared pool, so even a set whose large
// instances burn their whole budgets cannot strand a solvable one behind
// them. Each solution is written the moment its instance finishes.
const jobs = readdirSync(I)
  .sort()
  .map((id) => {
    const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    return { id, puzzle, cells: puzzle.width * puzzle.height };
  });
jobs.sort((a, b) => a.cells - b.cells || (a.id < b.id ? -1 : 1));
for (const { id, puzzle, cells } of jobs) {
  let grid;
  try {
    const solver = new Solver(puzzle);
    // Work budgets, counted in line solves / search nodes (never the clock).
    // The per-instance budget covers every instance this search can actually
    // solve; the set-wide pool caps the total so the largest instances,
    // which it cannot solve, are abandoned early enough to keep the whole
    // set far inside the 60-second wall.
    let workCap = 100000 + 10 * cells;
    let nodeCap = 20000 + cells * 4;
    if (cells >= 3000) {
      // Largest tier (the 60-70 instances): ten approaches on the practice
      // set proved this search cannot finish them inside any safe budget,
      // so their probing/DFS allowance is cut to about a fifth. Plain line
      // propagation is untouched by the cut — it runs to completion far
      // below this cap — so an occasionally easy large instance in a fresh
      // set can still be picked up by propagation and light search.
      workCap = Math.round(workCap * 0.2);
      nodeCap = Math.round(nodeCap * 0.2);
    }
    solver.maxWork = Math.min(workCap, Math.max(poolLeft, 20000));
    solver.maxNodes = nodeCap;
    grid = solver.solve(puzzle).grid;
    poolLeft -= solver.work;
  } catch {
    grid = new Int8Array(puzzle.width * puzzle.height); // all unknown -> '.'
  }
  mkdirSync(join(O, id), { recursive: true });
  // Atomic publish: write a temp file, then rename it over the answer path,
  // so a solution.txt on disk is always a complete one.
  const tmp = join(O, id, 'solution.txt.tmp');
  writeFileSync(tmp, gridText(puzzle, grid));
  renameSync(tmp, join(O, id, 'solution.txt'));
}
