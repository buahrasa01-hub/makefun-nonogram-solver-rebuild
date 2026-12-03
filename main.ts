const fs = require('node:fs');
const path = require('node:path');

const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
const startedAt = Date.now();
const deadline = startedAt + 54000;
const automata = new Map();

function parseClue(line) {
  const value = line.trim();
  return !value || value === '0' ? [] : value.split(/\s+/).map(Number);
}

function getAutomaton(clue) {
  const key = clue.join(',');
  if (automata.has(key)) return automata.get(key);
  const boundary = new Int32Array(clue.length + 1);
  const runs = clue.map((length) => new Int32Array(length + 1));
  let count = 0;
  for (let block = 0; block <= clue.length; block++) {
    boundary[block] = count++;
    if (block < clue.length) for (let k = 1; k <= clue[block]; k++) runs[block][k] = count++;
  }
  const empty = new Int32Array(count).fill(-1);
  const filled = new Int32Array(count).fill(-1);
  for (let block = 0; block <= clue.length; block++) {
    const state = boundary[block];
    empty[state] = state;
    if (block < clue.length) filled[state] = runs[block][1];
    if (block < clue.length) {
      for (let k = 1; k <= clue[block]; k++) {
        const runState = runs[block][k];
        if (k < clue[block]) filled[runState] = runs[block][k + 1];
        else empty[runState] = boundary[block + 1];
      }
    }
  }
  const accept = new Uint8Array(count);
  accept[boundary[clue.length]] = 1;
  if (clue.length) accept[runs[clue.length - 1][clue[clue.length - 1]]] = 1;
  const result = { count, empty, filled, accept };
  automata.set(key, result);
  return result;
}

function exactLine(auto, length, grid, indices, allowed) {
  const states = auto.count;
  const stride = states;
  const reachable = new Uint8Array((length + 1) * stride);
  const viable = new Uint8Array((length + 1) * stride);
  reachable[0] = 1;
  for (let position = 0; position < length; position++) {
    const current = position * stride;
    const next = current + stride;
    const cell = grid[indices[position]];
    for (let state = 0; state < states; state++) {
      if (!reachable[current + state]) continue;
      if (cell !== 1 && auto.empty[state] >= 0) reachable[next + auto.empty[state]] = 1;
      if (cell !== 0 && auto.filled[state] >= 0) reachable[next + auto.filled[state]] = 1;
    }
  }
  let possible = false;
  for (let state = 0; state < states; state++) {
    if (auto.accept[state] && reachable[length * stride + state]) {
      possible = true;
      break;
    }
  }
  if (!possible) return false;
  for (let state = 0; state < states; state++) viable[length * stride + state] = auto.accept[state];
  for (let position = length - 1; position >= 0; position--) {
    const current = position * stride;
    const next = current + stride;
    const cell = grid[indices[position]];
    for (let state = 0; state < states; state++) {
      if (cell !== 1 && auto.empty[state] >= 0 && viable[next + auto.empty[state]]) viable[current + state] = 1;
      if (cell !== 0 && auto.filled[state] >= 0 && viable[next + auto.filled[state]]) viable[current + state] = 1;
    }
  }
  for (let position = 0; position < length; position++) {
    const current = position * stride;
    const next = current + stride;
    const cell = grid[indices[position]];
    let mask = 0;
    for (let state = 0; state < states; state++) {
      if (!reachable[current + state]) continue;
      const emptyState = auto.empty[state];
      const filledState = auto.filled[state];
      if (cell !== 1 && emptyState >= 0 && viable[next + emptyState]) mask |= 1;
      if (cell !== 0 && filledState >= 0 && viable[next + filledState]) mask |= 2;
    }
    allowed[position] = mask;
    if (!mask) return false;
  }
  return true;
}

function propagate(grid, puzzle, seedLines) {
  const { width, height, rows, columns } = puzzle;
  if (!puzzle.lineIndices) {
    puzzle.lineIndices = {
      rows: rows.map((_, row) => Int32Array.from({ length: width }, (_, column) => row * width + column)),
      columns: columns.map((_, column) => Int32Array.from({ length: height }, (_, row) => row * width + column)),
    };
  }
  const { rows: rowIndices, columns: colIndices } = puzzle.lineIndices;
  const rowQueue = new Uint8Array(height);
  const colQueue = new Uint8Array(width);
  const queue = [];
  if (seedLines === undefined) {
    for (let row = 0; row < height; row++) { rowQueue[row] = 1; queue.push(row); }
    for (let column = 0; column < width; column++) { colQueue[column] = 1; queue.push(height + column); }
  } else {
    for (const item of seedLines) {
      if (item < height) {
        if (!rowQueue[item]) { rowQueue[item] = 1; queue.push(item); }
      } else {
        const column = item - height;
        if (!colQueue[column]) { colQueue[column] = 1; queue.push(item); }
      }
    }
  }
  const allowed = new Uint8Array(Math.max(width, height));
  for (let cursor = 0; cursor < queue.length; cursor++) {
    const item = queue[cursor];
    const isRow = item < height;
    const line = isRow ? item : item - height;
    if (isRow) rowQueue[line] = 0;
    else colQueue[line] = 0;
    const indices = isRow ? rowIndices[line] : colIndices[line];
    const auto = getAutomaton(isRow ? rows[line] : columns[line]);
    if (!exactLine(auto, indices.length, grid, indices, allowed)) return false;
    for (let position = 0; position < indices.length; position++) {
      const index = indices[position];
      if (grid[index] >= 0 || allowed[position] === 3) continue;
      grid[index] = allowed[position] === 2 ? 1 : 0;
      const row = Math.floor(index / width);
      const column = index % width;
      if (isRow) {
        if (!colQueue[column]) { colQueue[column] = 1; queue.push(height + column); }
      } else if (!rowQueue[row]) { rowQueue[row] = 1; queue.push(row); }
    }
  }
  return true;
}

let forwardScratch = new Float64Array(0);
let backwardScratch = new Float64Array(0);
function ensureScratch(size) {
  if (forwardScratch.length < size) forwardScratch = new Float64Array(size);
  if (backwardScratch.length < size) backwardScratch = new Float64Array(size);
}

function lineMarginal(auto, length, wf, we, out) {
  const states = auto.count;
  const size = (length + 1) * states;
  ensureScratch(size);
  const forward = forwardScratch;
  const backward = backwardScratch;
  forward.fill(0, 0, size);
  backward.fill(0, 0, size);
  forward[0] = 1;
  for (let position = 0; position < length; position++) {
    const here = position * states;
    const next = here + states;
    let total = 0;
    for (let state = 0; state < states; state++) {
      const value = forward[here + state];
      if (!value) continue;
      const e = auto.empty[state];
      const f = auto.filled[state];
      if (e >= 0) forward[next + e] += value * we[position];
      if (f >= 0) forward[next + f] += value * wf[position];
    }
    for (let state = 0; state < states; state++) total += forward[next + state];
    if (!(total > 0) || !Number.isFinite(total)) return false;
    for (let state = 0; state < states; state++) forward[next + state] /= total;
  }
  const end = length * states;
  let accepts = 0;
  for (let state = 0; state < states; state++) {
    backward[end + state] = auto.accept[state];
    accepts += auto.accept[state];
  }
  if (!accepts) return false;
  for (let position = length - 1; position >= 0; position--) {
    const here = position * states;
    const next = here + states;
    let total = 0;
    for (let state = 0; state < states; state++) {
      const e = auto.empty[state];
      const f = auto.filled[state];
      let value = 0;
      if (e >= 0) value += we[position] * backward[next + e];
      if (f >= 0) value += wf[position] * backward[next + f];
      backward[here + state] = value;
      total += value;
    }
    if (!(total > 0) || !Number.isFinite(total)) return false;
    for (let state = 0; state < states; state++) backward[here + state] /= total;
  }
  for (let position = 0; position < length; position++) {
    const here = position * states;
    const next = here + states;
    let emptyMass = 0;
    let filledMass = 0;
    for (let state = 0; state < states; state++) {
      const prefix = forward[here + state];
      if (!prefix) continue;
      const e = auto.empty[state];
      const f = auto.filled[state];
      if (e >= 0) emptyMass += prefix * we[position] * backward[next + e];
      if (f >= 0) filledMass += prefix * wf[position] * backward[next + f];
    }
    const total = emptyMass + filledMass;
    if (!(total > 0) || !Number.isFinite(total)) return false;
    out[position] = filledMass / total;
  }
  return true;
}

function sigmoid(value) {
  if (value >= 0) return 1 / (1 + Math.exp(-value));
  const exp = Math.exp(value);
  return exp / (1 + exp);
}

function logit(probability) {
  const bounded = Math.max(1e-12, Math.min(1 - 1e-12, probability));
  return Math.log(bounded / (1 - bounded));
}

function verified(grid, puzzle) {
  const { width, height, rows, columns } = puzzle;
  function matches(length, indexAt, clue) {
    const actual = [];
    let run = 0;
    for (let position = 0; position < length; position++) {
      if (grid[indexAt(position)] === 1) run++;
      else if (run) { actual.push(run); run = 0; }
    }
    if (run) actual.push(run);
    return actual.length === clue.length && actual.every((value, index) => value === clue[index]);
  }
  for (let row = 0; row < height; row++) if (!matches(width, (column) => row * width + column, rows[row])) return false;
  for (let column = 0; column < width; column++) if (!matches(height, (row) => row * width + column, columns[column])) return false;
  return true;
}

function runBP(puzzle, grid, rowMsg, colMsg, priorLogit, damp, iterations, belief, endAt) {
  const { width, height, rows, columns } = puzzle;
  const wf = new Float64Array(Math.max(width, height));
  const we = new Float64Array(Math.max(width, height));
  const marginal = new Float64Array(Math.max(width, height));
  for (let iteration = 0; iteration < iterations; iteration++) {
    if (Date.now() >= endAt || Date.now() >= deadline) return false;
    for (let row = 0; row < height; row++) {
      if (Date.now() >= endAt || Date.now() >= deadline) return false;
      const offset = row * width;
      for (let column = 0; column < width; column++) {
        const index = offset + column;
        if (grid[index] >= 0) { wf[column] = grid[index]; we[column] = 1 - grid[index]; }
        else { wf[column] = sigmoid(priorLogit + colMsg[index]); we[column] = 1 - wf[column]; }
      }
      if (!lineMarginal(getAutomaton(rows[row]), width, wf, we, marginal)) return false;
      for (let column = 0; column < width; column++) {
        const index = offset + column;
        if (grid[index] < 0) {
          const target = Math.max(-30, Math.min(30, logit(marginal[column]) - logit(wf[column])));
          rowMsg[index] += damp * (target - rowMsg[index]);
        }
      }
    }
    for (let column = 0; column < width; column++) {
      if (Date.now() >= endAt || Date.now() >= deadline) return false;
      for (let row = 0; row < height; row++) {
        const index = row * width + column;
        if (grid[index] >= 0) { wf[row] = grid[index]; we[row] = 1 - grid[index]; }
        else { wf[row] = sigmoid(priorLogit + rowMsg[index]); we[row] = 1 - wf[row]; }
      }
      if (!lineMarginal(getAutomaton(columns[column]), height, wf, we, marginal)) return false;
      for (let row = 0; row < height; row++) {
        const index = row * width + column;
        if (grid[index] < 0) {
          const target = Math.max(-30, Math.min(30, logit(marginal[row]) - logit(wf[row])));
          colMsg[index] += damp * (target - colMsg[index]);
        }
      }
    }
  }
  for (let index = 0; index < grid.length; index++) {
    belief[index] = grid[index] >= 0 ? grid[index] : sigmoid(priorLogit + rowMsg[index] + colMsg[index]);
  }
  return true;
}

function roundedGrid(grid, belief) {
  const result = new Int8Array(grid.length);
  for (let index = 0; index < grid.length; index++) result[index] = grid[index] >= 0 ? grid[index] : (belief[index] >= 0.5 ? 1 : 0);
  return result;
}

function guidedDfs(puzzle, startGrid, belief, endAt) {
  const { width, height } = puzzle;
  const order = Array.from({ length: startGrid.length }, (_, index) => index);
  order.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
  let visited = 0;
  let stopped = false;
  function search(grid) {
    if (++visited > 3000 || Date.now() >= endAt || Date.now() >= deadline) { stopped = true; return null; }
    let branch = -1;
    for (const index of order) if (grid[index] < 0) { branch = index; break; }
    if (branch < 0) return verified(grid, puzzle) ? grid : null;
    const preferred = belief[branch] >= 0.5 ? 1 : 0;
    for (const value of [preferred, 1 - preferred]) {
      if (Date.now() >= endAt || Date.now() >= deadline) { stopped = true; return null; }
      const child = grid.slice();
      child[branch] = value;
      const row = Math.floor(branch / width);
      const column = branch % width;
      if (propagate(child, puzzle, [row, height + column])) {
        const answer = search(child);
        if (answer) return answer;
      }
      if (stopped) return null;
    }
    return null;
  }
  const root = startGrid.slice();
  if (!propagate(root, puzzle)) return null;
  return search(root);
}

let seed = 0x6d2b79f5;
function nextSeed() {
  seed = (Math.imul(seed, 1103515245) + 12345) >>> 0;
  return seed || 1;
}

function xorshift(state) {
  let value = state >>> 0;
  if (!value) value = 1;
  return function random() {
    value ^= value << 13;
    value ^= value >>> 17;
    value ^= value << 5;
    return (value >>> 0) / 0x100000000;
  };
}

function solveAttempt(puzzle, attempt, best, attemptEnd) {
  const { width, height, rows } = puzzle;
  const size = width * height;
  const grid = new Int8Array(size).fill(-1);
  const rowMsg = new Float64Array(size);
  const colMsg = new Float64Array(size);
  const belief = new Float64Array(size);
  let filledTotal = 0;
  for (const clue of rows) for (const length of clue) filledTotal += length;
  const prior = Math.max(0.001, Math.min(0.999, filledTotal / size));
  const priorLogit = logit(prior);
  belief.fill(prior);
  function remember() {
    let known = 0;
    for (const value of grid) if (value >= 0) known++;
    if (known < best.known) return;
    const candidate = roundedGrid(grid, belief);
    if (known > best.known || best.grid === null) {
      best.known = known;
      best.grid = candidate;
    }
  }
  if (!propagate(grid, puzzle)) return null;
  const odd = attempt % 2 === 1;
  if (attempt > 1) {
    const amplitude = 0.4 + ((attempt * 37) % 10) * 0.18;
    const random = xorshift(nextSeed());
    for (let index = 0; index < size; index++) {
      rowMsg[index] = (random() - 0.5) * amplitude;
      colMsg[index] = (random() - 0.5) * amplitude;
    }
  }
  if (odd) {
    const iterations = attempt === 1 ? 30 : 18;
    const damping = attempt === 1 ? 0.5 : [0.5, 0.4, 0.6, 0.45, 0.55, 0.35][((attempt - 3) / 2) % 6];
    if (!runBP(puzzle, grid, rowMsg, colMsg, priorLogit, damping, iterations, belief, attemptEnd)) return null;
    remember();
  } else {
    const fractions = [0.02, 0.01, 0.03, 0.008];
    const fraction = fractions[(attempt / 2 - 1) % fractions.length];
    const damping = [0.5, 0.4, 0.6, 0.45, 0.55, 0.35][(attempt / 2 - 1) % 6];
    while (Date.now() < attemptEnd && Date.now() < deadline) {
      if (!runBP(puzzle, grid, rowMsg, colMsg, priorLogit, damping, 7, belief, attemptEnd)) break;
      remember();
      let unknown = 0;
      const ranked = [];
      for (let index = 0; index < size; index++) {
        if (grid[index] < 0) { unknown++; ranked.push(index); }
      }
      if (unknown < 350) break;
      ranked.sort((a, b) => Math.abs(belief[b] - 0.5) - Math.abs(belief[a] - 0.5) || a - b);
      const count = Math.max(1, Math.floor(unknown * fraction));
      const touchedLines = [];
      for (let position = 0; position < Math.min(count, ranked.length); position++) {
        const index = ranked[position];
        grid[index] = belief[index] >= 0.5 ? 1 : 0;
        const row = Math.floor(index / width);
        const column = index % width;
        touchedLines.push(row, height + column);
      }
      if (!propagate(grid, puzzle, touchedLines)) return null;
      remember();
    }
  }
  for (let index = 0; index < size; index++) if (grid[index] >= 0) belief[index] = grid[index];
  const rounded = roundedGrid(grid, belief);
  if (verified(rounded, puzzle)) return rounded;
  if (Date.now() < attemptEnd && Date.now() < deadline) {
    const answer = guidedDfs(puzzle, grid, belief, attemptEnd);
    if (answer && verified(answer, puzzle)) return answer;
  }
  remember();
  return null;
}

function readPuzzle(id) {
  const lines = fs.readFileSync(path.join(inputDir, id, 'puzzle.txt'), 'utf8').trim().split(/\r?\n/);
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  if (!Number.isInteger(width) || !Number.isInteger(height) || width < 1 || height < 1) throw new Error(`Invalid dimensions for ${id}`);
  const rows = lines.slice(1, 1 + height).map(parseClue);
  const columns = lines.slice(1 + height, 1 + height + width).map(parseClue);
  if (rows.length !== height || columns.length !== width) throw new Error(`Incomplete clues for ${id}`);
  return { id, width, height, rows, columns };
}

function writeSolution(puzzle, grid) {
  const lines = [];
  for (let row = 0; row < puzzle.height; row++) {
    let line = '';
    for (let column = 0; column < puzzle.width; column++) line += grid[row * puzzle.width + column] === 1 ? '#' : '.';
    lines.push(line);
  }
  const directory = path.join(outputDir, puzzle.id);
  fs.mkdirSync(directory, { recursive: true });
  fs.writeFileSync(path.join(directory, 'solution.txt'), `${lines.join('\n')}\n`);
}

function reserveFor(puzzle) {
  const area = puzzle.width * puzzle.height;
  return area > 3000 ? 6000 : area > 1500 ? 1500 : 400;
}

function attemptSlice(puzzle) {
  const area = puzzle.width * puzzle.height;
  return area > 3000 ? 2600 : area > 1500 ? 1500 : 700;
}

function main() {
  fs.mkdirSync(outputDir, { recursive: true });
  let ids = [];
  try {
    ids = fs.readdirSync(inputDir).filter((name) => /^i\d{3}$/.test(name) && fs.statSync(path.join(inputDir, name)).isDirectory());
  } catch (error) {
    if (error.code !== 'ENOENT') throw error;
  }
  const puzzles = ids.map(readPuzzle).sort((a, b) => a.width * a.height - b.width * b.height || a.id.localeCompare(b.id));
  const bestById = new Map();
  const usedById = new Map();
  const solved = new Set();
  const exhausted = new Set();
  for (const puzzle of puzzles) {
    bestById.set(puzzle.id, { known: -1, grid: new Int8Array(puzzle.width * puzzle.height) });
    usedById.set(puzzle.id, 0);
  }
  for (let index = 0; index < puzzles.length && Date.now() < deadline; index++) {
    const puzzle = puzzles[index];
    const reserved = puzzles.slice(index + 1).reduce((sum, next) => sum + reserveFor(next), 0);
    const slotEnd = Math.min(deadline, Math.max(Date.now(), deadline - reserved));
    const best = bestById.get(puzzle.id);
    while (!solved.has(puzzle.id) && Date.now() < slotEnd && Date.now() < deadline) {
      const attempt = usedById.get(puzzle.id) + 1;
      usedById.set(puzzle.id, attempt);
      if (attempt > 80) { exhausted.add(puzzle.id); break; }
      const end = Math.min(slotEnd, deadline, Date.now() + attemptSlice(puzzle));
      const answer = solveAttempt(puzzle, attempt, best, end);
      if (answer && verified(answer, puzzle)) { best.grid = answer; best.known = answer.length; solved.add(puzzle.id); }
    }
  }
  while (Date.now() < deadline) {
    let didWork = false;
    for (const puzzle of puzzles) {
      if (Date.now() >= deadline) break;
      if (solved.has(puzzle.id) || exhausted.has(puzzle.id)) continue;
      didWork = true;
      const attempt = usedById.get(puzzle.id) + 1;
      usedById.set(puzzle.id, attempt);
      if (attempt > 80) { exhausted.add(puzzle.id); continue; }
      const end = Math.min(deadline, Date.now() + attemptSlice(puzzle));
      const answer = solveAttempt(puzzle, attempt, bestById.get(puzzle.id), end);
      if (answer && verified(answer, puzzle)) {
        const best = bestById.get(puzzle.id);
        best.grid = answer;
        best.known = answer.length;
        solved.add(puzzle.id);
      }
    }
    if (!didWork) break;
  }
  for (const puzzle of puzzles) writeSolution(puzzle, bestById.get(puzzle.id).grid);
}

main();
