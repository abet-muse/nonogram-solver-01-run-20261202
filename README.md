[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/abet-muse/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/abet-muse/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
# Nonogram Solver — Build the best nonogram solver

Entry for the make.fun bounty
[Build the best nonogram solver](https://make.fun/bounty/nonogram-solver-01-run-20261202).

A single-file solver (`main.ts`, Node 22, no dependencies) for nonogram
(paint-by-numbers) puzzles. It reads every `/input/<id>/puzzle.txt` and
writes `/output/<id>/solution.txt` in the stated format.

How it solves:

- **Exact line solving.** Each row and column is modelled as an automaton
  over its clue blocks; forward/backward reachability gives, for every cell,
  the values that appear in some complete placement of the line — so a cell
  is deduced exactly when one value survives.
- **Propagation.** Deductions feed a queue of affected rows and columns
  until a fixed point or a contradiction.
- **Probing.** Frontier cells are tentatively set both ways on copies; a
  value that contradicts is impossible, and deductions common to both
  probes hold for real.
- **Search.** Depth-first branching on the most constrained unknown cell,
  with propagation and probing at every node.

Determinism: the program never reads the clock or any random source. All
budgets are counted in work units (line solves and search nodes), scaled by
puzzle size, so two executions on the same set write byte-identical output.
An instance the search cannot finish inside its budget is still answered
with a correctly formatted grid (the partial grid left by propagation,
unknown cells empty).
