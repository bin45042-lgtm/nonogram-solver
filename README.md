# Nonogram solver (make.fun nonogram-solver-01)

`node main.ts` reads /input/<id>/puzzle.txt and writes /output/<id>/solution.txt.

1. Exact line solving (DP with arrangement counts) to a fixed point.
2. Belief-propagation decimation (`bp.mjs`): rows and columns exchange soft fill probabilities through a
   weighted DP over each clue's automaton; the cells both directions agree on most are fixed in batches,
   with exact line solving after each batch. This finishes most large random puzzles in a few seconds.
3. Where decimation stalls, a built-in CDCL SAT solver (`sat.mjs`: watched literals, VSIDS, 1-UIP learning,
   Glucose-style restarts) finishes from its partial grids, latest first, backing off to earlier snapshots
   when one proves unsatisfiable.
4. A full SAT search over the block-start CNF encoding for anything still open.

Work is budgeted in line DPs and propagations, never by the clock, so both executions write identical files.
Every instance gets a valid placeholder grid first, so nothing is ever unanswered.

Practice set (kit): 10/10 solved in about 9 s locally. On 16 fresh sets drawn with the kit's generator
(160 puzzles): 146 solved (9.1 per set), slowest set about 18 s; the house line-guess 1.0.0 solves 2/10.
