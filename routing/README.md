# Routing and order calculations

These Lean proofs check parts of the general construction in *Cubic hypohamiltonian graphs of prescribed girth*. They use Lean 4.24.0 and mathlib v4.24.0. The separate finite graph checks use their own instructions.

## Replay

From this directory with Lean installed via elan, run

```sh
lake update
lake exe cache get
lake env python3 replay.py
```

With an existing checkout of the pinned mathlib on LEAN_PATH, run `python3 replay.py` directly. The runner compiles all seven local modules in a fresh temporary directory and checks each listed axiom report. The included audit.txt records a run against the pinned mathlib. No numerical sampling or native decision procedure is used in these proofs.

## What is proved

* `Switch.lean` derives the number of valid swaps from the sizes of two balls and safety of distant swaps. It proves the conditional exposure estimate (1), forwards and backwards, by counting marked permutations.
* `Tuple.lean` proves (2) for ordered tuples of distinct indices of length at most three. The exceptional event is counted separately. The permutation on labels may depend on the input tuple. The theorem `bothSigns` treats both directions of the shift.
* `Potential.lean` proves growth across the cut, contraction by 5/6 and simultaneous reachability by summing the potentials. Choices can depend on the full history.
* `Bridge.lean` connects these results. In `Cubic.route`, a matching acts coordinatewise, followed by one of two permutations on ordered tuples. One sequence of exactly ⌈60 ln m⌉ legal matchings suffices for every specified input. The initial layer gives the extra layer in the paper.
* `Orders.lean` proves `CubicOrders.parameters` for every even n ≥ 2⁶⁴ under the stated logarithmic upper bound on g. It verifies the strip lengths and exact order using widths M+a, M, M, M+b and lengths T, T, T, T+1 for each choice of zero, one or two added vertex pairs. The threshold is sufficient for this arithmetic.
* `Ends.lean` contracts the four paths in the case where V is universal. For every actual permutation of the four paths, one of the two initial cuts and a choice of one of the two final pairings give a connected circuit. Connectivity is tested by constancy of every two-colouring preserved along joins.
* `Selections.lean` checks 20 contracted deletion cases using explicit edge selections. These comprise twelve tree vertices and two possible deleted colours in each of four pieces. The tests count degrees at tree vertices and incidences by colour at pieces, then traverse the selected edges from D₀ to check connectivity. Lifting these selections to paths inside actual pieces is a written argument.

## Boundary of the proof

For the application of `route`, a state consists of a valid partial strip and its reachable sets. A next layer may always be appended, so this state model needs no terminal state. The input count is at most 3m³. The layer cuts must act as permutations with the relative shift in the manuscript, and the reachable sets must start nonempty and update by taking the union of the two images. Each state must admit a nonempty matching family with the stated swap property. These graph facts, the ball-size and distance arguments, completion of the ring, vertex-deletion paths, assembly and exact girth remain arguments in the paper. The general graph existence theorem has no end-to-end Lean proof here.
