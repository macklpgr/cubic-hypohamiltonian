# Lean proof of the 124-vertex graph

Run from the lab root with Lean 4.24.0 on PATH, or set LEAN to its absolute executable path.

    python3 -B formal/replay.py

Only the Lean standard library and Python 3 are needed. The runner regenerates the three data-dependent source files in memory, compares them byte for byte with the supplied versions, then compiles the six modules from source in an empty temporary directory. It checks all printed axiom lists. The run record is audit.txt. No native decision procedure is used.

The final statement is Eight.hypohamiltonian124 in ../cert/Bridge.lean. The vertex set is the natural numbers below 124. A Hamiltonian cycle is a vertex list whose successive pairs and closing pair are adjacent and whose entries permute the vertex set. Both the intact and deleted statements use this definition, with the relevant vertex removed from the required list in the latter case.

* ../cert/Projection.lean proves the necessary balance, degree and cut conditions from a connected spanning selection of degree two.
* ../cert/Seed20.lean derives a contradiction from those conditions on the split 20-vertex pattern. The choices of binary splits and cuts are untrusted. Lean checks the resulting proof.
* ../cert/Actual.lean applies the result to the exact list of 186 edges, oriented for grouping by projected labels.
* Eight.lean checks a separate adjacency representation directly. Every vertex has three distinct neighbours, the lists are symmetric and loopless, and all neighbours lie in range. The proof exhibits a simple octagon and excludes every nonbacktracking return of length at most seven. The statement uses `Returns` after the first edge with a budget of six more steps. It checks all 124 cyclic lists for vertex deletions. A bit mask and length test is proved to imply the permutation condition.
* Combine.lean checks equality up to permutation of all neighbour lists with those from the oriented edges. Eight.verified124 combines these results with the impossibility of a connected spanning degree-two edge subset.
* ../cert/Bridge.lean proves that any closed permutation would supply exactly such an edge subset. The new `Eight.cycleLower` also proves that every duplicate-free closed list of at least three in-range vertices has length at least eight. For a shorter list, following the remaining vertices and closing edge gives a nonbacktracking return within the six-step budget. The final theorem includes both formulations.

The representation uses lists, independent of Mathlib's graph API. The theorem concerns this particular finite graph. The [family proofs](../Infinite/README.md) reuse the projection and obstruction and establish both infinite results on cyclic vertex lists. The finite and family replays use separate build directories, since they have different modules named `Bridge`.
