# Cubic hypohamiltonian graphs of prescribed girth

Preprint v1, 19 December 2026 · [Manuscript](output/pdf/cubic.pdf) · [Source and proof files](https://github.com/macklpgr/cubic-hypohamiltonian/releases/tag/v1)

## The witness

[This graph](search/q124.edges) is simple and cubic with **124 vertices, 186 edges and girth eight**. One shortest cycle is 28–25–31–13–32–18–29–12–28. Vertex numbers start at zero. Row v of [the cycle file](search/q124.cycles) gives a Hamiltonian cycle after deleting v. The [labels](search/q124.labels) encode the obstruction.

Run from this directory with Python 3 and its standard library.

```sh
python3 -B cert/verify.py search/q124.edges search/q124.cycles 8 search/q124.labels
```

The [standalone verifier](cert/verify.py) checks simplicity, degrees and all 124 cycles, including their closing edges. Suppressing each edge and finding a shortest path between its endpoints rules out every shorter cycle. Balance in four bipartite pieces would project any spanning cycle to one of 36 spanning degree-two subgraphs of a 20-vertex graph. All 36 stay disconnected when the four pairs are merged. Section 1 also gives a direct parity proof.

## Families

* Section 2 gives girth eight at every even order from 124 onwards. To produce a graph, labels and cycles in a new directory, run `python3 -B core/family.py 202 result202`. The generator uses its own numbering. The archived 124-vertex files are the ones used in Lean.
* Sections 3–5 give every integer girth from 4 to log₂ n − log₂ log₂ n − 24 for each even n ≥ 2⁶⁴. In particular, girth is unbounded. The proof uses existence of simultaneous path routings. The generator above covers girth eight.
* The bound 124 is sharp within the four-piece assembly. Global minimality and priority are unclaimed. The construction has cyclic four-edge cuts and leaves cyclic connectivity seven open.

## Replay and scope

* `python3 -B verify.py` runs the [recorded checks](verification.txt) including the 180-vertex precursor, known examples, tampering tests, 152 local covers, 256 base assemblies and complete certificates at 28 generated orders. See [search notes](search/README.md) and [certificate details](cert/README.md).
* `python3 -B formal/replay.py` uses Lean 4.24.0 and its standard library. [Eleven declarations](formal/audit.txt) include **Eight.hypohamiltonian124**, the complete finite statement in a [list model](formal/README.md) with the same definition of cycle before and after deletion.
* The [separate routing project](routing/README.md) uses Lean and Mathlib 4.24.0. [Twenty-two declarations](routing/audit.txt) cover conditional routing, order arithmetic and two finite combinatorial checks. Both projects use only standard axioms. Neither infinite-family theorem is formalised end to end. The graph-level arguments are in the paper.
* The [paper sources](paper/cubic.tex) include a ready-made vector figure. Run `sh paper/build.sh` with Python ReportLab and Tectonic with cached resources to rebuild the PDF. Its eight pages passed the monochrome check.

Mack Grenfell directed this work. OpenAI Codex generated the constructions, proof, code, formal checks and draft. Independent model reviews prompted corrections incorporated in the text. No human verification is claimed.
