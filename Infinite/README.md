# Cubic hypohamiltonian graphs of prescribed girth

**Lean verification · 19 December 2026**

Both infinite-family theorems are proved in [Main.lean](Main.lean). Section 6 of the [manuscript](../output/pdf/cubic.pdf) describes the graph definitions and the conversion from edge selections. The [replay guide](../README.md) covers the finite and general developments together.

| Declaration | Hypotheses | Conclusion |
| --- | --- | --- |
| `Cubic.girth_eight` | Even n ≥ 124 | Order n, girth exactly 8 |
| `Cubic.prescribed_girth` | Even n ≥ 2⁶⁴ and integer 4 ≤ g ≤ log₂ n − log₂(log₂ n) − 24 | Order n, girth exactly g |
| `Cubic.every_girth` | Integer g ≥ 4 | Order 2^(2(g + 32)), girth exactly g |

In each row the graph is simple, cubic and hypohamiltonian. The last row is a corollary with an explicit sufficient order. None of the statements assumes the existence of suitable pieces, matchings, routes or certificates.

## Statement of the graph properties

[ConventionalDefs.lean](ConventionalDefs.lean) gives the final definitions. A finite list of distinct vertices specifies the entire vertex set, even if its ambient type is infinite. Every edge has both ends in the list. Loops, duplicates and reversed duplicates are excluded. Each listed vertex has degree three.

A cycle is a list of at least three distinct vertices with adjacent consecutive entries, including the last and first. The theorem gives such a cycle of length g and bounds the length of every such cycle from below by g. A Hamiltonian cycle is a cycle whose list permutes the required vertices. None exists on the original list. For each vertex, one exists on the list with precisely that vertex erased.

[Conventional.lean](Conventional.lean) proves these conclusions on the same vertices and edges used internally. [Base.lean](Base.lean) uses a connected degree-two edge selection for a spanning cycle. Constancy of every Boolean colouring preserved by selected edges certifies connectivity. The girth calculation minimises over nonempty even edge selections. [ConventionalPath.lean](ConventionalPath.lean) extracts a simple cycle from one and converts vertex cycles back to edge selections. These conversions are part of the checked proof. The finite-list model is independent of Mathlib’s SimpleGraph API.

## Replay

The [clean build](audit.txt) checked 90 modules and 82 distinct axiom reports with Lean 4.24.0, including two diagnostic modules. The only dependencies in the final axiom reports are `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry`, additional axioms or `native_decide`.

From this directory with Lean 4.24.0 and the pinned Mathlib already available on LEAN_PATH, run

```sh
python3 -B replay.py
```

For a new installation with elan, obtain the dependencies specified in [lakefile.toml](lakefile.toml) and run

```sh
lake update
lake exe cache get
lake env python3 -B replay.py
```

Only this dependency setup needs network access. Python 3.10 or newer and the standard library suffice. The runner regenerates the twenty deletion choices, the 20-label obstruction and all five catalogue tables in memory, checks the supplied source bytes, then builds the local modules in dependency order in an empty temporary directory. It uses one Lean worker and checks each requested axiom list. The generators supply data and proof terms. Their correctness is not an assumption of the theorems.

For the optional [second kernel pass](kernel.txt) ([full build log](kernel-build.txt)), run `python3 -B recheck.py` in the same environment. With elan, use `lake env python3 -B recheck.py`. This builds the 88 modules imported by the main result, including Main itself. It then reads their compiled declarations as data. [KernelCheck.lean](KernelCheck.lean) starts a fresh Lean environment containing only the external dependencies and resubmits the local declarations to Lean’s kernel in module order. It rejects new local axioms, checks the types of duplicate generated constants, and traverses the dependencies of the three conclusions again. Ordinary kernel replay excludes partial and unsafe implementation code. This uses Lean’s own kernel twice, with different loading procedures.

## How the proof fits together

* [Assembly.lean](Assembly.lean) uses the balance and cut proof from [Projection.lean](../cert/Projection.lean) and [Seed20.lean](../cert/Seed20.lean) to exclude spanning cycles. For deletions Lean checks twenty choices of external edges and pairings and lifts them to the pieces. [AssemblyGirth.lean](AssemblyGirth.lean) counts short returns, including visits to different pieces through a shared leaf.
* [Catalogue.lean](Catalogue.lean) proves the girth-eight theorem. [The catalogue notes](Catalogue.md) detail the finite covers, the 26-vertex expansion and the thirteen even residues. The formalisation wraps a smaller piece in a certified outer piece. It proves the order spectrum without requiring a particular numbering from the finite generator.
* [Safe.lean](Safe.lean) proves safe completions and switching counts. [Cuts.lean](Cuts.lean) constructs the two labelled cut actions. [Strips.lean](Strips.lean) applies [the routing theorem](../routing/Bridge.lean) to actual histories and reachable sets. [BuildRing.lean](BuildRing.lean) supplies safe continuations and preserves the short-cycle constraints.
* [RingFlex.lean](RingFlex.lean) handles all deletion paths, both pairings and the intact spanning paths. Fixing the root layer in advance lets the proof use two disjoint universal strips outside it. The order bound allows three. [Plant.lean](Plant.lean) and [FinishRing.lean](FinishRing.lean) place the prescribed cycle and either preserve it or break it for an odd return through the tree. [Rung.lean](Rung.lean) covers girths four and five.
* [LargeOrders.lean](LargeOrders.lean) applies [the order calculation](../routing/Orders.lean) and the assembly theorem. [Families.lean](Families.lean) supplies the pieces. [Main.lean](Main.lean) converts the resulting graphs to the cyclic vertex-list statement.

The proofs establish existence. Classical choices of matchings do not give a practical graph generator for arbitrary large girth. No claim of least order or priority follows from these proofs.

Mack Grenfell directed the research. OpenAI Codex generated and checked the Lean development, reusing the finite obstruction and the earlier routing and order arguments. No human verification is claimed.
