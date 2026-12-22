# Cubic hypohamiltonian graphs of prescribed girth

[Finite supplement for girths 9 to 12](catalogue/) · 21 pieces and 214 replayed graphs, including a 508-vertex girth-twelve example. The minimality argument applies to the four-piece assembly alone.

Mack Grenfell · Version 2 · [Paper](output/pdf/cubic.pdf) · [Release files](https://github.com/macklpgr/cubic-hypohamiltonian/releases/tag/v2) · [First preprint](https://hexagonmath.org/2612.04422v1) · [Version 2](https://hexagonmath.org/2612.04422v2)

A hypohamiltonian graph has no cycle that visits every vertex exactly once. Delete any one vertex and such a cycle exists. We construct examples with three edges at every vertex and a prescribed shortest cycle length.

**Version 2 gives end-to-end Lean proofs of both general theorems.** Girth eight occurs at every even order from 124 onwards. More generally, for even n ≥ 2⁶⁴ we realise each integer girth from 4 through log₂ n − log₂ log₂ n − 24. In particular every integer girth at least four occurs. The bounds are unchanged from v1.

The claim that 124 is optimal within this assembly has a written proof only. We do not claim a global minimum. The generator covers girth eight. The general proof establishes existence.

OpenAI Codex generated the mathematics, code and manuscript under Mack Grenfell’s direction. The [model reviews](REVIEW.md), [Lean proofs](Infinite/Main.lean) and executable checks are separate. No human verification is claimed.

## Reproduction

[Manuscript](output/pdf/cubic.pdf) · [Results and scope](STATUS.md) · [Main declarations](Infinite/Main.lean) · [Lean proof guide](Infinite/README.md) · [Review and changes](REVIEW.md)

Run the commands from the extracted directory. All checks work offline with the required tools and cached dependencies. The proof runners build local sources in empty temporary directories. No compiled Lean objects are included.

## 1. Check the files and finite certificates

Use Python 3.10 or newer with its standard library. The two commands check different things. The manifest checks the bytes, and the verifier checks the mathematical certificates.

```sh
shasum -a 256 -c SHA256SUMS
python3 -B verify.py
```

The [recorded results](verification.txt) include the two labelled witnesses, tampering tests, 152 base covers, 256 assemblies, the formal wiring, five regenerated catalogue tables and the 34 expansion cases. The standalone checker verifies all deletion cycles and the obstruction at each of 28 generated orders. The separate ring experiment checks one finite example.

To generate and verify another member, choose an even order at least 124 and a new directory. Storing all deletion cycles takes quadratic space.

```sh
python3 -B core/family.py 202 result202
python3 -B cert/verify.py result202/q202.edges result202/q202.cycles 8 result202/q202.labels
```

## 2. Replay the proofs

Use Lean 4.24.0. The family proof uses Mathlib at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. With a matching Mathlib on `LEAN_PATH`, run the following commands in order. For a new installation see [the Lake setup](Infinite/README.md#replay). The finite proof only needs Lean's standard library.

```sh
python3 -B Infinite/replay.py
python3 -B Infinite/recheck.py
python3 -B formal/replay.py
python3 -B routing/replay.py
```

| Run | Expected result | Log |
| --- | --- | --- |
| Family build | 90 modules, 82 distinct axiom reports, including the three declarations in Main | [audit](Infinite/audit.txt) |
| Kernel replay | 88 modules in the dependency closure of Main, 2,266 replayed declarations | [full log](Infinite/kernel-build.txt) · [last five lines](Infinite/kernel.txt) |
| Labelled example | 12 axiom reports across six modules | [audit](formal/audit.txt) |
| Routing and order checks | 22 reports across seven modules | [audit](routing/audit.txt) |

The family build includes two diagnostic modules outside the main dependency closure. The second pass uses Lean's own kernel in a fresh environment. The older routing checks overlap the family proof. Their counts should not be added together. The finite and family builds resolve `Bridge` to different files, so keep their runners separate. The platform in the first line of each log can vary.

## 3. Rebuild the paper and archive

The recorded build used Python 3.10.9, ReportLab 5.0.0 and Tectonic 0.17.0 with cached TeX resources. [The build script](paper/build.sh) regenerates the vector figure and fixes the build timestamp. Tectonic's `-C` option restricts it to cached resources. The [source](paper/cubic.tex) includes [the routing section](paper/mixing.tex).

```sh
sh paper/build.sh
shasum -a 256 -c SHA256SUMS
python3 -B repack.py rebuilt.zip
```

The manifest covers all payload files, including the PDF. Repacking uses only listed files plus the manifest and requires a new destination. Different TeX resources can change PDF bytes. The ZIP uses a fixed timestamp and file order. Compression can vary by zlib version.

## How the paper matches the proofs

* **Section 1.** [The diagram](paper/wiring.py) checks all 26 edges against [AssemblyCore](Infinite/AssemblyCore.lean), including 16 numbered attachments. The order is B₀, D₀, B₁, D₁. D₀'s colour names are swapped relative to the first drawing. Row r at Dₕ takes ports r and r+2. The two required pairings are 01|23 and 02|13. The paper gives a direct parity proof. Lean checks [the obstruction on twenty labels](cert/Seed20.lean) and [twenty deletion plans](Infinite/AssemblyPlans.lean). The separate [mask check](routing/Selections.lean) uses the same colour convention. [table.py](core/table.py) translates the written choices to these masks.
* **Section 2.** The four pieces require 148 covers in Lean. Python checks one extra pairing per piece. [The generator](core/family.py) follows [CatalogueOrders](Infinite/CatalogueOrders.lean), wrapping B₀ in a fresh 26-vertex outer piece at each step. [The tests](core/test_family.py) compare the four attachment sites, selected outer edges and inner requests with [Catalogue26](Infinite/Catalogue26.lean). The entry at index i in [the permutation](core/to_q124.txt) gives the archived vertex for generated vertex i. All 186 edges and 124 projection labels agree under this map. The deletion cycles may differ.
* **Sections 3 and 4.** [RingIntact](Infinite/RingIntact.lean) supplies the six rows of the routing table. One hole is always in the fixed root layer, so the other layers need only two universal strips. [Strips](Infinite/Strips.lean) applies the conditional bound to actual permitted links. [FinishRing](Infinite/FinishRing.lean) builds both strips and appends spare layers to the second. The sufficient length bound remains 3b+3. The [marked-slot experiment](poles/ring.md) is a separate test.
* **Section 5.** Every large ring starts with the two prescribed edges. The roots in its first layer have index 2 for even girth and 0 for odd girth. Only D₀ supplies the required equality in [the assembly proof](Infinite/AssemblyGirth.lean). For girths five and four, [Rung](Infinite/Rung.lean) extends D₀ first at 03 and, for four, again at the new 02. [LargeOrders](Infinite/LargeOrders.lean) uses the widths and lengths of the paper.
* **Section 6.** [ConventionalDefs](Infinite/ConventionalDefs.lean) defines the final graph and cycle predicates. [Conventional](Infinite/Conventional.lean) converts the internal certificates on the same graph. For the labelled graph [cycleLower](cert/Bridge.lean) converts the absence of short returns into a statement about the length of every simple cycle. The mathematical results do not depend on the correctness of any Python program. The executable comparisons above are additional checks.

This bundle contains the revised paper, the labelled proof and the full family proofs. It does not require either earlier archive. The historical search inputs and their limited scope are documented [separately](search/README.md).
