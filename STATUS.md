# Cubic hypohamiltonian graphs of prescribed girth

Version 2 · 19 December 2026 · [Manuscript](output/pdf/cubic.pdf) · [Replay guide](README.md) · [Referee findings](REVIEW.md) · [Release files](https://github.com/macklpgr/cubic-hypohamiltonian/releases/tag/v2)

Both infinite families have end-to-end proofs in [Lean 4.24.0](Infinite/Main.lean). All three declarations conclude that a simple cubic hypohamiltonian graph of the stated order and exact girth exists. They require only the numerical hypotheses below.

| Result | Order and girth | Declaration in `Cubic` |
| --- | --- | --- |
| Theorem 1 | Even n ≥ 2⁶⁴, integer 4 ≤ g ≤ log₂ n − log₂(log₂ n) − 24 | `prescribed_girth` |
| Theorem 2 | Even n ≥ 124, g = 8 | `girth_eight` |
| Corollary | Integer g ≥ 4, n = 2^(2(g + 32)) | `every_girth` |

The [clean build](Infinite/audit.txt) checked 90 modules and 82 distinct axiom reports. A [second pass through the Lean kernel](Infinite/kernel.txt) replayed 2,266 local declarations from the 88 modules of the main proof. The three final results use only `propext`, `Classical.choice` and `Quot.sound`. Section 6 explains the proof that converts edge selections to cyclic orders of the same vertices.

## The 124-vertex graph

[The graph](search/q124.edges) has 186 edges. A shortest cycle is 28–25–31–13–32–18–29–12–28. Row v of [the cycle file](search/q124.cycles) omits v, with rows numbered from zero. The [projection labels](search/q124.labels) encode the obstruction to a spanning cycle. [Eight.hypohamiltonian124](cert/Bridge.lean) proves this specific example in an adjacency-list model. Its [cycle length lemma](cert/Bridge.lean) now gives the lower bound directly for every simple cyclic vertex list. The finite and family proofs share the obstruction on twenty labels.

```sh
python3 -B cert/verify.py search/q124.edges search/q124.cycles 8 search/q124.labels
```

## Scope

The [executable construction](core/family.py) produces certificates at even orders from 124 for girth eight. The general proof uses classical choices of matchings. The written lower bound of 124 concerns this assembly alone. Global minimality, priority and cyclic connectivity seven remain outside the claims.

Mack Grenfell directed the research. OpenAI Codex generated the constructions, proofs, code and manuscript. Claude Fable, Claude Opus and Gemini Neon independently reviewed the v2 manuscript against the Lean sources. The reviews preceded the changes described in [REVIEW.md](REVIEW.md). No human verification is claimed.
