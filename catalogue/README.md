# Cubic hypohamiltonian graphs beyond girth eight

Supplement to [the cubic paper](https://github.com/macklpgr/cubic-hypohamiltonian/releases/tag/v2), 22 December 2026. The finite checks below use Python. The 508 lower bound is a written argument for this assembly alone. Mack Grenfell directed the work. AI systems produced the arguments and code. No human verification or peer review is claimed.

## What the finite certificates give

The first column of orders lists the smallest examples obtained here. The last column includes every even order from the indicated value. No claim of global minimality or priority is intended.

| Exact girth | Smallest example here | Other orders below the continuous range | All even orders from |
|---:|---:|:---|---:|
| 8 | 124 | | 124 |
| 9 | 284 | | 284 |
| 10 | 284 | | 284 |
| 11 | 546 | 548, 550 and even 582–592 | 600 |
| 12 | 508 | 510, 512 and even 544–554 | 562 |

Girth eight is from the supplied paper. The other rows use its Lemma 3 and insertion operation with new pieces. A complete local check covers 21 pieces and 3,043 path systems. We also checked 214 whole graphs, with 114,020 spanning cycles after deletion. The induction, structural lower bound and consequences below are written arguments.

**Why twelve is easier than eleven.** The [Tutte 12-cage](https://en.wikipedia.org/wiki/Tutte_12-cage) already has a surviving 12-cycle after removing two adjacent vertices. Four copies of the remainder give 12 + 4 × 124 = 508. A bipartite piece has no odd cycle. For eleven we need a controlled shortcut in one piece and a return through the tree. Our piece with this property costs 38 more vertices. That difference is a feature of this catalogue.

## Finite construction

Use Figure 1 of the draft. In each piece write the port lists as (a₀,a₁) and (b₀,b₁). In a D-piece, index by row. In a B-piece, index by half. The bit in Figure 1 selects the list.

| Girth | Fixed D₀ | D₁ choices | B₀ and B₁ choices |
|---:|:---|:---|:---|
| 9 | odd9, order 68 | 68, 70, 76, 78, 88, 90, 94 | Same as D₁ |
| 10 | 68 | As for 9 | Same as D₁ |
| 11 | odd11, order 162 | 124, 160, 166, 178, 180, 184, 188, 190, 196, 202, 208 | D₁ list plus 126 |
| 12 | 124 | As for 11 | D₁ list plus 126 |

Every piece has the four opposite-side spanning paths, all three two-path pairings and a spanning path between the other side's ports after each deletion. These explicit paths suffice for Lemma 3. The test in [check.py](check.py) also builds one graph per claimed base order and measures the girth by breadth-first search.

Here is a direct distance check. Put h = g for even g and h = g+1 for odd g. Ordinary pieces have girth h and port distances at least h−3. The exceptions are as follows.

* In odd9 and odd11 the shortest port path has length g−4 and occurs within one row. The outside path of length four gives the desired cycle.
* In the 70-piece the port distances are at least five, with distances of at least nine for equal indices on opposite sides. In D₁ short paths between different rows cost five further edges outside.
* In the 126-piece distances are at least five. The opposite ports in each half are at distance eleven. This piece is used only in B positions.

One visit must return through a single tree, costing at least four external edges. In a B-piece it must join opposite rows of the same half. Two or more visits cost at least 2(5+2) = 14. In even girth D₀ itself has a shortest cycle. In odd girth the specified row supplies it.

Adding the four sizes and twelve gives the base intervals 284–348, 284–348, 600–720, 562–682, respectively, in steps of two. There are also the smaller orders tabulated above. Grow only D₁ by replacing two adjacent nonports by the ordinary 68- or 124-piece, adding 66 or 122 vertices. Each traversal of the inserted piece between old neighbours takes at least h−1 edges and replaces a walk of length two or three. A returning cycle needs at least one more edge, since the old neighbours were distinct. Port distances cannot fall. The shortest cycle in or through D₀ stays untouched. The same-side pairing and deletion paths lift the old certificates exactly as in Section 2. Each interval therefore supplies every residue needed for induction.

## Why 508 is sharp here

Let a bipartite piece have m vertices per side, two ports per side of degree two and all other degrees three. Suppose its girth is at least twelve. From any vertex the nonbacktracking walks of lengths 1, 3 and 5 have distinct opposite-side endpoints. Any repetition would give a cycle of length at most ten. In a cubic tree the count would be 3 + 12 + 48 = 63.

For a length ℓ, starting at every vertex on one side, the loss from the ideal count is at most ℓ·2^ℓ. Indeed, the two ports at depth zero each lose 2^(ℓ−1) descendants. At depth i between 1 and ℓ−1, there are at most 2·2^i paths to the two ports on the relevant side, by tracing them backwards. Each loses at most 2^(ℓ−1−i) descendants. Thus

    m² ≥ 63m − (2 + 24 + 160) = 63m − 186.

The graph has minimum degree two and hence a cycle, so m ≥ 6. The quadratic now gives m ≥ 60.

If m is 60 or 61, every vertex must lose at least two endpoints. The four radius-three balls around the ports contain at most 4(1+2+4+8) = 60 vertices. At least 60 vertices lie outside them. Each can lose endpoints only through depth-four visits to ports, each visit costing one endpoint. This requires at least 120 such walks. Reversing them gives at most 4·16 = 64 walks. Contradiction.

Hence m ≥ 62. Four pieces plus the twelve tree vertices require at least 508 vertices. This applies to the paper's precise assembly, even without flexibility. It gives no such lower bound for other constructions.

## Reproduction

The [small examples](examples.zip) include a stand-alone checker. For the full table, run the following from this directory in a checkout containing the v2 cert and search directories. Use Python 3.10 or later with assertions enabled.

```sh
python3 -B check.py
python3 -B replay.py
python3 -B replay.py 12 508
```

[Seed descriptions](Seeds.md) · [Full replay](replay.log)
