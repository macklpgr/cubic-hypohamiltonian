# Cubic girth eight via a matching of replaceable edges

The smallest witness here is `q124.edges`. It has 186 edges. One 8-cycle is
28–25–31–13–32–18–29–12–28. The same construction works at **every even
order from 124 onwards**. There is no claim that 124 is minimum.

From this directory, using only the Python standard library, run

```sh
python3 ../cert/verify.py q124.edges q124.cycles 8 q124.labels
python3 ../cert/verify.py q180.edges q180.cycles 8 q180.labels
python3 check_bags.py
```

Vertices are numbered from 0. Row v of the cycle file lists the surviving
vertices in cyclic order after deleting v, counting rows from 0. Row v of
the labels file gives its vertex in the core before expansion. The verifier
reconstructs the core from the graph and these labels. It checks every
deletion, simplicity, degrees, girth and the full 2-factor obstruction.
The two cases have 36 and 83 core 2-factors, respectively.

To regenerate the files, run `python3 build.py` for 180, `python3 smallbuild.py`
for 124 and `python3 catalogue.py` for the family. These do not require
network access. The separate checker `check_bags.py` reads the catalogue
without importing the generator.

## Finding the core

Take a cubic graph C and a matching F. Replace each edge uv of F and its two
ends by a balanced bipartite graph with two degree-two ports on each side,
all other vertices cubic. Assign u and v to the two sides. Attach their two
other incident edges to the two corresponding ports. An edge between two
replaced vertices of different pairs still gives just one external edge.

A spanning cycle would use equal numbers of external edges at the two sides,
by degree summation. The count must be 1 or 2 at each side by connectivity.
In the first case add uv to the projected edges, in the second omit it.
This defines a 2-factor H of C. Since contracting every bag in the original
cycle preserves connectivity, **H union F must be connected**. A single such
H refutes the proposed obstruction for F and all its extensions. In
particular, if H has exactly two components, every edge joining them is
forbidden in F. This gives a constraint on *all* expansion choices from
one counterexample. The search branches on short cycles not yet incident to
F, prioritizing those with the fewest available choices.

After a deletion the objective reverses. We want a 2-factor of C minus the
corresponding label, connected after adjoining F minus that label. A fully
used bag allows its four external edges to be paired in any of three ways
in our finite examples. Accordingly, if several circuits still remain, two
meeting in a bag can be joined by changing that pairing. Repeat until one
circuit remains. When a vertex of one side of a bag is deleted, use a
spanning path between the two opposite ports. This reproduces the effect of
deleting the corresponding core vertex.

The starting point was the [House of Graphs cubic hypohamiltonian
list](https://houseofgraphs.org/meta-directory/hypohamiltonian), especially
[Thomassen's order-24 graph](https://houseofgraphs.org/graphs/21146) in
`data/h24.g6`. The matching in `core.F` achieves the obstruction and leaves
two disjoint double stars. Using six copies of the Tutte 8-cage with the
ends of one edge removed gives the order-180 graph. In this case every
deletion already has a single cycle in the unexpanded core.

To reduce the order, identify 20 with 3, 21 with 8, 23 with 14, and 22
with 19, coalescing repeated edges. This identifies opposite pairs in two
quadrangles. The new 20-vertex core `q124.core` has a Hamiltonian cycle
after only 8 of its 20 deletions, as `python3 merge.py` checks. The relaxed
condition works for all 20. Its four marked edges are (1,6), (3,8),
(10,11), (14,19). This is why searching beyond hypohamiltonian cores helped.

## Every even order at least 124

The file `bags.json` has a bag at each of 28, 30, 32 and 34 vertices. For
ports ((a,b),(c,d)) the seven intact covers are, in order, paths ac, ad,
bc, bd, then pairs of paths (ab,cd), (ac,bd), (ad,bc). Cover 7+v is the
path after deleting v. The checker validates all 152 covers, bipartitions,
distances and exact girths. It also checks all 256 choices of bags in the
20-vertex core, for simplicity, cubic degrees and girth. For the deletion
argument one may reuse the external edges and port pairings of the
order-124 certificate, choosing each old bag's ports by its neighbors in
the core. Any two vertices in the same side of the same bag call for the
same set of surviving external ports when deleted.

The first graphs from [order 30](https://houseofgraphs.org/data/cubics/Generated_graphs.30.08.g6),
[order 34](https://houseofgraphs.org/data/cubics/Generated_graphs.34.08.g6)
and [order 36](https://houseofgraphs.org/data/cubics/Generated_graphs.36.08.g6)
in the House of Graphs cubic lists give the bags of orders 28, 32 and 34,
respectively, by removing adjacent vertices 0 and 1. For order 30 use the
incidence graph of the 15 pairs of a six-set and its 15 partitions into
three pairs. Sort the pairs and partitions lexicographically, numbering
them 0–14 and 15–29 respectively. Remove the incidences (0,15) and (1,19).

The 30-vertex bag has minimum port distance 3. Its ports a,c and b,d are
at distance 7 in each of those pairs. In each interior bag, (3,8) or
(14,19), attach a,c to the two leaves at one center and b,d at the other.
All other bags have minimum port distance at least 5. A cycle confined to
the ordinary vertices is impossible. If it traverses bags at least twice,
counting repeated visits, it has at least 2(3+2) edges since these four
bags have no direct links. If exactly once, its outside path between
distinct leaves has length at least 3 unless they have the same center.
The latter case uses one of the long pairs in an interior bag. Thus no
cycle has length below 8, and each bag already contains an 8-cycle.

This reaches all thirteen even orders from 124 through 148. To add 26,
replace the endpoints u,v of any internal edge avoiding the four ports
of a bag by the 28-vertex bag, respecting the sides. The enlarged bag is
balanced with the same four outer ports. Lift every old route covering u,v
by a single opposite-side path when uv is used or by the two same-side
paths when it is omitted. For deletion in the new piece, start with the
old route deleting the corresponding endpoint and use the deletion path
in the new piece. These operations preserve each required endpoint pairing.
The four old neighbors are distinct by girth. Each new traversal costs
at least 5+2 edges and needs at least one outside edge to close, or a
second traversal. An 8-cycle occurs inside the new piece. The step can be
iterated, always choosing another internal edge in the newly inserted bag.

For perspective, 28 is the minimum size of such a balanced bipartite
four-port at girth at least 8. With m vertices on each side and z edges
between degree-two vertices, the number of length-three paths from the
first side is 12m−24+z by counting their middle edges. Each joins a
nonincident pair, and no such pair repeats. Thus 12m−24+z ≤ m²−3m+2,
or (m−13)(m−2) ≥ z. The case m=2 would force a quadrangle. Equality
at m=13 requires every opposite pair to have distance at most 3, yet a
degree-two vertex sees at most 2+8 opposite vertices that close.

## Search scope and reproduction

The search logs are exploratory. They give no bound outside the stated
inputs and obstruction tests. The positive proof uses only the independent
finite checks and the argument above. The open question and earlier cubic
construction appear in [Grenfell, §17](https://hexagonmath.org/pdf/2612.03414v1#page=23)
and [Máčajová and Škoviera](https://doi.org/10.1007/s00373-010-0968-z).

* `python3 opt.py` enumerates the minimum choices for the given 24-vertex
  core. Four matchings of size six work. No smaller one does.
* In the 666 hypohamiltonian and 115 almost hypohamiltonian cubic files'
  records from House of Graphs through order 32, the search found no
  passing core with five or fewer marked edges. `hog.log` gives counts
  through budget six. `fetch.sh` can redownload the source lists.
* The [Flinders Hamiltonian Cycle Project](https://sites.flinders.edu.au/flinders-hamiltonian-cycle-project/graph-database/)
  non-Hamiltonian graph6 archives at orders 10,12,…,22 yielded passing
  records at 20 and 22 only, both with four expansions. The budget was
  four. See `flinders.log`.
* The separate `halves.cpp` test subdivided four distinct edges in the
  [cubic girth ≥6 lists](https://houseofgraphs.org/meta-directory/cubic)
  of orders 24, 26 and 28. It tried to duplicate the forbidden paths in
  a 34-vertex half of the 124-vertex construction. Among respectively
  1, 44 and 971 assignments reaching girth eight, none excluded both the
  unwanted same-row paths and the unwanted two-column crossings. The
  search covers only this type of subdivision. See `half_counts.log`.

The archive reruns require network access. Build the programs locally
with a C++17 compiler. The main checks at the top do not need them.

```sh
export TMPDIR="$PWD"
clang++ -O3 -std=c++17 contractions.cpp -o contractions
bash fetch.sh
MINIMUM=1 nice -n 12 ./contractions data/h*.g6 data/a*.g6
bash flinders.sh
MINIMUM=1 FLINDERS=1 nice -n 12 ./contractions data/f*.g6
clang++ -O3 -std=c++17 halves.cpp -o halves
bash halves.sh
```
