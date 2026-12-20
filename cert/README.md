# Checking the witnesses

Use Python 3 from this directory. The verifier needs only the standard library. It reads the graph and the certificates directly and does not import the construction or search code.

```sh
python3 -B verify.py ../search/q124.edges ../search/q124.cycles 8 ../search/q124.labels
python3 -B verify.py ../search/q180.edges ../search/q180.cycles 8 ../search/q180.labels
python3 -B test.py
```

The first two checks returned the following results.

| Order | Girth | Deletion cycles | Seed order | Expanded edges | Seed 2-factors checked |
|---:|---:|---:|---:|---:|---:|
| 124 | 8 | 124 | 20 | 4 | 36 |
| 180 | 8 | 180 | 24 | 6 | 83 |

Both graphs have the octagon (28, 25, 31, 13, 32, 18, 29, 12).

## Certificate format and proof

The graph contains one unordered pair per line, with vertices numbered from 0. The order is inferred from cubicity. The verifier checks exact degree three at every vertex and rejects loops and duplicate edges. For each edge, breadth-first search finds the shortest path joining its endpoints without it. The minimum path length plus one is exactly the girth, since removing any edge of a shortest cycle leaves such a path.

Line i of the cycle file, counting from zero, lists each vertex except i exactly once. The verifier checks every consecutive edge and the closing edge. The labels file gives one seed label per actual vertex, in vertex order. A repeated label is one color class of a bipartite bag. The checker recovers the bag pairs and the simple cubic seed from the actual edge multiplicities between labels. It rejects any same-label edge. Each class of size s > 1 must have a unique paired class of size s, with 3s − 2 edges between the classes and exactly two external incidences per side. The duplicated label pairs form a matching F in the seed.

A Hamiltonian cycle must leave each bag. Summing degrees over each side of a bag gives equal numbers of used external incidences, so it uses either one per side or two per side. Preserve the chosen external edges in the seed, including the matching edge of a bag precisely in the first case. This gives a 2-factor H. A walk along the original cycle projects to a walk connecting the merged seed, so H ∪ F must be connected. The checker enumerates every perfect matching by pairing the least free vertex with each available neighbor. The complementary edge sets are all 2-factors. Every resulting H ∪ F is disconnected.

## Lean scope

For the full theorem including both the cycle-to-selection argument and the conversion of the return bound to a minimum cycle length in `Bridge.lean`, see the [finite replay instructions](../formal/README.md). The three modules below prove the obstruction.

Lean 4.24.0, standard library only. Run these commands in this directory.

```sh
export LEAN_PATH="$PWD"
lean -j1 -o Projection.olean Projection.lean
lean -j1 -o Seed20.olean Seed20.lean
lean -j1 -o Actual.olean Actual.lean
```

* `Projection.lean` proves `Bag.project`. For arbitrary vertices and balanced bags, every connected spanning 2-regular selection obeys degree two at unpaired labels, equal external counts on paired labels and a positive crossing count at every nontrivial cut respecting the pairs.
* `Seed20.lean` proves `Bag.obstruction20` by checking these conditions on the 26 external edges of the 20-label seed. The 20 labels represent 16 nodes after identifying the four pairs. Each binary case split is a Lean proof term. Leaves violate a degree, balance or cut condition. The generator chose four single-bag cuts and 19 additional cuts. Lean checks the validity of each and the contradiction. The Python generator need not be trusted.
* `Actual.lean` states `Bag.nonHamiltonian124` directly on a list of 186 edges. Its Hamilton-cycle model uses a Boolean subset of that list. Its endpoint multiset must contain each vertex exactly twice and every nonconstant two-coloring of the vertices must have a selected crossing edge. These are the standard degree and connectivity conditions. The Lean development uses lists and does not invoke Mathlib's graph library.

The three main declarations each reported exactly the axioms `propext`, `Classical.choice` and `Quot.sound`.

The exact correspondence with the manuscript's 16-node quotient is as follows, with ordered pairs in port-color order. The two centers in each half are (4,2) and (17,13). The four leaves in row-major order are (5,0,7,9) and (16,12,18,15). D0, D1, B0 and B1 correspond respectively to (8,3), (14,19), (1,6), (10,11).

To reproduce the generated source exactly, run

```sh
python3 -B make_lean.py 20 | cmp - Seed20.lean
python3 -B make_actual.py | cmp - Actual.lean
```

## Regression checks

`test.py` verifies the known Petersen, generalized Petersen GP(11,2), Coxeter and 24-vertex Thomassen examples as well as both new graphs. It also tampers with graphs, cycle lists, labels, expected girths and proof trees and checks rejection. The known examples use a second certificate format for arbitrary cubic graphs without supplied labels. After the n cycle rows in a .cert file comes a preorder binary tree. Each positive token branches on its 1-based edge number in input order, first excluding and then including the edge. A zero is a contradiction leaf. At each leaf, degree two forces incident edges whenever all or none of those left undecided are needed. A contradiction is either an impossible degree or disconnection after excluding forbidden edges. The checker requires a complete tree, so every edge selection is covered.

Reproduce the known examples and the negative control with the independent C++ producer. It performs its own search and is outside the trust boundary.

```sh
c++ -std=c++17 -O3 certify.cpp -o certify
python3 -B fixtures.py
for f in petersen gp11 coxeter thomassen
do
  ./certify "$f.edges" | cmp - "$f.cert"
done
./certify tutte.edges
```

The final command intentionally exits 1 and prints a Hamilton cycle in the Tutte–Coxeter graph, which also has girth eight. The Thomassen edge file is the 24-vertex graph from `../search/data/h24.g6` decoded in graph6 order.

## What the obstruction preserves

Deleting equally many vertices of each color within each piece, while leaving at least one vertex per piece and all external tree vertices, preserves the obstruction. The chosen external edges would still obey the same degree, balance and cut conditions. Thus these graphs cannot also have a Hamiltonian cycle after deleting every pair of adjacent vertices.

## Size bound for this particular template

The 124-vertex witness has minimum order **among graphs with these twelve tree vertices and four such bipartite pieces**. This is not a lower bound for all cubic hypohamiltonian graphs.

To see this, consider a piece of girth at least eight with v points and v lines, two of each having degree two and the rest degree three. Call the degree-two vertices deficient. We have v ≥ 4 by minimum degree and girth. From a cubic point, let d count deficient lines at distance one and e deficient points at distance two. The first three layers of the search tree contain 3 lines, 6−d points and 2(6−d)−e lines respectively, all distinct by girth. Hence v ≥ 15−2d−e. Across all cubic points the sum of d is at most 4 and that of e at most 8. Thus (15−v)(v−2) ≤ 16, ruling out 4 ≤ v ≤ 13.

At v = 14 each of the twelve cubic points needs d+e ≥ 1. Their sum is at most twelve, so d+e = 1 everywhere, with both preceding sums maximal. The same is true after exchanging points and lines. In particular, no deficient point lies on a deficient line. Two deficient points cannot share a line, since that would decrease the sum of e. They also cannot have distance four, since the midpoint would have e ≥ 2. Their distance is at least six, and likewise for two deficient lines. An opposite-color pair of deficient vertices cannot have distance three because the cubic point on such a path would have d = e = 1. Adding a point incident with both deficient lines and a line incident with both deficient points, and making the two new vertices incident, therefore completes the piece to a cubic graph of girth at least eight on 30 vertices.
