# Girth eight at every even order from 124

The statement in [Catalogue.lean](Catalogue.lean) is

```lean
theorem Cubic.everyEvenEight (n : ℕ) (he : Even n) (h : 124 ≤ n) :
    Cubic.ExistsGraph n 8
```

It uses the same edge-list definition of a graph witness as the general
assembly theorem. A finite vertex list can live inside a larger type.
There is no hypothesis about finding suitable pieces or routes.

[CatalogueBound.lean](CatalogueBound.lean) supplies a lower bound on
the size of a parity trace. If a nonnegative integer potential varies
by at most one per edge, then a trail starting at an odd vertex needs
at least the potential difference to reach another odd vertex. The proof
deletes one incident edge at a time. For a closed nonempty selection
remove its first edge and use a potential separating its endpoints by
seven on the remaining suffix. The same argument from a boundary pin
handles open traces.

[CatalogueWalk.lean](CatalogueWalk.lean) converts walks into the cut
property of a cover. [Catalogue.py](Catalogue.py) produces kernel-checked
tables for the four orders 28, 30, 32 and 34, using the data in
[the finite catalogue](../search/bags.json). Run
`python3 -B Infinite/Catalogue.py --check` from the lab root to compare all
five generated Lean sources without writing them. The tables use four
single-path choices, two pairings and all vertex deletions. The third
possible pairing in the JSON file is unnecessary.

The fifth table, [Catalogue26.lean](Catalogue26.lean), removes the
adjacent internal pair 12 and 20 from the 28-vertex piece and leaves
four additional attachment sites. For every required cover it specifies
the requested inner pairing and checks the remaining walks with that
pairing treated as virtual edges. [CataloguePlug.lean](CataloguePlug.lean),
[CatalogueSafety.lean](CatalogueSafety.lean) and
[CatalogueCompose.lean](CatalogueCompose.lean) prove that filling the
hole with any good piece whose open traces have at least five edges
preserves the same conditions. A closed trace meeting the attachment
edges needs at least five inner edges, two attachments and one outer
edge. An octagon stays in the outer piece.

[CatalogueOrders.lean](CatalogueOrders.lean) chooses the first piece at
order 28 or 34 and wraps it in as many 26-vertex shells as needed. The
other three pieces range over the four finite orders. Their sums, together
with the twelve remaining vertices of the core, cover all thirteen even
residues modulo 26. The revised [Python generator](../core/family.py) follows this
construction. [Its tests](../core/test_family.py) compare the 34 plans
in Catalogue26 with the outer edges and inner requests used in Python.
The labelled graph of order 124 has a different vertex order.
[This permutation](../core/to_q124.txt) maps each generated index to its
labelled witness index. This is a separate executable check. Lean proves
existence without referring to the generator's numbering.

The only axioms reported by Lean for the final theorem are
`propext`, `Classical.choice` and `Quot.sound`. The proof uses
`decide +kernel` for finite certificates.
