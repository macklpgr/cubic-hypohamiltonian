"""Check all residues and repeated insertions against the standalone verifier."""
from pathlib import Path
import sys
import tempfile
from ast import literal_eval
from family import Layer, save, generate, removed, sockets

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cert"))
from verify import verify

root = Path(__file__).resolve().parent
# Compare the executable layer with the actual numeric rows consumed by Lean.
# The checked route data consist only of lists, tuples and natural numbers.
src = (root.parent / "Infinite/Catalogue26.lean").read_text()
shell = Layer(28, 0, shell=True)


def field(start, end="\n"):
    return literal_eval(src.split(start, 1)[1].split(end, 1)[0])


if (
    field("def q (i : Port) := (", " : List X") != [shell.id[x] for x in sockets]
    or set(field("  es := ")) != shell.edges
    or field("port i := (", " : List X") != shell.ports
):
    raise ValueError("different outer piece")
# The surviving octagon printed in Section 2 uses the original P28 labels.
cycle = [shell.id[v] for v in [0, 4, 13, 22, 9, 23, 15, 5]]
octagon = {tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])}
if (
    len(set(cycle)) != 8
    or not octagon <= shell.edges
    or octagon != set(field("  exact_table ", " (by decide"))
):
    raise ValueError("outer octagon differs from Catalogue26.sharp")
rows = field("def singles (i j : Port) : Row X :=\n  (", " : List")
rows += [field("def same : Row X := "), field("def cross : Row X := ")]
rows += field("def outer (v : X) : Row X :=\n  (", " : List")
inside = src.split("if c then ", 1)[1].splitlines()[0].split(" else ")
rows += list(map(literal_eval, reversed(inside)))
indices = [*range(6), *(7 + i for i in shell.id), *(7 + i for i in removed)]
if len(rows) != 34 or len(indices) != 34:
    raise ValueError("wrong number of expansion plans")
for i, (calls, es, _) in zip(indices, rows):
    edges, active = shell.routes[i]
    if sorted(x for p in calls for x in p) != active or set(es) != edges:
        raise ValueError(f"outer route mismatch at {i}")
    if len(active) == 4 and calls != [(0, 1), (2, 3)]:
        raise ValueError("wrong inner pairing")
print(
    "OK 26-vertex outer piece, surviving octagon, four sites and all 34 expansion plans match Lean"
)

edges, labels, _ = generate(124)
perm = list(map(int, (root / "to_q124.txt").read_text().split()))
original = root.parent / "search"
witness = [
    tuple(map(int, row.split()))
    for row in (original / "q124.edges").read_text().splitlines()
]
cols = list(map(int, (original / "q124.labels").read_text().split()))
if (
    sorted(perm) != list(range(124))
    or [cols[i] for i in perm] != labels
    or sorted(tuple(sorted((perm[u], perm[v]))) for u, v in edges) != sorted(witness)
):
    raise ValueError("order-124 isomorphism failed")
print(
    "OK order-124 catalogue assembly matches q124 under the supplied permutation, including all labels"
)

with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as root:
    for n in [*range(124, 176, 2), 202, 252]:
        dest = Path(root) / str(n)
        save(n, dest)
        labels = list(map(int, (dest / f"q{n}.labels").read_text().split()))
        with (dest / f"q{n}.edges").open() as g, (dest / f"q{n}.cycles").open() as c:
            if verify(g, c, 8, labels)[0] != n:
                raise ValueError(n)
    print(
        "OK generated complete girth-eight certificates at even orders 124 through 174 and orders 202 and 252"
    )
