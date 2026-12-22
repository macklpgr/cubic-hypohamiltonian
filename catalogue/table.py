"""Independently enumerate degree, colour and connectivity choices on the 16-node pattern."""
from itertools import product


def assemble():
    A = []
    for h in (0, 1):
        A.append(("C%d0" % h, "C%d1" % h, None))
        for r, c in product(range(2), repeat=2):
            l = "L%d%d%d" % (h, r, c)
            A.extend(
                [
                    ("C%d%d" % (h, r), l, None),
                    ("D%d" % h, l, r ^ c),
                    ("B%d" % c, l, r ^ (h * c)),
                ]
            )
    return A


A = assemble()


def sig(h, deleted):
    es = A[h * 13 : (h + 1) * 13]
    av = {u for x, y, _ in es for u in [x, y]} - {deleted, "B0", "B1"}
    for bits in product([0, 1], repeat=13):
        if any(e and deleted in [x, y] for e, (x, y, t) in zip(bits, es)):
            continue
        if any(
            sum(e for e, (x, y, t) in zip(bits, es) if v in [x, y]) != 2
            for v in av
            if v[0] in "CL"
        ):
            continue
        yield (
            "".join(map(str, bits)),
            [(x, y, t) for b, (x, y, t) in zip(bits, es) if b],
        )


def options(deleted=None, damaged=None, color=None):
    vertices = {u for x, y, z in A for u in (x, y)} - {deleted}
    for (a, F), (b, G) in product(sig(0, deleted), sig(1, deleted)):
        H = F + G
        d = {
            x: [sum(1 for v, w, t in H if v == x and t == s) for s in [0, 1]]
            for x in ("B0", "B1", "D0", "D1")
        }
        if any(
            (d[x] != ([0, 2] if color == 0 else [2, 0]))
            if x == damaged
            else (d[x] not in ([1, 1], [2, 2]))
            for x in d
        ):
            continue
        S = {next(iter(vertices))}
        for _ in vertices:
            for x, y, t in H:
                if x in S or y in S:
                    S.update((x, y))
        if S == vertices:
            yield (sum(sum(v) for v in d.values()), a, b, d)


if __name__ == "__main__":
    if next(options(), None) is not None:
        raise ValueError("full graph has a connected selection")
    cases = 0
    for x in sorted({u for v, w, t in A for u in (v, w)}):
        for col in [0, 1] if x[0] in "BD" else [None]:
            solutions = list(
                options(x if col is None else None, x if col is not None else None, col)
            )
            if not solutions:
                raise ValueError((x, col))
            cases += 1
    if cases != 20:
        raise ValueError(cases)
    print(
        "OK connected choices on the 16-node pattern: none intact, witnesses for all 20 deletion cases"
    )
