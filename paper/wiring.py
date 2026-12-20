"""Figure 1. The row and column arguments start at zero."""
from pathlib import Path
import re
import sys

# Tree indices in AssemblyCore.lean, top row first, centre between leaves.
trees = (((3, 2, 0), (4, 1, 5)), ((9, 10, 6), (11, 7, 8)))


def ports(h, r, c):
    """Return the D and B port numbers at one leaf."""
    return r + 2 * (r ^ c ^ (1 - h)), (r if c else h) + 2 * (r ^ (h * c))


def check():
    root = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(root / "Infinite"))
    from AssemblyPlans import wiring

    diagram = []
    for h, rows in enumerate(trees):
        diagram.append((rows[0][1], rows[1][1]))
        for r, row in enumerate(rows):
            for c in range(2):
                d, b = ports(h, r, c)
                v = row[2 * c]
                diagram.extend(
                    [(row[1], v), (v, 12 + 4 * (2 * h + 1) + d), (v, 12 + 8 * c + b)]
                )
    code = (root / "Infinite/AssemblyCore.lean").read_text()
    lines = code.split("def wiring : Edges Node :=", 1)[1].split("def treeLab", 1)[0]
    nodes = [
        int(x) if x else 12 + 4 * int(i) + int(p)
        for x, i, p in re.findall(r"tree (\d+)|pin (\d+) (\d+)", lines)
    ]
    lean = list(zip(nodes[::2], nodes[1::2]))
    if (
        lean != wiring
        or len(lean) != 26
        or sorted(map(sorted, lean)) != sorted(map(sorted, diagram))
    ):
        raise ValueError("Figure 1 differs from the formal wiring")
    print("OK Figure 1 matches all 26 formal edges, including all 16 port numbers")


if __name__ == "__main__":
    check()
