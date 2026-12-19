from pathlib import Path
import sys

folder = Path(__file__).resolve().parent
prefix = folder.parent / "search" / "q124"
cycles = [
    list(map(int, r.split()))
    for r in prefix.with_suffix(".cycles").read_text().splitlines()
]
n = len(cycles)
adj = [[] for _ in cycles]
for line in prefix.with_suffix(".edges").read_text().splitlines():
    a, b = map(int, line.split())
    adj[a].append(b)
    adj[b].append(a)


def fn(name, rows):
    def tree(a, b, d):
        if a + 1 == b:
            return f"{name}Row{a}"
        m = (a + b) // 2
        return (
            f"if i < {m} then\n"
            + d
            + "  "
            + tree(a, m, d + "  ")
            + "\n"
            + d
            + "else "
            + tree(m, b, d)
        )

    defs = "".join(
        f"def {name}Row{i} : List Nat := " + str(row).replace(" ", "") + "\n"
        for i, row in enumerate(rows)
    )
    return defs + f"def {name} (i : Nat) : List Nat :=\n  " + tree(0, n, "  ") + "\n"


data = f"def n := {n}\n" + fn("adj", adj) + fn("witness", cycles)

check = "theorem allChecked (x : Nat) (hx : x < n) : checked x = true := by\n  have test : (List.range n).all checked = true := by decide +kernel\n  exact List.all_eq_true.mp test x (List.mem_range.mpr hx)\n"
src = (
    (folder / "Checks.in")
    .read_text()
    .replace("-- DATA", data)
    .replace("-- DELETIONS", check)
)
if "--stdout" in sys.argv:
    sys.stdout.write(src)
else:
    (folder / "Eight.lean").write_text(src)
