"""Check all residues and repeated insertions against the standalone verifier."""
from pathlib import Path
import sys, tempfile
from family import save

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "cert"))
from verify import verify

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
