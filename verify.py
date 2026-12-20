#!/usr/bin/env python3
"""Run all finite Python checks from any directory. No downloads or nonstandard modules."""
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent


def run(path, *args):
    script = base / path
    subprocess.run(
        [sys.executable, "-B", script.name, *args], cwd=script.parent, check=True
    )


for n in [124, 180]:
    folder = f"../search/q{n}"
    run(
        "cert/verify.py", folder + ".edges", folder + ".cycles", "8", folder + ".labels"
    )
run("cert/test.py")
run("core/piece.py")
run("paper/wiring.py")
run("search/check_bags.py")
run("Infinite/Catalogue.py", "--check")
run("core/table.py")
run("core/test_family.py")
run("core/gp.py")
run("poles/ring.py")
