#!/usr/bin/env python3
"""Rebuild every local dependency and audit the two graph theorems."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import re
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
allowed = {"propext", "Classical.choice", "Quot.sound"}
lean = os.environ.get("LEAN", "lean")
reports = re.compile(
    r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M
)


def sources(targets):
    """Topologically order the local imports. Bridge is the routing module."""
    order = {}

    def add(mod):
        if mod in order or mod in ("Std", "Lean") or mod.startswith("Mathlib."):
            return
        folder = (
            root / "routing" if mod in {"Bridge", "Orders", "Potential", "Switch", "Tuple"}
            else root / "cert" if mod in {"Projection", "Seed20"} else here
        )
        src = folder / (mod + ".lean")
        text = src.read_text()
        for dep in re.findall(r"^import\s+([\w.]+)", text, re.M):
            add(dep)
        order[mod] = src

    for target in targets:
        add(target)
    return order


def regenerate():
    subprocess.run([sys.executable, "-B", "Catalogue.py", "--check"], cwd=here, check=True)
    for folder, script, args, output in [
        (root / "cert", "make_lean.py", ["20"], "Seed20.lean"),
        (here, "AssemblyPlans.py", [], "AssemblyPlans.lean"),
    ]:
        raw = subprocess.check_output([sys.executable, "-B", script, *args], cwd=folder)
        if raw != (folder / output).read_bytes():
            raise SystemExit("Generated source mismatch in " + output)
        print("Regenerated " + output + " byte for byte.", flush=True)


def compile_modules(build, order):
    paths = [str(build)]
    for path in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if path:
            d = Path(path).resolve()
            if d != here / ".build" and d != here:
                paths.append(str(d))
    env = dict(os.environ, LEAN_NUM_THREADS="1", TMPDIR=str(build), LEAN_PATH=os.pathsep.join(paths))
    audited = {}
    for mod, src in order.items():
        text = src.read_text()
        if re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s", text, re.M):
            raise SystemExit("Review disallowed token in " + src.name)
        (build / src.name).write_bytes(src.read_bytes())
        ps = subprocess.run(
            [lean, "-j1", "-o", mod + ".olean", src.name],
            cwd=build, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if ps.returncode:
            print(ps.stdout, flush=True)
            ps.check_returncode()
        rows = reports.findall(ps.stdout)
        expected = re.findall(r"^#print axioms ([\w.₀₁₂₃']+)", text, re.M)
        if len(rows) != len(expected):
            raise SystemExit("Missing axiom reports in " + src.name + "\n" + ps.stdout)
        for (name, deps), expected_name in zip(rows, expected):
            if not (name == expected_name or name.endswith("." + expected_name)):
                raise SystemExit(f"Expected {expected_name}, got {name}")
            if deps and set(deps.split(", ")) - allowed:
                raise SystemExit(f"Unexpected dependencies for {name}: {deps}")
            audited[name] = deps
        print("Checked " + src.name, flush=True)
        if ps.stdout.strip():
            print(ps.stdout.rstrip(), flush=True)
    return audited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--edge-only", action="store_true", help="stop at the edge-selection formulation")
    args = parser.parse_args()
    v = subprocess.check_output([lean, "--version"], text=True).strip()
    print(v, flush=True)
    if "version 4.24.0," not in v:
        raise SystemExit("Expected Lean 4.24.0")
    regenerate()
    targets = ["Families", "CutsAudit", "SafeAudit"]
    expected = ["Cubic.everyEvenEight", "Cubic.prescribed"]
    if not args.edge_only:
        targets.append("Main")
        expected += ["Cubic.girth_eight", "Cubic.prescribed_girth", "Cubic.every_girth"]
    order = sources(targets)
    with TemporaryDirectory(dir=here, prefix="clean-") as d:
        results = compile_modules(Path(d), order)
    for name in expected:
        if name not in results:
            raise SystemExit("Missing final theorem " + name)
    print(f"Checked {len(order)} modules and {len(results)} distinct axiom reports.")
    print("Final declarations")
    for name in expected:
        print(f"  {name}  [{results[name]}]")


if __name__ == "__main__":
    main()
