"""Regenerate the data-dependent sources, then check the proof in a clean Lean environment."""
from pathlib import Path
import os, re, subprocess, sys, tempfile

here = Path(__file__).resolve().parent
cert = here.parent / "cert"
allowed = {"propext", "Classical.choice", "Quot.sound"}
lean = os.environ.get("LEAN", "lean")
version = subprocess.check_output([lean, "--version"], text=True).strip()
print(version, flush=True)
if "version 4.24.0," not in version:
    raise SystemExit("Expected Lean 4.24.0")
for folder, script, args, out in [
    (here, "generate.py", ["--stdout"], "Eight"),
    (cert, "make_actual.py", [], "Actual"),
    (cert, "make_lean.py", ["20"], "Seed20"),
]:
    b = subprocess.check_output([sys.executable, "-B", script, *args], cwd=folder)
    if b != (folder / (out + ".lean")).read_bytes():
        raise SystemExit("Generated source mismatch in " + out)
print("Sources match q124 and the proof generator.", flush=True)
with tempfile.TemporaryDirectory(dir=here, prefix="replay-") as tmp:
    env = os.environ.copy()
    env.update(LEAN_PATH=tmp, TMPDIR=tmp, LEAN_NUM_THREADS="1")
    count = 0
    for folder, mod in [
        (cert, "Projection"),
        (cert, "Seed20"),
        (cert, "Actual"),
        (here, "Eight"),
        (here, "Combine"),
        (cert, "Bridge"),
    ]:
        src = folder / (mod + ".lean")
        srcTmp = Path(tmp) / src.name
        srcTmp.write_bytes(src.read_bytes())
        expected = re.findall(r"^#print axioms (\w+)$", src.read_text(), re.M)
        result = subprocess.run(
            [lean, "-j1", "-o", mod + ".olean", src.name],
            cwd=tmp,
            env=env,
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        rows = re.findall(
            r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
            result.stdout,
            re.M,
        )
        if not rows or [name.split(".")[-1] for name, deps in rows] != expected:
            raise SystemExit("Missing axiom report in " + mod)
        for name, deps in rows:
            if deps and set(deps.split(", ")) - allowed:
                raise SystemExit("Unexpected dependency in " + name)
        count += len(rows)
    if rows[-1][0] != "Eight.hypohamiltonian124":
        raise SystemExit("Missing final theorem")
    print("Verified", count, "declarations across six modules.")
