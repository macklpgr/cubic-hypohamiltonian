"""Check the seven local modules using Lean and an existing mathlib environment."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import re

root = Path(__file__).resolve().parent
modules = ("Switch", "Tuple", "Potential", "Bridge", "Orders", "Ends", "Selections")
allowed = {"propext", "Classical.choice", "Quot.sound"}
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.24.0," not in version:
    raise SystemExit("Expected Lean 4.24.0, found " + version)
print(version, flush=True)
total = 0
with TemporaryDirectory(prefix="cubic-") as tmp:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([tmp, env.get("LEAN_PATH", "")])
    for name in modules:
        source = name + ".lean"
        expected = re.findall(r"^#print axioms (\w+)$", (root/source).read_text(), re.M)
        run = subprocess.run(["lean", "-j1", "-o", str(Path(tmp)/(name+".olean")), source],
                             cwd=root, env=env, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", run.stdout, re.M)
        if not rows or [decl.split(".")[-1] for decl, _ in rows] != expected:
            raise SystemExit("Audit count or names failed for " + source)
        for decl, names in rows:
            if set(names.split(", ")) - allowed:
                raise SystemExit("Unexpected dependency in " + decl)
        total += len(rows)
print(f"Checked {total} declarations in {len(modules)} modules.")
