#!/usr/bin/env python3
"""Optional second pass using Lean.Environment.replay on the local declarations."""
import os
from pathlib import Path
import subprocess
import tempfile
from replay import compile_modules, here, lean, regenerate, sources


def recheck(folder):
    env = dict(os.environ, LEAN_NUM_THREADS="1", TMPDIR=str(folder))
    paths = [str(folder)]
    for p in os.environ.get("LEAN_PATH", "").split(os.pathsep):
        if p and Path(p).resolve() != here / ".build":
            paths.append(str(Path(p).resolve()))
    env["LEAN_PATH"] = os.pathsep.join(paths)
    if os.path.isabs(lean):
        env["PATH"] = str(Path(lean).parent) + os.pathsep + env["PATH"]
    run = subprocess.run(
        [lean, "-j1", "--run", "KernelCheck.lean", *sources(["Main"])],
        cwd=here, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    if "PANIC" in run.stdout or "error:" in run.stdout:
        raise SystemExit("Unexpected kernel diagnostic")
    for name in ("Cubic.girth_eight", "Cubic.prescribed_girth", "Cubic.every_girth"):
        if not any(line.startswith(name + " #[") for line in run.stdout.splitlines()):
            raise SystemExit("Missing kernel result for " + name)


if __name__ == "__main__":
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0")
    print(version, flush=True)
    regenerate()
    with tempfile.TemporaryDirectory(dir=here, prefix="kernel-") as work:
        compile_modules(Path(work), sources(["Main"]))
        recheck(Path(work))
