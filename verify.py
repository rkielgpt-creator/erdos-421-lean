#!/usr/bin/env python3
"""Modern repeatable local verification; historical driver is archived separately."""
import subprocess
import shutil
from pathlib import Path

root = Path(__file__).resolve().parent
lake = shutil.which("lake")
if not lake:
    raise SystemExit("Install the pinned Lean toolchain and put lake on PATH.")
with (root / "verification-local.log").open("w", encoding="utf-8") as log:
    for args in [
        ["build", "Erdos421", "Kielhorn421Challenge", "Kielhorn421Solution"],
        ["env", "lean", "AuditSolution.lean"],
    ]:
        line = "lake " + " ".join(args)
        print(line, flush=True)
        log.write(line + "\n")
        log.flush()
        p = subprocess.Popen([lake, *args], cwd=root, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for line in p.stdout:
            print(line, end="", flush=True)
            log.write(line)
        if p.wait():
            raise SystemExit(p.returncode)
    batch = ["python3", str(root / "provenance/rebuild-2026-12-24/audit-batches.py"), str(root), str(root / "verification-batches")]
    subprocess.run(batch, cwd=root, check=True)
    print("PASS: local source build and axiom audits. Conditional result; not Palomar registration.")
