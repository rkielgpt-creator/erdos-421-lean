#!/usr/bin/env python3
"""Check every project source with the Lake kernel-checking driver.

Independent modules run in separate processes. Dependencies finish before
their users start, so no process imports an object file being rewritten.
The complete output is flushed to verification.log after every module.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys


def main():
    project = Path(__file__).resolve().parent
    lake = os.environ.get("ERDOS421_LAKE") or shutil.which("lake")
    if not lake:
        raise SystemExit("Install the pinned Lean toolchain and Lake first.")
    sources = {
        "Erdos421." + path.stem: path
        for path in (project / "Erdos421").glob("*.lean")
    }
    sources.update({"Erdos421": project / "Erdos421.lean", "Audit": project / "Audit.lean"})
    dependencies = {
        name: set(re.findall(r"^import\s+(\S+)", path.read_text(), re.M)) & sources.keys()
        for name, path in sources.items()
    }
    completed = set()
    pending = set(sources)

    def check(name):
        return subprocess.run(
            [lake, "-d", str(project), "run", "checkModule", name],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False,
        )

    with (project / "verification.log").open("w") as log:
        def record(name, result):
            log.write(result.stdout)
            log.write(result.stderr)
            log.flush()
            if result.returncode:
                log.write(f"FAILED {name}: exit code {result.returncode}\n")
                log.flush()
                raise RuntimeError(f"{name} failed; see verification.log")
            print("CHECKED " + name, flush=True)
            completed.add(name)

        # Warm Lake's configuration cache before starting independent checks.
        first = "Erdos421.Core"
        assert not dependencies[first]
        record(first, check(first))
        pending.remove(first)

        with ThreadPoolExecutor(max_workers=3) as executor:
            active = {}
            while pending or active:
                ready = sorted(name for name in pending if dependencies[name] <= completed)
                for name in ready[:3 - len(active)]:
                    active[executor.submit(check, name)] = name
                    pending.remove(name)
                if not active:
                    raise RuntimeError("Cyclic or missing project imports")
                finished, _ = wait(active, return_when=FIRST_COMPLETED)
                for future in finished:
                    name = active.pop(future)
                    record(name, future.result())
        assert completed == set(sources)
        message = "PASS: all included modules and the axiom audit passed; main theorem verified conditional on JiaShortIntervalBound and CCDNPlaneBound."
        log.write(message + "\n")
        log.flush()
        print(message, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
