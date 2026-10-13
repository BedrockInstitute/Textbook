#!/usr/bin/env python3
"""Check named next-foundation forcing modules against the new src interfaces."""

import hashlib
import os
from pathlib import Path
import subprocess
import sys
import time


root = Path(__file__).resolve().parents[4]
os.chdir(root)
if len(sys.argv) < 2:
    raise SystemExit("Usage: check.py Forcing/Module K10/Module K11/Module ...")


def check_slots():
    """Wait until fewer than two Agda processes run machine-wide."""
    while True:
        active = sum(
            Path(p.strip()).name in {"agda", "outcrop-agda"}
            for p in subprocess.check_output(["ps", "-axo", "comm"], text=True).splitlines()
        )
        if active < 2:
            return
        print(f"Agda processes running: {active}; waiting", flush=True)
        time.sleep(10)

env = os.environ.copy()
env["GHCRTS"] = "-A64m -I0 -M8g"
env["AGDA_DIR"] = str(root / "_build/agda-home")
base = root / "research/forcing/active/next"
logs = root / "_build/forcing-validation/next"
logs.mkdir(parents=True, exist_ok=True)

for module in sys.argv[1:]:
    check_slots()
    source = base / (module + ".agda")
    if not source.is_file() or not source.resolve().is_relative_to(base):
        raise SystemExit(f"Invalid module: {module}")
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    command = [
        str(root / "_build/outcrop-agda/bin/outcrop-agda"),
        "--no-libraries", "--safe", "--cubical", "--guardedness",
        "--no-import-sorts", "-WnoUnsupportedIndexedMatch",
        "-i", str(root / "_build/route2-typecheck/src"),
        "-i", str(base), "-i", str(root / "_build/dependencies/cubical-0.9"),
        str(source),
    ]
    log = logs / ("forcing-" + module.replace("/", "-") + ".log")
    with log.open("w") as output:
        result = subprocess.call(command, env=env, stdout=output, stderr=subprocess.STDOUT)
    print(f"{module}: exit {result}; log {log.relative_to(root)}", flush=True)
    if result:
        print(log.read_text()[-8000:])
        raise SystemExit(result)
    if hashlib.sha256(source.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Source changed during check: {module}")
    log.with_suffix(".sha256").write_text(f"{digest}  {source.relative_to(root)}\n")
