#!/usr/bin/env python3
"""Verify and record the temporary forcing research acceptance (see README.md).

verify   Static checks: exact safe headers, forbidden constructs, required
         modules and witness declarations, and whether the recorded gate
         matches the current source set.
regress  Typecheck every source with the tree's check.py, then record the
         gate: date, source count, source-set digest, compiler and result.

The typecheck is the proof evidence. The witness check only confirms that each
named declaration is present in its module.
"""

import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time


here = Path(__file__).resolve().parent
root = here.parents[1]
manifest_path = here / "acceptance.json"
manifest = json.loads(manifest_path.read_text())
tree = root / manifest["tree"]
header = "{-# OPTIONS --cubical --safe --guardedness #-}"
forbidden = re.compile(
    r"\bpostulate\b|TERMINATING|NO_POSITIVITY_CHECK|NO_UNIVERSE_CHECK"
    r"|INJECTIVE|trustMe|\{!|--rewriting|--type-in-type|--allow-unsolved"
    r"|Base\.Classical|\bLEM\b|\blem\b"
    r"|\bNullResizing\b|Base\.ResizedLEM|Base\.InternalLEM|\bSheafQuotient\b|/♯|\bsheafTruth\b"
)


def sources():
    return sorted(
        p for p in tree.rglob("*.agda") if "_build" not in p.relative_to(tree).parts
    )


def module_name(path):
    return ".".join(path.relative_to(tree).with_suffix("").parts)


def source_set_digest(paths):
    digest = hashlib.sha256()
    for path in paths:
        line = "%s  %s\n" % (
            hashlib.sha256(path.read_bytes()).hexdigest(),
            path.relative_to(tree).as_posix(),
        )
        digest.update(line.encode())
    return digest.hexdigest()


def declares(text, name):
    escaped = re.escape(name)
    patterns = [
        r"^\s*" + escaped + r"\s*:(?!:)",
        r"^\s*(?:private\s+)?module\s+" + escaped + r"\b",
        r"^\s*(?:record|data)\s+" + escaped + r"\b",
        r"^\s*" + escaped + r"\s*=",
    ]
    if any(re.search(p, text, re.MULTILINE) for p in patterns):
        return True
    # A name re-exported through an `open import ... public using (...)` list.
    for block in re.findall(r"public\s+using\s*\(([^)]*)\)", text):
        if name in re.split(r"[\s;]+", block):
            return True
    return False


def verify(manifest):
    problems = []
    paths = sources()
    for path in paths:
        text = path.read_text()
        rel = path.relative_to(root)
        if text.split("\n", 1)[0] != header:
            problems.append("%s: first line is not the exact safe header" % rel)
        for number, line in enumerate(text.splitlines(), 1):
            if forbidden.search(line):
                problems.append("%s:%d: forbidden construct" % (rel, number))
    modules = {module_name(p): p for p in paths}
    for requirement in manifest["requirements"]:
        path = modules.get(requirement["module"])
        if path is None:
            problems.append("%s: missing module %s" % (requirement["id"], requirement["module"]))
            continue
        text = path.read_text()
        for name in requirement.get("inputs", []):
            if not re.search(r"\(\s*" + re.escape(name) + r"\s*:", text):
                problems.append("%s: %s has no parameter %s"
                                % (requirement["id"], requirement["module"], name))
        for witness in requirement["witnesses"]:
            parts = witness.split(".")
            if not all(declares(text, part) for part in parts):
                problems.append("%s: %s does not declare %s"
                                % (requirement["id"], requirement["module"], witness))
    for problem in problems:
        print(problem)
    gate = manifest.get("gate")
    digest = source_set_digest(paths)
    if gate is None:
        print("gate: not recorded")
    elif gate["source_set_sha256"] != digest or gate["sources"] != len(paths):
        print("gate: stale, recorded for a different source set; run regress")
    else:
        print("gate: matches the current %d sources (%s, exit %d)"
              % (len(paths), gate["date"], gate["exit_code"]))
    print("verify: %d sources, %d requirements, %d problems"
          % (len(paths), len(manifest["requirements"]), len(problems)))
    return 1 if problems else 0


def regress(manifest):
    paths = sources()
    before = source_set_digest(paths)
    started = time.time()
    result = subprocess.call(
        [sys.executable, str(tree / "check.py")]
        + [path.relative_to(tree).with_suffix("").as_posix() for path in paths]
    )
    elapsed = round(time.time() - started, 1)
    if source_set_digest(paths) != before or sources() != paths:
        print("regress: sources changed during the run; nothing recorded")
        return 1
    if result:
        print("regress: exit %d; nothing recorded" % result)
        return result
    compiler = root / "_build/outcrop-agda/bin/outcrop-agda"
    version = subprocess.check_output([str(compiler), "--version"], text=True).splitlines()[0]
    libraries = json.loads((root / "site/agda-libraries.json").read_text())["libraries"]
    manifest["gate"] = {
        "date": datetime.date.today().isoformat(),
        "sources": len(paths),
        "source_set_sha256": before,
        "compiler": version,
        "libraries": {lib["name"]: lib["version"] for lib in libraries},
        "flags": "--safe --cubical --guardedness --no-import-sorts -WnoUnsupportedIndexedMatch",
        "ghcrts": "-A64m -I0 -M8g",
        "interfaces": "retained",
        "elapsed_seconds": elapsed,
        "exit_code": 0,
    }
    manifest_path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
    print("regress: %d sources pass in %.1f seconds; gate recorded" % (len(paths), elapsed))
    return 0


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in ("verify", "regress"):
        raise SystemExit("Usage: acceptance.py verify|regress")
    if sys.argv[1] == "verify":
        return verify(manifest)
    status = verify(manifest)
    return status or regress(manifest)


if __name__ == "__main__":
    sys.exit(main())
