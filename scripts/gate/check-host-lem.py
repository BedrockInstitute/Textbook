#!/usr/bin/env python3
"""Check that the literate Agda in src/ uses no host excluded middle.

The metatheory assumes only the resizing of propositions; classical logic
holds inside the double-negation sheaves, not in the host. This gate fails on
any reference to a host LEM in Agda code: the LEM type or a `lem` parameter,
the retired Base.Classical module, or a set-choice principle.
"""

from __future__ import annotations

import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOT = ROOT / "src"
FORBIDDEN = re.compile(
    r"(?<![\w-])(?:LEM[\w→←]*|lem|lemℓ|SetChoice[\w→←]*|Base\.Classical)(?![\w-])"
)


def code_lines(path: Path):
    in_code = False
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if line.strip() == "```agda":
            in_code = True
            continue
        if in_code and line.strip() == "```":
            in_code = False
            continue
        if in_code:
            yield number, line


def main() -> int:
    hits: list[str] = []
    for path in sorted(SOURCE_ROOT.rglob("*.lagda.md")):
        relative = path.relative_to(ROOT).as_posix()
        for number, line in code_lines(path):
            for match in FORBIDDEN.finditer(line):
                hits.append(f"{relative}:{number}: {match.group(0)} in `{line.strip()}`")
    if hits:
        print("host-LEM check failed: the metatheory must not assume excluded middle")
        for hit in hits:
            print(f"  - {hit}")
        return 1
    print("host-LEM check: no host excluded middle in src/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
