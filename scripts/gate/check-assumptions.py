#!/usr/bin/env python3
"""Check the assumption policy of the literate Agda in src/.

The metatheory assumes no excluded-middle or choice principle. Excluded-middle
principles (LEM, WLEM, LEM♯) are studied only as explicit hypotheses of lemmas,
in the chapters that compare them with internal classical logic and with the
resizing principles. The policy data lives in site/assumption-policy.json. The
gate fails on:

1. a module whose parameters (the telescope of a ``module … where`` line,
   anonymous ``module _ (…) where`` blocks included) mention an
   excluded-middle principle, a choice principle or a ``lem`` binder;
2. a mention of an excluded-middle principle, in Agda code or in an inline
   ``{.Agda}`` span, outside the allowed chapters;
3. a ``postulate``, the retired ``Base.Classical`` module, a choice principle
   or a ``lem`` identifier anywhere in Agda code.

An allowed chapter whose module name contains ``LEM`` itself is listed under
``chapter_names`` in the policy (no present chapter is). A reference to such a
module name, as in ``open import Base.SomeLEM``, is not a mention of a
principle: the module name is removed from the token before the excluded-middle
pattern is applied, so a qualified principle such as ``Base.SomeLEM.LEM`` is
still found.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
SOURCE_ROOT = ROOT / "src"
POLICY_PATH = ROOT / "site" / "assumption-policy.json"
AGDA_SUFFIX = ".lagda.md"

TOKEN_RE = re.compile(r"[^\s(){};\"@]+")
INLINE_AGDA_RE = re.compile(r"`([^`\n]+)`\{\.Agda[^}]*\}")
LINE_COMMENT_RE = re.compile(r"(?:(?<=[\s(){};])|^)--.*$")
MODULE_RE = re.compile(r"^[ \t]*(?:private[ \t]+|open[ \t]+)?module[ \t]+(\S+)", re.MULTILINE)
WHERE_RE = re.compile(r"(?<![^\s(){};])where(?![^\s(){};])")


@dataclass(frozen=True)
class Policy:
    em_pattern: re.Pattern[str]
    em_allowed: frozenset[str]
    em_chapters: tuple[str, ...]
    choice_pattern: re.Pattern[str]
    keywords: frozenset[str]
    modules: frozenset[str]
    identifiers: frozenset[str]


def load_policy(path: Path = POLICY_PATH) -> Policy:
    data = json.loads(path.read_text(encoding="utf-8"))
    em = data["excluded_middle"]
    forbidden = data["forbidden_everywhere"]
    return Policy(
        em_pattern=re.compile(em["pattern"]),
        em_allowed=frozenset(em["allowed_modules"]),
        em_chapters=tuple(em.get("chapter_names", ())),
        choice_pattern=re.compile(data["choice"]["pattern"]),
        keywords=frozenset(forbidden["keywords"]),
        modules=frozenset(forbidden["modules"]),
        identifiers=frozenset(forbidden["identifiers"]),
    )


def module_name(path: Path, source_root: Path) -> str:
    return path.relative_to(source_root).as_posix()[: -len(AGDA_SUFFIX)].replace("/", ".")


def split_source(text: str) -> tuple[list[tuple[int, str]], list[tuple[int, str]]]:
    """Return the Agda code lines and the prose lines, with line numbers.

    Block comments are blanked in the code, keeping line numbers.
    """
    code: list[tuple[int, str]] = []
    prose: list[tuple[int, str]] = []
    in_code = False
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if not in_code and stripped == "```agda":
            in_code = True
            continue
        if in_code and stripped == "```":
            in_code = False
            continue
        (code if in_code else prose).append((number, line))
    return _strip_comments(code), prose


def _strip_comments(lines: list[tuple[int, str]]) -> list[tuple[int, str]]:
    result: list[tuple[int, str]] = []
    depth = 0
    for number, line in lines:
        out = []
        i = 0
        while i < len(line):
            if line.startswith("{-", i):
                depth += 1
                i += 2
            elif depth and line.startswith("-}", i):
                depth -= 1
                i += 2
            else:
                out.append(" " if depth else line[i])
                i += 1
        result.append((number, LINE_COMMENT_RE.sub("", "".join(out))))
    return result


def tokens(line: str) -> list[str]:
    return TOKEN_RE.findall(line)


def telescopes(code: list[tuple[int, str]]) -> list[tuple[int, str, str]]:
    """Return (line, module name, telescope) for each module declaration."""
    joined = "\n".join(line for _, line in code)
    starts = [0]
    for _, line in code:
        starts.append(starts[-1] + len(line) + 1)
    result = []
    for match in MODULE_RE.finditer(joined):
        rest = joined[match.end():]
        if rest.lstrip().startswith("="):
            continue
        where = WHERE_RE.search(rest)
        if where is None:
            continue
        index = next(i for i, s in enumerate(starts) if s > match.start()) - 1
        result.append((code[index][0], match.group(1), rest[: where.start()]))
    return result


def mentions_em(token: str, policy: Policy) -> bool:
    """Whether a token mentions an excluded-middle principle, ignoring chapter names."""
    for name in policy.em_chapters:
        if token == name or token.startswith(name + "."):
            token = token[len(name):]
            break
    return bool(policy.em_pattern.search(token))


def check_file(path: Path, source_root: Path, policy: Policy) -> list[str]:
    relative = path.relative_to(source_root.parent).as_posix()
    module = module_name(path, source_root)
    em_allowed = module in policy.em_allowed
    code, prose = split_source(path.read_text(encoding="utf-8"))
    problems: list[str] = []

    for number, name, telescope in telescopes(code):
        for token in tokens(telescope):
            if (mentions_em(token, policy) or policy.choice_pattern.search(token)
                    or token in policy.identifiers):
                problems.append(
                    f"{relative}:{number}: [parameter] module {name} takes `{token}` as a parameter")

    for number, line in code:
        for token in tokens(line):
            if token in policy.keywords:
                problems.append(f"{relative}:{number}: [forbidden] `{token}` in `{line.strip()}`")
            if token in policy.modules:
                problems.append(f"{relative}:{number}: [forbidden] module `{token}` in `{line.strip()}`")
            if token in policy.identifiers:
                problems.append(f"{relative}:{number}: [forbidden] identifier `{token}` in `{line.strip()}`")
            if policy.choice_pattern.search(token):
                problems.append(f"{relative}:{number}: [choice] `{token}` in `{line.strip()}`")
            if not em_allowed and mentions_em(token, policy):
                problems.append(
                    f"{relative}:{number}: [excluded-middle] `{token}` outside the allowed chapters")

    if not em_allowed:
        for number, line in prose:
            for span in INLINE_AGDA_RE.findall(line):
                for token in tokens(span):
                    if mentions_em(token, policy):
                        problems.append(
                            f"{relative}:{number}: [excluded-middle] `{token}` in prose outside the allowed chapters")
    return problems


def check(source_root: Path = SOURCE_ROOT, policy: Policy | None = None) -> list[str]:
    policy = policy or load_policy()
    problems: list[str] = []
    for path in sorted(source_root.rglob("*" + AGDA_SUFFIX)):
        problems.extend(check_file(path, source_root, policy))
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--source", type=Path, default=SOURCE_ROOT)
    parser.add_argument("--policy", type=Path, default=POLICY_PATH)
    args = parser.parse_args(argv)
    problems = check(args.source, load_policy(args.policy))
    if problems:
        print("assumption check failed: the metatheory assumes no excluded middle or choice")
        for problem in problems:
            print(f"  - {problem}")
        return 1
    print("assumption check: no assumed excluded middle or choice in src/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
