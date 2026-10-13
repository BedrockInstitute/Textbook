"""Tests for the assumption gate, scripts/gate/check-assumptions.py."""

import dataclasses
import importlib.util
import sys
import tempfile
import unittest
from pathlib import Path


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "check_assumptions", HERE.parent / "gate" / "check-assumptions.py"
)
CHECK = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
sys.modules[SPEC.name] = CHECK
SPEC.loader.exec_module(CHECK)

POLICY = CHECK.load_policy()
ALLOWED = "Base.Resizing"


def write(root: Path, name: str, code: str, prose: str = "") -> None:
    path = root / (name.replace(".", "/") + ".lagda.md")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(prose + "\n```agda\n" + code + "\n```\n", encoding="utf-8")


class AssumptionGateTests(unittest.TestCase):
    def problems(self, files: dict[str, str | tuple[str, str]], policy=POLICY) -> list[str]:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "src"
            for name, body in files.items():
                code, prose = body if isinstance(body, tuple) else (body, "")
                write(root, name, code, prose)
            return CHECK.check(root, policy)

    def assertRule(self, problems: list[str], rule: str) -> None:
        self.assertTrue(any(f"[{rule}]" in p for p in problems), problems)

    def test_real_tree_passes(self):
        self.assertEqual(CHECK.check(), [])

    def test_policy_allows_exactly_the_classical_and_resizing_chapters(self):
        self.assertEqual(POLICY.em_allowed, {"Base.InternalClassical", "Base.Resizing"})

    # No present chapter name contains LEM, so the chapter-name exemption is unused.
    def test_no_present_chapter_name_needs_the_exemption(self):
        self.assertEqual(POLICY.em_chapters, ())
        self.assertFalse(any(CHECK.mentions_em(name, POLICY) for name in POLICY.em_allowed))

    def test_import_of_excluded_middle_chapter_passes(self):
        problems = self.problems({"L.Other": "open import Base.Resizing using ( Separated )\n"
                                             "open import Base.InternalClassical using ( byCases₀ )"})
        self.assertEqual(problems, [])

    def test_qualified_principle_through_chapter_name_fails(self):
        problems = self.problems({"L.Other": "x = Base.InternalClassical.LEM"})
        self.assertRule(problems, "excluded-middle")

    # The exemption mechanism for a chapter whose own name contains LEM.
    def test_chapter_name_exemption_mechanism(self):
        policy = dataclasses.replace(POLICY, em_allowed=frozenset({"Base.SomeLEM"}),
                                     em_chapters=("Base.SomeLEM",))
        self.assertEqual(self.problems({"L.Other": "open import Base.SomeLEM using ( x )"}, policy), [])
        self.assertRule(self.problems({"L.Other": "y = Base.SomeLEM.LEM"}, policy), "excluded-middle")

    def test_lowercase_prefixed_principle_name_fails(self):
        problems = self.problems({"L.Other": "x = lowerLEM"})
        self.assertRule(problems, "excluded-middle")

    # Rule 1: no module takes an assumption as a parameter.
    def test_excluded_middle_parameter_fails_even_in_allowed_chapter(self):
        problems = self.problems({ALLOWED: "module M {ℓ : Level} (em : LEM ℓ) where\n  x = em"})
        self.assertRule(problems, "parameter")

    def test_anonymous_multiline_telescope_fails(self):
        problems = self.problems({ALLOWED: "module _ {ℓ : Level}\n  (wem : WLEM (ℓ-suc ℓ)) where"})
        self.assertRule(problems, "parameter")

    def test_derived_principle_parameter_fails(self):
        for principle in ("LEM♯ ℓ", "LEM (ℓ-suc ℓ)", "WLEM ℓ"):
            with self.subTest(principle=principle):
                problems = self.problems({ALLOWED: f"private module P (h : {principle}) where"})
                self.assertRule(problems, "parameter")

    def test_choice_parameter_fails(self):
        problems = self.problems({"A": "module A (ac : AC ℓ) where"})
        self.assertRule(problems, "parameter")

    def test_resizing_parameter_passes(self):
        problems = self.problems({"A": "module A {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where"})
        self.assertEqual(problems, [])

    def test_module_application_is_not_a_telescope(self):
        problems = self.problems({"A": "module M = N nr Ω♯r using ( x )\nwhere-free = x"})
        self.assertEqual(problems, [])

    # Rule 2: excluded middle is mentioned only in the allowed chapters.
    def test_hypothesis_in_allowed_chapter_passes(self):
        code = "LEM→WLEM : ∀ {ℓ} → LEM ℓ → WLEM ℓ\nLEM→WLEM em P = em (¬ P)"
        self.assertEqual(self.problems({ALLOWED: code}), [])

    def test_mention_outside_allowed_chapters_fails(self):
        problems = self.problems({"V.Model": "f : ∀ {ℓ} → LEM ℓ → ⊤₀"})
        self.assertRule(problems, "excluded-middle")

    def test_derived_name_outside_allowed_chapters_fails(self):
        problems = self.problems({"Origin": "open import Base.Resizing using ( WLEM→StableResizing )"})
        self.assertRule(problems, "excluded-middle")

    def test_inline_span_outside_allowed_chapters_fails(self):
        prose = "<!--en-->\nWe use `WLEM ℓ`{.Agda} here.\n<!--/-->\n"
        problems = self.problems({"A": ("a = tt", prose)})
        self.assertRule(problems, "excluded-middle")

    def test_theorem_names_and_comments_pass(self):
        code = ("open import Base.Resizing using ( Separated )\nopen import Base.InternalClassical using ( excluded-middle₀ )\n"
                "-- LEM is not used here\n{- nor WLEM -}\nx = excluded-middle₀")
        self.assertEqual(self.problems({"Origin": code}), [])

    # Rule 3: no postulate, retired module, choice principle or lem anywhere.
    def test_postulate_fails_everywhere(self):
        problems = self.problems({ALLOWED: "postulate\n  ax : ⊥₀"})
        self.assertRule(problems, "forbidden")

    def test_retired_classical_module_fails(self):
        problems = self.problems({"A": "open import Base.Classical using ( LEM )"})
        self.assertRule(problems, "forbidden")

    def test_set_choice_fails_everywhere(self):
        problems = self.problems({ALLOWED: "f : SetChoice ℓ → ⊤₀"})
        self.assertRule(problems, "choice")

    def test_lem_identifier_fails_everywhere(self):
        problems = self.problems({ALLOWED: "f : ∀ {ℓ} → LEM ℓ → ⊤₀\nf lem = tt"})
        self.assertRule(problems, "forbidden")


if __name__ == "__main__":
    unittest.main()
