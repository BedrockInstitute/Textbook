"""Focused tests for prose conventions enforced by lint-prose.py."""

import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch


SPEC = importlib.util.spec_from_file_location(
    "lint_prose", Path(__file__).resolve().parents[1] / "gate/lint-prose.py")
lint_prose = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(lint_prose)
from outcrop.core import prose_lint as prose_rules
from outcrop.core.math_lint import inline_math


class BedrockProsePolicyTests(unittest.TestCase):
    def test_docs_only_preserves_non_source_checks_without_rechecking_masters(self):
        root = Path(__file__).resolve().parents[2]
        doc, master = root / 'README.md', root / 'src/Base/Prelude.lagda.md'
        with patch.object(lint_prose, 'target_files', return_value=[str(doc), str(master)]), \
                patch.object(lint_prose, 'analyze', return_value=('', [], [])) as analyze, \
                patch.object(lint_prose, 'check_shared_cjk') as shared:
            self.assertEqual(lint_prose.main(['--check', '--docs-only']), 0)
            self.assertEqual(analyze.call_count, 1)
            self.assertEqual(analyze.call_args.args[1], str(doc))
            shared.assert_not_called()

    def test_opening_chapters_math_uses_figure_convention_or_explicit_approval(self):
        root = Path(__file__).resolve().parents[2]
        figure_count = approved_count = 0
        for name in ('Prelude', 'DoubleNegationSheaf', 'InternalClassical', 'Resizing'):
            chapter = f'Base/{name}.lagda.md'
            path = root / 'src' / chapter
            text = path.read_text()
            with self.subTest(chapter=chapter):
                self.assertNotIn(chapter, lint_prose._MATH_TEMPORARY)
                self.assertFalse(any('inline LaTeX' in hit.message for hit in lint_prose.analyze(text, path)[2]))
                for item in inline_math(text):
                    if item.figure_reference:
                        figure_count += 1
                    else:
                        self.assertIn(item.fingerprint, lint_prose._MATH_APPROVALS.get(chapter, ()))
                        approved_count += 1
        # The trilingual Fin-figure legend moved into the Fin introduction,
        # removing one figure-reference math paragraph per edition. Deleting
        # Base.Choice then removed its 15 figure-reference math paragraphs.
        # The cutover replaced Base.Classical by Base.DoubleNegationSheaf as
        # the fourth chapter, whose figure-reference paragraphs count here.
        # Base.Resizing replaced Base.Impredicativity. The atomic restructure
        # made the two excluded-middle chapters strict as well. Route-2 wave M5a
        # dissolved the chapter on excluded middle one level up (its 15 went to
        # dev/findings), renamed the chapter on internal excluded middle to
        # Base.InternalClassical (none) and removed the inner/outer-part and
        # atom-map figures of Base.Resizing (57 to 27), which joins the 12 of
        # Base.DoubleNegationSheaf. Route-2 wave M6a added the summary figures
        # of the three Base chapters, the chain, the sheaf-lift and grid
        # figures and the closing figure of Base, each with a figure paragraph
        # (DoubleNegationSheaf 12 to 21, InternalClassical 0 to 24, Resizing
        # 27 to 85). Wave W5 wrote the marked operators of the two summary
        # paragraphs as inline Agda instead of KaTeX accents
        # (DoubleNegationSheaf 21 to 15, InternalClassical 24 to 15). The craft
        # revision after the prose-craft guide rewrote figure paragraphs
        # (DoubleNegationSheaf 15 to 18, Resizing 85 to 81).
        self.assertEqual((figure_count, approved_count), (114, 9))

    def test_inline_math_deferrals_end_on_human_review_not_content_edits(self):
        root = Path(__file__).resolve().parents[2]
        strict = {'Origin.lagda.md', 'Base/Prelude.lagda.md',
                  'Base/DoubleNegationSheaf.lagda.md', 'Base/InternalClassical.lagda.md',
                  'Base/Resizing.lagda.md'}
        self.assertFalse(strict.intersection(lint_prose._MATH_TEMPORARY))
        for chapter in lint_prose._MATH_TEMPORARY:
            with self.subTest(chapter=chapter):
                path = root / 'src' / chapter
                text = path.read_text()
                self.assertFalse(any('inline LaTeX' in hit.message for hit in lint_prose.analyze(text, path)[2]))
                self.assertFalse(any('inline LaTeX' in hit.message for hit in lint_prose.analyze(text + '\n', path)[2]))
                with patch.dict(lint_prose._MATH_TEMPORARY, {chapter: False}):
                    self.assertTrue(any('allowance expired' in hit.message for hit in lint_prose.analyze(text, path)[2]))
        # Even an unchanged opening chapter cannot inherit a later chapter's deferral.
        text = 'Compare $x$.\n'
        self.assertTrue(any('inline LaTeX' in hit.message for hit in lint_prose.analyze(text, root / 'src/Base/Prelude.lagda.md')[2]))

    def test_refined_semantics_needs_no_inline_math_deferral(self):
        root = Path(__file__).resolve().parents[2]
        chapter = 'FOL/Semantics.lagda.md'
        path = root / 'src' / chapter
        self.assertNotIn(chapter, lint_prose._MATH_TEMPORARY)
        self.assertFalse(inline_math(path.read_text()))
        self.assertFalse(lint_prose.analyze(path.read_text(), path)[2])

    def test_legacy_inventory_matches_exact_old_line_only(self):
        import hashlib

        chapter = 'V/CantorBernstein.lagda.md'
        line = 'The statement says x lies in the image of g.'
        legacy = {chapter: {hashlib.sha256(line.encode()).hexdigest()}}
        self.assertEqual(lint_prose.new_bare_variable_violations(line, chapter, legacy), [])
        self.assertTrue(lint_prose.new_bare_variable_violations(line + '\n' + line, chapter, legacy))
        changed = line.replace('says x', 'asserts x')
        self.assertTrue(lint_prose.new_bare_variable_violations(changed, chapter, legacy))


    def test_numbered_registry_labels_are_scoped_and_still_require_code(self):
        text = '**Theorem 0** Text.\n\n```agda\nopen import Base.Resizing public using ( Separated )\n```\n\n'
        self.assertEqual(lint_prose.theorem_label_violations(text, 'src/Origin.lagda.md'), [])
        self.assertTrue(lint_prose.theorem_label_violations(text, 'src/Base/Resizing.lagda.md'))
        self.assertEqual(prose_rules.statement_violations(text), [])
        self.assertTrue(prose_rules.statement_violations(text.replace('```agda', '```text')))
        self.assertTrue(lint_prose.theorem_label_violations(text.replace('Theorem', 'Lemma'), 'src/Origin.lagda.md'))
