# Inline Agda scope fixes: the remaining chapters

Scope: every chapter under `src/` except `src/L/Coding/`, `src/L/GCH/`,
`src/L/GCH.lagda.md` and `src/Origin.lagda.md`. Prose only; no Agda code,
configuration, allowance or lint rule was changed.

## Result

`outcrop lint` reported 393 `inline-agda-scope` warnings in these chapters
before the edits and 0 after. No other lint warning appears for these paths
after the edits. The scope inventory lists only placeholders for these
chapters, and the evidence of all 123 chapters is fresh.

| Chapter | Before | After |
| --- | ---: | ---: |
| Base/DoubleNegationSheaf | 9 | 0 |
| Base/Prelude | 24 | 0 |
| Base/ResizedLEM | 15 | 0 |
| FOL/Absoluteness | 24 | 0 |
| FOL/ZFStructure | 18 | 0 |
| L/Absoluteness | 3 | 0 |
| L/Axioms/Infinity | 6 | 0 |
| L/CantorBernstein | 9 | 0 |
| L/CardinalAbove | 12 | 0 |
| L/Choice/CanonicalNames | 12 | 0 |
| L/Choice/EarliestDisagreement | 21 | 0 |
| L/Choice/FiniteStageOrders | 3 | 0 |
| L/Choice/InternalWellOrder | 12 | 0 |
| L/Choice/LimitStageOrder | 12 | 0 |
| L/Choice/NameComparison | 3 | 0 |
| L/Choice/OrderTable | 3 | 0 |
| L/Choice/StageOrderAdequacy | 3 | 0 |
| L/Choice/StageOrders | 15 | 0 |
| L/Choice/Transversal | 6 | 0 |
| L/Constructible | 3 | 0 |
| L/Definability | 3 | 0 |
| L/DefinableInjection | 3 | 0 |
| L/FormulaReflection | 3 | 0 |
| L/Model | 18 | 0 |
| L/Mostowski | 39 | 0 |
| L/Ordinal/SquareLaw | 27 | 0 |
| L/Ordinal/Stages | 9 | 0 |
| L/Recursion | 6 | 0 |
| L/Recursion/Graph | 3 | 0 |
| L/WellOrder/Base | 9 | 0 |
| V/CantorBernstein | 15 | 0 |
| V/Collapse | 3 | 0 |
| V/Constructions | 3 | 0 |
| V/Hierarchy | 12 | 0 |
| V/Model | 12 | 0 |
| V/Presentation | 15 | 0 |
| Total | 393 | 0 |

## Fixes by class

Before the edits, the 393 warnings were 303 book names (a), 54 unknown names
(b) and 36 library names (c).

Book names (a). Most were names that the chapter reaches through a module
alias or an imported module, so the prose now cites the qualified in-scope
name that the code uses:

- `W.isPropAcc♯`, `W.nullAcc♯`, `W.access (foundationV x) y r` in
  V/Hierarchy; `W.Rec`, `W.RecLaw`, `W.RecLaw.rec-eq`, `W.access (wf p) z`
  and `W.isPropAcc♯` in L/Mostowski; `W.acc`, `W₁.acc`, `W≺.acc` and
  `W.nullAcc♯` in L/Ordinal/SquareLaw; `WV.acc` in L/Choice/CanonicalNames.
- `Sheafified.isPropAcc♯`, `Sheafified.nullAcc♯` and `Sheafified.Acc♯` in
  L/CardinalAbove, L/Choice/CanonicalNames and L/Choice/StageOrders.
- `Precedes.PrecedesAt-out`, `Precedes.PrecedesAt-in` and
  `FinOf.finSetL` in L/Choice/EarliestDisagreement; `St.LeastOf` and
  `t₁ NM.≺ₙ t₂` in L/Choice/InternalWellOrder; `NM.names-complete`,
  `NM.leastName` and `NM.≺ₙ-trans` in L/Choice/StageOrders;
  `Adequacy.Keys` and `Ad.Keys` in L/Choice/LimitStageOrder; `Table.Build`,
  `Family.bornAt` and `B.orderL-rep`, `B.orderL-fill` in the other choice
  chapters.
- `Small.small`, `Small.small-inj` and `MutualInjL.mutual→bijection` in
  L/CantorBernstein; `SemanticsM.At` in L/Definability; `Lad.top` in
  L/FormulaReflection; `Of.val` in L/Recursion/Graph; `DefOf.Def∋⊆A`,
  `DefA.defSet⊆A` and `RefA.abs-defSet` in L/Ordinal/Stages.
- Membership written with an operator that is not in scope now uses the
  code's relation: `y ∈ x` and `x ∈ col p` became `y ∈ᵗ x` and
  `x ∈ᵗ col p` in L/Mostowski, and `m : x ∈ dom` became
  `m : x .fst ∈ᵗ dom .fst` in L/DefinableInjection.
- `θ ⊆ β` became the local lemma `θ⊆β` in L/CardinalAbove, and
  `Lset (sucV (# k))` became the definitionally equal `Lset (# (suc k))` in
  L/Choice/CanonicalNames.

Explicit links with compiler anchors were used where no in-scope name
exists:

- `Base.Resizing.html#liftΩ♯` and `Base.DoubleNegationSheaf.html#↑⁺` in
  Base/ResizedLEM;
- `FOL.ZFStructure.html#TruthView.Transitive`, `#Pullback.Sem₂`,
  `#Pullback.Sem₁`, `#Semantic.ev-wk`, `FOL.Semantics.html#Agree.look` and
  `#Agree.agree` in FOL/Absoluteness;
- `FOL.Syntax.html#Formula._≐_` and `#Formula._∈̇_` in FOL/ZFStructure;
- `Base.DoubleNegationSheaf.html#Ω♯⁺` in L/Absoluteness and V/Constructions,
  and `#Ω♯` in V/Presentation, each followed by "at level `ℓ`";
- `V.Presentation.html#small` in V/Model;
- `V.Hierarchy.html#V♯.sett` in L/Choice/NameComparison and L/Constructible;
- `L.Constructible.html#𝒮ʟ` and `L.Choice.Transversal.html#hasChoiceL` in
  L/Model, as in Origin.

Other rewrites of book names:

- `excluded-middle Q` in L/Choice/FiniteStageOrders named the null-resizing
  theorem of Base.ResizedLEM, which the chapter does not use. It now cites
  `excluded-middleˢ Q sQ` from Base.InternalLEM, which the code calls.
- `# n` in L/Axioms/Infinity is now "the numeral of `n`", because `#_`
  cannot be linked: its anchor contains `#`.
- `t ∈̇ u` in the membership table of FOL/ZFStructure is now the words
  "object-language membership", because a table cell may not hold a link
  with an operator.
- `k ≤ m` and `j ≤ m` in L/Choice/EarliestDisagreement are now "`k` is at
  most `m`", since `_≤_` is not imported there.
- `squash♯` in L/Choice/StageOrders is now "its truncation constructor",
  abbreviated `squash♯′` as before.
- In V/Presentation the lemma now cites `isSheafHProp♯`, which the code
  uses, for the sheaf property of the null propositions.

Unknown names (b):

- The sheaf marker `♯` in Base/DoubleNegationSheaf and L/WellOrder/Base is
  a naming convention, not a name. It is now plain text.
- The pseudo-definitions `x ∈ᶜ M := ⟨ M x ⟩` (Base/Prelude) and
  `ι := ...` (FOL/Absoluteness) now use the Agda definition sign `=`, as in
  FOL/Semantics.
- The hypothetical constructor `mkR` in Base/Prelude is gone: the
  sentence says in words that the constructor takes the three field values
  as successive arguments, and the display line was dropped.
- `∃̃`, `∀̃` and `∃̃[_]` are notation parts, not names. FOL/ZFStructure and
  L/Recursion now write `∃̃[ x ∶ S ] P` and `∀̃[ x ∶ S ] P`, the forms used
  in their code.
- Tuples written without Agda spacing tokenized as `y,` or `∅,`. V/Collapse
  now writes `(y , z)`. The set `{∅, {∅}}` in V/Model is now "the
  two-element set with members `∅` and `{∅}`", or `two` after its
  definition.
- The ellipses in `∥ Under … ∥♯[ ℓ ]` and `∣ ku , kv , lu , lv , … ∣♯`
  became the named goal `GoalP` (L/Choice/InternalWellOrder) and a final
  component `h` described in words (L/Choice/LimitStageOrder).
- `acc rs` in L/WellOrder/Base became `acc r`, the spelling of the code.

Library names (c):

- `NonEmpty`, `isSetΣSndProp`, `_⊓_` and `_⊔_` are now explicit links to
  `Cubical.Relation.Nullary.Base`, `Cubical.Foundations.HLevels` and
  `Cubical.Functions.Logic`; the prose explains these library names on
  purpose.
- `Type₀` in Base/Prelude became `Type ℓ-zero`.
- `≤` in L/Ordinal/SquareLaw is now an explicit link to
  `Cubical.Data.Nat.Order.html#_≤_`.
- `g ∘ f` in V/CantorBernstein became `λ a → g (f a)`, because `_∘_` is not
  imported there.

## Verification

- `.venv/bin/python -m outcrop lint --config site/project.json --project-root .`:
  exit 0, `textbook-lint: 0 error(s)`, with no warning of any kind.
- `--inline-agda-scope-inventory json`: all 123 chapters `fresh`; the rows
  for these chapters are placeholders only.
- `make -s lint-prose-gate`, `i18n-gate`, `term-gate`, `glossary-gate`,
  `chapters-gate` and `assumption-gate` were each run separately, and each
  exited 0.
- `check-literary-exposition.py --check` exited 0 for each of the 36 changed
  chapters.
- Code identity: the concatenated `agda` fence contents of every changed
  chapter equal those of `git show HEAD`, with 0 changed lines.
- Every explicit link names an anchor that exists as a declaration anchor in
  `_build/html`. No em dash and no inline LaTeX was added.

## Not fixed

Nothing remains in scope. The site was not rebuilt, so the explicit links
were checked against the compiler anchors, not in a rendered page.
