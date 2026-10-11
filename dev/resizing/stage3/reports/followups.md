# Code and naming follow-ups (2026-10-11)

Scope: the four follow-ups of the coordinator brief (a Δ₀ certificate for
L.GCH.SatisfactionDescription, a Δ₀ certificate for
L.GCH.DefinablePowerSetDescription, exported names with two meanings, and the
PinnedRecursion title), plus a later addition: the Japanese former/latter
rewrites proposed in `dev/resizing/stage3/reports/ja-anaphora.md` for the files
of this work. Working tree `research/resizing`, started at `286fcc71`. Rule IDs
refer to `dev/cubical-agda-performance.md`. No Git state was changed by this
work; during it the coordinator committed `b1d6ea6d` and `beb104ec` (Japanese
prose in other chapters).

## Task 1: `Δ₀-satAt`

`src/L/GCH/SatisfactionDescription.lagda.md`, in the existing
`opaque unfolding satAt` block after `satAt-in`:

```text
Δ₀-satAt : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) → Δ₀ (satAt T w C E N)
Δ₀-satAt T w C E N = δ-∧ (Δ₀-towerAt E w (N f0)) (δ-∧ (Δ₀-codesAt C w E N) (Δ₀-tableAt T w C E N))
```

The certificate composes the three existing ones (EnvironmentTower,
CodeDomain, SatisfactionClauses). `towerAt` and `tableAt` stay sealed; no
`checkΔ₀` traversal runs (S-7: a certificate is a read interface of the seal).
Trilingual Theorem label with the statement, then a Proof paragraph before the
definition line; the paragraph before the block and the recap name the
certificate.

## Task 2: `Δ₀-defAt` (certificate given, title kept)

The cleanup report expected `checkΔ₀` to be blocked by the opaque `satAt`.
`defAt` does not contain `satAt`: it is `memAt ∧̇ allAt`, built from
`singleOf`, `definesB`, `sndEx`, `sndAll` and `prAtL`, all transparent. A
compositional certificate was therefore reachable without unsealing anything:

- `src/L/Coding/Quantification.lagda.md` (definition site of the macros, S-7):
  `Δ₀-sndEx` and `Δ₀-sndAll`, each one line from `δ-∃∈`/`δ-∀∈`, `δ-∧`/`δ-⇒` and
  the existing `Δ₀-prAtL`. Certificates for `bothEx`/`bothAll` were not added,
  as nothing would consume them (M-14).
- `src/L/GCH/DefinablePowerSetDescription.lagda.md`: `Δ₀-singleOf`,
  `Δ₀-definesB`, `Δ₀-memAt`, `Δ₀-allAt` after their formulas, and `Δ₀-defAt`
  (`δ-∧` of the two clauses) in the existing `opaque unfolding defAt` block.
  The recap names the certificate.

No decision procedure walks these formulas; each certificate follows the
syntax one constructor per connective or bounded quantifier. The chapter title
"A Δ₀ description of the definable power set" is now backed by `Δ₀-defAt`, and
the satisfaction-table description it relies on by `Δ₀-satAt`, so neither
title was changed.

## Task 3: exported names with two meanings

Principle applied: private, `where`-local and submodule-private helpers keep
short names; exported names say what they denote and no exported name denotes
two notions. `grep -rnE "\b(Answers|Below′?)\b" src` now finds no exported
`Answers` or `Below′`.

| module | old | new | meaning |
| --- | --- | --- | --- |
| L.ExistentialReflection | `Below` | `EnvBelow` | every entry of an environment `ρ` lies in `Lset σ` |
| L.ExistentialReflection | `Below-mono` | `EnvBelow-mono` | monotonicity of `EnvBelow` in the stage index |
| L.ExistentialReflection | `Answers` | `AnswersWitness` | the sheaf implication `SatEx ψ ρ ⇒̃ Wit ψ ρ σ`: stage `σ` answers the witness question for `ψ` at `ρ` |
| L.FormulaReflection | `Answers` | `ContainsSteps` | `τ` contains the step ordinal of every unbounded quantifier of `φ` at `σ` (recursion on `φ`) |
| L.FormulaReflection | `Answers-mono` | `ContainsSteps-mono` | monotonicity of `ContainsSteps` |
| L.FormulaReflection | `Mk.answersAt` | `Mk.containsStepsAt` | each rung contains the steps of `φ₀` at the previous rung |
| L.FormulaReflection | `raiseAns` (private) | `raiseSteps` | renamed for consistency only |
| L.Axioms.Separation | `AtStage.Below` and top-level `Below′` | `ConstBelow` (one top-level definition, before `module AtStage`) | the underlying set of a constant lies in `Lset σ`; inside `AtStage` it is used as `ConstBelow σ` |
| L.Choice.NameComparison | `Below` (anonymous module, exported) | `NameOrderCases` | the decoded three-case form of `≺At` |
| L.Choice.FiniteStageOrders | `Below` (top level) | `PointBefore` | `before n` read at the underlying sets of two points |
| L.GCH.OrderType | `Internal.Graph.Approx.Below` | `AtOrBelow` | `b ≺ a` or `b ≡ a` |
| L.GCH.OrderType | `below-trans` | `atOrBelow-trans` | `c ≺ b` and `AtOrBelow b` give `c ≺ a` |

: Renames, with their meanings

Kept, because they are not exported: `Below` in a `private` block of
L.Coding.CodeConstructibility, `Below` local to `seg` in
L.GCH.CardinalSquareLaw, and `Below` local to `leastExistsˢ` in
L.Choice.FiniteStageOrders. Not in scope but noticed: `AtStage` names
different modules in L.Axioms.Separation and L.GCH.SkolemHull and a type in
L.Choice.CanonicalNames; `StepAt` has three meanings (cleanup report).

Every code use, `using` list (FormulaReflection imports `EnvBelow` and
`ConstBelow`) and inline `{.Agda}` mention in en, zh and ja was updated; the
renames were applied only inside Agda fences and code spans. Prose adjusted:
the Definition labels; the sentences introducing `EnvBelow`, `ConstBelow`
(now a Definition before `AtStage`, with a short paragraph announcing the
module) and `AtOrBelow` (now "at or below `a`", and later "below `a`" is
declared to mean this); the FormulaReflection sentence that said the new rung
"answers all quantifiers" now says it contains their step ordinals; the
Separation section "Finding the stage" no longer introduces `Below′`.
Continuation lines of the `ContainsSteps-mono` signature were re-aligned.
`site/glossary.toml` contains none of these names.

## Task 4: PinnedRecursion title

The chapter body says "index set" (23 times; zh and ja use the matching terms
throughout) and "pinned", while the H1 said "domain" and used a different
Chinese verb and a Japanese word other than the 2026-10-11 domain term. The H1
now equals the catalog title in all three languages: "Recursion pinned to a
subcode-closed index set". The catalog was not changed for this chapter.
Additionally the catalog's Chinese title of L.GCH.SatisfactionDescription was
aligned with its H1 (it lacked the word for "relation").

## Addition: Japanese former/latter anaphora

Applied the proposals of `ja-anaphora.md` ("Excluded files") in Japanese groups
only: Base.ResizedLEM (name null resizing), L.CardinalAbove (name the structure
of the constructible universe), L.Choice.NameComparison (four places:
`constSubstCommSlice`, "this equation", the satisfaction of the inner
existential, the arity numerals of `t₁` and `t₂`), L.Coding.CodeConstructibility
(the two membership cases), L.Coding.PinnedRecursion (two places: numeral
equation; the extensions of `SatW ψ` and `yc`), L.ExistentialReflection (the
ordinal `G (suc (suc (d + n)))`), L.GCH.DefinablePowerSetDescription (three
places: `YS`, the bounded existential, the membership of `ι q`),
L.GCH.FiniteSequenceCoding (the second condition), L.GCH.OrderType (two places:
completeness and the value condition; the second conjunct), and
L.GCH.SatisfactionDescription (the satisfaction relation). In
L.GCH.AdequateStages the successor term was disambiguated as "their
successors". en and zh unchanged. The fixed parameter sentence in
L.Coding.CodeConstructibility stays, as decided.

## Per-module timings (Q-8)

A = clone of the staged code-only tree at `286fcc71` with warm interfaces;
B = clone of the final staged tree after `make typecheck`. Own interface
removed, dependencies warm, exactly one `Checking` line (the module itself),
exit 0, order A B B A. Seconds:

| module | A | B | delta of means |
| --- | --- | --- | --- |
| L.Coding.Quantification | 1.35, 1.33 | 1.37, 1.37 | +0.03 |
| L.Axioms.Separation | 1.47, 1.44 | 1.45, 1.43 | -0.02 |
| L.ExistentialReflection | 1.08, 1.08 | 1.09, 1.10 | +0.02 |
| L.FormulaReflection | 1.49, 1.50 | 1.50, 1.50 | +0.01 |
| L.Choice.FiniteStageOrders | 2.63, 2.60 | 2.62, 2.62 | +0.01 |
| L.Choice.NameComparison | 4.89, 4.85 | 4.95, 4.95 | +0.08 |
| L.GCH.OrderType | 3.16, 3.11 | 3.07, 3.05 | -0.08 |
| L.GCH.SatisfactionDescription | 2.08, 2.10 | 2.09, 2.08 | -0.01 |
| L.GCH.DefinablePowerSetDescription | 3.21, 3.20 | 3.31, 3.26 | +0.08 |

: Cold per-module checks, A = HEAD, B = this work

Largest delta +0.08 s (2.5 %), below max(0.5 s, 5 %) (Q-10); the smaller
modules are near the import floor, so their deltas are unmeasurable rather
than small. Other touched chapters (PinnedRecursion and the anaphora files)
have prose-only changes and identical staged code.

## Gates

| command | exit |
| --- | --- |
| `make typecheck LOCAL_PARALLEL=0` | 0 |
| `make check LOCAL_PARALLEL=0` | 0 (no warning on a changed line; the inline-scope warnings in Base.ResizedLEM are at line 962, pre-existing) |
| `make milestone-lint` | 0 (122 source modules consumed by Origin) |
| `lint-prose.py --check`, `lint-agda.py` | 0, 0 |
| `check-literary-exposition.py --check`, the 15 changed chapters | 0 each |
| `check-literary-exposition.py --json`, whole tree | 0 errors |

Origin and the statements of `L⊨ZFC`, `L⊨GCH` and `V⊨ZF` are unchanged. No
postulate, hole or pragma was added.

Resource note: one early correctness check of DefinablePowerSetDescription was
started in the same command as the process count, which showed two other Agda
processes at that moment, so three ran briefly. All later runs waited for a
free slot first.

## Files touched

`src/L/GCH/SatisfactionDescription.lagda.md`,
`src/L/GCH/DefinablePowerSetDescription.lagda.md`,
`src/L/Coding/Quantification.lagda.md`, `src/L/Axioms/Separation.lagda.md`,
`src/L/ExistentialReflection.lagda.md`, `src/L/FormulaReflection.lagda.md`,
`src/L/Choice/NameComparison.lagda.md`,
`src/L/Choice/FiniteStageOrders.lagda.md`, `src/L/GCH/OrderType.lagda.md`,
`src/L/Coding/PinnedRecursion.lagda.md`, `site/reading-catalog.json`; Japanese
prose only: `src/Base/ResizedLEM.lagda.md`, `src/L/CardinalAbove.lagda.md`,
`src/L/Coding/CodeConstructibility.lagda.md`,
`src/L/GCH/FiniteSequenceCoding.lagda.md`, `src/L/GCH/AdequateStages.lagda.md`;
and this report.
