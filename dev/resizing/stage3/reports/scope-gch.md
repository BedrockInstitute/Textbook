# Inline Agda scope fixes: `src/L/GCH/`

Scope: every chapter under `src/L/GCH/` plus `src/L/GCH.lagda.md`. Prose only;
no Agda code, configuration, allowance or lint rule was changed.

## Result

`outcrop lint` reported 310 `inline-agda-scope` warnings in these chapters
before the edits and 0 after. `src/L/GCH.lagda.md` had none. No other lint
warning appears for these paths, before or after.

| Chapter | Before | After |
| --- | ---: | ---: |
| Assembly | 39 | 0 |
| BelowSuccessorCardinal | 9 | 0 |
| BoundedSubset | 12 | 0 |
| CardinalSquareLaw | 6 | 0 |
| CondensationTransfer | 30 | 0 |
| ConstructibleHull | 6 | 0 |
| DefinablePowerSetDescription | 46 | 0 |
| FiniteSequenceCoding | 15 | 0 |
| HierarchyDescription | 12 | 0 |
| HullCounting | 15 | 0 |
| LeastWitnessMap | 6 | 0 |
| OmegaRecursion | 33 | 0 |
| OrderType | 6 | 0 |
| SatisfactionDescription | 18 | 0 |
| SkolemHull | 9 | 0 |
| StageCountingTools | 24 | 0 |
| StageInjection | 3 | 0 |
| SuccessorIntoPowerSet | 3 | 0 |
| Theorem | 18 | 0 |
| Total | 310 | 0 |

## Fixes by class

Before the edits, the 310 warnings were 253 book names (a), 39 unknown names
(b) and 18 library names (c).

Book names (a). Most were names that the chapter reaches through a module
alias or a qualified module, so the prose now cites the qualified in-scope
name that the code uses:

- `ModelL.isZFModel`, `ModelL.℩-spec`, `ModelL.⊆ˢ`, `Classical.byCases`
  and `W.<∙` in Assembly;
- `Classical.excluded-middle` in BelowSuccessorCardinal;
- `Godel.pair-out`, `WitnessGraph.pair-out`, `TableGraph.pair-out`,
  `FinalGraph.pair-out` and `Pullback.pair-out`;
- `HS.C.πX`, `HS.C.πX-intro` and `HS.C.πX-member` in CondensationTransfer;
- `SWO♯.tri∙` and `Condense.condenses` in ConstructibleHull;
- `DA.defSet ψ` in DefinablePowerSetDescription. The introducing sentence
  now says that `DefOf` is opened as `DA`.
- `VR.table-in`, `VR.table-out`, `VR.val-uniq` and `RecursionGraph` (the
  local renaming of `Graph`) in OmegaRecursion;
- `Cnt.erase-inv`, `SatGraph.pairs-*`, `SatGraph.valOf`,
  `FOL.Absoluteness.Single`, `FiniteBase.ω-mem→numeral`, `WD.Acc♯`,
  `WD.nullAcc♯` and `WD.acc`.

Explicit links with compiler anchors were used where no in-scope name
exists:

- `V.Collapse.html#Collapse.πX` in the introduction of CondensationTransfer;
- `Base.DoubleNegationSheaf.html#Ω♯⁺` in BoundedSubset;
- `L.GCH.AdequateStages.html#Adequate` in StageInjection.

Composite expressions with out-of-scope operators now use the chapter's own
vocabulary:

- `β ↪ κ` and `𝒫 κ ↪ δ` became `InjL β κ` and `InjL (𝒫 κ) δ`. The chain
  `𝒫 κ ↪ Lset δ ↪ δ` became the two coded injections `InjL (𝒫 κ) Lδ` and
  `InjL Lδ δ`.
- `κ ∈ a` became `κ .fst ∈ᵗ a`.
- In the Cubical order, `k < suc n` and `j < k'` are `suc k ≤ suc n` and
  `suc j ≤ k'`, which is how the code proves them.
- `y ⊆ κ` became `y ModelL.⊆ˢ κ`, and `otL ⊆ ω` became the lemma name
  `otL⊆ω`.
- `x ↦ (h c x , h c x)` became `λ x → (h c x , h c x)`.
- The library inclusions `Lset α₀ ⊆ Lset lam` and `it n ⊆ it (k + n)` are
  now stated in words: every member of one belongs to the other.
- Set notation is now in words or uses the defined name. `D₁ ∪ D₂` is "the
  union of `D₁` and `D₂`", the empty set `∅` is in words, and
  `Lset κ ∪ {y}` is the start set `X` (the union of `Lset κ` and the
  singleton of `y`).

Unknown names (b):

- Tuples written as `(n, g, e)` tokenized as `n,` and were unknown. They now
  have Agda spacing, as in `(n , g , e)`; the same applies to
  `(nn k , u)` and `(x , v)` in OmegaRecursion.
- The name suffixes `-out` and `-in` in HierarchyDescription and OrderType
  are not Agda names. They are now ordinary inline code.
- The informal environment `value ∷ input ∷ []` in LeastWitnessMap is now
  `fn x m ∷ x ∷ []`, the form used in the chapter's lemma `fn-holds`.

Library names (c): 18 occurrences, all operators. They are `⊆` from
`Cubical.Foundations.Powerset` in Assembly, BoundedSubset, OmegaRecursion and
StageCountingTools, and `↦` in CardinalSquareLaw. The rewrites are listed
under the composite expressions above.

One further book name: the `fill` hypothesis of `Relation` in HullCounting
is a bound module parameter with only a numeric anchor. The sentence now
describes the hypothesis in words.

Theorem: `zf` is not bound in that chapter. The sentence now speaks of "a
proof" that the structure is a model, and `GCHStatement` applied to it. The
stages `Lset β` and `Lset δ` are now "the stage at" `β` and `δ`, because
`Lset` is not imported there.

## Verification

- `.venv/bin/python -m outcrop lint --config site/project.json --project-root .`:
  exit 0, with 0 `inline-agda-scope` warnings and no other warnings under
  `src/L/GCH`.
- `make -s lint-prose-gate`, `i18n-gate`, `term-gate`, `glossary-gate`,
  `chapters-gate` and `assumption-gate` were each run separately, and each
  exited 0.
- `check-literary-exposition.py --check` gave 0 errors and exit 0 for each of
  the 19 changed chapters.
- Code identity: the concatenated `agda` fence contents of every changed
  chapter equal those of `git show HEAD`, with 0 changed lines, so the
  compiler evidence stays fresh.
- The anchors of the three explicit links exist in `_build/html`.

## Not fixed

Nothing remains in scope.
