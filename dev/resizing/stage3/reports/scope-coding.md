# Inline Agda scope fixes: `src/L/Coding/`

Scope: every chapter under `src/L/Coding/`. Prose only; no Agda code,
configuration, allowance or lint rule was changed.

## Result

`outcrop lint` reported 586 `inline-agda-scope` warnings in these chapters
before the edits and 0 after. No other lint warning appears for these paths,
before or after. Chapters not listed had no warning.

| Chapter | Before | After |
| --- | ---: | ---: |
| CodeDomain | 24 | 0 |
| CodeDomainAdequacy | 18 | 0 |
| CodeShape | 48 | 0 |
| Environment | 30 | 0 |
| EnvironmentAgreement | 3 | 0 |
| EnvironmentSet | 15 | 0 |
| EnvironmentTower | 30 | 0 |
| Expressions | 3 | 0 |
| FormulaRecovery | 6 | 0 |
| Injection | 3 | 0 |
| Model | 3 | 0 |
| PairFormulas | 3 | 0 |
| PinnedRecursion | 66 | 0 |
| Quantification | 6 | 0 |
| Satisfaction | 6 | 0 |
| SatisfactionClauseSemantics | 150 | 0 |
| SatisfactionClauses | 130 | 0 |
| SatisfactionGraph | 9 | 0 |
| SatisfactionGraphSet | 3 | 0 |
| SatisfactionTable | 9 | 0 |
| SubformulaClosure | 3 | 0 |
| UniformSatisfaction | 18 | 0 |

By class, before: book 327, unknown 241, library 18.

## Fixes by class

### Unknown (241)

- Tuples written without a space before the comma, such as
  `(ar, (N, p))` or `(c, yc)`. Agda lexes `ar,` as one name. 168 spans in six
  chapters now read `(ar , (N , p))` and so on. This is the largest group.
- Pseudo-notation `c := ⁅ i , v ⁆` (Environment) became "`c`, defined as
  `⁅ i , v ⁆`" in all three languages.
- `ik` (Quantification) became "the name formed from i and the numeral `k`";
  `φ zero ∨̇ φ (suc zero) ∨̇ …` became a list of the first disjuncts joined by
  `_∨̇_`.
- The suffixes `-in` and `-out` (Satisfaction) are now plain words, with the
  real examples `cond∈-in` and `cond∈-out`.

### Book (327)

- Qualified by the chapter's own module alias, exactly as its code writes them:
  `R.binRel op`, `R.relN (toℕ k)`, `Cl.total`, `Semantic.intoL W x`
  (SatisfactionClauseSemantics); `R.bqRel q c`, `AtomBridge.atomBridge`,
  `BqBridge.exInBridge`, `K.RR.atom-out`, `RR.bin-in` (PinnedRecursion);
  `Sh.ten` (CodeDomainAdequacy); `Table.val-uniq`, `Recursion.funct`
  (UniformSatisfaction); `VCode.⌜ mapFo f φ ⌝`, `VCode.mkTag k (# 0)`
  (FormulaRecovery, CodeShape).
- Explicit links to compiler anchors, each checked against `_build/html`:
  `[prAt](L.Coding.PairFormulas.html#prAt)`, `[extAt](...)`,
  `[PairExpression](...)`, `[tagAtL](...)`, `[tableAt](...)`,
  `[sglAt](...)`, `[pairAt](...)`, `[SglOf](...)`,
  `[Graph](L.Recursion.Graph.html#Graph)` (with the local name `MapGraph`),
  `[Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺)`, and
  `[_∨̇_](FOL.Syntax.html#Formula._∨̇_)`. All 36 explicit links in these
  chapters resolve.
- Prose variables that only later chapters bind: `ar` became `N` in CodeShape,
  which is the name its `BinWit` and `UnWit` already use. In
  SatisfactionClauses, `yc`, `ya`, `yb` and `ar'` became `y`, `y₁`, `y₂` and
  `s`.
- Rephrased where no anchor exists: `Of` (SubformulaClosure), `Sat`
  (SatisfactionGraph), `Parts.left`, `Parts.right` and `Parts.only`
  (SatisfactionTable, now described through `Parts.self` and words), and
  `pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆` (Model).
- `Extract.toFun-inj` (Injection) became `toFun-inj`.

### Library (18)

- `ι ∘ g`, `cons x (ι ∘ g)` and `g' ∘ suc` (EnvironmentTower) became the
  lambdas `λ i → ι (g i)` and `λ i → g' (suc i)`, which the code itself uses.

## Limitations and observations

- Agda emits named anchors only for declarations outside parameterized
  anonymous modules. Names such as `Sat`, `Of`, `tree` and `Parts.left` have
  only numeric anchors, so `[label](Module.html#name)` cannot target them; the
  renderer raises an error for an unknown name. Those cases were rephrased.
- The scope checker does not resolve some real qualified names, for example
  `Extract.toFun-inj`, whose declaration sits in an anonymous submodule of
  `Extract`, and the public re-exports `Parts.left` of SatisfactionTable.
- The new names `y`, `y₁`, `y₂` in SatisfactionClauses differ from the binders
  `yc`, `ya`, `yb` that SatisfactionClauseSemantics and PinnedRecursion use in
  their code. A reviewer may prefer another choice.

## Verification

All commands ran from the worktree root after the last edit.

- `.venv/bin/python -m outcrop lint --config site/project.json --project-root .`:
  exit 0, 0 warnings for `src/L/Coding/`, 114 warnings in total, all in other
  agents' chapters.
- `make -s lint-prose-gate`, `i18n-gate`, `term-gate`, `glossary-gate` and
  `chapters-gate`, run one at a time: each exit 0.
- Code identity against `git show HEAD:<path>` for all 22 changed chapters,
  comparing the concatenated Agda fence contents: 0 changed lines.
- `scripts/gate/check-literary-exposition.py --check` on each changed chapter:
  0 errors.
- No Agda process was started, and Git state was not changed.
