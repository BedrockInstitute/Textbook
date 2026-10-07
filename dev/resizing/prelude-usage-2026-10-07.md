# Prelude vocabulary usage (2026-10-07)

Measured on `research/resizing` after the W7 cutover (e3d06bac), for the stage-3
Prelude optimization round. Each identifier token in the compiler highlighting
(`_build/html/<Module>.md`) links to its definition site, so overloaded names
(the `zero`/`suc` of ℕ and of Fin) are counted apart, and a renamed export is
merged with its original. Tokens inside `open`/`import` statements do not count.
A count is the number of modules (Prelude itself excluded) that use the name.

Mixfix syntax is counted through its first token (`Σ[`, `∀[`, `∃[`, `⟨`, `∥`, `∣`),
which is why some `…-syntax` rows read 0 while the notation is in heavy use.

Rules (owner, 2026-10-06): a concept used by two or more Base modules belongs in
Prelude; one used by a single Base module and nothing outside Base is imported
locally; otherwise the book-wide count decides.

## Decisions (owner, 2026-10-08)

- **Unit of counting.** Count concept families, not single names: the names one
  Prelude section teaches together (the hProp connectives, classes, truncation,
  Booleans with their constructors, both binder forms of a notation) are kept
  or moved as a whole. Under this rule `_∨_`, `∃[∶]-syntax`, `isSetClass`,
  `∥_∥₁`, `isProp⊥*`, `isProp→`, `isOfHLevelLift`, `isProp⊤*` and the untyped
  binder forms stay, because their families are in wide use.
- **Rule-3 threshold.** A local import used by at least six modules joins
  Prelude; the natural-number order and the Fin/ℕ conversions are excepted as
  arithmetic tools and stay local. Families at three to five modules stay where
  they are.
- **Applied.**
  - The `Dec` family (`Dec`, `yes`, `no`, `isPropDec`, `mapDec`), unused in
    code since the cutover, is removed with its Decidability section and summary
    bullets.
  - `isPropΠ2` (rule 1: two Base users) joins the propositionhood closure list.
  - `isSetΣ` (six modules) joins after `Σ≡Prop`.
  - Their ten local imports are removed.

## Prelude exports

| Name | Defined in | Base | Outside Base | Base users |
| --- | --- | ---: | ---: | --- |
| `Dec` | Cubical.Relation.Nullary.Base | 0 | 0 |  |
| `isPropDec` | Cubical.Relation.Nullary.Properties | 0 | 0 |  |
| `isProp⊤*` | Cubical.Data.Unit.Properties | 0 | 0 |  |
| `mapDec` | Cubical.Relation.Nullary.Properties | 0 | 0 |  |
| `no` | Cubical.Relation.Nullary.Base | 0 | 0 |  |
| `yes` | Cubical.Relation.Nullary.Base | 0 | 0 |  |
| `Σ[]-syntax` | Base.Prelude | 0 | 0 |  |
| `∀[]-syntax` | Cubical.Functions.Logic | 0 | 0 |  |
| `∃[]-syntax` | Cubical.Functions.Logic | 0 | 0 |  |
| `⊤₀` | Cubical.Data.Unit.Base | 0 | 0 |  |
| `_∨_` | Cubical.Functions.Logic | 0 | 1 |  |
| `isOfHLevelLift` | Cubical.Foundations.HLevels | 0 | 1 |  |
| `isProp⊥*` | Cubical.Data.Empty.Properties | 0 | 1 |  |
| `isSetClass` | Cubical.Foundations.HLevels | 0 | 1 |  |
| `map₁` | Cubical.HITs.PropositionalTruncation.Properties | 0 | 1 |  |
| `squash₁` | Cubical.HITs.PropositionalTruncation.Base | 0 | 1 |  |
| `Σ` | Agda.Builtin.Sigma | 0 | 1 |  |
| `∃[∶]-syntax` | Cubical.Functions.Logic | 0 | 1 |  |
| `∥_∥₁` | Cubical.HITs.PropositionalTruncation.Base | 0 | 1 |  |
| `inhProp→isContr` | Cubical.Foundations.HLevels | 2 | 0 | DoubleNegationSheaf, InternalClassical |
| `isProp→` | Cubical.Foundations.HLevels | 0 | 2 |  |
| `Π-contractDom` | Cubical.Foundations.HLevels | 2 | 0 | DoubleNegationSheaf, InternalClassical |
| `Bool` | Agda.Builtin.Bool | 0 | 3 |  |
| `Iso` | Cubical.Foundations.Isomorphism | 2 | 1 | DoubleNegationSheaf, Impredicativity |
| `_∈ᶜ_` | Cubical.Foundations.Powerset | 0 | 3 |  |
| `false` | Agda.Builtin.Bool | 0 | 3 |  |
| `true` | Agda.Builtin.Bool | 0 | 3 |  |
| `congEquiv` | Cubical.Foundations.Equiv.Properties | 1 | 3 | Impredicativity |
| `isOfHLevelRespectEquiv` | Cubical.Foundations.HLevels | 1 | 3 | Impredicativity |
| `isPropΣ` | Cubical.Foundations.HLevels | 0 | 4 |  |
| `¬` | Cubical.Functions.Logic | 2 | 2 | DoubleNegationSheaf, InternalClassical |
| `⇒` | Cubical.Functions.Logic | 1 | 3 | DoubleNegationSheaf |
| `∀[` | Cubical.Functions.Logic | 1 | 3 | DoubleNegationSheaf |
| `∥` | Cubical.Functions.Logic | 2 | 2 | DoubleNegationSheaf, InternalClassical |
| `isoToEquiv` | Cubical.Foundations.Isomorphism | 3 | 2 | DoubleNegationSheaf, Impredicativity, InternalClassical |
| `rec₁` | Cubical.HITs.PropositionalTruncation.Properties | 2 | 3 | DoubleNegationSheaf, InternalClassical |
| `∣` | Cubical.HITs.PropositionalTruncation.Base | 2 | 3 | DoubleNegationSheaf, InternalClassical |
| `≃` | Agda.Builtin.Cubical.Equiv | 1 | 4 | Impredicativity |
| `⊤` | Cubical.Functions.Logic | 2 | 3 | DoubleNegationSheaf, Impredicativity |
| `isProp→isSet` | Cubical.Foundations.Prelude | 1 | 5 | DoubleNegationSheaf |
| `isSetHProp` | Cubical.Foundations.HLevels | 2 | 4 | DoubleNegationSheaf, Impredicativity |
| `⇔toPath` | Cubical.Functions.Logic | 2 | 4 | DoubleNegationSheaf, Impredicativity |
| `⊤*` | Cubical.Data.Unit.Base | 0 | 6 |  |
| `iso` | Cubical.Foundations.Isomorphism | 3 | 4 | DoubleNegationSheaf, Impredicativity, InternalClassical |
| `⟨` | Base.Prelude | 4 | 3 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `tt` | Agda.Builtin.Unit | 0 | 8 |  |
| `∧` | Cubical.Functions.Logic | 1 | 7 | DoubleNegationSheaf |
| `ℓ-max` | Agda.Primitive | 4 | 5 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `map` | Cubical.Data.Vec.Base | 0 | 10 |  |
| `equivFun` | Agda.Builtin.Cubical.Equiv | 3 | 8 | DoubleNegationSheaf, Impredicativity, InternalClassical |
| `invEq` | Cubical.Foundations.Equiv | 3 | 8 | DoubleNegationSheaf, Impredicativity, InternalClassical |
| `isProp×` | Cubical.Foundations.HLevels | 0 | 11 |  |
| `isProp⊥` | Cubical.Data.Empty.Properties | 3 | 9 | DoubleNegationSheaf, InternalClassical, SheafAccessibility |
| `⊥` | Base.Prelude | 1 | 11 | DoubleNegationSheaf |
| `transport` | Cubical.Foundations.Prelude | 0 | 13 |  |
| `tt*` | Cubical.Data.Unit.Base | 2 | 11 | DoubleNegationSheaf, Impredicativity |
| `isContr` | Cubical.Foundations.Prelude | 0 | 14 |  |
| `⊥*` | Cubical.Data.Empty.Base | 0 | 15 |  |
| `id` | Base.Prelude | 0 | 16 |  |
| `isSet` | Cubical.Foundations.Prelude | 2 | 15 | DoubleNegationSheaf, SheafAccessibility |
| `zero` | Agda.Builtin.Nat | 1 | 16 | SheafAccessibility |
| `⊥*-rec` | Cubical.Data.Empty.Base | 2 | 16 | DoubleNegationSheaf, InternalClassical |
| `toℕ` | Cubical.Data.FinData.Base | 0 | 21 |  |
| `_+_` | Agda.Builtin.Nat | 0 | 22 |  |
| `subst2` | Cubical.Foundations.Prelude | 0 | 22 |  |
| `⊎-rec` | Cubical.Data.Sum.Base | 1 | 21 | InternalClassical |
| `Lift` | Cubical.Foundations.Prelude | 0 | 25 |  |
| `ℓ-zero` | Agda.Primitive | 0 | 25 |  |
| `isProp` | Cubical.Foundations.Prelude | 2 | 24 | DoubleNegationSheaf, SheafAccessibility |
| `⊎` | Cubical.Data.Sum.Base | 2 | 29 | DoubleNegationSheaf, InternalClassical |
| `funExt` | Cubical.Foundations.Prelude | 3 | 29 | DoubleNegationSheaf, InternalClassical, SheafAccessibility |
| `isPropΠ` | Cubical.Foundations.HLevels | 1 | 31 | SheafAccessibility |
| `lower` | Cubical.Foundations.Prelude | 0 | 35 |  |
| `cong₂` | Cubical.Foundations.Prelude | 0 | 36 |  |
| `inr` | Cubical.Data.Sum.Base | 1 | 38 | InternalClassical |
| `lift` | Cubical.Foundations.Prelude | 1 | 38 | InternalClassical |
| `inl` | Cubical.Data.Sum.Base | 1 | 39 | InternalClassical |
| `⊥₀` | Cubical.Data.Empty.Base | 2 | 39 | DoubleNegationSheaf, SheafAccessibility |
| `Σ≡Prop` | Cubical.Data.Sigma.Properties | 2 | 40 | DoubleNegationSheaf, InternalClassical |
| `⊥₀-rec` | Cubical.Data.Empty.Base | 3 | 39 | DoubleNegationSheaf, InternalClassical, SheafAccessibility |
| `lookup` | Cubical.Data.Vec.Base | 0 | 45 |  |
| `hProp` | Cubical.Foundations.HLevels | 4 | 45 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `[]` | Cubical.Data.Vec.Base | 0 | 50 |  |
| `suc` | Agda.Builtin.Nat | 1 | 50 | SheafAccessibility |
| `Fin` | Cubical.Data.FinData.Base | 0 | 59 |  |
| `suc` | Cubical.Data.FinData.Base | 0 | 60 |  |
| `Vec` | Cubical.Data.Vec.Base | 0 | 61 |  |
| `zero` | Cubical.Data.FinData.Base | 0 | 64 |  |
| `⟨` | Cubical.Foundations.Structure | 4 | 60 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `_∷_` | Cubical.Data.Vec.Base | 0 | 70 |  |
| `ℕ` | Agda.Builtin.Nat | 1 | 69 | SheafAccessibility |
| `_∙_` | Cubical.Foundations.Prelude | 1 | 70 | SheafAccessibility |
| `cong` | Cubical.Foundations.Prelude | 3 | 77 | DoubleNegationSheaf, Impredicativity, SheafAccessibility |
| `refl` | Cubical.Foundations.Prelude | 2 | 82 | DoubleNegationSheaf, SheafAccessibility |
| `×` | Cubical.Data.Sigma.Base | 1 | 86 | InternalClassical |
| `Σ[` | Base.Prelude | 3 | 90 | DoubleNegationSheaf, Impredicativity, InternalClassical |
| `subst` | Cubical.Foundations.Prelude | 4 | 91 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `snd` | Agda.Builtin.Sigma | 2 | 95 | DoubleNegationSheaf, InternalClassical |
| `sym` | Cubical.Foundations.Prelude | 3 | 96 | DoubleNegationSheaf, InternalClassical, SheafAccessibility |
| `Type` | Agda.Primitive | 4 | 98 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `,` | Agda.Builtin.Sigma | 4 | 100 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `fst` | Agda.Builtin.Sigma | 2 | 103 | DoubleNegationSheaf, InternalClassical |
| `Level` | Agda.Primitive | 4 | 105 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `≡` | Agda.Builtin.Cubical.Path | 4 | 108 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |
| `ℓ-suc` | Agda.Primitive | 4 | 110 | DoubleNegationSheaf, Impredicativity, InternalClassical, SheafAccessibility |

## Local Cubical imports used by at least two modules

| Name | Defined in | Base | Outside Base | Importing modules |
| --- | --- | ---: | ---: | ---: |
| `_<_` | Cubical.Data.Nat.Order | 0 | 11 | 11 |
| `toℕ<n` | Cubical.Data.FinData.Properties | 0 | 8 | 8 |
| `NatOrder.eq` | Cubical.Data.Nat.Order | 0 | 7 | 2 |
| `NatOrder.gt` | Cubical.Data.Nat.Order | 0 | 7 | 2 |
| `NatOrder.lt` | Cubical.Data.Nat.Order | 0 | 7 | 2 |
| `_≟_` | Cubical.Data.Nat.Order | 0 | 7 | 7 |
| `fromℕ'` | Cubical.Data.FinData.Properties | 0 | 7 | 7 |
| `toFromId'` | Cubical.Data.FinData.Properties | 0 | 7 | 7 |
| `NatOrder.Trichotomy` | Cubical.Data.Nat.Order | 0 | 6 | 1 |
| `isPropΠ2` | Cubical.Foundations.HLevels | 2 | 4 | 6 |
| `isSetΣ` | Cubical.Foundations.HLevels | 1 | 5 | 6 |
| `<-trans` | Cubical.Data.Nat.Order | 0 | 5 | 5 |
| `<-wellfounded` | Cubical.Data.Nat.Order | 0 | 4 | 4 |
| `NatOrder.≤-refl` | Cubical.Data.Nat.Order | 0 | 4 | 3 |
| `inj-toℕ` | Cubical.Data.FinData.Properties | 0 | 4 | 4 |
| `pred-≤-pred` | Cubical.Data.Nat.Order | 0 | 4 | 4 |
| `snotz` | Cubical.Data.Nat.Properties | 0 | 4 | 4 |
| `¬-<-zero` | Cubical.Data.Nat.Order | 0 | 4 | 4 |
| `<-split` | Cubical.Data.Nat.Order | 0 | 3 | 3 |
| `J` | Cubical.Foundations.Prelude | 0 | 3 | 3 |
| `_++_` | Cubical.Data.Vec.Base | 0 | 3 | 3 |
| `constSubstCommSlice` | Cubical.Foundations.Transport | 0 | 3 | 3 |
| `fiber` | Cubical.Foundations.Equiv.Base | 0 | 3 | 3 |
| `funExt⁻` | Cubical.Foundations.Prelude | 1 | 2 | 3 |
| `isSetΠ` | Cubical.Foundations.HLevels | 0 | 3 | 3 |
| `isoToIsEquiv` | Cubical.Foundations.Isomorphism | 1 | 2 | 2 |
| `retEq` | Cubical.Foundations.Equiv | 0 | 3 | 3 |
| `suc-≤-suc` | Cubical.Data.Nat.Order | 0 | 3 | 3 |
| `sumMap` | Cubical.Data.Sum.Base | 0 | 3 | 3 |
| `znots` | Cubical.Data.Nat.Properties | 0 | 3 | 3 |
| `¬m<m` | Cubical.Data.Nat.Order | 0 | 3 | 3 |
| `≤-suc` | Cubical.Data.Nat.Order | 0 | 3 | 3 |
| `+-comm` | Cubical.Data.Nat.Properties | 0 | 2 | 2 |
| `Acc` | Cubical.Induction.WellFounded | 1 | 1 | 2 |
| `_≤_` | Cubical.Data.Nat.Order | 0 | 2 | 2 |
| `acc` | Cubical.Induction.WellFounded | 1 | 1 | 2 |
| `compEquiv` | Cubical.Foundations.Equiv | 1 | 1 | 2 |
| `equivΠCod` | Cubical.Foundations.Equiv | 1 | 1 | 2 |
| `invEquiv` | Cubical.Foundations.Equiv | 1 | 1 | 2 |
| `isPropImplicitΠ` | Cubical.Foundations.HLevels | 0 | 2 | 1 |
| `isPropΠ3` | Cubical.Foundations.HLevels | 1 | 1 | 2 |
| `isProp→PathP` | Cubical.Foundations.Prelude | 1 | 1 | 2 |
| `isProp→SquareP` | Cubical.Foundations.Path | 1 | 1 | 2 |
| `ua` | Cubical.Foundations.Univalence | 1 | 1 | 2 |
| `zero-≤` | Cubical.Data.Nat.Order | 0 | 2 | 2 |
| `ΣPathP` | Cubical.Data.Sigma.Properties | 0 | 2 | 2 |

39 further local imports are used by a single module and stay local under every rule.
