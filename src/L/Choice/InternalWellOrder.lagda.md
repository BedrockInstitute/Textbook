```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The internal stage-order relation
<!--zh-->
# 内部层序关系
<!--ja-->
# 内部の段階順序関係
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter combines the preceding descriptions into a formula for one step of the stage orders (`Stp`{.Agda}), proves it correct, and obtains for every constructible set a bounding ordinal together with a set of the constructible universe that represents the canonical well-ordering of its stage (`orderL`{.Agda}). The canonical well-ordering is thereby available to formulas interpreted in the constructible universe. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把前面各章的描述合并为描述[层]{.term-ref #stage}序单步的公式 (`Stp`{.Agda})，证明它正确，并对每个可构造集合得到一个上界序数，以及可构造宇宙中表示该序数所对应[层]{.term-ref #stage}的典范良序的集合 (`orderL`{.Agda})。这样，在可构造宇宙中解释的公式便可使用这条典范良序。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、これまでの章の記述を、段階順序の一段階を表す論理式 (`Stp`{.Agda}) にまとめ、その正しさを証明し、各構成可能集合に対して、上界順序数と、その順序数に対応する段階の正準整列順序を表す構成可能宇宙の集合 (`orderL`{.Agda}) を得る。これにより、構成可能宇宙で解釈される論理式が、この正準整列順序を使えるようになる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.InternalWellOrder {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; Lset; Lset→isL; IsOrd; 𝒟ₒ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( suc-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS; ∅ʟ; Lset-suc )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯⁺r using ( stageBound )
open import L.Choice.StageOrders {ℓ} Ω♯⁺r
  using ( Mem; New; relOf; carry; orderAt; Under; stepAt-fill; stepAt-read; IsLeastName; leastNameOf )
open import L.Choice.CanonicalNames {ℓ} Ω♯⁺r using ( module Naming )
open import L.Choice.NameComparison {ℓ} Ω♯⁺r using ( StepAt )
open import L.Choice.OrderTable {ℓ} Ω♯⁺r using ( IsRel; ixRel-fill; ixRel-rep )
open import L.Choice.StageOrderAdequacy {ℓ} Ω♯⁺r
  using ( CodesAt; CodesAt-in; CodesAt-out; stepOrder; module Ordered
        ; towerS; towerS-fst; powS; powS-fst; StpOut; StpIn )
open import L.Choice.NameComparisonAdequacy {ℓ} Ω♯⁺r using ( module At )
open import L.Choice.EarliestDisagreement {ℓ} Ω♯⁺r using ( codeOrder; codeOrder-fill; codeOrder-rep )
open import L.Coding.HierarchySequence {ℓ} Ω♯⁺r using ( LsetGraphAt )
open import L.Coding.DefinablePowerSet {ℓ} Ω♯⁺r using ( DefAt; DefAt-stage )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appAt; appAt-adequate )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r using ( AllCodes )
open import L.Hierarchy {ℓ} Ω♯⁺r using ( Lset-only; Lset-defines )
open import L.WellOrder.Base {ℓ} using ( SWO♯ )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using ( sh2; sh3; sh6 )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private

  iTow iRel iCod iOrd iNil : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  iTow = suc (suc (suc (suc (suc zero))))
  iRel = suc (suc (suc zero))
  iCod = suc (suc zero)
  iOrd = suc zero
  iNil = zero
```

```agda
opaque
  Stp : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
  Stp d f u v =
    ∃̇ ( LsetGraphAt zero (suc d)
      ∧̇ ∃̇ ( DefAt zero (suc zero)
           ∧̇ ( (var (sh2 u) ∈̇ var zero)
             ∧̇ ( (var (sh2 v) ∈̇ var zero)
               ∧̇ ∃̇ ( appAt (sh3 f) (sh3 d) zero
                    ∧̇ ∃̇ ( CodesAt zero (sh3 zero)
                         ∧̇ ∃̇ ( (var zero ≐ con codeOrder)
                              ∧̇ ∃̇ ( (var zero ≐ con (AllCodes ∅ʟ))
                                   ∧̇ StepAt iOrd iRel iTow iCod iNil (sh6 u) (sh6 v) ) ) ) ) ) ) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Reading {n : ℕ} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    δ : V♯
    δ = (lookup d γ) .fst

    ordW : SWO♯ ⟪ Lset δ ⟫
    ordW = carry (Lset δ) (orderAt δ od)

    module NM = Naming (Lset δ) ordW

    Goal : Type (ℓ-suc ℓ)
    Goal = ∥ Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯[ ℓ ]

    opaque
      StepHolds : (tw pw rl cs ro c0 : S) → Type (ℓ-suc ℓ)
      StepHolds tw pw rl cs ro c0 =
        ⟨ (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ StepAt iOrd iRel iTow iCod iNil (sh6 u) (sh6 v) ⟩♯

    Six : (tw pw rl cs ro c0 : S) → Type (ℓ-suc ℓ)
    Six tw pw rl cs ro c0 =
        ⟨ (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ (var zero ≐ con (AllCodes ∅ʟ)) ⟩♯
      × StepHolds tw pw rl cs ro c0

    Five : (tw pw rl cs ro : S) → Type (ℓ-suc ℓ)
    Five tw pw rl cs ro =
        ⟨ (ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ (var zero ≐ con codeOrder) ⟩♯
      × ∥ Σ[ c0 ∶ S ] Six tw pw rl cs ro c0 ∥♯[ ℓ ]

    Four : (tw pw rl cs : S) → Type (ℓ-suc ℓ)
    Four tw pw rl cs =
        ⟨ (cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
      × ∥ Σ[ ro ∶ S ] Five tw pw rl cs ro ∥♯[ ℓ ]

    Three : (tw pw rl : S) → Type (ℓ-suc ℓ)
    Three tw pw rl =
        ⟨ (rl ∷ pw ∷ tw ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
      × ∥ Σ[ cs ∶ S ] Four tw pw rl cs ∥♯[ ℓ ]

    Two : (tw pw : S) → Type (ℓ-suc ℓ)
    Two tw pw =
        ⟨ (pw ∷ tw ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
      × ( ((lookup u γ) .fst ∈ᵗ pw .fst)
        × ( ((lookup v γ) .fst ∈ᵗ pw .fst)
          × ∥ Σ[ rl ∶ S ] Three tw pw rl ∥♯[ ℓ ] ) )

    One : (tw : S) → Type (ℓ-suc ℓ)
    One tw = ⟨ (tw ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯ × ∥ Σ[ pw ∶ S ] Two tw pw ∥♯[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Slots (tw pw rl cs ro c0 : S)
               (qtw : tw .fst ≡ Lset δ)
               (hrel : IsRel δ rl)
               (qcs : cs .fst ≡ (AllCodes (LsetS δ od)) .fst)
               (qro : ro .fst ≡ codeOrder .fst)
               (qc0 : c0 .fst ≡ (AllCodes ∅ʟ) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module A6 = At (Lset δ) ((LsetS δ od) .snd) ordW
    private module L6 = A6.Least codeOrder rl codeOrder-rep codeOrder-fill
                          (ixRel-rep δ od rl hrel) (ixRel-fill δ od rl hrel)
    private module St = L6.Step iOrd iRel iTow iCod iNil (sh6 u) (sh6 v)
              (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) qro refl (Σ≡Prop (λ x → (isL x) .snd) qtw) qcs qc0

    LeastFst : NM.Name → Type (ℓ-suc ℓ)
    LeastFst = St.LeastOf (sh6 u)

    LeastSnd : NM.Name → Type (ℓ-suc ℓ)
    LeastSnd = St.LeastOf (sh6 v)

    leastFst-in : (t : NM.Name) → IsLeastName δ ordW t ((lookup u γ) .fst) → LeastFst t
    leastFst-in t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    leastSnd-in : (t : NM.Name) → IsLeastName δ ordW t ((lookup v γ) .fst) → LeastSnd t
    leastSnd-in t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    leastFst-out : (t : NM.Name) → LeastFst t → IsLeastName δ ordW t ((lookup u γ) .fst)
    leastFst-out t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    leastSnd-out : (t : NM.Name) → LeastSnd t → IsLeastName δ ordW t ((lookup v γ) .fst)
    leastSnd-out t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    opaque
      unfolding StepHolds
      holds-in : (t₁ t₂ : NM.Name) → LeastFst t₁ → LeastSnd t₂ → t₁ NM.≺ₙ t₂
               → StepHolds tw pw rl cs ro c0
      holds-in = St.StepAt-fill

      holds-out : StepHolds tw pw rl cs ro c0
                → ∥ Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ] (LeastFst t₁ × (LeastSnd t₂ × (t₁ NM.≺ₙ t₂))) ∥♯[ ℓ ]
      holds-out = St.StepAt-read
```

</div>
</details>

```agda
  private
    atAll : (tw pw rl cs ro c0 : S)
          → ⟨ (tw ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯
          → ⟨ (pw ∷ tw ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
          → (lookup u γ) .fst ∈ᵗ pw .fst
          → (lookup v γ) .fst ∈ᵗ pw .fst
          → ⟨ (rl ∷ pw ∷ tw ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
          → ⟨ (cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
          → ((r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r)
          → ro .fst ≡ codeOrder .fst
          → c0 .fst ≡ (AllCodes ∅ʟ) .fst
          → StepHolds tw pw rl cs ro c0 → Goal
    atAll tw pw rl cs ro c0 hg hdef hu hv happ hcs vals qro qc0 hstep = map♯ atNames (K.holds-out hstep)
      where
      qtw : tw .fst ≡ Lset δ
      qtw = Lset-only zero (suc d) (tw ∷ γ) hg od
      qpw : pw .fst ≡ 𝒟ₒ (Lset δ)
      qpw = subst ⟨_⟩♯ (DefAt-stage δ od zero (suc zero) (pw ∷ tw ∷ γ) qtw) hdef
      inSuc : (x : V♯) → x ∈ᵗ pw .fst → x ∈ᵗ Lset (sucV δ)
      inSuc x h = subst (x ∈ᵗ_) (sym (Lset-suc δ)) (subst (x ∈ᵗ_) qpw h)
      a : New δ
      a = (lookup u γ) .fst , inSuc ((lookup u γ) .fst) hu
      b : New δ
      b = (lookup v γ) .fst , inSuc ((lookup v γ) .fst) hv
      hrel : IsRel δ rl
      hrel = vals rl (subst ⟨_⟩♯ (appAt-adequate (sh3 f) (sh3 d) zero (rl ∷ pw ∷ tw ∷ γ)) happ)
      qcs : cs .fst ≡ (AllCodes (LsetS δ od)) .fst
      qcs = cong (λ p → p .fst) (CodesAt-out (LsetS δ od) zero (sh3 zero) (cs ∷ rl ∷ pw ∷ tw ∷ γ) qtw hcs)
      module K = Slots tw pw rl cs ro c0 qtw hrel qcs qro qc0
      atNames : Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ] (K.LeastFst t₁ × (K.LeastSnd t₂ × (t₁ NM.≺ₙ t₂)))
              → Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst)
      atNames (t₁ , (t₂ , (l₁ , (l₂ , lt)))) =
        a .snd , (b .snd , stepAt-fill δ ordW a b t₁ t₂ (K.leastFst-out t₁ l₁) (K.leastSnd-out t₂ l₂) lt)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Pack (rl : S) (hpr : pr δ (rl .fst) ∈ᵗ (lookup f γ) .fst)
              (hrel : IsRel δ rl)
              (hx : (lookup u γ) .fst ∈ᵗ Lset (sucV δ))
              (hy : (lookup v γ) .fst ∈ᵗ Lset (sucV δ)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module K = Slots (towerS δ od) (powS δ od) rl (AllCodes (LsetS δ od))
                         codeOrder (AllCodes ∅ʟ) (towerS-fst δ od) hrel refl refl refl
    private
      a : New δ
      a = (lookup u γ) .fst , hx
      b : New δ
      b = (lookup v γ) .fst , hy

      hg : ⟨ (towerS δ od ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯
      hg = Lset-defines zero (suc d) (towerS δ od ∷ γ) od (towerS-fst δ od)

      hdef : ⟨ (powS δ od ∷ towerS δ od ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
      hdef = subst ⟨_⟩♯ (sym (DefAt-stage δ od zero (suc zero) (powS δ od ∷ towerS δ od ∷ γ) (towerS-fst δ od)))
        (powS-fst δ od)

      inPow : (x : V♯) → x ∈ᵗ Lset (sucV δ) → x ∈ᵗ (powS δ od) .fst
      inPow x h = subst (x ∈ᵗ_) (sym (powS-fst δ od)) (subst (x ∈ᵗ_) (Lset-suc δ) h)

      happ : ⟨ (rl ∷ powS δ od ∷ towerS δ od ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
      happ = subst ⟨_⟩♯ (sym (appAt-adequate (sh3 f) (sh3 d) zero (rl ∷ powS δ od ∷ towerS δ od ∷ γ))) hpr

      hcs : ⟨ (AllCodes (LsetS δ od) ∷ rl ∷ powS δ od ∷ towerS δ od ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
      hcs = CodesAt-in (LsetS δ od) zero (sh3 zero)
        (AllCodes (LsetS δ od) ∷ rl ∷ powS δ od ∷ towerS δ od ∷ γ) (towerS-fst δ od) refl

      Holds : Type (ℓ-suc ℓ)
      Holds = StepHolds (towerS δ od) (powS δ od) rl (AllCodes (LsetS δ od)) codeOrder (AllCodes ∅ʟ)

      hstep : ⟨ stepOrder δ od .fst a b ⟩♯ → ∥ Holds ∥♯[ ℓ ]
      hstep cmp =
        rec♯ ∥ Holds ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ n₁ →
        rec♯ ∥ Holds ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ n₂ →
          map♯ (λ lt → K.holds-in (n₁ .fst) (n₂ .fst) (K.leastFst-in (n₁ .fst) (n₁ .snd))
                                    (K.leastSnd-in (n₂ .fst) (n₂ .snd)) lt)
               (stepAt-read δ ordW a b (n₁ .fst) (n₂ .fst) (n₁ .snd) (n₂ .snd) cmp))
        (leastNameOf δ ordW b))
        (leastNameOf δ ordW a)

    packAll : ⟨ stepOrder δ od .fst a b ⟩♯ → ∥ Σ[ tw ∶ S ] One tw ∥♯[ ℓ ]
    packAll cmp = map♯ (λ h →
        towerS δ od
      , ( hg
        , ∣ powS δ od
          , ( hdef
            , ( inPow ((lookup u γ) .fst) hx
              , ( inPow ((lookup v γ) .fst) hy
                , ∣ rl
                  , ( happ
                    , ∣ AllCodes (LsetS δ od)
                      , ( hcs
                        , ∣ codeOrder
                          , ( refl
                            , ∣ AllCodes ∅ʟ , ( refl , h ) ∣♯ ) ∣♯ ) ∣♯ ) ∣♯ ) ) ) ∣♯ ))
      (hstep cmp)
```

</div>
</details>

`-- perf:` `read` eliminates the six binders through named continuations `k₁`–`k₆` typed by `One`–`Six`; with inferred payloads it took 4.05 s, named it takes under 0.1 s.

```agda
  opaque
    unfolding Stp StepHolds
    read : ((r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r) → ⟨ γ ⊨ Stp d f u v ⟩♯ → Goal
    read vals h = rec♯ GoalP nGoal k₁ h
      where
      GoalP : hProp (ℓ-suc ℓ)
      GoalP = ∥ Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯ₚ[ ℓ ]

      nGoal : isNull ℓ GoalP
      nGoal = null∥∥♯ _

      T₁ : Type (ℓ-suc ℓ)
      T₁ = Σ[ tw ∶ S ] One tw

      T₂ : T₁ → Type (ℓ-suc ℓ)
      T₂ s₁ = Σ[ pw ∶ S ] Two (s₁ .fst) pw

      T₃ : (s₁ : T₁) → T₂ s₁ → Type (ℓ-suc ℓ)
      T₃ s₁ s₂ = Σ[ rl ∶ S ] Three (s₁ .fst) (s₂ .fst) rl

      T₄ : (s₁ : T₁) (s₂ : T₂ s₁) → T₃ s₁ s₂ → Type (ℓ-suc ℓ)
      T₄ s₁ s₂ s₃ = Σ[ cs ∶ S ] Four (s₁ .fst) (s₂ .fst) (s₃ .fst) cs

      T₅ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) → T₄ s₁ s₂ s₃ → Type (ℓ-suc ℓ)
      T₅ s₁ s₂ s₃ s₄ = Σ[ ro ∶ S ] Five (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) ro

      T₆ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) → T₅ s₁ s₂ s₃ s₄ → Type (ℓ-suc ℓ)
      T₆ s₁ s₂ s₃ s₄ s₅ = Σ[ c0 ∶ S ] Six (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) (s₅ .fst) c0

      k₆ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) (s₅ : T₅ s₁ s₂ s₃ s₄)
         → T₆ s₁ s₂ s₃ s₄ s₅ → Goal
      k₆ s₁ s₂ s₃ s₄ s₅ s₆ =
        atAll (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) (s₅ .fst) (s₆ .fst)
          (s₁ .snd .fst) (s₂ .snd .fst) (s₂ .snd .snd .fst) (s₂ .snd .snd .snd .fst)
          (s₃ .snd .fst) (s₄ .snd .fst) vals (s₅ .snd .fst) (s₆ .snd .fst) (s₆ .snd .snd)

      k₅ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) → T₅ s₁ s₂ s₃ s₄ → Goal
      k₅ s₁ s₂ s₃ s₄ s₅ = rec♯ GoalP nGoal (k₆ s₁ s₂ s₃ s₄ s₅) (s₅ .snd .snd)

      k₄ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) → T₄ s₁ s₂ s₃ → Goal
      k₄ s₁ s₂ s₃ s₄ = rec♯ GoalP nGoal (k₅ s₁ s₂ s₃ s₄) (s₄ .snd .snd)

      k₃ : (s₁ : T₁) (s₂ : T₂ s₁) → T₃ s₁ s₂ → Goal
      k₃ s₁ s₂ s₃ = rec♯ GoalP nGoal (k₄ s₁ s₂ s₃) (s₃ .snd .snd)

      k₂ : (s₁ : T₁) → T₂ s₁ → Goal
      k₂ s₁ s₂ = rec♯ GoalP nGoal (k₃ s₁ s₂) (s₂ .snd .snd .snd .snd)

      k₁ : T₁ → Goal
      k₁ s₁ = rec♯ GoalP nGoal (k₂ s₁) (s₁ .snd .snd)

    fill : (r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r
         → Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst)
         → ⟨ γ ⊨ Stp d f u v ⟩♯
    fill r hpr hrel (hx , (hy , cmp)) = Pack.packAll r hpr hrel hx hy cmp
```

</div>
</details>

```agda
stp-out : StpOut Stp
stp-out = Reading.read

stp-in : StpIn Stp
stp-in = Reading.fill

open Ordered Stp stp-out stp-in public
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (a : V♯) (p : ⟨ isL a ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  boundOrd : V♯
  boundOrd = stageBound a p .fst

  boundOrd-ord : IsOrd boundOrd
  boundOrd-ord = stageBound a p .snd .fst

  boundOrd-isL : ⟨ isL boundOrd ⟩
  boundOrd-isL = Lset→isL (sucV boundOrd) (suc-ord boundOrd-ord) boundOrd (ord∈Lset-suc boundOrd boundOrd-ord)

  boundOrder : SWO♯ (Mem (Lset boundOrd))
  boundOrder = orderAt boundOrd boundOrd-ord

  orderL : S
  orderL = relL boundOrd boundOrd-isL boundOrd-ord

  orderL-fill : (x y : Mem (Lset boundOrd)) → relOf boundOrder x y → pr (x .fst) (y .fst) ∈ᵗ orderL .fst
  orderL-fill = relL-fill boundOrd boundOrd-isL boundOrd-ord

  orderL-rep : (x y : Mem (Lset boundOrd)) → pr (x .fst) (y .fst) ∈ᵗ orderL .fst → relOf boundOrder x y
  orderL-rep = relL-rep boundOrd boundOrd-isL boundOrd-ord
```

</div>
</details>

