```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the satisfaction table
<!--zh-->
# 满足关系表的 Δ₀ 描述
<!--ja-->
# 充足関係表の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH.SatisfactionDescription {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∧ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_; Path♯; nullPath )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet )
open import L.Coding.CodeSet {ℓ} Ωr using ( AllCodes; AllCodes-out; key∈AllCodes; keyS )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( module Table; val-at )
open import L.Coding.PinnedRecursion {ℓ} Ωr using ( module Match ) public
open import L.Coding.PinnedRecursion {ℓ} Ωr using ( module SatSoundC; module SatHoldsC )
open import L.Coding.Quantification {ℓ} Ωr using ( f0; down )
open import L.Coding.CodeAlphabet {ℓ} Ωr using ( module Alphabet )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags; codesAt; Δ₀-codesAt )
open import L.Coding.CodeDomainAdequacy {ℓ} Ωr
  using ( module CodesSound; module CodesComplete; module CodesHolds )
open import L.Coding.EnvironmentTower {ℓ} Ωr
  using ( towerAt; Δ₀-towerAt; module Tower; module TowerRead; module TowerHolds )
open import L.Coding.SatisfactionClauses {ℓ} Ωr using ( tableAt; Δ₀-tableAt )
open import L.Coding.SatisfactionClauseSemantics {ℓ} Ωr using ( module Frame; module Bridge )
open import L.Coding.SatisfactionGraphSet {ℓ} Ωr using ( module SatGraph )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t
```

## Soundness of the bounded description

```agda
module SatSound {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (hE : ⟨ γ ⊨ towerAt E w (N f0) ⟩♯) (hC : ⟨ γ ⊨ codesAt C w E N ⟩♯)
  (hT : ⟨ γ ⊨ tableAt T w C E N ⟩♯) where
```

```agda
  open Alphabet W
```

```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
```

```agda
    module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
    arity : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev → ∥ Σ[ k ∶ ℕ ] (n .fst ≡ # k) ∥♯[ ℓ ]
    arity n F q∈ = map♯ (λ { (k , (qk , _)) → k , qk }) (TR.entry-out n F q∈)
    module CS = CodesSound C w E N γ W qw tg arity (hC .fst)
    module CC = CodesComplete C w E N γ W qw tg TR.entry-in (hC .snd)
```

```agda
    module Fr = Frame T w C E N γ tg
    module SC = SatSoundC T w C E N γ W qw tg hE CS.closed hT
```

```agda
    hTot = hT .fst
    hOn = hT .snd .fst
```

```agda
    sub : ∀ {n} (a : Formula Ab n) → ∥ Σ[ ya ∶ S ] pr ((keyS W a) .fst) (ya .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    sub a = Fr.total-out hTot (keyS W a) (CC.key-in a)
```

```agda
  Pinned : ∀ {n} (ψ : Formula Ab n) → Type (ℓ-suc ℓ)
  Pinned ψ = (y : S) → pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
```

```agda
  pinned : ∀ {n} (ψ : Formula Ab n) → Pinned ψ
  pinned ψ = SC.pinned ψ (CC.key-in ψ)
```

```agda
  C-out : (c : S) → c .fst ∈ᵗ Cv → c .fst ∈ᵗ (AllCodes W) .fst
  C-out c c∈ = recΩ (c .fst ∈ (AllCodes W) .fst)
    (λ { (k , ψ , e) → subst (λ u → u ∈ᵗ (AllCodes W) .fst) (sym e) (key∈AllCodes W ψ) })
    (CS.key-out c c∈)
```

```agda
  C-in : (c : S) → c .fst ∈ᵗ (AllCodes W) .fst → c .fst ∈ᵗ Cv
  C-in c c∈ = recΩ (c .fst ∈ Cv)
    (λ { (k , ψ , e) → subst (λ u → u ∈ᵗ Cv) (sym e) (CC.key-in ψ) })
    (AllCodes-out W c c∈)
```

```agda
  E-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Ev
        → ∥ Σ[ k ∶ ℕ ] ((n .fst ≡ # k) × (F .fst ≡ (envSet W k) .fst)) ∥♯[ ℓ ]
  E-out = TR.entry-out
```

```agda
  E-in : (k : ℕ) → pr (# k) ((envSet W k) .fst) ∈ᵗ Ev
  E-in = TR.entry-in
```

```agda
  T-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ Tv
        → Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (y .fst ≡ (Table.val W W x mx) .fst)
  T-out x y h = mx , eqv
    where
```

```agda
    Info : Type (ℓ-suc ℓ)
    Info = Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula Ab k ] ((x .fst ≡ (keyS W ψ) .fst) × (y .fst ≡ (SatW ψ) .fst))

    fromCode : (c yc : S) → pr (x .fst) (y .fst) ≡ pr (c .fst) (yc .fst)
             → c .fst ∈ᵗ Cv → ∥ Info ∥♯[ ℓ ]
    fromCode c yc ee' c∈ = map♯ atKey (CS.key-out c c∈)
      where
      atKey : Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula Ab k ] (c .fst ≡ (keyS W ψ) .fst) → Info
      atKey (k , ψ , e) = k , ψ , qx , pinned ψ y (subst (λ u → pr u (y .fst) ∈ᵗ Tv) qx h)
        where
        qx : x .fst ≡ (keyS W ψ) .fst
        qx = pr-inj ee' .fst ∙ e

    info : ∥ Info ∥♯[ ℓ ]
    info = bind♯ (Fr.onC-out hOn (down (lookup T γ) (pr (x .fst) (y .fst)) h) h)
      (λ { (c , yc , (ee , c∈)) → fromCode c yc ee c∈ })

    mx : x .fst ∈ᵗ (AllCodes W) .fst
    mx = recΩ (x .fst ∈ (AllCodes W) .fst)
      (λ { (k , ψ , qx , _) → subst (λ u → u ∈ᵗ (AllCodes W) .fst) (sym qx) (key∈AllCodes W ψ) })
      info

    eqv : y .fst ≡ (Table.val W W x mx) .fst
    eqv = rec♯ (Path♯ (y .fst) ((Table.val W W x mx) .fst)) (nullPath _ _)
      (λ { (k , ψ , qx , qy) → qy ∙ sym (cong (λ p → p .fst) (val-at W W ψ x mx qx)) })
      info
```

```agda
  T-in : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → pr (x .fst) ((Table.val W W x mx) .fst) ∈ᵗ Tv
  T-in x mx = recΩ (pr (x .fst) ((Table.val W W x mx) .fst) ∈ Tv)
    (λ { (k , ψ , e) → recΩ (pr (x .fst) ((Table.val W W x mx) .fst) ∈ Tv)
      (λ { (y , my) →
        subst (λ u → u ∈ᵗ Tv)
```

```agda
          (cong₂ pr (sym e) (pinned ψ y my ∙ sym (cong (λ p → p .fst) (val-at W W ψ x mx e))))
          my })
      (sub ψ) })
    (AllCodes-out W x mx)
```

## Completeness and the two readings

```agda
module SatHolds {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (qT : (lookup T γ) .fst ≡ (SatGraph.pairs W) .fst)
  (qC : (lookup C γ) .fst ≡ (AllCodes W) .fst) (qE : (lookup E γ) .fst ≡ (Tower.tower W) .fst)
  (tg : Tags γ N) where
```

```agda
  open Alphabet W
```

```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
```

```agda
    val≡ : ∀ {n} (ψ : Formula Ab n) (c yc : S) → c .fst ≡ (keyS W ψ) .fst
         → pr (c .fst) (yc .fst) ∈ᵗ Tv → yc .fst ≡ (SatW ψ) .fst
    val≡ ψ c yc qc h =
      let p = SatGraph.pairs-out W c yc (subst (λ u → pr (c .fst) (yc .fst) ∈ᵗ u) qT h)
      in p .snd ∙ cong (λ p → p .fst) (SatGraph.valOf≡ W c (p .fst)) ∙ cong (λ p → p .fst) (val-at W W ψ c (p .fst) qc)
```

```agda
    decode : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
           → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
    decode c c∈ = Match.decodeAll W c (subst (λ u → c .fst ∈ᵗ u) qC c∈)
```

```agda
    tot : (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ yc ∶ S ] pr (c .fst) (yc .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    tot c c∈ =
      let mx = subst (λ u → c .fst ∈ᵗ u) qC c∈
      in ∣ SatGraph.valOf W c mx , subst (λ u → pr (c .fst) ((SatGraph.valOf W c mx) .fst) ∈ᵗ u) (sym qT) (SatGraph.pairs-in W c mx) ∣♯
```

```agda
    onc : (e : S) → e .fst ∈ᵗ Tv
        → ∥ Σ[ c ∶ S ] Σ[ yc ∶ S ] ((e .fst ≡ pr (c .fst) (yc .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
    onc e e∈ = map♯
      (λ { (x , mx , ee) → x , SatGraph.valOf W x mx , (ee , subst (λ u → x .fst ∈ᵗ u) (sym qC) mx) })
      (SatGraph.pairs-shape W e (subst (λ u → e .fst ∈ᵗ u) qT e∈))
```

```agda
  holds : ⟨ γ ⊨ tableAt T w C E N ⟩♯
  holds = SatHoldsC.holds W T w C E N γ qw tg
    (TowerHolds.holds E w (N f0) γ W qw qE (tg f0)) val≡ decode tot onc
```

```agda
opaque
  satAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
  satAt T w C E N = towerAt E w (N f0) ∧̇ (codesAt C w E N ∧̇ tableAt T w C E N)
```

```agda
opaque
  unfolding satAt
```

```agda
  Δ₀-satAt : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) → Δ₀ (satAt T w C E N)
  Δ₀-satAt T w C E N = δ-∧ (Δ₀-towerAt E w (N f0)) (δ-∧ (Δ₀-codesAt C w E N) (Δ₀-tableAt T w C E N))
```

```agda
  satAt-out : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
            → ⟨ γ ⊨ satAt T w C E N ⟩♯
            → ⟨ γ ⊨ towerAt E w (N f0) ⟩♯ × (⟨ γ ⊨ codesAt C w E N ⟩♯ × ⟨ γ ⊨ tableAt T w C E N ⟩♯)
  satAt-out T w C E N γ h = h
```

```agda
  satAt-in : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
           → ⟨ γ ⊨ towerAt E w (N f0) ⟩♯ → ⟨ γ ⊨ codesAt C w E N ⟩♯ → ⟨ γ ⊨ tableAt T w C E N ⟩♯
           → ⟨ γ ⊨ satAt T w C E N ⟩♯
  satAt-in T w C E N γ hE hC hT = hE , (hC , hT)
```

```agda
module SatRead {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N) (h : ⟨ γ ⊨ satAt T w C E N ⟩♯) where
```

```agda
  private module SS = SatSound T w C E N γ W qw tg
            (satAt-out T w C E N γ h .fst) (satAt-out T w C E N γ h .snd .fst) (satAt-out T w C E N γ h .snd .snd)
```

```agda
  open SS public using ( C-out; C-in; E-out; E-in; T-out; T-in )
```

```agda
sat-complete : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
             → (lookup w γ) .fst ≡ W .fst
             → (lookup T γ) .fst ≡ (SatGraph.pairs W) .fst
             → (lookup C γ) .fst ≡ (AllCodes W) .fst
             → (lookup E γ) .fst ≡ (Tower.tower W) .fst
```

```agda
             → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
sat-complete T w C E N γ W qw qT qC qE tg =
  satAt-in T w C E N γ
    (TowerHolds.holds E w (N f0) γ W qw qE (tg f0))
    (CodesHolds.holds C w E N γ W qw qC qE tg)
```

```agda
    (SatHolds.holds T w C E N γ W qw qT qC qE tg)
```
