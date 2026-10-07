```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The index of the least constructible stage
<!--zh-->
# 最小可构造层的索引
<!--ja-->
# 最小の構成可能段階の添字
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Stage {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction )
open import L.Constructible {ℓ} Ωr using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; Lset; isL )
open import L.Ordinal.Linear {ℓ} Ωr using ( Tri; ord-tri )
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases; extract )
```

## The least ordinal satisfying a property

```agda
module _ (P : S → Ω♯ ℓ) where
  isLeastOrd : S → Type (ℓ-suc ℓ)
  isLeastOrd α = (γ : S) → IsOrd γ → ⟨ P γ ⟩♯ → γ ∈ᵗ α → ⊥₀

  private
    isPropIsLeastOrd : (α : S) → isProp (isLeastOrd α)
    isPropIsLeastOrd α = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥

    Least : S → hProp (ℓ-suc ℓ)
    Least α = (IsOrd α × ⟨ P α ⟩♯ × isLeastOrd α)
            , isProp× (isPropIsOrd α) (isProp× (P α .fst .snd) (isPropIsLeastOrd α))

    nullLeast : (α : S) → isNull ℓ (Least α)
    nullLeast α = null∧ ℓ (IsOrdₚ α) (P α .fst ∧ (isLeastOrd α , isPropIsLeastOrd α)) (nullIsOrd α)
      (null∧ ℓ (P α .fst) (isLeastOrd α , isPropIsLeastOrd α) (P α .snd)
        λ Q d f γ o p m → d λ q → f q γ o p m)

  LeastOrd : Type (ℓ-suc ℓ)
  LeastOrd = Σ[ α ∶ S ] ⟨ Least α ⟩

  least-unique : (α α' : S) → ⟨ Least α ⟩ → ⟨ Least α' ⟩ → α ≡ α'
  least-unique α α' (ordα , pα , leastα) (ordα' , pα' , leastα') =
    rec♯ ((α ≡ α') , trunc α α') (λ Q d f → sep Q d α α' f) decide (ord-tri α ordα α' ordα')
    where
    decide : Tri α α' → α ≡ α'
    decide (inl α∈α')       = ⊥₀-rec (leastα' α ordα pα α∈α')
    decide (inr (inl e))    = e
    decide (inr (inr α'∈α)) = ⊥₀-rec (leastα α' ordα' pα' α'∈α)

  isPropLeastOrd : isProp LeastOrd
  isPropLeastOrd u v = Σ≡Prop (λ β → Least β .snd) (least-unique (u .fst) (v .fst) (u .snd) (v .snd))
```

## Descent to the least ordinal

```agda
  leastOrdBelow : (α : S) → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
  leastOrdBelow = ∈-induction Z nullZ step
    where
    Z : S → hProp (ℓ-suc ℓ)
    Z α = (IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
        , isPropΠ λ _ → isPropΠ λ _ → ∥ LeastOrd ∥♯ₚ[ ℓ ] .snd
    nullZ : (α : S) → isNull ℓ (Z α)
    nullZ α Q d f o p = isNull∥∥♯ _ Q d λ q → f q o p

    step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → ⟨ P β ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ])
         → IsOrd α → ⟨ P α ⟩♯ → ∥ LeastOrd ∥♯[ ℓ ]
    step α IH ordα pα = byCases Smaller ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
        λ t → IH (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd))
      (λ ¬S → ∣ α , (ordα , pα , λ γ ordγ pγ γ∈α → ¬S ∣ γ , (γ∈α , (ordγ , pγ)) ∣♯) ∣♯)
      where
      Smaller : hProp (ℓ-suc ℓ)
      Smaller = ∥ Σ[ β ∶ S ] ((β ∈ᵗ α) × (IsOrd β × ⟨ P β ⟩♯)) ∥♯ₚ[ ℓ ]

  opaque
    leastOrd : ∥ Σ[ α ∶ S ] (IsOrd α × ⟨ P α ⟩♯) ∥♯[ ℓ ] → LeastOrd
    leastOrd t = extract isSheafV♯ Least nullLeast least-unique
      (rec♯ ∥ LeastOrd ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) (λ u → leastOrdBelow (u .fst) (u .snd .fst) (u .snd .snd)) t)
```

## The stage-index function

```agda
theEarliest : (x : S) → ⟨ isL x ⟩ → LeastOrd (λ σ → x ∈ˢ Lset σ)
theEarliest x = leastOrd (λ σ → x ∈ˢ Lset σ)

opaque
  stage : (x : S) → ⟨ isL x ⟩ → S
  stage x p = theEarliest x p .fst

opaque
  unfolding stage
  stage-ord : (x : S) (p : ⟨ isL x ⟩) → IsOrd (stage x p)
  stage-ord x p = theEarliest x p .snd .fst

  stage-mem : (x : S) (p : ⟨ isL x ⟩) → x ∈ᵗ Lset (stage x p)
  stage-mem x p = theEarliest x p .snd .snd .fst

  stage-earliest : (x : S) (p : ⟨ isL x ⟩)
                 → isLeastOrd (λ σ → x ∈ˢ Lset σ) (stage x p)
  stage-earliest x p = theEarliest x p .snd .snd .snd
```
