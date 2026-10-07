```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals below a successor cardinal inject into its base
<!--zh-->
# 后继基数以下的序数单射到其基数
<!--ja-->
# 後続基数より小さい順序数をその基数へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH.BelowSuccessorCardinal {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; isNull∥∥♯; ∥_∥♯ₚ[_]; squash♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-induction; ∈-irrefl )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; IsOrd; isL )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ωr using ( InjL; SuccCardL; IsCardinalL )
open import L.InjectionComposition {ℓ} Ωr using ( inclusion-coded; injl-trans )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases )
```

```agda
below-succ-injects :
    (κ δ : S) → SuccCardL δ κ
  → (α : S) → IsOrd (α .fst) → α .fst ∈ᵗ δ .fst
  → InjL α κ
```

```agda
below-succ-injects κ δ (ordδ , _ , κ∈δ , least) α =
  ∈-induction Z nullZ step (α .fst) (α .snd)
  where
  P : V♯ → Type (ℓ-suc ℓ)
  P a = (la : ⟨ isL a ⟩) → IsOrd a → a ∈ᵗ δ .fst → InjL (a , la) κ

  Z : V♯ → hProp (ℓ-suc ℓ)
  Z a = P a , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → squash♯

  nullZ : (a : V♯) → isNull ℓ (Z a)
  nullZ a Q d f la orda a∈δ = isNull∥∥♯ _ Q d λ p → f p la orda a∈δ

  ordκ : IsOrd (κ .fst)
  ordκ = mem-ord {A = δ .fst} ordδ (κ .fst) κ∈δ

  step : (a : V♯) → (∀ a' → a' ∈ᵗ a → ⟨ Z a' ⟩) → ⟨ Z a ⟩
  step a ih la orda a∈δ = rec♯ Goal (isNull∥∥♯ _) go (ord-tri a orda (κ .fst) ordκ)
    where
```

```agda
    α' : S
    α' = a , la

    not-card : κ .fst ∈ᵗ a → IsCardinalL α' → ⊥₀
    not-card κ∈a c = ∈-irrefl a (least α' orda c κ∈a α' a∈δ)

    Ex : hProp (ℓ-suc ℓ)
    Ex = ∥ Σ[ γ ∶ S ] ((γ .fst ∈ᵗ a) × InjL α' γ) ∥♯ₚ[ ℓ ]

    from-γ : Σ[ γ ∶ S ] ((γ .fst ∈ᵗ a) × InjL α' γ) → InjL α' κ
    from-γ (γ , γ∈a , α↪γ) =
      injl-trans α' γ κ α↪γ
```

```agda
        (ih (γ .fst) γ∈a (γ .snd)
            (mem-ord {A = a} orda (γ .fst) γ∈a)
            (ordδ .fst γ∈a a∈δ))
```

```agda
    Goal : hProp (ℓ-suc ℓ)
    Goal = InjL α' κ , squash♯

    some-γ : κ .fst ∈ᵗ a → InjL α' κ
    some-γ κ∈a = byCases Ex Goal (isNull∥∥♯ _)
      (rec♯ Goal (isNull∥∥♯ _) from-γ)
      (λ ¬e → ⊥₀-rec (not-card κ∈a (λ γ γ∈a inj → ¬e ∣ γ , γ∈a , inj ∣♯)))
```

```agda
    go : Tri a (κ .fst) → InjL α' κ
    go (inl a∈κ)       =
      inclusion-coded α' κ (λ z z∈a → ordκ .fst z∈a a∈κ)
    go (inr (inl e))   =
      inclusion-coded α' κ (λ z z∈a → subst (λ w → z ∈ᵗ w) e z∈a)
    go (inr (inr κ∈a)) = some-γ κ∈a
```
