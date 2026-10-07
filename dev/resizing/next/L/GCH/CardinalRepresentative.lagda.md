```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Choosing a cardinal representative for an ordinal
<!--zh-->
# 为序数选取基数代表
<!--ja-->
# 順序数の基数代表を選ぶ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH.CardinalRepresentative {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; isNull∥∥♯; ∥_∥♯[_]; ∣_∣♯; bind♯; squash♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( sucV )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; suc-ord )
open import L.Ordinal.Linear {ℓ} Ωr using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ωr using ( InjL; IsCardinalL; module LeastCardInjL )
open import L.WellOrder.Base {ℓ} using ( IsLeast; leastExists; module SWO♯ )
open import L.InjectionComposition {ℓ} Ωr using ( inclusion-coded; injl-trans )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
module Search (α : S) (oα : IsOrd (α .fst)) where
  module LC = LeastCardInjL α oα using ( hSucα; self; self-eq; w; w-lt )

  T : V♯
  T = sucV (α .fst)

  oT : IsOrd T
  oT = suc-ord oα

  opaque
    hT : ⟨ isL T ⟩
    hT = LC.hSucα

  upL : ⟪ T ⟫ → S
  upL b = ⟪ T ⟫↪ b , isL-trans (member T b) hT

  Good : ⟪ T ⟫ → Ω♯ ℓ
  Good b = (InjL α (upL b) , squash♯) , isNull∥∥♯ _

  selfGood : ⟨ Good LC.self ⟩♯
  selfGood = subst (InjL α) (sym selfS) (inclusion-coded α α (λ z z∈α → z∈α))
    where
    selfS : upL LC.self ≡ α
    selfS = Σ≡Prop (λ x → (isL x) .snd) LC.self-eq

  nonempty : ∥ Σ[ b ∶ ⟪ T ⟫ ] ⟨ Good b ⟩♯ ∥♯[ ℓ ]
  nonempty = ∣ LC.self , selfGood ∣♯

  least : ∥ Σ[ b ∶ ⟪ T ⟫ ] IsLeast LC.w Good b ∥♯[ ℓ ]
  least = leastExists LC.w (ΩResizing→Resizing Ωr) Good nonempty
```

```agda
  module At (m : ⟪ T ⟫) (lm : IsLeast LC.w Good m) where
    μ : S
    μ = upL m

    μ∈T : μ .fst ∈ᵗ T
    μ∈T = member T m

    oμ : IsOrd (μ .fst)
    oμ = mem-ord {A = T} oT (μ .fst) μ∈T

    α↪μ : InjL α μ
    α↪μ = lm .fst

    cardμ : IsCardinalL μ
    cardμ δ δ∈μ μ↪δ = lm .snd b bGood b<m
      where
      δ∈T : δ .fst ∈ᵗ T
      δ∈T = oT .fst δ∈μ μ∈T

      b : ⟪ T ⟫
      b = ∈-asFiber δ∈T .fst
      bδ : ⟪ T ⟫↪ b ≡ δ .fst
      bδ = ∈-asFiber δ∈T .snd
      bS : upL b ≡ δ
      bS = Σ≡Prop (λ x → (isL x) .snd) bδ
      bGood : ⟨ Good b ⟩♯
      bGood = subst (InjL α) (sym bS) (injl-trans α μ δ α↪μ μ↪δ)

      b<m : let module W = SWO♯ LC.w in b W.<∙ m
      b<m = transport (λ i → sym (LC.w-lt b m) i)
              (subst (λ z → z ∈ᵗ μ .fst) (sym bδ) δ∈μ)

    μ⊆α : Tri (μ .fst) (α .fst) → (z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst
    μ⊆α (inl μ∈α)       z z∈μ = oα .fst z∈μ μ∈α
    μ⊆α (inr (inl e))   z z∈μ = subst (λ v → z ∈ᵗ v) e z∈μ
    μ⊆α (inr (inr α∈μ)) z z∈μ =
      ⊥₀-rec (lm .snd LC.self selfGood
        (transport (λ i → sym (LC.w-lt LC.self m) i)
          (subst (λ v → v ∈ᵗ μ .fst) (sym LC.self-eq) α∈μ)))

    μ↪α : Tri (μ .fst) (α .fst) → InjL μ α
    μ↪α t = inclusion-coded μ α (μ⊆α t)
```

```agda
cardOf :
    (α : S) → IsOrd (α .fst)
  → ∥ Σ[ μ ∶ S ]
       ( IsOrd (μ .fst) × IsCardinalL μ
       × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst)
       × InjL α μ × InjL μ α ) ∥♯[ ℓ ]
cardOf α oα =
  bind♯ least λ ml →
  let open At (ml .fst) (ml .snd) in
  bind♯ (ord-tri (μ .fst) oμ (α .fst) oα) λ t →
  ∣ μ , oμ , cardμ , μ⊆α t , α↪μ , μ↪α t ∣♯
  where open Search α oα
```
