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
open import Base.Resizing using ( Ω♯⁺Resizing )
```

<!--en-->
For each ordinal of the constructible universe, this chapter shows that a cardinal representative exists, as a sheaf existential: an internal cardinal contained in the ordinal, with internal coded injections in both directions between the two (`cardOf`{.Agda}). It is found as the least ordinal into which the given ordinal injects. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对可构造宇宙的每个序数，在层化存在量化的意义下证明存在基数代表：它是包含于该序数的内部基数，并与该序数之间有两个方向的内部编码单射 (`cardOf`{.Agda})。这个代表取为该序数能够单射到的最小序数。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙の各順序数について、層化存在量化の意味で基数代表が存在することを示す。それはその順序数に含まれる内部基数であり、順序数との間に両方向の内部の符号化された単射がある (`cardOf`{.Agda})。この代表は、その順序数が単射する最小の順序数として得られる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.CardinalRepresentative {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; null∥∥♯; ∥_∥♯[_]; ∣_∣♯; bind♯; squash♯ )
open import Base.Resizing using ( Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing→NullResizing )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord; suc-ord )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjL; IsCardinalL; module LeastCardInjL )
open import L.WellOrder.Base {ℓ} using ( IsLeast; leastExists; module SWO♯ )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( inclusion-coded; injl-trans )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Search (α : S) (oα : IsOrd (α .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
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

  Good : ⟪ T ⟫ → Ω♯⁺ ℓ
  Good b = (InjL α (upL b) , squash♯) , null∥∥♯ _

  selfGood : ⟨ Good LC.self ⟩♯
  selfGood = subst (InjL α) (sym selfS) (inclusion-coded α α (λ z z∈α → z∈α))
    where
    selfS : upL LC.self ≡ α
    selfS = Σ≡Prop (λ x → (isL x) .snd) LC.self-eq

  nonempty : ∥ Σ[ b ∶ ⟪ T ⟫ ] ⟨ Good b ⟩♯ ∥♯[ ℓ ]
  nonempty = ∣ LC.self , selfGood ∣♯

  least : ∥ Σ[ b ∶ ⟪ T ⟫ ] IsLeast LC.w Good b ∥♯[ ℓ ]
  least = leastExists LC.w (Classical.excluded-middle (Ω♯⁺Resizing→NullResizing Ω♯⁺r)) Good nonempty
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (m : ⟪ T ⟫) (lm : IsLeast LC.w Good m) where
```
</summary>
<div class="submodule-fold-content">

```agda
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

</div>
</details>

</div>
</details>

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
