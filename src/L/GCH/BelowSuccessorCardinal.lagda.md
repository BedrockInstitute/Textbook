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
open import Base.Resizing using ( Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that every ordinal below the successor cardinal of a cardinal admits an internal coded injection into that cardinal (`below-succ-injects`{.Agda}). The proof combines well-founded induction with the trichotomy of ordinals. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：低于某个基数的后继基数的每个序数，都有到该基数的内部编码单射 (`below-succ-injects`{.Agda})。证明结合良基归纳与序数三分法。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、ある基数の後続基数より小さい各順序数から、その基数への内部の符号化された単射があることを証明する (`below-succ-injects`{.Agda})。証明は整礎帰納法と順序数の三分法を組み合わせる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.BelowSuccessorCardinal {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∥∥♯; ∥_∥♯ₚ[_]; squash♯; ∣_∣♯; rec♯ )
open import Base.Resizing using ( Ω♯⁺Resizing→NullResizing )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-induction; ∈-irrefl )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; IsOrd; isL )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( mem-ord )
open import L.Ordinal.Linear {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( Tri; ord-tri )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjL; SuccCardL; IsCardinalL )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( inclusion-coded; injl-trans )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (Ω♯⁺Resizing→NullResizing Ω♯⁺r) using ( byCases )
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
  nullZ a Q d f la orda a∈δ = null∥∥♯ _ Q d λ p → f p la orda a∈δ

  ordκ : IsOrd (κ .fst)
  ordκ = mem-ord {A = δ .fst} ordδ (κ .fst) κ∈δ

  step : (a : V♯) → (∀ a' → a' ∈ᵗ a → ⟨ Z a' ⟩) → ⟨ Z a ⟩
  step a ih la orda a∈δ = rec♯ Goal (null∥∥♯ _) go (ord-tri a orda (κ .fst) ordκ)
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
    some-γ κ∈a = byCases Ex Goal (null∥∥♯ _)
      (rec♯ Goal (null∥∥♯ _) from-γ)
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
