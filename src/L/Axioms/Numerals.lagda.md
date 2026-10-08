```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The numeral chain
<!--zh-->
# 数码链
<!--ja-->
# 数項列
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter builds the chain of natural numbers `numeralL`{.Agda} inside the constructible universe from the model's own empty set, pairs and unions. It proves that the underlying set of each constructible numeral is the numeral of the hierarchy (`numeralL-fst`{.Agda}), and that the members of the successor numeral are exactly the members of the previous one together with that numeral itself (`numeralL-suc`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部，用该模型自身的空集、配对与并集构造自然数链 `numeralL`{.Agda}。本章证明每个可构造数码的底层集合就是累积层级中对应的数码 (`numeralL-fst`{.Agda})，并证明后继数码的成员恰是前一个数码的成员再加上该数码本身 (`numeralL-suc`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙の内部で、このモデル自身の空集合、対、和集合から自然数の鎖 `numeralL`{.Agda} を構成する。各構成可能な数項の基礎となる集合が累積階層の対応する数項であること (`numeralL-fst`{.Agda}) と、後者の数項の成員がちょうど前の数項の成員とその数項自身であること (`numeralL-suc`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Numerals {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; rec♯; map♯; module Connectives )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; sep; 𝒮ᵥ; extensionality; Path♯ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr)
  using ( ∅-empty; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←; sucV; ∈sucV→; ∈sucV←; ∈sucV-inl; self∈sucV; #_ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} Ωr
  using ( hasPairL; hasUnionL; module PairOf; module UnionOf; isL-directed; ∅ʟ )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ ) renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf; ℩ )
```

```agda
private
  unionPair≡suc : (x : V♯) → ⋃ ⁅ x , ⁅ x , x ⁆ ⁆ ≡ sucV x
  unionPair≡suc x = extensionality _ _ to from
    where
    to : (z : V♯) → z ∈ᵗ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆ → z ∈ᵗ sucV x
    to z h = rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd) step (⋃→ h)
      where
      step : Σ[ y ∶ V♯ ] ((y ∈ᵗ ⁅ x , ⁅ x , x ⁆ ⁆) × (z ∈ᵗ y)) → z ∈ᵗ sucV x
      step (y , y∈ , z∈y) = rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd)
        (⊎-rec (λ y≡x → ∈sucV-inl (subst (z ∈ᵗ_) y≡x z∈y))
               (λ y≡xx → rec♯ ((z ∈ sucV x) .fst) ((z ∈ sucV x) .snd)
                  (⊎-rec (λ z≡x → subst (_∈ᵗ sucV x) (sym z≡x) (self∈sucV x))
                         (λ z≡x → subst (_∈ᵗ sucV x) (sym z≡x) (self∈sucV x)))
                  (pair→ (subst (z ∈ᵗ_) y≡xx z∈y))))
        (pair→ y∈)
    from : (z : V♯) → z ∈ᵗ sucV x → z ∈ᵗ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆
    from z h = rec♯ ((z ∈ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆) .fst) ((z ∈ ⋃ ⁅ x , ⁅ x , x ⁆ ⁆) .snd)
      (⊎-rec (λ z∈x → ⋃← ∣ x , (pair← ∣ inl refl ∣♯ , z∈x) ∣♯)
             (λ z≡x → ⋃← ∣ ⁅ x , x ⁆ , (pair← ∣ inr refl ∣♯ , pair← ∣ inl z≡x ∣♯) ∣♯))
      (∈sucV→ h)

opaque
  pairʟ : S → S → S
  pairʟ a b = ℩ (hasPairL a b)

  unionʟ : S → S
  unionʟ a = ℩ (hasUnionL a)

  sucʟ : S → S
  sucʟ a = unionʟ (pairʟ a (pairʟ a a))
```

```agda
  pairʟ-fst : (a b : S) → (pairʟ a b) .fst ≡ ⁅ a .fst , b .fst ⁆
  pairʟ-fst a b = rec♯ (Path♯ ((pairʟ a b) .fst) ⁅ a .fst , b .fst ⁆)
    (λ P d f → sep P d _ _ f)
    (λ t → cong (λ (e : SetOf (PairOf.Q a b)) → (e .fst) .fst)
             (hasPairL a b .snd (PairOf.mkPair a b (t .fst) (t .snd .fst)
                                   (t .snd .snd .fst) (t .snd .snd .snd))))
    (isL-directed (a .fst) (b .fst) (a .snd) (b .snd))

  unionʟ-fst : (a : S) → (unionʟ a) .fst ≡ ⋃ (a .fst)
  unionʟ-fst a = rec♯ (Path♯ ((unionʟ a) .fst) (⋃ (a .fst)))
    (λ P d f → sep P d _ _ f)
    (λ t → cong (λ (e : SetOf (UnionOf.Q a)) → (e .fst) .fst)
             (hasUnionL a .snd (UnionOf.mkUnion a (t .fst) (t .snd .fst) (t .snd .snd))))
    (a .snd)

  sucʟ-fst : (a : S) → (sucʟ a) .fst ≡ sucV (a .fst)
  sucʟ-fst a =
      unionʟ-fst (pairʟ a (pairʟ a a))
    ∙ cong ⋃_ (pairʟ-fst a (pairʟ a a))
    ∙ cong (λ w → ⋃ ⁅ a .fst , w ⁆) (pairʟ-fst a a)
    ∙ unionPair≡suc (a .fst)
```

```agda
  numeralL : ℕ → S
  numeralL 0       = ∅ʟ
  numeralL (suc n) = sucʟ (numeralL n)

  numeralL-fst : (n : ℕ) → (numeralL n) .fst ≡ # n
  numeralL-fst 0       = refl
  numeralL-fst (suc n) = sucʟ-fst (numeralL n) ∙ cong sucV (numeralL-fst n)
```

```agda
numeralL-zero : (z : S) → ⟨ z ∈ˢ numeralL zero ⟩♯ → ⊥₀
numeralL-zero z h = ∅-empty (z .fst) (subst (z .fst ∈ᵗ_) (numeralL-fst zero) h)

numeralL-suc : (n : ℕ) (z : S)
             → (⟨ z ∈ˢ numeralL (suc n) ⟩♯ → ⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯)
             × (⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯ → ⟨ z ∈ˢ numeralL (suc n) ⟩♯)
numeralL-suc n z = fwd , bwd
  where
  e : (numeralL n) .fst ≡ # n
  e = numeralL-fst n
  fwd : ⟨ z ∈ˢ numeralL (suc n) ⟩♯ → ⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯
  fwd h = map♯ (⊎-rec (λ m → inl (subst (z .fst ∈ᵗ_) (sym e) m)) (λ p → inr (p ∙ sym e)))
    (∈sucV→ (subst (z .fst ∈ᵗ_) (numeralL-fst (suc n)) h))
  bwd : ⟨ (z ∈ˢ numeralL n) ∨̃ (z ≈ˢ numeralL n) ⟩♯ → ⟨ z ∈ˢ numeralL (suc n) ⟩♯
  bwd h = subst (z .fst ∈ᵗ_) (sym (numeralL-fst (suc n)))
    (∈sucV← (map♯ (⊎-rec (λ m → inl (subst (z .fst ∈ᵗ_) e m)) (λ p → inr (p ∙ e))) h))
```
