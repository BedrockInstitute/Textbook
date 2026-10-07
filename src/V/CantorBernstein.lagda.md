```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cantor–Schröder–Bernstein for small presentations
<!--zh-->
# 小呈现上的 Cantor–Schröder–Bernstein 定理
<!--ja-->
# 小さな提示に対する Cantor–Schröder–Bernstein の定理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; Resizing )
```

<!--en-->
This chapter proves the Cantor–Schröder–Bernstein theorem for the small presentations of sets of `V♯`{.Agda}. Given injections in both directions between the member types of two sets, `cantor-bernstein`{.Agda} gives an injection from the first to the second that is surjective in the sense of the sheaf existential; the argument reasons classically inside the logic of sheaves, and `MutualInj`{.Agda} packages the result for any family of presented types. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对 `V♯`{.Agda} 中集合的小呈现证明 Cantor–Schröder–Bernstein 定理。给定两个集合的成员类型之间双向的单射，`cantor-bernstein`{.Agda} 给出从前者到后者的一个单射，它在层化存在量化的意义下是满射；论证在层的逻辑内部作经典推理，而 `MutualInj`{.Agda} 把结果打包，适用于任何由呈现给出的类型族。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は `V♯`{.Agda} の集合の小さい提示に対して Cantor–Schröder–Bernstein の定理を証明する。二つの集合の成員の型の間に両方向の単射があるとき、`cantor-bernstein`{.Agda} は前者から後者への単射で、層化存在量化の意味で全射であるものを与える。論証は層の論理の内部で古典的に推論し、`MutualInj`{.Agda} は結果を、提示で与えられる任意の型の族に対してまとめる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module V.CantorBernstein {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf; ∥_∥♯[_]; ∣_∣♯; squash♯; rec♯; bind♯ )
open import Base.InternalClassical using ( caseSheaf; caseSheaf-yes; caseSheaf-no; module Classical )
open import V.Hierarchy {ℓ} using ( V♯ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; isSet⟪⟫; isSheaf⟪⟫ )
```

```agda
open import Cubical.Foundations.Equiv using ( idEquiv )
```

```agda
private
  sameLevel : Resizing ℓ ℓ
  sameLevel P = P , idEquiv ⟨ P ⟩

  open Classical sameLevel using ( excluded-middle )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bernstein {A B : Type ℓ} (setA : isSet A) (sA : isSheaf ℓ A) (sB : isSheaf ℓ B)
                 (f : A → B) (fi : (x y : A) → f x ≡ f y → x ≡ y)
                 (g : B → A) (gi : (x y : B) → g x ≡ g y → x ≡ y) where
```
</summary>
<div class="submodule-fold-content">

```agda
  fiberG-prop : (x : A) → isProp (Σ[ y ∶ B ] (g y ≡ x))
  fiberG-prop x (y , p) (y' , p') = Σ≡Prop {A = B} {B = λ y → g y ≡ x}
    (λ y → setA (g y) x) (gi y y' (p ∙ sym p'))

  imG : A → hProp ℓ
  imG x = (Σ[ y ∶ B ] (g y ≡ x)) , fiberG-prop x

  nullImG : (x : A) → isNull ℓ (imG x)
  nullImG x P d k = glueSheaf sB P d (λ p → k p .fst)
    , sepSheaf sA P d _ x λ p → cong g (glueSheaf-β sB P d (λ p → k p .fst) p) ∙ k p .snd
```

```agda
  C₀ : A → hProp ℓ
  C₀ x = ¬ imG x

  C₊ : (A → hProp ℓ) → A → hProp ℓ
  C₊ C x = ∥ Σ[ y ∶ B ] Σ[ z ∶ A ] ((g y ≡ x) × ((f z ≡ y) × ⟨ C z ⟩)) ∥ₚ

  Cₙ : ℕ → A → hProp ℓ
  Cₙ zero = C₀
  Cₙ (suc n) = C₊ (Cₙ n)

  C : A → hProp ℓ
  C x = ∥ Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ ∥ₚ

  c-in : {x : A} {n : ℕ} → ⟨ Cₙ n x ⟩ → ⟨ C x ⟩
  c-in {x} {n} h = ∣ n , h ∣₁

  gf-closed : {x : A} → ⟨ C x ⟩ → ⟨ C (g (f x)) ⟩
  gf-closed {x} = rec₁ ((C (g (f x))) .snd) go
    where
    go : Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ → ⟨ C (g (f x)) ⟩
    go (n , cx) = c-in {x = g (f x)} {n = suc n} ∣ f x , x , (refl , (refl , cx)) ∣₁

  C-view : {x : A} → ⟨ C x ⟩ → ∥ (⟨ C₀ x ⟩ ⊎ (Σ[ z ∶ A ] ((g (f z) ≡ x) × ⟨ C z ⟩))) ∥₁
  C-view {x} = rec₁ squash₁ go
    where
    go : Σ[ n ∶ ℕ ] ⟨ Cₙ n x ⟩ → ∥ (⟨ C₀ x ⟩ ⊎ (Σ[ z ∶ A ] ((g (f z) ≡ x) × ⟨ C z ⟩))) ∥₁
    go (zero , c0) = ∣ inl c0 ∣₁
    go (suc n , cs) = map₁ inr (map₁ (λ { (y , z , gy , fz , cz) →
        z , ((cong g fz ∙ gy) , c-in {x = z} {n = n} cz) }) cs)
```

```agda
  notC→imG : {x : A} → ⟨ ¬ C x ⟩ → ⟨ imG x ⟩
  notC→imG {x} nC = nullImG x (imG x) (λ nI → nC (c-in {n = zero} nI)) (λ i → i)

  ginv : {x : A} → ⟨ ¬ C x ⟩ → B
  ginv nC = notC→imG nC .fst

  ginv-spec : {x : A} (nC : ⟨ ¬ C x ⟩) → g (ginv nC) ≡ x
  ginv-spec nC = notC→imG nC .snd
```

```agda
  h : (x : A) → ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩ → B
  h x (inl _) = f x
  h x (inr nC) = ginv nC

  h-inj : (x x' : A) (dx : ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩) (dx' : ⟨ C x' ⟩ ⊎ ⟨ ¬ C x' ⟩)
        → h x dx ≡ h x' dx' → x ≡ x'
  h-inj x x' (inl cx) (inl cx') e = fi x x' e
  h-inj x x' (inl cx) (inr nCx') e =
    ⊥₀-rec (nCx' (subst (λ w → ⟨ C w ⟩) (cong g e ∙ ginv-spec nCx') (gf-closed {x = x} cx)))
  h-inj x x' (inr nCx) (inl cx') e =
    ⊥₀-rec (nCx (subst (λ w → ⟨ C w ⟩) (sym (cong g e) ∙ ginv-spec nCx) (gf-closed {x = x'} cx')))
  h-inj x x' (inr nCx) (inr nCx') e = sym (ginv-spec nCx) ∙ cong g e ∙ ginv-spec nCx'

  h-surj : (y : B) (d : ⟨ C (g y) ⟩ ⊎ ⟨ ¬ C (g y) ⟩)
         → ∥ Σ[ x ∶ A ] Σ[ dx ∶ ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩ ] (h x dx ≡ y) ∥₁
  h-surj y (inr nCgy) = ∣ g y , inr nCgy , gi (ginv nCgy) y (ginv-spec nCgy) ∣₁
  h-surj y (inl cgy) = rec₁ squash₁
    (λ { (inl c0) → ⊥₀-rec (c0 (y , refl)) ; (inr (z , gfy , cz)) → ∣ z , inl cz , gi (f z) y gfy ∣₁ })
    (C-view {x = g y} cgy)
```

```agda
  ĥ : A → B
  ĥ x = caseSheaf (C x) sB (λ _ → f x) ginv

  ĥ≡h : (x : A) (dx : ⟨ C x ⟩ ⊎ ⟨ ¬ C x ⟩) → ĥ x ≡ h x dx
  ĥ≡h x (inl c) = caseSheaf-yes (C x) sB (λ _ → f x) ginv c
  ĥ≡h x (inr n) = caseSheaf-no (C x) sB (λ _ → f x) ginv n

  ĥ-inj : (x x' : A) → ĥ x ≡ ĥ x' → x ≡ x'
  ĥ-inj x x' e = rec♯ Eq nullEq
    (λ dx → rec♯ Eq nullEq (λ dx' → h-inj x x' dx dx' (sym (ĥ≡h x dx) ∙ e ∙ ĥ≡h x' dx'))
                 (excluded-middle (C x')))
    (excluded-middle (C x))
    where
    Eq : hProp ℓ
    Eq = (x ≡ x') , setA x x'
    nullEq : isNull ℓ Eq
    nullEq P d k = sepSheaf sA P d x x' k

  ĥ-surj : (y : B) → ∥ Σ[ x ∶ A ] (ĥ x ≡ y) ∥♯[ ℓ ]
  ĥ-surj y = bind♯ (excluded-middle (C (g y))) λ d →
    rec₁ squash♯ (λ t → ∣ t .fst , ĥ≡h (t .fst) (t .snd .fst) ∙ t .snd .snd ∣♯) (h-surj y d)
```

</div>
</details>

```agda
cantor-bernstein : (a b : V♯) (f : ⟪ a ⟫ → ⟪ b ⟫)
    → ((x y : ⟪ a ⟫) → f x ≡ f y → x ≡ y)
    → (g : ⟪ b ⟫ → ⟪ a ⟫) → ((x y : ⟪ b ⟫) → g x ≡ g y → x ≡ y)
    → Σ[ h ∶ (⟪ a ⟫ → ⟪ b ⟫) ]
        (((x y : ⟪ a ⟫) → h x ≡ h y → x ≡ y)
      × ((y : ⟪ b ⟫) → ∥ Σ[ x ∶ ⟪ a ⟫ ] (h x ≡ y) ∥♯[ ℓ ]))
cantor-bernstein a b f fi g gi = M.ĥ , (M.ĥ-inj , M.ĥ-surj)
  where
  module M = Bernstein (isSet⟪⟫ a) (isSheaf⟪⟫ a) (isSheaf⟪⟫ b) f fi g gi
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module MutualInj {ℓ₁ ℓ₂ : Level} (C : Type ℓ₁) (P : C → Type ℓ)
    (R : (a b : C) → Type ℓ₂)
    (setP : (a : C) → isSet (P a)) (sheafP : (a : C) → isSheaf ℓ (P a))
    (read : (a b : C) → R a b
          → Σ[ f ∶ (P a → P b) ] ((x y : P a) → f x ≡ f y → x ≡ y)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  mutual→bijection : (a b : C) → R a b → R b a
    → Σ[ h ∶ (P a → P b) ]
        (((x y : P a) → h x ≡ h y → x ≡ y)
      × ((y : P b) → ∥ Σ[ x ∶ P a ] (h x ≡ y) ∥♯[ ℓ ]))
  mutual→bijection a b fwd bwd = M.ĥ , (M.ĥ-inj , M.ĥ-surj)
    where
    module M = Bernstein (setP a) (sheafP a) (sheafP b)
      (read a b fwd .fst) (read a b fwd .snd)
      (read b a bwd .fst) (read b a bwd .snd)

  ∃bijection : (a b : C) → ∥ R a b ∥₁ → ∥ R b a ∥₁
    → ∥ Σ[ h ∶ (P a → P b) ]
        (((x y : P a) → h x ≡ h y → x ≡ y)
      × ((y : P b) → ∥ Σ[ x ∶ P a ] (h x ≡ y) ∥♯[ ℓ ])) ∥₁
  ∃bijection a b fwd bwd = rec₁ squash₁
    (λ w → rec₁ squash₁ (λ w' → ∣ mutual→bijection a b w w' ∣₁) bwd)
    fwd
```

</div>
</details>

