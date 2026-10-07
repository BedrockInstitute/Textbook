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

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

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

## Excluded middle for propositions at the density level

```agda
private
  sameLevel : Resizing ℓ ℓ
  sameLevel P = P , idEquiv ⟨ P ⟩

  open Classical sameLevel using ( excluded-middle )
```

## The Bernstein construction

```agda
module Bernstein {A B : Type ℓ} (setA : isSet A) (sA : isSheaf ℓ A) (sB : isSheaf ℓ B)
                 (f : A → B) (fi : (x y : A) → f x ≡ f y → x ≡ y)
                 (g : B → A) (gi : (x y : B) → g x ≡ g y → x ≡ y) where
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

## Small presentations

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

```agda
module MutualInj {ℓ₁ ℓ₂ : Level} (C : Type ℓ₁) (P : C → Type ℓ)
    (R : (a b : C) → Type ℓ₂)
    (setP : (a : C) → isSet (P a)) (sheafP : (a : C) → isSheaf ℓ (P a))
    (read : (a b : C) → R a b
          → Σ[ f ∶ (P a → P b) ] ((x y : P a) → f x ≡ f y → x ≡ y)) where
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
