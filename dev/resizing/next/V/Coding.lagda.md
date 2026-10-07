```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding inside the cumulative hierarchy
<!--zh-->
# 累积层级内的符号化
<!--ja-->
# 累積階層の内部での符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module V.Coding {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Coding
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-irrefl )
open import V.Constructions {ℓ} Ωr
  using ( Path♯; nullPath; ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←
        ; #_; self∈sucV; ∈sucV-inl )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Nat.Order using ( _<_; <-split; ¬-<-zero; _≟_; lt; eq; gt )
```

## Numerals are injective

```agda
#mono : (m n : ℕ) → m < n → # m ∈ᵗ # n
#mono m zero    m<0    = ⊥₀-rec (¬-<-zero m<0)
#mono m (suc n) m<sucn = ⊎-rec
  (λ m<n → ∈sucV-inl (#mono m n m<n))
  (λ m≡n → subst (λ M → # M ∈ᵗ # suc n) (sym m≡n) (self∈sucV (# n)))
  (<-split m<sucn)

#-inj : (m n : ℕ) → # m ≡ # n → m ≡ n
#-inj m n #m≡#n with m ≟ n
... | eq m≡n = m≡n
... | lt m<n = ⊥₀-rec (∈-irrefl (# n) (subst (_∈ᵗ # n) #m≡#n (#mono m n m<n)))
... | gt n<m = ⊥₀-rec (∈-irrefl (# m) (subst (_∈ᵗ # m) (sym #m≡#n) (#mono n m n<m)))

#-inj′ : ∀ {m n} → # m ≡ # n → m ≡ n
#-inj′ {m} {n} = #-inj m n
```

## Ordered pairs

```agda
private
  inl∈⁅,⁆ : {a b x : V♯} → x ≡ a → x ∈ᵗ ⁅ a , b ⁆
  inl∈⁅,⁆ e = pair← ∣ inl e ∣♯

  inr∈⁅,⁆ : {a b x : V♯} → x ≡ b → x ∈ᵗ ⁅ a , b ⁆
  inr∈⁅,⁆ e = pair← ∣ inr e ∣♯

  singl-inj : {a c : V♯} → ⁅ a ⁆s ≡ ⁅ c ⁆s → a ≡ c
  singl-inj {a} q = singl→ (subst (a ∈ᵗ_) q (singl← refl))

  singl≡pair : {a c d : V♯} → ⁅ a ⁆s ≡ ⁅ c , d ⁆ → (c ≡ a) × (d ≡ a)
  singl≡pair {a} {c} {d} q =
      singl→ (subst (c ∈ᵗ_) (sym q) (inl∈⁅,⁆ {a = c} {b = d} refl))
    , singl→ (subst (d ∈ᵗ_) (sym q) (inr∈⁅,⁆ {a = c} {b = d} refl))
```

```agda
pr : V♯ → V♯ → V♯
pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆

pr-inj : ∀ {a b c d} → pr a b ≡ pr c d → (a ≡ c) × (b ≡ d)
pr-inj {a} {b} {c} {d} p = a≡c , b≡d
  where
  a≡c : a ≡ c
  a≡c = rec♯ (Path♯ a c) (nullPath a c) (⊎-rec singl-inj (λ e → sym (singl≡pair e .fst)))
    (pair→ (subst (⁅ a ⁆s ∈ᵗ_) p (inl∈⁅,⁆ {b = ⁅ a , b ⁆} refl)))

  d≡b-from-K : a ≡ b → d ≡ b
  d≡b-from-K a≡b = rec♯ (Path♯ d b) (nullPath d b)
    (⊎-rec
      (λ e → singl≡pair (sym e) .snd ∙ a≡b)
      (λ e → rec♯ (Path♯ d b) (nullPath d b)
        (⊎-rec (λ d≡a → d≡a ∙ a≡b) (λ d≡b → d≡b))
        (pair→ (subst (d ∈ᵗ_) e (inr∈⁅,⁆ {a = c} refl)))))
    (pair→ (subst (⁅ c , d ⁆ ∈ᵗ_) (sym p) (inr∈⁅,⁆ {a = ⁅ c ⁆s} refl)))

  b≡d : b ≡ d
  b≡d = rec♯ (Path♯ b d) (nullPath b d)
    (⊎-rec
      (λ e → sym (d≡b-from-K (a≡c ∙ sym (singl≡pair (sym e) .snd))))
      (λ e → rec♯ (Path♯ b d) (nullPath b d)
        (⊎-rec (λ b≡c → sym (d≡b-from-K (a≡c ∙ sym b≡c))) (λ b≡d → b≡d))
        (pair→ (subst (b ∈ᵗ_) e (inr∈⁅,⁆ {a = a} refl)))))
    (pair→ (subst (⁅ a , b ⁆ ∈ᵗ_) p (inr∈⁅,⁆ {a = ⁅ a ⁆s} refl)))
```

```agda
module VCode = FOL.Coding {ℓ} 𝒮ᵥ pr pr-inj #_ #-inj′
```
