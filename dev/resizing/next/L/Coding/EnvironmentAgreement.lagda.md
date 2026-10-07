```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Environment sets, read inside the model
<!--zh-->
# 在模型内部读取环境集
<!--ja-->
# モデル内部での環境集合の読み取り
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.EnvironmentAgreement {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; ∥_∥♯[_]; rec♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Model {ℓ} Ωr using ( envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ωr
  using ( envSetAt; extAt-out; extAt-in; extAt-in-both; numL )
open import L.Coding.EnvironmentSet {ℓ} Ωr
  using ( envSet; envSet-in; envSet-out; envS; envOver; module Recover )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  nn : ℕ → S
  nn j = # j , numL j

  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t
```

## Agreement with the environment set

```agda
module Ambient (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  (hE : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯) where

  into : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
       → z .fst ∈ᵗ (envSet B m) .fst
  into z hz = subst (λ w → w ∈ᵗ (envSet B m) .fst)
    (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    where
    ov : ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
    ov = extAt-out Ei (envOverAt zero (suc di) (suc bi)) γ hE z hz

  outof : (z : S) → z .fst ∈ᵗ (envSet B m) .fst
        → z .fst ∈ᵗ (lookup Ei γ) .fst
  outof z hz = recΩ (z .fst ∈ (lookup Ei γ) .fst)
    (λ { (g , eg) →
      extAt-in Ei (envOverAt zero (suc di) (suc bi)) γ hE z
        (envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
          (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
          (sym eg) (sym qd) (sym qb)
          (envOver B g)) })
    (envSet-out B m z hz)

module AmbientHolds (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qE : (lookup Ei γ) .fst ≡ (envSet B m) .fst)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  where

  holds : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯
  holds = extAt-in-both Ei (envOverAt zero (suc di) (suc bi)) γ fwd bwd
    where
    fwd : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
        → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
    fwd z hz = recΩ ((z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi))
      (λ { (g , eg) → envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
             (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
             (sym eg) (sym qd) (sym qb) (envOver B g) })
      (envSet-out B m z (subst (λ w → z .fst ∈ᵗ w) qE hz))

    bwd : (z : S) → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
        → z .fst ∈ᵗ (lookup Ei γ) .fst
    bwd z h = subst (λ w → z .fst ∈ᵗ w) (sym qE)
      (subst (λ w → w ∈ᵗ (envSet B m) .fst)
        (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb h))
        (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb h)))
```
