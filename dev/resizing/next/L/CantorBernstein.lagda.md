```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cantor–Schröder–Bernstein inside L
<!--zh-->
# L 内部的 Cantor–Schröder–Bernstein 定理
<!--ja-->
# L の内部における Cantor–Schröder–Bernstein の定理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.CantorBernstein {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( ZFStructure )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; isSet⟪⟫; isSheaf⟪⟫ )
open import V.CantorBernstein {ℓ} Ωr using ( module MutualInj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL )
open import L.Coding.Injection {ℓ} Ωr using ( module Small )
open ZFStructure 𝒮ʟ using ( S )
```

```agda
setPL : (a : S) → isSet (⟪ a .fst ⟫)
setPL a = isSet⟪⟫ (a .fst)

readL : (a b : S) → Σ[ F ∶ S ] InjCode F a b
      → Σ[ f ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ] ((x y : ⟪ a .fst ⟫) → f x ≡ f y → x ≡ y)
readL a b (F , sv , dm , ij , ran) = SM.small , SM.small-inj
  where
  module SM = Small F a b sv dm ij ran

module MutualInjL = MutualInj S (λ a → ⟪ a .fst ⟫)
  (λ a b → Σ[ F ∶ S ] InjCode F a b) setPL (λ a → isSheaf⟪⟫ (a .fst)) readL

Bijection : S → S → Type (ℓ-suc ℓ)
Bijection a b = Σ[ h ∶ (⟪ a .fst ⟫ → ⟪ b .fst ⟫) ]
  (((x y : ⟪ a .fst ⟫) → h x ≡ h y → x ≡ y)
  × ((y : ⟪ b .fst ⟫) → ∥ Σ[ x ∶ ⟪ a .fst ⟫ ] (h x ≡ y) ∥♯[ ℓ ]))

mutual-inj→bijection : (a b : S) → InjL a b → InjL b a → ∥ Bijection a b ∥♯[ ℓ ]
mutual-inj→bijection a b fwd bwd =
  rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ u → rec♯ ∥ Bijection a b ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (λ v → ∣ MutualInjL.mutual→bijection a b u v ∣♯) bwd)
    fwd
```
