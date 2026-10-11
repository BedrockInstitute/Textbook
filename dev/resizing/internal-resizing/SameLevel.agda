{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe A (positive, no assumption).
-- At a single level every lemma of Base.InternalClassical.Classical is free:
-- when the propositions and the dense propositions share the level ℓ, a null
-- proposition is stable, a dense truncation is a sheaf existential, every
-- proposition is decided in the sheaf existential, and the sheaf existential of
-- an ℓ-type is just its double negation.  The book's `Classical` module needs
-- `Resizing ℓ₁ ℓ₀` only because there the proposition lives at ℓ₁ = ℓ+1 while
-- the topology tests dense propositions at ℓ₀ = ℓ.

open import Base.Prelude

module SameLevel {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; ∥_∥♯[_]; ∣_∣♯; squash♯; dense♯; rec♯; ∥∥♯→¬¬ )
open import Base.InternalClassical using ( decProp; denseDec )
open import LocallySmall {ℓ} using ( Ω₀; stable₀ )
open import Extract {ℓ} using ( extract♯ )

open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

-- 1. null → stable (compare Classical.null→stable, which takes Resizing)
null→stable₀ : (A : hProp ℓ) → isNull ℓ A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
null→stable₀ A nA nna = nA A nna (λ a → a)

-- the same statement for Ω₀ = hProp♯ ℓ ℓ, already in the prior probe
_ : (A : Ω₀) → ⟨ ¬ ¬ A .fst ⟩ → ⟨ A .fst ⟩
_ = stable₀

-- 2. ¬¬ → sheaf existential (compare Classical.¬¬→∥∥♯, which takes Resizing)
¬¬→∥∥♯₀ : {X : Type ℓ} → isDense ∥ X ∥ₚ → ∥ X ∥♯[ ℓ ]
¬¬→∥∥♯₀ {X} nnx = dense♯ ∥ X ∥ₚ nnx (rec₁ squash♯ ∣_∣♯)

-- hence, for an ℓ-type, the sheaf existential is exactly the double negation
∥∥♯≃¬¬ : (X : Type ℓ) → ∥ X ∥♯[ ℓ ] ≃ isDense ∥ X ∥ₚ
∥∥♯≃¬¬ X = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) ∥∥♯→¬¬ ¬¬→∥∥♯₀

-- 3. excluded middle in the sheaf existential (compare Classical.excluded-middle)
excluded-middle₀ : (Q : hProp ℓ) → ∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]
excluded-middle₀ Q = dense♯ (decProp Q) (denseDec Q) ∣_∣♯

-- 4. by cases into a null goal (compare Classical.byCases)
byCases₀ : ∀ {ℓ'} (Q : hProp ℓ) (Z : hProp ℓ') → isNull ℓ Z
         → (⟨ Q ⟩ → ⟨ Z ⟩) → (⟨ ¬ Q ⟩ → ⟨ Z ⟩) → ⟨ Z ⟩
byCases₀ Q Z nZ f g = nZ (decProp Q) (denseDec Q) (⊎-rec f g)

-- 5. definite description into a sheaf: Extract.extract♯ (prior probe), no Resizing
_ = extract♯
