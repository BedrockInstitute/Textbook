{-# OPTIONS --cubical --safe #-}
-- Stage 0.5 spike: host accessibility of ∈ on the sheaf hierarchy.
--
-- Results (all machine-checked below, no axioms except where Ωr is a module
-- parameter):
--   (1) acc-from-null : if Acc is null at every set, every set is accessible.
--       The glue constructor is exactly the place where nullness is needed.
--   (2) null-from-acc : conversely, if every set is accessible, Acc is null.
--   (3) Under ΩResizing, "Acc is null" is equivalent to "Acc is ¬¬-stable".
--   (4) no-descent    : the null ∈-induction schema alone (no Acc) already
--       excludes every host-level infinite ∈-descending sequence.
-- So "∀ x → Acc x" is equivalent to ¬¬-stability of Acc; see AccSpike.md.
module AccSpike where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Induction.WellFounded using (Acc; acc; isPropAcc; WellFounded)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic
open import Presentation using (elimProp)

private variable ℓ : Level

module _ {ℓ : Level} where
  private
    V = V𝔅 ℓ

  Accᵥ : V → Type (ℓ-suc ℓ)
  Accᵥ = Acc _∈ₜ_

  Accₚ : V → hProp (ℓ-suc ℓ)
  Accₚ y = Accᵥ y , isPropAcc y

  access : {x : V} → Accᵥ x → (y : V) → y ∈ₜ x → Accᵥ y
  access (acc r) = r

  AccNull : Type (ℓ-suc ℓ)
  AccNull = (y : V) → isNull ℓ (Accₚ y)

  AccStable : Type (ℓ-suc ℓ)
  AccStable = (y : V) → ¬¬ Accᵥ y → Accᵥ y

  -- (1) Nullness of Acc suffices: the sett case uses it to eliminate the sheaf
  --     existential, the glue case uses it to discharge the dense proposition.
  acc-from-null : AccNull → WellFounded _∈ₜ_
  acc-from-null n = elimProp (λ x → isPropAcc x) sett-case glue-case
    where
    sett-case : (X : Type ℓ) (ix : X → V) → ((a : X) → Accᵥ (ix a)) → Accᵥ (sett X ix)
    sett-case X ix ih = acc λ y m →
      recᶜ (Accₚ y) (n y) (λ (a , p) → subst Accᵥ p (ih a)) m
    glue-case : (P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V)
             → ((p : ⟨ P ⟩) → Accᵥ (h p)) → Accᵥ (glue P d h)
    glue-case P d h ih = acc λ y m → n y P d (λ p → access (ih p) y (m p))

  -- (2) The converse is immediate.
  null-from-acc : WellFounded _∈ₜ_ → AccNull
  null-from-acc wf y P d f = wf y

  -- (4) No host-level infinite descending ∈-sequence, from ∈-induction for
  --     null predicates only.  "f n ≢ x for all n" is a negation, hence null.
  no-descent : (f : ℕ → V) → ¬ ((n : ℕ) → f (suc n) ∈ₜ f n)
  no-descent f desc = avoid (f zero) zero refl
    where
    Avoid : V → hProp (ℓ-suc ℓ)
    Avoid x = ((n : ℕ) → f n ≡ x → ⊥) , isPropΠ2 λ _ _ → ⊥.isProp⊥
    nullAvoid : (x : V) → isNull ℓ (Avoid x)
    nullAvoid x = nullΠ ℓ (λ n → (f n ≡ x → ⊥) , isPropΠ λ _ → ⊥.isProp⊥)
                          (λ n → null¬ (f n ≡ x))
    avoid : (x : V) → (n : ℕ) → f n ≡ x → ⊥
    avoid = ∈-ind Avoid nullAvoid λ x ih n p →
      ih (f (suc n)) (subst (f (suc n) ∈ₜ_) p (desc n)) (suc n) refl

  -- (3) Under ΩResizing, nullness and ¬¬-stability of Acc coincide.
  module Stability (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
    open Codes Ωr using (rsz)
    open WithResizing rsz using (null→stable)

    null→stableAcc : AccNull → AccStable
    null→stableAcc n y = null→stable (Accₚ y) (n y)

    stable→nullAcc : AccStable → AccNull
    stable→nullAcc s y = stable→null ℓ (Accₚ y) (s y)

    -- Hence: every set is accessible iff Acc is ¬¬-stable.
    wf↔stable : (WellFounded _∈ₜ_ → AccStable) × (AccStable → WellFounded _∈ₜ_)
    wf↔stable = (λ wf → null→stableAcc (null-from-acc wf))
              , (λ s → acc-from-null (stable→nullAcc s))
