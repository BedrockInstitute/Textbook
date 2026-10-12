{-# OPTIONS --cubical --safe #-}
-- Bedrock's first-order syntax (FOL.Syntax) and its ¬¬-valued Tarski
-- semantics in V𝔅: every formula denotes a null truth value.  Under
-- ΩResizing the semantics validates classical logic.
module Semantics where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Structure
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.FinData using (Fin)
open import Cubical.Data.Vec using (Vec; _∷_; lookup)
open import Cubical.Data.Sum using (inl; inr)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic

open import FOL.Syntax public
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈; ¬̇_ )

module _ {ℓ : Level} where
  private V = V𝔅 ℓ

  ⟦_⟧ : ∀ {n} → Term V n → Vec V n → V
  ⟦ con k ⟧ γ = k
  ⟦ var i ⟧ γ = lookup i γ

  infix 4 _⊨_
  _⊨_ : ∀ {n} → Vec V n → Formula V n → TV ℓ
  γ ⊨ t ∈̇ u = ⟦ t ⟧ γ ∈ ⟦ u ⟧ γ
  γ ⊨ t ≐ u = ⟦ t ⟧ γ ≈ᶜ ⟦ u ⟧ γ
  γ ⊨ φ ∧̇ ψ = (γ ⊨ φ) ∧ᶜ (γ ⊨ ψ)
  γ ⊨ φ ∨̇ ψ = (γ ⊨ φ) ∨ᶜ (γ ⊨ ψ)
  γ ⊨ φ ⇒̇ ψ = (γ ⊨ φ) ⇒ᶜ (γ ⊨ ψ)
  γ ⊨ ⊥̇     = ⊥ᶜ
  γ ⊨ ∃̇ φ   = ∃ᶜ λ x → x ∷ γ ⊨ φ
  γ ⊨ ∀̇ φ   = ∀ᶜ λ x → x ∷ γ ⊨ φ
  γ ⊨ ∀̇∈ t φ = ∀ᶜ λ x → (x ∈ ⟦ t ⟧ γ) ⇒ᶜ (x ∷ γ ⊨ φ)
  γ ⊨ ∃̇∈ t φ = ∃ᶜ λ x → (x ∈ ⟦ t ⟧ γ) ∧ᶜ (x ∷ γ ⊨ φ)

  -- The semantics is classical: excluded middle and double negation
  -- elimination hold for every formula.  Only ΩResizing is used.
  module Classical (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
    open Codes Ωr using (rsz)
    open WithResizing rsz using (null→stable; ¬¬→∥∥ᶜ)

    excluded-middle : ∀ {n} (γ : Vec V n) (φ : Formula V n) → T (γ ⊨ φ ∨̇ ¬̇ φ)
    excluded-middle γ φ = ¬¬→∥∥ᶜ λ k → k (inr λ x → ⊥.rec (k (inl x)))

    double-negation : ∀ {n} (γ : Vec V n) (φ : Formula V n) → T (γ ⊨ ¬̇ ¬̇ φ ⇒̇ φ)
    double-negation γ φ nn =
      null→stable (fst (γ ⊨ φ)) (snd (γ ⊨ φ)) λ na → lower (nn λ x → lift (na x))
