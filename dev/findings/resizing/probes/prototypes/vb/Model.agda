{-# OPTIONS --cubical --safe #-}
-- V𝔅 ⊨ classical ZF + Collection, from ΩResizing (ℓ-suc ℓ) ℓ alone:
-- no LEM, no choice of any form.
--
-- The record mirrors Bedrock's FOL.ZFModel.isZFModel, with truth values in
-- the null propositions TV ℓ instead of hProp, and with three changes:
--   * the semantics is classical (excluded middle is a field);
--   * Foundation is ∈-induction for every null predicate, the classical
--     schema form (host-level Acc is not claimed, see README);
--   * Replacement only asks for ¬¬-existence and uniqueness, and
--     Collection is added.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData using (Fin)
open import Cubical.Data.Vec using (Vec; _∷_; [])
open import Cubical.Data.Empty as ⊥ using (⊥)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic
open import Semantics

module Model {ℓ : Level} where

private
  V = V𝔅 ℓ

IsSetOf : (V → TV ℓ) → V → Type (ℓ-suc (ℓ-suc ℓ))
IsSetOf Q b = (x : V) → (x ∈ b) ≡ Q x

SetOf : (V → TV ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
SetOf Q = Σ[ b ∈ V ] IsSetOf Q b

setOf-unique : (Q : V → TV ℓ) → SetOf Q → isContr (SetOf Q)
setOf-unique Q (b , sp) = (b , sp) , λ (b' , sp') →
  Σ≡Prop (λ c → isPropΠ λ x → isSetNProp ℓ (ℓ-suc ℓ) _ _)
    (extensionality b b'
      (λ x m → transport (cong T (sp x ∙ sym (sp' x))) m)
      (λ x m → transport (cong T (sp' x ∙ sym (sp x))) m))

record isClassicalZFModel : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    excluded-middle : ∀ {n} (γ : Vec V n) (φ : Formula V n) → T (γ ⊨ φ ∨̇ ¬̇ φ)
    extensional     : (a b : V) → (∀ x → x ∈ₜ a → x ∈ₜ b) → (∀ x → x ∈ₜ b → x ∈ₜ a) → a ≡ b
    foundation      : (Z : V → TV ℓ) → (∀ x → (∀ y → y ∈ₜ x → T (Z y)) → T (Z x)) → ∀ x → T (Z x)
    hasEmpty        : isContr (SetOf λ _ → ⊥ᶜ)
    hasPair         : (a b : V) → isContr (SetOf λ x → (x ≈ᶜ a) ∨ᶜ (x ≈ᶜ b))
    hasUnion        : (a : V) → isContr (SetOf λ x → ∃ᶜ λ y → (y ∈ a) ∧ᶜ (x ∈ y))
    hasSeparation   : (a : V) (φ : Formula V 1)
                    → isContr (SetOf λ x → (x ∈ a) ∧ᶜ (x ∷ [] ⊨ φ))
    hasPower        : (a : V) → isContr (SetOf λ x → x ⊆ᶜ a)
    numeral         : ℕ → V
    numeral-zero    : (z : V) → z ∈ₜ numeral zero → ⊥
    numeral-suc     : (n : ℕ) (z : V)
                    → (z ∈ numeral (suc n)) ≡ ((z ∈ numeral n) ∨ᶜ (z ≈ᶜ numeral n))
    hasInfinity     : isContr (SetOf λ x → ∃ᶜ λ (n : Lift {j = ℓ-suc ℓ} ℕ) → x ≈ᶜ numeral (lower n))
    hasReplacement  : (a : V) (φ : Formula V 2)
                    → (∀ x → x ∈ₜ a → T (∃ᶜ λ y → y ∷ x ∷ [] ⊨ φ))
                    → (∀ x y y' → x ∈ₜ a → T (y ∷ x ∷ [] ⊨ φ) → T (y' ∷ x ∷ [] ⊨ φ) → y ≡ y')
                    → isContr (SetOf λ y → ∃ᶜ λ x → (x ∈ a) ∧ᶜ (y ∷ x ∷ [] ⊨ φ))
    hasCollection   : (a : V) (φ : Formula V 2)
                    → (∀ x → x ∈ₜ a → T (∃ᶜ λ y → y ∷ x ∷ [] ⊨ φ))
                    → Σ[ b ∈ V ] (∀ x → x ∈ₜ a → T (∃ᶜ λ y → (y ∈ b) ∧ᶜ (y ∷ x ∷ [] ⊨ φ)))

module Proof (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
  open import Constructions Ωr
  open import Collection Ωr
  open Semantics.Classical Ωr

  private
    set : (Q : V → TV ℓ) (b : V) → (∀ x → x ∈ₜ b → T (Q x)) → (∀ x → T (Q x) → x ∈ₜ b)
        → isContr (SetOf Q)
    set Q b to from = setOf-unique Q (b , λ x → TV≡ (to x) (from x))

  emptyZ : isContr (SetOf λ _ → ⊥ᶜ)
  emptyZ = set _ ∅ (λ x m → ⊥.rec (∉∅ x m)) (λ x b → ⊥.rec* b)

  pairZ : (a b : V) → isContr (SetOf λ x → (x ≈ᶜ a) ∨ᶜ (x ≈ᶜ b))
  pairZ a b = set _ (pair a b) (λ x → pair→) (λ x → pair←)

  unionZ : (a : V) → isContr (SetOf λ x → ∃ᶜ λ y → (y ∈ a) ∧ᶜ (x ∈ y))
  unionZ a = set _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)

  sepZ : (a : V) (φ : Formula V 1) → isContr (SetOf λ x → (x ∈ a) ∧ᶜ (x ∷ [] ⊨ φ))
  sepZ a φ = set _ (separate a P nP) (λ x → separate→ a P nP) (λ x (m , h) → separate← a P nP m h)
    where P = λ x → fst (x ∷ [] ⊨ φ) ; nP = λ x → snd (x ∷ [] ⊨ φ)

  powerZ : (a : V) → isContr (SetOf λ x → x ⊆ᶜ a)
  powerZ a = set _ (𝒫 a) (λ x → 𝒫→) (λ x → 𝒫←)

  sucZ : (n : ℕ) (z : V) → (z ∈ numeral (suc n)) ≡ ((z ∈ numeral n) ∨ᶜ (z ≈ᶜ numeral n))
  sucZ n z = TV≡ succ→ succ←

  infZ : isContr (SetOf λ x → ∃ᶜ λ (n : Lift {j = ℓ-suc ℓ} ℕ) → x ≈ᶜ numeral (lower n))
  infZ = set _ ω
    (λ x m → bindᶜ (ω→ m) λ (n , p) → ∣ lift (lower n) , p ∣ᶜ)
    (λ x t → ω← (bindᶜ t λ (n , p) → ∣ lift (lower n) , p ∣ᶜ))

  module _ (a : V) (φ : Formula V 2) where
    private
      Φ : V → V → TV ℓ
      Φ x y = y ∷ x ∷ [] ⊨ φ

    replZ : (∀ x → x ∈ₜ a → T (∃ᶜ λ y → y ∷ x ∷ [] ⊨ φ))
          → (∀ x y y' → x ∈ₜ a → T (y ∷ x ∷ [] ⊨ φ) → T (y' ∷ x ∷ [] ⊨ φ) → y ≡ y')
          → isContr (SetOf λ y → ∃ᶜ λ x → (x ∈ a) ∧ᶜ (y ∷ x ∷ [] ⊨ φ))
    replZ tot fun = set _ (image a Φ tot fun) (λ y → image→ a Φ tot fun) (λ y → image← a Φ tot fun)

    collZ : (∀ x → x ∈ₜ a → T (∃ᶜ λ y → y ∷ x ∷ [] ⊨ φ))
          → Σ[ b ∈ V ] (∀ x → x ∈ₜ a → T (∃ᶜ λ y → (y ∈ b) ∧ᶜ (y ∷ x ∷ [] ⊨ φ)))
    collZ = collection a Φ

  V𝔅⊨ZF : isClassicalZFModel
  V𝔅⊨ZF = record
    { excluded-middle = excluded-middle
    ; extensional     = extensionality
    ; foundation      = ∈-indᶜ
    ; hasEmpty        = emptyZ
    ; hasPair         = pairZ
    ; hasUnion        = unionZ
    ; hasSeparation   = sepZ
    ; hasPower        = powerZ
    ; numeral         = numeral
    ; numeral-zero    = ∉∅
    ; numeral-suc     = sucZ
    ; hasInfinity     = infZ
    ; hasReplacement  = replZ
    ; hasCollection   = collZ
    }

V𝔅⊨ZF : ΩResizing (ℓ-suc ℓ) ℓ → isClassicalZFModel
V𝔅⊨ZF Ωr = Proof.V𝔅⊨ZF Ωr
