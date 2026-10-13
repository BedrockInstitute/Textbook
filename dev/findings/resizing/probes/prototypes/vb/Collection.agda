{-# OPTIONS --cubical --safe #-}
-- Collection and Replacement in V𝔅.  Collection: for each member of a, take
-- the least rank of a witness (data, by `least`), and collect the stages.
-- Replacement: ¬¬-unique values are extracted as data.  No choice.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic

module Collection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

open import Constructions Ωr
open import Recursion Ωr
open import Ordinal Ωr
open Codes Ωr using (rsz)
open WithResizing rsz using (extract)

private
  V = V𝔅 ℓ

------------------------------------------------------------------------
-- Bounding lemma: every set lies in the stage after its rank.

rank-self : (y z : V) → z ∈ₜ y → rank z ∈ₜ rank y
rank-self y z zy = TRec.R← succ {y} {rank z} ∣ z , zy , self∈succ (rank z) ∣ᶜ

sub-rank : ∀ y → y ⊆ Vh (rank y)
sub-rank = ∈-indᶜ (λ y → y ⊆ᶜ Vh (rank y)) λ y ih z zy →
  TRec.R← 𝒫 {rank y} {z} ∣ rank z , rank-self y z zy , 𝒫← {Vh (rank z)} {z} (ih z zy) ∣ᶜ

in-stage : (y : V) → y ∈ₜ Vh (succ (rank y))
in-stage y = TRec.R← 𝒫 {succ (rank y)} {y}
  ∣ rank y , self∈succ (rank y) , 𝒫← {Vh (rank y)} {y} (sub-rank y) ∣ᶜ

------------------------------------------------------------------------

module _ (a : V) (φ : V → V → TV ℓ) where

  opaque
    collection : (∀ x → x ∈ₜ a → T (∃ᶜ λ y → φ x y))
               → Σ[ b ∈ V ] (∀ x → x ∈ₜ a → T (∃ᶜ λ y → (y ∈ b) ∧ᶜ φ x y))
    collection tot = b , cover
      where
      Sₛ : ⟪ a ⟫ → V → TV ℓ
      Sₛ s α = ∃ᶜ λ y → φ (mem a s) y ∧ᶜ (rank y ≈ᶜ α)

      minimal : (s : ⟪ a ⟫) → Σ[ α ∈ V ] T (LeastOrd.Minimalᶜ (Sₛ s) α)
      minimal s = LeastOrd.least (Sₛ s) λ k →
        ∥∥ᶜ→¬¬ (tot (mem a s) (mem∈ a s)) λ (y , φy) →
          k (rank y , rank-ord y , ∣ y , φy , refl ∣ᶜ)

      α : ⟪ a ⟫ → V
      α s = fst (minimal s)

      b : V
      b = ⋃ᶠ ⟪ a ⟫ (λ s → Vh (succ (α s)))

      cover : ∀ x → x ∈ₜ a → T (∃ᶜ λ y → (y ∈ b) ∧ᶜ φ x y)
      cover x m = bindᶜ (snd (fst (snd (minimal s)))) λ (y , φy , r) →
        ∣ y , ⋃ᶠ← ⟪ a ⟫ (λ s → Vh (succ (α s)))
                ∣ s , subst (λ γ → y ∈ₜ Vh (succ γ)) r (in-stage y) ∣ᶜ ,
              subst (λ u → T (φ u y)) (mem-index a m) φy ∣ᶜ
        where s : ⟪ a ⟫
              s = index a m

  module _ (tot : ∀ x → x ∈ₜ a → T (∃ᶜ λ y → φ x y))
           (functional : ∀ x y y' → x ∈ₜ a → T (φ x y) → T (φ x y') → y ≡ y') where

    opaque
      private
        value : (s : ⟪ a ⟫) → Σ[ y ∈ V ] T (φ (mem a s) y)
        value s = extract (λ y → fst (φ (mem a s) y)) (λ y → snd (φ (mem a s) y))
          (λ y y' → functional (mem a s) y y' (mem∈ a s))
          (∥∥ᶜ→¬¬ (tot (mem a s) (mem∈ a s)))

      image : V
      image = sett ⟪ a ⟫ (λ s → fst (value s))

      image→ : {z : V} → z ∈ₜ image → T (∃ᶜ λ x → (x ∈ a) ∧ᶜ φ x z)
      image→ m = bindᶜ m λ (s , p) →
        ∣ mem a s , mem∈ a s , subst (λ u → T (φ (mem a s) u)) p (snd (value s)) ∣ᶜ

      image← : {z : V} → T (∃ᶜ λ x → (x ∈ a) ∧ᶜ φ x z) → z ∈ₜ image
      image← {z} t = bindᶜ t λ (x , xa , φxz) →
        ∣ index a xa ,
          functional x _ z xa
            (subst (λ u → T (φ u (fst (value (index a xa))))) (mem-index a xa)
                   (snd (value (index a xa))))
            φxz ∣ᶜ
