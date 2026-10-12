{-# OPTIONS --cubical --safe #-}
-- ∈-recursion of the form  R v = ⋃_{y ∈ v} G (R y),  by direct recursion on
-- the HIT into the sheaf set V𝔅.  Instances: the rank and the hierarchy V_α.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Sigma

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic

module Recursion {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

open import Constructions Ωr

private
  V = V𝔅 ℓ

module TRec (G : V → V) where

  R : V → V
  R (sett X ix) = ⋃ᶠ X (λ x → G (R (ix x)))
  R (seteq X Y ix iy f g i) =
    ⋃ᶠ-ext X Y (λ x → G (R (ix x))) (λ y → G (R (iy y)))
      (λ x → lf x (f x)) (λ y → lg y (g y)) i
    where
    -- local recursion on the sheaf existential keeps the termination checker happy
    lf : (x : X) → ∥ fiber iy (ix x) ∥ᶜ[ ℓ ] → ∥ Σ[ y ∈ Y ] G (R (iy y)) ≡ G (R (ix x)) ∥ᶜ[ ℓ ]
    lf x ∣ y , q ∣ᶜ = ∣ y , (λ j → G (R (q j))) ∣ᶜ
    lf x (squashᶜ a b j) = squashᶜ (lf x a) (lf x b) j
    lf x (denseᶜ P d h) = denseᶜ P d (λ p → lf x (h p))
    lg : (y : Y) → ∥ fiber ix (iy y) ∥ᶜ[ ℓ ] → ∥ Σ[ x ∈ X ] G (R (ix x)) ≡ G (R (iy y)) ∥ᶜ[ ℓ ]
    lg y ∣ x , q ∣ᶜ = ∣ x , (λ j → G (R (q j))) ∣ᶜ
    lg y (squashᶜ a b j) = squashᶜ (lg y a) (lg y b) j
    lg y (denseᶜ P d h) = denseᶜ P d (λ p → lg y (h p))
  R (glue P d h) = glue P d (λ p → R (h p))
  R (glue-β P d h p i) = glue-β P d (λ p → R (h p)) p i
  R (sep P d x y k i) = sep P d (R x) (R y) (λ p j → R (k p j)) i
  R (trunc x y p q i j) = trunc (R x) (R y) (cong R p) (cong R q) i j

  -- Membership specification, for every v.
  Spec : V → TV ℓ
  Spec v = ∀ᶜ λ z → ((z ∈ R v) ⇒ᶜ ∃ᶜ (λ y → (y ∈ v) ∧ᶜ (z ∈ G (R y))))
                 ∧ᶜ (∃ᶜ (λ y → (y ∈ v) ∧ᶜ (z ∈ G (R y))) ⇒ᶜ (z ∈ R v))

  spec : ∀ v → T (Spec v)
  spec = elimNull (λ v → fst (Spec v)) (λ v → snd (Spec v)) λ X ix _ z →
    (λ m → bindᶜ (⋃ᶠ→ X (λ x → G (R (ix x))) m) λ (x , zx) → ∣ ix x , ∣ x , refl ∣ᶜ , zx ∣ᶜ) ,
    (λ t → ⋃ᶠ← X (λ x → G (R (ix x))) (bindᶜ t λ (y , yv , zy) →
       bindᶜ yv λ (x , p) → ∣ x , subst (λ u → z ∈ₜ G (R u)) (sym p) zy ∣ᶜ))

  R→ : {v z : V} → z ∈ₜ R v → ∥ Σ[ y ∈ V ] (y ∈ₜ v) × (z ∈ₜ G (R y)) ∥ᶜ[ ℓ ]
  R→ {v} {z} = fst (spec v z)

  R← : {v z : V} → ∥ Σ[ y ∈ V ] (y ∈ₜ v) × (z ∈ₜ G (R y)) ∥ᶜ[ ℓ ] → z ∈ₜ R v
  R← {v} {z} = snd (spec v z)

-- rank v = ⋃_{y ∈ v} succ (rank y)
rank : V → V
rank = TRec.R succ

-- Vh α = ⋃_{β ∈ α} 𝒫 (Vh β), for every set α
Vh : V → V
Vh = TRec.R 𝒫
