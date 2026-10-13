{-# OPTIONS --cubical --safe #-}
-- The fusion on the sheaf hierarchy: every set is Accᶜ-accessible with no
-- axiom, and ∈-recursion into any family of sheaf sets (data!) follows by
-- structural recursion, with its defining equation.
module AccFusionV where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Data.Sigma

open import Null
open import VB
open import VBExt
open import Sharp using (isSheafSet)
open import Presentation using (elimProp)
open import AccFusion

module _ {ℓ : Level} where
  private V = V𝔅 ℓ

  open Sheafified (_∈ₜ_ {ℓ}) ℓ public
    renaming (glue to glueᶜ; glue-β to glueᶜ-β; sep to sepᶜ; trunc to truncᶜ)

  -- No axiom: the sett case eliminates the sheaf existential into the null
  -- proposition Accᶜ y; the glue case is the glue constructor of Accᶜ.
  wfᶜ : WellFoundedᶜ
  wfᶜ = elimProp (λ x → isPropAccᶜ) sett-case glue-case
    where
    sett-case : (X : Type ℓ) (ix : X → V) → ((a : X) → Accᶜ (ix a)) → Accᶜ (sett X ix)
    sett-case X ix ih = acc λ y m →
      recᶜ (Accᶜₚ y) (isNullAccᶜ y) (λ (a , p) → subst Accᶜ p (ih a)) m
    glue-case : (P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V)
             → ((p : ⟨ P ⟩) → Accᶜ (h p)) → Accᶜ (glue P d h)
    glue-case P d h ih = acc λ y m → glueᶜ P d (λ p → access (ih p) y (m p))

  -- V𝔅 is itself a sheaf set.
  sheafV : isSheafSet ℓ V
  sheafV = record { setY = trunc ; glueY = glue ; glueYβ = glue-β ; sepY = sep }

  -- Data-producing ∈-recursion into a family of sheaf sets, with its equation.
  module ∈-Recursion {ℓy : Level} {Y : V → Type ℓy} (S : (x : V) → isSheafSet ℓ (Y x))
                     (step : (x : V) → ((y : V) → y ∈ₜ x → Y y) → Y x) where
    open Rec S step using (rec)
    open RecLaw S step using (rec-eq)

    ∈-rec : (x : V) → Y x
    ∈-rec x = rec (wfᶜ x)

    ∈-rec-eq : (x : V) → ∈-rec x ≡ step x (λ y _ → ∈-rec y)
    ∈-rec-eq x = rec-eq (wfᶜ x) ∙ cong (step x) (funExt λ y → funExt λ r →
      cong rec (isPropAccᶜ (access (wfᶜ x) y r) (wfᶜ y)))

  -- Foundation as the null eliminator, and no host descent, for ∈ itself.
  ∈-induction : {ℓz : Level} (Z : V → hProp ℓz) → ((x : V) → isNull ℓ (Z x))
              → ((x : V) → ((y : V) → y ∈ₜ x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : V) → ⟨ Z x ⟩
  ∈-induction = induction wfᶜ
