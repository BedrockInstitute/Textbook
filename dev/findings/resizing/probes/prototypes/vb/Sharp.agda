{-# OPTIONS --cubical --safe #-}
module Sharp where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (isProp→SquareP)
open import Cubical.Relation.Nullary using (¬_)
open import Null

private variable ℓx ℓy : Level

-- ¬¬-sheafification of an arbitrary type, truncated to a set.
data ♯[_] (ℓ₀ : Level) (X : Type ℓx) : Type (ℓ-max ℓx (ℓ-suc ℓ₀)) where
  η      : X → ♯[ ℓ₀ ] X
  glue   : (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → ♯[ ℓ₀ ] X) → ♯[ ℓ₀ ] X
  glue-β : (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → ♯[ ℓ₀ ] X) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (x y : ♯[ ℓ₀ ] X) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (♯[ ℓ₀ ] X)

-- A set is an ℓ₀-sheaf if gluing along small dense propositions is uniquely possible.
record isSheafSet (ℓ₀ : Level) (Y : Type ℓy) : Type (ℓ-max ℓy (ℓ-suc ℓ₀)) where
  field
    setY   : isSet Y
    glueY  : (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → Y) → Y
    glueYβ : (P : hProp ℓ₀) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩) → glueY P d h ≡ h p
    sepY   : (P : hProp ℓ₀) → ¬¬ ⟨ P ⟩ → (x y : Y) → (⟨ P ⟩ → x ≡ y) → x ≡ y

-- Universal property: every map from X into a sheaf set extends along η.
module _ {ℓ₀ : Level} {X : Type ℓx} {Y : Type ℓy} (S : isSheafSet ℓ₀ Y) (f : X → Y) where
  open isSheafSet S
  ext♯ : ♯[ ℓ₀ ] X → Y
  ext♯ (η x) = f x
  ext♯ (glue P d h) = glueY P d (λ p → ext♯ (h p))
  ext♯ (glue-β P d h p i) = glueYβ P d (λ p → ext♯ (h p)) p i
  ext♯ (sep P d x y k i) = sepY P d (ext♯ x) (ext♯ y) (λ p j → ext♯ (k p j)) i
  ext♯ (trunc x y p q i j) = setY (ext♯ x) (ext♯ y) (cong ext♯ p) (cong ext♯ q) i j

  ext♯-η : (x : X) → ext♯ (η x) ≡ f x
  ext♯-η x = refl

-- ♯ X is itself a sheaf set.
♯isSheaf : {ℓ₀ : Level} (X : Type ℓx) → isSheafSet ℓ₀ (♯[ ℓ₀ ] X)
♯isSheaf X = record { setY = trunc ; glueY = glue ; glueYβ = glue-β ; sepY = sep }
