{-# OPTIONS --cubical --safe #-}
-- Canonical presentations.  Under ΩResizing the type of members
--   Mem v = Σ z. z ∈ v
-- of every v : V𝔅 is essentially small.  Essential smallness is a
-- proposition by univalence, so v ↦ (⟪ v ⟫ , mem v) is honest data
-- obtained without any choice.
module Presentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (isProp→SquareP)
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (ua; ua→)
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary using (¬_)

open import Null
open import VB
open import VBExt
open import Resizing
open import Logic

private variable ℓ ℓ' : Level

------------------------------------------------------------------------
-- Elimination into propositions, with an explicit glue case.
-- (elimNull absorbs glue by nullness; here the target need not be null.)

elimProp : {Z : V𝔅 ℓ → Type ℓ'} → (∀ s → isProp (Z s))
         → ((X : Type ℓ) (ix : X → V𝔅 ℓ) → (∀ x → Z (ix x)) → Z (sett X ix))
         → ((P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V𝔅 ℓ) → (∀ p → Z (h p)) → Z (glue P d h))
         → ∀ s → Z s
elimProp pZ st gl (sett X ix) = st X ix (λ x → elimProp pZ st gl (ix x))
elimProp pZ st gl (seteq X Y ix iy f g i) =
  isProp→PathP (λ i → pZ (seteq X Y ix iy f g i))
    (st X ix (λ x → elimProp pZ st gl (ix x)))
    (st Y iy (λ y → elimProp pZ st gl (iy y))) i
elimProp pZ st gl (glue P d h) = gl P d h (λ p → elimProp pZ st gl (h p))
elimProp pZ st gl (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (gl P d h (λ p → elimProp pZ st gl (h p))) (elimProp pZ st gl (h p)) i
elimProp pZ st gl (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i))
    (elimProp pZ st gl x) (elimProp pZ st gl y) i
elimProp pZ st gl (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → elimProp pZ st gl x) (λ _ → elimProp pZ st gl y)
    (cong (elimProp pZ st gl) p) (cong (elimProp pZ st gl) q) i j

------------------------------------------------------------------------
-- Members and essential smallness.

Mem : V𝔅 ℓ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∈ V𝔅 _ ] z ∈ₜ v

isPropMemb : (z v : V𝔅 ℓ) → isProp (z ∈ₜ v)
isPropMemb z v = isProp⟨⟩ (fst (z ∈ v))

isEssSmall : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall {ℓ} A = Σ[ S ∈ Type ℓ ] (S ≃ A)

-- Univalence: a type has at most one small copy.
isPropIsEssSmall : (A : Type (ℓ-suc ℓ)) → isProp (isEssSmall A)
isPropIsEssSmall A (S , e) (S' , e') =
  ΣPathP (ua f , equivPathP (ua→ λ s → sym (secEq e' (equivFun e s))))
  where f = compEquiv e (invEquiv e')

-- glue: the members of a glued set are the dependent families of members.
module _ (P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V𝔅 ℓ) where

  glueMemIso : Iso (Mem (glue P d h)) ((p : ⟨ P ⟩) → Mem (h p))
  Iso.fun glueMemIso (z , m) p = z , m p
  Iso.inv glueMemIso t =
    glue P d (λ p → fst (t p)) ,
    λ p → subst (_∈ₜ h p) (sym (glue-β P d (λ p → fst (t p)) p)) (snd (t p))
  Iso.rightInv glueMemIso t = funExt λ p →
    Σ≡Prop (λ z → isPropMemb z (h p)) (glue-β P d (λ p → fst (t p)) p)
  Iso.leftInv glueMemIso (z , m) =
    Σ≡Prop (λ z → isPropMemb z (glue P d h))
      (sep P d (glue P d (λ _ → z)) z (glue-β P d (λ _ → z)))

  glueSmall : (∀ p → isEssSmall (Mem (h p))) → isEssSmall (Mem (glue P d h))
  glueSmall ih = ((p : ⟨ P ⟩) → fst (ih p)) ,
                 compEquiv (equivΠCod λ p → snd (ih p)) (invEquiv (isoToEquiv glueMemIso))

-- sett: members embed into the small set X → Ω by their characteristic map.
module Small {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
  open Codes Ωr

  module _ (X : Type ℓ) (ix : X → V𝔅 ℓ) where
    private
      v = sett X ix

      χ : Mem v → (X → Ω)
      χ (z , _) a = code ((ix a ≡ z) , trunc _ _)

      χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
      χ-inj (z , m) (z' , _) q = Σ≡Prop (λ u → isPropMemb u v)
        (recᶜ ((z ≡ z') , trunc z z') (isNull≡ z z')
          (λ (a , p) → sym p ∙ code-inj (_ , trunc _ _) (_ , trunc _ _) (funExt⁻ q a) p) m)

      isSetχ : isSet (X → Ω)
      isSetχ = isSetΠ λ _ → isSetΩ

      Fib : (X → Ω) → hProp (ℓ-suc ℓ)
      Fib c = fiber χ c , λ (w , p) (w' , p') →
        Σ≡Prop (λ _ → isSetχ _ _) (χ-inj w w' (p ∙ sym p'))

      totalIso : Iso (Σ[ c ∈ (X → Ω) ] fiber χ c) (Mem v)
      Iso.fun totalIso (_ , w , _) = w
      Iso.inv totalIso w = χ w , w , refl
      Iso.rightInv totalIso w = refl
      Iso.leftInv totalIso (c , w , p) i = p i , w , λ j → p (i ∧ j)

    settSmall : isEssSmall (Mem v)
    settSmall = (Σ[ c ∈ (X → Ω) ] ⟨ fst (rsz (Fib c)) ⟩) ,
                compEquiv (Σ-cong-equiv-snd λ c → invEquiv (snd (rsz (Fib c))))
                          (isoToEquiv totalIso)

  small : (v : V𝔅 ℓ) → isEssSmall (Mem v)
  small = elimProp (λ v → isPropIsEssSmall (Mem v)) (λ X ix _ → settSmall X ix)
                   (λ P d h ih → glueSmall P d h ih)

------------------------------------------------------------------------
-- The canonical presentation and its interface.

module Canonical {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
  open Small Ωr using (small)

  opaque
    ⟪_⟫ : V𝔅 ℓ → Type ℓ
    ⟪ v ⟫ = fst (small v)

    private
      e : (v : V𝔅 ℓ) → ⟪ v ⟫ ≃ Mem v
      e v = snd (small v)

    mem : (v : V𝔅 ℓ) → ⟪ v ⟫ → V𝔅 ℓ
    mem v s = fst (equivFun (e v) s)

    mem∈ : (v : V𝔅 ℓ) (s : ⟪ v ⟫) → mem v s ∈ₜ v
    mem∈ v s = snd (equivFun (e v) s)

    index : (v : V𝔅 ℓ) {z : V𝔅 ℓ} → z ∈ₜ v → ⟪ v ⟫
    index v {z} m = invEq (e v) (z , m)

    mem-index : (v : V𝔅 ℓ) {z : V𝔅 ℓ} (m : z ∈ₜ v) → mem v (index v m) ≡ z
    mem-index v {z} m = cong fst (secEq (e v) (z , m))

  -- Members of a set built from a family, read back through the family.
  sett-out : {X : Type ℓ} {ix : X → V𝔅 ℓ} {z : V𝔅 ℓ} (Q : hProp ℓ') → isNull ℓ Q
           → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ₜ sett X ix → ⟨ Q ⟩
  sett-out Q n f = recᶜ Q n (λ (x , p) → f x p)

  represents : (v : V𝔅 ℓ) → v ≡ sett ⟪ v ⟫ (mem v)
  represents v = extensionality v (sett ⟪ v ⟫ (mem v))
    (λ z m → ∣ index v m , mem-index v m ∣ᶜ)
    (λ z → sett-out (fst (z ∈ v)) (snd (z ∈ v)) λ s p → subst (_∈ₜ v) p (mem∈ v s))
