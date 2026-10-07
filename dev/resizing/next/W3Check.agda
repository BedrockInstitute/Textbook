{-# OPTIONS --cubical --safe --guardedness #-}
-- W3 checkpoint: L ⊨ ZF assembled from the ported overlay modules, assuming only
-- ΩResizing. Temporary; L.Model takes this over when it is ported in W5.
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )

module W3Check {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

import FOL.ZFModel
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} Ωr
  using ( extensionalL; foundationL; hasEmptyL; hasPairL; hasUnionL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-zero; numeralL-suc )
open import L.Axioms.Infinity {ℓ} Ωr using ( hasInfinityL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL; hasReplacementL )
open import L.Axioms.Power {ℓ} Ωr using ( hasPowerL )

open FOL.ZFModel 𝒮ʟ using ( isZFModel )

L⊨ZF : isZFModel
L⊨ZF = record
  { extensional    = extensionalL
  ; foundation     = foundationL
  ; hasEmpty       = hasEmptyL
  ; hasPair        = hasPairL
  ; hasUnion       = hasUnionL
  ; hasSeparation  = hasSeparationL
  ; hasReplacement = hasReplacementL
  ; hasPower       = hasPowerL
  ; numeral        = numeralL
  ; numeral-zero   = numeralL-zero
  ; numeral-suc    = numeralL-suc
  ; hasInfinity    = hasInfinityL }
