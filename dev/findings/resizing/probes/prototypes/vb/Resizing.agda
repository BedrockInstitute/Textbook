{-# OPTIONS --cubical --safe #-}
-- The single axiom of the development, as a parameter: a small type Ω of
-- codes for the propositions at level ℓ+1 (Bedrock's ΩResizing (ℓ-suc ℓ) ℓ).
-- It yields per-proposition resizing and a small decoding of codes.
module Resizing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (congEquiv)
open import Cubical.Functions.Logic using (⇔toPath; isProp⟨⟩)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
open import Cubical.Data.Sigma

ΩResizing : (ℓ₁ ℓ₂ : Level) → Type (ℓ-max (ℓ-suc ℓ₁) (ℓ-suc ℓ₂))
ΩResizing ℓ₁ ℓ₂ = Σ[ Ω ∈ Type ℓ₂ ] (hProp ℓ₁ ≃ Ω)

module Codes {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where

  Ω : Type ℓ
  Ω = fst Ωr

  isSetΩ : isSet Ω
  isSetΩ = isOfHLevelRespectEquiv 2 (snd Ωr) isSetHProp

  code : hProp (ℓ-suc ℓ) → Ω
  code = equivFun (snd Ωr)

  ⊤ₚ : hProp (ℓ-suc ℓ)
  ⊤ₚ = Unit* , isPropUnit*

  -- A code is decoded as the small proposition "it is the code of truth".
  decode : Ω → hProp ℓ
  decode c = (code ⊤ₚ ≡ c) , isSetΩ _ _

  decode-code→ : (Q : hProp (ℓ-suc ℓ)) → ⟨ decode (code Q) ⟩ → ⟨ Q ⟩
  decode-code→ Q q = subst ⟨_⟩ (invEq (congEquiv (snd Ωr)) q) tt*

  decode-code← : (Q : hProp (ℓ-suc ℓ)) → ⟨ Q ⟩ → ⟨ decode (code Q) ⟩
  decode-code← Q x = cong code (⇔toPath (λ _ → x) (λ _ → tt*))

  -- Per-proposition resizing, the form used by the layer-0 module WithResizing.
  rsz : (Q : hProp (ℓ-suc ℓ)) → Σ[ R ∈ hProp ℓ ] (⟨ Q ⟩ ≃ ⟨ R ⟩)
  rsz Q = decode (code Q) ,
          propBiimpl→Equiv (isProp⟨⟩ Q) (isProp⟨⟩ (decode (code Q)))
                           (decode-code← Q) (decode-code→ Q)

  -- Equal codes have equivalent propositions.
  code-inj : (Q R : hProp (ℓ-suc ℓ)) → code Q ≡ code R → ⟨ Q ⟩ → ⟨ R ⟩
  code-inj Q R p = subst ⟨_⟩ (invEq (congEquiv (snd Ωr)) p)
