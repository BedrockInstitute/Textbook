{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe E (positive, no assumption): the assumption that V♯ ⊨ ZF really spends.
--
--   ΩResizing♯ ℓ  :=  Σ[ Ω ∶ Type ℓ ] (Ω♯ ℓ ≃ Ω)
--
-- "the sheaf truth-value object is small", the sheaf analogue of the book's
-- ΩResizing (ℓ-suc ℓ) ℓ ("hProp (ℓ-suc ℓ) is small").  We show
--   ΩResizing (ℓ-suc ℓ) ℓ → ΩResizing♯
--   ΩResizing♯ ↔ (NR × isEssSmall Ω₀)
-- where NR is null resizing (InternalResizing) and isEssSmall Ω₀ is
-- Ω¬¬-resizing at ℓ (BoolSheaf).  The two components are exactly what the sheaf
-- model consumes: NR for internal excluded middle at ℓ+1 and for Separation,
-- isEssSmall Ω₀ for presentations and the power set (SharpPresentation,
-- SharpConstructions, SharpModel).

open import Base.Prelude

module SharpResizing {ℓ : Level} where

open import Base.Impredicativity using ( Resizing; ΩResizing; ΩResizing→Resizing )
open import Base.DoubleNegationSheaf
  using ( isNull; isPropIsNull; ⟨_⟩♯; hProp♯≡; isSetHProp♯; Ω♯; module Connectives )
open import LocallySmall {ℓ} using ( Ω₀ )
open import InternalResizing {ℓ} using ( NR; Ω♯≃Ω₀ )
open import BoolSheaf {ℓ} using ( isEssSmall )
open Connectives {ℓ} using ( ⊤̃ )

open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; propBiimpl→Equiv )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-fst; Σ-cong-equiv-snd )

ΩResizing♯ : Type (ℓ-suc (ℓ-suc ℓ))
ΩResizing♯ = Σ[ Ω ∶ Type ℓ ] (Ω♯ ℓ ≃ Ω)

------------------------------------------------------------------------
-- The book's assumption implies it

Ωr→Ω♯r : ΩResizing (ℓ-suc ℓ) ℓ → ΩResizing♯
Ωr→Ω♯r (Ω , e) = (Σ[ c ∶ Ω ] ⟨ N (invEq e c) ⟩)
               , compEquiv (Σ-cong-equiv-snd eN) (invEquiv (Σ-cong-equiv-fst (invEquiv e)))
  where
  r : Resizing (ℓ-suc ℓ) ℓ
  r = ΩResizing→Resizing (Ω , e)
  Nₚ : hProp (ℓ-suc ℓ) → hProp (ℓ-suc ℓ)
  Nₚ Q = isNull ℓ Q , isPropIsNull ℓ Q
  N : hProp (ℓ-suc ℓ) → hProp ℓ
  N Q = r (Nₚ Q) .fst
  eN : (Q : hProp (ℓ-suc ℓ)) → isNull ℓ Q ≃ ⟨ N Q ⟩
  eN Q = r (Nₚ Q) .snd

------------------------------------------------------------------------
-- What it gives: null resizing and Ω¬¬-resizing

module _ (Ω♯r : ΩResizing♯) where
  private
    Ω = Ω♯r .fst
    e = Ω♯r .snd
    code : Ω♯ ℓ → Ω
    code = equivFun e
    isSetΩ : isSet Ω
    isSetΩ = isOfHLevelRespectEquiv 2 e (isSetHProp♯ ℓ (ℓ-suc ℓ))
    decode : Ω → hProp ℓ
    decode c = (code ⊤̃ ≡ c) , isSetΩ _ _

  Ω♯r→NR : NR
  Ω♯r→NR A nA = decode (code (A , nA)) , propBiimpl→Equiv ⟨ A ⟩isProp (isSetΩ _ _) to from
    where
    to : ⟨ A ⟩ → code ⊤̃ ≡ code (A , nA)
    to a = cong code (hProp♯≡ {ℓ} {ℓ-suc ℓ} (λ _ → a) (λ _ → tt*))
    from : code ⊤̃ ≡ code (A , nA) → ⟨ A ⟩
    from q = subst ⟨_⟩♯ (invEq (congEquiv e) q) tt*

  Ω♯r→essSmallΩ₀ : isEssSmall Ω₀
  Ω♯r→essSmallΩ₀ = Ω , compEquiv (invEquiv e) (Ω♯≃Ω₀ Ω♯r→NR)

------------------------------------------------------------------------
-- Conversely the two components give it back

NR×essSmall→Ω♯r : NR → isEssSmall Ω₀ → ΩResizing♯
NR×essSmall→Ω♯r nr (X , eX) = X , compEquiv (Ω♯≃Ω₀ nr) (invEquiv eX)
