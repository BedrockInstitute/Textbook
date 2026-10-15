{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-08, ported to the current names 2026-10-12): the composite
-- Ω♯⁺-resizing, "the sheaf truth-value object Ω♯⁺ ℓ is small",
--   Ω♯⁺Resizing = Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω),
-- is equivalent to the conjunction of the two atoms the book assumes:
--   Ω♯⁺Resizing → NullResizing ℓ      (codes: A ↔ (code ⊤ ≡ code A), a small path)
--   Ω♯⁺Resizing → Ω♯Resizing ℓ       (through ↑⁺ : Ω♯ ℓ ≃ Ω♯⁺ ℓ under null resizing)
--   NullResizing ℓ → Ω♯Resizing ℓ → Ω♯⁺Resizing
-- The book states this join in prose only (Base.Resizing, composite principles).
open import Base.Prelude
module SharpPlusResizing {ℓ : Level} where

open import Cubical.Foundations.Equiv.Properties using ( congEquiv )

open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; isSetHProp♯; Ω♯; Ω♯⁺; module Connectives )
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
open import LiftFactorization using ( ↑⁺; NullResizing→isEquiv↑⁺ )
open Connectives {ℓ} {ℓ-suc ℓ} using ( ⊤ )
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; propBiimpl→Equiv )

Ω♯⁺Resizing : Type (ℓ-suc (ℓ-suc ℓ))
Ω♯⁺Resizing = Σ[ Ω ∶ Type ℓ ] (Ω♯⁺ ℓ ≃ Ω)

-- under null resizing the lift of the small truth values is an equivalence
↑⁺≃ : NullResizing ℓ → Ω♯ ℓ ≃ Ω♯⁺ ℓ
↑⁺≃ nr = ↑⁺ , NullResizing→isEquiv↑⁺ nr

------------------------------------------------------------------------
-- What the composite gives: the two atoms

module _ (Ω♯⁺r : Ω♯⁺Resizing) where
  private
    Ω = Ω♯⁺r .fst
    e = Ω♯⁺r .snd
    code : Ω♯⁺ ℓ → Ω
    code = equivFun e
    isSetΩ : isSet Ω
    isSetΩ = isOfHLevelRespectEquiv 2 e (isSetHProp♯ ℓ (ℓ-suc ℓ))
    decode : Ω → hProp ℓ
    decode c = (code ⊤ ≡ c) , isSetΩ _ _

  Ω♯⁺Resizing→NullResizing : NullResizing ℓ
  Ω♯⁺Resizing→NullResizing A nA =
    decode (code (A , nA)) , propBiimpl→Equiv ⟨ A ⟩isProp (isSetΩ _ _) to from
    where
    to : ⟨ A ⟩ → code ⊤ ≡ code (A , nA)
    to a = cong code (hProp♯≡ {ℓ} {ℓ-suc ℓ} (λ _ → a) (λ _ → tt*))
    from : code ⊤ ≡ code (A , nA) → ⟨ A ⟩
    from q = subst ⟨_⟩♯ (invEq (congEquiv e) q) tt*

  Ω♯⁺Resizing→Ω♯Resizing : Ω♯Resizing ℓ
  Ω♯⁺Resizing→Ω♯Resizing =
    Ω , compEquiv (invEquiv e) (invEquiv (↑⁺≃ Ω♯⁺Resizing→NullResizing))

------------------------------------------------------------------------
-- Conversely the two atoms give the composite back

NullResizing×Ω♯Resizing→Ω♯⁺Resizing : NullResizing ℓ → Ω♯Resizing ℓ → Ω♯⁺Resizing
NullResizing×Ω♯Resizing→Ω♯⁺Resizing nr (X , eX) =
  X , compEquiv (invEquiv (↑⁺≃ nr)) (invEquiv eX)
