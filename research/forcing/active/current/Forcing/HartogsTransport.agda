{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView )

module Forcing.HartogsTransport {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open hPropView 𝒮
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )

opaque
  along : (H H' A A' : S) → H ≡ H' → A ≡ A'
    → ⟨ Hartogs H A ⟩ → ⟨ Hartogs H' A' ⟩
  along H H' A A' sameH sameA = subst2 (λ X Y → ⟨ Hartogs X Y ⟩) sameH sameA
