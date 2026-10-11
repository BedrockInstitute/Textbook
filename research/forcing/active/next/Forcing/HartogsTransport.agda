{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )

module Forcing.HartogsTransport {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )

opaque
  along : (H H' A A' : S) → H ≡ H' → A ≡ A'
    → ⟨ Hartogs H A ⟩♯ → ⟨ Hartogs H' A' ⟩♯
  along H H' A A' sameH sameA = subst2 (λ X Y → ⟨ Hartogs X Y ⟩♯) sameH sameA
