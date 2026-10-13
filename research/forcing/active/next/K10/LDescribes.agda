{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )

module K10.LDescribes {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where

open import Base.DoubleNegationSheaf using ( isSheaf; isSheafΣnull; stable→null )
open import FOL.ZFStructure using ( ZFStructure )
open import V.Description using ( Description )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; isL )
open import L.Stage {ℓ} Ω♯r using ( stableIsL )
open import Forcing.Extraction 𝒮̄ʟ using ( DefinableDescription; fromSheaf )

describesL : Description ℓ → isSheaf (ℓ-suc ℓ) (ZFStructure.S 𝒮̄ʟ)
describesL ds = isSheafΣnull ds isL λ x → stable→null (ℓ-suc ℓ) (isL x) (stableIsL ds x)

definableL : Description ℓ → DefinableDescription
definableL ds = fromSheaf (describesL ds)
