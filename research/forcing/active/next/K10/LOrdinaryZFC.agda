{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )

module K10.LOrdinaryZFC {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; L≡ )
open import L.Model {ℓ} using ( L⊨ZFC )
import K10.LCollection
import Forcing.StrongTheory

private module Collection = K10.LCollection {ℓ} nr Ω♯r using ( hasCollection )
private module Actual = Forcing.StrongTheory.FromModel 𝒮ʟ (L⊨ZFC nr Ω♯r) (λ x y equal → L≡ equal) (λ x y path → cong fst path) nr Collection.hasCollection using ( hasChoice; modelsZF; modelsZFC; ordinaryZFC )

open Actual public using ( modelsZF; modelsZFC; ordinaryZFC; hasChoice )
