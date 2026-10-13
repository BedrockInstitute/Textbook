{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K10.LOrdinaryZFC {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import V.Description using ( ≈→; ≈← )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; L≡ )
open import L.Model {ℓ} using ( L⊨ZFC )
import K10.LCollection
import Forcing.StrongTheory

private module Collection = K10.LCollection {ℓ} ds Ω♯r using ( hasCollection )
private module Actual = Forcing.StrongTheory.FromModel 𝒮̄ʟ (L⊨ZFC ds Ω♯r) (λ x y equal → L≡ (≈→ equal)) (λ x y path → ≈← (cong fst path)) Collection.hasCollection using ( hasChoice; modelsZF; modelsZFC; ordinaryZFC )

open Actual public using ( modelsZF; modelsZFC; ordinaryZFC; hasChoice )
