{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module Geology.LCohenGround {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
import K11.LCohen
import Geology.CohenGround
import Forcing.OrdinalSyntax
open import Forcing.Stable using ( ⊥̃ )

private module Original = K11.LCohen {ℓ} ds Ω♯r using ( first-hartogs; first-hartogs-reading; second-hartogs; second-hartogs-reading; module Generic; module Ground; module Theory )
open ZFStructure Original.Ground.structure using ( S; _∈ˢ_ )

private module Instance = Geology.CohenGround.FromZFC Original.Ground.structure Original.Theory.ordinaryZFC Original.Ground.describes using ( module OnCardinal )
module Extension = Instance.OnCardinal.AtGeneric Original.second-hartogs Original.Generic.filter Original.Generic.generic using ( Ground; embed; generic-set; generic-not-ground; ground-definable; proper-ground; _⊨ⱽ_ )

private
  first-below-second : ⟨ Original.first-hartogs ∈ˢ Original.second-hartogs ⟩♯
  first-below-second = subst (λ H → ⟨ Original.first-hartogs ∈ˢ H ⟩♯) (sym Original.second-hartogs-reading)
    (fst (Original.Theory.Hartogs.cardinal-above Original.first-hartogs first-ordinal))
    where
    first-ordinal : ⟨ Forcing.OrdinalSyntax.Ordinal Original.Ground.structure Original.first-hartogs ⟩♯
    first-ordinal = subst (λ H → ⟨ Forcing.OrdinalSyntax.Ordinal Original.Ground.structure H ⟩♯) (sym Original.first-hartogs-reading)
      (fst (Original.Theory.Hartogs.hartogs-cardinal (Original.Theory.Hartogs.hartogs Original.Theory.Naturals.ω)
        Original.Theory.Naturals.ω (Original.Theory.Hartogs.hartogs-law Original.Theory.Naturals.ω)))

open Extension public using ( Ground; embed; generic-set; ground-definable; _⊨ⱽ_ )

generic-not-ground : ⟨ Ground generic-set ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
generic-not-ground = Extension.generic-not-ground Original.first-hartogs first-below-second
