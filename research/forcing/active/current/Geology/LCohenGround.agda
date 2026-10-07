{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module Geology.LCohenGround {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
import K11.LCohen
import Geology.CohenGround
import Forcing.OrdinalSyntax

private module Original = K11.LCohen {ℓ} lem using ( first-hartogs; first-hartogs-reading; second-hartogs; second-hartogs-reading; module Generic; module Ground; module Theory )
open hPropView Original.Ground.structure

private module Instance = Geology.CohenGround.FromZFC Original.Ground.structure Original.Theory.ordinaryZFC lem using ( module OnCardinal )
module Extension = Instance.OnCardinal.AtGeneric Original.second-hartogs Original.Generic.filter Original.Generic.generic using ( Ground; embed; generic-set; generic-not-ground; ground-definable; proper-ground; _⊨ⱽ_ )

private
  first-below-second : ⟨ Original.first-hartogs ∈ˢ Original.second-hartogs ⟩
  first-below-second = subst (λ H → ⟨ Original.first-hartogs ∈ˢ H ⟩) (sym Original.second-hartogs-reading)
    (fst (Original.Theory.Hartogs.cardinal-above Original.first-hartogs first-ordinal))
    where
    first-ordinal : ⟨ Forcing.OrdinalSyntax.Ordinal Original.Ground.structure Original.first-hartogs ⟩
    first-ordinal = subst (λ H → ⟨ Forcing.OrdinalSyntax.Ordinal Original.Ground.structure H ⟩) (sym Original.first-hartogs-reading)
      (fst (Original.Theory.Hartogs.hartogs-cardinal (Original.Theory.Hartogs.hartogs Original.Theory.Naturals.ω)
        Original.Theory.Naturals.ω (Original.Theory.Hartogs.hartogs-law Original.Theory.Naturals.ω)))

open Extension public using ( Ground; embed; generic-set; ground-definable; _⊨ⱽ_ )

generic-not-ground : ⟨ Ground generic-set ⟩ → ⟨ ⊥ {ℓ-suc ℓ} ⟩
generic-not-ground = Extension.generic-not-ground Original.first-hartogs first-below-second
