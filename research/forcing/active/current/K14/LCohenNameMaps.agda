{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenNameMaps {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Names 𝒮ʟ using ( Name )
import K14.LCohenGround
import Forcing.CohenNameMaps

open hPropView 𝒮ʟ
private module Ground = K14.LCohenGround {ℓ} lem using ( B; R; ground; κ )
private module Maps = Forcing.CohenNameMaps.FromZFC.OnCardinal 𝒮ʟ Ground.ground lem Ground.κ using ( module Cohen; module Names; to-boolean; from-boolean; to-boolean-valid; from-boolean-valid )

poset-carrier : S
poset-carrier = Maps.Cohen.carrier

to-boolean from-boolean : S → S
to-boolean = Maps.to-boolean
from-boolean = Maps.from-boolean

to-boolean-valid : (x : S) → ⟨ Name Ground.B (to-boolean x) ⟩
to-boolean-valid = Maps.to-boolean-valid

from-boolean-valid : (x : S) → ⟨ Name poset-carrier (from-boolean x) ⟩
from-boolean-valid = Maps.from-boolean-valid

carrier-agreement : Maps.Names.B ≡ Ground.B
carrier-agreement = refl

relation-agreement : Maps.Names.R ≡ Ground.R
relation-agreement = refl
