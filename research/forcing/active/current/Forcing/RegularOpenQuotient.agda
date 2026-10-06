{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenQuotient {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.QuotientNameEquivalence
import Forcing.RegularOpenQuotientNames
import K11.SemanticTransport

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Names = Forcing.RegularOpenQuotientNames.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    private module Named = Names.AtOrder P T w given using ( module AtGeneric )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic P T w U) where

      module Comparison = Named.AtGeneric U generic using ( backward-name; backward-respects; forward-name; name-equality; name-membership; source-roundtrip-name; target-roundtrip-name; module Boolean; module Poset )
      open Comparison using ( module Poset; module Boolean; forward-name; backward-name;
        name-equality; name-membership; backward-respects; source-roundtrip-name; target-roundtrip-name )

      module Maps = Forcing.QuotientNameEquivalence.FromNames
        Poset.ValidName Boolean.ValidName
        (λ s t → ⟨ Poset.NameEquality s t ⟩) (λ s t → ⟨ Boolean.NameEquality s t ⟩)
        forward-name backward-name
        (λ s t equal → subst ⟨_⟩ (name-equality s t) equal) backward-respects
        source-roundtrip-name target-roundtrip-name using ( backward; equality-agreement; equivalence; forward; source-roundtrip; target-roundtrip; module WithMembership )

      open Maps public using ( forward; backward; source-roundtrip; target-roundtrip;
        equivalence; equality-agreement )

      private module Membership = Maps.WithMembership Poset.membership Boolean.membership name-membership using ( membership-agreement )
      open Membership public using ( membership-agreement )

      onto : (x : Boolean.Carrier) → ∥ Σ[ y ∶ Poset.Carrier ] (forward y ≡ x) ∥₁
      onto x = ∣ backward x , target-roundtrip x ∣₁

      module Semantics = K11.SemanticTransport Poset.structure Boolean.structure
        forward onto equality-agreement membership-agreement
