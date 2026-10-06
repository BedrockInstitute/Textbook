{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenQuotientNames {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Cubical.HITs.SetQuotients.Base using ( eq/; squash/ )
open import Cubical.HITs.SetQuotients.Properties using ( rec; elimProp; elimProp2 )
import Forcing.OrdinaryOperations
import Forcing.GenericQuotient
import K11.SemanticTransport
import Forcing.RegularOpenFilterComparison
import Forcing.RegularOpenEquality
import Forcing.RegularOpenMembership

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Quotients = Forcing.GenericQuotient.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtGeneric )
  private module Equalities = Forcing.RegularOpenEquality.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Memberships = Forcing.RegularOpenMembership.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Comparisons = Forcing.RegularOpenFilterComparison.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Comparison = Comparisons.AtOrder P T w given using ( module AtFilter; module Generics; module Logic; module Names )
    private module Equality = Equalities.AtOrder P T w given using ( equality )
    private module Membership = Memberships.AtOrder P T w given using ( membership )
    module Names = Comparison.Names using ( B; R; z; order; to-boolean; from-boolean; to-boolean-valid; from-boolean-valid )
    open Names using ( B; R; z; order; to-boolean; from-boolean; to-boolean-valid; from-boolean-valid )

    module AtGeneric (U : S → hProp ℓ) (generic : Generic P T w U) where

      boolean-generic : Generic B R z (Comparison.Generics.forward U)
      boolean-generic = Comparison.Generics.to-generic U generic

      module Poset = Quotients.AtGeneric P T w given U generic using ( Carrier; NameEquality; NameMembership; ValidName; membership; representative; structure; value; value-membership )
      module Boolean = Quotients.AtGeneric B R z order (Comparison.Generics.forward U) boolean-generic using ( Carrier; NameEquality; NameMembership; ValidName; membership; name-symmetric; name-transitive; structure; module Equality; module Regularity )
      module Truth = Comparison.AtFilter U (Generic.filter generic) using ( truth )

      forward-name : Poset.ValidName → Boolean.ValidName
      forward-name s = to-boolean (fst s) , to-boolean-valid (fst s)

      backward-name : Boolean.ValidName → Poset.ValidName
      backward-name s = from-boolean (fst s) , from-boolean-valid (fst s)

      abstract
        name-equality : (s t : Poset.ValidName)
          → Poset.NameEquality s t ≡ Boolean.NameEquality (forward-name s) (forward-name t)
        name-equality s t = Truth.truth
          (λ p → EqForce P T w p (fst s) (fst t))
          (λ p → EqForce B R z p (to-boolean (fst s)) (to-boolean (fst t)))
          (Boolean.Equality.equality-lower (to-boolean (fst s)) (to-boolean (fst t))
            (to-boolean-valid (fst s)) (to-boolean-valid (fst t)))
          (Equality.equality (fst s) (fst t) (snd s) (snd t))

        name-membership : (s t : Poset.ValidName)
          → Poset.NameMembership s t ≡ Boolean.NameMembership (forward-name s) (forward-name t)
        name-membership s t = Truth.truth
          (λ p → MemForce P T w p (fst s) (fst t))
          (λ p → MemForce B R z p (to-boolean (fst s)) (to-boolean (fst t)))
          (Boolean.Regularity.membership-lower (to-boolean (fst s)) (to-boolean (fst t)))
          (Membership.membership (fst s) (fst t) (snd s) (snd t))

        target-roundtrip-name : (s : Boolean.ValidName)
          → ⟨ Boolean.NameEquality (forward-name (backward-name s)) s ⟩
        target-roundtrip-name s = map₁ (λ { (p , accepted) → p , accepted ,
          Comparison.Logic.Roundtrip.equality (fst s) (snd s) p
            (fst (Generic.proper boolean-generic p accepted)) }) (Generic.inhabited boolean-generic)

        source-roundtrip-name : (s : Poset.ValidName)
          → ⟨ Poset.NameEquality (backward-name (forward-name s)) s ⟩
        source-roundtrip-name s = subst ⟨_⟩ (sym (name-equality (backward-name (forward-name s)) s))
          (target-roundtrip-name (forward-name s))

        backward-respects : (s t : Boolean.ValidName) → ⟨ Boolean.NameEquality s t ⟩
          → ⟨ Poset.NameEquality (backward-name s) (backward-name t) ⟩
        backward-respects s t equal = subst ⟨_⟩ (sym (name-equality (backward-name s) (backward-name t)))
          (Boolean.name-transitive (forward-name (backward-name s)) s (forward-name (backward-name t))
            (target-roundtrip-name s)
            (Boolean.name-transitive s t (forward-name (backward-name t)) equal
              (Boolean.name-symmetric (forward-name (backward-name t)) t (target-roundtrip-name t))))
