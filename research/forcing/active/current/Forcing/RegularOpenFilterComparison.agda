{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenFilterComparison {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import Forcing.Generic 𝒮 using ( Filter; Truth )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenGenericCorrespondence
import Forcing.RegularOpenPredicateTransport

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module PredicateSupplier = Forcing.RegularOpenPredicateTransport.FromZFC 𝒮 model lem using ( module AtOrder )
  private module GenericSupplier = Forcing.RegularOpenGenericCorrespondence.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Logic = PredicateSupplier.AtOrder P T w given
    module Generics = GenericSupplier.AtOrder P T w given using ( forward; to-generic )
    module Names = Logic.Names
    open Names using ( B; R; z )
    open Names.Density using ( principal; principal-member )

    module AtFilter (U : S → hProp ℓ) (filter : Filter P T w U) where

      abstract
        truth : (F G : S → hProp ℓ) → ⟨ Logic.Target.Lower G ⟩ → Logic.Agreement F G
          → Truth U F ≡ Truth (Generics.forward U) G
        truth F G lower agree = ⇔toPath
          (map₁ (λ { (p , accepted , forced) → principal p ,
            (principal-member p , ∣ p , accepted ,
              Names.Density.Completion.principal-self p (Filter.proper filter p accepted) ∣₁) ,
            subst ⟨_⟩ (agree p (Filter.proper filter p accepted)) forced }))
          (rec₁ ⟨ Truth U F ⟩isProp (λ { (u , (hu , witness) , forced) → map₁
            (λ { (p , accepted , member) → p , accepted ,
              subst ⟨_⟩ (sym (agree p (Filter.proper filter p accepted)))
                (lower u (principal p) hu
                  (Logic.Match.Refinement.member-below p u (Filter.proper filter p accepted) hu member) forced) }) witness }))
