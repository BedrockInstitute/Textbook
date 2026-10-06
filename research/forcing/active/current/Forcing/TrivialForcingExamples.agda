{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.TrivialForcingExamples {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.Coding
import Forcing.OrdinaryOperations
import Forcing.RegularOpenExamples
import Forcing.RegularOpenGenericCorrespondence
import Forcing.RegularOpenQuotient
import Forcing.QuotientPresentation
import Forcing.Cohen
import Forcing.InternalGenericRealization

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasPair )
  private module Examples = Forcing.RegularOpenExamples.FromZFC 𝒮 model using ( module IndiscreteOnSet; module TwoConditions )
  private module Realizers = Forcing.InternalGenericRealization.FromZFC 𝒮 model lem using ( module AtGeneric )
  private module Correspondences = Forcing.RegularOpenGenericCorrespondence.FromZFC 𝒮 model lem using ( module AtOrder )
  private module Quotients = Forcing.RegularOpenQuotient.FromZFC 𝒮 model lem using ( module AtOrder )

  module OnSet (B b : S) (hb : ⟨ b ∈ˢ B ⟩) where

    module Poset = Examples.IndiscreteOnSet B using ( R; entry-reading; positive; order )

    abstract
      order : ConditionOrder B Poset.R B
      order = Poset.order

    U : S → hProp ℓ
    U p = p ∈ˢ B

    abstract
      generic : Generic B Poset.R B U
      generic = record
        { filter = record
            { inhabited = ∣ b , hb ∣₁
            ; proper = Poset.positive
            ; upward = λ p q hp positive edge → fst positive
            ; directed = λ p q hp hq → ∣ b , hb ,
                (hb , snd (Poset.positive b hb) , subst ⟨_⟩ (sym (Poset.entry-reading b p)) (hb , hp)) ,
                (hb , snd (Poset.positive b hb) , subst ⟨_⟩ (sym (Poset.entry-reading b q)) (hb , hq)) ∣₁
            }
        ; meets = λ D dense → map₁ (λ { (p , below , member) → p , fst below , member })
            (dense b (Poset.positive b hb))
        }

    private module Actual = Realizers.AtGeneric B Poset.R B order U generic using ( module AtBase; module Extension )
    module Extension = Actual.Extension
    module Ground = Actual.AtBase.Ground b hb
    module Fixed = Actual.AtBase.AtInternal b hb B (λ p → refl) using ( inverse; isomorphism; onto; source-roundtrip; target-roundtrip; module Transport )
    open Fixed public using ( onto; inverse; source-roundtrip; target-roundtrip; isomorphism; module Transport )

    module GenericCorrespondence = Correspondences.AtOrder B Poset.R B order
    module BooleanQuotient = Quotients.AtOrder.AtGeneric B Poset.R B order U generic

  module AtPoint (p : S) where

    abstract
      carrier : S
      carrier = ℩ (Sets.hasPair p p)

      carrier-reading : (q : S) → (q ∈ˢ carrier) ≡ ((q ≈ˢ p) ⊔ (q ≈ˢ p))
      carrier-reading q = ℩-spec (Sets.hasPair p p) q

    member : ⟨ p ∈ˢ carrier ⟩
    member = subst ⟨_⟩ (sym (carrier-reading p)) ∣ inl (equality-realizes p p refl) ∣₁

    only : (q : S) → ⟨ q ∈ˢ carrier ⟩ → q ≡ p
    only q hq = rec₁ (isSetS q p)
      (λ { (inl equal) → equality-reflects q p equal ; (inr equal) → equality-reflects q p equal })
      (subst ⟨_⟩ (carrier-reading q) hq)

    module Trivial = OnSet carrier p member

  module TwoConditions where

    private module Bits = Forcing.Cohen.FromZFC 𝒮 model lem using ( bit-distinct; bits; one-bit; zero-bit; zero-member )
    module Example = OnSet Bits.bits Bits.zero-bit Bits.zero-member

    distinct : ⟨ (Bits.zero-bit ≈ˢ Bits.one-bit) ⇒ ⊥ {ℓ} ⟩
    distinct = Bits.bit-distinct

    open Examples.TwoConditions lem public using ( identified )
