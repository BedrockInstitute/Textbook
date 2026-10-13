{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.NonseparativeExamples {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Extraction 𝒮 using ( rec≡; fromSheaf )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.RegularOpenExamples
import Forcing.InternalGenericRealization
import Forcing.ExtensionModel
import Forcing.PushPoint
import Forcing.Cohen
open import Forcing.Stable using ( _∨̄_; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describesHost : isSheaf (ℓ-suc ℓ) S) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private
    module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model (fromSheaf describesHost) using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
    module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model (fromSheaf describesHost) using ( membership-induction )
    module Examples = Forcing.RegularOpenExamples.FromZFC 𝒮 model (fromSheaf describesHost) using ( module IndiscreteOnSet; module TwoConditions )
    module Realizers = Forcing.InternalGenericRealization.FromZFC 𝒮 model describesHost using ( module AtGeneric )
    module Pushes = Forcing.PushPoint.FromZFC 𝒮 model (fromSheaf describesHost) using ( module AtOrder )
    module Models = Forcing.ExtensionModel.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity (fromSheaf describesHost) using ( module AtPoint )

  module OnSet (B b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

    module Poset = Examples.IndiscreteOnSet B using ( R; entry-reading; positive; order )

    abstract
      order : ConditionOrder B Poset.R B
      order = Poset.order

    U : S → Ω♯ (ℓ-suc ℓ)
    U p = p ∈ˢ B

    abstract
      generic : Generic B Poset.R B U
      generic = record
        { filter = record
            { inhabited = ∣ b , hb ∣¬¬
            ; proper = Poset.positive
            ; upward = λ p q hp positive edge → fst positive
            ; directed = λ p q hp hq → ∣ b , hb ,
                (hb , snd (Poset.positive b hb) , subst ⟨_⟩♯ (sym (Poset.entry-reading b p)) (hb , hp)) ,
                (hb , snd (Poset.positive b hb) , subst ⟨_⟩♯ (sym (Poset.entry-reading b q)) (hb , hq)) ∣¬¬
            }
        ; meets = λ D dense → map¬¬ (λ { (p , below , member) → p , fst below , member }) (dense b (Poset.positive b hb))
        }

    private module Actual = Realizers.AtGeneric B Poset.R B order U generic using ( module AtBase; module Extension )
    module Extension = Actual.Extension
    module Ground = Actual.AtBase.Ground b hb
    module Fixed = Actual.AtBase.AtInternal b hb B (λ p → refl) using ( inverse; isomorphism; onto; source-roundtrip; target-roundtrip; module Transport )
    open Fixed public using ( onto; inverse; source-roundtrip; target-roundtrip; isomorphism; module Transport )

    module GenericCorrespondence = Pushes.AtOrder B Poset.R B order using ( B; R; z; order; forward; backward; pushPoint; pullPoint; source-roundtrip; target-roundtrip )
    module BooleanQuotient = Models.AtPoint GenericCorrespondence.B GenericCorrespondence.R GenericCorrespondence.z GenericCorrespondence.order
      (GenericCorrespondence.pushPoint U generic) using ( Carrier; structure; value; modelsZF; GT-⊤; module WithChoice )

  module AtPoint (p : S) where

    abstract
      carrier : S
      carrier = ℩ (Sets.hasPair p p)

      carrier-reading : (q : S) → (q ∈ˢ carrier) ≡ ((q ≈ˢ p) ∨̄ (q ≈ˢ p))
      carrier-reading q = ℩-spec (Sets.hasPair p p) q

    member : ⟨ p ∈ˢ carrier ⟩♯
    member = subst ⟨_⟩♯ (sym (carrier-reading p)) ∣ inl (equality-realizes p p refl) ∣¬¬

    only : (q : S) → ⟨ q ∈ˢ carrier ⟩♯ → q ≡ p
    only q hq = rec≡ equality-reflects equality-realizes (λ { (inl e) → equality-reflects q p e ; (inr e) → equality-reflects q p e })
      (subst ⟨_⟩♯ (carrier-reading q) hq)

    module Trivial = OnSet carrier p member using ( order; U; generic; module Extension; module BooleanQuotient )

  module TwoConditions where

    private module Bits = Forcing.Cohen.FromZFC 𝒮 model (fromSheaf describesHost) using ( bits; zero-bit; zero-member )
    module Example = OnSet Bits.bits Bits.zero-bit Bits.zero-member using ( order; U; generic; module Extension; module BooleanQuotient )
    open Examples.TwoConditions public using ( distinct; identified )
