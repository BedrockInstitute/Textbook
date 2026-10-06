{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FiniteMapChainConditions {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
import Compatibility.ChainConditions
import Forcing.CardinalPredicateAlignment
import Forcing.FiniteFunctionOrder
import Forcing.FiniteMapPresentation
import Forcing.PartialFunctionCCC
import Forcing.OrdinaryNaturals
import Forcing.Cohen
import Forcing.CohenCCC
import Forcing.CCCEquivalence

open hPropView 𝒮
private module Old = Compatibility.ChainConditions 𝒮 using ( CCC₁ᴵ; CCC₂ᴵ; CCC₃ᴵ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Cardinals = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model using ( cardinal-agreement )

  module OnSets (ω X Y : S) (natural : ⟨ NaturalNumbers ω ⟩) (countableY : ⟨ CardinalLE Y ω ⟩) where

    module Presentation = Forcing.FiniteMapPresentation.FromZFC.OnSets 𝒮 model lem ω X Y natural using ( carrier; carrier-agreement; compatible-agreement; entry-agreement; order; order-entry-reading )
    private module Native = Forcing.FiniteFunctionOrder.FromZFC.OnSets 𝒮 model lem ω X Y natural using ( positive )
    private module CCC = Forcing.PartialFunctionCCC.FromZFC.OnSets 𝒮 model lem ω X Y natural countableY using ( countable-chain-condition )
    open Presentation public using ( carrier; order; carrier-agreement; entry-agreement; compatible-agreement )

    reflexive : (p : S) → ⟨ p ∈ˢ carrier ⟩ → ⟨ Entry p p order ⟩
    reflexive p hp = subst ⟨_⟩ (sym (Presentation.order-entry-reading p p)) (hp , hp , λ x hx → hx)

    transitive : (p q r : S) → ⟨ p ∈ˢ carrier ⟩ → ⟨ q ∈ˢ carrier ⟩ → ⟨ r ∈ˢ carrier ⟩
      → ⟨ Entry p q order ⟩ → ⟨ Entry q r order ⟩ → ⟨ Entry p r order ⟩
    transitive p q r hp hq hr pq qr = subst ⟨_⟩ (sym (Presentation.order-entry-reading p r))
      (hp , hr , λ x hx → snd (snd (subst ⟨_⟩ (Presentation.order-entry-reading p q) pq)) x
        (snd (snd (subst ⟨_⟩ (Presentation.order-entry-reading q r) qr)) x hx))

    module Equivalence = Forcing.CCCEquivalence.FromZFC.AtPreorder 𝒮 model lem carrier order reflexive transitive using ( ccc₂→ccc₁; ccc₂→ccc₃ )

    abstract
      ccc₂ : ⟨ Old.CCC₂ᴵ carrier order ω ⟩
      ccc₂ A (subset , chain) = subst ⟨_⟩ (sym (Cardinals.cardinal-agreement A ω))
        (CCC.countable-chain-condition A
          ((λ p hp → Native.positive p (subst (λ C → ⟨ p ∈ˢ C ⟩) carrier-agreement (subset p hp))) ,
            λ p hp q hq compatible → chain p (subset p hp) hp q (subset q hq) hq
              (subst ⟨_⟩ (sym (compatible-agreement p q)) compatible)))

      ccc₁ : ⟨ Old.CCC₁ᴵ carrier order ω ⟩
      ccc₁ = Equivalence.ccc₂→ccc₁ ω ccc₂

      ccc₃ : ⟨ Old.CCC₃ᴵ carrier order ω ⟩
      ccc₃ = Equivalence.ccc₂→ccc₃ ω ccc₂

  module OnCohen (κ : S) where

    private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model using ( omega-natural; ω )
    private module Cohen = Forcing.Cohen.FromZFC 𝒮 model lem using ( bits; module OnCardinal )
    private module CCC = Forcing.CohenCCC.FromZFC 𝒮 model lem using ( bits-countable )
    private module Conditions = Cohen.OnCardinal κ using ( coordinates )

    open OnSets Naturals.ω Conditions.coordinates Cohen.bits Naturals.omega-natural CCC.bits-countable public
