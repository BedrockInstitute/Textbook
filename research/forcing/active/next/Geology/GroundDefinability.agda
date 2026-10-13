{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.GroundDefinability {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Geology.CandidateSyntax
import Geology.Definability
open import Forcing.Extraction 𝒮 using ( DefinableDescription )

open ZFStructure 𝒮 using ( S )

groundFormula : PureFormula 2
groundFormula = Geology.CandidateSyntax.groundFormula 𝒮

groundFormula-uniform : ∀ {ℓ′} (𝒯 : ZFStructure (ℓ-suc ℓ′) (Ω♯ (ℓ-suc ℓ′))) → Geology.CandidateSyntax.groundFormula 𝒯 ≡ groundFormula
groundFormula-uniform 𝒯 = refl

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Definable = Geology.Definability.FromZFC 𝒮 model describes using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Semantic = Definable.AtGeneric B R z order U generic using ( module AtBase; _⊨ⱽ_ )
    open Semantic public using ( _⊨ⱽ_ )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module Theorem = Semantic.AtBase b hb using ( embed; Ground; ground-definable-formula )
      open Theorem public using ( embed; Ground ) renaming ( ground-definable-formula to ground-definable )
