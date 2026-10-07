{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Geology.GroundDefinability {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Semantics using ( module At )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Geology.CandidateSyntax
import Geology.Candidate
import Geology.Definability
import Geology.GroundReflect

open hPropView 𝒮

groundFormula : PureFormula 2
groundFormula = Geology.CandidateSyntax.groundFormula 𝒮

groundFormula-uniform : ∀ {ℓ′} (𝒯 : ZFStructureₕ ℓ′) → Geology.CandidateSyntax.groundFormula 𝒯 ≡ groundFormula
groundFormula-uniform 𝒯 = refl

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Definable = Geology.Definability.FromZFC 𝒮 model lem using ( module AtGeneric )
  private module Reflections = Geology.GroundReflect.FromZFC 𝒮 model lem using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    private module Reflection = Reflections.AtGeneric B R z order U generic using ( module V; module Truth; module AtBase )
    private module Semantic = Definable.AtGeneric B R z order U generic using ( module AtBase )
    open Reflection using ( module V )

    private
      empty : ⊥₀ → V.S
      empty ()

    _⊨ⱽ_ : ∀ {n} → Vec V.S n → PureFormula n → hProp ℓ
    γ ⊨ⱽ φ = At._⊨_ Reflection.Truth.structure ⊥₀ empty γ φ

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      private module Reflected = Reflection.AtBase b hb using ( module Ground )
      private module Theorem = Semantic.AtBase b hb using ( parameter; ground-definable )
      open Reflected.Ground public using ( embed )

      Ground : V.S → hProp ℓ
      Ground x = ∃[ a ∶ S ] (embed a V.≈ˢ x)

      ground-definable : Σ[ r ∶ S ] ((x : V.S)
        → (⟨ Ground x ⟩ → ⟨ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula ⟩)
          × (⟨ (x ∷ embed r ∷ []) ⊨ⱽ groundFormula ⟩ → ⟨ Ground x ⟩))
      ground-definable = Theorem.parameter , λ x →
        (λ inside → subst ⟨_⟩ (sym (reading x)) (fst (Theorem.ground-definable x) inside)) ,
        (λ holds → snd (Theorem.ground-definable x) (subst ⟨_⟩ (reading x) holds))
        where
        reading : (x : V.S) → ((x ∷ embed Theorem.parameter ∷ []) ⊨ⱽ groundFormula)
          ≡ Geology.Candidate.GroundPredicate Reflection.Truth.structure x (embed Theorem.parameter)
        reading x = Geology.CandidateSyntax.ground-reading Reflection.Truth.structure empty x (embed Theorem.parameter)
