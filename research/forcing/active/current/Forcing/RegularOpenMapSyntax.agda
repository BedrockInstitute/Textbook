{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.RegularOpenMapSyntax {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenDensity

open hPropView 𝒮
open At S id using ( _⊨_ )

private
  focus : Fin 1 → Term S 2
  focus zero = var zero

  focus-fits : (p u : S) → Fits focus (p ∷ u ∷ []) (p ∷ [])
  focus-fits p u zero = refl

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Densities = Forcing.RegularOpenDensity.FromZFC 𝒮 model lem using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Density = Densities.AtOrder P T w given
    module Completion = Density.Completion
    open Density using ( principal; PrincipalWitness )

    principalFormula : Formula S 1 → Formula S 1
    principalFormula φ = ∃̇ (((var zero ∈̇ con P) ∧̇ ((var zero ≐ con w) ⇒̇ ⊥̇))
      ∧̇ (Completion.graphFormula ∧̇ instantiate focus φ))

    abstract
      graph-equality : (p u : S) → ((p ∷ u ∷ []) ⊨ Completion.graphFormula) ≡ (u ≈ˢ principal p)
      graph-equality p u = ⇔toPath
        (λ graph → equality-realizes u (principal p) (Completion.principal-only p u graph))
        (λ equal → subst (λ v → ⟨ (p ∷ v ∷ []) ⊨ Completion.graphFormula ⟩)
          (sym (equality-reflects u (principal p) equal)) (Completion.principal-total p))

      principal-reading : (D : S → hProp ℓ) (definition : Defined D) (u : S)
        → ((u ∷ []) ⊨ principalFormula (Defined.formula definition)) ≡ PrincipalWitness D u
      principal-reading D definition u = cong (λ Q → ∃[ p ∶ S ] Positive P w p ⊓ Q p)
        (funExt (λ p → cong₂ _⊓_ (graph-equality p u)
          (instantiate-reading focus (Defined.formula definition) (p ∷ u ∷ []) (p ∷ [])
            (focus-fits p u) ∙ Defined.reading definition p)))

    principal-defined : (D : S → hProp ℓ) → Defined D → Defined (PrincipalWitness D)
    principal-defined D definition = from-reading (PrincipalWitness D)
      (principalFormula (Defined.formula definition)) (principal-reading D definition)

    private
      coneSchema : Formula S 5
      coneSchema = belowAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
        (suc (suc zero)) zero (suc zero)

    coneFormula : S → Formula S 1
    coneFormula p = unary coneSchema (p ∷ w ∷ T ∷ P ∷ [])

    cone-reading : (p r : S) → ((r ∷ []) ⊨ coneFormula p) ≡ Below P T w r p
    cone-reading p r = unary-reading coneSchema (p ∷ w ∷ T ∷ P ∷ []) r

    cone-defined : (p : S) → Defined (λ r → Below P T w r p)
    cone-defined p = from-reading (λ r → Below P T w r p) (coneFormula p) (cone-reading p)

    common-defined : (p q : S) → Defined (λ r → Below P T w r p ⊓ Below P T w r q)
    common-defined p q = from-reading (λ r → Below P T w r p ⊓ Below P T w r q)
      (coneFormula p ∧̇ coneFormula q) (λ r → cong₂ _⊓_ (cone-reading p r) (cone-reading q r))
