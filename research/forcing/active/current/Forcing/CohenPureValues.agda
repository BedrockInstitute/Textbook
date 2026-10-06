{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenPureValues {ℓ} (𝒮 : ZFStructure ℓ) where

open import FOL.ZFStructure using ( module hPropStructure )
open import FOL.Semantics 𝒮 using ( _^_ )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; _≤ᴮ_ )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.Cohen
import Forcing.CohenCompletion
import Forcing.FormulaCode
import Forcing.BooleanAxiomValues
import Forcing.CohenValueComparison
import Forcing.RegularOpenPureValues

open hPropStructure 𝒮

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module OnCardinal (κ : S) where

    module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model lem κ using ( carrier; relation; order; positive )
    private module Completion = Forcing.CohenCompletion.FromZFC.OnCardinal 𝒮 model lem κ using ( B; R; lattice; complement; complete )
    open Completion public using ( B; R; lattice )

    principal : S → Pt B
    principal = Forcing.CohenCompletion.FromZFC.OnCardinal.Completion.principal 𝒮 model lem κ

    image : ∀ {n} → S ^ n → S ^ n
    image = Forcing.CohenValueComparison.FromZFC.OnCardinal.image 𝒮 model lem κ

    Named : ∀ {n} → S ^ n → Type ℓ
    Named γ = ∀ i → ⟨ Name Cohen.carrier (lookup i γ) ⟩

    module Poset = Forcing.FormulaCode.Parameters.WithConstants 𝒮 Cohen.carrier Cohen.relation Cohen.carrier ⊥₀ ⊥₀-rec using ( Forces )

    module WithReading
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

      value : ∀ {n} → PureFormula n → S ^ n → Pt B
      value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value
        𝒮 model lem B lattice Completion.complement Completion.complete R reading

      forcing-value : ∀ {n} (φ : PureFormula n) (γ : S ^ n) → Named γ
        → (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → Poset.Forces φ γ p ≡ (principal p ≤ᴮ value φ (image γ))
      forcing-value φ γ named p hp = Forcing.RegularOpenPureValues.FromZFC.AtOrder.WithInterpretation.WithReading.forcing-value
        𝒮 model lem Cohen.carrier Cohen.relation Cohen.carrier Cohen.order ⊥₀-rec (λ ()) reading
        φ γ named p (Cohen.positive p hp)

      forced-from-top : ∀ {n} (φ : PureFormula n) (γ : S ^ n) → Named γ
        → value φ (image γ) ≡ Lattice.⊤ᴮ lattice
        → (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Poset.Forces φ γ p ⟩
      forced-from-top φ γ named top p hp = subst ⟨_⟩ (sym (forcing-value φ γ named p hp))
        (subst (λ v → ⟨ principal p ≤ᴮ v ⟩) (sym top) (Lattice.⊤-greatest lattice (principal p)))
