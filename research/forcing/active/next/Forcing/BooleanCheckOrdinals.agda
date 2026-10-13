{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanCheckOrdinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt )
open import Forcing.OrdinalCriteria 𝒮 using ( boundedOrdinalAt; ordinal-bounded; ordinal-renaming )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.BooleanOrder
import Forcing.UltrafilterConsequence
import Forcing.OrdinalCriteria
import Forcing.BoundedConstantMapping
import Forcing.CheckFormulaLifting
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  private module FormulaLift = Forcing.CheckFormulaLifting.FromZFC 𝒮 model describes using ( module AtOrder; module Checks )
  module Checks = FormulaLift.Checks using ( check; check-name )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      z : S
      z = fst (Lattice.⊥ᴮ L)

    module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L Sets.extensional (OrdinaryZFC.equality-realizes model) reading using ( order )
    private module Models = Forcing.UltrafilterConsequence.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( module WithConstants )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module Lifting = FormulaLift.AtOrder.WithConstants B R z Order.order b hb K (λ c → fst (ν c)) using ( empty-map; lift-renamed; module Compiled )
        private module Transfer = Models.WithConstants K ν using ( Consequence; forcing-on-names; Named )
        private module SyntaxMapping = Forcing.BoundedConstantMapping 𝒮 using ( ordinal-mapping )
        module Compiled = Lifting.Compiled using ( Forces )
        open Compiled using ( Forces )
        open Transfer using ( Named )

        private
          single : Formula ⊥₀ 1
          single = boundedOrdinalAt zero

          select : ∀ {n} → Fin n → Fin 1 → Fin n
          select A zero = A

          spelling : ∀ {n} (A : Fin n)
            → renameFo (select A) (mapFo Lifting.empty-map single) ≡ boundedOrdinalAt A
          spelling A = cong (renameFo (select A)) (SyntaxMapping.ordinal-mapping Lifting.empty-map zero)
            ∙ ordinal-renaming (select A) zero

          bounded-consequence : ∀ {n} (A : Fin n)
            → Transfer.Consequence (boundedOrdinalAt A) (ordinalAt A)
          bounded-consequence A 𝒯 target sheafT ι η bounded =
            Forcing.OrdinalCriteria.FromZFC.ordinal-from-bounded 𝒯 target sheafT (lookup A η) bounded

          consequence : ∀ {n} (φ ψ : Formula K n) → Transfer.Consequence φ ψ
            → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B z p ⟩♯
            → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
          consequence φ ψ law γ named p positive = Transfer.forcing-on-names φ ψ law γ named p positive

        abstract
          check-bounded-ordinal : ∀ {n} (A : Fin n) (γ : Vec S n) (X p : S)
            → ⟨ Ordinal X ⟩♯ → lookup A γ ≡ Checks.check b X
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (boundedOrdinalAt A) γ p ⟩♯
          check-bounded-ordinal A γ X p ordinal atA below =
            Lifting.lift-renamed single (ordinal-bounded zero) (X ∷ []) (select A)
              (boundedOrdinalAt A) (spelling A) γ (λ { zero → atA }) p below
              (fst ordinal , fst (snd ordinal))

          check-ordinal : ∀ {n} (A : Fin n) (γ : Vec S n) → Named γ → (X p : S)
            → ⟨ Ordinal X ⟩♯ → lookup A γ ≡ Checks.check b X
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (ordinalAt A) γ p ⟩♯
          check-ordinal A γ named X p ordinal atA below =
            consequence (boundedOrdinalAt A) (ordinalAt A) (bounded-consequence A)
              γ named p (fst below , fst (snd below))
              (check-bounded-ordinal A γ X p ordinal atA below)
