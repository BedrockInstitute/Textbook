{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanCheckFunctions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; injectionAt )
open import Forcing.BoundedFunctionSyntax 𝒮 using ( boundedInjectionAt; injection-bounded; injection-renaming )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.BooleanOrder
import Forcing.UltrafilterConsequence
import Forcing.BoundedFunctionSyntax
import Forcing.BoundedConstantMapping
import Forcing.CheckFormulaLifting
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  private module Bounded = Forcing.BoundedFunctionSyntax.FromZFC 𝒮 model describes using ( injection-in )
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
        private module SyntaxMapping = Forcing.BoundedConstantMapping 𝒮 using ( injection-mapping )
        module Compiled = Lifting.Compiled using ( Forces )
        open Compiled using ( Forces )
        open Transfer using ( Named )

        private
          triple : Formula ⊥₀ 3
          triple = boundedInjectionAt zero (suc zero) (suc (suc zero))

          select : ∀ {n} → Fin n → Fin n → Fin n → Fin 3 → Fin n
          select A D F zero = A
          select A D F (suc zero) = D
          select A D F (suc (suc zero)) = F

          spelling : ∀ {n} (A D F : Fin n)
            → renameFo (select A D F) (mapFo Lifting.empty-map triple) ≡ boundedInjectionAt A D F
          spelling A D F = cong (renameFo (select A D F))
            (SyntaxMapping.injection-mapping Lifting.empty-map zero (suc zero) (suc (suc zero)))
            ∙ injection-renaming (select A D F) zero (suc zero) (suc (suc zero))

          bounded-consequence : ∀ {n} (A D F : Fin n)
            → Transfer.Consequence (boundedInjectionAt A D F) (injectionAt A D F)
          bounded-consequence A D F 𝒯 target sheafT ι η bounded =
            Forcing.BoundedFunctionSyntax.FromZFC.injection-out 𝒯 target sheafT
              (lookup A η) (lookup D η) (lookup F η) bounded

          consequence : ∀ {n} (φ ψ : Formula K n) → Transfer.Consequence φ ψ
            → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B z p ⟩♯
            → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
          consequence φ ψ law γ named p positive = Transfer.forcing-on-names φ ψ law γ named p positive

        abstract
          check-bounded-injection : ∀ {n} (A D F : Fin n) (γ : Vec S n) (X Y f p : S)
            → ⟨ Injection X Y f ⟩♯ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → lookup F γ ≡ Checks.check b f
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (boundedInjectionAt A D F) γ p ⟩♯
          check-bounded-injection A D F γ X Y f p injection atA atD atF below =
            Lifting.lift-renamed triple (injection-bounded zero (suc zero) (suc (suc zero)))
              (X ∷ Y ∷ f ∷ []) (select A D F) (boundedInjectionAt A D F) (spelling A D F)
              γ agree p below (Bounded.injection-in X Y f injection)
            where
            agree : (i : Fin 3) → lookup (select A D F i) γ
              ≡ Checks.check b (lookup i (X ∷ Y ∷ f ∷ []))
            agree zero = atA
            agree (suc zero) = atD
            agree (suc (suc zero)) = atF

          check-injection : ∀ {n} (A D F : Fin n) (γ : Vec S n) → Named γ → (X Y f p : S)
            → ⟨ Injection X Y f ⟩♯ → lookup A γ ≡ Checks.check b X
            → lookup D γ ≡ Checks.check b Y → lookup F γ ≡ Checks.check b f
            → ⟨ Below B R z p b ⟩♯ → ⟨ Forces (injectionAt A D F) γ p ⟩♯
          check-injection A D F γ named X Y f p injection atA atD atF below =
            consequence (boundedInjectionAt A D F) (injectionAt A D F)
              (bounded-consequence A D F) γ named p (fst below , fst (snd below))
              (check-bounded-injection A D F γ X Y f p injection atA atD atF below)
