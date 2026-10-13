{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanFiberRules {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.RelationFibers 𝒮 using ( relationFiberAt; rowAgreementAt; separatedRowsAt; powerInjectionAt )
import Forcing.UltrafilterConsequence
import Forcing.RelationFibers
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private module Models = Forcing.UltrafilterConsequence.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( ValidName; module WithConstants )

    module WithConstants {κ} (K : Type κ) (ν : K → Models.ValidName) where

      private module Transfer = Models.WithConstants K ν using ( Consequence; forcing-on-names; Named; module Compiled )
      module Compiled = Transfer.Compiled using ( Forces; eq-reading )
      open Compiled using ( Forces )
      open Transfer using ( Named )

      private
        equality-consequence : ∀ {n} (W G i j D E : Fin n)
          → Transfer.Consequence
            (relationFiberAt W G i D ∧̇ (relationFiberAt W G j E ∧̇ rowAgreementAt W G i j))
            (var D ≐ var E)
        equality-consequence W G i j D E 𝒯 target sheafT ι η (left , right , same) =
          Forcing.RelationFibers.FromZFC.fiber-equality 𝒯 target sheafT (lookup W η) (lookup G η)
            (lookup i η) (lookup j η) (lookup D η) (lookup E η) left right same

        injection-consequence : ∀ {n} (A W G : Fin n)
          → Transfer.Consequence (separatedRowsAt A W G) (powerInjectionAt A W)
        injection-consequence A W G 𝒯 target sheafT ι η =
          Forcing.RelationFibers.FromZFC.separated-injection 𝒯 target sheafT (lookup A η) (lookup W η) (lookup G η)

      abstract
        opaque
         unfolding Forces
         fiber-equality : ∀ {n} (W G i j D E : Fin n) (γ : Vec S n) → Named γ
           → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
           → ⟨ Forces (relationFiberAt W G i D) γ p ⟩♯
           → ⟨ Forces (relationFiberAt W G j E) γ p ⟩♯
           → ⟨ Forces (rowAgreementAt W G i j) γ p ⟩♯
           → ⟨ EqForce B R (fst (Lattice.⊥ᴮ L)) p (lookup D γ) (lookup E γ) ⟩♯
         fiber-equality W G i j D E γ named p positive left right same = subst ⟨_⟩♯
           (Compiled.eq-reading (var D) (var E) γ p)
           (Transfer.forcing-on-names
             (relationFiberAt W G i D ∧̇ (relationFiberAt W G j E ∧̇ rowAgreementAt W G i j))
             (var D ≐ var E) (equality-consequence W G i j D E) γ named p positive (left , right , same))

        separated-injection : ∀ {n} (A W G : Fin n) (γ : Vec S n) → Named γ
          → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
          → ⟨ Forces (separatedRowsAt A W G) γ p ⟩♯ → ⟨ Forces (powerInjectionAt A W) γ p ⟩♯
        separated-injection A W G γ named p positive = Transfer.forcing-on-names
          (separatedRowsAt A W G) (powerInjectionAt A W) (injection-consequence A W G) γ named p positive
