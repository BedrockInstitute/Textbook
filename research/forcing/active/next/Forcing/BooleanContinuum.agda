{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanContinuum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.OrdinaryNaturals 𝒮 using ( naturalAt )
open import Forcing.HartogsSyntax 𝒮 using ( hartogsAt )
open import Forcing.Continuum 𝒮 using ( notContinuumSentence )
open import Forcing.RelationFibers 𝒮 using ( powerInjectionAt )
import Forcing.Continuum
import Forcing.OrdinaryHartogs
import Forcing.UltrafilterConsequence
import Forcing.FormulaCode
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; rec¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

criterionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
criterionAt W H J = naturalAt W ∧̇ (hartogsAt H W ∧̇ (hartogsAt J H ∧̇ powerInjectionAt J W))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private module Models = Forcing.UltrafilterConsequence.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( ValidName; module WithConstants )

    module WithConstants {κ} (K : Type κ) (ν : K → Models.ValidName) where

      private module Transfer = Models.WithConstants K ν using ( Consequence; forcing-on-names; Named; module Compiled )
      private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R (fst (Lattice.⊥ᴮ L)) K (λ c → fst (ν c)) using ( forces-rename )
      module Compiled = Transfer.Compiled using ( Forces )
      open Compiled using ( Forces )
      open Transfer using ( Named )

      private
        empty-index : ∀ {n} → Fin zero → Fin n
        empty-index ()

        liftedSentence : (n : ℕ) → Formula K n
        liftedSentence n = renameFo empty-index notContinuumSentence

        consequence : ∀ {n} (W H J : Fin n)
          → Transfer.Consequence (criterionAt W H J) (liftedSentence n)
        consequence W H J 𝒯 target sheafT ι η (natural , first , second , many) = subst ⟨_⟩♯
          (sym (FOL.Manipulation.Renaming.Sat.⊨-rename 𝒯 (stableTruth _) ι empty-index
            (Forcing.Continuum.notContinuumSentence 𝒯) η [] (λ ())))
          (subst ⟨_⟩♯ (sym (Forcing.Continuum.WithConstants.not-continuum-reading 𝒯 K ι)) not-ch)
          where
          module Continuum = Forcing.Continuum.FromZFC 𝒯 target sheafT using ( not-continuum )
          module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒯 target sheafT using ( not-injection )

          not-ch : ⟨ Forcing.Continuum.Continuum 𝒯 ⇒̃ ⊥̃ ⟩♯
          not-ch = rec¬¬ (Forcing.Continuum.Continuum 𝒯 ⇒̃ ⊥̃)
            (λ { (P , power , injection) → Continuum.not-continuum
              (lookup W η) P (lookup H η) (lookup J η) natural power first injection
              (Hartogs.not-injection (lookup J η) (lookup H η) second) }) many

        apply-consequence : ∀ {n} (φ ψ : Formula K n) → Transfer.Consequence φ ψ
          → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
          → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
        apply-consequence φ ψ law γ named p positive =
          Transfer.forcing-on-names φ ψ law γ named p positive

        opaque
         unfolding Forces
         conjunction : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) (p : S)
           → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯ → ⟨ Forces (φ ∧̇ ψ) γ p ⟩♯
         conjunction φ ψ γ p left right = left , right

      abstract
        not-continuum : ∀ {n} (W H J : Fin n) (γ : Vec S n) → Named γ
          → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
          → ⟨ Forces (naturalAt W) γ p ⟩♯ → ⟨ Forces (hartogsAt H W) γ p ⟩♯
          → ⟨ Forces (hartogsAt J H) γ p ⟩♯ → ⟨ Forces (powerInjectionAt J W) γ p ⟩♯
          → ⟨ Forces notContinuumSentence [] p ⟩♯
        not-continuum {n} W H J γ named p positive natural first second many = subst ⟨_⟩♯
          (Renaming.forces-rename empty-index notContinuumSentence γ [] (λ ()) p)
          (apply-consequence (criterionAt W H J) (liftedSentence n) (consequence W H J)
            γ named p positive
            (conjunction (naturalAt W) (hartogsAt H W ∧̇ (hartogsAt J H ∧̇ powerInjectionAt J W)) γ p natural
              (conjunction (hartogsAt H W) (hartogsAt J H ∧̇ powerInjectionAt J W) γ p first
                (conjunction (hartogsAt J H) (powerInjectionAt J W) γ p second many))))
