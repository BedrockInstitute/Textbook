{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BooleanMixing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.Doctrine.Frame using ( Env; cons )
import Forcing.BooleanOrder
import Forcing.Logic
import Forcing.Mixing
import Forcing.FormulaCongruence
import Forcing.Values.Boolean
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private
    module Mixers = Forcing.Mixing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Congruences = Forcing.FormulaCongruence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Booleans = Forcing.Values.Boolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    open Forcing.BooleanOrder.FromReading 𝒮 B R L extensional realize reading using ( order )
    private
      module Mixing = Mixers.AtOrder B R (fst (Lattice.⊥ᴮ L)) order using ( module OnSelection )
      module Congruence = Congruences.AtOrder B R (fst (Lattice.⊥ᴮ L)) order using ( module Equality; module WithConstants )
      module Values = Booleans.AtAlgebra B L Cm Kc R reading using ( module WithConstants )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R (fst (Lattice.⊥ᴮ L)) order using ( Cond; Name♯; vec; lookup-vec )
    module Equality = Congruence.Equality using ( reflexive; symmetric )

    module OnSelection (W : S) (supported : ⟨ Support B W ⟩♯) (φ : Formula S 2) where

      private module Constructed = Mixing.OnSelection W supported φ using ( mixed; mixed-name; Selected; Overlap; mixed-equality )
      open Constructed public using ( mixed; mixed-name; Selected; Overlap )

      module WithConstants {κ} (K : Type κ) (ν : K → Logic.Name♯) where

        private
          module Coded = Values.WithConstants K ν using ( value; ⟦_⟧ᴾ; _∋_; reads; module Agree )
          module Congruent = Congruence.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( Named; Equated; forces-congr-below )
        open Coded using ( value; ⟦_⟧ᴾ; _∋_ )

        branch-member : Overlap → ∀ {n} (ψ : Formula K (suc n)) (ρ : Env ν n) (p : Pt B) (s : S) (hs : ⟨ s ∈ˢ W ⟩♯)
          → ⟨ Selected s (fst p) ⟩♯ → (c : Logic.Cond) → ⟨ fst c ⊆ˢ fst p ⟩♯
          → (value ⟦ ψ ⟧ᴾ (cons ν (s , ∣ W , hs , supported ∣¬¬) ρ) ∋ c) ≡ (value ⟦ ψ ⟧ᴾ (cons ν (mixed , mixed-name) ρ) ∋ c)
        branch-member compatible ψ ρ p s hs selected c under = sym (λ i → Coded.reads ⟦ ψ ⟧ᴾ (cons ν (s , ∣ W , hs , supported ∣¬¬) ρ) i c)
          ∙ sym (Coded.Agree.agree ψ (cons ν (s , ∣ W , hs , supported ∣¬¬) ρ) c)
          ∙ Congruent.forces-congr-below ψ (s ∷ Logic.vec ρ) (mixed ∷ Logic.vec ρ) (named s ∣ W , hs , supported ∣¬¬)
            (named mixed mixed-name) (fst p) (snd p) equated (fst c)
            (fst (snd c) , snd (snd c) , subst ⟨_⟩♯ (sym (reading (fst c) (fst p))) (fst (snd c) , snd p , under))
          ∙ Coded.Agree.agree ψ (cons ν (mixed , mixed-name) ρ) c
          ∙ (λ i → Coded.reads ⟦ ψ ⟧ᴾ (cons ν (mixed , mixed-name) ρ) i c)
          where
          named : (x : S) → ⟨ Name B x ⟩♯ → Congruent.Named (x ∷ Logic.vec ρ)
          named x hx zero = hx
          named x hx (suc i) = subst (λ y → ⟨ Name B y ⟩♯) (sym (Logic.lookup-vec i ρ)) (snd (ρ i))

          equated : Congruent.Equated (fst p) (s ∷ Logic.vec ρ) (mixed ∷ Logic.vec ρ)
          equated zero = Equality.symmetric (fst p) mixed s mixed-name ∣ W , hs , supported ∣¬¬
            (Constructed.mixed-equality compatible (fst p) s (snd p) hs selected)
          equated (suc i) = Equality.reflexive (fst p) (lookup i (Logic.vec ρ)) (snd p) (named s ∣ W , hs , supported ∣¬¬ (suc i))
