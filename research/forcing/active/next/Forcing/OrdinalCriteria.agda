{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalCriteria {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∧̇_; ¬̇_; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Transitivity 𝒮 using ( Transitive; transitiveAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; MembershipLinear; linearAt; ordinalAt; ordinal-transitive )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryHartogs
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; rec¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
BoundedOrdinal : S → Ω♯ (ℓ-suc ℓ)
BoundedOrdinal A = Transitive A ∧̃ MembershipLinear A

PredecessorBounds : S → S → Ω♯ (ℓ-suc ℓ)
PredecessorBounds H A = ∀̃[ x ∶ S ] (x ∈ˢ H) ⇒̃ CardinalLE x A

boundedOrdinalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
boundedOrdinalAt A = transitiveAt A ∧̇ linearAt A

predecessorBoundsAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
predecessorBoundsAt H A = ∀̇∈ (var H) (cardinalLEAt zero (suc A))

hartogsCriterionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
hartogsCriterionAt H A = ordinalAt H ∧̇ (predecessorBoundsAt H A ∧̇ (¬̇ cardinalLEAt H A))

ordinal-bounded : ∀ {κ} {K : Type κ} {n} (A : Fin n) → Δ₀ (boundedOrdinalAt {K = K} A)
ordinal-bounded A = checkΔ₀ (boundedOrdinalAt A) tt

ordinal-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (A : Fin n)
  → renameFo ρ (boundedOrdinalAt {K = K} A) ≡ boundedOrdinalAt (ρ A)
ordinal-renaming ρ A = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  ordinal-reading : ∀ {n} (A : Fin n) (γ : Vec S n)
    → (γ ⊨ boundedOrdinalAt A) ≡ BoundedOrdinal (lookup A γ)
  ordinal-reading A γ = Ω♯≡ (λ h → h) (λ h → h)

  predecessor-reading : ∀ {n} (H A : Fin n) (γ : Vec S n)
    → (γ ⊨ predecessorBoundsAt H A) ≡ PredecessorBounds (lookup H γ) (lookup A γ)
  predecessor-reading H A γ = Ω♯≡ (λ h → h) (λ h → h)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasFoundation )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; trichotomy )
  private module HartogsNumbers = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( not-injection )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( restrict )

  ordinal-from-bounded : (A : S) → ⟨ BoundedOrdinal A ⟩♯ → ⟨ Ordinal A ⟩♯
  ordinal-from-bounded A bounded = fst bounded , snd bounded , λ D body → Sets.hasFoundation D (snd body)

  ordinal-to-bounded : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ BoundedOrdinal A ⟩♯
  ordinal-to-bounded A ordinal = fst ordinal , fst (snd ordinal)

  hartogs-from-bounds : (H A : S) → ⟨ Ordinal H ⟩♯ → ⟨ PredecessorBounds H A ⟩♯
    → (⟨ CardinalLE H A ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ Hartogs H A ⟩♯
  hartogs-from-bounds H A ordinal predecessors absent = ordinal , λ α ordα →
    predecessors α , λ bound → rec¬¬ (α ∈ˢ H)
      (λ { (inl equal) → ⊥*-rec (absent
          (subst (λ X → ⟨ CardinalLE X A ⟩♯) (OrdinaryZFC.equality-reflects model α H equal) bound))
         ; (inr alternatives) → rec¬¬ (α ∈ˢ H)
           (λ { (inl member) → member
              ; (inr member) → ⊥*-rec (absent (rec¬¬ (CardinalLE H A)
                (λ { (F , injection) → Functions.restrict H α A F
                  (ordinal-transitive α ordα H member) injection }) bound)) }) alternatives })
      (Ordinals.trichotomy α H ordα ordinal)

  hartogs-to-bounds : (H A : S) → ⟨ Hartogs H A ⟩♯
    → ⟨ PredecessorBounds H A ⟩♯ × (⟨ CardinalLE H A ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
  hartogs-to-bounds H A law =
    (λ α member → fst (snd law α (Ordinals.member-ordinal H α (fst law) member)) member) ,
    HartogsNumbers.not-injection H A law
