{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GeneralizedContinuum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers; naturalAt )
open import Forcing.PowerSyntax 𝒮 using ( Power; powerAt )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal; cardinalAt; SuccessorCardinal; successorCardinalAt )
open import Forcing.Continuum 𝒮 using ( Continuum )
open import Forcing.OmegaContinuum 𝒮 using ( OmegaContinuum )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryCardinals
import Forcing.OrdinaryOrdinals
import Forcing.OmegaCardinal
import Forcing.SetFunctions
import Forcing.OmegaContinuum
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

InfiniteCardinal : S → S → Ω♯ (ℓ-suc ℓ)
InfiniteCardinal ω κ = Cardinal κ ∧̃ CardinalLE ω κ

GeneralizedContinuum : Ω♯ (ℓ-suc ℓ)
GeneralizedContinuum = ∀̃[ ω ∶ S ] ∀̃[ κ ∶ S ] ∀̃[ P ∶ S ]
  (NaturalNumbers ω ∧̃ (InfiniteCardinal ω κ ∧̃ Power P κ)) ⇒̃
    (∃̄[ H ∶ S ] SuccessorCardinal H κ ∧̃ (CardinalLE P H ∧̃ CardinalLE H P))

generalizedContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
generalizedContinuumSentence = ∀̇ (∀̇ (∀̇
  ((naturalAt (suc (suc zero)) ∧̇
    ((cardinalAt (suc zero) ∧̇ cardinalLEAt (suc (suc zero)) (suc zero))
      ∧̇ powerAt zero (suc zero))) ⇒̇
    ∃̇ (successorCardinalAt zero (suc (suc zero)) ∧̇
      (cardinalLEAt (suc zero) zero ∧̇ cardinalLEAt zero (suc zero))))))

notGeneralizedContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
notGeneralizedContinuumSentence = generalizedContinuumSentence ⇒̇ ⊥̇

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  generalized-continuum-reading : ([] ⊨ generalizedContinuumSentence) ≡ GeneralizedContinuum
  generalized-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

  not-generalized-continuum-reading : ([] ⊨ notGeneralizedContinuumSentence)
    ≡ (GeneralizedContinuum ⇒̃ ⊥̃)
  not-generalized-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Cardinals = Forcing.OrdinaryCardinals.FromTheory 𝒮 reflect realize models describes using ( order-injection )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( trichotomy )
  private module Omega = Forcing.OmegaCardinal.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( inclusion )
  private module Continuum = Forcing.OmegaContinuum.FromTheory 𝒮 reflect realize models describes choice using ( omega-implies-continuum )

  infinite-cardinal-equivalence : (ω κ : S) → ⟨ NaturalNumbers ω ⟩♯
    → InfiniteCardinal ω κ ≡ (Cardinal κ ∧̃ ((κ ∈ˢ ω) ⇒̃ ⊥̃))
  infinite-cardinal-equivalence ω κ natural = Ω♯≡ forward backward
    where
    forward : ⟨ InfiniteCardinal ω κ ⟩♯ → ⟨ Cardinal κ ∧̃ ((κ ∈ˢ ω) ⇒̃ ⊥̃) ⟩♯
    forward (cardinal , bound) = cardinal , λ finite →
      Omega.OnNaturals.no-finite-injection ω natural κ finite bound

    backward : ⟨ Cardinal κ ∧̃ ((κ ∈ˢ ω) ⇒̃ ⊥̃) ⟩♯ → ⟨ InfiniteCardinal ω κ ⟩♯
    backward (cardinal , infinite) = cardinal , rec¬¬ (CardinalLE ω κ)
      (λ { (inl same) → Cardinals.order-injection ω κ (fst cardinal) ∣ inl same ∣¬¬
         ; (inr comparison) → rec¬¬ (CardinalLE ω κ)
           (λ { (inl below) → Cardinals.order-injection ω κ (fst cardinal) ∣ inr below ∣¬¬
              ; (inr finite) → ⊥*-rec (infinite finite) }) comparison })
      (Ordinals.trichotomy ω κ (fst (Omega.OnNaturals.cardinal ω natural)) (fst cardinal))

  generalized-implies-omega : ⟨ GeneralizedContinuum ⟩♯ → ⟨ OmegaContinuum ⟩♯
  generalized-implies-omega gch ω P (natural , power) = gch ω ω P
    (natural , (Omega.OnNaturals.cardinal ω natural , Functions.inclusion ω ω (λ x hx → hx)) , power)

  generalized-implies-continuum : ⟨ GeneralizedContinuum ⟩♯ → ⟨ Continuum ⟩♯
  generalized-implies-continuum gch = Continuum.omega-implies-continuum (generalized-implies-omega gch)

  not-continuum-implies-not-generalized : ⟨ Continuum ⇒̃ ⊥̃ ⟩♯
    → ⟨ GeneralizedContinuum ⇒̃ ⊥̃ ⟩♯
  not-continuum-implies-not-generalized negative gch = negative (generalized-implies-continuum gch)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes Sets.hasChoice public
