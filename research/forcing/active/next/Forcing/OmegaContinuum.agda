{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OmegaContinuum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers; naturalAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal )
open import Forcing.PowerSyntax 𝒮 using ( Power; powerAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs )
open import Forcing.CardinalSyntax 𝒮 using ( SuccessorCardinal; successorCardinalAt )
open import Forcing.Continuum 𝒮 using ( Continuum; HartogsContinuum )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryCardinals
import Forcing.Cantor
import Forcing.Continuum
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

OmegaContinuum : Ω♯ (ℓ-suc ℓ)
OmegaContinuum = ∀̃[ ω ∶ S ] ∀̃[ P ∶ S ] (NaturalNumbers ω ∧̃ Power P ω) ⇒̃
  (∃̄[ H ∶ S ] SuccessorCardinal H ω ∧̃ (CardinalLE P H ∧̃ CardinalLE H P))

omegaContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
omegaContinuumSentence = ∀̇ (∀̇
  ((naturalAt (suc zero) ∧̇ powerAt zero (suc zero)) ⇒̇
    ∃̇ (successorCardinalAt zero (suc (suc zero)) ∧̇
      (cardinalLEAt (suc zero) zero ∧̇ cardinalLEAt zero (suc zero)))))

notOmegaContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
notOmegaContinuumSentence = omegaContinuumSentence ⇒̇ ⊥̇

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  omega-continuum-reading : ([] ⊨ omegaContinuumSentence) ≡ OmegaContinuum
  omega-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

  not-omega-continuum-reading : ([] ⊨ notOmegaContinuumSentence) ≡ (OmegaContinuum ⇒̃ ⊥̃)
  not-omega-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( natural-unique; omega-natural; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( omega-ordinal )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models describes using ( cardinal-above; hartogs; hartogs-law; not-injection )
  private module Cardinals = Forcing.OrdinaryCardinals.FromTheory 𝒮 reflect realize models describes using ( hartogs-dichotomy; hartogs-successor; order-injection; successor-unique )
  private module Cantor = Forcing.Cantor.FromTheory 𝒮 reflect realize models describes using ( no-power-injection; power; power-law )
  private module Continuum = Forcing.Continuum.FromTheory 𝒮 reflect realize models describes choice using ( hartogs-implies-continuum )

  omega-implies-hartogs : ⟨ OmegaContinuum ⟩♯ → ⟨ HartogsContinuum ⟩♯
  omega-implies-hartogs gch = rec¬¬ HartogsContinuum witness
    (gch ω P (Naturals.omega-natural , Cantor.power-law ω))
    where
    ω = Naturals.ω
    P = Cantor.power ω
    H = Hartogs.hartogs ω

    witness : Σ[ D ∶ S ] ⟨ SuccessorCardinal D ω ∧̃ (CardinalLE P D ∧̃ CardinalLE D P) ⟩♯
      → ⟨ HartogsContinuum ⟩♯
    witness (D , successor , bound , reverse) =
      ∣ ω , ∣ P , ∣ H , Naturals.omega-natural , Cantor.power-law ω , Hartogs.hartogs-law ω ,
        subst (λ A → ⟨ CardinalLE P A ⟩♯)
          (Cardinals.successor-unique D H ω successor
            (Cardinals.hartogs-successor ω Ordinals.omega-ordinal)) bound ∣¬¬ ∣¬¬ ∣¬¬

  omega-implies-continuum : ⟨ OmegaContinuum ⟩♯ → ⟨ Continuum ⟩♯
  omega-implies-continuum gch = Continuum.hartogs-implies-continuum (omega-implies-hartogs gch)

  continuum-implies-omega : ⟨ Continuum ⟩♯ → ⟨ OmegaContinuum ⟩♯
  continuum-implies-omega ch ω P (natural , power) =
    ∣ H , Cardinals.hartogs-successor ω ordinal , bound , reverse ∣¬¬
    where
    ordinal : ⟨ Ordinal ω ⟩♯
    ordinal = subst (λ A → ⟨ Ordinal A ⟩♯)
      (Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural) Ordinals.omega-ordinal
    H = Hartogs.hartogs ω
    law = Hartogs.hartogs-law ω
    omegaH = Cardinals.order-injection ω H (fst law)
      ∣ inr (fst (Hartogs.cardinal-above ω ordinal)) ∣¬¬

    reverse : ⟨ CardinalLE H P ⟩♯
    reverse = rec¬¬ (CardinalLE H P)
      (λ { (inl small) → ⊥*-rec (Cantor.no-power-injection ω P power small)
         ; (inr large) → large }) (Cardinals.hartogs-dichotomy choice H ω P law)

    bound : ⟨ CardinalLE P H ⟩♯
    bound = rec¬¬ (CardinalLE P H)
      (λ { (inl small) → ⊥*-rec (Hartogs.not-injection H ω law small)
         ; (inr large) → large }) (ch ω P (natural , power) H (omegaH , reverse))

  continuum-omega-equivalence : Continuum ≡ OmegaContinuum
  continuum-omega-equivalence = Ω♯≡ continuum-implies-omega omega-implies-continuum

  not-continuum-implies-not-omega : ⟨ Continuum ⇒̃ ⊥̃ ⟩♯ → ⟨ OmegaContinuum ⇒̃ ⊥̃ ⟩♯
  not-continuum-implies-not-omega negative gch = negative (omega-implies-continuum gch)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes Sets.hasChoice public
