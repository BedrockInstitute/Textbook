{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OmegaContinuum {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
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

open hPropView 𝒮

OmegaContinuum : hProp ℓ
OmegaContinuum = ∀[ ω ∶ S ] ∀[ P ∶ S ] (NaturalNumbers ω ⊓ Power P ω) ⇒
  (∃[ H ∶ S ] SuccessorCardinal H ω ⊓ (CardinalLE P H ⊓ CardinalLE H P))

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
  omega-continuum-reading = refl

  not-omega-continuum-reading : ([] ⊨ notOmegaContinuumSentence) ≡ (OmegaContinuum ⇒ ⊥ {ℓ})
  not-omega-continuum-reading = refl

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( natural-unique; omega-natural; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models lem using ( omega-ordinal )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models lem using ( cardinal-above; hartogs; hartogs-law; not-injection )
  private module Cardinals = Forcing.OrdinaryCardinals.FromTheory 𝒮 reflect realize models lem using ( hartogs-dichotomy; hartogs-successor; order-injection; successor-unique )
  private module Cantor = Forcing.Cantor.FromTheory 𝒮 reflect realize models using ( no-power-injection; power; power-law )
  private module Continuum = Forcing.Continuum.FromTheory 𝒮 reflect realize models choice lem using ( hartogs-implies-continuum )

  omega-implies-hartogs : ⟨ OmegaContinuum ⟩ → ⟨ HartogsContinuum ⟩
  omega-implies-hartogs gch = rec₁ ⟨ HartogsContinuum ⟩isProp witness
    (gch ω P (Naturals.omega-natural , Cantor.power-law ω))
    where
    ω = Naturals.ω
    P = Cantor.power ω
    H = Hartogs.hartogs ω

    witness : Σ[ D ∶ S ] ⟨ SuccessorCardinal D ω ⊓ (CardinalLE P D ⊓ CardinalLE D P) ⟩
      → ⟨ HartogsContinuum ⟩
    witness (D , successor , bound , reverse) =
      ∣ ω , ∣ P , ∣ H , Naturals.omega-natural , Cantor.power-law ω , Hartogs.hartogs-law ω ,
        subst (λ A → ⟨ CardinalLE P A ⟩)
          (Cardinals.successor-unique D H ω successor
            (Cardinals.hartogs-successor ω Ordinals.omega-ordinal)) bound ∣₁ ∣₁ ∣₁

  omega-implies-continuum : ⟨ OmegaContinuum ⟩ → ⟨ Continuum ⟩
  omega-implies-continuum gch = Continuum.hartogs-implies-continuum (omega-implies-hartogs gch)

  continuum-implies-omega : ⟨ Continuum ⟩ → ⟨ OmegaContinuum ⟩
  continuum-implies-omega ch ω P (natural , power) =
    ∣ H , Cardinals.hartogs-successor ω ordinal , bound , reverse ∣₁
    where
    ordinal : ⟨ Ordinal ω ⟩
    ordinal = subst (λ A → ⟨ Ordinal A ⟩)
      (Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural) Ordinals.omega-ordinal
    H = Hartogs.hartogs ω
    law = Hartogs.hartogs-law ω
    omegaH = Cardinals.order-injection ω H (fst law)
      ∣ inr (fst (Hartogs.cardinal-above ω ordinal)) ∣₁

    reverse : ⟨ CardinalLE H P ⟩
    reverse = rec₁ ⟨ CardinalLE H P ⟩isProp
      (λ { (inl small) → ⊥*-rec (Cantor.no-power-injection ω P power small)
         ; (inr large) → large }) (Cardinals.hartogs-dichotomy choice H ω P law)

    bound : ⟨ CardinalLE P H ⟩
    bound = rec₁ ⟨ CardinalLE P H ⟩isProp
      (λ { (inl small) → ⊥*-rec (Hartogs.not-injection H ω law small)
         ; (inr large) → large }) (ch ω P (natural , power) H (omegaH , reverse))

  continuum-omega-equivalence : Continuum ≡ OmegaContinuum
  continuum-omega-equivalence = ⇔toPath continuum-implies-omega omega-implies-continuum

  not-continuum-implies-not-omega : ⟨ Continuum ⇒ ⊥ {ℓ} ⟩ → ⟨ OmegaContinuum ⇒ ⊥ {ℓ} ⟩
  not-continuum-implies-not-omega negative gch = negative (omega-implies-continuum gch)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) Sets.hasChoice lem public
