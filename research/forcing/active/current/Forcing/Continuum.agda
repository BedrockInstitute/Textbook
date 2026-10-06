{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Continuum {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers; naturalAt )
open import Forcing.PowerSyntax 𝒮 using ( Power; powerAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryHartogs
import Forcing.OrdinaryCardinals
import Forcing.Cantor

open hPropView 𝒮

Continuum : hProp ℓ
Continuum = ∀[ ω ∶ S ] ∀[ P ∶ S ] (NaturalNumbers ω ⊓ Power P ω) ⇒
  (∀[ X ∶ S ] (CardinalLE ω X ⊓ CardinalLE X P) ⇒ (CardinalLE X ω ⊔ CardinalLE P X))

HartogsContinuum : hProp ℓ
HartogsContinuum = ∃[ ω ∶ S ] ∃[ P ∶ S ] ∃[ H ∶ S ]
  NaturalNumbers ω ⊓ (Power P ω ⊓ (Hartogs H ω ⊓ CardinalLE P H))

continuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
continuumSentence = ∀̇ (∀̇ ((naturalAt (suc zero) ∧̇ powerAt zero (suc zero)) ⇒̇
  ∀̇ ((cardinalLEAt (suc (suc zero)) zero ∧̇ cardinalLEAt zero (suc zero)) ⇒̇
    (cardinalLEAt zero (suc (suc zero)) ∨̇ cardinalLEAt (suc zero) zero))))

notContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
notContinuumSentence = continuumSentence ⇒̇ ⊥̇

hartogsContinuumSentence : ∀ {κ} {K : Type κ} → Formula K zero
hartogsContinuumSentence = ∃̇ (∃̇ (∃̇ (naturalAt (suc (suc zero)) ∧̇
  (powerAt (suc zero) (suc (suc zero)) ∧̇
    (hartogsAt zero (suc (suc zero)) ∧̇ cardinalLEAt (suc zero) zero)))))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  continuum-reading : ([] ⊨ continuumSentence) ≡ Continuum
  continuum-reading = refl

  not-continuum-reading : ([] ⊨ notContinuumSentence) ≡ (Continuum ⇒ ⊥ {ℓ})
  not-continuum-reading = refl

  hartogs-continuum-reading : ([] ⊨ hartogsContinuumSentence) ≡ HartogsContinuum
  hartogs-continuum-reading = refl

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( natural-unique; omega-natural; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models lem using ( omega-ordinal )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models lem using ( cardinal-above; hartogs; hartogs-law; hartogs-unique; not-injection )
  private module Cardinals = Forcing.OrdinaryCardinals.FromTheory 𝒮 reflect realize models lem using ( compose-le; hartogs-dichotomy; order-injection )
  private module Cantor = Forcing.Cantor.FromTheory 𝒮 reflect realize models using ( no-power-injection; power; power-law; power-unique )

  bounds-imply-continuum : (ω P H : S) → ⟨ NaturalNumbers ω ⟩ → ⟨ Power P ω ⟩
    → ⟨ Hartogs H ω ⟩ → ⟨ CardinalLE P H ⟩ → ⟨ Continuum ⟩
  bounds-imply-continuum ω P H natural power law bound w Q (otherNatural , otherPower) X _ =
    rec₁ ⟨ CardinalLE X w ⊔ CardinalLE Q X ⟩isProp
      (λ { (inl small) → ∣ inl small ∣₁
         ; (inr large) → ∣ inr (Cardinals.compose-le Q H X
           (subst (λ p → ⟨ CardinalLE p H ⟩) samePower bound) large) ∣₁ })
      (Cardinals.hartogs-dichotomy choice H w X
        (subst (λ a → ⟨ Hartogs H a ⟩) sameNatural law))
    where
    sameNatural = Naturals.natural-unique ω w natural otherNatural
    samePower = Cantor.power-unique P Q w
      (subst (λ a → ⟨ Power P a ⟩) sameNatural power) otherPower

  hartogs-implies-continuum : ⟨ HartogsContinuum ⟩ → ⟨ Continuum ⟩
  hartogs-implies-continuum = rec₁ ⟨ Continuum ⟩isProp
    (λ { (ω , powers) → rec₁ ⟨ Continuum ⟩isProp
      (λ { (P , numbers) → rec₁ ⟨ Continuum ⟩isProp
        (λ { (H , natural , power , law , bound) → bounds-imply-continuum ω P H natural power law bound }) numbers }) powers })

  continuum-implies-hartogs : ⟨ Continuum ⟩ → ⟨ HartogsContinuum ⟩
  continuum-implies-hartogs ch = ∣ ω , ∣ P , ∣ H , natural , power , law , bound ∣₁ ∣₁ ∣₁
    where
    ω = Naturals.ω
    P = Cantor.power ω
    H = Hartogs.hartogs ω
    natural = Naturals.omega-natural
    power = Cantor.power-law ω
    law = Hartogs.hartogs-law ω
    omegaH = Cardinals.order-injection ω H (fst law)
      ∣ inr (fst (Hartogs.cardinal-above ω Ordinals.omega-ordinal)) ∣₁
    HP : ⟨ CardinalLE H P ⟩
    HP = rec₁ ⟨ CardinalLE H P ⟩isProp
      (λ { (inl small) → ⊥*-rec (Cantor.no-power-injection ω P power small)
         ; (inr large) → large }) (Cardinals.hartogs-dichotomy choice H ω P law)
    bound : ⟨ CardinalLE P H ⟩
    bound = rec₁ ⟨ CardinalLE P H ⟩isProp
      (λ { (inl small) → ⊥*-rec (Hartogs.not-injection H ω law small)
         ; (inr large) → large }) (ch ω P (natural , power) H (omegaH , HP))

  continuum-equivalence : Continuum ≡ HartogsContinuum
  continuum-equivalence = ⇔toPath continuum-implies-hartogs hartogs-implies-continuum

  not-hartogs-continuum : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩ → ⟨ Power P ω ⟩
    → ⟨ Hartogs H ω ⟩ → ⟨ CardinalLE μ P ⟩ → ⟨ CardinalLE μ H ⇒ ⊥ {ℓ} ⟩
    → ⟨ HartogsContinuum ⇒ ⊥ {ℓ} ⟩
  not-hartogs-continuum ω P H μ natural power law injection excluded = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
    (λ { (w , powers) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
      (λ { (Q , numbers) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (J , otherNatural , otherPower , otherLaw , bound) →
          let sameNatural = Naturals.natural-unique w ω otherNatural natural
              samePower = Cantor.power-unique Q P ω
                (subst (λ a → ⟨ Power Q a ⟩) sameNatural otherPower) power
              sameHartogs = Hartogs.hartogs-unique J H ω
                (subst (λ a → ⟨ Hartogs J a ⟩) sameNatural otherLaw) law
          in excluded (Cardinals.compose-le μ P H injection
            (subst2 (λ p h → ⟨ CardinalLE p h ⟩) samePower sameHartogs bound)) }) numbers }) powers })

  not-continuum : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩ → ⟨ Power P ω ⟩
    → ⟨ Hartogs H ω ⟩ → ⟨ CardinalLE μ P ⟩ → ⟨ CardinalLE μ H ⇒ ⊥ {ℓ} ⟩
    → ⟨ Continuum ⇒ ⊥ {ℓ} ⟩
  not-continuum ω P H μ natural power law injection excluded ch =
    not-hartogs-continuum ω P H μ natural power law injection excluded (continuum-implies-hartogs ch)

  not-continuum-sentence : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩ → ⟨ Power P ω ⟩
    → ⟨ Hartogs H ω ⟩ → ⟨ CardinalLE μ P ⟩ → ⟨ CardinalLE μ H ⇒ ⊥ {ℓ} ⟩
    → ⟨ At._⊨_ ⊥₀ ⊥₀-rec [] notContinuumSentence ⟩
  not-continuum-sentence = not-continuum

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) Sets.hasChoice lem public
