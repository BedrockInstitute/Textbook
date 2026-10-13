{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Continuum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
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
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

Continuum : Ω♯ (ℓ-suc ℓ)
Continuum = ∀̃[ ω ∶ S ] ∀̃[ P ∶ S ] (NaturalNumbers ω ∧̃ Power P ω) ⇒̃
  (∀̃[ X ∶ S ] (CardinalLE ω X ∧̃ CardinalLE X P) ⇒̃ (CardinalLE X ω ∨̄ CardinalLE P X))

HartogsContinuum : Ω♯ (ℓ-suc ℓ)
HartogsContinuum = ∃̄[ ω ∶ S ] ∃̄[ P ∶ S ] ∃̄[ H ∶ S ]
  NaturalNumbers ω ∧̃ (Power P ω ∧̃ (Hartogs H ω ∧̃ CardinalLE P H))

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
  continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

  not-continuum-reading : ([] ⊨ notContinuumSentence) ≡ (Continuum ⇒̃ ⊥̃)
  not-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

  hartogs-continuum-reading : ([] ⊨ hartogsContinuumSentence) ≡ HartogsContinuum
  hartogs-continuum-reading = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( natural-unique; omega-natural; ω )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( omega-ordinal )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models describes using ( cardinal-above; hartogs; hartogs-law; hartogs-unique; not-injection )
  private module Cardinals = Forcing.OrdinaryCardinals.FromTheory 𝒮 reflect realize models describes using ( compose-le; hartogs-dichotomy; order-injection )
  private module Cantor = Forcing.Cantor.FromTheory 𝒮 reflect realize models describes using ( no-power-injection; power; power-law; power-unique )

  bounds-imply-continuum : (ω P H : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Power P ω ⟩♯
    → ⟨ Hartogs H ω ⟩♯ → ⟨ CardinalLE P H ⟩♯ → ⟨ Continuum ⟩♯
  bounds-imply-continuum ω P H natural power law bound w Q (otherNatural , otherPower) X _ =
    rec¬¬ (CardinalLE X w ∨̄ CardinalLE Q X)
      (λ { (inl small) → ∣ inl small ∣¬¬
         ; (inr large) → ∣ inr (Cardinals.compose-le Q H X
           (subst (λ p → ⟨ CardinalLE p H ⟩♯) samePower bound) large) ∣¬¬ })
      (Cardinals.hartogs-dichotomy choice H w X
        (subst (λ a → ⟨ Hartogs H a ⟩♯) sameNatural law))
    where
    sameNatural = Naturals.natural-unique ω w natural otherNatural
    samePower = Cantor.power-unique P Q w
      (subst (λ a → ⟨ Power P a ⟩♯) sameNatural power) otherPower

  hartogs-implies-continuum : ⟨ HartogsContinuum ⟩♯ → ⟨ Continuum ⟩♯
  hartogs-implies-continuum = rec¬¬ Continuum
    (λ { (ω , powers) → rec¬¬ Continuum
      (λ { (P , numbers) → rec¬¬ Continuum
        (λ { (H , natural , power , law , bound) → bounds-imply-continuum ω P H natural power law bound }) numbers }) powers })

  continuum-implies-hartogs : ⟨ Continuum ⟩♯ → ⟨ HartogsContinuum ⟩♯
  continuum-implies-hartogs ch = ∣ ω , ∣ P , ∣ H , natural , power , law , bound ∣¬¬ ∣¬¬ ∣¬¬
    where
    ω = Naturals.ω
    P = Cantor.power ω
    H = Hartogs.hartogs ω
    natural = Naturals.omega-natural
    power = Cantor.power-law ω
    law = Hartogs.hartogs-law ω
    omegaH = Cardinals.order-injection ω H (fst law)
      ∣ inr (fst (Hartogs.cardinal-above ω Ordinals.omega-ordinal)) ∣¬¬
    HP : ⟨ CardinalLE H P ⟩♯
    HP = rec¬¬ (CardinalLE H P)
      (λ { (inl small) → ⊥*-rec (Cantor.no-power-injection ω P power small)
         ; (inr large) → large }) (Cardinals.hartogs-dichotomy choice H ω P law)
    bound : ⟨ CardinalLE P H ⟩♯
    bound = rec¬¬ (CardinalLE P H)
      (λ { (inl small) → ⊥*-rec (Hartogs.not-injection H ω law small)
         ; (inr large) → large }) (ch ω P (natural , power) H (omegaH , HP))

  continuum-equivalence : Continuum ≡ HartogsContinuum
  continuum-equivalence = Ω♯≡ continuum-implies-hartogs hartogs-implies-continuum

  not-hartogs-continuum : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Power P ω ⟩♯
    → ⟨ Hartogs H ω ⟩♯ → ⟨ CardinalLE μ P ⟩♯ → ⟨ CardinalLE μ H ⇒̃ ⊥̃ ⟩♯
    → ⟨ HartogsContinuum ⇒̃ ⊥̃ ⟩♯
  not-hartogs-continuum ω P H μ natural power law injection excluded = rec¬¬ ⊥̃
    (λ { (w , powers) → rec¬¬ ⊥̃
      (λ { (Q , numbers) → rec¬¬ ⊥̃
        (λ { (J , otherNatural , otherPower , otherLaw , bound) →
          let sameNatural = Naturals.natural-unique w ω otherNatural natural
              samePower = Cantor.power-unique Q P ω
                (subst (λ a → ⟨ Power Q a ⟩♯) sameNatural otherPower) power
              sameHartogs = Hartogs.hartogs-unique J H ω
                (subst (λ a → ⟨ Hartogs J a ⟩♯) sameNatural otherLaw) law
          in excluded (Cardinals.compose-le μ P H injection
            (subst2 (λ p h → ⟨ CardinalLE p h ⟩♯) samePower sameHartogs bound)) }) numbers }) powers })

  not-continuum : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Power P ω ⟩♯
    → ⟨ Hartogs H ω ⟩♯ → ⟨ CardinalLE μ P ⟩♯ → ⟨ CardinalLE μ H ⇒̃ ⊥̃ ⟩♯
    → ⟨ Continuum ⇒̃ ⊥̃ ⟩♯
  not-continuum ω P H μ natural power law injection excluded ch =
    not-hartogs-continuum ω P H μ natural power law injection excluded (continuum-implies-hartogs ch)

  not-continuum-sentence : (ω P H μ : S) → ⟨ NaturalNumbers ω ⟩♯ → ⟨ Power P ω ⟩♯
    → ⟨ Hartogs H ω ⟩♯ → ⟨ CardinalLE μ P ⟩♯ → ⟨ CardinalLE μ H ⇒̃ ⊥̃ ⟩♯
    → ⟨ At._⊨_ ⊥₀ ⊥₀-rec [] notContinuumSentence ⟩♯
  not-continuum-sentence = not-continuum

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes Sets.hasChoice public
