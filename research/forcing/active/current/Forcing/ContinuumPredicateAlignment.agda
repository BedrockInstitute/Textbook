{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ContinuumPredicateAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( ¬̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.PowerSyntax 𝒮 using ( Power )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.Continuum 𝒮 using ( Continuum )
open import Forcing.OmegaContinuum 𝒮 using ( OmegaContinuum )
import Forcing.CardinalPredicateAlignment
import Forcing.OrdinalPredicateAlignment
import Compatibility.CardinalSyntax
import Compatibility.ContinuumSyntax

open hPropView 𝒮
open At S id using ( _⊨_ )
private module Old = Compatibility.ContinuumSyntax 𝒮 using ( CH-agrees; CHsent; GCHω-agrees; GCHωsent; chValue; gchωValue; ¬CHsent )
private module Cardinals = Compatibility.CardinalSyntax 𝒮 using ( injectable; isSuccCardinal )

CHSentence NotCHSentence GCHωSentence NotGCHωSentence : hProp ℓ
CHSentence = [] ⊨ Old.CHsent
NotCHSentence = [] ⊨ Old.¬CHsent
GCHωSentence = [] ⊨ Old.GCHωsent
NotGCHωSentence = [] ⊨ ¬̇ Old.GCHωsent

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  private module Comparisons = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model using ( cardinal-agreement; omega-agreement )
  private module Ordinals = Forcing.OrdinalPredicateAlignment.FromZFC 𝒮 model lem using ( successor-cardinal-agreement )

  private
    continuumSchema : (S → hProp ℓ) → (S → S → hProp ℓ) → hProp ℓ
    continuumSchema natural le = ∀[ ω ∶ S ] ∀[ P ∶ S ] (natural ω ⊓ Power P ω) ⇒
      (∀[ X ∶ S ] (le ω X ⊓ le X P) ⇒ (le X ω ⊔ le P X))

    omegaSchema : (S → hProp ℓ) → (S → S → hProp ℓ) → (S → S → hProp ℓ) → hProp ℓ
    omegaSchema natural le successor = ∀[ ω ∶ S ] ∀[ P ∶ S ] (natural ω ⊓ Power P ω) ⇒
      (∃[ H ∶ S ] successor H ω ⊓ (le P H ⊓ le H P))

  abstract
    continuum-agreement : Old.chValue ≡ Continuum
    continuum-agreement = cong₂ continuumSchema
      (funExt Comparisons.omega-agreement)
      (funExt (λ A → funExt (Comparisons.cardinal-agreement A)))

    omega-continuum-agreement : Old.gchωValue ≡ OmegaContinuum
    omega-continuum-agreement =
      cong (λ P → omegaSchema P Cardinals.injectable Cardinals.isSuccCardinal)
        (funExt Comparisons.omega-agreement)
      ∙ cong₂ (omegaSchema NaturalNumbers)
        (funExt (λ A → funExt (Comparisons.cardinal-agreement A)))
        (funExt (λ D → funExt (Ordinals.successor-cardinal-agreement D)))

    ch-sentence-reading : CHSentence ≡ Continuum
    ch-sentence-reading = Old.CH-agrees ∙ continuum-agreement

    not-ch-sentence-reading : NotCHSentence ≡ (Continuum ⇒ ⊥ {ℓ})
    not-ch-sentence-reading = cong (_⇒ ⊥ {ℓ}) ch-sentence-reading

    omega-sentence-reading : GCHωSentence ≡ OmegaContinuum
    omega-sentence-reading = Old.GCHω-agrees ∙ omega-continuum-agreement

    not-omega-sentence-reading : NotGCHωSentence ≡ (OmegaContinuum ⇒ ⊥ {ℓ})
    not-omega-sentence-reading = cong (_⇒ ⊥ {ℓ}) omega-sentence-reading
