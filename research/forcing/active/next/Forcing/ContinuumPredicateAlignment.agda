{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ContinuumPredicateAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import FOL.Syntax using ( ¬̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.PowerSyntax 𝒮 using ( Power )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.Continuum 𝒮 using ( Continuum )
open import Forcing.OmegaContinuum 𝒮 using ( OmegaContinuum )
import Forcing.CardinalPredicateAlignment
import Forcing.OrdinalPredicateAlignment
import Compatibility.CardinalSyntax
import Compatibility.ContinuumSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.ContinuumSyntax 𝒮 using ( CH-agrees; CHsent; GCHω-agrees; GCHωsent; chValue; gchωValue; ¬CHsent )
private module Cardinals = Compatibility.CardinalSyntax 𝒮 using ( injectable; isSuccCardinal )

CHSentence NotCHSentence GCHωSentence NotGCHωSentence : Ω♯ (ℓ-suc ℓ)
CHSentence = [] ⊨ Old.CHsent
NotCHSentence = [] ⊨ Old.¬CHsent
GCHωSentence = [] ⊨ Old.GCHωsent
NotGCHωSentence = [] ⊨ ¬̇ Old.GCHωsent

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Comparisons = Forcing.CardinalPredicateAlignment.FromZFC 𝒮 model describes using ( cardinal-agreement; omega-agreement )
  private module Ordinals = Forcing.OrdinalPredicateAlignment.FromZFC 𝒮 model describes using ( successor-cardinal-agreement )

  private
    continuumSchema : (S → Ω♯ (ℓ-suc ℓ)) → (S → S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
    continuumSchema natural le = ∀̃[ ω ∶ S ] ∀̃[ P ∶ S ] (natural ω ∧̃ Power P ω) ⇒̃
      (∀̃[ X ∶ S ] (le ω X ∧̃ le X P) ⇒̃ (le X ω ∨̄ le P X))

    omegaSchema : (S → Ω♯ (ℓ-suc ℓ)) → (S → S → Ω♯ (ℓ-suc ℓ)) → (S → S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
    omegaSchema natural le successor = ∀̃[ ω ∶ S ] ∀̃[ P ∶ S ] (natural ω ∧̃ Power P ω) ⇒̃
      (∃̄[ H ∶ S ] successor H ω ∧̃ (le P H ∧̃ le H P))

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

    not-ch-sentence-reading : NotCHSentence ≡ (Continuum ⇒̃ ⊥̃)
    not-ch-sentence-reading = cong (_⇒̃ ⊥̃) ch-sentence-reading

    omega-sentence-reading : GCHωSentence ≡ OmegaContinuum
    omega-sentence-reading = Old.GCHω-agrees ∙ omega-continuum-agreement

    not-omega-sentence-reading : NotGCHωSentence ≡ (OmegaContinuum ⇒̃ ⊥̃)
    not-omega-sentence-reading = cong (_⇒̃ ⊥̃) omega-sentence-reading
