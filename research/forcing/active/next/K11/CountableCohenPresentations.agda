{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module K11.CountableCohenPresentations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Extraction 𝒮 using ( DefinableDescription; fromSheaf )
open import Forcing.AxiomSyntax using ( Sentence )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryWellOrder
import Forcing.Continuum
import Forcing.Validity
import Forcing.Cohen
import Forcing.CohenNotCH
import Forcing.CohenBooleanRows
import Forcing.CohenBooleanNotCH
import Forcing.GroundEmbedding
import K11.GenericBridge
open import Forcing.Stable using ( ¬¬♯ )

open ZFStructure 𝒮 using ( S )

module FromZFC (model : OrdinaryZFC) (describesHost : isSheaf (ℓ-suc ℓ) S)
  (enumeration : ℕ → S)
  (covers : (x : S) → ⟨ ¬¬♯ (Σ[ n ∶ ℕ ] (enumeration n ≡ x)) ⟩♯) where

  private
    describes : DefinableDescription
    describes = fromSheaf describesHost

    module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
    module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
    module Bridge = K11.GenericBridge 𝒮 describesHost enumeration covers using ( module WithSeparation )
    module Separated = Bridge.WithSeparation Sets.hasSeparation using ( module AtOrder )
    module Theorem = Forcing.CohenNotCH.FromZFC 𝒮 model describes using ( first-hartogs; second-hartogs; module Hartogs; module OnCardinal )
    module Embeddings = Forcing.GroundEmbedding.FromZFC 𝒮 model describes using ( module AtGeneric )

  second-hartogs : S
  second-hartogs = Theorem.second-hartogs

  module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮 model describes second-hartogs using ( carrier; relation; order; base; base-positive )
  module Generic = Separated.AtOrder Cohen.carrier Cohen.relation Cohen.carrier Cohen.order Cohen.base Cohen.base-positive using ( filter; generic )

  private
    module Source = Theorem.OnCardinal.AtGeneric second-hartogs Generic.filter Generic.generic using ( NotContinuumSentence; not-continuum-sentence; module Extension; module Family )
    module Completion = Forcing.CohenBooleanRows.FromZFC.OnCardinal 𝒮 model describes second-hartogs using ( B; R; z; order; reading; module Density )

  module BooleanGeneric = Separated.AtOrder Completion.B Completion.R Completion.z Completion.order
    (Completion.Density.principal Cohen.base) (Completion.Density.principal-positive Cohen.base Cohen.base-positive) using ( filter; generic )

  private
    module Embedded = Embeddings.AtGeneric Completion.B Completion.R Completion.z Completion.order BooleanGeneric.filter BooleanGeneric.generic using ( module Extension )
    module Boolean = Embedded.Extension using ( structure; GT-⊤; module WithChoice )
    module Chosen = Boolean.WithChoice WellOrders.hasWellOrder using ( ordinaryZFC )

  poset-model : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  poset-model = Source.Extension.structure

  boolean-model : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  boolean-model = Boolean.structure

  poset-ordinary-zfc : Forcing.OrdinaryTheory.OrdinaryZFC poset-model
  poset-ordinary-zfc = Source.Family.Choice.ordinaryZFC

  boolean-ordinary-zfc : Forcing.OrdinaryTheory.OrdinaryZFC boolean-model
  boolean-ordinary-zfc = Chosen.ordinaryZFC

  module BooleanModel = FOL.Semantics.At Boolean.structure (stableTruth _) ⊥₀ (⊥₀-rec {A = ZFStructure.S Boolean.structure}) using ( _⊨_ )

  NotContinuumSentence : Type (ℓ-suc ℓ)
  NotContinuumSentence = ⟨ BooleanModel._⊨_ [] (Forcing.Continuum.notContinuumSentence boolean-model) ⟩♯

  private
    models : (φ : Sentence) → Forcing.Validity.AtOrder.Valid 𝒮 Completion.B Completion.R Completion.z φ → ⟨ BooleanModel._⊨_ [] φ ⟩♯
    models φ v = Boolean.GT-⊤ φ v

    source : Sentence
    source = Forcing.Continuum.notContinuumSentence 𝒮

    sentence-agreement : source ≡ Forcing.Continuum.notContinuumSentence boolean-model
    sentence-agreement = refl

    valid : Forcing.Validity.AtOrder.Valid 𝒮 Completion.B Completion.R Completion.z source
    valid = Forcing.CohenBooleanNotCH.FromZFC.OnCardinal.WithReading.valid 𝒮 model describes second-hartogs Completion.reading
      (Theorem.Hartogs.hartogs-law Theorem.first-hartogs)

  poset-not-continuum : Source.NotContinuumSentence
  poset-not-continuum = Source.not-continuum-sentence refl

  boolean-not-continuum : NotContinuumSentence
  boolean-not-continuum = subst (λ φ → ⟨ BooleanModel._⊨_ [] φ ⟩♯) sentence-agreement
    (models source valid)
