{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenNotCH {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; ∣_∣♯; module Connectives )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( Generic )
import FOL.Semantics
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryHartogs
import Forcing.CohenFamily
import Forcing.CohenCCC
import Forcing.CCCCardinals
import Forcing.HartogsSyntax
import Forcing.FunctionSyntax
import Forcing.Continuum
import Forcing.OrdinarySemanticInvariants

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model sheafS using ( natural-unique; omega-natural; ω )
  module Hartogs = Forcing.OrdinaryHartogs.FromZFC 𝒮 model sheafS nr using ( hartogs; hartogs-law; hartogs-unique )
  private module Families = Forcing.CohenFamily.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )
  private module Chain = Forcing.CohenCCC.FromZFC 𝒮 model sheafS nr using ( module OnCardinal )
  private module Cardinals = Forcing.CCCCardinals.FromZFC 𝒮 model sheafS nr using ( module AtGeneric )

  first-hartogs : S
  first-hartogs = Hartogs.hartogs Naturals.ω

  second-hartogs : S
  second-hartogs = Hartogs.hartogs first-hartogs

  module OnCardinal (κ : S) where

    private module FamilyCardinal = Families.OnCardinal κ using ( module AtGeneric; module Cohen )
    module Cohen = FamilyCardinal.Cohen

    module AtGeneric (U : S → Ω♯⁺ ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      module Family = FamilyCardinal.AtGeneric U generic using ( base-generic; embedded-omega-natural; generic-function; ground-membership; injection; power-law; module Choice; module Extension; module Family; module Function; module Ground )
      module Extension = Family.Extension using ( sheafQ; Carrier; ValidName; membership; representative; structure; value; value-membership )
      module Ground = Family.Ground
      private module Preservation = Cardinals.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase; module Extension )
      private module Bounds = Preservation.AtBase Cohen.base Family.base-generic using ( preserves-first-hartogs; preserves-second-hartogs )
      private module Invariants = Forcing.OrdinarySemanticInvariants Preservation.Extension.structure Extension.structure (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (λ _ _ → refl) (λ _ _ → refl) using ( hartogs )
      private module TargetHartogs = Forcing.OrdinaryHartogs.FromZFC Extension.structure Family.Choice.ordinaryZFC Extension.sheafQ nr using ( not-injection )
      private module TargetContinuum = Forcing.Continuum.FromZFC Extension.structure Family.Choice.ordinaryZFC Extension.sheafQ nr using ( not-continuum; not-continuum-sentence )
      private module Functions = Forcing.FunctionSyntax Extension.structure using ( CardinalLE )
      private module Semantics = FOL.Semantics.At Extension.structure (sheafTruth _) ⊥₀ ⊥₀-rec using ( _⊨_ )
      open Ground using ( embed )

      EmbeddedFirstHartogs EmbeddedSecondHartogs SecondNotFirst NotContinuumSentence : Type (ℓ-suc ℓ)
      EmbeddedFirstHartogs = ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure
        (embed first-hartogs) (embed Naturals.ω) ⟩♯
      EmbeddedSecondHartogs = ⟨ Forcing.HartogsSyntax.Hartogs Extension.structure
        (embed second-hartogs) (embed first-hartogs) ⟩♯
      SecondNotFirst = ⟨ Functions.CardinalLE (embed second-hartogs) (embed first-hartogs) ⇒̃ ⊥̃ ⟩♯
      NotContinuumSentence = ⟨ Semantics._⊨_ [] (Forcing.Continuum.notContinuumSentence Extension.structure) ⟩♯

      embedded-first-hartogs : EmbeddedFirstHartogs
      embedded-first-hartogs = subst ⟨_⟩♯ (Invariants.hartogs (embed first-hartogs) (embed Naturals.ω))
        (Bounds.preserves-first-hartogs Naturals.ω Naturals.omega-natural
          (Chain.OnCardinal.countable-chain-condition κ))

      embedded-second-hartogs : EmbeddedSecondHartogs
      embedded-second-hartogs = subst ⟨_⟩♯ (Invariants.hartogs (embed second-hartogs) (embed first-hartogs))
        (Bounds.preserves-second-hartogs Naturals.ω Naturals.omega-natural
          (Chain.OnCardinal.countable-chain-condition κ))

      second-not-first : SecondNotFirst
      second-not-first = TargetHartogs.not-injection (embed second-hartogs) (embed first-hartogs)
        embedded-second-hartogs

      NotContinuum : Type (ℓ-suc ℓ)
      NotContinuum = ⟨ Forcing.Continuum.Continuum Extension.structure ⇒̃ ⊥̃ ⟩♯

      not-continuum : κ ≡ second-hartogs → NotContinuum
      not-continuum same = TargetContinuum.not-continuum
        (embed Naturals.ω) Family.Family.power (embed first-hartogs) (embed second-hartogs)
        Family.embedded-omega-natural Family.power-law embedded-first-hartogs
        (subst (λ A → ⟨ Functions.CardinalLE (embed A) Family.Family.power ⟩♯) same
          ∣ Family.Family.graph , Family.injection ∣♯)
        second-not-first

      not-continuum-sentence : κ ≡ second-hartogs → NotContinuumSentence
      not-continuum-sentence same = TargetContinuum.not-continuum-sentence
        (embed Naturals.ω) Family.Family.power (embed first-hartogs) (embed second-hartogs)
        Family.embedded-omega-natural Family.power-law embedded-first-hartogs
        (subst (λ A → ⟨ Functions.CardinalLE (embed A) Family.Family.power ⟩♯) same
          ∣ Family.Family.graph , Family.injection ∣♯)
        second-not-first

  module OnSecondHartogs where

    module Cohen = OnCardinal.Cohen second-hartogs

    module AtGeneric (U : S → Ω♯⁺ ℓ)
      (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      open OnCardinal.AtGeneric second-hartogs U generic public
        using ( module Family; module Extension; module Ground; embedded-first-hartogs; embedded-second-hartogs; second-not-first )

      NotContinuumSentence : Type (ℓ-suc ℓ)
      NotContinuumSentence = OnCardinal.AtGeneric.NotContinuumSentence second-hartogs U generic

      not-continuum-sentence : NotContinuumSentence
      not-continuum-sentence = OnCardinal.AtGeneric.not-continuum-sentence second-hartogs U generic refl
