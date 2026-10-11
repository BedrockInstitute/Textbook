{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ExtensionModel {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; ⊥̇ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( Sentence; ZFAxiom; ZFCAxiom; zfSentence; choiceSentence )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.Point 𝒮 using ( Point; mkPoint )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder )
open import Forcing.SheafQuotient using ( isSheaf/♯ )
import FOL.Semantics
import FOL.ZFModel
import Forcing.AxiomSyntax
import Forcing.Truth
import Forcing.Validity
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.Foundation
import Forcing.Choice
import Forcing.ExtensionalityForcing
import Forcing.EmptyForcing
import Forcing.PairingForcing
import Forcing.UnionForcing
import Forcing.PowerForcing
import Forcing.InfinityForcing
import Forcing.FoundationForcing
import Forcing.SeparationSchema
import Forcing.CollectionSchema
import Forcing.ReplacementSchema
import Forcing.ChoiceSchema
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )
private module Axiom = Forcing.AxiomSyntax using ( choice; collection; empty; extensionality; foundation; infinity; pairing; power; replacement; separation; union; zf )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (ground-extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) (sheafS : isSheaf ℓ S) where

  private
    module Truths = Forcing.Truth.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )
    module Extensionality = Forcing.ExtensionalityForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Empties = Forcing.EmptyForcing.WithOperations 𝒮 reflect realize pairing unite using ( module AtOrder )
    module Pairs = Forcing.PairingForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Unions = Forcing.UnionForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Powers = Forcing.PowerForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Infinities = Forcing.InfinityForcing.WithOperations 𝒮 reflect realize ground-extensional pairing separate unite power induction collect infinity sheafS using ( module AtOrder )
    module Foundations = Forcing.FoundationForcing.WithOperations 𝒮 reflect realize pairing separate unite power induction using ( module AtOrder )
    module Separations = Forcing.SeparationSchema.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
    module Collections = Forcing.CollectionSchema.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )
    module Replacements = Forcing.ReplacementSchema.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )

  module AtGeneric (nr : NullResizing ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    module Extension = Truths.AtGeneric nr B R z order U generic
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; names; values; EnvVal; env-cons
            ; env-values; lift-environment; names-vec; lift-formula; literal-truth; module WithConstants )
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; names; values; EnvVal; env-cons
            ; env-values; lift-environment; names-vec; lift-formula; literal-truth )
    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) = Extension.WithConstants K ν
      using ( module Compiled; module Model; termName; agree; gt-truth; forcing-truth; canonical-truth )
    module Theory = Forcing.OrdinaryTheory structure using ( ModelsZF; ModelsZFC; OrdinaryZFC )
    module Pure = FOL.Semantics.At structure (sheafTruth _) ⊥₀ (⊥₀-rec {A = Carrier}) using ( _⊨_ )
    module V = Forcing.Validity.AtOrder 𝒮 B R z using ( Valid; valid-true )

    sheafQ : isSheaf ℓ Carrier
    sheafQ = isSheaf/♯

    private
      module Sentences = Extension.WithConstants ⊥₀ ⊥₀-rec using ( forcing-truth )

      e : S
      e = ℩ (separate B ⊥̇)

      e-empty : (q : S) → ⟨ q ∈ˢ e ⟩♯ → ⟨ ⊥̃ ⟩♯
      e-empty q member = snd (subst ⟨_⟩♯ (℩-spec (separate B ⊥̇) q) member)

    GT-⊤ : (φ : Sentence) → V.Valid φ → ⟨ Pure._⊨_ [] φ ⟩♯
    GT-⊤ φ v = subst ⟨_⟩♯ (Sentences.forcing-truth φ [] [] (λ ()) ∙ cong (λ κ → FOL.Semantics.At._⊨_ structure (sheafTruth _) ⊥₀ κ [] φ) (funExt λ ()))
      (V.valid-true (mkPoint U generic) φ v)

    abstract
      valid : (axiom : ZFAxiom) → V.Valid (zfSentence axiom)
      valid Axiom.extensionality = Extensionality.AtOrder.extensionality-forcing B R z order
      valid Axiom.empty = Empties.AtOrder.empty-sentence-forcing B R z order e e-empty
      valid Axiom.pairing = Pairs.AtOrder.pairing-forcing B R z order nr
      valid Axiom.union = Unions.AtOrder.union-forcing B R z order nr
      valid Axiom.power p _ = Powers.AtOrder.power-forcing B R z order p
      valid Axiom.infinity p _ = Infinities.AtOrder.infinity-forcing B R z order nr p
      valid Axiom.foundation = Foundations.AtOrder.foundation-forcing nr B R z order
      valid (Axiom.separation n φ) p _ = Separations.AtOrder.Pure.separation-schema-forcing B R z order φ p
      valid (Axiom.collection n φ) p _ = Collections.AtOrder.Pure.collection-schema-forcing B R z order nr φ p
      valid (Axiom.replacement n φ) p _ = Replacements.AtOrder.Pure.replacement-schema-forcing B R z order nr φ p

      modelsZF : Theory.ModelsZF
      modelsZF axiom = GT-⊤ (zfSentence axiom) (valid axiom)

    private module Operations = Forcing.OrdinaryOperations.FromTheory structure (λ x y equal → equal) modelsZF sheafQ using ( hasEmpty; hasPair; hasUnion; hasPower; hasSeparation; hasReplacement; hasCollection; hasInfinity; hasFoundation )
    open Operations public
      using ( hasEmpty; hasPair; hasUnion; hasPower; hasSeparation; hasReplacement; hasCollection; hasInfinity; hasFoundation )

    FoundationWitness : Carrier → Carrier → Ω♯⁺ ℓ
    FoundationWitness = Forcing.Foundation.Minimum structure

    module WithChoice (well-order : HasWellOrder) where

      private
        module Choices = Forcing.ChoiceSchema.WithOperations 𝒮 reflect realize pairing separate unite power well-order using ( module AtOrder )
        module Choice = Forcing.Choice structure using ( HasChoice; module WithEquality )
        module UniqueChoice = Choice.WithEquality (λ x y equal → equal) sheafQ using ( HasUniqueChoice; unique-choice )

      abstract
        modelsZFC : Theory.ModelsZFC
        modelsZFC (Axiom.zf axiom) = modelsZF axiom
        modelsZFC Axiom.choice = GT-⊤ choiceSentence λ p _ → Choices.AtOrder.WithConstants.choice-forcing B R z order ⊥₀ ⊥₀-rec ⊥₀-elim nr p

      hasChoice : Choice.HasChoice
      hasChoice = modelsZFC Axiom.choice

      hasUniqueChoice : UniqueChoice.HasUniqueChoice
      hasUniqueChoice = UniqueChoice.unique-choice hasChoice

      ordinaryZFC : Theory.OrdinaryZFC
      ordinaryZFC = record
        { point = FOL.ZFModel.℩ structure hasEmpty
        ; equality-reflects = λ x y equal → equal
        ; equality-realizes = λ x y equal → equal
        ; axioms = modelsZFC
        }

  module AtPoint (nr : NullResizing ℓ) (B R z : S) (order : ConditionOrder B R z) (π : Point B R z) =
    AtGeneric nr B R z order (Point.U π) (Point.generic π)
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; names; values; EnvVal; env-cons
            ; env-values; lift-environment; names-vec; lift-formula; literal-truth; module WithConstants
            ; module Theory; sheafQ; GT-⊤; modelsZF; hasEmpty; hasPair; hasUnion; hasPower; hasSeparation
            ; hasReplacement; hasCollection; hasInfinity; hasFoundation; FoundationWitness; module WithChoice )
