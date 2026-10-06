{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.PossibleValueTruth {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckRecursion
import Forcing.CheckForcing
import Forcing.GroundEmbedding
import Forcing.Coding
import Forcing.PairProperties

open hPropView 𝒮

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models lem using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize Sets.extensional Induction.membership-induction using ( module WithOperations )
  private module RawChecks = Recursion.WithOperations Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Sets.hasCollection using ( name )
  private module Checks = Forcing.CheckForcing.FromTheory 𝒮 reflect realize models lem using ( checked )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 reflect realize Sets.hasPair using ( ordered; ordered-pair )
  private module Embeddings = Forcing.GroundEmbedding.FromTheory 𝒮 reflect realize models lem using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    private module Maps = Embeddings.AtGeneric lem B R z order U generic using ( module AtBase; module Extension )
    module Extension = Maps.Extension using ( Carrier; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; membership; representative; structure; value; value-membership )
    private module Codes = Forcing.Coding Extension.structure using ( Entry )
    private module Unique = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality Extension.structure (λ x y equal → equal) (λ x y equal → equal) Extension.hasPair (λ {x} {y} → Extension.extensional x y) using ( kpair-unique )
    open Generic generic using ( proper )

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      module Ground = Maps.AtBase b hb
      open Ground using ( embed; checked-value )

      entry-reading : (f : Extension.ValidName) (x y : S)
        → (∃[ p ∶ S ] U p ⊓ Value B R z b (fst f) p x y)
          ≡ Codes.Entry (embed x) (embed y) (Extension.value f)
      entry-reading f x y = ⇔toPath forward backward
        where
        target : hProp ℓ
        target = Codes.Entry (embed x) (embed y) (Extension.value f)

        source : hProp ℓ
        source = ∃[ p ∶ S ] U p ⊓ Value B R z b (fst f) p x y

        forward : ⟨ source ⟩ → ⟨ target ⟩
        forward = rec₁ ⟨ target ⟩isProp (λ { (p , hp , values) → rec₁ ⟨ target ⟩isProp
          (λ { (a , names) → rec₁ ⟨ target ⟩isProp
            (λ { (s , pair , checked , forced) →
              let valid : Extension.ValidName
                  valid = s , RawChecks.name B b a s (fst (proper b hb)) checked
                  member = subst ⟨_⟩ (sym (Extension.value-membership valid f)) ∣ p , hp , forced ∣₁
              in ∣ embed a , subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩)
                   (Ground.value-reading a valid checked) member , Ground.image-kpair a x y pair ∣₁ }) names }) values })

        backward : ⟨ target ⟩ → ⟨ source ⟩
        backward = rec₁ ⟨ source ⟩isProp (λ { (v , member , pair) →
          let a = Pairing.ordered x y
              old-pair = Pairing.ordered-pair x y
              checked = Checks.checked b a
              name = Ground.checkName a
              same = Unique.kpair-unique v (embed a) (embed x) (embed y)
                pair (Ground.image-kpair a x y old-pair)
              at-name = subst (λ w → ⟨ Extension.membership w (Extension.value f) ⟩)
                (same ∙ sym (Ground.value-reading a name checked)) member
          in map₁ (λ { (p , hp , forced) → p , hp , ∣ a , ∣ fst name , old-pair , checked , forced ∣₁ ∣₁ })
            (subst ⟨_⟩ (Extension.value-membership name f) at-name) })

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
