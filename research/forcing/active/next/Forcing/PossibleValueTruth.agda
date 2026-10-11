{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PossibleValueTruth {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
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

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models sheafS using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models sheafS nr using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize Sets.extensional Induction.membership-induction using ( module WithOperations )
  private module RawChecks = Recursion.WithOperations Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Sets.hasCollection using ( name )
  private module Checks = Forcing.CheckForcing.FromTheory 𝒮 reflect realize models sheafS nr using ( checked )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 reflect realize Sets.hasPair using ( ordered; ordered-pair )
  private module Embeddings = Forcing.GroundEmbedding.FromTheory 𝒮 reflect realize models sheafS nr using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    private module Maps = Embeddings.AtGeneric nr B R z order U generic using ( member-at; member-witness; module AtBase; module Extension )
    module Extension = Maps.Extension using ( sheafQ; Carrier; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion; membership; representative; structure; value; value-membership )
    private module Codes = Forcing.Coding Extension.structure using ( Entry )
    private module Unique = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality Extension.structure (λ x y equal → equal) (λ x y equal → equal) Extension.hasPair (λ {x} {y} → Extension.extensional x y) using ( kpair-unique )
    open Generic generic using ( proper )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = Maps.AtBase b hb
      open Ground using ( embed; checked-value )

      entry-reading : (f : Extension.ValidName) (x y : S)
        → (∃̃[ p ∶ S ] U p ∧̃ Value B R z b (fst f) p x y)
          ≡ Codes.Entry (embed x) (embed y) (Extension.value f)
      entry-reading f x y = Ω♯⁺≡ forward backward
        where
        target : Ω♯⁺ ℓ
        target = Codes.Entry (embed x) (embed y) (Extension.value f)

        source : Ω♯⁺ ℓ
        source = ∃̃[ p ∶ S ] U p ∧̃ Value B R z b (fst f) p x y

        forward : ⟨ source ⟩♯ → ⟨ target ⟩♯
        forward = recΩ target (λ { (p , hp , values) → recΩ target
          (λ { (a , names) → recΩ target
            (λ { (s , pair , checked , forced) →
              let valid : Extension.ValidName
                  valid = s , RawChecks.name B b a s (fst (proper b hb)) checked
                  member = Maps.member-at valid f p hp forced
              in ∣ embed a , subst (λ v → ⟨ Extension.membership v (Extension.value f) ⟩♯)
                   (Ground.value-reading a valid checked) member , Ground.image-kpair a x y pair ∣♯ }) names }) values })

        backward : ⟨ target ⟩♯ → ⟨ source ⟩♯
        backward = recΩ source (λ { (v , member , pair) →
          let a = Pairing.ordered x y
              old-pair = Pairing.ordered-pair x y
              checked = Checks.checked b a
              name = Ground.checkName a
              same = Unique.kpair-unique v (embed a) (embed x) (embed y)
                pair (Ground.image-kpair a x y old-pair)
              at-name = subst (λ w → ⟨ Extension.membership w (Extension.value f) ⟩♯)
                (same ∙ sym (Ground.value-reading a name checked)) member
          in Maps.member-witness name f source at-name
            (λ p hp forced → ∣ p , hp , ∣ a , ∣ fst name , old-pair , checked , forced ∣♯ ∣♯ ∣♯) })

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
