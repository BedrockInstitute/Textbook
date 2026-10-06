{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NamePredicateAlignment {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Cubical.Induction.WellFounded using ( WellFounded )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.NameWeights 𝒮 using ( Child )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.NameHereditary
import Compatibility.NameRecursion

open hPropView 𝒮

module FromZFC (model : OrdinaryZFC) (accessible : WellFounded _∈ᵗ_) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair )
  private module Pairing = Forcing.PairProperties.WithEquality.WithPairing 𝒮 equality-reflects equality-realizes Sets.hasPair using ( ordered; ordered-pair; unordered; unordered-spec; module WithExtensionality )
  private module Native = Forcing.NameHereditary.FromZFC 𝒮 model using ( child-is-name; name-intro; name-shape )

  module OnWeights (W : S) (pairOf : S → S → S)
    (pairOf-spec : (a b x : S) → (x ∈ˢ pairOf a b) ≡ ((x ≈ˢ a) ⊔ (x ≈ˢ b))) where

    module Old = Compatibility.NameRecursion.WithPairing 𝒮 pairOf pairOf-spec equality-realizes accessible W using ( Child; IsName; Shape; child-is-name; entry; name-intro; name-shape; module RawRec )

    abstract
      pair-agreement : (a b : S) → pairOf a b ≡ Pairing.unordered a b
      pair-agreement a b = Sets.extensional (λ x → pairOf-spec a b x ∙ sym (Pairing.unordered-spec a b x))

      ordered-agreement : (a b : S) → Old.entry a b ≡ Pairing.ordered a b
      ordered-agreement a b = pair-agreement (pairOf a a) (pairOf a b)
        ∙ cong₂ Pairing.unordered (pair-agreement a a) (pair-agreement a b)

      entry-agreement : (a b t : S) → (Old.entry a b ∈ˢ t) ≡ Entry a b t
      entry-agreement a b t = ⇔toPath
        (λ member → ∣ Old.entry a b , member , subst (λ q → ⟨ KPair q a b ⟩) (sym (ordered-agreement a b)) (Pairing.ordered-pair a b) ∣₁)
        (rec₁ ⟨ Old.entry a b ∈ˢ t ⟩isProp
          (λ { (q , hq , pair) → subst (λ z → ⟨ z ∈ˢ t ⟩) (Pairing.WithExtensionality.ordered-unique Sets.extensional q a b pair ∙ sym (ordered-agreement a b)) hq }))

      child-agreement : (a t : S) → (Old.Child a t , squash₁) ≡ Child t a
      child-agreement a t = ⇔toPath
        (map₁ (λ { (b , member) → b , subst ⟨_⟩ (entry-agreement a b t) member }))
        (map₁ (λ { (b , entry) → b , subst ⟨_⟩ (sym (entry-agreement a b t)) entry }))

      shape-agreement : (t : S) → Old.Shape t ≡ Forcing.NameHereditary.Shape 𝒮 W t
      shape-agreement t = ⇔toPath
        (λ shape q hq → map₁ (λ { (a , b , same , hb) → a , ∣ b ,
          subst (λ z → ⟨ KPair z a b ⟩) (sym (same ∙ ordered-agreement a b)) (Pairing.ordered-pair a b) , hb ∣₁ }) (shape q hq))
        (λ shape q hq → rec₁ squash₁ (λ { (a , values) → map₁
          (λ { (b , pair , hb) → a , b , Pairing.WithExtensionality.ordered-unique Sets.extensional q a b pair ∙ sym (ordered-agreement a b) , hb }) values }) (shape q hq))

      name-agreement : (t : S) → Old.IsName t ≡ Name W t
      name-agreement = Old.RawRec.result (λ t → Old.IsName t ≡ Name W t) step
        where
        step : (t : S) → ((a : S) → Old.Child a t → Old.IsName a ≡ Name W a)
          → Old.IsName t ≡ Name W t
        step t below = ⇔toPath
          (λ old → Native.name-intro W t (subst ⟨_⟩ (shape-agreement t) (Old.name-shape t old))
            (λ a child →
              let edge = subst ⟨_⟩ (sym (child-agreement a t)) child
              in subst ⟨_⟩ (below a edge) (Old.child-is-name t old a edge)))
          (λ native → Old.name-intro t (subst ⟨_⟩ (sym (shape-agreement t)) (Native.name-shape W t native))
            (λ a edge → subst ⟨_⟩ (sym (below a edge))
              (Native.child-is-name W t a native (subst ⟨_⟩ (child-agreement a t) edge))))

  module OnCanonicalWeights (W : S) = OnWeights W Pairing.unordered Pairing.unordered-spec
