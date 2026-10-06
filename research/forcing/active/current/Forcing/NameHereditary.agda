{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameHereditary {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.Names 𝒮 using ( Name; SupportEntry )
open import Forcing.NameWeights 𝒮 using ( Child )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.Names
import Forcing.OrdinaryOperations
import Forcing.NameFamilies
import Forcing.NameWeights
import Forcing.NameConstruction

open hPropView 𝒮

Shape : S → S → hProp ℓ
Shape B t = ∀[ q ∶ S ] (q ∈ˢ t) ⇒ (∃[ a ∶ S ] ∃[ b ∶ S ] KPair q a b ⊓ (b ∈ˢ B))

Hereditary : S → S → hProp ℓ
Hereditary B t = Shape B t ⊓ (∀[ a ∶ S ] Child t a ⇒ Name B a)

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( name-entry )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )
  private module Weights = Forcing.NameWeights.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasSeparation Sets.hasUnion using ( children; children-reading; entry-child )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( name-bounded )

  abstract
    name-shape : (B t : S) → ⟨ Name B t ⟩ → ⟨ Shape B t ⟩
    name-shape B t name q hq = rec₁ ⟨ ∃[ a ∶ S ] ∃[ b ∶ S ] KPair q a b ⊓ (b ∈ˢ B) ⟩isProp
      (λ { (A , ht , supported) → map₁ (λ { (a , values) → a ,
        map₁ (λ { (b , pair , ha , hb) → b , pair , hb }) values }) (supported t ht q hq) }) name

    child-is-name : (B t a : S) → ⟨ Name B t ⟩ → ⟨ Child t a ⟩ → ⟨ Name B a ⟩
    child-is-name B t a name = rec₁ ⟨ Name B a ⟩isProp
      (λ { (b , entry) → fst (Names.name-entry B t a b name entry) })

    name-intro : (B t : S) → ⟨ Shape B t ⟩
      → ((a : S) → ⟨ Child t a ⟩ → ⟨ Name B a ⟩) → ⟨ Name B t ⟩
    name-intro B t shape children = rec₁ ⟨ Name B t ⟩isProp
      (λ { (A , bounded , supported) → Construction.name-bounded A B t supported
        (λ q hq → rec₁ ⟨ Product A B q ⟩isProp
          (λ { (a , values) → rec₁ ⟨ Product A B q ⟩isProp
            (λ { (b , pair , hb) → ∣ a ,
              bounded a (Weights.entry-child t a b ∣ q , hq , pair ∣₁) , ∣ b , hb , pair ∣₁ ∣₁ }) values })
          (shape q hq)) })
      (Families.family-support B (Weights.children t)
        (λ a ha → children a (subst ⟨_⟩ (Weights.children-reading t a) ha)))

    unfold : (B t : S) → Name B t ≡ Hereditary B t
    unfold B t = ⇔toPath
      (λ name → name-shape B t name , λ a → child-is-name B t a name)
      (λ { (shape , children) → name-intro B t shape children })
