{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Choice {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.AxiomSyntax public using ( nonemptyAt; disjointAt; transversalAt; choiceSentence )
open import Cubical.Foundations.Prelude using ( isPropIsContr )

open hPropView 𝒮
open At S id using ( _⊨_ )

NonemptyCells : S → hProp ℓ
NonemptyCells A = ∀[ a ∶ S ] (a ∈ˢ A) ⇒ (∃[ x ∶ S ] x ∈ˢ a)

DisjointCells : S → hProp ℓ
DisjointCells A = ∀[ a ∶ S ] (a ∈ˢ A) ⇒ (∀[ b ∶ S ] (b ∈ˢ A) ⇒
  (∀[ x ∶ S ] (x ∈ˢ a) ⇒ ((x ∈ˢ b) ⇒ (a ≈ˢ b))))

Transversal : S → S → hProp ℓ
Transversal A C = ∀[ a ∶ S ] (a ∈ˢ A) ⇒
  (∃[ x ∶ S ] ((x ∈ˢ C) ⊓ (x ∈ˢ a)) ⊓
    (∀[ y ∶ S ] ((y ∈ˢ C) ⊓ (y ∈ˢ a)) ⇒ (y ≈ˢ x)))

HasChoice : Type ℓ
HasChoice = (A : S) → ⟨ NonemptyCells A ⟩ → ⟨ DisjointCells A ⟩
  → ⟨ ∃[ C ∶ S ] Transversal A C ⟩

sentence-reading : ⟨ [] ⊨ choiceSentence ⟩ ≡ HasChoice
sentence-reading = refl

module WithEquality (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y) where

  Fiber : S → S → Type ℓ
  Fiber C a = Σ[ x ∶ S ] ⟨ (x ∈ˢ C) ⊓ (x ∈ˢ a) ⟩

  unique-intersections : (A C : S) → ⟨ Transversal A C ⟩
    → (a : S) → ⟨ a ∈ˢ A ⟩ → isContr (Fiber C a)
  unique-intersections A C transversal a ha = rec₁ isPropIsContr
    (λ { (x , member , unique) → (x , member) , λ { (y , hy) →
      Σ≡Prop (λ v → ⟨ (v ∈ˢ C) ⊓ (v ∈ˢ a) ⟩isProp)
        (sym (reflect y x (unique y hy))) } }) (transversal a ha)

  HasUniqueChoice : Type ℓ
  HasUniqueChoice = (A : S) → ⟨ NonemptyCells A ⟩ → ⟨ DisjointCells A ⟩
    → ∥ Σ[ C ∶ S ] ((a : S) → ⟨ a ∈ˢ A ⟩ → isContr (Fiber C a)) ∥₁

  unique-choice : HasChoice → HasUniqueChoice
  unique-choice choice A inhabited disjoint = map₁
    (λ { (C , transversal) → C , unique-intersections A C transversal })
    (choice A inhabited disjoint)
