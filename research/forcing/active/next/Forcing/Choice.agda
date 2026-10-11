{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Choice {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; extract; ⟨_⟩♯; ∥_∥♯[_]; rec♯; map♯; module Connectives )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.AxiomSyntax public using ( nonemptyAt; disjointAt; transversalAt; choiceSentence )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

NonemptyCells : S → Ω♯⁺ ℓ
NonemptyCells A = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃ (∃̃[ x ∶ S ] x ∈ˢ a)

DisjointCells : S → Ω♯⁺ ℓ
DisjointCells A = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃ (∀̃[ b ∶ S ] (b ∈ˢ A) ⇒̃
  (∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ ((x ∈ˢ b) ⇒̃ (a ≈ˢ b))))

Transversal : S → S → Ω♯⁺ ℓ
Transversal A C = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃
  (∃̃[ x ∶ S ] ((x ∈ˢ C) ∧̃ (x ∈ˢ a)) ∧̃
    (∀̃[ y ∶ S ] ((y ∈ˢ C) ∧̃ (y ∈ˢ a)) ⇒̃ (y ≈ˢ x)))

HasChoice : Type (ℓ-suc ℓ)
HasChoice = (A : S) → ⟨ NonemptyCells A ⟩♯ → ⟨ DisjointCells A ⟩♯
  → ⟨ ∃̃[ C ∶ S ] Transversal A C ⟩♯

sentence-reading : ⟨ [] ⊨ choiceSentence ⟩♯ ≡ HasChoice
sentence-reading = refl

module WithEquality (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) (sheafS : isSheaf ℓ S) where

  Fiber : S → S → Type (ℓ-suc ℓ)
  Fiber C a = Σ[ x ∶ S ] ⟨ (x ∈ˢ C) ∧̃ (x ∈ˢ a) ⟩♯

  opaque
    unique-intersections : (A C : S) → ⟨ Transversal A C ⟩♯
      → (a : S) → ⟨ a ∈ˢ A ⟩♯ → isContr (Fiber C a)
    unique-intersections A C transversal a ha = center , same center
      where
      same : (u v : Fiber C a) → u ≡ v
      same (x , hx) (y , hy) = Σ≡Prop (λ v → ⟨ ((v ∈ˢ C) ∧̃ (v ∈ˢ a)) .fst ⟩isProp)
        (rec♯ ((x ≡ y) , isSetS x y) (λ P d f → sepSheaf sheafS P d x y f)
          (λ { (z , _ , unique) → reflect x z (unique x hx) ∙ sym (reflect y z (unique y hy)) })
          (transversal a ha))

      center : Fiber C a
      center = extract sheafS (λ x → ((x ∈ˢ C) ∧̃ (x ∈ˢ a)) .fst) (λ x → ((x ∈ˢ C) ∧̃ (x ∈ˢ a)) .snd)
        (λ x y hx hy → cong fst (same (x , hx) (y , hy)))
        (map♯ (λ { (x , member , _) → x , member }) (transversal a ha))

  HasUniqueChoice : Type (ℓ-suc ℓ)
  HasUniqueChoice = (A : S) → ⟨ NonemptyCells A ⟩♯ → ⟨ DisjointCells A ⟩♯
    → ∥ Σ[ C ∶ S ] ((a : S) → ⟨ a ∈ˢ A ⟩♯ → isContr (Fiber C a)) ∥♯[ ℓ ]

  unique-choice : HasChoice → HasUniqueChoice
  unique-choice choice A inhabited disjoint = map♯
    (λ { (C , transversal) → C , unique-intersections A C transversal })
    (choice A inhabited disjoint)
