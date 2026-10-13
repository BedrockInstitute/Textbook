{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Choice {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; sepSheaf; extract; ⟨_⟩♯; rec♯ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.AxiomSyntax public using ( nonemptyAt; disjointAt; transversalAt; choiceSentence )
open import Forcing.Extraction 𝒮 using ( extracts )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

NonemptyCells : S → Ω♯ (ℓ-suc ℓ)
NonemptyCells A = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃ (∃̄[ x ∶ S ] x ∈ˢ a)

DisjointCells : S → Ω♯ (ℓ-suc ℓ)
DisjointCells A = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃ (∀̃[ b ∶ S ] (b ∈ˢ A) ⇒̃
  (∀̃[ x ∶ S ] (x ∈ˢ a) ⇒̃ ((x ∈ˢ b) ⇒̃ (a ≈ˢ b))))

Transversal : S → S → Ω♯ (ℓ-suc ℓ)
Transversal A C = ∀̃[ a ∶ S ] (a ∈ˢ A) ⇒̃
  (∃̄[ x ∶ S ] ((x ∈ˢ C) ∧̃ (x ∈ˢ a)) ∧̃
    (∀̃[ y ∶ S ] ((y ∈ˢ C) ∧̃ (y ∈ˢ a)) ⇒̃ (y ≈ˢ x)))

HasChoice : Type (ℓ-suc ℓ)
HasChoice = (A : S) → ⟨ NonemptyCells A ⟩♯ → ⟨ DisjointCells A ⟩♯
  → ⟨ ∃̄[ C ∶ S ] Transversal A C ⟩♯

sentence-reading : ⟨ [] ⊨ choiceSentence ⟩♯ ≡ HasChoice
sentence-reading = refl

module WithEquality (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) (describes : isSheaf (ℓ-suc ℓ) S) where

  Fiber : S → S → Type (ℓ-suc ℓ)
  Fiber C a = Σ[ x ∶ S ] ⟨ (x ∈ˢ C) ∧̃ (x ∈ˢ a) ⟩♯

  opaque
    unique-intersections : (A C : S) → ⟨ Transversal A C ⟩♯
      → (a : S) → ⟨ a ∈ˢ A ⟩♯ → isContr (Fiber C a)
    unique-intersections A C transversal a ha = center , same center
      where
      same : (u v : Fiber C a) → u ≡ v
      same (x , hx) (y , hy) = Σ≡Prop (λ v → ⟨ ((v ∈ˢ C) ∧̃ (v ∈ˢ a)) .fst ⟩isProp)
        (rec♯ ((x ≡ y) , isSetS x y) (λ P d f → sepSheaf describes P d x y f)
          (λ { (z , _ , unique) → reflect x z (unique x hx) ∙ sym (reflect y z (unique y hy)) })
          (transversal a ha))

      center : Fiber C a
      center = extracts describes (λ x → (x ∈ˢ C) ∧̃ (x ∈ˢ a))
        (λ x y hx hy → cong fst (same (x , hx) (y , hy)))
        (map¬¬ (λ { (x , member , _) → x , member }) (transversal a ha))

  HasUniqueChoice : Type (ℓ-suc ℓ)
  HasUniqueChoice = (A : S) → ⟨ NonemptyCells A ⟩♯ → ⟨ DisjointCells A ⟩♯
    → ⟨ ¬¬♯ (Σ[ C ∶ S ] ((a : S) → ⟨ a ∈ˢ A ⟩♯ → isContr (Fiber C a))) ⟩♯

  unique-choice : HasChoice → HasUniqueChoice
  unique-choice choice A inhabited disjoint = map¬¬
    (λ { (C , transversal) → C , unique-intersections A C transversal })
    (choice A inhabited disjoint)
