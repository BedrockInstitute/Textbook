{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BooleanAlgebra {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

Pt : S → Type (ℓ-suc ℓ)
Pt a = Σ[ x ∶ S ] ⟨ x ∈ˢ a ⟩♯

isSetPt : (a : S) → isSet (Pt a)
isSetPt a = isSetΣSndProp isSetS (λ x → snd (fst (x ∈ˢ a)))

Pt≡ : {a : S} {u v : Pt a} → fst u ≡ fst v → u ≡ v
Pt≡ {a} = Σ≡Prop (λ x → snd (fst (x ∈ˢ a)))

infix 20 _≤ᴮ_

_≤ᴮ_ : {a : S} → Pt a → Pt a → Ω♯⁺ ℓ
u ≤ᴮ v = fst u ⊆ˢ fst v

≤ᴮ-refl : {a : S} (u : Pt a) → ⟨ u ≤ᴮ u ⟩♯
≤ᴮ-refl u x h = h

⊆ˢ-trans : {x y z : S} → ⟨ x ⊆ˢ y ⟩♯ → ⟨ y ⊆ˢ z ⟩♯ → ⟨ x ⊆ˢ z ⟩♯
⊆ˢ-trans h k w m = k w (h w m)

record Lattice (B : S) : Type (ℓ-suc ℓ) where
  field
    ⊤ᴮ ⊥ᴮ      : Pt B
    _⊓ᴮ_ _⊔ᴮ_  : Pt B → Pt B → Pt B
    ∧̃-lb₁      : (u v : Pt B) → ⟨ (u ⊓ᴮ v) ≤ᴮ u ⟩♯
    ∧̃-lb₂      : (u v : Pt B) → ⟨ (u ⊓ᴮ v) ≤ᴮ v ⟩♯
    ∧̃-glb      : (u v w : Pt B) → ⟨ w ≤ᴮ u ⟩♯ → ⟨ w ≤ᴮ v ⟩♯ → ⟨ w ≤ᴮ (u ⊓ᴮ v) ⟩♯
    ∨̃-ub₁      : (u v : Pt B) → ⟨ u ≤ᴮ (u ⊔ᴮ v) ⟩♯
    ∨̃-ub₂      : (u v : Pt B) → ⟨ v ≤ᴮ (u ⊔ᴮ v) ⟩♯
    ∨̃-lub      : (u v w : Pt B) → ⟨ u ≤ᴮ w ⟩♯ → ⟨ v ≤ᴮ w ⟩♯ → ⟨ (u ⊔ᴮ v) ≤ᴮ w ⟩♯
    ⊥-least    : (u : Pt B) → ⟨ ⊥ᴮ ≤ᴮ u ⟩♯
    ⊤-greatest : (u : Pt B) → ⟨ u ≤ᴮ ⊤ᴮ ⟩♯

  infixr 12 _⊓ᴮ_ _⊔ᴮ_

record Complement (B : S) (L : Lattice B) : Type (ℓ-suc ℓ) where
  open Lattice L
  field
    ¬ᴮ_      : Pt B → Pt B
    ¬-∧̃      : (u : Pt B) → (u ⊓ᴮ (¬ᴮ u)) ≡ ⊥ᴮ
    ¬-∨̃      : (u : Pt B) → (u ⊔ᴮ (¬ᴮ u)) ≡ ⊤ᴮ
    ∧̃-∨̃-dist : (u v w : Pt B) → (u ⊓ᴮ (v ⊔ᴮ w)) ≡ ((u ⊓ᴮ v) ⊔ᴮ (u ⊓ᴮ w))

  infix 13 ¬ᴮ_

record CodedComplete (B : S) (L : Lattice B) : Type (ℓ-suc ℓ) where
  field
    supᴮ    : (X : S) → ⟨ X ⊆ˢ B ⟩♯ → Pt B
    sup-ub  : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u : Pt B)
            → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ supᴮ X h ⟩♯
    sup-lub : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (v : Pt B)
            → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ v ⟩♯)
            → ⟨ supᴮ X h ≤ᴮ v ⟩♯
    infᴮ    : (X : S) → ⟨ X ⊆ˢ B ⟩♯ → Pt B
    inf-lb  : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (u : Pt B)
            → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ infᴮ X h ≤ᴮ u ⟩♯
    inf-glb : (X : S) (h : ⟨ X ⊆ˢ B ⟩♯) (v : Pt B)
            → ((u : Pt B) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ v ≤ᴮ u ⟩♯)
            → ⟨ v ≤ᴮ infᴮ X h ⟩♯
