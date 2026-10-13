{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Compatibility.OrdinaryTheory {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )

open import Compatibility.CardinalSyntax 𝒮 using ( Ω; ⋀; ⋁ )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_; ¬¬♯ )
open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

iff : Ω → Ω → Ω
iff P Q = (P ⇒̃ Q) ∧̃ (Q ⇒̃ P)

iff-intro : (P Q : Ω) → (⟨ P ⟩♯ → ⟨ Q ⟩♯) → (⟨ Q ⟩♯ → ⟨ P ⟩♯) → ⟨ iff P Q ⟩♯
iff-intro P Q f g = f , g

spec-to-iff : (b : S) (Q : S → Ω) → ((x : S) → (x ∈ˢ b) ≡ Q x)
            → ⟨ ⋀ S (λ x → iff (x ∈ˢ b) (Q x)) ⟩♯
spec-to-iff b Q sp =
  λ x → iff-intro (x ∈ˢ b) (Q x)
    (λ h → subst ⟨_⟩♯ (sp x) h) (λ h → subst ⟨_⟩♯ (sym (sp x)) h)

iff-to-spec : (a b : S) → ⟨ ⋀ S (λ z → iff (z ∈ˢ a) (z ∈ˢ b)) ⟩♯
            → (z : S) → (z ∈ˢ a) ≡ (z ∈ˢ b)
iff-to-spec a b h z = Ω♯≡ (h z .fst) (h z .snd)

Extensionality : Type (ℓ-suc ℓ)
Extensionality =
  (a b : S) → ⟨ ⋀ S (λ z → iff (z ∈ˢ a) (z ∈ˢ b)) ⟩♯ → ⟨ a ≈ˢ b ⟩♯

Pairing : Type (ℓ-suc ℓ)
Pairing =
  (a b : S)
    → ⟨ ⋁ S (λ p → ⋀ S (λ x → iff (x ∈ˢ p) ((x ≈ˢ a) ∨̄ (x ≈ˢ b)))) ⟩♯

Union : Type (ℓ-suc ℓ)
Union =
  (a : S)
    → ⟨ ⋁ S (λ v → ⋀ S (λ x → iff (x ∈ˢ v)
         (⋁ S (λ y → (y ∈ˢ a) ∧̃ (x ∈ˢ y))))) ⟩♯

PowerSet : Type (ℓ-suc ℓ)
PowerSet =
  (a : S)
    → ⟨ ⋁ S (λ v → ⋀ S (λ x → iff (x ∈ˢ v)
         (⋀ S (λ y → (y ∈ˢ x) ⇒̃ (y ∈ˢ a))))) ⟩♯

Infinity : Type (ℓ-suc ℓ)
Infinity =
  ⟨ ⋁ S (λ u → (⋁ S (λ e → (e ∈ˢ u) ∧̃ (⋀ S (λ z → (z ∈ˢ e) ⇒̃ ⊥̃))))
            ∧̃ (⋀ S (λ x → (x ∈ˢ u) ⇒̃ (⋁ S (λ y → (y ∈ˢ u) ∧̃ (x ∈ˢ y)))))) ⟩♯

Separation : Type (ℓ-suc ℓ)
Separation =
  (a : S) (φ : Formula S 1)
    → ⟨ ⋁ S (λ s → ⋀ S (λ x → iff (x ∈ˢ s) ((x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) ⟩♯

Collection : Type (ℓ-suc ℓ)
Collection =
  (a : S) (φ : Formula S 2)
    → ⟨ ⋀ S (λ x → (x ∈ˢ a) ⇒̃ (⋁ S (λ y → (y ∷ x ∷ []) ⊨ φ))) ⟩♯
    → ⟨ ⋁ S (λ b → ⋀ S (λ x → (x ∈ˢ a) ⇒̃
         (⋁ S (λ y → (y ∈ˢ b) ∧̃ ((y ∷ x ∷ []) ⊨ φ))))) ⟩♯

FoundationInduction : Type (ℓ-suc ℓ)
FoundationInduction =
  (φ : Formula S 1)
    → ( (x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ (y ∷ []) ⊨ φ ⟩♯)
                  → ⟨ (x ∷ []) ⊨ φ ⟩♯ )
    → (x : S) → ⟨ (x ∷ []) ⊨ φ ⟩♯

ChoiceSet : Type (ℓ-suc ℓ)
ChoiceSet =
  (a : S)
    → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ ¬¬♯ (Σ[ y ∶ S ] ⟨ y ∈ˢ x ⟩♯) ⟩♯)
    → ((x y : S) → ⟨ x ∈ˢ a ⟩♯ → ⟨ y ∈ˢ a ⟩♯
         → ⟨ ¬¬♯ (Σ[ z ∶ S ] (⟨ z ∈ˢ x ⟩♯ × ⟨ z ∈ˢ y ⟩♯)) ⟩♯ → x ≡ y)
    → ⟨ ⋁ S (λ c → ⋀ S (λ x → (x ∈ˢ a) ⇒̃
         ( (⋁ S (λ z → (z ∈ˢ c) ∧̃ (z ∈ˢ x)))
         ∧̃ (⋀ S (λ z → ⋀ S (λ z' → (((z ∈ˢ c) ∧̃ (z ∈ˢ x)) ∧̃ ((z' ∈ˢ c) ∧̃ (z' ∈ˢ x)))
             ⇒̃ (z ≈ˢ z'))))))) ⟩♯

record OrdinaryZF : Type (ℓ-suc ℓ) where
  field
    extensional    : Extensionality
    hasPair        : Pairing
    hasUnion       : Union
    hasPower       : PowerSet
    hasInfinity    : Infinity
    hasSeparation  : Separation
    hasReplacement : Collection
    foundation     : FoundationInduction

record OrdinaryZFC : Type (ℓ-suc ℓ) where
  field
    zf : OrdinaryZF
  open OrdinaryZF zf public
  field
    hasChoice : ChoiceSet
