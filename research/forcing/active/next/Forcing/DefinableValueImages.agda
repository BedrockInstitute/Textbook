{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.DefinableValueImages {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  reverse : Fin 3 → Term S 3
  reverse zero = var (suc (suc zero))
  reverse (suc zero) = var (suc zero)
  reverse (suc (suc zero)) = var zero

  reverse-fits : (v s t : S) → Fits reverse (t ∷ s ∷ v ∷ []) (v ∷ s ∷ t ∷ [])
  reverse-fits v s t zero = refl
  reverse-fits v s t (suc zero) = refl
  reverse-fits v s t (suc (suc zero)) = refl

_≡♯_ : S → S → Ω♯ (ℓ-suc ℓ)
x ≡♯ y = ¬¬♯ (x ≡ y)

Image : S → S → Formula S 3 → S → Ω♯ (ℓ-suc ℓ)
Image A D φ v = ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (∃̄[ t ∶ S ] (t ∈ˢ D) ∧̃ ((v ∷ s ∷ t ∷ []) ⊨ φ))

imageFormula : S → S → Formula S 3 → Formula S 1
imageFormula A D φ = ∃̇∈ (con A) (∃̇∈ (con D) (instantiate reverse φ))

imageFormula-reading : (A D : S) (φ : Formula S 3) (v : S)
  → ((v ∷ []) ⊨ imageFormula A D φ) ≡ Image A D φ v
imageFormula-reading A D φ v = cong (λ P → ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃
  (∃̄[ t ∶ S ] (t ∈ˢ D) ∧̃ P s t))
  (funExt (λ s → funExt (λ t → instantiate-reading reverse φ
    (t ∷ s ∷ v ∷ []) (v ∷ s ∷ t ∷ []) (reverse-fits v s t))))

module WithSeparation
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module AtGraph (B : S) (φ : Formula S 3)
    (bounded : (v s t : S) → ⟨ (v ∷ s ∷ t ∷ []) ⊨ φ ⟩♯ → ⟨ v ∈ˢ B ⟩♯)
    (unique : (s t : S) → isContr (Σ[ v ∶ S ] ⟨ (v ∷ s ∷ t ∷ []) ⊨ φ ⟩♯)) where

    value : S → S → S
    value s t = fst (fst (unique s t))

    value-graph : (s t : S) → ⟨ (value s t ∷ s ∷ t ∷ []) ⊨ φ ⟩♯
    value-graph s t = snd (fst (unique s t))

    value-bounded : (s t : S) → ⟨ value s t ∈ˢ B ⟩♯
    value-bounded s t = bounded (value s t) s t (value-graph s t)

    graph-reading : (v s t : S)
      → ((v ∷ s ∷ t ∷ []) ⊨ φ) ≡ (v ≡♯ value s t)
    graph-reading v s t = Ω♯≡
      (λ h → ∣ cong fst (sym (snd (unique s t) (v , h))) ∣¬¬)
      (rec¬¬ ((v ∷ s ∷ t ∷ []) ⊨ φ) λ e → subst (λ x → ⟨ (x ∷ s ∷ t ∷ []) ⊨ φ ⟩♯) (sym e) (value-graph s t))

    image : S → S → S
    image A D = ℩ (separate B (imageFormula A D φ))

    image-bounded : (A D : S) → ⟨ image A D ⊆ˢ B ⟩♯
    image-bounded A D v h = fst (subst ⟨_⟩♯
      (℩-spec (separate B (imageFormula A D φ)) v) h)

    image-reading : (A D v : S) → (v ∈ˢ image A D) ≡ Image A D φ v
    image-reading A D v = ℩-spec (separate B (imageFormula A D φ)) v
      ∙ cong ((v ∈ˢ B) ∧̃_) (imageFormula-reading A D φ v)
      ∙ Ω♯≡ snd (λ h → rec¬¬ (v ∈ˢ B)
        (λ { (s , hs , ht) → rec¬¬ (v ∈ˢ B)
          (λ { (t , ht , hφ) → bounded v s t hφ }) ht }) h , h)

    image-value-reading : (A D v : S) → (v ∈ˢ image A D)
      ≡ (∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (∃̄[ t ∶ S ] (t ∈ˢ D)
        ∧̃ (v ≡♯ value s t)))
    image-value-reading A D v = image-reading A D v ∙ cong
      (λ P → ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (∃̄[ t ∶ S ] (t ∈ˢ D) ∧̃ P s t))
      (funExt (λ s → funExt (λ t → graph-reading v s t)))

    image-in : (A D s t : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ D ⟩♯ → ⟨ value s t ∈ˢ image A D ⟩♯
    image-in A D s t hs ht = subst ⟨_⟩♯ (sym (image-value-reading A D (value s t)))
      ∣ s , hs , ∣ t , ht , ∣ refl ∣¬¬ ∣¬¬ ∣¬¬
