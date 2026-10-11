{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Collection {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.Manipulation.Renaming using ( renameFo )
import FOL.Manipulation.Renaming

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

binaryIndex : Fin 2 → Fin 3
binaryIndex zero = zero
binaryIndex (suc zero) = suc zero

collectionSentence : ∀ {ℓc} {K : Type ℓc} → K → Formula K 2 → Formula K zero
collectionSentence A φ = (∀̇∈ (con A) (∃̇ φ)) ⇒̇
  ∃̇ (∀̇∈ (con A) (∃̇ ((var zero ∈̇ var (suc (suc zero)))
    ∧̇ renameFo binaryIndex φ)))

module WithConstants {ℓc} (K : Type ℓc) (ι : K → S) where

  open At K ι using ( _⊨_ )
  private module Renaming = FOL.Manipulation.Renaming.Sat 𝒮 ι using ( ⊨-rename )

  Total : Formula K 2 → S → Ω♯⁺ ℓ
  Total φ A = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∃̃[ y ∶ S ] ((y ∷ x ∷ []) ⊨ φ))

  Collects : Formula K 2 → S → S → Ω♯⁺ ℓ
  Collects φ A D = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃
    (∃̃[ y ∶ S ] (y ∈ˢ D) ∧̃ ((y ∷ x ∷ []) ⊨ φ))

  sentence-reading : (A : K) (φ : Formula K 2)
    → ([] ⊨ collectionSentence A φ) ≡
      (Total φ (ι A) ⇒̃ (∃̃[ D ∶ S ] Collects φ (ι A) D))
  sentence-reading A φ = cong
    (λ P → Total φ (ι A) ⇒̃ (∃̃[ D ∶ S ] ∀̃[ x ∶ S ] (x ∈ˢ ι A) ⇒̃
      (∃̃[ y ∶ S ] (y ∈ˢ D) ∧̃ P D x y)))
    (funExt (λ D → funExt (λ x → funExt (λ y →
      Renaming.⊨-rename binaryIndex φ (y ∷ x ∷ D ∷ []) (y ∷ x ∷ [])
        (λ { zero → refl ; (suc zero) → refl })))))

open WithConstants S id public using ( Total; Collects )

HasCollection : Type (ℓ-suc ℓ)
HasCollection = (A : S) (φ : Formula S 2) → ⟨ Total φ A ⟩♯
  → ⟨ ∃̃[ D ∶ S ] Collects φ A D ⟩♯
