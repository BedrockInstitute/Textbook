{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PossibleCoverSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( unary; unary-reading; binary; binary-reading )
open import Forcing.PossibleValueSyntax 𝒮 using ( Collision; Possible; collisionAt; possibleAt )
open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

private
  i₀ i₁ i₂ i₃ i₄ i₅ i₆ i₇ : Fin 8
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))
  i₆ = suc (suc (suc (suc (suc (suc zero)))))
  i₇ = suc (suc (suc (suc (suc (suc (suc zero))))))

  collisionSchema : Formula S 8
  collisionSchema = collisionAt i₁ i₂ i₃ i₄ i₅ i₆ i₇ i₀

  possibleSchema : Formula S 8
  possibleSchema = possibleAt i₂ i₃ i₄ i₅ i₆ i₇ i₁ i₀

  coverSchema : Formula S 8
  coverSchema = ∃̇ ((var zero ∈̇ var (suc i₇)) ∧̇
    possibleAt (suc i₁) (suc i₂) (suc i₃) (suc i₄) (suc i₅) (suc i₆) (suc zero) zero)

collisionFormula : S → S → S → S → S → S → S → Formula S 1
collisionFormula B R z b f A X = unary collisionSchema (B ∷ R ∷ z ∷ b ∷ f ∷ A ∷ X ∷ [])

collision-reading : (B R z b f A X p : S)
  → ((p ∷ []) ⊨ collisionFormula B R z b f A X) ≡ Collision B R z b f A X p
collision-reading B R z b f A X p = unary-reading collisionSchema (B ∷ R ∷ z ∷ b ∷ f ∷ A ∷ X ∷ []) p

possibleFormula : S → S → S → S → S → S → Formula S 2
possibleFormula B R z b f p = binary possibleSchema (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ [])

possible-reading : (B R z b f p x y : S)
  → ((x ∷ y ∷ []) ⊨ possibleFormula B R z b f p) ≡ Possible B R z b f p y x
possible-reading B R z b f p x y = binary-reading possibleSchema (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ []) x y

coverFormula : S → S → S → S → S → S → S → Formula S 1
coverFormula B R z b f p A = unary coverSchema (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ A ∷ [])

cover-reading : (B R z b f p A y : S)
  → ((y ∷ []) ⊨ coverFormula B R z b f p A)
    ≡ (∃̃[ x ∶ S ] (x ∈ˢ A) ∧̃ Possible B R z b f p y x)
cover-reading B R z b f p A y = unary-reading coverSchema (B ∷ R ∷ z ∷ b ∷ f ∷ p ∷ A ∷ []) y
