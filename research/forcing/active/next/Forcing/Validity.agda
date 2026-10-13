{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Validity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.AxiomSyntax using ( Sentence )
open import Forcing.Generic 𝒮 using ( Positive; Truth; Filter )
import Forcing.FormulaCode
open import Forcing.Stable using ( map¬¬ )

open ZFStructure 𝒮 using ( S )

module AtOrder (B R z : S) where

  private module Code = Forcing.FormulaCode.Parameters 𝒮 B R z using ( module WithConstants )

  Valid : Sentence → Type (ℓ-suc ℓ)
  Valid φ = (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Code.WithConstants.Forces ⊥₀ ⊥₀-rec φ [] p ⟩♯

  valid-true : (U : S → Ω♯ (ℓ-suc ℓ)) → Filter B R z U → (φ : Sentence) {ι : ⊥₀ → S} → Valid φ
    → ⟨ Truth U (Code.WithConstants.Forces ⊥₀ ι φ []) ⟩♯
  valid-true U filter φ {ι} v = map¬¬ (λ { (p , hp) → p , hp ,
      subst (λ κ → ⟨ Code.WithConstants.Forces ⊥₀ κ φ [] p ⟩♯) (funExt λ ()) (v p (proper p hp)) }) inhabited
    where open Filter filter using ( inhabited; proper )
