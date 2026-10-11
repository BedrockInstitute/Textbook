{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BoundedRecursion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( isSheaf; ⟨_⟩♯; module Connectives )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.RecursionSyntax 𝒮
  using ( Domain; Result; Step; Graph; Check; Compatible; Operator; graphAt; graph-reading
        ; Unique; uniqueAt; unique-reading; existsAt; exists-reading; membership )
import Forcing.OrdinaryOperations
import Forcing.BoundedInduction
import Forcing.DefinableRecursion

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ)
  (D : S) (trans : ⟨ Transitive D ⟩♯)
  (φ : Formula S 3) (operator : Operator D φ) where

  private module Induction = Forcing.BoundedInduction.FromTheory 𝒮 reflect models sheafS nr using ( formula-induction )

  open Forcing.DefinableRecursion.FromTheory 𝒮 reflect realize models sheafS D membership
    (λ x hx y hy → trans x hx y hy)
    (Induction.formula-induction D trans) φ operator public
