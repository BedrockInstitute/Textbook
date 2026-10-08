{-# OPTIONS --cubical --safe --guardedness #-}
-- Null resizing alone (no Ω¬¬-resizing, no presentations) gives Separation
-- for every formula, through the resizing-free recursion of Separation0:
-- NR turns the null truth value of any formula into an Ω₀ code.
-- So the two halves of ΩResizing♯ are orthogonal lifts over T₀:
--   isEssSmall Ω₀  ⊢ Union, Power        (V1Lift.T₁)
--   NR             ⊢ full Separation     (this file)

open import Base.Prelude

module NRSeparation {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; hProp♯≡; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionalV )
open import LocallySmall {ℓ} using ( Ω₀ )
open import InternalResizing {ℓ} using ( NR )
open import Separation0 {ℓ} using ( separate; separate→; separate← )

open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_ )
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique )

realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

module _ (nr : NR) where

  -- the Ω₀ code of a sheaf truth value
  code : Ω♯ ℓ → Ω₀
  code A = nr (A .fst) (A .snd) .fst
         , λ P d f → equivFun (nr (A .fst) (A .snd) .snd)
                       (A .snd P d λ p → invEq (nr (A .fst) (A .snd) .snd) (f p))

  separationNR : (a : S) (φ : Formula S 1)
               → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
  separationNR a φ = realize _ (separate Q a)
    (λ x m → separate→ Q x a m .fst , invEq (e x) (separate→ Q x a m .snd))
    (λ x h → separate← Q x a (h .fst) (equivFun (e x) (h .snd)))
    where
    Q : S → Ω₀
    Q x = code ((x ∷ []) ⊨ φ)
    e : (x : S) → ⟨ (x ∷ []) ⊨ φ ⟩♯ ≃ ⟨ Q x ⟩♯
    e x = nr (((x ∷ []) ⊨ φ) .fst) (((x ∷ []) ⊨ φ) .snd) .snd
