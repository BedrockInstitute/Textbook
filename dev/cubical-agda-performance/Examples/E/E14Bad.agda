{-# OPTIONS --safe --cubical --guardedness #-}
-- E-14, bad: a lemma takes destructured parts (the index and the equation).
-- Each of its four callers holds a truncated bundle at its own concrete index
-- and destructures it before the call.
module Examples.E.E14Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Examples.Common.Tree

Reach : Tree → Type
Reach x = ∥ Σ ℕ (λ n → x ≡ full n) ∥₁

module _ (C : Tree → Type) (isPropC : (x : Tree) → isProp (C x))
         (core : (x : Tree) (n : ℕ) → x ≡ full n → C x) where
  lemma : (x : Tree) (n : ℕ) → x ≡ full n → C x
  lemma = core

  call₁ : Reach (full 10) → C (full 10)
  call₁ = PT.rec (isPropC _) (λ w → lemma _ (fst w) (snd w))

  call₂ : Reach (full 11) → C (full 11)
  call₂ = PT.rec (isPropC _) (λ w → lemma _ (fst w) (snd w))

  call₃ : Reach (full 12) → C (full 12)
  call₃ = PT.rec (isPropC _) (λ w → lemma _ (fst w) (snd w))

  call₄ : Reach (full 13) → C (full 13)
  call₄ = PT.rec (isPropC _) (λ w → lemma _ (fst w) (snd w))
