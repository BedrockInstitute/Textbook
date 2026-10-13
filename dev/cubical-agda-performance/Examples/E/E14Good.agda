{-# OPTIONS --safe --cubical --guardedness #-}
-- E-14, good: the lemma takes the truncated bundle and eliminates it once, in
-- its own body; its four callers apply it.
module Examples.E.E14Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Examples.Common.Tree

Reach : Tree → Type
Reach x = ∥ Σ ℕ (λ n → x ≡ full n) ∥₁

module _ (C : Tree → Type) (isPropC : (x : Tree) → isProp (C x))
         (core : (x : Tree) (n : ℕ) → x ≡ full n → C x) where
  lemma : (x : Tree) → Reach x → C x
  lemma x = PT.rec (isPropC x) (λ w → core x (fst w) (snd w))

  call₁ : Reach (full 10) → C (full 10)
  call₁ = lemma _

  call₂ : Reach (full 11) → C (full 11)
  call₂ = lemma _

  call₃ : Reach (full 12) → C (full 12)
  call₃ = lemma _

  call₄ : Reach (full 13) → C (full 13)
  call₄ = lemma _
