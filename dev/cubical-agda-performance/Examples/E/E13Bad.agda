{-# OPTIONS --safe --cubical --guardedness #-}
-- E-13, bad: the supplier's hypothesis takes the untruncated witness, so every
-- consumer that holds only the truncated existence eliminates it before it can
-- use the hypothesis. The conclusion is a proposition that ignores the
-- witness.
module Examples.E.E13Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Examples.Common.Tree

module _ (x : Tree) (C : Type) (isPropC : isProp C)
         (step : (n : ℕ) → x ≡ full n → C) where
  Reach : Type
  Reach = ∥ Σ ℕ (λ n → x ≡ full n) ∥₁

  use₁ use₂ use₃ use₄ use₅ use₆ : Reach → C
  use₁ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
  use₂ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
  use₃ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
  use₄ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
  use₅ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
  use₆ h = PT.rec isPropC (λ w → step (fst w) (snd w)) h
