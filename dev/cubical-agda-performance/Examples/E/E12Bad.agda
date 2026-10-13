{-# OPTIONS --safe --cubical --guardedness #-}
-- E-12, bad: a truncation is eliminated by pattern matching, and its payload
-- type has a huge normal form: deciding `Even` of the leaf count of the
-- concrete tree `full size` evaluates the count down to its last unary digit.
-- The clause on `∣ x ∣₁` forces the weak head normal form of the payload type,
-- although the branch only passes `x` on.
module Examples.E.E12Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
open import Examples.Common.Tree

Even : ℕ → Type
Even zero          = Unit
Even (suc zero)    = ⊥
Even (suc (suc n)) = Even n

size : ℕ
size = 18

Ante : Type
Ante = Even (leaves (full size))

module _ (B : Type) (isPropB : isProp B) (use : Ante → B) where
  elim : ∥ Ante ∥₁ → B
  elim ∣ x ∣₁            = use x
  elim (squash₁ x y i) = isPropB (elim x) (elim y) i
