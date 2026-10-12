{-# OPTIONS --safe --cubical --guardedness #-}
-- E-12, good: the same elimination with the payload type sealed. The clause
-- sees an opaque name, whose weak head normal form is itself.
module Examples.E.E12Good where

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

opaque
  Ante : Type
  Ante = Even (leaves (full size))

module _ (B : Type) (isPropB : isProp B) (use : Ante → B) where
  elim : ∥ Ante ∥₁ → B
  elim ∣ x ∣₁            = use x
  elim (squash₁ x y i) = isPropB (elim x) (elim y) i
