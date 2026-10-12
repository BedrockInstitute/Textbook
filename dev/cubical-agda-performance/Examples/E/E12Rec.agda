{-# OPTIONS --safe --cubical --guardedness #-}
-- E-12, rec: the same transparent payload type, eliminated by the library's
-- PT.rec instead of local clauses. Applying PT.rec does not split on the
-- truncation, so nothing forces the payload type.
module Examples.E.E12Rec where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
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
  elim = PT.rec isPropB use
