{-# OPTIONS --safe --cubical --guardedness #-}
-- E-9, good: the untruncated control is written first, and the truncated
-- statement eliminates one level, at the plain-sum level.
module Examples.E.E9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)

module _ (A B R : Type) (isPropR : isProp R) (f : A → R) (g : B → R) where
  control : A ⊎ B → R
  control = Sum.rec f g

  conclude : ∥ A ⊎ B ∥₁ → R
  conclude = PT.rec isPropR control
