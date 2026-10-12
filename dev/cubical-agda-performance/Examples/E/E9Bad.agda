{-# OPTIONS --safe --cubical --guardedness #-}
-- E-9, bad: a disjunction that is already truncated is wrapped in a second
-- truncation and eliminated twice, with a nested eliminator in the branch.
module Examples.E.E9Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sum as Sum using (_⊎_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)

module _ (A B R : Type) (isPropR : isProp R) (f : A → R) (g : B → R) where
  conclude : ∥ ∥ A ⊎ B ∥₁ ∥₁ → R
  conclude = PT.rec isPropR (PT.rec isPropR (Sum.rec f g))
