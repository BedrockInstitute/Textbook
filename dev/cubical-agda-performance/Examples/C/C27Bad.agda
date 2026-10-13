{-# OPTIONS --safe --cubical --guardedness #-}
-- C-27, bad: the embedding into the Σ type is an equivalence assembled from
-- library parts, and a statement applies it to a point. Its first projection
-- reaches the point only through the equivalence machinery, here a transport
-- along a constant path, which the checker computes over the whole tree.
module Examples.C.C27Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

tag : Iso Tree (Σ Tree (λ _ → Unit))
tag = iso (λ t → t , tt) fst (λ _ → refl) (λ _ → refl)

e : Tree ≃ Σ Tree (λ _ → Unit)
e = compEquiv (pathToEquiv refl) (isoToEquiv tag)

size : ℕ
size = 18

module _ (P : Tree → Type) where
  use : P (fst (equivFun e (full size))) → P (full size)
  use h = h
