{-# OPTIONS --safe --cubical --guardedness #-}
-- C-23, bad: a value is the projection of a case split over a decision. The
-- decision compares two leaf counts of large trees, and every conversion that
-- meets the value runs the decision procedure first.
module Examples.C.C23Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import Examples.Common.Tree

size : ℕ
size = 18

choose : {A : Type} → Dec A → Σ Tree (λ t → t ≡ full size)
choose (yes _) = full size , refl
choose (no _)  = full size , refl

selected : Tree
selected = fst (choose (discreteℕ (leaves (full size)) (leaves (full′ size))))

module _ (P : Tree → Type) where
  use : P selected → P (full size)
  use h = h
