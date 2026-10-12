{-# OPTIONS --safe --cubical --guardedness #-}
-- P-6, good: the statement is moved along the first-projection path only,
-- in the family of the projection, `λ t → mirror (mirror t) ≡ t`.
module Examples.P.P6Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 18

Stmt : Σ Tree Fam → Type
Stmt δ = mirror (mirror (fst δ)) ≡ fst δ

module _ (v : Fam (full size)) (v′ : Fam (full′ size)) (s : Stmt (full size , v)) where
  moved : Stmt (full′ size , v′)
  moved = subst {x = full size} {y = full′ size} (λ t → mirror (mirror t) ≡ t) (full≡full′ size) s
