{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- C-26, a third form: the vector is obtained by transport along the library's
-- path between FinVec and Vec, the univalent image of its round-trip
-- isomorphism. At concrete data the transport does not reduce to the vector:
-- the transports of the length and of the elements stay in the term, and
-- `refl` fails. Agda 2.8.0 reports
--   error: [UnequalTerms]
--   ... transp (λ i → Tree) i0 (full size) ∷ transp (λ i → Vec Tree
--   (transp (λ j → ℕ) (~ i ∨ i0) 7)) i0 (FinVec→Vec (λ x → full size)))
--   != full size ∷ replicate (full size) of type Vec Tree 8
module Examples.C.C26Stuck where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.FinData using (FinVec)
open import Cubical.Data.Vec
open import Examples.Common.Tree

size : ℕ
size = 14

toVec : FinVec Tree 8 → Vec Tree 8
toVec = transport (FinVec≡Vec 8)

check : toVec (λ _ → full size) ≡ replicate (full size)
check = refl
