{-# OPTIONS --safe --cubical --guardedness #-}
-- S-4, bad: a generic frame whose conclusion type is transparent. The proof is
-- cheap at a variable. Instantiated at a concrete tree, the conclusion is
-- compared with the consumer's statement, and both normalize to a product
-- with 2^size factors.
module Examples.S.S4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Examples.Common.Tree

Fam : Tree → Type
Fam leaf       = Unit
Fam (node l r) = Fam l × Fam r

famAll : (t : Tree) → Fam t
famAll leaf       = tt
famAll (node l r) = famAll l , famAll r

mirror² : (t : Tree) → mirror (mirror t) ≡ t
mirror² leaf       = refl
mirror² (node l r) = cong₂ node (mirror² l) (mirror² r)

module Frame (a : Tree) where
  Holds : Type
  Holds = Fam (mirror (mirror a))

  thm : Holds
  thm = famAll (mirror (mirror a))

size : ℕ
size = 18

use : Fam (full size)
use = Frame.thm (full size)
