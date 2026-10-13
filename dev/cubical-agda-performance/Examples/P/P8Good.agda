{-# OPTIONS --safe --cubical --guardedness #-}
-- P-8, good: the same dependent path proved once with the endpoint and the path
-- abstracted, as for path induction, and then applied to the computed path.
-- At the variable path both transports are stuck and agree syntactically; the
-- application compares nothing.
module Examples.P.P8Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (x : Fam (full size)) where
  along : (t : Tree) (p : full size ≡ t) → PathP (λ i → Fam (p i)) x (subst Fam p x)
  along t p = transport-filler (λ i → Fam (p i)) x

  moved : PathP (λ i → Fam (full≡full′ size i)) x
                (subst {x = full size} {y = full′ size} Fam (full≡full′ size) x)
  moved = along (full′ size) (full≡full′ size)
