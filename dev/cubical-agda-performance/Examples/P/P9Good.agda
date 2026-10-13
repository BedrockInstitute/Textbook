{-# OPTIONS --safe --cubical --guardedness #-}
-- P-9, good: the statement takes the transported value as a variable `y` of
-- the same type. The transport moves to the call site, where `y` is
-- instantiated and never compared.
module Examples.P.P9Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

module _ (Q : Fam (full′ size) → Type) where
  stmt : (y : Fam (full′ size)) → Q y → Q y
  stmt y h = h

  atSite : (x : Fam (full size)) → Q (transport (λ i → Fam (full≡full′ size i)) x)
         → Q (transport (λ i → Fam (full≡full′ size i)) x)
  atSite x = stmt (transport (λ i → Fam (full≡full′ size i)) x)
