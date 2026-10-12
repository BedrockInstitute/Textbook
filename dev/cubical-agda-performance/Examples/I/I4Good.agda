{-# OPTIONS --safe --cubical --guardedness #-}
-- I-4, good: the module is applied at its levels before it is opened.
module Examples.I.I4Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

module M {ℓ ℓ′ : Level} where
  K : Type ℓ → Type (ℓ-max ℓ ℓ′)
  K A = A × Unit* {ℓ′}

module M′ = M {ℓ-suc ℓ-zero} {ℓ-zero}
open M′ using (K)

use : K Type → Type
use (A , _) = A
