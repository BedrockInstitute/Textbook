{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- I-4, bad: a module with two level parameters is opened without applying it.
-- Its use fixes only the maximum of the two levels, which does not determine
-- the second, and Agda 2.8.0 reports
--   error: [UnsolvedMetaVariables]
--   Unsolved metas at the following locations: ... (the use of K)
module Examples.I.I4Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Unit

module M {ℓ ℓ′ : Level} where
  K : Type ℓ → Type (ℓ-max ℓ ℓ′)
  K A = A × Unit* {ℓ′}

open M using (K)

use : K Type → Type
use (A , _) = A
