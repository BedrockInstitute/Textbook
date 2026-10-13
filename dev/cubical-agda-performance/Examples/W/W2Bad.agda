{-# OPTIONS --safe --cubical --guardedness #-}
-- EXPECT: fail
-- W-2, bad: a recursion whose recursive calls are two relation steps down. The
-- accessibility proof of a grandchild is a composite of two projections, and
-- the termination checker does not see it as smaller. Agda 2.8.0 reports
--   error: [TerminationIssue]
--   Termination checking failed for the following functions:
--     _.f
--   Problematic calls:
--     f z (access (r y q) z p)
module Examples.W.W2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Induction.WellFounded

module _ {A : Type} (R : A → A → Type) (B : A → Type)
         (step : (x : A) → ((z y : A) → R z y → R y x → B z) → B x) where
  f : (x : A) → Acc R x → B x
  f x (acc r) = step x (λ z y p q → f z (access (r y q) z p))
