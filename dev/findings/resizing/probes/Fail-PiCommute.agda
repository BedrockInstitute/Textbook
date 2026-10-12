{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe (expected failure; 2026-10-08, ported to the current names 2026-10-12).
-- The pointwise mere presentations of a small family, (i : X) → ∥ Presentation (f i) ∥♯,
-- are not a joint presentation ∥ (i : X) → Presentation (f i) ∥♯: the sheaf
-- truncation does not commute with Π over X. This is the gap that JP (equivalently
-- Union, see UnionJP) fills.
-- Expected message:
--   [UnequalTerms] (i : X) → ∥ Presentation (f i) ∥♯[ ℓ ] !=< ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]
open import Base.Prelude
module Fail-PiCommute {ℓ : Level} where

open import V.Hierarchy {ℓ} using ( presented )
open import UnionJP {ℓ} using ( JP )

jp : JP
jp X f = λ i → presented (f i)
