{-# OPTIONS --cubical --safe --guardedness #-}
-- Expected failure.  The pointwise mere presentations of a small family,
-- (i : X) → ∥ Presentation (f i) ∥♯, are not a joint presentation
-- ∥ (i : X) → Presentation (f i) ∥♯: the sheaf truncation does not commute
-- with Π over X.  This is the gap that JP (equivalently Union) fills.

open import Base.Prelude

module Fail-PiCommute {ℓ : Level} where

open import MerePresentation {ℓ} using ( presented )
open import UnionJP {ℓ} using ( JP )

jp : JP
jp X f = λ i → presented (f i)
