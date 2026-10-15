{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe (expected failure; 2026-10-08, ported to the current names 2026-10-12).
-- The one-level proof of internal excluded middle (Base.InternalClassical.excluded-middle₀:
-- glue along the irrefutable decision `P ⊎ ¬ P`) does not typecheck for P at ℓ+1,
-- because `irrefutable♯` only glues along ℓ-propositions. Excluded middle one level
-- up in the sheaf reading is null resizing (ExcludedMiddleOneLevelUp.LEM♯⁺↔NullResizing).
-- Expected message:
--   [UnequalLevel] ℓ-suc (ℓ-suc ℓ) != ℓ-zero when checking that the expression
--   decProp P has type hProp ℓ
open import Base.Prelude
module Fail-IEM {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; irrefutable♯; decProp; irrefutableDec )

iem? : (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ⊎ (⟨ P ⟩ → ⊥₀) ∥♯[ ℓ ]
iem? P = irrefutable♯ (decProp P) (irrefutableDec P) ∣_∣♯
