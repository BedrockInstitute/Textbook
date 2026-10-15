{-# OPTIONS --cubical --safe --guardedness #-}
-- EXPECT: fail
-- Probe C1 (expected failure).  The one-level proof of null → stable
-- (SameLevel.null→stable₀: test nullness on the proposition itself) does not
-- typecheck when the proposition lives at ℓ+1 and the topology at ℓ.
open import Base.Prelude
module Fail-NullStable {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( isNull; isIrrefutable )

null→stable? : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → isIrrefutable ⟨ A ⟩ → ⟨ A ⟩
null→stable? A nA nna = nA A nna (λ a → a)
