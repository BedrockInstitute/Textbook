{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe C2 (expected failure).  The one-level proof of internal excluded
-- middle (SameLevel.excluded-middle₀: glue along the dense `P ⊎ ¬ P`) does not
-- typecheck for P at ℓ+1, because `dense♯` only glues along ℓ-propositions.
open import Base.Prelude
module Fail-IEM {ℓ : Level} where
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_]; ∣_∣♯; dense♯ )
open import Base.InternalClassical using ( decProp; denseDec )

iem? : (P : hProp (ℓ-suc ℓ)) → ∥ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ∥♯[ ℓ ]
iem? P = dense♯ (decProp P) (denseDec P) ∣_∣♯
