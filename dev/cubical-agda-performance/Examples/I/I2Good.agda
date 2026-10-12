{-# OPTIONS --safe --cubical --guardedness #-}
-- I-2, good: the same combinator stated over carrier types. Its implicits are
-- the carriers themselves and are solved from the Π types of the arguments.
-- At propositions it is definitionally the hProp form ⟨ P ⇔ Q ⟩.
module Examples.I.I2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma

_↔_ : Type → Type → Type
A ↔ B = (A → B) × (B → A)

↔-trans : {A B C : Type} → A ↔ B → B ↔ C → A ↔ C
↔-trans (f , f′) (g , g′) = (λ x → g (f x)) , (λ z → f′ (g′ z))

module _ (A B C : Type) where
  use : (A → B) × (B → A) → (B → C) × (C → B) → (A → C) × (C → A)
  use p q = ↔-trans p q
