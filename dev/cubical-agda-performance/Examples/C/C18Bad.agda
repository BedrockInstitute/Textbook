{-# OPTIONS --safe --cubical --guardedness #-}
-- C-18, bad: a concrete heavy value sits under function extensionality. The
-- pointwise proof `refl` forces the checker to compare the two spellings of the
-- tree under the binder.
module Examples.C.C18Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree

size : ℕ
size = 18

pointwise : (λ (_ : ℕ) → full size) ≡ (λ _ → full′ size)
pointwise = funExt (λ _ → refl)
