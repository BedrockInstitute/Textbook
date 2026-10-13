{-# OPTIONS --safe --cubical --guardedness #-}
-- C-11, good: the consumer takes the witness as a parameter held abstract and
-- uses only its specification; the computed witness is supplied by application,
-- which substitutes it into the type without normalizing it.
module Examples.C.C11Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

witness : (n : ℕ) → Σ Tree (λ t → t ≡ full n)
witness zero    = leaf , refl
witness (suc n) = node (fst (witness n)) (fst (witness n))
                , cong₂ node (snd (witness n)) (snd (witness n))

size : ℕ
size = 17

module _ (P : Tree → Type) where
  use-at : (w : Σ Tree (λ t → t ≡ full size)) → P (fst w) → P (full′ size)
  use-at w h = subst P (snd w ∙ full≡full′ size) h

  use : P (fst (witness size)) → P (full′ size)
  use = use-at (witness size)
