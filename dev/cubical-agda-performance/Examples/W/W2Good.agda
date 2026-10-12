{-# OPTIONS --safe --cubical --guardedness #-}
-- W-2, good: accessibility of the transitive closure is built once, by a
-- mutual pair whose descent the termination checker accepts, and the
-- recursion runs on it. A grandchild is one closure step down.
module Examples.W.W2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Induction.WellFounded

module _ {A : Type} (R : A → A → Type) where
  -- `TC y x`: y lies one or more R-steps below x.
  data TC : A → A → Type where
    one  : {y x : A} → R y x → TC y x
    more : {y z x : A} → R y z → TC z x → TC y x

  accTC : {x : A} → Acc R x → Acc TC x
  goTC  : {x y : A} → ((z : A) → R z x → Acc R z) → TC y x → Acc TC y

  accTC (acc r) = acc (λ y t → goTC r t)

  goTC r (one p)    = accTC (r _ p)
  goTC r (more p t) = access (goTC r t) _ (one p)

module _ {A : Type} (R : A → A → Type) (B : A → Type)
         (step : (x : A) → ((z y : A) → R z y → R y x → B z) → B x) where
  f : (x : A) → Acc (TC R) x → B x
  f x (acc r) = step x (λ z y p q → f z (r z (more p (one q))))

  g : (x : A) → Acc R x → B x
  g x a = f x (accTC R a)
