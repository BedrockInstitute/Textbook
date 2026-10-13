{-# OPTIONS --safe --cubical --guardedness #-}
-- P-11, good: the composite and the injectivity step are two small lemmas
-- stated at an abstract domain `A`, and the use site only applies them. Passing
-- `inj` to the lemmas still infers its implicit arguments at the heavy domain
-- (compare `P11Expanded`).
module Examples.P.P11Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 12

Fiber : {A : Type} (e : A → Tree) (b : Tree) → Type
Fiber {A} e b = Σ[ a ∈ A ] e a ≡ b

module Small {A : Type} (e : A → Tree) (inj : {u v : A} → e u ≡ e v → u ≡ v) (b : Tree) where
  val-cong : (u v : Fiber e b) → e (fst u) ≡ e (fst v)
  val-cong u v = snd u ∙ sym (snd v)

  val-inj : (u v : Fiber e b) → fst u ≡ fst v
  val-inj u v = inj (val-cong u v)

module _ (e : Fam (full size) → Tree) (inj : {u v : Fam (full size)} → e u ≡ e v → u ≡ v)
         (b : Tree) where
  same : (u v : Fiber e b) → fst u ≡ fst v
  same = Small.val-inj e inj b
