{-# OPTIONS --safe --cubical --guardedness #-}
-- P-11, bad: injectivity of an embedding applied inline to a composite path
-- built from two fiber witnesses, at the heavy domain `Fam (full size)`. The
-- implicit arguments of `inj` are inferred as metavariables of that type.
module Examples.P.P11Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 12

Fiber : {A : Type} (e : A → Tree) (b : Tree) → Type
Fiber {A} e b = Σ[ a ∈ A ] e a ≡ b

module _ (e : Fam (full size) → Tree) (inj : {u v : Fam (full size)} → e u ≡ e v → u ≡ v)
         (b : Tree) where
  same : (u v : Fiber e b) → fst u ≡ fst v
  same u v = inj (snd u ∙ sym (snd v))
