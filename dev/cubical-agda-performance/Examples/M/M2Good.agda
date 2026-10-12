{-# OPTIONS --safe --cubical --guardedness #-}
-- M-2, good: the source family is abstracted completely. The telescope names
-- no presentation, and the site supplies its own type, so the application
-- compares nothing.
module Examples.M.M2Good where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

module Chase (E : Type) (e : E → Tree)
             (e-inj : (u v : E) → e u ≡ e v → u ≡ v) where
  Fiber : Tree → Type
  Fiber b = Σ[ u ∈ E ] e u ≡ b

  fiber-unique : (b : Tree) (u v : Fiber b) → fst u ≡ fst v
  fiber-unique b u v = e-inj (fst u) (fst v) (snd u ∙ sym (snd v))

module Site (e : Fam (full′ size) → Tree)
            (e-inj : (u v : Fam (full′ size)) → e u ≡ e v → u ≡ v) where
  open Chase (Fam (full′ size)) e e-inj

  unique : (b : Tree) (u v : Fiber b) → fst u ≡ fst v
  unique = fiber-unique
