{-# OPTIONS --safe --cubical --guardedness #-}
-- M-2, bad: a "generic" module that abstracts the depth but still names the
-- concrete presentation `Fam (full n)` in its telescope. A site whose
-- embedding is stated at another spelling of the same presentation pays a
-- conversion of the two presentations for every argument whose type names it.
module Examples.M.M2Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Examples.Common.Tree

size : ℕ
size = 16

module Chase (n : ℕ) (e : Fam (full n) → Tree)
             (e-inj : (u v : Fam (full n)) → e u ≡ e v → u ≡ v) where
  Fiber : Tree → Type
  Fiber b = Σ[ u ∈ Fam (full n) ] e u ≡ b

  fiber-unique : (b : Tree) (u v : Fiber b) → fst u ≡ fst v
  fiber-unique b u v = e-inj (fst u) (fst v) (snd u ∙ sym (snd v))

module Site (e : Fam (full′ size) → Tree)
            (e-inj : (u v : Fam (full′ size)) → e u ≡ e v → u ≡ v) where
  open Chase size e e-inj

  unique : (b : Tree) (u v : Fiber b) → fst u ≡ fst v
  unique = fiber-unique
