{-# OPTIONS --safe --cubical --guardedness #-}
-- A HIT-presented universe of sets: the cubical library's cumulative
-- hierarchy (HoTT book 10.5) at level zero, with the vocabulary the examples
-- use. A set `sett X ix` is a higher inductive constructor, and its member
-- type `Pres a` (the library's ⟪ a ⟫) is a set quotient of its index type by
-- bisimilarity of the images. Every construction of the library, for example
-- the union ⋃ and the pair ⁅ a , b ⁆, is a `sett` whose index type is built
-- from the member types of its inputs. So the member type of a constructed set
-- unfolds into one quotient per construction layer: a presentation in the
-- sense of the handbook, and the tower step `sucV x = x ∪ ⁅ x ⁆s` makes it
-- grow with every layer. A conversion between two spellings of the same tower
-- unfolds both presentations, and its cost multiplies with each layer.
module Examples.Common.Hierarchy where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.CumulativeHierarchy.Base public
  using (V; sett; _∈_)
open import Cubical.HITs.CumulativeHierarchy.Properties public
  using (⟪_⟫; ⟪_⟫↪; _∈ₛ_; _≊_; ∼refl)
open import Cubical.HITs.CumulativeHierarchy.Constructions public
  using (∅; _∪_; ⁅_⁆s; ⁅_,_⁆; ⋃_; ⁅_∶_⁆; ⁅_∣_⁆; union-ax; separation-ax; replacement-ax)

𝕍 : Type₁
𝕍 = V ℓ-zero

-- The member type of a set.
Pres : 𝕍 → Type
Pres a = ⟪ a ⟫

-- The tower step, transparent: a union of a pair whose second member is a
-- singleton, three constructions deep.
sucV : 𝕍 → 𝕍
sucV x = x ∪ ⁅ x ⁆s

-- An iterate, recursive on the count: iter (suc n) f x = f (iter n f x).
iter : ℕ → (𝕍 → 𝕍) → 𝕍 → 𝕍
iter zero    f x = x
iter (suc n) f x = f (iter n f x)

-- Numerals: # n is the n-th stage of the tower over the empty set.
#_ : ℕ → 𝕍
# zero  = ∅
# suc n = sucV (# n)
