{-# OPTIONS --safe --cubical --guardedness #-}
-- M-7, bad: an intermediate module `Mid` re-exports Kit and adds two
-- definitions. Each of the 48 sites applies `Mid`, so each copies Kit's
-- definitions through the layer, plus the layer's own.
module Examples.M.M7Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree
open import Examples.Common.Kit

module Mid {A : Type} {x y z : A} (p : x ≡ y) (q : y ≡ z) where
  open Kit p q public

  e₁ : x ≡ z
  e₁ = d₁

  e₂ : z ≡ x
  e₂ = d₂

use₁ : full 1 ≡ full 1
use₁ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₂ : full 2 ≡ full 2
use₂ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₃ : full 3 ≡ full 3
use₃ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₄ : full 4 ≡ full 4
use₄ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₅ : full 5 ≡ full 5
use₅ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₆ : full 0 ≡ full 0
use₆ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₇ : full 1 ≡ full 1
use₇ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₈ : full 2 ≡ full 2
use₈ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₉ : full 3 ≡ full 3
use₉ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₁₀ : full 4 ≡ full 4
use₁₀ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₁₁ : full 5 ≡ full 5
use₁₁ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₁₂ : full 0 ≡ full 0
use₁₂ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₁₃ : full 1 ≡ full 1
use₁₃ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₁₄ : full 2 ≡ full 2
use₁₄ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₁₅ : full 3 ≡ full 3
use₁₅ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₁₆ : full 4 ≡ full 4
use₁₆ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₁₇ : full 5 ≡ full 5
use₁₇ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₁₈ : full 0 ≡ full 0
use₁₈ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₁₉ : full 1 ≡ full 1
use₁₉ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₂₀ : full 2 ≡ full 2
use₂₀ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₂₁ : full 3 ≡ full 3
use₂₁ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₂₂ : full 4 ≡ full 4
use₂₂ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₂₃ : full 5 ≡ full 5
use₂₃ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₂₄ : full 0 ≡ full 0
use₂₄ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₂₅ : full 1 ≡ full 1
use₂₅ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₂₆ : full 2 ≡ full 2
use₂₆ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₂₇ : full 3 ≡ full 3
use₂₇ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₂₈ : full 4 ≡ full 4
use₂₈ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₂₉ : full 5 ≡ full 5
use₂₉ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₃₀ : full 0 ≡ full 0
use₃₀ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₃₁ : full 1 ≡ full 1
use₃₁ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₃₂ : full 2 ≡ full 2
use₃₂ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₃₃ : full 3 ≡ full 3
use₃₃ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₃₄ : full 4 ≡ full 4
use₃₄ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₃₅ : full 5 ≡ full 5
use₃₅ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₃₆ : full 0 ≡ full 0
use₃₆ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₃₇ : full 1 ≡ full 1
use₃₇ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₃₈ : full 2 ≡ full 2
use₃₈ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₃₉ : full 3 ≡ full 3
use₃₉ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₄₀ : full 4 ≡ full 4
use₄₀ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₄₁ : full 5 ≡ full 5
use₄₁ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₄₂ : full 0 ≡ full 0
use₄₂ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))

use₄₃ : full 1 ≡ full 1
use₄₃ = K.d₃
  where module K = Mid (full≡full′ 1) (sym (full≡full′ 1))

use₄₄ : full 2 ≡ full 2
use₄₄ = K.d₃
  where module K = Mid (full≡full′ 2) (sym (full≡full′ 2))

use₄₅ : full 3 ≡ full 3
use₄₅ = K.d₃
  where module K = Mid (full≡full′ 3) (sym (full≡full′ 3))

use₄₆ : full 4 ≡ full 4
use₄₆ = K.d₃
  where module K = Mid (full≡full′ 4) (sym (full≡full′ 4))

use₄₇ : full 5 ≡ full 5
use₄₇ = K.d₃
  where module K = Mid (full≡full′ 5) (sym (full≡full′ 5))

use₄₈ : full 0 ≡ full 0
use₄₈ = K.d₃
  where module K = Mid (full≡full′ 0) (sym (full≡full′ 0))
