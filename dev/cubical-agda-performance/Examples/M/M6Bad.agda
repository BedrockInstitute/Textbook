{-# OPTIONS --safe --cubical --guardedness #-}
-- M-6, bad: 48 definitions each apply Kit in their own `where` block, at the
-- same arguments. Every application is elaborated eagerly and copies the 24
-- definitions of Kit, although each body uses one of them.
module Examples.M.M6Bad where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Kit

size : ℕ
size = 16

use₁ : full size ≡ full size
use₁ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂ : full size ≡ full size
use₂ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃ : full size ≡ full size
use₃ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄ : full size ≡ full size
use₄ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₅ : full size ≡ full size
use₅ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₆ : full size ≡ full size
use₆ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₇ : full size ≡ full size
use₇ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₈ : full size ≡ full size
use₈ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₉ : full size ≡ full size
use₉ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₀ : full size ≡ full size
use₁₀ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₁ : full size ≡ full size
use₁₁ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₂ : full size ≡ full size
use₁₂ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₃ : full size ≡ full size
use₁₃ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₄ : full size ≡ full size
use₁₄ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₅ : full size ≡ full size
use₁₅ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₆ : full size ≡ full size
use₁₆ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₇ : full size ≡ full size
use₁₇ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₈ : full size ≡ full size
use₁₈ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁₉ : full size ≡ full size
use₁₉ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₀ : full size ≡ full size
use₂₀ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₁ : full size ≡ full size
use₂₁ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₂ : full size ≡ full size
use₂₂ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₃ : full size ≡ full size
use₂₃ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₄ : full size ≡ full size
use₂₄ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₅ : full size ≡ full size
use₂₅ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₆ : full size ≡ full size
use₂₆ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₇ : full size ≡ full size
use₂₇ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₈ : full size ≡ full size
use₂₈ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₂₉ : full size ≡ full size
use₂₉ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₀ : full size ≡ full size
use₃₀ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₁ : full size ≡ full size
use₃₁ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₂ : full size ≡ full size
use₃₂ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₃ : full size ≡ full size
use₃₃ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₄ : full size ≡ full size
use₃₄ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₅ : full size ≡ full size
use₃₅ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₆ : full size ≡ full size
use₃₆ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₇ : full size ≡ full size
use₃₇ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₈ : full size ≡ full size
use₃₈ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₃₉ : full size ≡ full size
use₃₉ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₀ : full size ≡ full size
use₄₀ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₁ : full size ≡ full size
use₄₁ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₂ : full size ≡ full size
use₄₂ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₃ : full size ≡ full size
use₄₃ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₄ : full size ≡ full size
use₄₄ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₅ : full size ≡ full size
use₄₅ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₆ : full size ≡ full size
use₄₆ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₇ : full size ≡ full size
use₄₇ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₄₈ : full size ≡ full size
use₄₈ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size))
