{-# OPTIONS --safe --cubical --guardedness #-}
-- M-6, fewer copies: the same 48 `where` applications, each narrowed with
-- `using` to the one lemma its body reads.
module Examples.M.M6Using where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Kit

size : ℕ
size = 16

use₁ : full size ≡ full size
use₁ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₂ : full size ≡ full size
use₂ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₃ : full size ≡ full size
use₃ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₄ : full size ≡ full size
use₄ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₅ : full size ≡ full size
use₅ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₆ : full size ≡ full size
use₆ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₇ : full size ≡ full size
use₇ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₈ : full size ≡ full size
use₈ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₉ : full size ≡ full size
use₉ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₁₀ : full size ≡ full size
use₁₀ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₁₁ : full size ≡ full size
use₁₁ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₁₂ : full size ≡ full size
use₁₂ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₁₃ : full size ≡ full size
use₁₃ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₁₄ : full size ≡ full size
use₁₄ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₁₅ : full size ≡ full size
use₁₅ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₁₆ : full size ≡ full size
use₁₆ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₁₇ : full size ≡ full size
use₁₇ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₁₈ : full size ≡ full size
use₁₈ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₁₉ : full size ≡ full size
use₁₉ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₂₀ : full size ≡ full size
use₂₀ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₂₁ : full size ≡ full size
use₂₁ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₂₂ : full size ≡ full size
use₂₂ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₂₃ : full size ≡ full size
use₂₃ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₂₄ : full size ≡ full size
use₂₄ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₂₅ : full size ≡ full size
use₂₅ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₂₆ : full size ≡ full size
use₂₆ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₂₇ : full size ≡ full size
use₂₇ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₂₈ : full size ≡ full size
use₂₈ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₂₉ : full size ≡ full size
use₂₉ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₃₀ : full size ≡ full size
use₃₀ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₃₁ : full size ≡ full size
use₃₁ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₃₂ : full size ≡ full size
use₃₂ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₃₃ : full size ≡ full size
use₃₃ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₃₄ : full size ≡ full size
use₃₄ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₃₅ : full size ≡ full size
use₃₅ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₃₆ : full size ≡ full size
use₃₆ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₃₇ : full size ≡ full size
use₃₇ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₃₈ : full size ≡ full size
use₃₈ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₃₉ : full size ≡ full size
use₃₉ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₄₀ : full size ≡ full size
use₄₀ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₄₁ : full size ≡ full size
use₄₁ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₄₂ : full size ≡ full size
use₄₂ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)

use₄₃ : full size ≡ full size
use₄₃ = K.d₄
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₄)

use₄₄ : full size ≡ full size
use₄₄ = K.d₅
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₅)

use₄₅ : full size ≡ full size
use₄₅ = K.d₆
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₆)

use₄₆ : full size ≡ full size
use₄₆ = K.d₇
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₇)

use₄₇ : full size ≡ full size
use₄₇ = K.d₈
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₈)

use₄₈ : full size ≡ full size
use₄₈ = K.d₃
  where module K = Kit (full≡full′ size) (sym (full≡full′ size)) using (d₃)
