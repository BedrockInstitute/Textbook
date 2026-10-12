{-# OPTIONS --safe --cubical --guardedness #-}
-- M-6, fewer applications: the 48 definitions share one module-level
-- application of Kit at the common arguments.
module Examples.M.M6Once where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Examples.Common.Tree
open import Examples.Common.Kit

size : ℕ
size = 16

module K = Kit (full≡full′ size) (sym (full≡full′ size))

use₁ : full size ≡ full size
use₁ = K.d₄

use₂ : full size ≡ full size
use₂ = K.d₅

use₃ : full size ≡ full size
use₃ = K.d₆

use₄ : full size ≡ full size
use₄ = K.d₇

use₅ : full size ≡ full size
use₅ = K.d₈

use₆ : full size ≡ full size
use₆ = K.d₃

use₇ : full size ≡ full size
use₇ = K.d₄

use₈ : full size ≡ full size
use₈ = K.d₅

use₉ : full size ≡ full size
use₉ = K.d₆

use₁₀ : full size ≡ full size
use₁₀ = K.d₇

use₁₁ : full size ≡ full size
use₁₁ = K.d₈

use₁₂ : full size ≡ full size
use₁₂ = K.d₃

use₁₃ : full size ≡ full size
use₁₃ = K.d₄

use₁₄ : full size ≡ full size
use₁₄ = K.d₅

use₁₅ : full size ≡ full size
use₁₅ = K.d₆

use₁₆ : full size ≡ full size
use₁₆ = K.d₇

use₁₇ : full size ≡ full size
use₁₇ = K.d₈

use₁₈ : full size ≡ full size
use₁₈ = K.d₃

use₁₉ : full size ≡ full size
use₁₉ = K.d₄

use₂₀ : full size ≡ full size
use₂₀ = K.d₅

use₂₁ : full size ≡ full size
use₂₁ = K.d₆

use₂₂ : full size ≡ full size
use₂₂ = K.d₇

use₂₃ : full size ≡ full size
use₂₃ = K.d₈

use₂₄ : full size ≡ full size
use₂₄ = K.d₃

use₂₅ : full size ≡ full size
use₂₅ = K.d₄

use₂₆ : full size ≡ full size
use₂₆ = K.d₅

use₂₇ : full size ≡ full size
use₂₇ = K.d₆

use₂₈ : full size ≡ full size
use₂₈ = K.d₇

use₂₉ : full size ≡ full size
use₂₉ = K.d₈

use₃₀ : full size ≡ full size
use₃₀ = K.d₃

use₃₁ : full size ≡ full size
use₃₁ = K.d₄

use₃₂ : full size ≡ full size
use₃₂ = K.d₅

use₃₃ : full size ≡ full size
use₃₃ = K.d₆

use₃₄ : full size ≡ full size
use₃₄ = K.d₇

use₃₅ : full size ≡ full size
use₃₅ = K.d₈

use₃₆ : full size ≡ full size
use₃₆ = K.d₃

use₃₇ : full size ≡ full size
use₃₇ = K.d₄

use₃₈ : full size ≡ full size
use₃₈ = K.d₅

use₃₉ : full size ≡ full size
use₃₉ = K.d₆

use₄₀ : full size ≡ full size
use₄₀ = K.d₇

use₄₁ : full size ≡ full size
use₄₁ = K.d₈

use₄₂ : full size ≡ full size
use₄₂ = K.d₃

use₄₃ : full size ≡ full size
use₄₃ = K.d₄

use₄₄ : full size ≡ full size
use₄₄ = K.d₅

use₄₅ : full size ≡ full size
use₄₅ = K.d₆

use₄₆ : full size ≡ full size
use₄₆ = K.d₇

use₄₇ : full size ≡ full size
use₄₇ = K.d₈

use₄₈ : full size ≡ full size
use₄₈ = K.d₃
