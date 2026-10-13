{-# OPTIONS --safe --cubical --guardedness #-}
-- A-5, bad: 48 definitions, each with its own module application inside its
-- body. Every application copies the 24 definitions of Kit at substituted
-- types, and the copies are paid although each body uses one of them.
module Examples.A.A5Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree
open import Examples.Common.Kit

use₁ : full 1 ≡ full 1
use₁ = K.d₃
  where module K = Kit (full≡full′ 1) (sym (full≡full′ 1))

use₂ : full 2 ≡ full 2
use₂ = K.d₃
  where module K = Kit (full≡full′ 2) (sym (full≡full′ 2))

use₃ : full 3 ≡ full 3
use₃ = K.d₃
  where module K = Kit (full≡full′ 3) (sym (full≡full′ 3))

use₄ : full 4 ≡ full 4
use₄ = K.d₃
  where module K = Kit (full≡full′ 4) (sym (full≡full′ 4))

use₅ : full 5 ≡ full 5
use₅ = K.d₃
  where module K = Kit (full≡full′ 5) (sym (full≡full′ 5))

use₆ : full 6 ≡ full 6
use₆ = K.d₃
  where module K = Kit (full≡full′ 6) (sym (full≡full′ 6))

use₇ : full 7 ≡ full 7
use₇ = K.d₃
  where module K = Kit (full≡full′ 7) (sym (full≡full′ 7))

use₈ : full 8 ≡ full 8
use₈ = K.d₃
  where module K = Kit (full≡full′ 8) (sym (full≡full′ 8))

use₉ : full 9 ≡ full 9
use₉ = K.d₃
  where module K = Kit (full≡full′ 9) (sym (full≡full′ 9))

use₁₀ : full 10 ≡ full 10
use₁₀ = K.d₃
  where module K = Kit (full≡full′ 10) (sym (full≡full′ 10))

use₁₁ : full 11 ≡ full 11
use₁₁ = K.d₃
  where module K = Kit (full≡full′ 11) (sym (full≡full′ 11))

use₁₂ : full 12 ≡ full 12
use₁₂ = K.d₃
  where module K = Kit (full≡full′ 12) (sym (full≡full′ 12))

use₁₃ : full 13 ≡ full 13
use₁₃ = K.d₃
  where module K = Kit (full≡full′ 13) (sym (full≡full′ 13))

use₁₄ : full 14 ≡ full 14
use₁₄ = K.d₃
  where module K = Kit (full≡full′ 14) (sym (full≡full′ 14))

use₁₅ : full 15 ≡ full 15
use₁₅ = K.d₃
  where module K = Kit (full≡full′ 15) (sym (full≡full′ 15))

use₁₆ : full 16 ≡ full 16
use₁₆ = K.d₃
  where module K = Kit (full≡full′ 16) (sym (full≡full′ 16))

use₁₇ : full 17 ≡ full 17
use₁₇ = K.d₃
  where module K = Kit (full≡full′ 17) (sym (full≡full′ 17))

use₁₈ : full 18 ≡ full 18
use₁₈ = K.d₃
  where module K = Kit (full≡full′ 18) (sym (full≡full′ 18))

use₁₉ : full 19 ≡ full 19
use₁₉ = K.d₃
  where module K = Kit (full≡full′ 19) (sym (full≡full′ 19))

use₂₀ : full 20 ≡ full 20
use₂₀ = K.d₃
  where module K = Kit (full≡full′ 20) (sym (full≡full′ 20))

use₂₁ : full 21 ≡ full 21
use₂₁ = K.d₃
  where module K = Kit (full≡full′ 21) (sym (full≡full′ 21))

use₂₂ : full 22 ≡ full 22
use₂₂ = K.d₃
  where module K = Kit (full≡full′ 22) (sym (full≡full′ 22))

use₂₃ : full 23 ≡ full 23
use₂₃ = K.d₃
  where module K = Kit (full≡full′ 23) (sym (full≡full′ 23))

use₂₄ : full 24 ≡ full 24
use₂₄ = K.d₃
  where module K = Kit (full≡full′ 24) (sym (full≡full′ 24))

use₂₅ : full 25 ≡ full 25
use₂₅ = K.d₃
  where module K = Kit (full≡full′ 25) (sym (full≡full′ 25))

use₂₆ : full 26 ≡ full 26
use₂₆ = K.d₃
  where module K = Kit (full≡full′ 26) (sym (full≡full′ 26))

use₂₇ : full 27 ≡ full 27
use₂₇ = K.d₃
  where module K = Kit (full≡full′ 27) (sym (full≡full′ 27))

use₂₈ : full 28 ≡ full 28
use₂₈ = K.d₃
  where module K = Kit (full≡full′ 28) (sym (full≡full′ 28))

use₂₉ : full 29 ≡ full 29
use₂₉ = K.d₃
  where module K = Kit (full≡full′ 29) (sym (full≡full′ 29))

use₃₀ : full 30 ≡ full 30
use₃₀ = K.d₃
  where module K = Kit (full≡full′ 30) (sym (full≡full′ 30))

use₃₁ : full 31 ≡ full 31
use₃₁ = K.d₃
  where module K = Kit (full≡full′ 31) (sym (full≡full′ 31))

use₃₂ : full 32 ≡ full 32
use₃₂ = K.d₃
  where module K = Kit (full≡full′ 32) (sym (full≡full′ 32))

use₃₃ : full 33 ≡ full 33
use₃₃ = K.d₃
  where module K = Kit (full≡full′ 33) (sym (full≡full′ 33))

use₃₄ : full 34 ≡ full 34
use₃₄ = K.d₃
  where module K = Kit (full≡full′ 34) (sym (full≡full′ 34))

use₃₅ : full 35 ≡ full 35
use₃₅ = K.d₃
  where module K = Kit (full≡full′ 35) (sym (full≡full′ 35))

use₃₆ : full 36 ≡ full 36
use₃₆ = K.d₃
  where module K = Kit (full≡full′ 36) (sym (full≡full′ 36))

use₃₇ : full 37 ≡ full 37
use₃₇ = K.d₃
  where module K = Kit (full≡full′ 37) (sym (full≡full′ 37))

use₃₈ : full 38 ≡ full 38
use₃₈ = K.d₃
  where module K = Kit (full≡full′ 38) (sym (full≡full′ 38))

use₃₉ : full 39 ≡ full 39
use₃₉ = K.d₃
  where module K = Kit (full≡full′ 39) (sym (full≡full′ 39))

use₄₀ : full 40 ≡ full 40
use₄₀ = K.d₃
  where module K = Kit (full≡full′ 40) (sym (full≡full′ 40))

use₄₁ : full 41 ≡ full 41
use₄₁ = K.d₃
  where module K = Kit (full≡full′ 41) (sym (full≡full′ 41))

use₄₂ : full 42 ≡ full 42
use₄₂ = K.d₃
  where module K = Kit (full≡full′ 42) (sym (full≡full′ 42))

use₄₃ : full 43 ≡ full 43
use₄₃ = K.d₃
  where module K = Kit (full≡full′ 43) (sym (full≡full′ 43))

use₄₄ : full 44 ≡ full 44
use₄₄ = K.d₃
  where module K = Kit (full≡full′ 44) (sym (full≡full′ 44))

use₄₅ : full 45 ≡ full 45
use₄₅ = K.d₃
  where module K = Kit (full≡full′ 45) (sym (full≡full′ 45))

use₄₆ : full 46 ≡ full 46
use₄₆ = K.d₃
  where module K = Kit (full≡full′ 46) (sym (full≡full′ 46))

use₄₇ : full 47 ≡ full 47
use₄₇ = K.d₃
  where module K = Kit (full≡full′ 47) (sym (full≡full′ 47))

use₄₈ : full 48 ≡ full 48
use₄₈ = K.d₃
  where module K = Kit (full≡full′ 48) (sym (full≡full′ 48))
