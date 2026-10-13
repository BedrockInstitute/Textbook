{-# OPTIONS --safe --cubical --guardedness #-}
-- A-5, good: the same 48 definitions project the one lemma they use from the
-- generic module, with its parameters as arguments. Nothing is copied.
module Examples.A.A5Good where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree
open import Examples.Common.Kit

use₁ : full 1 ≡ full 1
use₁ = Kit.d₃ (full≡full′ 1) (sym (full≡full′ 1))

use₂ : full 2 ≡ full 2
use₂ = Kit.d₃ (full≡full′ 2) (sym (full≡full′ 2))

use₃ : full 3 ≡ full 3
use₃ = Kit.d₃ (full≡full′ 3) (sym (full≡full′ 3))

use₄ : full 4 ≡ full 4
use₄ = Kit.d₃ (full≡full′ 4) (sym (full≡full′ 4))

use₅ : full 5 ≡ full 5
use₅ = Kit.d₃ (full≡full′ 5) (sym (full≡full′ 5))

use₆ : full 6 ≡ full 6
use₆ = Kit.d₃ (full≡full′ 6) (sym (full≡full′ 6))

use₇ : full 7 ≡ full 7
use₇ = Kit.d₃ (full≡full′ 7) (sym (full≡full′ 7))

use₈ : full 8 ≡ full 8
use₈ = Kit.d₃ (full≡full′ 8) (sym (full≡full′ 8))

use₉ : full 9 ≡ full 9
use₉ = Kit.d₃ (full≡full′ 9) (sym (full≡full′ 9))

use₁₀ : full 10 ≡ full 10
use₁₀ = Kit.d₃ (full≡full′ 10) (sym (full≡full′ 10))

use₁₁ : full 11 ≡ full 11
use₁₁ = Kit.d₃ (full≡full′ 11) (sym (full≡full′ 11))

use₁₂ : full 12 ≡ full 12
use₁₂ = Kit.d₃ (full≡full′ 12) (sym (full≡full′ 12))

use₁₃ : full 13 ≡ full 13
use₁₃ = Kit.d₃ (full≡full′ 13) (sym (full≡full′ 13))

use₁₄ : full 14 ≡ full 14
use₁₄ = Kit.d₃ (full≡full′ 14) (sym (full≡full′ 14))

use₁₅ : full 15 ≡ full 15
use₁₅ = Kit.d₃ (full≡full′ 15) (sym (full≡full′ 15))

use₁₆ : full 16 ≡ full 16
use₁₆ = Kit.d₃ (full≡full′ 16) (sym (full≡full′ 16))

use₁₇ : full 17 ≡ full 17
use₁₇ = Kit.d₃ (full≡full′ 17) (sym (full≡full′ 17))

use₁₈ : full 18 ≡ full 18
use₁₈ = Kit.d₃ (full≡full′ 18) (sym (full≡full′ 18))

use₁₉ : full 19 ≡ full 19
use₁₉ = Kit.d₃ (full≡full′ 19) (sym (full≡full′ 19))

use₂₀ : full 20 ≡ full 20
use₂₀ = Kit.d₃ (full≡full′ 20) (sym (full≡full′ 20))

use₂₁ : full 21 ≡ full 21
use₂₁ = Kit.d₃ (full≡full′ 21) (sym (full≡full′ 21))

use₂₂ : full 22 ≡ full 22
use₂₂ = Kit.d₃ (full≡full′ 22) (sym (full≡full′ 22))

use₂₃ : full 23 ≡ full 23
use₂₃ = Kit.d₃ (full≡full′ 23) (sym (full≡full′ 23))

use₂₄ : full 24 ≡ full 24
use₂₄ = Kit.d₃ (full≡full′ 24) (sym (full≡full′ 24))

use₂₅ : full 25 ≡ full 25
use₂₅ = Kit.d₃ (full≡full′ 25) (sym (full≡full′ 25))

use₂₆ : full 26 ≡ full 26
use₂₆ = Kit.d₃ (full≡full′ 26) (sym (full≡full′ 26))

use₂₇ : full 27 ≡ full 27
use₂₇ = Kit.d₃ (full≡full′ 27) (sym (full≡full′ 27))

use₂₈ : full 28 ≡ full 28
use₂₈ = Kit.d₃ (full≡full′ 28) (sym (full≡full′ 28))

use₂₉ : full 29 ≡ full 29
use₂₉ = Kit.d₃ (full≡full′ 29) (sym (full≡full′ 29))

use₃₀ : full 30 ≡ full 30
use₃₀ = Kit.d₃ (full≡full′ 30) (sym (full≡full′ 30))

use₃₁ : full 31 ≡ full 31
use₃₁ = Kit.d₃ (full≡full′ 31) (sym (full≡full′ 31))

use₃₂ : full 32 ≡ full 32
use₃₂ = Kit.d₃ (full≡full′ 32) (sym (full≡full′ 32))

use₃₃ : full 33 ≡ full 33
use₃₃ = Kit.d₃ (full≡full′ 33) (sym (full≡full′ 33))

use₃₄ : full 34 ≡ full 34
use₃₄ = Kit.d₃ (full≡full′ 34) (sym (full≡full′ 34))

use₃₅ : full 35 ≡ full 35
use₃₅ = Kit.d₃ (full≡full′ 35) (sym (full≡full′ 35))

use₃₆ : full 36 ≡ full 36
use₃₆ = Kit.d₃ (full≡full′ 36) (sym (full≡full′ 36))

use₃₇ : full 37 ≡ full 37
use₃₇ = Kit.d₃ (full≡full′ 37) (sym (full≡full′ 37))

use₃₈ : full 38 ≡ full 38
use₃₈ = Kit.d₃ (full≡full′ 38) (sym (full≡full′ 38))

use₃₉ : full 39 ≡ full 39
use₃₉ = Kit.d₃ (full≡full′ 39) (sym (full≡full′ 39))

use₄₀ : full 40 ≡ full 40
use₄₀ = Kit.d₃ (full≡full′ 40) (sym (full≡full′ 40))

use₄₁ : full 41 ≡ full 41
use₄₁ = Kit.d₃ (full≡full′ 41) (sym (full≡full′ 41))

use₄₂ : full 42 ≡ full 42
use₄₂ = Kit.d₃ (full≡full′ 42) (sym (full≡full′ 42))

use₄₃ : full 43 ≡ full 43
use₄₃ = Kit.d₃ (full≡full′ 43) (sym (full≡full′ 43))

use₄₄ : full 44 ≡ full 44
use₄₄ = Kit.d₃ (full≡full′ 44) (sym (full≡full′ 44))

use₄₅ : full 45 ≡ full 45
use₄₅ = Kit.d₃ (full≡full′ 45) (sym (full≡full′ 45))

use₄₆ : full 46 ≡ full 46
use₄₆ = Kit.d₃ (full≡full′ 46) (sym (full≡full′ 46))

use₄₇ : full 47 ≡ full 47
use₄₇ = Kit.d₃ (full≡full′ 47) (sym (full≡full′ 47))

use₄₈ : full 48 ≡ full 48
use₄₈ = Kit.d₃ (full≡full′ 48) (sym (full≡full′ 48))
