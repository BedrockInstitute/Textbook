{-# OPTIONS --safe --cubical --guardedness #-}
-- A-8, bad: 48 module-level applications. Each copies the 24 definitions of
-- Kit into this module, and the copies are serialized into its interface
-- (row Serialization in --profile=internal; compare the sizes of the two
-- interface files).
module Examples.A.A8Bad where

open import Cubical.Foundations.Prelude
open import Examples.Common.Tree
open import Examples.Common.Kit

module K₁ = Kit (full≡full′ 1) (sym (full≡full′ 1))

use₁ : full 1 ≡ full 1
use₁ = K₁.d₃

module K₂ = Kit (full≡full′ 2) (sym (full≡full′ 2))

use₂ : full 2 ≡ full 2
use₂ = K₂.d₃

module K₃ = Kit (full≡full′ 3) (sym (full≡full′ 3))

use₃ : full 3 ≡ full 3
use₃ = K₃.d₃

module K₄ = Kit (full≡full′ 4) (sym (full≡full′ 4))

use₄ : full 4 ≡ full 4
use₄ = K₄.d₃

module K₅ = Kit (full≡full′ 5) (sym (full≡full′ 5))

use₅ : full 5 ≡ full 5
use₅ = K₅.d₃

module K₆ = Kit (full≡full′ 6) (sym (full≡full′ 6))

use₆ : full 6 ≡ full 6
use₆ = K₆.d₃

module K₇ = Kit (full≡full′ 7) (sym (full≡full′ 7))

use₇ : full 7 ≡ full 7
use₇ = K₇.d₃

module K₈ = Kit (full≡full′ 8) (sym (full≡full′ 8))

use₈ : full 8 ≡ full 8
use₈ = K₈.d₃

module K₉ = Kit (full≡full′ 9) (sym (full≡full′ 9))

use₉ : full 9 ≡ full 9
use₉ = K₉.d₃

module K₁₀ = Kit (full≡full′ 10) (sym (full≡full′ 10))

use₁₀ : full 10 ≡ full 10
use₁₀ = K₁₀.d₃

module K₁₁ = Kit (full≡full′ 11) (sym (full≡full′ 11))

use₁₁ : full 11 ≡ full 11
use₁₁ = K₁₁.d₃

module K₁₂ = Kit (full≡full′ 12) (sym (full≡full′ 12))

use₁₂ : full 12 ≡ full 12
use₁₂ = K₁₂.d₃

module K₁₃ = Kit (full≡full′ 13) (sym (full≡full′ 13))

use₁₃ : full 13 ≡ full 13
use₁₃ = K₁₃.d₃

module K₁₄ = Kit (full≡full′ 14) (sym (full≡full′ 14))

use₁₄ : full 14 ≡ full 14
use₁₄ = K₁₄.d₃

module K₁₅ = Kit (full≡full′ 15) (sym (full≡full′ 15))

use₁₅ : full 15 ≡ full 15
use₁₅ = K₁₅.d₃

module K₁₆ = Kit (full≡full′ 16) (sym (full≡full′ 16))

use₁₆ : full 16 ≡ full 16
use₁₆ = K₁₆.d₃

module K₁₇ = Kit (full≡full′ 17) (sym (full≡full′ 17))

use₁₇ : full 17 ≡ full 17
use₁₇ = K₁₇.d₃

module K₁₈ = Kit (full≡full′ 18) (sym (full≡full′ 18))

use₁₈ : full 18 ≡ full 18
use₁₈ = K₁₈.d₃

module K₁₉ = Kit (full≡full′ 19) (sym (full≡full′ 19))

use₁₉ : full 19 ≡ full 19
use₁₉ = K₁₉.d₃

module K₂₀ = Kit (full≡full′ 20) (sym (full≡full′ 20))

use₂₀ : full 20 ≡ full 20
use₂₀ = K₂₀.d₃

module K₂₁ = Kit (full≡full′ 21) (sym (full≡full′ 21))

use₂₁ : full 21 ≡ full 21
use₂₁ = K₂₁.d₃

module K₂₂ = Kit (full≡full′ 22) (sym (full≡full′ 22))

use₂₂ : full 22 ≡ full 22
use₂₂ = K₂₂.d₃

module K₂₃ = Kit (full≡full′ 23) (sym (full≡full′ 23))

use₂₃ : full 23 ≡ full 23
use₂₃ = K₂₃.d₃

module K₂₄ = Kit (full≡full′ 24) (sym (full≡full′ 24))

use₂₄ : full 24 ≡ full 24
use₂₄ = K₂₄.d₃

module K₂₅ = Kit (full≡full′ 25) (sym (full≡full′ 25))

use₂₅ : full 25 ≡ full 25
use₂₅ = K₂₅.d₃

module K₂₆ = Kit (full≡full′ 26) (sym (full≡full′ 26))

use₂₆ : full 26 ≡ full 26
use₂₆ = K₂₆.d₃

module K₂₇ = Kit (full≡full′ 27) (sym (full≡full′ 27))

use₂₇ : full 27 ≡ full 27
use₂₇ = K₂₇.d₃

module K₂₈ = Kit (full≡full′ 28) (sym (full≡full′ 28))

use₂₈ : full 28 ≡ full 28
use₂₈ = K₂₈.d₃

module K₂₉ = Kit (full≡full′ 29) (sym (full≡full′ 29))

use₂₉ : full 29 ≡ full 29
use₂₉ = K₂₉.d₃

module K₃₀ = Kit (full≡full′ 30) (sym (full≡full′ 30))

use₃₀ : full 30 ≡ full 30
use₃₀ = K₃₀.d₃

module K₃₁ = Kit (full≡full′ 31) (sym (full≡full′ 31))

use₃₁ : full 31 ≡ full 31
use₃₁ = K₃₁.d₃

module K₃₂ = Kit (full≡full′ 32) (sym (full≡full′ 32))

use₃₂ : full 32 ≡ full 32
use₃₂ = K₃₂.d₃

module K₃₃ = Kit (full≡full′ 33) (sym (full≡full′ 33))

use₃₃ : full 33 ≡ full 33
use₃₃ = K₃₃.d₃

module K₃₄ = Kit (full≡full′ 34) (sym (full≡full′ 34))

use₃₄ : full 34 ≡ full 34
use₃₄ = K₃₄.d₃

module K₃₅ = Kit (full≡full′ 35) (sym (full≡full′ 35))

use₃₅ : full 35 ≡ full 35
use₃₅ = K₃₅.d₃

module K₃₆ = Kit (full≡full′ 36) (sym (full≡full′ 36))

use₃₆ : full 36 ≡ full 36
use₃₆ = K₃₆.d₃

module K₃₇ = Kit (full≡full′ 37) (sym (full≡full′ 37))

use₃₇ : full 37 ≡ full 37
use₃₇ = K₃₇.d₃

module K₃₈ = Kit (full≡full′ 38) (sym (full≡full′ 38))

use₃₈ : full 38 ≡ full 38
use₃₈ = K₃₈.d₃

module K₃₉ = Kit (full≡full′ 39) (sym (full≡full′ 39))

use₃₉ : full 39 ≡ full 39
use₃₉ = K₃₉.d₃

module K₄₀ = Kit (full≡full′ 40) (sym (full≡full′ 40))

use₄₀ : full 40 ≡ full 40
use₄₀ = K₄₀.d₃

module K₄₁ = Kit (full≡full′ 41) (sym (full≡full′ 41))

use₄₁ : full 41 ≡ full 41
use₄₁ = K₄₁.d₃

module K₄₂ = Kit (full≡full′ 42) (sym (full≡full′ 42))

use₄₂ : full 42 ≡ full 42
use₄₂ = K₄₂.d₃

module K₄₃ = Kit (full≡full′ 43) (sym (full≡full′ 43))

use₄₃ : full 43 ≡ full 43
use₄₃ = K₄₃.d₃

module K₄₄ = Kit (full≡full′ 44) (sym (full≡full′ 44))

use₄₄ : full 44 ≡ full 44
use₄₄ = K₄₄.d₃

module K₄₅ = Kit (full≡full′ 45) (sym (full≡full′ 45))

use₄₅ : full 45 ≡ full 45
use₄₅ = K₄₅.d₃

module K₄₆ = Kit (full≡full′ 46) (sym (full≡full′ 46))

use₄₆ : full 46 ≡ full 46
use₄₆ = K₄₆.d₃

module K₄₇ = Kit (full≡full′ 47) (sym (full≡full′ 47))

use₄₇ : full 47 ≡ full 47
use₄₇ = K₄₇.d₃

module K₄₈ = Kit (full≡full′ 48) (sym (full≡full′ 48))

use₄₈ : full 48 ≡ full 48
use₄₈ = K₄₈.d₃
