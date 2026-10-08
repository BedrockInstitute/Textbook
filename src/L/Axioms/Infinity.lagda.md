```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The axiom of infinity in L
<!--zh-->
# L 中的无穷公理
<!--ja-->
# L における無限公理
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves the axiom of infinity in the constructible universe (`hasInfinityL`{.Agda}). The set `ω`{.Agda} of the hierarchy is constructible (`ω∈L`{.Agda}), and the resulting constructible set `ωʟ`{.Agda} has as members exactly the numerals of the constructible chain (`ω-specL`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中证明无穷公理 (`hasInfinityL`{.Agda})。累积层级中的集合 `ω`{.Agda} 是可构造的 (`ω∈L`{.Agda})，由此得到的可构造集合 `ωʟ`{.Agda} 恰以可构造链中的各数码为成员 (`ω-specL`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において無限公理を証明する (`hasInfinityL`{.Agda})。累積階層の集合 `ω`{.Agda} は構成可能であり (`ω∈L`{.Agda})、そこから得られる構成可能集合 `ωʟ`{.Agda} は、構成可能な鎖の数項をちょうど成員とする (`ω-specL`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Infinity {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯; hProp♯≡; ∣_∣♯; map♯; module Connectives )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
import FOL.ZFModel
open import FOL.ZFStructure using ( ZFStructure )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( sucV; ω; ω→; ω← )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL )
open import L.Ordinal {ℓ} Ωr using ( suc-ord; ω-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ωr using ( uniqueL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-fst )
```

```agda
open ZFStructure 𝒮ʟ
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
```

```agda
ω∈L : ⟨ isL ω ⟩
ω∈L = ∣ sucV ω , (suc-ord ω-ord , ord∈Lset-suc ω ω-ord) ∣♯

ωʟ : S
ωʟ = ω , ω∈L

isNumeralL : S → Ω♯ ℓ
isNumeralL x = ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ numeralL (lower n)

ω-specL : (x : S) → (x ∈ˢ ωʟ) ≡ isNumeralL x
ω-specL x = hProp♯≡
  (λ h → map♯ (λ t → lift (t .fst) , (t .snd ∙ sym (numeralL-fst (t .fst)))) (ω→ h))
  (λ h → ω← (map♯ (λ t → lower (t .fst) , (t .snd ∙ numeralL-fst (lower (t .fst)))) h))

hasInfinityL : isContr (SetOf isNumeralL)
hasInfinityL = uniqueL isNumeralL (ωʟ , ω-specL)
```
