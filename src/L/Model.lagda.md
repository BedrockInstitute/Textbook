```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe models ZFC
<!--zh-->
# 可构造宇宙是 ZFC 的模型
<!--ja-->
# 構成可能宇宙は ZFC のモデル
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter assembles the axioms proved in the preceding chapters into `L⊨ZF`{.Agda} and `L⊨ZFC`{.Agda}: the constructible universe, with its structure `𝒮ʟ`{.Agda}, is a model of Zermelo-Fraenkel set theory and, with the axiom of choice (`hasChoiceL`{.Agda}), of ZFC. Extensionality, foundation, the elementary constructions, infinity, separation, replacement and the power set each come from their own chapter. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把前面各章证明的公理汇集为 `L⊨ZF`{.Agda} 与 `L⊨ZFC`{.Agda}：可构造宇宙连同其结构 `𝒮ʟ`{.Agda} 是 ZF 的模型，加上选择公理 (`hasChoiceL`{.Agda}) 后是 ZFC 的模型。外延性、基础、基本构造、无穷、分离、替换与幂集各自来自对应的章节。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は前の諸章で証明された公理を `L⊨ZF`{.Agda} と `L⊨ZFC`{.Agda} にまとめる。構成可能宇宙はその構造 `𝒮ʟ`{.Agda} とともに ZF のモデルであり、選択公理 (`hasChoiceL`{.Agda}) を加えて ZFC のモデルである。外延性、基礎、基本的な構成、無限、分出、置換、冪集合は、それぞれ対応する章に由来する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Model {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
import FOL.ZFModel
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ )
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL; foundationL; hasEmptyL; hasPairL; hasUnionL )
open import L.Axioms.Numerals {ℓ} Ωr using ( numeralL; numeralL-zero; numeralL-suc )
open import L.Axioms.Infinity {ℓ} Ωr using ( hasInfinityL )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL; hasReplacementL )
open import L.Axioms.Power {ℓ} Ωr using ( hasPowerL )
open import L.Choice.Transversal {ℓ} Ωr using ( hasChoiceL )
```

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( isZFModel; isZFCModel )
```

```agda
L⊨ZF : isZFModel
L⊨ZF = record
  { extensional    = extensionalL
  ; foundation     = foundationL
  ; hasEmpty       = hasEmptyL
  ; hasPair        = hasPairL
  ; hasUnion       = hasUnionL
  ; hasSeparation  = hasSeparationL
  ; hasReplacement = hasReplacementL
  ; hasPower       = hasPowerL
  ; numeral        = numeralL
  ; numeral-zero   = numeralL-zero
  ; numeral-suc    = numeralL-suc
  ; hasInfinity    = hasInfinityL }

L⊨ZFC : isZFCModel
L⊨ZFC = record { zf = L⊨ZF ; hasChoice = hasChoiceL L⊨ZF }
```
