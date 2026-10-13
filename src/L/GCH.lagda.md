```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The generalized continuum hypothesis inside L
<!--zh-->
# L 内部的广义连续统假设
<!--ja-->
# L の内部における一般連続体仮説
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter formulates the generalized continuum hypothesis for the constructible universe (`GCHStatement`{.Agda}): for every infinite internal cardinal there is a successor cardinal, in the sense of the sheaf existential, with coded injections in both directions between it and the power set that the model supplies. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章为可构造宇宙陈述广义连续统假设 (`GCHStatement`{.Agda})：对每个无穷的内部基数，在层化存在量化的意义下存在一个后继基数，它与模型所给出的幂集之间在两个方向上都有编码单射。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、構成可能宇宙に対する一般連続体仮説を述べる (`GCHStatement`{.Agda})。無限な内部基数ごとに、層化存在量化の意味で後続基数が存在し、それとモデルが与える冪集合の間に両方向の符号化された単射がある。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.GCH {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( ω )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; module Stable )
open import L.Cardinal {ℓ} Ω♯r using ( IsCardinalL; InjL; SuccCardL )
```

<!--en-->
## The statement

Inside `L`, the generalized continuum hypothesis compares two sets attached to every infinite internal cardinal `κ`{.Agda}: its power set and its successor cardinal. In this development, having the same size is expressed by internal coded injections in both directions, `InjL`{.Agda}. The hypothesis therefore says that the power set of `κ`{.Agda} and the successor cardinal of `κ`{.Agda} inject into each other inside `L`. This chapter formulates that comparison, using the power set that the model itself supplies.

The quantifier ranges over `S`{.Agda}, the carrier of the constructible structure, so an element is a set of the hierarchy together with a certificate that it is constructible. Membership in `ω`{.Agda} is read through the underlying type `x ∈ᵗ y`{.Agda} of the membership of the hierarchy, and its negation will say that a cardinal is infinite. The module `ModelL`{.Agda} collects the notions of a model of ZF over the constructible structure `Stable.𝒮ʟ`{.Agda} of the stable reading, the reading in which the model theorems of the constructible universe are stated. Its carrier is the same type `S`{.Agda}, so the internal notions of the statement, read in the sheaf reading as in the chapters on cardinals, apply to the sets of the model.
<!--zh-->
## 陈述

在 `L` 内部，广义连续统假设比较附属于每个无穷内部基数 `κ`{.Agda} 的两个集合：它的幂集和它的后继基数。在本书中，「大小相同」由两个方向上的内部编码单射 `InjL`{.Agda} 来表达。所以这个假设说：`κ`{.Agda} 的幂集与 `κ`{.Agda} 的后继基数在 `L` 内部互相单射。本章用模型自己提供的幂集来陈述这一比较。

量词取遍 `S`{.Agda}，即可构造结构的载体，所以元素是[层级]{.term-ref #hierarchy}的一个集合连同它可构造的证书。属于 `ω`{.Agda} 通过[层级]{.term-ref #hierarchy}成员关系的底层类型 `x ∈ᵗ y`{.Agda} 来读，它的否定将表示基数是无穷的。模块 `ModelL`{.Agda} 汇集了稳定读法中的可构造结构 `Stable.𝒮ʟ`{.Agda} 上 ZF 模型的各个概念，可构造宇宙的模型定理正是在这种读法中陈述的。它的载体是同一个类型 `S`{.Agda}，所以陈述中的内部概念 (与基数各章一样按层读法来读) 适用于模型的集合。
<!--ja-->
## 主張

`L` の内部で、一般連続体仮説は、無限な内部基数 `κ`{.Agda} ごとに付随する二つの集合、すなわちその冪集合とその後続基数を比べる。本書では、同じ大きさをもつことは、両方向の内部の符号化された単射 `InjL`{.Agda} で表される。したがってこの仮説は、`κ`{.Agda} の冪集合と `κ`{.Agda} の後続基数が `L` の内部で互いに単射に入ることを述べる。本章は、この比較を、モデル自身が与える冪集合を用いて定式化する。

量化子は `S`{.Agda}、すなわち構成可能構造の台を走るので、要素は階層の集合と、それが構成可能であることの証明書の対である。`ω`{.Agda} への帰属は階層の帰属関係の基礎型 `x ∈ᵗ y`{.Agda} を通して読まれ、その否定が基数の無限性を表す。モジュール `ModelL`{.Agda} は、安定な読み方での構成可能構造 `Stable.𝒮ʟ`{.Agda} の上の ZF のモデルの概念をまとめる。構成可能宇宙のモデルの定理はこの読み方で述べられる。その台は同じ型 `S`{.Agda} なので、主張の内部の概念 (基数の章と同じく層の読み方で読む) はモデルの集合に適用できる。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ using ( S )

module ModelL = FOL.ZFModel Stable.𝒮ʟ stableTruth
```

<!--en-->
**Definition** (`GCHStatement`{.Agda}) A model of ZF supplies its own power-set operation. For a proof `zf`{.Agda} that the constructible structure is a model of ZF, the notation `𝒫 κ`{.Agda} denotes the set that the power-set axiom of that model assigns to `κ`{.Agda}, so every set and every membership assertion in the comparison stays internal to the constructible structure. The statement therefore takes such a proof as its argument, and it speaks about an arbitrary constructible set `κ`{.Agda}.
<!--zh-->
**定义** (`GCHStatement`{.Agda}) ZF 的模型自带幂集运算。对于「可构造结构是 ZF 的模型」的证明 `zf`{.Agda}，记号 `𝒫 κ`{.Agda} 表示该模型的幂集公理赋予 `κ`{.Agda} 的集合，所以比较中的每个集合和每个成员关系断言都留在可构造结构之内。因此这个陈述以这样一个证明为参数，并谈论任意的可构造集合 `κ`{.Agda}。
<!--ja-->
**定義** (`GCHStatement`{.Agda}) ZF のモデルは自前の冪集合の演算を与える。構成可能構造が ZF のモデルであることの証明 `zf`{.Agda} に対して、記号 `𝒫 κ`{.Agda} は、そのモデルの冪集合の公理が `κ`{.Agda} に割り当てる集合を表すので、比較に現れるすべての集合とすべての帰属の主張は構成可能構造の内部に留まる。したがってこの主張はそのような証明を引数にとり、任意の構成可能集合 `κ`{.Agda} について語る。
<!--/-->

```agda
GCHStatement : ModelL.isZFModel → Type (ℓ-suc ℓ)
GCHStatement zf =
  (κ : S)
```

<!--en-->
The first two hypotheses on `κ`{.Agda} say that its underlying set is an ordinal and that it is an internal cardinal: for every member `δ`{.Agda} of `κ`{.Agda}, there is no internal coded injection from `κ`{.Agda} into `δ`{.Agda}.
<!--zh-->
对 `κ`{.Agda} 的前两个假设是：它的[底层]{.gloss}集合是序数，并且它是内部基数，即对 `κ`{.Agda} 的每个成员 `δ`{.Agda}，不存在从 `κ`{.Agda} 到 `δ`{.Agda} 的内部编码单射。
<!--ja-->
`κ`{.Agda} についての最初の二つの仮定は、その基礎となる集合が順序数であること、そして内部の基数であることである。すなわち、`κ`{.Agda} の各要素 `δ`{.Agda} について、`κ`{.Agda} から `δ`{.Agda} への内部の符号化された単射は存在しない。
<!--/-->

```agda
  → IsOrd (κ .fst)
  → IsCardinalL κ
```

<!--en-->
The last hypothesis says that `κ`{.Agda} is not a member of `ω`{.Agda}. For an ordinal this means that `κ`{.Agda} is not finite. Together the three hypotheses say that `κ`{.Agda} is an infinite internal cardinal.
<!--zh-->
最后一个假设说 `κ`{.Agda} 不属于 `ω`{.Agda}。对序数而言，这意味着 `κ`{.Agda} 不是有限的。三个假设合起来说明 `κ`{.Agda} 是无穷的内部基数。
<!--ja-->
最後の仮定は、`κ`{.Agda} が `ω`{.Agda} に属さないことである。順序数については、これは `κ`{.Agda} が有限でないことを意味する。三つの仮定を合わせると、`κ`{.Agda} は無限な内部基数である。
<!--/-->

```agda
  → (κ .fst ∈ᵗ ω → ⊥₀)
```

<!--en-->
The conclusion is a sheaf existential: an internal successor cardinal `δ`{.Agda} of `κ`{.Agda} exists, together with internal coded injections from `𝒫 κ`{.Agda} to `δ`{.Agda} and from `δ`{.Agda} to `𝒫 κ`{.Agda}. This pair of comparisons is the form in which the development states that two sets have the same size. The outer sheaf existential does not choose a particular `δ`{.Agda}, and each occurrence of `InjL`{.Agda} retains only the existence of a suitable constructible code.
<!--zh-->
结论是一个层化存在量化：存在 `κ`{.Agda} 的内部后继基数 `δ`{.Agda}，并且存在从 `𝒫 κ`{.Agda} 到 `δ`{.Agda}、从 `δ`{.Agda} 到 `𝒫 κ`{.Agda} 的内部编码单射。这一对比较是本书陈述两个集合大小相同的形式。外层的层化存在量化不挑选具体的 `δ`{.Agda}，而每个 `InjL`{.Agda} 只保留合适的可构造编码的存在。
<!--ja-->
結論は層化存在量化である。`κ`{.Agda} の内部の後続基数 `δ`{.Agda} が存在し、`𝒫 κ`{.Agda} から `δ`{.Agda} への、また `δ`{.Agda} から `𝒫 κ`{.Agda} への内部の符号化された単射がある。この一対の比較が、本書で二つの集合の大きさが等しいことを述べる形である。外側の層化存在量化は特定の `δ`{.Agda} を選ばず、各 `InjL`{.Agda} は適切な構成可能な符号の存在だけを保つ。
<!--/-->

```agda
  → ∥ Σ[ δ ∶ S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ)) ∥♯[ ℓ ]
```

<!--en-->
The power-set operation `𝒫`{.Agda} is brought into scope from the model proof `zf`{.Agda}.
<!--zh-->
幂集运算 `𝒫`{.Agda} 从模型的证明 `zf`{.Agda} 中引入。
<!--ja-->
冪集合の演算 `𝒫`{.Agda} は、モデルの証明 `zf`{.Agda} から導入される。
<!--/-->

```agda
  where open ModelL.isZFModel zf using ( 𝒫 )
```

<!--en-->
## Recap

The type `GCHStatement`{.Agda} formulates the generalized continuum hypothesis for the constructible universe. Given a proof `zf`{.Agda} that the constructible structure is a model of ZF, it asserts that every infinite internal cardinal `κ`{.Agda} has a successor cardinal `δ`{.Agda}, in the sense of the sheaf existential, such that `𝒫 κ`{.Agda} and `δ`{.Agda} inject into each other by coded injections, `InjL`{.Agda}. Thus the hypothesis compares the power set with the successor cardinal entirely through the notions of the constructible structure.
<!--zh-->
## 小结

类型 `GCHStatement`{.Agda} 为可构造宇宙陈述广义连续统假设。给定「可构造结构是 ZF 的模型」的证明 `zf`{.Agda}，它断言每个无穷的内部基数 `κ`{.Agda} 在层化存在量化的意义下有后继基数 `δ`{.Agda}，使得 `𝒫 κ`{.Agda} 与 `δ`{.Agda} 通过编码单射 `InjL`{.Agda} 互相单射。因此这个假设完全通过可构造结构自己的概念，比较幂集与后继基数。
<!--ja-->
## まとめ

型 `GCHStatement`{.Agda} は、構成可能宇宙に対する一般連続体仮説を定式化する。構成可能構造が ZF のモデルであることの証明 `zf`{.Agda} が与えられたとき、すべての無限な内部基数 `κ`{.Agda} が、層化存在量化の意味で後続基数 `δ`{.Agda} をもち、`𝒫 κ`{.Agda} と `δ`{.Agda} が符号化された単射 `InjL`{.Agda} によって互いに単射に入ると主張する。したがってこの仮説は、冪集合と後続基数を、完全に構成可能構造自身の概念を通して比べる。
<!--/-->
