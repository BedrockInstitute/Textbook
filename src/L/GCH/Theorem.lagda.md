```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe satisfies GCH
<!--zh-->
# 可构造宇宙满足 GCH
<!--ja-->
# 構成可能宇宙は GCH を満たす
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves that the constructible universe satisfies the generalized continuum hypothesis (`L⊨GCH`{.Agda}), the statement `GCHStatement`{.Agda} for the model `sheafModelL`{.Agda} of ZF that the constructible universe forms in the sheaf reading. It feeds the stage counting (`stage-counted`{.Agda}), the bounded subset theorem (`internal-bounded-subset`{.Agda}) and the injection of successor cardinals into the power set (`succ-into-power`{.Agda}) to the assembly `gch-from-internal-bill`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing. Both are used to assemble the model `sheafModelL`{.Agda}, null resizing through the description principle that it implies (`NullResizing→Description`{.Agda}), and both are passed on to the chapters that prove the estimates.
<!--zh-->
本章证明可构造宇宙满足广义连续统假设 (`L⊨GCH`{.Agda})，即可构造宇宙在层读法中构成的 ZF 模型 `sheafModelL`{.Agda} 上的陈述 `GCHStatement`{.Agda}。证明把[层]{.term-ref #stage}的计数 (`stage-counted`{.Agda})、有界子集定理 (`internal-bounded-subset`{.Agda}) 与后继基数到幂集的单射 (`succ-into-power`{.Agda}) 交给装配引理 `gch-from-internal-bill`{.Agda}。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。二者都用于装配模型 `sheafModelL`{.Agda}，其中零化命题降级经由它所蕴涵的描述原理 (`NullResizing→Description`{.Agda}) 使用；二者也都被传给证明各项估计的章节。
<!--ja-->
本章は、構成可能宇宙が一般連続体仮説を満たすことを証明する (`L⊨GCH`{.Agda})。これは、構成可能宇宙が層の読み方でなす ZF のモデル `sheafModelL`{.Agda} に対する主張 `GCHStatement`{.Agda} である。段階の計数 (`stage-counted`{.Agda})、有界部分集合定理 (`internal-bounded-subset`{.Agda})、後続基数の冪集合への単射 (`succ-into-power`{.Agda}) を組み立て `gch-from-internal-bill`{.Agda} に渡す。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。どちらもモデル `sheafModelL`{.Agda} を組み立てるのに使われ、零化命題リサイズはそれが導く記述原理 (`NullResizing→Description`{.Agda}) を通して使われる。また、どちらも各評価を証明する章へ渡される。
<!--/-->

```agda
module L.GCH.Theorem {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import FOL.ZFStructure using ( sheafTruth; sheafExtracts; ↾-reflects )
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ )
open import V.Description using ( NullResizing→Description )
import FOL.ZFModel
import L.Constructible
import L.Axioms.Basic
import L.Axioms.Numerals
import L.Axioms.Infinity
import L.Axioms.Separation
import L.Axioms.Full
import L.Axioms.Power
open import L.GCH {ℓ} Ω♯r using ( GCHStatement )
open import L.GCH.Assembly {ℓ} nr Ω♯r using ( gch-from-internal-bill )
open import L.GCH.StageInjection {ℓ} nr Ω♯r using ( stage-counted )
open import L.GCH.SuccessorIntoPowerSet {ℓ} nr Ω♯r using ( succ-into-power )
open import L.GCH.BoundedSubset {ℓ} nr Ω♯r using ( internal-bounded-subset )
```

<!--en-->
## What is to be proved

The generalized continuum hypothesis compares two sets attached to an infinite internal cardinal `κ`{.Agda}: its power set and its successor cardinal. In this book, having the same size means having coded injections in both directions, so the hypothesis says that the power set of `κ`{.Agda} and the successor cardinal of `κ`{.Agda} inject into each other inside the constructible universe. For a proof that the constructible structure is a model of ZF, the type `GCHStatement`{.Agda} applied to that proof states exactly this. The power set is the one that the proof supplies, the internal power set of the constructible universe, and the successor cardinal is found as a sheaf existential, so no particular one is selected.

The statement `GCHStatement`{.Agda} is phrased in the sheaf reading of the constructible structure [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda}, so the model to which we apply it is the sheaf-reading model `sheafModelL`{.Agda}, assembled below from the axiom chapters. It takes both atoms. Ω♯-resizing builds the constructible universe, through the small types of members of sets, and with it the basic axioms hold. Separation and replacement for every formula and the power set, whose arguments quantify over the whole constructible universe, take the description principle, which null resizing implies. The statement `GCHStatement`{.Agda} itself needs only Ω♯-resizing, since it speaks of the constructible structure and of the power-set operation of whatever model is given.
<!--zh-->
## 要证明什么

广义连续统假设比较附属于无穷内部基数 `κ`{.Agda} 的两个集合：它的幂集与它的后继基数。在本书中，大小相同意味着在两个方向上都有编码单射，所以这个假设说：`κ`{.Agda} 的幂集与 `κ`{.Agda} 的后继基数在可构造宇宙内部互相单射。对于「可构造结构是 ZF 的模型」的一个证明，把 `GCHStatement`{.Agda} 应用于该证明，所得的类型陈述的正是这件事。幂集是该证明所提供的，即可构造宇宙的内部幂集，而后继基数是作为层化存在量化找到的，所以并未选出特定的一个。

陈述 `GCHStatement`{.Agda} 是在可构造结构 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} 的层读法中表述的，所以我们把它用于层读法中的模型 `sheafModelL`{.Agda}，它在下面由各公理章节装配而成。它接受两个原子。Ω♯ 降级借助集合的小成员类型构造可构造宇宙，有了它，基本公理便成立。对每个公式的分离与替换以及幂集，这些论证对整个可构造宇宙量化，它们接受描述原理，而零化命题降级蕴涵描述原理。陈述 `GCHStatement`{.Agda} 本身只需要 Ω♯ 降级，因为它谈论的是可构造结构，以及任何给定模型的幂集运算。
<!--ja-->
## 何を証明するか

一般連続体仮説は、無限な内部基数 `κ`{.Agda} に付随する二つの集合、すなわちその冪集合とその後続基数を比べる。本書では、大きさが等しいとは両方向の符号化された単射があることなので、この仮説は、`κ`{.Agda} の冪集合と `κ`{.Agda} の後続基数が構成可能宇宙の内部で互いに単射に入ることを述べる。構成可能構造が ZF のモデルであることの証明に対して、`GCHStatement`{.Agda} をその証明に適用した型が、まさにこれを述べる。冪集合はその証明が与えるもの、すなわち構成可能宇宙の内部の冪集合であり、後続基数は層化存在量化として見つかるので、特定のものは選ばれない。

主張 `GCHStatement`{.Agda} は構成可能構造 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} の層の読み方で述べられているので、これを適用するモデルは層の読み方のモデル `sheafModelL`{.Agda} であり、下で公理の章から組み立てる。これは二つの原子をとる。Ω♯ リサイズは集合の小さな成員の型を通して構成可能宇宙を構成し、それがあれば基本公理が成り立つ。すべての論理式についての分出と置換、および冪集合は、構成可能宇宙全体にわたって量化する議論であり、記述原理をとる。零化命題リサイズは記述原理を導く。主張 `GCHStatement`{.Agda} 自身は Ω♯ リサイズだけを必要とする。それが語るのは、構成可能構造と、与えられたモデルの冪集合の演算だからである。
<!--/-->

<!--en-->
## Three estimates and the assembly

Let `κ`{.Agda} be an infinite internal cardinal. The assembly proves that `κ`{.Agda} has a successor cardinal `δ`{.Agda} in the sheaf-existential sense, and combines three estimates for it. The bounded subset theorem places every member `y`{.Agda} of the power set of `κ`{.Agda} in the stage at an ordinal `β`{.Agda} that injects into `κ`{.Agda}. Since `δ`{.Agda} is a cardinal above `κ`{.Agda}, the ordinal `β`{.Agda} belongs to `δ`{.Agda}. Otherwise, by ordinal trichotomy, `δ`{.Agda} would be included in `β`{.Agda} and would inject into `κ`{.Agda}, which a cardinal that has `κ`{.Agda} as a member cannot do. So `y`{.Agda} lies in the stage at `δ`{.Agda}, the whole power set lies in that stage, and the stage estimate `stage-counted`{.Agda} injects that stage into `δ`{.Agda}. This gives the injection of the power set into `δ`{.Agda}. The estimate `succ-into-power`{.Agda} turns it into the reverse injection of `δ`{.Agda} into the power set.

The three estimates come from the chapters imported here. The estimates `stage-counted`{.Agda} and `internal-bounded-subset`{.Agda} concern the constructible universe alone. The estimate `succ-into-power`{.Agda} is relative to a model, because it concerns the power set that the model supplies. Each of the three chapters takes both atoms.
<!--zh-->
## 三项估计与装配

设 `κ`{.Agda} 是无穷内部基数。装配引理证明 `κ`{.Agda} 在层化存在量化的意义下有后继基数 `δ`{.Agda}，并为它结合三项估计。有界子集定理把 `κ`{.Agda} 的幂集的每个元素 `y`{.Agda} 放进以某个序数 `β`{.Agda} 为索引的层中，而 `β`{.Agda} 单射到 `κ`{.Agda}。由于 `δ`{.Agda} 是 `κ`{.Agda} 之上的基数，序数 `β`{.Agda} 属于 `δ`{.Agda}。否则由序数三分律，`δ`{.Agda} 包含于 `β`{.Agda}，从而单射到 `κ`{.Agda}，而以 `κ`{.Agda} 为元素的基数不可能这样。于是 `y`{.Agda} 落在 `δ`{.Agda} 处的层中，整个幂集都落在这一层中，层估计 `stage-counted`{.Agda} 再把这一层单射到 `δ`{.Agda}。这给出幂集到 `δ`{.Agda} 的单射。估计 `succ-into-power`{.Agda} 把它变成 `δ`{.Agda} 到幂集的反向单射。

三项估计来自这里所导入的各章。估计 `stage-counted`{.Agda} 与 `internal-bounded-subset`{.Agda} 只涉及可构造宇宙。估计 `succ-into-power`{.Agda} 是相对于模型的，因为它涉及模型所提供的幂集。这三章中的每一章都接受两个原子。
<!--ja-->
## 三つの評価と組み立て

`κ`{.Agda} を無限な内部基数とする。組み立ては、`κ`{.Agda} が層化存在量化の意味で後続基数 `δ`{.Agda} をもつことを証明し、それに対して三つの評価を組み合わせる。有界部分集合定理は、`κ`{.Agda} の冪集合の各要素 `y`{.Agda} を、`κ`{.Agda} へ単射に入る順序数 `β`{.Agda} を添字とする段階に置く。`δ`{.Agda} は `κ`{.Agda} より上の基数なので、順序数 `β`{.Agda} は `δ`{.Agda} に属する。そうでなければ、順序数の三分律により `δ`{.Agda} は `β`{.Agda} に含まれて `κ`{.Agda} へ単射に入ることになるが、`κ`{.Agda} を要素にもつ基数にはそれはできない。したがって `y`{.Agda} は `δ`{.Agda} での段階に入り、冪集合全体がこの段階に入る。段階の評価 `stage-counted`{.Agda} がこの段階を `δ`{.Agda} へ単射に入れ、冪集合から `δ`{.Agda} への単射が得られる。評価 `succ-into-power`{.Agda} は、それを `δ`{.Agda} から冪集合への逆向きの単射に変える。

三つの評価は、ここで導入した各章から来る。評価 `stage-counted`{.Agda} と `internal-bounded-subset`{.Agda} は構成可能宇宙だけに関わる。評価 `succ-into-power`{.Agda} は、モデルが与える冪集合に関わるので、モデルに相対的である。三つの章はいずれも二つの原子をとる。
<!--/-->

<!--en-->
## The model in the sheaf reading

The axiom chapters prove the axioms of ZF for [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} in the sheaf reading. The chapters of the basic axioms take Ω♯-resizing only. The abbreviations are private.
<!--zh-->
## 层读法中的模型

各公理章节在层读法中为 [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} 证明 ZF 的公理。基本公理的各章只接受 Ω♯ 降级。这些缩写是私有的。
<!--ja-->
## 層の読み方のモデル

公理の章は、層の読み方で [𝒮ʟ](L.Constructible.html#𝒮ʟ){.Agda} について ZF の公理を証明する。基本公理の章は Ω♯ リサイズだけをとる。これらの略記は非公開である。
<!--/-->

```agda
private module C  = L.Constructible {ℓ} Ω♯r
private module AB = L.Axioms.Basic {ℓ} Ω♯r
private module AN = L.Axioms.Numerals {ℓ} Ω♯r
private module AI = L.Axioms.Infinity {ℓ} Ω♯r
private module AS = L.Axioms.Separation {ℓ} Ω♯r
```

<!--en-->
The chapters on the full axioms take the description principle, which we obtain from null resizing by `NullResizing→Description`{.Agda}. The module `ModelL`{.Agda} is the vocabulary of models in the sheaf reading.
<!--zh-->
完整公理的章节接受描述原理，我们用 `NullResizing→Description`{.Agda} 从零化命题降级得到它。模块 `ModelL`{.Agda} 是层读法中模型的词汇。
<!--ja-->
完全な公理の章は記述原理をとり、それは `NullResizing→Description`{.Agda} によって零化命題リサイズから得る。モジュール `ModelL`{.Agda} は層の読み方でのモデルの語彙である。
<!--/-->

```agda
private module AF = L.Axioms.Full {ℓ} (NullResizing→Description nr) Ω♯r
private module AP = L.Axioms.Power {ℓ} (NullResizing→Description nr) Ω♯r
private module ModelL = FOL.ZFModel C.𝒮ʟ sheafTruth
```

<!--en-->
**Construction** (`sheafModelL`{.Agda}) The sheaf-reading model is the basic model assembled with its lift, field by field from the axiom chapters. Replacement is proved with the images given as data, and the sheaf reading extracts unique witnesses because the constructible sets form a sheaf (`C.isSheafL`{.Agda}).
<!--zh-->
**构造** (`sheafModelL`{.Agda}) 层读法中的模型是基本模型与其提升的合成，逐字段取自各公理章节。替换以作为数据给出的像来证明；由于可构造集合构成[层]{.term-ref #sheaf} (`C.isSheafL`{.Agda})，层读法能提取唯一的见证。
<!--ja-->
**構成** (`sheafModelL`{.Agda}) 層の読み方のモデルは、基本モデルとその持ち上げを、公理の章からフィールドごとに組み上げたものである。置換はデータとして与えた像で証明され、構成可能な集合が層をなす (`C.isSheafL`{.Agda}) ので、層の読み方は一意な証人を取り出せる。
<!--/-->

```agda
sheafModelL : ModelL.isZFModel
sheafModelL = ModelL.assembleBasic
  (record { extensional = AB.extensionalL ; foundation = AB.foundationL ; hasEmpty = AB.hasEmptyL
          ; hasPair = AB.hasPairL ; hasUnion = AB.hasUnionL ; hasSeparationΔ₀ = AS.separateΔ₀
```

<!--en-->
The numerals and infinity complete the basic model.
<!--zh-->
数码与无穷补全基本模型。
<!--ja-->
数項と無限が基本モデルを完成させる。
<!--/-->

```agda
          ; numeral = AN.numeralL ; numeral-zero = AN.numeralL-zero ; numeral-suc = AN.numeralL-suc
          ; hasInfinity = AI.hasInfinityL })
```

<!--en-->
The lift takes separation, replacement and the power set from the chapters on the full axioms.
<!--zh-->
提升从完整公理的各章取来分离、替换与幂集。
<!--ja-->
持ち上げは、分出、置換、冪集合を完全な公理の章から取る。
<!--/-->

```agda
  (record { hasSeparation = AF.hasSeparationL
          ; hasReplacement = ModelL.replacement-from-data (sheafExtracts C.isSheafL)
                               (↾-reflects {𝒮 = 𝒮ᵥ} {M = C.isL}) AF.hasReplacementL
          ; hasPower = AP.hasPowerL })
```

<!--en-->
## The theorem

**Theorem** (`L⊨GCH`{.Agda}) Under [null resizing]{.term-ref #null-resizing} and [Ω♯-resizing]{.term-ref #omega-not-not-resizing}, the constructible universe satisfies the generalized continuum hypothesis internally: for the model `sheafModelL`{.Agda}, the statement `GCHStatement`{.Agda} holds. This is the result that Origin states as Theorem 3.
<!--zh-->
## 定理

**定理** (`L⊨GCH`{.Agda}) 在[零化命题降级]{.term-ref #null-resizing}与 [Ω♯ 降级]{.term-ref #omega-not-not-resizing}之下，可构造宇宙在内部满足广义连续统假设：对模型 `sheafModelL`{.Agda}，陈述 `GCHStatement`{.Agda} 成立。这就是原点一章作为定理 3 陈述的结果。
<!--ja-->
## 定理

**定理** (`L⊨GCH`{.Agda}) [零化命題リサイズ]{.term-ref #null-resizing}と [Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}のもとで、構成可能宇宙は内部的に一般連続体仮説を満たす。モデル `sheafModelL`{.Agda} について、主張 `GCHStatement`{.Agda} が成り立つ。これは原点の章が定理 3 として述べている結果である。
<!--/-->

```agda
L⊨GCH : GCHStatement sheafModelL
```

<!--en-->
**Proof** The definition hands the assembly `gch-from-internal-bill`{.Agda} the model `sheafModelL`{.Agda}, the stage estimate `stage-counted`{.Agda}, the bounded subset theorem `internal-bounded-subset`{.Agda} and the reverse comparison `succ-into-power`{.Agda} for that model. The assembly proves the existence of successor cardinals itself and combines the rest as described above.
<!--zh-->
**证明** 定义把模型 `sheafModelL`{.Agda}、层估计 `stage-counted`{.Agda}、有界子集定理 `internal-bounded-subset`{.Agda}，以及该模型上的反向比较 `succ-into-power`{.Agda} 交给装配引理 `gch-from-internal-bill`{.Agda}。装配引理自己证明后继基数的存在，并把其余部分按上面所述结合起来。
<!--ja-->
**証明** 定義は、モデル `sheafModelL`{.Agda}、段階の評価 `stage-counted`{.Agda}、有界部分集合定理 `internal-bounded-subset`{.Agda}、そのモデルでの逆向きの比較 `succ-into-power`{.Agda} を組み立て `gch-from-internal-bill`{.Agda} に渡す。組み立ては後続基数の存在を自ら証明し、残りを上に述べたとおりに組み合わせる。
<!--/-->

```agda
L⊨GCH = gch-from-internal-bill sheafModelL stage-counted internal-bounded-subset
          (succ-into-power sheafModelL)
```

<!--en-->
## Recap

The generalized continuum hypothesis for the constructible universe follows from the model `sheafModelL`{.Agda} and three estimates: stage counting, bounded subsets and the injection of a successor cardinal into the power set. The theorem takes the two atoms of the book, null resizing and Ω♯-resizing, and nothing else. No excluded middle or choice principle is assumed in the metatheory. The classical reasoning that the proofs use happens inside the sheaves of null propositions, and the conclusions are sheaf existentials: the successor cardinal and the coded injections exist, and none is selected.
<!--zh-->
## 小结

可构造宇宙的广义连续统假设由模型 `sheafModelL`{.Agda} 和三项估计推出：层的计数、有界子集，以及后继基数到幂集的单射。该定理只接受本书的两个原子，即零化命题降级与 Ω♯ 降级，此外别无所取。元理论中不假设任何排中律或选择原理。证明所用的经典推理发生在零化命题的[层]{.term-ref #sheaf}之内，而结论是层化存在量化：后继基数与编码单射存在，但没有选出其中任何一个。
<!--ja-->
## まとめ

構成可能宇宙の一般連続体仮説は、モデル `sheafModelL`{.Agda} と三つの評価、すなわち段階の計数、有界部分集合、後続基数の冪集合への単射から従う。この定理がとるのは本書の二つの原子、零化命題リサイズと Ω♯ リサイズだけで、ほかには何もとらない。メタ理論には排中律も選択原理も仮定されない。証明が用いる古典的な推論は零化命題の[層]{.term-ref #sheaf}の内部で行われ、結論は層化存在量化である。後続基数と符号化された単射は存在するが、そのどれも選ばれない。
<!--/-->
