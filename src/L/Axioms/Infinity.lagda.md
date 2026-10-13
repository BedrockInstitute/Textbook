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
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves the axiom of infinity in the constructible universe (`hasInfinityL`{.Agda}). The set `ω`{.Agda} of the hierarchy is constructible (`ω∈L`{.Agda}), and the resulting constructible set `ωʟ`{.Agda} has as members exactly the numerals of the constructible chain (`ω-specL`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章在可构造宇宙中证明无穷公理 (`hasInfinityL`{.Agda})。累积层级中的集合 `ω`{.Agda} 是可构造的 (`ω∈L`{.Agda})，由此得到的可构造集合 `ωʟ`{.Agda} 恰以可构造链中的各数码为成员 (`ω-specL`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構成可能宇宙において無限公理を証明する (`hasInfinityL`{.Agda})。累積階層の集合 `ω`{.Agda} は構成可能であり (`ω∈L`{.Agda})、そこから得られる構成可能集合 `ωʟ`{.Agda} は、構成可能な鎖の数項をちょうど成員とする (`ω-specL`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Axioms.Infinity {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( hProp♯; hProp♯≡; ∣_∣♯; map♯; module Connectives )
import FOL.ZFModel
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import V.Constructions {ℓ} Ω♯r using ( sucV; ω; ω→; ω← )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL )
open import L.Ordinal {ℓ} Ω♯r using ( suc-ord; ω-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ω♯r using ( uniqueL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
```

<!--en-->
## Collecting the numerals

The preceding chapter produced the numerals of `L` one at a time, each as a constructible set. The axiom of infinity asks for more: a single set whose members are exactly these numerals. The hierarchy already has such a set, `ω`{.Agda}, so the task is to show that `ω`{.Agda} is constructible and that its members, read in `L`, are the numerals of `L`. We open the structure of `L`, the connectives of null propositions, and the named axiom `Infinity`{.Agda}, which asks that the class of the numerals of a chain be realized by a unique set.
<!--zh-->
## 收集数码

上一章逐个产生了 `L` 的数码，每个都是可构造集合。无穷公理要求更多：存在一个集合，其成员恰是这些数码。[层级]{.term-ref #hierarchy}中已经有这样的集合 `ω`{.Agda}，所以任务是证明 `ω`{.Agda} 是可构造的，并证明它的成员在 `L` 中读出时就是 `L` 的数码。我们打开 `L` 的结构、零化命题的联结词，以及具名公理 `Infinity`{.Agda}：它要求一条链的数码所成的类由唯一的集合实现。
<!--ja-->
## 数項を集める

前章は `L` の数項を一つずつ、それぞれ構成可能集合として作った。無限公理が求めるのはそれ以上である。成員がちょうどこれらの数項であるような一つの集合が要る。階層にはすでにそのような集合 `ω`{.Agda} があるので、課題は、`ω`{.Agda} が構成可能であること、およびその成員を `L` で読むと `L` の数項になることを示すことである。`L` の構造、零化命題の結合子、名前つきの公理 `Infinity`{.Agda} を開く。`Infinity`{.Agda} は、列の数項からなるクラスがただ一つの集合で実現されることを求める。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( Infinity )
```

<!--en-->
## The set ω is constructible

A set is constructible when it lies in some stage with an ordinal index. The set `ω`{.Agda} is an ordinal, so its successor is an ordinal as well, and every ordinal appears at the stage indexed by its successor. This gives the witness for constructibility.

**Lemma** (`ω∈L`{.Agda}) The set `ω`{.Agda} is constructible. The ordinal index is `sucV ω`{.Agda}, which is an ordinal by `suc-ord`{.Agda} applied to `ω-ord`{.Agda}, and `ord∈Lset-suc`{.Agda} places `ω`{.Agda} in the stage of that index.
<!--zh-->
## 集合 ω 是可构造的

一个集合若落在某个以序数为索引的[层]{.term-ref #stage}中，它就是可构造的。集合 `ω`{.Agda} 是序数，所以它的后继也是序数，而每个序数都出现在以其后继为索引的[层]{.term-ref #stage}中。这给出了可构造性的见证。

**引理** (`ω∈L`{.Agda}) 集合 `ω`{.Agda} 是可构造的。序数索引取 `sucV ω`{.Agda}，对 `ω-ord`{.Agda} 应用 `suc-ord`{.Agda} 知它是序数，而 `ord∈Lset-suc`{.Agda} 把 `ω`{.Agda} 放进该索引的[层]{.term-ref #stage}中。
<!--ja-->
## 集合 ω は構成可能である

ある集合が順序数を添字とするどこかの段階に属するとき、その集合は構成可能である。集合 `ω`{.Agda} は順序数なので、その後者も順序数であり、すべての順序数はその後者を添字とする段階に現れる。これが構成可能性の証拠を与える。

**補題** (`ω∈L`{.Agda}) 集合 `ω`{.Agda} は構成可能である。順序数の添字は `sucV ω`{.Agda} であり、`ω-ord`{.Agda} に `suc-ord`{.Agda} を適用して順序数であることが分かる。`ord∈Lset-suc`{.Agda} が `ω`{.Agda} をその添字の段階に置く。
<!--/-->

```agda
ω∈L : ⟨ isL ω ⟩
ω∈L = ∣ sucV ω , (suc-ord ω-ord , ord∈Lset-suc ω ω-ord) ∣♯
```

<!--en-->
**Construction** (`ωʟ`{.Agda}) Pairing `ω`{.Agda} with its certificate gives an element of the carrier, the constructible set `ωʟ`{.Agda}. Its underlying set is `ω`{.Agda} by construction.
<!--zh-->
**构造** (`ωʟ`{.Agda}) 把 `ω`{.Agda} 与它的证书配成对，得到载体的一个元素，即可构造集合 `ωʟ`{.Agda}。按构造，它的[底层]{.gloss}集合就是 `ω`{.Agda}。
<!--ja-->
**構成** (`ωʟ`{.Agda}) `ω`{.Agda} をその証明書と対にすると台の要素、すなわち構成可能集合 `ωʟ`{.Agda} が得られる。その基礎となる集合は構成から `ω`{.Agda} である。
<!--/-->

```agda
ωʟ : S
ωʟ = ω , ω∈L
```

<!--en-->
## The members of ωʟ

The class to be realized contains the sets that equal some numeral of `L`. It is an existential statement over the natural numbers, written with the sheaf existential so that it is again a null proposition. The numbers are lifted to the universe level of the carrier, because the sheaf existential quantifies over a type at that level, and `lower`{.Agda} returns them to the ordinary index of `numeralL`{.Agda}.

**Definition** (`isNumeralL`{.Agda}) A set `x`{.Agda} satisfies `isNumeralL x`{.Agda} when it equals `numeralL n`{.Agda} for some natural number `n`{.Agda}.
<!--zh-->
## ωʟ 的成员

待实现的类包含所有等于 `L` 的某个数码的集合。它是自然数上的存在陈述，用层化存在量化写出，因而它仍是零化命题。自然数被提升到载体所在的宇宙等级，因为层化存在量化需要在该等级的类型上量化，而 `lower`{.Agda} 把它们带回 `numeralL`{.Agda} 的普通索引。

**定义** (`isNumeralL`{.Agda}) 集合 `x`{.Agda} 满足 `isNumeralL x`{.Agda}，当且仅当存在自然数 `n`{.Agda} 使得 `x`{.Agda} 等于 `numeralL n`{.Agda}。
<!--ja-->
## ωʟ の成員

実現すべきクラスは、`L` のある数項に等しい集合からなる。これは自然数についての存在的な主張であり、層化存在量化で書かれるので、やはり零化命題である。自然数は台の宇宙レベルに持ち上げられる。層化存在量化はそのレベルの型の上で量化するからであり、`lower`{.Agda} がそれらを `numeralL`{.Agda} の通常の添字に戻す。

**定義** (`isNumeralL`{.Agda}) 集合 `x`{.Agda} が `isNumeralL x`{.Agda} を満たすのは、ある自然数 `n`{.Agda} について `x`{.Agda} が `numeralL n`{.Agda} に等しいときである。
<!--/-->

```agda
isNumeralL : S → hProp♯ ℓ (ℓ-suc ℓ)
isNumeralL x = ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ numeralL (lower n)
```

<!--en-->
**Lemma** (`ω-specL`{.Agda}) For every constructible set `x`{.Agda}, membership in `ωʟ`{.Agda} equals the proposition `isNumeralL x`{.Agda}. Since both sides are null propositions, an equation between them follows from a pair of implications, by `hProp♯≡`{.Agda}.
<!--zh-->
**引理** (`ω-specL`{.Agda}) 对每个可构造集合 `x`{.Agda}，属于 `ωʟ`{.Agda} 与命题 `isNumeralL x`{.Agda} 相等。两边都是零化命题，所以由 `hProp♯≡`{.Agda}，一对蕴含就给出它们之间的等式。
<!--ja-->
**補題** (`ω-specL`{.Agda}) すべての構成可能集合 `x`{.Agda} について、`ωʟ`{.Agda} への所属は命題 `isNumeralL x`{.Agda} に等しい。両辺は零化命題なので、`hProp♯≡`{.Agda} により、一対の含意から両者の間の等式が得られる。
<!--/-->

```agda
ω-specL : (x : S) → (x ∈ˢ ωʟ) ≡ isNumeralL x
```

<!--en-->
**Proof** Forward, a member `h`{.Agda} of `ω`{.Agda} is unfolded by `ω→`{.Agda} into a number `n`{.Agda} with `x`{.Agda} equal to the numeral of `n`{.Agda} in the hierarchy. Composing this equation with the reverse of `numeralL-fst`{.Agda} identifies `x`{.Agda} with `numeralL n`{.Agda}, and `map♯`{.Agda} applies this under the sheaf existential, after lifting `n`{.Agda}. Backward, a number `n`{.Agda} with `x`{.Agda} equal to `numeralL n`{.Agda} gives, by `numeralL-fst`{.Agda}, an equation of `x`{.Agda} with the numeral of `n`{.Agda}, and `ω←`{.Agda} turns it into membership in `ω`{.Agda}.
<!--zh-->
**证明** 正向：`ω`{.Agda} 的成员 `h`{.Agda} 经 `ω→`{.Agda} 展开为一个数 `n`{.Agda}，使 `x`{.Agda} 在[层级]{.term-ref #hierarchy}中等于 `n`{.Agda} 的数码。把这个等式与 `numeralL-fst`{.Agda} 的逆复合，就把 `x`{.Agda} 等同于 `numeralL n`{.Agda}，而 `map♯`{.Agda} 在提升 `n`{.Agda} 之后，把这一步施行于层化存在量化之下。反向：数 `n`{.Agda} 使 `x`{.Agda} 等于 `numeralL n`{.Agda}，由 `numeralL-fst`{.Agda} 得到 `x`{.Agda} 与 `n`{.Agda} 的数码之间的等式，再由 `ω←`{.Agda} 变成属于 `ω`{.Agda}。
<!--ja-->
**証明** 順方向では、`ω`{.Agda} の成員 `h`{.Agda} を `ω→`{.Agda} で展開すると、階層で `x`{.Agda} が `n`{.Agda} の数項に等しいような数 `n`{.Agda} が得られる。この等式に `numeralL-fst`{.Agda} の逆を合成すると `x`{.Agda} が `numeralL n`{.Agda} と同一視され、`map♯`{.Agda} が、`n`{.Agda} を持ち上げたうえで、この操作を層化存在量化の下に適用する。逆方向では、`x`{.Agda} が `numeralL n`{.Agda} に等しい数 `n`{.Agda} から、`numeralL-fst`{.Agda} により `x`{.Agda} と `n`{.Agda} の数項の等式が得られ、`ω←`{.Agda} がそれを `ω`{.Agda} への所属に変える。
<!--/-->

```agda
ω-specL x = hProp♯≡
  (λ h → map♯ (λ t → lift (t .fst) , (t .snd ∙ sym (numeralL-fst (t .fst)))) (ω→ h))
  (λ h → ω← (map♯ (λ t → lower (t .fst) , (t .snd ∙ numeralL-fst (lower (t .fst)))) h))
```

<!--en-->
## The axiom

The pair `ωʟ`{.Agda} with `ω-specL`{.Agda} realizes the class `isNumeralL`{.Agda}. By extensionality in `L`, any two realizers of a class are equal, which is the content of `uniqueL`{.Agda}. So the realizer is unique, and unique existence is the form in which the model states each set existence axiom.

**Theorem** (`hasInfinityL`{.Agda}) There is exactly one constructible set whose members are the numerals of `L`.
<!--zh-->
## 公理

序对 `ωʟ`{.Agda} 与 `ω-specL`{.Agda} 实现了类 `isNumeralL`{.Agda}。由 `L` 中的外延性，一个类的任意两个实现者相等，这正是 `uniqueL`{.Agda} 的内容。于是实现者唯一，而唯一存在正是模型陈述每条集合存在公理的形式。

**定理** (`hasInfinityL`{.Agda}) 恰有一个可构造集合，其成员是 `L` 的各个数码。
<!--ja-->
## 公理

対 `ωʟ`{.Agda} と `ω-specL`{.Agda} はクラス `isNumeralL`{.Agda} を実現する。`L` の外延性により、クラスの任意の二つの実現者は等しく、これが `uniqueL`{.Agda} の内容である。したがって実現者は一意であり、一意存在はモデルが各集合存在公理を述べる形式である。

**定理** (`hasInfinityL`{.Agda}) 成員がちょうど `L` の数項であるような構成可能集合が、ただ一つ存在する。
<!--/-->

```agda
hasInfinityL : Infinity numeralL
hasInfinityL = uniqueL isNumeralL (ωʟ , ω-specL)
```
