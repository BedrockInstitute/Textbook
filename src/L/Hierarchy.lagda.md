```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible hierarchy inside L
<!--zh-->
# L 内部的可构造层级
<!--ja-->
# L の内部における構成可能階層
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter makes the constructible hierarchy visible from inside the constructible universe. A first-order graph describes tables that record the stages up to an ordinal; the chapter shows that the tower satisfies this graph, and collects the record into the constructible set `hierL`{.Agda}, whose members are the pairs of an index and the stage with that index (`hier-in`{.Agda}, `hier-out`{.Agda}). Such a table is built once, in the module `Table`{.Agda}, for any relation that determines the set recorded at each index; the hierarchy is the case in which the set recorded at an index is the stage with that index (`IsLset`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章使可构造层级在可构造宇宙内部可见。一个一阶图公式描述记录至某个序数为止各[层]{.term-ref #stage}的表；本章证明可构造层级满足这一图公式，并把这份记录收集成可构造集合 `hierL`{.Agda}，其成员是索引与带该索引的[层]{.term-ref #stage}所构成的有序对 (`hier-in`{.Agda}、`hier-out`{.Agda})。这种表只在模块 `Table`{.Agda} 中构造一次，适用于任何确定每个索引处所记录集合的关系；[层级]{.term-ref #hierarchy}是每个索引处记录的集合恰为带该索引的[层]{.term-ref #stage}的情形 (`IsLset`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は構成可能階層を構成可能宇宙の内部から見えるようにする。一階のグラフ論理式が、ある順序数までの各段階を記録する表を記述する。構成可能階層がこのグラフ論理式を満たすことを示し、その記録を構成可能集合 `hierL`{.Agda} に集める。この集合の成員は、添字とその添字をもつ段階の順序対である (`hier-in`{.Agda}、`hier-out`{.Agda})。このような表はモジュール `Table`{.Agda} で一度だけ構成され、各添字で記録される集合を定める任意の関係に適用できる。階層は、各添字で記録される集合がその添字をもつ段階であるという場合である (`IsLset`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Hierarchy {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; hProp♯; ⟨_⟩♯; hProp♯≡; sepSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; recΩ
        ; module Connectives; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; ∈-induction; extensionality; PathΩ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; isSheafL; 𝒟ₒ; Lset; Lset-in; Lset-out; IsOrd; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; isL-𝒟ₒ; extensionalL )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasReplacementL )
open import L.Recursion {ℓ} ds Ω♯r using ( mereFunct )
open import L.Coding.Model {ℓ} Ω♯r using ( prʟ; prʟ-fst; domAt-intro )
open import L.Coding.HierarchySequence {ℓ} ds Ω♯r
  using ( StepAt; StepOf; PowOK; StepAt-in; StepAt-out; StepAt-back; LsetGraphAt; module RecShape )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sh2 )
```

<!--en-->
## Sets of the constructible universe

Everything in this chapter takes place inside the constructible universe. Its structure `𝒮ʟ`{.Agda} has as elements the sets of the hierarchy together with a proof that they are constructible, so an element `z`{.Agda} of the carrier `S`{.Agda} has an underlying set `z .fst`{.Agda} in `V♯`{.Agda}, and membership is read through it. We write `x ∈ᵗ y`{.Agda} for the type of proofs of membership, and we reason in the logic of null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, whose conjunction `_∧̃_`{.Agda}, implication `_⇒̃_`{.Agda} and quantifiers come from the module `Connectives`{.Agda}.
<!--zh-->
## 可构造宇宙的集合

本章的一切都发生在可构造宇宙之内。它的结构 `𝒮ʟ`{.Agda} 的元素是[层级]{.term-ref #hierarchy}中的集合连同「其可构造」的证明，所以载体 `S`{.Agda} 的元素 `z`{.Agda} 有[底层]{.gloss}集合 `z .fst`{.Agda} (属于 `V♯`{.Agda})，成员关系经由它来读取。我们用 `x ∈ᵗ y`{.Agda} 表示成员关系证明的类型，并在零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的逻辑中推理，其合取 `_∧̃_`{.Agda}、蕴涵 `_⇒̃_`{.Agda} 与量词来自模块 `Connectives`{.Agda}。
<!--ja-->
## 構成可能宇宙の集合

本章のすべては構成可能宇宙の内部で起こる。その構造 `𝒮ʟ`{.Agda} の要素は、階層の集合に構成可能であることの証明を添えたものである。したがって台 `S`{.Agda} の要素 `z`{.Agda} には `V♯`{.Agda} の中の基礎の集合 `z .fst`{.Agda} があり、所属はそれを通して読まれる。所属の証明の型を `x ∈ᵗ y`{.Agda} と書き、零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の論理の中で推論する。その連言 `_∧̃_`{.Agda}、含意 `_⇒̃_`{.Agda}、量化子はモジュール `Connectives`{.Agda} から来る。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
A class valued in null propositions is realized by a constructible set whose membership truth value at each element `x`{.Agda} is the value of the class at `x`{.Agda}. The type `SetOf Q`{.Agda} collects the sets realizing a class `Q`{.Agda}, and the replacement property used below delivers its sets in this form.
<!--zh-->
取值于零化命题的类，由这样的可构造集合实现：它在每个元素 `x`{.Agda} 处的成员关系真值等于该类在 `x`{.Agda} 处的值。类型 `SetOf Q`{.Agda} 收集实现类 `Q`{.Agda} 的集合，下文使用的替换性质正是以这种形式交出它的集合。
<!--ja-->
零化命題に値をとるクラスは、各要素 `x`{.Agda} での所属の真理値がそのクラスの `x`{.Agda} での値に等しいような構成可能集合によって実現される。型 `SetOf Q`{.Agda} はクラス `Q`{.Agda} を実現する集合を集め、以下で使う置換の性質は、その集合をこの形で渡す。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ sheafTruth
open ModelL using ( SetOf )
```

<!--en-->
Formulas of the object language are judged at environments of constructible sets. The relation `γ ⊨ φ`{.Agda} is satisfaction in the constructible structure, the relation that `L.Constructible`{.Agda} obtains once from the structure `𝒮ᵥ`{.Agda} of the hierarchy and the transitive class `isL`{.Agda} and shares with every later chapter, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is the type of proofs that the formula `φ`{.Agda} holds at the environment `γ`{.Agda}. The formulas that describe the stages below are judged in this way.
<!--zh-->
对象语言的公式在可构造集合的环境处判定。关系 `γ ⊨ φ`{.Agda} 是可构造结构中的满足关系，它由 `L.Constructible`{.Agda} 从[层级]{.term-ref #hierarchy}的结构 `𝒮ᵥ`{.Agda} 与传递类 `isL`{.Agda} 一次性得到，并为后续各章共用；而 `⟨ γ ⊨ φ ⟩♯`{.Agda} 是「公式 `φ`{.Agda} 在环境 `γ`{.Agda} 处成立」的证明所构成的类型。下文描述各[层]{.term-ref #stage}的公式都按这种方式判定。
<!--ja-->
対象言語の論理式は、構成可能集合の環境で判定される。関係 `γ ⊨ φ`{.Agda} は構成可能な構造での充足関係であり、`L.Constructible`{.Agda} が階層の構造 `𝒮ᵥ`{.Agda} と推移的クラス `isL`{.Agda} から一度だけ作り、後の章と共有するものである。`⟨ γ ⊨ φ ⟩♯`{.Agda} は、論理式 `φ`{.Agda} が環境 `γ`{.Agda} で成り立つことの証明の型である。以下で段階を記述する論理式は、この方法で判定される。
<!--/-->

<!--en-->
## What a table records

The recursion that builds the hierarchy records its values in a table: a constructible set of ordered pairs `pr c r`{.Agda}, where `c`{.Agda} is an index below a bound `B`{.Agda} and `r`{.Agda} is the set recorded at `c`{.Agda}. What is recorded is governed by a relation `Entry`{.Agda}, whose value `Entry c r`{.Agda} is a null proposition saying that `r`{.Agda} is the set to record at `c`{.Agda}. The module `Table`{.Agda} fixes such a relation and develops everything about tables for it. The pair is the ordered pair `pr`{.Agda} of the hierarchy, and a table `h`{.Agda} is a carrier element, so that `h .fst`{.Agda} is the set it presents.
<!--zh-->
## 表记录什么

构造[层级]{.term-ref #hierarchy}的递归把它的取值记录在表中：表是由有序对 `pr c r`{.Agda} 组成的可构造集合，其中 `c`{.Agda} 是界集 `B`{.Agda} 之下的索引，`r`{.Agda} 是在 `c`{.Agda} 处记录的集合。记录什么由关系 `Entry`{.Agda} 决定，其值 `Entry c r`{.Agda} 是零化命题，说 `r`{.Agda} 是应在 `c`{.Agda} 处记录的集合。模块 `Table`{.Agda} 固定这样一个关系，并针对它展开关于表的一切。这里的对是[层级]{.term-ref #hierarchy}的有序对 `pr`{.Agda}，而表 `h`{.Agda} 是载体元素，所以 `h .fst`{.Agda} 是它呈现的集合。
<!--ja-->
## 表が記録するもの

階層を構成する再帰は、その値を表に記録する。表は順序対 `pr c r`{.Agda} からなる構成可能集合であり、`c`{.Agda} は界集合 `B`{.Agda} の下の添字、`r`{.Agda} は `c`{.Agda} で記録される集合である。何を記録するかは関係 `Entry`{.Agda} が決める。その値 `Entry c r`{.Agda} は零化命題であり、`r`{.Agda} が `c`{.Agda} で記録されるべき集合であることを述べる。モジュール `Table`{.Agda} はこのような関係を一つ固定し、それについての表のすべてを展開する。ここでの対は階層の順序対 `pr`{.Agda} であり、表 `h`{.Agda} は台の要素なので、`h .fst`{.Agda} がそれの提示する集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Table (Entry : V♯ → S → hProp♯ ℓ (ℓ-suc ℓ)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Three conditions describe a table `h`{.Agda} on a bound `B`{.Agda}. They are complementary rather than three readings of one statement, because the applications below need different subsets of them.

**Definition** (`Values`{.Agda}) Correctness. The type `Values h B`{.Agda} says that if the pair of an index `c`{.Agda} below `B`{.Agda} with some `r`{.Agda} is recorded in `h`{.Agda}, then `Entry c r`{.Agda} holds.
<!--zh-->
三个条件刻画界集 `B`{.Agda} 上的表 `h`{.Agda}。它们是互补的条件，而不是同一陈述的三种读法，因为下文的各个应用需要其中不同的子集。

**定义** (`Values`{.Agda}) 正确性。类型 `Values h B`{.Agda} 说：若 `B`{.Agda} 之下的索引 `c`{.Agda} 与某个 `r`{.Agda} 所成的对记录在 `h`{.Agda} 中，则 `Entry c r`{.Agda} 成立。
<!--ja-->
三つの条件が、界集合 `B`{.Agda} 上の表 `h`{.Agda} を特徴づける。それらは一つの主張の三つの読みではなく、互いに補い合う条件である。以下の応用が必要とするのは、その中の異なる部分だからである。

**定義** (`Values`{.Agda}) 正しさ。型 `Values h B`{.Agda} は、`B`{.Agda} の下の添字 `c`{.Agda} とある `r`{.Agda} の対が `h`{.Agda} に記録されているなら、`Entry c r`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
  Values : S → V♯ → Type (ℓ-suc ℓ)
  Values h B = (c r : S) → c .fst ∈ᵗ B
             → pr (c .fst) (r .fst) ∈ᵗ h .fst → ⟨ Entry (c .fst) r ⟩♯
```

<!--en-->
**Definition** (`Entries`{.Agda}) Completeness. The type `Entries h B`{.Agda} says that at every `c`{.Agda} below `B`{.Agda} some entry is recorded, in the sense of the sheaf existential: some `r`{.Agda} merely has its pair with `c`{.Agda} in `h`{.Agda}.
<!--zh-->
**定义** (`Entries`{.Agda}) 完备性。类型 `Entries h B`{.Agda} 说：在 `B`{.Agda} 之下的每个 `c`{.Agda} 处都记录了某个条目，这里取层化存在量化的意义：某个 `r`{.Agda} 与 `c`{.Agda} 所成的对仅仅属于 `h`{.Agda}。
<!--ja-->
**定義** (`Entries`{.Agda}) 完備さ。型 `Entries h B`{.Agda} は、`B`{.Agda} の下のすべての `c`{.Agda} で何らかの項目が記録されていることを、層化存在量化の意味で述べる。ある `r`{.Agda} について、`c`{.Agda} との対が単に `h`{.Agda} に属する。
<!--/-->

```agda
  Entries : S → V♯ → Type (ℓ-suc ℓ)
  Entries h B = (c : S) → c .fst ∈ᵗ B
              → ∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`Domain`{.Agda}) The type `Domain h B`{.Agda} says that nothing is recorded outside `B`{.Agda}: if the pair of `c`{.Agda} with `r`{.Agda} is in `h`{.Agda}, then `c`{.Agda} is below `B`{.Agda}. The induction over an approximation below uses correctness and completeness but not this third condition, since an approximation records entries below its own domain and not below the index at which the induction stands. A table built to consist of exactly the right pairs satisfies all three.
<!--zh-->
**定义** (`Domain`{.Agda}) 类型 `Domain h B`{.Agda} 说：`B`{.Agda} 之外没有任何东西被记录；若 `c`{.Agda} 与 `r`{.Agda} 所成的对在 `h`{.Agda} 中，则 `c`{.Agda} 低于 `B`{.Agda}。下文对逼近的归纳用到正确性与完备性，却用不到第三个条件，因为逼近的条目落在它自己的定义域之下，而不落在归纳所处的那个索引之下。按「恰好由正确的对组成」来构造的表则三个条件都满足。
<!--ja-->
**定義** (`Domain`{.Agda}) 型 `Domain h B`{.Agda} は、`B`{.Agda} の外では何も記録されていないことを述べる。`c`{.Agda} と `r`{.Agda} の対が `h`{.Agda} にあるなら、`c`{.Agda} は `B`{.Agda} の下にある。以下の近似についての帰納は正しさと完備さを使い、この第三の条件は使わない。近似の項目は自身の定義域の下に落ちるのであり、帰納が立っている添字の下ではないからである。正しい対ちょうどからなるように構成された表は、三つの条件をすべて満たす。
<!--/-->

```agda
  Domain : S → V♯ → Type (ℓ-suc ℓ)
  Domain h B = (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst → c .fst ∈ᵗ B
```

<!--en-->
A table over `B`{.Agda} should consist of exactly the pairs `pr c r`{.Agda} with `c`{.Agda} below `B`{.Agda} and `Entry c r`{.Agda}. We state this with truth values.

**Definition** (`Recorded`{.Agda}) The null proposition `Recorded B z`{.Agda} says that `z`{.Agda} is such a pair: there merely exist a constructible `c`{.Agda} in `B`{.Agda} and a constructible `r`{.Agda} such that `z`{.Agda} equals the pair of `c`{.Agda} and `r`{.Agda} and `Entry c r`{.Agda} holds.
<!--zh-->
`B`{.Agda} 上的表应当恰由这样的对 `pr c r`{.Agda} 组成：`c`{.Agda} 低于 `B`{.Agda}，且 `Entry c r`{.Agda} 成立。我们用真值来陈述这一点。

**定义** (`Recorded`{.Agda}) 零化命题 `Recorded B z`{.Agda} 说 `z`{.Agda} 是这样的对：仅仅存在属于 `B`{.Agda} 的可构造集合 `c`{.Agda} 与可构造集合 `r`{.Agda}，使 `z`{.Agda} 等于 `c`{.Agda} 与 `r`{.Agda} 所成的对，且 `Entry c r`{.Agda} 成立。
<!--ja-->
`B`{.Agda} 上の表は、`c`{.Agda} が `B`{.Agda} の下にあり `Entry c r`{.Agda} が成り立つような対 `pr c r`{.Agda} ちょうどからなるべきである。これを真理値で述べる。

**定義** (`Recorded`{.Agda}) 零化命題 `Recorded B z`{.Agda} は、`z`{.Agda} がそのような対であることを述べる。すなわち、`B`{.Agda} に属する構成可能な `c`{.Agda} と構成可能な `r`{.Agda} で、`z`{.Agda} が `c`{.Agda} と `r`{.Agda} の対に等しく `Entry c r`{.Agda} が成り立つものが、単に存在する。
<!--/-->

```agda
  Recorded : V♯ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
  Recorded B z = ∃̃[ c ∶ S ] ((c .fst ∈ B)
    ∧̃ (∃̃[ r ∶ S ] (PathΩ z (pr (c .fst) (r .fst)) ∧̃ Entry (c .fst) r)))
```

<!--en-->
**Definition** (`TableSpec`{.Agda}) The specification `TableSpec B h`{.Agda} says that a constructible set `z`{.Agda} belongs to `h`{.Agda} exactly when `Recorded B z`{.Agda}. It suffices to quantify over constructible sets, since the members of a constructible set are constructible.
<!--zh-->
**定义** (`TableSpec`{.Agda}) 规格 `TableSpec B h`{.Agda} 说：可构造集合 `z`{.Agda} 属于 `h`{.Agda}，当且仅当 `Recorded B z`{.Agda}。只需对可构造集合量化，因为可构造集合的元素是可构造的。
<!--ja-->
**定義** (`TableSpec`{.Agda}) 仕様 `TableSpec B h`{.Agda} は、構成可能集合 `z`{.Agda} が `h`{.Agda} に属するのは `Recorded B z`{.Agda} であるときに限ることを述べる。構成可能集合の要素は構成可能なので、量化は構成可能集合にわたるだけで足りる。
<!--/-->

```agda
  TableSpec : V♯ → S → hProp♯ ℓ (ℓ-suc ℓ)
  TableSpec B h = ∀̃[ z ∶ S ] (((z .fst ∈ h .fst) ⇒̃ Recorded B (z .fst))
                            ∧̃ (Recorded B (z .fst) ⇒̃ (z .fst ∈ h .fst)))
```

<!--en-->
**Definition** (`IsTable`{.Agda}) A table over `B`{.Agda} is a carrier element satisfying this specification. The type `IsTable B h`{.Agda} is the underlying type of the specification.
<!--zh-->
**定义** (`IsTable`{.Agda}) `B`{.Agda} 上的表是满足这一规格的载体元素。类型 `IsTable B h`{.Agda} 是该规格的底层类型。
<!--ja-->
**定義** (`IsTable`{.Agda}) `B`{.Agda} 上の表とは、この仕様を満たす台の要素である。型 `IsTable B h`{.Agda} は仕様の基礎型である。
<!--/-->

```agda
  IsTable : V♯ → S → Type (ℓ-suc ℓ)
  IsTable B h = ⟨ TableSpec B h ⟩♯
```

<!--en-->
**Lemma** (`recorded-elim`{.Agda}) A recorded set can be taken apart when the goal is a null proposition `G`{.Agda}: to prove `G`{.Agda} from `Recorded B z`{.Agda}, it suffices to prove it for every index `c`{.Agda} below `B`{.Agda} and every `r`{.Agda} with `z ≡ pr c r`{.Agda} and `Entry c r`{.Agda}.
<!--zh-->
**引理** (`recorded-elim`{.Agda}) 当目标是零化命题 `G`{.Agda} 时，可以拆开一个被记录的集合：要由 `Recorded B z`{.Agda} 证明 `G`{.Agda}，只需对 `B`{.Agda} 之下的每个索引 `c`{.Agda} 以及满足 `z ≡ pr c r`{.Agda} 与 `Entry c r`{.Agda} 的每个 `r`{.Agda} 证明它。
<!--ja-->
**補題** (`recorded-elim`{.Agda}) 目標が零化命題 `G`{.Agda} であるとき、記録された集合は分解できる。`Recorded B z`{.Agda} から `G`{.Agda} を示すには、`B`{.Agda} の下の各添字 `c`{.Agda} と、`z ≡ pr c r`{.Agda} かつ `Entry c r`{.Agda} を満たす各 `r`{.Agda} について `G`{.Agda} を示せば十分である。
<!--/-->

```agda
  recorded-elim : (B z : V♯) (G : hProp♯ ℓ (ℓ-suc ℓ))
                → ((c r : S) → c .fst ∈ᵗ B → z ≡ pr (c .fst) (r .fst)
                   → ⟨ Entry (c .fst) r ⟩♯ → ⟨ G ⟩♯)
                → ⟨ Recorded B z ⟩♯ → ⟨ G ⟩♯
```

<!--en-->
**Proof** The proposition `Recorded B z`{.Agda} consists of two nested sheaf existentials. Because `G`{.Agda} is null, `recΩ G`{.Agda} eliminates the outer one, then the inner one, and the hypothesis `k`{.Agda} consumes the components that these eliminations provide.
<!--zh-->
**证明** 命题 `Recorded B z`{.Agda} 由双重嵌套的层化存在量化组成。由于 `G`{.Agda} 是零化命题，`recΩ G`{.Agda} 先消去外层，再消去内层，而假设 `k`{.Agda} 使用这两次消去所提供的分量。
<!--ja-->
**証明** 命題 `Recorded B z`{.Agda} は二重の層化存在量化からなる。`G`{.Agda} が零化命題なので、`recΩ G`{.Agda} は外側、続いて内側を除去し、仮定 `k`{.Agda} がこの二つの除去が与える成分を消費する。
<!--/-->

```agda
  recorded-elim B z G k = recΩ G λ s →
    recΩ G (λ t → k (s .fst) (t .fst) (s .snd .fst) (t .snd .fst) (t .snd .snd))
      (s .snd .snd)
```

<!--en-->
**Lemma** (`table-unique`{.Agda}) A table is determined by its bound: two tables over `B`{.Agda} are equal.
<!--zh-->
**引理** (`table-unique`{.Agda}) 表由其界集决定：`B`{.Agda} 上的两个表相等。
<!--ja-->
**補題** (`table-unique`{.Agda}) 表は界集合によって決まる。`B`{.Agda} 上の二つの表は等しい。
<!--/-->

```agda
  table-unique : (B : V♯) (h h' : S) → IsTable B h → IsTable B h' → h ≡ h'
```

<!--en-->
**Proof** By extensionality of `L`, `extensionalL`{.Agda}, it suffices to show that the two tables have the same members. For each constructible `z`{.Agda}, membership in either table is equivalent to `Recorded B z`{.Agda}, and `hProp♯≡`{.Agda} turns the two implications into an equality of truth values.
<!--zh-->
**证明** 由 `L` 的外延性 `extensionalL`{.Agda}，只需证明两个表有相同的元素。对每个可构造集合 `z`{.Agda}，属于任一表都等价于 `Recorded B z`{.Agda}，而 `hProp♯≡`{.Agda} 把这两个蕴涵变成真值的相等。
<!--ja-->
**証明** `L` の外延性 `extensionalL`{.Agda} により、二つの表が同じ要素をもつことを示せば十分である。各構成可能集合 `z`{.Agda} について、どちらの表に属することも `Recorded B z`{.Agda} と同値であり、`hProp♯≡`{.Agda} が二つの含意を真理値の等しさに変える。
<!--/-->

```agda
  table-unique B h h' p q = extensionalL λ z →
    hProp♯≡ (λ m → q z .snd (p z .fst m)) (λ m → p z .snd (q z .fst m))
```

<!--en-->
## Reading a table

Let `h`{.Agda} be a table over `B`{.Agda}, with its specification `sp`{.Agda}. The specification speaks of constructible sets `z`{.Agda}, while the pair of two constructible sets `c`{.Agda} and `r`{.Agda} appears as the underlying set `pr (c .fst) (r .fst)`{.Agda} in the hierarchy. The pair `prʟ c r`{.Agda} of the constructible universe presents that same set (`prʟ-fst`{.Agda}), so a recorded pair can be moved between the two descriptions. This yields the facts about a table used in the rest of the chapter: how to read an entry (`table-read`{.Agda}), the conditions it satisfies (`table-out`{.Agda}), and how to record an entry (`table-in`{.Agda}).
<!--zh-->
## 读取表

设 `h`{.Agda} 是 `B`{.Agda} 上的表，其规格为 `sp`{.Agda}。规格谈论的是可构造集合 `z`{.Agda}，而两个可构造集合 `c`{.Agda} 与 `r`{.Agda} 的对，在[层级]{.term-ref #hierarchy}中表现为[底层]{.gloss}集合 `pr (c .fst) (r .fst)`{.Agda}。可构造宇宙的对 `prʟ c r`{.Agda} 呈现的正是同一个集合 (`prʟ-fst`{.Agda})，所以被记录的对可以在两种描述之间移动。由此得到全章其余部分使用的关于表的事实：如何读取一个条目 (`table-read`{.Agda})，它满足哪些条件 (`table-out`{.Agda})，以及如何记录一个条目 (`table-in`{.Agda})。
<!--ja-->
## 表を読む

`h`{.Agda} を `B`{.Agda} 上の表とし、その仕様を `sp`{.Agda} とする。仕様が語るのは構成可能集合 `z`{.Agda} であるが、二つの構成可能集合 `c`{.Agda} と `r`{.Agda} の対は、階層の中では基礎の集合 `pr (c .fst) (r .fst)`{.Agda} として現れる。構成可能宇宙の対 `prʟ c r`{.Agda} は同じ集合を提示する (`prʟ-fst`{.Agda}) ので、記録された対は二つの記述の間を行き来できる。これによって、章の残りで使う表についての事実が得られる。項目をどう読むか (`table-read`{.Agda})、表がどんな条件を満たすか (`table-out`{.Agda})、項目をどう記録するか (`table-in`{.Agda}) である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (B : V♯) (h : S) (sp : IsTable B h) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`toRecorded`{.Agda}) If the pair of `c`{.Agda} and `r`{.Agda} belongs to `h`{.Agda}, then it is recorded. This is the forward direction of the specification, applied to the constructible pair `prʟ c r`{.Agda}: transport the membership along `prʟ-fst c r`{.Agda}, apply `sp`{.Agda}, and transport the result back. The lemma is private to the module.
<!--zh-->
**引理** (`toRecorded`{.Agda}) 若 `c`{.Agda} 与 `r`{.Agda} 所成的对属于 `h`{.Agda}，则它是被记录的。这是规格的正向，作用于可构造的对 `prʟ c r`{.Agda}：沿 `prʟ-fst c r`{.Agda} 传输成员关系，应用 `sp`{.Agda}，再把结果传输回来。该引理是模块私有的。
<!--ja-->
**補題** (`toRecorded`{.Agda}) `c`{.Agda} と `r`{.Agda} の対が `h`{.Agda} に属するなら、それは記録されている。これは仕様の順方向を構成可能な対 `prʟ c r`{.Agda} に適用したものである。所属を `prʟ-fst c r`{.Agda} に沿って輸送し、`sp`{.Agda} を適用し、結果を輸送して戻す。この補題はモジュールに private である。
<!--/-->

```agda
    private
      toRecorded : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
                 → ⟨ Recorded B (pr (c .fst) (r .fst)) ⟩♯
      toRecorded c r p = subst (λ x → ⟨ Recorded B x ⟩♯) (prʟ-fst c r)
        (sp (prʟ c r) .fst (subst (λ x → x ∈ᵗ h .fst) (sym (prʟ-fst c r)) p))
```

<!--en-->
**Lemma** (`fromRecorded`{.Agda}) Conversely, a recorded pair belongs to `h`{.Agda}: use the backward direction of the specification at `prʟ c r`{.Agda}, with the transports in the opposite order.
<!--zh-->
**引理** (`fromRecorded`{.Agda}) 反过来，被记录的对属于 `h`{.Agda}：在 `prʟ c r`{.Agda} 处使用规格的反向，传输的顺序相反。
<!--ja-->
**補題** (`fromRecorded`{.Agda}) 逆に、記録された対は `h`{.Agda} に属する。`prʟ c r`{.Agda} で仕様の逆方向を使い、輸送を逆の順序で行う。
<!--/-->

```agda
      fromRecorded : (c r : S) → ⟨ Recorded B (pr (c .fst) (r .fst)) ⟩♯
                   → pr (c .fst) (r .fst) ∈ᵗ h .fst
      fromRecorded c r q = subst (λ x → x ∈ᵗ h .fst) (prʟ-fst c r)
        (sp (prʟ c r) .snd (subst (λ x → ⟨ Recorded B x ⟩♯) (sym (prʟ-fst c r)) q))
```

<!--en-->
**Lemma** (`inner`{.Agda}) Suppose that the pair of `c`{.Agda} and `r`{.Agda} equals the pair of `d`{.Agda} and `t`{.Agda}, where `d`{.Agda} is below `B`{.Agda} and `Entry d t`{.Agda} holds. Then `c`{.Agda} is below `B`{.Agda} and `Entry c r`{.Agda} holds.
<!--zh-->
**引理** (`inner`{.Agda}) 设 `c`{.Agda} 与 `r`{.Agda} 所成的对等于 `d`{.Agda} 与 `t`{.Agda} 所成的对，其中 `d`{.Agda} 低于 `B`{.Agda} 且 `Entry d t`{.Agda} 成立。则 `c`{.Agda} 低于 `B`{.Agda} 且 `Entry c r`{.Agda} 成立。
<!--ja-->
**補題** (`inner`{.Agda}) `c`{.Agda} と `r`{.Agda} の対が `d`{.Agda} と `t`{.Agda} の対に等しく、`d`{.Agda} が `B`{.Agda} の下にあり `Entry d t`{.Agda} が成り立つとする。このとき `c`{.Agda} は `B`{.Agda} の下にあり、`Entry c r`{.Agda} が成り立つ。
<!--/-->

```agda
      inner : (c r d t : S) → d .fst ∈ᵗ B
            → pr (c .fst) (r .fst) ≡ pr (d .fst) (t .fst) → ⟨ Entry (d .fst) t ⟩♯
            → ⟨ (c .fst ∈ B) ∧̃ Entry (c .fst) r ⟩♯
```

<!--en-->
**Proof** Injectivity of the ordered pair, `pr-inj`{.Agda}, identifies the two first components and the two second components as sets. The first equation transports the membership in `B`{.Agda}, and together with the second it transports the entry.
<!--zh-->
**证明** 有序对的单射性 `pr-inj`{.Agda} 把两个第一分量、两个第二分量分别识别为相等的集合。第一个等式传输对 `B`{.Agda} 的成员关系，它与第二个等式一起传输条目。
<!--ja-->
**証明** 順序対の単射性 `pr-inj`{.Agda} が、二つの第一成分と二つの第二成分をそれぞれ集合として同一視する。第一の等式は `B`{.Agda} への所属を輸送し、第二の等式とあわせて項目を輸送する。
<!--/-->

```agda
      inner c r d t d∈ q e =
          subst (λ x → x ∈ᵗ B) (sym (pr-inj q .fst)) d∈
        , subst2 (λ x y → ⟨ Entry x y ⟩♯) (sym (pr-inj q .fst)) (sym rt) e
        where
```

<!--en-->
The equation of second components holds in the carrier, not only between the underlying sets, by `Σ≡Prop`{.Agda}, because constructibility is a proposition.
<!--zh-->
第二分量的等式在载体中成立，而不仅是[底层]{.gloss}集合之间的等式，这由 `Σ≡Prop`{.Agda} 得到，因为可构造性是命题。
<!--ja-->
第二成分の等式は、基礎の集合の間だけでなく台の中で成り立つ。構成可能性が命題なので、`Σ≡Prop`{.Agda} による。
<!--/-->

```agda
        rt : r ≡ t
        rt = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (pr-inj q .snd)
```

<!--en-->
**Lemma** (`table-read`{.Agda}) An entry of the table can be read: if the pair of `c`{.Agda} and `r`{.Agda} belongs to `h`{.Agda}, then `c`{.Agda} is below `B`{.Agda} and `Entry c r`{.Agda} holds.
<!--zh-->
**引理** (`table-read`{.Agda}) 表的条目可以读取：若 `c`{.Agda} 与 `r`{.Agda} 所成的对属于 `h`{.Agda}，则 `c`{.Agda} 低于 `B`{.Agda} 且 `Entry c r`{.Agda} 成立。
<!--ja-->
**補題** (`table-read`{.Agda}) 表の項目は読み出せる。`c`{.Agda} と `r`{.Agda} の対が `h`{.Agda} に属するなら、`c`{.Agda} は `B`{.Agda} の下にあり、`Entry c r`{.Agda} が成り立つ。
<!--/-->

```agda
    table-read : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
               → ⟨ (c .fst ∈ B) ∧̃ Entry (c .fst) r ⟩♯
```

<!--en-->
**Proof** By `toRecorded`{.Agda} the pair is recorded. The goal is null, so `recorded-elim`{.Agda} takes the recorded pair apart, and `inner`{.Agda} identifies the index and the value found there with `c`{.Agda} and `r`{.Agda}.
<!--zh-->
**证明** 由 `toRecorded`{.Agda}，这个对是被记录的。目标是零化命题，所以 `recorded-elim`{.Agda} 拆开被记录的对，而 `inner`{.Agda} 把在那里找到的索引与取值同 `c`{.Agda} 与 `r`{.Agda} 识别。
<!--ja-->
**証明** `toRecorded`{.Agda} により、その対は記録されている。目標は零化命題なので、`recorded-elim`{.Agda} が記録された対を分解し、`inner`{.Agda} がそこで見つかった添字と値を `c`{.Agda} と `r`{.Agda} に同一視する。
<!--/-->

```agda
    table-read c r p = recorded-elim B (pr (c .fst) (r .fst))
      ((c .fst ∈ B) ∧̃ Entry (c .fst) r) (inner c r) (toRecorded c r p)
```

<!--en-->
**Lemma** (`table-out`{.Agda}) A table over `B`{.Agda} is correct and has domain `B`{.Agda}: it satisfies `Domain h B`{.Agda} and `Values h B`{.Agda}. Both are the two components of `table-read`{.Agda}.
<!--zh-->
**引理** (`table-out`{.Agda}) `B`{.Agda} 上的表是正确的，且定义域为 `B`{.Agda}：它满足 `Domain h B`{.Agda} 与 `Values h B`{.Agda}。二者正是 `table-read`{.Agda} 的两个分量。
<!--ja-->
**補題** (`table-out`{.Agda}) `B`{.Agda} 上の表は正しく、定義域が `B`{.Agda} である。つまり `Domain h B`{.Agda} と `Values h B`{.Agda} を満たす。この二つは `table-read`{.Agda} の二つの成分にほかならない。
<!--/-->

```agda
    table-out : Domain h B × Values h B
    table-out = (λ c r p → table-read c r p .fst) , (λ c r _ p → table-read c r p .snd)
```

<!--en-->
**Lemma** (`table-in`{.Agda}) An entry can be recorded: if `c`{.Agda} is below `B`{.Agda} and `Entry c r`{.Agda} holds, then the pair of `c`{.Agda} and `r`{.Agda} belongs to `h`{.Agda}.
<!--zh-->
**引理** (`table-in`{.Agda}) 条目可以被记录：若 `c`{.Agda} 低于 `B`{.Agda} 且 `Entry c r`{.Agda} 成立，则 `c`{.Agda} 与 `r`{.Agda} 所成的对属于 `h`{.Agda}。
<!--ja-->
**補題** (`table-in`{.Agda}) 項目は記録できる。`c`{.Agda} が `B`{.Agda} の下にあり `Entry c r`{.Agda} が成り立つなら、`c`{.Agda} と `r`{.Agda} の対は `h`{.Agda} に属する。
<!--/-->

```agda
    table-in : (c r : S) → c .fst ∈ᵗ B → ⟨ Entry (c .fst) r ⟩♯
             → pr (c .fst) (r .fst) ∈ᵗ h .fst
```

<!--en-->
**Proof** The pair is recorded, witnessed by `c`{.Agda}, its membership in `B`{.Agda}, the set `r`{.Agda}, the trivial equation `refl`{.Agda} and the entry. The lemma `fromRecorded`{.Agda} turns this into membership in `h`{.Agda}.
<!--zh-->
**证明** 这个对是被记录的，见证是 `c`{.Agda}、它对 `B`{.Agda} 的成员关系、集合 `r`{.Agda}、平凡的等式 `refl`{.Agda} 以及该条目。引理 `fromRecorded`{.Agda} 把它变成对 `h`{.Agda} 的成员关系。
<!--ja-->
**証明** その対は記録されており、証人は `c`{.Agda}、その `B`{.Agda} への所属、集合 `r`{.Agda}、自明な等式 `refl`{.Agda}、そして項目である。補題 `fromRecorded`{.Agda} がこれを `h`{.Agda} への所属に変える。
<!--/-->

```agda
    table-in c r c∈ e = fromRecorded c r ∣ c , (c∈ , ∣ r , (refl , e) ∣♯) ∣♯
```

</div>
</details>

<!--en-->
## Tables from approximations

A table is built by recursion on the ordinals. The recursion is described by a step: from the table of the earlier values, the step determines the value at the next index. Such a step is a formula `Step v b f`{.Agda} of the object language, read at an environment in which the slots `v`{.Agda}, `b`{.Agda} and `f`{.Agda} hold the value, the index and the table. The module `Build`{.Agda} takes the step together with four facts that tie it to the relation `Entry`{.Agda}:

- `step-out`{.Agda}: if `b`{.Agda} is an ordinal and the table `f`{.Agda} is correct and complete below `b`{.Agda}, then a value satisfying the step at `b`{.Agda} is related to `b`{.Agda} by `Entry`{.Agda}.
- `step-in`{.Agda}: the converse, under the same hypotheses.
- `entry-unique`{.Agda}: at most one set is related to a given index by `Entry`{.Agda}.
- `entryAt`{.Agda}: for an ordinal `A`{.Agda} and a table `H`{.Agda} that is correct and complete below `A`{.Agda}, some set is related to `A`{.Agda} by `Entry`{.Agda}, so the step can always be carried out.

From these facts the module shows that every constructible ordinal has a table, `tableAt`{.Agda}, and that the first-order graph of the recursion defines the recorded value, by `graph-only`{.Agda} and `graph-defines`{.Agda}.
<!--zh-->
## 由逼近得到表

表由对序数的递归构造。递归由一个步进描述：根据此前各取值的表，步进决定下一个索引处的取值。这样的步进是对象语言的公式 `Step v b f`{.Agda}，在这样的环境处读取：槽位 `v`{.Agda}、`b`{.Agda} 与 `f`{.Agda} 分别放着取值、索引与表。模块 `Build`{.Agda} 取这个步进，并取四条把它与关系 `Entry`{.Agda} 联系起来的事实：

- `step-out`{.Agda}：若 `b`{.Agda} 是序数，且表 `f`{.Agda} 在 `b`{.Agda} 之下正确而完备，则在 `b`{.Agda} 处满足步进的取值与 `b`{.Agda} 有 `Entry`{.Agda} 关系。
- `step-in`{.Agda}：在同样的假设下的逆命题。
- `entry-unique`{.Agda}：与给定索引有 `Entry`{.Agda} 关系的集合至多一个。
- `entryAt`{.Agda}：对序数 `A`{.Agda} 和在 `A`{.Agda} 之下正确而完备的表 `H`{.Agda}，某个集合与 `A`{.Agda} 有 `Entry`{.Agda} 关系，所以步进总能执行。

由这些事实，模块证明每个可构造序数都有表，即 `tableAt`{.Agda}，并证明递归的一阶图定义了被记录的取值，即 `graph-only`{.Agda} 与 `graph-defines`{.Agda}。
<!--ja-->
## 近似から表を得る

表は順序数についての再帰で構成される。再帰はステップで記述される。ステップは、それ以前の値の表から次の添字での値を決める。このようなステップは対象言語の論理式 `Step v b f`{.Agda} であり、枠 `v`{.Agda}、`b`{.Agda}、`f`{.Agda} にそれぞれ値・添字・表が入った環境で読まれる。モジュール `Build`{.Agda} は、このステップと、それを関係 `Entry`{.Agda} に結びつける四つの事実を受け取る。

- `step-out`{.Agda}：`b`{.Agda} が順序数で、表 `f`{.Agda} が `b`{.Agda} の下で正しく完備なら、`b`{.Agda} でステップを満たす値は `b`{.Agda} と `Entry`{.Agda} で結ばれる。
- `step-in`{.Agda}：同じ仮定のもとでの逆。
- `entry-unique`{.Agda}：与えられた添字と `Entry`{.Agda} で結ばれる集合は高々一つである。
- `entryAt`{.Agda}：順序数 `A`{.Agda} と、`A`{.Agda} の下で正しく完備な表 `H`{.Agda} に対し、ある集合が `A`{.Agda} と `Entry`{.Agda} で結ばれる。ステップはつねに実行できる。

これらの事実から、モジュールは、すべての構成可能な順序数が表 `tableAt`{.Agda} をもつこと、そして再帰の一階のグラフが記録された値を定義すること (`graph-only`{.Agda}、`graph-defines`{.Agda}) を示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Build
    (Step : ∀ {n} → Fin n → Fin n → Fin n → Formula S n)
    (step-out : ∀ {n} (v b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
              → Values (lookup f γ) ((lookup b γ) .fst)
              → Entries (lookup f γ) ((lookup b γ) .fst)
              → ⟨ γ ⊨ Step v b f ⟩♯ → ⟨ Entry ((lookup b γ) .fst) (lookup v γ) ⟩♯)
    (step-in : ∀ {n} (v b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → Entries (lookup f γ) ((lookup b γ) .fst)
             → ⟨ Entry ((lookup b γ) .fst) (lookup v γ) ⟩♯ → ⟨ γ ⊨ Step v b f ⟩♯)
    (entry-unique : (c : V♯) (r r' : S) → ⟨ Entry c r ⟩♯ → ⟨ Entry c r' ⟩♯ → r ≡ r')
    (entryAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → Entries H (A .fst)
             → Σ[ r ∶ S ] ⟨ Entry (A .fst) r ⟩♯)
    where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The shape of the recursion comes from the module `RecShape`{.Agda}, applied to `Step`{.Agda}. An approximation up to `a`{.Agda} is a graph `f`{.Agda} whose domain is `a`{.Agda} and every entry of which satisfies the step with respect to `f`{.Agda} itself (`ApproxAt`{.Agda}). The graph of the recursion, `GraphAt w b`{.Agda}, says that `w`{.Agda} is the value of the step at `b`{.Agda} with respect to some approximation up to `b`{.Agda}. The names we open are the readings of these formulas: how to extract the domain, value and step clauses of an approximation, how to introduce it, and the same for the graph and for the graph of pairs.
<!--zh-->
递归的形状来自模块 `RecShape`{.Agda}，把它应用于 `Step`{.Agda}。到 `a`{.Agda} 为止的逼近是一个图 `f`{.Agda}，其定义域是 `a`{.Agda}，且它的每个条目都满足相对于 `f`{.Agda} 自身的步进 (`ApproxAt`{.Agda})。递归的图 `GraphAt w b`{.Agda} 说：`w`{.Agda} 是步进在 `b`{.Agda} 处相对于某个到 `b`{.Agda} 为止的逼近的取值。我们打开的各个名字是这些公式的读式：如何取出逼近的定义域、取值与步进子句，如何引入逼近，以及图和序对图的同样操作。
<!--ja-->
再帰の形は、`Step`{.Agda} に適用したモジュール `RecShape`{.Agda} から来る。`a`{.Agda} までの近似とは、定義域が `a`{.Agda} であり、そのすべての項目が `f`{.Agda} 自身に関するステップを満たすようなグラフ `f`{.Agda} である (`ApproxAt`{.Agda})。再帰のグラフ `GraphAt w b`{.Agda} は、`w`{.Agda} が `b`{.Agda} までのある近似に関する `b`{.Agda} でのステップの値であることを述べる。開く名前は、これらの論理式の読みである。近似の定義域・値・ステップの条項をどう取り出し、近似をどう導入するか、そしてグラフと対のグラフについても同様である。
<!--/-->

```agda
    private module A = RecShape Step
    open A using ( ApproxAt; GraphAt; ApproxAt-dom; ApproxAt-value; ApproxAt-step
                 ; ApproxAt-in; GraphOf; Graph-in; Graph-out
                 ; PairGraphAt; PairOf; PairGraph-in; PairGraph-out )
```

<!--en-->
## Every value an approximation records

An approximation can record only correct values. This is proved by one induction along membership on the index, with the approximation held fixed. In this section and the next, `f`{.Agda}, `a`{.Agda}, `w`{.Agda} and `b`{.Agda} are positions in an environment `γ`{.Agda} of constructible sets, and `lookup`{.Agda} reads the set at a position.
<!--zh-->
## 逼近所记录的每个取值

逼近只能记录正确的取值。这由对索引沿成员关系的一次归纳证明，逼近保持固定。在本节和下一节中，`f`{.Agda}、`a`{.Agda}、`w`{.Agda} 与 `b`{.Agda} 是可构造集合的环境 `γ`{.Agda} 中的位置，`lookup`{.Agda} 读取某个位置上的集合。
<!--ja-->
## 近似が記録するすべての値

近似が記録できるのは正しい値だけである。これは、近似を固定したまま、添字について所属に沿った帰納を一回行って示される。この節と次の節では、`f`{.Agda}、`a`{.Agda}、`w`{.Agda}、`b`{.Agda} は構成可能集合の環境 `γ`{.Agda} の位置であり、`lookup`{.Agda} がその位置の集合を読む。
<!--/-->

<!--en-->
The module below fixes positions `f`{.Agda} and `a`{.Agda} in the environment `γ`{.Agda}. The set at `f`{.Agda} is the graph of the approximation and the set at `a`{.Agda} is its domain.
<!--zh-->
下面的模块在环境 `γ`{.Agda} 中固定位置 `f`{.Agda} 与 `a`{.Agda}。`f`{.Agda} 处的集合是逼近的图，`a`{.Agda} 处的集合是它的定义域。
<!--ja-->
次のモジュールは、環境 `γ`{.Agda} の中の位置 `f`{.Agda} と `a`{.Agda} を固定する。`f`{.Agda} にある集合が近似のグラフであり、`a`{.Agda} にある集合がその定義域である。
<!--/-->

```agda
    module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) where
```

<!--en-->
The induction needs a motive. For a set `u`{.Agda}, the motive `Value u`{.Agda} says that if `u`{.Agda} is a constructible ordinal, then every `r`{.Agda} whose pair with `u`{.Agda} is recorded in the graph satisfies `Entry u r`{.Agda}. The motive is a proposition because `Entry u r`{.Agda} is one.
<!--zh-->
归纳需要一个动机。对集合 `u`{.Agda}，动机 `Value u`{.Agda} 说：若 `u`{.Agda} 是可构造序数，则每个与 `u`{.Agda} 所成的对记录在图中的 `r`{.Agda} 都满足 `Entry u r`{.Agda}。动机是命题，因为 `Entry u r`{.Agda} 是命题。
<!--ja-->
帰納には動機が要る。集合 `u`{.Agda} に対し、動機 `Value u`{.Agda} は、`u`{.Agda} が構成可能な順序数ならば、`u`{.Agda} との対がグラフに記録されている各 `r`{.Agda} が `Entry u r`{.Agda} を満たす、というものである。`Entry u r`{.Agda} が命題なので、動機も命題である。
<!--/-->

```agda
      private
        Value : V♯ → hProp (ℓ-suc ℓ)
        Value u = (⟨ isL u ⟩ → IsOrd u → (r : S)
                  → pr u (r .fst) ∈ᵗ (lookup f γ) .fst → ⟨ Entry u r ⟩♯)
                , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ r → isPropΠ λ _ → ⟨ Entry u r .fst ⟩isProp
```

<!--en-->
**Lemma** (`nValue`{.Agda}) The motive is null, as the induction along membership into null propositions requires. Its conclusion `Entry u r`{.Agda} is null, so a family of proofs of the motive indexed by an irrefutable proposition yields the motive.
<!--zh-->
**引理** (`nValue`{.Agda}) 动机是零化命题，这正是沿成员关系向零化命题归纳所要求的。它的结论 `Entry u r`{.Agda} 是零化命题，所以由不可反驳命题索引的动机证明族可以给出动机。
<!--ja-->
**補題** (`nValue`{.Agda}) 動機は零化命題であり、これは零化命題への所属に沿った帰納が要求するものである。その結論 `Entry u r`{.Agda} が零化命題なので、反論不能な命題で添字づけられた動機の証明の族から動機が得られる。
<!--/-->

```agda
        nValue : (u : V♯) → isNull ℓ (Value u)
        nValue u P d g hu ou r p = (Entry u r) .snd P d λ q → g q hu ou r p
```

<!--en-->
**Lemma** (`approx-val`{.Agda}) Let `h`{.Agda} be a proof that the set at `f`{.Agda} is an approximation up to the set at `a`{.Agda}, and let that set be an ordinal. Then for every constructible ordinal `c`{.Agda} and every `r`{.Agda} whose pair with `c`{.Agda} is recorded in the graph, `Entry c r`{.Agda} holds.
<!--zh-->
**引理** (`approx-val`{.Agda}) 设 `h`{.Agda} 证明 `f`{.Agda} 处的集合是到 `a`{.Agda} 处集合为止的逼近，且该集合是序数。则对每个可构造序数 `c`{.Agda} 以及与 `c`{.Agda} 所成的对记录在图中的每个 `r`{.Agda}，`Entry c r`{.Agda} 成立。
<!--ja-->
**補題** (`approx-val`{.Agda}) `h`{.Agda} を、`f`{.Agda} の集合が `a`{.Agda} の集合までの近似であることの証明とし、その集合は順序数であるとする。このとき、すべての構成可能な順序数 `c`{.Agda} と、`c`{.Agda} との対がグラフに記録されているすべての `r`{.Agda} について、`Entry c r`{.Agda} が成り立つ。
<!--/-->

```agda
      approx-val : ⟨ γ ⊨ ApproxAt f a ⟩♯ → IsOrd ((lookup a γ) .fst)
                 → (c : S) → IsOrd (c .fst) → (r : S)
                 → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst → ⟨ Entry (c .fst) r ⟩♯
```

<!--en-->
**Proof** The induction runs on the underlying set of `c`{.Agda}, with `Value`{.Agda} as the motive, by `∈-induction`{.Agda}. The inductive step is the function `go`{.Agda}.
<!--zh-->
**证明** 由 `∈-induction`{.Agda}，对 `c`{.Agda} 的[底层]{.gloss}集合作归纳，以 `Value`{.Agda} 为动机。归纳步是函数 `go`{.Agda}。
<!--ja-->
**証明** `∈-induction`{.Agda} により、`c`{.Agda} の基礎の集合について、`Value`{.Agda} を動機として帰納を行う。帰納のステップは関数 `go`{.Agda} である。
<!--/-->

```agda
      approx-val h oa c = ∈-induction Value nValue go (c .fst) (c .snd)
        where
```

<!--en-->
Let `u`{.Agda} be a constructible ordinal with the induction hypothesis `IH`{.Agda} for its members, and let the pair of `u`{.Agda} and `r`{.Agda} be recorded. The relation to prove is `Entry u r`{.Agda}, and `step-out`{.Agda} gives it from the step at `u`{.Agda}. The approximation's own step clause, `ApproxAt-step`{.Agda}, provides that step. It is read at the environment extended by `r`{.Agda} and by `u`{.Agda}, the latter as a carrier element `d`{.Agda}, so the table sits at the shifted position `sh2 f`{.Agda}. What remains are correctness and completeness of the table below `u`{.Agda}.
<!--zh-->
设 `u`{.Agda} 是可构造序数，对它的元素有归纳假设 `IH`{.Agda}，且 `u`{.Agda} 与 `r`{.Agda} 所成的对被记录。要证的关系是 `Entry u r`{.Agda}，`step-out`{.Agda} 由 `u`{.Agda} 处的步进给出它。逼近自己的步进子句 `ApproxAt-step`{.Agda} 提供这个步进。它在被 `r`{.Agda} 和 `u`{.Agda} 扩展的环境处读取，后者作为载体元素 `d`{.Agda}，因此表位于移位后的位置 `sh2 f`{.Agda}。剩下的是表在 `u`{.Agda} 之下的正确性与完备性。
<!--ja-->
`u`{.Agda} を構成可能な順序数とし、その要素について帰納法の仮定 `IH`{.Agda} があり、`u`{.Agda} と `r`{.Agda} の対が記録されているとする。示すべき関係は `Entry u r`{.Agda} であり、`step-out`{.Agda} が `u`{.Agda} でのステップからそれを与える。近似自身のステップ条項 `ApproxAt-step`{.Agda} がそのステップを与える。それは `r`{.Agda} と、台の要素 `d`{.Agda} としての `u`{.Agda} で拡張された環境で読まれるので、表はずれた位置 `sh2 f`{.Agda} にある。残るのは `u`{.Agda} の下での表の正しさと完備さである。
<!--/-->

```agda
        go : (u : V♯) → ((t : V♯) → t ∈ᵗ u → ⟨ Value t ⟩) → ⟨ Value u ⟩
        go u IH hu ou r p = step-out zero (suc zero) (sh2 f) (r ∷ d ∷ γ) ou vals ents
          (ApproxAt-step f a γ h d r p)
          where
```

<!--en-->
The carrier element `d`{.Agda} packages `u`{.Agda} with its constructibility `hu`{.Agda}.
<!--zh-->
载体元素 `d`{.Agda} 把 `u`{.Agda} 与它的可构造性 `hu`{.Agda} 打包在一起。
<!--ja-->
台の要素 `d`{.Agda} は `u`{.Agda} とその構成可能性 `hu`{.Agda} を包む。
<!--/-->

```agda
          d : S
          d = u , hu
```

<!--en-->
The domain clause of the approximation, `ApproxAt-dom`{.Agda}, certifies from the recorded pair that `u`{.Agda} is below the domain.
<!--zh-->
逼近的定义域子句 `ApproxAt-dom`{.Agda} 由被记录的对证明 `u`{.Agda} 低于定义域。
<!--ja-->
近似の定義域の条項 `ApproxAt-dom`{.Agda} が、記録された対から、`u`{.Agda} が定義域の下にあることを保証する。
<!--/-->

```agda
          u∈a : u ∈ᵗ (lookup a γ) .fst
          u∈a = ApproxAt-dom f a γ h d r p
```

<!--en-->
Correctness below `u`{.Agda} is the induction hypothesis. A member `e`{.Agda} of `u`{.Agda} is an ordinal, since `u`{.Agda} is one (`mem-ord`{.Agda}), so `IH`{.Agda} applies to every recorded pair with first component `e`{.Agda}.
<!--zh-->
`u`{.Agda} 之下的正确性就是归纳假设。`u`{.Agda} 的元素 `e`{.Agda} 是序数，因为 `u`{.Agda} 是序数 (`mem-ord`{.Agda})，所以 `IH`{.Agda} 适用于第一分量为 `e`{.Agda} 的每个被记录的对。
<!--ja-->
`u`{.Agda} の下での正しさは帰納法の仮定である。`u`{.Agda} が順序数なので `u`{.Agda} の要素 `e`{.Agda} も順序数であり (`mem-ord`{.Agda})、第一成分が `e`{.Agda} であるどの記録された対にも `IH`{.Agda} が適用できる。
<!--/-->

```agda
          vals : Values (lookup f γ) u
          vals e t e∈ q =
            IH (e .fst) e∈ (e .snd) (mem-ord {A = u} ou (e .fst) e∈) t q
```

<!--en-->
Completeness below `u`{.Agda} comes from the value clause of the approximation. A member `e`{.Agda} of `u`{.Agda} is a member of the domain `a`{.Agda}, because `a`{.Agda} is transitive and `u`{.Agda} lies in it, so `ApproxAt-value`{.Agda} provides a recorded entry at `e`{.Agda}.
<!--zh-->
`u`{.Agda} 之下的完备性来自逼近的取值子句。`u`{.Agda} 的元素 `e`{.Agda} 是定义域 `a`{.Agda} 的元素，因为 `a`{.Agda} 是传递的且 `u`{.Agda} 属于它，所以 `ApproxAt-value`{.Agda} 提供在 `e`{.Agda} 处被记录的条目。
<!--ja-->
`u`{.Agda} の下での完備さは、近似の値の条項から来る。`a`{.Agda} は推移的で `u`{.Agda} がそれに属するので、`u`{.Agda} の要素 `e`{.Agda} は定義域 `a`{.Agda} の要素であり、`ApproxAt-value`{.Agda} が `e`{.Agda} で記録された項目を与える。
<!--/-->

```agda
          ents : Entries (lookup f γ) u
          ents e e∈ = ApproxAt-value f a γ h e (oa .fst {x = u} {y = e .fst} e∈ u∈a)
```

<!--en-->
## The graph determines its value

The graph of the recursion says that, merely, some approximation up to `b`{.Agda} has `w`{.Agda} as its step at `b`{.Agda}. The induction above makes everything that approximation records below `b`{.Agda} correct, and its value clause makes it complete there, so `step-out`{.Agda} yields `Entry b w`{.Agda}. In this way the graph determines its value (`graph-only`{.Agda}). Conversely, a table with the right properties makes the value satisfy the graph (`graph-table`{.Agda}).
<!--zh-->
## 图决定它的取值

递归的图说：仅仅存在某个到 `b`{.Agda} 为止的逼近，它在 `b`{.Agda} 处的步进是 `w`{.Agda}。上面的归纳使该逼近在 `b`{.Agda} 之下记录的一切都正确，它的取值子句又使其在那里完备，所以 `step-out`{.Agda} 给出 `Entry b w`{.Agda}。图就这样决定了它的取值 (`graph-only`{.Agda})。反过来，具有适当性质的表使该取值满足图 (`graph-table`{.Agda})。
<!--ja-->
## グラフは値を決める

再帰のグラフは、単に、`b`{.Agda} までのある近似が `b`{.Agda} でのステップとして `w`{.Agda} をもつことを述べる。上の帰納によって、その近似が `b`{.Agda} の下で記録するものはすべて正しく、その値の条項によってそこで完備でもあるから、`step-out`{.Agda} が `Entry b w`{.Agda} を与える。こうしてグラフはその値を決める (`graph-only`{.Agda})。逆に、適切な性質をもつ表があれば、その値はグラフを満たす (`graph-table`{.Agda})。
<!--/-->

<!--en-->
The module below fixes positions `w`{.Agda} and `b`{.Agda} in the environment `γ`{.Agda}, for the value and the index.

**Lemma** (`graph-only`{.Agda}) If the value at `w`{.Agda} satisfies the graph at the ordinal at `b`{.Agda}, then `Entry`{.Agda} relates the ordinal at `b`{.Agda} to it.
<!--zh-->
下面的模块在环境 `γ`{.Agda} 中固定位置 `w`{.Agda} 与 `b`{.Agda}，分别对应取值与索引。

**引理** (`graph-only`{.Agda}) 若 `w`{.Agda} 处的取值在 `b`{.Agda} 处的序数上满足图，则 `Entry`{.Agda} 把 `b`{.Agda} 处的序数与它联系起来。
<!--ja-->
次のモジュールは、環境 `γ`{.Agda} の中の位置 `w`{.Agda} と `b`{.Agda} を、値と添字のために固定する。

**補題** (`graph-only`{.Agda}) `w`{.Agda} の値が、`b`{.Agda} にある順序数でグラフを満たすなら、`Entry`{.Agda} はその順序数とそれを結ぶ。
<!--/-->

```agda
    module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
      graph-only : ⟨ γ ⊨ GraphAt w b ⟩♯ → IsOrd ((lookup b γ) .fst)
                 → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯
```

<!--en-->
**Proof** The goal is null, so `recΩ`{.Agda} unfolds the graph, which is a sheaf existential, into an approximation together with its two proofs, as `Graph-out`{.Agda} provides. The helper `read`{.Agda} then works with that data.
<!--zh-->
**证明** 目标是零化命题，所以 `recΩ`{.Agda} 把图展开：它是一个层化存在量化，展开后得到一个逼近及其两条证明，这由 `Graph-out`{.Agda} 提供。辅助函数 `read`{.Agda} 随后使用这些数据。
<!--ja-->
**証明** 目標が零化命題なので、`recΩ`{.Agda} は層化存在量化であるグラフを、近似とその二つの証明に展開する。これは `Graph-out`{.Agda} が与える。補助関数 `read`{.Agda} がそのデータを使う。
<!--/-->

```agda
      graph-only h ob = recΩ (Entry ((lookup b γ) .fst) (lookup w γ))
        read (Graph-out w b γ h)
        where
```

<!--en-->
The helper `read`{.Agda} receives an approximation `f`{.Agda}, a proof `ha`{.Agda} that it is an approximation, and its step `hs`{.Agda} at the value.
<!--zh-->
辅助函数 `read`{.Agda} 接收一个逼近 `f`{.Agda}、它是逼近的证明 `ha`{.Agda}，以及它在取值处的步进 `hs`{.Agda}。
<!--ja-->
補助関数 `read`{.Agda} は、近似 `f`{.Agda}、それが近似であることの証明 `ha`{.Agda}、値でのステップ `hs`{.Agda} を受け取る。
<!--/-->

```agda
        read : GraphOf w b γ → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯
        read (f , (ha , hs)) = step-out (suc w) (suc b) zero (f ∷ γ) ob vals ents hs
          where
```

<!--en-->
The relation `Entry`{.Agda} follows from `step-out`{.Agda} at the environment extended by `f`{.Agda}, in which the value and the index sit one position further. Correctness of `f`{.Agda} below the index is `approx-val`{.Agda}.
<!--zh-->
关系 `Entry`{.Agda} 由 `step-out`{.Agda} 在被 `f`{.Agda} 扩展的环境处得到，在这个环境中取值与索引各自后移一个位置。`f`{.Agda} 在索引之下的正确性就是 `approx-val`{.Agda}。
<!--ja-->
関係 `Entry`{.Agda} は、`f`{.Agda} で拡張された環境での `step-out`{.Agda} から従う。この環境では値と添字が一つ後ろにずれている。`f`{.Agda} の添字の下での正しさが `approx-val`{.Agda} である。
<!--/-->

```agda
          vals : Values f ((lookup b γ) .fst)
          vals c r c∈ p = approx-val zero (suc b) (f ∷ γ) ha ob c
            (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈) r p
```

<!--en-->
Completeness of `f`{.Agda} below the index is the value clause of the approximation, `ApproxAt-value`{.Agda}.
<!--zh-->
`f`{.Agda} 在索引之下的完备性就是逼近的取值子句 `ApproxAt-value`{.Agda}。
<!--ja-->
`f`{.Agda} の添字の下での完備さは、近似の値の条項 `ApproxAt-value`{.Agda} である。
<!--/-->

```agda
          ents : Entries f ((lookup b γ) .fst)
          ents = ApproxAt-value zero (suc b) (f ∷ γ) ha
```

<!--en-->
**Lemma** (`graph-table`{.Agda}) The converse of `graph-only`{.Agda}. Let `h`{.Agda} be a set that is correct, complete and has domain exactly the ordinal at `b`{.Agda}, and let `Entry`{.Agda} relate that ordinal to the value at `w`{.Agda}. Then the value satisfies the graph at `b`{.Agda}. The witness for the graph is the table `h`{.Agda} itself.
<!--zh-->
**引理** (`graph-table`{.Agda}) `graph-only`{.Agda} 的逆。设 `h`{.Agda} 是正确而完备的集合，其定义域恰是 `b`{.Agda} 处的序数，并设 `Entry`{.Agda} 把该序数与 `w`{.Agda} 处的取值联系起来。则该取值在 `b`{.Agda} 处满足图。图的见证就是表 `h`{.Agda} 本身。
<!--ja-->
**補題** (`graph-table`{.Agda}) `graph-only`{.Agda} の逆である。`h`{.Agda} を、正しく完備で、定義域がちょうど `b`{.Agda} にある順序数であるような集合とし、`Entry`{.Agda} がその順序数と `w`{.Agda} の値を結ぶとする。このとき、その値は `b`{.Agda} でグラフを満たす。グラフの証人は表 `h`{.Agda} 自身である。
<!--/-->

```agda
      graph-table : (h : S) → IsOrd ((lookup b γ) .fst)
                  → Values h ((lookup b γ) .fst) → Entries h ((lookup b γ) .fst)
                  → Domain h ((lookup b γ) .fst)
                  → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
```

<!--en-->
**Proof** The graph is introduced by `Graph-in`{.Agda} from an approximation and a step. The approximation is the table `h`{.Agda}, constructed below as `approx`{.Agda}. The step at the index is `step-in`{.Agda}, applied in the environment extended by `h`{.Agda}, to the correctness, completeness and entry in hand.
<!--zh-->
**证明** 图由 `Graph-in`{.Agda} 从一个逼近与一个步进引入。逼近就是表 `h`{.Agda}，下面把它构造为 `approx`{.Agda}。索引处的步进是 `step-in`{.Agda}，在被 `h`{.Agda} 扩展的环境处，应用于手头的正确性、完备性与条目。
<!--ja-->
**証明** グラフは `Graph-in`{.Agda} によって、近似とステップから導入される。近似は表 `h`{.Agda} であり、下で `approx`{.Agda} として構成する。添字でのステップは、`h`{.Agda} で拡張された環境での `step-in`{.Agda} を、手元の正しさ・完備さ・項目に適用したものである。
<!--/-->

```agda
      graph-table h ob vals ents dom e = Graph-in w b γ h approx
        (step-in (suc w) (suc b) zero (h ∷ γ) ob vals ents e)
        where
```

<!--en-->
The table is an approximation up to the index in two respects. The first is its domain clause: having a recorded value at `c`{.Agda} is equivalent to being below the index. The function `onDom`{.Agda} gives this equivalence, with `c`{.Agda} a constructible set. It is the pair of the two implications that `domAt-intro`{.Agda} asks for.
<!--zh-->
表在两方面是到该索引为止的逼近。第一是它的定义域子句：在 `c`{.Agda} 处有被记录的取值，等价于 `c`{.Agda} 低于索引。函数 `onDom`{.Agda} 给出这一等价，其中 `c`{.Agda} 是可构造集合。它是 `domAt-intro`{.Agda} 所要的那对蕴涵。
<!--ja-->
表が添字までの近似であることには二つの面がある。第一は定義域の条項で、`c`{.Agda} で記録された値をもつことが、`c`{.Agda} が添字の下にあることと同値だという点である。関数 `onDom`{.Agda} がこの同値を与える。ここで `c`{.Agda} は構成可能集合である。これは `domAt-intro`{.Agda} が求める二つの含意の対である。
<!--/-->

```agda
        onDom : (c : S)
              → (∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ]
                 → c .fst ∈ᵗ (lookup b γ) .fst)
              × (c .fst ∈ᵗ (lookup b γ) .fst
                 → ∥ (Σ[ r ∶ S ] pr (c .fst) (r .fst) ∈ᵗ h .fst) ∥♯[ ℓ ])
```

<!--en-->
Having a recorded value gives `c`{.Agda} below the index by the third condition `dom`{.Agda}; the goal is null, so the sheaf existential can be eliminated. Conversely, `c`{.Agda} below the index gives a merely recorded value by completeness, `ents c`{.Agda}.
<!--zh-->
有被记录的取值，则由第三个条件 `dom`{.Agda} 得 `c`{.Agda} 低于索引；目标是零化命题，所以可以消去层化存在量化。反过来，`c`{.Agda} 低于索引，则由完备性 `ents c`{.Agda} 得到仅仅被记录的取值。
<!--ja-->
記録された値があれば、第三の条件 `dom`{.Agda} により `c`{.Agda} は添字の下にある。目標が零化命題なので、層化存在量化を除去できる。逆に `c`{.Agda} が添字の下にあれば、完備さ `ents c`{.Agda} により、単に記録された値が得られる。
<!--/-->

```agda
        onDom c = (λ hr → recΩ (c .fst ∈ (lookup b γ) .fst)
                            (λ t → dom c (t .fst) (t .snd)) hr)
                , ents c
```

<!--en-->
The second respect is the step clause: for each recorded pair of `c`{.Agda} and `r`{.Agda}, the step holds at `r`{.Agda}, `c`{.Agda} and the table. The function `onStep`{.Agda} gives it.
<!--zh-->
第二方面是步进子句：对每个被记录的 `c`{.Agda} 与 `r`{.Agda} 所成的对，步进在 `r`{.Agda}、`c`{.Agda} 与表处成立。函数 `onStep`{.Agda} 给出它。
<!--ja-->
第二の面はステップの条項である。記録された `c`{.Agda} と `r`{.Agda} の各対について、ステップは `r`{.Agda}、`c`{.Agda}、表で成り立つ。関数 `onStep`{.Agda} がそれを与える。
<!--/-->

```agda
        onStep : (c r : S) → pr (c .fst) (r .fst) ∈ᵗ h .fst
               → ⟨ (r ∷ c ∷ h ∷ γ) ⊨ Step zero (suc zero) (suc (suc zero)) ⟩♯
```

<!--en-->
The step at `c`{.Agda} is `step-in`{.Agda} at the environment extended by `r`{.Agda}, `c`{.Agda} and `h`{.Agda}. It needs the ordinality of `c`{.Agda}, the correctness and completeness of the table below `c`{.Agda}, and the relation `Entry c r`{.Agda}, which is correctness at the recorded pair.
<!--zh-->
`c`{.Agda} 处的步进是 `step-in`{.Agda}，在被 `r`{.Agda}、`c`{.Agda} 与 `h`{.Agda} 扩展的环境处使用。它需要 `c`{.Agda} 的序数性、表在 `c`{.Agda} 之下的正确性与完备性，以及关系 `Entry c r`{.Agda}，后者是在被记录的对处的正确性。
<!--ja-->
`c`{.Agda} でのステップは、`r`{.Agda}、`c`{.Agda}、`h`{.Agda} で拡張された環境での `step-in`{.Agda} である。それには `c`{.Agda} の順序数性、`c`{.Agda} の下での表の正しさと完備さ、そして関係 `Entry c r`{.Agda} が要る。最後のものは、記録された対での正しさである。
<!--/-->

```agda
        onStep c r p = step-in zero (suc zero) (suc (suc zero)) (r ∷ c ∷ h ∷ γ)
          oc vals' ents' (vals c r c∈ p)
          where
```

<!--en-->
Two facts about `c`{.Agda} are read off the recorded pair. It is below the index by the domain condition, and it is an ordinal by `mem-ord`{.Agda}, because the index is.
<!--zh-->
关于 `c`{.Agda} 的两个事实可以从被记录的对读出。由定义域条件，它低于索引；由 `mem-ord`{.Agda}，它是序数，因为索引是序数。
<!--ja-->
`c`{.Agda} についての二つの事実は、記録された対から読み取れる。定義域の条件によりそれは添字の下にあり、添字が順序数なので `mem-ord`{.Agda} によりそれは順序数である。
<!--/-->

```agda
          c∈ : c .fst ∈ᵗ (lookup b γ) .fst
          c∈ = dom c r p
          oc : IsOrd (c .fst)
          oc = mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈
```

<!--en-->
Correctness and completeness below `c`{.Agda} are restrictions of those below the index. A recorded pair with first component `e`{.Agda} has `e`{.Agda} below the index by the domain condition, so correctness applies. A member `e`{.Agda} of `c`{.Agda} is below the index by transitivity of the ordinal, so completeness applies.
<!--zh-->
`c`{.Agda} 之下的正确性与完备性是索引之下相应性质的限制。第一分量为 `e`{.Agda} 的被记录的对，由定义域条件知 `e`{.Agda} 低于索引，所以正确性适用。`c`{.Agda} 的元素 `e`{.Agda} 由序数的传递性低于索引，所以完备性适用。
<!--ja-->
`c`{.Agda} の下での正しさと完備さは、添字の下でのそれの制限である。第一成分が `e`{.Agda} である記録された対については、定義域の条件により `e`{.Agda} は添字の下にあるので、正しさが適用できる。`c`{.Agda} の要素 `e`{.Agda} は順序数の推移性により添字の下にあるので、完備さが適用できる。
<!--/-->

```agda
          vals' : Values h (c .fst)
          vals' e t _ q = vals e t (dom e t q) q
          ents' : Entries h (c .fst)
          ents' e e∈ = ents e (ob .fst {x = c .fst} {y = e .fst} e∈ c∈)
```

<!--en-->
The two clauses combine by `ApproxAt-in`{.Agda}: the table is an approximation up to the index.
<!--zh-->
两个子句由 `ApproxAt-in`{.Agda} 结合起来：表是到该索引为止的逼近。
<!--ja-->
二つの条項は `ApproxAt-in`{.Agda} で結ばれる。表は添字までの近似である。
<!--/-->

```agda
        approx : ⟨ (h ∷ γ) ⊨ ApproxAt zero (suc b) ⟩♯
        approx = ApproxAt-in zero (suc b) (h ∷ γ)
          (domAt-intro zero (suc b) (h ∷ γ) onDom) onStep
```

<!--en-->
## Bundles

The recursion has to carry two things at each index: the table of the values below it, and the value there. A bundle at `α`{.Agda} consists of a table over `α`{.Agda}, a set related to `α`{.Agda} by `Entry`{.Agda}, and the proofs of these two facts. Bundles are produced by an induction along membership, which needs a null motive, so they arise only as sheaf existentials. They can nevertheless be recovered as data, since the table and the value are each unique and the carrier is a sheaf.
<!--zh-->
## 束

递归在每个索引处必须携带两样东西：其下各取值的表，以及该处的取值。`α`{.Agda} 处的束由 `α`{.Agda} 上的表、与 `α`{.Agda} 有 `Entry`{.Agda} 关系的集合，以及这两件事的证明组成。束由沿成员关系的归纳产生，而这种归纳需要零化的动机，所以它们只以层化存在量化的形式出现。尽管如此，束仍可作为数据取回，因为表与取值各自唯一，且载体是[层]{.term-ref #sheaf}。
<!--ja-->
## バンドル

再帰は各添字で二つのものを運ばなければならない。その下の値の表と、そこでの値である。`α`{.Agda} でのバンドルは、`α`{.Agda} 上の表、`α`{.Agda} と `Entry`{.Agda} で結ばれる集合、そしてこの二つの事実の証明からなる。バンドルは所属に沿った帰納で作られるが、その帰納は零化命題の動機を要求するので、バンドルは層化存在量化としてしか現れない。それでもバンドルはデータとして取り戻せる。表と値はそれぞれ一意であり、台は層だからである。
<!--/-->

<!--en-->
**Definition** (`Bundle`{.Agda}) The bundle at `α`{.Agda} is a table `h`{.Agda} over `α`{.Agda} together with a set `r`{.Agda} such that `Entry α r`{.Agda} holds.
<!--zh-->
**定义** (`Bundle`{.Agda}) `α`{.Agda} 处的束是 `α`{.Agda} 上的表 `h`{.Agda}，连同使 `Entry α r`{.Agda} 成立的集合 `r`{.Agda}。
<!--ja-->
**定義** (`Bundle`{.Agda}) `α`{.Agda} でのバンドルとは、`α`{.Agda} 上の表 `h`{.Agda} と、`Entry α r`{.Agda} が成り立つ集合 `r`{.Agda} の組である。
<!--/-->

```agda
    Bundle : V♯ → Type (ℓ-suc ℓ)
    Bundle α = Σ[ h ∶ S ] Σ[ r ∶ S ] (IsTable α h × ⟨ Entry α r ⟩♯)
```

<!--en-->
**Lemma** (`extractBundle`{.Agda}) A bundle that merely exists is an actual bundle. The table and the value are extracted separately, each from the corresponding part of the sheaf existential.
<!--zh-->
**引理** (`extractBundle`{.Agda}) 仅仅存在的束就是一个实际的束。表与取值分别从层化存在量化的相应部分取出。
<!--ja-->
**補題** (`extractBundle`{.Agda}) 単に存在するバンドルは実際のバンドルである。表と値は、層化存在量化の対応する部分からそれぞれ取り出される。
<!--/-->

```agda
    opaque
      extractBundle : (B : V♯) → ∥ Bundle B ∥♯[ ℓ ] → Bundle B
      extractBundle B t = hT .fst , (hR .fst , (hT .snd , hR .snd))
        where
```

<!--en-->
The table is extracted by `extract`{.Agda}. The carrier is a sheaf by `isSheafL`{.Agda}, the specification `TableSpec B h`{.Agda} has null values, and tables are unique by `table-unique`{.Agda}.
<!--zh-->
表由 `extract`{.Agda} 取出。载体由 `isSheafL`{.Agda} 是[层]{.term-ref #sheaf}，规格 `TableSpec B h`{.Agda} 的取值是零化命题，而表由 `table-unique`{.Agda} 唯一。
<!--ja-->
表は `extract`{.Agda} で取り出される。台は `isSheafL`{.Agda} により層であり、仕様 `TableSpec B h`{.Agda} の値は零化命題であり、表は `table-unique`{.Agda} により一意である。
<!--/-->

```agda
        hT : Σ[ h ∶ S ] IsTable B h
        hT = extract isSheafL (λ h → TableSpec B h .fst) (λ h → TableSpec B h .snd)
               (table-unique B) (map♯ (λ b → b .fst , b .snd .snd .fst) t)
```

<!--en-->
The value is extracted in the same way, with uniqueness given by `entry-unique`{.Agda}.
<!--zh-->
取值以同样的方式取出，唯一性由 `entry-unique`{.Agda} 给出。
<!--ja-->
値も同じ方法で取り出され、一意性は `entry-unique`{.Agda} が与える。
<!--/-->

```agda
        hR : Σ[ r ∶ S ] ⟨ Entry B r ⟩♯
        hR = extract isSheafL (λ r → Entry B r .fst) (λ r → Entry B r .snd)
               (entry-unique B) (map♯ (λ b → b .snd .fst , b .snd .snd .snd) t)
```

<!--en-->
## Recursion on the ordinals

We now prove the recursion step: if every member of an ordinal `α`{.Agda} merely has a bundle, so does `α`{.Agda}. The table at `α`{.Agda} is obtained by replacement from the values at the members of `α`{.Agda}. It consists of the pairs `pr c z`{.Agda} of a member `c`{.Agda} of `α`{.Agda} with the value `z`{.Agda} that the bundle at `c`{.Agda} records. Replacement needs a formula that describes these pairs, namely `PairGraphAt`{.Agda}, which says that the set is the pair of `c`{.Agda} with some `z`{.Agda} satisfying the graph at `c`{.Agda}. The formula is passed as a parameter `φ`{.Agda} together with its defining equation, so that the readings `PairGraph-in`{.Agda} and `PairGraph-out`{.Agda} apply to it.
<!--zh-->
## 对序数的递归

现在证明递归步：若序数 `α`{.Agda} 的每个元素仅仅有一个束，则 `α`{.Agda} 也仅仅有一个束。`α`{.Agda} 处的表由替换从 `α`{.Agda} 的元素处的取值得到。它由这样的对 `pr c z`{.Agda} 组成：`α`{.Agda} 的元素 `c`{.Agda} 与 `c`{.Agda} 处的束所记录的取值 `z`{.Agda}。替换需要一个描述这些对的公式，即 `PairGraphAt`{.Agda}：它说该集合是 `c`{.Agda} 与某个在 `c`{.Agda} 处满足图的 `z`{.Agda} 所成的对。公式连同其定义等式一起作为参数 `φ`{.Agda} 传入，使读式 `PairGraph-in`{.Agda} 与 `PairGraph-out`{.Agda} 能够应用于它。
<!--ja-->
## 順序数についての再帰

ここで再帰のステップを証明する。順序数 `α`{.Agda} のすべての要素が単にバンドルをもつなら、`α`{.Agda} も単にバンドルをもつ。`α`{.Agda} での表は、`α`{.Agda} の要素での値から置換によって得られる。それは、`α`{.Agda} の要素 `c`{.Agda} と、`c`{.Agda} でのバンドルが記録する値 `z`{.Agda} の対 `pr c z`{.Agda} からなる。置換にはこれらの対を記述する論理式が要り、それが `PairGraphAt`{.Agda} である。それは、集合が `c`{.Agda} と、`c`{.Agda} でグラフを満たすある `z`{.Agda} との対であることを述べる。論理式はその定義の等式とともにパラメータ `φ`{.Agda} として渡され、読み `PairGraph-in`{.Agda} と `PairGraph-out`{.Agda} がそれに適用できる。
<!--/-->

<!--en-->
**Theorem** (`tableBuild`{.Agda}) Let `φ`{.Agda} be a formula equal to `PairGraphAt zero (suc zero)`{.Agda}, let `α`{.Agda} be a constructible ordinal, and suppose that every member `δ`{.Agda} of `α`{.Agda} that is a constructible ordinal merely has a bundle. Then `α`{.Agda} merely has a bundle. The definition is opaque.
<!--zh-->
**定理** (`tableBuild`{.Agda}) 设 `φ`{.Agda} 是等于 `PairGraphAt zero (suc zero)`{.Agda} 的公式，`α`{.Agda} 是可构造序数，且 `α`{.Agda} 的每个是可构造序数的元素 `δ`{.Agda} 都仅仅有一个束。则 `α`{.Agda} 仅仅有一个束。该定义是不透明的。
<!--ja-->
**定理** (`tableBuild`{.Agda}) `φ`{.Agda} を `PairGraphAt zero (suc zero)`{.Agda} に等しい論理式、`α`{.Agda} を構成可能な順序数とし、`α`{.Agda} の要素 `δ`{.Agda} で構成可能な順序数であるものがすべて単にバンドルをもつとする。このとき `α`{.Agda} も単にバンドルをもつ。この定義は不透明である。
<!--/-->

```agda
    opaque
      tableBuild : (φ : Formula S 2) → φ ≡ PairGraphAt zero (suc zero)
                 → (α : V♯)
                 → ((δ : V♯) → δ ∈ᵗ α → ⟨ isL δ ⟩ → IsOrd δ → ∥ Bundle δ ∥♯[ ℓ ])
                 → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
```

<!--en-->
**Proof** The bundle is assembled from the table `H`{.Agda} obtained by replacement, the entry `top`{.Agda} at `α`{.Agda} and the proofs `spec`{.Agda} and `top .snd`{.Agda} about them, wrapped by `∣_∣♯`{.Agda}. The local definitions below build `H`{.Agda} and prove these facts.
<!--zh-->
**证明** 束由替换得到的表 `H`{.Agda}、`α`{.Agda} 处的取值 `top`{.Agda}，以及关于它们的证明 `spec`{.Agda} 与 `top .snd`{.Agda} 组装而成，再由 `∣_∣♯`{.Agda} 包装。下面的局部定义构造 `H`{.Agda} 并证明这些事实。
<!--ja-->
**証明** バンドルは、置換で得られた表 `H`{.Agda}、`α`{.Agda} での項目 `top`{.Agda}、それらについての証明 `spec`{.Agda} と `top .snd`{.Agda} から組み立てられ、`∣_∣♯`{.Agda} で包まれる。以下の局所定義が `H`{.Agda} を構成し、これらの事実を証明する。
<!--/-->

```agda
      tableBuild φ qφ α IH hα oα = ∣ H , (top .fst , (spec , top .snd)) ∣♯
        where
```

<!--en-->
The ordinal `α`{.Agda} is used as a carrier element `A`{.Agda}, with its constructibility `hα`{.Agda}.
<!--zh-->
序数 `α`{.Agda} 以载体元素 `A`{.Agda} 的身份使用，带着它的可构造性 `hα`{.Agda}。
<!--ja-->
順序数 `α`{.Agda} は、その構成可能性 `hα`{.Agda} とともに、台の要素 `A`{.Agda} として使われる。
<!--/-->

```agda
        A : S
        A = α , hα
```

<!--en-->
A member of `α`{.Agda} is an ordinal, by `mem-ord`{.Agda}, so the induction hypothesis applies to it.
<!--zh-->
`α`{.Agda} 的元素是序数 (`mem-ord`{.Agda})，所以归纳假设适用于它。
<!--ja-->
`α`{.Agda} の要素は順序数であり (`mem-ord`{.Agda})、帰納法の仮定がそれに適用できる。
<!--/-->

```agda
        ordOf : (c : S) → c .fst ∈ᵗ α → IsOrd (c .fst)
        ordOf c c∈ = mem-ord {A = α} oα (c .fst) c∈
```

<!--en-->
By the induction hypothesis every member `c`{.Agda} of `α`{.Agda} merely has a bundle, and `extractBundle`{.Agda} turns it into an actual one.
<!--zh-->
由归纳假设，`α`{.Agda} 的每个元素 `c`{.Agda} 都仅仅有一个束，而 `extractBundle`{.Agda} 把它变成一个实际的束。
<!--ja-->
帰納法の仮定により、`α`{.Agda} の各要素 `c`{.Agda} は単にバンドルをもち、`extractBundle`{.Agda} がそれを実際のバンドルに変える。
<!--/-->

```agda
        bun : (c : S) → c .fst ∈ᵗ α → Bundle (c .fst)
        bun c c∈ = extractBundle (c .fst) (IH (c .fst) c∈ (c .snd) (ordOf c c∈))
```

<!--en-->
The value of this bundle at `c`{.Agda} is `value c c∈`{.Agda}, and `valueOK`{.Agda} is the proof that `Entry`{.Agda} relates `c`{.Agda} to it.
<!--zh-->
这个束在 `c`{.Agda} 处的取值是 `value c c∈`{.Agda}，而 `valueOK`{.Agda} 证明 `Entry`{.Agda} 把 `c`{.Agda} 与它联系起来。
<!--ja-->
このバンドルの `c`{.Agda} での値は `value c c∈`{.Agda} であり、`valueOK`{.Agda} は `Entry`{.Agda} が `c`{.Agda} とそれを結ぶことの証明である。
<!--/-->

```agda
        value : (c : S) → c .fst ∈ᵗ α → S
        value c c∈ = bun c c∈ .snd .fst

        valueOK : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ Entry (c .fst) (value c c∈) ⟩♯
        valueOK c c∈ = bun c c∈ .snd .snd .snd
```

<!--en-->
The entry that will be collected into the table is the pair of `c`{.Agda} with its value, formed in the constructible universe by `prʟ`{.Agda}.
<!--zh-->
将被收集进表的条目是 `c`{.Agda} 与其取值的对，由 `prʟ`{.Agda} 在可构造宇宙中形成。
<!--ja-->
表に集められる項目は、`c`{.Agda} とその値の対であり、構成可能宇宙の中で `prʟ`{.Agda} によって作られる。
<!--/-->

```agda
        entry : (c : S) → c .fst ∈ᵗ α → S
        entry c c∈ = prʟ c (value c c∈)
```

<!--en-->
The next claim is that the value at `c`{.Agda} satisfies the graph of the recursion at `c`{.Agda}. The environment holds the value, then a set `k`{.Agda}, then `c`{.Agda}; the position of `k`{.Agda} is the one that the pair occupies inside `φ`{.Agda}, and the graph does not mention it. The claim follows from `graph-table`{.Agda} applied to the table in the bundle at `c`{.Agda}.
<!--zh-->
下一个断言是：`c`{.Agda} 处的取值在 `c`{.Agda} 处满足递归的图。环境依次放着取值、集合 `k`{.Agda} 与 `c`{.Agda}；`k`{.Agda} 的位置正是在 `φ`{.Agda} 之内对所占的位置，图并不提及它。该断言由 `graph-table`{.Agda} 应用于 `c`{.Agda} 处束中的表而得。
<!--ja-->
次の主張は、`c`{.Agda} での値が `c`{.Agda} で再帰のグラフを満たすことである。環境には値、集合 `k`{.Agda}、`c`{.Agda} がこの順に入る。`k`{.Agda} の位置は `φ`{.Agda} の内側で対が占める位置であり、グラフはそれに触れない。主張は、`c`{.Agda} でのバンドルの表に `graph-table`{.Agda} を適用して得られる。
<!--/-->

```agda
        below : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
              → ⟨ (value c c∈ ∷ k ∷ c ∷ []) ⊨ GraphAt zero (suc (suc zero)) ⟩♯
```

<!--en-->
The correctness and the domain of that table are `table-out`{.Agda}, and the entry at `c`{.Agda} is `valueOK`{.Agda}. Completeness remains.
<!--zh-->
那个表的正确性与定义域是 `table-out`{.Agda}，而 `c`{.Agda} 处的条目是 `valueOK`{.Agda}。剩下完备性。
<!--ja-->
その表の正しさと定義域は `table-out`{.Agda} であり、`c`{.Agda} での項目は `valueOK`{.Agda} である。残るのは完備さである。
<!--/-->

```agda
        below c c∈ k = graph-table zero (suc (suc zero))
          (value c c∈ ∷ k ∷ c ∷ []) (bun c c∈ .fst) (ordOf c c∈)
          (reads .snd) ents (reads .fst) (valueOK c c∈)
          where
```

<!--en-->
The two conditions `table-out`{.Agda} provides are read once, as `reads`{.Agda}.
<!--zh-->
`table-out`{.Agda} 提供的两个条件只读取一次，记作 `reads`{.Agda}。
<!--ja-->
`table-out`{.Agda} が与える二つの条件は一度だけ読まれ、`reads`{.Agda} と呼ばれる。
<!--/-->

```agda
          reads : Domain (bun c c∈ .fst) (c .fst) × Values (bun c c∈ .fst) (c .fst)
          reads = table-out (c .fst) (bun c c∈ .fst) (bun c c∈ .snd .snd .fst)
```

<!--en-->
Completeness of the table at `c`{.Agda} is the following. For a member `e`{.Agda} of `c`{.Agda}, the pair of `e`{.Agda} with `value e`{.Agda} is recorded in that table by `table-in`{.Agda}, since `Entry`{.Agda} relates `e`{.Agda} to it.
<!--zh-->
`c`{.Agda} 处的表的完备性如下。对 `c`{.Agda} 的元素 `e`{.Agda}，`e`{.Agda} 与 `value e`{.Agda} 所成的对由 `table-in`{.Agda} 记录在该表中，因为 `Entry`{.Agda} 把 `e`{.Agda} 与它联系起来。
<!--ja-->
`c`{.Agda} での表の完備さは次の通りである。`c`{.Agda} の要素 `e`{.Agda} について、`e`{.Agda} と `value e`{.Agda} の対は、`Entry`{.Agda} が `e`{.Agda} とそれを結ぶので、`table-in`{.Agda} によってその表に記録される。
<!--/-->

```agda
          ents : Entries (bun c c∈ .fst) (c .fst)
          ents e e∈ = ∣ value e e∈' , table-in (c .fst) (bun c c∈ .fst)
                         (bun c c∈ .snd .snd .fst) e (value e e∈') e∈ (valueOK e e∈') ∣♯
            where
```

<!--en-->
The member `e`{.Agda} of `c`{.Agda} is also a member of `α`{.Agda}, by transitivity of the ordinal `α`{.Agda}, and that is where its value was chosen.
<!--zh-->
`c`{.Agda} 的元素 `e`{.Agda} 也是 `α`{.Agda} 的元素，由序数 `α`{.Agda} 的传递性，而它的取值正是在 `α`{.Agda} 之下选定的。
<!--ja-->
`c`{.Agda} の要素 `e`{.Agda} は、順序数 `α`{.Agda} の推移性により `α`{.Agda} の要素でもあり、その値はそこで選ばれたものである。
<!--/-->

```agda
            e∈' : e .fst ∈ᵗ α
            e∈' = oα .fst {x = c .fst} {y = e .fst} e∈ c∈
```

<!--en-->
The pair `entry c c∈`{.Agda} satisfies the formula `φ`{.Agda} at `c`{.Agda}. By `PairGraph-in`{.Agda}, this needs the equation between the pair and the pair of `c`{.Agda} with the value, which is `prʟ-fst`{.Agda}, and the graph at `c`{.Agda}, which is `below`{.Agda}.
<!--zh-->
对 `entry c c∈`{.Agda} 在 `c`{.Agda} 处满足公式 `φ`{.Agda}。由 `PairGraph-in`{.Agda}，这需要该对与「`c`{.Agda} 同取值所成的对」之间的等式，即 `prʟ-fst`{.Agda}，以及 `c`{.Agda} 处的图，即 `below`{.Agda}。
<!--ja-->
対 `entry c c∈`{.Agda} は `c`{.Agda} で論理式 `φ`{.Agda} を満たす。`PairGraph-in`{.Agda} により、これには、その対と「`c`{.Agda} と値の対」との等式、すなわち `prʟ-fst`{.Agda} と、`c`{.Agda} でのグラフ、すなわち `below`{.Agda} が要る。
<!--/-->

```agda
        holds : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (entry c c∈ ∷ c ∷ []) ⊨ φ ⟩♯
        holds c c∈ = PairGraph-in zero (suc zero) (entry c c∈ ∷ c ∷ []) φ qφ
          (value c c∈) (prʟ-fst c (value c c∈)) (below c c∈ (entry c c∈))
```

<!--en-->
Conversely, the pair is the only one satisfying `φ`{.Agda} at `c`{.Agda}: any `k`{.Agda} satisfying `φ`{.Agda} equals `entry c c∈`{.Agda}.
<!--zh-->
反过来，该对是在 `c`{.Agda} 处满足 `φ`{.Agda} 的唯一者：任何满足 `φ`{.Agda} 的 `k`{.Agda} 都等于 `entry c c∈`{.Agda}。
<!--ja-->
逆に、その対は `c`{.Agda} で `φ`{.Agda} を満たす唯一のものである。`φ`{.Agda} を満たすどの `k`{.Agda} も `entry c c∈`{.Agda} に等しい。
<!--/-->

```agda
        only : (c : S) (c∈ : c .fst ∈ᵗ α) (k : S)
             → ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯ → k ≡ entry c c∈
```

<!--en-->
The reading `PairGraph-out`{.Agda} gives, merely, a set `z`{.Agda} with `k`{.Agda} equal to the pair of `c`{.Agda} and `z`{.Agda}, and the graph at `c`{.Agda} holding for `z`{.Agda}. The goal is an equation in the carrier, which is null because the carrier is a sheaf, by `sepSheaf`{.Agda}, and a proposition because it is a set. So `rec♯`{.Agda} eliminates the sheaf existential.
<!--zh-->
读式 `PairGraph-out`{.Agda} 仅仅给出一个集合 `z`{.Agda}，使 `k`{.Agda} 等于 `c`{.Agda} 与 `z`{.Agda} 所成的对，并且图在 `c`{.Agda} 处对 `z`{.Agda} 成立。目标是载体中的一个等式：它是零化命题，因为载体是[层]{.term-ref #sheaf}，由 `sepSheaf`{.Agda} 得到；它又是命题，因为载体是集合。所以 `rec♯`{.Agda} 消去层化存在量化。
<!--ja-->
読み `PairGraph-out`{.Agda} は、単に、`k`{.Agda} が `c`{.Agda} と `z`{.Agda} の対に等しく、グラフが `c`{.Agda} で `z`{.Agda} に対して成り立つような集合 `z`{.Agda} を与える。目標は台の中の等式であり、台が層なので `sepSheaf`{.Agda} により零化命題であり、台が集合なので命題である。したがって `rec♯`{.Agda} が層化存在量化を除去する。
<!--/-->

```agda
        only c c∈ k h = rec♯ ((k ≡ entry c c∈) , isSetS k (entry c c∈))
          (λ P d g → sepSheaf isSheafL P d k (entry c c∈) g)
          read (PairGraph-out zero (suc zero) (k ∷ c ∷ []) φ qφ h)
          where
```

<!--en-->
The remaining step is the equation itself.
<!--zh-->
剩下的一步是这个等式本身。
<!--ja-->
残るのは等式そのものである。
<!--/-->

```agda
          read : PairOf zero (suc zero) (k ∷ c ∷ []) φ qφ → k ≡ entry c c∈
```

<!--en-->
The equality in the carrier reduces by `Σ≡Prop`{.Agda} to an equality of underlying sets, a chain of three steps. The first step, `q`{.Agda}, says that `k`{.Agda} is the pair of `c`{.Agda} and the witness `r`{.Agda}.
<!--zh-->
载体中的相等由 `Σ≡Prop`{.Agda} 化归为[底层]{.gloss}集合的相等，它是三步的链。第一步 `q`{.Agda} 说 `k`{.Agda} 是 `c`{.Agda} 与见证 `r`{.Agda} 所成的对。
<!--ja-->
台の中の等式は `Σ≡Prop`{.Agda} により基礎集合の等式に帰着し、それは三段の連鎖である。第一段 `q`{.Agda} は、`k`{.Agda} が `c`{.Agda} と証人 `r`{.Agda} の対であることを述べる。
<!--/-->

```agda
          read (r , (q , hg)) = Σ≡Prop (λ x → ⟨ isL x ⟩isProp)
            ( q
```

<!--en-->
By `graph-only`{.Agda}, `r`{.Agda} is related to `c`{.Agda} by `Entry`{.Agda}, and so is `value c c∈`{.Agda}. The relation is unique by `entry-unique`{.Agda}, so the two agree, and the second component of the pair is replaced accordingly.
<!--zh-->
由 `graph-only`{.Agda}，`r`{.Agda} 与 `c`{.Agda} 有 `Entry`{.Agda} 关系，`value c c∈`{.Agda} 也是。该关系由 `entry-unique`{.Agda} 是唯一的，所以二者一致，有序对的第二分量随之替换。
<!--ja-->
`graph-only`{.Agda} により、`r`{.Agda} は `c`{.Agda} と `Entry`{.Agda} で結ばれ、`value c c∈`{.Agda} もそうである。この関係は `entry-unique`{.Agda} により一意なので、二つは一致し、対の第二成分がそれに応じて置き換えられる。
<!--/-->

```agda
            ∙ cong (pr (c .fst)) (cong (λ p → p .fst) (entry-unique (c .fst) r (value c c∈)
                (graph-only zero (suc (suc zero)) (r ∷ k ∷ c ∷ []) hg (ordOf c c∈))
                (valueOK c c∈)))
```

<!--en-->
Finally the pair of `c`{.Agda} and `value c c∈`{.Agda} is the underlying set of `entry c c∈`{.Agda}, by `prʟ-fst`{.Agda}.
<!--zh-->
最后，由 `prʟ-fst`{.Agda}，`c`{.Agda} 与 `value c c∈`{.Agda} 的对就是 `entry c c∈`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
最後に、`prʟ-fst`{.Agda} により、`c`{.Agda} と `value c c∈`{.Agda} の対は `entry c c∈`{.Agda} の基礎集合である。
<!--/-->

```agda
            ∙ sym (prʟ-fst c (value c c∈)) )
```

<!--en-->
Existence and uniqueness together say that the graph is functional on the members of `α`{.Agda}. The lemma `mereFunct`{.Agda} turns a merely existing unique value into the contractibility of the type of values, which is what replacement asks for.
<!--zh-->
存在性与唯一性合起来说：图在 `α`{.Agda} 的元素上是函数性的。引理 `mereFunct`{.Agda} 把仅仅存在的唯一取值变成取值类型的可缩性，这正是替换所要求的。
<!--ja-->
存在と一意性をあわせると、グラフが `α`{.Agda} の要素の上で関数的であることになる。補題 `mereFunct`{.Agda} は、単に存在する一意な値を、値の型の可縮性に変える。これが置換の求めるものである。
<!--/-->

```agda
        fc : (c : S) → ⟨ c ∈ˢ A ⟩♯
           → isContr (Σ[ k ∶ S ] ⟨ (k ∷ c ∷ []) ⊨ φ ⟩♯)
        fc c c∈ = mereFunct φ c ∣ entry c c∈ , (holds c c∈ , only c c∈) ∣♯
```

<!--en-->
Replacement, `hasReplacementL`{.Agda}, gives the unique constructible set whose members are the sets satisfying `φ`{.Agda} for some member of `α`{.Agda}. That is the set of the pairs of members of `α`{.Agda} with their values.
<!--zh-->
替换 `hasReplacementL`{.Agda} 给出唯一的可构造集合，其元素是对 `α`{.Agda} 的某个元素满足 `φ`{.Agda} 的那些集合。这就是 `α`{.Agda} 的元素同其取值所成的对的集合。
<!--ja-->
置換 `hasReplacementL`{.Agda} は、`α`{.Agda} のある要素について `φ`{.Agda} を満たす集合をちょうど要素とする、唯一の構成可能集合を与える。これが `α`{.Agda} の要素とその値の対の集合である。
<!--/-->

```agda
        rep : isContr (SetOf (λ z → ∃̃[ c ∶ S ] (c ∈ˢ A) ∧̃ ((z ∷ c ∷ []) ⊨ φ)))
        rep = hasReplacementL A φ fc
```

<!--en-->
The table is the centre of this contractible type.
<!--zh-->
表就是这个可缩类型的中心。
<!--ja-->
表はこの可縮な型の中心である。
<!--/-->

```agda
        H : S
        H = rep .fst .fst
```

<!--en-->
It remains to show that `H`{.Agda} is a table over `α`{.Agda}. In one direction, a member `z`{.Agda} of `H`{.Agda} is recorded. By the defining property of `H`{.Agda}, membership is a sheaf existential: some member `c`{.Agda} of `α`{.Agda} satisfies `φ`{.Agda} at `z`{.Agda}.
<!--zh-->
剩下要证 `H`{.Agda} 是 `α`{.Agda} 上的表。一方面，`H`{.Agda} 的元素 `z`{.Agda} 是被记录的。由 `H`{.Agda} 的定义性质，成员关系是一个层化存在量化：`α`{.Agda} 的某个元素 `c`{.Agda} 在 `z`{.Agda} 处满足 `φ`{.Agda}。
<!--ja-->
残るのは `H`{.Agda} が `α`{.Agda} 上の表であることを示すことである。一方向では、`H`{.Agda} の要素 `z`{.Agda} が記録されている。`H`{.Agda} の定義的な性質により、所属は層化存在量化である。`α`{.Agda} のある要素 `c`{.Agda} が `z`{.Agda} で `φ`{.Agda} を満たす。
<!--/-->

```agda
        toRec : (z : S) → z .fst ∈ᵗ H .fst → ⟨ Recorded α (z .fst) ⟩♯
        toRec z hz = recΩ (Recorded α (z .fst))
          (λ s → fromImage (s .fst) (s .snd .fst) (s .snd .snd))
          (subst ⟨_⟩♯ (rep .fst .snd z) hz)
          where
```

<!--en-->
Given such a `c`{.Agda}, the set `z`{.Agda} equals `entry c c∈`{.Agda} by `only`{.Agda}, so it is the pair of `c`{.Agda} with `value c c∈`{.Agda}, which is recorded, because `valueOK`{.Agda} gives the entry.
<!--zh-->
给定这样的 `c`{.Agda}，由 `only`{.Agda}，集合 `z`{.Agda} 等于 `entry c c∈`{.Agda}，所以它是 `c`{.Agda} 与 `value c c∈`{.Agda} 所成的对，它是被记录的，因为 `valueOK`{.Agda} 给出了条目。
<!--ja-->
そのような `c`{.Agda} が与えられれば、`only`{.Agda} により集合 `z`{.Agda} は `entry c c∈`{.Agda} に等しい。したがってそれは `c`{.Agda} と `value c c∈`{.Agda} の対であり、`valueOK`{.Agda} が項目を与えるので記録されている。
<!--/-->

```agda
          fromImage : (c : S) (c∈ : c .fst ∈ᵗ α) → ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯
                    → ⟨ Recorded α (z .fst) ⟩♯
          fromImage c c∈ hp = ∣ c , (c∈ , ∣ value c c∈
            , ( cong (λ p → p .fst) (only c c∈ z hp) ∙ prʟ-fst c (value c c∈)
              , valueOK c c∈ ) ∣♯) ∣♯
```

<!--en-->
In the other direction, a recorded set `z`{.Agda} belongs to `H`{.Agda}. The goal is a membership, which is null, so `recorded-elim`{.Agda} takes the record apart.
<!--zh-->
另一方面，被记录的集合 `z`{.Agda} 属于 `H`{.Agda}。目标是一个成员关系，它是零化命题，所以 `recorded-elim`{.Agda} 拆开这条记录。
<!--ja-->
もう一方の向きでは、記録された集合 `z`{.Agda} は `H`{.Agda} に属する。目標は所属であって零化命題なので、`recorded-elim`{.Agda} が記録を分解する。
<!--/-->

```agda
        fromRec : (z : S) → ⟨ Recorded α (z .fst) ⟩♯ → z .fst ∈ᵗ H .fst
        fromRec z = recorded-elim α (z .fst) (z .fst ∈ H .fst) toMem
          where
```

<!--en-->
Given `c`{.Agda} in `α`{.Agda} and `r`{.Agda} with `z`{.Agda} equal to their pair and `Entry c r`{.Agda}, we show that `c`{.Agda} satisfies `φ`{.Agda} at `z`{.Agda}, which puts `z`{.Agda} in the replacement set. The sheaf existential is introduced by `∣_∣♯`{.Agda}, with `sat`{.Agda} the proof that `φ`{.Agda} holds.
<!--zh-->
给定 `α`{.Agda} 中的 `c`{.Agda} 与 `r`{.Agda}，使 `z`{.Agda} 等于它们所成的对，且 `Entry c r`{.Agda} 成立，我们证明 `c`{.Agda} 在 `z`{.Agda} 处满足 `φ`{.Agda}，这就把 `z`{.Agda} 放进了替换集合。层化存在量化由 `∣_∣♯`{.Agda} 引入，`sat`{.Agda} 是 `φ`{.Agda} 成立的证明。
<!--ja-->
`α`{.Agda} の中の `c`{.Agda} と、`z`{.Agda} がその対に等しく `Entry c r`{.Agda} が成り立つ `r`{.Agda} が与えられたとき、`c`{.Agda} が `z`{.Agda} で `φ`{.Agda} を満たすことを示す。これで `z`{.Agda} は置換の集合に入る。層化存在量化は `∣_∣♯`{.Agda} で導入され、`sat`{.Agda} は `φ`{.Agda} が成り立つことの証明である。
<!--/-->

```agda
          toMem : (c r : S) → c .fst ∈ᵗ α → z .fst ≡ pr (c .fst) (r .fst)
                → ⟨ Entry (c .fst) r ⟩♯ → z .fst ∈ᵗ H .fst
          toMem c r c∈ q e = subst ⟨_⟩♯ (sym (rep .fst .snd z)) ∣ c , (c∈ , sat) ∣♯
            where
```

<!--en-->
The set `z`{.Agda} equals `entry c c∈`{.Agda}. The recorded value `r`{.Agda} agrees with `value c c∈`{.Agda} by `entry-unique`{.Agda}, because `Entry`{.Agda} relates `c`{.Agda} to both. The equation of sets becomes an equation in the carrier by `Σ≡Prop`{.Agda}.
<!--zh-->
集合 `z`{.Agda} 等于 `entry c c∈`{.Agda}。被记录的取值 `r`{.Agda} 与 `value c c∈`{.Agda} 由 `entry-unique`{.Agda} 一致，因为 `Entry`{.Agda} 把 `c`{.Agda} 同二者都联系起来。集合的等式由 `Σ≡Prop`{.Agda} 变成载体中的等式。
<!--ja-->
集合 `z`{.Agda} は `entry c c∈`{.Agda} に等しい。記録された値 `r`{.Agda} は、`Entry`{.Agda} が `c`{.Agda} を両方と結ぶので、`entry-unique`{.Agda} により `value c c∈`{.Agda} と一致する。集合の等式は `Σ≡Prop`{.Agda} によって台の中の等式になる。
<!--/-->

```agda
            zEntry : z ≡ entry c c∈
            zEntry = Σ≡Prop (λ x → ⟨ isL x ⟩isProp)
              (q ∙ cong (pr (c .fst)) (cong (λ p → p .fst)
                     (entry-unique (c .fst) r (value c c∈) e (valueOK c c∈)))
                 ∙ sym (prʟ-fst c (value c c∈)))
```

<!--en-->
Then `φ`{.Agda} holds at `z`{.Agda} by transporting `holds`{.Agda} along this equation.
<!--zh-->
于是通过沿这个等式传输 `holds`{.Agda}，`φ`{.Agda} 在 `z`{.Agda} 处成立。
<!--ja-->
すると、この等式に沿って `holds`{.Agda} を輸送することで、`φ`{.Agda} は `z`{.Agda} で成り立つ。
<!--/-->

```agda
            sat : ⟨ (z ∷ c ∷ []) ⊨ φ ⟩♯
            sat = subst (λ t → ⟨ (t ∷ c ∷ []) ⊨ φ ⟩♯) (sym zEntry) (holds c c∈)
```

<!--en-->
The two directions are the specification of the table.
<!--zh-->
两个方向合起来就是表的规格。
<!--ja-->
二つの向きが表の仕様である。
<!--/-->

```agda
        spec : IsTable α H
        spec z = toRec z , fromRec z
```

<!--en-->
Finally `entryAt`{.Agda} supplies the value at `α`{.Agda}. The table `H`{.Agda} is correct, by `table-out`{.Agda}, and it is complete, since for each member `c`{.Agda} of `α`{.Agda} the pair of `c`{.Agda} with `value c c∈`{.Agda} is recorded by `table-in`{.Agda}.
<!--zh-->
最后 `entryAt`{.Agda} 提供 `α`{.Agda} 处的取值。表 `H`{.Agda} 由 `table-out`{.Agda} 是正确的；它也是完备的，因为对 `α`{.Agda} 的每个元素 `c`{.Agda}，`c`{.Agda} 与 `value c c∈`{.Agda} 所成的对由 `table-in`{.Agda} 被记录。
<!--ja-->
最後に `entryAt`{.Agda} が `α`{.Agda} での値を与える。表 `H`{.Agda} は `table-out`{.Agda} により正しく、完備でもある。`α`{.Agda} の各要素 `c`{.Agda} について、`c`{.Agda} と `value c c∈`{.Agda} の対が `table-in`{.Agda} によって記録されるからである。
<!--/-->

```agda
        top : Σ[ r ∶ S ] ⟨ Entry α r ⟩♯
        top = entryAt A H oα (table-out α H spec .snd)
          (λ c c∈ → ∣ value c c∈ , table-in α H spec c (value c c∈) c∈ (valueOK c c∈) ∣♯)
```

<!--en-->
The induction along membership into null propositions, `∈-induction`{.Agda}, proves that every constructible ordinal merely has a bundle. Its motive `Mot α`{.Agda} says that if `α`{.Agda} is a constructible ordinal, then `α`{.Agda} merely has a bundle.
<!--zh-->
沿成员关系向零化命题的归纳 `∈-induction`{.Agda} 证明每个可构造序数都仅仅有一个束。它的动机 `Mot α`{.Agda} 说：若 `α`{.Agda} 是可构造序数，则 `α`{.Agda} 仅仅有一个束。
<!--ja-->
零化命題への所属に沿った帰納 `∈-induction`{.Agda} が、すべての構成可能な順序数は単にバンドルをもつことを証明する。その動機 `Mot α`{.Agda} は、`α`{.Agda} が構成可能な順序数ならば `α`{.Agda} は単にバンドルをもつ、というものである。
<!--/-->

```agda
    private
      Mot : V♯ → hProp (ℓ-suc ℓ)
      Mot α = (⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ])
            , isPropΠ λ _ → isPropΠ λ _ → ⟨ ∥ Bundle α ∥♯ₚ[ ℓ ] ⟩isProp
```

<!--en-->
The motive is null, since a sheaf existential is, which is what the induction requires.
<!--zh-->
动机是零化命题，因为层化存在量化是零化命题，这正是归纳所要求的。
<!--ja-->
動機は零化命題である。層化存在量化がそうだからであり、帰納が要求するのはこれである。
<!--/-->

```agda
      nMot : (α : V♯) → isNull ℓ (Mot α)
      nMot α P d g hα oα = null∥∥♯ _ P d λ p → g p hα oα
```

<!--en-->
**Lemma** (`tableAt♯`{.Agda}) Every constructible ordinal merely has a bundle. The inductive step is `tableBuild`{.Agda}, with `φ`{.Agda} instantiated to the formula `PairGraphAt zero (suc zero)`{.Agda} by `refl`{.Agda}.
<!--zh-->
**引理** (`tableAt♯`{.Agda}) 每个可构造序数都仅仅有一个束。归纳步是 `tableBuild`{.Agda}，其中 `φ`{.Agda} 由 `refl`{.Agda} 取为公式 `PairGraphAt zero (suc zero)`{.Agda}。
<!--ja-->
**補題** (`tableAt♯`{.Agda}) すべての構成可能な順序数は単にバンドルをもつ。帰納のステップは `tableBuild`{.Agda} であり、`φ`{.Agda} は `refl`{.Agda} によって論理式 `PairGraphAt zero (suc zero)`{.Agda} に取られる。
<!--/-->

```agda
    opaque
      tableAt♯ : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → ∥ Bundle α ∥♯[ ℓ ]
      tableAt♯ = ∈-induction Mot nMot
        (λ α IH → tableBuild (PairGraphAt zero (suc zero)) refl α IH)
```

<!--en-->
**Theorem** (`tableAt`{.Agda}) Every constructible ordinal has a bundle: a table over it and the value there. The sheaf existential of `tableAt♯`{.Agda} is extracted by `extractBundle`{.Agda}.
<!--zh-->
**定理** (`tableAt`{.Agda}) 每个可构造序数都有一个束：其上的表和该处的取值。`tableAt♯`{.Agda} 的层化存在量化由 `extractBundle`{.Agda} 取出。
<!--ja-->
**定理** (`tableAt`{.Agda}) すべての構成可能な順序数はバンドルをもつ。その上の表と、そこでの値である。`tableAt♯`{.Agda} の層化存在量化は `extractBundle`{.Agda} で取り出される。
<!--/-->

```agda
    opaque
      tableAt : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → Bundle α
      tableAt α hα oα = extractBundle α (tableAt♯ α hα oα)
```

<!--en-->
## The recursion graph defines the value

With a table at every ordinal, the converse of `graph-only`{.Agda} holds without further hypothesis: if `Entry`{.Agda} relates the ordinal at `b`{.Agda} to the value at `w`{.Agda}, then the value satisfies the graph. This is the second half of the statement that the first-order graph defines the recursion.
<!--zh-->
## 递归的图定义取值

每个序数处都有表之后，`graph-only`{.Agda} 的逆无需其他假设即可成立：若 `Entry`{.Agda} 把 `b`{.Agda} 处的序数同 `w`{.Agda} 处的取值联系起来，则该取值满足图。这是「一阶图定义了递归」这一陈述的后一半。
<!--ja-->
## 再帰のグラフは値を定義する

どの順序数にも表があるので、`graph-only`{.Agda} の逆は追加の仮定なしに成り立つ。`Entry`{.Agda} が `b`{.Agda} の順序数と `w`{.Agda} の値を結ぶなら、その値はグラフを満たす。これは、一階のグラフが再帰を定義するという主張の後半である。
<!--/-->

<!--en-->
**Lemma** (`graph-defines`{.Agda}) If the ordinal at `b`{.Agda} is related by `Entry`{.Agda} to the value at `w`{.Agda}, then the value satisfies the graph at `b`{.Agda}.
<!--zh-->
**引理** (`graph-defines`{.Agda}) 若 `Entry`{.Agda} 把 `b`{.Agda} 处的序数与 `w`{.Agda} 处的取值联系起来，则该取值在 `b`{.Agda} 处满足图。
<!--ja-->
**補題** (`graph-defines`{.Agda}) `b`{.Agda} の順序数が `Entry`{.Agda} で `w`{.Agda} の値と結ばれるなら、その値は `b`{.Agda} でグラフを満たす。
<!--/-->

```agda
    module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
      graph-defines : IsOrd ((lookup b γ) .fst)
                    → ⟨ Entry ((lookup b γ) .fst) (lookup w γ) ⟩♯ → ⟨ γ ⊨ GraphAt w b ⟩♯
```

<!--en-->
**Proof** Apply `graph-table`{.Agda} to the table in the bundle at the ordinal at `b`{.Agda}, given by `tableAt`{.Agda}.
<!--zh-->
**证明** 把 `graph-table`{.Agda} 应用于 `tableAt`{.Agda} 给出的、`b`{.Agda} 处序数的束中的表。
<!--ja-->
**証明** `tableAt`{.Agda} が与える、`b`{.Agda} にある順序数のバンドルの表に `graph-table`{.Agda} を適用する。
<!--/-->

```agda
      graph-defines ob e = graph-table w b γ (T .fst) ob (reads .snd) ents (reads .fst) e
        where
```

<!--en-->
The set at `b`{.Agda} is named `B`{.Agda}, and `T`{.Agda} is its bundle.
<!--zh-->
`b`{.Agda} 处的集合记为 `B`{.Agda}，`T`{.Agda} 是它的束。
<!--ja-->
`b`{.Agda} にある集合を `B`{.Agda} と名づけ、`T`{.Agda} をそのバンドルとする。
<!--/-->

```agda
        B : V♯
        B = (lookup b γ) .fst
        T : Bundle B
        T = tableAt B (lookup b γ .snd) ob
```

<!--en-->
Correctness and the domain of the table are `table-out`{.Agda}.
<!--zh-->
表的正确性与定义域是 `table-out`{.Agda}。
<!--ja-->
表の正しさと定義域は `table-out`{.Agda} である。
<!--/-->

```agda
        reads : Domain (T .fst) B × Values (T .fst) B
        reads = table-out B (T .fst) (T .snd .snd .fst)
```

<!--en-->
Completeness uses the bundles at the members of `B`{.Agda}. For a member `c`{.Agda}, the bundle `U`{.Agda} gives a value, and `table-in`{.Agda} records it in the table at `B`{.Agda}.
<!--zh-->
完备性使用 `B`{.Agda} 的元素处的束。对元素 `c`{.Agda}，束 `U`{.Agda} 给出一个取值，而 `table-in`{.Agda} 把它记录在 `B`{.Agda} 处的表中。
<!--ja-->
完備さは `B`{.Agda} の要素でのバンドルを使う。要素 `c`{.Agda} について、バンドル `U`{.Agda} が値を与え、`table-in`{.Agda} がそれを `B`{.Agda} での表に記録する。
<!--/-->

```agda
        ents : Entries (T .fst) B
        ents c c∈ = ∣ U .snd .fst , table-in B (T .fst) (T .snd .snd .fst) c (U .snd .fst) c∈
                                     (U .snd .snd .snd) ∣♯
          where
```

<!--en-->
The bundle at `c`{.Agda} comes from `tableAt`{.Agda}, and `c`{.Agda} is an ordinal because `B`{.Agda} is.
<!--zh-->
`c`{.Agda} 处的束来自 `tableAt`{.Agda}，而 `c`{.Agda} 是序数，因为 `B`{.Agda} 是序数。
<!--ja-->
`c`{.Agda} でのバンドルは `tableAt`{.Agda} から来る。`B`{.Agda} が順序数なので `c`{.Agda} も順序数である。
<!--/-->

```agda
          U : Bundle (c .fst)
          U = tableAt (c .fst) (c .snd) (mem-ord {A = B} ob (c .fst) c∈)
```

</div>
</details>

</div>
</details>

<!--en-->
## The hierarchy as a table

The table construction applies to the hierarchy when `Entry c r`{.Agda} says that `r`{.Agda} is the stage `Lset c`{.Agda}. A table over a bound `B`{.Agda} for this relation is then a constructible set whose members are exactly the pairs of an index `c`{.Agda} below `B`{.Agda} with the stage at `c`{.Agda}. The general results about tables supply the reading and writing of such pairs. What remains is to show that the step `StepAt`{.Agda} describes the stages, so that the hypotheses of `Build`{.Agda} hold.
<!--zh-->
## 作为表的[层级]{.term-ref #hierarchy}

当 `Entry c r`{.Agda} 表示 `r`{.Agda} 是[层]{.term-ref #stage} `Lset c`{.Agda} 时，表的构造就适用于[层级]{.term-ref #hierarchy}。对这个关系，界集 `B`{.Agda} 上的表就是一个可构造集合，其元素恰是 `B`{.Agda} 之下的索引 `c`{.Agda} 同 `c`{.Agda} 处的[层]{.term-ref #stage}所成的对。关于表的一般结果提供这种对的读取与写入。剩下的是证明步进 `StepAt`{.Agda} 描述了各[层]{.term-ref #stage}，从而 `Build`{.Agda} 的各项假设成立。
<!--ja-->
## 表としての階層

`Entry c r`{.Agda} が「`r`{.Agda} は段階 `Lset c`{.Agda} である」を意味するとき、表の構成は階層に適用される。この関係についての界集合 `B`{.Agda} 上の表は、`B`{.Agda} の下の添字 `c`{.Agda} と `c`{.Agda} での段階の対をちょうど要素とする構成可能集合である。表についての一般的な結果が、そのような対の読み書きを与える。残るのは、ステップ `StepAt`{.Agda} が段階を記述することを示し、`Build`{.Agda} の仮定を満たすことである。
<!--/-->

<!--en-->
**Definition** (`IsLset`{.Agda}) The relation `IsLset c z`{.Agda} is the equality of `z`{.Agda} with the stage `Lset c`{.Agda}, as a truth value. We instantiate the module `Table`{.Agda} at it, call the instance `LT`{.Agda}, and keep its correctness condition `Values`{.Agda}. The type of tables over `B`{.Agda} is renamed `IsHier B h`{.Agda}.
<!--zh-->
**定义** (`IsLset`{.Agda}) 关系 `IsLset c z`{.Agda} 是 `z`{.Agda} 与[层]{.term-ref #stage} `Lset c`{.Agda} 的相等，取为真值。我们在它处实例化模块 `Table`{.Agda}，把实例记作 `LT`{.Agda}，并保留其正确性条件 `Values`{.Agda}。`B`{.Agda} 上的表的类型改名为 `IsHier B h`{.Agda}。
<!--ja-->
**定義** (`IsLset`{.Agda}) 関係 `IsLset c z`{.Agda} は、`z`{.Agda} と段階 `Lset c`{.Agda} の等しさを真理値として表したものである。これでモジュール `Table`{.Agda} を具体化し、その具体化を `LT`{.Agda} と呼び、正しさの条件 `Values`{.Agda} を残す。`B`{.Agda} 上の表の型は `IsHier B h`{.Agda} と名前を改める。
<!--/-->

```agda
IsLset : V♯ → S → hProp♯ ℓ (ℓ-suc ℓ)
IsLset c z = PathΩ (z .fst) (Lset c)

private module LT = Table IsLset
open LT public using ( Values ) renaming ( IsTable to IsHier )
```

<!--en-->
**Definition** (`Entries`{.Agda}) For the hierarchy, completeness can be stated more sharply than in `Table`{.Agda}. The entry that must be recorded at an index `c`{.Agda} below `B`{.Agda} is known, namely the pair of `c`{.Agda} with `Lset c`{.Agda}, so `Entries h B`{.Agda} asks that this pair belong to `h`{.Agda}, not merely that some entry be recorded.
<!--zh-->
**定义** (`Entries`{.Agda}) 对于[层级]{.term-ref #hierarchy}，完备性可以比在 `Table`{.Agda} 中陈述得更尖锐。`B`{.Agda} 之下的索引 `c`{.Agda} 处必须被记录的条目是已知的，即 `c`{.Agda} 与 `Lset c`{.Agda} 所成的对，所以 `Entries h B`{.Agda} 要求这个对属于 `h`{.Agda}，而不只是要求某个条目被记录。
<!--ja-->
**定義** (`Entries`{.Agda}) 階層については、完備さを `Table`{.Agda} でより鋭く述べられる。`B`{.Agda} の下の添字 `c`{.Agda} で記録されるべき項目は既知であり、それは `c`{.Agda} と `Lset c`{.Agda} の対である。そこで `Entries h B`{.Agda} は、何らかの項目が記録されるだけではなく、この対が `h`{.Agda} に属することを要求する。
<!--/-->

```agda
Entries : S → V♯ → Type (ℓ-suc ℓ)
Entries h B = (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst
```

<!--en-->
## The step against the tower

The step formula `StepAt v b f`{.Agda} says that the set at `v`{.Agda} has as members exactly the members of the definable power sets of the values that the table at `f`{.Agda} records at the members of the set at `b`{.Agda}. The tower `Lset b`{.Agda} collects the same members, with the stage `Lset δ`{.Agda} in place of the recorded value. Hence, for a correct table, the two descriptions agree. The module below fixes positions `v`{.Agda}, `b`{.Agda} and `f`{.Agda} in an environment `γ`{.Agda} and proves the agreement in both directions: `step-Lset`{.Agda} and `step-table`{.Agda}. They are the facts `step-out`{.Agda} and `step-in`{.Agda} that `Build`{.Agda} asks for.
<!--zh-->
## 步进与塔的对照

步进公式 `StepAt v b f`{.Agda} 说：`v`{.Agda} 处的集合以这样的集合为元素：`f`{.Agda} 处的表在 `b`{.Agda} 处集合的元素上所记录的取值，其可定义幂集的所有元素。塔 `Lset b`{.Agda} 收集的元素相同，只是把被记录的取值换成[层]{.term-ref #stage} `Lset δ`{.Agda}。因此，对于正确的表，两种描述一致。下面的模块在环境 `γ`{.Agda} 中固定位置 `v`{.Agda}、`b`{.Agda} 与 `f`{.Agda}，并在两个方向上证明这一一致性：`step-Lset`{.Agda} 与 `step-table`{.Agda}。它们就是 `Build`{.Agda} 所要求的事实 `step-out`{.Agda} 与 `step-in`{.Agda}。
<!--ja-->
## ステップと塔の対照

ステップの論理式 `StepAt v b f`{.Agda} は、`v`{.Agda} の集合が、`f`{.Agda} の表が `b`{.Agda} の集合の要素で記録する値の定義可能冪集合の要素をちょうど要素とすることを述べる。塔 `Lset b`{.Agda} は、記録された値の代わりに段階 `Lset δ`{.Agda} を使って、同じ要素を集める。したがって、正しい表については二つの記述は一致する。次のモジュールは環境 `γ`{.Agda} の中の位置 `v`{.Agda}、`b`{.Agda}、`f`{.Agda} を固定し、この一致を両方向に証明する。それが `step-Lset`{.Agda} と `step-table`{.Agda} であり、`Build`{.Agda} が要求する事実 `step-out`{.Agda} と `step-in`{.Agda} にあたる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`filled`{.Agda}) A correct table with merely recorded entries has the canonical entries recorded. If `r`{.Agda} is recorded at `c`{.Agda}, correctness says that `r`{.Agda} is the stage at `c`{.Agda}, so the recorded pair is the canonical one. This turns the completeness of `Table`{.Agda}, `LT.Entries`{.Agda}, into the `Entries`{.Agda} above. The lemma is private to the module.
<!--zh-->
**引理** (`filled`{.Agda}) 正确的表，若条目仅仅被记录，则典范条目被记录。若 `r`{.Agda} 记录在 `c`{.Agda} 处，则由正确性，`r`{.Agda} 就是 `c`{.Agda} 处的[层]{.term-ref #stage}，所以被记录的对就是典范的对。这把 `Table`{.Agda} 的完备性 `LT.Entries`{.Agda} 变成上面的 `Entries`{.Agda}。该引理是模块私有的。
<!--ja-->
**補題** (`filled`{.Agda}) 正しい表で項目が単に記録されているなら、正準な項目が記録されている。`r`{.Agda} が `c`{.Agda} で記録されているなら、正しさにより `r`{.Agda} は `c`{.Agda} での段階であり、したがって記録された対は正準なものである。これは `Table`{.Agda} の完備さ `LT.Entries`{.Agda} を上の `Entries`{.Agda} に変える。この補題はモジュールに private である。
<!--/-->

```agda
  private
    filled : Values (lookup f γ) ((lookup b γ) .fst) → LT.Entries (lookup f γ) ((lookup b γ) .fst)
           → Entries (lookup f γ) ((lookup b γ) .fst)
```

<!--en-->
**Proof** The goal is a membership, hence null, so the merely recorded `r`{.Agda} can be opened. Correctness identifies it with the stage at `c`{.Agda}, and the recorded pair is transported along this identification.
<!--zh-->
**证明** 目标是成员关系，因此是零化命题，所以可以打开仅仅被记录的 `r`{.Agda}。正确性把它同认于 `c`{.Agda} 处的[层]{.term-ref #stage}，被记录的对沿这一同认传输。
<!--ja-->
**証明** 目標は所属であり、したがって零化命題なので、単に記録された `r`{.Agda} は開ける。正しさがそれを `c`{.Agda} での段階と同一視し、記録された対がこの同一視に沿って輸送される。
<!--/-->

```agda
    filled vals ents c c∈ = recΩ (pr (c .fst) (Lset (c .fst)) ∈ (lookup f γ) .fst)
      (λ t → subst (λ u → pr (c .fst) u ∈ᵗ (lookup f γ) .fst) (vals c (t .fst) c∈ (t .snd)) (t .snd))
      (ents c c∈)
```

<!--en-->
**Lemma** (`ok`{.Agda}) The side condition `PowOK`{.Agda} of the step holds: the definable power set of every recorded value is constructible. A recorded value at an index `c`{.Agda} below `b`{.Agda} is the stage at `c`{.Agda} by correctness, the index is an ordinal because `b`{.Agda} is, and the definable power set of a stage with an ordinal index is constructible, by `isL-𝒟ₒ`{.Agda}.
<!--zh-->
**引理** (`ok`{.Agda}) 步进的旁条件 `PowOK`{.Agda} 成立：每个被记录取值的可定义幂集都是可构造的。`b`{.Agda} 之下的索引 `c`{.Agda} 处被记录的取值，由正确性就是 `c`{.Agda} 处的[层]{.term-ref #stage}；该索引因 `b`{.Agda} 是序数而是序数；而以序数为索引的[层]{.term-ref #stage}，其可定义幂集由 `isL-𝒟ₒ`{.Agda} 是可构造的。
<!--ja-->
**補題** (`ok`{.Agda}) ステップの横条件 `PowOK`{.Agda} が成り立つ。記録されたどの値の定義可能冪集合も構成可能である。`b`{.Agda} の下の添字 `c`{.Agda} で記録された値は、正しさにより `c`{.Agda} での段階であり、`b`{.Agda} が順序数なのでその添字は順序数であり、順序数を添字とする段階の定義可能冪集合は `isL-𝒟ₒ`{.Agda} により構成可能である。
<!--/-->

```agda
    ok : IsOrd ((lookup b γ) .fst) → Values (lookup f γ) ((lookup b γ) .fst) → PowOK b f γ
    ok ob vals c z rec = subst (λ u → ⟨ isL (𝒟ₒ u) ⟩)
      (sym (vals c z (rec .fst) (rec .snd)))
      (isL-𝒟ₒ (c .fst) (mem-ord {A = (lookup b γ) .fst} ob (c .fst) (rec .fst)))
```

<!--en-->
**Lemma** (`below`{.Agda}) A decomposition of the tower yields a witness of the step. A member `z`{.Agda} of the tower at `b`{.Agda} lies in the definable power set of a stage `Lset δ`{.Agda} for some `δ`{.Agda} below `b`{.Agda}, and the step witness must name an index below `b`{.Agda}, a value recorded there, and the membership of `z`{.Agda} in the definable power set of that value.
<!--zh-->
**引理** (`below`{.Agda}) 塔的一次分解给出步进的见证。`b`{.Agda} 处的塔的元素 `z`{.Agda}，属于某个 `b`{.Agda} 之下的 `δ`{.Agda} 所对应的[层]{.term-ref #stage} `Lset δ`{.Agda} 的可定义幂集；步进的见证必须指出 `b`{.Agda} 之下的一个索引、在那里被记录的取值，以及 `z`{.Agda} 属于该取值的可定义幂集这一事实。
<!--ja-->
**補題** (`below`{.Agda}) 塔の分解はステップの証人を与える。`b`{.Agda} での塔の要素 `z`{.Agda} は、`b`{.Agda} の下のある `δ`{.Agda} について、段階 `Lset δ`{.Agda} の定義可能冪集合に属する。ステップの証人は、`b`{.Agda} の下の添字、そこで記録された値、そして `z`{.Agda} がその値の定義可能冪集合に属することを名指さなければならない。
<!--/-->

```agda
    below : IsOrd ((lookup b γ) .fst) → Entries (lookup f γ) ((lookup b γ) .fst)
          → (z : S) → Σ[ δ ∶ V♯ ] ((δ ∈ᵗ (lookup b γ) .fst) × (z .fst ∈ᵗ 𝒟ₒ (Lset δ)))
          → StepOf b f γ z
```

<!--en-->
**Proof** The witness is given at the index `δ`{.Agda}, as a carrier element `d`{.Agda}. By completeness the canonical entry is recorded there, and the recorded value is the stage at `δ`{.Agda}, presented as an element of the constructible universe by `LsetS`{.Agda}. The membership of `z`{.Agda} comes from the decomposition.
<!--zh-->
**证明** 见证在索引 `δ`{.Agda} 处给出，把它作为载体元素 `d`{.Agda}。由完备性，那里记录了典范条目，被记录的取值是 `δ`{.Agda} 处的[层]{.term-ref #stage}，由 `LsetS`{.Agda} 呈现为可构造宇宙的元素。`z`{.Agda} 的成员关系来自分解。
<!--ja-->
**証明** 証人は添字 `δ`{.Agda} で、台の要素 `d`{.Agda} として与えられる。完備さにより、そこでは正準な項目が記録され、記録された値は `δ`{.Agda} での段階であり、`LsetS`{.Agda} によって構成可能宇宙の要素として提示される。`z`{.Agda} の所属は分解から来る。
<!--/-->

```agda
    below ob ents z (δ , (δ∈ , hz)) = d , (LsetS δ oδ , ((δ∈ , ents d δ∈) , hz))
      where
```

<!--en-->
The index `δ`{.Agda} is an ordinal, by `mem-ord`{.Agda}, because it is a member of the ordinal at `b`{.Agda}.
<!--zh-->
索引 `δ`{.Agda} 是序数 (`mem-ord`{.Agda})，因为它是 `b`{.Agda} 处序数的元素。
<!--ja-->
添字 `δ`{.Agda} は、`b`{.Agda} にある順序数の要素なので、順序数である (`mem-ord`{.Agda})。
<!--/-->

```agda
      oδ : IsOrd δ
      oδ = mem-ord {A = (lookup b γ) .fst} ob δ δ∈
```

<!--en-->
The carrier element `d`{.Agda} packages `δ`{.Agda} with its constructibility, which holds because `δ`{.Agda} belongs to the constructible set at `b`{.Agda}.
<!--zh-->
载体元素 `d`{.Agda} 把 `δ`{.Agda} 同它的可构造性打包，这成立是因为 `δ`{.Agda} 属于 `b`{.Agda} 处的可构造集合。
<!--ja-->
台の要素 `d`{.Agda} は `δ`{.Agda} とその構成可能性を包む。それが成り立つのは、`δ`{.Agda} が `b`{.Agda} にある構成可能集合に属するからである。
<!--/-->

```agda
      d : S
      d = δ , isL-trans {x = (lookup b γ) .fst} {y = δ} δ∈ (lookup b γ .snd)
```

<!--en-->
**Lemma** (`above`{.Agda}) Conversely, a witness of the step places its member in the tower. By correctness the recorded value `w`{.Agda} at `c`{.Agda} is the stage at `c`{.Agda}, so `z`{.Agda} lies in the definable power set of that stage, and `Lset-in`{.Agda} carries it into the tower at `b`{.Agda}.
<!--zh-->
**引理** (`above`{.Agda}) 反过来，步进的见证把它的元素放进塔里。由正确性，`c`{.Agda} 处被记录的取值 `w`{.Agda} 就是 `c`{.Agda} 处的[层]{.term-ref #stage}，所以 `z`{.Agda} 属于该[层]{.term-ref #stage}的可定义幂集，而 `Lset-in`{.Agda} 把它带进 `b`{.Agda} 处的塔。
<!--ja-->
**補題** (`above`{.Agda}) 逆に、ステップの証人はその要素を塔の中に置く。正しさにより、`c`{.Agda} で記録された値 `w`{.Agda} は `c`{.Agda} での段階なので、`z`{.Agda} はその段階の定義可能冪集合に属し、`Lset-in`{.Agda} がそれを `b`{.Agda} での塔の中へ運ぶ。
<!--/-->

```agda
    above : Values (lookup f γ) ((lookup b γ) .fst) → (z : S) → StepOf b f γ z
          → z .fst ∈ᵗ Lset ((lookup b γ) .fst)
    above vals z (c , (w , (rec , hz))) =
      Lset-in ((lookup b γ) .fst) (c .fst) (z .fst) (rec .fst)
        (subst (λ u → z .fst ∈ᵗ 𝒟ₒ u) (vals c w (rec .fst) (rec .snd)) hz)
```

<!--en-->
**Lemma** (`step-Lset`{.Agda}) If the step is satisfied at the environment, the index is an ordinal, and the table is correct and merely complete below it, then the value is the tower at the index.
<!--zh-->
**引理** (`step-Lset`{.Agda}) 若步进在该环境处成立，索引是序数，且表在其下正确并仅仅完备，则取值就是索引处的塔。
<!--ja-->
**補題** (`step-Lset`{.Agda}) ステップが環境で成り立ち、添字が順序数で、表がその下で正しく、単に完備であるなら、値は添字での塔に等しい。
<!--/-->

```agda
  step-Lset : IsOrd ((lookup b γ) .fst)
            → Values (lookup f γ) ((lookup b γ) .fst)
            → LT.Entries (lookup f γ) ((lookup b γ) .fst)
            → ⟨ γ ⊨ StepAt v b f ⟩♯ → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
```

<!--en-->
**Proof** Two sets of the hierarchy with the same members are equal, by `extensionality`{.Agda}. It suffices to prove the two inclusions, `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
**证明** [层级]{.term-ref #hierarchy}中元素相同的两个集合相等，这是 `extensionality`{.Agda}。只需证明两个包含关系 `fwd`{.Agda} 与 `bwd`{.Agda}。
<!--ja-->
**証明** 階層の、同じ要素をもつ二つの集合は、`extensionality`{.Agda} により等しい。二つの包含 `fwd`{.Agda} と `bwd`{.Agda} を示せば十分である。
<!--/-->

```agda
  step-Lset ob vals ents h = extensionality _ _ fwd bwd
    where
```

<!--en-->
A member `x`{.Agda} of the value yields a witness of the step, merely, by `StepAt-out`{.Agda}, using `ok`{.Agda}. The goal is a membership, hence null, so the witness can be opened, and `above`{.Agda} places `x`{.Agda} in the tower.
<!--zh-->
取值的元素 `x`{.Agda} 借助 `ok`{.Agda}，由 `StepAt-out`{.Agda} 仅仅给出步进的见证。目标是成员关系，因此是零化命题，所以可以打开见证，而 `above`{.Agda} 把 `x`{.Agda} 放进塔里。
<!--ja-->
値の要素 `x`{.Agda} は、`ok`{.Agda} を使って、`StepAt-out`{.Agda} により、単にステップの証人を与える。目標は所属であり、したがって零化命題なので、証人を開くことができ、`above`{.Agda} が `x`{.Agda} を塔の中に置く。
<!--/-->

```agda
    fwd : (x : V♯) → x ∈ᵗ (lookup v γ) .fst → x ∈ᵗ Lset ((lookup b γ) .fst)
    fwd x hx = recΩ (x ∈ Lset ((lookup b γ) .fst))
      (above vals z) (StepAt-out v b f γ h (ok ob vals) z hx)
      where
```

<!--en-->
To apply `above`{.Agda}, the member `x`{.Agda} is needed as a carrier element. It is constructible because it belongs to the constructible value.
<!--zh-->
要应用 `above`{.Agda}，需要把元素 `x`{.Agda} 当作载体元素。它是可构造的，因为它属于可构造的取值。
<!--ja-->
`above`{.Agda} を適用するには、要素 `x`{.Agda} を台の要素として必要とする。それは構成可能な値に属するので、構成可能である。
<!--/-->

```agda
      z : S
      z = x , isL-trans {x = (lookup v γ) .fst} {y = x} hx (lookup v γ .snd)
```

<!--en-->
In the other direction, the tower decomposes a member `x`{.Agda}, merely, into a stage `Lset δ`{.Agda} below the index whose definable power set contains it, by `Lset-out`{.Agda}. The goal is again null, so this decomposition can be opened, and `put`{.Agda} below turns it into membership in the value.
<!--zh-->
另一个方向上，塔把元素 `x`{.Agda} 仅仅分解为索引之下某个[层]{.term-ref #stage} `Lset δ`{.Agda}，其可定义幂集含有 `x`{.Agda}，这是 `Lset-out`{.Agda}。目标同样是零化命题，所以可以打开这个分解，下面的 `put`{.Agda} 把它变成对取值的成员关系。
<!--ja-->
逆向きでは、塔は要素 `x`{.Agda} を、`Lset-out`{.Agda} により、単に、添字の下の段階 `Lset δ`{.Agda} でその定義可能冪集合が `x`{.Agda} を含むものに分解する。目標はここでも零化命題なので、この分解を開くことができ、下の `put`{.Agda} がそれを値への所属に変える。
<!--/-->

```agda
    bwd : (x : V♯) → x ∈ᵗ Lset ((lookup b γ) .fst) → x ∈ᵗ (lookup v γ) .fst
    bwd x hx = recΩ (x ∈ (lookup v γ) .fst) put (Lset-out ((lookup b γ) .fst) x hx)
      where
```

<!--en-->
Again `x`{.Agda} is a carrier element, because it belongs to the stage at the index, which is constructible by `LsetS`{.Agda}.
<!--zh-->
这里 `x`{.Agda} 同样是载体元素，因为它属于索引处的[层]{.term-ref #stage}，而该[层]{.term-ref #stage}由 `LsetS`{.Agda} 是可构造的。
<!--ja-->
ここでも `x`{.Agda} は台の要素である。それは添字での段階に属し、その段階は `LsetS`{.Agda} により構成可能だからである。
<!--/-->

```agda
      z : S
      z = x , isL-trans {x = Lset ((lookup b γ) .fst)} {y = x} hx (LsetS ((lookup b γ) .fst) ob .snd)
```

<!--en-->
The decomposition becomes a witness by `below`{.Agda}, using the canonical entries from `filled`{.Agda}, and the backward reading of the step, `StepAt-back`{.Agda}, turns the witness into membership in the value.
<!--zh-->
分解经 `below`{.Agda} 变成见证，其中用到来自 `filled`{.Agda} 的典范条目；步进的反向读式 `StepAt-back`{.Agda} 再把见证变成对取值的成员关系。
<!--ja-->
分解は `below`{.Agda} によって証人になる。その際 `filled`{.Agda} からの正準な項目を使う。ステップの逆向きの読み `StepAt-back`{.Agda} が証人を値への所属に変える。
<!--/-->

```agda
      put : Σ[ δ ∶ V♯ ] ((δ ∈ᵗ (lookup b γ) .fst) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → x ∈ᵗ (lookup v γ) .fst
      put s = StepAt-back v b f γ h (ok ob vals) z (below ob (filled vals ents) z s)
```

<!--en-->
**Lemma** (`step-table`{.Agda}) The converse: if the value is the tower at the index, the step is satisfied. The hypotheses are the same, with the identification `q`{.Agda} of the value with the tower.
<!--zh-->
**引理** (`step-table`{.Agda}) 逆命题：若取值就是索引处的塔，则步进成立。假设相同，另加取值与塔的同认 `q`{.Agda}。
<!--ja-->
**補題** (`step-table`{.Agda}) 逆である。値が添字での塔なら、ステップが成り立つ。仮定は同じで、値と塔の同一視 `q`{.Agda} が加わる。
<!--/-->

```agda
  step-table : IsOrd ((lookup b γ) .fst)
             → Values (lookup f γ) ((lookup b γ) .fst)
             → LT.Entries (lookup f γ) ((lookup b γ) .fst)
             → (lookup v γ) .fst ≡ Lset ((lookup b γ) .fst)
             → ⟨ γ ⊨ StepAt v b f ⟩♯
```

<!--en-->
**Proof** The step is introduced by `StepAt-in`{.Agda}, which needs `ok`{.Agda} and the two directions: every member of the value merely has a witness, and every witness places its member in the value.
<!--zh-->
**证明** 步进由 `StepAt-in`{.Agda} 引入，它需要 `ok`{.Agda} 与两个方向：取值的每个元素都仅仅有见证，且每个见证都把它的元素放进取值。
<!--ja-->
**証明** ステップは `StepAt-in`{.Agda} によって導入される。それには `ok`{.Agda} と二つの向きが要る。値のどの要素も単に証人をもつこと、そしてどの証人もその要素を値の中に置くことである。
<!--/-->

```agda
  step-table ob vals ents q = StepAt-in v b f γ (ok ob vals) into back
    where
```

<!--en-->
A member `z`{.Agda} of the value is first transported into the tower along `q`{.Agda}. The tower decomposes it, merely, by `Lset-out`{.Agda}, and `below`{.Agda} converts the decomposition into a witness, under `map♯`{.Agda}.
<!--zh-->
取值的元素 `z`{.Agda} 先沿 `q`{.Agda} 传输进塔里。塔把它仅仅分解，这是 `Lset-out`{.Agda}；`below`{.Agda} 在 `map♯`{.Agda} 之下把分解变成见证。
<!--ja-->
値の要素 `z`{.Agda} は、まず `q`{.Agda} に沿って塔へ輸送される。塔がそれを `Lset-out`{.Agda} により単に分解し、`below`{.Agda} が `map♯`{.Agda} のもとでその分解を証人に変える。
<!--/-->

```agda
    into : (z : S) → z .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ z ∥♯[ ℓ ]
    into z hz = map♯ (below ob (filled vals ents) z)
      (Lset-out ((lookup b γ) .fst) (z .fst) (subst (z .fst ∈ᵗ_) q hz))
```

<!--en-->
Conversely, a witness places `z`{.Agda} in the tower by `above`{.Agda}, and the transport along `q`{.Agda} runs the other way.
<!--zh-->
反过来，见证经 `above`{.Agda} 把 `z`{.Agda} 放进塔里，沿 `q`{.Agda} 的传输方向相反。
<!--ja-->
逆に、証人は `above`{.Agda} によって `z`{.Agda} を塔の中に置き、`q`{.Agda} に沿った輸送は逆向きに走る。
<!--/-->

```agda
    back : (z : S) → StepOf b f γ z → z .fst ∈ᵗ (lookup v γ) .fst
    back z s = subst (z .fst ∈ᵗ_) (sym q) (above vals z s)
```

</div>
</details>

<!--en-->
## The table of the hierarchy

The two remaining hypotheses of `Build`{.Agda} are immediate for the hierarchy. The relation `IsLset`{.Agda} relates an index to at most one set, because every such set equals the stage at the index. And at an ordinal index the stage itself is related to it, so the step can always be carried out, with no use of the table.
<!--zh-->
## [层级]{.term-ref #hierarchy}的表

`Build`{.Agda} 剩下的两条假设对[层级]{.term-ref #hierarchy}是显然的。关系 `IsLset`{.Agda} 把一个索引至多同一个集合联系起来，因为这样的集合都等于该索引处的[层]{.term-ref #stage}。而在序数索引处，[层]{.term-ref #stage}本身就与之有此关系，所以步进总能执行，完全不必使用表。
<!--ja-->
## 階層の表

`Build`{.Agda} の残る二つの仮定は、階層については直ちに成り立つ。関係 `IsLset`{.Agda} は一つの添字を高々一つの集合と結ぶ。そのような集合はどれも、その添字での段階に等しいからである。そして順序数の添字では段階自身がそれと結ばれるので、表を使うことなく、ステップはつねに実行できる。
<!--/-->

<!--en-->
**Lemma** (`lset-unique`{.Agda}) Two sets related to the same index by `IsLset`{.Agda} are equal: both equal the stage there, and the equation of underlying sets is an equation in the carrier, by `Σ≡Prop`{.Agda}.
<!--zh-->
**引理** (`lset-unique`{.Agda}) 与同一索引有 `IsLset`{.Agda} 关系的两个集合相等：二者都等于那里的[层]{.term-ref #stage}，而[底层]{.gloss}集合的等式由 `Σ≡Prop`{.Agda} 成为载体中的等式。
<!--ja-->
**補題** (`lset-unique`{.Agda}) 同じ添字と `IsLset`{.Agda} で結ばれる二つの集合は等しい。どちらもそこでの段階に等しく、基礎の集合の等式は `Σ≡Prop`{.Agda} により台の中の等式になる。
<!--/-->

```agda
private
  lset-unique : (c : V♯) (r r' : S) → ⟨ IsLset c r ⟩♯ → ⟨ IsLset c r' ⟩♯ → r ≡ r'
  lset-unique c r r' p q = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (p ∙ sym q)
```

<!--en-->
**Lemma** (`lsetAt`{.Agda}) At an ordinal `A`{.Agda}, the stage `LsetS (A .fst) oA`{.Agda} is related to `A`{.Agda} by `IsLset`{.Agda}, with the trivial proof `refl`{.Agda}. The table and its properties are not used.
<!--zh-->
**引理** (`lsetAt`{.Agda}) 在序数 `A`{.Agda} 处，[层]{.term-ref #stage} `LsetS (A .fst) oA`{.Agda} 与 `A`{.Agda} 有 `IsLset`{.Agda} 关系，证明是平凡的 `refl`{.Agda}。这里不使用表及其性质。
<!--ja-->
**補題** (`lsetAt`{.Agda}) 順序数 `A`{.Agda} において、段階 `LsetS (A .fst) oA`{.Agda} は `A`{.Agda} と `IsLset`{.Agda} で結ばれ、証明は自明な `refl`{.Agda} である。表とその性質は使われない。
<!--/-->

```agda
  lsetAt : (A H : S) → IsOrd (A .fst) → Values H (A .fst) → LT.Entries H (A .fst)
         → Σ[ r ∶ S ] ⟨ IsLset (A .fst) r ⟩♯
  lsetAt A H oA _ _ = LsetS (A .fst) oA , refl
```

<!--en-->
We instantiate `Build`{.Agda} at the step `StepAt`{.Agda} and the four facts `step-Lset`{.Agda}, `step-table`{.Agda}, `lset-unique`{.Agda} and `lsetAt`{.Agda}. Its results now speak about the hierarchy.
<!--zh-->
我们在步进 `StepAt`{.Agda} 与四条事实 `step-Lset`{.Agda}、`step-table`{.Agda}、`lset-unique`{.Agda}、`lsetAt`{.Agda} 处实例化 `Build`{.Agda}。它的结果现在谈论的是[层级]{.term-ref #hierarchy}。
<!--ja-->
`Build`{.Agda} を、ステップ `StepAt`{.Agda} と四つの事実 `step-Lset`{.Agda}、`step-table`{.Agda}、`lset-unique`{.Agda}、`lsetAt`{.Agda} で具体化する。その結果はこれで階層について語る。
<!--/-->

```agda
private module LB = LT.Build StepAt step-Lset step-table lset-unique lsetAt
```

<!--en-->
## The table of the stages

For a constructible ordinal `α`{.Agda}, the bundle at `α`{.Agda} contains a table of the hierarchy up to `α`{.Agda}. We call it `hierL`{.Agda}. Its members are exactly the pairs of an index `c`{.Agda} below `α`{.Agda} with the stage `Lset c`{.Agda}.
<!--zh-->
## 各[层]{.term-ref #stage}的表

对可构造序数 `α`{.Agda}，`α`{.Agda} 处的束含有一个直至 `α`{.Agda} 的[层级]{.term-ref #hierarchy}之表。我们把它记作 `hierL`{.Agda}。它的元素恰是 `α`{.Agda} 之下的索引 `c`{.Agda} 同[层]{.term-ref #stage} `Lset c`{.Agda} 所成的对。
<!--ja-->
## 諸段階の表

構成可能な順序数 `α`{.Agda} に対し、`α`{.Agda} でのバンドルは `α`{.Agda} までの階層の表を含む。これを `hierL`{.Agda} と呼ぶ。その要素は、`α`{.Agda} の下の添字 `c`{.Agda} と段階 `Lset c`{.Agda} の対ちょうどである。
<!--/-->

<!--en-->
**Construction** (`hierL`{.Agda}) The table is the first component of the bundle given by `tableAt`{.Agda}.
<!--zh-->
**构造** (`hierL`{.Agda}) 这个表是 `tableAt`{.Agda} 所给出的束的第一分量。
<!--ja-->
**構成** (`hierL`{.Agda}) この表は、`tableAt`{.Agda} が与えるバンドルの第一成分である。
<!--/-->

```agda
hierL : (α : V♯) → ⟨ isL α ⟩ → IsOrd α → S
hierL α hα oα = LB.tableAt α hα oα .fst
```

<!--en-->
**Lemma** (`hierL-spec`{.Agda}) The table `hierL`{.Agda} is a table of the hierarchy over `α`{.Agda}, as the bundle records.
<!--zh-->
**引理** (`hierL-spec`{.Agda}) 表 `hierL`{.Agda} 是 `α`{.Agda} 上的[层级]{.term-ref #hierarchy}之表，正如束所记录的那样。
<!--ja-->
**補題** (`hierL-spec`{.Agda}) 表 `hierL`{.Agda} は、バンドルが記録する通り、`α`{.Agda} 上の階層の表である。
<!--/-->

```agda
hierL-spec : (α : V♯) (hα : ⟨ isL α ⟩) (oα : IsOrd α) → IsHier α (hierL α hα oα)
hierL-spec α hα oα = LB.tableAt α hα oα .snd .snd .fst
```

<!--en-->
## Reading the table of the stages

Let `h`{.Agda} be a table of the hierarchy over an ordinal `B`{.Agda}. Its entries can be read and written directly. A pair recorded in `h`{.Agda} has its index below `B`{.Agda} and its second component equal to the stage at the index. Conversely, the pair of any index below `B`{.Agda} with its stage is recorded in `h`{.Agda}.
<!--zh-->
## 读取各[层]{.term-ref #stage}的表

设 `h`{.Agda} 是序数 `B`{.Agda} 上的[层级]{.term-ref #hierarchy}之表。它的条目可以直接读取与写入。记录在 `h`{.Agda} 中的对，其索引在 `B`{.Agda} 之下，第二分量等于该索引处的[层]{.term-ref #stage}。反过来，`B`{.Agda} 之下任一索引同它的[层]{.term-ref #stage}所成的对都记录在 `h`{.Agda} 中。
<!--ja-->
## 諸段階の表を読む

`h`{.Agda} を順序数 `B`{.Agda} 上の階層の表とする。その項目は直接に読み書きできる。`h`{.Agda} に記録された対は、その添字が `B`{.Agda} の下にあり、第二成分がその添字での段階に等しい。逆に、`B`{.Agda} の下の任意の添字とその段階の対は `h`{.Agda} に記録されている。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : V♯) (oB : IsOrd B) (h : S) (sp : IsHier B h) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`hier-out`{.Agda}) If the pair of `c`{.Agda} and `z`{.Agda} is recorded in `h`{.Agda}, then `c`{.Agda} is below `B`{.Agda} and `z`{.Agda} is the stage at `c`{.Agda}. This is `table-read`{.Agda} at the relation `IsLset`{.Agda}.
<!--zh-->
**引理** (`hier-out`{.Agda}) 若 `c`{.Agda} 与 `z`{.Agda} 所成的对记录在 `h`{.Agda} 中，则 `c`{.Agda} 低于 `B`{.Agda}，且 `z`{.Agda} 是 `c`{.Agda} 处的[层]{.term-ref #stage}。这就是在关系 `IsLset`{.Agda} 处的 `table-read`{.Agda}。
<!--ja-->
**補題** (`hier-out`{.Agda}) `c`{.Agda} と `z`{.Agda} の対が `h`{.Agda} に記録されているなら、`c`{.Agda} は `B`{.Agda} の下にあり、`z`{.Agda} は `c`{.Agda} での段階である。これは関係 `IsLset`{.Agda} での `table-read`{.Agda} である。
<!--/-->

```agda
  hier-out : (c z : S) → pr (c .fst) (z .fst) ∈ᵗ h .fst → (c .fst ∈ᵗ B) × (z .fst ≡ Lset (c .fst))
  hier-out = LT.table-read B h sp
```

<!--en-->
**Lemma** (`hier-in`{.Agda}) If `c`{.Agda} is below `B`{.Agda}, the pair of `c`{.Agda} with the stage at `c`{.Agda} is recorded in `h`{.Agda}. This is `table-in`{.Agda}, where the relation holds by `refl`{.Agda} at the stage `LsetS`{.Agda}, and `c`{.Agda} is an ordinal because `B`{.Agda} is.
<!--zh-->
**引理** (`hier-in`{.Agda}) 若 `c`{.Agda} 低于 `B`{.Agda}，则 `c`{.Agda} 同 `c`{.Agda} 处的[层]{.term-ref #stage}所成的对记录在 `h`{.Agda} 中。这就是 `table-in`{.Agda}，其中关系在[层]{.term-ref #stage} `LsetS`{.Agda} 处由 `refl`{.Agda} 成立，而 `c`{.Agda} 因 `B`{.Agda} 是序数而是序数。
<!--ja-->
**補題** (`hier-in`{.Agda}) `c`{.Agda} が `B`{.Agda} の下にあるなら、`c`{.Agda} とその段階の対は `h`{.Agda} に記録されている。これは `table-in`{.Agda} であり、関係は段階 `LsetS`{.Agda} で `refl`{.Agda} により成り立ち、`B`{.Agda} が順序数なので `c`{.Agda} も順序数である。
<!--/-->

```agda
  hier-in : (c : S) → c .fst ∈ᵗ B → pr (c .fst) (Lset (c .fst)) ∈ᵗ h .fst
  hier-in c c∈ = LT.table-in B h sp c (LsetS (c .fst) (mem-ord {A = B} oB (c .fst) c∈)) c∈ refl
```

</div>
</details>

<!--en-->
## The graph of the tower

The graph `LsetGraphAt w b`{.Agda} is the graph of the recursion for the step `StepAt`{.Agda}. The results about `Build`{.Agda} say that it describes the tower: it holds at an ordinal exactly when the value is the stage there. The module below fixes positions `w`{.Agda} and `b`{.Agda} in an environment `γ`{.Agda}, for the value and the index.
<!--zh-->
## 塔的图

图 `LsetGraphAt w b`{.Agda} 就是步进 `StepAt`{.Agda} 的递归之图。关于 `Build`{.Agda} 的结果说，它描述了塔：它在某个序数处成立，当且仅当取值就是那里的[层]{.term-ref #stage}。下面的模块在环境 `γ`{.Agda} 中固定位置 `w`{.Agda} 与 `b`{.Agda}，分别对应取值与索引。
<!--ja-->
## 塔のグラフ

グラフ `LsetGraphAt w b`{.Agda} は、ステップ `StepAt`{.Agda} についての再帰のグラフである。`Build`{.Agda} についての結果が示すのは、それが塔を記述するということである。順序数でそれが成り立つのは、値がそこでの段階であるとき、かつそのときに限る。次のモジュールは、環境 `γ`{.Agda} の中の位置 `w`{.Agda} と `b`{.Agda} を、値と添字のために固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (w b : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`Lset-only`{.Agda}) If the value at `w`{.Agda} satisfies the tower graph at an ordinal index, then it is the stage at that index. This is `graph-only`{.Agda}, with the relation `IsLset`{.Agda} unfolded to an equation.
<!--zh-->
**引理** (`Lset-only`{.Agda}) 若 `w`{.Agda} 处的取值在序数索引处满足塔的图，则它就是该索引处的[层]{.term-ref #stage}。这是 `graph-only`{.Agda}，其中关系 `IsLset`{.Agda} 展开为一个等式。
<!--ja-->
**補題** (`Lset-only`{.Agda}) `w`{.Agda} の値が順序数の添字で塔のグラフを満たすなら、それはその添字での段階である。これは `graph-only`{.Agda} で、関係 `IsLset`{.Agda} を等式に展開したものである。
<!--/-->

```agda
  Lset-only : ⟨ γ ⊨ LsetGraphAt w b ⟩♯ → IsOrd ((lookup b γ) .fst)
            → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
  Lset-only = LB.graph-only w b γ
```

<!--en-->
**Lemma** (`Lset-defines`{.Agda}) Conversely, if the value at `w`{.Agda} is the stage at an ordinal index, then it satisfies the tower graph. This is `graph-defines`{.Agda}. Together the two lemmas say that the first-order formula `LsetGraphAt`{.Agda} defines the tower inside the constructible universe.
<!--zh-->
**引理** (`Lset-defines`{.Agda}) 反过来，若 `w`{.Agda} 处的取值是序数索引处的[层]{.term-ref #stage}，则它满足塔的图。这是 `graph-defines`{.Agda}。两条引理合起来说：一阶公式 `LsetGraphAt`{.Agda} 在可构造宇宙内部定义了塔。
<!--ja-->
**補題** (`Lset-defines`{.Agda}) 逆に、`w`{.Agda} の値が順序数の添字での段階なら、それは塔のグラフを満たす。これは `graph-defines`{.Agda} である。二つの補題をあわせると、一階の論理式 `LsetGraphAt`{.Agda} が構成可能宇宙の内部で塔を定義する。
<!--/-->

```agda
  Lset-defines : IsOrd ((lookup b γ) .fst)
               → (lookup w γ) .fst ≡ Lset ((lookup b γ) .fst)
               → ⟨ γ ⊨ LsetGraphAt w b ⟩♯
  Lset-defines = LB.graph-defines w b γ
```

</div>
</details>

<!--en-->
## Recap

A table records the set that a relation `Entry`{.Agda} prescribes at each index below a bound (`IsTable`{.Agda}). It is unique (`table-unique`{.Agda}), and its entries are read and written by `table-read`{.Agda} and `table-in`{.Agda}. For a recursion given by a step, a table is an approximation (`graph-table`{.Agda}) and every approximation records only correct values (`approx-val`{.Agda}), so the graph of the recursion determines its value (`graph-only`{.Agda}). Replacement builds the table at an ordinal from the tables at its members (`tableBuild`{.Agda}), whence a table at every constructible ordinal (`tableAt`{.Agda}) and the converse (`graph-defines`{.Agda}). For the hierarchy, the step agrees with the tower in both directions (`step-Lset`{.Agda}, `step-table`{.Agda}), which yields the constructible set `hierL`{.Agda}, with its pairs read and written by `hier-out`{.Agda} and `hier-in`{.Agda}, and the definition of the tower by a first-order graph (`Lset-only`{.Agda}, `Lset-defines`{.Agda}). Thus the constructible hierarchy is visible from inside the constructible universe.
<!--zh-->
## 小结

表记录关系 `Entry`{.Agda} 在界集之下每个索引处所规定的集合 (`IsTable`{.Agda})。它是唯一的 (`table-unique`{.Agda})，其条目由 `table-read`{.Agda} 与 `table-in`{.Agda} 读取与写入。对于由步进给出的递归，表是逼近 (`graph-table`{.Agda})，而每个逼近只记录正确的取值 (`approx-val`{.Agda})，所以递归的图决定它的取值 (`graph-only`{.Agda})。替换由序数的元素处的表构造该序数处的表 (`tableBuild`{.Agda})，由此得到每个可构造序数处的表 (`tableAt`{.Agda}) 以及逆命题 (`graph-defines`{.Agda})。对于[层级]{.term-ref #hierarchy}，步进在两个方向上与塔一致 (`step-Lset`{.Agda}、`step-table`{.Agda})，由此得到可构造集合 `hierL`{.Agda}，其中的对由 `hier-out`{.Agda} 与 `hier-in`{.Agda} 读取与写入，并得到塔的一阶图定义 (`Lset-only`{.Agda}、`Lset-defines`{.Agda})。于是可构造层级从可构造宇宙内部看是可见的。
<!--ja-->
## まとめ

表は、関係 `Entry`{.Agda} が界集合の下の各添字で定める集合を記録する (`IsTable`{.Agda})。それは一意であり (`table-unique`{.Agda})、その項目は `table-read`{.Agda} と `table-in`{.Agda} で読み書きされる。ステップで与えられる再帰については、表は近似であり (`graph-table`{.Agda})、どの近似も正しい値しか記録しない (`approx-val`{.Agda})。したがって再帰のグラフはその値を決める (`graph-only`{.Agda})。置換は、順序数の要素での表からその順序数での表を作り (`tableBuild`{.Agda})、そこからすべての構成可能な順序数での表 (`tableAt`{.Agda}) と逆 (`graph-defines`{.Agda}) が得られる。階層については、ステップは両方向に塔と一致し (`step-Lset`{.Agda}、`step-table`{.Agda})、構成可能集合 `hierL`{.Agda} が得られ、その対は `hier-out`{.Agda} と `hier-in`{.Agda} で読み書きされ、塔は一階のグラフで定義される (`Lset-only`{.Agda}、`Lset-defines`{.Agda})。こうして構成可能階層は、構成可能宇宙の内部から見えるものとなる。
<!--/-->
