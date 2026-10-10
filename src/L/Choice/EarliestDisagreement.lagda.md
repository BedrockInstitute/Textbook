```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The earliest disagreement, as an order on codes
<!--zh-->
# 最早分歧，作为码上的序
<!--ja-->
# 最初の相違を符号上の順序として扱う
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
The relation `before n`{.Agda} of the finite stage `finiteStage n`{.Agda} compares two sets at their earliest disagreement. It is a relation of the metatheory, defined by recursion on `n`{.Agda}, so no formula of the constructible universe can mention it. This chapter makes it a set of the constructible universe. It represents the earliest-disagreement order of each finite stage by a set (`relAt`{.Agda}), gathers these sets into a family indexed by numerals and expresses lookup in the family by a formula (`BeforeAt`{.Agda}). Instantiating the description of the limit-stage order with this formula yields `codeOrder`{.Agda}, the comparison of codes, which are the elements of the limit stage. The relations are defined by recursion, so a formula can describe them only through an approximation, a finite table that records the relation of every smaller index; most of the chapter proves that such a table can only record the intended values. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
有限层 `finiteStage n`{.Agda} 上的关系 `before n`{.Agda} 按两个集合的最早分歧比较它们。它是元理论中的关系，对 `n`{.Agda} 递归定义，所以可构造宇宙的公式无法提到它。本章把它变成可构造宇宙中的集合：用集合表示每个有限层上的最早分歧序 (`relAt`{.Agda})，把这些集合组成以数码为索引的族，并用公式表达对该族的查找 (`BeforeAt`{.Agda})。以这条公式实例化极限层之序的描述，得到 `codeOrder`{.Agda}，即码的比较关系，这里的码就是极限层的元素。这些关系是递归定义的，所以公式只能通过逼近来描述它们，逼近是一张有限的表，记录每个更小下标处的关系；本章的大部分内容是在证明，这样的表只能记录预期的取值。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
有限段階 `finiteStage n`{.Agda} 上の関係 `before n`{.Agda} は、二つの集合を最初の相違で比べる。それはメタ理論の関係であり、`n`{.Agda} についての再帰で定義されるので、構成可能宇宙の論理式はそれに言及できない。本章はこれを構成可能宇宙の集合にする。各有限段階上の最初の相違による順序を集合で表し (`relAt`{.Agda})、それらを数項で添字づけられた族にまとめ、その族での参照を論理式で表す (`BeforeAt`{.Agda})。この論理式で極限段階の順序の記述を具体化すると `codeOrder`{.Agda} が得られ、これは符号の比較関係である。ここでの符号とは極限段階の要素のことである。関係は再帰で定義されるので、論理式はそれを近似を通してしか記述できない。近似とは、各小さな添字での関係を記録する有限の表であり、本章の大部分は、そのような表が意図した値しか記録できないことの証明に当てられる。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.EarliestDisagreement {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ; absurd♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ¬̇_; ∃̇_; ∀̇∈; ∃̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; member )
open import V.Constructions {ℓ} Ω♯r using ( ∅-empty; #_; ω; ω→ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #mono; #-inj′ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; Lset; Lset→isL; IsOrd; Lset-mono )
open import L.Ordinal {ℓ} Ω♯r using
  ( numeral-ord; #∈ω; ∈#-elim; #∈#-elim; mem-ord; boundingOrd )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r
  using ( extensionalL; LsetS; ∅ʟ; finSet; finSet-in; finSet-out; module FinOf )
open import L.Axioms.Full {ℓ} nr Ω♯r using ( hasSeparationL; hasReplacementL )
open import L.Recursion {ℓ} nr Ω♯r using ( smallDom; mereFunct )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r
  using ( before; nullBefore; precedes; Agrees; Witness; finiteStage )
open import L.Choice.LimitStageOrder {ℓ} nr Ω♯r
  using ( PrecedesAt; module Precedes; module Described )
open import L.Coding.HierarchySequence {ℓ} nr Ω♯r using ( LsetGraphAt; module RecShape )
open import L.Hierarchy {ℓ} nr Ω♯r using ( Lset-only; Lset-defines )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; appAt; appAt-adequate; appC; appC-adequate; domAt-intro )
open import L.Coding.Expressions {ℓ} Ω♯r
  using ( extAt; extAt-out; extAt-in; extAt-in-both; sh2; sh4; sh6; numL )
import FOL.Absoluteness
import FOL.ZFModel
```

<!--en-->
## Sets of the constructible universe

The formulas of this chapter are read in the structure of the constructible universe. Its carrier `S`{.Agda} consists of the sets of the hierarchy that come with a proof of constructibility. For two elements, `x ∈ˢ y`{.Agda} is the truth value that `x`{.Agda} belongs to `y`{.Agda}. For two sets of the hierarchy, `x ∈ᵗ y`{.Agda} is the underlying type of their membership, a [null proposition]{.term-ref #null-proposition}, so it speaks about sets without their proofs of constructibility. The opened module `Connectives`{.Agda} supplies the connectives of null propositions, of which the specification of a set below uses conjunction and the existential quantifier.
<!--zh-->
## 可构造宇宙的集合

本章的公式在可构造宇宙的结构中读取。它的载体 `S`{.Agda} 由[层级]{.term-ref #hierarchy}中带有可构造性证明的集合组成。对两个元素，`x ∈ˢ y`{.Agda} 是「`x`{.Agda} 属于 `y`{.Agda}」这一真值。对[层级]{.term-ref #hierarchy}中的两个集合，`x ∈ᵗ y`{.Agda} 是它们的成员关系所对应的底层类型，是一个[零化命题]{.term-ref #null-proposition}，所以它只谈集合，不涉及它们的可构造性证明。打开的模块 `Connectives`{.Agda} 提供零化命题的联结词，下面描述集合时用到其中的合取与存在量词。
<!--ja-->
## 構成可能宇宙の集合

本章の論理式は、構成可能宇宙の構造で読まれる。その台 `S`{.Agda} は、構成可能性の証明を伴う階層の集合からなる。二つの要素について、`x ∈ˢ y`{.Agda} は「`x`{.Agda} が `y`{.Agda} に属する」という真理値である。階層の二つの集合について、`x ∈ᵗ y`{.Agda} はそれらの所属の基礎型であり、[零化命題]{.term-ref #null-proposition}である。したがってそれは、構成可能性の証明に触れずに集合について述べる。開いたモジュール `Connectives`{.Agda} は零化命題の結合子を与え、以下で集合を特徴づけるときに、そのうちの論理積と存在量化子を使う。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
The finite stages are indexed by natural numbers, and the relations of this chapter are compared and identified by recursion and induction on them. The strict order `_<_`{.Agda} is transitive (`<-trans`{.Agda}), asymmetric (`<-asym`{.Agda}) and well-founded (`<-wellfounded`{.Agda}), and `_≟_`{.Agda} compares two numbers; `pred-≤-pred`{.Agda} removes a successor from both sides of an inequality. The module `WFI`{.Agda} turns well-foundedness into an induction principle, and the qualified import `NatOrder`{.Agda} names the three outcomes of the comparison and the reflexivity of the non-strict order. A finite table over the first `k`{.Agda} indices is a finite set indexed by `Fin k`{.Agda}. The function `enum`{.Agda} sends `j < k`{.Agda} to the position of `Fin k`{.Agda} that holds `j`{.Agda}, as `toℕ∘enum`{.Agda} confirms, and `toℕ<n`{.Agda} says that every position holds a number below `k`{.Agda}.
<!--zh-->
有限层以自然数为索引，本章的关系沿自然数递归地比较与等同，并用归纳法证明。严格序 `_<_`{.Agda} 是传递的 (`<-trans`{.Agda})、非对称的 (`<-asym`{.Agda}) 和良基的 (`<-wellfounded`{.Agda})，`_≟_`{.Agda} 比较两个数；`pred-≤-pred`{.Agda} 从不等式两边各去掉一个后继。模块 `WFI`{.Agda} 把良基性变成归纳原理，带限定名的导入 `NatOrder`{.Agda} 给比较的三种结果命名，并提供非严格序的自反性。前 `k`{.Agda} 个下标上的有限表，是以 `Fin k`{.Agda} 为索引的有限集。函数 `enum`{.Agda} 把 `j < k`{.Agda} 送到 `Fin k`{.Agda} 中存放 `j`{.Agda} 的位置，`toℕ∘enum`{.Agda} 确认了这一点，而 `toℕ<n`{.Agda} 说每个位置存放的数都小于 `k`{.Agda}。
<!--ja-->
有限段階は自然数で添字づけられ、本章の関係は自然数についての再帰で比較・同定され、帰納法で証明される。狭義順序 `_<_`{.Agda} は推移的 (`<-trans`{.Agda})、非対称 (`<-asym`{.Agda})、整礎 (`<-wellfounded`{.Agda}) であり、`_≟_`{.Agda} は二つの数を比べる。`pred-≤-pred`{.Agda} は不等式の両辺から後者を一つ外す。モジュール `WFI`{.Agda} は整礎性を帰納法の原理に変え、修飾つきのインポート `NatOrder`{.Agda} は比較の三つの結果に名前を与え、非狭義順序の反射性を供給する。最初の `k`{.Agda} 個の添字についての有限の表は、`Fin k`{.Agda} で添字づけられた有限集合である。関数 `enum`{.Agda} は `j < k`{.Agda} を、`j`{.Agda} を保持する `Fin k`{.Agda} の位置へ送り、`toℕ∘enum`{.Agda} がそれを確かめる。また `toℕ<n`{.Agda} は、各位置の数が `k`{.Agda} より小さいことを述べる。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using
  ( _<_; <-trans; <-asym; pred-≤-pred; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Induction.WellFounded using ( module WFI )
open import Cubical.Data.FinData.Properties using ( toℕ<n; enum; toℕ∘enum )
```

<!--en-->
The specification of a set by its members is the type `SetOf`{.Agda}: for a predicate `Q`{.Agda} on elements, `SetOf Q`{.Agda} collects the sets whose members are exactly the elements with the truth value `Q x`{.Agda}. Separation and replacement of the constructible universe are stated with it, and they produce the sets of this chapter.
<!--zh-->
按元素描述集合的类型是 `SetOf`{.Agda}：对元素上的谓词 `Q`{.Agda}，`SetOf Q`{.Agda} 收集这样的集合，其元素恰是真值为 `Q x`{.Agda} 的那些元素。可构造宇宙的分离与替换都用它来陈述，本章的集合正是由它们产生的。
<!--ja-->
集合をその要素で特徴づける型が `SetOf`{.Agda} である。要素上の述語 `Q`{.Agda} について、`SetOf Q`{.Agda} は、要素がちょうど真理値 `Q x`{.Agda} をもつ要素であるような集合を集める。構成可能宇宙の分出と置換はこれで述べられ、本章の集合はそれらから生まれる。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
```

<!--en-->
Satisfaction of a formula in the constructible universe is the satisfaction of the hierarchy restricted to the class `isL`{.Agda}, which is closed under membership (`isL-trans`{.Agda}). We write `γ ⊨ φ`{.Agda} for the truth value that the environment `γ`{.Agda} satisfies the formula `φ`{.Agda}.
<!--zh-->
可构造宇宙中公式的满足关系，就是[层级]{.term-ref #hierarchy}的满足关系限制在类 `isL`{.Agda} 上，而这个类对成员关系封闭 (`isL-trans`{.Agda})。我们用 `γ ⊨ φ`{.Agda} 表示环境 `γ`{.Agda} 满足公式 `φ`{.Agda} 这一真值。
<!--ja-->
構成可能宇宙での論理式の充足関係は、階層の充足関係をクラス `isL`{.Agda} に制限したものであり、このクラスは所属について閉じている (`isL-trans`{.Agda})。環境 `γ`{.Agda} が論理式 `φ`{.Agda} を満たすという真理値を `γ ⊨ φ`{.Agda} と書く。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
A formula is read over `S`{.Agda}, while the statements about stages and numerals concern sets of the hierarchy. Four packages connect the two by attaching to a set the proof that it is constructible. They are opaque, so later arguments cannot depend on the form of the proof component, and each comes with an equation that reveals the underlying set.
<!--zh-->
公式在 `S`{.Agda} 上读取，而关于[层]{.term-ref #stage}与数码的陈述涉及[层级]{.term-ref #hierarchy}中的集合。四个封装通过给集合附上可构造性证明，把两者联系起来。它们是不透明的，所以后面的论证不会依赖证明部分的具体形式，并且每个封装都附带一条揭示底层集合的等式。
<!--ja-->
論理式は `S`{.Agda} の上で読まれるが、段階と数項についての主張は階層の集合に関わる。四つの包みは、集合に構成可能性の証明を添えることで両者を結ぶ。包みは不透明であり、後の議論は証明成分の具体的な形に依存しない。各包みには、基礎となる集合を明らかにする等式が付く。
<!--/-->

<!--en-->
**Definition** (`stageS`{.Agda}) The element `stageS n`{.Agda} is the stage at the numeral `# n`{.Agda}, which is an ordinal by `numeral-ord`{.Agda}, and `stageS-fst`{.Agda} says that its underlying set is `finiteStage n`{.Agda}.
<!--zh-->
**定义** (`stageS`{.Agda}) 元素 `stageS n`{.Agda} 是数码 `# n`{.Agda} 处的[层]{.term-ref #stage}，这个数码由 `numeral-ord`{.Agda} 知是序数，而 `stageS-fst`{.Agda} 说它的底层集合是 `finiteStage n`{.Agda}。
<!--ja-->
**定義** (`stageS`{.Agda}) 要素 `stageS n`{.Agda} は数項 `# n`{.Agda} での段階であり、この数項は `numeral-ord`{.Agda} により順序数である。`stageS-fst`{.Agda} は、その基礎となる集合が `finiteStage n`{.Agda} であることを述べる。
<!--/-->

```agda
opaque
  stageS : ℕ → S
  stageS n = LsetS (# n) (numeral-ord n)

  stageS-fst : (n : ℕ) → (stageS n) .fst ≡ finiteStage n
  stageS-fst n = refl
```

<!--en-->
**Definition** (`numS`{.Agda}) The element `numS k`{.Agda} is the numeral `# k`{.Agda} together with the proof `numL k`{.Agda} of its constructibility, and `numS-fst`{.Agda} identifies its underlying set.
<!--zh-->
**定义** (`numS`{.Agda}) 元素 `numS k`{.Agda} 是数码 `# k`{.Agda} 连同它的可构造性证明 `numL k`{.Agda}，`numS-fst`{.Agda} 确定它的底层集合。
<!--ja-->
**定義** (`numS`{.Agda}) 要素 `numS k`{.Agda} は数項 `# k`{.Agda} とその構成可能性の証明 `numL k`{.Agda} の組であり、`numS-fst`{.Agda} がその基礎となる集合を確定する。
<!--/-->

```agda
  numS : ℕ → S
  numS k = # k , numL k

  numS-fst : (k : ℕ) → (numS k) .fst ≡ # k
  numS-fst k = refl
```

<!--en-->
**Definition** (`memS`{.Agda}) A member of a constructible set is constructible, by the transitivity `isL-trans`{.Agda} of the class. So if `z`{.Agda} belongs to the underlying set of `A`{.Agda}, then `memS A z h`{.Agda} is `z`{.Agda} as an element of `S`{.Agda}, and `memS-fst`{.Agda} identifies its underlying set.
<!--zh-->
**定义** (`memS`{.Agda}) 可构造集合的元素是可构造的，这由类的传递性 `isL-trans`{.Agda} 得到。所以若 `z`{.Agda} 属于 `A`{.Agda} 的底层集合，则 `memS A z h`{.Agda} 就是作为 `S`{.Agda} 的元素的 `z`{.Agda}，`memS-fst`{.Agda} 确定它的底层集合。
<!--ja-->
**定義** (`memS`{.Agda}) 構成可能集合の要素は構成可能であり、これはクラスの推移性 `isL-trans`{.Agda} による。したがって `z`{.Agda} が `A`{.Agda} の基礎となる集合に属するなら、`memS A z h`{.Agda} は `S`{.Agda} の要素としての `z`{.Agda} であり、`memS-fst`{.Agda} がその基礎となる集合を確定する。
<!--/-->

```agda
  memS : (A : S) (z : V♯) → z ∈ᵗ A .fst → S
  memS A z h = z , isL-trans h (A .snd)

  memS-fst : (A : S) (z : V♯) (h : z ∈ᵗ A .fst) → (memS A z h) .fst ≡ z
  memS-fst A z h = refl
```

<!--en-->
**Definition** (`prS`{.Agda}) The element `prS a b`{.Agda} is the ordered pair of two elements, formed inside the constructible universe by `prʟ`{.Agda}. Its underlying set is the ordered pair `pr (a .fst) (b .fst)`{.Agda} of the underlying sets, by `prS-fst`{.Agda}. This equation connects membership of pairs in the sets below with the relation `before`{.Agda} on sets of the hierarchy.
<!--zh-->
**定义** (`prS`{.Agda}) 元素 `prS a b`{.Agda} 是两个元素的有序对，由 `prʟ`{.Agda} 在可构造宇宙内部构成。它的底层集合是底层集合的有序对 `pr (a .fst) (b .fst)`{.Agda}，这由 `prS-fst`{.Agda} 给出。这条等式把下面各集合中有序对的成员关系，与[层级]{.term-ref #hierarchy}的集合上的关系 `before`{.Agda} 联系起来。
<!--ja-->
**定義** (`prS`{.Agda}) 要素 `prS a b`{.Agda} は二つの要素の順序対であり、`prʟ`{.Agda} によって構成可能宇宙の内部で作られる。その基礎となる集合は、基礎となる集合の順序対 `pr (a .fst) (b .fst)`{.Agda} であり、これは `prS-fst`{.Agda} による。この等式が、以下の集合における順序対の所属を、階層の集合上の関係 `before`{.Agda} に結びつける。
<!--/-->

```agda
  prS : S → S → S
  prS a b = prʟ a b

  prS-fst : (a b : S) → (prS a b) .fst ≡ pr (a .fst) (b .fst)
  prS-fst a b = prʟ-fst a b
```

<!--en-->
**Definition** (`stageEl`{.Agda}) A member `x`{.Agda} of a finite stage is constructible, because the stage at a numeral is (`Lset→isL`{.Agda}). So `stageEl n x h`{.Agda} lifts the member to an element of `S`{.Agda}.
<!--zh-->
**定义** (`stageEl`{.Agda}) 有限层的元素 `x`{.Agda} 是可构造的，因为数码处的[层]{.term-ref #stage}是可构造的 (`Lset→isL`{.Agda})。所以 `stageEl n x h`{.Agda} 把这个元素提升为 `S`{.Agda} 的元素。
<!--ja-->
**定義** (`stageEl`{.Agda}) 有限段階の要素 `x`{.Agda} は構成可能である。数項での段階が構成可能だからである (`Lset→isL`{.Agda})。したがって `stageEl n x h`{.Agda} は、この要素を `S`{.Agda} の要素に持ち上げる。
<!--/-->

```agda
stageEl : (n : ℕ) (x : V♯) → x ∈ᵗ finiteStage n → S
stageEl n x h = x , Lset→isL (# n) (numeral-ord n) x h
```

<!--en-->
## The relation of a finite stage, as a set

The relation `before zero`{.Agda} is false, and `before (suc n)`{.Agda} holds between two sets when the earliest point of `finiteStage n`{.Agda} at which they disagree, in the order `before n`{.Agda}, belongs to the second. The set `relAt n`{.Agda} follows the same recursion. It is empty at zero. At a successor it is cut out by separation from the ordered pairs of members of the new stage, by a formula, `RelCond`{.Agda}, that says that the pair is `(x , y)`{.Agda} with `x`{.Agda} preceding `y`{.Agda} over the previous stage, where the previous relation is the set `relAt n`{.Agda} itself. Separation needs a set to cut from, so we first collect the ordered pairs of members of a finite stage in one container.
<!--zh-->
## 有限层上的关系，作为集合

关系 `before zero`{.Agda} 为假，而 `before (suc n)`{.Agda} 在两个集合之间成立，当且仅当 `finiteStage n`{.Agda} 中两者分歧的最早点 (按 `before n`{.Agda} 衡量) 属于第二个集合。集合 `relAt n`{.Agda} 遵循同样的递归。在零处它是空集。在后继处，它由分离从新[层]{.term-ref #stage}元素的有序对中截出，所用的公式 `RelCond`{.Agda} 说：这个有序对是 `(x , y)`{.Agda}，且 `x`{.Agda} 在上一[层]{.term-ref #stage}上先于 `y`{.Agda}，其中上一个关系就是集合 `relAt n`{.Agda} 本身。分离需要一个被截取的集合，所以我们先把有限层元素的全部有序对收进一个容器。
<!--ja-->
## 有限段階上の関係を集合にする

関係 `before zero`{.Agda} は偽であり、`before (suc n)`{.Agda} は、`finiteStage n`{.Agda} の中で二つの集合が相違する最初の点 (`before n`{.Agda} で測る) が後者に属するとき、それらの間で成り立つ。集合 `relAt n`{.Agda} も同じ再帰に従う。ゼロでは空集合である。後者では、新しい段階の要素の順序対の中から、論理式 `RelCond`{.Agda} による分出で切り出される。この論理式は、その順序対が `(x , y)`{.Agda} であり、`x`{.Agda} が前の段階の上で `y`{.Agda} に先行すると述べる。このとき前の関係は集合 `relAt n`{.Agda} 自身である。分出には切り出す元の集合が要るので、まず有限段階の要素の順序対をすべて一つの容器に集める。
<!--/-->

<!--en-->
**Construction** (`pairsAt`{.Agda}) For every `n`{.Agda}, `pairsAt n`{.Agda} is a constructible set `D`{.Agda} that contains `pr u v`{.Agda} whenever `u`{.Agda} and `v`{.Agda} belong to `finiteStage n`{.Agda}. This is a container of the pairs, not the set of exactly these pairs: separation will cut the right relation out of it.
<!--zh-->
**构造** (`pairsAt`{.Agda}) 对每个 `n`{.Agda}，`pairsAt n`{.Agda} 是一个可构造集合 `D`{.Agda}，只要 `u`{.Agda} 与 `v`{.Agda} 都属于 `finiteStage n`{.Agda}，`D`{.Agda} 就包含 `pr u v`{.Agda}。这是这些有序对的容器，而不是恰由这些有序对组成的集合：分离将从中截出正确的关系。
<!--ja-->
**構成** (`pairsAt`{.Agda}) 各 `n`{.Agda} について、`pairsAt n`{.Agda} は構成可能集合 `D`{.Agda} であり、`u`{.Agda} と `v`{.Agda} がともに `finiteStage n`{.Agda} に属するとき `pr u v`{.Agda} を含む。これはそれらの順序対の容器であり、ちょうどそれらの順序対からなる集合ではない。分出がここから正しい関係を切り出す。
<!--/-->

```agda
pairsAt : (n : ℕ)
        → Σ[ D ∶ S ] ((u v : V♯) → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
                     → pr u v ∈ᵗ D .fst)
```

<!--en-->
**Proof** The container is the first component of `d`{.Agda}, and the guarantee is `onPair`{.Agda}, which are defined below. The members of the stage are listed by its presentation `⟪ finiteStage n ⟫`{.Agda}: the map `⟪ finiteStage n ⟫↪`{.Agda} sends an index to the member it names, and `member`{.Agda} says that this member belongs to the stage.
<!--zh-->
**证明** 容器是 `d`{.Agda} 的第一分量，保证由 `onPair`{.Agda} 给出，二者在下面定义。该[层]{.term-ref #stage}的元素由它的呈现 `⟪ finiteStage n ⟫`{.Agda} 列出：映射 `⟪ finiteStage n ⟫↪`{.Agda} 把下标送到它所指名的元素，`member`{.Agda} 说这个元素属于该[层]{.term-ref #stage}。
<!--ja-->
**証明** 容器は `d`{.Agda} の第一成分であり、保証は `onPair`{.Agda} である。両者は以下で定義する。段階の要素は、その提示 `⟪ finiteStage n ⟫`{.Agda} によって列挙される。写像 `⟪ finiteStage n ⟫↪`{.Agda} は添字をそれが指す要素へ送り、`member`{.Agda} はこの要素が段階に属することを述べる。
<!--/-->

```agda
pairsAt n = d .fst , onPair
  where
```

<!--en-->
The map `ixL`{.Agda} attaches to each index the proof that the member it names is constructible, so that it becomes an element of `S`{.Agda}.
<!--zh-->
映射 `ixL`{.Agda} 给每个下标附上它所指名的元素是可构造的证明，使它成为 `S`{.Agda} 的元素。
<!--ja-->
写像 `ixL`{.Agda} は各添字に、それが指す要素が構成可能であるという証明を添え、`S`{.Agda} の要素にする。
<!--/-->

```agda
  ixL : ⟪ finiteStage n ⟫ → S
  ixL m = ⟪ finiteStage n ⟫↪ m
        , Lset→isL (# n) (numeral-ord n) (⟪ finiteStage n ⟫↪ m)
            (member (finiteStage n) m)
```

<!--en-->
The pairs of two indices form a small type, the product of the presentation with itself. Applying `smallDom`{.Agda} to the family of their ordered pairs in the constructible universe puts all of them into one constructible set, the container `D`{.Agda}.
<!--zh-->
两个下标构成的对形成一个小类型，即呈现与自身的乘积。对这个族在可构造宇宙中的有序对应用 `smallDom`{.Agda}，就把它们全部放进一个可构造集合，即容器 `D`{.Agda}。
<!--ja-->
二つの添字の組は小さな型、すなわち提示とその自身との積をなす。この族の構成可能宇宙での順序対に `smallDom`{.Agda} を適用すると、それらすべてが一つの構成可能集合、すなわち容器 `D`{.Agda} に収まる。
<!--/-->

```agda
  d : Σ[ D ∶ S ] ((p : ⟪ finiteStage n ⟫ × ⟪ finiteStage n ⟫)
                  → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
  d = smallDom (⟪ finiteStage n ⟫ × ⟪ finiteStage n ⟫)
        (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))
```

<!--en-->
Let `u`{.Agda} and `v`{.Agda} belong to the stage. Their presentations give indices `fu`{.Agda} and `fv`{.Agda}, with equations saying that the members they name are `u`{.Agda} and `v`{.Agda}. The container holds the pair at these indices, and transport along the two equations and `prʟ-fst`{.Agda} turns this into the membership of `pr u v`{.Agda}.
<!--zh-->
设 `u`{.Agda} 与 `v`{.Agda} 属于该[层]{.term-ref #stage}。由呈现得到下标 `fu`{.Agda} 与 `fv`{.Agda}，以及说明它们所指名的元素是 `u`{.Agda} 与 `v`{.Agda} 的等式。容器含有这两个下标处的有序对，沿这两条等式和 `prʟ-fst`{.Agda} 传输，便得到 `pr u v`{.Agda} 的成员关系。
<!--ja-->
`u`{.Agda} と `v`{.Agda} が段階に属するとする。提示から添字 `fu`{.Agda} と `fv`{.Agda} が得られ、それらが指す要素が `u`{.Agda} と `v`{.Agda} であるという等式が付く。容器はこれらの添字での順序対を含み、二つの等式と `prʟ-fst`{.Agda} に沿って輸送すると、`pr u v`{.Agda} の所属が得られる。
<!--/-->

```agda
  onPair : (u v : V♯) → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
         → pr u v ∈ᵗ (d .fst) .fst
  onPair u v hu hv = subst (λ t → t ∈ᵗ (d .fst) .fst)
    (prʟ-fst (ixL (fu .fst)) (ixL (fv .fst)) ∙ cong₂ pr (fu .snd) (fv .snd))
    (d .snd (fu .fst , fv .fst))
```

<!--en-->
The indices come from `∈-asFiber`{.Agda}, which finds for each member of a set the index of its presentation that names it.
<!--zh-->
下标来自 `∈-asFiber`{.Agda}，它为集合的每个元素找到呈现中指名它的下标。
<!--ja-->
添字は `∈-asFiber`{.Agda} から来る。これは集合の各要素について、それを指す提示の添字を見つける。
<!--/-->

```agda
    where
    fu = ∈-asFiber {z = u} {v = finiteStage n} hu
    fv = ∈-asFiber {z = v} {v = finiteStage n} hv
```

<!--en-->
**Lemma** (`precedes-map`{.Agda}) The recursion consults the base order `before n`{.Agda} in the premise of the agreement clause of `precedes`{.Agda}, and the set `relAt n`{.Agda} will stand in for it. The comparison is contravariant in this order. If, at the points of `A`{.Agda}, every instance of `R'`{.Agda} implies the same instance of `R`{.Agda}, then `x`{.Agda} preceding `y`{.Agda} for `R`{.Agda} implies the same for `R'`{.Agda}, because the agreement demanded for `R'`{.Agda} ranges over fewer points.
<!--zh-->
**引理** (`precedes-map`{.Agda}) 递归在 `precedes`{.Agda} 的一致性子句的前提中查阅基序 `before n`{.Agda}，而集合 `relAt n`{.Agda} 将取代它。这个比较对这条序是反变的。若在 `A`{.Agda} 的点上，`R'`{.Agda} 的每个实例都蕴含 `R`{.Agda} 的同一实例，则 `x`{.Agda} 对 `R`{.Agda} 先于 `y`{.Agda} 蕴含 `x`{.Agda} 对 `R'`{.Agda} 先于 `y`{.Agda}，因为对 `R'`{.Agda} 所要求的一致性涉及的点更少。
<!--ja-->
**補題** (`precedes-map`{.Agda}) 再帰は `precedes`{.Agda} の一致条件の仮定で基底の順序 `before n`{.Agda} を参照し、集合 `relAt n`{.Agda} がそれに代わる。この比較はこの順序について反変である。`A`{.Agda} の点で `R'`{.Agda} の各事例が `R`{.Agda} の同じ事例を含意するなら、`R`{.Agda} について `x`{.Agda} が `y`{.Agda} に先行することは、`R'`{.Agda} について先行することを含意する。`R'`{.Agda} に要求される一致は、より少ない点にわたるからである。
<!--/-->

```agda
precedes-map : (R R' : V♯ → V♯ → hProp (ℓ-suc ℓ)) (A x y : V♯)
             → ((w z : V♯) → w ∈ᵗ A → z ∈ᵗ A → ⟨ R' w z ⟩ → ⟨ R w z ⟩)
             → ⟨ precedes R A x y ⟩ → ⟨ precedes R' A x y ⟩
```

<!--en-->
**Proof** The witness for `R`{.Agda} is mapped to a witness for `R'`{.Agda} under the sheaf existential, by `map♯`{.Agda}.
<!--zh-->
**证明** `R`{.Agda} 的见证在层化存在量化之下，由 `map♯`{.Agda} 映为 `R'`{.Agda} 的见证。
<!--ja-->
**証明** `R`{.Agda} の証人は、層化存在量化の下で `map♯`{.Agda} により `R'`{.Agda} の証人に写される。
<!--/-->

```agda
precedes-map R R' A x y f = map♯ step
  where
  step : Σ[ z ∶ V♯ ] Witness R A x y z → Σ[ z ∶ V♯ ] Witness R' A x y z
```

<!--en-->
The deciding point `z`{.Agda}, its membership in `A`{.Agda} and in `y`{.Agda}, and its absence from `x`{.Agda} stay as they are.
<!--zh-->
分歧点 `z`{.Agda}、它属于 `A`{.Agda} 与 `y`{.Agda} 的证明，以及它不属于 `x`{.Agda} 的证明都保持不变。
<!--ja-->
相違点 `z`{.Agda}、それが `A`{.Agda} と `y`{.Agda} に属すること、`x`{.Agda} に属さないことは変わらない。
<!--/-->

```agda
  step (z , (z∈A , (z∈y , (z∉x , ag)))) =
    z , (z∈A , (z∈y , (z∉x , ag')))
```

<!--en-->
Only the agreement below `z`{.Agda} is converted. At an earlier point `w`{.Agda} with `R' w z`{.Agda}, the hypothesis `f`{.Agda} gives `R w z`{.Agda}, and the original agreement applies.
<!--zh-->
需要转换的只有 `z`{.Agda} 之下的一致性。在较早的点 `w`{.Agda} 处，若 `R' w z`{.Agda} 成立，则假设 `f`{.Agda} 给出 `R w z`{.Agda}，原来的一致性便可使用。
<!--ja-->
変換が必要なのは `z`{.Agda} より前の一致だけである。先行する点 `w`{.Agda} で `R' w z`{.Agda} が成り立つなら、仮定 `f`{.Agda} が `R w z`{.Agda} を与え、元の一致が適用できる。
<!--/-->

```agda
    where
    ag' : Agrees R' A x y z
    ag' w w∈A hR' = ag w w∈A (f w z w∈A z∈A hR')
```

<!--en-->
**Definition** (`RelCond`{.Agda}) The formula `RelCond R A A'`{.Agda} has one free variable, the candidate entry. `PrecedesAt`{.Agda} reads its relation and its set of points from positions of the environment, so the formula first binds two variables and equates them with the constants `con R`{.Agda} and `con A`{.Agda}, which name the sets `R`{.Agda} and `A`{.Agda}.
<!--zh-->
**定义** (`RelCond`{.Agda}) 公式 `RelCond R A A'`{.Agda} 有一个自由变元，即候选条目。`PrecedesAt`{.Agda} 从环境的位置读取它的关系和点集，所以公式先约束两个变元，并把它们与常元 `con R`{.Agda} 和 `con A`{.Agda} 等同，这两个常元分别命名集合 `R`{.Agda} 与 `A`{.Agda}。
<!--ja-->
**定義** (`RelCond`{.Agda}) 論理式 `RelCond R A A'`{.Agda} は自由変数を一つもち、それが候補の項目である。`PrecedesAt`{.Agda} は関係と点の集合を環境の位置から読むので、論理式はまず二つの変数を束縛し、それらを定数 `con R`{.Agda} と `con A`{.Agda} に等しいとする。この二つの定数は集合 `R`{.Agda} と `A`{.Agda} を名指す。
<!--/-->

```agda
RelCond : (R A A' : S) → Formula S 1
RelCond R A A' =
  ∃̇ ( (var zero ≐ con R)
    ∧̇ ∃̇ ( (var zero ≐ con A)
```

<!--en-->
Two bounded existential quantifiers then choose the endpoints `x`{.Agda} and `y`{.Agda} among the members of `A'`{.Agda}. The formula says that the candidate is the ordered pair of `x`{.Agda} and `y`{.Agda}, by `prAtL`{.Agda}, and that `x`{.Agda} precedes `y`{.Agda} over the points of `A`{.Agda} for the relation stored at `R`{.Agda}, by `PrecedesAt`{.Agda}. Counted from the innermost binder, the environment holds `y`{.Agda}, `x`{.Agda}, the variable for `A`{.Agda}, the variable for `R`{.Agda} and the candidate.
<!--zh-->
接着两个有界存在量词在 `A'`{.Agda} 的元素中选出端点 `x`{.Agda} 与 `y`{.Agda}。公式说，候选条目是 `x`{.Agda} 与 `y`{.Agda} 的有序对 (由 `prAtL`{.Agda} 表达)，并且 `x`{.Agda} 在 `A`{.Agda} 的点上按存放在 `R`{.Agda} 处的关系先于 `y`{.Agda} (由 `PrecedesAt`{.Agda} 表达)。从最内侧的约束子数起，环境依次存放 `y`{.Agda}、`x`{.Agda}、`A`{.Agda} 对应的变元、`R`{.Agda} 对应的变元和候选条目。
<!--ja-->
続いて二つの有界存在量化子が、`A'`{.Agda} の要素の中から端点 `x`{.Agda} と `y`{.Agda} を選ぶ。論理式は、候補が `x`{.Agda} と `y`{.Agda} の順序対であること (`prAtL`{.Agda})、そして `x`{.Agda} が `A`{.Agda} の点の上で `R`{.Agda} に保存された関係に関して `y`{.Agda} に先行すること (`PrecedesAt`{.Agda}) を述べる。最も内側の束縛子から数えて、環境は `y`{.Agda}、`x`{.Agda}、`A`{.Agda} に対応する変数、`R`{.Agda} に対応する変数、候補の順に保持する。
<!--/-->

```agda
         ∧̇ ∃̇∈ (con A') ( ∃̇∈ (con A')
              ( prAtL (sh2 (sh2 zero)) (suc zero) zero
              ∧̇ PrecedesAt (sh2 (suc zero)) (sh2 zero) (suc zero) zero ) ) ) )
```

<!--en-->
**Definition** (`relAt`{.Agda}) The set `relAt n`{.Agda} is defined by recursion on `n`{.Agda}, and the definition is opaque. At zero it is the empty set `∅ʟ`{.Agda}, matching `before zero`{.Agda}.
<!--zh-->
**定义** (`relAt`{.Agda}) 集合 `relAt n`{.Agda} 对 `n`{.Agda} 递归定义，定义是不透明的。在零处它是空集 `∅ʟ`{.Agda}，对应于 `before zero`{.Agda}。
<!--ja-->
**定義** (`relAt`{.Agda}) 集合 `relAt n`{.Agda} は `n`{.Agda} についての再帰で定義され、定義は不透明である。ゼロでは空集合 `∅ʟ`{.Agda} であり、`before zero`{.Agda} に対応する。
<!--/-->

```agda
opaque
  relAt : ℕ → S
  relAt 0    = ∅ʟ
```

<!--en-->
At a successor, `hasSeparationL`{.Agda} separates from the container `pairsAt (suc n)`{.Agda} those pairs that satisfy `RelCond`{.Agda}, with the previous relation `relAt n`{.Agda}, the previous stage `stageS n`{.Agda} and the new stage `stageS (suc n)`{.Agda} as constants. The separated set is the first component of the unique solution.
<!--zh-->
在后继处，`hasSeparationL`{.Agda} 从容器 `pairsAt (suc n)`{.Agda} 中分离出满足 `RelCond`{.Agda} 的有序对，其中上一个关系 `relAt n`{.Agda}、上一[层]{.term-ref #stage} `stageS n`{.Agda} 和新[层]{.term-ref #stage} `stageS (suc n)`{.Agda} 作为常元。被分离出的集合是唯一解的第一分量。
<!--ja-->
後者では、`hasSeparationL`{.Agda} が容器 `pairsAt (suc n)`{.Agda} から、`RelCond`{.Agda} を満たす順序対を分出する。このとき前の関係 `relAt n`{.Agda}、前の段階 `stageS n`{.Agda}、新しい段階 `stageS (suc n)`{.Agda} が定数として入る。分出された集合は、一意な解の第一成分である。
<!--/-->

```agda
  relAt (suc n) =
    hasSeparationL (pairsAt (suc n) .fst)
      (RelCond (relAt n) (stageS n) (stageS (suc n))) .fst .fst
```

<!--en-->
**Fact** (`relAt-zero`{.Agda}) The base case is recorded as an equation, so that a supposed member of `relAt zero`{.Agda} can later be reduced to a member of the empty set.
<!--zh-->
**事实** (`relAt-zero`{.Agda}) 基础情形记为一条等式，这样以后就能把 `relAt zero`{.Agda} 的所谓元素化归为空集的元素。
<!--ja-->
**事実** (`relAt-zero`{.Agda}) 基底の場合は等式として記録する。これにより後で、`relAt zero`{.Agda} の要素とされるものを空集合の要素に帰着できる。
<!--/-->

```agda
  relAt-zero : relAt zero ≡ ∅ʟ
  relAt-zero = refl
```

<!--en-->
**Fact** (`relAt-mem`{.Agda}) Membership in `relAt (suc n)`{.Agda} has two parts: the candidate lies in the container of pairs, and it satisfies the separating formula. This equation of truth values is the specification supplied by separation, and the proofs below use it in both directions.
<!--zh-->
**事实** (`relAt-mem`{.Agda}) 属于 `relAt (suc n)`{.Agda} 有两部分：候选条目属于有序对的容器，并且满足分离所用的公式。这条真值的等式就是分离提供的规格，下面的证明在两个方向上使用它。
<!--ja-->
**事実** (`relAt-mem`{.Agda}) `relAt (suc n)`{.Agda} への所属は二つの部分からなる。候補が順序対の容器に属し、かつ分出に使った論理式を満たすことである。この真理値の等式が分出の与える仕様であり、以下の証明はそれを両方向に使う。
<!--/-->

```agda
  relAt-mem : (n : ℕ) (z : S)
            → (z ∈ˢ relAt (suc n))
            ≡ ( (z ∈ˢ pairsAt (suc n) .fst)
              ∧̃ ((z ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n))) )
```

<!--en-->
**Proof** It is the second component of the solution that `hasSeparationL`{.Agda} returns.
<!--zh-->
**证明** 它就是 `hasSeparationL`{.Agda} 所返回的解的第二分量。
<!--ja-->
**証明** これは `hasSeparationL`{.Agda} が返す解の第二成分である。
<!--/-->

```agda
  relAt-mem n =
    hasSeparationL (pairsAt (suc n) .fst)
      (RelCond (relAt n) (stageS n) (stageS (suc n))) .fst .snd
```

<!--en-->
**Definition** (`Rel`{.Agda}) The proposition `Rel n a b`{.Agda} says that the ordered pair of `a`{.Agda} and `b`{.Agda} belongs to `relAt n`{.Agda}. The lemmas below show, for members of the stage, that it is equivalent to `before n a b`{.Agda}.
<!--zh-->
**定义** (`Rel`{.Agda}) 命题 `Rel n a b`{.Agda} 说 `a`{.Agda} 与 `b`{.Agda} 的有序对属于 `relAt n`{.Agda}。下面的引理将对该[层]{.term-ref #stage}的元素证明，它等价于 `before n a b`{.Agda}。
<!--ja-->
**定義** (`Rel`{.Agda}) 命題 `Rel n a b`{.Agda} は、`a`{.Agda} と `b`{.Agda} の順序対が `relAt n`{.Agda} に属することを述べる。以下の補題は、段階の要素について、これが `before n a b`{.Agda} と同値であることを示す。
<!--/-->

```agda
Rel : ℕ → V♯ → V♯ → hProp (ℓ-suc ℓ)
Rel n a b = (pr a b ∈ (relAt n) .fst) .fst
```

<!--en-->
The proofs interpret `PrecedesAt`{.Agda} in environments of five entries, from the innermost `y`{.Agda}, `x`{.Agda}, a stage, a relation and the candidate pair. The names `s1`{.Agda} and `s2`{.Agda} are the positions of `x`{.Agda} and of the stage, so `zero`{.Agda} is the position of `y`{.Agda}.
<!--zh-->
下面的证明在含五项的环境中解释 `PrecedesAt`{.Agda}，这些项从最内侧数起依次是 `y`{.Agda}、`x`{.Agda}、一个[层]{.term-ref #stage}、一个关系和候选的有序对。名字 `s1`{.Agda} 与 `s2`{.Agda} 是 `x`{.Agda} 与该[层]{.term-ref #stage}的位置，`y`{.Agda} 的位置则是 `zero`{.Agda}。
<!--ja-->
以下の証明は、`PrecedesAt`{.Agda} を五つの項目をもつ環境で解釈する。項目は最も内側から順に、`y`{.Agda}、`x`{.Agda}、段階、関係、候補の順序対である。名前 `s1`{.Agda} と `s2`{.Agda} は `x`{.Agda} と段階の位置であり、`y`{.Agda} の位置は `zero`{.Agda} である。
<!--/-->

```agda
private
  s1 : Fin 5
  s1 = suc zero
  s2 : Fin 5
  s2 = sh2 zero
```

<!--en-->
The names `s3`{.Agda} and `s4`{.Agda} are the positions of the relation and of the candidate pair. With the four names, each use of `PrecedesAt`{.Agda} and `prAtL`{.Agda} below reads off the role of its arguments.
<!--zh-->
名字 `s3`{.Agda} 与 `s4`{.Agda} 是关系和候选有序对的位置。有了这四个名字，下面每次使用 `PrecedesAt`{.Agda} 与 `prAtL`{.Agda} 时，都能直接读出各个参数的角色。
<!--ja-->
名前 `s3`{.Agda} と `s4`{.Agda} は関係と候補の順序対の位置である。この四つの名前により、以下の `PrecedesAt`{.Agda} と `prAtL`{.Agda} の各使用で、引数の役割が読み取れる。
<!--/-->

```agda
  s3 : Fin 5
  s3 = sh2 (suc zero)
  s4 : Fin 5
  s4 = sh2 (sh2 zero)
```

<!--en-->
**Definition** (`RelOf`{.Agda}) To recognize a member of `relAt k`{.Agda}, we recover its two endpoints. The type `RelOf k zv`{.Agda} consists of two elements `x`{.Agda} and `y`{.Agda}, their membership in `finiteStage k`{.Agda}, an equation identifying `zv`{.Agda} with their ordered pair, and a proof of `before k x y`{.Agda}. It carries chosen endpoints, so it is not a proposition.
<!--zh-->
**定义** (`RelOf`{.Agda}) 为了识别 `relAt k`{.Agda} 的一个元素，我们要恢复它的两个端点。类型 `RelOf k zv`{.Agda} 由两个元素 `x`{.Agda} 与 `y`{.Agda}、它们属于 `finiteStage k`{.Agda} 的证明、把 `zv`{.Agda} 与它们的有序对等同起来的等式，以及 `before k x y`{.Agda} 的证明组成。它带着选定的端点，所以不是命题。
<!--ja-->
**定義** (`RelOf`{.Agda}) `relAt k`{.Agda} の要素を認識するために、その二つの端点を復元する。型 `RelOf k zv`{.Agda} は、二つの要素 `x`{.Agda} と `y`{.Agda}、それらが `finiteStage k`{.Agda} に属すること、`zv`{.Agda} をそれらの順序対と同定する等式、`before k x y`{.Agda} の証明からなる。選ばれた端点を運ぶので、命題ではない。
<!--/-->

```agda
RelOf : (k : ℕ) → V♯ → Type (ℓ-suc ℓ)
RelOf k zv = Σ[ x ∶ S ] Σ[ y ∶ S ]
  ( x .fst ∈ᵗ finiteStage k
  × ( y .fst ∈ᵗ finiteStage k
    × ( (zv ≡ pr (x .fst) (y .fst)) × ⟨ before k (x .fst) (y .fst) ⟩ ) ) )
```

<!--en-->
**Lemma** (`relAt-out`{.Agda}) Every member of `relAt k`{.Agda} has two endpoints, but they are recovered only as a sheaf existential: the formula that cut the set out quantifies existentially, and no endpoints are chosen. So if `zv`{.Agda} belongs to `relAt k`{.Agda}, then `∥ RelOf k zv ∥♯[ ℓ ]`{.Agda} holds.
<!--zh-->
**引理** (`relAt-out`{.Agda}) `relAt k`{.Agda} 的每个元素都有两个端点，但只能在层化存在量化之下恢复它们：截出这个集合的公式含存在量词，并没有选定端点。所以 `zv`{.Agda} 属于 `relAt k`{.Agda} 蕴含 `∥ RelOf k zv ∥♯[ ℓ ]`{.Agda}。
<!--ja-->
**補題** (`relAt-out`{.Agda}) `relAt k`{.Agda} の各要素には二つの端点があるが、それを復元できるのは層化存在量化の下でだけである。集合を切り出した論理式が存在量化を含み、端点は選ばれていないからである。したがって `zv`{.Agda} が `relAt k`{.Agda} に属するなら、`∥ RelOf k zv ∥♯[ ℓ ]`{.Agda} が成り立つ。
<!--/-->

```agda
relAt-out : (k : ℕ) (zv : V♯) → zv ∈ᵗ (relAt k) .fst → ∥ RelOf k zv ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`relAt-in`{.Agda}) Conversely, endpoints in the finite stage with a proof of `before k x y`{.Agda} put the pair into `relAt k`{.Agda}.
<!--zh-->
**引理** (`relAt-in`{.Agda}) 反过来，有限层中的两个端点连同 `before k x y`{.Agda} 的证明，把这个有序对放进 `relAt k`{.Agda}。
<!--ja-->
**補題** (`relAt-in`{.Agda}) 逆に、有限段階の二つの端点と `before k x y`{.Agda} の証明は、その順序対を `relAt k`{.Agda} に入れる。
<!--/-->

```agda
relAt-in  : (k : ℕ) (zv : V♯) → RelOf k zv → zv ∈ᵗ (relAt k) .fst
```

<!--en-->
**Proof** The two directions are proved together by recursion on `k`{.Agda}, because the successor case of each uses the other one step down. We begin with `relAt-out`{.Agda}. At zero the set `relAt zero`{.Agda} is empty by `relAt-zero`{.Agda}, so a member contradicts `∅-empty`{.Agda}.
<!--zh-->
**证明** 两个方向对 `k`{.Agda} 一起递归证明，因为各自的后继情形都要用到低一步的另一个方向。先证 `relAt-out`{.Agda}。在零处，`relAt zero`{.Agda} 由 `relAt-zero`{.Agda} 知是空集，所以它的元素与 `∅-empty`{.Agda} 矛盾。
<!--ja-->
**証明** 二つの方向は `k`{.Agda} についての再帰で一緒に証明される。各々の後者の場合が、一つ下のもう一方の方向を使うからである。まず `relAt-out`{.Agda} から始める。ゼロでは `relAt zero`{.Agda} は `relAt-zero`{.Agda} により空集合なので、その要素は `∅-empty`{.Agda} に矛盾する。
<!--/-->

```agda
relAt-out 0 zv h = ⊥₀-rec
  (∅-empty zv (subst (λ t → zv ∈ᵗ t .fst) relAt-zero h))
```

<!--en-->
At a successor, the member satisfies `RelCond`{.Agda}, a formula whose nested existentials are sheaf existentials. The goal is again a sheaf existential, so `bind♯`{.Agda} opens them one after another and `map♯`{.Agda} closes the last one. They give a variable `r`{.Agda} equal to `relAt n`{.Agda}, a variable `a`{.Agda} equal to `stageS n`{.Agda}, and the endpoints `x`{.Agda} and `y`{.Agda}. The helpers below prepare this.
<!--zh-->
在后继处，这个元素满足 `RelCond`{.Agda}，它的嵌套存在量词都是层化存在量化。目标也是层化存在量化，所以 `bind♯`{.Agda} 依次打开它们，`map♯`{.Agda} 处理最后一个。它们给出等于 `relAt n`{.Agda} 的变元 `r`{.Agda}、等于 `stageS n`{.Agda} 的变元 `a`{.Agda}，以及端点 `x`{.Agda} 与 `y`{.Agda}。为此所需的准备由下面的辅助定义完成。
<!--ja-->
後者では、この要素は `RelCond`{.Agda} を満たす。この論理式の入れ子の存在量化はどれも層化存在量化である。ゴールも層化存在量化なので、`bind♯`{.Agda} がそれらを順に開き、`map♯`{.Agda} が最後の一つを処理する。得られるのは、`relAt n`{.Agda} に等しい変数 `r`{.Agda}、`stageS n`{.Agda} に等しい変数 `a`{.Agda}、そして端点 `x`{.Agda} と `y`{.Agda} である。そのための準備は以下の補助定義が行う。
<!--/-->

```agda
relAt-out (suc n) zv h = bind♯ cond
  (λ { (r , (qr , ha)) → bind♯ ha
    (λ { (a , (qa , hx)) → bind♯ hx
      (λ { (x , (x∈ , hy)) → map♯ (atY r a x qr qa x∈) hy }) }) })
```

<!--en-->
The member `zv`{.Agda} is first packaged as the element `zS`{.Agda} of `S`{.Agda}, so that the formula can be evaluated at it, and `qz`{.Agda} records that its underlying set is `zv`{.Agda}.
<!--zh-->
先把元素 `zv`{.Agda} 封装为 `S`{.Agda} 的元素 `zS`{.Agda}，这样就能在它处求值公式，而 `qz`{.Agda} 记录它的底层集合是 `zv`{.Agda}。
<!--ja-->
まず要素 `zv`{.Agda} を `S`{.Agda} の要素 `zS`{.Agda} として包み、論理式をそこで評価できるようにする。`qz`{.Agda} は、その基礎となる集合が `zv`{.Agda} であることを記録する。
<!--/-->

```agda
  where
  zS : S
  zS = memS (relAt (suc n)) zv h

  qz : zS .fst ≡ zv
  qz = memS-fst (relAt (suc n)) zv h
```

<!--en-->
By `relAt-mem`{.Agda}, membership in `relAt (suc n)`{.Agda} contains the satisfaction of `RelCond`{.Agda} at `zS`{.Agda}. This is the second component of the specification; the first, membership in the container, is not needed.
<!--zh-->
由 `relAt-mem`{.Agda}，属于 `relAt (suc n)`{.Agda} 包含 `RelCond`{.Agda} 在 `zS`{.Agda} 处的满足。这是规格的第二分量；第一分量即属于容器，这里用不到。
<!--ja-->
`relAt-mem`{.Agda} により、`relAt (suc n)`{.Agda} への所属は `zS`{.Agda} での `RelCond`{.Agda} の充足を含む。これは仕様の第二成分であり、第一成分である容器への所属は必要ない。
<!--/-->

```agda
  cond : ⟨ (zS ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n)) ⟩♯
  cond = subst ⟨_⟩♯ (relAt-mem n zS)
    (subst (λ t → t ∈ᵗ (relAt (suc n)) .fst) (sym qz) h) .snd
```

<!--en-->
Once the endpoints are chosen, what remains of the formula is a conjunction of two clauses: the candidate is the ordered pair of `x`{.Agda} and `y`{.Agda}, and `PrecedesAt`{.Agda} holds. The type `Body r a x y`{.Agda} states both in the environment of five entries described above.
<!--zh-->
选定端点之后，公式剩下两个子句的合取：候选条目是 `x`{.Agda} 与 `y`{.Agda} 的有序对，并且 `PrecedesAt`{.Agda} 成立。类型 `Body r a x y`{.Agda} 在上面描述的含五项的环境中陈述这两者。
<!--ja-->
端点が選ばれた後、論理式に残るのは二つの節の連言である。候補が `x`{.Agda} と `y`{.Agda} の順序対であること、そして `PrecedesAt`{.Agda} が成り立つことである。型 `Body r a x y`{.Agda} は、上で述べた五つの項目をもつ環境でこの両方を述べる。
<!--/-->

```agda
  Body : (r a x y : S) → Type (ℓ-suc ℓ)
  Body r a x y =
      ⟨ (y ∷ x ∷ a ∷ r ∷ zS ∷ []) ⊨ prAtL s4 s1 zero ⟩♯
    × ⟨ (y ∷ x ∷ a ∷ r ∷ zS ∷ []) ⊨ PrecedesAt s3 s2 s1 zero ⟩♯
```

<!--en-->
The last existential chooses `y`{.Agda} in the new stage. The type `AtY r a x`{.Agda} records this choice together with `Body`{.Agda}.
<!--zh-->
最后一个存在量词在新[层]{.term-ref #stage}中选出 `y`{.Agda}。类型 `AtY r a x`{.Agda} 把这个选择与 `Body`{.Agda} 一起记录下来。
<!--ja-->
最後の存在量化子は、新しい段階の中から `y`{.Agda} を選ぶ。型 `AtY r a x`{.Agda} は、この選択を `Body`{.Agda} とともに記録する。
<!--/-->

```agda
  AtY : (r a x : S) → Type (ℓ-suc ℓ)
  AtY r a x = Σ[ y ∶ S ] ((y .fst ∈ᵗ (stageS (suc n)) .fst) × Body r a x y)
```

<!--en-->
The helper `atY`{.Agda} takes the identifications `qr`{.Agda} of `r`{.Agda} with `relAt n`{.Agda} and `qa`{.Agda} of `a`{.Agda} with `stageS n`{.Agda}, the membership of `x`{.Agda} in the new stage, and a witness of `AtY`{.Agda}, and returns the record `RelOf (suc n) zv`{.Agda}.
<!--zh-->
辅助函数 `atY`{.Agda} 接收 `r`{.Agda} 等于 `relAt n`{.Agda} 的等同 `qr`{.Agda}、`a`{.Agda} 等于 `stageS n`{.Agda} 的等同 `qa`{.Agda}、`x`{.Agda} 属于新[层]{.term-ref #stage}的证明，以及 `AtY`{.Agda} 的一个见证，返回记录 `RelOf (suc n) zv`{.Agda}。
<!--ja-->
補助関数 `atY`{.Agda} は、`r`{.Agda} が `relAt n`{.Agda} に等しいという同定 `qr`{.Agda}、`a`{.Agda} が `stageS n`{.Agda} に等しいという同定 `qa`{.Agda}、`x`{.Agda} が新しい段階に属すること、そして `AtY`{.Agda} の証人を受け取り、記録 `RelOf (suc n) zv`{.Agda} を返す。
<!--/-->

```agda
  atY : (r a x : S) → r .fst ≡ (relAt n) .fst → a .fst ≡ (stageS n) .fst
      → x .fst ∈ᵗ (stageS (suc n)) .fst → AtY r a x → RelOf (suc n) zv
```

<!--en-->
The endpoints lie in `finiteStage (suc n)`{.Agda}, by `stageS-fst`{.Agda}. The equation for the pair is `qz`{.Agda} reversed, followed by `qpair`{.Agda}. The comparison is `below`{.Agda}. The last two are defined at the end of this proof.
<!--zh-->
由 `stageS-fst`{.Agda}，两个端点属于 `finiteStage (suc n)`{.Agda}。有序对的等式是 `qz`{.Agda} 的反向再接上 `qpair`{.Agda}。比较是 `below`{.Agda}。后两者在本证明的末尾定义。
<!--ja-->
`stageS-fst`{.Agda} により、二つの端点は `finiteStage (suc n)`{.Agda} に属する。順序対の等式は `qz`{.Agda} の逆に `qpair`{.Agda} を続けたものである。比較は `below`{.Agda} である。後の二つはこの証明の末尾で定義する。
<!--/-->

```agda
  atY r a x qr qa x∈ (y , (y∈ , (hpr , hprec))) =
    x , (y , ( subst (λ t → x .fst ∈ᵗ t) (stageS-fst (suc n)) x∈
             , ( subst (λ t → y .fst ∈ᵗ t) (stageS-fst (suc n)) y∈
               , (sym qz ∙ qpair , below) ) ) )
    where
```

<!--en-->
To read `PrecedesAt`{.Agda} in this environment, the module `Precedes`{.Agda} needs the two laws saying that the entry at `r`{.Agda} represents the relation `Rel n`{.Agda}. Since that entry is `relAt n`{.Agda} by `qr`{.Agda}, membership of a pair in it is `Rel n`{.Agda}.
<!--zh-->
要在这个环境中读取 `PrecedesAt`{.Agda}，模块 `Precedes`{.Agda} 需要两条定律，说明 `r`{.Agda} 处的项代表关系 `Rel n`{.Agda}。该项由 `qr`{.Agda} 等于 `relAt n`{.Agda}，所以有序对属于它就是 `Rel n`{.Agda}。
<!--ja-->
この環境で `PrecedesAt`{.Agda} を読むために、モジュール `Precedes`{.Agda} は、`r`{.Agda} の項目が関係 `Rel n`{.Agda} を表すことを述べる二つの法則を必要とする。その項目は `qr`{.Agda} により `relAt n`{.Agda} なので、順序対がそれに属することは `Rel n`{.Agda} である。
<!--/-->

```agda
    Rrep : (s t : S) → pr (s .fst) (t .fst) ∈ᵗ (lookup s3 (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) .fst
         → ⟨ Rel n (s .fst) (t .fst) ⟩
    Rrep s t p = subst (λ w → pr (s .fst) (t .fst) ∈ᵗ w) qr p
```

<!--en-->
The converse law writes a fact about `Rel n`{.Agda} back as membership in the entry at `r`{.Agda}, by the same transport reversed.
<!--zh-->
反方向的定律把关于 `Rel n`{.Agda} 的事实写回成属于 `r`{.Agda} 处的项的成员关系，用的是同一传输的逆。
<!--ja-->
逆向きの法則は、`Rel n`{.Agda} についての事実を、同じ輸送の逆によって、`r`{.Agda} の項目への所属として書き戻す。
<!--/-->

```agda
    Rfill : (s t : S) → ⟨ Rel n (s .fst) (t .fst) ⟩
          → pr (s .fst) (t .fst) ∈ᵗ (lookup s3 (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) .fst
    Rfill s t p = subst (λ w → pr (s .fst) (t .fst) ∈ᵗ w) (sym qr) p
```

<!--en-->
With these laws the module `Precedes`{.Agda} is instantiated at the environment, with the relation `Rel n`{.Agda}.
<!--zh-->
有了这两条定律，就在这个环境中取关系 `Rel n`{.Agda} 来实例化模块 `Precedes`{.Agda}。
<!--ja-->
この二つの法則により、モジュール `Precedes`{.Agda} をこの環境で関係 `Rel n`{.Agda} について具体化する。
<!--/-->

```agda
    module P = Precedes s3 s2 s1 zero (y ∷ x ∷ a ∷ r ∷ zS ∷ [])
                        (Rel n) Rrep Rfill
```

<!--en-->
By `PrecedesAt-out`{.Agda}, the satisfaction of `PrecedesAt`{.Agda} is `precedes (Rel n)`{.Agda} over the set at `a`{.Agda}, and `qa`{.Agda} with `stageS-fst`{.Agda} identifies this set with `finiteStage n`{.Agda}.
<!--zh-->
由 `PrecedesAt-out`{.Agda}，`PrecedesAt`{.Agda} 的满足就是在 `a`{.Agda} 处的集合上的 `precedes (Rel n)`{.Agda}，而 `qa`{.Agda} 与 `stageS-fst`{.Agda} 把这个集合等同于 `finiteStage n`{.Agda}。
<!--ja-->
`PrecedesAt-out`{.Agda} により、`PrecedesAt`{.Agda} の充足は `a`{.Agda} の集合の上の `precedes (Rel n)`{.Agda} であり、`qa`{.Agda} と `stageS-fst`{.Agda} がこの集合を `finiteStage n`{.Agda} と同定する。
<!--/-->

```agda
    onStage : ⟨ precedes (Rel n) (finiteStage n) (x .fst) (y .fst) ⟩
    onStage = subst (λ w → ⟨ precedes (Rel n) w (x .fst) (y .fst) ⟩)
      (qa ∙ stageS-fst n) (P.PrecedesAt-out hprec)
```

<!--en-->
The definition of `before (suc n)`{.Agda} asks for `precedes`{.Agda} over `before n`{.Agda}, not over `Rel n`{.Agda}. The lemma `precedes-map`{.Agda} replaces the base order. Its hypothesis runs from `before n`{.Agda} to `Rel n`{.Agda}, which is `relAt-in`{.Agda} at `n`{.Agda}, the induction hypothesis, applied to the pair of the two points.
<!--zh-->
`before (suc n)`{.Agda} 的定义要求的是 `before n`{.Agda} 之上的 `precedes`{.Agda}，而不是 `Rel n`{.Agda} 之上的。引理 `precedes-map`{.Agda} 替换基序。它的假设从 `before n`{.Agda} 到 `Rel n`{.Agda}，这就是 `n`{.Agda} 处的 `relAt-in`{.Agda}，即归纳假设，作用于两个点的有序对。
<!--ja-->
`before (suc n)`{.Agda} の定義が要求するのは `before n`{.Agda} の上の `precedes`{.Agda} であり、`Rel n`{.Agda} の上のそれではない。補題 `precedes-map`{.Agda} が基底の順序を置き換える。その仮定は `before n`{.Agda} から `Rel n`{.Agda} への向きであり、それは `n`{.Agda} での `relAt-in`{.Agda}、すなわち帰納法の仮定を、二つの点の順序対に適用したものである。
<!--/-->

```agda
    below : ⟨ before (suc n) (x .fst) (y .fst) ⟩
    below = precedes-map (Rel n) (before n) (finiteStage n) (x .fst) (y .fst)
      (λ w t hw ht hb → relAt-in n (pr w t)
        (stageEl n w hw , (stageEl n t ht , (hw , (ht , (refl , hb))))))
      onStage
```

<!--en-->
The equation `qpair`{.Agda} is the adequacy of `prAtL`{.Agda} applied to the pair clause of `Body`{.Agda}.
<!--zh-->
等式 `qpair`{.Agda} 是 `prAtL`{.Agda} 的充分性作用于 `Body`{.Agda} 的有序对子句。
<!--ja-->
等式 `qpair`{.Agda} は、`Body`{.Agda} の順序対の節に `prAtL`{.Agda} の妥当性を適用したものである。
<!--/-->

```agda
    qpair : zS .fst ≡ pr (x .fst) (y .fst)
    qpair = subst ⟨_⟩♯ (prAtL-adequate s4 s1 zero (y ∷ x ∷ a ∷ r ∷ zS ∷ [])) hpr
```

<!--en-->
Now `relAt-in`{.Agda}. At zero the component of type `before zero`{.Agda} is falsity, and `⊥*-rec`{.Agda} finishes.
<!--zh-->
现在证 `relAt-in`{.Agda}。在零处，类型为 `before zero`{.Agda} 的分量是假，`⊥*-rec`{.Agda} 完成证明。
<!--ja-->
次に `relAt-in`{.Agda}。ゼロでは、型が `before zero`{.Agda} の成分は偽であり、`⊥*-rec`{.Agda} が終わらせる。
<!--/-->

```agda
relAt-in 0 zv (x , (y , (x∈ , (y∈ , (qq , hb))))) = ⊥*-rec hb
```

<!--en-->
At a successor we show that the pair `prS x y`{.Agda} meets both parts of the specification `relAt-mem`{.Agda}, the membership in the container and the formula `RelCond`{.Agda}. Transport along the equations `prS-fst`{.Agda} and `qq`{.Agda} then moves the membership to `zv`{.Agda}.
<!--zh-->
在后继处，我们证明有序对 `prS x y`{.Agda} 满足规格 `relAt-mem`{.Agda} 的两部分，即属于容器和满足公式 `RelCond`{.Agda}。再沿等式 `prS-fst`{.Agda} 与 `qq`{.Agda} 传输，把这个成员关系移到 `zv`{.Agda} 上。
<!--ja-->
後者では、順序対 `prS x y`{.Agda} が仕様 `relAt-mem`{.Agda} の二つの部分、すなわち容器への所属と論理式 `RelCond`{.Agda} をともに満たすことを示す。その後、等式 `prS-fst`{.Agda} と `qq`{.Agda} に沿った輸送で、所属を `zv`{.Agda} に移す。
<!--/-->

```agda
relAt-in (suc n) zv (x , (y , (x∈ , (y∈ , (qq , hb))))) =
  subst (λ t → t ∈ᵗ (relAt (suc n)) .fst) (prS-fst x y ∙ sym qq)
    (subst ⟨_⟩♯ (sym (relAt-mem n (prS x y))) (inBound , cond))
```

<!--en-->
The pair lies in the container because both endpoints lie in the stage `finiteStage (suc n)`{.Agda}, which is what `pairsAt`{.Agda} guarantees.
<!--zh-->
这个有序对属于容器，因为两个端点都属于 `finiteStage (suc n)`{.Agda}，这正是 `pairsAt`{.Agda} 的保证。
<!--ja-->
この順序対が容器に属するのは、両方の端点が `finiteStage (suc n)`{.Agda} に属するからであり、これは `pairsAt`{.Agda} の保証そのものである。
<!--/-->

```agda
  where
  inBound : ⟨ prS x y ∈ˢ pairsAt (suc n) .fst ⟩♯
  inBound = subst (λ t → t ∈ᵗ (pairsAt (suc n) .fst) .fst) (sym (prS-fst x y))
    (pairsAt (suc n) .snd (x .fst) (y .fst) x∈ y∈)
```

<!--en-->
For the formula, the module `Precedes`{.Agda} is instantiated at the environment that holds `relAt n`{.Agda} at the position of the relation. The relation is read straight from that entry, so both laws are the identity.
<!--zh-->
对于公式，在把 `relAt n`{.Agda} 放在关系位置的环境中实例化模块 `Precedes`{.Agda}。关系直接从这一项读取，所以两条定律都是恒等映射。
<!--ja-->
論理式については、関係の位置に `relAt n`{.Agda} を置いた環境で、モジュール `Precedes`{.Agda} を具体化する。関係はその項目から直接読まれるので、二つの法則は恒等である。
<!--/-->

```agda
  module P = Precedes s3 s2 s1 zero
                      (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ [])
                      (Rel n) (λ _ _ p → p) (λ _ _ p → p)
```

<!--en-->
The hypothesis `hb`{.Agda} is `before (suc n)`{.Agda}, that is, `precedes`{.Agda} over `before n`{.Agda}. The lemma `precedes-map`{.Agda} converts it to `precedes`{.Agda} over `Rel n`{.Agda}, and this time its hypothesis runs from `Rel n`{.Agda} to `before n`{.Agda}: the membership of a pair in `relAt n`{.Agda} is `relAt-out`{.Agda} at `n`{.Agda}, the induction hypothesis again. The target `before n w t`{.Agda} is null, by `nullBefore`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential in `relAt-out`{.Agda}.
<!--zh-->
假设 `hb`{.Agda} 是 `before (suc n)`{.Agda}，即 `before n`{.Agda} 之上的 `precedes`{.Agda}。引理 `precedes-map`{.Agda} 把它转换为 `Rel n`{.Agda} 之上的 `precedes`{.Agda}，这一次它的假设从 `Rel n`{.Agda} 到 `before n`{.Agda}：有序对属于 `relAt n`{.Agda} 的情形由 `n`{.Agda} 处的 `relAt-out`{.Agda} 处理，也就是归纳假设。目标 `before n w t`{.Agda} 由 `nullBefore`{.Agda} 知是零化的，所以 `rec♯`{.Agda} 可以消去 `relAt-out`{.Agda} 中的层化存在量化。
<!--ja-->
仮定 `hb`{.Agda} は `before (suc n)`{.Agda}、すなわち `before n`{.Agda} の上の `precedes`{.Agda} である。補題 `precedes-map`{.Agda} はこれを `Rel n`{.Agda} の上の `precedes`{.Agda} に変換する。今回はその仮定が `Rel n`{.Agda} から `before n`{.Agda} への向きになる。順序対が `relAt n`{.Agda} に属する場合は `n`{.Agda} での `relAt-out`{.Agda}、すなわち帰納法の仮定が扱う。目標 `before n w t`{.Agda} は `nullBefore`{.Agda} により零化命題なので、`rec♯`{.Agda} が `relAt-out`{.Agda} の層化存在量化を除去できる。
<!--/-->

```agda
  held : ⟨ precedes (Rel n) (finiteStage n) (x .fst) (y .fst) ⟩
  held = precedes-map (before n) (Rel n) (finiteStage n) (x .fst) (y .fst)
    (λ w t hw ht hR → rec♯ (before n w t) (nullBefore n w t) (readBack w t)
      (relAt-out n (pr w t) hR))
    hb
```

<!--en-->
The recovered record may name endpoints different from `w`{.Agda} and `t`{.Agda}, but its equation says that their ordered pair is `pr w t`{.Agda}. Injectivity of pairing (`pr-inj`{.Agda}) identifies the endpoints, and `subst2`{.Agda} moves the recorded comparison to them.
<!--zh-->
恢复出的记录所用的端点可能不同于 `w`{.Agda} 与 `t`{.Agda}，但它的等式说它们的有序对是 `pr w t`{.Agda}。有序对的单射性 (`pr-inj`{.Agda}) 把端点等同起来，`subst2`{.Agda} 再把记录下的比较移到它们上。
<!--ja-->
復元された記録が `w`{.Agda} と `t`{.Agda} と異なる端点を挙げていても、その等式は、それらの順序対が `pr w t`{.Agda} であると述べる。順序対の単射性 (`pr-inj`{.Agda}) が端点を同定し、`subst2`{.Agda} が記録された比較をそれらに移す。
<!--/-->

```agda
    where
    readBack : (w t : V♯) → RelOf n (pr w t) → ⟨ before n w t ⟩
    readBack w t (p , (q , (p∈ , (q∈ , (qq' , hbf))))) =
      subst2 (λ s u → ⟨ before n s u ⟩)
        (sym (pr-inj qq' .fst)) (sym (pr-inj qq' .snd)) hbf
```

<!--en-->
The converted comparison is the input of `PrecedesAt-in`{.Agda}, which produces the satisfaction of `PrecedesAt`{.Agda} after `stageS-fst`{.Agda} turns the stage `finiteStage n`{.Agda} into the entry `stageS n`{.Agda}.
<!--zh-->
转换后的比较是 `PrecedesAt-in`{.Agda} 的输入；在 `stageS-fst`{.Agda} 把 `finiteStage n`{.Agda} 换成 `stageS n`{.Agda} 这一项之后，它就产生 `PrecedesAt`{.Agda} 的满足。
<!--ja-->
変換された比較は `PrecedesAt-in`{.Agda} の入力であり、`stageS-fst`{.Agda} が段階 `finiteStage n`{.Agda} を項目 `stageS n`{.Agda} に換えた後で、`PrecedesAt`{.Agda} の充足を生む。
<!--/-->

```agda
  hprec : ⟨ (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ [])
          ⊨ PrecedesAt s3 s2 s1 zero ⟩♯
  hprec = P.PrecedesAt-in
    (subst (λ w → ⟨ precedes (Rel n) w (x .fst) (y .fst) ⟩) (sym (stageS-fst n))
      held)
```

<!--en-->
The clause for the pair is the adequacy of `prAtL`{.Agda} read backwards, applied to the equation `prS-fst`{.Agda}.
<!--zh-->
有序对的子句是 `prAtL`{.Agda} 的充分性的逆向使用，作用于等式 `prS-fst`{.Agda}。
<!--ja-->
順序対の節は、`prAtL`{.Agda} の妥当性を逆向きに使い、等式 `prS-fst`{.Agda} に適用したものである。
<!--/-->

```agda
  hpr : ⟨ (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ []) ⊨ prAtL s4 s1 zero ⟩♯
  hpr = subst ⟨_⟩♯
    (sym (prAtL-adequate s4 s1 zero
      (y ∷ x ∷ stageS n ∷ relAt n ∷ prS x y ∷ []))) (prS-fst x y)
```

<!--en-->
Members of `finiteStage (suc n)`{.Agda} are members of the underlying set of `stageS (suc n)`{.Agda}, by `stageS-fst`{.Agda}.
<!--zh-->
由 `stageS-fst`{.Agda}，`finiteStage (suc n)`{.Agda} 的元素就是 `stageS (suc n)`{.Agda} 的底层集合的元素。
<!--ja-->
`stageS-fst`{.Agda} により、`finiteStage (suc n)`{.Agda} の要素は `stageS (suc n)`{.Agda} の基礎となる集合の要素である。
<!--/-->

```agda
  onStage : (w : V♯) → w ∈ᵗ finiteStage (suc n)
          → w ∈ᵗ (stageS (suc n)) .fst
  onStage w hw = subst (λ t → w ∈ᵗ t) (sym (stageS-fst (suc n))) hw
```

<!--en-->
The satisfaction of `RelCond`{.Agda} is assembled from the witnesses `relAt n`{.Agda}, `stageS n`{.Agda}, `x`{.Agda} and `y`{.Agda}, each introduced by `∣_∣♯`{.Agda}. The equations for the first two are `refl`{.Agda}, and the innermost conjunction is the pair clause and the comparison.
<!--zh-->
`RelCond`{.Agda} 的满足由见证 `relAt n`{.Agda}、`stageS n`{.Agda}、`x`{.Agda} 与 `y`{.Agda} 组装而成，每个都由 `∣_∣♯`{.Agda} 引入。前两个的等式是 `refl`{.Agda}，最内侧的合取是有序对子句与比较。
<!--ja-->
`RelCond`{.Agda} の充足は、証人 `relAt n`{.Agda}、`stageS n`{.Agda}、`x`{.Agda}、`y`{.Agda} から組み立てられ、それぞれ `∣_∣♯`{.Agda} で導入される。最初の二つの等式は `refl`{.Agda} であり、最も内側の連言が順序対の節と比較である。
<!--/-->

```agda
  cond : ⟨ (prS x y ∷ []) ⊨ RelCond (relAt n) (stageS n) (stageS (suc n)) ⟩♯
  cond = ∣ relAt n , (refl
       , ∣ stageS n , (refl
       , ∣ x , (onStage (x .fst) x∈
       , ∣ y , (onStage (y .fst) y∈ , (hpr , hprec)) ∣♯) ∣♯) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`relAt-rep`{.Agda}) For members of the stage, the pair `pr u v`{.Agda} lies in `relAt n`{.Agda} only if `before n u v`{.Agda} holds.
<!--zh-->
**引理** (`relAt-rep`{.Agda}) 对于该[层]{.term-ref #stage}的元素，只有当 `before n u v`{.Agda} 成立时，有序对 `pr u v`{.Agda} 才属于 `relAt n`{.Agda}。
<!--ja-->
**補題** (`relAt-rep`{.Agda}) 段階の要素について、順序対 `pr u v`{.Agda} が `relAt n`{.Agda} に属するのは `before n u v`{.Agda} が成り立つときだけである。
<!--/-->

```agda
relAt-rep : (n : ℕ) (u v : V♯)
          → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
          → pr u v ∈ᵗ (relAt n) .fst → ⟨ before n u v ⟩
```

<!--en-->
**Proof** Since the goal is null, `rec♯`{.Agda} opens the decomposition that `relAt-out`{.Agda} provides.
<!--zh-->
**证明** 因为目标是零化的，`rec♯`{.Agda} 打开 `relAt-out`{.Agda} 所提供的分解。
<!--ja-->
**証明** ゴールは零化命題なので、`rec♯`{.Agda} が `relAt-out`{.Agda} の与える分解を開く。
<!--/-->

```agda
relAt-rep n u v hu hv h =
  rec♯ (before n u v) (nullBefore n u v) read (relAt-out n (pr u v) h)
  where
```

<!--en-->
The endpoints of the decomposition are identified with `u`{.Agda} and `v`{.Agda} by injectivity of pairing, as in `readBack`{.Agda} above.
<!--zh-->
分解的端点由有序对的单射性与 `u`{.Agda}、`v`{.Agda} 等同，这与上面的 `readBack`{.Agda} 相同。
<!--ja-->
分解の端点は、上の `readBack`{.Agda} と同様に、順序対の単射性で `u`{.Agda} と `v`{.Agda} に同定される。
<!--/-->

```agda
  read : RelOf n (pr u v) → ⟨ before n u v ⟩
  read (p , (q , (p∈ , (q∈ , (qq , hbf))))) =
    subst2 (λ s t → ⟨ before n s t ⟩)
      (sym (pr-inj qq .fst)) (sym (pr-inj qq .snd)) hbf
```

<!--en-->
**Lemma** (`relAt-fill`{.Agda}) Conversely, `before n u v`{.Agda} for members of the stage puts `pr u v`{.Agda} into `relAt n`{.Agda}.
<!--zh-->
**引理** (`relAt-fill`{.Agda}) 反过来，对该[层]{.term-ref #stage}的元素，`before n u v`{.Agda} 把 `pr u v`{.Agda} 放进 `relAt n`{.Agda}。
<!--ja-->
**補題** (`relAt-fill`{.Agda}) 逆に、段階の要素について、`before n u v`{.Agda} は `pr u v`{.Agda} を `relAt n`{.Agda} に入れる。
<!--/-->

```agda
relAt-fill : (n : ℕ) (u v : V♯)
           → u ∈ᵗ finiteStage n → v ∈ᵗ finiteStage n
           → ⟨ before n u v ⟩ → pr u v ∈ᵗ (relAt n) .fst
```

<!--en-->
**Proof** The record `RelOf n (pr u v)`{.Agda} has the endpoints `u`{.Agda} and `v`{.Agda} and the equation `refl`{.Agda}, and `relAt-in`{.Agda} does the rest.
<!--zh-->
**证明** 记录 `RelOf n (pr u v)`{.Agda} 以 `u`{.Agda} 与 `v`{.Agda} 为端点，等式为 `refl`{.Agda}，其余由 `relAt-in`{.Agda} 完成。
<!--ja-->
**証明** 記録 `RelOf n (pr u v)`{.Agda} は端点を `u`{.Agda} と `v`{.Agda} とし、等式を `refl`{.Agda} とする。残りは `relAt-in`{.Agda} が行う。
<!--/-->

```agda
relAt-fill n u v hu hv h = relAt-in n (pr u v)
  (stageEl n u hu , (stageEl n v hv , (hu , (hv , (refl , h)))))
```

<!--en-->
## One step of the recursion, read from a table

The formula `RelCond`{.Agda} names the previous relation by a constant. That works for each fixed `n`{.Agda}, but it cannot define the whole family at once, because the family would have to be named before it exists. Instead the formula reads the previous relation from an approximation, a set of ordered pairs that associates a relation with each smaller index. A step has three positions: `z`{.Agda}, the candidate entry, `b`{.Agda}, the current index, and `f`{.Agda}, the approximation. It says that the entry is the ordered pair of two members `x`{.Agda} and `y`{.Agda} of the stage at the index, and that `x`{.Agda} precedes `y`{.Agda} by earliest disagreement over the stage at the greatest member `c`{.Agda} of the index, for the relation `r`{.Agda} that the approximation records at `c`{.Agda}. If the index is the numeral `# (suc m)`{.Agda}, the greatest member is `# m`{.Agda}. If it is zero, there is none and the step defines the empty relation, so no separate base clause is needed.
<!--zh-->
## 递归的一步，从表中读取

公式 `RelCond`{.Agda} 用常元命名上一个关系。对每个固定的 `n`{.Agda} 这样做可行，但无法一次定义整个族，因为族在存在之前就得被命名。于是公式改为从逼近中读取上一个关系，逼近是一个有序对的集合，它给每个更小的下标指定一个关系。一步有三个位置：`z`{.Agda} 是候选条目，`b`{.Agda} 是当前下标，`f`{.Agda} 是逼近。它说，这个条目是下标处[层]{.term-ref #stage}的两个元素 `x`{.Agda} 与 `y`{.Agda} 的有序对，并且 `x`{.Agda} 先于 `y`{.Agda}，先后按最早分歧在下标的最大元素 `c`{.Agda} 处的[层]{.term-ref #stage}上比较，所用的关系 `r`{.Agda} 是逼近在 `c`{.Agda} 处记录的。若下标是数码 `# (suc m)`{.Agda}，最大元素就是 `# m`{.Agda}。若下标为零，则没有最大元素，这一步定义的是空关系，因此不需要单独的基础子句。
<!--ja-->
## 再帰の一段階を表から読む

論理式 `RelCond`{.Agda} は前の関係を定数で名指す。これは各固定の `n`{.Agda} についてはうまくいくが、族全体を一度に定義することはできない。族は存在する前に名指されなければならなくなるからである。そこで論理式は、前の関係を近似から読む。近似とは、各小さな添字に関係を割り当てる順序対の集合である。一段階は三つの位置をもつ。候補の項目 `z`{.Agda}、現在の添字 `b`{.Agda}、近似 `f`{.Agda} である。それは、項目が添字での段階の二つの要素 `x`{.Agda} と `y`{.Agda} の順序対であり、`x`{.Agda} が `y`{.Agda} に先行することを述べる。先行は、添字の最大の要素 `c`{.Agda} での段階の上で最初の相違により、近似が `c`{.Agda} で記録する関係 `r`{.Agda} に関して比べる。添字が数項 `# (suc m)`{.Agda} なら最大の要素は `# m`{.Agda} であり、ゼロなら最大の要素はなく、この段階は空の関係を定義する。したがって別個の基底の節は要らない。
<!--/-->

<!--en-->
**Definition** (`Held`{.Agda}) A relation of the metatheory is read off a set `r`{.Agda}: `Held r a b`{.Agda} says that `r`{.Agda} contains the ordered pair of `a`{.Agda} and `b`{.Agda}. The step is generic in this reading.
<!--zh-->
**定义** (`Held`{.Agda}) 元理论中的关系由集合 `r`{.Agda} 读出：`Held r a b`{.Agda} 说 `r`{.Agda} 含有 `a`{.Agda} 与 `b`{.Agda} 的有序对。这一步对这种读法是通用的。
<!--ja-->
**定義** (`Held`{.Agda}) メタ理論の関係は集合 `r`{.Agda} から読まれる。`Held r a b`{.Agda} は、`r`{.Agda} が `a`{.Agda} と `b`{.Agda} の順序対を含むことを述べる。この一段階は、この読み方について一般的である。
<!--/-->

```agda
Held : S → V♯ → V♯ → hProp (ℓ-suc ℓ)
Held r a b = (pr a b ∈ r .fst) .fst
```

<!--en-->
**Definition** (`RelBodyAt`{.Agda}) The formula `RelBodyAt z b f`{.Agda} describes the candidate at `z`{.Agda} from the index at `b`{.Agda} and the approximation at `f`{.Agda}, and its definition is opaque. The outer existential chooses `c`{.Agda}, which must belong to the index.
<!--zh-->
**定义** (`RelBodyAt`{.Agda}) 公式 `RelBodyAt z b f`{.Agda} 由 `b`{.Agda} 处的下标和 `f`{.Agda} 处的逼近描述 `z`{.Agda} 处的候选条目，它的定义是不透明的。最外侧的存在量词选出 `c`{.Agda}，它必须属于下标。
<!--ja-->
**定義** (`RelBodyAt`{.Agda}) 論理式 `RelBodyAt z b f`{.Agda} は、`b`{.Agda} の添字と `f`{.Agda} の近似から `z`{.Agda} の候補を記述し、その定義は不透明である。最も外側の存在量化子が `c`{.Agda} を選び、これは添字に属さなければならない。
<!--/-->

```agda
opaque
  RelBodyAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  RelBodyAt z b f =
    ∃̇ ( (var zero ∈̇ var (suc b))
```

<!--en-->
It must also be maximal: no member `d`{.Agda} of the index has `c`{.Agda} as a member. The bounded universal quantifier ranges over the index at `suc b`{.Agda}, and `c`{.Agda} sits at `suc zero`{.Agda} under it.
<!--zh-->
它还必须是极大的：下标的任何元素 `d`{.Agda} 都不以 `c`{.Agda} 为元素。有界全称量词遍历位于 `suc b`{.Agda} 的下标，在它之下 `c`{.Agda} 位于 `suc zero`{.Agda}。
<!--ja-->
さらに、それは極大でなければならない。添字のどの要素 `d`{.Agda} も `c`{.Agda} を要素にもたない。有界全称量化子は `suc b`{.Agda} にある添字の上を動き、その下で `c`{.Agda} は `suc zero`{.Agda} にある。
<!--/-->

```agda
      ∧̇ ( ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero))
```

<!--en-->
A second existential reads the relation `r`{.Agda} that the approximation records at `c`{.Agda}: the pair of `c`{.Agda} and `r`{.Agda} belongs to the set at `f`{.Agda}, which has moved to `sh2 f`{.Agda}, by `appAt`{.Agda}.
<!--zh-->
第二个存在量词读取逼近在 `c`{.Agda} 处记录的关系 `r`{.Agda}：`c`{.Agda} 与 `r`{.Agda} 的有序对属于 `f`{.Agda} 处的集合，这个集合已移到 `sh2 f`{.Agda}，由 `appAt`{.Agda} 表达。
<!--ja-->
第二の存在量化子は、近似が `c`{.Agda} で記録する関係 `r`{.Agda} を読む。`c`{.Agda} と `r`{.Agda} の順序対が、`sh2 f`{.Agda} に移った `f`{.Agda} の集合に属することを、`appAt`{.Agda} で述べる。
<!--/-->

```agda
        ∧̇ ∃̇ ( appAt (sh2 f) (suc zero) zero
```

<!--en-->
Two more existentials name the stages involved, through the graph formula `LsetGraphAt`{.Agda} of the constructible hierarchy: `A`{.Agda} is the stage at `c`{.Agda}, and `A'`{.Agda} is the stage at the index, which has moved to `sh4 b`{.Agda} under four binders.
<!--zh-->
再有两个存在量词通过可构造层级的图公式 `LsetGraphAt`{.Agda} 命名所涉及的两个[层]{.term-ref #stage}：`A`{.Agda} 是 `c`{.Agda} 处的[层]{.term-ref #stage}，`A'`{.Agda} 是下标处的[层]{.term-ref #stage}，下标在四重约束之下移到了 `sh4 b`{.Agda}。
<!--ja-->
さらに二つの存在量化子が、構成可能階層のグラフ論理式 `LsetGraphAt`{.Agda} を通して、関わる二つの段階を名指す。`A`{.Agda} は `c`{.Agda} での段階であり、`A'`{.Agda} は添字での段階である。添字は四つの束縛子の下で `sh4 b`{.Agda} に移っている。
<!--/-->

```agda
             ∧̇ ∃̇ ( LsetGraphAt zero (suc (suc zero))
                  ∧̇ ∃̇ ( LsetGraphAt zero (sh4 b)
```

<!--en-->
Two bounded existentials choose the endpoints `x`{.Agda} and `y`{.Agda} among the members of `A'`{.Agda}, and the candidate at `z`{.Agda}, moved to `sh6 z`{.Agda}, is their ordered pair.
<!--zh-->
两个有界存在量词在 `A'`{.Agda} 的元素中选出端点 `x`{.Agda} 与 `y`{.Agda}，位于 `z`{.Agda} 的候选条目 (已移到 `sh6 z`{.Agda}) 是它们的有序对。
<!--ja-->
二つの有界存在量化子が、`A'`{.Agda} の要素の中から端点 `x`{.Agda} と `y`{.Agda} を選ぶ。`z`{.Agda} にある候補は `sh6 z`{.Agda} に移っており、それがこの二つの順序対である。
<!--/-->

```agda
                       ∧̇ ∃̇∈ (var zero)
                            ( ∃̇∈ (var (suc zero))
                                ( prAtL (sh6 z) (suc zero) zero
```

<!--en-->
The last clause is `PrecedesAt`{.Agda}: `x`{.Agda} precedes `y`{.Agda} over `A`{.Agda}, the stage at `c`{.Agda}, for the relation stored at `r`{.Agda}.
<!--zh-->
最后一个子句是 `PrecedesAt`{.Agda}：`x`{.Agda} 在 `A`{.Agda}，即 `c`{.Agda} 处的[层]{.term-ref #stage}上，按存放在 `r`{.Agda} 处的关系先于 `y`{.Agda}。
<!--ja-->
最後の節は `PrecedesAt`{.Agda} である。`x`{.Agda} は、`c`{.Agda} での段階である `A`{.Agda} の上で、`r`{.Agda} に保存された関係に関して `y`{.Agda} に先行する。
<!--/-->

```agda
                                ∧̇ PrecedesAt (suc (suc (suc (suc zero))))
                                              (suc (suc (suc zero)))
                                              (suc zero) zero ) ) ) ) ) ) )
```

<!--en-->
**Definition** (`StepOf`{.Agda}) The type `StepOf b f γ x`{.Agda} is the meaning of the formula in the metatheory, for a candidate `x`{.Agda}. It chooses `c`{.Agda}, `r`{.Agda}, `x`{.Agda} and `y`{.Agda} as elements of `S`{.Agda}, with `c`{.Agda} in the index.
<!--zh-->
**定义** (`StepOf`{.Agda}) 类型 `StepOf b f γ x`{.Agda} 是这条公式对候选条目 `x`{.Agda} 在元理论中的含义。它选出 `S`{.Agda} 的元素 `c`{.Agda}、`r`{.Agda}、`x`{.Agda} 与 `y`{.Agda}，其中 `c`{.Agda} 属于下标。
<!--ja-->
**定義** (`StepOf`{.Agda}) 型 `StepOf b f γ x`{.Agda} は、候補 `x`{.Agda} について、この論理式のメタ理論での意味である。`S`{.Agda} の要素 `c`{.Agda}、`r`{.Agda}、`x`{.Agda}、`y`{.Agda} を選び、`c`{.Agda} は添字に属する。
<!--/-->

```agda
StepOf : ∀ {n} → Fin n → Fin n → Vec S n → V♯ → Type (ℓ-suc ℓ)
StepOf b f γ zv =
  Σ[ c ∶ S ] Σ[ r ∶ S ] Σ[ x ∶ S ] Σ[ y ∶ S ]
    ( c .fst ∈ᵗ (lookup b γ) .fst
```

<!--en-->
The element `c`{.Agda} is maximal in the index, the pair of `c`{.Agda} and `r`{.Agda} belongs to the approximation, and both endpoints lie in the stage at the index.
<!--zh-->
元素 `c`{.Agda} 在下标中是极大的，`c`{.Agda} 与 `r`{.Agda} 的有序对属于逼近，两个端点都属于下标处的[层]{.term-ref #stage}。
<!--ja-->
要素 `c`{.Agda} は添字の中で極大であり、`c`{.Agda} と `r`{.Agda} の順序対は近似に属し、両方の端点は添字での段階に属する。
<!--/-->

```agda
    × ( ((d : S) → d .fst ∈ᵗ (lookup b γ) .fst → c .fst ∈ᵗ d .fst → ⊥₀)
      × ( pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        × ( x .fst ∈ᵗ Lset ((lookup b γ) .fst)
          × ( y .fst ∈ᵗ Lset ((lookup b γ) .fst)
```

<!--en-->
Finally the candidate is the ordered pair of the endpoints, and they compare by `precedes`{.Agda} over the stage at `c`{.Agda}, for the relation that `r`{.Agda} holds.
<!--zh-->
最后，候选条目是两个端点的有序对，它们在 `c`{.Agda} 处的[层]{.term-ref #stage}上按 `r`{.Agda} 所持有的关系用 `precedes`{.Agda} 比较。
<!--ja-->
最後に、候補は端点の順序対であり、端点は `c`{.Agda} での段階の上で、`r`{.Agda} が保持する関係に関する `precedes`{.Agda} によって比べられる。
<!--/-->

```agda
            × ( (zv ≡ pr (x .fst) (y .fst))
              × ⟨ precedes (Held r) (Lset (c .fst)) (x .fst) (y .fst) ⟩ ) ) ) ) ) )
```

<!--en-->
The next lemmas show that `RelBodyAt`{.Agda} means `StepOf`{.Agda}, in both directions. The formula has six nested existentials, so the reading has six layers, and the module fixes the positions `z`{.Agda}, `b`{.Agda}, `f`{.Agda}, an environment `γ`{.Agda} and the hypothesis `ob`{.Agda} that the entry at `b`{.Agda} is an ordinal. The hypothesis is needed to identify the stages that the graph formulas describe with the stages `Lset c`{.Agda} and `Lset b`{.Agda}.
<!--zh-->
下面的引理在两个方向上证明 `RelBodyAt`{.Agda} 的含义就是 `StepOf`{.Agda}。公式有六个嵌套的存在量词，所以读取分六重进行；模块固定位置 `z`{.Agda}、`b`{.Agda}、`f`{.Agda}、环境 `γ`{.Agda} 和假设 `ob`{.Agda}，后者说 `b`{.Agda} 处的项是序数。这个假设用来把图公式所描述的[层]{.term-ref #stage}与 `Lset c`{.Agda} 和 `Lset b`{.Agda} 等同起来。
<!--ja-->
次の補題は、`RelBodyAt`{.Agda} の意味が `StepOf`{.Agda} であることを両方向で示す。論理式には六つの入れ子の存在量化子があるので、読解も六つの段に分かれる。モジュールは位置 `z`{.Agda}、`b`{.Agda}、`f`{.Agda}、環境 `γ`{.Agda}、そして `b`{.Agda} の項目が順序数であるという仮定 `ob`{.Agda} を固定する。この仮定は、グラフ論理式が記述する段階を `Lset c`{.Agda} と `Lset b`{.Agda} と同定するのに必要である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (z b f : Fin n) (γ : Vec S n)
         (ob : IsOrd ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Reading the formula goes from the inside out, and each quantifier gets a type that collects the data it provides together with a sheaf existential of the data of the quantifiers inside it. The innermost clauses are the pair and the comparison. The type `Body c r A A' x y`{.Agda} states both in the environment `y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ`{.Agda}.
<!--zh-->
公式的读取从内向外进行，每个量词得到一个类型，它收集该量词提供的数据，以及其内各量词的数据所构成的层化存在量化。最内侧的子句是有序对与比较。类型 `Body c r A A' x y`{.Agda} 在环境 `y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ`{.Agda} 中陈述这两者。
<!--ja-->
論理式の読解は内側から外側へ進み、各量化子に、それが与えるデータと、その内側の量化子の層化存在量化の下にあるデータを集める型が与えられる。最も内側の節は順序対と比較である。型 `Body c r A A' x y`{.Agda} は、環境 `y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ`{.Agda} でその両方を述べる。
<!--/-->

```agda
  private
    Body : (c r A A' x y : S) → Type (ℓ-suc ℓ)
    Body c r A A' x y =
        ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ) ⊨ prAtL (sh6 z) (suc zero) zero ⟩♯
```

<!--en-->
The comparison is `PrecedesAt`{.Agda} at the positions of `r`{.Agda}, `A`{.Agda}, `x`{.Agda} and `y`{.Agda}.
<!--zh-->
比较是 `PrecedesAt`{.Agda} 在 `r`{.Agda}、`A`{.Agda}、`x`{.Agda} 与 `y`{.Agda} 的位置上的实例。
<!--ja-->
比較は、`r`{.Agda}、`A`{.Agda}、`x`{.Agda}、`y`{.Agda} の位置での `PrecedesAt`{.Agda} である。
<!--/-->

```agda
      × ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
          ⊨ PrecedesAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                       (suc zero) zero ⟩♯
```

<!--en-->
The quantifier for `y`{.Agda} adds the membership of `y`{.Agda} in `A'`{.Agda}.
<!--zh-->
`y`{.Agda} 的量词再加上 `y`{.Agda} 属于 `A'`{.Agda}。
<!--ja-->
`y`{.Agda} の量化子は、`y`{.Agda} が `A'`{.Agda} に属することを加える。
<!--/-->

```agda
    AtY : (c r A A' x : S) → Type (ℓ-suc ℓ)
    AtY c r A A' x = Σ[ y ∶ S ] ((y .fst ∈ᵗ A' .fst) × Body c r A A' x y)
```

<!--en-->
Maximality is a function into falsity: no `d`{.Agda} in the index contains `c`{.Agda}.
<!--zh-->
极大性是一个指向假的函数：下标中没有 `d`{.Agda} 含有 `c`{.Agda}。
<!--ja-->
極大性は偽への関数である。添字の中に `c`{.Agda} を含む `d`{.Agda} はない。
<!--/-->

```agda
    MaxOf : (c : S) → Type (ℓ-suc ℓ)
    MaxOf c = (d : S) → d .fst ∈ᵗ (lookup b γ) .fst → c .fst ∈ᵗ d .fst
            → ⊥₀
```

<!--en-->
Given the data from the outer quantifiers, namely the membership of `c`{.Agda} in the index, its maximality, the entry of `c`{.Agda} and `r`{.Agda} in the approximation and the identifications of `A`{.Agda} and `A'`{.Agda} with the stages `Lset c`{.Agda} and `Lset b`{.Agda}, the helper `atY`{.Agda} turns a witness of `AtY`{.Agda} into the type `StepOf`{.Agda}.
<!--zh-->
给定外侧量词提供的数据，即 `c`{.Agda} 属于下标、它的极大性、`c`{.Agda} 与 `r`{.Agda} 在逼近中的表项，以及 `A`{.Agda} 与 `A'`{.Agda} 与[层]{.term-ref #stage} `Lset c`{.Agda} 和 `Lset b`{.Agda} 的等同，辅助函数 `atY`{.Agda} 把 `AtY`{.Agda} 的一个见证变成类型 `StepOf`{.Agda}。
<!--ja-->
外側の量化子から与えられるデータ、すなわち `c`{.Agda} が添字に属すること、その極大性、近似の中の `c`{.Agda} と `r`{.Agda} の項目、そして `A`{.Agda} と `A'`{.Agda} が段階 `Lset c`{.Agda} と `Lset b`{.Agda} に等しいという同定が与えられたとき、補助関数 `atY`{.Agda} は `AtY`{.Agda} の証人を型 `StepOf`{.Agda} に変える。
<!--/-->

```agda
    atY : (c r A A' x : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → A .fst ≡ Lset (c .fst) → A' .fst ≡ Lset ((lookup b γ) .fst)
        → x .fst ∈ᵗ A' .fst
        → AtY c r A A' x → StepOf b f γ ((lookup z γ) .fst)
```

<!--en-->
The stage equation `qA'`{.Agda} turns the memberships of `x`{.Agda} and `y`{.Agda} in `A'`{.Agda} into memberships in `Lset b`{.Agda}, as `StepOf`{.Agda} requires. The pair equation and the comparison come from the two helpers below.
<!--zh-->
[层]{.term-ref #stage}的等式 `qA'`{.Agda} 把 `x`{.Agda} 与 `y`{.Agda} 属于 `A'`{.Agda} 化为属于 `Lset b`{.Agda}，这正是 `StepOf`{.Agda} 所要求的。有序对的等式和比较来自下面的两个辅助定义。
<!--ja-->
段階の等式 `qA'`{.Agda} は、`x`{.Agda} と `y`{.Agda} が `A'`{.Agda} に属することを `Lset b`{.Agda} への所属に変え、これは `StepOf`{.Agda} の要求どおりである。順序対の等式と比較は、以下の二つの補助定義から来る。
<!--/-->

```agda
    atY c r A A' x c∈ cmax hf qA qA' x∈ (y , (y∈ , (hpr , hprec))) =
      c , (r , (x , (y , (c∈ , (cmax , (hf
        , ( subst (λ t → x .fst ∈ᵗ t) qA' x∈
          , ( subst (λ t → y .fst ∈ᵗ t) qA' y∈
            , (qpair , hprec') ) ) ) ) ) ) ) )
```

<!--en-->
In `StepOf`{.Agda} the relation is read by `Held r`{.Agda}, which is membership of the pair in `r`{.Agda}. So `Precedes`{.Agda} is instantiated with `Held r`{.Agda}, and both of its laws are the identity.
<!--zh-->
在 `StepOf`{.Agda} 中，关系由 `Held r`{.Agda} 读出，也就是有序对属于 `r`{.Agda}。所以用 `Held r`{.Agda} 实例化 `Precedes`{.Agda}，它的两条定律都是恒等映射。
<!--ja-->
`StepOf`{.Agda} では関係が `Held r`{.Agda}、すなわち順序対の `r`{.Agda} への所属として読まれる。そこで `Precedes`{.Agda} を `Held r`{.Agda} で具体化すると、その二つの法則は恒等になる。
<!--/-->

```agda
      where
      module P = Precedes (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                          (suc zero) zero (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
                          (Held r) (λ _ _ p → p) (λ _ _ p → p)
```

<!--en-->
`PrecedesAt-out`{.Agda} reads the comparison over `A`{.Agda}, and `qA`{.Agda} identifies `A`{.Agda} with `Lset c`{.Agda}.
<!--zh-->
`PrecedesAt-out`{.Agda} 读出 `A`{.Agda} 上的比较，`qA`{.Agda} 把 `A`{.Agda} 与 `Lset c`{.Agda} 等同起来。
<!--ja-->
`PrecedesAt-out`{.Agda} が `A`{.Agda} の上の比較を読み、`qA`{.Agda} が `A`{.Agda} を `Lset c`{.Agda} と同定する。
<!--/-->

```agda
      hprec' : ⟨ precedes (Held r) (Lset (c .fst)) (x .fst) (y .fst) ⟩
      hprec' = subst (λ t → ⟨ precedes (Held r) t (x .fst) (y .fst) ⟩) qA
        (P.PrecedesAt-out hprec)
```

<!--en-->
The pair equation is the adequacy of `prAtL`{.Agda} applied to the pair clause.
<!--zh-->
有序对的等式是 `prAtL`{.Agda} 的充分性作用于有序对子句。
<!--ja-->
順序対の等式は、順序対の節に `prAtL`{.Agda} の妥当性を適用したものである。
<!--/-->

```agda
      qpair : (lookup z γ) .fst ≡ pr (x .fst) (y .fst)
      qpair = subst ⟨_⟩♯
        (prAtL-adequate (sh6 z) (suc zero) zero
          (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)) hpr
```

<!--en-->
The quantifier for `x`{.Agda} adds the membership of `x`{.Agda} in `A'`{.Agda} and a sheaf existential of the data for `y`{.Agda}.
<!--zh-->
`x`{.Agda} 的量词加上 `x`{.Agda} 属于 `A'`{.Agda}，以及 `y`{.Agda} 的数据所构成的层化存在量化。
<!--ja-->
`x`{.Agda} の量化子は、`x`{.Agda} が `A'`{.Agda} に属することと、`y`{.Agda} のデータの層化存在量化を加える。
<!--/-->

```agda
    AtX : (c r A A' : S) → Type (ℓ-suc ℓ)
    AtX c r A A' = Σ[ x ∶ S ] ((x .fst ∈ᵗ A' .fst) × ∥ AtY c r A A' x ∥♯[ ℓ ])
```

<!--en-->
The helper `atX`{.Agda} reads this quantifier. It takes the same data as `atY`{.Agda} and a witness of `AtX`{.Agda}.
<!--zh-->
辅助函数 `atX`{.Agda} 读取这个量词。它接收与 `atY`{.Agda} 相同的数据和 `AtX`{.Agda} 的一个见证。
<!--ja-->
補助関数 `atX`{.Agda} はこの量化子を読む。`atY`{.Agda} と同じデータと `AtX`{.Agda} の証人を受け取る。
<!--/-->

```agda
    atX : (c r A A' : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → A .fst ≡ Lset (c .fst) → A' .fst ≡ Lset ((lookup b γ) .fst)
        → AtX c r A A' → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
Because the target is itself a sheaf existential, the hidden `y`{.Agda} is used without being chosen: `map♯`{.Agda} applies `atY`{.Agda} under it.
<!--zh-->
因为目标本身是层化存在量化，隐藏的 `y`{.Agda} 无须被选定就可使用：`map♯`{.Agda} 在其下应用 `atY`{.Agda}。
<!--ja-->
目標自身が層化存在量化なので、隠れた `y`{.Agda} は選ばれずに使える。`map♯`{.Agda} がその下で `atY`{.Agda} を適用する。
<!--/-->

```agda
    atX c r A A' c∈ cmax hf qA qA' (x , (x∈ , hy)) =
      map♯ (atY c r A A' x c∈ cmax hf qA qA' x∈) hy
```

<!--en-->
The quantifier for `A'`{.Agda} adds the graph clause saying that `A'`{.Agda} is the stage at the index, and a sheaf existential of the data for `x`{.Agda}.
<!--zh-->
`A'`{.Agda} 的量词加上图子句，说 `A'`{.Agda} 是下标处的[层]{.term-ref #stage}，以及 `x`{.Agda} 的数据所构成的层化存在量化。
<!--ja-->
`A'`{.Agda} の量化子は、`A'`{.Agda} が添字での段階であると述べるグラフの節と、`x`{.Agda} のデータの層化存在量化を加える。
<!--/-->

```agda
    AtA' : (c r A : S) → Type (ℓ-suc ℓ)
    AtA' c r A = Σ[ A' ∶ S ]
      ( ⟨ (A' ∷ A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (sh4 b) ⟩♯
      × ∥ AtX c r A A' ∥♯[ ℓ ] )
```

<!--en-->
The helper `atA'`{.Agda} reads this quantifier. It takes the data of the outer quantifiers and a witness of `AtA'`{.Agda}, and returns the step under a sheaf existential.
<!--zh-->
辅助函数 `atA'`{.Agda} 读取这个量词。它接收外侧量词的数据和 `AtA'`{.Agda} 的一个见证，在层化存在量化之下返回这一步。
<!--ja-->
補助関数 `atA'`{.Agda} はこの量化子を読む。外側の量化子のデータと `AtA'`{.Agda} の証人を受け取り、層化存在量化の下で一段階を返す。
<!--/-->

```agda
    atA' : (c r A : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
         → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
         → A .fst ≡ Lset (c .fst)
         → AtA' c r A → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
Once `A'`{.Agda} is identified with the stage at the index, `bind♯`{.Agda} passes to the data for `x`{.Agda}, which `atX`{.Agda} reads.
<!--zh-->
一旦 `A'`{.Agda} 与下标处的[层]{.term-ref #stage}等同，`bind♯`{.Agda} 就转入 `x`{.Agda} 的数据，由 `atX`{.Agda} 读取。
<!--ja-->
`A'`{.Agda} が添字での段階と同定されれば、`bind♯`{.Agda} が `x`{.Agda} のデータへ進み、それを `atX`{.Agda} が読む。
<!--/-->

```agda
    atA' c r A c∈ cmax hf qA (A' , (hg , hx)) =
      bind♯ hx (atX c r A A' c∈ cmax hf qA qA')
      where
```

<!--en-->
This step is where the hypothesis `ob`{.Agda} is used. The graph clause for `A'`{.Agda} is single-valued by `Lset-only`{.Agda} when the index is an ordinal, so `A'`{.Agda} is the stage at the index.
<!--zh-->
这一步用到假设 `ob`{.Agda}。当下标是序数时，`A'`{.Agda} 的图子句由 `Lset-only`{.Agda} 是单值的，所以 `A'`{.Agda} 就是下标处的[层]{.term-ref #stage}。
<!--ja-->
この段階で仮定 `ob`{.Agda} が使われる。添字が順序数のとき、`A'`{.Agda} のグラフの節は `Lset-only`{.Agda} により一価なので、`A'`{.Agda} は添字での段階である。
<!--/-->

```agda
      qA' : A' .fst ≡ Lset ((lookup b γ) .fst)
      qA' = Lset-only zero (sh4 b) (A' ∷ A ∷ r ∷ c ∷ γ) hg ob
```

<!--en-->
The quantifier for `A`{.Agda} adds the graph clause saying that `A`{.Agda} is the stage at `c`{.Agda}, and a sheaf existential of the data for `A'`{.Agda}.
<!--zh-->
`A`{.Agda} 的量词加上图子句，说 `A`{.Agda} 是 `c`{.Agda} 处的[层]{.term-ref #stage}，以及 `A'`{.Agda} 的数据所构成的层化存在量化。
<!--ja-->
`A`{.Agda} の量化子は、`A`{.Agda} が `c`{.Agda} での段階であると述べるグラフの節と、`A'`{.Agda} のデータの層化存在量化を加える。
<!--/-->

```agda
    AtA : (c r : S) → Type (ℓ-suc ℓ)
    AtA c r = Σ[ A ∶ S ]
      ( ⟨ (A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (suc (suc zero)) ⟩♯
      × ∥ AtA' c r A ∥♯[ ℓ ] )
```

<!--en-->
The helper `atA`{.Agda} reads this quantifier in the same way.
<!--zh-->
辅助函数 `atA`{.Agda} 以同样的方式读取这个量词。
<!--ja-->
補助関数 `atA`{.Agda} は、この量化子を同じ方法で読む。
<!--/-->

```agda
    atA : (c r : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
        → AtA c r → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
After the graph clause identifies `A`{.Agda}, `bind♯`{.Agda} passes to the data for `A'`{.Agda}.
<!--zh-->
图子句确定 `A`{.Agda} 之后，`bind♯`{.Agda} 转入 `A'`{.Agda} 的数据。
<!--ja-->
グラフの節が `A`{.Agda} を確定した後、`bind♯`{.Agda} が `A'`{.Agda} のデータへ進む。
<!--/-->

```agda
    atA c r c∈ cmax hf (A , (hg , hA')) =
      bind♯ hA' (atA' c r A c∈ cmax hf qA)
      where
```

<!--en-->
Since `c`{.Agda} belongs to the index, which is an ordinal, `c`{.Agda} is an ordinal by `mem-ord`{.Agda}, and `Lset-only`{.Agda} identifies `A`{.Agda} with `Lset c`{.Agda}.
<!--zh-->
由于 `c`{.Agda} 属于下标，而下标是序数，由 `mem-ord`{.Agda} 知 `c`{.Agda} 是序数，`Lset-only`{.Agda} 把 `A`{.Agda} 与 `Lset c`{.Agda} 等同起来。
<!--ja-->
`c`{.Agda} は順序数である添字に属するので、`mem-ord`{.Agda} により `c`{.Agda} は順序数であり、`Lset-only`{.Agda} が `A`{.Agda} を `Lset c`{.Agda} と同定する。
<!--/-->

```agda
      qA : A .fst ≡ Lset (c .fst)
      qA = Lset-only zero (suc (suc zero)) (A ∷ r ∷ c ∷ γ) hg
        (mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈)
```

<!--en-->
The quantifier for `r`{.Agda} adds the application clause saying that the pair of `c`{.Agda} and `r`{.Agda} belongs to the approximation, and a sheaf existential of the data for `A`{.Agda}.
<!--zh-->
`r`{.Agda} 的量词加上应用子句，说 `c`{.Agda} 与 `r`{.Agda} 的有序对属于逼近，以及 `A`{.Agda} 的数据所构成的层化存在量化。
<!--ja-->
`r`{.Agda} の量化子は、`c`{.Agda} と `r`{.Agda} の順序対が近似に属すると述べる適用の節と、`A`{.Agda} のデータの層化存在量化を加える。
<!--/-->

```agda
    AtR : (c : S) → Type (ℓ-suc ℓ)
    AtR c = Σ[ r ∶ S ]
      ( ⟨ (r ∷ c ∷ γ) ⊨ appAt (sh2 f) (suc zero) zero ⟩♯ × ∥ AtA c r ∥♯[ ℓ ] )
```

<!--en-->
The helper `atR`{.Agda} reads this quantifier, and `bind♯`{.Agda} passes to the data for `A`{.Agda}.
<!--zh-->
辅助函数 `atR`{.Agda} 读取这个量词，`bind♯`{.Agda} 转入 `A`{.Agda} 的数据。
<!--ja-->
補助関数 `atR`{.Agda} はこの量化子を読み、`bind♯`{.Agda} が `A`{.Agda} のデータへ進む。
<!--/-->

```agda
    atR : (c : S) → c .fst ∈ᵗ (lookup b γ) .fst → MaxOf c
        → AtR c → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atR c c∈ cmax (r , (happ , hA)) = bind♯ hA (atA c r c∈ cmax hf)
```

<!--en-->
The adequacy of `appAt`{.Agda} turns the application clause into the membership `hf`{.Agda} of the pair in the approximation, which is the form `StepOf`{.Agda} uses.
<!--zh-->
`appAt`{.Agda} 的充分性把应用子句化为有序对属于逼近的成员关系 `hf`{.Agda}，这正是 `StepOf`{.Agda} 所用的形式。
<!--ja-->
`appAt`{.Agda} の妥当性は、適用の節を、順序対が近似に属するという所属 `hf`{.Agda} に変える。これは `StepOf`{.Agda} が使う形である。
<!--/-->

```agda
      where
      hf : pr (c .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
      hf = subst ⟨_⟩♯ (appAt-adequate (sh2 f) (suc zero) zero (r ∷ c ∷ γ)) happ
```

<!--en-->
The outermost quantifier chooses `c`{.Agda} with its membership in the index, its maximality, and a sheaf existential of the data for `r`{.Agda}.
<!--zh-->
最外侧的量词选出 `c`{.Agda}，连同它属于下标的证明、它的极大性，以及 `r`{.Agda} 的数据所构成的层化存在量化。
<!--ja-->
最も外側の量化子は `c`{.Agda} を選び、それが添字に属すること、その極大性、そして `r`{.Agda} のデータの層化存在量化を伴う。
<!--/-->

```agda
    AtC : Type (ℓ-suc ℓ)
    AtC = Σ[ c ∶ S ]
      ( c .fst ∈ᵗ (lookup b γ) .fst
      × ( ⟨ (c ∷ γ) ⊨ ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero)) ⟩♯
        × ∥ AtR c ∥♯[ ℓ ] ) )
```

<!--en-->
The maximality clause is interpreted at a lifted universe level, and `lower`{.Agda} turns it into the function `MaxOf c`{.Agda}.
<!--zh-->
极大性子句在被提升的宇宙等级中解释，`lower`{.Agda} 把它化为函数 `MaxOf c`{.Agda}。
<!--ja-->
極大性の節は持ち上げた宇宙レベルで解釈され、`lower`{.Agda} がそれを関数 `MaxOf c`{.Agda} に変える。
<!--/-->

```agda
    atC : AtC → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
    atC (c , (c∈ , (hmax , hr))) = bind♯ hr (atR c c∈ cmax)
      where
      cmax : MaxOf c
      cmax d hd hc = lower (hmax d hd hc)
```

<!--en-->
The two readings look inside the opaque definition of `RelBodyAt`{.Agda}, so they unfold it.
<!--zh-->
两个读取引理要看进 `RelBodyAt`{.Agda} 的不透明定义，所以展开它。
<!--ja-->
二つの読解は `RelBodyAt`{.Agda} の不透明な定義の中を見るので、それを展開する。
<!--/-->

```agda
  opaque
    unfolding RelBodyAt
```

<!--en-->
**Lemma** (`RelBody-out`{.Agda}) If `γ`{.Agda} satisfies `RelBodyAt z b f`{.Agda}, then `StepOf`{.Agda} holds for the entry at `z`{.Agda} under a sheaf existential. The reading does not choose the data of the quantifiers.
<!--zh-->
**引理** (`RelBody-out`{.Agda}) 若 `γ`{.Agda} 满足 `RelBodyAt z b f`{.Agda}，则对 `z`{.Agda} 处的项，在层化存在量化之下 `StepOf`{.Agda} 成立。读取并不选定各个量词的数据。
<!--ja-->
**補題** (`RelBody-out`{.Agda}) `γ`{.Agda} が `RelBodyAt z b f`{.Agda} を満たすなら、`z`{.Agda} の項目について、層化存在量化の下で `StepOf`{.Agda} が成り立つ。読解は各量化子のデータを選ばない。
<!--/-->

```agda
    RelBody-out : ⟨ γ ⊨ RelBodyAt z b f ⟩♯
                → ∥ StepOf b f γ ((lookup z γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The satisfaction is a sheaf existential for the outermost quantifier, and `atC`{.Agda} is the reading of that quantifier.
<!--zh-->
**证明** 这个满足是最外侧量词的层化存在量化，而 `atC`{.Agda} 就是对这个量词的读取。
<!--ja-->
**証明** この充足は最も外側の量化子についての層化存在量化であり、`atC`{.Agda} がその量化子の読解である。
<!--/-->

```agda
    RelBody-out h = bind♯ h atC
```

<!--en-->
**Lemma** (`RelBody-in`{.Agda}) Conversely, an explicit witness of `StepOf`{.Agda} for the entry at `z`{.Agda} gives the satisfaction of `RelBodyAt z b f`{.Agda}.
<!--zh-->
**引理** (`RelBody-in`{.Agda}) 反过来，`z`{.Agda} 处的项的 `StepOf`{.Agda} 的显式见证，给出 `RelBodyAt z b f`{.Agda} 的满足。
<!--ja-->
**補題** (`RelBody-in`{.Agda}) 逆に、`z`{.Agda} の項目についての `StepOf`{.Agda} の明示的な証人は、`RelBodyAt z b f`{.Agda} の充足を与える。
<!--/-->

```agda
    RelBody-in : StepOf b f γ ((lookup z γ) .fst) → ⟨ γ ⊨ RelBodyAt z b f ⟩♯
```

<!--en-->
**Proof** The witness supplies `c`{.Agda}, `r`{.Agda}, `x`{.Agda}, `y`{.Agda} and the facts about them. Each existential of the formula is introduced by `∣_∣♯`{.Agda} with these witnesses and the two stages `A`{.Agda} and `A'`{.Agda}, which the proof constructs. The conjuncts are then proved by the helpers below.
<!--zh-->
**证明** 见证给出 `c`{.Agda}、`r`{.Agda}、`x`{.Agda}、`y`{.Agda} 以及关于它们的事实。公式的每个存在量词都由 `∣_∣♯`{.Agda} 引入，所用的见证是这些元素，以及证明中构造的两个[层]{.term-ref #stage} `A`{.Agda} 与 `A'`{.Agda}。各个合取支再由下面的辅助定义证明。
<!--ja-->
**証明** 証人は `c`{.Agda}、`r`{.Agda}、`x`{.Agda}、`y`{.Agda} とそれらについての事実を与える。論理式の各存在量化子は、これらの証人と、証明の中で構成する二つの段階 `A`{.Agda}、`A'`{.Agda} を用いて `∣_∣♯`{.Agda} で導入される。各連言の項は、以下の補助定義で証明される。
<!--/-->

```agda
    RelBody-in (c , (r , (x , (y , (c∈ , (cmax , (hf , (x∈ , (y∈
               , (qpair , hprec))))))))))
      = ∣ c , (c∈ , (hmax , ∣ r , (happ , ∣ A , (hgA , ∣ A' , (hgA'
        , ∣ x , (x∈ , ∣ y , (y∈ , (hpr , hprec')) ∣♯) ∣♯) ∣♯) ∣♯) ∣♯)) ∣♯
```

<!--en-->
Since `c`{.Agda} belongs to the index, which is an ordinal, `c`{.Agda} is an ordinal.
<!--zh-->
由于 `c`{.Agda} 属于下标，而下标是序数，`c`{.Agda} 是序数。
<!--ja-->
`c`{.Agda} は順序数である添字に属するので、順序数である。
<!--/-->

```agda
      where
      oc : IsOrd (c .fst)
      oc = mem-ord {A = (lookup b γ) .fst} ob (c .fst) c∈
```

<!--en-->
The stage at `c`{.Agda} is packaged as the element `A`{.Agda} of `S`{.Agda}, and the stage at the index as `A'`{.Agda}.
<!--zh-->
`c`{.Agda} 处的[层]{.term-ref #stage}被封装为 `S`{.Agda} 的元素 `A`{.Agda}，下标处的[层]{.term-ref #stage}被封装为 `A'`{.Agda}。
<!--ja-->
`c`{.Agda} での段階は `S`{.Agda} の要素 `A`{.Agda} として、添字での段階は `A'`{.Agda} として包まれる。
<!--/-->

```agda
      A : S
      A = LsetS (c .fst) oc

      A' : S
      A' = LsetS ((lookup b γ) .fst) ob
```

<!--en-->
Maximality is the function `cmax`{.Agda} of `StepOf`{.Agda}, lifted to the universe level of the formula by `lift`{.Agda}.
<!--zh-->
极大性是 `StepOf`{.Agda} 的函数 `cmax`{.Agda}，由 `lift`{.Agda} 提升到公式所在的宇宙等级。
<!--ja-->
極大性は `StepOf`{.Agda} の関数 `cmax`{.Agda} であり、`lift`{.Agda} で論理式の宇宙レベルに持ち上げられる。
<!--/-->

```agda
      hmax : ⟨ (c ∷ γ) ⊨ ∀̇∈ (var (suc b)) (¬̇ (var (suc zero) ∈̇ var zero)) ⟩♯
      hmax d hd hc = lift (cmax d hd hc)
```

<!--en-->
The membership of the pair in the approximation becomes the application clause by the adequacy of `appAt`{.Agda}, read backwards.
<!--zh-->
有序对属于逼近的成员关系，经 `appAt`{.Agda} 的充分性的逆向使用，变成应用子句。
<!--ja-->
順序対が近似に属するという所属は、`appAt`{.Agda} の妥当性を逆向きに使って、適用の節になる。
<!--/-->

```agda
      happ : ⟨ (r ∷ c ∷ γ) ⊨ appAt (sh2 f) (suc zero) zero ⟩♯
      happ = subst ⟨_⟩♯
        (sym (appAt-adequate (sh2 f) (suc zero) zero (r ∷ c ∷ γ))) hf
```

<!--en-->
The stage graph clauses for `A`{.Agda} and `A'`{.Agda} hold because the graph formula describes `Lset`{.Agda} at an ordinal, by `Lset-defines`{.Agda}. The ordinal for `A`{.Agda} is `c`{.Agda}, and for `A'`{.Agda} it is the index, by the hypothesis `ob`{.Agda}.
<!--zh-->
`A`{.Agda} 与 `A'`{.Agda} 的[层]{.term-ref #stage}图子句成立，因为图公式在序数处描述 `Lset`{.Agda}，这由 `Lset-defines`{.Agda} 给出。`A`{.Agda} 所用的序数是 `c`{.Agda}，`A'`{.Agda} 所用的是下标，后者由假设 `ob`{.Agda} 得到。
<!--ja-->
`A`{.Agda} と `A'`{.Agda} の段階のグラフの節が成り立つのは、グラフ論理式が順序数での `Lset`{.Agda} を記述するからであり、これは `Lset-defines`{.Agda} による。`A`{.Agda} では順序数は `c`{.Agda}、`A'`{.Agda} では添字であり、後者は仮定 `ob`{.Agda} による。
<!--/-->

```agda
      hgA : ⟨ (A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (suc (suc zero)) ⟩♯
      hgA = Lset-defines zero (suc (suc zero)) (A ∷ r ∷ c ∷ γ) oc refl
```

<!--en-->
The clause for `A'`{.Agda} is the same, with the index in place of `c`{.Agda} and the hypothesis `ob`{.Agda} in place of the ordinality of `c`{.Agda}.
<!--zh-->
`A'`{.Agda} 的子句相同，只是用下标代替 `c`{.Agda}，用假设 `ob`{.Agda} 代替 `c`{.Agda} 是序数这一事实。
<!--ja-->
`A'`{.Agda} の節も同じで、`c`{.Agda} の代わりに添字を、`c`{.Agda} が順序数であることの代わりに仮定 `ob`{.Agda} を用いる。
<!--/-->

```agda
      hgA' : ⟨ (A' ∷ A ∷ r ∷ c ∷ γ) ⊨ LsetGraphAt zero (sh4 b) ⟩♯
      hgA' = Lset-defines zero (sh4 b) (A' ∷ A ∷ r ∷ c ∷ γ) ob refl
```

<!--en-->
The pair equation of `StepOf`{.Agda} becomes the pair clause by the adequacy of `prAtL`{.Agda}, read backwards.
<!--zh-->
`StepOf`{.Agda} 中的有序对等式，经 `prAtL`{.Agda} 的充分性的逆向使用，变成有序对子句。
<!--ja-->
`StepOf`{.Agda} の順序対の等式は、`prAtL`{.Agda} の妥当性を逆向きに使って、順序対の節になる。
<!--/-->

```agda
      hpr : ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ) ⊨ prAtL (sh6 z) (suc zero) zero ⟩♯
      hpr = subst ⟨_⟩♯
        (sym (prAtL-adequate (sh6 z) (suc zero) zero
          (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ))) qpair
```

<!--en-->
The comparison is converted by the same instance of `Precedes`{.Agda} with `Held r`{.Agda} as in the reading.
<!--zh-->
比较由与读取时相同的、取 `Held r`{.Agda} 的 `Precedes`{.Agda} 实例转换。
<!--ja-->
比較は、読解のときと同じ、`Held r`{.Agda} をとる `Precedes`{.Agda} の具体化で変換される。
<!--/-->

```agda
      module P = Precedes (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                          (suc zero) zero (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
                          (Held r) (λ _ _ p → p) (λ _ _ p → p)
```

<!--en-->
Now `PrecedesAt-in`{.Agda} turns the comparison of `StepOf`{.Agda} into the satisfaction of `PrecedesAt`{.Agda}, which completes the last clause of the formula.
<!--zh-->
`PrecedesAt-in`{.Agda} 把 `StepOf`{.Agda} 中的比较变成 `PrecedesAt`{.Agda} 的满足，这就完成了公式的最后一个子句。
<!--ja-->
`PrecedesAt-in`{.Agda} は、`StepOf`{.Agda} の比較を `PrecedesAt`{.Agda} の充足に変え、論理式の最後の節を完成させる。
<!--/-->

```agda
      hprec' : ⟨ (y ∷ x ∷ A' ∷ A ∷ r ∷ c ∷ γ)
               ⊨ PrecedesAt (suc (suc (suc (suc zero)))) (suc (suc (suc zero)))
                            (suc zero) zero ⟩♯
      hprec' = P.PrecedesAt-in hprec
```

</div>
</details>

<!--en-->
**Definition** (`RelStepAt`{.Agda}) The body classifies one candidate pair. A relation collects all of them, so the next formula describes a set by its members, with `extAt`{.Agda}: `RelStepAt v b f`{.Agda} says that the set at `v`{.Agda} has exactly the members that satisfy `RelBodyAt`{.Agda}, with the candidate as the new variable. The positions `b`{.Agda} and `f`{.Agda} move under that binder.
<!--zh-->
**定义** (`RelStepAt`{.Agda}) 主体对一个候选有序对分类。一个关系收集所有这样的有序对，所以下一条公式用 `extAt`{.Agda} 按元素描述一个集合：`RelStepAt v b f`{.Agda} 说 `v`{.Agda} 处的集合恰以满足 `RelBodyAt`{.Agda} 的元素为元素，候选条目是新的变元。位置 `b`{.Agda} 与 `f`{.Agda} 在这个约束子之下后移。
<!--ja-->
**定義** (`RelStepAt`{.Agda}) 本体は一つの候補の順序対を分類する。関係はそれらすべてを集めるので、次の論理式は `extAt`{.Agda} で集合をその要素によって記述する。`RelStepAt v b f`{.Agda} は、`v`{.Agda} の集合が `RelBodyAt`{.Agda} を満たす要素をちょうど要素とすることを述べ、候補は新しい変数である。位置 `b`{.Agda} と `f`{.Agda} はその束縛子の下で移る。
<!--/-->

```agda
opaque
  RelStepAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  RelStepAt v b f = extAt v (RelBodyAt zero (suc b) (suc f))
```

<!--en-->
The readings of `RelStepAt`{.Agda} translate the two inclusions of the description into statements about `StepOf`{.Agda}. They use the same positions, environment and hypothesis `ob`{.Agda} as before.
<!--zh-->
`RelStepAt`{.Agda} 的读取引理把描述中的两个包含关系翻译成关于 `StepOf`{.Agda} 的陈述。它们使用与前面相同的位置、环境和假设 `ob`{.Agda}。
<!--ja-->
`RelStepAt`{.Agda} の読解は、記述の二つの包含を `StepOf`{.Agda} についての主張に翻訳する。それらは前と同じ位置、環境、仮定 `ob`{.Agda} を使う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n)
         (ob : IsOrd ((lookup b γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Both directions unfold the opaque definition of `RelStepAt`{.Agda}.
<!--zh-->
两个方向都展开 `RelStepAt`{.Agda} 的不透明定义。
<!--ja-->
どちらの方向も `RelStepAt`{.Agda} の不透明な定義を展開する。
<!--/-->

```agda
  opaque
    unfolding RelStepAt
```

<!--en-->
**Lemma** (`RelStep-out`{.Agda}) A member `w`{.Agda} of the set at `v`{.Agda} satisfies the body, so `RelBody-out`{.Agda} gives `StepOf`{.Agda} under a sheaf existential.
<!--zh-->
**引理** (`RelStep-out`{.Agda}) `v`{.Agda} 处集合的元素 `w`{.Agda} 满足主体，所以 `RelBody-out`{.Agda} 在层化存在量化之下给出 `StepOf`{.Agda}。
<!--ja-->
**補題** (`RelStep-out`{.Agda}) `v`{.Agda} の集合の要素 `w`{.Agda} は本体を満たすので、`RelBody-out`{.Agda} が層化存在量化の下で `StepOf`{.Agda} を与える。
<!--/-->

```agda
    RelStep-out : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (w : S)
                → w .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ]
    RelStep-out h w hw = RelBody-out zero (suc b) (suc f) (w ∷ γ) ob
      (extAt-out v (RelBodyAt zero (suc b) (suc f)) γ h w hw)
```

<!--en-->
**Lemma** (`RelStep-back`{.Agda}) Conversely, an explicit witness of `StepOf`{.Agda} for `w`{.Agda} satisfies the body by `RelBody-in`{.Agda}, so `w`{.Agda} is a member of the set at `v`{.Agda}.
<!--zh-->
**引理** (`RelStep-back`{.Agda}) 反过来，`w`{.Agda} 的 `StepOf`{.Agda} 的显式见证由 `RelBody-in`{.Agda} 满足主体，所以 `w`{.Agda} 是 `v`{.Agda} 处集合的元素。
<!--ja-->
**補題** (`RelStep-back`{.Agda}) 逆に、`w`{.Agda} についての `StepOf`{.Agda} の明示的な証人は、`RelBody-in`{.Agda} により本体を満たすので、`w`{.Agda} は `v`{.Agda} の集合の要素である。
<!--/-->

```agda
    RelStep-back : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (w : S) → StepOf b f γ (w .fst)
                 → w .fst ∈ᵗ (lookup v γ) .fst
    RelStep-back h w s = extAt-in v (RelBodyAt zero (suc b) (suc f)) γ h w
      (RelBody-in zero (suc b) (suc f) (w ∷ γ) ob s)
```

<!--en-->
**Lemma** (`RelStep-in`{.Agda}) To prove `RelStepAt`{.Agda}, it suffices to give a sheaf existential of a step for every member of the proposed set, and a membership proof for every explicit step.
<!--zh-->
**引理** (`RelStep-in`{.Agda}) 要证明 `RelStepAt`{.Agda}，只需对所设集合的每个元素给出步的层化存在量化，并对每个显式的步给出成员关系的证明。
<!--ja-->
**補題** (`RelStep-in`{.Agda}) `RelStepAt`{.Agda} を証明するには、想定する集合の各要素について一段階の層化存在量化を与え、各明示的な一段階について所属の証明を与えれば足りる。
<!--/-->

```agda
    RelStep-in : ((w : S) → w .fst ∈ᵗ (lookup v γ) .fst
                  → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ])
               → ((w : S) → StepOf b f γ (w .fst)
                  → w .fst ∈ᵗ (lookup v γ) .fst)
               → ⟨ γ ⊨ RelStepAt v b f ⟩♯
```

<!--en-->
**Proof** These are the two inclusions of the description, passed to `extAt-in-both`{.Agda}. In the first, the goal is null, so `recΩ`{.Agda} opens the given sheaf existential and `RelBody-in`{.Agda} converts each step.
<!--zh-->
**证明** 这就是描述的两个包含关系，交给 `extAt-in-both`{.Agda}。在第一个中，目标是零化的，所以 `recΩ`{.Agda} 打开所给的层化存在量化，`RelBody-in`{.Agda} 转换每一个步。
<!--ja-->
**証明** これは記述の二つの包含であり、`extAt-in-both`{.Agda} に渡される。第一の包含では、ゴールが零化命題なので、`recΩ`{.Agda} が与えられた層化存在量化を開き、`RelBody-in`{.Agda} が各段階を変換する。
<!--/-->

```agda
    RelStep-in into back = extAt-in-both v (RelBodyAt zero (suc b) (suc f)) γ
      (λ w hw → recΩ ((w ∷ γ) ⊨ RelBodyAt zero (suc b) (suc f))
        (RelBody-in zero (suc b) (suc f) (w ∷ γ) ob) (into w hw))
```

<!--en-->
In the second, `RelBody-out`{.Agda} gives a sheaf existential of a step, which `recΩ`{.Agda} opens into the membership, and the hypothesis on explicit steps finishes.
<!--zh-->
在第二个中，`RelBody-out`{.Agda} 给出步的层化存在量化，`recΩ`{.Agda} 把它打开成成员关系，关于显式步的假设完成证明。
<!--ja-->
第二の包含では、`RelBody-out`{.Agda} が一段階の層化存在量化を与え、`recΩ`{.Agda} がそれを所属へと開き、明示的な一段階についての仮定が終わらせる。
<!--/-->

```agda
      (λ w h → recΩ (w .fst ∈ (lookup v γ) .fst) (back w)
        (RelBody-out zero (suc b) (suc f) (w ∷ γ) ob h))
```

</div>
</details>

<!--en-->
## The approximation and its graph

The module `RecShape`{.Agda} describes a recursion for an arbitrary step formula, and we instantiate it with `RelStepAt`{.Agda}. An approximation on a set `a`{.Agda} is a set of ordered pairs that is defined exactly on the members of `a`{.Agda}, such that every value `z`{.Agda} it records at an argument `c`{.Agda} is the step at `c`{.Agda} computed from the approximation itself (`ApproxAt`{.Agda}). The graph says that a set is the step at an index `b`{.Agda} computed from some approximation on `b`{.Agda} (`GraphAt`{.Agda}), and the pair graph says the same of an ordered pair of an argument with its value (`PairGraphAt`{.Agda}). The formulas so far describe the shape of the recursion without identifying its values. The rest of the chapter proves that a table of this shape records exactly the sets `relAt m`{.Agda}.
<!--zh-->
## 逼近及其图

模块 `RecShape`{.Agda} 对任意的步公式描述一个递归，我们用 `RelStepAt`{.Agda} 实例化它。集合 `a`{.Agda} 上的逼近是这样一个有序对的集合：它恰好在 `a`{.Agda} 的元素上有定义，并且它在参数 `c`{.Agda} 处记录的每个取值 `z`{.Agda}，都是由逼近自身算出的 `c`{.Agda} 处的步 (`ApproxAt`{.Agda})。图说的是：一个集合是下标 `b`{.Agda} 处的步，它由 `b`{.Agda} 上的某个逼近算出 (`GraphAt`{.Agda})；对子图说的是参数与取值的有序对满足同样的条件 (`PairGraphAt`{.Agda})。到目前为止的公式只描述了递归的形状，还没有确定它的取值。本章其余部分证明，这种形状的表恰好记录集合 `relAt m`{.Agda}。
<!--ja-->
## 近似とそのグラフ

モジュール `RecShape`{.Agda} は任意の一段階の論理式について再帰を記述し、これを `RelStepAt`{.Agda} で具体化する。集合 `a`{.Agda} 上の近似とは、`a`{.Agda} の要素でちょうど定義された順序対の集合で、引数 `c`{.Agda} で記録する各値 `z`{.Agda} が、近似自身から計算される `c`{.Agda} での一段階であるものである (`ApproxAt`{.Agda})。グラフは、集合が添字 `b`{.Agda} での一段階であり、それが `b`{.Agda} 上のある近似から計算されることを述べる (`GraphAt`{.Agda})。対のグラフは、引数とその値の順序対について同じことを述べる (`PairGraphAt`{.Agda})。ここまでの論理式は再帰の形を記述しただけで、その値を同定してはいない。本章の残りは、この形の表がちょうど集合 `relAt m`{.Agda} を記録することの証明に当てられる。
<!--/-->

<!--en-->
We name the instance `A`{.Agda}.
<!--zh-->
我们把这个实例命名为 `A`{.Agda}。
<!--ja-->
この具体化を `A`{.Agda} と名づける。
<!--/-->

```agda
module A = RecShape RelStepAt
```

<!--en-->
From the instance we use the approximation formula `ApproxAt`{.Agda} with its readings. A value is recorded for every member of the domain (`ApproxAt-value`{.Agda}), under a sheaf existential. A recorded entry satisfies the step (`ApproxAt-step`{.Agda}), and the converse (`ApproxAt-in`{.Agda}) builds the approximation formula. The host-level data of a graph and of a pair graph are `GraphOf`{.Agda} and `PairOf`{.Agda}.
<!--zh-->
从这个实例中我们用到逼近公式 `ApproxAt`{.Agda} 及其读取引理。定义域的每个元素都有一个被记录的取值 (`ApproxAt-value`{.Agda})，它处于层化存在量化之下。被记录的表项满足步 (`ApproxAt-step`{.Agda})，反过来 `ApproxAt-in`{.Agda} 构造逼近公式。图与对子图在元理论一侧的数据是 `GraphOf`{.Agda} 与 `PairOf`{.Agda}。
<!--ja-->
この具体化から、近似の論理式 `ApproxAt`{.Agda} とその読解を使う。定義域の各要素には記録された値があり (`ApproxAt-value`{.Agda})、それは層化存在量化の下にある。記録された項目は一段階を満たし (`ApproxAt-step`{.Agda})、逆に `ApproxAt-in`{.Agda} は近似の論理式を構成する。グラフと対のグラフのメタ理論側のデータは `GraphOf`{.Agda} と `PairOf`{.Agda} である。
<!--/-->

```agda
open A using ( ApproxAt; ApproxAt-value; ApproxAt-step
             ; ApproxAt-in; GraphOf; PairOf )
```

<!--en-->
The graph, its two readings and the pair graph are renamed with the prefix *Rel*, because they describe the family of relations of this chapter.
<!--zh-->
图、它的两个读取引理和对子图都加上前缀 *Rel* 改名，因为它们描述的是本章的关系族。
<!--ja-->
グラフ、その二つの読解、対のグラフは、本章の関係の族を記述するので、名前に接頭辞 *Rel* を付けて改名する。
<!--/-->

```agda
     renaming ( GraphAt to RelGraphAt; Graph-in to RelGraph-in
              ; Graph-out to RelGraph-out; PairGraphAt to PairRelGraphAt
              ; PairGraph-in to PairRelGraph-in
              ; PairGraph-out to PairRelGraph-out )
```

<!--en-->
## The step computes the relation

The formula of a step is correct when the table it reads is correct. A table `g`{.Agda} is correct below `k`{.Agda} when, for every `m < k`{.Agda}, every value recorded at the numeral `# m`{.Agda} is the set `relAt m`{.Agda} (`Values`{.Agda}), and it is complete below `k`{.Agda} when it contains the pair of `# m`{.Agda} and `relAt m`{.Agda} for every `m < k`{.Agda} (`Entries`{.Agda}). Under these two hypotheses we show that a set satisfies the step at the numeral `# k`{.Agda} exactly when it is `relAt k`{.Agda}. The greatest member of `# k`{.Agda} is the predecessor `# m`{.Agda}, the stage at it is `finiteStage m`{.Agda}, and the relation recorded at it is `relAt m`{.Agda}, so the step is the recursive clause of `relAt`{.Agda}.
<!--zh-->
## 这一步算出的就是关系

一步的公式在它所读取的表正确时是正确的。表 `g`{.Agda} 在 `k`{.Agda} 之下是正确的，指对每个 `m < k`{.Agda}，在数码 `# m`{.Agda} 处记录的每个取值都是集合 `relAt m`{.Agda} (`Values`{.Agda})；它在 `k`{.Agda} 之下是完全的，指对每个 `m < k`{.Agda}，它都含有 `# m`{.Agda} 与 `relAt m`{.Agda} 的有序对 (`Entries`{.Agda})。在这两个假设下我们证明，一个集合在数码 `# k`{.Agda} 处满足这一步，当且仅当它就是 `relAt k`{.Agda}。`# k`{.Agda} 的最大元素是前驱 `# m`{.Agda}，那里的[层]{.term-ref #stage}是 `finiteStage m`{.Agda}，那里记录的关系是 `relAt m`{.Agda}，所以这一步就是 `relAt`{.Agda} 的递归子句。
<!--ja-->
## 一段階が関係を計算する

一段階の論理式は、それが読む表が正しいときに正しい。表 `g`{.Agda} が `k`{.Agda} の下で正しいとは、各 `m < k`{.Agda} について、数項 `# m`{.Agda} で記録された値がすべて集合 `relAt m`{.Agda} であることをいう (`Values`{.Agda})。`k`{.Agda} の下で完全であるとは、各 `m < k`{.Agda} について `# m`{.Agda} と `relAt m`{.Agda} の順序対を含むことをいう (`Entries`{.Agda})。この二つの仮定の下で、集合が数項 `# k`{.Agda} での一段階を満たすのは、それがちょうど `relAt k`{.Agda} であるときであることを示す。`# k`{.Agda} の最大の要素は前者 `# m`{.Agda} であり、そこでの段階は `finiteStage m`{.Agda}、そこで記録される関係は `relAt m`{.Agda} なので、この一段階は `relAt`{.Agda} の再帰的な節である。
<!--/-->

<!--en-->
**Definition** (`Values`{.Agda}) The predicate `Values g k`{.Agda} states that the table is correct below `k`{.Agda}. It quantifies over every value `w`{.Agda} recorded at `# m`{.Agda}, so it says what is recorded without choosing a value.
<!--zh-->
**定义** (`Values`{.Agda}) 谓词 `Values g k`{.Agda} 陈述表在 `k`{.Agda} 之下是正确的。它对 `# m`{.Agda} 处记录的每个取值 `w`{.Agda} 量化，所以说明了所记录的是什么，而没有选定某个取值。
<!--ja-->
**定義** (`Values`{.Agda}) 述語 `Values g k`{.Agda} は、表が `k`{.Agda} の下で正しいことを述べる。それは `# m`{.Agda} で記録された各値 `w`{.Agda} について量化するので、値を選ぶことなく、記録されたものが何かを述べる。
<!--/-->

```agda
Values : S → ℕ → Type (ℓ-suc ℓ)
Values g k = (m : ℕ) → m < k → (w : S)
           → pr (# m) (w .fst) ∈ᵗ g .fst → w .fst ≡ (relAt m) .fst
```

<!--en-->
**Definition** (`Entries`{.Agda}) The predicate `Entries g k`{.Agda} states that the table is complete below `k`{.Agda}: it contains the standard pair of `# m`{.Agda} and `relAt m`{.Agda}.
<!--zh-->
**定义** (`Entries`{.Agda}) 谓词 `Entries g k`{.Agda} 陈述表在 `k`{.Agda} 之下是完全的：它含有 `# m`{.Agda} 与 `relAt m`{.Agda} 的标准有序对。
<!--ja-->
**定義** (`Entries`{.Agda}) 述語 `Entries g k`{.Agda} は、表が `k`{.Agda} の下で完全であることを述べる。表は `# m`{.Agda} と `relAt m`{.Agda} の標準的な順序対を含む。
<!--/-->

```agda
Entries : S → ℕ → Type (ℓ-suc ℓ)
Entries g k = (m : ℕ) → m < k → pr (# m) ((relAt m) .fst) ∈ᵗ g .fst
```

<!--en-->
**Lemma** (`before-suc`{.Agda}) A comparison `before k x y`{.Agda} forces `k`{.Agda} to be a successor. At zero the relation is false, and at `suc m`{.Agda} the predecessor is `m`{.Agda}.
<!--zh-->
**引理** (`before-suc`{.Agda}) 比较 `before k x y`{.Agda} 迫使 `k`{.Agda} 是后继。在零处这个关系为假，在 `suc m`{.Agda} 处前驱是 `m`{.Agda}。
<!--ja-->
**補題** (`before-suc`{.Agda}) 比較 `before k x y`{.Agda} は `k`{.Agda} が後者であることを強いる。ゼロでは関係は偽であり、`suc m`{.Agda} では前者は `m`{.Agda} である。
<!--/-->

```agda
before-suc : (k : ℕ) (x y : V♯) → ⟨ before k x y ⟩ → Σ[ m ∶ ℕ ] (k ≡ suc m)
```

<!--en-->
**Proof** At zero the hypothesis is falsity, and `⊥*-rec`{.Agda} finishes. At `suc m`{.Agda} the answer is `m`{.Agda} with `refl`{.Agda}.
<!--zh-->
**证明** 在零处，假设是假，`⊥*-rec`{.Agda} 完成证明。在 `suc m`{.Agda} 处，答案是 `m`{.Agda} 和 `refl`{.Agda}。
<!--ja-->
**証明** ゼロでは仮定が偽であり、`⊥*-rec`{.Agda} が終わらせる。`suc m`{.Agda} では答えは `m`{.Agda} と `refl`{.Agda} である。
<!--/-->

```agda
before-suc 0    x y h = ⊥*-rec h
before-suc (suc m) x y h = m , refl
```

<!--en-->
The next lemmas compare the step with `relAt k`{.Agda}. We fix the positions `v`{.Agda}, `b`{.Agda} and `f`{.Agda}, an environment `γ`{.Agda}, and an index `k`{.Agda} with an equation `qb`{.Agda} saying that the entry at `b`{.Agda} is the numeral `# k`{.Agda}. The entry at `f`{.Agda} is a table that is correct and complete below `k`{.Agda}.
<!--zh-->
下面的引理把这一步与 `relAt k`{.Agda} 比较。我们固定位置 `v`{.Agda}、`b`{.Agda} 与 `f`{.Agda}，一个环境 `γ`{.Agda}，以及一个下标 `k`{.Agda}，并用等式 `qb`{.Agda} 说明 `b`{.Agda} 处的项是数码 `# k`{.Agda}。`f`{.Agda} 处的项是在 `k`{.Agda} 之下既正确又完全的表。
<!--ja-->
次の補題は、一段階を `relAt k`{.Agda} と比べる。位置 `v`{.Agda}、`b`{.Agda}、`f`{.Agda}、環境 `γ`{.Agda}、添字 `k`{.Agda} を固定し、`b`{.Agda} の項目が数項 `# k`{.Agda} であることを等式 `qb`{.Agda} で述べる。`f`{.Agda} の項目は、`k`{.Agda} の下で正しくかつ完全な表である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b f : Fin n) (γ : Vec S n) (k : ℕ)
         (qb : (lookup b γ) .fst ≡ # k)
         (vals : Values (lookup f γ) k) (ents : Entries (lookup f γ) k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The numeral `# k`{.Agda} is an ordinal, so by `qb`{.Agda} the entry at `b`{.Agda} is, and the readings of the step apply.
<!--zh-->
数码 `# k`{.Agda} 是序数，所以由 `qb`{.Agda}，`b`{.Agda} 处的项也是序数，步的读取引理便可使用。
<!--ja-->
数項 `# k`{.Agda} は順序数なので、`qb`{.Agda} により `b`{.Agda} の項目も順序数であり、一段階の読解が使える。
<!--/-->

```agda
  private
    ob : IsOrd ((lookup b γ) .fst)
    ob = subst IsOrd (sym qb) (numeral-ord k)
```

<!--en-->
**Lemma** (`into`{.Agda}) An explicit step for `x`{.Agda} puts `x`{.Agda} into `relAt k`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) `x`{.Agda} 的显式步把 `x`{.Agda} 放进 `relAt k`{.Agda}。
<!--ja-->
**補題** (`into`{.Agda}) `x`{.Agda} についての明示的な一段階は、`x`{.Agda} を `relAt k`{.Agda} に入れる。
<!--/-->

```agda
    into : (x : V♯) → StepOf b f γ x → x ∈ᵗ (relAt k) .fst
```

<!--en-->
**Proof** The step provides a maximal member `c`{.Agda} of the index, which by `qb`{.Agda} belongs to `# k`{.Agda}. Elimination of numeral membership (`∈#-elim`{.Agda}) gives, under a sheaf existential, a number `m < k`{.Agda} with `c`{.Agda} equal to `# m`{.Agda}. The goal is a membership, hence null, so `recΩ`{.Agda} opens it.
<!--zh-->
**证明** 这一步提供下标的一个极大元素 `c`{.Agda}，由 `qb`{.Agda} 它属于 `# k`{.Agda}。数码成员关系的消去 (`∈#-elim`{.Agda}) 在层化存在量化之下给出数 `m < k`{.Agda}，使 `c`{.Agda} 等于 `# m`{.Agda}。目标是一个成员关系，因而是零化的，所以 `recΩ`{.Agda} 可以打开它。
<!--ja-->
**証明** この一段階は添字の極大要素 `c`{.Agda} を与え、`qb`{.Agda} によりそれは `# k`{.Agda} に属する。数項の所属の除去 (`∈#-elim`{.Agda}) が、層化存在量化の下で、`c`{.Agda} が `# m`{.Agda} に等しいような数 `m < k`{.Agda} を与える。ゴールは所属であり零化命題なので、`recΩ`{.Agda} がそれを開く。
<!--/-->

```agda
    into x (c , (r , (xx , (yy , (c∈ , (cmax , (hf , (xx∈ , (yy∈
           , (qx , hprec)))))))))) =
      recΩ (x ∈ (relAt k) .fst) atC
        (∈#-elim k (c .fst) (subst (λ t → c .fst ∈ᵗ t) qb c∈))
      where
```

<!--en-->
For such an `m`{.Agda}, membership in `relAt k`{.Agda} is proved by `relAt-in`{.Agda}. It needs the endpoints in `finiteStage k`{.Agda}, the equation for the pair, which the step supplies, and the comparison `before k`{.Agda}. For the last, we first show that `k`{.Agda} is `suc m`{.Agda}.
<!--zh-->
对这样的 `m`{.Agda}，属于 `relAt k`{.Agda} 由 `relAt-in`{.Agda} 证明。它需要属于 `finiteStage k`{.Agda} 的端点、有序对的等式 (由这一步提供)，以及比较 `before k`{.Agda}。为了得到最后一项，我们先证明 `k`{.Agda} 是 `suc m`{.Agda}。
<!--ja-->
このような `m`{.Agda} について、`relAt k`{.Agda} への所属は `relAt-in`{.Agda} で証明される。それには、`finiteStage k`{.Agda} に属する端点、順序対の等式 (一段階が与える)、そして比較 `before k`{.Agda} が必要である。最後のものを得るために、まず `k`{.Agda} が `suc m`{.Agda} であることを示す。
<!--/-->

```agda
      atC : Σ[ m ∶ ℕ ] ((m < k) × (c .fst ≡ # m)) → x ∈ᵗ (relAt k) .fst
      atC (m , (hm , qc)) = relAt-in k x
        (xx , (yy , (xxk , (yyk , (qx , below)))))
        where
```

<!--en-->
The member `c = # m`{.Agda} is maximal in `# k`{.Agda}, so `k`{.Agda} is `suc m`{.Agda}. The trichotomy compares `suc m`{.Agda} with `k`{.Agda}, and two of the three outcomes are contradictory.
<!--zh-->
元素 `c = # m`{.Agda} 在 `# k`{.Agda} 中是极大的，所以 `k`{.Agda} 是 `suc m`{.Agda}。三分律比较 `suc m`{.Agda} 与 `k`{.Agda}，三种结果中有两种导致矛盾。
<!--ja-->
要素 `c = # m`{.Agda} は `# k`{.Agda} の中で極大なので、`k`{.Agda} は `suc m`{.Agda} である。三分律が `suc m`{.Agda} と `k`{.Agda} を比べ、三つの結果のうち二つは矛盾する。
<!--/-->

```agda
        ksuc : k ≡ suc m
        ksuc = decide (suc m ≟ k)
          where
          decide : NatOrder.Trichotomy (suc m) k → k ≡ suc m
```

<!--en-->
If `suc m < k`{.Agda}, then `# (suc m)`{.Agda} belongs to `# k`{.Agda}, by monotonicity of numerals (`#mono`{.Agda}), and `c = # m`{.Agda} belongs to `# (suc m)`{.Agda}. This gives a member of the index above `c`{.Agda}, which contradicts the maximality `cmax`{.Agda}. The argument has two memberships to supply.
<!--zh-->
若 `suc m < k`{.Agda}，则由数码的单调性 (`#mono`{.Agda})，`# (suc m)`{.Agda} 属于 `# k`{.Agda}，而 `c = # m`{.Agda} 属于 `# (suc m)`{.Agda}。这给出下标中高于 `c`{.Agda} 的一个元素，与极大性 `cmax`{.Agda} 矛盾。论证需要提供两个成员关系。
<!--ja-->
`suc m < k`{.Agda} なら、数項の単調性 (`#mono`{.Agda}) により `# (suc m)`{.Agda} は `# k`{.Agda} に属し、`c = # m`{.Agda} は `# (suc m)`{.Agda} に属する。これは添字の中に `c`{.Agda} より上の要素があることを意味し、極大性 `cmax`{.Agda} に矛盾する。議論には二つの所属を与える必要がある。
<!--/-->

```agda
          decide (NatOrder.lt hlt) = ⊥₀-rec
            (cmax (numS (suc m))
```

<!--en-->
First, `# (suc m)`{.Agda} belongs to the index.
<!--zh-->
首先，`# (suc m)`{.Agda} 属于下标。
<!--ja-->
第一に、`# (suc m)`{.Agda} は添字に属する。
<!--/-->

```agda
              (subst (λ t → (numS (suc m)) .fst ∈ᵗ t) (sym qb)
                (subst (λ t → t ∈ᵗ # k) (sym (numS-fst (suc m)))
                  (#mono (suc m) k hlt)))
```

<!--en-->
Second, `c`{.Agda} belongs to `# (suc m)`{.Agda}, because `c`{.Agda} is `# m`{.Agda}.
<!--zh-->
其次，`c`{.Agda} 属于 `# (suc m)`{.Agda}，因为 `c`{.Agda} 就是 `# m`{.Agda}。
<!--ja-->
第二に、`c`{.Agda} は `# (suc m)`{.Agda} に属する。`c`{.Agda} が `# m`{.Agda} だからである。
<!--/-->

```agda
              (subst (λ t → c .fst ∈ᵗ t) (sym (numS-fst (suc m)))
                (subst (λ t → t ∈ᵗ # (suc m)) (sym qc)
                  (#mono m (suc m) NatOrder.≤-refl))))
```

<!--en-->
If the two are equal, then reversing the equation gives what we want.
<!--zh-->
若两者相等，把等式反过来就是所要的结果。
<!--ja-->
二つが等しければ、等式を逆にしたものが求めるものである。
<!--/-->

```agda
          decide (NatOrder.eq e) = sym e
```

<!--en-->
If `k < suc m`{.Agda}, then removing the successor gives `k ≤ m`{.Agda}, which is impossible together with `m < k`{.Agda} by asymmetry.
<!--zh-->
若 `k < suc m`{.Agda}，去掉后继得 `k ≤ m`{.Agda}，它与 `m < k`{.Agda} 由非对称性不能并存。
<!--ja-->
`k < suc m`{.Agda} なら、後者を外して `k ≤ m`{.Agda} が得られ、これは非対称性により `m < k`{.Agda} と両立しない。
<!--/-->

```agda
          decide (NatOrder.gt hgt) = ⊥₀-rec (<-asym hm (pred-≤-pred hgt))
```

<!--en-->
The endpoints lie in the stage at the index, which by `qb`{.Agda} is `Lset (# k)`{.Agda}, that is, `finiteStage k`{.Agda}.
<!--zh-->
端点属于下标处的[层]{.term-ref #stage}，由 `qb`{.Agda} 它是 `Lset (# k)`{.Agda}，即 `finiteStage k`{.Agda}。
<!--ja-->
端点は添字での段階に属し、これは `qb`{.Agda} により `Lset (# k)`{.Agda}、すなわち `finiteStage k`{.Agda} である。
<!--/-->

```agda
        xxk : xx .fst ∈ᵗ finiteStage k
        xxk = subst (λ t → xx .fst ∈ᵗ Lset t) qb xx∈

        yyk : yy .fst ∈ᵗ finiteStage k
        yyk = subst (λ t → yy .fst ∈ᵗ Lset t) qb yy∈
```

<!--en-->
The relation `r`{.Agda} that the table records at `c = # m`{.Agda} is `relAt m`{.Agda}, by correctness of the table.
<!--zh-->
表在 `c = # m`{.Agda} 处记录的关系 `r`{.Agda} 是 `relAt m`{.Agda}，这由表的正确性得到。
<!--ja-->
表が `c = # m`{.Agda} で記録する関係 `r`{.Agda} は、表の正しさにより `relAt m`{.Agda} である。
<!--/-->

```agda
        rval : r .fst ≡ (relAt m) .fst
        rval = vals m hm r
          (subst (λ t → pr t (r .fst) ∈ᵗ (lookup f γ) .fst) qc hf)
```

<!--en-->
So the comparison of the step, `precedes`{.Agda} over the stage at `c`{.Agda} for `Held r`{.Agda}, becomes `precedes`{.Agda} over `finiteStage m`{.Agda} for `Rel m`{.Agda}.
<!--zh-->
于是这一步中的比较，即 `c`{.Agda} 处的[层]{.term-ref #stage}上关于 `Held r`{.Agda} 的 `precedes`{.Agda}，变成 `finiteStage m`{.Agda} 上关于 `Rel m`{.Agda} 的 `precedes`{.Agda}。
<!--ja-->
したがって一段階の比較、すなわち `c`{.Agda} での段階の上で `Held r`{.Agda} に関する `precedes`{.Agda} は、`finiteStage m`{.Agda} の上で `Rel m`{.Agda} に関する `precedes`{.Agda} になる。
<!--/-->

```agda
        atM : ⟨ precedes (Rel m) (finiteStage m) (xx .fst) (yy .fst) ⟩
        atM = subst (λ t → ⟨ precedes (λ s u → (pr s u ∈ t) .fst) (finiteStage m)
                              (xx .fst) (yy .fst) ⟩) rval
          (subst (λ t → ⟨ precedes (Held r) (Lset t) (xx .fst) (yy .fst) ⟩) qc
            hprec)
```

<!--en-->
Finally `precedes-map`{.Agda} replaces `Rel m`{.Agda} by `before m`{.Agda}, using `relAt-fill`{.Agda} for the hypothesis, and `k = suc m`{.Agda} turns the result into `before k`{.Agda}.
<!--zh-->
最后 `precedes-map`{.Agda} 把 `Rel m`{.Agda} 换成 `before m`{.Agda}，其假设用 `relAt-fill`{.Agda} 提供，再由 `k = suc m`{.Agda} 把结果变成 `before k`{.Agda}。
<!--ja-->
最後に `precedes-map`{.Agda} が `Rel m`{.Agda} を `before m`{.Agda} に置き換える。その仮定には `relAt-fill`{.Agda} を使い、`k = suc m`{.Agda} で結果を `before k`{.Agda} に変える。
<!--/-->

```agda
        below : ⟨ before k (xx .fst) (yy .fst) ⟩
        below = subst (λ j → ⟨ before j (xx .fst) (yy .fst) ⟩) (sym ksuc)
          (precedes-map (Rel m) (before m) (finiteStage m) (xx .fst) (yy .fst)
            (λ w t hw ht hbf → relAt-fill m w t hw ht hbf) atM)
```

<!--en-->
**Lemma** (`from`{.Agda}) Conversely, a decomposition of `x`{.Agda} in `RelOf k x`{.Agda} gives an explicit step.
<!--zh-->
**引理** (`from`{.Agda}) 反过来，`RelOf k x`{.Agda} 中 `x`{.Agda} 的分解给出一个显式的步。
<!--ja-->
**補題** (`from`{.Agda}) 逆に、`RelOf k x`{.Agda} における `x`{.Agda} の分解は、明示的な一段階を与える。
<!--/-->

```agda
    from : (x : V♯) → RelOf k x → StepOf b f γ x
```

<!--en-->
**Proof** The step consists of the predecessor numeral as the maximal member, the relation `relAt m`{.Agda} recorded there, the two endpoints with the facts about them, and the comparison.
<!--zh-->
**证明** 这一步由作为极大元素的前驱数码、在那里记录的关系 `relAt m`{.Agda}、两个端点及其相关事实，以及比较组成。
<!--ja-->
**証明** この一段階は、極大要素としての前者の数項、そこで記録される関係 `relAt m`{.Agda}、二つの端点とそれらについての事実、そして比較からなる。
<!--/-->

```agda
    from x (xx , (yy , (xx∈ , (yy∈ , (qx , hbf))))) =
      numS m , (relAt m , (xx , (yy , (c∈ , (cmax , (hf , (xxb , (yyb
        , (qx , hprec)))))))))
```

<!--en-->
The comparison `before k`{.Agda} is impossible at zero, so `before-suc`{.Agda} gives the predecessor `m`{.Agda} with `k = suc m`{.Agda}.
<!--zh-->
比较 `before k`{.Agda} 在零处不可能，所以 `before-suc`{.Agda} 给出前驱 `m`{.Agda}，并且 `k = suc m`{.Agda}。
<!--ja-->
比較 `before k`{.Agda} はゼロでは不可能なので、`before-suc`{.Agda} が前者 `m`{.Agda} と `k = suc m`{.Agda} を与える。
<!--/-->

```agda
      where
      m : ℕ
      m = before-suc k (xx .fst) (yy .fst) hbf .fst
```

<!--en-->
The equation `qk`{.Agda} is the second component of the same lemma.
<!--zh-->
等式 `qk`{.Agda} 是同一引理的第二分量。
<!--ja-->
等式 `qk`{.Agda} は同じ補題の第二成分である。
<!--/-->

```agda
      qk : k ≡ suc m
      qk = before-suc k (xx .fst) (yy .fst) hbf .snd
```

<!--en-->
Since `k`{.Agda} is `suc m`{.Agda}, we have `m < k`{.Agda}, which lets us use the correctness and completeness of the table at `m`{.Agda}.
<!--zh-->
由于 `k`{.Agda} 是 `suc m`{.Agda}，有 `m < k`{.Agda}，这使我们可以使用表在 `m`{.Agda} 处的正确性与完全性。
<!--ja-->
`k`{.Agda} は `suc m`{.Agda} なので `m < k`{.Agda} が成り立ち、表の `m`{.Agda} での正しさと完全性が使える。
<!--/-->

```agda
      hm : m < k
      hm = subst (λ j → m < j) (sym qk) NatOrder.≤-refl
```

<!--en-->
The numeral `# m`{.Agda} belongs to `# k`{.Agda} by monotonicity, hence to the index by `qb`{.Agda}.
<!--zh-->
由单调性，数码 `# m`{.Agda} 属于 `# k`{.Agda}，因而由 `qb`{.Agda} 属于下标。
<!--ja-->
単調性により数項 `# m`{.Agda} は `# k`{.Agda} に属し、したがって `qb`{.Agda} により添字に属する。
<!--/-->

```agda
      c∈ : (numS m) .fst ∈ᵗ (lookup b γ) .fst
      c∈ = subst (λ t → (numS m) .fst ∈ᵗ t) (sym qb)
        (subst (λ t → t ∈ᵗ # k) (sym (numS-fst m)) (#mono m k hm))
```

<!--en-->
It is maximal in the index. Let `d`{.Agda} be a member of the index with `# m`{.Agda} among its members. Elimination of numeral membership presents `d`{.Agda} as some `# j`{.Agda} with `j < k`{.Agda}, under a sheaf existential, and the goal is falsity, so `absurd♯`{.Agda} eliminates it.
<!--zh-->
它在下标中是极大的。设 `d`{.Agda} 是下标的元素，并且 `# m`{.Agda} 是 `d`{.Agda} 的元素。数码成员关系的消去在层化存在量化之下，把 `d`{.Agda} 呈现为某个 `# j`{.Agda}，其中 `j < k`{.Agda}；目标是假，所以 `absurd♯`{.Agda} 可以消去它。
<!--ja-->
それは添字の中で極大である。`d`{.Agda} を添字の要素で、`# m`{.Agda} をその要素にもつものとする。数項の所属の除去が、層化存在量化の下で `d`{.Agda} をある `# j`{.Agda} (`j < k`{.Agda}) として提示する。ゴールは偽なので、`absurd♯`{.Agda} がそれを除去する。
<!--/-->

```agda
      cmax : (d : S) → d .fst ∈ᵗ (lookup b γ) .fst
           → (numS m) .fst ∈ᵗ d .fst → ⊥₀
      cmax d hd hc = absurd♯ step
        (∈#-elim k (d .fst) (subst (λ t → d .fst ∈ᵗ t) qb hd))
```

<!--en-->
In that case `j < k = suc m`{.Agda} gives `j ≤ m`{.Agda}, while `# m ∈ # j`{.Agda} gives `m < j`{.Agda}, and asymmetry closes the case.
<!--zh-->
这时 `j < k = suc m`{.Agda} 给出 `j ≤ m`{.Agda}，而 `# m ∈ # j`{.Agda} 给出 `m < j`{.Agda}，非对称性使这一情形矛盾。
<!--ja-->
この場合、`j < k = suc m`{.Agda} から `j ≤ m`{.Agda} が得られ、`# m ∈ # j`{.Agda} から `m < j`{.Agda} が得られ、非対称性がこの場合を閉じる。
<!--/-->

```agda
        where
        step : Σ[ j ∶ ℕ ] ((j < k) × (d .fst ≡ # j)) → ⊥₀
        step (j , (hj , qd)) = <-asym mj (pred-≤-pred (subst (λ i → j < i) qk hj))
```

<!--en-->
The inequality `m < j`{.Agda} comes from the correspondence between membership of numerals and the strict order (`#∈#-elim`{.Agda}), after the equations for `numS m`{.Agda} and `d`{.Agda} rewrite the membership.
<!--zh-->
不等式 `m < j`{.Agda} 来自数码的成员关系与严格序的对应 (`#∈#-elim`{.Agda})，在关于 `numS m`{.Agda} 与 `d`{.Agda} 的等式改写了成员关系之后得到。
<!--ja-->
不等式 `m < j`{.Agda} は、数項の所属と狭義順序の対応 (`#∈#-elim`{.Agda}) から得られる。その前に `numS m`{.Agda} と `d`{.Agda} についての等式で所属を書き換える。
<!--/-->

```agda
          where
          mj : m < j
          mj = #∈#-elim m j
            (subst (λ t → t ∈ᵗ # j) (numS-fst m)
              (subst (λ t → (numS m) .fst ∈ᵗ t) qd hc))
```

<!--en-->
Completeness of the table gives the entry of `# m`{.Agda} and `relAt m`{.Agda}, with `numS-fst`{.Agda} rewriting the first coordinate.
<!--zh-->
表的完全性给出 `# m`{.Agda} 与 `relAt m`{.Agda} 的表项，其第一坐标由 `numS-fst`{.Agda} 改写。
<!--ja-->
表の完全性が `# m`{.Agda} と `relAt m`{.Agda} の項目を与え、第一座標は `numS-fst`{.Agda} で書き換えられる。
<!--/-->

```agda
      hf : pr ((numS m) .fst) ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst
      hf = subst (λ t → pr t ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst)
        (sym (numS-fst m)) (ents m hm)
```

<!--en-->
The endpoints lie in the stage at the index by the same rewriting along `qb`{.Agda}, backwards.
<!--zh-->
端点属于下标处的[层]{.term-ref #stage}，这由沿 `qb`{.Agda} 的同一改写 (反向) 得到。
<!--ja-->
端点が添字での段階に属することは、`qb`{.Agda} に沿った同じ書き換えを逆向きに行って得られる。
<!--/-->

```agda
      xxb : xx .fst ∈ᵗ Lset ((lookup b γ) .fst)
      xxb = subst (λ t → xx .fst ∈ᵗ Lset t) (sym qb) xx∈

      yyb : yy .fst ∈ᵗ Lset ((lookup b γ) .fst)
      yyb = subst (λ t → yy .fst ∈ᵗ Lset t) (sym qb) yy∈
```

<!--en-->
The comparison is first rewritten along `k = suc m`{.Agda}, which exposes `precedes`{.Agda} over `before m`{.Agda}, and the equation for `numS m`{.Agda} turns the stage into the stage at the maximal member.
<!--zh-->
比较先沿 `k = suc m`{.Agda} 改写，露出 `before m`{.Agda} 之上的 `precedes`{.Agda}，而关于 `numS m`{.Agda} 的等式把[层]{.term-ref #stage}换成极大元素处的[层]{.term-ref #stage}。
<!--ja-->
比較はまず `k = suc m`{.Agda} に沿って書き換えられ、`before m`{.Agda} の上の `precedes`{.Agda} が現れる。`numS m`{.Agda} についての等式が、段階を極大要素での段階に換える。
<!--/-->

```agda
      hprec : ⟨ precedes (Held (relAt m)) (Lset ((numS m) .fst))
                 (xx .fst) (yy .fst) ⟩
      hprec = subst (λ t → ⟨ precedes (Held (relAt m)) (Lset t)
                              (xx .fst) (yy .fst) ⟩) (sym (numS-fst m))
```

<!--en-->
Then `precedes-map`{.Agda} changes the base order to `Rel m`{.Agda}. Its hypothesis, from `before m`{.Agda} to `Rel m`{.Agda}, is `relAt-rep`{.Agda}.
<!--zh-->
然后 `precedes-map`{.Agda} 把基序换成 `Rel m`{.Agda}。它的假设，即从 `before m`{.Agda} 到 `Rel m`{.Agda}，就是 `relAt-rep`{.Agda}。
<!--ja-->
続いて `precedes-map`{.Agda} が基底の順序を `Rel m`{.Agda} に換える。その仮定、すなわち `before m`{.Agda} から `Rel m`{.Agda} への向きは、`relAt-rep`{.Agda} である。
<!--/-->

```agda
        (precedes-map (before m) (Rel m) (finiteStage m) (xx .fst) (yy .fst)
          (λ w t hw ht hR → relAt-rep m w t hw ht hR)
          (subst (λ j → ⟨ before j (xx .fst) (yy .fst) ⟩) qk hbf))
```

<!--en-->
**Lemma** (`step-rel`{.Agda}) If the set at `v`{.Agda} satisfies `RelStepAt v b f`{.Agda}, then it is `relAt k`{.Agda}.
<!--zh-->
**引理** (`step-rel`{.Agda}) 若 `v`{.Agda} 处的集合满足 `RelStepAt v b f`{.Agda}，则它就是 `relAt k`{.Agda}。
<!--ja-->
**補題** (`step-rel`{.Agda}) `v`{.Agda} の集合が `RelStepAt v b f`{.Agda} を満たすなら、それは `relAt k`{.Agda} である。
<!--/-->

```agda
  step-rel : ⟨ γ ⊨ RelStepAt v b f ⟩♯ → (lookup v γ) .fst ≡ (relAt k) .fst
```

<!--en-->
**Proof** By extensionality of the constructible universe, it suffices to show that the two sets have the same members, as an equality of truth values for every element, and the underlying sets are then equal.
<!--zh-->
**证明** 由可构造宇宙的外延性，只需证明两个集合有相同的元素，即对每个元素，两个成员关系的真值相等，由此底层集合相等。
<!--ja-->
**証明** 構成可能宇宙の外延性により、二つの集合が同じ要素をもつこと、すなわち各要素について二つの所属の真理値が等しいことを示せば足り、基礎となる集合はそれから等しくなる。
<!--/-->

```agda
  step-rel h = cong (λ p → p .fst) (extensionalL {a = lookup v γ} {b = relAt k} pt)
    where
```

<!--en-->
A member of the set at `v`{.Agda} gives, by `RelStep-out`{.Agda}, a step under a sheaf existential, and `into`{.Agda} sends each step to membership in `relAt k`{.Agda}.
<!--zh-->
`v`{.Agda} 处集合的元素，由 `RelStep-out`{.Agda} 在层化存在量化之下给出一个步，`into`{.Agda} 把每个步送到 `relAt k`{.Agda} 的成员关系。
<!--ja-->
`v`{.Agda} の集合の要素は、`RelStep-out`{.Agda} により層化存在量化の下で一段階を与え、`into`{.Agda} が各一段階を `relAt k`{.Agda} への所属に送る。
<!--/-->

```agda
    fwd : (x : S) → x .fst ∈ᵗ (lookup v γ) .fst → x .fst ∈ᵗ (relAt k) .fst
    fwd x hx = recΩ (x .fst ∈ (relAt k) .fst) (into (x .fst))
      (RelStep-out v b f γ ob h x hx)
```

<!--en-->
A member of `relAt k`{.Agda} gives, by `relAt-out`{.Agda}, a decomposition under a sheaf existential, `from`{.Agda} turns it into a step, and `RelStep-back`{.Agda} places the member in the set at `v`{.Agda}.
<!--zh-->
`relAt k`{.Agda} 的元素，由 `relAt-out`{.Agda} 在层化存在量化之下给出一个分解，`from`{.Agda} 把它变成一个步，`RelStep-back`{.Agda} 再把这个元素放进 `v`{.Agda} 处的集合。
<!--ja-->
`relAt k`{.Agda} の要素は、`relAt-out`{.Agda} により層化存在量化の下で分解を与え、`from`{.Agda} がそれを一段階に変え、`RelStep-back`{.Agda} がその要素を `v`{.Agda} の集合に置く。
<!--/-->

```agda
    bwd : (x : S) → x .fst ∈ᵗ (relAt k) .fst → x .fst ∈ᵗ (lookup v γ) .fst
    bwd x hx = recΩ (x .fst ∈ (lookup v γ) .fst)
      (λ ro → RelStep-back v b f γ ob h x (from (x .fst) ro))
      (relAt-out k (x .fst) hx)
```

<!--en-->
The two implications make the truth values equal, by `Ω♯⁺≡`{.Agda}.
<!--zh-->
两个蕴涵由 `Ω♯⁺≡`{.Agda} 使两个真值相等。
<!--ja-->
二つの含意は、`Ω♯⁺≡`{.Agda} により二つの真理値を等しくする。
<!--/-->

```agda
    pt : (x : S) → (x ∈ˢ lookup v γ) ≡ (x ∈ˢ relAt k)
    pt x = Ω♯⁺≡ (fwd x) (bwd x)
```

<!--en-->
**Lemma** (`rel-step`{.Agda}) Conversely, if the set at `v`{.Agda} is `relAt k`{.Agda}, then it satisfies `RelStepAt v b f`{.Agda}.
<!--zh-->
**引理** (`rel-step`{.Agda}) 反过来，若 `v`{.Agda} 处的集合是 `relAt k`{.Agda}，则它满足 `RelStepAt v b f`{.Agda}。
<!--ja-->
**補題** (`rel-step`{.Agda}) 逆に、`v`{.Agda} の集合が `relAt k`{.Agda} なら、それは `RelStepAt v b f`{.Agda} を満たす。
<!--/-->

```agda
  rel-step : (lookup v γ) .fst ≡ (relAt k) .fst → ⟨ γ ⊨ RelStepAt v b f ⟩♯
```

<!--en-->
**Proof** The introduction principle `RelStep-in`{.Agda} asks for the two inclusions.
<!--zh-->
**证明** 引入原理 `RelStep-in`{.Agda} 要求给出这两个包含关系。
<!--ja-->
**証明** 導入原理 `RelStep-in`{.Agda} は二つの包含を要求する。
<!--/-->

```agda
  rel-step q = RelStep-in v b f γ ob toStep backStep
    where
```

<!--en-->
A member of the set at `v`{.Agda} is a member of `relAt k`{.Agda}, so `relAt-out`{.Agda} gives a decomposition under a sheaf existential, which `from`{.Agda} maps to a step.
<!--zh-->
`v`{.Agda} 处集合的元素也是 `relAt k`{.Agda} 的元素，所以 `relAt-out`{.Agda} 在层化存在量化之下给出一个分解，`from`{.Agda} 把它映为一个步。
<!--ja-->
`v`{.Agda} の集合の要素は `relAt k`{.Agda} の要素でもあるので、`relAt-out`{.Agda} が層化存在量化の下で分解を与え、`from`{.Agda} がそれを一段階に写す。
<!--/-->

```agda
    toStep : (w : S) → w .fst ∈ᵗ (lookup v γ) .fst → ∥ StepOf b f γ (w .fst) ∥♯[ ℓ ]
    toStep w hw = map♯ (from (w .fst))
      (relAt-out k (w .fst) (subst (λ t → w .fst ∈ᵗ t) q hw))
```

<!--en-->
An explicit step puts its element into `relAt k`{.Agda} by `into`{.Agda}, and the equation transports the membership back to the set at `v`{.Agda}.
<!--zh-->
显式的步由 `into`{.Agda} 把它的元素放进 `relAt k`{.Agda}，再由这个等式把成员关系传输回 `v`{.Agda} 处的集合。
<!--ja-->
明示的な一段階は、`into`{.Agda} によりその要素を `relAt k`{.Agda} に入れ、等式が所属を `v`{.Agda} の集合へ輸送し戻す。
<!--/-->

```agda
    backStep : (w : S) → StepOf b f γ (w .fst) → w .fst ∈ᵗ (lookup v γ) .fst
    backStep w st = subst (λ t → w .fst ∈ᵗ t) (sym q) (into (w .fst) st)
```

</div>
</details>

<!--en-->
## Every value an approximation records

The computation of a step needs a table that is correct and complete, but the graph formula provides only some approximation. We show that every approximation on a numeral records only the intended values. The argument is a well-founded induction on the strict order of the natural numbers: a value recorded at `m`{.Agda} is determined by the step, which reads only the values at smaller indices, and the induction hypothesis identifies those. It is the well-foundedness of `<`{.Agda} on numbers that is used, not any property of `before`{.Agda}. First, correctness of the values below an index gives completeness there, because the domain of the approximation provides a value at each smaller numeral.
<!--zh-->
## 逼近所记录的每个取值

一步的计算需要一张既正确又完全的表，但图公式只提供某个逼近。我们证明，数码上的每个逼近都只记录预期的取值。论证是对自然数严格序的良基归纳：在 `m`{.Agda} 处记录的取值由这一步决定，而这一步只读取更小下标处的取值，归纳假设把那些取值确定下来。用到的是数上 `<`{.Agda} 的良基性，而不是 `before`{.Agda} 的任何性质。首先，一个下标之下取值的正确性给出那里的完全性，因为逼近的定义域在每个更小的数码处都提供一个取值。
<!--ja-->
## 近似が記録するすべての値

一段階の計算には正しくかつ完全な表が必要だが、グラフ論理式が与えるのは何らかの近似だけである。数項上のどの近似も、意図した値だけを記録することを示す。議論は自然数の狭義順序についての整礎帰納法である。`m`{.Agda} で記録された値は、より小さな添字の値だけを読む一段階によって定まり、帰納法の仮定がそれらを同定する。使うのは数の上の `<`{.Agda} の整礎性であり、`before`{.Agda} の性質ではない。まず、ある添字より下で値が正しければ、そこで表が完全であることが従う。近似の定義域が、より小さな各数項に値を与えるからである。
<!--/-->

<!--en-->
**Lemma** (`entryOf`{.Agda}) Let the entry at `f`{.Agda} be an approximation on the numeral `# k`{.Agda}, and let `j < k`{.Agda}. If every value recorded at `# j`{.Agda} is `relAt j`{.Agda}, then the standard pair of `# j`{.Agda} and `relAt j`{.Agda} is recorded.
<!--zh-->
**引理** (`entryOf`{.Agda}) 设 `f`{.Agda} 处的项是数码 `# k`{.Agda} 上的逼近，且 `j < k`{.Agda}。若在 `# j`{.Agda} 处记录的每个取值都是 `relAt j`{.Agda}，则 `# j`{.Agda} 与 `relAt j`{.Agda} 的标准有序对被记录。
<!--ja-->
**補題** (`entryOf`{.Agda}) `f`{.Agda} の項目が数項 `# k`{.Agda} 上の近似であるとし、`j < k`{.Agda} とする。`# j`{.Agda} で記録された値がすべて `relAt j`{.Agda} なら、`# j`{.Agda} と `relAt j`{.Agda} の標準的な順序対が記録されている。
<!--/-->

```agda
entryOf : ∀ {n} (f a : Fin n) (γ : Vec S n) (k : ℕ)
        → (lookup a γ) .fst ≡ # k → ⟨ γ ⊨ ApproxAt f a ⟩♯
        → (j : ℕ) → j < k
```

<!--en-->
The hypothesis on the recorded values is stated for every value, and the conclusion is the membership of the standard pair in the table.
<!--zh-->
关于被记录取值的假设对每个取值陈述，结论是标准有序对属于这张表。
<!--ja-->
記録された値についての仮定はすべての値について述べられ、結論は標準的な順序対が表に属することである。
<!--/-->

```agda
        → ((u : S) → pr (# j) (u .fst) ∈ᵗ (lookup f γ) .fst
           → u .fst ≡ (relAt j) .fst)
        → pr (# j) ((relAt j) .fst) ∈ᵗ (lookup f γ) .fst
```

<!--en-->
**Proof** The goal is a membership, hence null, so `recΩ`{.Agda} opens the sheaf existential that is provided next.
<!--zh-->
**证明** 目标是一个成员关系，因而是零化的，所以 `recΩ`{.Agda} 可以打开接下来提供的层化存在量化。
<!--ja-->
**証明** ゴールは所属であり零化命題なので、`recΩ`{.Agda} が次に与えられる層化存在量化を開く。
<!--/-->

```agda
entryOf f a γ k qa h j hj vs =
  recΩ (pr (# j) ((relAt j) .fst) ∈ (lookup f γ) .fst) named
```

<!--en-->
The domain of the approximation provides a value at `# j`{.Agda} under a sheaf existential, since `# j`{.Agda} belongs to `# k`{.Agda} by monotonicity of numerals.
<!--zh-->
逼近的定义域在层化存在量化之下，在 `# j`{.Agda} 处提供一个取值，因为由数码的单调性，`# j`{.Agda} 属于 `# k`{.Agda}。
<!--ja-->
近似の定義域は、層化存在量化の下で `# j`{.Agda} での値を与える。数項の単調性により `# j`{.Agda} が `# k`{.Agda} に属するからである。
<!--/-->

```agda
    (ApproxAt-value f a γ h (numS j)
      (subst (λ t → (numS j) .fst ∈ᵗ t) (sym qa)
        (subst (λ t → t ∈ᵗ # k) (sym (numS-fst j)) (#mono j k hj))))
```

<!--en-->
The value is named `u`{.Agda}, and the helper `named`{.Agda} handles it.
<!--zh-->
把这个取值记为 `u`{.Agda}，由辅助函数 `named`{.Agda} 处理。
<!--ja-->
その値を `u`{.Agda} と名づけ、補助関数 `named`{.Agda} がこれを扱う。
<!--/-->

```agda
  where
  named : Σ[ u ∶ S ] (pr ((numS j) .fst) (u .fst) ∈ᵗ (lookup f γ) .fst)
        → pr (# j) ((relAt j) .fst) ∈ᵗ (lookup f γ) .fst
```

<!--en-->
By the hypothesis on recorded values, `u`{.Agda} is `relAt j`{.Agda}, and transport along this equation turns the recorded pair of `# j`{.Agda} and `u`{.Agda} into the standard pair.
<!--zh-->
由关于被记录取值的假设，`u`{.Agda} 就是 `relAt j`{.Agda}，沿这条等式传输，便把所记录的 `# j`{.Agda} 与 `u`{.Agda} 的有序对变成标准有序对。
<!--ja-->
記録された値についての仮定により `u`{.Agda} は `relAt j`{.Agda} であり、この等式に沿って輸送すると、記録された `# j`{.Agda} と `u`{.Agda} の順序対が標準的な順序対になる。
<!--/-->

```agda
  named (u , p) =
    subst (λ t → pr (# j) t ∈ᵗ (lookup f γ) .fst) (vs u p') p'
    where
```

<!--en-->
The recorded pair has the first coordinate `numS j`{.Agda}, which `numS-fst`{.Agda} identifies with `# j`{.Agda}.
<!--zh-->
被记录的有序对的第一坐标是 `numS j`{.Agda}，由 `numS-fst`{.Agda} 它与 `# j`{.Agda} 等同。
<!--ja-->
記録された順序対の第一座標は `numS j`{.Agda} であり、`numS-fst`{.Agda} がこれを `# j`{.Agda} と同定する。
<!--/-->

```agda
    p' : pr (# j) (u .fst) ∈ᵗ (lookup f γ) .fst
    p' = subst (λ t → pr t (u .fst) ∈ᵗ (lookup f γ) .fst) (numS-fst j) p
```

<!--en-->
Now fix an approximation: the positions `f`{.Agda} and `a`{.Agda}, an environment `γ`{.Agda}, the equation `qa`{.Agda} saying that the entry at `a`{.Agda} is `# k`{.Agda}, and a proof `h`{.Agda} that the entry at `f`{.Agda} is an approximation on it.
<!--zh-->
现在固定一个逼近：位置 `f`{.Agda} 与 `a`{.Agda}，一个环境 `γ`{.Agda}，说明 `a`{.Agda} 处的项是 `# k`{.Agda} 的等式 `qa`{.Agda}，以及 `f`{.Agda} 处的项是其上的逼近的证明 `h`{.Agda}。
<!--ja-->
ここで近似を一つ固定する。位置 `f`{.Agda} と `a`{.Agda}、環境 `γ`{.Agda}、`a`{.Agda} の項目が `# k`{.Agda} であることを述べる等式 `qa`{.Agda}、そして `f`{.Agda} の項目がその上の近似であることの証明 `h`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (f a : Fin n) (γ : Vec S n) (k : ℕ)
         (qa : (lookup a γ) .fst ≡ # k) (h : ⟨ γ ⊨ ApproxAt f a ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The motive `Val m`{.Agda} says that, when `m < k`{.Agda}, every value `w`{.Agda} recorded at `# m`{.Agda} is `relAt m`{.Agda}. It quantifies over all possible recorded values, so it also gives uniqueness of the recorded value.
<!--zh-->
归纳的命题 `Val m`{.Agda} 说，当 `m < k`{.Agda} 时，在 `# m`{.Agda} 处记录的每个取值 `w`{.Agda} 都是 `relAt m`{.Agda}。它对所有可能被记录的取值量化，所以也给出被记录取值的唯一性。
<!--ja-->
帰納法の命題 `Val m`{.Agda} は、`m < k`{.Agda} のとき、`# m`{.Agda} で記録された各値 `w`{.Agda} が `relAt m`{.Agda} であることを述べる。これは記録されうるすべての値について量化するので、記録された値の一意性も与える。
<!--/-->

```agda
  private
    Val : ℕ → Type (ℓ-suc ℓ)
    Val m = (m < k) → (w : S) → pr (# m) (w .fst) ∈ᵗ (lookup f γ) .fst
          → w .fst ≡ (relAt m) .fst
```

<!--en-->
**Lemma** (`approx-val`{.Agda}) Every value recorded by the approximation at `# m`{.Agda}, for `m < k`{.Agda}, is `relAt m`{.Agda}. The proof is a well-founded induction on `m`{.Agda}, by `WFI.induction`{.Agda}.
<!--zh-->
**引理** (`approx-val`{.Agda}) 逼近对 `m < k`{.Agda} 在 `# m`{.Agda} 处记录的每个取值都是 `relAt m`{.Agda}。证明是对 `m`{.Agda} 的良基归纳，用 `WFI.induction`{.Agda}。
<!--ja-->
**補題** (`approx-val`{.Agda}) 近似が `m < k`{.Agda} について `# m`{.Agda} で記録する値はすべて `relAt m`{.Agda} である。証明は `m`{.Agda} についての整礎帰納法であり、`WFI.induction`{.Agda} による。
<!--/-->

```agda
  approx-val : (m : ℕ) → Val m
  approx-val = WFI.induction <-wellfounded go
    where
    go : (m : ℕ) → ((j : ℕ) → j < m → Val j) → Val m
```

<!--en-->
**Proof** Let `w`{.Agda} be a value recorded at `# m`{.Agda}. The approximation satisfies the step for `w`{.Agda} (`ApproxAt-step`{.Agda}), in the environment extended by `w`{.Agda} and `numS m`{.Agda}. The lemma `step-rel`{.Agda} then identifies `w`{.Agda} with `relAt m`{.Agda}, provided that the table is correct and complete below `m`{.Agda}.
<!--zh-->
**证明** 设 `w`{.Agda} 是在 `# m`{.Agda} 处记录的取值。逼近在由 `w`{.Agda} 与 `numS m`{.Agda} 扩张的环境中，对 `w`{.Agda} 满足这一步 (`ApproxAt-step`{.Agda})。于是只要表在 `m`{.Agda} 之下既正确又完全，引理 `step-rel`{.Agda} 就把 `w`{.Agda} 与 `relAt m`{.Agda} 等同起来。
<!--ja-->
**証明** `w`{.Agda} を `# m`{.Agda} で記録された値とする。近似は、`w`{.Agda} と `numS m`{.Agda} で拡張した環境で、`w`{.Agda} についての一段階を満たす (`ApproxAt-step`{.Agda})。このとき、表が `m`{.Agda} の下で正しくかつ完全であれば、補題 `step-rel`{.Agda} が `w`{.Agda} を `relAt m`{.Agda} と同定する。
<!--/-->

```agda
    go m IH hm w hw = step-rel zero (suc zero) (sh2 f) (w ∷ numS m ∷ γ) m
      (numS-fst m) vals ents
      (ApproxAt-step f a γ h (numS m) w
        (subst (λ t → pr t (w .fst) ∈ᵗ (lookup f γ) .fst)
          (sym (numS-fst m)) hw))
```

<!--en-->
Correctness below `m`{.Agda} is the induction hypothesis at each `j < m`{.Agda}, and its bound `j < k`{.Agda} follows by transitivity from `m < k`{.Agda}.
<!--zh-->
`m`{.Agda} 之下的正确性是每个 `j < m`{.Agda} 处的归纳假设，它的界 `j < k`{.Agda} 由 `m < k`{.Agda} 经传递性得到。
<!--ja-->
`m`{.Agda} の下での正しさは、各 `j < m`{.Agda} での帰納法の仮定であり、その `j < k`{.Agda} という上界は `m < k`{.Agda} から推移性で従う。
<!--/-->

```agda
      where
      vals : Values (lookup (sh2 f) (w ∷ numS m ∷ γ)) m
      vals j hj u hu = IH j hj (<-trans hj hm) u hu
```

<!--en-->
Completeness below `m`{.Agda} is `entryOf`{.Agda}, whose hypothesis is again the induction hypothesis.
<!--zh-->
`m`{.Agda} 之下的完全性是 `entryOf`{.Agda}，它的假设同样是归纳假设。
<!--ja-->
`m`{.Agda} の下での完全性は `entryOf`{.Agda} であり、その仮定もまた帰納法の仮定である。
<!--/-->

```agda
      ents : Entries (lookup (sh2 f) (w ∷ numS m ∷ γ)) m
      ents j hj = entryOf f a γ k qa h j (<-trans hj hm)
        (λ u p → IH j hj (<-trans hj hm) u p)
```

<!--en-->
**Lemma** (`approx-ent`{.Agda}) Consequently every standard pair below `k`{.Agda} is recorded. This is `entryOf`{.Agda} together with the correctness just proved.
<!--zh-->
**引理** (`approx-ent`{.Agda}) 因此，`k`{.Agda} 之下的每个标准有序对都被记录。这是 `entryOf`{.Agda} 加上刚证明的正确性。
<!--ja-->
**補題** (`approx-ent`{.Agda}) したがって、`k`{.Agda} より下のすべての標準的な順序対が記録されている。これは `entryOf`{.Agda} と、いま証明した正しさである。
<!--/-->

```agda
  approx-ent : (m : ℕ) → m < k
             → pr (# m) ((relAt m) .fst) ∈ᵗ (lookup f γ) .fst
  approx-ent m hm = entryOf f a γ k qa h m hm (approx-val m hm)
```

</div>
</details>

<!--en-->
It follows that the graph formula determines its value. If the graph formula holds for `v`{.Agda} at the numeral `# k`{.Agda}, the set at `v`{.Agda} is `relAt k`{.Agda}.
<!--zh-->
由此，图公式决定了它的取值。若图公式在数码 `# k`{.Agda} 处对 `v`{.Agda} 成立，则 `v`{.Agda} 处的集合是 `relAt k`{.Agda}。
<!--ja-->
これから、グラフ論理式がその値を決定することが従う。グラフ論理式が数項 `# k`{.Agda} で `v`{.Agda} について成り立つなら、`v`{.Agda} の集合は `relAt k`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (v b : Fin n) (γ : Vec S n) (k : ℕ)
         (qb : (lookup b γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`rel-only`{.Agda}) If `γ`{.Agda} satisfies `RelGraphAt v b`{.Agda}, the set at `v`{.Agda} is `relAt k`{.Agda}.
<!--zh-->
**引理** (`rel-only`{.Agda}) 若 `γ`{.Agda} 满足 `RelGraphAt v b`{.Agda}，则 `v`{.Agda} 处的集合是 `relAt k`{.Agda}。
<!--ja-->
**補題** (`rel-only`{.Agda}) `γ`{.Agda} が `RelGraphAt v b`{.Agda} を満たすなら、`v`{.Agda} の集合は `relAt k`{.Agda} である。
<!--/-->

```agda
  rel-only : ⟨ γ ⊨ RelGraphAt v b ⟩♯ → (lookup v γ) .fst ≡ (relAt k) .fst
```

<!--en-->
**Proof** The goal is an equality of sets, which is null, so `recPath`{.Agda} opens the reading `RelGraph-out`{.Agda} of the graph. It provides an approximation `g`{.Agda} with the formula `ApproxAt`{.Agda} and the step for the value.
<!--zh-->
**证明** 目标是集合的等式，它是零化的，所以 `recPath`{.Agda} 打开图的读取引理 `RelGraph-out`{.Agda}。它提供一个逼近 `g`{.Agda}，连同公式 `ApproxAt`{.Agda} 与取值处的这一步。
<!--ja-->
**証明** ゴールは集合の等式で零化命題なので、`recPath`{.Agda} がグラフの読解 `RelGraph-out`{.Agda} を開く。それは近似 `g`{.Agda} と、論理式 `ApproxAt`{.Agda}、そして値についての一段階を与える。
<!--/-->

```agda
  rel-only h = recPath ((lookup v γ) .fst) ((relAt k) .fst) read
    (RelGraph-out v b γ h)
    where
```

<!--en-->
The reading of the graph is a function from the host-level data `GraphOf`{.Agda} to the equation.
<!--zh-->
对图的读取是一个函数，从元理论一侧的数据 `GraphOf`{.Agda} 到所要的等式。
<!--ja-->
グラフの読解は、メタ理論側のデータ `GraphOf`{.Agda} から等式への関数である。
<!--/-->

```agda
    read : GraphOf v b γ → (lookup v γ) .fst ≡ (relAt k) .fst
    read (g , (ha , hs)) =
```

<!--en-->
The lemma `step-rel`{.Agda} identifies the value, with the correctness and completeness of `g`{.Agda} below `k`{.Agda} supplied by `approx-val`{.Agda} and `approx-ent`{.Agda}.
<!--zh-->
引理 `step-rel`{.Agda} 确定这个取值，其中 `g`{.Agda} 在 `k`{.Agda} 之下的正确性与完全性分别由 `approx-val`{.Agda} 与 `approx-ent`{.Agda} 提供。
<!--ja-->
補題 `step-rel`{.Agda} が値を同定する。`g`{.Agda} の `k`{.Agda} の下での正しさと完全性は、それぞれ `approx-val`{.Agda} と `approx-ent`{.Agda} が与える。
<!--/-->

```agda
      step-rel (suc v) (suc b) zero (g ∷ γ) k qb
        (λ m hm w hw → approx-val zero (suc b) (g ∷ γ) k qb ha m hm w hw)
        (λ m hm → approx-ent zero (suc b) (g ∷ γ) k qb ha m hm)
        hs
```

</div>
</details>

<!--en-->
## An approximation, exhibited

The graph formula is satisfied only if some approximation exists. We exhibit one for each `k`{.Agda}: the finite set of the standard pairs of `# j`{.Agda} and `relAt j`{.Agda} for `j < k`{.Agda}. It is listed by the finite type `Fin k`{.Agda}, so only the construction of finite sets is needed, and no instance of replacement. To see that this finite set is constructible, its members must lie in a common stage, and we first prove that every small family of constructible sets does.
<!--zh-->
## 显式的逼近

只有存在某个逼近时，图公式才会被满足。我们对每个 `k`{.Agda} 给出一个：由 `j < k`{.Agda} 的 `# j`{.Agda} 与 `relAt j`{.Agda} 的标准有序对组成的有限集。它由有限类型 `Fin k`{.Agda} 列出，所以只需要有限集的构造，不需要任何替换的实例。要说明这个有限集是可构造的，它的元素必须落在一个共同的[层]{.term-ref #stage}中，我们先证明每个由可构造集合组成的小族都满足这一点。
<!--ja-->
## 近似を具体的に構成する

グラフ論理式が満たされるのは、何らかの近似が存在するときだけである。各 `k`{.Agda} について一つを具体的に構成する。それは、`j < k`{.Agda} についての `# j`{.Agda} と `relAt j`{.Agda} の標準的な順序対からなる有限集合である。それは有限型 `Fin k`{.Agda} で列挙されるので、有限集合の構成だけが必要で、置換の事例は要らない。この有限集合が構成可能であることを示すには、その要素が共通の段階に入る必要があり、まず、構成可能集合の小さな族がどれもそうなることを証明する。
<!--/-->

<!--en-->
**Construction** (`smallStage`{.Agda}) For a small family `g`{.Agda} of constructible sets, `smallStage X g`{.Agda} is an ordinal `σ`{.Agda} such that every member of the family belongs to the stage `Lset σ`{.Agda}.
<!--zh-->
**构造** (`smallStage`{.Agda}) 对由可构造集合组成的小族 `g`{.Agda}，`smallStage X g`{.Agda} 是一个序数 `σ`{.Agda}，使族的每个元素都属于[层]{.term-ref #stage} `Lset σ`{.Agda}。
<!--ja-->
**構成** (`smallStage`{.Agda}) 構成可能集合の小さな族 `g`{.Agda} について、`smallStage X g`{.Agda} は順序数 `σ`{.Agda} であり、族の各要素は段階 `Lset σ`{.Agda} に属する。
<!--/-->

```agda
smallStage : (X : Type ℓ) (g : X → S)
           → Σ[ σ ∶ V♯ ] (IsOrd σ × ((x : X) → (g x) .fst ∈ᵗ Lset σ))
```

<!--en-->
**Proof** Each member `g x`{.Agda} appears at some stage, and the indices of these stages form a small family of ordinals. The bounding principle `boundingOrd`{.Agda} provides an ordinal above all of them.
<!--zh-->
**证明** 每个元素 `g x`{.Agda} 都出现在某个[层]{.term-ref #stage}，这些[层]{.term-ref #stage}的索引构成序数的一个小族。上界原理 `boundingOrd`{.Agda} 给出高于它们全体的一个序数。
<!--ja-->
**証明** 各要素 `g x`{.Agda} はある段階に現れ、それらの段階の添字は順序数の小さな族をなす。上界の原理 `boundingOrd`{.Agda} が、それら全体より上にある順序数を与える。
<!--/-->

```agda
smallStage X g = bd .fst , (bd .snd .fst , mem)
  where
  bd = boundingOrd X (λ x → stage ((g x) .fst) (g x .snd))
         (λ x → stage-ord ((g x) .fst) (g x .snd))
```

<!--en-->
Monotonicity of stages (`Lset-mono`{.Agda}) carries the membership of `g x`{.Agda} in its own stage up to the common stage.
<!--zh-->
[层]{.term-ref #stage}的单调性 (`Lset-mono`{.Agda}) 把 `g x`{.Agda} 属于自己所在[层]{.term-ref #stage}的事实提升到共同的[层]{.term-ref #stage}。
<!--ja-->
段階の単調性 (`Lset-mono`{.Agda}) が、`g x`{.Agda} が自身の段階に属することを共通の段階へ持ち上げる。
<!--/-->

```agda
  mem : (x : X) → (g x) .fst ∈ᵗ Lset (bd .fst)
  mem x = Lset-mono {α = bd .fst} {β = stage ((g x) .fst) (g x .snd)}
    (bd .snd .snd x) (stage-mem ((g x) .fst) (g x .snd))
```

<!--en-->
The family of the standard pairs, listed by `Fin k`{.Agda}, is `famOf k`{.Agda}. Its member at the position `i`{.Agda} is the ordered pair of the numeral `toℕ i`{.Agda} and the relation at that number, as an element of `S`{.Agda}.
<!--zh-->
由 `Fin k`{.Agda} 列出的标准有序对的族是 `famOf k`{.Agda}。它在位置 `i`{.Agda} 处的元素，是数码 `toℕ i`{.Agda} 与该数处的关系所成的有序对，作为 `S`{.Agda} 的元素。
<!--ja-->
`Fin k`{.Agda} で列挙される標準的な順序対の族が `famOf k`{.Agda} である。位置 `i`{.Agda} での要素は、数項 `toℕ i`{.Agda} とその数での関係の順序対であり、`S`{.Agda} の要素として与えられる。
<!--/-->

```agda
private
  famOf : (k : ℕ) → Fin k → S
  famOf k i = prS (numS (toℕ i)) (relAt (toℕ i))
```

<!--en-->
The lifted copy of `Fin k`{.Agda} is a small type at level `ℓ`{.Agda}, so `smallStage`{.Agda} gives a common stage `famBnd k`{.Agda} for the family.
<!--zh-->
`Fin k`{.Agda} 的提升副本是等级 `ℓ`{.Agda} 的小类型，所以 `smallStage`{.Agda} 为这个族给出共同的[层]{.term-ref #stage} `famBnd k`{.Agda}。
<!--ja-->
`Fin k`{.Agda} の持ち上げた複製はレベル `ℓ`{.Agda} の小さな型なので、`smallStage`{.Agda} がこの族に共通の段階 `famBnd k`{.Agda} を与える。
<!--/-->

```agda
  famBnd : (k : ℕ) → Σ[ σ ∶ V♯ ] (IsOrd σ
         × ((i : Lift {ℓ-zero} {ℓ} (Fin k)) → (famOf k (lower i)) .fst ∈ᵗ Lset σ))
  famBnd k = smallStage (Lift {ℓ-zero} {ℓ} (Fin k)) (λ i → famOf k (lower i))
```

<!--en-->
The underlying set of the member at `i`{.Agda} is the whole ordered pair of `# (toℕ i)`{.Agda} and the underlying set of the relation. The equation `famEq`{.Agda} combines `prS-fst`{.Agda} and `numS-fst`{.Agda}.
<!--zh-->
位置 `i`{.Agda} 处元素的底层集合，是 `# (toℕ i)`{.Agda} 与关系的底层集合所成的整个有序对。等式 `famEq`{.Agda} 把 `prS-fst`{.Agda} 与 `numS-fst`{.Agda} 合起来。
<!--ja-->
位置 `i`{.Agda} の要素の基礎となる集合は、`# (toℕ i)`{.Agda} と関係の基礎となる集合の順序対全体である。等式 `famEq`{.Agda} は `prS-fst`{.Agda} と `numS-fst`{.Agda} を合わせる。
<!--/-->

```agda
  famEq : (k : ℕ) (i : Fin k)
        → (famOf k i) .fst ≡ pr (# (toℕ i)) ((relAt (toℕ i)) .fst)
  famEq k i = prS-fst (numS (toℕ i)) (relAt (toℕ i))
            ∙ cong (λ t → pr t ((relAt (toℕ i)) .fst)) (numS-fst (toℕ i))
```

<!--en-->
**Definition** (`approxSet`{.Agda}) The table `approxSet k`{.Agda} is the finite set of the underlying pairs, collected by `finSet`{.Agda}. It is opaque. Its constructibility comes from `finSetL`{.Agda}, with the common stage `famBnd k`{.Agda}.
<!--zh-->
**定义** (`approxSet`{.Agda}) 表 `approxSet k`{.Agda} 是由 `finSet`{.Agda} 收集的底层有序对所成的有限集，它是不透明的。它的可构造性来自 `finSetL`{.Agda}，所用的共同[层]{.term-ref #stage}是 `famBnd k`{.Agda}。
<!--ja-->
**定義** (`approxSet`{.Agda}) 表 `approxSet k`{.Agda} は、基礎となる順序対を `finSet`{.Agda} で集めた有限集合であり、不透明である。その構成可能性は、共通の段階 `famBnd k`{.Agda} を用いた `finSetL`{.Agda} から来る。
<!--/-->

```agda
opaque
  approxSet : ℕ → S
  approxSet k = finSet k (λ i → (famOf k i) .fst)
    , FinOf.finSetL (famBnd k .fst) (famBnd k .snd .fst) k
        (λ i → (famOf k i) .fst) (λ i → famBnd k .snd .snd (lift i))
```

<!--en-->
The equation `approxSet-fst`{.Agda} exposes the underlying set as that finite set, so that the membership rules of `finSet`{.Agda} apply to it.
<!--zh-->
等式 `approxSet-fst`{.Agda} 把底层集合显示为这个有限集，这样 `finSet`{.Agda} 的成员关系规则便可用于它。
<!--ja-->
等式 `approxSet-fst`{.Agda} は、基礎となる集合をこの有限集合として見せ、`finSet`{.Agda} の所属の規則がそれに使えるようにする。
<!--/-->

```agda
  approxSet-fst : (k : ℕ) → (approxSet k) .fst ≡ finSet k (λ i → (famOf k i) .fst)
  approxSet-fst k = refl
```

<!--en-->
**Lemma** (`approx-mem-in`{.Agda}) For `j < k`{.Agda}, the standard pair of `# j`{.Agda} and `relAt j`{.Agda} belongs to `approxSet k`{.Agda}.
<!--zh-->
**引理** (`approx-mem-in`{.Agda}) 对 `j < k`{.Agda}，`# j`{.Agda} 与 `relAt j`{.Agda} 的标准有序对属于 `approxSet k`{.Agda}。
<!--ja-->
**補題** (`approx-mem-in`{.Agda}) `j < k`{.Agda} について、`# j`{.Agda} と `relAt j`{.Agda} の標準的な順序対は `approxSet k`{.Agda} に属する。
<!--/-->

```agda
approx-mem-in : (k j : ℕ) → j < k
              → pr (# j) ((relAt j) .fst) ∈ᵗ (approxSet k) .fst
```

<!--en-->
**Proof** The position `enum j hj`{.Agda} of `Fin k`{.Agda} holds the number `j`{.Agda}, and `toℕ∘enum`{.Agda} lets us rewrite the pair at that position into the pair at `j`{.Agda}.
<!--zh-->
**证明** `Fin k`{.Agda} 的位置 `enum j hj`{.Agda} 存放数 `j`{.Agda}，`toℕ∘enum`{.Agda} 使我们能把该位置的有序对改写为 `j`{.Agda} 处的有序对。
<!--ja-->
**証明** `Fin k`{.Agda} の位置 `enum j hj`{.Agda} は数 `j`{.Agda} を保持し、`toℕ∘enum`{.Agda} により、その位置の順序対を `j`{.Agda} での順序対に書き換えられる。
<!--/-->

```agda
approx-mem-in k j hj =
  subst (λ t → t ∈ᵗ (approxSet k) .fst)
    (cong (λ i → pr (# i) ((relAt i) .fst)) (toℕ∘enum j hj))
```

<!--en-->
The underlying set of `approxSet k`{.Agda} is the finite set, by `approxSet-fst`{.Agda}.
<!--zh-->
由 `approxSet-fst`{.Agda}，`approxSet k`{.Agda} 的底层集合就是这个有限集。
<!--ja-->
`approxSet-fst`{.Agda} により、`approxSet k`{.Agda} の基礎となる集合はこの有限集合である。
<!--/-->

```agda
    (subst (λ t → pr (# (toℕ (enum j hj))) ((relAt (toℕ (enum j hj))) .fst) ∈ᵗ t)
      (sym (approxSet-fst k))
```

<!--en-->
The pair is a member of the finite set by `finSet-in`{.Agda}, with the position `enum j hj`{.Agda} as the witness and `famEq`{.Agda} as its equation.
<!--zh-->
由 `finSet-in`{.Agda}，这个有序对是有限集的元素，见证是位置 `enum j hj`{.Agda}，其等式是 `famEq`{.Agda}。
<!--ja-->
この順序対は `finSet-in`{.Agda} により有限集合の要素である。証人は位置 `enum j hj`{.Agda} で、その等式は `famEq`{.Agda} である。
<!--/-->

```agda
      (finSet-in k (λ i → (famOf k i) .fst)
        (pr (# (toℕ (enum j hj))) ((relAt (toℕ (enum j hj))) .fst))
        ∣ enum j hj , famEq k (enum j hj) ∣♯))
```

<!--en-->
**Lemma** (`approx-mem-out`{.Agda}) Conversely, a member `y`{.Agda} of `approxSet k`{.Agda} is, under a sheaf existential, the standard pair at some `j < k`{.Agda}. The description does not choose the index.
<!--zh-->
**引理** (`approx-mem-out`{.Agda}) 反过来，`approxSet k`{.Agda} 的元素 `y`{.Agda} 在层化存在量化之下，是某个 `j < k`{.Agda} 处的标准有序对。这个描述并不选定下标。
<!--ja-->
**補題** (`approx-mem-out`{.Agda}) 逆に、`approxSet k`{.Agda} の要素 `y`{.Agda} は、層化存在量化の下で、ある `j < k`{.Agda} での標準的な順序対である。この記述は添字を選ばない。
<!--/-->

```agda
approx-mem-out : (k : ℕ) (y : V♯) → y ∈ᵗ (approxSet k) .fst
               → ∥ Σ[ j ∶ ℕ ] ((j < k) × (y ≡ pr (# j) ((relAt j) .fst))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** By `finSet-out`{.Agda}, the member is equal to a listed pair under a sheaf existential, and `map♯`{.Agda} translates the position into a number.
<!--zh-->
**证明** 由 `finSet-out`{.Agda}，这个元素在层化存在量化之下等于某个所列的有序对，`map♯`{.Agda} 把位置翻译成数。
<!--ja-->
**証明** `finSet-out`{.Agda} により、この要素は層化存在量化の下で列挙された順序対のどれかに等しく、`map♯`{.Agda} が位置を数に翻訳する。
<!--/-->

```agda
approx-mem-out k y h = map♯ named
  (finSet-out k (λ i → (famOf k i) .fst) y
    (subst (λ t → y ∈ᵗ t) (approxSet-fst k) h))
```

<!--en-->
The position `i`{.Agda} gives the number `toℕ i`{.Agda}, which is below `k`{.Agda} by `toℕ<n`{.Agda}, and the equation `famEq`{.Agda} describes the pair.
<!--zh-->
位置 `i`{.Agda} 给出数 `toℕ i`{.Agda}，由 `toℕ<n`{.Agda} 它小于 `k`{.Agda}，等式 `famEq`{.Agda} 描述这个有序对。
<!--ja-->
位置 `i`{.Agda} は数 `toℕ i`{.Agda} を与え、これは `toℕ<n`{.Agda} により `k`{.Agda} より小さい。等式 `famEq`{.Agda} がその順序対を記述する。
<!--/-->

```agda
  where
  named : Σ[ i ∶ Fin k ] ((famOf k i) .fst ≡ y)
        → Σ[ j ∶ ℕ ] ((j < k) × (y ≡ pr (# j) ((relAt j) .fst)))
  named (i , q) = toℕ i , (toℕ<n i , (sym q ∙ famEq k i))
```

<!--en-->
**Lemma** (`approxVals`{.Agda}) The finite table is correct below `k`{.Agda}. If it records a value `u`{.Agda} at `# m`{.Agda}, then `u`{.Agda} is `relAt m`{.Agda}.
<!--zh-->
**引理** (`approxVals`{.Agda}) 有限表在 `k`{.Agda} 之下是正确的。若它在 `# m`{.Agda} 处记录取值 `u`{.Agda}，则 `u`{.Agda} 就是 `relAt m`{.Agda}。
<!--ja-->
**補題** (`approxVals`{.Agda}) 有限の表は `k`{.Agda} の下で正しい。それが `# m`{.Agda} で値 `u`{.Agda} を記録するなら、`u`{.Agda} は `relAt m`{.Agda} である。
<!--/-->

```agda
approxVals : (k : ℕ) → Values (approxSet k) k
```

<!--en-->
**Proof** The goal is an equality of sets, which is null. By `approx-mem-out`{.Agda}, the recorded pair is the standard pair at some `j`{.Agda}, under a sheaf existential, and `recPath`{.Agda} opens it.
<!--zh-->
**证明** 目标是集合的等式，它是零化的。由 `approx-mem-out`{.Agda}，被记录的有序对在层化存在量化之下是某个 `j`{.Agda} 处的标准有序对，`recPath`{.Agda} 打开它。
<!--ja-->
**証明** ゴールは集合の等式で零化命題である。`approx-mem-out`{.Agda} により、記録された順序対は層化存在量化の下である `j`{.Agda} での標準的な順序対であり、`recPath`{.Agda} がそれを開く。
<!--/-->

```agda
approxVals k m hm u hu = recPath (u .fst) ((relAt m) .fst) named
  (approx-mem-out k (pr (# m) (u .fst)) hu)
  where
```

<!--en-->
Injectivity of pairing splits the equation of the two pairs into equations of the coordinates, and injectivity of numerals (`#-inj′`{.Agda}) identifies `m`{.Agda} with `j`{.Agda}. So `u`{.Agda} equals `relAt j`{.Agda}, which is `relAt m`{.Agda}.
<!--zh-->
有序对的单射性把两个有序对的等式拆成坐标的等式，数码的单射性 (`#-inj′`{.Agda}) 把 `m`{.Agda} 与 `j`{.Agda} 等同起来。于是 `u`{.Agda} 等于 `relAt j`{.Agda}，即 `relAt m`{.Agda}。
<!--ja-->
順序対の単射性が二つの順序対の等式を座標の等式に分け、数項の単射性 (`#-inj′`{.Agda}) が `m`{.Agda} と `j`{.Agda} を同定する。したがって `u`{.Agda} は `relAt j`{.Agda}、すなわち `relAt m`{.Agda} に等しい。
<!--/-->

```agda
  named : Σ[ j ∶ ℕ ] ((j < k) × (pr (# m) (u .fst) ≡ pr (# j) ((relAt j) .fst)))
        → u .fst ≡ (relAt m) .fst
  named (j , (hj , q)) = pr-inj q .snd
    ∙ cong (λ i → (relAt i) .fst) (sym (#-inj′ (pr-inj q .fst)))
```

<!--en-->
**Lemma** (`approxEnts`{.Agda}) The finite table is complete below `k`{.Agda}, which is `approx-mem-in`{.Agda}.
<!--zh-->
**引理** (`approxEnts`{.Agda}) 有限表在 `k`{.Agda} 之下是完全的，这就是 `approx-mem-in`{.Agda}。
<!--ja-->
**補題** (`approxEnts`{.Agda}) 有限の表は `k`{.Agda} の下で完全であり、これは `approx-mem-in`{.Agda} である。
<!--/-->

```agda
approxEnts : (k : ℕ) → Entries (approxSet k) k
approxEnts k m hm = approx-mem-in k m hm
```

<!--en-->
The finite table satisfies the approximation formula. We fix the positions `f`{.Agda} and `a`{.Agda}, an environment `γ`{.Agda} in which the entry at `f`{.Agda} is `approxSet k`{.Agda} and the entry at `a`{.Agda} is `# k`{.Agda}. The formula has two parts: the domain is exactly `# k`{.Agda}, and every recorded pair satisfies the step.
<!--zh-->
有限表满足逼近公式。我们固定位置 `f`{.Agda} 与 `a`{.Agda}，以及一个环境 `γ`{.Agda}，其中 `f`{.Agda} 处的项是 `approxSet k`{.Agda}，`a`{.Agda} 处的项是 `# k`{.Agda}。公式有两部分：定义域恰是 `# k`{.Agda}，每个被记录的有序对都满足这一步。
<!--ja-->
有限の表は近似の論理式を満たす。位置 `f`{.Agda} と `a`{.Agda}、そして `f`{.Agda} の項目が `approxSet k`{.Agda}、`a`{.Agda} の項目が `# k`{.Agda} である環境 `γ`{.Agda} を固定する。論理式は二つの部分をもつ。定義域がちょうど `# k`{.Agda} であること、そして記録された各順序対が一段階を満たすことである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (k : ℕ) {n : ℕ} (f a : Fin n) (γ : Vec S n)
         (qf : (lookup f γ) .fst ≡ (approxSet k) .fst)
         (qa : (lookup a γ) .fst ≡ # k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The domain condition has two directions. The first says that a first coordinate that occurs in the table lies in `# k`{.Agda}, under a sheaf existential of its second coordinate.
<!--zh-->
定义域条件有两个方向。第一个说，表中出现的第一坐标属于 `# k`{.Agda}，其第二坐标处于层化存在量化之下。
<!--ja-->
定義域の条件には二つの方向がある。第一は、表に現れる第一座標が `# k`{.Agda} に属することで、このとき第二座標は層化存在量化の下にある。
<!--/-->

```agda
  private
    onDom : (x : S)
          → (∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
             → x .fst ∈ᵗ (lookup a γ) .fst)
```

<!--en-->
The second says that every member of `# k`{.Agda} occurs as a first coordinate.
<!--zh-->
第二个说，`# k`{.Agda} 的每个元素都作为第一坐标出现。
<!--ja-->
第二は、`# k`{.Agda} の各要素が第一座標として現れることである。
<!--/-->

```agda
          × (x .fst ∈ᵗ (lookup a γ) .fst
             → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ])
```

<!--en-->
The two directions are the components of one pair.
<!--zh-->
两个方向是一个有序对的两个分量。
<!--ja-->
二つの方向は一つの対の二つの成分である。
<!--/-->

```agda
    onDom x = fwd , bwd
      where
```

<!--en-->
In the first direction, the goal is a membership, hence null, so `recΩ`{.Agda} opens the sheaf existential of the second coordinate.
<!--zh-->
在第一个方向中，目标是成员关系，因而是零化的，所以 `recΩ`{.Agda} 打开第二坐标的层化存在量化。
<!--ja-->
第一の方向では、ゴールが所属であり零化命題なので、`recΩ`{.Agda} が第二座標の層化存在量化を開く。
<!--/-->

```agda
      fwd : ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
          → x .fst ∈ᵗ (lookup a γ) .fst
      fwd = recΩ (x .fst ∈ (lookup a γ) .fst) atY
        where
```

<!--en-->
The helper `atY`{.Agda} takes a recorded pair with first coordinate `x`{.Agda} and a second coordinate `y`{.Agda}.
<!--zh-->
辅助函数 `atY`{.Agda} 接收一个被记录的有序对，其第一坐标是 `x`{.Agda}，第二坐标是 `y`{.Agda}。
<!--ja-->
補助関数 `atY`{.Agda} は、第一座標が `x`{.Agda}、第二座標が `y`{.Agda} である記録された順序対を受け取る。
<!--/-->

```agda
        atY : Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)
            → x .fst ∈ᵗ (lookup a γ) .fst
```

<!--en-->
The pair of `x`{.Agda} and `y`{.Agda} is recorded in the table, so `approx-mem-out`{.Agda} presents it, under a sheaf existential, as the standard pair at some `j < k`{.Agda}, which `recΩ`{.Agda} opens again.
<!--zh-->
`x`{.Agda} 与 `y`{.Agda} 的有序对被记录在表中，所以 `approx-mem-out`{.Agda} 在层化存在量化之下，把它呈现为某个 `j < k`{.Agda} 处的标准有序对，`recΩ`{.Agda} 再次打开它。
<!--ja-->
`x`{.Agda} と `y`{.Agda} の順序対は表に記録されているので、`approx-mem-out`{.Agda} がそれを層化存在量化の下である `j < k`{.Agda} での標準的な順序対として提示し、`recΩ`{.Agda} が再びそれを開く。
<!--/-->

```agda
        atY (y , p) = recΩ (x .fst ∈ (lookup a γ) .fst) named
          (approx-mem-out k (pr (x .fst) (y .fst))
            (subst (λ t → pr (x .fst) (y .fst) ∈ᵗ t) qf p))
          where
```

<!--en-->
Injectivity of pairing gives `x = # j`{.Agda}. Monotonicity of numerals gives `# j`{.Agda} in `# k`{.Agda}, and `qa`{.Agda} identifies `# k`{.Agda} with the entry at `a`{.Agda}.
<!--zh-->
有序对的单射性给出 `x = # j`{.Agda}。数码的单调性给出 `# j`{.Agda} 属于 `# k`{.Agda}，`qa`{.Agda} 把 `# k`{.Agda} 与 `a`{.Agda} 处的项等同起来。
<!--ja-->
順序対の単射性が `x = # j`{.Agda} を与える。数項の単調性が `# j`{.Agda} が `# k`{.Agda} に属することを与え、`qa`{.Agda} が `# k`{.Agda} を `a`{.Agda} の項目と同定する。
<!--/-->

```agda
          named : Σ[ j ∶ ℕ ]
                    ((j < k) × (pr (x .fst) (y .fst) ≡ pr (# j) ((relAt j) .fst)))
                → x .fst ∈ᵗ (lookup a γ) .fst
          named (j , (hj , q)) = subst (λ t → x .fst ∈ᵗ t) (sym qa)
            (subst (λ t → t ∈ᵗ # k) (sym (pr-inj q .fst)) (#mono j k hj))
```

<!--en-->
In the other direction, a member `x`{.Agda} of the entry at `a`{.Agda} is `# j`{.Agda} for some `j < k`{.Agda}, under a sheaf existential, by elimination of numeral membership, and `map♯`{.Agda} translates each case.
<!--zh-->
在另一个方向中，`a`{.Agda} 处的项的元素 `x`{.Agda}，由数码成员关系的消去，在层化存在量化之下是某个 `j < k`{.Agda} 的 `# j`{.Agda}，`map♯`{.Agda} 翻译每一种情形。
<!--ja-->
もう一方の方向では、`a`{.Agda} の項目の要素 `x`{.Agda} は、数項の所属の除去により、層化存在量化の下である `j < k`{.Agda} の `# j`{.Agda} であり、`map♯`{.Agda} が各場合を翻訳する。
<!--/-->

```agda
      bwd : x .fst ∈ᵗ (lookup a γ) .fst
          → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst) ∥♯[ ℓ ]
      bwd hx = map♯ named
        (∈#-elim k (x .fst) (subst (λ t → x .fst ∈ᵗ t) qa hx))
        where
```

<!--en-->
The helper `named`{.Agda} translates each decoded number into a second coordinate.
<!--zh-->
辅助函数 `named`{.Agda} 把每个被解码的数翻译成一个第二坐标。
<!--ja-->
補助関数 `named`{.Agda} は、復号された各数を第二座標に翻訳する。
<!--/-->

```agda
        named : Σ[ j ∶ ℕ ] ((j < k) × (x .fst ≡ # j))
              → Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst)
```

<!--en-->
For such a `j`{.Agda}, the second coordinate is `relAt j`{.Agda}, and the pair of `# j`{.Agda} and `relAt j`{.Agda} belongs to the table by `approx-mem-in`{.Agda}, after rewriting along the equations `q`{.Agda} and `qf`{.Agda}.
<!--zh-->
对这样的 `j`{.Agda}，第二坐标是 `relAt j`{.Agda}，`# j`{.Agda} 与 `relAt j`{.Agda} 的有序对由 `approx-mem-in`{.Agda} 属于这张表，其间要沿等式 `q`{.Agda} 与 `qf`{.Agda} 改写。
<!--ja-->
このような `j`{.Agda} について、第二座標は `relAt j`{.Agda} であり、`# j`{.Agda} と `relAt j`{.Agda} の順序対は、等式 `q`{.Agda} と `qf`{.Agda} に沿って書き換えた後、`approx-mem-in`{.Agda} により表に属する。
<!--/-->

```agda
        named (j , (hj , q)) = relAt j
          , subst (λ t → pr (x .fst) ((relAt j) .fst) ∈ᵗ t) (sym qf)
              (subst (λ t → pr t ((relAt j) .fst) ∈ᵗ (approxSet k) .fst)
                (sym q) (approx-mem-in k j hj))
```

<!--en-->
For the step, let the pair of `x`{.Agda} and `y`{.Agda} belong to the table. We must show that the step holds for it.
<!--zh-->
对于这一步，设 `x`{.Agda} 与 `y`{.Agda} 的有序对属于这张表。我们必须证明这一步对它成立。
<!--ja-->
一段階については、`x`{.Agda} と `y`{.Agda} の順序対が表に属するとする。この順序対について一段階が成り立つことを示さなければならない。
<!--/-->

```agda
    onStep : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ (lookup f γ) .fst
           → ⟨ (y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f) ⟩♯
```

<!--en-->
The goal is the satisfaction of a formula, which is null, so `recΩ`{.Agda} opens the presentation of the pair as a standard pair, given by `approx-mem-out`{.Agda}.
<!--zh-->
目标是一个公式的满足，它是零化的，所以 `recΩ`{.Agda} 打开 `approx-mem-out`{.Agda} 给出的、把这个有序对呈现为标准有序对的层化存在量化。
<!--ja-->
ゴールは論理式の充足で零化命題なので、`recΩ`{.Agda} が、`approx-mem-out`{.Agda} の与える、この順序対を標準的な順序対として提示する層化存在量化を開く。
<!--/-->

```agda
    onStep x y p = recΩ ((y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f))
      named
      (approx-mem-out k (pr (x .fst) (y .fst))
        (subst (λ t → pr (x .fst) (y .fst) ∈ᵗ t) qf p))
      where
```

<!--en-->
For a standard pair at `j`{.Agda}, the lemma `rel-step`{.Agda} proves the step. The coordinates give the numeral `# j`{.Agda} and the value `relAt j`{.Agda}.
<!--zh-->
对 `j`{.Agda} 处的标准有序对，引理 `rel-step`{.Agda} 证明这一步。坐标给出数码 `# j`{.Agda} 与取值 `relAt j`{.Agda}。
<!--ja-->
`j`{.Agda} での標準的な順序対について、補題 `rel-step`{.Agda} が一段階を証明する。座標が数項 `# j`{.Agda} と値 `relAt j`{.Agda} を与える。
<!--/-->

```agda
      named : Σ[ j ∶ ℕ ]
                ((j < k) × (pr (x .fst) (y .fst) ≡ pr (# j) ((relAt j) .fst)))
            → ⟨ (y ∷ x ∷ γ) ⊨ RelStepAt zero (suc zero) (sh2 f) ⟩♯
      named (j , (hj , q)) =
        rel-step zero (suc zero) (sh2 f) (y ∷ x ∷ γ) j (pr-inj q .fst)
```

<!--en-->
Correctness of the table below `j`{.Agda} is `approxVals`{.Agda}, applied at each `i < j`{.Agda}, whose bound `i < k`{.Agda} follows by transitivity.
<!--zh-->
表在 `j`{.Agda} 之下的正确性是在每个 `i < j`{.Agda} 处应用的 `approxVals`{.Agda}，它的界 `i < k`{.Agda} 由传递性得到。
<!--ja-->
`j`{.Agda} の下での表の正しさは、各 `i < j`{.Agda} に適用した `approxVals`{.Agda} であり、その上界 `i < k`{.Agda} は推移性から従う。
<!--/-->

```agda
          (λ i hi u hu → approxVals k i (<-trans hi hj) u
            (subst (λ t → pr (# i) (u .fst) ∈ᵗ t) qf hu))
```

<!--en-->
Completeness below `j`{.Agda} is `approxEnts`{.Agda}, in the same way.
<!--zh-->
`j`{.Agda} 之下的完全性同样是 `approxEnts`{.Agda}。
<!--ja-->
`j`{.Agda} の下での完全性も、同様に `approxEnts`{.Agda} である。
<!--/-->

```agda
          (λ i hi → subst (λ t → pr (# i) ((relAt i) .fst) ∈ᵗ t) (sym qf)
            (approxEnts k i (<-trans hi hj)))
```

<!--en-->
The equation of the second coordinate completes the hypotheses of `rel-step`{.Agda}.
<!--zh-->
第二坐标的等式补全了 `rel-step`{.Agda} 的假设。
<!--ja-->
第二座標の等式が `rel-step`{.Agda} の仮定を完成させる。
<!--/-->

```agda
          (pr-inj q .snd)
```

<!--en-->
**Lemma** (`approxSet-approx`{.Agda}) The finite table satisfies the approximation formula: the domain is exactly `# k`{.Agda}, by `domAt-intro`{.Agda} applied to `onDom`{.Agda}, and every recorded pair satisfies the step, by `onStep`{.Agda}.
<!--zh-->
**引理** (`approxSet-approx`{.Agda}) 有限表满足逼近公式：定义域恰是 `# k`{.Agda}，这由 `domAt-intro`{.Agda} 作用于 `onDom`{.Agda} 得到；每个被记录的有序对满足这一步，这由 `onStep`{.Agda} 得到。
<!--ja-->
**補題** (`approxSet-approx`{.Agda}) 有限の表は近似の論理式を満たす。定義域がちょうど `# k`{.Agda} であることは `onDom`{.Agda} に `domAt-intro`{.Agda} を適用して得られ、記録された各順序対が一段階を満たすことは `onStep`{.Agda} による。
<!--/-->

```agda
  approxSet-approx : ⟨ γ ⊨ ApproxAt f a ⟩♯
  approxSet-approx = ApproxAt-in f a γ (domAt-intro f a γ onDom) onStep
```

</div>
</details>

<!--en-->
**Lemma** (`relAt-graph`{.Agda}) The graph formula holds for `relAt k`{.Agda} at `# k`{.Agda}: if the entry at `b`{.Agda} is `# k`{.Agda} and the entry at `v`{.Agda} is `relAt k`{.Agda}, then `γ`{.Agda} satisfies `RelGraphAt v b`{.Agda}.
<!--zh-->
**引理** (`relAt-graph`{.Agda}) 图公式对 `# k`{.Agda} 处的 `relAt k`{.Agda} 成立：若 `b`{.Agda} 处的项是 `# k`{.Agda}，`v`{.Agda} 处的项是 `relAt k`{.Agda}，则 `γ`{.Agda} 满足 `RelGraphAt v b`{.Agda}。
<!--ja-->
**補題** (`relAt-graph`{.Agda}) グラフ論理式は `# k`{.Agda} での `relAt k`{.Agda} について成り立つ。`b`{.Agda} の項目が `# k`{.Agda}、`v`{.Agda} の項目が `relAt k`{.Agda} なら、`γ`{.Agda} は `RelGraphAt v b`{.Agda} を満たす。
<!--/-->

```agda
relAt-graph : ∀ {n} (v b : Fin n) (γ : Vec S n) (k : ℕ)
            → (lookup b γ) .fst ≡ # k → (lookup v γ) .fst ≡ (relAt k) .fst
            → ⟨ γ ⊨ RelGraphAt v b ⟩♯
```

<!--en-->
**Proof** The witness of the graph is the finite table `approxSet k`{.Agda}, introduced by `RelGraph-in`{.Agda}. It is an approximation on `# k`{.Agda} by `approxSet-approx`{.Agda}.
<!--zh-->
**证明** 图的见证是有限表 `approxSet k`{.Agda}，由 `RelGraph-in`{.Agda} 引入。由 `approxSet-approx`{.Agda}，它是 `# k`{.Agda} 上的逼近。
<!--ja-->
**証明** グラフの証人は有限の表 `approxSet k`{.Agda} であり、`RelGraph-in`{.Agda} で導入される。`approxSet-approx`{.Agda} により、それは `# k`{.Agda} 上の近似である。
<!--/-->

```agda
relAt-graph v b γ k qb qv = RelGraph-in v b γ (approxSet k)
  (approxSet-approx k zero (suc b) (approxSet k ∷ γ) refl qb)
```

<!--en-->
The step for the value at `v`{.Agda} is `rel-step`{.Agda}, whose hypotheses on the table are `approxVals`{.Agda} and `approxEnts`{.Agda}.
<!--zh-->
`v`{.Agda} 处取值的这一步是 `rel-step`{.Agda}，它关于表的假设由 `approxVals`{.Agda} 与 `approxEnts`{.Agda} 提供。
<!--ja-->
`v`{.Agda} の値についての一段階は `rel-step`{.Agda} であり、表についてのその仮定は `approxVals`{.Agda} と `approxEnts`{.Agda} が与える。
<!--/-->

```agda
  (rel-step (suc v) (suc b) zero (approxSet k ∷ γ) k qb
    (approxVals k) (approxEnts k) qv)
```

<!--en-->
## The family of relations, as one set

The relations `relAt k`{.Agda} form a family indexed by the numerals, and the formula `BeforeAt`{.Agda} will look up a relation in it. The family is the set of the pairs of `# k`{.Agda} and `relAt k`{.Agda} for all `k`{.Agda}. It is not a finite table, since the index ranges over all numerals, so we obtain it by replacement over the internal `ω`{.Agda}. Replacement needs a formula whose values on `ω`{.Agda} are unique and exist, in the sense that the type of values at each argument is contractible, and the pair graph is such a formula: its value at the numeral `# k`{.Agda} is the pair of `# k`{.Agda} and `relAt k`{.Agda}. The result is a set `h`{.Agda} with two properties. Every standard pair belongs to `h`{.Agda}, and any pair in `h`{.Agda} whose first coordinate is `# k`{.Agda} has second coordinate `relAt k`{.Agda}.
<!--zh-->
## 关系族，作为一个集合

关系 `relAt k`{.Agda} 构成一个以数码为索引的族，公式 `BeforeAt`{.Agda} 将在其中查找关系。这个族是所有 `k`{.Agda} 的 `# k`{.Agda} 与 `relAt k`{.Agda} 的有序对所成的集合。它不是有限表，因为下标遍历所有数码，所以我们对内部的 `ω`{.Agda} 用替换来得到它。替换需要这样一条公式：它在 `ω`{.Agda} 上的取值唯一且存在，即每个参数处的取值类型是可缩的；对子图就是这样的公式，它在数码 `# k`{.Agda} 处的取值是 `# k`{.Agda} 与 `relAt k`{.Agda} 的有序对。结果是一个集合 `h`{.Agda}，它有两条性质。每个标准有序对都属于 `h`{.Agda}；`h`{.Agda} 中第一坐标为 `# k`{.Agda} 的有序对，其第二坐标是 `relAt k`{.Agda}。
<!--ja-->
## 関係の族を一つの集合にする

関係 `relAt k`{.Agda} は数項で添字づけられた族をなし、論理式 `BeforeAt`{.Agda} はその中から関係を調べる。この族は、すべての `k`{.Agda} についての `# k`{.Agda} と `relAt k`{.Agda} の順序対の集合である。添字がすべての数項を動くので有限の表ではなく、内部の `ω`{.Agda} 上の置換で得る。置換には、`ω`{.Agda} 上での値が一意に存在する論理式、すなわち各引数での値の型が可縮であるような論理式が必要であり、対のグラフがそれである。数項 `# k`{.Agda} での値は、`# k`{.Agda} と `relAt k`{.Agda} の順序対である。結果は集合 `h`{.Agda} で、二つの性質をもつ。標準的な順序対はすべて `h`{.Agda} に属する。そして `h`{.Agda} の順序対で第一座標が `# k`{.Agda} のものは、第二座標が `relAt k`{.Agda} である。
<!--/-->

<!--en-->
**Construction** (`famBuild`{.Agda}) For a formula `φ`{.Agda} identified with the pair graph, `famBuild`{.Agda} returns a constructible set `h`{.Agda} with the two properties. The formula is passed as a variable together with an equation identifying it with the pair graph.
<!--zh-->
**构造** (`famBuild`{.Agda}) 对与对子图等同的公式 `φ`{.Agda}，`famBuild`{.Agda} 返回具有这两条性质的可构造集合 `h`{.Agda}。公式作为变量，连同把它与对子图等同起来的等式，一起传入。
<!--ja-->
**構成** (`famBuild`{.Agda}) 対のグラフと同定された論理式 `φ`{.Agda} について、`famBuild`{.Agda} はこの二つの性質をもつ構成可能集合 `h`{.Agda} を返す。論理式は変数として、それを対のグラフと同定する等式とともに渡される。
<!--/-->

```agda
private
  famBuild : (φ : Formula S 2) → φ ≡ PairRelGraphAt zero (suc zero)
           → Σ[ h ∶ S ]
```

<!--en-->
The first property: every standard pair belongs to `h`{.Agda}.
<!--zh-->
第一条性质：每个标准有序对都属于 `h`{.Agda}。
<!--ja-->
第一の性質。標準的な順序対はすべて `h`{.Agda} に属する。
<!--/-->

```agda
               ( ((k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ h .fst)
```

<!--en-->
The second property: if the first coordinate of a pair in `h`{.Agda} is `# k`{.Agda}, the second coordinate is `relAt k`{.Agda}.
<!--zh-->
第二条性质：若 `h`{.Agda} 中某个有序对的第一坐标是 `# k`{.Agda}，则第二坐标是 `relAt k`{.Agda}。
<!--ja-->
第二の性質。`h`{.Agda} の順序対の第一座標が `# k`{.Agda} なら、第二座標は `relAt k`{.Agda} である。
<!--/-->

```agda
               × ((cS rS : S) (k : ℕ) → cS .fst ≡ # k
                  → pr (cS .fst) (rS .fst) ∈ᵗ h .fst → rS .fst ≡ (relAt k) .fst) )
```

<!--en-->
**Proof** The set is the replacement set `r`{.Agda} defined below, and the two properties are `inFam`{.Agda} and `outFam`{.Agda}.
<!--zh-->
**证明** 这个集合是下面定义的替换集合 `r`{.Agda}，两条性质是 `inFam`{.Agda} 与 `outFam`{.Agda}。
<!--ja-->
**証明** この集合は、以下で定義する置換の集合 `r`{.Agda} であり、二つの性質は `inFam`{.Agda} と `outFam`{.Agda} である。
<!--/-->

```agda
  famBuild φ qφ = r .fst .fst , (inFam , outFam)
    where
```

<!--en-->
Replacement over `ωʟ`{.Agda} asks, for each argument `c`{.Agda} in `ωʟ`{.Agda}, that the type of the values `y`{.Agda} satisfying `φ`{.Agda} be contractible. This is `fc`{.Agda}.
<!--zh-->
对 `ωʟ`{.Agda} 的替换要求：对 `ωʟ`{.Agda} 中的每个参数 `c`{.Agda}，满足 `φ`{.Agda} 的取值 `y`{.Agda} 所成的类型是可缩的。这就是 `fc`{.Agda}。
<!--ja-->
`ωʟ`{.Agda} 上の置換は、`ωʟ`{.Agda} の各引数 `c`{.Agda} について、`φ`{.Agda} を満たす値 `y`{.Agda} の型が可縮であることを要求する。これが `fc`{.Agda} である。
<!--/-->

```agda
    fc : (c : S) → ⟨ c ∈ˢ ωʟ ⟩♯
       → isContr (Σ[ y ∶ S ] ⟨ (y ∷ c ∷ []) ⊨ φ ⟩♯)
```

<!--en-->
The lemma `mereFunct`{.Agda} reduces contractibility to the existence of a unique value under a sheaf existential. The membership of `c`{.Agda} in `ωʟ`{.Agda} presents `c`{.Agda} as a numeral `# j`{.Agda}, again under a sheaf existential (`ω→`{.Agda}), and `map♯`{.Agda} treats each case.
<!--zh-->
引理 `mereFunct`{.Agda} 把可缩性化归为层化存在量化之下存在唯一的取值。`c`{.Agda} 属于 `ωʟ`{.Agda} 把 `c`{.Agda} 呈现为数码 `# j`{.Agda}，仍在层化存在量化之下 (`ω→`{.Agda})，`map♯`{.Agda} 处理每种情形。
<!--ja-->
補題 `mereFunct`{.Agda} は、可縮性を、層化存在量化の下での一意な値の存在に帰着させる。`c`{.Agda} が `ωʟ`{.Agda} に属することは、`c`{.Agda} をやはり層化存在量化の下で数項 `# j`{.Agda} として提示し (`ω→`{.Agda})、`map♯`{.Agda} が各場合を扱う。
<!--/-->

```agda
    fc c c∈ = mereFunct φ c (map♯ atK (ω→ c∈))
      where
```

<!--en-->
For a numeral `c = # j`{.Agda}, the type states that some value satisfies `φ`{.Agda} and that every value satisfying `φ`{.Agda} equals it.
<!--zh-->
对数码 `c = # j`{.Agda}，这个类型说：某个取值满足 `φ`{.Agda}，并且每个满足 `φ`{.Agda} 的取值都等于它。
<!--ja-->
数項 `c = # j`{.Agda} について、この型は、ある値が `φ`{.Agda} を満たし、`φ`{.Agda} を満たすすべての値がそれに等しいと述べる。
<!--/-->

```agda
      atK : Σ[ j ∶ ℕ ] (c .fst ≡ # j)
          → Σ[ y ∶ S ] ( ⟨ (y ∷ c ∷ []) ⊨ φ ⟩♯
                       × ((y' : S) → ⟨ (y' ∷ c ∷ []) ⊨ φ ⟩♯ → y' ≡ y) )
```

<!--en-->
The value is the pair `prS c (relAt j)`{.Agda}. We have to show that it satisfies `φ`{.Agda} and that it is unique.
<!--zh-->
这个取值是有序对 `prS c (relAt j)`{.Agda}。我们要证明它满足 `φ`{.Agda}，并且是唯一的。
<!--ja-->
値は順序対 `prS c (relAt j)`{.Agda} である。それが `φ`{.Agda} を満たし、一意であることを示さなければならない。
<!--/-->

```agda
      atK (j , qc) = prS c (relAt j) , (holds , only)
        where
```

<!--en-->
The pair satisfies `φ`{.Agda} by `PairRelGraph-in`{.Agda}. It needs the equation of the pair, which is `prS-fst`{.Agda}.
<!--zh-->
由 `PairRelGraph-in`{.Agda}，这个有序对满足 `φ`{.Agda}。它需要有序对的等式，即 `prS-fst`{.Agda}。
<!--ja-->
この順序対は `PairRelGraph-in`{.Agda} により `φ`{.Agda} を満たす。それには順序対の等式、すなわち `prS-fst`{.Agda} が必要である。
<!--/-->

```agda
        holds : ⟨ (prS c (relAt j) ∷ c ∷ []) ⊨ φ ⟩♯
        holds = PairRelGraph-in zero (suc zero)
          (prS c (relAt j) ∷ c ∷ []) φ qφ (relAt j)
          (prS-fst c (relAt j))
```

<!--en-->
It also needs the graph formula for `relAt j`{.Agda} at `c = # j`{.Agda}, in the environment extended by `relAt j`{.Agda}, which is `relAt-graph`{.Agda}.
<!--zh-->
它还需要 `relAt j`{.Agda} 在 `c = # j`{.Agda} 处的图公式，在由 `relAt j`{.Agda} 扩张的环境中，这就是 `relAt-graph`{.Agda}。
<!--ja-->
さらに、`relAt j`{.Agda} で拡張した環境での、`c = # j`{.Agda} における `relAt j`{.Agda} についてのグラフ論理式、すなわち `relAt-graph`{.Agda} が必要である。
<!--/-->

```agda
          (relAt-graph zero (sh2 zero)
            (relAt j ∷ prS c (relAt j) ∷ c ∷ [])
            j qc refl)
```

<!--en-->
For uniqueness, let `y'`{.Agda} satisfy `φ`{.Agda}. The goal is an equality in `S`{.Agda}, which is null, and elements of `S`{.Agda} are equal when their underlying sets are, because constructibility is a proposition. The reading `PairRelGraph-out`{.Agda} presents `y'`{.Agda} as a pair of `c`{.Agda} with a value `z`{.Agda} of the graph, under a sheaf existential, which `recPath`{.Agda} opens.
<!--zh-->
关于唯一性，设 `y'`{.Agda} 满足 `φ`{.Agda}。目标是 `S`{.Agda} 中的等式，它是零化的；由于可构造性是命题，`S`{.Agda} 的元素在底层集合相等时就相等。读取引理 `PairRelGraph-out`{.Agda} 在层化存在量化之下，把 `y'`{.Agda} 呈现为 `c`{.Agda} 与图的一个取值 `z`{.Agda} 所成的有序对，`recPath`{.Agda} 打开它。
<!--ja-->
一意性については、`y'`{.Agda} が `φ`{.Agda} を満たすとする。ゴールは `S`{.Agda} の等式で零化命題であり、構成可能性は命題なので、`S`{.Agda} の要素は基礎となる集合が等しければ等しい。読解 `PairRelGraph-out`{.Agda} が、層化存在量化の下で `y'`{.Agda} を `c`{.Agda} とグラフの値 `z`{.Agda} の順序対として提示し、`recPath`{.Agda} がそれを開く。
<!--/-->

```agda
        only : (y' : S) → ⟨ (y' ∷ c ∷ []) ⊨ φ ⟩♯ → y' ≡ prS c (relAt j)
        only y' h = Σ≡Prop (λ t → (isL t) .snd)
          (recPath (y' .fst) ((prS c (relAt j)) .fst) read
            (PairRelGraph-out zero (suc zero) (y' ∷ c ∷ []) φ qφ h))
```

<!--en-->
The reading is a function from the host-level data `PairOf`{.Agda} to the equation.
<!--zh-->
这个读取是一个函数，从元理论一侧的数据 `PairOf`{.Agda} 到所要的等式。
<!--ja-->
この読解は、メタ理論側のデータ `PairOf`{.Agda} から等式への関数である。
<!--/-->

```agda
          where
          read : PairOf zero (suc zero) (y' ∷ c ∷ []) φ qφ
               → y' .fst ≡ (prS c (relAt j)) .fst
```

<!--en-->
The value `z`{.Agda} is `relAt j`{.Agda} by `rel-only`{.Agda}, since the graph formula holds for `z`{.Agda} at `c = # j`{.Agda}. So `y'`{.Agda} is the pair of `c`{.Agda} and `relAt j`{.Agda}, which is the underlying set of `prS c (relAt j)`{.Agda}.
<!--zh-->
由 `rel-only`{.Agda}，取值 `z`{.Agda} 就是 `relAt j`{.Agda}，因为图公式在 `c = # j`{.Agda} 处对 `z`{.Agda} 成立。所以 `y'`{.Agda} 是 `c`{.Agda} 与 `relAt j`{.Agda} 的有序对，也就是 `prS c (relAt j)`{.Agda} 的底层集合。
<!--ja-->
`rel-only`{.Agda} により、値 `z`{.Agda} は `relAt j`{.Agda} である。グラフ論理式が `c = # j`{.Agda} で `z`{.Agda} について成り立つからである。したがって `y'`{.Agda} は `c`{.Agda} と `relAt j`{.Agda} の順序対であり、これは `prS c (relAt j)`{.Agda} の基礎となる集合である。
<!--/-->

```agda
          read (z , (q , hg)) =
              q
            ∙ cong (pr (c .fst))
                (rel-only zero (sh2 zero) (z ∷ y' ∷ c ∷ []) j qc hg)
            ∙ sym (prS-fst c (relAt j))
```

<!--en-->
The replacement lemma `hasReplacementL`{.Agda} applied to `fc`{.Agda} gives the set `r`{.Agda}, whose members are exactly the values `y`{.Agda} for which some `c`{.Agda} in `ωʟ`{.Agda} satisfies `φ`{.Agda} with `y`{.Agda}.
<!--zh-->
把替换引理 `hasReplacementL`{.Agda} 应用于 `fc`{.Agda}，得到集合 `r`{.Agda}，它的元素恰是这样的取值 `y`{.Agda}：`ωʟ`{.Agda} 中某个 `c`{.Agda} 使 `y`{.Agda} 满足 `φ`{.Agda}。
<!--ja-->
置換の補題 `hasReplacementL`{.Agda} を `fc`{.Agda} に適用すると集合 `r`{.Agda} が得られる。その要素はちょうど、`ωʟ`{.Agda} のある `c`{.Agda} について `y`{.Agda} が `φ`{.Agda} を満たすような値 `y`{.Agda} である。
<!--/-->

```agda
    r : isContr (SetOf (λ y → ∃̃[ c ∶ S ] (c ∈ˢ ωʟ) ∧̃ ((y ∷ c ∷ []) ⊨ φ)))
    r = hasReplacementL ωʟ φ fc
```

<!--en-->
Every standard pair belongs to `r`{.Agda}. The specification of replacement is used with the witness `numS k`{.Agda}, its membership in `ωʟ`{.Agda} and the satisfaction of `φ`{.Agda}, and the packaged pair is then moved to its underlying pair.
<!--zh-->
每个标准有序对都属于 `r`{.Agda}。使用替换的规格时，见证取 `numS k`{.Agda}，连同它属于 `ωʟ`{.Agda} 和 `φ`{.Agda} 的满足，再把封装后的有序对移到它的底层有序对。
<!--ja-->
標準的な順序対はすべて `r`{.Agda} に属する。置換の仕様を、証人 `numS k`{.Agda}、それが `ωʟ`{.Agda} に属すること、`φ`{.Agda} の充足とともに使い、包んだ順序対を基礎となる順序対へ移す。
<!--/-->

```agda
    inFam : (k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ (r .fst .fst) .fst
    inFam k = subst (λ t → t ∈ᵗ (r .fst .fst) .fst) qe
      (subst ⟨_⟩♯ (sym (r .fst .snd (prS (numS k) (relAt k))))
        ∣ numS k , (inω , holds) ∣♯)
```

<!--en-->
Moving the pair to its underlying pair is the equation `qe`{.Agda}, which combines `prS-fst`{.Agda} and `numS-fst`{.Agda}.
<!--zh-->
把有序对移到它的底层有序对，用的是等式 `qe`{.Agda}，它把 `prS-fst`{.Agda} 与 `numS-fst`{.Agda} 合起来。
<!--ja-->
順序対を基礎となる順序対へ移すのは等式 `qe`{.Agda} であり、これは `prS-fst`{.Agda} と `numS-fst`{.Agda} を合わせたものである。
<!--/-->

```agda
      where
      qe : (prS (numS k) (relAt k)) .fst ≡ pr (# k) ((relAt k) .fst)
      qe = prS-fst (numS k) (relAt k)
         ∙ cong (λ t → pr t ((relAt k) .fst)) (numS-fst k)
```

<!--en-->
The numeral `numS k`{.Agda} belongs to `ωʟ`{.Agda}, because `# k`{.Agda} belongs to `ω`{.Agda}.
<!--zh-->
数码 `numS k`{.Agda} 属于 `ωʟ`{.Agda}，因为 `# k`{.Agda} 属于 `ω`{.Agda}。
<!--ja-->
数項 `numS k`{.Agda} は `ωʟ`{.Agda} に属する。`# k`{.Agda} が `ω`{.Agda} に属するからである。
<!--/-->

```agda
      inω : ⟨ numS k ∈ˢ ωʟ ⟩♯
      inω = subst (λ t → t ∈ᵗ ω) (sym (numS-fst k)) (#∈ω k)
```

<!--en-->
The pair satisfies `φ`{.Agda} for the same reason as in `fc`{.Agda}, by `PairRelGraph-in`{.Agda} and `relAt-graph`{.Agda}.
<!--zh-->
这个有序对满足 `φ`{.Agda}，理由与 `fc`{.Agda} 中相同，即 `PairRelGraph-in`{.Agda} 与 `relAt-graph`{.Agda}。
<!--ja-->
この順序対が `φ`{.Agda} を満たすのは `fc`{.Agda} と同じ理由、すなわち `PairRelGraph-in`{.Agda} と `relAt-graph`{.Agda} による。
<!--/-->

```agda
      holds : ⟨ (prS (numS k) (relAt k) ∷ numS k ∷ []) ⊨ φ ⟩♯
      holds = PairRelGraph-in zero (suc zero)
        (prS (numS k) (relAt k) ∷ numS k ∷ []) φ qφ (relAt k)
        (prS-fst (numS k) (relAt k))
```

<!--en-->
The graph formula for `relAt k`{.Agda} at `# k`{.Agda} is again `relAt-graph`{.Agda}.
<!--zh-->
`relAt k`{.Agda} 在 `# k`{.Agda} 处的图公式同样是 `relAt-graph`{.Agda}。
<!--ja-->
`# k`{.Agda} での `relAt k`{.Agda} についてのグラフ論理式も、やはり `relAt-graph`{.Agda} である。
<!--/-->

```agda
        (relAt-graph zero (sh2 zero)
          (relAt k ∷ prS (numS k) (relAt k) ∷ numS k ∷ []) k (numS-fst k) refl)
```

<!--en-->
For the second property, let a pair of `cS`{.Agda} and `rS`{.Agda}, with `cS`{.Agda} equal to `# k`{.Agda}, belong to `r`{.Agda}. We must show that `rS`{.Agda} is `relAt k`{.Agda}.
<!--zh-->
关于第二条性质，设 `cS`{.Agda} 与 `rS`{.Agda} 的有序对属于 `r`{.Agda}，其中 `cS`{.Agda} 等于 `# k`{.Agda}。我们要证明 `rS`{.Agda} 是 `relAt k`{.Agda}。
<!--ja-->
第二の性質については、`cS`{.Agda} が `# k`{.Agda} に等しく、`cS`{.Agda} と `rS`{.Agda} の順序対が `r`{.Agda} に属するとする。`rS`{.Agda} が `relAt k`{.Agda} であることを示さなければならない。
<!--/-->

```agda
    outFam : (cS rS : S) (k : ℕ) → cS .fst ≡ # k
           → pr (cS .fst) (rS .fst) ∈ᵗ (r .fst .fst) .fst
           → rS .fst ≡ (relAt k) .fst
```

<!--en-->
The goal is an equality of sets, which is null. The specification of replacement presents the pair as a satisfaction of `φ`{.Agda} for some `d`{.Agda} in `ωʟ`{.Agda}, under a sheaf existential, and `recPath`{.Agda} opens it.
<!--zh-->
目标是集合的等式，它是零化的。替换的规格在层化存在量化之下，把这个有序对呈现为对 `ωʟ`{.Agda} 中某个 `d`{.Agda} 满足 `φ`{.Agda}，`recPath`{.Agda} 打开它。
<!--ja-->
ゴールは集合の等式で零化命題である。置換の仕様が、層化存在量化の下でこの順序対を、`ωʟ`{.Agda} のある `d`{.Agda} についての `φ`{.Agda} の充足として提示し、`recPath`{.Agda} がそれを開く。
<!--/-->

```agda
    outFam cS rS k qc h =
      recPath (rS .fst) ((relAt k) .fst) atD
        (subst ⟨_⟩♯ (r .fst .snd (prS cS rS))
          (subst (λ t → t ∈ᵗ (r .fst .fst) .fst) (sym (prS-fst cS rS)) h))
```

<!--en-->
The helper `atD`{.Agda} treats such a `d`{.Agda}.
<!--zh-->
辅助函数 `atD`{.Agda} 处理这样的 `d`{.Agda}。
<!--ja-->
補助関数 `atD`{.Agda} はこのような `d`{.Agda} を扱う。
<!--/-->

```agda
      where
      atD : Σ[ d ∶ S ] ( ⟨ d ∈ˢ ωʟ ⟩♯ × ⟨ (prS cS rS ∷ d ∷ []) ⊨ φ ⟩♯ )
          → rS .fst ≡ (relAt k) .fst
```

<!--en-->
Satisfaction of `φ`{.Agda} is read by `PairRelGraph-out`{.Agda} as the pair of `d`{.Agda} with a value `z`{.Agda} of the graph, under a sheaf existential, which `recPath`{.Agda} opens again.
<!--zh-->
对 `φ`{.Agda} 的满足，由 `PairRelGraph-out`{.Agda} 在层化存在量化之下读作 `d`{.Agda} 与图的一个取值 `z`{.Agda} 的有序对，`recPath`{.Agda} 再次打开它。
<!--ja-->
`φ`{.Agda} の充足は、`PairRelGraph-out`{.Agda} により、層化存在量化の下で `d`{.Agda} とグラフの値 `z`{.Agda} の順序対として読まれ、`recPath`{.Agda} が再びそれを開く。
<!--/-->

```agda
      atD (d , (d∈ , hp)) = recPath (rS .fst) ((relAt k) .fst) read
        (PairRelGraph-out zero (suc zero) (prS cS rS ∷ d ∷ []) φ qφ hp)
        where
```

<!--en-->
Again the reading is a function from the host-level data.
<!--zh-->
这里读取同样是一个函数，从元理论一侧的数据出发。
<!--ja-->
ここでも読解は、メタ理論側のデータからの関数である。
<!--/-->

```agda
        read : PairOf zero (suc zero) (prS cS rS ∷ d ∷ []) φ qφ
             → rS .fst ≡ (relAt k) .fst
```

<!--en-->
Injectivity of pairing identifies the second coordinate `rS`{.Agda} with `z`{.Agda}, and `rel-only`{.Agda} identifies `z`{.Agda} with `relAt k`{.Agda}, at the index `d`{.Agda} equal to `# k`{.Agda}.
<!--zh-->
有序对的单射性把第二坐标 `rS`{.Agda} 与 `z`{.Agda} 等同起来，`rel-only`{.Agda} 再把 `z`{.Agda} 与 `relAt k`{.Agda} 等同起来，此时下标 `d`{.Agda} 等于 `# k`{.Agda}。
<!--ja-->
順序対の単射性が第二座標 `rS`{.Agda} を `z`{.Agda} と同定し、`rel-only`{.Agda} が `z`{.Agda} を `relAt k`{.Agda} と同定する。このとき添字 `d`{.Agda} は `# k`{.Agda} に等しい。
<!--/-->

```agda
        read (z , (q , hg)) = pr-inj q' .snd
          ∙ rel-only zero (sh2 zero) (z ∷ prS cS rS ∷ d ∷ []) k qd hg
          where
```

<!--en-->
The equation of the pairs gives the equation of the coordinates, and the first coordinate identifies `d`{.Agda} with `# k`{.Agda}.
<!--zh-->
有序对的等式给出坐标的等式，第一坐标把 `d`{.Agda} 与 `# k`{.Agda} 等同起来。
<!--ja-->
順序対の等式が座標の等式を与え、第一座標が `d`{.Agda} を `# k`{.Agda} と同定する。
<!--/-->

```agda
          q' : pr (cS .fst) (rS .fst) ≡ pr (d .fst) (z .fst)
          q' = sym (prS-fst cS rS) ∙ q
          qd : d .fst ≡ # k
          qd = sym (pr-inj q' .fst) ∙ qc
```

<!--en-->
**Definition** (`beforeFam`{.Agda}) The family is the set that `famBuild`{.Agda} returns for the pair graph, and its definition is opaque.
<!--zh-->
**定义** (`beforeFam`{.Agda}) 这个族是 `famBuild`{.Agda} 对对子图返回的集合，它的定义是不透明的。
<!--ja-->
**定義** (`beforeFam`{.Agda}) この族は、`famBuild`{.Agda} が対のグラフについて返す集合であり、その定義は不透明である。
<!--/-->

```agda
opaque
  beforeFam : S
  beforeFam = famBuild (PairRelGraphAt zero (suc zero)) refl .fst
```

<!--en-->
**Lemma** (`beforeFam-in`{.Agda}) Every standard pair of `# k`{.Agda} and `relAt k`{.Agda} belongs to the family. This is the first property of `famBuild`{.Agda}.
<!--zh-->
**引理** (`beforeFam-in`{.Agda}) `# k`{.Agda} 与 `relAt k`{.Agda} 的每个标准有序对都属于这个族。这是 `famBuild`{.Agda} 的第一条性质。
<!--ja-->
**補題** (`beforeFam-in`{.Agda}) `# k`{.Agda} と `relAt k`{.Agda} の標準的な順序対はすべてこの族に属する。これは `famBuild`{.Agda} の第一の性質である。
<!--/-->

```agda
  beforeFam-in : (k : ℕ) → pr (# k) ((relAt k) .fst) ∈ᵗ beforeFam .fst
  beforeFam-in = famBuild (PairRelGraphAt zero (suc zero)) refl .snd .fst
```

<!--en-->
**Lemma** (`beforeFam-out`{.Agda}) Conversely, a pair in the family whose first coordinate is `# k`{.Agda} has second coordinate `relAt k`{.Agda}. This is the second property of `famBuild`{.Agda}.
<!--zh-->
**引理** (`beforeFam-out`{.Agda}) 反过来，族中第一坐标为 `# k`{.Agda} 的有序对，其第二坐标是 `relAt k`{.Agda}。这是 `famBuild`{.Agda} 的第二条性质。
<!--ja-->
**補題** (`beforeFam-out`{.Agda}) 逆に、族の順序対で第一座標が `# k`{.Agda} のものは、第二座標が `relAt k`{.Agda} である。これは `famBuild`{.Agda} の第二の性質である。
<!--/-->

```agda
  beforeFam-out : (cS rS : S) (k : ℕ) → cS .fst ≡ # k
                → pr (cS .fst) (rS .fst) ∈ᵗ beforeFam .fst
                → rS .fst ≡ (relAt k) .fst
  beforeFam-out = famBuild (PairRelGraphAt zero (suc zero)) refl .snd .snd
```

<!--en-->
## The formula for lookup, and the order on codes

With the family as one set, looking up the relation of a numeral is a formula. The formula `BeforeAt b x y`{.Agda} says that there is a relation `r`{.Agda} such that the pair of the entry at `b`{.Agda} with `r`{.Agda} belongs to the family, which is the constant `beforeFam`{.Agda}, and the pair of the entries at `x`{.Agda} and `y`{.Agda} belongs to `r`{.Agda}. It is correct in the following sense: if the entry at `b`{.Agda} is `# m`{.Agda} and the entries at `x`{.Agda} and `y`{.Agda} belong to `finiteStage m`{.Agda}, then `γ`{.Agda} satisfies `BeforeAt b x y`{.Agda} exactly when `before m`{.Agda} holds between them.
<!--zh-->
## 查找的公式与码上的序

有了作为一个集合的族，查找某个数码处的关系就是一条公式。公式 `BeforeAt b x y`{.Agda} 说：存在一个关系 `r`{.Agda}，使 `b`{.Agda} 处的项与 `r`{.Agda} 的有序对属于这个族 (族是常元 `beforeFam`{.Agda})，并且 `x`{.Agda} 与 `y`{.Agda} 处的项的有序对属于 `r`{.Agda}。它在如下意义下是正确的：若 `b`{.Agda} 处的项是 `# m`{.Agda}，`x`{.Agda} 与 `y`{.Agda} 处的项属于 `finiteStage m`{.Agda}，则 `γ`{.Agda} 满足 `BeforeAt b x y`{.Agda}，当且仅当它们之间有 `before m`{.Agda}。
<!--ja-->
## 参照の論理式と符号上の順序

族が一つの集合になったので、数項での関係を調べることは論理式で表せる。論理式 `BeforeAt b x y`{.Agda} は、関係 `r`{.Agda} があって、`b`{.Agda} の項目と `r`{.Agda} の順序対が族 (定数 `beforeFam`{.Agda}) に属し、`x`{.Agda} と `y`{.Agda} の項目の順序対が `r`{.Agda} に属することを述べる。それは次の意味で正しい。`b`{.Agda} の項目が `# m`{.Agda} で、`x`{.Agda} と `y`{.Agda} の項目が `finiteStage m`{.Agda} に属するとき、`γ`{.Agda} が `BeforeAt b x y`{.Agda} を満たすのは、それらの間で `before m`{.Agda} が成り立つときであり、そのときに限る。
<!--/-->

<!--en-->
**Definition** (`BeforeAt`{.Agda}) The formula applies the family to the entry at `b`{.Agda} with `appC`{.Agda} and the relation to the entries at `x`{.Agda} and `y`{.Agda} with `appAt`{.Agda}. The relation is a bound variable, and its definition is opaque.
<!--zh-->
**定义** (`BeforeAt`{.Agda}) 公式用 `appC`{.Agda} 把族作用于 `b`{.Agda} 处的项，再用 `appAt`{.Agda} 把关系作用于 `x`{.Agda} 与 `y`{.Agda} 处的项。关系是一个约束变元，公式的定义是不透明的。
<!--ja-->
**定義** (`BeforeAt`{.Agda}) 論理式は、族を `b`{.Agda} の項目に `appC`{.Agda} で、関係を `x`{.Agda} と `y`{.Agda} の項目に `appAt`{.Agda} で適用する。関係は束縛変数であり、定義は不透明である。
<!--/-->

```agda
opaque
  BeforeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
  BeforeAt b x y =
    ∃̇ ( appC beforeFam (suc b) zero ∧̇ appAt zero (suc x) (suc y) )
```

<!--en-->
The correctness is proved for positions `b`{.Agda}, `x`{.Agda} and `y`{.Agda}, an environment `γ`{.Agda}, an index `m`{.Agda} with the equation `qb`{.Agda} saying that the entry at `b`{.Agda} is `# m`{.Agda}, and the memberships `hx`{.Agda} and `hy`{.Agda} of the other two entries in `finiteStage m`{.Agda}.
<!--zh-->
正确性对位置 `b`{.Agda}、`x`{.Agda} 与 `y`{.Agda}、一个环境 `γ`{.Agda}、一个下标 `m`{.Agda}、说明 `b`{.Agda} 处的项是 `# m`{.Agda} 的等式 `qb`{.Agda}，以及另外两项属于 `finiteStage m`{.Agda} 的证明 `hx`{.Agda} 与 `hy`{.Agda} 来证明。
<!--ja-->
正しさは、位置 `b`{.Agda}、`x`{.Agda}、`y`{.Agda}、環境 `γ`{.Agda}、添字 `m`{.Agda}、`b`{.Agda} の項目が `# m`{.Agda} であることを述べる等式 `qb`{.Agda}、そして他の二つの項目が `finiteStage m`{.Agda} に属するという `hx`{.Agda} と `hy`{.Agda} について証明される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
         (qb : (lookup b γ) .fst ≡ # m)
         (hx : (lookup x γ) .fst ∈ᵗ finiteStage m)
         (hy : (lookup y γ) .fst ∈ᵗ finiteStage m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The goal is the proposition `before m`{.Agda} between the entries at `x`{.Agda} and `y`{.Agda}.
<!--zh-->
目标是 `x`{.Agda} 与 `y`{.Agda} 处的项之间的命题 `before m`{.Agda}。
<!--ja-->
ゴールは、`x`{.Agda} と `y`{.Agda} の項目の間の命題 `before m`{.Agda} である。
<!--/-->

```agda
  private
    Goal : Type (ℓ-suc ℓ)
    Goal = ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
```

<!--en-->
The data of the existential quantifier is a relation `r`{.Agda} together with the two applications: of the family to the entry at `b`{.Agda}, and of `r`{.Agda} to the entries at `x`{.Agda} and `y`{.Agda}.
<!--zh-->
存在量词的数据是一个关系 `r`{.Agda}，连同两个作用：族作用于 `b`{.Agda} 处的项，以及 `r`{.Agda} 作用于 `x`{.Agda} 与 `y`{.Agda} 处的项。
<!--ja-->
存在量化子のデータは関係 `r`{.Agda} と二つの適用、すなわち族の `b`{.Agda} の項目への適用と、`r`{.Agda} の `x`{.Agda} と `y`{.Agda} の項目への適用である。
<!--/-->

```agda
    AtR : Type (ℓ-suc ℓ)
    AtR = Σ[ r ∶ S ]
      ( ⟨ (r ∷ γ) ⊨ appC beforeFam (suc b) zero ⟩♯
      × ⟨ (r ∷ γ) ⊨ appAt zero (suc x) (suc y) ⟩♯ )
```

<!--en-->
The helper `atR`{.Agda} reads this data. The relation is `relAt m`{.Agda} (shown below), and `relAt-rep`{.Agda} turns the membership of the pair of the two entries in `relAt m`{.Agda} into `before m`{.Agda}.
<!--zh-->
辅助函数 `atR`{.Agda} 读取这些数据。关系是 `relAt m`{.Agda} (见下)，`relAt-rep`{.Agda} 把两项的有序对属于 `relAt m`{.Agda} 化为 `before m`{.Agda}。
<!--ja-->
補助関数 `atR`{.Agda} はこのデータを読む。関係は `relAt m`{.Agda} であり (以下に示す)、`relAt-rep`{.Agda} が、二つの項目の順序対が `relAt m`{.Agda} に属することを `before m`{.Agda} に変える。
<!--/-->

```agda
    atR : AtR → Goal
    atR (r , (happ , hmem)) =
```

<!--en-->
The membership of the pair in `r`{.Agda} comes from the adequacy of `appAt`{.Agda}, and `r`{.Agda} is rewritten to `relAt m`{.Agda} by the equation `qr`{.Agda}.
<!--zh-->
有序对属于 `r`{.Agda}，由 `appAt`{.Agda} 的充分性得到，而 `r`{.Agda} 由等式 `qr`{.Agda} 改写为 `relAt m`{.Agda}。
<!--ja-->
順序対が `r`{.Agda} に属することは `appAt`{.Agda} の妥当性から得られ、`r`{.Agda} は等式 `qr`{.Agda} により `relAt m`{.Agda} に書き換えられる。
<!--/-->

```agda
      relAt-rep m ((lookup x γ) .fst) ((lookup y γ) .fst) hx hy
        (subst (λ t → pr ((lookup x γ) .fst) ((lookup y γ) .fst) ∈ᵗ t) qr
          (subst ⟨_⟩♯ (appAt-adequate zero (suc x) (suc y) (r ∷ γ)) hmem))
```

<!--en-->
The application of the family gives the membership `hf`{.Agda} of the pair of `# m`{.Agda} and `r`{.Agda} in `beforeFam`{.Agda}, by the adequacy of `appC`{.Agda}.
<!--zh-->
族的作用，由 `appC`{.Agda} 的充分性，给出 `# m`{.Agda} 与 `r`{.Agda} 的有序对属于 `beforeFam`{.Agda} 的成员关系 `hf`{.Agda}。
<!--ja-->
族の適用は、`appC`{.Agda} の妥当性により、`# m`{.Agda} と `r`{.Agda} の順序対が `beforeFam`{.Agda} に属するという所属 `hf`{.Agda} を与える。
<!--/-->

```agda
      where
      hf : pr ((lookup b γ) .fst) (r .fst) ∈ᵗ beforeFam .fst
      hf = subst ⟨_⟩♯ (appC-adequate beforeFam (suc b) zero (r ∷ γ)) happ
```

<!--en-->
Then `beforeFam-out`{.Agda} identifies `r`{.Agda} with `relAt m`{.Agda}.
<!--zh-->
于是 `beforeFam-out`{.Agda} 把 `r`{.Agda} 与 `relAt m`{.Agda} 等同起来。
<!--ja-->
すると `beforeFam-out`{.Agda} が `r`{.Agda} を `relAt m`{.Agda} と同定する。
<!--/-->

```agda
      qr : r .fst ≡ (relAt m) .fst
      qr = beforeFam-out (lookup b γ) r m qb hf
```

<!--en-->
The two directions look inside the opaque definition of `BeforeAt`{.Agda}, so they unfold it.
<!--zh-->
两个方向都要看进 `BeforeAt`{.Agda} 的不透明定义，所以展开它。
<!--ja-->
二つの方向は `BeforeAt`{.Agda} の不透明な定義の中を見るので、それを展開する。
<!--/-->

```agda
  opaque
    unfolding BeforeAt
```

<!--en-->
**Lemma** (`BeforeAt-out`{.Agda}) If `γ`{.Agda} satisfies `BeforeAt b x y`{.Agda}, then `before m`{.Agda} holds between the entries at `x`{.Agda} and `y`{.Agda}.
<!--zh-->
**引理** (`BeforeAt-out`{.Agda}) 若 `γ`{.Agda} 满足 `BeforeAt b x y`{.Agda}，则 `x`{.Agda} 与 `y`{.Agda} 处的项之间有 `before m`{.Agda}。
<!--ja-->
**補題** (`BeforeAt-out`{.Agda}) `γ`{.Agda} が `BeforeAt b x y`{.Agda} を満たすなら、`x`{.Agda} と `y`{.Agda} の項目の間で `before m`{.Agda} が成り立つ。
<!--/-->

```agda
    BeforeAt-out : ⟨ γ ⊨ BeforeAt b x y ⟩♯
                 → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
```

<!--en-->
**Proof** The target is null by `nullBefore`{.Agda}, so `rec♯`{.Agda} opens the sheaf existential of the satisfaction with the reading `atR`{.Agda}.
<!--zh-->
**证明** 目标由 `nullBefore`{.Agda} 知是零化的，所以 `rec♯`{.Agda} 用读取函数 `atR`{.Agda} 打开这个满足的层化存在量化。
<!--ja-->
**証明** 目標は `nullBefore`{.Agda} により零化命題なので、`rec♯`{.Agda} が読解 `atR`{.Agda} によってこの充足の層化存在量化を開く。
<!--/-->

```agda
    BeforeAt-out h =
      rec♯ (before m ((lookup x γ) .fst) ((lookup y γ) .fst))
        (nullBefore m ((lookup x γ) .fst) ((lookup y γ) .fst)) atR h
```

<!--en-->
**Lemma** (`BeforeAt-in`{.Agda}) Conversely, `before m`{.Agda} between the entries at `x`{.Agda} and `y`{.Agda} gives the satisfaction of `BeforeAt b x y`{.Agda}.
<!--zh-->
**引理** (`BeforeAt-in`{.Agda}) 反过来，`x`{.Agda} 与 `y`{.Agda} 处的项之间的 `before m`{.Agda} 给出 `BeforeAt b x y`{.Agda} 的满足。
<!--ja-->
**補題** (`BeforeAt-in`{.Agda}) 逆に、`x`{.Agda} と `y`{.Agda} の項目の間の `before m`{.Agda} は、`BeforeAt b x y`{.Agda} の充足を与える。
<!--/-->

```agda
    BeforeAt-in : ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
                → ⟨ γ ⊨ BeforeAt b x y ⟩♯
```

<!--en-->
**Proof** The witness of the existential quantifier is the relation `relAt m`{.Agda}, introduced by `∣_∣♯`{.Agda} together with the two applications.
<!--zh-->
**证明** 存在量词的见证是关系 `relAt m`{.Agda}，由 `∣_∣♯`{.Agda} 连同两个作用一起引入。
<!--ja-->
**証明** 存在量化子の証人は関係 `relAt m`{.Agda} であり、`∣_∣♯`{.Agda} で二つの適用とともに導入される。
<!--/-->

```agda
    BeforeAt-in h = ∣ relAt m , (happ , hmem) ∣♯
      where
```

<!--en-->
The application of the family is the adequacy of `appC`{.Agda} read backwards, applied to `beforeFam-in`{.Agda} at `m`{.Agda}, after rewriting the entry at `b`{.Agda} along `qb`{.Agda}.
<!--zh-->
族的作用，是 `appC`{.Agda} 的充分性的逆向使用，作用于 `m`{.Agda} 处的 `beforeFam-in`{.Agda}，其间要沿 `qb`{.Agda} 改写 `b`{.Agda} 处的项。
<!--ja-->
族の適用は、`appC`{.Agda} の妥当性を逆向きに使い、`m`{.Agda} での `beforeFam-in`{.Agda} に適用したものである。その間に `b`{.Agda} の項目を `qb`{.Agda} に沿って書き換える。
<!--/-->

```agda
      happ : ⟨ (relAt m ∷ γ) ⊨ appC beforeFam (suc b) zero ⟩♯
      happ = subst ⟨_⟩♯
        (sym (appC-adequate beforeFam (suc b) zero (relAt m ∷ γ)))
        (subst (λ t → pr t ((relAt m) .fst) ∈ᵗ beforeFam .fst) (sym qb)
          (beforeFam-in m))
```

<!--en-->
The application of the relation is the adequacy of `appAt`{.Agda} read backwards, applied to the membership that `relAt-fill`{.Agda} provides from `before m`{.Agda}.
<!--zh-->
关系的作用，是 `appAt`{.Agda} 的充分性的逆向使用，作用于 `relAt-fill`{.Agda} 由 `before m`{.Agda} 提供的成员关系。
<!--ja-->
関係の適用は、`appAt`{.Agda} の妥当性を逆向きに使い、`relAt-fill`{.Agda} が `before m`{.Agda} から与える所属に適用したものである。
<!--/-->

```agda
      hmem : ⟨ (relAt m ∷ γ) ⊨ appAt zero (suc x) (suc y) ⟩♯
      hmem = subst ⟨_⟩♯
        (sym (appAt-adequate zero (suc x) (suc y) (relAt m ∷ γ)))
        (relAt-fill m ((lookup x γ) .fst) ((lookup y γ) .fst) hx hy h)
```

</div>
</details>

<!--en-->
The formula and its two laws are exactly the data that the module `Described`{.Agda} expects. Instantiating the module with them gives the set `codeOrder`{.Agda}, whose members are the ordered pairs of related codes, with the two laws `codeOrder-fill`{.Agda} and `codeOrder-rep`{.Agda} that insert a related pair and read one back.
<!--zh-->
这条公式及其两条定律，正是模块 `Described`{.Agda} 所期待的数据。用它们实例化该模块，得到集合 `codeOrder`{.Agda}，它的元素是相关的码的有序对；还得到两条定律 `codeOrder-fill`{.Agda} 与 `codeOrder-rep`{.Agda}，分别用来放入一个相关的有序对和读回一个有序对。
<!--ja-->
この論理式とその二つの法則は、モジュール `Described`{.Agda} が期待するデータそのものである。これでモジュールを具体化すると、集合 `codeOrder`{.Agda} が得られる。その要素は関係にある符号の順序対であり、関係にある対を入れる法則 `codeOrder-fill`{.Agda} と、対を読み戻す法則 `codeOrder-rep`{.Agda} が付く。
<!--/-->

```agda
private module CodeOrder = Described BeforeAt BeforeAt-in BeforeAt-out

open CodeOrder public using ( codeOrder; codeOrder-fill; codeOrder-rep )
```

<!--en-->
## Recap

The earliest-disagreement order of each finite stage is now a set of the constructible universe, `relAt n`{.Agda}, built by separation from the pairs of members of the stage with the condition `RelCond`{.Agda}, and it represents `before n`{.Agda} in both directions (`relAt-rep`{.Agda}, `relAt-fill`{.Agda}). A formula describes the recursion that defines these sets from an approximation that records the relation of each smaller index (`RelStepAt`{.Agda}). A step with a correct and complete table computes `relAt k`{.Agda} (`step-rel`{.Agda}, `rel-step`{.Agda}), every approximation on a numeral records only the intended values by well-founded induction on `<`{.Agda} (`approx-val`{.Agda}, `approx-ent`{.Agda}), and the finite sets `approxSet k`{.Agda} are approximations, so that the graph formula holds for `relAt k`{.Agda} at `# k`{.Agda} (`relAt-graph`{.Agda}). Replacement over the internal `ω`{.Agda} collects the pairs of `# k`{.Agda} and `relAt k`{.Agda} into the family `beforeFam`{.Agda}, the formula `BeforeAt`{.Agda} looks up the relation of a numeral in the family and is correct in both directions (`BeforeAt-in`{.Agda}, `BeforeAt-out`{.Agda}), and instantiating `Described`{.Agda} yields `codeOrder`{.Agda}. Thus the order of the finite stages is available to formulas of the constructible universe, and with it the order of the limit stage. The next chapter combines the preceding descriptions into a formula for one step of the stage orders.
<!--zh-->
## 小结

每个有限层上的最早分歧序现在是可构造宇宙中的集合 `relAt n`{.Agda}，由分离从该[层]{.term-ref #stage}元素的有序对中按条件 `RelCond`{.Agda} 构成，它在两个方向上都代表 `before n`{.Agda} (`relAt-rep`{.Agda}、`relAt-fill`{.Agda})。一条公式描述了定义这些集合的递归，所依据的是记录每个更小下标处关系的逼近 (`RelStepAt`{.Agda})。有了既正确又完全的表，一步就算出 `relAt k`{.Agda} (`step-rel`{.Agda}、`rel-step`{.Agda})；数码上的每个逼近经由对 `<`{.Agda} 的良基归纳，只记录预期的取值 (`approx-val`{.Agda}、`approx-ent`{.Agda})；有限集 `approxSet k`{.Agda} 是逼近，所以图公式在 `# k`{.Agda} 处对 `relAt k`{.Agda} 成立 (`relAt-graph`{.Agda})。对内部 `ω`{.Agda} 的替换把 `# k`{.Agda} 与 `relAt k`{.Agda} 的有序对收集成族 `beforeFam`{.Agda}，公式 `BeforeAt`{.Agda} 在族中查找数码处的关系，并在两个方向上都正确 (`BeforeAt-in`{.Agda}、`BeforeAt-out`{.Agda})，实例化 `Described`{.Agda} 得到 `codeOrder`{.Agda}。于是有限层之序可供可构造宇宙的公式使用，极限层之序也随之可用。下一章把前面各章的描述合并为描述[层]{.term-ref #stage}序单步的公式。
<!--ja-->
## まとめ

各有限段階上の最初の相違による順序は、いまや構成可能宇宙の集合 `relAt n`{.Agda} である。これは段階の要素の順序対から、条件 `RelCond`{.Agda} による分出で作られ、両方向で `before n`{.Agda} を表す (`relAt-rep`{.Agda}、`relAt-fill`{.Agda})。論理式は、これらの集合を定義する再帰を、各小さな添字の関係を記録する近似から記述する (`RelStepAt`{.Agda})。正しくかつ完全な表があれば一段階は `relAt k`{.Agda} を計算し (`step-rel`{.Agda}、`rel-step`{.Agda})、数項上のどの近似も、`<`{.Agda} についての整礎帰納法により意図した値だけを記録し (`approx-val`{.Agda}、`approx-ent`{.Agda})、有限集合 `approxSet k`{.Agda} は近似なので、グラフ論理式は `# k`{.Agda} で `relAt k`{.Agda} について成り立つ (`relAt-graph`{.Agda})。内部の `ω`{.Agda} 上の置換が `# k`{.Agda} と `relAt k`{.Agda} の順序対を族 `beforeFam`{.Agda} に集め、論理式 `BeforeAt`{.Agda} が族から数項の関係を調べ、両方向で正しい (`BeforeAt-in`{.Agda}、`BeforeAt-out`{.Agda})。`Described`{.Agda} を具体化すると `codeOrder`{.Agda} が得られる。こうして有限段階の順序は構成可能宇宙の論理式から使え、それとともに極限段階の順序も使える。次章は、これまでの記述を段階順序の一段階を表す論理式にまとめる。
<!--/-->
