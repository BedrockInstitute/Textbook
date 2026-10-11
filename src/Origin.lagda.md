```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Origin where
```

<!--en-->
# Origin
<!--zh-->
# 原点
<!--ja-->
# 原点
<!--/-->

<!--en-->

Origin joins the beginning of the book to its end: first a reason for the journey, then the results to which its proofs lead.
<!--zh-->

原点连接本书的开篇与收尾：先说明这段探索为何而来，再汇集各条证明路线最终抵达的成果。
<!--ja-->

原点は本書の始まりと終わりをつなぐ。まず探究の動機を述べ、続いて各証明の道筋が到達する成果をまとめる。
<!--/-->

<!--en-->
## Preface

Bedrock develops machine-checked set theory in Cubical Agda, as groundwork for questions about the universe of sets. Its first completed goal is that the constructible universe satisfies ZFC and GCH. The chapters build the language, models and proofs needed to reach these results; the milestones below give a view of the destination before the journey begins.

The guiding choice is to express mathematics in the host language wherever possible, using a deeply embedded first-order language when formulas themselves are the objects of study. Cubical type theory also lets us construct the cumulative hierarchy as a higher inductive type, so that the universe of sets becomes a mathematical object of the host, to be built, compared and studied like any other.

Classical logic is not assumed here; it is found. It holds among the [null propositions]{.term-ref #null-proposition}: each of them is internally either true or false. The cumulative hierarchy is built from double-negation sheaves, so the set theory it carries is classical, while every proof about it stays constructive. Beyond Cubical Agda, the metatheory uses only certain resizing principles, all of which follow from the familiar [Ω⁺-resizing]{.term-ref #proposition-universe-resizing}; every theorem among the milestones below assumes them. The book spends them sparingly and keeps the account: many axioms of ZF need no assumption at all.

Beyond this first goal lie questions about forcing, inner models and the structure of 𝑉. They motivate the project, but are not results claimed by this book. The purpose is to provide verified groundwork for those questions.

## Milestones
<!--zh-->
## 前言

Bedrock 在 Cubical Agda 中形式化构建集合论，并以机器检验其证明，为关于集合宇宙的探问提供基础。首个已经完成的目标是：可构造宇宙满足 ZFC 与 GCH。全书逐步建立抵达这些成果所需的语言、模型与证明；下面的里程碑则让我们在出发前先看见终点。

这项工作的基本选择，是尽可能用宿主语言表达数学，只在公式本身成为研究对象时使用深嵌入的一阶语言。立方类型论还允许我们把累积层级构造为高阶归纳类型，于是集合的宇宙本身成为宿主中的一个数学对象，可以像其他对象一样构造、比较和研究。

在这里，经典逻辑不是被假设的，而是被找到的：它在[零化命题]{.term-ref #null-proposition}之中成立，每个零化命题在内部都非真即假。累积层级由双重否定[层]{.term-ref #sheaf}搭建，因此它承载的集合论是经典的，而关于它的每个证明仍然是构造性的。在 Cubical Agda 之外，元理论只借助某些降级原理，它们都可由通常的 [Ω⁺ 降级]{.term-ref #proposition-universe-resizing}推出；下面里程碑中的定理都假设了它们。全书节省地使用这些原理并逐项记账：ZF 的许多公理完全不需要假设。

越过首个目标，还有关于力迫、内模型和 𝑉 的结构的问题。它们是项目的动力，而不是本书已经宣告的成果。我们的目的，是为这些探问提供经过验证的根基。

## 里程碑
<!--ja-->
## 前書き

Bedrock は Cubical Agda で機械検証された集合論を展開し、集合宇宙についての問いに土台を与える。最初に達成した目標は、構成可能宇宙が ZFC と GCH を満たすことである。本書はそのための言語、モデル、証明を順に構築する。以下のマイルストーンは、出発前に到達点を見渡すためのものである。

基本方針は、できる限りホスト言語で数学を表現し、式自体が研究対象となる場合に深く埋め込まれた一階言語を使うことである。また、立方型理論では累積階層を高階帰納型として構成できるので、集合の宇宙そのものがホストの中の一つの数学的対象となり、ほかの対象と同じように構成し、比較し、研究できる。

ここでは、古典論理は仮定されるのではなく、見いだされる。古典論理は[零化命題]{.term-ref #null-proposition}の中で成り立ち、各零化命題は内部で真か偽かのいずれかである。累積階層は二重否定層から組み立てられるので、それが担う集合論は古典的であり、しかもそれについての証明はすべて構成的なままである。Cubical Agda に加えて、メタ理論はいくつかのリサイズ原理だけを用いる。それらはどれも通常の [Ω⁺ リサイズ]{.term-ref #proposition-universe-resizing}から従い、以下のマイルストーンの定理はすべてそれらを仮定する。本書はこれらの原理を節約して使い、その収支を記録する。ZF の多くの公理はまったく仮定を必要としない。

最初の目標の先には、強制、内部モデル、𝑉 の構造についての問いがある。それらはプロジェクトの動機であって、本書ですでに得られた成果ではない。目指すのは、これらの問いに検証された土台を与えることである。

## マイルストーン
<!--/-->

<!--en-->
**Theorem 0** The cumulative hierarchy [V♯](V.Hierarchy.html#V♯){.Agda}, built from double-negation sheaves, is a model of [ZF](FOL.ZFModel.html#isZFModel).
<!--zh-->
**定理0** 由双重否定[层]{.term-ref #sheaf}搭建的累积层级 [V♯](V.Hierarchy.html#V♯){.Agda} 是 [ZF](FOL.ZFModel.html#isZFModel) 的模型。
<!--ja-->
**定理0** 二重否定層から組み立てられた累積階層 [V♯](V.Hierarchy.html#V♯){.Agda} は [ZF](FOL.ZFModel.html#isZFModel) のモデルである。
<!--/-->

```agda
open import V.Model public using ( V⊨ZF )
```

<!--en-->
**Theorem 1** The constructible universe [L](L.Constructible.html#𝒮ʟ){.Agda} is a model of [ZFC](FOL.ZFModel.html#isZFCModel): the axiom of choice holds in it.
<!--zh-->
**定理1** 可构造宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} 是 [ZFC](FOL.ZFModel.html#isZFCModel) 的模型：选择公理在其中成立。
<!--ja-->
**定理1** 構成可能宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} は [ZFC](FOL.ZFModel.html#isZFCModel) のモデルであり、その中で選択公理が成り立つ。
<!--/-->

```agda
open import L.Model public using ( L⊨ZFC )
```

<!--en-->
**Theorem 2** The constructible universe [L](L.Constructible.html#𝒮ʟ){.Agda} satisfies the [generalized continuum hypothesis](L.GCH.html#GCHStatement) internally.
<!--zh-->
**定理2** 可构造宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} 在内部满足[广义连续统假设](L.GCH.html#GCHStatement)。
<!--ja-->
**定理2** 構成可能宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} は内部的に[一般連続体仮説](L.GCH.html#GCHStatement)を満たす。
<!--/-->

```agda
open import L.GCH.Theorem public using ( L⊨GCH )
```
