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

The guiding choice is to express mathematics in the host language wherever possible, using a deeply embedded first-order language when formulas themselves are the objects of study. Classical logic is not assumed here; it is found in double-negation sheaves. Cubical type theory lets us construct the cumulative hierarchy as a higher inductive type built from double-negation sheaves, so that the universe of sets becomes a mathematical object of the host, to be built, compared and studied like any other. The set theory it carries is classical, while every proof about it stays constructive. Its theorems are read in the [stable reading]{.term-ref #stable-reading}, the logic of set theory, in which classical logic costs nothing. Beyond Cubical Agda, the metatheory uses two principles, one of existence and one of size. The [description principle]{.term-ref #description-principle} says that the cumulative hierarchy is a sheaf one level up, so that a set described uniquely up to double negation exists as data. [Ω♯-resizing]{.term-ref #omega-not-not-resizing} says that the stable propositions of a level form a small type. Both follow from the familiar [Ω⁺-resizing]{.term-ref #proposition-universe-resizing}, and every theorem among the milestones below assumes the two. Throughout the inquiry the principles are spent sparingly and accounted for: each result depends only on the principles it actually uses, and many need none at all.

Beyond this first goal lie questions about forcing, inner models and the structure of 𝑉. They motivate the project, but are not results claimed by this book. The purpose is to provide verified groundwork for those questions.

## Milestones
<!--zh-->
## 前言

Bedrock 在 Cubical Agda 中形式化构建集合论，并以机器检验其证明，为关于集合宇宙的探问提供基础。首个已经完成的目标是：可构造宇宙满足 ZFC 与 GCH。全书逐步建立抵达这些成果所需的语言、模型与证明；下面的里程碑则让我们在出发前先看见终点。

这项工作的基本选择，是尽可能用宿主语言表达数学，只在公式本身成为研究对象时使用深嵌入的一阶语言。在这里，经典逻辑不是被假设的，而是在双重否定层中被找到。立方类型论允许我们把累积层级构造为由双重否定层搭建的高阶归纳类型，于是集合的宇宙本身成为宿主中的一个数学对象，可以像其他对象一样构造、比较和研究。它承载的集合论是经典的，而关于它的每个证明仍然是构造性的。它的定理都按[稳定读法]{.term-ref #stable-reading}，即集合论的逻辑来理解，在那里经典逻辑不花任何代价。在 Cubical Agda 之外，元理论只借助两条原理，一条关于存在，一条关于大小。[描述原理]{.term-ref #description-principle}说累积层级是高一级的层，于是在双重否定意义下被唯一刻画的集合都作为数据存在。[Ω♯ 降级]{.term-ref #omega-not-not-resizing}说一个等级上的稳定命题构成小类型。二者都可由通常的 [Ω⁺ 降级]{.term-ref #proposition-universe-resizing}推出；下面里程碑中的每个定理都假设这两条原理。在整个探问中，这些原理都被节省地使用并逐项记账：每个结果只依赖它真正用到的原理，许多结果根本不需要它们。

越过首个目标，还有关于力迫、内模型和 𝑉 的结构的问题。它们是项目的动力，而不是本书已经宣告的成果。我们的目的，是为这些探问提供经过验证的根基。

## 里程碑
<!--ja-->
## 前書き

Bedrock は Cubical Agda で機械検証された集合論を展開し、集合宇宙についての問いに土台を与える。最初に達成した目標は、構成可能宇宙が ZFC と GCH を満たすことである。本書はそのための言語、モデル、証明を順に構築する。以下のマイルストーンは、出発前に到達点を見渡すためのものである。

基本方針は、できる限りホスト言語で数学を表現し、式自体が研究対象となる場合に深く埋め込まれた一階言語を使うことである。ここでは、古典論理は仮定されるのではなく、二重否定層の中で見いだされる。立方型理論では累積階層を二重否定層から組み立てられた高階帰納型として構成できるので、集合の宇宙そのものがホストの中の一つの数学的対象となり、ほかの対象と同じように構成し、比較し、研究できる。それが担う集合論は古典的であり、しかもそれについての証明はすべて構成的なままである。その定理は、集合論の論理である[安定な読み方]{.term-ref #stable-reading}で読まれ、そこでは古典論理に代価がかからない。Cubical Agda に加えて、メタ理論は二つの原理だけを用いる。一つは存在についての原理、もう一つは大きさについての原理である。[記述原理]{.term-ref #description-principle}は、累積階層が一つ上のレベルの層であること、したがって二重否定の意味で一意に記述される集合がデータとして存在することを述べる。[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}は、あるレベルの安定な命題全体が小さな型をなすことを述べる。どちらも通常の [Ω⁺ リサイズ]{.term-ref #proposition-universe-resizing}から従い、以下のマイルストーンの定理はどれもこの二つを仮定する。探究全体を通して、これらの原理は節約して使われ、その収支が記録される。各結果は実際に使う原理だけに依存し、多くの結果はまったく必要としない。

最初の目標の先には、強制、内部モデル、𝑉 の構造についての問いがある。それらはプロジェクトの動機であって、本書ですでに得られた成果ではない。目指すのは、これらの問いに検証された土台を与えることである。

## マイルストーン
<!--/-->

<!--en-->
**Theorem 0** Under the description principle and Ω♯-resizing, the cumulative hierarchy [V♯](V.Hierarchy.html#V♯){.Agda}, built from double-negation sheaves, is a model of ZF.
<!--zh-->
**定理0** 在描述原理与 Ω♯ 降级之下，由双重否定层搭建的累积层级 [V♯](V.Hierarchy.html#V♯){.Agda} 是 ZF 的模型。
<!--ja-->
**定理0** 記述原理と Ω♯ リサイズのもとで、二重否定層から組み立てられた累積階層 [V♯](V.Hierarchy.html#V♯){.Agda} は ZF のモデルである。
<!--/-->

```agda
open import V.Model public using ( V⊨ZF )
```

<!--en-->
**Theorem 1** Under the description principle and Ω♯-resizing, the constructible universe [L](L.Constructible.html#𝒮̄ʟ){.Agda}, an inner model of [V♯](V.Hierarchy.html#V♯){.Agda}, is a model of ZFC.
<!--zh-->
**定理1** 在描述原理与 Ω♯ 降级之下，作为 [V♯](V.Hierarchy.html#V♯){.Agda} 内模型的可构造宇宙 [L](L.Constructible.html#𝒮̄ʟ){.Agda} 是 ZFC 的模型。
<!--ja-->
**定理1** 記述原理と Ω♯ リサイズのもとで、[V♯](V.Hierarchy.html#V♯){.Agda} の内部モデルである構成可能宇宙 [L](L.Constructible.html#𝒮̄ʟ){.Agda} は ZFC のモデルである。
<!--/-->

```agda
open import L.Model public using ( L⊨ZFC; isInnerModelL )
```

<!--en-->
**Theorem 2** Under the description principle and Ω♯-resizing, the constructible universe [L](L.Constructible.html#𝒮̄ʟ){.Agda}, an inner model of [V♯](V.Hierarchy.html#V♯){.Agda}, satisfies the generalized continuum hypothesis internally.
<!--zh-->
**定理2** 在描述原理与 Ω♯ 降级之下，作为 [V♯](V.Hierarchy.html#V♯){.Agda} 内模型的可构造宇宙 [L](L.Constructible.html#𝒮̄ʟ){.Agda} 在内部满足广义连续统假设。
<!--ja-->
**定理2** 記述原理と Ω♯ リサイズのもとで、[V♯](V.Hierarchy.html#V♯){.Agda} の内部モデルである構成可能宇宙 [L](L.Constructible.html#𝒮̄ʟ){.Agda} は、内部的に一般連続体仮説を満たす。
<!--/-->

```agda
open import L.GCH.Theorem public using ( L⊨GCH )
```
