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

The guiding choice is to express mathematics in the host language wherever possible, using a deeply embedded first-order language when formulas themselves are the objects of study. Cubical type theory also lets us construct the cumulative hierarchy as a higher inductive type. This is a choice of mathematical foundation, not a claim that the metatheory is weaker than the theories it studies.

Classical logic enters only where it is needed. The metatheory assumes neither excluded middle nor a choice principle; beyond Cubical Agda, its one principle is the resizing of propositions. Theorem 0 shows that this suffices for excluded middle to hold inside the logic of null propositions, the propositions that are sheaves for double negation. The theorems about 𝐿 below still receive excluded middle as an explicit parameter.

Beyond this first goal lie questions about forcing, inner models and the structure of 𝑉. They motivate the project, but are not results claimed by this book. The purpose is to provide verified groundwork for those questions.

## Milestones
<!--zh-->
## 前言

Bedrock 在 Cubical Agda 中形式化构建集合论，并以机器检验其证明，为关于集合宇宙的探问提供基础。首个已经完成的目标是：可构造宇宙满足 ZFC 与 GCH。全书逐步建立抵达这些成果所需的语言、模型与证明；下面的里程碑则让我们在出发前先看见终点。

这项工作的基本选择，是尽可能用宿主语言表达数学，只在公式本身成为研究对象时使用深嵌入的一阶语言。立方类型论还允许我们把累积层级构造为高阶归纳类型。这是一种数学基础的选择，并不声称元理论比所研究的理论更弱。

经典逻辑只在需要之处进入。元理论既不假设排中律，也不假设任何选择原理；在 Cubical Agda 之外，它唯一的原理是命题换级。定理 0 表明，这已足以使排中律在零化命题的逻辑内部成立，零化命题就是对双重否定为层的命题。下面关于 𝐿 的定理仍把排中律作为显式参数接受。

越过首个目标，还有关于力迫、内模型和 𝑉 的结构的问题。它们是项目的动力，而不是本书已经宣告的成果。我们的目的，是为这些探问提供经过验证的根基。

## 里程碑
<!--ja-->
## 前書き

Bedrock は Cubical Agda で機械検証された集合論を展開し、集合宇宙についての問いに土台を与える。最初に達成した目標は、構成可能宇宙が ZFC と GCH を満たすことである。本書はそのための言語、モデル、証明を順に構築する。以下のマイルストーンは、出発前に到達点を見渡すためのものである。

基本方針は、できる限りホスト言語で数学を表現し、式自体が研究対象となる場合に深く埋め込まれた一階言語を使うことである。また、立方型理論では累積階層を高階帰納型として構成できる。これは数学的基礎の選択であり、メタ理論が研究対象の理論より弱いという主張ではない。

古典論理は必要な箇所でだけ入る。メタ理論は排中律も選択原理も仮定せず、Cubical Agda に加える唯一の原理は命題のリサイズである。定理 0 は、これだけで零化命題、すなわち二重否定について層である命題の論理の内部で排中律が成り立つことを示す。以下の 𝐿 についての定理は、なお排中律を明示的な引数として受け取る。

最初の目標の先には、強制、内部モデル、𝑉 の構造についての問いがある。それらはプロジェクトの動機であって、本書ですでに得られた成果ではない。目指すのは、これらの問いに検証された土台を与えることである。

## マイルストーン
<!--/-->

<!--en-->
**Theorem 0** Assuming `ΩResizing`{.Agda}, every truth value of the logic of null propositions satisfies excluded middle and double-negation elimination.
<!--zh-->
**定理0** 假设 `ΩResizing`{.Agda}，零化命题逻辑的每个真值都满足排中律与双重否定消去。
<!--ja-->
**定理0** `ΩResizing`{.Agda} を仮定すると、零化命題の論理のすべての真理値は排中律と二重否定除去を満たす。
<!--/-->

```agda
open import Base.InternalClassical public using ( internal-excluded-middle; internal-double-negation )
```


<!--en-->
**Theorem 1** Assuming `ΩResizing`{.Agda}, the [HIT]{.term-ref #higher-inductive-type} cumulative hierarchy [V](V.Hierarchy.html#𝒮ᵥ){.Agda} is a model of [ZF](FOL.ZFModel.html#isZFModel).
<!--zh-->
**定理1** 假设 `ΩResizing`{.Agda}，[HIT]{.term-ref #higher-inductive-type} 累积层级 [V](V.Hierarchy.html#𝒮ᵥ){.Agda} 是 [ZF](FOL.ZFModel.html#isZFModel) 的模型。
<!--ja-->
**定理1** `ΩResizing`{.Agda} を仮定すると、[HIT]{.term-ref #higher-inductive-type} による累積階層 [V](V.Hierarchy.html#𝒮ᵥ){.Agda} は [ZF](FOL.ZFModel.html#isZFModel) のモデルである。
<!--/-->

```agda
open import V.Model public using ( V⊨ZF )
```


<!--en-->
**Theorem 2** Assuming `LEM`{.Agda}, the constructible universe [L](L.Constructible.html#𝒮ʟ){.Agda} is a model of [ZFC](FOL.ZFModel.html#isZFCModel).
<!--zh-->
**定理2** 假设 `LEM`{.Agda}，可构造宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} 是 [ZFC](FOL.ZFModel.html#isZFCModel) 的模型。
<!--ja-->
**定理2** `LEM`{.Agda} を仮定すると、構成可能宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} は [ZFC](FOL.ZFModel.html#isZFCModel) のモデルである。
<!--/-->

```agda
open import L.Model public using ( L⊨ZFC )
```


<!--en-->
**Theorem 3** Assuming `LEM`{.Agda}, the constructible universe [L](L.Constructible.html#𝒮ʟ){.Agda} satisfies the [generalized continuum hypothesis](L.GCH.html#GCHStatement) internally.
<!--zh-->
**定理3** 假设 `LEM`{.Agda}，可构造宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} 在内部满足[广义连续统假设](L.GCH.html#GCHStatement)。
<!--ja-->
**定理3** `LEM`{.Agda} を仮定すると、構成可能宇宙 [L](L.Constructible.html#𝒮ʟ){.Agda} は内部的に[一般連続体仮説](L.GCH.html#GCHStatement)を満たす。
<!--/-->

```agda
open import L.GCH.Theorem public using ( L⊨GCH )
```
