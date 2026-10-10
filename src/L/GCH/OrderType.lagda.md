```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Constructing order types inside `L`
<!--zh-->
# 在 `L` 内部构造序型
<!--ja-->
# `L` の内部で順序型を構成する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter constructs order types inside the constructible universe: a well-founded relation coded there is collapsed onto ordinals, the exact range of the collapse (`otL`{.Agda}) and the graph of the collapse (`colTable`{.Agda}) are collected as sets, and the graph is a coded injection of the original domain into that range once trichotomy holds (`Code`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

A relation coded in `L` is a constructible set of ordered pairs whose endpoints lie in a constructible domain. The collapse assigns to each point of the domain an ordinal that records its position in the relation, and the set of these ordinals is the order type of the relation. The question is whether `L` itself contains this set, together with the assignment from the domain to it, as constructible sets. We answer in three steps. First the relation is collapsed to ordinals by recursion along it, carried out over a small presentation of the domain. Then the collapse is described by a formula of the first-order language of sets, so that replacement collects its values and its graph into sets of `L`. Finally, trichotomy of the relation makes the graph injective, which makes it a coded injection, and a converse construction runs this injection backwards on any set of collapse values that have preimages.

Replacement for formulas of this kind consumes null resizing, and the chapters on recursion, on graphs of recursions and on definable injections that supply it take both atoms as parameters. The one case distinction in the existence proof for correct tables is decided differently, by a small copy of membership in a set of the hierarchy, so it spends no further resizing.
<!--zh-->
本章在可构造宇宙内部构造序型：把其中编码的良基关系塌缩到序数上，将塌缩的精确值域 (`otL`{.Agda}) 与塌缩的图 (`colTable`{.Agda}) 分别收集为集合；当三分律成立时，这张图便是从原论域到该值域的编码单射 (`Code`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

在 `L` 中编码的关系，是端点落在某个可构造论域中的有序对所构成的可构造集合。塌缩给论域的每个点指派一个序数，它记录该点在关系中的位置，这些序数所成的集合就是关系的序型。问题在于，`L` 本身是否把这个集合，连同从论域到它的指派，当作可构造集合包含在内。我们分三步回答。首先沿关系递归，把关系塌缩到序数上，递归在论域的一个小呈现上进行。然后用一阶集合论语言的公式描述这个塌缩，使替换把它的取值和它的图收集为 `L` 的集合。最后，关系的三分律使图成为单射，从而成为编码单射；一个逆向构造则把这个单射反过来用在任何有原像的塌缩值的集合上。

这类公式的替换要用到零化命题降级，提供替换的递归、递归的图和可定义单射这几章都取两个原子为参数。在证明正确表存在时，唯一的一次情形区分是另行判定的，用的是层级中集合的成员关系的小副本，所以不再花费降级。
<!--ja-->
本章は、構成可能宇宙の内部で順序型を構成する。そこで符号化された整礎関係を順序数へ崩壊させ、崩壊の正確な値域 (`otL`{.Agda}) と崩壊のグラフ (`colTable`{.Agda}) をそれぞれ集合として集める。三分律が成り立つとき、このグラフは元の論域からその値域への符号化された単射になる (`Code`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

`L` で符号化された関係は、両端が構成可能な論域に属する順序対からなる構成可能集合である。崩壊は論域の各点に、関係の中でのその点の位置を記録する順序数を割り当て、これらの順序数の集合が関係の順序型である。問いは、`L` 自身がこの集合と、論域からそこへの割り当てを、構成可能集合として含むかどうかである。三段階で答える。まず関係に沿った再帰で関係を順序数へ崩壊させる。この再帰は論域の小さな提示の上で行う。次に崩壊を一階の集合論の言語の論理式で記述し、置換によってその値とグラフが `L` の集合に集められるようにする。最後に、関係の三分律によってグラフは単射になり、符号化された単射になる。逆向きの構成は、この単射を、原像をもつ崩壊値の任意の集合の上で逆に走らせる。

この種の論理式についての置換は零化命題リサイズを消費し、それを供給する再帰、再帰のグラフ、定義可能な単射の各章は、二つの原子を引数にとる。正しい表の存在証明に現れる唯一の場合分けは別の仕方で判定され、階層の集合への帰属の小さな複製を使うので、リサイズをさらに消費することはない。
<!--/-->

```agda
module L.GCH.OrderType {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalLEM using ( byCasesˢ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; extensionalV; ∈-irrefl; nullPath; ∈-small )
open import V.Presentation {ℓ} Ω♯r
  using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; _∈ₛ_; ∈∈ₛ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj )
open import V.Constructions {ℓ} Ω♯r using ( sucV )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; Lset→isL; nullPathL )
open import L.Ordinal {ℓ} Ω♯r using ( suc-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} nr Ω♯r
  using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Model {ℓ} Ω♯r
  using ( appAt; appAt-adequate; appC; appC-adequate; prʟ; prʟ-fst; svAt; domAt )
open import L.Coding.Expressions {ℓ} Ω♯r using ( module PairExpression )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; injAt-in )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL )
open import L.DefinableInjection {ℓ} nr Ω♯r using ( DefinableMap ) renaming ( module Inj to DefinableInj )
open import L.Mostowski {ℓ} Ω♯r using ( module Mostowski )
open import L.Recursion.Graph {ℓ} nr Ω♯r public using ( module PairFo )
```

<!--en-->
## The constructible structure

All statements below are made in the structure of constructible sets. Its carrier `S`{.Agda} consists of the sets of the hierarchy together with a proof that they are constructible, and `x .fst`{.Agda} is the underlying set of an element `x`{.Agda}. The structure supplies the membership `_∈ˢ_`{.Agda}, whose truth values are null propositions, and the fact `isSetS`{.Agda} that its carrier is an h-set. Membership between underlying sets in the hierarchy has the underlying type `_∈ᵗ_`{.Agda}, which lives one level up. Formulas of the first-order language of sets are evaluated in the same structure by the module `AbsL`{.Agda}, obtained by relativizing the hierarchy to constructibility. Its satisfaction `γ ⊨ φ`{.Agda} sends an environment `γ`{.Agda} of constructible sets and a formula `φ`{.Agda} to a null proposition, so the unbounded quantifiers of `φ`{.Agda} range over `S`{.Agda}.
<!--zh-->
## 可构造结构

下面所有陈述都在可构造集合的结构中作出。它的载体 `S`{.Agda} 由层级的集合连同其可构造性的证明构成，`x .fst`{.Agda} 是元素 `x`{.Agda} 的底层集合。这个结构给出成员关系 `_∈ˢ_`{.Agda}，其真值是零化命题，还给出载体是 h-集合的事实 `isSetS`{.Agda}。层级中底层集合之间的成员关系有底层类型 `_∈ᵗ_`{.Agda}，它位于高一个等级。一阶集合论语言的公式由模块 `AbsL`{.Agda} 在同一个结构中求值，该模块把层级相对化到可构造性而得。它的满足关系 `γ ⊨ φ`{.Agda} 把可构造集合的环境 `γ`{.Agda} 和公式 `φ`{.Agda} 送到一个零化命题，所以 `φ`{.Agda} 的无界量词取遍 `S`{.Agda}。
<!--ja-->
## 構成可能構造

以下の主張はすべて構成可能集合の構造の中で述べられる。その台 `S`{.Agda} は階層の集合と、それが構成可能であることの証明からなり、`x .fst`{.Agda} は要素 `x`{.Agda} の基礎となる集合である。この構造は、真理値が零化命題である帰属関係 `_∈ˢ_`{.Agda} と、台が h-集合であるという事実 `isSetS`{.Agda} を与える。階層での基礎となる集合の間の帰属関係は基礎型 `_∈ᵗ_`{.Agda} をもち、それは一つ上のレベルにある。一階の集合論の言語の論理式は、階層を構成可能性に相対化して得られるモジュール `AbsL`{.Agda} によって、同じ構造の中で評価される。その充足関係 `γ ⊨ φ`{.Agda} は、構成可能集合の環境 `γ`{.Agda} と論理式 `φ`{.Agda} を零化命題に送るので、`φ`{.Agda} の非有界の量化子は `S`{.Agda} を走る。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_; isSetS )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
**Definition** (`Holds`{.Agda}) A constructible set `F`{.Agda} codes a binary relation by the ordered pairs it contains. We say that `F`{.Agda} holds of `x`{.Agda} and `y`{.Agda} when the ordered pair `pr (x .fst) (y .fst)`{.Agda} of their underlying sets belongs to the underlying set of `F`{.Agda}. Every graph, relation and table below is read in this way.
<!--zh-->
**定义** (`Holds`{.Agda}) 可构造集合 `F`{.Agda} 通过它所含的有序对编码一个二元关系。当 `x`{.Agda} 与 `y`{.Agda} 的底层集合所成的有序对 `pr (x .fst) (y .fst)`{.Agda} 属于 `F`{.Agda} 的底层集合时，我们说 `F`{.Agda} 对 `x`{.Agda} 与 `y`{.Agda} 成立。下面的每个图、关系和表都按这种方式解读。
<!--ja-->
**定義** (`Holds`{.Agda}) 構成可能集合 `F`{.Agda} は、それに含まれる順序対によって二項関係を符号化する。`x`{.Agda} と `y`{.Agda} の基礎となる集合の順序対 `pr (x .fst) (y .fst)`{.Agda} が `F`{.Agda} の基礎となる集合に属するとき、`F`{.Agda} は `x`{.Agda} と `y`{.Agda} について成り立つという。以下のグラフ、関係、表はすべてこの仕方で読まれる。
<!--/-->

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst
```

<!--en-->
## Collapsing a coded relation

Fix a constructible set `D`{.Agda}, the domain, and a constructible set `R`{.Agda} of ordered pairs, the relation. The hypothesis `Rsub`{.Agda} says only that both endpoints of every pair recorded in `R`{.Agda} belong to `D`{.Agda}. Well-foundedness and transitivity are added when the collapse is formed, trichotomy is added later still to prove injectivity, and no extensionality hypothesis on the relation is assumed anywhere in the chapter.

To recurse along `R`{.Agda} in the metatheory, the points of `D`{.Agda} must form a small type. The canonical presentation of `D`{.Agda} supplies one, and the relation coded by `R`{.Agda} transfers to it in small form. The module `Collapse`{.Agda} builds this small relation, applies the Mostowski collapse to it, and returns the collapse values as constructible sets.
<!--zh-->
## 塌缩一个编码的关系

固定可构造集合 `D`{.Agda}，即论域，以及由有序对构成的可构造集合 `R`{.Agda}，即关系。假设 `Rsub`{.Agda} 只说 `R`{.Agda} 中记录的每个有序对的两个端点都属于 `D`{.Agda}。形成塌缩时才加入良基性和传递性，证明单射性时更晚才加入三分律，而全章不对关系假设任何外延性。

要在元理论中沿 `R`{.Agda} 递归，`D`{.Agda} 的点必须构成一个小类型。`D`{.Agda} 的典范呈现提供了这样的类型，`R`{.Agda} 所编码的关系则以小的形式搬到它上面。模块 `Collapse`{.Agda} 构造这个小关系，对它作 Mostowski 塌缩，并把塌缩值作为可构造集合交回。
<!--ja-->
## 符号化された関係を崩壊させる

構成可能集合 `D`{.Agda} (論域) と、順序対からなる構成可能集合 `R`{.Agda} (関係) を固定する。仮定 `Rsub`{.Agda} が述べるのは、`R`{.Agda} に記録された各対の両端が `D`{.Agda} に属することだけである。整礎性と推移性は崩壊を作る段階で、三分律は単射性を示す段階でさらに後に加え、関係についての外延性の仮定は章全体を通して置かない。

メタ理論で `R`{.Agda} に沿って再帰するには、`D`{.Agda} の点が小さな型をなす必要がある。`D`{.Agda} の正準な提示がそのような型を与え、`R`{.Agda} が符号化する関係はその上に小さな形で移される。モジュール `Collapse`{.Agda} はこの小さな関係を作り、それに Mostowski 崩壊を適用して、崩壊値を構成可能集合として返す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Collapse (D R : S)
                (Rsub : (y x : S) → Holds R y x
                      → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Membership in the domain is a one-place predicate on the carrier.

**Definition** (`Mem`{.Agda}) The type `Mem x`{.Agda} is the underlying type of the membership of `x`{.Agda} in `D`{.Agda}. It lives one level above `ℓ`{.Agda}.
<!--zh-->
论域中的成员关系是载体上的一元谓词。

**定义** (`Mem`{.Agda}) 类型 `Mem x`{.Agda} 是 `x`{.Agda} 属于 `D`{.Agda} 的底层类型。它位于 `ℓ`{.Agda} 之上一个等级。
<!--ja-->
論域への帰属は台の上の一項述語である。

**定義** (`Mem`{.Agda}) 型 `Mem x`{.Agda} は、`x`{.Agda} が `D`{.Agda} に属することの基礎型である。それは `ℓ`{.Agda} より一つ上のレベルにある。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ D .fst
```

<!--en-->
**Fact** (`isPropMem`{.Agda}) Membership is proposition-valued, so any two proofs that `x`{.Agda} belongs to `D`{.Agda} are equal. A construction can therefore depend on such a proof without carrying extra data.
<!--zh-->
**事实** (`isPropMem`{.Agda}) 成员关系取值于命题，所以 `x`{.Agda} 属于 `D`{.Agda} 的任意两个证明相等。因此构造可以依赖这样的证明，而不携带额外的数据。
<!--ja-->
**事実** (`isPropMem`{.Agda}) 帰属は命題値なので、`x`{.Agda} が `D`{.Agda} に属することの任意の二つの証明は等しい。したがって構成は、余分なデータを運ぶことなく、そのような証明に依存できる。
<!--/-->

```agda
  isPropMem : (x : S) → isProp (Mem x)
  isPropMem x = (x .fst ∈ D .fst) .fst .snd
```

<!--en-->
The members of `D`{.Agda} are presented by a type of indices at level `ℓ`{.Agda}, and each index names a member of the hierarchy.

**Construction** (`Dom`{.Agda} `↪`{.Agda})

- `Dom`{.Agda} is the canonical presentation of `D`{.Agda}, the small type of its indices.
- `↪`{.Agda} sends an index to the member of the hierarchy that it names.
<!--zh-->
`D`{.Agda} 的成员由等级 `ℓ`{.Agda} 的指标类型呈现，每个指标命名层级的一个成员。

**构造** (`Dom`{.Agda} `↪`{.Agda})

- `Dom`{.Agda} 是 `D`{.Agda} 的典范呈现，即它的指标所成的小类型。
- `↪`{.Agda} 把指标送到它所命名的层级成员。
<!--ja-->
`D`{.Agda} の要素は、レベル `ℓ`{.Agda} の添字の型によって提示され、各添字は階層の要素を名指す。

**構成** (`Dom`{.Agda} `↪`{.Agda})

- `Dom`{.Agda} は `D`{.Agda} の正準な提示であり、その添字の小さな型である。
- `↪`{.Agda} は添字を、それが名指す階層の要素へ送る。
<!--/-->

```agda
  Dom : Type ℓ
  Dom = ⟪ D .fst ⟫

  ↪ : Dom → V♯
  ↪ = ⟪ D .fst ⟫↪
```

<!--en-->
**Construction** (`up`{.Agda}) An index also names a constructible set. The named member belongs to `D`{.Agda}, the set `D`{.Agda} is constructible, and `L` is transitive (`isL-trans`{.Agda}), so `up m`{.Agda} pairs the named member with a proof that it is constructible.
<!--zh-->
**构造** (`up`{.Agda}) 指标也命名一个可构造集合。被命名的成员属于 `D`{.Agda}，`D`{.Agda} 是可构造的，且 `L` 是传递的 (`isL-trans`{.Agda})，所以 `up m`{.Agda} 把被命名的成员与它可构造的证明配成一对。
<!--ja-->
**構成** (`up`{.Agda}) 添字は構成可能集合も名指す。名指された要素は `D`{.Agda} に属し、`D`{.Agda} は構成可能で、`L` は推移的である (`isL-trans`{.Agda})。したがって `up m`{.Agda} は、名指された要素と、それが構成可能であることの証明を対にしたものである。
<!--/-->

```agda
  up : Dom → S
  up m = ↪ m , isL-trans {x = D .fst} {y = ↪ m} (member (D .fst) m) (D .snd)
```

<!--en-->
**Lemma** (`up-mem`{.Agda}) The set `up m`{.Agda} belongs to `D`{.Agda}, by the membership record `member`{.Agda} of the presentation.
<!--zh-->
**引理** (`up-mem`{.Agda}) 集合 `up m`{.Agda} 属于 `D`{.Agda}，这由呈现的成员关系记录 `member`{.Agda} 给出。
<!--ja-->
**補題** (`up-mem`{.Agda}) 集合 `up m`{.Agda} は `D`{.Agda} に属する。これは提示の帰属の記録 `member`{.Agda} による。
<!--/-->

```agda
  up-mem : (m : Dom) → Mem (up m)
  up-mem m = member (D .fst) m
```

<!--en-->
**Lemma** (`Dom≡`{.Agda}) The embedding is injective: indices whose named members are equal are equal, by `↪-inj`{.Agda}. No member of `D`{.Agda} is named twice. This will later identify the index recovered from `up b`{.Agda} with `b`{.Agda} itself, so that the graph of the collapse contains the expected pair.
<!--zh-->
**引理** (`Dom≡`{.Agda}) 嵌入是单射：所命名的成员相等的指标相等，这由 `↪-inj`{.Agda} 给出。`D`{.Agda} 的任何成员都不会被命名两次。这稍后会把由 `up b`{.Agda} 恢复的指标与 `b`{.Agda} 本身等同，使塌缩的图含有预期的有序对。
<!--ja-->
**補題** (`Dom≡`{.Agda}) 埋め込みは単射である。名指す要素が等しい添字は等しく、これは `↪-inj`{.Agda} による。`D`{.Agda} のどの要素も二度名指されることはない。これは後で、`up b`{.Agda} から復元した添字を `b`{.Agda} 自身と同一視するのに使われ、崩壊のグラフが期待される順序対を含むようにする。
<!--/-->

```agda
  Dom≡ : {a b : Dom} → ↪ a ≡ ↪ b → a ≡ b
  Dom≡ {a} {b} e = ↪-inj {v = D .fst} {m = a} {n = b} e
```

<!--en-->
Conversely, a member of `D`{.Agda} recovers an index.

**Construction** (`toDom`{.Agda} `toDom-val`{.Agda})

- `toDom`{.Agda} sends a member `x`{.Agda} of `D`{.Agda}, with a proof `mx`{.Agda} of `Mem x`{.Agda}, to the index found in the fibre of the presentation over `x`{.Agda}, by `∈-asFiber`{.Agda}.
- `toDom-val`{.Agda} says that this index names exactly the underlying set of `x`{.Agda}.
<!--zh-->
反过来，`D`{.Agda} 的成员可以恢复出一个指标。

**构造** (`toDom`{.Agda} `toDom-val`{.Agda})

- `toDom`{.Agda} 把 `D`{.Agda} 的成员 `x`{.Agda}，连同 `Mem x`{.Agda} 的证明 `mx`{.Agda}，送到呈现在 `x`{.Agda} 上的纤维中找到的指标，由 `∈-asFiber`{.Agda} 给出。
- `toDom-val`{.Agda} 说这个指标所命名的恰是 `x`{.Agda} 的底层集合。
<!--ja-->
逆に、`D`{.Agda} の要素から添字が復元される。

**構成** (`toDom`{.Agda} `toDom-val`{.Agda})

- `toDom`{.Agda} は、`D`{.Agda} の要素 `x`{.Agda} を、`Mem x`{.Agda} の証明 `mx`{.Agda} とともに、提示の `x`{.Agda} 上のファイバーに見つかる添字へ送る。これは `∈-asFiber`{.Agda} による。
- `toDom-val`{.Agda} は、この添字が名指すものがちょうど `x`{.Agda} の基礎となる集合であることを述べる。
<!--/-->

```agda
  toDom : (x : S) → Mem x → Dom
  toDom x mx = ∈-asFiber mx .fst

  toDom-val : (x : S) (mx : Mem x) → ↪ (toDom x mx) ≡ x .fst
  toDom-val x mx = ∈-asFiber mx .snd
```

<!--en-->
**Definition** (`_≺_`{.Agda}) The relation `R`{.Agda} induces a relation on indices: `a ≺ b`{.Agda} means that the ordered pair of the named members `↪ a`{.Agda} and `↪ b`{.Agda} belongs to `R`{.Agda}. The membership used is the small membership `_∈ₛ_`{.Agda}, a copy of membership at level `ℓ`{.Agda}, so that `_≺_`{.Agda} is a relation on a small type with values in `Type ℓ`{.Agda}, as the Mostowski collapse requires. The definition is `opaque`{.Agda}, and the lemmas below are the only way to use it.
<!--zh-->
**定义** (`_≺_`{.Agda}) 关系 `R`{.Agda} 在指标上诱导一个关系：`a ≺ b`{.Agda} 的意思是，所命名成员 `↪ a`{.Agda} 与 `↪ b`{.Agda} 的有序对属于 `R`{.Agda}。这里用的是小成员关系 `_∈ₛ_`{.Agda}，即等级 `ℓ`{.Agda} 上的成员关系副本，于是 `_≺_`{.Agda} 是小类型上取值于 `Type ℓ`{.Agda} 的关系，这正是 Mostowski 塌缩所要求的。该定义是 `opaque`{.Agda} 的，下面的引理是使用它的唯一途径。
<!--ja-->
**定義** (`_≺_`{.Agda}) 関係 `R`{.Agda} は添字の上の関係を誘導する。`a ≺ b`{.Agda} は、名指された要素 `↪ a`{.Agda} と `↪ b`{.Agda} の順序対が `R`{.Agda} に属することを意味する。使う帰属は小さな帰属 `_∈ₛ_`{.Agda}、すなわちレベル `ℓ`{.Agda} での帰属の複製であり、こうして `_≺_`{.Agda} は、Mostowski 崩壊が求めるとおり、小さな型の上の `Type ℓ` に値をとる関係になる。定義は `opaque`{.Agda} であり、以下の補題がそれを使う唯一の手段である。
<!--/-->

```agda
  opaque
    _≺_ : Dom → Dom → Type ℓ
    a ≺ b = ⟨ pr (↪ a) (↪ b) ∈ₛ R .fst ⟩
```

<!--en-->
**Fact** (`isProp≺`{.Agda}) For fixed indices `a`{.Agda} and `b`{.Agda}, `a ≺ b`{.Agda} is a proposition, being a small membership. It records only whether the edge exists.
<!--zh-->
**事实** (`isProp≺`{.Agda}) 对固定的指标 `a`{.Agda} 与 `b`{.Agda}，`a ≺ b`{.Agda} 是命题，因为它是小成员关系。它只记录这条边是否存在。
<!--ja-->
**事実** (`isProp≺`{.Agda}) 固定された添字 `a`{.Agda} と `b`{.Agda} について、`a ≺ b`{.Agda} は小さな帰属なので命題である。それは辺が存在するかどうかだけを記録する。
<!--/-->

```agda
    isProp≺ : (a b : Dom) → isProp (a ≺ b)
    isProp≺ a b = (pr (↪ a) (↪ b) ∈ₛ R .fst) .snd
```

<!--en-->
**Lemma** (`≺-in`{.Agda}) If `R`{.Agda} holds of `up a`{.Agda} and `up b`{.Agda}, then `a ≺ b`{.Agda}. The large and small memberships agree, by `∈∈ₛ`{.Agda}.
<!--zh-->
**引理** (`≺-in`{.Agda}) 若 `R`{.Agda} 对 `up a`{.Agda} 与 `up b`{.Agda} 成立，则 `a ≺ b`{.Agda}。大小两种成员关系一致，这由 `∈∈ₛ`{.Agda} 给出。
<!--ja-->
**補題** (`≺-in`{.Agda}) `R`{.Agda} が `up a`{.Agda} と `up b`{.Agda} について成り立つなら、`a ≺ b`{.Agda} である。大きな帰属と小さな帰属は `∈∈ₛ`{.Agda} によって一致する。
<!--/-->

```agda
    ≺-in : (a b : Dom) → Holds R (up a) (up b) → a ≺ b
    ≺-in a b = ∈∈ₛ {a = pr (↪ a) (↪ b)} {b = R .fst} .fst
```

<!--en-->
**Lemma** (`≺-out`{.Agda}) Conversely, `a ≺ b`{.Agda} gives `Holds R (up a) (up b)`{.Agda}. Together the two lemmas identify the small relation with the relation coded by `R`{.Agda}.
<!--zh-->
**引理** (`≺-out`{.Agda}) 反过来，`a ≺ b`{.Agda} 给出 `Holds R (up a) (up b)`{.Agda}。这两个引理合起来，把小关系与 `R`{.Agda} 所编码的关系等同起来。
<!--ja-->
**補題** (`≺-out`{.Agda}) 逆に、`a ≺ b`{.Agda} は `Holds R (up a) (up b)`{.Agda} を与える。二つの補題を合わせると、小さな関係が `R`{.Agda} の符号化する関係と同一視される。
<!--/-->

```agda
    ≺-out : (a b : Dom) → a ≺ b → Holds R (up a) (up b)
    ≺-out a b = ∈∈ₛ {a = pr (↪ a) (↪ b)} {b = R .fst} .snd
```

<!--en-->
**Lemma** (`null≺`{.Agda}) The small relation is null at level `ℓ`{.Agda}: a statement `r ≺ p`{.Agda} that holds under every proof of an irrefutable proposition holds outright. This is inherited from the nullness of membership in `R`{.Agda}, through `≺-in`{.Agda} and `≺-out`{.Agda}.
<!--zh-->
**引理** (`null≺`{.Agda}) 小关系在等级 `ℓ`{.Agda} 上是零化的：在不可反驳命题的每个证明之下都成立的 `r ≺ p`{.Agda}，是无条件成立的。这是通过 `≺-in`{.Agda} 与 `≺-out`{.Agda} 从 `R`{.Agda} 中成员关系的零化性继承而来的。
<!--ja-->
**補題** (`null≺`{.Agda}) 小さな関係はレベル `ℓ`{.Agda} で零化である。反論不能な命題の任意の証明の下で成り立つ `r ≺ p`{.Agda} は、無条件に成り立つ。これは `R`{.Agda} への帰属の零化性を、`≺-in`{.Agda} と `≺-out`{.Agda} を通して引き継いだものである。
<!--/-->

```agda
    null≺ : (r p : Dom) → isNull ℓ ((r ≺ p) , isProp≺ r p)
    null≺ r p P d f = ≺-in r p ((pr (↪ r) (↪ p) ∈ R .fst) .snd P d λ q → ≺-out r p (f q))
```

<!--en-->
**Construction** (`W`{.Agda}) The module `W`{.Agda} collects the [sheafified accessibility]{.term-ref #sheafified-accessibility} of `_≺_`{.Agda} at level `ℓ`{.Agda}. Its well-foundedness `WellFounded♯`{.Agda} is the hypothesis of the collapse, and its principle `induction`{.Agda} proves statements about all indices, provided they are null propositions.
<!--zh-->
**构造** (`W`{.Agda}) 模块 `W`{.Agda} 汇集 `_≺_`{.Agda} 在等级 `ℓ`{.Agda} 上的[层化可及性]{.term-ref #sheafified-accessibility}。它的良基性 `WellFounded♯`{.Agda} 是塌缩的假设，它的原理 `induction`{.Agda} 则证明关于全体指标的陈述，只要这些陈述是零化命题。
<!--ja-->
**構成** (`W`{.Agda}) モジュール `W`{.Agda} は、レベル `ℓ`{.Agda} での `_≺_`{.Agda} の[層化された到達可能性]{.term-ref #sheafified-accessibility}をまとめる。その整礎性 `WellFounded♯`{.Agda} が崩壊の仮定であり、原理 `induction`{.Agda} は、零化命題である限りで、すべての添字についての主張を証明する。
<!--/-->

```agda
  module W = Sheafified _≺_ ℓ using ( WellFounded♯; induction )
```

<!--en-->
The collapse needs two hypotheses on the small relation: well-foundedness in the sheafified sense, and transitivity. The submodule `Col`{.Agda} takes them as the arguments `wf`{.Agda} and `≺-trans`{.Agda} and produces the collapse of the relation.
<!--zh-->
塌缩需要小关系满足两个假设：层化意义下的良基性，以及传递性。子模块 `Col`{.Agda} 把它们取为参数 `wf`{.Agda} 与 `≺-trans`{.Agda}，并产生该关系的塌缩。
<!--ja-->
崩壊には、小さな関係についての二つの仮定、すなわち層化された意味での整礎性と推移性が必要である。部分モジュール `Col`{.Agda} はそれらを引数 `wf`{.Agda} と `≺-trans`{.Agda} としてとり、関係の崩壊を作る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Col (wf : W.WellFounded♯)
             (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The Mostowski collapse of `Dom`{.Agda} along `_≺_`{.Agda} sends each index `p`{.Agda} to the set of the collapse values of its predecessors. Its laws are public: `col-eq`{.Agda} is this equation, `col-in`{.Agda} gives `col r ∈ᵗ col p`{.Agda} for `r ≺ p`{.Agda}, and `col-out`{.Agda} gives conversely, as a sheaf existential, a predecessor for every member of `col p`{.Agda}. The theorem `col-ord`{.Agda} says that every collapse value is an ordinal.
<!--zh-->
`Dom`{.Agda} 沿 `_≺_`{.Agda} 的 Mostowski 塌缩，把每个指标 `p`{.Agda} 送到其各前驱的塌缩值所构成的集合。它的定律是公开的：`col-eq`{.Agda} 就是这个等式，`col-in`{.Agda} 对 `r ≺ p`{.Agda} 给出 `col r ∈ᵗ col p`{.Agda}，反过来 `col-out`{.Agda} 对 `col p`{.Agda} 的每个成员给出层化存在量化意义下的一个前驱。定理 `col-ord`{.Agda} 说每个塌缩值都是序数。
<!--ja-->
`Dom`{.Agda} の `_≺_`{.Agda} に沿った Mostowski 崩壊は、各添字 `p`{.Agda} を、その前者たちの崩壊値の集合へ送る。その法則は公開される。`col-eq`{.Agda} がこの等式であり、`col-in`{.Agda} は `r ≺ p`{.Agda} に対して `col r ∈ᵗ col p`{.Agda} を与え、逆に `col-out`{.Agda} は `col p`{.Agda} の各要素に対して、層化存在量化の意味で前者を与える。定理 `col-ord`{.Agda} は、すべての崩壊値が順序数であることを述べる。
<!--/-->

```agda
    open Mostowski Dom _≺_ wf ≺-trans public
      using ( col; col-eq; col-in; col-out; col-ord )
```

<!--en-->
**Lemma** (`col-isL`{.Agda}) Every collapse value is constructible. By `col-ord`{.Agda} the set `col p`{.Agda} is an ordinal, so its successor `sucV (col p)`{.Agda} is an ordinal by `suc-ord`{.Agda}. The theorem `ord∈Lset-suc`{.Agda} places `col p`{.Agda} in the [stage]{.term-ref #stage} indexed by that successor, and `Lset→isL`{.Agda} turns membership in a stage into constructibility.
<!--zh-->
**引理** (`col-isL`{.Agda}) 每个塌缩值都是可构造的。由 `col-ord`{.Agda}，集合 `col p`{.Agda} 是序数，所以由 `suc-ord`{.Agda}，它的后继 `sucV (col p)`{.Agda} 也是序数。定理 `ord∈Lset-suc`{.Agda} 把 `col p`{.Agda} 放进以该后继为索引的[层]{.term-ref #stage}中，而 `Lset→isL`{.Agda} 把属于某一层变成可构造性。
<!--ja-->
**補題** (`col-isL`{.Agda}) すべての崩壊値は構成可能である。`col-ord`{.Agda} により集合 `col p`{.Agda} は順序数であり、したがって `suc-ord`{.Agda} によりその後者 `sucV (col p)`{.Agda} も順序数である。定理 `ord∈Lset-suc`{.Agda} は `col p`{.Agda} をその後者で添字づけられた[段階]{.term-ref #stage}に置き、`Lset→isL`{.Agda} は段階への帰属を構成可能性に変える。
<!--/-->

```agda
    opaque
      col-isL : (p : Dom) → ⟨ isL (col p) ⟩
      col-isL p = Lset→isL (sucV (col p)) (suc-ord (col-ord p)) (col p)
                    (ord∈Lset-suc (col p) (col-ord p))
```

<!--en-->
**Construction** (`colʟ`{.Agda}) Packaged with its constructibility proof, the collapse of `p`{.Agda} is a constructible set. The collapse thus lands in `S`{.Agda}, and not only in the hierarchy.
<!--zh-->
**构造** (`colʟ`{.Agda}) 连同可构造性的证明，`p`{.Agda} 的塌缩是一个可构造集合。于是塌缩落在 `S`{.Agda} 中，而不仅仅落在层级中。
<!--ja-->
**構成** (`colʟ`{.Agda}) 構成可能性の証明とあわせて、`p`{.Agda} の崩壊は構成可能集合になる。こうして崩壊は階層にとどまらず `S`{.Agda} に値をとる。
<!--/-->

```agda
    colʟ : Dom → S
    colʟ p = col p , col-isL p
```

</div>
</details>

</div>
</details>

<!--en-->
## A first-order description of the collapse

The collapse is defined by recursion in the metatheory, and `L` cannot see that recursion. To collect the collapse values into a set of `L`, the collapse must be described by a formula of the first-order language of sets, with the relation `R`{.Agda} as a constant. The standard description says that `z`{.Agda} is the collapse value of `p`{.Agda} when some set of ordered pairs, a table, records the values of all the predecessors that are needed. We first state the conditions on a table in the metatheory, and then write the same conditions as formulas.

Fix a table `F`{.Agda}, a relation `R`{.Agda} and an input `x`{.Agda}. The four conditions mention no domain, so they speak about arbitrary constructible sets.

**Definition** (`Complete`{.Agda}) The table `F`{.Agda} is complete at `x`{.Agda} when every predecessor `y`{.Agda} of `x`{.Agda} under `R`{.Agda} has a recorded value: a sheaf existential of some `u`{.Agda} such that `F`{.Agda} holds of `y`{.Agda} and `u`{.Agda}. Completeness remembers that an entry exists without choosing one, and it does not assert that the value is unique.
<!--zh-->
## 塌缩的一阶描述

塌缩是在元理论中递归定义的，`L` 看不见这个递归。要把塌缩值收集成 `L` 的集合，就必须用一阶集合论语言的公式描述塌缩，并以关系 `R`{.Agda} 为常元。标准的描述是：当某个有序对的集合，即表，记录了所需的全部前驱的取值时，`z`{.Agda} 就是 `p`{.Agda} 的塌缩值。我们先在元理论中陈述对表的条件，再把同样的条件写成公式。

固定表 `F`{.Agda}、关系 `R`{.Agda} 和输入 `x`{.Agda}。这四个条件不涉及论域，所以它们谈论的是任意的可构造集合。

**定义** (`Complete`{.Agda}) 当 `x`{.Agda} 在 `R`{.Agda} 下的每个前驱 `y`{.Agda} 都有记录的取值时，表 `F`{.Agda} 在 `x`{.Agda} 处是完整的：即存在某个 `u`{.Agda} 使 `F`{.Agda} 对 `y`{.Agda} 与 `u`{.Agda} 成立，这一存在是层化存在量化。完整性记住有一个条目存在，而不选定它，也不断言取值唯一。
<!--ja-->
## 崩壊の一階による記述

崩壊はメタ理論での再帰によって定義されており、`L` はその再帰を見ることができない。崩壊値を `L` の集合に集めるには、関係 `R`{.Agda} を定数として、一階の集合論の言語の論理式で崩壊を記述しなければならない。標準的な記述は次のとおりである。順序対の集合、すなわち表が、必要なすべての前者の値を記録しているとき、`z`{.Agda} は `p`{.Agda} の崩壊値である。まずメタ理論で表についての条件を述べ、次に同じ条件を論理式として書く。

表 `F`{.Agda}、関係 `R`{.Agda}、入力 `x`{.Agda} を固定する。四つの条件は論域に言及しないので、任意の構成可能集合について語る。

**定義** (`Complete`{.Agda}) `x`{.Agda} の `R`{.Agda} に関するすべての前者 `y`{.Agda} が記録された値をもつとき、表 `F`{.Agda} は `x`{.Agda} で完全である。すなわち、`F`{.Agda} が `y`{.Agda} と `u`{.Agda} について成り立つ `u`{.Agda} が存在し、この存在は層化存在量化である。完全性は、項目が存在することを覚えているだけで、一つを選ぶわけではなく、値が一意であるとも主張しない。
<!--/-->

```agda
Complete : S → S → S → Type (ℓ-suc ℓ)
Complete F R x = (y : S) → Holds R y x → ∥ Σ[ u ∶ S ] Holds F y u ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`Src`{.Agda}) The set `w`{.Agda} is a source value at `x`{.Agda} when it is the value that `F`{.Agda} records at some `R`{.Agda}-predecessor of `x`{.Agda}. Both the predecessor and its entry remain under the sheaf existential.
<!--zh-->
**定义** (`Src`{.Agda}) 当 `w`{.Agda} 是 `F`{.Agda} 在 `x`{.Agda} 的某个 `R`{.Agda}-前驱处记录的取值时，它是 `x`{.Agda} 处的源值。前驱及其条目都留在层化存在量化之下。
<!--ja-->
**定義** (`Src`{.Agda}) 集合 `w`{.Agda} は、`F`{.Agda} が `x`{.Agda} のある `R`{.Agda}-前者で記録する値であるとき、`x`{.Agda} での源の値である。前者とその項目はどちらも層化存在量化の下に残る。
<!--/-->

```agda
Src : S → S → S → S → Type (ℓ-suc ℓ)
Src F R x w = ∥ Σ[ y ∶ S ] (Holds R y x × Holds F y w) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`ValueIs`{.Agda}) A set `v`{.Agda} is the value at `x`{.Agda} when its members are exactly the source values: a member of `v`{.Agda} is a source value, and every source value is a member. In words, `v`{.Agda} is the set of the values recorded at the predecessors of `x`{.Agda}, read purely through membership.
<!--zh-->
**定义** (`ValueIs`{.Agda}) 当 `v`{.Agda} 的成员恰是源值时，它就是 `x`{.Agda} 处的取值：`v`{.Agda} 的成员是源值，每个源值也是 `v`{.Agda} 的成员。换言之，`v`{.Agda} 是 `x`{.Agda} 的各前驱处所记录取值的集合，只通过成员关系来读。
<!--ja-->
**定義** (`ValueIs`{.Agda}) 集合 `v`{.Agda} が `x`{.Agda} での値であるとは、その要素がちょうど源の値であることをいう。`v`{.Agda} の要素は源の値であり、すべての源の値は `v`{.Agda} の要素である。言い換えると、`v`{.Agda} は `x`{.Agda} の前者で記録された値の集合であり、帰属だけを通して読まれる。
<!--/-->

```agda
ValueIs : S → S → S → S → Type (ℓ-suc ℓ)
ValueIs F R x v = (w : S) → ((w .fst ∈ᵗ v .fst) → Src F R x w)
                          × (Src F R x w → (w .fst ∈ᵗ v .fst))
```

<!--en-->
**Definition** (`Correct`{.Agda}) A table is correct when each pair it contains is complete at its input and has exactly the predecessor values as its output. The condition names no domain: it requires no entries outside the table and forbids none. The uniqueness lemma below ties a recorded value to the collapse only for inputs that belong to `D`{.Agda}.
<!--zh-->
**定义** (`Correct`{.Agda}) 当表所含的每个有序对在其输入处完整，且其输出恰是各前驱的取值时，这张表是正确的。该条件不指名论域：它不要求表之外的条目，也不禁止它们。下面的唯一性引理只对属于 `D`{.Agda} 的输入，把记录的取值与塌缩联系起来。
<!--ja-->
**定義** (`Correct`{.Agda}) 表が正しいとは、それが含む各対について、その入力で完全であり、出力がちょうど前者の値であることをいう。この条件は論域を指定しない。表の外の項目を要求することも、禁じることもない。後の一意性の補題が、記録された値と崩壊を結びつけるのは、`D`{.Agda} に属する入力についてだけである。
<!--/-->

```agda
Correct : S → S → Type (ℓ-suc ℓ)
Correct F R = (x v : S) → Holds F x v → Complete F R x × ValueIs F R x v
```

<!--en-->
The four conditions are now written as formulas, so that they can be satisfied inside `L`. In an environment of length `n`{.Agda}, a position `f`{.Agda} holds the table, and `R`{.Agda} enters as a constant. The formula `appAt f i j`{.Agda} says that the ordered pair of the entries at positions `i`{.Agda} and `j`{.Agda} belongs to the entry at `f`{.Agda}, and `appC R i j`{.Agda} says the same for the constant `R`{.Agda}. Their adequacy theorems `appAt-adequate`{.Agda} and `appC-adequate`{.Agda} rewrite satisfaction of these atoms as membership in the sense of `Holds`{.Agda}. Under each quantifier the earlier positions shift by one, which is why `suc`{.Agda} appears in the formulas. Each formula comes with two lemmas, `-out`{.Agda} and `-in`{.Agda}, that translate between satisfaction and the condition of the metatheory. The definitions are `opaque`{.Agda}, so later proofs use the formulas only through these lemmas.

**Construction** (`completeAt`{.Agda}) The formula `completeAt f R x`{.Agda} quantifies over a candidate predecessor `y`{.Agda}: if `R`{.Agda} holds of `y`{.Agda} and `x`{.Agda}, then there is `u`{.Agda} such that the table at `f`{.Agda} holds of `y`{.Agda} and `u`{.Agda}. Under the existential quantifier, `u`{.Agda} occupies position zero and `y`{.Agda} position one, so the table sits at `suc (suc f)`{.Agda}.
<!--zh-->
现在把这四个条件写成公式，使它们能在 `L` 内部被满足。在长度为 `n`{.Agda} 的环境中，位置 `f`{.Agda} 放表，`R`{.Agda} 作为常元进入公式。公式 `appAt f i j`{.Agda} 说位置 `i`{.Agda} 与 `j`{.Agda} 处元素所成的有序对属于 `f`{.Agda} 处的元素，`appC R i j`{.Agda} 对常元 `R`{.Agda} 说同样的话。它们的充分性定理 `appAt-adequate`{.Agda} 与 `appC-adequate`{.Agda} 把这些原子的满足关系改写为 `Holds`{.Agda} 意义下的成员关系。每经过一个量词，先前的位置就移动一格，这就是公式中出现 `suc`{.Agda} 的原因。每个公式都带有两个引理 `-out`{.Agda} 与 `-in`{.Agda}，在满足关系与元理论中的条件之间互相翻译。这些定义是 `opaque`{.Agda} 的，所以之后的证明只通过这些引理使用公式。

**构造** (`completeAt`{.Agda}) 公式 `completeAt f R x`{.Agda} 对候选前驱 `y`{.Agda} 量化：若 `R`{.Agda} 对 `y`{.Agda} 与 `x`{.Agda} 成立，则存在 `u`{.Agda}，使 `f`{.Agda} 处的表对 `y`{.Agda} 与 `u`{.Agda} 成立。在存在量词之下，`u`{.Agda} 占据位置零，`y`{.Agda} 占据位置一，所以表位于 `suc (suc f)`{.Agda}。
<!--ja-->
四つの条件を論理式として書き、`L` の内部で充足できるようにする。長さ `n`{.Agda} の環境で、位置 `f`{.Agda} が表を保持し、`R`{.Agda} は定数として入る。論理式 `appAt f i j`{.Agda} は、位置 `i`{.Agda} と `j`{.Agda} の要素の順序対が `f`{.Agda} の要素に属することを述べ、`appC R i j`{.Agda} は定数 `R`{.Agda} について同じことを述べる。それらの妥当性定理 `appAt-adequate`{.Agda} と `appC-adequate`{.Agda} は、これらの原子の充足を `Holds`{.Agda} の意味での帰属として書き換える。量化子を一つ通るたびに以前の位置が一つずれるので、論理式に `suc`{.Agda} が現れる。各論理式には二つの補題 `-out`{.Agda} と `-in`{.Agda} が付き、充足とメタ理論の条件の間を翻訳する。定義は `opaque`{.Agda} なので、以後の証明は論理式をこれらの補題を通してだけ使う。

**構成** (`completeAt`{.Agda}) 論理式 `completeAt f R x`{.Agda} は候補の前者 `y`{.Agda} について量化する。`R`{.Agda} が `y`{.Agda} と `x`{.Agda} について成り立つなら、`f`{.Agda} の表が `y`{.Agda} と `u`{.Agda} について成り立つ `u`{.Agda} が存在する。存在量化子の下では `u`{.Agda} が位置 0、`y`{.Agda} が位置 1 を占めるので、表は `suc (suc f)`{.Agda} にある。
<!--/-->

```agda
opaque
  completeAt : ∀ {n} → Fin n → S → Fin n → Formula S n
  completeAt f R x =
    ∀̇ ( appC R zero (suc x)
      ⇒̇ ∃̇ (appAt (suc (suc f)) (suc zero) zero) )
```

<!--en-->
**Lemma** (`complete-out`{.Agda}) If the environment `γ`{.Agda} satisfies `completeAt f R x`{.Agda}, then the table at `f`{.Agda} is `Complete`{.Agda} at the entry at `x`{.Agda}.
<!--zh-->
**引理** (`complete-out`{.Agda}) 若环境 `γ`{.Agda} 满足 `completeAt f R x`{.Agda}，则 `f`{.Agda} 处的表在 `x`{.Agda} 处的元素上是 `Complete`{.Agda} 的。
<!--ja-->
**補題** (`complete-out`{.Agda}) 環境 `γ`{.Agda} が `completeAt f R x`{.Agda} を充足するなら、`f`{.Agda} の表は `x`{.Agda} の要素で `Complete`{.Agda} である。
<!--/-->

```agda
  complete-out : ∀ {n} (f : Fin n) (R : S) (x : Fin n) (γ : Vec S n)
               → ⟨ γ ⊨ completeAt f R x ⟩♯
               → Complete (lookup f γ) R (lookup x γ)
```

<!--en-->
**Proof** Let a predecessor `y`{.Agda} and a proof `p`{.Agda} that `R`{.Agda} holds of `y`{.Agda} and `x`{.Agda} be given. By `appC-adequate`{.Agda}, `p`{.Agda} is the antecedent that the hypothesis `h`{.Agda} asks for, and applying `h`{.Agda} gives a sheaf existential of a value. We keep the sheaf existential with `map♯`{.Agda} and convert the table atom to `Holds F y u`{.Agda} by `appAt-adequate`{.Agda}.
<!--zh-->
**证明** 给定前驱 `y`{.Agda} 和 `R`{.Agda} 对 `y`{.Agda} 与 `x`{.Agda} 成立的证明 `p`{.Agda}。由 `appC-adequate`{.Agda}，`p`{.Agda} 正是假设 `h`{.Agda} 所要的前件，应用 `h`{.Agda} 得到取值的层化存在量化。我们用 `map♯`{.Agda} 保留这个层化存在量化，并由 `appAt-adequate`{.Agda} 把表的原子转为 `Holds F y u`{.Agda}。
<!--ja-->
**証明** 前者 `y`{.Agda} と、`R`{.Agda} が `y`{.Agda} と `x`{.Agda} について成り立つことの証明 `p`{.Agda} が与えられたとする。`appC-adequate`{.Agda} により `p`{.Agda} は仮定 `h`{.Agda} が求める前件であり、`h`{.Agda} を適用すると値の層化存在量化が得られる。`map♯`{.Agda} で層化存在量化を保ち、表の原子を `appAt-adequate`{.Agda} で `Holds F y u`{.Agda} に変換する。
<!--/-->

```agda
  complete-out f R x γ h y p = map♯
    (λ { (u , q) → u , subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (u ∷ y ∷ γ)) q })
    (h y (subst ⟨_⟩♯ (sym (appC-adequate R zero (suc x) (y ∷ γ))) p))
```

<!--en-->
**Lemma** (`complete-in`{.Agda}) Conversely, completeness of the table at `f`{.Agda} at the entry at `x`{.Agda} gives satisfaction of `completeAt f R x`{.Agda}.
<!--zh-->
**引理** (`complete-in`{.Agda}) 反过来，`f`{.Agda} 处的表在 `x`{.Agda} 处元素上的完整性给出 `completeAt f R x`{.Agda} 的满足。
<!--ja-->
**補題** (`complete-in`{.Agda}) 逆に、`f`{.Agda} の表が `x`{.Agda} の要素で完全であることから、`completeAt f R x`{.Agda} の充足が従う。
<!--/-->

```agda
  complete-in : ∀ {n} (f : Fin n) (R : S) (x : Fin n) (γ : Vec S n)
              → Complete (lookup f γ) R (lookup x γ)
              → ⟨ γ ⊨ completeAt f R x ⟩♯
```

<!--en-->
**Proof** The two adequacy theorems are used in the opposite directions. The antecedent is read as `Holds R y x`{.Agda}, completeness supplies the value, and `map♯`{.Agda} converts its table fact into satisfaction of the existential atom.
<!--zh-->
**证明** 两个充分性定理反方向使用。前件被读作 `Holds R y x`{.Agda}，完整性提供取值，`map♯`{.Agda} 再把它的表事实转为存在原子的满足。
<!--ja-->
**証明** 二つの妥当性定理を逆向きに使う。前件を `Holds R y x`{.Agda} と読み、完全性が値を与え、`map♯`{.Agda} がその表についての事実を存在原子の充足に変換する。
<!--/-->

```agda
  complete-in f R x γ h y p = map♯
    (λ { (u , q) → u , subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (u ∷ y ∷ γ))) q })
    (h y (subst ⟨_⟩♯ (appC-adequate R zero (suc x) (y ∷ γ)) p))
```

<!--en-->
**Construction** (`srcAt`{.Agda}) The formula `srcAt f R x w`{.Agda} says that some `y`{.Agda} is an `R`{.Agda}-predecessor of `x`{.Agda} at which the table at `f`{.Agda} records `w`{.Agda}. The restriction to predecessors is expressed by the first conjunct, not by a bounded quantifier.
<!--zh-->
**构造** (`srcAt`{.Agda}) 公式 `srcAt f R x w`{.Agda} 说：存在 `x`{.Agda} 的某个 `R`{.Agda}-前驱 `y`{.Agda}，使 `f`{.Agda} 处的表在 `y`{.Agda} 处记录 `w`{.Agda}。对前驱的限制由第一个合取支表达，而不用有界量词。
<!--ja-->
**構成** (`srcAt`{.Agda}) 論理式 `srcAt f R x w`{.Agda} は、`x`{.Agda} のある `R`{.Agda}-前者 `y`{.Agda} が存在し、`f`{.Agda} の表がそこで `w`{.Agda} を記録することを述べる。前者への制限は有界量化子ではなく、最初の連言肢で表される。
<!--/-->

```agda
opaque
  srcAt : ∀ {n} → Fin n → S → Fin n → Fin n → Formula S n
  srcAt f R x w = ∃̇ ( appC R zero (suc x) ∧̇ appAt (suc f) zero (suc w) )
```

<!--en-->
**Lemma** (`src-out`{.Agda}) Satisfaction of `srcAt f R x w`{.Agda} gives `Src`{.Agda} for the corresponding entries.
<!--zh-->
**引理** (`src-out`{.Agda}) `srcAt f R x w`{.Agda} 的满足给出相应元素的 `Src`{.Agda}。
<!--ja-->
**補題** (`src-out`{.Agda}) `srcAt f R x w`{.Agda} の充足は、対応する要素についての `Src`{.Agda} を与える。
<!--/-->

```agda
  src-out : ∀ {n} (f : Fin n) (R : S) (x w : Fin n) (γ : Vec S n)
          → ⟨ γ ⊨ srcAt f R x w ⟩♯
          → Src (lookup f γ) R (lookup x γ) (lookup w γ)
```

<!--en-->
**Proof** The semantic existential is already a sheaf existential. Under `map♯`{.Agda}, each witness `y`{.Agda} is kept, its first conjunct is converted to `Holds R y x`{.Agda} by `appC-adequate`{.Agda}, and its second to `Holds F y w`{.Agda} by `appAt-adequate`{.Agda}.
<!--zh-->
**证明** 语义上的存在量化本来就是层化存在量化。在 `map♯`{.Agda} 之下保留每个见证 `y`{.Agda}，其第一个合取支由 `appC-adequate`{.Agda} 转为 `Holds R y x`{.Agda}，第二个由 `appAt-adequate`{.Agda} 转为 `Holds F y w`{.Agda}。
<!--ja-->
**証明** 意味論の存在量化はもともと層化存在量化である。`map♯`{.Agda} の下で各証人 `y`{.Agda} を保ち、その最初の連言肢を `appC-adequate`{.Agda} で `Holds R y x`{.Agda} に、二番目を `appAt-adequate`{.Agda} で `Holds F y w`{.Agda} に変換する。
<!--/-->

```agda
  src-out f R x w γ = map♯ (λ { (y , (p , q)) → y
    , ( subst ⟨_⟩♯ (appC-adequate R zero (suc x) (y ∷ γ)) p
      , subst ⟨_⟩♯ (appAt-adequate (suc f) zero (suc w) (y ∷ γ)) q ) })
```

<!--en-->
**Lemma** (`src-in`{.Agda}) Conversely, `Src`{.Agda} gives satisfaction of `srcAt f R x w`{.Agda}.
<!--zh-->
**引理** (`src-in`{.Agda}) 反过来，`Src`{.Agda} 给出 `srcAt f R x w`{.Agda} 的满足。
<!--ja-->
**補題** (`src-in`{.Agda}) 逆に、`Src`{.Agda} は `srcAt f R x w`{.Agda} の充足を与える。
<!--/-->

```agda
  src-in : ∀ {n} (f : Fin n) (R : S) (x w : Fin n) (γ : Vec S n)
         → Src (lookup f γ) R (lookup x γ) (lookup w γ)
         → ⟨ γ ⊨ srcAt f R x w ⟩♯
```

<!--en-->
**Proof** The two conversions of the previous proof are used backwards under `map♯`{.Agda}.
<!--zh-->
**证明** 上一个证明中的两个转换在 `map♯`{.Agda} 之下反向使用。
<!--ja-->
**証明** 前の証明の二つの変換を、`map♯`{.Agda} の下で逆向きに使う。
<!--/-->

```agda
  src-in f R x w γ = map♯ (λ { (y , (p , q)) → y
    , ( subst ⟨_⟩♯ (sym (appC-adequate R zero (suc x) (y ∷ γ))) p
      , subst ⟨_⟩♯ (sym (appAt-adequate (suc f) zero (suc w) (y ∷ γ))) q ) })
```

<!--en-->
**Construction** (`valueAt`{.Agda}) The formula `valueAt f R x v`{.Agda} quantifies over a set `w`{.Agda} and states both implications between `w ∈ v`{.Agda} and `srcAt`{.Agda}. Its definition unfolds `srcAt`{.Agda}, so that `ValueIs`{.Agda} is presented as a single formula.
<!--zh-->
**构造** (`valueAt`{.Agda}) 公式 `valueAt f R x v`{.Agda} 对集合 `w`{.Agda} 量化，陈述 `w ∈ v`{.Agda} 与 `srcAt`{.Agda} 之间的两个蕴涵。它的定义展开 `srcAt`{.Agda}，使 `ValueIs`{.Agda} 呈现为一条公式。
<!--ja-->
**構成** (`valueAt`{.Agda}) 論理式 `valueAt f R x v`{.Agda} は集合 `w`{.Agda} について量化し、`w ∈ v`{.Agda} と `srcAt`{.Agda} の間の二つの含意を述べる。定義は `srcAt`{.Agda} を展開し、`ValueIs`{.Agda} を一つの論理式として提示する。
<!--/-->

```agda
opaque
  unfolding srcAt
  valueAt : ∀ {n} → Fin n → S → Fin n → Fin n → Formula S n
```

<!--en-->
The body is the conjunction of the two implications. Since `w`{.Agda} is bound, `srcAt`{.Agda} is applied one position deeper, with `w`{.Agda} at position zero.
<!--zh-->
主体是两个蕴涵的合取。由于 `w`{.Agda} 被约束，`srcAt`{.Agda} 作用于深一格的位置，`w`{.Agda} 在位置零。
<!--ja-->
本体は二つの含意の連言である。`w`{.Agda} が束縛されるので、`srcAt`{.Agda} は一つ深い位置で適用され、`w`{.Agda} は位置 0 にある。
<!--/-->

```agda
  valueAt f R x v =
    ∀̇ ( ((var zero ∈̇ var (suc v)) ⇒̇ srcAt (suc f) R (suc x) zero)
      ∧̇ (srcAt (suc f) R (suc x) zero ⇒̇ (var zero ∈̇ var (suc v))) )
```

<!--en-->
**Lemma** (`value-out`{.Agda}) Satisfaction of `valueAt f R x v`{.Agda} gives `ValueIs`{.Agda} for the corresponding entries.
<!--zh-->
**引理** (`value-out`{.Agda}) `valueAt f R x v`{.Agda} 的满足给出相应元素的 `ValueIs`{.Agda}。
<!--ja-->
**補題** (`value-out`{.Agda}) `valueAt f R x v`{.Agda} の充足は、対応する要素についての `ValueIs`{.Agda} を与える。
<!--/-->

```agda
  value-out : ∀ {n} (f : Fin n) (R : S) (x v : Fin n) (γ : Vec S n)
            → ⟨ γ ⊨ valueAt f R x v ⟩♯
            → ValueIs (lookup f γ) R (lookup x γ) (lookup v γ)
```

<!--en-->
**Proof** For a given `w`{.Agda}, the first component of the hypothesis becomes the forward implication, with `src-out`{.Agda} converting its conclusion. In the second component, `src-in`{.Agda} converts the source before the hypothesis is applied.
<!--zh-->
**证明** 对给定的 `w`{.Agda}，假设的第一分量成为正向蕴涵，其结论由 `src-out`{.Agda} 转换。在第二分量中，先由 `src-in`{.Agda} 转换源，再应用假设。
<!--ja-->
**証明** 与えられた `w`{.Agda} について、仮定の第一成分が順方向の含意となり、その結論は `src-out`{.Agda} で変換される。第二成分では、仮定を適用する前に `src-in`{.Agda} で源を変換する。
<!--/-->

```agda
  value-out f R x v γ h w =
      (λ w∈ → src-out (suc f) R (suc x) zero (w ∷ γ) (h w .fst w∈))
    , (λ s → h w .snd (src-in (suc f) R (suc x) zero (w ∷ γ) s))
```

<!--en-->
**Lemma** (`value-in`{.Agda}) Conversely, `ValueIs`{.Agda} gives satisfaction of `valueAt f R x v`{.Agda}.
<!--zh-->
**引理** (`value-in`{.Agda}) 反过来，`ValueIs`{.Agda} 给出 `valueAt f R x v`{.Agda} 的满足。
<!--ja-->
**補題** (`value-in`{.Agda}) 逆に、`ValueIs`{.Agda} は `valueAt f R x v`{.Agda} の充足を与える。
<!--/-->

```agda
  value-in : ∀ {n} (f : Fin n) (R : S) (x v : Fin n) (γ : Vec S n)
           → ValueIs (lookup f γ) R (lookup x γ) (lookup v γ)
           → ⟨ γ ⊨ valueAt f R x v ⟩♯
```

<!--en-->
**Proof** The same two lemmas are exchanged: `src-in`{.Agda} converts the source of the forward implication, and `src-out`{.Agda} converts the hypothesis of the backward one.
<!--zh-->
**证明** 两个引理对调使用：`src-in`{.Agda} 转换正向蕴涵的源，`src-out`{.Agda} 转换反向蕴涵的假设。
<!--ja-->
**証明** 同じ二つの補題を入れ替えて使う。`src-in`{.Agda} は順方向の含意の源を変換し、`src-out`{.Agda} は逆方向の含意の仮定を変換する。
<!--/-->

```agda
  value-in f R x v γ h w =
      (λ w∈ → src-in (suc f) R (suc x) zero (w ∷ γ) (h w .fst w∈))
    , (λ s → h w .snd (src-out (suc f) R (suc x) zero (w ∷ γ) s))
```

<!--en-->
**Construction** (`correctAt`{.Agda}) The formula `correctAt f R`{.Agda} quantifies over a pair of a value and an input that the table contains, and conjoins `completeAt`{.Agda} and `valueAt`{.Agda} at it. It unfolds both, and the table sits at `suc (suc f)`{.Agda} because two quantifiers are bound.
<!--zh-->
**构造** (`correctAt`{.Agda}) 公式 `correctAt f R`{.Agda} 对表所含的取值与输入的有序对量化，并在该对处合取 `completeAt`{.Agda} 与 `valueAt`{.Agda}。它展开两者，又因为约束了两个量词，表位于 `suc (suc f)`{.Agda}。
<!--ja-->
**構成** (`correctAt`{.Agda}) 論理式 `correctAt f R`{.Agda} は、表が含む値と入力の対について量化し、そこで `completeAt`{.Agda} と `valueAt`{.Agda} を連言にする。両方を展開し、二つの量化子が束縛されるので、表は `suc (suc f)`{.Agda} にある。
<!--/-->

```agda
opaque
  unfolding completeAt valueAt
  correctAt : ∀ {n} → Fin n → S → Formula S n
```

<!--en-->
The antecedent is the table atom for the input at position one and the value at position zero. The conclusion is `completeAt`{.Agda} at the input together with `valueAt`{.Agda} at the input and the value.
<!--zh-->
前件是位置一的输入与位置零的取值对应的表原子。结论是在该输入处的 `completeAt`{.Agda}，加上在该输入与取值处的 `valueAt`{.Agda}。
<!--ja-->
前件は、位置 1 の入力と位置 0 の値についての表の原子である。結論は、その入力での `completeAt`{.Agda} と、その入力と値での `valueAt`{.Agda} である。
<!--/-->

```agda
  correctAt f R =
    ∀̇ (∀̇ ( appAt (suc (suc f)) (suc zero) zero
          ⇒̇ ( completeAt (suc (suc f)) R (suc zero)
            ∧̇ valueAt (suc (suc f)) R (suc zero) zero ) ))
```

<!--en-->
**Lemma** (`correct-out`{.Agda}) Satisfaction of `correctAt f R`{.Agda} gives `Correct`{.Agda} for the table at `f`{.Agda}.
<!--zh-->
**引理** (`correct-out`{.Agda}) `correctAt f R`{.Agda} 的满足给出 `f`{.Agda} 处的表的 `Correct`{.Agda}。
<!--ja-->
**補題** (`correct-out`{.Agda}) `correctAt f R`{.Agda} の充足は、`f`{.Agda} の表についての `Correct`{.Agda} を与える。
<!--/-->

```agda
  correct-out : ∀ {n} (f : Fin n) (R : S) (γ : Vec S n)
              → ⟨ γ ⊨ correctAt f R ⟩♯ → Correct (lookup f γ) R
```

<!--en-->
**Proof** Given `x`{.Agda}, `v`{.Agda} and a pair `p`{.Agda} in the table, `appAt-adequate`{.Agda} converts `p`{.Agda} into the antecedent of the hypothesis. The conclusion splits into completeness, translated by `complete-out`{.Agda}, and the value condition, translated by `value-out`{.Agda}.
<!--zh-->
**证明** 给定 `x`{.Agda}、`v`{.Agda} 和表中的有序对 `p`{.Agda}，`appAt-adequate`{.Agda} 把 `p`{.Agda} 转为假设的前件。结论分成完整性和取值条件，前者由 `complete-out`{.Agda} 翻译，后者由 `value-out`{.Agda} 翻译。
<!--ja-->
**証明** `x`{.Agda}、`v`{.Agda} と、表の中の対 `p`{.Agda} が与えられたとする。`appAt-adequate`{.Agda} が `p`{.Agda} を仮定の前件に変換する。結論は完全性と値の条件に分かれ、前者は `complete-out`{.Agda} で、後者は `value-out`{.Agda} で翻訳される。
<!--/-->

```agda
  correct-out f R γ h x v p =
    let (c , w) = h x v (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ x ∷ γ))) p)
    in complete-out (suc (suc f)) R (suc zero) (v ∷ x ∷ γ) c
     , value-out (suc (suc f)) R (suc zero) zero (v ∷ x ∷ γ) w
```

<!--en-->
**Lemma** (`correct-in`{.Agda}) Conversely, `Correct`{.Agda} for the table at `f`{.Agda} gives satisfaction of `correctAt f R`{.Agda}.
<!--zh-->
**引理** (`correct-in`{.Agda}) 反过来，`f`{.Agda} 处的表的 `Correct`{.Agda} 给出 `correctAt f R`{.Agda} 的满足。
<!--ja-->
**補題** (`correct-in`{.Agda}) 逆に、`f`{.Agda} の表についての `Correct`{.Agda} は `correctAt f R`{.Agda} の充足を与える。
<!--/-->

```agda
  correct-in : ∀ {n} (f : Fin n) (R : S) (γ : Vec S n)
             → Correct (lookup f γ) R → ⟨ γ ⊨ correctAt f R ⟩♯
```

<!--en-->
**Proof** The same decomposition is used backwards, with `complete-in`{.Agda} and `value-in`{.Agda}.
<!--zh-->
**证明** 同样的分解反向使用，用 `complete-in`{.Agda} 与 `value-in`{.Agda}。
<!--ja-->
**証明** 同じ分解を逆向きに使い、`complete-in`{.Agda} と `value-in`{.Agda} を用いる。
<!--/-->

```agda
  correct-in f R γ h x v p =
    let (c , w) = h x v (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ x ∷ γ)) p)
    in complete-in (suc (suc f)) R (suc zero) (v ∷ x ∷ γ) c
     , value-in (suc (suc f)) R (suc zero) zero (v ∷ x ∷ γ) w
```

<!--en-->
## A formula for the collapse

A value `z`{.Agda} is the collapse of an input `p`{.Agda} when some correct table records the pair of `p`{.Agda} and `z`{.Agda}. This is a formula with one existential quantifier, and its two free variables are the value, at position zero, and the input, at position one. That is the shape a recursion in `L` needs, and the submodule `ColFo`{.Agda}, which fixes the relation `R`{.Agda}, defines it with its two translation lemmas.
<!--zh-->
## 塌缩的公式

当某张正确表记录了 `p`{.Agda} 与 `z`{.Agda} 的有序对时，`z`{.Agda} 就是输入 `p`{.Agda} 的塌缩值。这是带一个存在量词的公式，它的两个自由变元是位置零的取值和位置一的输入。这正是 `L` 中的递归所需的形状，固定了关系 `R`{.Agda} 的子模块 `ColFo`{.Agda} 连同两个翻译引理定义了它。
<!--ja-->
## 崩壊の論理式

ある正しい表が `p`{.Agda} と `z`{.Agda} の対を記録しているとき、`z`{.Agda} は入力 `p`{.Agda} の崩壊値である。これは存在量化子を一つもつ論理式であり、二つの自由変数は位置 0 の値と位置 1 の入力である。これは `L` での再帰が必要とする形であり、関係 `R`{.Agda} を固定する部分モジュール `ColFo`{.Agda} が、二つの翻訳の補題とともにそれを定義する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ColFo (R : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`colFo`{.Agda}) Under the existential quantifier for the table, the formula conjoins `correctAt zero R`{.Agda}, correctness of the table at position zero, with `appAt zero (suc (suc zero)) (suc zero)`{.Agda}, which says that the pair of the input, now at position two, and the value, now at position one, belongs to the table. Like the formulas above, it is `opaque`{.Agda}.
<!--zh-->
**构造** (`colFo`{.Agda}) 在表的存在量词之下，公式把 `correctAt zero R`{.Agda}，即位置零的表是正确的，与 `appAt zero (suc (suc zero)) (suc zero)`{.Agda} 合取，后者说输入 (现在在位置二) 与取值 (现在在位置一) 的有序对属于该表。与上面的公式一样，它是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`colFo`{.Agda}) 論理式は、表についての存在量化子の下で、位置 0 の表が正しいことを表す `correctAt zero R`{.Agda} と、`appAt zero (suc (suc zero)) (suc zero)`{.Agda} の連言をとる。後者は、いま位置 2 にある入力と位置 1 にある値の順序対が表に属することを述べる。上の論理式と同様に、これは `opaque`{.Agda} である。
<!--/-->

```agda
  opaque
    unfolding correctAt
    colFo : Formula S 2
    colFo = ∃̇ ( correctAt zero R
              ∧̇ appAt zero (suc (suc zero)) (suc zero) )
```

<!--en-->
**Lemma** (`colFo-out`{.Agda}) If `z`{.Agda} and `p`{.Agda} satisfy `colFo`{.Agda}, then there is a correct table that holds of `p`{.Agda} and `z`{.Agda}. The conclusion is a sheaf existential, since the formula supplies a table without choosing one.
<!--zh-->
**引理** (`colFo-out`{.Agda}) 若 `z`{.Agda} 与 `p`{.Agda} 满足 `colFo`{.Agda}，则存在一张正确的表，它对 `p`{.Agda} 与 `z`{.Agda} 成立。结论是层化存在量化，因为公式提供一张表，却不选定它。
<!--ja-->
**補題** (`colFo-out`{.Agda}) `z`{.Agda} と `p`{.Agda} が `colFo`{.Agda} を充足するなら、`p`{.Agda} と `z`{.Agda} について成り立つ正しい表が存在する。結論は層化存在量化であり、論理式は表を与えるが、一つを選ぶわけではない。
<!--/-->

```agda
    colFo-out : (z p : S) → ⟨ (z ∷ p ∷ []) ⊨ colFo ⟩♯
              → ∥ Σ[ F ∶ S ] (Correct F R × Holds F p z) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Under `map♯`{.Agda}, `correct-out`{.Agda} translates the first conjunct and `appAt-adequate`{.Agda} the second.
<!--zh-->
**证明** 在 `map♯`{.Agda} 之下，`correct-out`{.Agda} 翻译第一个合取支，`appAt-adequate`{.Agda} 翻译第二个。
<!--ja-->
**証明** `map♯`{.Agda} の下で、`correct-out`{.Agda} が最初の連言肢を、`appAt-adequate`{.Agda} が二番目を翻訳する。
<!--/-->

```agda
    colFo-out z p = map♯ (λ { (F , (hc , ha)) → F
      , ( correct-out zero R (F ∷ z ∷ p ∷ []) hc
        , subst ⟨_⟩♯ (appAt-adequate zero (suc (suc zero)) (suc zero)
            (F ∷ z ∷ p ∷ [])) ha ) })
```

<!--en-->
**Lemma** (`colFo-in`{.Agda}) Conversely, a correct table `F`{.Agda} that holds of `p`{.Agda} and `z`{.Agda} gives satisfaction of `colFo`{.Agda}, with `F`{.Agda} as the witness of the existential.
<!--zh-->
**引理** (`colFo-in`{.Agda}) 反过来，对 `p`{.Agda} 与 `z`{.Agda} 成立的正确表 `F`{.Agda} 给出 `colFo`{.Agda} 的满足，以 `F`{.Agda} 为存在量词的见证。
<!--ja-->
**補題** (`colFo-in`{.Agda}) 逆に、`p`{.Agda} と `z`{.Agda} について成り立つ正しい表 `F`{.Agda} は `colFo`{.Agda} の充足を与え、`F`{.Agda} が存在量化子の証人となる。
<!--/-->

```agda
    colFo-in : (z p F : S) → Correct F R → Holds F p z
             → ⟨ (z ∷ p ∷ []) ⊨ colFo ⟩♯
```

<!--en-->
**Proof** The witness `F`{.Agda} is introduced by `∣_∣♯`{.Agda}, with `correct-in`{.Agda} for the first conjunct and the inverse direction of `appAt-adequate`{.Agda} for the second.
<!--zh-->
**证明** 见证 `F`{.Agda} 由 `∣_∣♯`{.Agda} 引入，第一个合取支用 `correct-in`{.Agda}，第二个用 `appAt-adequate`{.Agda} 的反方向。
<!--ja-->
**証明** 証人 `F`{.Agda} を `∣_∣♯`{.Agda} で導入し、最初の連言肢には `correct-in`{.Agda} を、二番目には `appAt-adequate`{.Agda} の逆向きを用いる。
<!--/-->

```agda
    colFo-in z p F hc hp = ∣ F
      , ( correct-in zero R (F ∷ z ∷ p ∷ []) hc
        , subst ⟨_⟩♯ (sym (appAt-adequate zero (suc (suc zero)) (suc zero)
            (F ∷ z ∷ p ∷ []))) hp ) ∣♯
```

</div>
</details>

<!--en-->
## The collapse inside `L`

We now show that `colFo`{.Agda} defines the collapse. Correct tables are unique where they record a value, and a correct table exists for every index. Uniqueness is proved first, by induction along the relation, and existence second, by assembling a table from the predecessors of a given index. The module `Internal`{.Agda} fixes `D`{.Agda}, `R`{.Agda} and `Rsub`{.Agda}, opens `Collapse`{.Agda}, and adds the formula `colFo`{.Agda} of `R`{.Agda} together with the formula for the ordered pairs of its solutions.
<!--zh-->
## `L` 内部的塌缩

现在证明 `colFo`{.Agda} 定义了塌缩。正确表在它记录取值之处是唯一的，并且每个指标都有一张正确表。先沿关系归纳证明唯一性，再从给定指标的各前驱装配一张表来证明存在性。模块 `Internal`{.Agda} 固定 `D`{.Agda}、`R`{.Agda} 与 `Rsub`{.Agda}，打开 `Collapse`{.Agda}，并加入 `R`{.Agda} 的公式 `colFo`{.Agda}，以及它的解所成有序对的公式。
<!--ja-->
## `L` の内部の崩壊

ここで `colFo`{.Agda} が崩壊を定義することを示す。正しい表は、値を記録する場所で一意であり、すべての添字に正しい表が存在する。まず関係に沿った帰納で一意性を示し、次に与えられた添字の前者たちから表を組み立てて存在を示す。モジュール `Internal`{.Agda} は `D`{.Agda}、`R`{.Agda}、`Rsub`{.Agda} を固定し、`Collapse`{.Agda} を開き、`R`{.Agda} の論理式 `colFo`{.Agda} と、その解の順序対の論理式を加える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Internal (D R : S)
                (Rsub : (y x : S) → Holds R y x
                      → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Collapse`{.Agda} publicly, name the formula `colFo`{.Agda} with its two translation lemmas `CF`{.Agda}, and apply `PairFo`{.Agda} to `colFo`{.Agda}. The result `pairFo`{.Agda} says that an element is the ordered pair of an input with a value that satisfies `colFo`{.Agda} at it, and `pair-in`{.Agda} and `pair-out`{.Agda} are its two directions.
<!--zh-->
我们公开地打开 `Collapse`{.Agda}，把公式 `colFo`{.Agda} 连同两个翻译引理命名为 `CF`{.Agda}，并把 `PairFo`{.Agda} 作用于 `colFo`{.Agda}。得到的 `pairFo`{.Agda} 说某个元素是一个输入与一个取值的有序对，且该取值在这个输入处满足 `colFo`{.Agda}；`pair-in`{.Agda} 与 `pair-out`{.Agda} 是它的两个方向。
<!--ja-->
`Collapse`{.Agda} を公開で開き、論理式 `colFo`{.Agda} とその二つの翻訳の補題を `CF`{.Agda} と名づけ、`colFo`{.Agda} に `PairFo`{.Agda} を適用する。得られる `pairFo`{.Agda} は、ある要素が入力と、その入力で `colFo`{.Agda} を充足する値との順序対であることを述べ、`pair-in`{.Agda} と `pair-out`{.Agda} がその二つの向きである。
<!--/-->

```agda
  open Collapse D R Rsub public
  module CF = ColFo R using ( colFo; colFo-in; colFo-out )
  module PF = PairFo CF.colFo using ( pair-in; pair-out; pairFo )
```

<!--en-->
**Lemma** (`up-toDom`{.Agda}) The constructible set named by the index recovered from a member `q`{.Agda} is `q`{.Agda} itself. The underlying sets agree by `toDom-val`{.Agda}, and constructibility is a proposition, so `Σ≡Prop`{.Agda} identifies the elements.
<!--zh-->
**引理** (`up-toDom`{.Agda}) 由成员 `q`{.Agda} 恢复的指标所命名的可构造集合就是 `q`{.Agda} 本身。底层集合由 `toDom-val`{.Agda} 一致，而可构造性是命题，所以 `Σ≡Prop`{.Agda} 把两个元素等同起来。
<!--ja-->
**補題** (`up-toDom`{.Agda}) 要素 `q`{.Agda} から復元された添字が名指す構成可能集合は `q`{.Agda} 自身である。基礎となる集合は `toDom-val`{.Agda} により一致し、構成可能性は命題なので、`Σ≡Prop`{.Agda} が二つの要素を同一視する。
<!--/-->

```agda
  up-toDom : (q : S) (mq : Mem q) → up (toDom q mq) ≡ q
  up-toDom q mq = Σ≡Prop (λ v → (isL v) .snd) (toDom-val q mq)
```

<!--en-->
**Lemma** (`colFo-at`{.Agda}) Satisfaction of `colFo`{.Agda} for a given value transports along an equality of inputs.
<!--zh-->
**引理** (`colFo-at`{.Agda}) 对给定取值的 `colFo`{.Agda} 的满足，沿输入的相等传输。
<!--ja-->
**補題** (`colFo-at`{.Agda}) 与えられた値についての `colFo`{.Agda} の充足は、入力の等式に沿って輸送される。
<!--/-->

```agda
  colFo-at : (v : S) {x y : S} → x ≡ y
           → ⟨ (v ∷ x ∷ []) ⊨ CF.colFo ⟩♯ → ⟨ (v ∷ y ∷ []) ⊨ CF.colFo ⟩♯
  colFo-at v e = subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ CF.colFo ⟩♯) e
```

<!--en-->
The next submodule adds the hypotheses of the collapse, `wf`{.Agda} and `≺-trans`{.Agda}, so that `col`{.Agda} is available and can be compared with the tables that `colFo`{.Agda} speaks about. Its first results show that a correct table can record only the collapse value.
<!--zh-->
下一个子模块加入塌缩的假设 `wf`{.Agda} 与 `≺-trans`{.Agda}，使 `col`{.Agda} 可用，并可以与 `colFo`{.Agda} 所谈论的表作比较。它最先的结果表明，一张正确表只能记录塌缩值。
<!--ja-->
次の部分モジュールは崩壊の仮定 `wf`{.Agda} と `≺-trans`{.Agda} を加え、`col`{.Agda} が使えるようにして、`colFo`{.Agda} が語る表と比較できるようにする。最初の結果は、正しい表が記録できるのは崩壊値だけであることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Graph (wf : W.WellFounded♯)
               (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Col`{.Agda} publicly. It provides the collapse `col`{.Agda} with its laws, and the constructible collapse `colʟ`{.Agda}.
<!--zh-->
我们公开地打开 `Col`{.Agda}。它提供塌缩 `col`{.Agda} 及其定律，以及可构造的塌缩 `colʟ`{.Agda}。
<!--ja-->
`Col`{.Agda} を公開で開く。これは崩壊 `col`{.Agda} とその法則、および構成可能な崩壊 `colʟ`{.Agda} を与える。
<!--/-->

```agda
    open Col wf ≺-trans public
```

<!--en-->
**Lemma** (`≺-irrefl`{.Agda}) No index precedes itself. The statement `a ≺ a → ⊥₀`{.Agda} is a negation, hence null, so induction along the relation applies. If `a ≺ a`{.Agda}, the induction hypothesis at the predecessor `a`{.Agda}, applied to the given proof, refutes it.
<!--zh-->
**引理** (`≺-irrefl`{.Agda}) 没有指标先于它自身。陈述 `a ≺ a → ⊥₀`{.Agda} 是否定，因而是零化的，所以沿关系的归纳适用。若 `a ≺ a`{.Agda}，则归纳假设在前驱 `a`{.Agda} 处作用于所给的证明，就推出矛盾。
<!--ja-->
**補題** (`≺-irrefl`{.Agda}) どの添字も自分自身に先行しない。主張 `a ≺ a → ⊥₀`{.Agda} は否定なので零化命題であり、関係に沿った帰納が使える。`a ≺ a`{.Agda} なら、前者 `a`{.Agda} での帰納の仮定を、与えられた証明に適用して矛盾が出る。
<!--/-->

```agda
    ≺-irrefl : (a : Dom) → a ≺ a → ⊥₀
    ≺-irrefl = W.induction wf Irr (λ a P d f h → d λ p → f p h) (λ a rec h → rec a h h)
      where
      Irr : Dom → hProp ℓ
      Irr a = (a ≺ a → ⊥₀) , isPropΠ λ _ → isProp⊥
```

<!--en-->
**Lemma** (`correct-val`{.Agda}) Let `F`{.Agda} be a correct table. If `F`{.Agda} holds of `up a`{.Agda} and `v`{.Agda}, then the underlying set of `v`{.Agda} is the collapse `col a`{.Agda}. A correct table thus agrees with the collapse at every index for which it records a value. The proof is by induction along `_≺_`{.Agda}, and the helper `Val`{.Agda} below states the claim for one index.
<!--zh-->
**引理** (`correct-val`{.Agda}) 设 `F`{.Agda} 是正确表。若 `F`{.Agda} 对 `up a`{.Agda} 与 `v`{.Agda} 成立，则 `v`{.Agda} 的底层集合就是塌缩 `col a`{.Agda}。于是正确表在它记录取值的每个指标上都与塌缩一致。证明沿 `_≺_`{.Agda} 归纳，下面的辅助定义 `Val`{.Agda} 对一个指标陈述这个断言。
<!--ja-->
**補題** (`correct-val`{.Agda}) `F`{.Agda} を正しい表とする。`F`{.Agda} が `up a`{.Agda} と `v`{.Agda} について成り立つなら、`v`{.Agda} の基礎となる集合は崩壊 `col a`{.Agda} である。こうして正しい表は、値を記録するすべての添字で崩壊と一致する。証明は `_≺_`{.Agda} に沿った帰納であり、以下の補助定義 `Val`{.Agda} が一つの添字についての主張を述べる。
<!--/-->

```agda
    correct-val : (F : S) → Correct F R → (a : Dom) (v : S)
                → Holds F (up a) v → v .fst ≡ col a
    correct-val F hc = W.induction wf Val nullVal go
      where
```

<!--en-->
The family `Val`{.Agda} sends `a`{.Agda} to the proposition that every value recorded for `up a`{.Agda} is the collapse of `a`{.Agda}. It quantifies over `S`{.Agda}, so it lives one level up, and it is a proposition because equality in the hierarchy is.
<!--zh-->
族 `Val`{.Agda} 把 `a`{.Agda} 送到这样的命题：为 `up a`{.Agda} 记录的每个取值都是 `a`{.Agda} 的塌缩。它对 `S`{.Agda} 量化，所以位于高一个等级，又因为层级中的相等是命题，所以它是命题。
<!--ja-->
族 `Val`{.Agda} は `a`{.Agda} を、`up a`{.Agda} について記録されたすべての値が `a`{.Agda} の崩壊であるという命題に送る。それは `S`{.Agda} について量化するので一つ上のレベルにあり、階層での等式が命題なので命題である。
<!--/-->

```agda
      Val : Dom → hProp (ℓ-suc ℓ)
      Val a = ((v : S) → Holds F (up a) v → v .fst ≡ col a)
            , isPropΠ λ v → isPropΠ λ _ → trunc (v .fst) (col a)
```

<!--en-->
The statement is null: if it holds under every proof of an irrefutable proposition, it holds outright. For an equality of two sets this is the separation property `sep`{.Agda} of the hierarchy. Nullness is what allows induction to prove the statement.
<!--zh-->
这个陈述是零化的：若它在不可反驳命题的每个证明之下都成立，则它无条件成立。对两个集合的相等，这是层级的分离性质 `sep`{.Agda}。正是零化性使归纳能够证明该陈述。
<!--ja-->
この主張は零化である。反論不能な命題の任意の証明の下で成り立つなら、無条件に成り立つ。二つの集合の等式については、これは階層の分出の性質 `sep`{.Agda} による。零化であることが、帰納によってこの主張を証明することを可能にする。
<!--/-->

```agda
      nullVal : (a : Dom) → isNull ℓ (Val a)
      nullVal a P d f v h = sep P d (v .fst) (col a) λ p → f p v h
```

<!--en-->
For the induction step, let `IH`{.Agda} be the statement for all predecessors of `a`{.Agda} and let `v`{.Agda} be a value recorded for `up a`{.Agda}. Two sets with the same members are equal, by `extensionalV`{.Agda}, so it suffices to compare membership of an arbitrary `w`{.Agda}, and `Ω♯⁺≡`{.Agda} turns the two implications into an equality of truth values. The correctness of `F`{.Agda} at the recorded pair gives the two ingredients `cmp`{.Agda} and `val`{.Agda}: completeness at `up a`{.Agda} and the value condition for `v`{.Agda}.
<!--zh-->
对归纳步，设 `IH`{.Agda} 是对 `a`{.Agda} 的全体前驱的陈述，设 `v`{.Agda} 是为 `up a`{.Agda} 记录的取值。成员相同的两个集合相等，这是 `extensionalV`{.Agda}，所以只需比较任意 `w`{.Agda} 的成员关系，再由 `Ω♯⁺≡`{.Agda} 把两个蕴涵变成真值的相等。表 `F`{.Agda} 在所记录的有序对处的正确性给出两个要素 `cmp`{.Agda} 与 `val`{.Agda}：`up a`{.Agda} 处的完整性，以及 `v`{.Agda} 的取值条件。
<!--ja-->
帰納段階では、`IH`{.Agda} を `a`{.Agda} のすべての前者についての主張とし、`v`{.Agda} を `up a`{.Agda} について記録された値とする。要素が同じ二つの集合は `extensionalV`{.Agda} により等しいので、任意の `w`{.Agda} の帰属を比べれば十分であり、`Ω♯⁺≡`{.Agda} が二つの含意を真理値の等式にする。記録された対での `F`{.Agda} の正しさが二つの材料 `cmp`{.Agda} と `val`{.Agda}、すなわち `up a`{.Agda} での完全性と `v`{.Agda} の値の条件を与える。
<!--/-->

```agda
      go : (a : Dom) → ((b : Dom) → b ≺ a → (v : S) → Holds F (up b) v → v .fst ≡ col b)
         → (v : S) → Holds F (up a) v → v .fst ≡ col a
      go a IH v hv = extensionalV {a = v .fst} {b = col a} (λ w → Ω♯⁺≡ (fwd w) (bwd w))
        where
```

<!--en-->
The completeness at `up a`{.Agda} and the value condition are read off the correctness of `F`{.Agda} at the pair of `up a`{.Agda} and `v`{.Agda}.
<!--zh-->
`up a`{.Agda} 处的完整性和取值条件，从 `F`{.Agda} 在 `up a`{.Agda} 与 `v`{.Agda} 的有序对处的正确性读出。
<!--ja-->
`up a`{.Agda} での完全性と値の条件は、`F`{.Agda} が `up a`{.Agda} と `v`{.Agda} の対で正しいことから読み取られる。
<!--/-->

```agda
        cmp : Complete F R (up a)
        cmp = hc (up a) v hv .fst

        val : ValueIs F R (up a) v
        val = hc (up a) v hv .snd
```

<!--en-->
**Forward** Let `w`{.Agda} be a member of `v`{.Agda}. It is a constructible set, because `v`{.Agda} is and `L` is transitive. The value condition turns the membership into a source, a sheaf existential. The goal `w ∈ col a`{.Agda} is a membership, hence null, so `rec♯`{.Agda} opens the source.
<!--zh-->
**正向** 设 `w`{.Agda} 是 `v`{.Agda} 的成员。它是可构造集合，因为 `v`{.Agda} 是，而且 `L` 是传递的。取值条件把这个成员关系变成一个源，即层化存在量化。目标 `w ∈ col a`{.Agda} 是成员关系，因而是零化的，所以 `rec♯`{.Agda} 可以打开这个源。
<!--ja-->
**順方向** `w`{.Agda} を `v`{.Agda} の要素とする。`v`{.Agda} が構成可能で `L` が推移的なので、`w`{.Agda} は構成可能集合である。値の条件が帰属を源、すなわち層化存在量化に変える。ゴール `w ∈ col a`{.Agda} は帰属なので零化命題であり、`rec♯`{.Agda} が源を開く。
<!--/-->

```agda
        fwd : (w : V♯) → w ∈ᵗ v .fst → w ∈ᵗ col a
        fwd w w∈ = rec♯ ((w ∈ col a) .fst) ((w ∈ col a) .snd) read (val wS .fst w∈)
          where
          wS : S
          wS = w , isL-trans {x = v .fst} {y = w} w∈ (v .snd)
```

<!--en-->
Opening the source gives a predecessor `y`{.Agda} of `up a`{.Agda} at which `F`{.Agda} records `w`{.Agda}. The conclusion is that `w`{.Agda}, which equals `col b`{.Agda} for the index `b`{.Agda} of `y`{.Agda}, belongs to `col a`{.Agda}: it is `col-in`{.Agda} transported along `e`{.Agda}. The definitions of `b`{.Agda}, `b≺a`{.Agda} and `e`{.Agda} follow.
<!--zh-->
打开这个源，得到 `up a`{.Agda} 的一个前驱 `y`{.Agda}，`F`{.Agda} 在 `y`{.Agda} 处记录 `w`{.Agda}。结论是：`w`{.Agda} 等于 `y`{.Agda} 的指标 `b`{.Agda} 的塌缩 `col b`{.Agda}，因而属于 `col a`{.Agda}，这是沿 `e`{.Agda} 传输的 `col-in`{.Agda}。`b`{.Agda}、`b≺a`{.Agda} 与 `e`{.Agda} 的定义随后给出。
<!--ja-->
源を開くと、`up a`{.Agda} の前者 `y`{.Agda} で、`F`{.Agda} が `w`{.Agda} を記録していることが分かる。結論は、`y`{.Agda} の添字 `b`{.Agda} について `w`{.Agda} が `col b`{.Agda} に等しく、したがって `col a`{.Agda} に属するということである。これは `e`{.Agda} に沿って輸送された `col-in`{.Agda} である。`b`{.Agda}、`b≺a`{.Agda}、`e`{.Agda} の定義が続く。
<!--/-->

```agda
          read : Σ[ y ∶ S ] (Holds R y (up a) × Holds F y wS) → w ∈ᵗ col a
          read (y , (ry , fy)) = subst (_∈ᵗ col a) (sym e) (col-in a b b≺a)
            where
```

<!--en-->
The endpoint condition `Rsub`{.Agda} puts `y`{.Agda} in `D`{.Agda}, with a proof `my`{.Agda}, so `y`{.Agda} names an index `b`{.Agda}.
<!--zh-->
端点条件 `Rsub`{.Agda} 把 `y`{.Agda} 放进 `D`{.Agda}，得到证明 `my`{.Agda}，于是 `y`{.Agda} 命名一个指标 `b`{.Agda}。
<!--ja-->
端点の条件 `Rsub`{.Agda} は `y`{.Agda} を `D`{.Agda} に置き、証明 `my`{.Agda} を与える。こうして `y`{.Agda} は添字 `b`{.Agda} を名指す。
<!--/-->

```agda
            my : Mem y
            my = Rsub y (up a) ry .fst

            b : Dom
            b = toDom y my
```

<!--en-->
Since `R`{.Agda} holds of `y`{.Agda} and `up a`{.Agda}, the index satisfies `b ≺ a`{.Agda}. The induction hypothesis at `b`{.Agda} then identifies the value `w`{.Agda} recorded at `y`{.Agda} with `col b`{.Agda}.
<!--zh-->
因为 `R`{.Agda} 对 `y`{.Agda} 与 `up a`{.Agda} 成立，所以该指标满足 `b ≺ a`{.Agda}。于是 `b`{.Agda} 处的归纳假设把 `y`{.Agda} 处记录的取值 `w`{.Agda} 与 `col b`{.Agda} 等同起来。
<!--ja-->
`R`{.Agda} が `y`{.Agda} と `up a`{.Agda} について成り立つので、この添字は `b ≺ a`{.Agda} を満たす。すると `b`{.Agda} での帰納の仮定が、`y`{.Agda} で記録された値 `w`{.Agda} を `col b`{.Agda} と同一視する。
<!--/-->

```agda
            b≺a : b ≺ a
            b≺a = ≺-in b a (subst (λ t → pr t (↪ a) ∈ᵗ R .fst) (sym (toDom-val y my)) ry)

            e : w ≡ col b
            e = IH b b≺a wS (subst (λ t → pr t w ∈ᵗ F .fst) (sym (toDom-val y my)) fy)
```

<!--en-->
**Backward** Let `w`{.Agda} be a member of `col a`{.Agda}. It is again constructible, and by `col-out`{.Agda} there is, as a sheaf existential, a predecessor `r ≺ a`{.Agda} with `col r ≡ w`{.Agda}. The goal is a membership in `v`{.Agda}, so `rec♯`{.Agda} opens that existential.
<!--zh-->
**反向** 设 `w`{.Agda} 是 `col a`{.Agda} 的成员。它同样是可构造的，由 `col-out`{.Agda}，在层化存在量化的意义下有前驱 `r ≺ a`{.Agda} 满足 `col r ≡ w`{.Agda}。目标是属于 `v`{.Agda} 的成员关系，所以 `rec♯`{.Agda} 打开这个存在量化。
<!--ja-->
**逆方向** `w`{.Agda} を `col a`{.Agda} の要素とする。これもまた構成可能であり、`col-out`{.Agda} により、層化存在量化の意味で `col r ≡ w`{.Agda} をみたす前者 `r ≺ a`{.Agda} がある。ゴールは `v`{.Agda} への帰属なので、`rec♯`{.Agda} がその存在量化を開く。
<!--/-->

```agda
        bwd : (w : V♯) → w ∈ᵗ col a → w ∈ᵗ v .fst
        bwd w w∈ = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) read (col-out a w w∈)
          where
          wS : S
          wS = w , isL-trans {x = col a} {y = w} w∈ (col-isL a)
```

<!--en-->
Completeness of `F`{.Agda} at `up a`{.Agda}, applied to the predecessor `up r`{.Agda}, supplies some value `u`{.Agda} recorded for `up r`{.Agda}. The membership goal is null, so `rec♯`{.Agda} opens this too, and the step `inner`{.Agda} below uses the value.
<!--zh-->
`F`{.Agda} 在 `up a`{.Agda} 处的完整性作用于前驱 `up r`{.Agda}，提供为 `up r`{.Agda} 记录的某个取值 `u`{.Agda}。成员关系的目标是零化的，所以 `rec♯`{.Agda} 同样打开它，下面的 `inner`{.Agda} 使用这个取值。
<!--ja-->
`up a`{.Agda} での `F`{.Agda} の完全性を前者 `up r`{.Agda} に適用すると、`up r`{.Agda} について記録されたある値 `u`{.Agda} が得られる。帰属のゴールは零化命題なので、`rec♯`{.Agda} はこれも開き、以下の `inner`{.Agda} がその値を使う。
<!--/-->

```agda
          read : Σ[ r ∶ Dom ] ((r ≺ a) × (col r ≡ w)) → w ∈ᵗ v .fst
          read (r , (ra , e)) = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) inner
            (cmp (up r) (≺-out r a ra))
            where
```

<!--en-->
The induction hypothesis at `r`{.Agda} identifies `u`{.Agda} with `col r`{.Agda}, which is `w`{.Agda}. So `F`{.Agda} records `w`{.Agda} at `up r`{.Agda}, and `w`{.Agda} is a source value at `up a`{.Agda}. The value condition `val`{.Agda} then returns `w`{.Agda} as a member of `v`{.Agda}.
<!--zh-->
`r`{.Agda} 处的归纳假设把 `u`{.Agda} 与 `col r`{.Agda} 等同，而后者就是 `w`{.Agda}。所以 `F`{.Agda} 在 `up r`{.Agda} 处记录 `w`{.Agda}，`w`{.Agda} 是 `up a`{.Agda} 处的源值。取值条件 `val`{.Agda} 于是把 `w`{.Agda} 作为 `v`{.Agda} 的成员交回。
<!--ja-->
`r`{.Agda} での帰納の仮定が `u`{.Agda} を `col r`{.Agda}、すなわち `w`{.Agda} と同一視する。したがって `F`{.Agda} は `up r`{.Agda} で `w`{.Agda} を記録し、`w`{.Agda} は `up a`{.Agda} での源の値である。値の条件 `val`{.Agda} は `w`{.Agda} を `v`{.Agda} の要素として返す。
<!--/-->

```agda
            inner : Σ[ u ∶ S ] Holds F (up r) u → w ∈ᵗ v .fst
            inner (u , fu) = val wS .snd
              ∣ up r , (≺-out r a ra , subst (λ t → pr (↪ r) t ∈ᵗ F .fst) (IH r ra u fu ∙ e) fu) ∣♯
```

<!--en-->
**Lemma** (`colFo-val`{.Agda}) If `v`{.Agda} satisfies `colFo`{.Agda} at a member `q`{.Agda} of `D`{.Agda}, then the underlying set of `v`{.Agda} is the collapse of the index recovered from `q`{.Agda}. This is the uniqueness half: the formula defines the collapse.
<!--zh-->
**引理** (`colFo-val`{.Agda}) 若 `v`{.Agda} 在 `D`{.Agda} 的成员 `q`{.Agda} 处满足 `colFo`{.Agda}，则 `v`{.Agda} 的底层集合是由 `q`{.Agda} 恢复的指标的塌缩。这是唯一性的一半：公式定义了塌缩。
<!--ja-->
**補題** (`colFo-val`{.Agda}) `v`{.Agda} が `D`{.Agda} の要素 `q`{.Agda} で `colFo`{.Agda} を充足するなら、`v`{.Agda} の基礎となる集合は `q`{.Agda} から復元された添字の崩壊である。これは一意性の半分であり、論理式が崩壊を定義している。
<!--/-->

```agda
    colFo-val : (q : S) (mq : Mem q) (v : S) → ⟨ (v ∷ q ∷ []) ⊨ CF.colFo ⟩♯
              → v .fst ≡ col (toDom q mq)
```

<!--en-->
**Proof** The goal is an equality in the hierarchy, a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} opens the sheaf existential given by `colFo-out`{.Agda}: a correct table `F`{.Agda} that holds of `q`{.Agda} and `v`{.Agda}. Then `correct-val`{.Agda} applies at the recovered index, after the input is rewritten along `toDom-val`{.Agda}.
<!--zh-->
**证明** 目标是层级中的相等，由 `nullPath`{.Agda} 它是零化命题，所以 `rec♯`{.Agda} 打开 `colFo-out`{.Agda} 给出的层化存在量化：一张对 `q`{.Agda} 与 `v`{.Agda} 成立的正确表 `F`{.Agda}。随后在沿 `toDom-val`{.Agda} 改写输入之后，`correct-val`{.Agda} 作用于恢复出的指标。
<!--ja-->
**証明** ゴールは階層での等式であり、`nullPath`{.Agda} によって零化命題なので、`rec♯`{.Agda} が `colFo-out`{.Agda} の与える層化存在量化、すなわち `q`{.Agda} と `v`{.Agda} について成り立つ正しい表 `F`{.Agda} を開く。入力を `toDom-val`{.Agda} に沿って書き換えたあと、`correct-val`{.Agda} が復元された添字に適用される。
<!--/-->

```agda
    colFo-val q mq v h = rec♯ ((v .fst ≡ col (toDom q mq)) , trunc _ _)
      (nullPath (v .fst) (col (toDom q mq)))
      (λ { (F , (hc , hv)) → correct-val F hc (toDom q mq) v
             (subst (λ t → pr t (v .fst) ∈ᵗ F .fst) (sym (toDom-val q mq)) hv) })
      (CF.colFo-out v q h)
```

<!--en-->
It remains to show that a correct table exists for each index. The module `Approx`{.Agda} treats one index `a`{.Agda}, assuming that `colFo`{.Agda} already holds at every predecessor of `a`{.Agda}, which is the induction hypothesis `IH`{.Agda}. Its table `Fa`{.Agda} contains the pair of each predecessor with its collapse value, together with the pair of `a`{.Agda} itself. Replacement builds it from a formula that uses `colFo`{.Agda} for the earlier values.
<!--zh-->
还需证明每个指标都有一张正确表。模块 `Approx`{.Agda} 处理一个指标 `a`{.Agda}，假设 `colFo`{.Agda} 在 `a`{.Agda} 的每个前驱处已经成立，这就是归纳假设 `IH`{.Agda}。它的表 `Fa`{.Agda} 含有每个前驱与其塌缩值的有序对，以及 `a`{.Agda} 自身的有序对。替换从一条公式构造这张表，公式对先前的取值使用 `colFo`{.Agda}。
<!--ja-->
残るのは、各添字に正しい表が存在することを示すことである。モジュール `Approx`{.Agda} は一つの添字 `a`{.Agda} を扱い、`a`{.Agda} のすべての前者で `colFo`{.Agda} がすでに成り立つと仮定する。これが帰納の仮定 `IH`{.Agda} である。その表 `Fa`{.Agda} は、各前者とその崩壊値の対と、`a`{.Agda} 自身の対を含む。置換は、以前の値に `colFo`{.Agda} を使う論理式からこの表を作る。
<!--/-->

```agda
    module Approx (a : Dom)
                  (IH : (b : Dom) → b ≺ a → ⟨ (colʟ b ∷ up b ∷ []) ⊨ CF.colFo ⟩♯) where
```

<!--en-->
**Construction** (`ea`{.Agda}) The extra pair is `ea`{.Agda}, the constructible ordered pair of `up a`{.Agda} and its collapse `colʟ a`{.Agda}, built with the pairing `prʟ`{.Agda} of the model.
<!--zh-->
**构造** (`ea`{.Agda}) 额外的有序对是 `ea`{.Agda}，即 `up a`{.Agda} 与其塌缩 `colʟ a`{.Agda} 的可构造有序对，由模型的配对 `prʟ`{.Agda} 构造。
<!--ja-->
**構成** (`ea`{.Agda}) 追加の対は `ea`{.Agda} であり、`up a`{.Agda} とその崩壊 `colʟ a`{.Agda} の構成可能な順序対で、モデルの対 `prʟ`{.Agda} で作られる。
<!--/-->

```agda
      ea : S
      ea = prʟ (up a) (colʟ a)
```

<!--en-->
**Definition** (`Body`{.Agda}) A set `z`{.Agda} is a table entry for the input `q`{.Agda} in one of two ways. Either `q`{.Agda} is a predecessor of `up a`{.Agda} and `z`{.Agda} is the pair of `q`{.Agda} with a value that satisfies `colFo`{.Agda} at `q`{.Agda}, or `q`{.Agda} is not a predecessor and `z`{.Agda} is `ea`{.Agda}. Every input thus contributes exactly one entry, as a recursion requires. The input `up a`{.Agda} is not a predecessor of itself, which is how `ea`{.Agda} enters the table.
<!--zh-->
**定义** (`Body`{.Agda}) 集合 `z`{.Agda} 作为输入 `q`{.Agda} 的表条目，有两种方式。或者 `q`{.Agda} 是 `up a`{.Agda} 的前驱，`z`{.Agda} 是 `q`{.Agda} 与某个在 `q`{.Agda} 处满足 `colFo`{.Agda} 的取值的有序对；或者 `q`{.Agda} 不是前驱，`z`{.Agda} 是 `ea`{.Agda}。于是每个输入恰好贡献一个条目，正如递归所要求的。输入 `up a`{.Agda} 不是它自身的前驱，`ea`{.Agda} 正是这样进入表中的。
<!--ja-->
**定義** (`Body`{.Agda}) 集合 `z`{.Agda} が入力 `q`{.Agda} の表の項目であるのは、二通りの場合である。`q`{.Agda} が `up a`{.Agda} の前者であり、`z`{.Agda} が `q`{.Agda} と、`q`{.Agda} で `colFo`{.Agda} を充足する値との対であるか、`q`{.Agda} が前者でなく、`z`{.Agda} が `ea`{.Agda} であるかのどちらかである。こうして、再帰が求めるとおり、各入力はちょうど一つの項目を与える。入力 `up a`{.Agda} は自分自身の前者ではなく、`ea`{.Agda} はそのようにして表に入る。
<!--/-->

```agda
      Body : S → S → Type (ℓ-suc ℓ)
      Body z q =
          (Holds R q (up a)
             × ∥ Σ[ v ∶ S ] ((z .fst ≡ pr (q .fst) (v .fst)) × ⟨ (v ∷ q ∷ []) ⊨ CF.colFo ⟩♯) ∥♯[ ℓ ])
        ⊎ ((Holds R q (up a) → ⊥₀) × (z .fst ≡ ea .fst))
```

<!--en-->
To say inside a formula that `q`{.Agda} is a predecessor, we need an expression for the pair of `q`{.Agda} with `up a`{.Agda}. The module `PairExpression`{.Agda} provides expressions built from slots, literals and pairs, and `image`{.Agda} is the pair of the slot at position one with the literal `up a`{.Agda}.
<!--zh-->
要在公式中表达 `q`{.Agda} 是前驱，需要 `q`{.Agda} 与 `up a`{.Agda} 的有序对的表达式。模块 `PairExpression`{.Agda} 提供由槽位、字面量和有序对构成的表达式，`image`{.Agda} 就是位置一的槽位与字面量 `up a`{.Agda} 的有序对。
<!--ja-->
論理式の中で `q`{.Agda} が前者であることを述べるには、`q`{.Agda} と `up a`{.Agda} の対を表す式が要る。モジュール `PairExpression`{.Agda} はスロット、リテラル、対から作られる式を与え、`image`{.Agda} は位置 1 のスロットとリテラル `up a`{.Agda} の対である。
<!--/-->

```agda
      module PE = PairExpression

      image : PE.Expr 2
      image = PE.pair (PE.slot (suc zero)) (PE.literal (up a))
```

<!--en-->
**Construction** (`ψ`{.Agda}) The formula `ψ`{.Agda} has the entry at position zero and the input at position one. It is the disjunction of two cases that mirror `Body`{.Agda}. In the first, the pair `image`{.Agda} belongs to `R`{.Agda} and the entry satisfies `pairFo`{.Agda} for `colFo`{.Agda}. In the second, the pair does not belong to `R`{.Agda} and the entry equals the constant `ea`{.Agda}. The definition is `opaque`{.Agda}.
<!--zh-->
**构造** (`ψ`{.Agda}) 公式 `ψ`{.Agda} 的条目在位置零，输入在位置一。它是与 `Body`{.Agda} 对应的两种情形的析取。第一种情形中，有序对 `image`{.Agda} 属于 `R`{.Agda}，且条目满足 `colFo`{.Agda} 的 `pairFo`{.Agda}。第二种情形中，该有序对不属于 `R`{.Agda}，且条目等于常元 `ea`{.Agda}。该定义是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`ψ`{.Agda}) 論理式 `ψ`{.Agda} は、項目を位置 0、入力を位置 1 にもつ。それは `Body`{.Agda} に対応する二つの場合の論理和である。最初の場合は、対 `image`{.Agda} が `R`{.Agda} に属し、項目が `colFo`{.Agda} についての `pairFo`{.Agda} を充足する。二番目の場合は、対が `R`{.Agda} に属さず、項目が定数 `ea`{.Agda} に等しい。定義は `opaque`{.Agda} である。
<!--/-->

```agda
      opaque
        ψ : Formula S 2
        ψ = (PE.member image (con R) ∧̇ PF.pairFo)
          ∨̇ ((¬̇ PE.member image (con R)) ∧̇ (var zero ≐ con ea))
```

<!--en-->
**Lemma** (`ψ-out`{.Agda}) Satisfaction of `ψ`{.Agda} gives `Body`{.Agda}, as a sheaf existential.
<!--zh-->
**引理** (`ψ-out`{.Agda}) `ψ`{.Agda} 的满足给出 `Body`{.Agda}，是层化存在量化。
<!--ja-->
**補題** (`ψ-out`{.Agda}) `ψ`{.Agda} の充足は、層化存在量化として `Body`{.Agda} を与える。
<!--/-->

```agda
        ψ-out : (z q : S) → ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯ → ∥ Body z q ∥♯[ ℓ ]
```

<!--en-->
**Proof** Under `map♯`{.Agda}, the first case reads membership of `image`{.Agda} in `R`{.Agda} by `PE.member-out`{.Agda} and the pair condition by `PF.pair-out`{.Agda}. In the second case, the refutation of membership is translated back with `PE.member-in`{.Agda} and lowered by `lower`{.Agda}, and the equation is kept.
<!--zh-->
**证明** 在 `map♯`{.Agda} 之下，第一种情形用 `PE.member-out`{.Agda} 读出 `image`{.Agda} 属于 `R`{.Agda}，用 `PF.pair-out`{.Agda} 读出有序对条件。第二种情形中，成员关系的反驳经 `PE.member-in`{.Agda} 翻译回来，再由 `lower`{.Agda} 降下，等式保持不变。
<!--ja-->
**証明** `map♯`{.Agda} の下で、最初の場合は `image`{.Agda} の `R`{.Agda} への帰属を `PE.member-out`{.Agda} で、対の条件を `PF.pair-out`{.Agda} で読む。二番目の場合は、帰属の反駁を `PE.member-in`{.Agda} で翻訳して戻し、`lower`{.Agda} で下げ、等式はそのまま保つ。
<!--/-->

```agda
        ψ-out z q = map♯
          (λ { (inl (h1 , h2)) → inl (PE.member-out image (con R) (z ∷ q ∷ []) h1
                                         , PF.pair-out z q h2)
             ; (inr (h1 , h2)) → inr
                 ((λ k → lower (h1 (PE.member-in image (con R) (z ∷ q ∷ []) k))) , h2) })
```

<!--en-->
**Lemma** (`ψ-in`{.Agda}) Conversely, `Body`{.Agda} gives satisfaction of `ψ`{.Agda}. In the first case, the value is hidden under a sheaf existential. The goal is a satisfaction, hence null, so `rec♯`{.Agda} opens the existential, and `PE.member-in`{.Agda} and `PF.pair-in`{.Agda} rebuild the two conjuncts.
<!--zh-->
**引理** (`ψ-in`{.Agda}) 反过来，`Body`{.Agda} 给出 `ψ`{.Agda} 的满足。第一种情形中，取值藏在层化存在量化之下。目标是满足关系，因而是零化的，所以 `rec♯`{.Agda} 打开这个存在量化，再由 `PE.member-in`{.Agda} 与 `PF.pair-in`{.Agda} 重建两个合取支。
<!--ja-->
**補題** (`ψ-in`{.Agda}) 逆に、`Body`{.Agda} は `ψ`{.Agda} の充足を与える。最初の場合、値は層化存在量化の下に隠れている。ゴールは充足なので零化命題であり、`rec♯`{.Agda} が存在量化を開き、`PE.member-in`{.Agda} と `PF.pair-in`{.Agda} が二つの連言肢を作り直す。
<!--/-->

```agda
        ψ-in : (z q : S) → Body z q → ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯
        ψ-in z q (inl (h1 , hv)) = rec♯ (((z ∷ q ∷ []) ⊨ ψ) .fst) (((z ∷ q ∷ []) ⊨ ψ) .snd)
          (λ { (v , (e , hc)) → ∣ inl (PE.member-in image (con R) (z ∷ q ∷ []) h1
                                     , PF.pair-in z q v e hc) ∣♯ }) hv
```

<!--en-->
In the second case there is nothing to open: the non-membership is lifted back with `lift`{.Agda}, and the equation is given directly.
<!--zh-->
第二种情形没有什么需要打开：非成员关系由 `lift`{.Agda} 升回去，等式直接给出。
<!--ja-->
二番目の場合には開くものがない。非帰属は `lift`{.Agda} で持ち上げて戻し、等式はそのまま与える。
<!--/-->

```agda
        ψ-in z q (inr (h1 , e)) =
          ∣ inr ((λ k → lift (h1 (PE.member-out image (con R) (z ∷ q ∷ []) k))) , e) ∣♯
```

<!--en-->
Two helper lemmas are kept private. The first moves a predecessor from `R`{.Agda} to the small relation on indices.

**Lemma** (`b≺a-of`{.Agda}) If `R`{.Agda} holds of `q`{.Agda} and `up a`{.Agda}, then the index recovered from `q`{.Agda} satisfies `toDom q mq ≺ a`{.Agda}, by `≺-in`{.Agda} after rewriting along `toDom-val`{.Agda}.
<!--zh-->
有两个辅助引理保持私有。第一个把前驱从 `R`{.Agda} 搬到指标上的小关系。

**引理** (`b≺a-of`{.Agda}) 若 `R`{.Agda} 对 `q`{.Agda} 与 `up a`{.Agda} 成立，则由 `q`{.Agda} 恢复的指标满足 `toDom q mq ≺ a`{.Agda}，这是沿 `toDom-val`{.Agda} 改写之后的 `≺-in`{.Agda}。
<!--ja-->
二つの補助補題は私的にしておく。最初のものは、前者を `R`{.Agda} から添字の上の小さな関係へ移す。

**補題** (`b≺a-of`{.Agda}) `R`{.Agda} が `q`{.Agda} と `up a`{.Agda} について成り立つなら、`q`{.Agda} から復元された添字は `toDom q mq ≺ a`{.Agda} を満たす。これは `toDom-val`{.Agda} に沿って書き換えたあとの `≺-in`{.Agda} である。
<!--/-->

```agda
      private
        b≺a-of : (q : S) (mq : Mem q) → Holds R q (up a) → toDom q mq ≺ a
        b≺a-of q mq h = ≺-in (toDom q mq) a
          (subst (λ t → pr t (↪ a) ∈ᵗ R .fst) (sym (toDom-val q mq)) h)
```

<!--en-->
**Lemma** (`IHq`{.Agda}) The induction hypothesis is stated at indices, but the formula is evaluated at inputs. For an input `q`{.Agda} of `D`{.Agda} whose index is below `a`{.Agda}, `colFo`{.Agda} holds of `colʟ (toDom q mq)`{.Agda} and `q`{.Agda} itself, by `colFo-at`{.Agda} and `up-toDom`{.Agda}.
<!--zh-->
**引理** (`IHq`{.Agda}) 归纳假设是在指标上陈述的，而公式是在输入处求值的。对 `D`{.Agda} 的输入 `q`{.Agda}，若其指标在 `a`{.Agda} 之下，则 `colFo`{.Agda} 对 `colʟ (toDom q mq)`{.Agda} 与 `q`{.Agda} 本身成立，这由 `colFo-at`{.Agda} 与 `up-toDom`{.Agda} 给出。
<!--ja-->
**補題** (`IHq`{.Agda}) 帰納の仮定は添字について述べられているが、論理式は入力で評価される。`D`{.Agda} の入力 `q`{.Agda} で、その添字が `a`{.Agda} より下にあるなら、`colFo`{.Agda} は `colʟ (toDom q mq)`{.Agda} と `q`{.Agda} 自身について成り立つ。これは `colFo-at`{.Agda} と `up-toDom`{.Agda} による。
<!--/-->

```agda
        IHq : (q : S) (mq : Mem q) → toDom q mq ≺ a
            → ⟨ (colʟ (toDom q mq) ∷ q ∷ []) ⊨ CF.colFo ⟩♯
        IHq q mq k = colFo-at (colʟ (toDom q mq)) (up-toDom q mq) (IH (toDom q mq) k)
```

<!--en-->
**Lemma** (`fc`{.Agda}) For every input `q`{.Agda} of `D`{.Agda}, the type of entries satisfying `ψ`{.Agda} is contractible. This is the functionality that a recursion requires. The lemma `mereFunct`{.Agda} reduces it to the sheaf existential of a unique solution. We obtain that by deciding whether `q`{.Agda} is a predecessor of `up a`{.Agda}, with `byCasesˢ`{.Agda} and `∈-small`{.Agda}: membership in a set of the hierarchy has a small copy, so the case distinction is made at level `ℓ`{.Agda}, and no resizing is spent on it. The goal `Unique`{.Agda} is a sheaf existential, hence null, which is what `byCasesˢ`{.Agda} requires.
<!--zh-->
**引理** (`fc`{.Agda}) 对 `D`{.Agda} 的每个输入 `q`{.Agda}，满足 `ψ`{.Agda} 的条目所成的类型是可缩的。这就是递归所要求的函数性。引理 `mereFunct`{.Agda} 把它归结为唯一解的层化存在量化。我们通过判定 `q`{.Agda} 是否为 `up a`{.Agda} 的前驱来得到它，用的是 `byCasesˢ`{.Agda} 与 `∈-small`{.Agda}：层级中集合的成员关系有小副本，所以这个情形区分是在等级 `ℓ`{.Agda} 上作出的，不花费任何降级。目标 `Unique`{.Agda} 是层化存在量化，因而是零化的，这正是 `byCasesˢ`{.Agda} 所要求的。
<!--ja-->
**補題** (`fc`{.Agda}) `D`{.Agda} の各入力 `q`{.Agda} について、`ψ`{.Agda} を充足する項目の型は可縮である。これが再帰の求める関数性である。補題 `mereFunct`{.Agda} はそれを、一意な解の層化存在量化に帰着させる。その存在量化は、`q`{.Agda} が `up a`{.Agda} の前者かどうかを `byCasesˢ`{.Agda} と `∈-small`{.Agda} で判定して得る。階層の集合への帰属には小さな複製があるので、この場合分けはレベル `ℓ`{.Agda} で行われ、リサイズは消費されない。ゴール `Unique`{.Agda} は層化存在量化なので零化命題であり、これは `byCasesˢ`{.Agda} が求める条件である。
<!--/-->

```agda
        fc : (q : S) → ⟨ q ∈ˢ D ⟩♯ → isContr (Σ[ z ∶ S ] ⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯)
        fc q mq = mereFunct ψ q
          (byCasesˢ ((pr (q .fst) (↪ a) ∈ R .fst) .fst) (∈-small (pr (q .fst) (↪ a)) (R .fst)) Unique (null∥∥♯ _) inR outR)
          where
```

<!--en-->
In the first case the entry is the pair of `q`{.Agda} with the earlier collapse value. We name the index `b`{.Agda} recovered from `q`{.Agda} and the constructible pair `zb`{.Agda} of `q`{.Agda} with `colʟ b`{.Agda}.
<!--zh-->
在第一种情形中，条目是 `q`{.Agda} 与先前塌缩值的有序对。我们命名由 `q`{.Agda} 恢复的指标 `b`{.Agda}，以及 `q`{.Agda} 与 `colʟ b`{.Agda} 的可构造有序对 `zb`{.Agda}。
<!--ja-->
最初の場合、項目は `q`{.Agda} と以前の崩壊値の対である。`q`{.Agda} から復元された添字 `b`{.Agda} と、`q`{.Agda} と `colʟ b`{.Agda} の構成可能な対 `zb`{.Agda} に名前をつける。
<!--/-->

```agda
          b : Dom
          b = toDom q mq

          zb : S
          zb = prʟ q (colʟ b)
```

<!--en-->
The proposition `Unique`{.Agda} says that some entry satisfies `ψ`{.Agda} at `q`{.Agda} and that every entry satisfying `ψ`{.Agda} is equal to it. It is a sheaf existential with the uniqueness inside.
<!--zh-->
命题 `Unique`{.Agda} 说：存在某个条目在 `q`{.Agda} 处满足 `ψ`{.Agda}，并且每个满足 `ψ`{.Agda} 的条目都与它相等。它是层化存在量化，唯一性在其内部。
<!--ja-->
命題 `Unique`{.Agda} は、ある項目が `q`{.Agda} で `ψ`{.Agda} を充足し、`ψ`{.Agda} を充足するすべての項目がそれに等しいことを述べる。これは一意性を内側にもつ層化存在量化である。
<!--/-->

```agda
          Unique : hProp (ℓ-suc ℓ)
          Unique = ∥ Σ[ z ∶ S ] (⟨ (z ∷ q ∷ []) ⊨ ψ ⟩♯
                                × ((z' : S) → ⟨ (z' ∷ q ∷ []) ⊨ ψ ⟩♯ → z' ≡ z)) ∥♯ₚ[ ℓ ]
```

<!--en-->
If `q`{.Agda} is a predecessor, the entry is `zb`{.Agda}. Satisfaction of `ψ`{.Agda} in the first case follows from `ψ-in`{.Agda}, with the induction hypothesis `IHq`{.Agda} supplying the value.
<!--zh-->
若 `q`{.Agda} 是前驱，则条目是 `zb`{.Agda}。第一种情形下 `ψ`{.Agda} 的满足由 `ψ-in`{.Agda} 得到，取值由归纳假设 `IHq`{.Agda} 提供。
<!--ja-->
`q`{.Agda} が前者なら、項目は `zb`{.Agda} である。最初の場合の `ψ`{.Agda} の充足は `ψ-in`{.Agda} から従い、値は帰納の仮定 `IHq`{.Agda} が供給する。
<!--/-->

```agda
          inR : Holds R q (up a) → ⟨ Unique ⟩
          inR h = ∣ zb
            , ( ψ-in zb q (inl (h , ∣ colʟ b , (prʟ-fst q (colʟ b) , IHq q mq (b≺a-of q mq h)) ∣♯))
```

<!--en-->
For uniqueness, let `z'`{.Agda} satisfy `ψ`{.Agda}. We open `ψ-out`{.Agda}, and in each case the goal is an equality of constructible sets, which is null by `nullPathL`{.Agda}.
<!--zh-->
关于唯一性，设 `z'`{.Agda} 满足 `ψ`{.Agda}。我们打开 `ψ-out`{.Agda}，每种情形的目标都是可构造集合的相等，由 `nullPathL`{.Agda} 它们是零化的。
<!--ja-->
一意性のために、`z'`{.Agda} が `ψ`{.Agda} を充足するとする。`ψ`{.Agda} の `ψ-out`{.Agda} を開くと、各場合のゴールは構成可能集合の等式であり、`nullPathL`{.Agda} によって零化命題である。
<!--/-->

```agda
              , λ z' hz' → rec♯ ((z' ≡ zb) , isSetS z' zb) (nullPathL z' zb)
                  (λ { (inl (_ , hv)) → rec♯ ((z' ≡ zb) , isSetS z' zb) (nullPathL z' zb)
```

<!--en-->
If `z'`{.Agda} is in the first case, it is the pair of `q`{.Agda} with some `v`{.Agda} that satisfies `colFo`{.Agda}. Then `colFo-val`{.Agda} identifies `v`{.Agda} with the collapse of `b`{.Agda}, and `prʟ-fst`{.Agda} gives the underlying set of `zb`{.Agda}, so `z'`{.Agda} and `zb`{.Agda} have the same underlying set. `Σ≡Prop`{.Agda} lifts that to equal elements. The sheaf existential `hv`{.Agda} that stores the value is opened in turn.
<!--zh-->
若 `z'`{.Agda} 属于第一种情形，它就是 `q`{.Agda} 与某个满足 `colFo`{.Agda} 的 `v`{.Agda} 的有序对。于是 `colFo-val`{.Agda} 把 `v`{.Agda} 与 `b`{.Agda} 的塌缩等同，`prʟ-fst`{.Agda} 给出 `zb`{.Agda} 的底层集合，所以 `z'`{.Agda} 与 `zb`{.Agda} 的底层集合相同。`Σ≡Prop`{.Agda} 把它提升为元素的相等。存放取值的层化存在量化 `hv`{.Agda} 也依次被打开。
<!--ja-->
`z'`{.Agda} が最初の場合にあるなら、それは `q`{.Agda} と、`colFo`{.Agda} を充足するある `v`{.Agda} の対である。すると `colFo-val`{.Agda} が `v`{.Agda} を `b`{.Agda} の崩壊と同一視し、`prʟ-fst`{.Agda} が `zb`{.Agda} の基礎となる集合を与えるので、`z'`{.Agda} と `zb`{.Agda} の基礎となる集合は等しい。`Σ≡Prop`{.Agda} がそれを要素の等式に持ち上げる。値を保存する層化存在量化 `hv`{.Agda} も順に開く。
<!--/-->

```agda
                         (λ { (v , (e , hcol)) → Σ≡Prop (λ w → (isL w) .snd)
                                (e ∙ cong (pr (q .fst)) (colFo-val q mq v hcol) ∙ sym (prʟ-fst q (colʟ b))) })
                         hv
```

<!--en-->
The second case contradicts the assumption that `q`{.Agda} is a predecessor of `up a`{.Agda}. The scrutinee is `ψ-out`{.Agda} applied to the satisfaction of `z'`{.Agda}.
<!--zh-->
第二种情形与 `q`{.Agda} 是 `up a`{.Agda} 的前驱这一假设矛盾。被分情形的对象是 `ψ-out`{.Agda} 作用于 `z'`{.Agda} 的满足所得之物。
<!--ja-->
二番目の場合は、`q`{.Agda} が `up a`{.Agda} の前者であるという仮定に矛盾する。場合分けされる対象は、`z'`{.Agda} の充足に `ψ-out`{.Agda} を適用したものである。
<!--/-->

```agda
                     ; (inr (nh , _)) → ⊥₀-rec (nh h) })
                  (ψ-out z' q hz') ) ∣♯
```

<!--en-->
If `q`{.Agda} is not a predecessor, the entry is `ea`{.Agda}, and `ψ-in`{.Agda} gives satisfaction in the second case, with the refutation `nh`{.Agda} of the predecessor relation.
<!--zh-->
若 `q`{.Agda} 不是前驱，则条目是 `ea`{.Agda}，`ψ-in`{.Agda} 在第二种情形下给出满足，使用前驱关系的反驳 `nh`{.Agda}。
<!--ja-->
`q`{.Agda} が前者でないなら、項目は `ea`{.Agda} であり、`ψ-in`{.Agda} が、前者関係の反駁 `nh`{.Agda} を使って、二番目の場合の充足を与える。
<!--/-->

```agda
          outR : (Holds R q (up a) → ⊥₀) → ⟨ Unique ⟩
          outR nh = ∣ ea
            , ( ψ-in ea q (inr (nh , refl))
```

<!--en-->
Uniqueness again opens `ψ-out`{.Agda}. A solution in the first case contradicts `nh`{.Agda}, and a solution in the second case equals `ea`{.Agda} by its stored equation.
<!--zh-->
唯一性再次打开 `ψ-out`{.Agda}。第一种情形的解与 `nh`{.Agda} 矛盾，第二种情形的解由其所存的等式等于 `ea`{.Agda}。
<!--ja-->
一意性でも再び `ψ-out`{.Agda} を開く。最初の場合の解は `nh`{.Agda} に矛盾し、二番目の場合の解は、保存された等式によって `ea`{.Agda} に等しい。
<!--/-->

```agda
              , λ z' hz' → rec♯ ((z' ≡ ea) , isSetS z' ea) (nullPathL z' ea)
                  (λ { (inl (h , _)) → ⊥₀-rec (nh h)
                     ; (inr (_ , e)) → Σ≡Prop (λ w → (isL w) .snd) e })
                  (ψ-out z' q hz') ) ∣♯
```

<!--en-->
By `fc`{.Agda}, the domain `D`{.Agda} with the graph `ψ`{.Agda} is a `Recursion`{.Agda} of the recursion chapter. Replacement collects its values into the table `T.table`{.Agda}, with the introduction law `table-in`{.Agda} and the elimination law `table-out`{.Agda}. Replacement for an arbitrary formula is where null resizing enters this existence proof, through the parameters of `Of`{.Agda}.
<!--zh-->
由 `fc`{.Agda}，论域 `D`{.Agda} 连同图 `ψ`{.Agda} 构成递归那一章的一个 `Recursion`{.Agda}。替换把它的取值收集到表 `T.table`{.Agda}，并带有引入律 `table-in`{.Agda} 与消去律 `table-out`{.Agda}。对任意公式的替换，正是零化命题降级通过 `Of`{.Agda} 的参数进入这一存在性证明之处。
<!--ja-->
`fc`{.Agda} により、論域 `D`{.Agda} とグラフ `ψ`{.Agda} は、再帰の章の `Recursion`{.Agda} をなす。置換はその値を表 `T.table`{.Agda} に集め、導入の法則 `table-in`{.Agda} と除去の法則 `table-out`{.Agda} が付く。任意の論理式についての置換が、`Of`{.Agda} の引数を通して、この存在証明に零化命題リサイズが入る場所である。
<!--/-->

```agda
        module T = Of (record { dom = D ; graph = ψ ; funct = fc }) using ( table; table-in; table-out )
```

<!--en-->
**Construction** (`Fa`{.Agda}) The table of the index `a`{.Agda} is the replacement table, a constructible set.
<!--zh-->
**构造** (`Fa`{.Agda}) 指标 `a`{.Agda} 的表就是替换所得的表，一个可构造集合。
<!--ja-->
**構成** (`Fa`{.Agda}) 添字 `a`{.Agda} の表は置換による表であり、構成可能集合である。
<!--/-->

```agda
      Fa : S
      Fa = T.table
```

<!--en-->
**Definition** (`Below`{.Agda}) An index `b`{.Agda} is below `a`{.Agda} when `b ≺ a`{.Agda} or `b ≡ a`{.Agda}. These are the indices that have an entry in `Fa`{.Agda}.
<!--zh-->
**定义** (`Below`{.Agda}) 当 `b ≺ a`{.Agda} 或 `b ≡ a`{.Agda} 时，指标 `b`{.Agda} 在 `a`{.Agda} 之下。这些就是在 `Fa`{.Agda} 中有条目的指标。
<!--ja-->
**定義** (`Below`{.Agda}) 添字 `b`{.Agda} は、`b ≺ a`{.Agda} または `b ≡ a`{.Agda} のとき、`a`{.Agda} の下にある。これらが `Fa`{.Agda} に項目をもつ添字である。
<!--/-->

```agda
      Below : Dom → Type ℓ
      Below b = (b ≺ a) ⊎ (b ≡ a)
```

<!--en-->
**Lemma** (`Fa-in`{.Agda}) For every index `b`{.Agda} below `a`{.Agda}, the table `Fa`{.Agda} holds of `up b`{.Agda} and `colʟ b`{.Agda}. By `table-in`{.Agda}, it suffices that the entry `prʟ (up b) (colʟ b)`{.Agda} satisfies `ψ`{.Agda} at `up b`{.Agda}. That is `ψ-in`{.Agda} applied to the evidence `bodyOf k`{.Agda}, defined by cases on `k`{.Agda}, and `prʟ-fst`{.Agda} moves between the entry and the ordered pair of the underlying sets.
<!--zh-->
**引理** (`Fa-in`{.Agda}) 对每个在 `a`{.Agda} 之下的指标 `b`{.Agda}，表 `Fa`{.Agda} 对 `up b`{.Agda} 与 `colʟ b`{.Agda} 成立。由 `table-in`{.Agda}，只需条目 `prʟ (up b) (colʟ b)`{.Agda} 在 `up b`{.Agda} 处满足 `ψ`{.Agda}。这就是 `ψ-in`{.Agda} 作用于依 `k`{.Agda} 分情形定义的证据 `bodyOf k`{.Agda}，`prʟ-fst`{.Agda} 则在条目与底层集合的有序对之间转换。
<!--ja-->
**補題** (`Fa-in`{.Agda}) `a`{.Agda} の下にある各添字 `b`{.Agda} について、表 `Fa`{.Agda} は `up b`{.Agda} と `colʟ b`{.Agda} について成り立つ。`table-in`{.Agda} により、項目 `prʟ (up b) (colʟ b)`{.Agda} が `up b`{.Agda} で `ψ`{.Agda} を充足することを示せば十分である。それは `k`{.Agda} についての場合分けで定義される証拠 `bodyOf k`{.Agda} に `ψ-in`{.Agda} を適用したものであり、`prʟ-fst`{.Agda} が項目と基礎となる集合の順序対の間を行き来させる。
<!--/-->

```agda
      Fa-in : (b : Dom) → Below b → Holds Fa (up b) (colʟ b)
      Fa-in b k = subst (_∈ᵗ Fa .fst) (prʟ-fst (up b) (colʟ b))
        (T.table-in (up b) (prʟ (up b) (colʟ b)) (up-mem b) (ψ-in _ (up b) (bodyOf k)))
        where
        bodyOf : Below b → Body (prʟ (up b) (colʟ b)) (up b)
```

<!--en-->
If `b ≺ a`{.Agda}, then `up b`{.Agda} is a predecessor of `up a`{.Agda} by `≺-out`{.Agda}, and the entry is in the first case, with the value supplied by the induction hypothesis `IH`{.Agda}.
<!--zh-->
若 `b ≺ a`{.Agda}，则由 `≺-out`{.Agda}，`up b`{.Agda} 是 `up a`{.Agda} 的前驱，条目属于第一种情形，取值由归纳假设 `IH`{.Agda} 提供。
<!--ja-->
`b ≺ a`{.Agda} なら、`≺-out`{.Agda} により `up b`{.Agda} は `up a`{.Agda} の前者であり、項目は最初の場合にあって、値は帰納の仮定 `IH`{.Agda} が供給する。
<!--/-->

```agda
        bodyOf (inl k) = inl (≺-out b a k , ∣ colʟ b , (prʟ-fst (up b) (colʟ b) , IH b k) ∣♯)
```

<!--en-->
If `b ≡ a`{.Agda}, then `up b`{.Agda} is not a predecessor of `up a`{.Agda}: after transport along the equality, a predecessor would make `a ≺ a`{.Agda}, which `≺-irrefl`{.Agda} refutes. So the entry is in the second case and equals `ea`{.Agda}, by transport along the equality.
<!--zh-->
若 `b ≡ a`{.Agda}，则 `up b`{.Agda} 不是 `up a`{.Agda} 的前驱：沿相等传输之后，前驱会给出 `a ≺ a`{.Agda}，而 `≺-irrefl`{.Agda} 否定了它。所以条目属于第二种情形，并沿该相等传输而等于 `ea`{.Agda}。
<!--ja-->
`b ≡ a`{.Agda} なら、`up b`{.Agda} は `up a`{.Agda} の前者ではない。等式に沿って輸送すると、前者であれば `a ≺ a`{.Agda} となり、`≺-irrefl`{.Agda} がそれを反駁するからである。したがって項目は二番目の場合にあり、等式に沿った輸送によって `ea`{.Agda} に等しい。
<!--/-->

```agda
        bodyOf (inr e) = inr
          ( (λ h → ≺-irrefl a (≺-in a a (subst (λ t → Holds R (up t) (up a)) e h)))
          , prʟ-fst (up b) (colʟ b) ∙ cong (λ t → pr (↪ t) (col t)) e ∙ sym (prʟ-fst (up a) (colʟ a)) )
```

<!--en-->
**Lemma** (`Fa-out`{.Agda}) Every member `y`{.Agda} of `Fa`{.Agda} is the ordered pair of `↪ b`{.Agda} and `col b`{.Agda} for some index `b`{.Agda} below `a`{.Agda}, as a sheaf existential. The goal is null, so `rec♯`{.Agda} opens `table-out`{.Agda}: the entry `y`{.Agda} satisfies `ψ`{.Agda} at some input `q`{.Agda} of `D`{.Agda}.
<!--zh-->
**引理** (`Fa-out`{.Agda}) `Fa`{.Agda} 的每个成员 `y`{.Agda}，对某个在 `a`{.Agda} 之下的指标 `b`{.Agda}，是 `↪ b`{.Agda} 与 `col b`{.Agda} 的有序对，这是层化存在量化。目标是零化的，所以 `rec♯`{.Agda} 打开 `table-out`{.Agda}：条目 `y`{.Agda} 在 `D`{.Agda} 的某个输入 `q`{.Agda} 处满足 `ψ`{.Agda}。
<!--ja-->
**補題** (`Fa-out`{.Agda}) `Fa`{.Agda} の各要素 `y`{.Agda} は、層化存在量化の意味で、`a`{.Agda} の下にあるある添字 `b`{.Agda} について `↪ b`{.Agda} と `col b`{.Agda} の順序対である。ゴールは零化命題なので、`rec♯`{.Agda} が `table-out`{.Agda} を開く。項目 `y`{.Agda} は `D`{.Agda} のある入力 `q`{.Agda} で `ψ`{.Agda} を充足する。
<!--/-->

```agda
      Fa-out : (y : S) → ⟨ y ∈ˢ Fa ⟩♯
             → ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯[ ℓ ]
      Fa-out y hy = rec♯ ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯ₚ[ ℓ ]
        (null∥∥♯ _) step (T.table-out y hy)
```

<!--en-->
The helper `step`{.Agda} receives this input `q`{.Agda}, its membership proof `mq`{.Agda} and the satisfaction `hψ`{.Agda}.
<!--zh-->
辅助函数 `step`{.Agda} 接收这个输入 `q`{.Agda}、它的成员关系证明 `mq`{.Agda} 和满足关系 `hψ`{.Agda}。
<!--ja-->
補助関数 `step`{.Agda} は、この入力 `q`{.Agda}、その帰属の証明 `mq`{.Agda}、充足 `hψ`{.Agda} を受け取る。
<!--/-->

```agda
        where
        step : Σ[ q ∶ S ] ((q .fst ∈ᵗ D .fst) × ⟨ (y ∷ q ∷ []) ⊨ ψ ⟩♯)
             → ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯[ ℓ ]
```

<!--en-->
We open `ψ-out`{.Agda} on `hψ`{.Agda}. The goal is again a sheaf existential, so `rec♯`{.Agda} applies.
<!--zh-->
我们对 `hψ`{.Agda} 打开 `ψ-out`{.Agda}。目标仍是层化存在量化，所以 `rec♯`{.Agda} 适用。
<!--ja-->
`hψ`{.Agda} に対して `ψ-out`{.Agda} を開く。ゴールはやはり層化存在量化なので、`rec♯`{.Agda} が使える。
<!--/-->

```agda
        step (q , (mq , hψ)) = rec♯ ∥ Σ[ b ∶ Dom ] (Below b × (y .fst ≡ pr (↪ b) (col b))) ∥♯ₚ[ ℓ ]
          (null∥∥♯ _)
```

<!--en-->
In the first case, `q`{.Agda} is a predecessor and `y`{.Agda} is the pair of `q`{.Agda} with some `v`{.Agda} that satisfies `colFo`{.Agda}. By `colFo-val`{.Agda}, `v`{.Agda} is the collapse of the index `toDom q mq`{.Agda}, which is below `a`{.Agda} since it is a predecessor, so this index is the one we want.
<!--zh-->
第一种情形中，`q`{.Agda} 是前驱，`y`{.Agda} 是 `q`{.Agda} 与某个满足 `colFo`{.Agda} 的 `v`{.Agda} 的有序对。由 `colFo-val`{.Agda}，`v`{.Agda} 是指标 `toDom q mq`{.Agda} 的塌缩，而该指标是前驱，所以在 `a`{.Agda} 之下，这就是我们要找的指标。
<!--ja-->
最初の場合、`q`{.Agda} は前者であり、`y`{.Agda} は `q`{.Agda} と、`colFo`{.Agda} を充足するある `v`{.Agda} の対である。`colFo-val`{.Agda} により `v`{.Agda} は添字 `toDom q mq`{.Agda} の崩壊であり、その添字は前者なので `a`{.Agda} の下にある。これが求める添字である。
<!--/-->

```agda
          (λ { (inl (h , hv)) → map♯
                 (λ { (v , (e , hcol)) → toDom q mq
                    , (inl (b≺a-of q mq h)
                      , e ∙ cong₂ pr (sym (toDom-val q mq)) (colFo-val q mq v hcol)) })
                 hv
```

<!--en-->
In the second case, `y`{.Agda} is `ea`{.Agda}, the pair of `a`{.Agda} itself, and the index is `a`{.Agda}. The scrutinee is `ψ-out`{.Agda} applied to `hψ`{.Agda}.
<!--zh-->
第二种情形中，`y`{.Agda} 是 `ea`{.Agda}，即 `a`{.Agda} 自身的有序对，指标就是 `a`{.Agda}。被分情形的对象是 `ψ-out`{.Agda} 作用于 `hψ`{.Agda}。
<!--ja-->
二番目の場合、`y`{.Agda} は `ea`{.Agda}、すなわち `a`{.Agda} 自身の対であり、添字は `a`{.Agda} である。場合分けされる対象は、`hψ`{.Agda} に `ψ-out`{.Agda} を適用したものである。
<!--/-->

```agda
             ; (inr (_ , e)) → ∣ a , (inr refl , e ∙ prʟ-fst (up a) (colʟ a)) ∣♯ })
          (ψ-out y q hψ)
```

<!--en-->
**Lemma** (`Fa-pair`{.Agda}) If `Fa`{.Agda} holds of `x`{.Agda} and `v`{.Agda}, then merely some index `b`{.Agda} below `a`{.Agda} satisfies `↪ b ≡ x .fst`{.Agda} and `col b ≡ v .fst`{.Agda}. This reads the two coordinates of an entry. The membership of the pair `prʟ x v`{.Agda} is turned by `Fa-out`{.Agda} into an index, and `map♯`{.Agda} keeps the sheaf existential.
<!--zh-->
**引理** (`Fa-pair`{.Agda}) 若 `Fa`{.Agda} 对 `x`{.Agda} 与 `v`{.Agda} 成立，则仅仅存在某个在 `a`{.Agda} 之下的指标 `b`{.Agda}，满足 `↪ b ≡ x .fst`{.Agda} 与 `col b ≡ v .fst`{.Agda}。这是读出条目的两个坐标。有序对 `prʟ x v`{.Agda} 的成员关系由 `Fa-out`{.Agda} 变成一个指标，`map♯`{.Agda} 保持层化存在量化。
<!--ja-->
**補題** (`Fa-pair`{.Agda}) `Fa`{.Agda} が `x`{.Agda} と `v`{.Agda} について成り立つなら、`a`{.Agda} の下にあるある添字 `b`{.Agda} が単に存在して、`↪ b ≡ x .fst`{.Agda} と `col b ≡ v .fst`{.Agda} をみたす。これは項目の二つの座標を読む。対 `prʟ x v`{.Agda} の帰属は `Fa-out`{.Agda} によって添字に変わり、`map♯`{.Agda} が層化存在量化を保つ。
<!--/-->

```agda
      Fa-pair : (x v : S) → Holds Fa x v
              → ∥ Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst)) ∥♯[ ℓ ]
      Fa-pair x v h = map♯ step
        (Fa-out (prʟ x v) (subst (_∈ᵗ Fa .fst) (sym (prʟ-fst x v)) h))
```

<!--en-->
The remaining step splits the equation of the underlying sets of the pair into its two coordinates.
<!--zh-->
剩下的一步把有序对的底层集合的等式拆成两个坐标。
<!--ja-->
残りの段階は、対の基礎となる集合の等式を二つの座標に分ける。
<!--/-->

```agda
        where
        step : Σ[ b ∶ Dom ] (Below b × ((prʟ x v) .fst ≡ pr (↪ b) (col b)))
             → Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst))
```

<!--en-->
The injectivity `pr-inj`{.Agda} of the ordered pair, applied after `prʟ-fst`{.Agda} identifies the underlying set of `prʟ x v`{.Agda}, gives the equations for the first and the second coordinate.
<!--zh-->
有序对的单射性 `pr-inj`{.Agda} 在 `prʟ-fst`{.Agda} 确定 `prʟ x v`{.Agda} 的底层集合之后应用，给出第一和第二坐标的等式。
<!--ja-->
`prʟ-fst`{.Agda} が `prʟ x v`{.Agda} の基礎となる集合を定めたあとで順序対の単射性 `pr-inj`{.Agda} を適用すると、第一座標と第二座標についての等式が得られる。
<!--/-->

```agda
        step (b , (k , e)) = b , (k , sym (q .fst) , sym (q .snd))
          where
          q : (x .fst ≡ ↪ b) × (v .fst ≡ col b)
          q = pr-inj (sym (prʟ-fst x v) ∙ e)
```

<!--en-->
**Lemma** (`below-trans`{.Agda}) If `c ≺ b`{.Agda} and `b`{.Agda} is below `a`{.Agda}, then `c ≺ a`{.Agda}: by transitivity in the first case, and by transport along the equality in the second.
<!--zh-->
**引理** (`below-trans`{.Agda}) 若 `c ≺ b`{.Agda} 且 `b`{.Agda} 在 `a`{.Agda} 之下，则 `c ≺ a`{.Agda}：第一种情形用传递性，第二种情形沿相等传输。
<!--ja-->
**補題** (`below-trans`{.Agda}) `c ≺ b`{.Agda} で `b`{.Agda} が `a`{.Agda} の下にあるなら、`c ≺ a`{.Agda} である。最初の場合は推移性により、二番目の場合は等式に沿った輸送による。
<!--/-->

```agda
      below-trans : {c b : Dom} → c ≺ b → Below b → c ≺ a
      below-trans cb (inl k) = ≺-trans cb k
      below-trans {c} cb (inr e) = subst (c ≺_) e cb
```

<!--en-->
**Lemma** (`Fa-correct`{.Agda}) The table `Fa`{.Agda} is correct. Let `Fa`{.Agda} hold of `x`{.Agda} and `v`{.Agda}. By `Fa-pair`{.Agda} there merely is a reading `Read`{.Agda}: an index `b`{.Agda} below `a`{.Agda} with `↪ b ≡ x .fst`{.Agda} and `col b ≡ v .fst`{.Agda}. Completeness and the value condition are null statements, so each can be proved after opening the existential `found`{.Agda}. The function `build`{.Agda} proves both for a given reading.
<!--zh-->
**引理** (`Fa-correct`{.Agda}) 表 `Fa`{.Agda} 是正确的。设 `Fa`{.Agda} 对 `x`{.Agda} 与 `v`{.Agda} 成立。由 `Fa-pair`{.Agda}，仅仅存在一个读法 `Read`{.Agda}：某个在 `a`{.Agda} 之下的指标 `b`{.Agda}，满足 `↪ b ≡ x .fst`{.Agda} 与 `col b ≡ v .fst`{.Agda}。完整性和取值条件都是零化的陈述，所以各自都可以在打开存在量化 `found`{.Agda} 之后证明。函数 `build`{.Agda} 对给定的读法同时证明两者。
<!--ja-->
**補題** (`Fa-correct`{.Agda}) 表 `Fa`{.Agda} は正しい。`Fa`{.Agda} が `x`{.Agda} と `v`{.Agda} について成り立つとする。`Fa-pair`{.Agda} により、読み `Read`{.Agda}、すなわち `a`{.Agda} の下にあり、`↪ b ≡ x .fst`{.Agda} と `col b ≡ v .fst`{.Agda} をみたす添字 `b`{.Agda} が単に存在する。完全性と値の条件は零化命題の主張なので、それぞれ存在量化 `found`{.Agda} を開いたあとで証明できる。関数 `build`{.Agda} は、与えられた読みについて両方を証明する。
<!--/-->

```agda
      Fa-correct : Correct Fa R
      Fa-correct x v hxv = cmp , (λ w → fwd w , bwd w)
        where
        Read : Type (ℓ-suc ℓ)
        Read = Σ[ b ∶ Dom ] (Below b × (↪ b ≡ x .fst) × (col b ≡ v .fst))
```

<!--en-->
The existential `found`{.Agda} is the reading supplied by `Fa-pair`{.Agda}.
<!--zh-->
存在量化 `found`{.Agda} 就是 `Fa-pair`{.Agda} 提供的读法。
<!--ja-->
存在量化 `found`{.Agda} は、`Fa-pair`{.Agda} が供給する読みである。
<!--/-->

```agda
        found : ∥ Read ∥♯[ ℓ ]
        found = Fa-pair x v hxv
```

<!--en-->
For a given reading `(b , k , ex , ev)`{.Agda}, the function `build`{.Agda} produces completeness `cmpB`{.Agda} and the value condition with its two inclusions `fwdB`{.Agda} and `bwdB`{.Agda}.
<!--zh-->
对给定的读法 `(b , k , ex , ev)`{.Agda}，函数 `build`{.Agda} 产生完整性 `cmpB`{.Agda}，以及取值条件及其两个方向的包含 `fwdB`{.Agda} 与 `bwdB`{.Agda}。
<!--ja-->
与えられた読み `(b , k , ex , ev)`{.Agda} について、関数 `build`{.Agda} は完全性 `cmpB`{.Agda} と、値の条件およびその二つの包含 `fwdB`{.Agda}、`bwdB`{.Agda} を作る。
<!--/-->

```agda
        build : Read → Complete Fa R x × ValueIs Fa R x v
        build (b , (k , ex , ev)) = cmpB , (λ w → fwdB w , bwdB w)
          where
```

<!--en-->
A predecessor `y`{.Agda} of `x`{.Agda} gives an index below `b`{.Agda}. The endpoint condition `Rsub`{.Agda} puts `y`{.Agda} in `D`{.Agda}, so `y`{.Agda} names an index `c`{.Agda}, and since `x`{.Agda} is named by `b`{.Agda}, the relation `R`{.Agda} gives `c ≺ b`{.Agda}.
<!--zh-->
`x`{.Agda} 的前驱 `y`{.Agda} 给出 `b`{.Agda} 之下的指标。端点条件 `Rsub`{.Agda} 把 `y`{.Agda} 放进 `D`{.Agda}，所以 `y`{.Agda} 命名一个指标 `c`{.Agda}，又因为 `x`{.Agda} 由 `b`{.Agda} 命名，关系 `R`{.Agda} 给出 `c ≺ b`{.Agda}。
<!--ja-->
`x`{.Agda} の前者 `y`{.Agda} は `b`{.Agda} より下の添字を与える。端点の条件 `Rsub`{.Agda} が `y`{.Agda} を `D`{.Agda} に置くので、`y`{.Agda} は添字 `c`{.Agda} を名指し、`x`{.Agda} が `b`{.Agda} に名指されているので、関係 `R`{.Agda} が `c ≺ b`{.Agda} を与える。
<!--/-->

```agda
          pred : (y : S) → Holds R y x → Σ[ c ∶ Dom ] ((c ≺ b) × (↪ c ≡ y .fst))
          pred y hy = c , (≺-in c b (subst2 (λ s t → pr s t ∈ᵗ R .fst)
                              (sym (toDom-val y my)) (sym ex) hy) , toDom-val y my)
            where
```

<!--en-->
The membership `my`{.Agda} and the index `c`{.Agda} are named here.
<!--zh-->
这里命名成员关系 `my`{.Agda} 与指标 `c`{.Agda}。
<!--ja-->
ここで帰属 `my`{.Agda} と添字 `c`{.Agda} に名前をつける。
<!--/-->

```agda
            my : Mem y
            my = Rsub y x hy .fst

            c : Dom
            c = toDom y my
```

<!--en-->
**Completeness** For a predecessor `y`{.Agda} of `x`{.Agda}, the table records the pair of `y`{.Agda} with `colʟ c`{.Agda}. This is `Fa-in`{.Agda} at `c`{.Agda}, which is below `b`{.Agda}, hence below `a`{.Agda} by `below-trans`{.Agda}, transported along the equation `ec`{.Agda} between `↪ c`{.Agda} and `y`{.Agda}.
<!--zh-->
**完整性** 对 `x`{.Agda} 的前驱 `y`{.Agda}，表记录 `y`{.Agda} 与 `colʟ c`{.Agda} 的有序对。这是 `c`{.Agda} 处的 `Fa-in`{.Agda}，而 `c`{.Agda} 在 `b`{.Agda} 之下，因此由 `below-trans`{.Agda} 在 `a`{.Agda} 之下，再沿 `↪ c`{.Agda} 与 `y`{.Agda} 之间的等式 `ec`{.Agda} 传输。
<!--ja-->
**完全性** `x`{.Agda} の前者 `y`{.Agda} について、表は `y`{.Agda} と `colʟ c`{.Agda} の対を記録する。これは `c`{.Agda} での `Fa-in`{.Agda} であり、`c`{.Agda} は `b`{.Agda} の下にあり、したがって `below-trans`{.Agda} により `a`{.Agda} の下にある。さらに `↪ c`{.Agda} と `y`{.Agda} の間の等式 `ec`{.Agda} に沿って輸送する。
<!--/-->

```agda
          cmpB : Complete Fa R x
          cmpB y hy = ∣ colʟ c , subst (λ t → pr t (col c) ∈ᵗ Fa .fst) ec
                                 (Fa-in c (inl (below-trans cb k))) ∣♯
```

<!--en-->
The index `c`{.Agda}, the relation `cb`{.Agda} and the equation `ec`{.Agda} are the three components of `pred y hy`{.Agda}.
<!--zh-->
指标 `c`{.Agda}、关系 `cb`{.Agda} 与等式 `ec`{.Agda} 是 `pred y hy`{.Agda} 的三个分量。
<!--ja-->
添字 `c`{.Agda}、関係 `cb`{.Agda}、等式 `ec`{.Agda} は、`pred y hy`{.Agda} の三つの成分である。
<!--/-->

```agda
            where
            c = pred y hy .fst
            cb = pred y hy .snd .fst
            ec = pred y hy .snd .snd
```

<!--en-->
**Forward** Let `w`{.Agda} be a member of `v`{.Agda}. Since `v`{.Agda} is `col b`{.Agda}, the lemma `col-out`{.Agda} gives, as a sheaf existential, a predecessor `r ≺ b`{.Agda} with `col r ≡ w .fst`{.Agda}. The function `map♯`{.Agda} keeps this existential, and `read`{.Agda} turns the data into a source.
<!--zh-->
**正向** 设 `w`{.Agda} 是 `v`{.Agda} 的成员。因为 `v`{.Agda} 是 `col b`{.Agda}，引理 `col-out`{.Agda} 在层化存在量化的意义下给出前驱 `r ≺ b`{.Agda}，满足 `col r ≡ w .fst`{.Agda}。函数 `map♯`{.Agda} 保持这个存在量化，`read`{.Agda} 把数据变成一个源。
<!--ja-->
**順方向** `w`{.Agda} を `v`{.Agda} の要素とする。`v`{.Agda} は `col b`{.Agda} なので、補題 `col-out`{.Agda} が、層化存在量化の意味で、`col r ≡ w .fst`{.Agda} をみたす前者 `r ≺ b`{.Agda} を与える。関数 `map♯`{.Agda} がこの存在量化を保ち、`read`{.Agda} がデータを源に変える。
<!--/-->

```agda
          fwdB : (w : S) → w .fst ∈ᵗ v .fst → Src Fa R x w
          fwdB w w∈ = map♯ read (col-out b (w .fst) (subst (w .fst ∈ᵗ_) (sym ev) w∈))
            where
```

<!--en-->
The source is `up r`{.Agda}. It is a predecessor of `x`{.Agda} by `≺-out`{.Agda}, because `x`{.Agda} is named by `b`{.Agda}, and `Fa`{.Agda} records `w`{.Agda} there by `Fa-in`{.Agda}, with `r`{.Agda} below `a`{.Agda} by `below-trans`{.Agda}.
<!--zh-->
源是 `up r`{.Agda}。因为 `x`{.Agda} 由 `b`{.Agda} 命名，由 `≺-out`{.Agda} 它是 `x`{.Agda} 的前驱；又由 `Fa-in`{.Agda}，`Fa`{.Agda} 在那里记录 `w`{.Agda}，其中 `r`{.Agda} 由 `below-trans`{.Agda} 在 `a`{.Agda} 之下。
<!--ja-->
源は `up r`{.Agda} である。`x`{.Agda} が `b`{.Agda} に名指されているので、`≺-out`{.Agda} によりそれは `x`{.Agda} の前者であり、`Fa-in`{.Agda} により `Fa`{.Agda} はそこで `w`{.Agda} を記録する。ここで `r`{.Agda} は `below-trans`{.Agda} により `a`{.Agda} の下にある。
<!--/-->

```agda
            read : Σ[ r ∶ Dom ] ((r ≺ b) × (col r ≡ w .fst)) → Σ[ y ∶ S ] (Holds R y x × Holds Fa y w)
            read (r , (rb , er)) = up r
              , ( subst (λ t → pr (↪ r) t ∈ᵗ R .fst) ex (≺-out r b rb)
                , subst (λ t → pr (↪ r) t ∈ᵗ Fa .fst) er (Fa-in r (inl (below-trans rb k))) )
```

<!--en-->
**Backward** Let `w`{.Agda} be a source value, recorded at a predecessor `y`{.Agda} of `x`{.Agda}. The goal is a membership, hence null, so `rec♯`{.Agda} opens the source, and `Fa-pair`{.Agda} reads the entry of `y`{.Agda} again.
<!--zh-->
**反向** 设 `w`{.Agda} 是源值，在 `x`{.Agda} 的前驱 `y`{.Agda} 处被记录。目标是成员关系，因而是零化的，所以 `rec♯`{.Agda} 打开这个源，`Fa-pair`{.Agda} 再次读出 `y`{.Agda} 的条目。
<!--ja-->
**逆方向** `w`{.Agda} を源の値とし、`x`{.Agda} の前者 `y`{.Agda} で記録されているとする。ゴールは帰属なので零化命題であり、`rec♯`{.Agda} が源を開き、`Fa-pair`{.Agda} が `y`{.Agda} の項目をふたたび読む。
<!--/-->

```agda
          bwdB : (w : S) → Src Fa R x w → w .fst ∈ᵗ v .fst
          bwdB w = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (λ { (y , (hy , fy)) →
            rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (read y hy) (Fa-pair y w fy) })
```

<!--en-->
The reading gives an index `c`{.Agda} with `↪ c`{.Agda} equal to `y`{.Agda} and `col c`{.Agda} equal to `w`{.Agda}, which is what `read`{.Agda} below uses.
<!--zh-->
这个读法给出指标 `c`{.Agda}，其中 `↪ c`{.Agda} 等于 `y`{.Agda}，`col c`{.Agda} 等于 `w`{.Agda}，下面的 `read`{.Agda} 使用的就是它。
<!--ja-->
この読みは、`↪ c`{.Agda} が `y`{.Agda} に等しく、`col c`{.Agda} が `w`{.Agda} に等しい添字 `c`{.Agda} を与える。以下の `read`{.Agda} が使うのはこれである。
<!--/-->

```agda
            where
            read : (y : S) → Holds R y x
                 → Σ[ c ∶ Dom ] (Below c × (↪ c ≡ y .fst) × (col c ≡ w .fst))
                 → w .fst ∈ᵗ v .fst
```

<!--en-->
Since `y`{.Agda} precedes `x`{.Agda} in `R`{.Agda}, the index `c`{.Agda} precedes `b`{.Agda}. Then `col-in`{.Agda} puts `col c`{.Agda}, which is `w`{.Agda}, among the members of `col b`{.Agda}, which is `v`{.Agda}.
<!--zh-->
因为在 `R`{.Agda} 中 `y`{.Agda} 先于 `x`{.Agda}，所以指标 `c`{.Agda} 先于 `b`{.Agda}。于是 `col-in`{.Agda} 把 `col c`{.Agda}，即 `w`{.Agda}，放进 `col b`{.Agda}，即 `v`{.Agda}，的成员之中。
<!--ja-->
`R`{.Agda} で `y`{.Agda} が `x`{.Agda} に先行するので、添字 `c`{.Agda} は `b`{.Agda} に先行する。すると `col-in`{.Agda} が、`col c`{.Agda}、すなわち `w`{.Agda} を、`col b`{.Agda}、すなわち `v`{.Agda} の要素に入れる。
<!--/-->

```agda
            read y hy (c , (_ , ey , ew)) =
              subst2 _∈ᵗ_ ew ev (col-in b c cb)
              where
              cb : c ≺ b
              cb = ≺-in c b (subst2 (λ s t → pr s t ∈ᵗ R .fst) (sym ey) (sym ex) hy)
```

<!--en-->
The three conclusions of the correctness of `Fa`{.Agda} now follow by opening `found`{.Agda} and applying `build`{.Agda}. Completeness comes from the first component of `build`{.Agda}; the goal is a sheaf existential, so `rec♯`{.Agda} applies.
<!--zh-->
`Fa`{.Agda} 正确性的三个结论现在可以通过打开 `found`{.Agda} 并应用 `build`{.Agda} 得到。完整性来自 `build`{.Agda} 的第一分量；目标是层化存在量化，所以 `rec♯`{.Agda} 适用。
<!--ja-->
`Fa`{.Agda} の正しさの三つの結論は、`found`{.Agda} を開いて `build`{.Agda} を適用すれば従う。完全性は `build`{.Agda} の第一成分から得られる。ゴールは層化存在量化なので `rec♯`{.Agda} が使える。
<!--/-->

```agda
        cmp : Complete Fa R x
        cmp y hy = rec♯ ∥ Σ[ u ∶ S ] Holds Fa y u ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          (λ t → build t .fst y hy) found
```

<!--en-->
The forward inclusion of the value condition comes from the second component of `build`{.Agda}, with the goal again a sheaf existential.
<!--zh-->
取值条件的正向包含来自 `build`{.Agda} 的第二分量，目标同样是层化存在量化。
<!--ja-->
値の条件の順方向の包含は `build`{.Agda} の第二成分から得られ、ゴールはここでも層化存在量化である。
<!--/-->

```agda
        fwd : (w : S) → w .fst ∈ᵗ v .fst → Src Fa R x w
        fwd w w∈ = rec♯ ∥ Σ[ y ∶ S ] (Holds R y x × Holds Fa y w) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          (λ t → build t .snd w .fst w∈) found
```

<!--en-->
The backward inclusion also comes from the second component of `build`{.Agda}. Its goal is a membership, which is null.
<!--zh-->
反向包含同样来自 `build`{.Agda} 的第二分量。它的目标是成员关系，是零化的。
<!--ja-->
逆向きの包含も `build`{.Agda} の第二成分から得られる。そのゴールは帰属であり、零化命題である。
<!--/-->

```agda
        bwd : (w : S) → Src Fa R x w → w .fst ∈ᵗ v .fst
        bwd w s = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd)
          (λ t → build t .snd w .snd s) found
```

<!--en-->
**Lemma** (`approx-step`{.Agda}) The formula `colFo`{.Agda} holds of `colʟ a`{.Agda} and `up a`{.Agda}. The witness of the existential is the table `Fa`{.Agda}: it is correct by `Fa-correct`{.Agda}, and it holds of `up a`{.Agda} and `colʟ a`{.Agda} by `Fa-in`{.Agda} at `a`{.Agda} itself, in the case `b ≡ a`{.Agda}.
<!--zh-->
**引理** (`approx-step`{.Agda}) 公式 `colFo`{.Agda} 对 `colʟ a`{.Agda} 与 `up a`{.Agda} 成立。存在量词的见证是表 `Fa`{.Agda}：由 `Fa-correct`{.Agda} 它是正确的，由 `a`{.Agda} 自身处的 `Fa-in`{.Agda}，即 `b ≡ a`{.Agda} 的情形，它对 `up a`{.Agda} 与 `colʟ a`{.Agda} 成立。
<!--ja-->
**補題** (`approx-step`{.Agda}) 論理式 `colFo`{.Agda} は `colʟ a`{.Agda} と `up a`{.Agda} について成り立つ。存在量化子の証人は表 `Fa`{.Agda} であり、`Fa-correct`{.Agda} によって正しく、`a`{.Agda} 自身での `Fa-in`{.Agda}、すなわち `b ≡ a`{.Agda} の場合によって、`up a`{.Agda} と `colʟ a`{.Agda} について成り立つ。
<!--/-->

```agda
      approx-step : ⟨ (colʟ a ∷ up a ∷ []) ⊨ CF.colFo ⟩♯
      approx-step = CF.colFo-in (colʟ a) (up a) Fa Fa-correct (Fa-in a (inr refl))
```

<!--en-->
**Lemma** (`approx`{.Agda}) For every index `a`{.Agda}, the formula `colFo`{.Agda} holds of `colʟ a`{.Agda} and `up a`{.Agda}. The proof is by induction along `_≺_`{.Agda}: satisfaction in `L` is a null proposition, and the induction step is `approx-step`{.Agda}.
<!--zh-->
**引理** (`approx`{.Agda}) 对每个指标 `a`{.Agda}，公式 `colFo`{.Agda} 对 `colʟ a`{.Agda} 与 `up a`{.Agda} 成立。证明沿 `_≺_`{.Agda} 归纳：`L` 中的满足关系是零化命题，归纳步就是 `approx-step`{.Agda}。
<!--ja-->
**補題** (`approx`{.Agda}) 各添字 `a`{.Agda} について、論理式 `colFo`{.Agda} は `colʟ a`{.Agda} と `up a`{.Agda} について成り立つ。証明は `_≺_`{.Agda} に沿った帰納である。`L` での充足は零化命題であり、帰納段階は `approx-step`{.Agda} である。
<!--/-->

```agda
    approx : (a : Dom) → ⟨ (colʟ a ∷ up a ∷ []) ⊨ CF.colFo ⟩♯
    approx = W.induction wf (λ a → ((colʟ a ∷ up a ∷ []) ⊨ CF.colFo) .fst)
      (λ a → ((colʟ a ∷ up a ∷ []) ⊨ CF.colFo) .snd)
      (λ a IH → Approx.approx-step a IH)
```

<!--en-->
**Lemma** (`approx-at`{.Agda}) The statement transfers to inputs given as constructible sets: for a member `q`{.Agda} of `D`{.Agda}, the formula `colFo`{.Agda} holds of `colʟ (toDom q mq)`{.Agda} and `q`{.Agda}, by `colFo-at`{.Agda}.
<!--zh-->
**引理** (`approx-at`{.Agda}) 这个陈述可以转到以可构造集合给出的输入上：对 `D`{.Agda} 的成员 `q`{.Agda}，公式 `colFo`{.Agda} 对 `colʟ (toDom q mq)`{.Agda} 与 `q`{.Agda} 成立，这由 `colFo-at`{.Agda} 给出。
<!--ja-->
**補題** (`approx-at`{.Agda}) この主張は、構成可能集合として与えられた入力へ移せる。`D`{.Agda} の要素 `q`{.Agda} について、論理式 `colFo`{.Agda} は `colʟ (toDom q mq)`{.Agda} と `q`{.Agda} について成り立つ。これは `colFo-at`{.Agda} による。
<!--/-->

```agda
    approx-at : (q : S) (mq : Mem q) → ⟨ (colʟ (toDom q mq) ∷ q ∷ []) ⊨ CF.colFo ⟩♯
    approx-at q mq = colFo-at (colʟ (toDom q mq)) (up-toDom q mq) (approx (toDom q mq))
```

<!--en-->
Uniqueness (`colFo-val`{.Agda}) and existence (`approx-at`{.Agda}) together say that `colFo`{.Agda} defines the collapse on `D`{.Agda}. We package this as a recursion in `L`.

**Construction** (`otR`{.Agda}) The recursion `otR`{.Agda} has the domain `D`{.Agda} and the graph `colFo`{.Agda}. It is private, because its use is to feed replacement below.
<!--zh-->
唯一性 (`colFo-val`{.Agda}) 与存在性 (`approx-at`{.Agda}) 合起来说明 `colFo`{.Agda} 在 `D`{.Agda} 上定义了塌缩。我们把它打包为 `L` 中的递归。

**构造** (`otR`{.Agda}) 递归 `otR`{.Agda} 的论域是 `D`{.Agda}，图是 `colFo`{.Agda}。它是私有的，因为它的用处是为下面的替换提供输入。
<!--ja-->
一意性 (`colFo-val`{.Agda}) と存在 (`approx-at`{.Agda}) を合わせると、`colFo`{.Agda} が `D`{.Agda} 上で崩壊を定義することが分かる。これを `L` の中の再帰としてまとめる。

**構成** (`otR`{.Agda}) 再帰 `otR`{.Agda} は論域 `D`{.Agda} とグラフ `colFo`{.Agda} をもつ。これは私的であり、その用途は下の置換に入力を渡すことである。
<!--/-->

```agda
    private
      otR : Recursion
      otR = record
        { dom   = D
        ; graph = CF.colFo
```

<!--en-->
The functionality field gives, at each member `q`{.Agda} of `D`{.Agda}, the centre `colʟ (toDom q mq)`{.Agda} with the proof `approx-at`{.Agda}. For any other solution `v`{.Agda}, `colFo-val`{.Agda} identifies its underlying set with the same collapse value. `Σ≡Prop`{.Agda} lifts this equality to the constructible set and then, since satisfaction is a proposition, to the whole pair.
<!--zh-->
函数性字段在 `D`{.Agda} 的每个成员 `q`{.Agda} 处给出中心 `colʟ (toDom q mq)`{.Agda} 及其证明 `approx-at`{.Agda}。对任何其他的解 `v`{.Agda}，`colFo-val`{.Agda} 把它的底层集合与同一个塌缩值等同。`Σ≡Prop`{.Agda} 把这个等式提升到可构造集合，再因为满足关系是命题，提升到整个序对。
<!--ja-->
関数性のフィールドは、`D`{.Agda} の各要素 `q`{.Agda} で、中心 `colʟ (toDom q mq)`{.Agda} とその証明 `approx-at`{.Agda} を与える。他の任意の解 `v`{.Agda} については、`colFo-val`{.Agda} がその基礎となる集合を同じ崩壊値と同一視する。`Σ≡Prop`{.Agda} がこの等式を構成可能集合へ、さらに充足が命題なので対全体へと持ち上げる。
<!--/-->

```agda
        ; funct = λ q mq → (colʟ (toDom q mq) , approx-at q mq)
            , λ { (v , hv) → Σ≡Prop (λ w → ((w ∷ q ∷ []) ⊨ CF.colFo) .fst .snd)
                (sym (Σ≡Prop (λ w → (isL w) .snd) (colFo-val q mq v hv))) } }
```

<!--en-->
**Construction** (`OT`{.Agda}) Replacement applied to `otR`{.Agda} gives its table of values, with the introduction law `table-in`{.Agda} and the elimination law `table-out`{.Agda}. This is the first use of replacement in the construction of the order type, and so a use of null resizing through the parameters of `Of`{.Agda}.
<!--zh-->
**构造** (`OT`{.Agda}) 把替换作用于 `otR`{.Agda}，得到它的取值表，并带有引入律 `table-in`{.Agda} 与消去律 `table-out`{.Agda}。这是构造序型时第一次使用替换，因而通过 `Of`{.Agda} 的参数用到了零化命题降级。
<!--ja-->
**構成** (`OT`{.Agda}) 置換を `otR`{.Agda} に適用すると、その値の表が得られ、導入の法則 `table-in`{.Agda} と除去の法則 `table-out`{.Agda} が付く。これが順序型の構成における最初の置換の使用であり、`Of`{.Agda} の引数を通して零化命題リサイズを使う。
<!--/-->

```agda
      module OT = Of otR using ( table; table-in; table-out )
```

<!--en-->
**Definition** (`otL`{.Agda}) The order type is the table of values of `otR`{.Agda}, a constructible set whose members are exactly the collapse values `col b`{.Agda} for `b`{.Agda} in `Dom`{.Agda}. Several indices may have the same collapse value, since no extensionality of the relation is assumed. Only the range is described here.
<!--zh-->
**定义** (`otL`{.Agda}) 序型是 `otR`{.Agda} 的取值表，一个可构造集合，其成员恰是 `Dom`{.Agda} 中各 `b`{.Agda} 的塌缩值 `col b`{.Agda}。由于没有假设关系的外延性，几个指标可以有相同的塌缩值。这里只描述值域。
<!--ja-->
**定義** (`otL`{.Agda}) 順序型は `otR`{.Agda} の値の表であり、その要素がちょうど `Dom`{.Agda} の各 `b`{.Agda} の崩壊値 `col b`{.Agda} である構成可能集合である。関係の外延性は仮定しないので、複数の添字が同じ崩壊値をもってよい。ここで記述するのは値域だけである。
<!--/-->

```agda
    otL : S
    otL = OT.table
```

<!--en-->
**Lemma** (`otL-in`{.Agda}) Every collapse value belongs to `otL`{.Agda}. By `approx`{.Agda}, `colʟ b`{.Agda} is a solution of `colFo`{.Agda} at `up b`{.Agda}, and `table-in`{.Agda} gives the membership.
<!--zh-->
**引理** (`otL-in`{.Agda}) 每个塌缩值都属于 `otL`{.Agda}。由 `approx`{.Agda}，`colʟ b`{.Agda} 是 `colFo`{.Agda} 在 `up b`{.Agda} 处的解，`table-in`{.Agda} 给出成员关系。
<!--ja-->
**補題** (`otL-in`{.Agda}) すべての崩壊値は `otL`{.Agda} に属する。`approx`{.Agda} により `colʟ b`{.Agda} は `up b`{.Agda} での `colFo`{.Agda} の解であり、`table-in`{.Agda} が帰属を与える。
<!--/-->

```agda
    otL-in : (b : Dom) → col b ∈ᵗ otL .fst
    otL-in b = OT.table-in (up b) (colʟ b) (up-mem b) (approx b)
```

<!--en-->
**Lemma** (`otL-out`{.Agda}) Conversely, every member `y`{.Agda} of `otL`{.Agda} is a collapse value, as a sheaf existential: some `b`{.Agda} has `col b ≡ y`{.Agda}. The index is not chosen. The proof opens `table-out`{.Agda} under `map♯`{.Agda}, and `colFo-val`{.Agda} identifies the solution with the collapse value.
<!--zh-->
**引理** (`otL-out`{.Agda}) 反过来，`otL`{.Agda} 的每个成员 `y`{.Agda} 都是塌缩值，这是层化存在量化：某个 `b`{.Agda} 满足 `col b ≡ y`{.Agda}。指标并未被选定。证明在 `map♯`{.Agda} 之下打开 `table-out`{.Agda}，由 `colFo-val`{.Agda} 把解与塌缩值等同。
<!--ja-->
**補題** (`otL-out`{.Agda}) 逆に、`otL`{.Agda} の各要素 `y`{.Agda} は、層化存在量化の意味で崩壊値である。すなわち、ある `b`{.Agda} が `col b ≡ y`{.Agda} をみたす。添字は選ばれない。証明は `map♯`{.Agda} の下で `table-out`{.Agda} を開き、`colFo-val`{.Agda} が解を崩壊値と同一視する。
<!--/-->

```agda
    otL-out : (y : V♯) → y ∈ᵗ otL .fst → ∥ Σ[ b ∶ Dom ] (col b ≡ y) ∥♯[ ℓ ]
    otL-out y hy = map♯ (λ { (q , (mq , h)) → toDom q mq , sym (colFo-val q mq yS h) })
      (OT.table-out yS hy)
```

<!--en-->
To apply `table-out`{.Agda}, the set `y`{.Agda} must be a constructible set. This holds because `otL`{.Agda} is constructible and `L` is transitive.
<!--zh-->
要应用 `table-out`{.Agda}，集合 `y`{.Agda} 必须是可构造集合。这是因为 `otL`{.Agda} 是可构造的，而且 `L` 是传递的。
<!--ja-->
`table-out`{.Agda} を適用するには、集合 `y`{.Agda} が構成可能集合でなければならない。`otL`{.Agda} が構成可能で、`L` が推移的だからそうなる。
<!--/-->

```agda
      where
      yS : S
      yS = y , isL-trans {x = otL .fst} {y = y} hy (otL .snd)
```

<!--en-->
The same recursion has a graph, the set of the ordered pairs of an input with its value. It is built by the module `RecursionGraph`{.Agda} of the recursion-graph chapter. We use its set `F`{.Agda} with its introduction law `F-in`{.Agda} and elimination law `F-out`{.Agda}, the recovery of coordinates `pair-out`{.Agda}, and the two properties of a function, single-valuedness `sv`{.Agda} and the exact domain `dm`{.Agda}.
<!--zh-->
同一个递归还有它的图，即输入与其取值的有序对所成的集合，由递归的图那一章的模块 `RecursionGraph`{.Agda} 构造。我们使用它的集合 `F`{.Agda} 及引入律 `F-in`{.Agda} 与消去律 `F-out`{.Agda}，恢复坐标的 `pair-out`{.Agda}，以及函数的两条性质：单值性 `sv`{.Agda} 与恰好的论域 `dm`{.Agda}。
<!--ja-->
同じ再帰にはグラフ、すなわち入力とその値の順序対の集合がある。それは再帰のグラフの章のモジュール `RecursionGraph`{.Agda} によって作られる。その集合 `F`{.Agda} と導入の法則 `F-in`{.Agda}、除去の法則 `F-out`{.Agda}、座標を復元する `pair-out`{.Agda}、そして関数の二つの性質、すなわち一価性 `sv`{.Agda} と正確な論域 `dm`{.Agda} を使う。
<!--/-->

```agda
    module CT = RecursionGraph otR using ( F; F-in; F-out; pair-out; sv; dm )
```

<!--en-->
**Definition** (`colTable`{.Agda}) The graph of the collapse is the set `F`{.Agda} of the recursion `otR`{.Agda}. Its canonical entry at an index `b`{.Agda} is the ordered pair of `↪ b`{.Agda} and `col b`{.Agda}. The stored input is the member `↪ b`{.Agda} of the hierarchy, while `b`{.Agda} itself remains an index of the small presentation.
<!--zh-->
**定义** (`colTable`{.Agda}) 塌缩的图是递归 `otR`{.Agda} 的集合 `F`{.Agda}。它在指标 `b`{.Agda} 处的典范条目是 `↪ b`{.Agda} 与 `col b`{.Agda} 的有序对。所存的输入是层级的成员 `↪ b`{.Agda}，而 `b`{.Agda} 本身仍是小呈现的指标。
<!--ja-->
**定義** (`colTable`{.Agda}) 崩壊のグラフは再帰 `otR`{.Agda} の集合 `F`{.Agda} である。添字 `b`{.Agda} での正準な項目は `↪ b`{.Agda} と `col b`{.Agda} の順序対である。保存される入力は階層の要素 `↪ b`{.Agda} であり、`b`{.Agda} 自身は小さな提示の添字のままである。
<!--/-->

```agda
    colTable : S
    colTable = CT.F
```

<!--en-->
**Lemma** (`colTable-in`{.Agda}) The canonical entry belongs to `colTable`{.Agda}. The law `F-in`{.Agda} gives the entry at `up b`{.Agda}, whose value is the collapse at the index recovered from `up b`{.Agda}. That index equals `b`{.Agda} by `Dom≡`{.Agda} and `toDom-val`{.Agda}, so we transport along `col`{.Agda} of this equality.
<!--zh-->
**引理** (`colTable-in`{.Agda}) 典范条目属于 `colTable`{.Agda}。定律 `F-in`{.Agda} 给出 `up b`{.Agda} 处的条目，其取值是由 `up b`{.Agda} 恢复的指标的塌缩。由 `Dom≡`{.Agda} 与 `toDom-val`{.Agda}，该指标等于 `b`{.Agda}，所以沿这个等式的 `col`{.Agda} 传输。
<!--ja-->
**補題** (`colTable-in`{.Agda}) 正準な項目は `colTable`{.Agda} に属する。法則 `F-in`{.Agda} が `up b`{.Agda} での項目を与え、その値は `up b`{.Agda} から復元された添字の崩壊である。その添字は `Dom≡`{.Agda} と `toDom-val`{.Agda} により `b`{.Agda} に等しいので、この等式の `col`{.Agda} による像に沿って輸送する。
<!--/-->

```agda
    colTable-in : (b : Dom) → pr (↪ b) (col b) ∈ᵗ colTable .fst
    colTable-in b = subst (λ t → pr (↪ b) t ∈ᵗ colTable .fst)
      (cong col (Dom≡ (toDom-val (up b) (up-mem b)))) (CT.F-in (up b) (up-mem b))
```

<!--en-->
**Definition** (`Fib`{.Agda}) The type `Fib x v`{.Agda} says that `x`{.Agda} belongs to `D`{.Agda}, with a proof `mx`{.Agda}, and that the underlying set of `v`{.Agda} is the collapse at the index that `x`{.Agda} presents. It is the information that membership of a pair in the graph carries.
<!--zh-->
**定义** (`Fib`{.Agda}) 类型 `Fib x v`{.Agda} 说 `x`{.Agda} 属于 `D`{.Agda}，并带有证明 `mx`{.Agda}，且 `v`{.Agda} 的底层集合是 `x`{.Agda} 所呈现的指标处的塌缩。它是图中有序对的成员关系所携带的信息。
<!--ja-->
**定義** (`Fib`{.Agda}) 型 `Fib x v`{.Agda} は、`x`{.Agda} が `D`{.Agda} に属し、その証明 `mx`{.Agda} があること、そして `v`{.Agda} の基礎となる集合が `x`{.Agda} の提示する添字での崩壊であることを述べる。これは、グラフへの対の帰属が運ぶ情報である。
<!--/-->

```agda
    Fib : S → S → Type (ℓ-suc ℓ)
    Fib x v = Σ[ mx ∶ Mem x ] (v .fst ≡ col (toDom x mx))
```

<!--en-->
**Lemma** (`colTable-pair`{.Agda}) If `colTable`{.Agda} holds of `x`{.Agda} and `v`{.Agda}, then `Fib x v`{.Agda} holds. This is `pair-out`{.Agda} for the recursion `otR`{.Agda}. The result is untruncated, and `Fib x v`{.Agda} is a proposition, so it can be used wherever the outward reading of the graph is a sheaf existential.
<!--zh-->
**引理** (`colTable-pair`{.Agda}) 若 `colTable`{.Agda} 对 `x`{.Agda} 与 `v`{.Agda} 成立，则 `Fib x v`{.Agda} 成立。这是递归 `otR`{.Agda} 的 `pair-out`{.Agda}。结果未被截断，且 `Fib x v`{.Agda} 是命题，所以在图的向外读法是层化存在量化的地方都可以使用它。
<!--ja-->
**補題** (`colTable-pair`{.Agda}) `colTable`{.Agda} が `x`{.Agda} と `v`{.Agda} について成り立つなら、`Fib x v`{.Agda} が成り立つ。これは再帰 `otR`{.Agda} についての `pair-out`{.Agda} である。結果は切り詰められておらず、`Fib x v`{.Agda} は命題なので、グラフの外向きの読みが層化存在量化である場所ならどこでも使える。
<!--/-->

```agda
    colTable-pair : (x v : S) → Holds colTable x v → Fib x v
    colTable-pair = CT.pair-out
```

</div>
</details>

</div>
</details>

<!--en-->
## The graph as a coded injection

A coded injection from `D`{.Agda} into the order type is a constructible graph with four properties: it is single-valued, its domain is exactly `D`{.Agda}, it is injective, and its values lie in `otL`{.Agda}. The graph `colTable`{.Agda} of the collapse has the first, second and fourth properties already. Injectivity is not automatic. Without extensionality of the relation, two points with the same predecessors have the same collapse value. Trichotomy rules this out, since any two points are then comparable and comparable points have different collapse values unless they are equal.

The module `Code`{.Agda} fixes `D`{.Agda}, `R`{.Agda} and `Rsub`{.Agda}, as `Internal`{.Agda} did, and collects the four properties in two stages. The submodule `Conjuncts`{.Agda} proves those that need only well-foundedness and transitivity, and the submodule `Inj`{.Agda} adds trichotomy.
<!--zh-->
## 作为编码单射的图

从 `D`{.Agda} 到序型的编码单射，是具有四条性质的可构造图：它是单值的，它的论域恰好是 `D`{.Agda}，它是单射，它的取值落在 `otL`{.Agda} 中。塌缩的图 `colTable`{.Agda} 已经具有第一、第二和第四条性质。单射性不是自动的：没有关系的外延性时，前驱相同的两个点有相同的塌缩值。三分律排除了这种情形，因为这时任意两点可以比较，而可比较的两点除非相等，否则塌缩值不同。

模块 `Code`{.Agda} 像 `Internal`{.Agda} 那样固定 `D`{.Agda}、`R`{.Agda} 与 `Rsub`{.Agda}，并分两个阶段收集这四条性质。子模块 `Conjuncts`{.Agda} 证明只需要良基性和传递性的那几条，子模块 `Inj`{.Agda} 再加入三分律。
<!--ja-->
## 符号化された単射としてのグラフ

`D`{.Agda} から順序型への符号化された単射は、四つの性質をもつ構成可能グラフである。一価であり、その論域がちょうど `D`{.Agda} であり、単射であり、値が `otL`{.Agda} に入る。崩壊のグラフ `colTable`{.Agda} は、第一、第二、第四の性質をすでにもつ。単射性は自動的ではない。関係の外延性がなければ、前者が同じ二点は同じ崩壊値をもつからである。三分律はこれを排除する。このとき任意の二点が比較でき、比較できる二点は、等しくない限り異なる崩壊値をもつからである。

モジュール `Code`{.Agda} は `Internal`{.Agda} と同じく `D`{.Agda}、`R`{.Agda}、`Rsub`{.Agda} を固定し、四つの性質を二段階で集める。部分モジュール `Conjuncts`{.Agda} は整礎性と推移性だけを必要とする性質を証明し、部分モジュール `Inj`{.Agda} が三分律を加える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Code (D R : S)
            (Rsub : (y x : S) → Holds R y x
                  → (y .fst ∈ᵗ D .fst) × (x .fst ∈ᵗ D .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Internal`{.Agda} publicly, so that everything built above is available in `Code`{.Agda}.
<!--zh-->
我们公开地打开 `Internal`{.Agda}，使上面构造的一切在 `Code`{.Agda} 中可用。
<!--ja-->
`Internal`{.Agda} を公開で開き、上で構成したものすべてが `Code`{.Agda} で使えるようにする。
<!--/-->

```agda
  open Internal D R Rsub public
```

<!--en-->
The first stage takes the hypotheses of the collapse, well-foundedness `wf`{.Agda} and transitivity `≺-trans`{.Agda}, and proves the three properties that do not need trichotomy.
<!--zh-->
第一阶段取塌缩的假设，即良基性 `wf`{.Agda} 与传递性 `≺-trans`{.Agda}，并证明不需要三分律的三条性质。
<!--ja-->
最初の段階は崩壊の仮定、すなわち整礎性 `wf`{.Agda} と推移性 `≺-trans`{.Agda} をとり、三分律を必要としない三つの性質を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Conjuncts (wf : W.WellFounded♯)
                   (≺-trans : {a b c : Dom} → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open the previous construction publicly.
<!--zh-->
我们公开地打开前面的构造。
<!--ja-->
前の構成を公開で開く。
<!--/-->

```agda
    open Graph wf ≺-trans public
```

<!--en-->
**Construction** (`γ`{.Agda}) The environment for the properties of a coded injection lists the graph at position zero and the domain at position one, as `InjCode`{.Agda} requires. Here the graph is `colTable`{.Agda} and the domain is `D`{.Agda}.
<!--zh-->
**构造** (`γ`{.Agda}) 编码单射的各性质所用的环境，如 `InjCode`{.Agda} 所要求的，把图放在位置零，把论域放在位置一。这里图是 `colTable`{.Agda}，论域是 `D`{.Agda}。
<!--ja-->
**構成** (`γ`{.Agda}) 符号化された単射の性質のための環境は、`InjCode`{.Agda} が求めるとおり、グラフを位置 0 に、論域を位置 1 に並べる。ここでグラフは `colTable`{.Agda}、論域は `D`{.Agda} である。
<!--/-->

```agda
    γ : Vec S 2
    γ = colTable ∷ D ∷ []
```

<!--en-->
**Construction** (`sv`{.Agda} `dm`{.Agda})

- `sv`{.Agda} says that the graph is single-valued, satisfaction of `svAt zero`{.Agda}. It is the property `CT.sv`{.Agda} of the recursion graph.
- `dm`{.Agda} says that the domain of the graph is exactly `D`{.Agda}, satisfaction of `domAt zero (suc zero)`{.Agda}. It is the property `CT.dm`{.Agda}.
<!--zh-->
**构造** (`sv`{.Agda} `dm`{.Agda})

- `sv`{.Agda} 说图是单值的，即 `svAt zero`{.Agda} 的满足。它是递归的图的性质 `CT.sv`{.Agda}。
- `dm`{.Agda} 说图的论域恰好是 `D`{.Agda}，即 `domAt zero (suc zero)`{.Agda} 的满足。它是性质 `CT.dm`{.Agda}。
<!--ja-->
**構成** (`sv`{.Agda} `dm`{.Agda})

- `sv`{.Agda} はグラフが一価であること、すなわち `svAt zero`{.Agda} の充足を述べる。それは再帰のグラフの性質 `CT.sv`{.Agda} である。
- `dm`{.Agda} はグラフの論域がちょうど `D`{.Agda} であること、すなわち `domAt zero (suc zero)`{.Agda} の充足を述べる。それは性質 `CT.dm`{.Agda} である。
<!--/-->

```agda
    sv : ⟨ γ ⊨ svAt zero ⟩♯
    sv = CT.sv

    dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩♯
    dm = CT.dm
```

<!--en-->
**Lemma** (`ran`{.Agda}) The values of the graph lie in the order type. If `colTable`{.Agda} holds of `x`{.Agda} and `y`{.Agda}, then `colTable-pair`{.Agda} gives a proof that `x`{.Agda} belongs to `D`{.Agda} and an equation identifying the underlying set of `y`{.Agda} with the collapse of the index of `x`{.Agda}. By `otL-in`{.Agda}, that collapse value belongs to `otL`{.Agda}.
<!--zh-->
**引理** (`ran`{.Agda}) 图的取值落在序型中。若 `colTable`{.Agda} 对 `x`{.Agda} 与 `y`{.Agda} 成立，则 `colTable-pair`{.Agda} 给出 `x`{.Agda} 属于 `D`{.Agda} 的证明，以及把 `y`{.Agda} 的底层集合与 `x`{.Agda} 的指标的塌缩等同的等式。由 `otL-in`{.Agda}，该塌缩值属于 `otL`{.Agda}。
<!--ja-->
**補題** (`ran`{.Agda}) グラフの値は順序型に入る。`colTable`{.Agda} が `x`{.Agda} と `y`{.Agda} について成り立つなら、`colTable-pair`{.Agda} が、`x`{.Agda} が `D`{.Agda} に属することの証明と、`y`{.Agda} の基礎となる集合を `x`{.Agda} の添字の崩壊と同一視する等式を与える。`otL-in`{.Agda} により、その崩壊値は `otL`{.Agda} に属する。
<!--/-->

```agda
    ran : (x y : S) → Holds colTable x y → y .fst ∈ᵗ otL .fst
    ran x y h = subst (_∈ᵗ otL .fst) (sym ((colTable-pair x y h) .snd))
      (otL-in (toDom x ((colTable-pair x y h) .fst)))
```

<!--en-->
The second stage adds trichotomy. The hypothesis `tri`{.Agda} of the submodule `Inj`{.Agda} says that for any two indices, merely `a ≺ b`{.Agda}, `a ≡ b`{.Agda} or `b ≺ a`{.Agda}. The statement is a sheaf existential, so it can be used to prove null goals, without choosing a case.
<!--zh-->
第二阶段加入三分律。子模块 `Inj`{.Agda} 的假设 `tri`{.Agda} 说：对任意两个指标，仅仅有 `a ≺ b`{.Agda}、`a ≡ b`{.Agda} 或 `b ≺ a`{.Agda} 之一。这个陈述是层化存在量化，所以它可以用来证明零化的目标，而不选定某一种情形。
<!--ja-->
第二の段階で三分律を加える。部分モジュール `Inj`{.Agda} の仮定 `tri`{.Agda} は、任意の二つの添字について、`a ≺ b`{.Agda}、`a ≡ b`{.Agda}、`b ≺ a`{.Agda} のいずれかが単に成り立つと述べる。この主張は層化存在量化なので、場合を選ぶことなく、零化命題であるゴールを証明するのに使える。
<!--/-->

```agda
    module Inj (tri : (a b : Dom) → ∥ (a ≺ b) ⊎ ((a ≡ b) ⊎ (b ≺ a)) ∥♯[ ℓ ]) where
```

<!--en-->
**Lemma** (`col-inj`{.Agda}) The collapse is injective: `col a ≡ col b`{.Agda} implies `a ≡ b`{.Agda}. The goal `↪ a ≡ ↪ b`{.Agda} is an equality in the hierarchy, a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} opens `tri a b`{.Agda}, and `Dom≡`{.Agda} returns from the embedded members to the indices. The helper `go`{.Agda} treats the three cases.
<!--zh-->
**引理** (`col-inj`{.Agda}) 塌缩是单射：`col a ≡ col b`{.Agda} 蕴涵 `a ≡ b`{.Agda}。目标 `↪ a ≡ ↪ b`{.Agda} 是层级中的相等，由 `nullPath`{.Agda} 它是零化命题，所以 `rec♯`{.Agda} 打开 `tri a b`{.Agda}，再由 `Dom≡`{.Agda} 从嵌入的成员回到指标。辅助函数 `go`{.Agda} 处理三种情形。
<!--ja-->
**補題** (`col-inj`{.Agda}) 崩壊は単射である。`col a ≡ col b`{.Agda} なら `a ≡ b`{.Agda} となる。ゴール `↪ a ≡ ↪ b`{.Agda} は階層での等式であり、`nullPath`{.Agda} によって零化命題なので、`rec♯`{.Agda} が `tri a b`{.Agda} を開き、`Dom≡`{.Agda} が埋め込まれた要素から添字へ戻る。補助関数 `go`{.Agda} が三つの場合を扱う。
<!--/-->

```agda
      col-inj : (a b : Dom) → col a ≡ col b → a ≡ b
      col-inj a b e = Dom≡ (rec♯ ((↪ a ≡ ↪ b) , trunc _ _) (nullPath (↪ a) (↪ b)) go (tri a b))
        where
        go : (a ≺ b) ⊎ ((a ≡ b) ⊎ (b ≺ a)) → ↪ a ≡ ↪ b
```

<!--en-->
If `a ≺ b`{.Agda}, then `col a`{.Agda} is a member of `col b`{.Agda} by `col-in`{.Agda}. Transport along the equality of collapse values makes `col b`{.Agda} a member of itself, which `∈-irrefl`{.Agda} refutes.
<!--zh-->
若 `a ≺ b`{.Agda}，则由 `col-in`{.Agda}，`col a`{.Agda} 是 `col b`{.Agda} 的成员。沿塌缩值的相等传输，`col b`{.Agda} 成为它自身的成员，而 `∈-irrefl`{.Agda} 否定了这一点。
<!--ja-->
`a ≺ b`{.Agda} なら、`col-in`{.Agda} により `col a`{.Agda} は `col b`{.Agda} の要素である。崩壊値の等式に沿って輸送すると、`col b`{.Agda} が自分自身の要素になり、`∈-irrefl`{.Agda} がそれを反駁する。
<!--/-->

```agda
        go (inl k)       = ⊥₀-rec (∈-irrefl (col b)
          (subst (_∈ᵗ col b) e (col-in b a k)))
```

<!--en-->
If `a ≡ b`{.Agda}, the embedded members agree by congruence.
<!--zh-->
若 `a ≡ b`{.Agda}，嵌入的成员由同余而相等。
<!--ja-->
`a ≡ b`{.Agda} なら、埋め込まれた要素は合同によって等しい。
<!--/-->

```agda
        go (inr (inl q)) = cong ↪ q
```

<!--en-->
If `b ≺ a`{.Agda}, the first case is mirrored: `col a`{.Agda} would be a member of itself.
<!--zh-->
若 `b ≺ a`{.Agda}，则与第一种情形对称：`col a`{.Agda} 会成为它自身的成员。
<!--ja-->
`b ≺ a`{.Agda} なら、最初の場合の鏡像になる。`col a`{.Agda} が自分自身の要素になってしまう。
<!--/-->

```agda
        go (inr (inr k)) = ⊥₀-rec (∈-irrefl (col a)
          (subst (_∈ᵗ col a) (sym e) (col-in a b k)))
```

<!--en-->
**Lemma** (`ij`{.Agda}) The graph is injective in the sense of `injAt`{.Agda}: two entries with the same output have the same input. By `injAt-in`{.Agda} it suffices to treat inputs `x`{.Agda} and `x'`{.Agda} with the same output `y`{.Agda}, given the proofs `p`{.Agda} and `q`{.Agda} that the graph records them. By `colTable-pair`{.Agda}, each proof gives a membership proof, `m`{.Agda} and `m'`{.Agda}, and an equation identifying `y`{.Agda} with a collapse value.
<!--zh-->
**引理** (`ij`{.Agda}) 图在 `injAt`{.Agda} 的意义下是单射：输出相同的两个条目，输入也相同。由 `injAt-in`{.Agda}，只需处理输出同为 `y`{.Agda} 的输入 `x`{.Agda} 与 `x'`{.Agda}，并给定图记录它们的证明 `p`{.Agda} 与 `q`{.Agda}。由 `colTable-pair`{.Agda}，每个证明给出一个成员关系证明 `m`{.Agda}、`m'`{.Agda}，以及把 `y`{.Agda} 与某个塌缩值等同的等式。
<!--ja-->
**補題** (`ij`{.Agda}) グラフは `injAt`{.Agda} の意味で単射である。出力が同じ二つの項目は入力も同じである。`injAt-in`{.Agda} により、出力が同じ `y`{.Agda} である入力 `x`{.Agda} と `x'`{.Agda} を、グラフがそれらを記録する証明 `p`{.Agda} と `q`{.Agda} とともに扱えば十分である。`colTable-pair`{.Agda} により、各証明は帰属の証明 `m`{.Agda}、`m'`{.Agda} と、`y`{.Agda} を崩壊値と同一視する等式を与える。
<!--/-->

```agda
      ij : ⟨ γ ⊨ injAt zero ⟩♯
      ij = injAt-in zero γ (λ y x x' p q →
        let (m , e)   = colTable-pair x y p
            (m' , e') = colTable-pair x' y q
```

<!--en-->
The two collapse values are equal, so `col-inj`{.Agda} identifies the indices `toDom x m`{.Agda} and `toDom x' m'`{.Agda}. Following `toDom-val`{.Agda} at both ends, the three equations compose to the equality of the underlying sets of `x`{.Agda} and `x'`{.Agda}.
<!--zh-->
两个塌缩值相等，所以 `col-inj`{.Agda} 把指标 `toDom x m`{.Agda} 与 `toDom x' m'`{.Agda} 等同。在两端用 `toDom-val`{.Agda}，三个等式复合为 `x`{.Agda} 与 `x'`{.Agda} 的底层集合的相等。
<!--ja-->
二つの崩壊値は等しいので、`col-inj`{.Agda} が添字 `toDom x m`{.Agda} と `toDom x' m'`{.Agda} を同一視する。両端で `toDom-val`{.Agda} を用いると、三つの等式が合成されて、`x`{.Agda} と `x'`{.Agda} の基礎となる集合の等式になる。
<!--/-->

```agda
        in sym (toDom-val x m)
         ∙ cong ↪ (col-inj (toDom x m) (toDom x' m') (sym e ∙ e'))
         ∙ toDom-val x' m')
```

<!--en-->
**Construction** (`code`{.Agda}) All four properties are now proved. The single-valuedness `sv`{.Agda}, the exact domain `dm`{.Agda}, the injectivity `ij`{.Agda} and the range bound `ran`{.Agda} together form `InjCode colTable D otL`{.Agda}: the graph of the collapse is a coded injection of `D`{.Agda} into its order type. This record is available only inside the module that carries `tri`{.Agda}.
<!--zh-->
**构造** (`code`{.Agda}) 四条性质现在都已证明。单值性 `sv`{.Agda}、恰好的论域 `dm`{.Agda}、单射性 `ij`{.Agda} 与值域的界 `ran`{.Agda} 合起来构成 `InjCode colTable D otL`{.Agda}：塌缩的图是 `D`{.Agda} 到它的序型的编码单射。这个记录只在携带 `tri`{.Agda} 的模块内部可用。
<!--ja-->
**構成** (`code`{.Agda}) 四つの性質がすべて証明された。一価性 `sv`{.Agda}、正確な論域 `dm`{.Agda}、単射性 `ij`{.Agda}、値域の上界 `ran`{.Agda} が合わさって `InjCode colTable D otL`{.Agda} をなす。崩壊のグラフは、`D`{.Agda} からその順序型への符号化された単射である。この記録は `tri`{.Agda} を運ぶモジュールの内部でだけ使える。
<!--/-->

```agda
      code : InjCode colTable D otL
      code = sv , dm , ij , ran
```

<!--en-->
The graph `colTable`{.Agda} runs from the domain to the order type. The converse construction runs from a set `X`{.Agda} of collapse values back to a set `Y`{.Agda} that contains members of the domain. It needs data at each use: for every `x`{.Agda} in `X`{.Agda} a preimage `pre`{.Agda}, an index `b`{.Agda} with `col b ≡ x .fst`{.Agda}, and a bound `bound`{.Agda} saying that the represented member `↪ b`{.Agda} lies in `Y`{.Agda}. These obligations do not follow from `otL-out`{.Agda} alone, which keeps a sheaf existential.
<!--zh-->
图 `colTable`{.Agda} 从论域通向序型。逆向的构造则从塌缩值的集合 `X`{.Agda} 回到含有论域成员的集合 `Y`{.Agda}。每次使用都需要数据：对 `X`{.Agda} 中的每个 `x`{.Agda}，一个原像 `pre`{.Agda}，即满足 `col b ≡ x .fst`{.Agda} 的指标 `b`{.Agda}；以及一个界 `bound`{.Agda}，说所表示的成员 `↪ b`{.Agda} 落在 `Y`{.Agda} 中。这些义务不能单从 `otL-out`{.Agda} 推出，后者保留的是层化存在量化。
<!--ja-->
グラフ `colTable`{.Agda} は論域から順序型へ向かう。逆向きの構成は、崩壊値の集合 `X`{.Agda} から、論域の要素を含む集合 `Y`{.Agda} へ戻る。使うたびにデータが要る。`X`{.Agda} の各 `x`{.Agda} について、`col b ≡ x .fst`{.Agda} をみたす添字 `b`{.Agda} である原像 `pre`{.Agda} と、表される要素 `↪ b`{.Agda} が `Y`{.Agda} にあるという上界 `bound`{.Agda} である。これらの義務は、層化存在量化を保つだけの `otL-out`{.Agda} からは従わず。
<!--/-->

```agda
      module Inverse (X Y : S)
        (pre : (x : S) → x .fst ∈ᵗ X .fst → Σ[ b ∶ Dom ] (col b ≡ x .fst))
        (bound : (x : S) (mx : x .fst ∈ᵗ X .fst) → ↪ (pre x mx .fst) ∈ᵗ Y .fst) where
```

<!--en-->
**Definition** (`SourceMem`{.Agda}) The membership of `x`{.Agda} in the source `X`{.Agda} is recorded as a type, so that the preimage can be applied to it and carried along with each element.
<!--zh-->
**定义** (`SourceMem`{.Agda}) `x`{.Agda} 属于源 `X`{.Agda} 被记录为一个类型，使原像可以作用于它，并随每个元素一起携带。
<!--ja-->
**定義** (`SourceMem`{.Agda}) `x`{.Agda} が源 `X`{.Agda} に属することを型として記録し、原像がそれに適用され、各要素とともに運ばれるようにする。
<!--/-->

```agda
        SourceMem : S → Type (ℓ-suc ℓ)
        SourceMem x = x .fst ∈ᵗ X .fst
```

<!--en-->
**Construction** (`fn`{.Agda}) For `x`{.Agda} in `X`{.Agda}, let `b`{.Agda} be the preimage chosen by `pre`{.Agda}. The inverse returns `up b`{.Agda}, the constructible set whose underlying set is the member `↪ b`{.Agda} of the domain. The proof `mx`{.Agda} is an argument because the chosen preimage depends on it.
<!--zh-->
**构造** (`fn`{.Agda}) 对 `X`{.Agda} 中的 `x`{.Agda}，设 `b`{.Agda} 是 `pre`{.Agda} 选出的原像。逆映射返回 `up b`{.Agda}，即底层集合是论域成员 `↪ b`{.Agda} 的可构造集合。证明 `mx`{.Agda} 是参数，因为选出的原像依赖于它。
<!--ja-->
**構成** (`fn`{.Agda}) `X`{.Agda} の `x`{.Agda} について、`pre`{.Agda} が選ぶ原像を `b`{.Agda} とする。逆写像は `up b`{.Agda}、すなわち基礎となる集合が論域の要素 `↪ b`{.Agda} である構成可能集合を返す。選ばれる原像が証明 `mx`{.Agda} に依存するので、それは引数になる。
<!--/-->

```agda
        fn : (x : S) → SourceMem x → S
        fn x mx = up (pre x mx .fst)
```

<!--en-->
**Construction** (`graph`{.Agda}) The defining formula reads the existing table in the converse direction. In the environment `y ∷ x ∷ []`{.Agda}, the variable `y`{.Agda} is the proposed output and `x`{.Agda} is the input, and `appC colTable zero (suc zero)`{.Agda} asserts the table entry `Holds colTable y x`{.Agda}. No new table is assumed. The two coordinates of the old graph are simply given the roles of the inverse.
<!--zh-->
**构造** (`graph`{.Agda}) 定义公式在反方向上读取已有的表。在环境 `y ∷ x ∷ []`{.Agda} 中，变元 `y`{.Agda} 是被提议的输出，`x`{.Agda} 是输入，`appC colTable zero (suc zero)`{.Agda} 断言表的条目 `Holds colTable y x`{.Agda}。没有假设新的表，只是把旧图的两个坐标分别赋予逆映射的角色。
<!--ja-->
**構成** (`graph`{.Agda}) 定義の論理式は既存の表を逆向きに読む。環境 `y ∷ x ∷ []`{.Agda} では、変数 `y`{.Agda} が提案される出力、`x`{.Agda} が入力であり、`appC colTable zero (suc zero)`{.Agda} は表の項目 `Holds colTable y x`{.Agda} を主張する。新しい表は仮定されず、古いグラフの二つの座標に逆写像としての役割を与えるだけである。
<!--/-->

```agda
        opaque
          graph : Formula S 2
          graph = appC colTable zero (suc zero)
```

<!--en-->
**Lemma** (`at`{.Agda}) The adequacy theorem `appC-adequate`{.Agda} identifies satisfaction of the converse formula with `Holds colTable y x`{.Agda}, so the two readings of the table can be used interchangeably.
<!--zh-->
**引理** (`at`{.Agda}) 充分性定理 `appC-adequate`{.Agda} 把逆向公式的满足与 `Holds colTable y x`{.Agda} 等同，所以表的两种读法可以互换使用。
<!--ja-->
**補題** (`at`{.Agda}) 妥当性定理 `appC-adequate`{.Agda} は、逆向きの論理式の充足を `Holds colTable y x`{.Agda} と同一視する。したがって表の二つの読みは交換して使える。
<!--/-->

```agda
          at : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ ≡ Holds colTable y x
          at y x = cong ⟨_⟩♯ (appC-adequate colTable zero (suc zero) (y ∷ x ∷ []))
```

<!--en-->
**Lemma** (`only`{.Agda}) The converse formula has only the chosen value: if `y`{.Agda} satisfies it at `x`{.Agda}, then `y`{.Agda} equals `fn x mx`{.Agda}. By `colTable-pair`{.Agda}, the satisfaction gives a membership `my`{.Agda} of `y`{.Agda} in `D`{.Agda} and an equation saying that the index of `y`{.Agda} collapses to `x`{.Agda}. The index chosen by `pre`{.Agda} also collapses to `x`{.Agda}, so `col-inj`{.Agda} identifies the two indices, and `up-toDom`{.Agda} returns to `y`{.Agda}.
<!--zh-->
**引理** (`only`{.Agda}) 逆向公式只有被选定的取值：若 `y`{.Agda} 在 `x`{.Agda} 处满足它，则 `y`{.Agda} 等于 `fn x mx`{.Agda}。由 `colTable-pair`{.Agda}，这个满足关系给出 `y`{.Agda} 属于 `D`{.Agda} 的证明 `my`{.Agda}，以及说 `y`{.Agda} 的指标塌缩到 `x`{.Agda} 的等式。`pre`{.Agda} 选出的指标也塌缩到 `x`{.Agda}，所以 `col-inj`{.Agda} 把两个指标等同，`up-toDom`{.Agda} 再回到 `y`{.Agda}。
<!--ja-->
**補題** (`only`{.Agda}) 逆向きの論理式には選ばれた値しかない。`y`{.Agda} が `x`{.Agda} でそれを充足するなら、`y`{.Agda} は `fn x mx`{.Agda} に等しい。`colTable-pair`{.Agda} により、充足は `y`{.Agda} が `D`{.Agda} に属することの証明 `my`{.Agda} と、`y`{.Agda} の添字が `x`{.Agda} に崩壊するという等式を与える。`pre`{.Agda} が選ぶ添字も `x`{.Agda} に崩壊するので、`col-inj`{.Agda} が二つの添字を同一視し、`up-toDom`{.Agda} が `y`{.Agda} へ戻る。
<!--/-->

```agda
        only : (x : S) (mx : SourceMem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x mx
        only x mx y hy = sym (up-toDom y my)
          ∙ cong up (col-inj (toDom y my) (pre x mx .fst) (sym (f .snd) ∙ sym (pre x mx .snd)))
```

<!--en-->
The first projection of `f`{.Agda} is the membership proof `my`{.Agda}. It is the evidence needed to form the recovered index and to apply the round-trip lemma, and it is not the index itself.
<!--zh-->
`f`{.Agda} 的第一投影是成员关系证明 `my`{.Agda}。它是形成恢复出的指标并应用往返引理所需的证据，而不是指标本身。
<!--ja-->
`f`{.Agda} の第一射影は帰属の証明 `my`{.Agda} である。それは復元された添字を作り、往復の補題を適用するのに必要な証拠であり、添字そのものではない。
<!--/-->

```agda
          where
          f = colTable-pair y x (transport (at y x) hy)
          my = f .fst
```

<!--en-->
**Construction** (`M`{.Agda}) These data form a `DefinableMap`{.Agda} from `X`{.Agda} to `Y`{.Agda}: a function of the metatheory together with a formula that defines it. The fields give the source and target, the function `fn`{.Agda}, the codomain proof `bound`{.Agda} and the formula `graph`{.Agda}.
<!--zh-->
**构造** (`M`{.Agda}) 这些数据构成从 `X`{.Agda} 到 `Y`{.Agda} 的 `DefinableMap`{.Agda}：一个元理论中的函数，连同定义它的公式。字段依次给出源和目标、函数 `fn`{.Agda}、陪域证明 `bound`{.Agda} 与公式 `graph`{.Agda}。
<!--ja-->
**構成** (`M`{.Agda}) これらのデータは `X`{.Agda} から `Y`{.Agda} への `DefinableMap`{.Agda} をなす。メタ理論の関数と、それを定義する論理式の組である。フィールドは、源と目標、関数 `fn`{.Agda}、余域の証明 `bound`{.Agda}、論理式 `graph`{.Agda} を与える。
<!--/-->

```agda
        M : DefinableMap
        M = record
          { dom = X ; cod = Y ; fn = fn ; into = bound ; graph = graph
```

<!--en-->
The field `defines`{.Agda} says that the formula holds of the output and the input. It starts from the canonical entry `colTable-in`{.Agda} for the chosen preimage, substitutes the equation `pre x mx .snd`{.Agda} in the second coordinate, and then uses `at`{.Agda} backwards to turn the resulting table membership into satisfaction.
<!--zh-->
字段 `defines`{.Agda} 说公式对输出与输入成立。它从所选原像的典范条目 `colTable-in`{.Agda} 出发，在第二个坐标上代入等式 `pre x mx .snd`{.Agda}，再反向使用 `at`{.Agda}，把得到的表成员关系变成满足关系。
<!--ja-->
フィールド `defines`{.Agda} は、論理式が出力と入力について成り立つことを述べる。選ばれた原像の正準な項目 `colTable-in`{.Agda} から出発し、第二座標に等式 `pre x mx .snd`{.Agda} を代入し、得られた表への帰属を `at`{.Agda} を逆向きに使って充足に変える。
<!--/-->

```agda
          ; defines = λ x mx → transport (sym (at (fn x mx) x))
              (subst (λ w → pr (↪ (pre x mx .fst)) w ∈ᵗ colTable .fst)
                (pre x mx .snd)
                (colTable-in (pre x mx .fst)))
```

<!--en-->
The field `only`{.Agda} is the uniqueness proved above.
<!--zh-->
字段 `only`{.Agda} 就是上面证明的唯一性。
<!--ja-->
フィールド `only`{.Agda} は上で証明した一意性である。
<!--/-->

```agda
          ; only = only }
```

<!--en-->
**Lemma** (`inj`{.Agda}) The inverse is injective: if `fn x mx`{.Agda} and `fn x' mx'`{.Agda} have equal underlying sets, then the embedded members `↪ b`{.Agda} and `↪ b'`{.Agda} of their chosen preimages agree, so `Dom≡`{.Agda} gives `b ≡ b'`{.Agda}. Applying `col`{.Agda} and composing with the two equations stored by `pre`{.Agda} gives `x .fst ≡ x' .fst`{.Agda}.
<!--zh-->
**引理** (`inj`{.Agda}) 逆映射是单射：若 `fn x mx`{.Agda} 与 `fn x' mx'`{.Agda} 的底层集合相等，则它们所选原像的嵌入成员 `↪ b`{.Agda} 与 `↪ b'`{.Agda} 一致，于是 `Dom≡`{.Agda} 给出 `b ≡ b'`{.Agda}。作用 `col`{.Agda}，再与 `pre`{.Agda} 所存的两个等式复合，得到 `x .fst ≡ x' .fst`{.Agda}。
<!--ja-->
**補題** (`inj`{.Agda}) 逆写像は単射である。`fn x mx`{.Agda} と `fn x' mx'`{.Agda} の基礎となる集合が等しければ、選ばれた原像の埋め込まれた要素 `↪ b`{.Agda} と `↪ b'`{.Agda} が一致し、`Dom≡`{.Agda} が `b ≡ b'`{.Agda} を与える。`col`{.Agda} を適用し、`pre`{.Agda} が保存する二つの等式と合成すると、`x .fst ≡ x' .fst`{.Agda} が得られる。
<!--/-->

```agda
        inj : (x : S) (mx : SourceMem x) (x' : S) (mx' : SourceMem x')
            → (fn x mx) .fst ≡ (fn x' mx') .fst → x .fst ≡ x' .fst
        inj x mx x' mx' e = sym (pre x mx .snd) ∙ cong col (Dom≡ e) ∙ pre x' mx' .snd
```

<!--en-->
**Construction** (`injL`{.Agda}) The construction of a coded injection from a definable one, `DefinableInj.injL`{.Agda}, packages `M`{.Agda} and `inj`{.Agda} as `InjL X Y`{.Agda}, the sheaf existential of a coded injection. Its scope is exactly the supplied data: every member of `X`{.Agda} has a chosen collapse preimage, and the represented member lies in `Y`{.Agda}. No inverse is claimed on all of `otL`{.Agda}. The general construction collects the graph of the definable map by replacement, so it rests on null resizing in the same way as `OT`{.Agda} and `CT`{.Agda}.
<!--zh-->
**构造** (`injL`{.Agda}) 由可定义单射构造编码单射的 `DefinableInj.injL`{.Agda}，把 `M`{.Agda} 与 `inj`{.Agda} 打包为 `InjL X Y`{.Agda}，即编码单射的层化存在量化。它的适用范围恰是所给的数据：`X`{.Agda} 的每个成员都有选定的塌缩原像，且所表示的成员落在 `Y`{.Agda} 中。这里不声称在整个 `otL`{.Agda} 上有逆映射。这个一般构造用替换收集可定义映射的图，所以它与 `OT`{.Agda} 和 `CT`{.Agda} 一样依赖零化命题降级。
<!--ja-->
**構成** (`injL`{.Agda}) 定義可能な単射から符号化された単射を作る構成 `DefinableInj.injL`{.Agda} は、`M`{.Agda} と `inj`{.Agda} を `InjL X Y`{.Agda}、すなわち符号化された単射の層化存在量化としてまとめる。その適用範囲は与えられたデータそのものである。`X`{.Agda} のすべての要素に選ばれた崩壊の原像があり、表される要素が `Y`{.Agda} にある。`otL`{.Agda} 全体での逆写像は主張されない。この一般的な構成は定義可能な写像のグラフを置換で集めるので、`OT`{.Agda} や `CT`{.Agda} と同じように零化命題リサイズに依拠する。
<!--/-->

```agda
        injL : InjL X Y
        injL = DefinableInj.injL M inj
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The chapter collapsed a relation coded in `L` and put the collapse inside `L`. The module `Collapse`{.Agda} turned the relation into the small relation `_≺_`{.Agda} on the presentation `Dom`{.Agda}, collapsed it by `col`{.Agda}, and made each collapse value a constructible set `colʟ`{.Agda}. The formula `colFo`{.Agda} described the collapse through correct tables. The lemma `correct-val`{.Agda} showed that a correct table agrees with `col`{.Agda}, and `approx`{.Agda} showed that correct tables exist, with `byCasesˢ`{.Agda} deciding the only case distinction. Replacement then collected the values into the order type `otL`{.Agda} and the ordered pairs into the graph `colTable`{.Agda}. Under trichotomy, `code`{.Agda} made `colTable`{.Agda} a coded injection of `D`{.Agda} into `otL`{.Agda}, and `injL`{.Agda} returned an injection from a set of collapse values back into the domain. Thus the order type of a relation coded in `L` is itself a constructible set, and the passage from the domain to it and back is internal to `L`.
<!--zh-->
## 小结

本章塌缩了在 `L` 中编码的关系，并把塌缩放进 `L` 内部。模块 `Collapse`{.Agda} 把关系变成呈现 `Dom`{.Agda} 上的小关系 `_≺_`{.Agda}，用 `col`{.Agda} 塌缩它，并使每个塌缩值成为可构造集合 `colʟ`{.Agda}。公式 `colFo`{.Agda} 通过正确表描述塌缩。引理 `correct-val`{.Agda} 表明正确表与 `col`{.Agda} 一致，`approx`{.Agda} 表明正确表存在，其中唯一的情形区分由 `byCasesˢ`{.Agda} 判定。随后替换把取值收集为序型 `otL`{.Agda}，把有序对收集为图 `colTable`{.Agda}。在三分律之下，`code`{.Agda} 使 `colTable`{.Agda} 成为 `D`{.Agda} 到 `otL`{.Agda} 的编码单射，`injL`{.Agda} 则交回从塌缩值的集合回到论域的单射。因此，在 `L` 中编码的关系的序型本身就是可构造集合，从论域到它并返回的过程在 `L` 内部完成。
<!--ja-->
## まとめ

本章は `L` で符号化された関係を崩壊させ、その崩壊を `L` の内部に置いた。モジュール `Collapse`{.Agda} は関係を提示 `Dom`{.Agda} の上の小さな関係 `_≺_`{.Agda} にし、`col`{.Agda} で崩壊させ、各崩壊値を構成可能集合 `colʟ`{.Agda} にした。論理式 `colFo`{.Agda} は崩壊を正しい表を通して記述した。補題 `correct-val`{.Agda} は正しい表が `col`{.Agda} と一致することを示し、`approx`{.Agda} は正しい表が存在することを示した。そこでの唯一の場合分けは `byCasesˢ`{.Agda} が判定した。そのあと置換が値を順序型 `otL`{.Agda} に、順序対をグラフ `colTable`{.Agda} に集めた。三分律のもとで、`code`{.Agda} は `colTable`{.Agda} を `D`{.Agda} から `otL`{.Agda} への符号化された単射にし、`injL`{.Agda} は崩壊値の集合から論域へ戻る単射を返した。したがって、`L` で符号化された関係の順序型はそれ自身が構成可能集合であり、論域からそこへ、またそこから戻る道筋は `L` の内部にある。
<!--/-->


