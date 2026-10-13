```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The order on the limit stage, said inside
<!--zh-->
# 极限层上的序，在内部说出
<!--ja-->
# 極限段階上の順序を内部で述べる
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
The preceding chapters gave the limit stage `Lset ω`{.Agda} the well-order `limitOrder`{.Agda}. It compares two elements first by the finite stage at which each first appears, and compares elements that appear at the same stage by their earliest disagreement there. That order is a relation on a type, outside the constructible universe. This chapter says it inside. It describes the order by a formula of the language of sets (`LimitOrdAt`{.Agda}), proves that the formula holds of two elements exactly when the first precedes the second, and realizes the order as a set of the constructible universe (`codeOrder`{.Agda}) whose elements are the ordered pairs of related elements. The construction takes place in the module `Described`{.Agda}, whose parameters are a formula for the order of the finite stages and the two directions of its correctness. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
前面的章节在极限层 `Lset ω`{.Agda} 上给出了良序 `limitOrder`{.Agda}。它先按两个元素各自首次出现的有限层比较，对在同一[层]{.term-ref #stage}出现的元素，再按它们在该[层]{.term-ref #stage}上的最早分歧比较。这条序是类型上的关系，位于可构造宇宙之外。本章把它在内部说出来：用集合论语言的公式描述这条序 (`LimitOrdAt`{.Agda})，证明该公式对两个元素成立，当且仅当前者先于后者，并把这条序实现为可构造宇宙中的集合 (`codeOrder`{.Agda})，其元素恰是相关元素的有序对。该构造在模块 `Described`{.Agda} 中进行，其参数是描述有限层之序的公式及其两个方向的正确性。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
これまでの章は、極限段階 `Lset ω`{.Agda} に整列順序 `limitOrder`{.Agda} を与えた。この順序は、二つの要素をまずそれぞれが最初に現れる有限段階で比べ、同じ段階に現れる要素は、その段階での最初の相違で比べる。この順序は型の上の関係であり、構成可能宇宙の外にある。本章はそれを内部で述べる。集合論の言語の論理式でこの順序を記述し (`LimitOrdAt`{.Agda})、その論理式が二つの要素について成り立つことと、一つ目の要素が二つ目の要素に先行することが同値であると示し、この順序を構成可能宇宙の集合 (`codeOrder`{.Agda}) として実現する。その要素は、関係にある要素の順序対である。この構成はモジュール `Described`{.Agda} の中で行われ、その引数は有限段階の順序を表す論理式と、その正しさの二つの方向である。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.LimitStageOrder {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; null∥∥♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; module Connectives; recΩ; absurd♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; ¬̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; member )
open import V.Constructions {ℓ} Ω♯r using ( #_; ω; ω→ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #mono; #-inj′ )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; numeral-ord; #∈ω; ∈#-elim; #∈#-elim; ω-ord )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮̃ʟ; isL; isL-trans; Lset; Lset→isL; _⊨̃_ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Recursion {ℓ} ds Ω♯r using ( smallDom )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate; prAtL; prAtL-adequate; prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sh2; numL )
open import L.Coding.HierarchySequence {ℓ} ds Ω♯r using ( LsetGraphAt )
open import L.Hierarchy {ℓ} ds Ω♯r using ( Lset-only; Lset-defines )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r
  using ( Limit; IsFirstStage; firstStageExists; ≺-at; limitOrder
        ; before; precedes; Agrees; Witness; finiteStage )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using () renaming ( ≺ₚ to limit≺ₚ )
open import L.Choice.NameComparison {ℓ} ds Ω♯r using ( module Adequacy )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

<!--en-->
## The order to be described

Two elements `u` and `v` of `Limit`{.Agda}, the type of the elements of `Lset ω`{.Agda}, are related by `u ≺ˡ v`{.Agda}, the strict relation of `limitOrder`{.Agda}, when their first-appearance stages `ku` and `kv`, the indices of the first finite stages in which they appear, satisfy `ku < kv`{.Agda}, or are equal and `before ku`{.Agda} puts `u` ahead of `v`. To use this order inside the constructible universe we need a set `R` of that universe such that the ordered pair of `u` and `v` belongs to `R` exactly when `u ≺ˡ v`{.Agda}. Two ingredients produce it. A formula of the language of sets, read in the constructible universe, expresses the relation. Separation then cuts out of a set containing all pairs of limit-stage elements those pairs that satisfy the formula. The part of the formula that compares two elements of one finite stage is a parameter. This section fixes the setting in which formulas are read.

Formulas are interpreted over the carrier `S`{.Agda} of the constructible universe, whose elements are sets of the hierarchy paired with a proof that they are constructible. For two elements, `x ∈ˢ y`{.Agda} is the truth value that `x` belongs to `y`. For sets of the hierarchy, `x ∈ᵗ y`{.Agda} is the type underlying their membership. The opened module `Connectives`{.Agda} supplies the connectives of null propositions, of which the separation property below uses conjunction.
<!--zh-->
## 待描述的序

`Limit`{.Agda} 是 `Lset ω`{.Agda} 的全部元素的类型。它的两个元素 `u` 与 `v` 由 `limitOrder`{.Agda} 的严格关系 `u ≺ˡ v`{.Agda} 联系起来，当它们的首现层 `ku` 与 `kv` (即各自首次出现的有限层的指标) 满足 `ku < kv`{.Agda}，或者两个首现层相等且 `before ku`{.Agda} 把 `u` 排在 `v` 之前时。要在可构造宇宙内部使用这条序，需要该宇宙中的一个集合 `R`，使得 `u` 与 `v` 的有序对属于 `R`，当且仅当 `u ≺ˡ v`{.Agda}。有两个要素可以产生它。第一，集合论语言的一条公式，在可构造宇宙中解释，表达这个关系。第二，分离从一个包含极限层元素所有有序对的集合中，截出满足该公式的那些有序对。公式中比较同一有限层两个元素的部分是参数。本节固定读公式时所处的环境。

公式在可构造宇宙的载体 `S`{.Agda} 上解释，它的元素是[层级]{.term-ref #hierarchy}中的集合，并附带它们可构造的证明。对两个元素，`x ∈ˢ y`{.Agda} 是「`x` 属于 `y`」这一真值。对[层级]{.term-ref #hierarchy}中的集合，`x ∈ᵗ y`{.Agda} 是它们的成员关系所对应的底层类型。打开的模块 `Connectives`{.Agda} 提供零化命题的联结词，下面的分离性质用到其中的合取。
<!--ja-->
## 記述すべき順序

`limitOrder`{.Agda} の狭義の関係は、`Limit`{.Agda} は `Lset ω`{.Agda} の全要素の型である。その二つの要素 `u` と `v` は、水準 `ku` と `kv` (それぞれが最初に現れる有限段階の添字) が `ku < kv`{.Agda} を満たすか、等しくて `before ku`{.Agda} が `u` を `v` の前に置くとき、`limitOrder`{.Agda} の狭義の関係 `u ≺ˡ v`{.Agda} で結ばれる。この順序を構成可能宇宙の内部で使うには、その宇宙の集合 `R` で、`u` と `v` の順序対が `R` に属することと `u ≺ˡ v`{.Agda} が同値になるものが要る。それは二つの要素から作られる。一つは、集合論の言語の論理式であり、構成可能宇宙で解釈されて、この関係を表す。もう一つは分出であり、極限段階の要素のすべての順序対を含む集合から、その論理式を満たす対を切り出す。論理式のうち、一つの有限段階の二つの要素を比べる部分は引数である。この節では、論理式を読む設定を固定する。

論理式は構成可能宇宙の台 `S`{.Agda} の上で解釈される。その要素は、階層の集合と、それが構成可能であることの証明の組である。二つの要素について、`x ∈ˢ y`{.Agda} は「`x` が `y` に属する」という真理値である。階層の集合については、`x ∈ᵗ y`{.Agda} がその所属の基礎型である。開いたモジュール `Connectives`{.Agda} は零化命題の結合子を与え、下の分出の性質はそのうちの論理積を使う。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
First-appearance stages are natural numbers, and two first-appearance stages are compared with the strict order `_<_`{.Agda}. Its trichotomy `_≟_`{.Agda} decides, for any two numbers, which of the three cases holds. The qualified import names the three cases `NatOrder.lt`, `NatOrder.eq` and `NatOrder.gt`.
<!--zh-->
首现层是自然数，两个首现层用严格序 `_<_`{.Agda} 比较。它的三分律 `_≟_`{.Agda} 对任意两个数判定三种情形中的哪一种成立。带限定名的导入把这三种情形命名为 `NatOrder.lt`、`NatOrder.eq` 与 `NatOrder.gt`。
<!--ja-->
水準は自然数であり、二つの水準は狭義の順序 `_<_`{.Agda} で比べる。その三分律 `_≟_`{.Agda} は、任意の二つの数について三つの場合のどれが成り立つかを判定する。修飾名つきのインポートは、この三つの場合を `NatOrder.lt`、`NatOrder.eq`、`NatOrder.gt` と名づける。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using ( _<_; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
```

<!--en-->
The satisfaction relation of the constructible universe is the shared one, imported from `L.Constructible`{.Agda}. It restricts the structure `𝒮̃ᵥ`{.Agda} of the hierarchy to the class `isL`{.Agda}, which is closed under membership, and we write `γ ⊨̃ φ`{.Agda} for the truth value that the environment `γ` satisfies the formula `φ`. An atomic membership between two entries of `γ` holds when their underlying sets, the first projections, belong to one another in the hierarchy. Conjunction, implication, negation and the bounded and unbounded universal quantifiers are read as pairs and functions. Disjunction and existence are each a [sheaf existential]{.term-ref #sheaf-existential}: a witness enters through `∣_∣♯`{.Agda}, and a sheaf existential is eliminated only into a [null proposition]{.term-ref #null-proposition}, by `rec♯`{.Agda}.
<!--zh-->
可构造宇宙的满足关系是共用的那个，从 `L.Constructible`{.Agda} 导入。它把[层级]{.term-ref #hierarchy}的结构 `𝒮̃ᵥ`{.Agda} 限制到类 `isL`{.Agda} 上，而这个类对成员关系封闭。我们用 `γ ⊨̃ φ`{.Agda} 表示环境 `γ` 满足公式 `φ` 这一真值。`γ` 的两项之间的原子成员关系成立，当且仅当它们的[底层]{.gloss}集合，即第一投影，在[层级]{.term-ref #hierarchy}中互相属于。合取、蕴涵、否定以及有界与无界的全称量词，都读作序对与函数。析取与存在是[层化存在量化]{.term-ref #sheaf-existential}：见证经 `∣_∣♯`{.Agda} 进入，而层化存在量化只能由 `rec♯`{.Agda} 消去到[零化命题]{.term-ref #null-proposition}中。
<!--ja-->
構成可能宇宙の充足関係は共有のものであり、`L.Constructible`{.Agda} から取り込む。それは階層の構造 `𝒮̃ᵥ`{.Agda} をクラス `isL`{.Agda} に制限したものであり、このクラスは所属について閉じている。環境 `γ` が論理式 `φ` を満たすという真理値を `γ ⊨̃ φ`{.Agda} と書く。`γ` の二つの項目の間の原子的な所属が成り立つのは、それらの基礎集合、すなわち第一射影が階層の中で互いに属するときである。論理積、含意、否定、有界および無界の全称量化子は、対と関数として読まれる。論理和と存在は[層化存在量化]{.term-ref #sheaf-existential}であり、証人は `∣_∣♯`{.Agda} で入り、層化存在量化は `rec♯`{.Agda} によって[零化命題]{.term-ref #null-proposition}へのみ除去される。
<!--/-->

<!--en-->
From now on `u ≺ˡ v`{.Agda} abbreviates the strict relation of `limitOrder`{.Agda}. Being a sheaf existential over the first-appearance stages of `u` and `v` and the two cases for them, it is a null proposition.
<!--zh-->
此后 `u ≺ˡ v`{.Agda} 缩写 `limitOrder`{.Agda} 的严格关系。它是对 `u` 与 `v` 的首现层及其两种情形的层化存在量化，因而是零化命题。
<!--ja-->
以後、`u ≺ˡ v`{.Agda} は `limitOrder`{.Agda} の狭義の関係を表す。それは `u` と `v` の水準と二つの場合についての層化存在量化であり、したがって零化命題である。
<!--/-->

```agda
open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )
```

<!--en-->
Since `u ≺ˡ v`{.Agda} is a null proposition, a sheaf existential can be eliminated into it. The helper `recL`{.Agda} specializes `rec♯`{.Agda} to this target: from a function `f` that proves `a ≺ˡ b` from a witness of type `X`, and from `t : ∥ X ∥♯[ ℓ ]`, it returns `a ≺ˡ b`. All later arguments that extract witnesses from satisfied disjunctions and existentials end in a statement about the order, and use `recL`{.Agda} in this way.
<!--zh-->
由于 `u ≺ˡ v`{.Agda} 是零化命题，层化存在量化可以消去到它里面。辅助函数 `recL`{.Agda} 把 `rec♯`{.Agda} 特化到这个目标：给定由类型 `X` 的见证证明 `a ≺ˡ b` 的函数 `f`，以及 `t : ∥ X ∥♯[ ℓ ]`，它返回 `a ≺ˡ b`。后文所有从已满足的析取与存在中取出见证的论证，都以关于这条序的命题结束，并这样使用 `recL`{.Agda}。
<!--ja-->
`u ≺ˡ v`{.Agda} は零化命題なので、層化存在量化をそこへ除去できる。補助関数 `recL`{.Agda} は `rec♯`{.Agda} をこの終域に特化したものである。型 `X` の証人から `a ≺ˡ b` を示す関数 `f` と `t : ∥ X ∥♯[ ℓ ]` が与えられると、`a ≺ˡ b` を返す。以後、満たされた論理和や存在から証人を取り出す議論はすべて、この順序についての主張で終わり、このように `recL`{.Agda} を使う。
<!--/-->

```agda
private

  recL : ∀ {ℓx} {X : Type ℓx} (a b : Limit) → (X → a ≺ˡ b) → ∥ X ∥♯[ ℓ ] → a ≺ˡ b
  recL a b f t = rec♯ (limit≺ₚ a b) (null∥∥♯ _) f t
```

<!--en-->
## Entries of an environment

An environment for a formula over `S`{.Agda} is a vector of elements of `S`{.Agda}, so every object that a formula talks about must first be packaged as an element of `S`{.Agda}. The arguments below put four kinds of objects into environments: numerals, members of an element, ordered pairs, and finite stages. Each is packaged once, together with a projection equation, written with the suffix `-fst`, that states what the underlying set is. The definitions are opaque. Outside the opaque block only the equations are visible, so every later proof passes through them and never depends on how the packaging is built.

**Construction** (`numS`{.Agda} `numS-fst`{.Agda})

- `numS`{.Agda} sends `k` to the numeral `# k`{.Agda} as an element of `S`{.Agda}; it is constructible by `numL`{.Agda}.
- `numS-fst`{.Agda} says that the underlying set of `numS k`{.Agda} is `# k`{.Agda}.
<!--zh-->
## 环境的项

关于 `S`{.Agda} 的公式所用的环境是 `S`{.Agda} 的元素组成的向量，所以公式谈论的每个对象都必须先打包成 `S`{.Agda} 的元素。下面的论证要把四类对象放入环境：数码、元素的成员、有序对以及有限层。每一类只打包一次，并配一条以 `-fst` 为后缀的投影等式，说明[底层]{.gloss}集合是什么。这些定义是不透明的：在不透明块的外面只有这些等式可见，所以后文每个证明都经由它们，而不依赖打包的构造方式。

**构造** (`numS`{.Agda} `numS-fst`{.Agda})

- `numS`{.Agda} 把 `k` 送到作为 `S`{.Agda} 的元素的数码 `# k`{.Agda}；它由 `numL`{.Agda} 知是可构造的。
- `numS-fst`{.Agda} 说 `numS k`{.Agda} 的[底层]{.gloss}集合是 `# k`{.Agda}。
<!--ja-->
## 環境の項目

`S`{.Agda} の上の論理式の環境は `S`{.Agda} の要素のベクトルなので、論理式が語る対象はどれも、まず `S`{.Agda} の要素として包まなければならない。以下の議論は、数項、要素の元、順序対、有限段階の四種類の対象を環境に入れる。それぞれを一度だけ包み、基礎集合が何であるかを述べる、接尾辞 `-fst` を持つ射影の等式を添える。定義は不透明であり、不透明ブロックの外では等式だけが見えるので、以後の証明はすべてそれらを通り、包み方の構成には依存しない。

**構成** (`numS`{.Agda} `numS-fst`{.Agda})

- `numS`{.Agda} は `k` を `S`{.Agda} の要素としての数項 `# k`{.Agda} に送り、`numL`{.Agda} により構成可能である。
- `numS-fst`{.Agda} は、`numS k`{.Agda} の基礎集合が `# k`{.Agda} であることを述べる。
<!--/-->

```agda
opaque
  numS : ℕ → S
  numS k = # k , numL k

  numS-fst : (k : ℕ) → (numS k) .fst ≡ # k
  numS-fst k = refl
```

<!--en-->
**Construction** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} takes an element `A` of `S`{.Agda}, a set `z` of the hierarchy and a proof `h` that `z` belongs to the underlying set of `A`, and returns `z` as an element of `S`{.Agda}. Its constructibility is inherited from `A` by `isL-trans`{.Agda}.
- `memS-fst`{.Agda} says that the underlying set of `memS A z h`{.Agda} is `z`.
<!--zh-->
**构造** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} 取 `S`{.Agda} 的元素 `A`、[层级]{.term-ref #hierarchy}中的集合 `z`，以及 `z` 属于 `A` 的[底层]{.gloss}集合的证明 `h`，把 `z` 作为 `S`{.Agda} 的元素返回。它的可构造性由 `isL-trans`{.Agda} 从 `A` 继承。
- `memS-fst`{.Agda} 说 `memS A z h`{.Agda} 的[底层]{.gloss}集合是 `z`。
<!--ja-->
**構成** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} は `S`{.Agda} の要素 `A`、階層の集合 `z`、`z` が `A` の基礎集合に属するという証明 `h` を取り、`z` を `S`{.Agda} の要素として返す。構成可能性は `isL-trans`{.Agda} により `A` から受け継ぐ。
- `memS-fst`{.Agda} は、`memS A z h`{.Agda} の基礎集合が `z` であることを述べる。
<!--/-->

```agda
  memS : (A : S) (z : V♯) → z ∈ᵗ A .fst → S
  memS A z h = z , isL-trans h (A .snd)

  memS-fst : (A : S) (z : V♯) (h : z ∈ᵗ A .fst) → (memS A z h) .fst ≡ z
  memS-fst A z h = refl
```

<!--en-->
**Construction** (`prS`{.Agda} `prS-fst`{.Agda})

- `prS`{.Agda} is the ordered pair of two elements of `S`{.Agda}, built inside the constructible universe by `prʟ`{.Agda}.
- `prS-fst`{.Agda} says that the underlying set of `prS a b`{.Agda} is the ordered pair `pr (a .fst) (b .fst)`{.Agda} of the hierarchy.
<!--zh-->
**构造** (`prS`{.Agda} `prS-fst`{.Agda})

- `prS`{.Agda} 是 `S`{.Agda} 的两个元素的有序对，由 `prʟ`{.Agda} 在可构造宇宙内部构造。
- `prS-fst`{.Agda} 说 `prS a b`{.Agda} 的[底层]{.gloss}集合是[层级]{.term-ref #hierarchy}中的有序对 `pr (a .fst) (b .fst)`{.Agda}。
<!--ja-->
**構成** (`prS`{.Agda} `prS-fst`{.Agda})

- `prS`{.Agda} は `S`{.Agda} の二つの要素の順序対であり、構成可能宇宙の内部で `prʟ`{.Agda} により作られる。
- `prS-fst`{.Agda} は、`prS a b`{.Agda} の基礎集合が階層の順序対 `pr (a .fst) (b .fst)`{.Agda} であることを述べる。
<!--/-->

```agda
  prS : S → S → S
  prS a b = prʟ a b

  prS-fst : (a b : S) → (prS a b) .fst ≡ pr (a .fst) (b .fst)
  prS-fst a b = prʟ-fst a b
```

<!--en-->
**Construction** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} sends `k` to the finite stage `Lset (# k)`{.Agda} as an element of `S`{.Agda}, packaged by `LsetS`{.Agda} with the proof `numeral-ord k`{.Agda} that `# k`{.Agda} is an ordinal.
- `towerS-fst`{.Agda} says that the underlying set of `towerS k`{.Agda} is `Lset (# k)`{.Agda}.
<!--zh-->
**构造** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} 把 `k` 送到作为 `S`{.Agda} 的元素的有限层 `Lset (# k)`{.Agda}，由 `LsetS`{.Agda} 连同 `# k`{.Agda} 是序数的证明 `numeral-ord k`{.Agda} 打包而成。
- `towerS-fst`{.Agda} 说 `towerS k`{.Agda} 的[底层]{.gloss}集合是 `Lset (# k)`{.Agda}。
<!--ja-->
**構成** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} は `k` を `S`{.Agda} の要素としての有限段階 `Lset (# k)`{.Agda} に送り、`LsetS`{.Agda} が `# k`{.Agda} が順序数である証明 `numeral-ord k`{.Agda} とともに包んだものである。
- `towerS-fst`{.Agda} は、`towerS k`{.Agda} の基礎集合が `Lset (# k)`{.Agda} であることを述べる。
<!--/-->

```agda
  towerS : ℕ → S
  towerS k = LsetS (# k) (numeral-ord k)

  towerS-fst : (k : ℕ) → (towerS k) .fst ≡ Lset (# k)
  towerS-fst k = refl
```

<!--en-->
The formula `LsetGraphAt`{.Agda} describes the stages of the hierarchy: in an environment, `LsetGraphAt w b`{.Agda} says that the entry at position `w` is the stage indexed by the entry at position `b`. The next lemma shows that `towerS j`{.Agda} is such an entry.

**Lemma** (`towerGraph`{.Agda}) Let `δ` be an environment and `i` a position whose entry has underlying set `# j`{.Agda}. Then, in the environment that puts `towerS j`{.Agda} in front of `δ`, the formula `LsetGraphAt zero (suc i)`{.Agda} holds: the new entry, at position `zero`{.Agda}, is the stage indexed by the old entry at `i`, which has moved to position `suc i`{.Agda}.
<!--zh-->
公式 `LsetGraphAt`{.Agda} 描述[层级]{.term-ref #hierarchy}的各[层]{.term-ref #stage}：在环境中，`LsetGraphAt w b`{.Agda} 说位置 `w` 处的项是以位置 `b` 处的项为索引的[层]{.term-ref #stage}。下面的引理说明 `towerS j`{.Agda} 正是这样的项。

**引理** (`towerGraph`{.Agda}) 设 `δ` 是环境，`i` 是一个位置，其处的项的[底层]{.gloss}集合是 `# j`{.Agda}。则在把 `towerS j`{.Agda} 放在 `δ` 前面所得的环境中，公式 `LsetGraphAt zero (suc i)`{.Agda} 成立：位置 `zero`{.Agda} 处的新项，是以原来 `i` 处的项为索引的[层]{.term-ref #stage}，而那一项已移到位置 `suc i`{.Agda}。
<!--ja-->
論理式 `LsetGraphAt`{.Agda} は階層の各段階を記述する。環境の中で、`LsetGraphAt w b`{.Agda} は、位置 `w` の項目が位置 `b` の項目を添字とする段階であることを述べる。次の補題は、`towerS j`{.Agda} がそのような項目であることを示す。

**補題** (`towerGraph`{.Agda}) `δ` を環境、`i` をその基礎集合が `# j`{.Agda} である項目の位置とする。このとき、`towerS j`{.Agda} を `δ` の前に置いた環境で、論理式 `LsetGraphAt zero (suc i)`{.Agda} が成り立つ。位置 `zero`{.Agda} の新しい項目は、元の `i` の項目を添字とする段階であり、その項目は位置 `suc i`{.Agda} に移っている。
<!--/-->

```agda
towerGraph : ∀ {n} (j : ℕ) (δ : Vec S n) (i : Fin n) → (lookup i δ) .fst ≡ # j
           → ⟨ (towerS j ∷ δ) ⊨̃ LsetGraphAt zero (suc i) ⟩♯
```

<!--en-->
**Proof** The lemma `Lset-defines`{.Agda} says that a value which is the stage at an ordinal index satisfies the tower graph, so it remains to supply its two premises. The index must be an ordinal, which is `numeral-ord j`{.Agda} transported along the equation `q` that identifies the entry at `i` with `# j`{.Agda}. The value must equal the stage at that index, which is `towerS-fst j`{.Agda} followed by `Lset`{.Agda} applied to the reversed `q`.
<!--zh-->
**证明** 引理 `Lset-defines`{.Agda} 说，作为序数索引处的[层]{.term-ref #stage}的取值满足塔的图，所以只需提供它的两个前提。索引必须是序数，这就是沿等式 `q` 搬运的 `numeral-ord j`{.Agda}，`q` 把 `i` 处的项与 `# j`{.Agda} 等同起来。取值必须等于该索引处的[层]{.term-ref #stage}，这就是 `towerS-fst j`{.Agda}，再接上对反向的 `q` 作用 `Lset`{.Agda}。
<!--ja-->
**証明** 補題 `Lset-defines`{.Agda} は、順序数の添字での段階である値が塔のグラフを満たすことを述べるので、その二つの前提を与えればよい。添字は順序数でなければならず、これは `i` の項目を `# j`{.Agda} と同一視する等式 `q` に沿って運んだ `numeral-ord j`{.Agda} である。値はその添字での段階に等しくなければならず、これは `towerS-fst j`{.Agda} に、逆向きの `q` に `Lset`{.Agda} を作用させたものを続けたものである。
<!--/-->

```agda
towerGraph j δ i q = Lset-defines zero (suc i) (towerS j ∷ δ)
  (subst IsOrd (sym q) (numeral-ord j))
  (towerS-fst j ∙ cong Lset (sym q))
```

<!--en-->
## The first-appearance stage of an element, said inside

The order of the limit stage compares two elements first by their first-appearance stages, so the first-appearance stage of an element, the index of the first finite stage in which it appears, is the first thing to be said inside. The relation `IsFirstStage a k`{.Agda} states this outside the universe, and a formula has to state it about entries of an environment. The formula `FirstStageAt b x`{.Agda} says that the entry at position `b` is the first-appearance stage of the entry at position `x`. Its correctness is proved for an element `a` of `Limit`{.Agda} whose first-appearance stage is `k`: the formula holds when `b` is `# k`{.Agda} and `x` is `a`, and whenever the formula holds with `x` equal to `a`, the entry at `b` is `# k`{.Agda}.

**Definition** (`FirstStageAt`{.Agda}) The formula `FirstStageAt b x`{.Agda} is a conjunction of three clauses. The first says that the entry at `b` belongs to `ω`, so that it is a numeral. The second says that some stage is indexed by that entry and has the entry at `x` as an element. The existential quantifier adds a new entry at position `zero`{.Agda}, which moves the old positions to `suc b` and `suc x`, and the new entry is required to satisfy `LsetGraphAt zero (suc b)`{.Agda}, that is, to be the stage indexed by `b`.
<!--zh-->
## 在内部说出元素的首现层

极限层的序先按首现层比较两个元素，所以首先要在内部说出元素的首现层，即它首次出现的有限层的层索引。关系 `IsFirstStage a k`{.Agda} 在宇宙之外陈述这一点，而公式必须就环境的项来陈述它。公式 `FirstStageAt b x`{.Agda} 说位置 `b` 处的项是位置 `x` 处的项的首现层。它的正确性是对 `Limit`{.Agda} 的元素 `a` 证明的，设其首现层为 `k`：当 `b` 是 `# k`{.Agda} 且 `x` 是 `a` 时公式成立；而只要公式在 `x` 等于 `a` 时成立，`b` 处的项就是 `# k`{.Agda}。

**定义** (`FirstStageAt`{.Agda}) 公式 `FirstStageAt b x`{.Agda} 是三个子句的合取。第一个子句说 `b` 处的项属于 `ω`，所以它是数码。第二个子句说有某个[层]{.term-ref #stage}以该项为索引，并以 `x` 处的项为元素。存在量词在位置 `zero`{.Agda} 加入一个新项，把旧位置移到 `suc b` 与 `suc x`，而新项被要求满足 `LsetGraphAt zero (suc b)`{.Agda}，也就是说它是以 `b` 为索引的[层]{.term-ref #stage}。
<!--ja-->
## 要素の水準を内部で述べる

極限段階の順序は二つの要素をまず水準で比べるので、最初に内部で述べるべきは要素の水準、すなわちそれが最初に現れる有限段階である。関係 `IsFirstStage a k`{.Agda} はこれを宇宙の外で述べ、論理式はこれを環境の項目について述べなければならない。論理式 `FirstStageAt b x`{.Agda} は、位置 `b` の項目が位置 `x` の項目の水準であることを述べる。その正しさは、水準が `k` である `Limit`{.Agda} の要素 `a` について証明される。`b` が `# k`{.Agda} で `x` が `a` のとき論理式は成り立ち、`x` が `a` に等しいときに論理式が成り立つなら、`b` の項目は `# k`{.Agda} である。

**定義** (`FirstStageAt`{.Agda}) 論理式 `FirstStageAt b x`{.Agda} は三つの節の論理積である。第一の節は、`b` の項目が `ω` に属し、したがって数項であることを述べる。第二の節は、その項目を添字とする段階があり、`x` の項目をその要素にもつことを述べる。存在量化子は位置 `zero`{.Agda} に新しい項目を加え、古い位置を `suc b` と `suc x` に移す。新しい項目は `LsetGraphAt zero (suc b)`{.Agda} を満たす、すなわち `b` を添字とする段階であることが要求される。
<!--/-->

```agda
FirstStageAt : ∀ {n} → Fin n → Fin n → Formula S n
FirstStageAt b x =
  (var b ∈̇ con ωʟ)
  ∧̇ ( ∃̇ ( LsetGraphAt zero (suc b) ∧̇ (var (suc x) ∈̇ var zero) )
```

<!--en-->
The third clause says that no smaller index suffices. The bounded quantifier runs over the elements `u` of the entry at `b`, which for the numeral `# k`{.Agda} are the smaller numerals. Under it a universal quantifier ranges over a candidate stage `c`. If `c` is the stage indexed by `u`, written `LsetGraphAt zero (suc zero)`{.Agda} because `u` sits one position behind `c`, then the entry at `x` is not an element of `c`. Two new entries have been added, so the position of `x` is `sh2 x`{.Agda}.
<!--zh-->
第三个子句说更小的索引都不够。有界量词遍历 `b` 处的项的元素 `u`；对数码 `# k`{.Agda}，这些元素就是更小的数码。在它之下，一个全称量词遍历候选的[层]{.term-ref #stage} `c`。如果 `c` 是以 `u` 为索引的[层]{.term-ref #stage}，写作 `LsetGraphAt zero (suc zero)`{.Agda}，这是因为 `u` 在 `c` 之后一个位置，那么 `x` 处的项就不是 `c` 的元素。此时已经加入了两个新项，所以 `x` 的位置是 `sh2 x`{.Agda}。
<!--ja-->
第三の節は、より小さい添字では足りないことを述べる。有界量化子は `b` の項目の要素 `u` を走り、数項 `# k`{.Agda} についてそれらはより小さい数項である。その下で、全称量化子が候補となる段階 `c` を走る。`c` が `u` を添字とする段階であるとき、これは `u` が `c` の一つ後ろの位置にあるので `LsetGraphAt zero (suc zero)`{.Agda} と書かれるが、`x` の項目は `c` の要素ではない。新しい項目が二つ加わっているので、`x` の位置は `sh2 x`{.Agda} である。
<!--/-->

```agda
    ∧̇ ∀̇∈ (var b) (∀̇ ( LsetGraphAt zero (suc zero)
                     ⇒̇ ¬̇ (var (sh2 x) ∈̇ var zero) )) )
```

<!--en-->
The module `FirstStage`{.Agda} fixes an element `a` of `Limit`{.Agda}, a numeral `k`, and a proof `lk` that `k` is the first-appearance stage of `a`. The proof has two components: `a` belongs to the stage `Lset (# k)`{.Agda}, and `a` belongs to no stage `Lset (# m)`{.Agda} with `m < k`.
<!--zh-->
模块 `FirstStage`{.Agda} 固定 `Limit`{.Agda} 的元素 `a`、数码 `k`，以及 `k` 是 `a` 的首现层的证明 `lk`。这个证明有两个分量：`a` 属于[层]{.term-ref #stage} `Lset (# k)`{.Agda}，并且对 `m < k`，`a` 不属于任何[层]{.term-ref #stage} `Lset (# m)`{.Agda}。
<!--ja-->
モジュール `FirstStage`{.Agda} は、`Limit`{.Agda} の要素 `a`、数項 `k`、および `k` が `a` の水準であるという証明 `lk` を固定する。証明は二つの成分をもつ。`a` は段階 `Lset (# k)`{.Agda} に属し、`m < k` であるどの段階 `Lset (# m)`{.Agda} にも `a` は属さない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FirstStage (a : Limit) (k : ℕ) (lk : IsFirstStage a k) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The two components of `lk` are used under their own names. The name `aIn`{.Agda} is the membership of `a` in `Lset (# k)`{.Agda}, and `aMin`{.Agda} turns a membership of `a` in a stage `Lset (# m)`{.Agda} with `m < k` into a contradiction.
<!--zh-->
`lk` 的两个分量以各自的名字使用。名字 `aIn`{.Agda} 是 `a` 属于 `Lset (# k)`{.Agda}，而 `aMin`{.Agda} 把 `a` 属于某个[层]{.term-ref #stage} `Lset (# m)`{.Agda} (其中 `m < k`) 化为矛盾。
<!--ja-->
`lk` の二つの成分は、それぞれの名前で使われる。名前 `aIn`{.Agda} は `a` が `Lset (# k)`{.Agda} に属することであり、`aMin`{.Agda} は、`a` が `m < k` である段階 `Lset (# m)`{.Agda} に属することを矛盾にする。
<!--/-->

```agda
  private
    aIn : a .fst ∈ᵗ Lset (# k)
    aIn = lk .fst

    aMin : (m : ℕ) → a .fst ∈ᵗ Lset (# m) → m < k → ⊥₀
    aMin m h hm = lk .snd m hm h
```

<!--en-->
Both correctness statements are proved at arbitrary positions `b` and `x` of an arbitrary environment `γ`.
<!--zh-->
两个正确性命题都在任意环境 `γ` 的任意位置 `b` 与 `x` 处证明。
<!--ja-->
二つの正しさの主張は、任意の環境 `γ` の任意の位置 `b` と `x` で証明される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (b x : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
In the proof that the formula yields the first-appearance stage, the existential clause supplies a witness: a stage `c` for which the graph formula holds at `b`, together with the membership of the entry at `x` in `c`. The private type `Body`{.Agda} names this pair of data before it is hidden under the sheaf existential.
<!--zh-->
在由公式推出首现层的证明中，存在子句提供一个见证：一个[层]{.term-ref #stage} `c`，图公式在 `b` 处对它成立，并且 `x` 处的项属于 `c`。私有类型 `Body`{.Agda} 在这对数据被藏进层化存在量化之前给它命名。
<!--ja-->
論理式から水準を導く証明では、存在の節が証人を与える。それは、グラフの論理式が `b` で成り立つ段階 `c` と、`x` の項目の `c` への所属の組である。私的な型 `Body`{.Agda} は、この二つのデータが層化存在量化の下に隠される前に、それに名前を与える。
<!--/-->

```agda
    private
      Body : S → Type (ℓ-suc ℓ)
      Body c = ⟨ (c ∷ γ) ⊨̃ LsetGraphAt zero (suc b) ⟩♯
             × ((lookup x γ) .fst ∈ᵗ c .fst)
```

<!--en-->
**Lemma** (`FirstStageAt-in`{.Agda}) If the entry at `b` is `# k`{.Agda} and the entry at `x` is `a`, then the environment `γ` satisfies `FirstStageAt b x`{.Agda}.
<!--zh-->
**引理** (`FirstStageAt-in`{.Agda}) 如果 `b` 处的项是 `# k`{.Agda}，`x` 处的项是 `a`，则环境 `γ` 满足 `FirstStageAt b x`{.Agda}。
<!--ja-->
**補題** (`FirstStageAt-in`{.Agda}) `b` の項目が `# k`{.Agda} で `x` の項目が `a` ならば、環境 `γ` は `FirstStageAt b x`{.Agda} を満たす。
<!--/-->

```agda
    FirstStageAt-in : (lookup b γ) .fst ≡ # k → (lookup x γ) .fst ≡ a .fst
               → ⟨ γ ⊨̃ FirstStageAt b x ⟩♯
```

<!--en-->
**Proof** Let `qb` and `qx` be the two equations. The formula is a conjunction of three clauses, so the proof is a triple of `hω`, `hex` and `hmin`, one for each clause.
<!--zh-->
**证明** 设 `qb` 与 `qx` 是这两条等式。公式是三个子句的合取，所以证明是由 `hω`、`hex`、`hmin` 组成的三元组，每个子句各一个。
<!--ja-->
**証明** `qb` と `qx` を二つの等式とする。論理式は三つの節の論理積なので、証明は各節に一つずつの `hω`、`hex`、`hmin` の三つ組である。
<!--/-->

```agda
    FirstStageAt-in qb qx = hω , (hex , hmin)
      where
```

<!--en-->
The first clause holds because every numeral belongs to `ω`, by `#∈ω`{.Agda}. The equation `qb` is used in the reverse direction to replace `# k`{.Agda} by the entry at `b`.
<!--zh-->
第一个子句成立，因为每个数码都属于 `ω`，这是 `#∈ω`{.Agda}。等式 `qb` 反向使用，把 `# k`{.Agda} 换成 `b` 处的项。
<!--ja-->
第一の節が成り立つのは、すべての数項が `ω` に属するからであり、これは `#∈ω`{.Agda} である。等式 `qb` を逆向きに使い、`# k`{.Agda} を `b` の項目に置き換える。
<!--/-->

```agda
      hω : (lookup b γ) .fst ∈ᵗ ω
      hω = subst (λ u → u ∈ᵗ ω) (sym qb) (#∈ω k)
```

<!--en-->
For the second clause the witness is the finite stage `towerS k`{.Agda}. The lemma `towerGraph`{.Agda} and the equation `qb` show that it is the stage indexed by the entry at `b`, so only its membership claim `hm` remains.
<!--zh-->
对第二个子句，见证取有限层 `towerS k`{.Agda}。引理 `towerGraph`{.Agda} 与等式 `qb` 说明它是以 `b` 处的项为索引的[层]{.term-ref #stage}，所以只剩下它的成员关系断言 `hm`。
<!--ja-->
第二の節の証人は有限段階 `towerS k`{.Agda} である。補題 `towerGraph`{.Agda} と等式 `qb` により、それが `b` の項目を添字とする段階であることが分かり、残るのは所属の主張 `hm` だけである。
<!--/-->

```agda
      hex : ⟨ γ ⊨̃ ∃̇ ( LsetGraphAt zero (suc b) ∧̇ (var (suc x) ∈̇ var zero) ) ⟩♯
      hex = ∣ towerS k , (towerGraph k γ b qb , hm) ∣♯
        where
```

<!--en-->
The entry at `x` is `a` by `qx`, and `aIn`{.Agda} puts `a` in `Lset (# k)`{.Agda}. The equation `towerS-fst k`{.Agda} identifies this stage with the underlying set of `towerS k`{.Agda}, which gives the required membership.
<!--zh-->
`x` 处的项由 `qx` 是 `a`，而 `aIn`{.Agda} 把 `a` 放入 `Lset (# k)`{.Agda}。等式 `towerS-fst k`{.Agda} 把这个[层]{.term-ref #stage}与 `towerS k`{.Agda} 的[底层]{.gloss}集合等同起来，由此得到所需的成员关系。
<!--ja-->
`x` の項目は `qx` により `a` であり、`aIn`{.Agda} が `a` を `Lset (# k)`{.Agda} に入れる。等式 `towerS-fst k`{.Agda} がこの段階を `towerS k`{.Agda} の基礎集合と同一視し、求める所属が得られる。
<!--/-->

```agda
        hm : (lookup x γ) .fst ∈ᵗ (towerS k) .fst
        hm = subst (λ u → (lookup x γ) .fst ∈ᵗ u) (sym (towerS-fst k))
          (subst (λ u → u ∈ᵗ Lset (# k)) (sym qx) aIn)
```

<!--en-->
The third clause is a universal statement followed by a negation, so we are given an element `u` of the entry at `b` with the membership `u∈`, a candidate stage `c` with the proof `hg` that it is the stage indexed by `u`, and the membership `hmem` of the entry at `x` in `c`. We must reach a falsity, which the formula carries as a lifted empty type. Since the entry at `b` is `# k`{.Agda}, the element `u` belongs to `# k`{.Agda}, and `∈#-elim`{.Agda} turns this into a sheaf existential: `u` is `# m` for some `m < k`. The goal is the empty type, so `absurd♯`{.Agda} reduces the problem to refuting each such witness by the function `step`.
<!--zh-->
第三个子句是全称命题后接否定，所以我们得到 `b` 处的项的一个元素 `u` 及其成员关系 `u∈`，一个候选的[层]{.term-ref #stage} `c` 及其为以 `u` 为索引的[层]{.term-ref #stage}的证明 `hg`，以及 `x` 处的项属于 `c` 的 `hmem`。我们必须推出假，公式把假表示为提升的空类型。由于 `b` 处的项是 `# k`{.Agda}，元素 `u` 属于 `# k`{.Agda}，`∈#-elim`{.Agda} 把它化为层化存在量化：对某个 `m < k`，`u` 是 `# m`。目标是空类型，所以 `absurd♯`{.Agda} 把问题化为用函数 `step` 反驳每个这样的见证。
<!--ja-->
第三の節は全称の主張に否定が続くので、`b` の項目の要素 `u` とその所属 `u∈`、`u` を添字とする段階であることの証明 `hg` をもつ候補の段階 `c`、および `x` の項目が `c` に属するという `hmem` が与えられる。論理式は偽を持ち上げた空型として表すので、偽を導かなければならない。`b` の項目は `# k`{.Agda} なので、要素 `u` は `# k`{.Agda} に属し、`∈#-elim`{.Agda} はこれを層化存在量化にする。ある `m < k` について `u` は `# m` である。目標は空型なので、`absurd♯`{.Agda} は問題を、そのような各証人を関数 `step` で反駁することに帰着させる。
<!--/-->

```agda
      hmin : ⟨ γ ⊨̃ ∀̇∈ (var b) (∀̇ ( LsetGraphAt zero (suc zero)
                                  ⇒̇ ¬̇ (var (sh2 x) ∈̇ var zero) )) ⟩♯
      hmin u u∈ c hg hmem = lift (absurd♯ step
        (∈#-elim k (u .fst) (subst (λ w → u .fst ∈ᵗ w) qb u∈)))
        where
```

<!--en-->
Fix such an `m` with `m < k` and `qu : u .fst ≡ # m`{.Agda}. It is enough to put `a` in the stage `Lset (# m)`{.Agda}, because `aMin`{.Agda} forbids that.
<!--zh-->
取这样的 `m`，使 `m < k` 且 `qu : u .fst ≡ # m`{.Agda}。只要把 `a` 放入[层]{.term-ref #stage} `Lset (# m)`{.Agda} 即可，因为 `aMin`{.Agda} 禁止这一点。
<!--ja-->
`m < k` かつ `qu : u .fst ≡ # m`{.Agda} であるような `m` を取る。`a` を段階 `Lset (# m)`{.Agda} に入れれば十分である。`aMin`{.Agda} がそれを禁じるからである。
<!--/-->

```agda
        step : Σ[ m ∶ ℕ ] ((m < k) × (u .fst ≡ # m)) → ⊥₀
        step (m , (hm , qu)) = aMin m inStage hm
          where
```

<!--en-->
The proof `hg` determines the candidate: by `Lset-only`{.Agda}, applied to the proof that `# m`{.Agda} is an ordinal transported along `qu`, the set `c` equals the stage `Lset (u .fst)`{.Agda}.
<!--zh-->
证明 `hg` 决定了候选者：对沿 `qu` 搬运的 `# m`{.Agda} 为序数的证明应用 `Lset-only`{.Agda}，集合 `c` 等于[层]{.term-ref #stage} `Lset (u .fst)`{.Agda}。
<!--ja-->
証明 `hg` が候補を定める。`qu` に沿って運んだ `# m`{.Agda} が順序数である証明に `Lset-only`{.Agda} を適用すると、集合 `c` は段階 `Lset (u .fst)`{.Agda} に等しい。
<!--/-->

```agda
          qc : c .fst ≡ Lset (u .fst)
          qc = Lset-only zero (suc zero) (c ∷ u ∷ γ) hg
            (subst IsOrd (sym qu) (numeral-ord m))
```

<!--en-->
Now the membership `hmem` is transported along three equations. First `qc` places the entry at `x` in `Lset (u .fst)`{.Agda}. Then `qx` replaces that entry by `a`. Finally `qu` replaces `u .fst`{.Agda} by `# m`{.Agda}. The result is the membership of `a` in `Lset (# m)`{.Agda}, which `aMin`{.Agda} refutes.
<!--zh-->
现在沿三条等式搬运成员关系 `hmem`。先由 `qc` 把 `x` 处的项放入 `Lset (u .fst)`{.Agda}；再由 `qx` 把这一项换成 `a`；最后由 `qu` 把 `u .fst`{.Agda} 换成 `# m`{.Agda}。结果是 `a` 属于 `Lset (# m)`{.Agda}，而 `aMin`{.Agda} 反驳了它。
<!--ja-->
次に所属 `hmem` を三つの等式に沿って運ぶ。まず `qc` が `x` の項目を `Lset (u .fst)`{.Agda} に入れる。次に `qx` がその項目を `a` に置き換える。最後に `qu` が `u .fst`{.Agda} を `# m`{.Agda} に置き換える。結果は `a` が `Lset (# m)`{.Agda} に属することであり、`aMin`{.Agda} がそれを反駁する。
<!--/-->

```agda
          inStage : a .fst ∈ᵗ Lset (# m)
          inStage = subst (λ w → a .fst ∈ᵗ Lset w) qu
            (subst (λ w → w ∈ᵗ Lset (u .fst)) qx
              (subst (λ w → (lookup x γ) .fst ∈ᵗ w) qc hmem))
```

<!--en-->
**Lemma** (`FirstStageAt-out`{.Agda}) If `γ` satisfies `FirstStageAt b x`{.Agda} and the entry at `x` is `a`, then the entry at `b` is `# k`{.Agda}.
<!--zh-->
**引理** (`FirstStageAt-out`{.Agda}) 如果 `γ` 满足 `FirstStageAt b x`{.Agda} 且 `x` 处的项是 `a`，则 `b` 处的项是 `# k`{.Agda}。
<!--ja-->
**補題** (`FirstStageAt-out`{.Agda}) `γ` が `FirstStageAt b x`{.Agda} を満たし、`x` の項目が `a` ならば、`b` の項目は `# k`{.Agda} である。
<!--/-->

```agda
    FirstStageAt-out : ⟨ γ ⊨̃ FirstStageAt b x ⟩♯ → (lookup x γ) .fst ≡ a .fst
                → (lookup b γ) .fst ≡ # k
```

<!--en-->
**Proof** Split the hypothesis into its three clauses `hω`, `hex` and `hmin`. The first clause gives a numeral index only as a sheaf existential: `ω→ hω`{.Agda} says that the entry at `b` is `# j` for some `j`. The goal is an equality in the hierarchy, which is a null proposition, so `recPath`{.Agda} lets us use such a `j`. The function `named` shows `j ≡ k`; for this we exclude the cases `k < j` and `j < k` and conclude by trichotomy.
<!--zh-->
**证明** 把假设拆成三个子句 `hω`、`hex`、`hmin`。第一个子句只以层化存在量化的形式给出数码索引：`ω→ hω`{.Agda} 说 `b` 处的项对某个 `j` 是 `# j`。目标是[层级]{.term-ref #hierarchy}中的等式，它是零化命题，所以 `recPath`{.Agda} 允许我们使用这样的 `j`。函数 `named` 证明 `j ≡ k`；为此排除 `k < j` 与 `j < k` 两种情形，再由三分律得出结论。
<!--ja-->
**証明** 仮定を三つの節 `hω`、`hex`、`hmin` に分ける。第一の節は数項の添字を層化存在量化としてのみ与える。`ω→ hω`{.Agda} は、`b` の項目がある `j` について `# j` であることを述べる。目標は階層の中の等式であり、これは零化命題なので、`recPath`{.Agda} によりそのような `j` を使える。関数 `named` は `j ≡ k` を示す。そのために `k < j` と `j < k` の場合を除き、三分律で結論する。
<!--/-->

```agda
    FirstStageAt-out (hω , (hex , hmin)) qx =
      recPath ((lookup b γ) .fst) (# k) named (ω→ hω)
      where
```

<!--en-->
First the index cannot lie above `k`. Suppose the entry at `b` is `# m`{.Agda} with `k < m`. Then `# k`{.Agda} belongs to `# m`{.Agda} by `#mono`{.Agda}, so the element `numS k`{.Agda} belongs to the entry at `b`, and we apply the third clause `hmin` to it.
<!--zh-->
首先索引不能在 `k` 之上。设 `b` 处的项是 `# m`{.Agda} 且 `k < m`。则由 `#mono`{.Agda}，`# k`{.Agda} 属于 `# m`{.Agda}，所以元素 `numS k`{.Agda} 属于 `b` 处的项，我们对它应用第三个子句 `hmin`。
<!--ja-->
まず、添字は `k` より上にはありえない。`b` の項目が `# m`{.Agda} で `k < m` だとする。すると `#mono`{.Agda} により `# k`{.Agda} は `# m`{.Agda} に属し、したがって要素 `numS k`{.Agda} は `b` の項目に属するので、これに第三の節 `hmin` を適用する。
<!--/-->

```agda
      notAbove : (m : ℕ) → (lookup b γ) .fst ≡ # m → k < m → ⊥₀
      notAbove m qb hk = lower (hmin (numS k)
        (subst (λ w → w ∈ᵗ (lookup b γ) .fst) (sym (numS-fst k))
          (subst (λ w → # k ∈ᵗ w) (sym qb) (#mono k m hk)))
```

<!--en-->
The candidate stage is `towerS k`{.Agda}. The lemma `towerGraph`{.Agda}, applied in the environment extended by `numS k`{.Agda} and using `numS-fst k`{.Agda}, shows that it is the stage indexed by `numS k`{.Agda}.
<!--zh-->
候选的[层]{.term-ref #stage}是 `towerS k`{.Agda}。在以 `numS k`{.Agda} 扩张的环境中应用引理 `towerGraph`{.Agda}，并使用 `numS-fst k`{.Agda}，可知它是以 `numS k`{.Agda} 为索引的[层]{.term-ref #stage}。
<!--ja-->
候補の段階は `towerS k`{.Agda} である。`numS k`{.Agda} で拡張した環境で補題 `towerGraph`{.Agda} を適用し、`numS-fst k`{.Agda} を使うと、それが `numS k`{.Agda} を添字とする段階であることが分かる。
<!--/-->

```agda
        (towerS k) (towerGraph k (numS k ∷ γ) zero (numS-fst k))
```

<!--en-->
The clause then asserts that the entry at `x` is not an element of `towerS k`{.Agda}. But it is, because the entry is `a` by `qx` and `aIn`{.Agda} puts `a` in `Lset (# k)`{.Agda}. Applying the assertion to this membership gives a lifted falsity, and `lower`{.Agda} removes the lift.
<!--zh-->
于是该子句断言 `x` 处的项不是 `towerS k`{.Agda} 的元素。但它是，因为由 `qx` 该项是 `a`，而 `aIn`{.Agda} 把 `a` 放入 `Lset (# k)`{.Agda}。把这个断言应用于该成员关系，得到提升的假，再由 `lower`{.Agda} 去掉提升。
<!--ja-->
すると、この節は `x` の項目が `towerS k`{.Agda} の要素でないと主張する。しかしそれは要素である。`qx` によりその項目は `a` であり、`aIn`{.Agda} が `a` を `Lset (# k)`{.Agda} に入れるからである。この主張をその所属に適用すると持ち上げられた偽が得られ、`lower`{.Agda} が持ち上げを外す。
<!--/-->

```agda
        (subst (λ w → (lookup x γ) .fst ∈ᵗ w) (sym (towerS-fst k))
          (subst (λ w → w ∈ᵗ Lset (# k)) (sym qx) aIn)))
```

<!--en-->
Next the index cannot lie below `k`. Suppose the entry at `b` is `# m`{.Agda} with `m < k`. The second clause `hex` is a sheaf existential and the goal is the empty type, so `absurd♯`{.Agda} reduces the problem to refuting a given witness, which the function `atTower` does.
<!--zh-->
其次索引不能在 `k` 之下。设 `b` 处的项是 `# m`{.Agda} 且 `m < k`。第二个子句 `hex` 是层化存在量化，目标是空类型，所以 `absurd♯`{.Agda} 把问题化为反驳给定的见证，函数 `atTower` 做的正是这件事。
<!--ja-->
次に、添字は `k` より下にもありえない。`b` の項目が `# m`{.Agda} で `m < k` だとする。第二の節 `hex` は層化存在量化で、目標は空型なので、`absurd♯`{.Agda} は問題を与えられた証人の反駁に帰着させ、それを関数 `atTower` が行う。
<!--/-->

```agda
      notBelow : (m : ℕ) → (lookup b γ) .fst ≡ # m → m < k → ⊥₀
      notBelow m qb hm = absurd♯ atTower hex
        where
```

<!--en-->
A witness consists of a stage `c`, a proof `hg` that `c` is the stage indexed by the entry at `b`, and the membership `hmem` of the entry at `x` in `c`. It suffices to put `a` in the stage `Lset (# m)`{.Agda}, which `aMin`{.Agda} forbids.
<!--zh-->
一个见证由[层]{.term-ref #stage} `c`、`c` 是以 `b` 处的项为索引的[层]{.term-ref #stage}的证明 `hg`，以及 `x` 处的项属于 `c` 的 `hmem` 组成。只要把 `a` 放入[层]{.term-ref #stage} `Lset (# m)`{.Agda} 即可，而 `aMin`{.Agda} 禁止这一点。
<!--ja-->
証人は、段階 `c`、`c` が `b` の項目を添字とする段階であるという証明 `hg`、および `x` の項目が `c` に属するという `hmem` からなる。`a` を段階 `Lset (# m)`{.Agda} に入れれば十分であり、`aMin`{.Agda} がそれを禁じる。
<!--/-->

```agda
        atTower : Σ[ c ∶ S ] Body c → ⊥₀
        atTower (c , (hg , hmem)) = aMin m inStage hm
          where
```

<!--en-->
By `Lset-only`{.Agda}, applied to the proof that `# m`{.Agda} is an ordinal transported along `qb`, the set `c` is the stage indexed by the entry at `b`, and `cong Lset qb`{.Agda} rewrites that stage to `Lset (# m)`{.Agda}.
<!--zh-->
对沿 `qb` 搬运的 `# m`{.Agda} 为序数的证明应用 `Lset-only`{.Agda}，集合 `c` 是以 `b` 处的项为索引的[层]{.term-ref #stage}，再由 `cong Lset qb`{.Agda} 把这个[层]{.term-ref #stage}改写成 `Lset (# m)`{.Agda}。
<!--ja-->
`qb` に沿って運んだ `# m`{.Agda} が順序数である証明に `Lset-only`{.Agda} を適用すると、集合 `c` は `b` の項目を添字とする段階であり、`cong Lset qb`{.Agda} がその段階を `Lset (# m)`{.Agda} に書き換える。
<!--/-->

```agda
          qc : c .fst ≡ Lset (# m)
          qc = Lset-only zero (suc b) (c ∷ γ) hg
                 (subst IsOrd (sym qb) (numeral-ord m))
             ∙ cong Lset qb
```

<!--en-->
Transporting `hmem` along `qc` and then along `qx` puts `a` in `Lset (# m)`{.Agda}, which contradicts `aMin`{.Agda}.
<!--zh-->
沿 `qc` 再沿 `qx` 搬运 `hmem`，就把 `a` 放入 `Lset (# m)`{.Agda}，这与 `aMin`{.Agda} 矛盾。
<!--ja-->
`hmem` を `qc` に沿って、続いて `qx` に沿って運ぶと、`a` が `Lset (# m)`{.Agda} に入り、これは `aMin`{.Agda} に矛盾する。
<!--/-->

```agda
          inStage : a .fst ∈ᵗ Lset (# m)
          inStage = subst (λ w → w ∈ᵗ Lset (# m)) qx
            (subst (λ w → (lookup x γ) .fst ∈ᵗ w) qc hmem)
```

<!--en-->
Both strict cases are now excluded, so the decoded index equals `k`. Given `qb : (lookup b γ) .fst ≡ # j`{.Agda}, the function `named` follows `qb` by `cong #_`{.Agda} applied to the equation `j ≡ k`, which comes from the trichotomy `j ≟ k`{.Agda}.
<!--zh-->
两种严格的情形都已排除，所以解码出的索引等于 `k`。给定 `qb : (lookup b γ) .fst ≡ # j`{.Agda}，函数 `named` 在 `qb` 之后接上对等式 `j ≡ k` 作用 `cong #_`{.Agda}，该等式来自三分律 `j ≟ k`{.Agda}。
<!--ja-->
二つの狭義の場合がともに除かれたので、復号した添字は `k` に等しい。`qb : (lookup b γ) .fst ≡ # j`{.Agda} が与えられたとき、関数 `named` は `qb` に続けて、等式 `j ≡ k` に `cong #_`{.Agda} を作用させる。この等式は三分律 `j ≟ k`{.Agda} から来る。
<!--/-->

```agda
      named : Σ[ j ∶ ℕ ] ((lookup b γ) .fst ≡ # j)
            → (lookup b γ) .fst ≡ # k
      named (j , qb) = qb ∙ cong #_ (decide (j ≟ k))
        where
```

<!--en-->
The three outcomes of the trichotomy are handled as follows. If `j < k`, then `notBelow`{.Agda} yields a contradiction. If `k < j`, then `notAbove`{.Agda} does. If `j ≡ k`, the equation itself is the result. Hence the formula and the true first-appearance stage agree in both directions: the true first-appearance stage satisfies `FirstStageAt`{.Agda}, and any numeral that the formula reports for `a` is that first-appearance stage.
<!--zh-->
三分律的三种结果这样处理。若 `j < k`，则 `notBelow`{.Agda} 给出矛盾。若 `k < j`，则 `notAbove`{.Agda} 给出矛盾。若 `j ≡ k`，这条等式本身就是结果。于是公式与真正的首现层在两个方向上一致：真正的首现层满足 `FirstStageAt`{.Agda}，而公式为 `a` 报告的任何数码都是这个首现层。
<!--ja-->
三分律の三つの結果は次のように扱われる。`j < k` なら `notBelow`{.Agda} が矛盾を与える。`k < j` なら `notAbove`{.Agda} が矛盾を与える。`j ≡ k` ならその等式自体が結果である。したがって、論理式と真の水準は両方向で一致する。真の水準は `FirstStageAt`{.Agda} を満たし、論理式が `a` について報告する数項はどれもこの水準である。
<!--/-->

```agda
        decide : NatOrder.Trichotomy j k → j ≡ k
        decide (NatOrder.lt h) = ⊥₀-rec (notBelow j qb h)
        decide (NatOrder.eq e) = e
        decide (NatOrder.gt h) = ⊥₀-rec (notAbove j qb h)
```

</div>
</details>

</div>
</details>

<!--en-->
## One step of earliest disagreement, said inside

The order `before (suc n)`{.Agda} on the stage `finiteStage (suc n)`{.Agda} compares two sets by their earliest disagreement, where earlier and later are measured by the order `before n`{.Agda} on `finiteStage n`{.Agda}. In general, `precedes R A x y`{.Agda} says, for a relation `R` and a set `A`, that some point `z` of `A` belongs to `y` but not to `x`, and that `x` and `y` agree at every point of `A` that `R` places before `z`. This section writes one such step as a formula. The relation `R` is not a part of the formula. It is stored as a set of ordered pairs at a position of the environment, and the formula reads it from there.

**Definition** (`PrecedesAt`{.Agda}) The formula `PrecedesAt r A x y`{.Agda} has four positions. The entry at `r` is the set of ordered pairs that stands for the relation, the entry at `A` is the set of points, and the entries at `x` and `y` are the two sets to be compared. The formula says that there is a point `z` with four properties. The existential quantifier binds `z` at position `zero`{.Agda}, which moves `A` to `suc A`, and the first property is that `z` belongs to `A`.
<!--zh-->
## 在内部说出最早分歧的一步

有限层 `finiteStage (suc n)`{.Agda} 上的序 `before (suc n)`{.Agda} 按最早分歧比较两个集合，这里的先后由 `finiteStage n`{.Agda} 上的序 `before n`{.Agda} 衡量。一般地，对关系 `R` 与集合 `A`，`precedes R A x y`{.Agda} 说：`A` 的某个点 `z` 属于 `y` 而不属于 `x`，并且 `x` 与 `y` 在 `A` 中每个被 `R` 排在 `z` 之前的点处一致。本节把这样的一步写成公式。关系 `R` 不是公式的一部分，它作为有序对的集合存放在环境的某个位置，公式从那里读取它。

**定义** (`PrecedesAt`{.Agda}) 公式 `PrecedesAt r A x y`{.Agda} 有四个位置。`r` 处的项是代表该关系的有序对的集合，`A` 处的项是点的集合，`x` 与 `y` 处的项是要比较的两个集合。公式说有一个点 `z` 具有四条性质。存在量词在位置 `zero`{.Agda} 绑定 `z`，这把 `A` 移到 `suc A`，第一条性质是 `z` 属于 `A`。
<!--ja-->
## 最初の相違の一段階を内部で述べる

有限段階 `finiteStage (suc n)`{.Agda} 上の順序 `before (suc n)`{.Agda} は、二つの集合を最初の相違で比べる。前後は `finiteStage n`{.Agda} 上の順序 `before n`{.Agda} で測られる。一般に、関係 `R` と集合 `A` について、`precedes R A x y`{.Agda} は、`A` のある点 `z` が `y` に属して `x` に属さず、かつ `A` の点のうち `R` が `z` の前に置くものすべてで `x` と `y` が一致することを述べる。この節ではこのような一段階を論理式として書く。関係 `R` は論理式の一部ではない。それは順序対の集合として環境のある位置に置かれ、論理式はそこから読む。

**定義** (`PrecedesAt`{.Agda}) 論理式 `PrecedesAt r A x y`{.Agda} は四つの位置をもつ。`r` の項目は関係を表す順序対の集合、`A` の項目は点の集合、`x` と `y` の項目は比較する二つの集合である。論理式は、四つの性質をもつ点 `z` があることを述べる。存在量化子は `z` を位置 `zero`{.Agda} に束縛し、これにより `A` が `suc A` に移る。第一の性質は、`z` が `A` に属することである。
<!--/-->

```agda
PrecedesAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
PrecedesAt r A x y =
  ∃̇ ( (var zero ∈̇ var (suc A))
```

<!--en-->
The second and third properties say that `z` belongs to `y` and does not belong to `x`. This orientation decides the comparison: at the deciding point the right-hand set has the element and the left-hand set lacks it, so `x` precedes `y`.
<!--zh-->
第二、第三条性质说 `z` 属于 `y` 而不属于 `x`。这个方向决定了比较的结果：在决定性的点上，右边的集合含有该元素而左边的集合没有，所以 `x` 先于 `y`。
<!--ja-->
第二、第三の性質は、`z` が `y` に属し `x` に属さないことである。この向きが比較を決める。決め手となる点では右の集合がその要素をもち、左の集合はもたないので、`x` が `y` に先行する。
<!--/-->

```agda
    ∧̇ ( (var zero ∈̇ var (suc y))
      ∧̇ ( ¬̇ (var zero ∈̇ var (suc x))
```

<!--en-->
The fourth property says that `z` is the first disagreement for `R`. The bounded quantifier runs over the points `w` of `A`, now at position `suc A`. Its hypothesis is that the ordered pair of `w` and `z` lies in the stored relation, written with `appAt`{.Agda}. The relation sits at `sh2 r`, since `w` and `z` have been added, and the pair of `w` at `zero`{.Agda} and `z` at `suc zero`{.Agda} is the one looked up.
<!--zh-->
第四条性质说 `z` 是关于 `R` 的第一个分歧。有界量词遍历 `A` 的点 `w`，此时 `A` 在位置 `suc A`。它的假设是 `w` 与 `z` 的有序对属于存放的关系，用 `appAt`{.Agda} 书写。因为加入了 `w` 与 `z`，关系位于 `sh2 r`，所查的是 `zero`{.Agda} 处的 `w` 与 `suc zero`{.Agda} 处的 `z` 的有序对。
<!--ja-->
第四の性質は、`z` が `R` に関する最初の相違であることを述べる。有界量化子は `A` の点 `w` を走る。このとき `A` は位置 `suc A` にある。その仮定は、`w` と `z` の順序対が保存された関係に属することで、`appAt`{.Agda} で書かれる。`w` と `z` が加わったので関係は `sh2 r` にあり、調べるのは `zero`{.Agda} の `w` と `suc zero`{.Agda} の `z` の順序対である。
<!--/-->

```agda
        ∧̇ ∀̇∈ (var (suc A))
             ( appAt (sh2 r) zero (suc zero)
```

<!--en-->
Under that hypothesis, `x` and `y` must agree at `w`: `w` belongs to `x` if and only if it belongs to `y`. Both implications are stated, and `x` and `y` are at `sh2 x` and `sh2 y` after two additions.
<!--zh-->
在该假设之下，`x` 与 `y` 必须在 `w` 处一致：`w` 属于 `x` 当且仅当它属于 `y`。两个蕴涵都要陈述，而两次加入之后 `x` 与 `y` 位于 `sh2 x` 与 `sh2 y`。
<!--ja-->
その仮定のもとで、`x` と `y` は `w` で一致しなければならない。`w` が `x` に属することと `y` に属することは同値である。二つの含意がともに述べられ、二回の追加の後、`x` と `y` は `sh2 x` と `sh2 y` にある。
<!--/-->

```agda
             ⇒̇ ( ((var zero ∈̇ var (sh2 x)) ⇒̇ (var zero ∈̇ var (sh2 y)))
               ∧̇ ((var zero ∈̇ var (sh2 y)) ⇒̇ (var zero ∈̇ var (sh2 x))) ) ) ) ) )
```

<!--en-->
The formula is correct whenever the entry at `r` represents a relation `R`. The module `Precedes`{.Agda} fixes the four positions, an environment `γ`, a relation `R` on sets of the hierarchy with values in propositions, and two laws saying that the entry at `r` represents `R`. The law `Rrep`{.Agda} reads the membership of an ordered pair in the entry at `r` as a fact about `R`, and `Rfill`{.Agda} writes such a fact back as membership. Both are stated for elements of `S`{.Agda}, the objects over which the formula quantifies. No order law for `R` is assumed, because the formula expresses a single step of comparison and does not depend on any further property of the relation.
<!--zh-->
只要 `r` 处的项代表某个关系 `R`，这个公式就是正确的。模块 `Precedes`{.Agda} 固定四个位置、一个环境 `γ`、[层级]{.term-ref #hierarchy}的集合上取值于命题的关系 `R`，以及两条说明 `r` 处的项代表 `R` 的定律。定律 `Rrep`{.Agda} 把有序对属于 `r` 处的项读作关于 `R` 的事实，`Rfill`{.Agda} 则把这样的事实写回成成员关系。两者都就 `S`{.Agda} 的元素陈述，因为公式量化的对象正是它们。这里不假设 `R` 满足任何序定律，因为公式只表达一步比较，不依赖关系的其他性质。
<!--ja-->
`r` の項目が関係 `R` を表すならば、この論理式は正しい。モジュール `Precedes`{.Agda} は、四つの位置、環境 `γ`、階層の集合の上の命題に値をとる関係 `R`、および `r` の項目が `R` を表すことを述べる二つの法則を固定する。法則 `Rrep`{.Agda} は、順序対が `r` の項目に属することを `R` についての事実として読み、`Rfill`{.Agda} はそのような事実を所属として書き戻す。どちらも `S`{.Agda} の要素について述べられる。論理式が量化する対象がそれだからである。`R` に順序の法則は仮定しない。論理式は比較の一段階だけを表し、関係の他の性質に依らないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Precedes {n : ℕ} (r A x y : Fin n) (γ : Vec S n)
                (R : V♯ → V♯ → hProp (ℓ-suc ℓ))
                (Rrep : (u v : S) → pr (u .fst) (v .fst) ∈ᵗ (lookup r γ) .fst
                      → ⟨ R (u .fst) (v .fst) ⟩)
                (Rfill : (u v : S) → ⟨ R (u .fst) (v .fst) ⟩
                       → pr (u .fst) (v .fst) ∈ᵗ (lookup r γ) .fst)
                where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Several abbreviations simplify the statements. The name `Aʟ`{.Agda} is the entry at `A`.
<!--zh-->
若干缩写简化了陈述。名字 `Aʟ`{.Agda} 是 `A` 处的项。
<!--ja-->
いくつかの略記が主張を簡単にする。名前 `Aʟ`{.Agda} は `A` の項目である。
<!--/-->

```agda
  private
    Aʟ : S
    Aʟ = lookup A γ
```

<!--en-->
The names `xv`{.Agda} and `yv`{.Agda} are the underlying sets of the entries at `x` and `y`, so membership in them can be stated without repeating the lookup.
<!--zh-->
名字 `xv`{.Agda} 与 `yv`{.Agda} 是 `x` 与 `y` 处的项的[底层]{.gloss}集合，这样陈述属于它们的成员关系时不必重复查找。
<!--ja-->
名前 `xv`{.Agda} と `yv`{.Agda} は `x` と `y` の項目の基礎集合であり、それらへの所属を、参照を繰り返さずに述べられる。
<!--/-->

```agda
    xv : V♯
    xv = (lookup x γ) .fst

    yv : V♯
    yv = (lookup y γ) .fst
```

<!--en-->
For a point `w`, the type `Both w`{.Agda} says that `x` and `y` agree at `w`: membership in `xv`{.Agda} implies membership in `yv`{.Agda}, and conversely.
<!--zh-->
对一个点 `w`，类型 `Both w`{.Agda} 说 `x` 与 `y` 在 `w` 处一致：属于 `xv`{.Agda} 蕴涵属于 `yv`{.Agda}，反之亦然。
<!--ja-->
点 `w` について、型 `Both w`{.Agda} は `x` と `y` が `w` で一致することを述べる。`xv`{.Agda} への所属は `yv`{.Agda} への所属を含意し、逆も成り立つ。
<!--/-->

```agda
    Both : V♯ → Type (ℓ-suc ℓ)
    Both w = ((w ∈ᵗ xv) → (w ∈ᵗ yv)) × ((w ∈ᵗ yv) → (w ∈ᵗ xv))
```

<!--en-->
For a candidate point `z`, the type `Agreeing z`{.Agda} is the fourth property of the formula in the form of a function. For every element `w` of `S`{.Agda} that belongs to `Aʟ`{.Agda} and satisfies the lookup `appAt (sh2 r) zero (suc zero)`{.Agda} in the environment extended by `w` and `z`, the sets `x` and `y` agree at `w`.
<!--zh-->
对候选点 `z`，类型 `Agreeing z`{.Agda} 是公式第四条性质的函数形式。对 `S`{.Agda} 的每个属于 `Aʟ`{.Agda} 的元素 `w`，只要它在由 `w` 与 `z` 扩张的环境中满足查找 `appAt (sh2 r) zero (suc zero)`{.Agda}，集合 `x` 与 `y` 就在 `w` 处一致。
<!--ja-->
候補の点 `z` について、型 `Agreeing z`{.Agda} は論理式の第四の性質を関数の形で表したものである。`Aʟ`{.Agda} に属する `S`{.Agda} の各要素 `w` について、`w` と `z` で拡張した環境で参照 `appAt (sh2 r) zero (suc zero)`{.Agda} を満たすなら、集合 `x` と `y` は `w` で一致する。
<!--/-->

```agda
    Agreeing : S → Type (ℓ-suc ℓ)
    Agreeing z = (w : S) → w .fst ∈ᵗ Aʟ .fst
               → ⟨ (w ∷ z ∷ γ) ⊨̃ appAt (sh2 r) zero (suc zero) ⟩♯
               → Both (w .fst)
```

<!--en-->
The type `Body z`{.Agda} collects the four properties of a witness `z`: it belongs to `Aʟ`{.Agda} and to `yv`{.Agda}, it does not belong to `xv`{.Agda}, with falsity lifted to the level of the formula, and it satisfies `Agreeing z`{.Agda}. A satisfied formula is a sheaf existential of elements `z` with `Body z`{.Agda}.
<!--zh-->
类型 `Body z`{.Agda} 汇集见证 `z` 的四条性质：它属于 `Aʟ`{.Agda} 与 `yv`{.Agda}，不属于 `xv`{.Agda} (假被提升到公式所在的等级)，并且满足 `Agreeing z`{.Agda}。被满足的公式是对带 `Body z`{.Agda} 的元素 `z` 的层化存在量化。
<!--ja-->
型 `Body z`{.Agda} は証人 `z` の四つの性質を集めたものである。`z` は `Aʟ`{.Agda} と `yv`{.Agda} に属し、`xv`{.Agda} には属さず (偽は論理式のレベルに持ち上げられる)、`Agreeing z`{.Agda} を満たす。満たされた論理式は、`Body z`{.Agda} をもつ要素 `z` についての層化存在量化である。
<!--/-->

```agda
    Body : S → Type (ℓ-suc ℓ)
    Body z = (z .fst ∈ᵗ Aʟ .fst)
           × ( (z .fst ∈ᵗ yv)
             × ( ((z .fst ∈ᵗ xv) → Lift {j = ℓ-suc ℓ} ⊥₀) × Agreeing z ) )
```

<!--en-->
**Lemma** (`PrecedesAt-out`{.Agda}) If `γ` satisfies `PrecedesAt r A x y`{.Agda}, then `precedes R (Aʟ .fst) xv yv`{.Agda} holds.
<!--zh-->
**引理** (`PrecedesAt-out`{.Agda}) 如果 `γ` 满足 `PrecedesAt r A x y`{.Agda}，则 `precedes R (Aʟ .fst) xv yv`{.Agda} 成立。
<!--ja-->
**補題** (`PrecedesAt-out`{.Agda}) `γ` が `PrecedesAt r A x y`{.Agda} を満たすならば、`precedes R (Aʟ .fst) xv yv`{.Agda} が成り立つ。
<!--/-->

```agda
  PrecedesAt-out : ⟨ γ ⊨̃ PrecedesAt r A x y ⟩♯
                 → ⟨ precedes R (Aʟ .fst) xv yv ⟩
  PrecedesAt-out = map♯ atZ
    where
```

<!--en-->
**Proof** Both the hypothesis and the conclusion are sheaf existentials, over elements of `S`{.Agda} and over sets of the hierarchy respectively, so `map♯`{.Agda} reduces the claim to a map `atZ` between the witnesses. Given a witness `z` of the formula, its underlying set `z .fst`{.Agda} is the witness of `precedes`{.Agda}. The membership in `Aʟ`{.Agda} and in `yv`{.Agda} carry over unchanged, the non-membership in `xv`{.Agda} loses its lift by `lower`{.Agda}, and it remains to prove the agreement `ag`.
<!--zh-->
**证明** 假设和结论都是层化存在量化，分别遍历 `S`{.Agda} 的元素与[层级]{.term-ref #hierarchy}的集合，所以 `map♯`{.Agda} 把命题化为见证之间的映射 `atZ`。给定公式的见证 `z`，它的[底层]{.gloss}集合 `z .fst`{.Agda} 就是 `precedes`{.Agda} 的见证。属于 `Aʟ`{.Agda} 与 `yv`{.Agda} 的部分原样带过去，不属于 `xv`{.Agda} 的部分经 `lower`{.Agda} 去掉提升，剩下要证明一致性 `ag`。
<!--ja-->
**証明** 仮定も結論も層化存在量化であり、それぞれ `S`{.Agda} の要素と階層の集合を走るので、`map♯`{.Agda} は主張を証人の間の写像 `atZ` に帰着させる。論理式の証人 `z` が与えられたとき、その基礎集合 `z .fst`{.Agda} が `precedes`{.Agda} の証人である。`Aʟ`{.Agda} と `yv`{.Agda} への所属はそのまま移り、`xv`{.Agda} への非所属は `lower`{.Agda} で持ち上げを外され、残るのは一致 `ag` の証明である。
<!--/-->

```agda
    atZ : Σ[ z ∶ S ] Body z → Σ[ z ∶ V♯ ] Witness R (Aʟ .fst) xv yv z
    atZ (z , (z∈A , (z∈y , (z∉x , hag)))) =
      z .fst , (z∈A , (z∈y , ((λ h → lower (z∉x h)) , ag)))
      where
```

<!--en-->
To prove the agreement, let `w` be a set of the hierarchy in `Aʟ`{.Agda} such that `R w z` holds. The hypothesis `hag` is about elements of `S`{.Agda}, so we apply it to the packaged element `wS`, and transport its answer along `memS-fst`{.Agda}, which says that `wS` has underlying set `w`.
<!--zh-->
为证一致性，设 `w` 是[层级]{.term-ref #hierarchy}中属于 `Aʟ`{.Agda} 的集合，且 `R w z` 成立。假设 `hag` 针对 `S`{.Agda} 的元素，所以把它应用于打包的元素 `wS`，再沿 `memS-fst`{.Agda} 搬运它的回答，这条等式说 `wS` 的[底层]{.gloss}集合是 `w`。
<!--ja-->
一致を示すために、`w` を階層の集合で `Aʟ`{.Agda} に属し `R w z` が成り立つものとする。仮定 `hag` は `S`{.Agda} の要素についてのものなので、包んだ要素 `wS` に適用し、その答えを `memS-fst`{.Agda} に沿って運ぶ。この等式は `wS` の基礎集合が `w` であることを述べる。
<!--/-->

```agda
      ag : Agrees R (Aʟ .fst) xv yv (z .fst)
      ag w w∈A hR = subst Both (memS-fst Aʟ w w∈A) (hag wS w∈A' happ)
        where
```

<!--en-->
The element `wS` is `w` packaged by `memS`{.Agda}, and its membership `w∈A'` in `Aʟ`{.Agda} is that of `w`, restated for the underlying set of `wS` along `memS-fst`{.Agda}.
<!--zh-->
元素 `wS` 是由 `memS`{.Agda} 打包的 `w`，它属于 `Aʟ`{.Agda} 的证明 `w∈A'` 就是 `w` 的证明，沿 `memS-fst`{.Agda} 改述为关于 `wS` 的[底层]{.gloss}集合。
<!--ja-->
要素 `wS` は `memS`{.Agda} で包んだ `w` であり、`Aʟ`{.Agda} への所属 `w∈A'` は `w` のものを、`memS-fst`{.Agda} に沿って `wS` の基礎集合についての主張に言い換えたものである。
<!--/-->

```agda
        wS : S
        wS = memS Aʟ w w∈A
        w∈A' : wS .fst ∈ᵗ Aʟ .fst
        w∈A' = subst (λ u → u ∈ᵗ Aʟ .fst) (sym (memS-fst Aʟ w w∈A)) w∈A
```

<!--en-->
The hypothesis `R w z` becomes a membership of the ordered pair in the entry at `r` by the law `Rfill`{.Agda}, after `w` is rewritten as the underlying set of `wS`.
<!--zh-->
由定律 `Rfill`{.Agda}，在把 `w` 改写成 `wS` 的[底层]{.gloss}集合之后，假设 `R w z` 就成为有序对属于 `r` 处的项这一成员关系。
<!--ja-->
法則 `Rfill`{.Agda} により、`w` を `wS` の基礎集合として書き換えた後、仮定 `R w z` は順序対が `r` の項目に属するという所属になる。
<!--/-->

```agda
        hp : pr (wS .fst) (z .fst) ∈ᵗ (lookup r γ) .fst
        hp = Rfill wS z
          (subst (λ u → ⟨ R u (z .fst) ⟩) (sym (memS-fst Aʟ w w∈A)) hR)
```

<!--en-->
This membership is the satisfaction of `appAt (sh2 r) zero (suc zero)`{.Agda} in the environment `wS ∷ z ∷ γ`, because the adequacy theorem `appAt-adequate`{.Agda} equates the satisfaction with the membership of the pair. Hence `happ` is the membership transported along the reversed equation.
<!--zh-->
这个成员关系就是 `appAt (sh2 r) zero (suc zero)`{.Agda} 在环境 `wS ∷ z ∷ γ` 中的满足关系，因为充分性定理 `appAt-adequate`{.Agda} 把满足关系与有序对的成员关系等同起来。于是 `happ` 就是沿反向等式搬运的成员关系。
<!--ja-->
この所属は、環境 `wS ∷ z ∷ γ` における `appAt (sh2 r) zero (suc zero)`{.Agda} の充足にほかならない。妥当性定理 `appAt-adequate`{.Agda} が、充足を順序対の所属と等しいとするからである。したがって `happ` は、逆向きの等式に沿って運んだ所属である。
<!--/-->

```agda
        happ : ⟨ (wS ∷ z ∷ γ) ⊨̃ appAt (sh2 r) zero (suc zero) ⟩♯
        happ = subst ⟨_⟩♯
          (sym (appAt-adequate (sh2 r) zero (suc zero) (wS ∷ z ∷ γ))) hp
```

<!--en-->
**Lemma** (`PrecedesAt-in`{.Agda}) If `precedes R (Aʟ .fst) xv yv`{.Agda} holds, then `γ` satisfies `PrecedesAt r A x y`{.Agda}.
<!--zh-->
**引理** (`PrecedesAt-in`{.Agda}) 如果 `precedes R (Aʟ .fst) xv yv`{.Agda} 成立，则 `γ` 满足 `PrecedesAt r A x y`{.Agda}。
<!--ja-->
**補題** (`PrecedesAt-in`{.Agda}) `precedes R (Aʟ .fst) xv yv`{.Agda} が成り立つならば、`γ` は `PrecedesAt r A x y`{.Agda} を満たす。
<!--/-->

```agda
  PrecedesAt-in : ⟨ precedes R (Aʟ .fst) xv yv ⟩
                → ⟨ γ ⊨̃ PrecedesAt r A x y ⟩♯
  PrecedesAt-in = map♯ atZ
    where
```

<!--en-->
**Proof** Again `map♯`{.Agda} reduces the claim to a map `atZ` between witnesses, now from a set `z` of the hierarchy to an element of `S`{.Agda} with `Body`{.Agda}. The given witness consists of the memberships `z∈A` and `z∈y`, the non-membership `z∉x`, and the agreement `ag`. We repackage `z` as an element `zS`{.Agda} of `S`{.Agda} and rebuild these four components for it.
<!--zh-->
**证明** 同样由 `map♯`{.Agda} 把命题化为见证之间的映射 `atZ`，这次是从[层级]{.term-ref #hierarchy}的集合 `z` 到带 `Body`{.Agda} 的 `S`{.Agda} 的元素。给定的见证由成员关系 `z∈A` 与 `z∈y`、非成员关系 `z∉x` 以及一致性 `ag` 组成。我们把 `z` 重新打包成 `S`{.Agda} 的元素 `zS`{.Agda}，并为它重建这四个分量。
<!--ja-->
**証明** ここでも `map♯`{.Agda} が主張を証人の間の写像 `atZ` に帰着させる。今度は階層の集合 `z` から `Body`{.Agda} をもつ `S`{.Agda} の要素への写像である。与えられた証人は、所属 `z∈A` と `z∈y`、非所属 `z∉x`、一致 `ag` からなる。`z` を `S`{.Agda} の要素 `zS`{.Agda} として包み直し、それについてこの四つの成分を作り直す。
<!--/-->

```agda
    atZ : Σ[ z ∶ V♯ ] Witness R (Aʟ .fst) xv yv z
        → Σ[ z ∶ S ] Body z
    atZ (z , (z∈A , (z∈y , (z∉x , ag)))) =
      zS , (z∈A' , (z∈y' , (z∉x' , hag)))
      where
```

<!--en-->
The element `zS`{.Agda} is `z` packaged by `memS`{.Agda}, and `qz` records that its underlying set is `z`.
<!--zh-->
元素 `zS`{.Agda} 是由 `memS`{.Agda} 打包的 `z`，`qz` 记录它的[底层]{.gloss}集合是 `z`。
<!--ja-->
要素 `zS`{.Agda} は `memS`{.Agda} で包んだ `z` であり、`qz` はその基礎集合が `z` であることを記録する。
<!--/-->

```agda
      zS : S
      zS = memS Aʟ z z∈A
      qz : zS .fst ≡ z
      qz = memS-fst Aʟ z z∈A
```

<!--en-->
The two memberships are restated for `zS .fst`{.Agda} by transport along `qz`.
<!--zh-->
两个成员关系沿 `qz` 搬运，改述为关于 `zS .fst`{.Agda} 的陈述。
<!--ja-->
二つの所属は、`qz` に沿った輸送により `zS .fst`{.Agda} についての主張に言い換えられる。
<!--/-->

```agda
      z∈A' : zS .fst ∈ᵗ Aʟ .fst
      z∈A' = subst (λ u → u ∈ᵗ Aʟ .fst) (sym qz) z∈A
      z∈y' : zS .fst ∈ᵗ yv
      z∈y' = subst (λ u → u ∈ᵗ yv) (sym qz) z∈y
```

<!--en-->
The non-membership `z∉x'` does the same, and the formula expects its falsity lifted, so the result is wrapped by `lift`{.Agda}.
<!--zh-->
非成员关系 `z∉x'` 也如此处理，而公式期望的假是被提升的，所以结果要用 `lift`{.Agda} 包起来。
<!--ja-->
非所属 `z∉x'` も同様に扱う。論理式が期待する偽は持ち上げられたものなので、結果は `lift`{.Agda} で包む。
<!--/-->

```agda
      z∉x' : (zS .fst ∈ᵗ xv) → Lift {j = ℓ-suc ℓ} ⊥₀
      z∉x' h = lift (z∉x (subst (λ u → u ∈ᵗ xv) qz h))
```

<!--en-->
It remains to prove the type `Agreeing zS`{.Agda}. Let `w` be an element of `S`{.Agda} in `Aʟ`{.Agda} that satisfies the lookup, with proof `happ`. We answer with the agreement `ag` of the given witness at the underlying set of `w`, once its remaining hypothesis `hR` has been produced.
<!--zh-->
还需证明类型 `Agreeing zS`{.Agda}。设 `w` 是 `S`{.Agda} 中属于 `Aʟ`{.Agda} 且满足该查找的元素，其证明为 `happ`。我们用所给见证在 `w` 的[底层]{.gloss}集合处的一致性 `ag` 作答，前提是先得到它剩下的假设 `hR`。
<!--ja-->
残るのは型 `Agreeing zS`{.Agda} の証明である。`w` を `S`{.Agda} の要素で `Aʟ`{.Agda} に属し、参照を満たすものとし、その証明を `happ` とする。与えられた証人の、`w` の基礎集合での一致 `ag` で答える。そのためには、残りの仮定 `hR` を先に作る必要がある。
<!--/-->

```agda
      hag : Agreeing zS
      hag w w∈A happ = ag (w .fst) w∈A hR
        where
```

<!--en-->
The adequacy theorem `appAt-adequate`{.Agda} turns `happ` into the membership of the ordered pair of `w` and `zS`{.Agda} in the entry at `r`. The law `Rrep`{.Agda} reads this membership as `R`, and a transport along `qz` replaces `zS .fst`{.Agda} by `z`, which gives `hR`.
<!--zh-->
充分性定理 `appAt-adequate`{.Agda} 把 `happ` 变成 `w` 与 `zS`{.Agda} 的有序对属于 `r` 处的项这一成员关系。定律 `Rrep`{.Agda} 把这个成员关系读作 `R`，再沿 `qz` 搬运，把 `zS .fst`{.Agda} 换成 `z`，就得到 `hR`。
<!--ja-->
妥当性定理 `appAt-adequate`{.Agda} は、`happ` を `w` と `zS`{.Agda} の順序対が `r` の項目に属するという所属にする。法則 `Rrep`{.Agda} はこの所属を `R` として読み、`qz` に沿った輸送が `zS .fst`{.Agda} を `z` に置き換えて、`hR` が得られる。
<!--/-->

```agda
        hp : pr (w .fst) (zS .fst) ∈ᵗ (lookup r γ) .fst
        hp = subst ⟨_⟩♯ (appAt-adequate (sh2 r) zero (suc zero) (w ∷ zS ∷ γ)) happ
        hR : ⟨ R (w .fst) z ⟩
        hR = subst (λ u → ⟨ R (w .fst) u ⟩) qz (Rrep w zS hp)
```

</div>
</details>

<!--en-->
## Pairs of limit-stage elements

The set `codeOrder`{.Agda} will be cut out of a constructible set that contains the ordered pair of any two limit-stage elements. This section builds such a set. It starts by packaging an element of `Limit`{.Agda}, which is a set of the hierarchy with a membership proof, as an element of `S`{.Agda}, so that it can enter an environment.

**Construction** (`limitEl`{.Agda} `limitEl-fst`{.Agda})

- `limitEl`{.Agda} sends an element `a` of `Limit`{.Agda} to the same set as an element of `S`{.Agda}. It is constructible because it belongs to the constructible set `Lset ω`{.Agda}, by `Lset→isL`{.Agda}.
- `limitEl-fst`{.Agda} says that the underlying set of `limitEl a`{.Agda} is `a .fst`{.Agda}.
<!--zh-->
## 极限层元素的有序对

集合 `codeOrder`{.Agda} 将从一个包含任意两个极限层元素的有序对的可构造集合中截出。本节构造这样的集合。首先把 `Limit`{.Agda} 的元素 (它是[层级]{.term-ref #hierarchy}中的集合并附带一个成员关系证明) 打包成 `S`{.Agda} 的元素，使它能进入环境。

**构造** (`limitEl`{.Agda} `limitEl-fst`{.Agda})

- `limitEl`{.Agda} 把 `Limit`{.Agda} 的元素 `a` 送到作为 `S`{.Agda} 的元素的同一个集合。它属于可构造集合 `Lset ω`{.Agda}，因此由 `Lset→isL`{.Agda} 知是可构造的。
- `limitEl-fst`{.Agda} 说 `limitEl a`{.Agda} 的[底层]{.gloss}集合是 `a .fst`{.Agda}。
<!--ja-->
## 極限段階の要素の順序対

集合 `codeOrder`{.Agda} は、任意の二つの極限段階の要素の順序対を含む構成可能集合から切り出される。この節はそのような集合を作る。まず、`Limit`{.Agda} の要素、すなわち階層の集合と所属の証明の組を、環境に入れられるように `S`{.Agda} の要素として包む。

**構成** (`limitEl`{.Agda} `limitEl-fst`{.Agda})

- `limitEl`{.Agda} は `Limit`{.Agda} の要素 `a` を、同じ集合を `S`{.Agda} の要素としたものに送る。構成可能集合 `Lset ω`{.Agda} に属するので、`Lset→isL`{.Agda} により構成可能である。
- `limitEl-fst`{.Agda} は、`limitEl a`{.Agda} の基礎集合が `a .fst`{.Agda} であることを述べる。
<!--/-->

```agda
opaque
  limitEl : Limit → S
  limitEl a = a .fst , Lset→isL ω ω-ord (a .fst) (a .snd)

  limitEl-fst : (a : Limit) → (limitEl a) .fst ≡ a .fst
  limitEl-fst a = refl
```

<!--en-->
**Lemma** (`pairsBound`{.Agda}) There is a constructible set `D` that contains the ordered pair `pr (u .fst) (v .fst)`{.Agda} of any two elements `u` and `v` of `Limit`{.Agda}. The set is a container and not the exact collection of these pairs. Separation will later cut the exact collection out of it.
<!--zh-->
**引理** (`pairsBound`{.Agda}) 存在可构造集合 `D`，它含有 `Limit`{.Agda} 的任意两个元素 `u` 与 `v` 的有序对 `pr (u .fst) (v .fst)`{.Agda}。这个集合是容器，而不是这些有序对的精确汇集；稍后由分离从中截出精确的汇集。
<!--ja-->
**補題** (`pairsBound`{.Agda}) `Limit`{.Agda} の任意の二つの要素 `u` と `v` の順序対 `pr (u .fst) (v .fst)`{.Agda} を含む構成可能集合 `D` が存在する。この集合は容器であり、これらの対のちょうどの集まりではない。正確な集まりは、後で分出がそこから切り出す。
<!--/-->

```agda
pairsBound : Σ[ D ∶ S ] ((u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ D .fst)
pairsBound = d .fst , onPair
  where
```

<!--en-->
**Proof** The elements of `Lset ω`{.Agda} are indexed by the small type `⟪ Lset ω ⟫`{.Agda}. The function `ixL` sends an index to the corresponding element of `S`{.Agda}, constructible because it belongs to `Lset ω`{.Agda}.
<!--zh-->
**证明** `Lset ω`{.Agda} 的元素由小类型 `⟪ Lset ω ⟫`{.Agda} 做索引。函数 `ixL` 把索引送到 `S`{.Agda} 中对应的元素，它属于 `Lset ω`{.Agda}，因而是可构造的。
<!--ja-->
**証明** `Lset ω`{.Agda} の要素は小さな型 `⟪ Lset ω ⟫`{.Agda} で添字づけられる。関数 `ixL` は添字を `S`{.Agda} の対応する要素に送り、それは `Lset ω`{.Agda} に属するので構成可能である。
<!--/-->

```agda
  ixL : ⟪ Lset ω ⟫ → S
  ixL m = ⟪ Lset ω ⟫↪ m , Lset→isL ω ω-ord (⟪ Lset ω ⟫↪ m) (member (Lset ω) m)
```

<!--en-->
A pair of indices determines the internal ordered pair of the two elements, and these pairs form a family indexed by the small type `⟪ Lset ω ⟫ × ⟪ Lset ω ⟫`{.Agda}. The lemma `smallDom`{.Agda} places all members of such a family in one constructible set `d`.
<!--zh-->
一对索引决定两个元素的内部有序对，这些有序对构成以小类型 `⟪ Lset ω ⟫ × ⟪ Lset ω ⟫`{.Agda} 为索引的族。引理 `smallDom`{.Agda} 把这样的族的所有成员放进同一个可构造集合 `d`。
<!--ja-->
添字の対は二つの要素の内部の順序対を定め、これらの対は小さな型 `⟪ Lset ω ⟫ × ⟪ Lset ω ⟫`{.Agda} で添字づけられた族をなす。補題 `smallDom`{.Agda} は、このような族のすべての値を一つの構成可能集合 `d` に入れる。
<!--/-->

```agda
  d : Σ[ D ∶ S ] ((p : ⟪ Lset ω ⟫ × ⟪ Lset ω ⟫)
                  → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
  d = smallDom (⟪ Lset ω ⟫ × ⟪ Lset ω ⟫) (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))
```

<!--en-->
Now let `u` and `v` be elements of `Limit`{.Agda}. The membership of `u` in `Lset ω`{.Agda} gives an index with image `u`, by `∈-asFiber`{.Agda}, and likewise for `v`. At these two indices the family has the value whose underlying set is the pair of `u` and `v`, by `prʟ-fst`{.Agda} and the two equations of the indices. Transporting the membership of that value in `d` along this equation shows that the pair of `u` and `v` belongs to `d`.
<!--zh-->
现在设 `u` 与 `v` 是 `Limit`{.Agda} 的元素。`u` 属于 `Lset ω`{.Agda}，由 `∈-asFiber`{.Agda} 给出一个像为 `u` 的索引，`v` 同理。在这两个索引处，族的取值的[底层]{.gloss}集合是 `u` 与 `v` 的有序对，这由 `prʟ-fst`{.Agda} 与两个索引的等式得到。沿这条等式搬运该取值属于 `d` 的成员关系，就得到 `u` 与 `v` 的有序对属于 `d`。
<!--ja-->
さて `u` と `v` を `Limit`{.Agda} の要素とする。`u` が `Lset ω`{.Agda} に属することから、`∈-asFiber`{.Agda} により像が `u` である添字が得られ、`v` についても同様である。この二つの添字で、族の値の基礎集合は `prʟ-fst`{.Agda} と二つの添字の等式により `u` と `v` の順序対になる。その値が `d` に属するという所属をこの等式に沿って運ぶと、`u` と `v` の順序対が `d` に属することが分かる。
<!--/-->

```agda
  onPair : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ (d .fst) .fst
  onPair u v = subst (λ t → t ∈ᵗ (d .fst) .fst)
    (prʟ-fst (ixL (fu .fst)) (ixL (fv .fst)) ∙ cong₂ pr (fu .snd) (fv .snd))
    (d .snd (fu .fst , fv .fst))
```

<!--en-->
The two indices are obtained from the memberships once, as `fu` and `fv`.
<!--zh-->
两个索引只从成员关系取一次，记作 `fu` 与 `fv`。
<!--ja-->
二つの添字は所属から一度だけ取り出し、`fu` と `fv` とする。
<!--/-->

```agda
    where
    fu = ∈-asFiber {z = u .fst} {v = Lset ω} (u .snd)
    fv = ∈-asFiber {z = v .fst} {v = Lset ω} (v .snd)
```

<!--en-->
**Fact** (`firstStageBound`{.Agda}) If `k` is the first-appearance stage of `a`, then `a` belongs to the stage `finiteStage k`{.Agda}. This is the first component of the proof of `IsFirstStage`{.Agda}, and the next section uses it to supply the stage that the finite-stage formula requires.
<!--zh-->
**事实** (`firstStageBound`{.Agda}) 如果 `k` 是 `a` 的首现层，则 `a` 属于[层]{.term-ref #stage} `finiteStage k`{.Agda}。这是 `IsFirstStage`{.Agda} 的证明的第一个分量，下一节用它提供有限层公式所要求的[层]{.term-ref #stage}。
<!--ja-->
**事実** (`firstStageBound`{.Agda}) `k` が `a` の水準ならば、`a` は段階 `finiteStage k`{.Agda} に属する。これは `IsFirstStage`{.Agda} の証明の第一成分であり、次の節はこれを使って、有限段階の論理式が要求する段階を供給する。
<!--/-->

```agda
firstStageBound : (a : Limit) (k : ℕ) → IsFirstStage a k → a .fst ∈ᵗ finiteStage k
firstStageBound a k lk = lk .fst
```

<!--en-->
## The described order and its code

The comparison inside a finite stage is the only ingredient that is not built here. It enters as a parameter of the module `Described`{.Agda}, in the form of a formula `BeforeAt`{.Agda} and two laws that say it describes `before`{.Agda} correctly. For a position `b` whose entry is the numeral `# m`{.Agda} and positions `x` and `y` whose entries belong to `finiteStage m`{.Agda}, the law `BeforeAt-in`{.Agda} turns `before m`{.Agda} on the two entries into satisfaction of `BeforeAt b x y`{.Agda}, and `BeforeAt-out`{.Agda} turns satisfaction back into `before m`{.Agda}. Everything that follows in this module depends on the formula only through these two laws.
<!--zh-->
## 被描述的序及其码

在有限层内部的比较是这里唯一不被构造的要素。它作为模块 `Described`{.Agda} 的参数进入，形式是一条公式 `BeforeAt`{.Agda} 加两条说明它正确描述 `before`{.Agda} 的定律。对位置 `b` (其项是数码 `# m`{.Agda}) 以及位置 `x` 与 `y` (其项属于 `finiteStage m`{.Agda})，定律 `BeforeAt-in`{.Agda} 把这两项上的 `before m`{.Agda} 化为 `BeforeAt b x y`{.Agda} 的满足，而 `BeforeAt-out`{.Agda} 把满足化回 `before m`{.Agda}。本模块接下来的一切，都只通过这两条定律依赖该公式。
<!--ja-->
## 記述された順序とその符号

有限段階の内部での比較が、ここで構成されない唯一の要素である。それはモジュール `Described`{.Agda} の引数として入り、論理式 `BeforeAt`{.Agda} と、それが `before`{.Agda} を正しく記述することを述べる二つの法則からなる。項目が数項 `# m`{.Agda} である位置 `b` と、項目が `finiteStage m`{.Agda} に属する位置 `x` と `y` について、法則 `BeforeAt-in`{.Agda} は二つの項目についての `before m`{.Agda} を `BeforeAt b x y`{.Agda} の充足に変え、`BeforeAt-out`{.Agda} は充足を `before m`{.Agda} に戻す。このモジュールの以下のすべては、この二つの法則を通してのみ論理式に依存する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Described
  (BeforeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n)
  (BeforeAt-in : ∀ {n} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
               → (lookup b γ) .fst ≡ # m
               → (lookup x γ) .fst ∈ᵗ finiteStage m
               → (lookup y γ) .fst ∈ᵗ finiteStage m
               → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
               → ⟨ γ ⊨̃ BeforeAt b x y ⟩♯)
  (BeforeAt-out : ∀ {n} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
                → (lookup b γ) .fst ≡ # m
                → (lookup x γ) .fst ∈ᵗ finiteStage m
                → (lookup y γ) .fst ∈ᵗ finiteStage m
                → ⟨ γ ⊨̃ BeforeAt b x y ⟩♯
                → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`LimitOrdAt`{.Agda}) The formula `LimitOrdAt x y`{.Agda} is a disjunction whose two alternatives mirror the two cases of `u ≺ˡ v`{.Agda}. The definition is opaque. Only the proofs of correctness below, which unfold it, look inside.
<!--zh-->
**定义** (`LimitOrdAt`{.Agda}) 公式 `LimitOrdAt x y`{.Agda} 是一个析取，它的两个分支对应 `u ≺ˡ v`{.Agda} 的两种情形。该定义是不透明的，只有下面展开它的正确性证明才看到其内部。
<!--ja-->
**定義** (`LimitOrdAt`{.Agda}) 論理式 `LimitOrdAt x y`{.Agda} は論理和であり、その二つの選択肢は `u ≺ˡ v`{.Agda} の二つの場合に対応する。定義は不透明であり、これを展開する以下の正しさの証明だけがその内部を見る。
<!--/-->

```agda
  opaque
    LimitOrdAt : ∀ {n} → Fin n → Fin n → Formula S n
    LimitOrdAt x y =
```

<!--en-->
The first alternative says that the first-appearance stage of the entry at `x` is smaller than the first-appearance stage of the entry at `y`. Two existential quantifiers bind the first-appearance stage `c` of `x` at position `suc zero`{.Agda} and the first-appearance stage `d` of `y` at position `zero`{.Agda}, so `x` and `y` are at `sh2 x` and `sh2 y`. The formula requires that `c` is the first-appearance stage of `x`, that `d` is the first-appearance stage of `y`, and that `c` belongs to `d`. For numerals, membership is the strict order of natural numbers.
<!--zh-->
第一个分支说 `x` 处的项的首现层小于 `y` 处的项的首现层。两个存在量词在位置 `suc zero`{.Agda} 绑定 `x` 的首现层 `c`，在位置 `zero`{.Agda} 绑定 `y` 的首现层 `d`，所以 `x` 与 `y` 位于 `sh2 x` 与 `sh2 y`。公式要求 `c` 是 `x` 的首现层，`d` 是 `y` 的首现层，并且 `c` 属于 `d`。对数码而言，成员关系就是自然数的严格序。
<!--ja-->
第一の選択肢は、`x` の項目の水準が `y` の項目の水準より小さいことを述べる。二つの存在量化子が `x` の水準 `c` を位置 `suc zero`{.Agda} に、`y` の水準 `d` を位置 `zero`{.Agda} に束縛するので、`x` と `y` は `sh2 x` と `sh2 y` にある。論理式は、`c` が `x` の水準、`d` が `y` の水準であり、`c` が `d` に属することを要求する。数項については、所属は自然数の狭義の順序である。
<!--/-->

```agda
      ∃̇ ( ∃̇ ( FirstStageAt (suc zero) (sh2 x)
             ∧̇ ( FirstStageAt zero (sh2 y) ∧̇ (var (suc zero) ∈̇ var zero) ) ) )
```

<!--en-->
The second alternative says that the two first-appearance stages agree and that the entries compare at the common first-appearance stage. One existential quantifier binds the common first-appearance stage `c` at position `zero`{.Agda}, and `x` and `y` are at `suc x` and `suc y`. The formula requires that `c` is the first-appearance stage of both entries and that `BeforeAt c x y`{.Agda} holds, which is where the parameter enters.
<!--zh-->
第二个分支说两个首现层相等，并且两项在共同的首现层上比较。一个存在量词在位置 `zero`{.Agda} 绑定共同的首现层 `c`，`x` 与 `y` 位于 `suc x` 与 `suc y`。公式要求 `c` 是两项的首现层，并且 `BeforeAt c x y`{.Agda} 成立，参数就在这里进入。
<!--ja-->
第二の選択肢は、二つの水準が等しく、二つの項目が共通の水準で比較されることを述べる。一つの存在量化子が共通の水準 `c` を位置 `zero`{.Agda} に束縛し、`x` と `y` は `suc x` と `suc y` にある。論理式は、`c` が両方の項目の水準であり、`BeforeAt c x y`{.Agda} が成り立つことを要求する。引数が入るのはここである。
<!--/-->

```agda
      ∨̇ ∃̇ ( FirstStageAt zero (suc x)
           ∧̇ ( FirstStageAt zero (suc y) ∧̇ BeforeAt zero (suc x) (suc y) ) )
```

<!--en-->
The correctness of `LimitOrdAt`{.Agda} is proved for two limit-stage elements `u` and `v`, with first-appearance stages `ku` and `kv`, whose underlying sets are the entries at `x` and `y`. The module `Order`{.Agda} fixes these data. The equations `qx` and `qy` identify the entries with `u .fst` and `v .fst`.
<!--zh-->
`LimitOrdAt`{.Agda} 的正确性是对两个极限层元素 `u` 与 `v` 证明的，它们的首现层是 `ku` 与 `kv`，[底层]{.gloss}集合是 `x` 与 `y` 处的项。模块 `Order`{.Agda} 固定这些数据，等式 `qx` 与 `qy` 把这两项与 `u .fst` 及 `v .fst` 等同起来。
<!--ja-->
`LimitOrdAt`{.Agda} の正しさは、水準が `ku` と `kv` で、基礎集合が `x` と `y` の項目である二つの極限段階の要素 `u` と `v` について証明される。モジュール `Order`{.Agda} がこれらのデータを固定する。等式 `qx` と `qy` が、二つの項目を `u .fst` と `v .fst` に同一視する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Order {n : ℕ} (x y : Fin n) (γ : Vec S n)
               (u v : Limit) (ku kv : ℕ)
               (lu : IsFirstStage u ku) (lv : IsFirstStage v kv)
               (qx : (lookup x γ) .fst ≡ u .fst)
               (qy : (lookup y γ) .fst ≡ v .fst)
               where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The correctness of the first-appearance-stage formula for `u` and for `v` is available as the modules `Lu` and `Lv`.
<!--zh-->
首现层公式对 `u` 与 `v` 的正确性，以模块 `Lu` 与 `Lv` 的形式可用。
<!--ja-->
水準の論理式の `u` と `v` についての正しさは、モジュール `Lu` と `Lv` として使える。
<!--/-->

```agda
    private module Lu = FirstStage u ku lu
    private module Lv = FirstStage v kv lv
```

<!--en-->
Each alternative of the formula has a type of witnesses. For the first, `Split c d`{.Agda} consists of the proof that `c` is the first-appearance stage of the entry at `x`, the proof that `d` is the first-appearance stage of the entry at `y`, and the membership of `c` in `d`. The environment is `d ∷ c ∷ γ`, which is why the positions are `suc zero`{.Agda} for `c` and `sh2 x` for `x`.
<!--zh-->
公式的每个分支都有一个见证的类型。对第一个分支，`Split c d`{.Agda} 由三部分组成：`c` 是 `x` 处的项的首现层的证明，`d` 是 `y` 处的项的首现层的证明，以及 `c` 属于 `d`。环境是 `d ∷ c ∷ γ`，所以 `c` 的位置是 `suc zero`{.Agda}，`x` 的位置是 `sh2 x`。
<!--ja-->
公式の各選択肢には証人の型がある。第一のものについて、`Split c d`{.Agda} は、`c` が `x` の項目の水準であるという証明、`d` が `y` の項目の水準であるという証明、および `c` が `d` に属することからなる。環境は `d ∷ c ∷ γ` なので、`c` の位置は `suc zero`{.Agda}、`x` の位置は `sh2 x` である。
<!--/-->

```agda
    private
      Split : S → S → Type (ℓ-suc ℓ)
      Split c d = ⟨ (d ∷ c ∷ γ) ⊨̃ FirstStageAt (suc zero) (sh2 x) ⟩♯
                × ( ⟨ (d ∷ c ∷ γ) ⊨̃ FirstStageAt zero (sh2 y) ⟩♯
                  × (c .fst ∈ᵗ d .fst) )
```

<!--en-->
For the second alternative, `Same c`{.Agda} consists of the proofs that `c` is the first-appearance stage of both entries and the proof that `BeforeAt`{.Agda} holds for them.
<!--zh-->
对第二个分支，`Same c`{.Agda} 由 `c` 是两项的首现层的证明，以及这两项满足 `BeforeAt`{.Agda} 的证明组成。
<!--ja-->
第二の選択肢について、`Same c`{.Agda} は、`c` が両方の項目の水準であるという証明と、それらについて `BeforeAt`{.Agda} が成り立つという証明からなる。
<!--/-->

```agda
      Same : S → Type (ℓ-suc ℓ)
      Same c = ⟨ (c ∷ γ) ⊨̃ FirstStageAt zero (suc x) ⟩♯
             × ( ⟨ (c ∷ γ) ⊨̃ FirstStageAt zero (suc y) ⟩♯
               × ⟨ (c ∷ γ) ⊨̃ BeforeAt zero (suc x) (suc y) ⟩♯ )
```

<!--en-->
**Lemma** (`split-in`{.Agda}) If `ku < kv`{.Agda}, then the numerals `numS ku`{.Agda} and `numS kv`{.Agda} are witnesses of `Split`{.Agda}. The first component says that `numS ku`{.Agda} is the first-appearance stage of `x`. It is the lemma `FirstStageAt-in`{.Agda} of the module `Lu`, applied in the environment `numS kv ∷ numS ku ∷ γ`, where the entry at `suc zero`{.Agda} has underlying set `# ku`{.Agda} by `numS-fst`{.Agda}.
<!--zh-->
**引理** (`split-in`{.Agda}) 若 `ku < kv`{.Agda}，则数码 `numS ku`{.Agda} 与 `numS kv`{.Agda} 是 `Split`{.Agda} 的见证。第一个分量说 `numS ku`{.Agda} 是 `x` 的首现层。这是模块 `Lu` 的引理 `FirstStageAt-in`{.Agda}，应用于环境 `numS kv ∷ numS ku ∷ γ`，其中 `suc zero`{.Agda} 处的项的[底层]{.gloss}集合由 `numS-fst`{.Agda} 是 `# ku`{.Agda}。
<!--ja-->
**補題** (`split-in`{.Agda}) `ku < kv`{.Agda} ならば、数項 `numS ku`{.Agda} と `numS kv`{.Agda} は `Split`{.Agda} の証人である。第一の成分は `numS ku`{.Agda} が `x` の水準であることを述べる。これはモジュール `Lu` の補題 `FirstStageAt-in`{.Agda} を環境 `numS kv ∷ numS ku ∷ γ` で適用したものであり、`suc zero`{.Agda} の項目の基礎集合は `numS-fst`{.Agda} により `# ku`{.Agda} である。
<!--/-->

```agda
      split-in : ku < kv → Split (numS ku) (numS kv)
      split-in hlt =
          Lu.FirstStageAt-in (suc zero) (sh2 x) (numS kv ∷ numS ku ∷ γ)
            (numS-fst ku) qx
```

<!--en-->
The second component says that `numS kv`{.Agda} is the first-appearance stage of `y`, by the same lemma for `v` in the module `Lv`.
<!--zh-->
第二个分量说 `numS kv`{.Agda} 是 `y` 的首现层，由模块 `Lv` 中对 `v` 的同一引理得到。
<!--ja-->
第二の成分は `numS kv`{.Agda} が `y` の水準であることを述べ、モジュール `Lv` の `v` についての同じ補題から得られる。
<!--/-->

```agda
        , ( Lv.FirstStageAt-in zero (sh2 y) (numS kv ∷ numS ku ∷ γ)
              (numS-fst kv) qy
```

<!--en-->
The third component is the membership of `numS ku`{.Agda} in `numS kv`{.Agda}. It follows from `#mono`{.Agda}, which turns `ku < kv`{.Agda} into the membership of `# ku`{.Agda} in `# kv`{.Agda}, after the two underlying sets are renamed with `numS-fst`{.Agda}.
<!--zh-->
第三个分量是 `numS ku`{.Agda} 属于 `numS kv`{.Agda}。这由 `#mono`{.Agda} 得出：它把 `ku < kv`{.Agda} 化为 `# ku`{.Agda} 属于 `# kv`{.Agda}，再用 `numS-fst`{.Agda} 改写两个[底层]{.gloss}集合。
<!--ja-->
第三の成分は `numS ku`{.Agda} が `numS kv`{.Agda} に属することである。これは `#mono`{.Agda} から従い、`ku < kv`{.Agda} を `# ku`{.Agda} の `# kv`{.Agda} への所属にしたうえで、二つの基礎集合を `numS-fst`{.Agda} で書き換える。
<!--/-->

```agda
          , subst2 (λ s t → s ∈ᵗ t) (sym (numS-fst ku)) (sym (numS-fst kv))
              (#mono ku kv hlt) )
```

<!--en-->
**Lemma** (`same-in`{.Agda}) If the first-appearance stages agree, `e : kv ≡ ku`, and `before ku`{.Agda} holds for `u` and `v`, then `numS ku`{.Agda} is a witness of `Same`{.Agda}. Its first component says that it is the first-appearance stage of `x`, as before.
<!--zh-->
**引理** (`same-in`{.Agda}) 若两个首现层相等，`e : kv ≡ ku`，并且 `before ku`{.Agda} 对 `u` 与 `v` 成立，则 `numS ku`{.Agda} 是 `Same`{.Agda} 的见证。它的第一个分量说它是 `x` 的首现层，与前面相同。
<!--ja-->
**補題** (`same-in`{.Agda}) 水準が等しく `e : kv ≡ ku` で、`u` と `v` について `before ku`{.Agda} が成り立つならば、`numS ku`{.Agda} は `Same`{.Agda} の証人である。その第一の成分は、先ほどと同様、それが `x` の水準であることを述べる。
<!--/-->

```agda
      same-in : (e : kv ≡ ku)
              → ⟨ before ku (u .fst) (v .fst) ⟩ → Same (numS ku)
      same-in e h =
          Lu.FirstStageAt-in zero (suc x) (numS ku ∷ γ) (numS-fst ku) qx
```

<!--en-->
The second component says that `numS ku`{.Agda} is also the first-appearance stage of `y`. The first-appearance-stage proof of `v` is for `kv`, so it is transported along `e` to the proof `lv'`, which is defined at the end of the proof.
<!--zh-->
第二个分量说 `numS ku`{.Agda} 也是 `y` 的首现层。`v` 的首现层证明针对 `kv`，所以沿 `e` 搬运成证明 `lv'`，它在这个证明的末尾定义。
<!--ja-->
第二の成分は、`numS ku`{.Agda} が `y` の水準でもあることを述べる。`v` の水準の証明は `kv` についてのものなので、`e` に沿って証明 `lv'` に運ぶ。これはこの証明の末尾で定義される。
<!--/-->

```agda
        , ( FirstStage.FirstStageAt-in v ku lv' zero (suc y) (numS ku ∷ γ)
              (numS-fst ku) qy
```

<!--en-->
The third component is the parameter law `BeforeAt-in`{.Agda} at the numeral `ku`. Its premises are the equation for the entry of `b`, which is `numS-fst ku`{.Agda}, and the two memberships of the entries at `x` and `y` in `finiteStage ku`{.Agda}. The first comes from `firstStageBound`{.Agda} for `u`, transported along `qx`.
<!--zh-->
第三个分量是参数定律 `BeforeAt-in`{.Agda} 在数码 `ku` 处的应用。它的前提是关于 `b` 处的项的等式，即 `numS-fst ku`{.Agda}，以及 `x` 与 `y` 处的项属于 `finiteStage ku`{.Agda} 的两个成员关系。第一个来自 `u` 的 `firstStageBound`{.Agda}，沿 `qx` 搬运。
<!--ja-->
第三の成分は、数項 `ku` での引数の法則 `BeforeAt-in`{.Agda} である。その前提は、`b` の項目についての等式、すなわち `numS-fst ku`{.Agda} と、`x` と `y` の項目が `finiteStage ku`{.Agda} に属するという二つの所属である。第一のものは `u` についての `firstStageBound`{.Agda} を `qx` に沿って運んで得られる。
<!--/-->

```agda
          , BeforeAt-in zero (suc x) (suc y) (numS ku ∷ γ) ku (numS-fst ku)
              (subst (λ t → t ∈ᵗ finiteStage ku) (sym qx)
                (firstStageBound u ku lu))
```

<!--en-->
The second membership comes from `firstStageBound`{.Agda} for `v` at the first-appearance stage `ku`, using `lv'`, transported along `qy`. The last premise is `before ku`{.Agda} on the entries, which is the hypothesis `h` rewritten along `qx` and `qy`.
<!--zh-->
第二个成员关系来自 `v` 在首现层 `ku` 处的 `firstStageBound`{.Agda}，使用 `lv'`，沿 `qy` 搬运。最后一个前提是这两项上的 `before ku`{.Agda}，它就是假设 `h` 沿 `qx` 与 `qy` 改写的结果。
<!--ja-->
第二の所属は、`lv'` を使った水準 `ku` での `v` についての `firstStageBound`{.Agda} を `qy` に沿って運んで得られる。最後の前提は二つの項目についての `before ku`{.Agda} であり、これは仮定 `h` を `qx` と `qy` に沿って書き換えたものである。
<!--/-->

```agda
              (subst (λ t → t ∈ᵗ finiteStage ku) (sym qy)
                (firstStageBound v ku lv'))
              (subst2 (λ s t → ⟨ before ku s t ⟩) (sym qx) (sym qy) h) )
```

<!--en-->
The first-appearance-stage proof of `v` at `ku` is the proof `lv`, rewritten along the equation `e`.
<!--zh-->
`v` 在 `ku` 处的首现层证明，是沿等式 `e` 改写的证明 `lv`。
<!--ja-->
`ku` での `v` の水準の証明は、等式 `e` に沿って書き換えた証明 `lv` である。
<!--/-->

```agda
        where
        lv' : IsFirstStage v ku
        lv' = subst (IsFirstStage v) e lv
```

<!--en-->
**Lemma** (`split-out`{.Agda}) A witness of `Split c d`{.Agda} gives `ku < kv`{.Agda}. The witness identifies `c` as the first-appearance stage of `x` and `d` as the first-appearance stage of `y`. Since `u` and `v` have the first-appearance stages `ku` and `kv`, the outward lemma `FirstStageAt-out`{.Agda} of the modules `Lu` and `Lv` says that `c` is `# ku`{.Agda} and `d` is `# kv`{.Agda}. The membership of `c` in `d` is then the membership of `# ku`{.Agda} in `# kv`{.Agda}, and `#∈#-elim`{.Agda} converts it to `ku < kv`{.Agda}.
<!--zh-->
**引理** (`split-out`{.Agda}) `Split c d`{.Agda} 的见证给出 `ku < kv`{.Agda}。该见证把 `c` 确定为 `x` 的首现层，把 `d` 确定为 `y` 的首现层。因为 `u` 与 `v` 的首现层是 `ku` 与 `kv`，模块 `Lu` 与 `Lv` 的反向引理 `FirstStageAt-out`{.Agda} 说 `c` 是 `# ku`{.Agda}，`d` 是 `# kv`{.Agda}。于是 `c` 属于 `d` 就是 `# ku`{.Agda} 属于 `# kv`{.Agda}，而 `#∈#-elim`{.Agda} 把它化为 `ku < kv`{.Agda}。
<!--ja-->
**補題** (`split-out`{.Agda}) `Split c d`{.Agda} の証人は `ku < kv`{.Agda} を与える。この証人は、`c` を `x` の水準、`d` を `y` の水準と定める。`u` と `v` の水準は `ku` と `kv` なので、モジュール `Lu` と `Lv` の逆向きの補題 `FirstStageAt-out`{.Agda} により、`c` は `# ku`{.Agda}、`d` は `# kv`{.Agda} である。すると `c` の `d` への所属は `# ku`{.Agda} の `# kv`{.Agda} への所属であり、`#∈#-elim`{.Agda} がそれを `ku < kv`{.Agda} に変える。
<!--/-->

```agda
      split-out : (c d : S) → Split c d → ku < kv
      split-out c d (hx , (hy , hlt)) =
        #∈#-elim ku kv (subst2 (λ s t → s ∈ᵗ t) qc qd hlt)
        where
```

<!--en-->
The two equations `qc` and `qd` are the outward lemma at the positions of `c` and `d`.
<!--zh-->
两条等式 `qc` 与 `qd` 是反向引理在 `c` 与 `d` 的位置处的应用。
<!--ja-->
二つの等式 `qc` と `qd` は、逆向きの補題を `c` と `d` の位置で適用したものである。
<!--/-->

```agda
        qc : c .fst ≡ # ku
        qc = Lu.FirstStageAt-out (suc zero) (sh2 x) (d ∷ c ∷ γ) hx qx
        qd : d .fst ≡ # kv
        qd = Lv.FirstStageAt-out zero (sh2 y) (d ∷ c ∷ γ) hy qy
```

<!--en-->
**Lemma** (`same-out`{.Agda}) A witness of `Same c`{.Agda} gives a pair: the equation of first-appearance stages `e : kv ≡ ku` and the comparison `before ku`{.Agda} of `u` and `v`. The witness says that `c` is the first-appearance stage of both entries and that `BeforeAt`{.Agda} holds for them.
<!--zh-->
**引理** (`same-out`{.Agda}) `Same c`{.Agda} 的见证给出一个序对：首现层的等式 `e : kv ≡ ku` 与 `u`、`v` 上的比较 `before ku`{.Agda}。该见证说 `c` 是两项的首现层，并且这两项满足 `BeforeAt`{.Agda}。
<!--ja-->
**補題** (`same-out`{.Agda}) `Same c`{.Agda} の証人は対を与える。水準の等式 `e : kv ≡ ku` と、`u` と `v` についての比較 `before ku`{.Agda} である。この証人は、`c` が両方の項目の水準であり、それらについて `BeforeAt`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
      same-out : (c : S) → Same c
               → (kv ≡ ku) × ⟨ before ku (u .fst) (v .fst) ⟩
      same-out c (hx , (hy , hb)) = e , below
        where
```

<!--en-->
As before, the outward lemma `FirstStageAt-out`{.Agda} gives `c ≡ # ku`{.Agda} for the entry at `x`, and it gives `c ≡ # kv`{.Agda} for the entry at `y`.
<!--zh-->
同前，反向引理 `FirstStageAt-out`{.Agda} 对 `x` 处的项给出 `c ≡ # ku`{.Agda}，对 `y` 处的项给出 `c ≡ # kv`{.Agda}。
<!--ja-->
先ほどと同様、逆向きの補題 `FirstStageAt-out`{.Agda} は、`x` の項目について `c ≡ # ku`{.Agda}、`y` の項目について `c ≡ # kv`{.Agda} を与える。
<!--/-->

```agda
        qc : c .fst ≡ # ku
        qc = Lu.FirstStageAt-out zero (suc x) (c ∷ γ) hx qx
        qc' : c .fst ≡ # kv
        qc' = Lv.FirstStageAt-out zero (suc y) (c ∷ γ) hy qy
```

<!--en-->
The two numerals are therefore equal, and `#-inj′`{.Agda} gives the equation of first-appearance stages `e`. The law `BeforeAt-out`{.Agda} at the numeral `ku` also needs the entries at `x` and `y` to belong to `finiteStage ku`{.Agda}. For `x` this is `firstStageBound`{.Agda} for `u`, moved to the entry along `qx`.
<!--zh-->
于是这两个数码相等，`#-inj′`{.Agda} 给出首现层的等式 `e`。数码 `ku` 处的定律 `BeforeAt-out`{.Agda} 还需要 `x` 与 `y` 处的项属于 `finiteStage ku`{.Agda}。对 `x`，这就是 `u` 的 `firstStageBound`{.Agda}，沿 `qx` 移到该项上。
<!--ja-->
したがって二つの数項は等しく、`#-inj′`{.Agda} が水準の等式 `e` を与える。数項 `ku` での法則 `BeforeAt-out`{.Agda} には、`x` と `y` の項目が `finiteStage ku`{.Agda} に属することも必要である。`x` については、これは `u` の `firstStageBound`{.Agda} を `qx` に沿って項目へ移したものである。
<!--/-->

```agda
        e : kv ≡ ku
        e = sym (#-inj′ (sym qc ∙ qc'))
        xIn : (lookup x γ) .fst ∈ᵗ finiteStage ku
        xIn = subst (λ t → t ∈ᵗ finiteStage ku) (sym qx) (firstStageBound u ku lu)
```

<!--en-->
For `y` the membership is `firstStageBound`{.Agda} for `v`, whose first-appearance-stage proof is transported along `e`, and then moved along `qy`.
<!--zh-->
对 `y`，成员关系是 `v` 的 `firstStageBound`{.Agda}，其首现层证明沿 `e` 搬运，再沿 `qy` 移动。
<!--ja-->
`y` についての所属は `v` の `firstStageBound`{.Agda} であり、その水準の証明を `e` に沿って運び、さらに `qy` に沿って移す。
<!--/-->

```agda
        yIn : (lookup y γ) .fst ∈ᵗ finiteStage ku
        yIn = subst (λ t → t ∈ᵗ finiteStage ku) (sym qy)
          (firstStageBound v ku (subst (IsFirstStage v) e lv))
```

<!--en-->
The law `BeforeAt-out`{.Agda} at the numeral `ku` turns `hb` into `before ku`{.Agda} for the entries. The last step rewrites the entries to `u .fst`{.Agda} and `v .fst`{.Agda} along `qx` and `qy`.
<!--zh-->
定律 `BeforeAt-out`{.Agda} 在数码 `ku` 处把 `hb` 化为这两项上的 `before ku`{.Agda}。最后一步沿 `qx` 与 `qy` 把这两项改写为 `u .fst`{.Agda} 与 `v .fst`{.Agda}。
<!--ja-->
数項 `ku` での法則 `BeforeAt-out`{.Agda} は、`hb` を二つの項目についての `before ku`{.Agda} にする。最後の段階は、`qx` と `qy` に沿って二つの項目を `u .fst`{.Agda} と `v .fst`{.Agda} に書き換える。
<!--/-->

```agda
        below : ⟨ before ku (u .fst) (v .fst) ⟩
        below = subst2 (λ s t → ⟨ before ku s t ⟩) qx qy
          (BeforeAt-out zero (suc x) (suc y) (c ∷ γ) ku qc xIn yIn hb)
```

<!--en-->
**Lemma** (`LimitOrdAt-in`{.Agda}) If `u ≺ˡ v`{.Agda}, then `γ` satisfies `LimitOrdAt x y`{.Agda}. The proof is in a block that unfolds the opaque definition of the formula.
<!--zh-->
**引理** (`LimitOrdAt-in`{.Agda}) 如果 `u ≺ˡ v`{.Agda}，则 `γ` 满足 `LimitOrdAt x y`{.Agda}。证明在一个展开该公式不透明定义的块中。
<!--ja-->
**補題** (`LimitOrdAt-in`{.Agda}) `u ≺ˡ v`{.Agda} ならば、`γ` は `LimitOrdAt x y`{.Agda} を満たす。証明は、この論理式の不透明な定義を展開するブロックの中にある。
<!--/-->

```agda
    opaque
      unfolding LimitOrdAt

      LimitOrdAt-in : u ≺ˡ v → ⟨ γ ⊨̃ LimitOrdAt x y ⟩♯
```

<!--en-->
**Proof** The hypothesis `h` is a sheaf existential over first-appearance stages, and `≺-at`{.Agda} specializes it to the given first-appearance stages `ku` and `kv`: it yields a sheaf existential of the two cases of the order. The goal `γ ⊨̃ LimitOrdAt x y`{.Agda} is a truth value, so `recΩ`{.Agda} eliminates the sheaf existential into it, and it remains to treat the two cases by the function `decide-in`.
<!--zh-->
**证明** 假设 `h` 是对首现层的层化存在量化，`≺-at`{.Agda} 把它特化到给定的首现层 `ku` 与 `kv`：得到序的两种情形的层化存在量化。目标 `γ ⊨̃ LimitOrdAt x y`{.Agda} 是真值，所以 `recΩ`{.Agda} 把层化存在量化消去到其中，剩下用函数 `decide-in` 处理两种情形。
<!--ja-->
**証明** 仮定 `h` は水準についての層化存在量化であり、`≺-at`{.Agda} はそれを与えられた水準 `ku` と `kv` に特化して、順序の二つの場合についての層化存在量化を与える。目標 `γ ⊨̃ LimitOrdAt x y`{.Agda} は真理値なので、`recΩ`{.Agda} が層化存在量化をその中へ除去し、残りは二つの場合を関数 `decide-in` で扱うことである。
<!--/-->

```agda
      LimitOrdAt-in h = recΩ (γ ⊨̃ LimitOrdAt x y) decide-in (≺-at u v lu lv h)
        where
```

<!--en-->
In the first case `ku < kv`{.Agda} holds. We choose the first alternative of the disjunction by `inl`, and we supply the witnesses `numS ku`{.Agda} and `numS kv`{.Agda} under two sheaf existentials. Their proof is `split-in`{.Agda}.
<!--zh-->
在第一种情形，`ku < kv`{.Agda} 成立。我们用 `inl` 选取析取的第一个分支，并在双重层化存在量化之下给出见证 `numS ku`{.Agda} 与 `numS kv`{.Agda}。它们的证明是 `split-in`{.Agda}。
<!--ja-->
第一の場合には `ku < kv`{.Agda} が成り立つ。`inl` で論理和の第一の選択肢を選び、二重の層化存在量化の下で証人 `numS ku`{.Agda} と `numS kv`{.Agda} を与える。その証明は `split-in`{.Agda} である。
<!--/-->

```agda
        lower-in : ku < kv → ⟨ γ ⊨̃ LimitOrdAt x y ⟩♯
        lower-in hlt = ∣ inl ∣ numS ku , ∣ numS kv , split-in hlt ∣♯ ∣♯ ∣♯
```

<!--en-->
In the second case the first-appearance stages agree and `before`{.Agda} holds. We choose the second alternative by `inr`, with the single witness `numS ku`{.Agda}, whose proof is `same-in`{.Agda}.
<!--zh-->
在第二种情形，首现层相等且 `before`{.Agda} 成立。我们用 `inr` 选取第二个分支，唯一的见证是 `numS ku`{.Agda}，其证明是 `same-in`{.Agda}。
<!--ja-->
第二の場合には水準が等しく `before`{.Agda} が成り立つ。`inr` で第二の選択肢を選び、唯一の証人は `numS ku`{.Agda} で、その証明は `same-in`{.Agda} である。
<!--/-->

```agda
        inner-in : (e : kv ≡ ku)
                 → ⟨ before ku (u .fst) (v .fst) ⟩
                 → ⟨ γ ⊨̃ LimitOrdAt x y ⟩♯
        inner-in e k = ∣ inr ∣ numS ku , same-in e k ∣♯ ∣♯
```

<!--en-->
The function `decide-in` receives the two cases of the order as a sum. The first case is a lifted inequality, and `lower`{.Agda} recovers the inequality itself. Each case then goes to its own function.
<!--zh-->
函数 `decide-in` 以和类型的形式接收序的两种情形。第一种情形是被提升的不等式，`lower`{.Agda} 还原出不等式本身。然后每种情形交给各自的函数。
<!--ja-->
関数 `decide-in` は順序の二つの場合を和として受け取る。第一の場合は持ち上げられた不等式であり、`lower`{.Agda} が不等式そのものを取り戻す。それぞれの場合は各自の関数に渡される。
<!--/-->

```agda
        decide-in : Lift {ℓ-zero} {ℓ-suc ℓ} (ku < kv)
                  ⊎ ((kv ≡ ku) × ⟨ before ku (u .fst) (v .fst) ⟩)
                  → ⟨ γ ⊨̃ LimitOrdAt x y ⟩♯
        decide-in (inl k)       = lower-in (lower k)
        decide-in (inr (e , k)) = inner-in e k
```

<!--en-->
**Lemma** (`LimitOrdAt-out`{.Agda}) If `γ` satisfies `LimitOrdAt x y`{.Agda}, then `u ≺ˡ v`{.Agda}.
<!--zh-->
**引理** (`LimitOrdAt-out`{.Agda}) 如果 `γ` 满足 `LimitOrdAt x y`{.Agda}，则 `u ≺ˡ v`{.Agda}。
<!--ja-->
**補題** (`LimitOrdAt-out`{.Agda}) `γ` が `LimitOrdAt x y`{.Agda} を満たすならば、`u ≺ˡ v`{.Agda} である。
<!--/-->

```agda
      LimitOrdAt-out : ⟨ γ ⊨̃ LimitOrdAt x y ⟩♯ → u ≺ˡ v
```

<!--en-->
**Proof** The hypothesis is a disjunction, a sheaf existential. The goal `u ≺ˡ v`{.Agda} is a null proposition, so `recL`{.Agda} eliminates the hypothesis into it, once the function `decide` handles the two alternatives.
<!--zh-->
**证明** 假设是一个析取，即层化存在量化。目标 `u ≺ˡ v`{.Agda} 是零化命题，所以只要函数 `decide` 处理好两个分支，`recL`{.Agda} 就把假设消去到其中。
<!--ja-->
**証明** 仮定は論理和、すなわち層化存在量化である。目標 `u ≺ˡ v`{.Agda} は零化命題なので、関数 `decide` が二つの選択肢を扱えば、`recL`{.Agda} が仮定をそこへ除去する。
<!--/-->

```agda
      LimitOrdAt-out h = recL u v decide h
        where
```

<!--en-->
In each alternative the witnesses rebuild a proof of the order for the given first-appearance stages, which is a sheaf existential `∣ ku , kv , lu , lv , h ∣♯`{.Agda}, where `h`{.Agda} proves one of the two alternatives. In the first alternative the witnesses are `c` and `d`, and `split-out`{.Agda} yields `ku < kv`{.Agda}, wrapped by `inl` and `lift`{.Agda}. In the second, the witness is `c`, and `same-out`{.Agda} yields the equation of first-appearance stages and `before`{.Agda}, wrapped by `inr`.
<!--zh-->
在每个分支中，见证为给定的首现层重建序的证明，它是一个层化存在量化 `∣ ku , kv , lu , lv , h ∣♯`{.Agda}，其中 `h`{.Agda} 证明两个选项之一。在第一个分支中见证是 `c` 与 `d`，`split-out`{.Agda} 给出 `ku < kv`{.Agda}，用 `inl` 与 `lift`{.Agda} 包起来。在第二个分支中见证是 `c`，`same-out`{.Agda} 给出首现层的等式与 `before`{.Agda}，用 `inr` 包起来。
<!--ja-->
各選択肢で、証人は与えられた水準についての順序の証明を作り直す。それは層化存在量化 `∣ ku , kv , lu , lv , h ∣♯`{.Agda} であり、`h`{.Agda} は二つの選択肢の一方を証明する。第一の選択肢では証人は `c` と `d` であり、`split-out`{.Agda} が `ku < kv`{.Agda} を与え、`inl` と `lift`{.Agda} で包む。第二では証人は `c` であり、`same-out`{.Agda} が水準の等式と `before`{.Agda} を与え、`inr` で包む。
<!--/-->

```agda
        atSplit : (c : S) → Σ[ d ∶ S ] Split c d → u ≺ˡ v
        atSplit c (d , hs) = ∣ ku , kv , lu , lv , inl (lift (split-out c d hs)) ∣♯

        atSame : Σ[ c ∶ S ] Same c → u ≺ˡ v
        atSame (c , hs) = ∣ ku , kv , lu , lv , inr (same-out c hs) ∣♯
```

<!--en-->
The function `decide` has to treat a sum of two sheaf existentials. The first has two nested quantifiers, for the two first-appearance stages `c` and `d`.
<!--zh-->
函数 `decide` 要处理两个层化存在量化的和。第一个有嵌套的双重量词，对应两个首现层 `c` 与 `d`。
<!--ja-->
関数 `decide` は二つの層化存在量化の和を扱わなければならない。第一のものには入れ子の二つの量化子があり、二つの水準 `c` と `d` に対応する。
<!--/-->

```agda
        decide : ⟨ γ ⊨̃ ∃̇ ( ∃̇ ( FirstStageAt (suc zero) (sh2 x)
                            ∧̇ ( FirstStageAt zero (sh2 y)
                              ∧̇ (var (suc zero) ∈̇ var zero) ) ) ) ⟩♯
```

<!--en-->
The second has a single quantifier for the common first-appearance stage `c`. The result of `decide` is the order `u ≺ˡ v`{.Agda} itself.
<!--zh-->
第二个只有一个量词，对应共同的首现层 `c`。`decide` 的结果是序 `u ≺ˡ v`{.Agda} 本身。
<!--ja-->
第二のものには量化子が一つあり、共通の水準 `c` に対応する。`decide` の結果は順序 `u ≺ˡ v`{.Agda} そのものである。
<!--/-->

```agda
               ⊎ ⟨ γ ⊨̃ ∃̇ ( FirstStageAt zero (suc x)
                         ∧̇ ( FirstStageAt zero (suc y)
                           ∧̇ BeforeAt zero (suc x) (suc y) ) ) ⟩♯
               → u ≺ˡ v
```

<!--en-->
For the first alternative, `recL`{.Agda} is used twice, to open the quantifier for `c` and then the one for `d`, before `atSplit`{.Agda} applies. For the second alternative a single use of `recL`{.Agda} opens the quantifier for `c`, and `atSame`{.Agda} applies.
<!--zh-->
对第一个分支，`recL`{.Agda} 用两次，先打开 `c` 的量词再打开 `d` 的量词，然后 `atSplit`{.Agda} 适用。对第二个分支，一次 `recL`{.Agda} 打开 `c` 的量词，然后 `atSame`{.Agda} 适用。
<!--ja-->
第一の選択肢では、`recL`{.Agda} を二回使い、`c` の量化子、続いて `d` の量化子を開いてから `atSplit`{.Agda} を適用する。第二の選択肢では、`recL`{.Agda} を一回使って `c` の量化子を開き、`atSame`{.Agda} を適用する。
<!--/-->

```agda
        decide (inl h) = recL u v
          (λ { (c , hd) → recL u v (atSplit c) hd }) h
        decide (inr h) = recL u v atSame h
```

</div>
</details>

<!--en-->
**Definition** (`Cond₀`{.Agda}) The separation condition has one free variable `z`, and it says that `z` is an ordered pair `(c , d)` with `LimitOrdAt c d`{.Agda}. Two existential quantifiers bind `c` at position `suc zero`{.Agda} and `d` at position `zero`{.Agda}, so `z` sits at `sh2 zero`{.Agda}. The pair clause `prAtL (sh2 zero) (suc zero) zero`{.Agda} says that the entry at `z` is the ordered pair of the entries at `c` and `d`, and the second clause is the order formula at these two positions.
<!--zh-->
**定义** (`Cond₀`{.Agda}) 分离条件有一个自由变元 `z`，它说 `z` 是有序对 `(c , d)`，并且 `LimitOrdAt c d`{.Agda}。两个存在量词在位置 `suc zero`{.Agda} 绑定 `c`，在位置 `zero`{.Agda} 绑定 `d`，所以 `z` 位于 `sh2 zero`{.Agda}。对子句 `prAtL (sh2 zero) (suc zero) zero`{.Agda} 说 `z` 处的项是 `c` 与 `d` 处的项的有序对，第二个子句是这两个位置上的序公式。
<!--ja-->
**定義** (`Cond₀`{.Agda}) 分出の条件は自由変数を一つ `z` もち、`z` が順序対 `(c , d)` であり、かつ `LimitOrdAt c d`{.Agda} であることを述べる。二つの存在量化子が `c` を位置 `suc zero`{.Agda} に、`d` を位置 `zero`{.Agda} に束縛するので、`z` は `sh2 zero`{.Agda} にある。対の節 `prAtL (sh2 zero) (suc zero) zero`{.Agda} は、`z` の項目が `c` と `d` の項目の順序対であることを述べ、第二の節はこの二つの位置での順序の論理式である。
<!--/-->

```agda
  Cond₀ : Formula S 1
  Cond₀ = ∃̇ ( ∃̇ ( prAtL (sh2 zero) (suc zero) zero
                 ∧̇ LimitOrdAt (suc zero) zero ) )
```

<!--en-->
**Construction** (`codeOrder`{.Agda} `codeOrder-mem`{.Agda})

- `codeOrder`{.Agda} is the constructible set obtained by separation, `hasSeparationL`{.Agda}, from the container `pairsBound .fst`{.Agda} with the condition `Cond₀`{.Agda}.
- `codeOrder-mem`{.Agda} is its membership law.

Both definitions are opaque.
<!--zh-->
**构造** (`codeOrder`{.Agda} `codeOrder-mem`{.Agda})

- `codeOrder`{.Agda} 是由分离 `hasSeparationL`{.Agda} 从容器 `pairsBound .fst`{.Agda} 按条件 `Cond₀`{.Agda} 得到的可构造集合。
- `codeOrder-mem`{.Agda} 是它的成员关系定律。

两个定义都是不透明的。
<!--ja-->
**構成** (`codeOrder`{.Agda} `codeOrder-mem`{.Agda})

- `codeOrder`{.Agda} は、容器 `pairsBound .fst`{.Agda} から条件 `Cond₀`{.Agda} で分出 `hasSeparationL`{.Agda} により得られる構成可能集合である。
- `codeOrder-mem`{.Agda} はその所属の法則である。

二つの定義はどちらも不透明である。
<!--/-->

```agda
  opaque
    codeOrder : S
    codeOrder = hasSeparationL (pairsBound .fst) Cond₀ .fst .fst
```

<!--en-->
The separation theorem returns the set together with the law of its elements. The law says that an element `z` belongs to `codeOrder`{.Agda} if and only if it belongs to the container and satisfies `Cond₀`{.Agda}. The statement is an equation between truth values, with the conjunction `∧̃`{.Agda} on the right.
<!--zh-->
分离定理在返回集合的同时返回其元素的定律。定律说，元素 `z` 属于 `codeOrder`{.Agda}，当且仅当它属于容器并且满足 `Cond₀`{.Agda}。这条陈述是真值之间的等式，右边是合取 `∧̃`{.Agda}。
<!--ja-->
分出定理は集合とともにその要素の法則を返す。法則は、要素 `z` が `codeOrder`{.Agda} に属することが、`z` が容器に属し `Cond₀`{.Agda} を満たすことと同値だと述べる。この主張は真理値の間の等式であり、右辺は論理積 `∧̃`{.Agda} である。
<!--/-->

```agda
    codeOrder-mem : (z : S) → (z ∈ˢ codeOrder)
                  ≡ ((z ∈ˢ pairsBound .fst) ∧̃ ((z ∷ []) ⊨̃ Cond₀))
    codeOrder-mem = hasSeparationL (pairsBound .fst) Cond₀ .fst .snd
```

<!--en-->
The satisfaction of `Cond₀`{.Agda} unfolds to nested sheaf existentials. The type `Inner z c d`{.Agda} is the data of the innermost clause: the pair clause and the order clause in the environment `d ∷ c ∷ z ∷ []`.
<!--zh-->
`Cond₀`{.Agda} 的满足关系展开为嵌套的层化存在量化。类型 `Inner z c d`{.Agda} 是最内层子句的数据：环境 `d ∷ c ∷ z ∷ []` 中的对子句与序子句。
<!--ja-->
`Cond₀`{.Agda} の充足は入れ子の層化存在量化に展開される。型 `Inner z c d`{.Agda} は最内の節のデータであり、環境 `d ∷ c ∷ z ∷ []` での対の節と順序の節である。
<!--/-->

```agda
  private
    Inner : S → S → S → Type (ℓ-suc ℓ)
    Inner z c d = ⟨ (d ∷ c ∷ z ∷ []) ⊨̃ prAtL (sh2 zero) (suc zero) zero ⟩♯
                × ⟨ (d ∷ c ∷ z ∷ []) ⊨̃ LimitOrdAt (suc zero) zero ⟩♯
```

<!--en-->
The type `Outer z`{.Agda} adds the outer quantifiers: an element `c` together with a sheaf existential of an element `d` and a proof of `Inner z c d`{.Agda}.
<!--zh-->
类型 `Outer z`{.Agda} 加上外层的量词：一个元素 `c`，以及关于元素 `d` 与 `Inner z c d`{.Agda} 的证明的层化存在量化。
<!--ja-->
型 `Outer z`{.Agda} は外側の量化子を加える。要素 `c` と、要素 `d` および `Inner z c d`{.Agda} の証明についての層化存在量化である。
<!--/-->

```agda
    Outer : S → Type (ℓ-suc ℓ)
    Outer z = Σ[ c ∶ S ] ∥ (Σ[ d ∶ S ] Inner z c d) ∥♯[ ℓ ]
```

<!--en-->
Two functions convert between the data and the satisfaction. The function `cond-in`{.Agda} builds the satisfaction from a pair of witnesses `c` and `d` with their proof of `Inner`{.Agda}. The function `cond-out`{.Agda} reads the satisfaction back as a sheaf existential of `Outer z`{.Agda}. It is the identity function, because the satisfaction is that sheaf existential by definition.
<!--zh-->
两个函数在数据与满足关系之间转换。函数 `cond-in`{.Agda} 由一对见证 `c`、`d` 及其 `Inner`{.Agda} 的证明构造满足关系。函数 `cond-out`{.Agda} 把满足关系读回 `Outer z`{.Agda} 的层化存在量化。它是恒等函数，因为满足关系按定义就是这个层化存在量化。
<!--ja-->
二つの関数がデータと充足の間を変換する。関数 `cond-in`{.Agda} は、証人の対 `c`、`d` とその `Inner`{.Agda} の証明から充足を作る。関数 `cond-out`{.Agda} は充足を `Outer z`{.Agda} についての層化存在量化として読み戻す。充足はその層化存在量化に定義によって等しいので、これは恒等関数である。
<!--/-->

```agda
    cond-in : (z c d : S) → Inner z c d → ⟨ (z ∷ []) ⊨̃ Cond₀ ⟩♯
    cond-in z c d hi = ∣ c , ∣ d , hi ∣♯ ∣♯

    cond-out : (z : S) → ⟨ (z ∷ []) ⊨̃ Cond₀ ⟩♯ → ∥ Outer z ∥♯[ ℓ ]
    cond-out z h = h
```

<!--en-->
**Lemma** (`limitPair-fst`{.Agda}) For `u`{.Agda} and `v`{.Agda} in the limit stage, the underlying set of the internal pair `prS (limitEl u) (limitEl v)`{.Agda} is the pair of `u .fst`{.Agda} and `v .fst`{.Agda}. It follows from `prS-fst`{.Agda}, `limitEl-fst`{.Agda} and the congruence of `pr`{.Agda}. The two proofs below read the internal pair through this equation.
<!--zh-->
**引理** (`limitPair-fst`{.Agda}) 对极限[层]{.term-ref #stage}中的 `u`{.Agda} 与 `v`{.Agda}，内部有序对 `prS (limitEl u) (limitEl v)`{.Agda} 的[底层]{.gloss}集合是 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对。它由 `prS-fst`{.Agda}、`limitEl-fst`{.Agda} 以及 `pr`{.Agda} 的同余性得到。下面两个证明都通过这个等式读取内部有序对。
<!--ja-->
**補題** (`limitPair-fst`{.Agda}) 極限段階の `u`{.Agda} と `v`{.Agda} について、内部の順序対 `prS (limitEl u) (limitEl v)`{.Agda} の基礎集合は `u .fst`{.Agda} と `v .fst`{.Agda} の順序対である。これは `prS-fst`{.Agda}、`limitEl-fst`{.Agda} と `pr`{.Agda} の合同性から従う。以下の二つの証明は、この等式を通して内部の順序対を読む。
<!--/-->

```agda
    limitPair-fst : (u v : Limit) → (prS (limitEl u) (limitEl v)) .fst ≡ pr (u .fst) (v .fst)
    limitPair-fst u v = prS-fst (limitEl u) (limitEl v) ∙ cong₂ pr (limitEl-fst u) (limitEl-fst v)
```

<!--en-->
**Lemma** (`codeOrder-fill`{.Agda}) If `u ≺ˡ v`{.Agda}, then the ordered pair of `u .fst`{.Agda} and `v .fst`{.Agda} belongs to `codeOrder`{.Agda}.
<!--zh-->
**引理** (`codeOrder-fill`{.Agda}) 如果 `u ≺ˡ v`{.Agda}，则 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对属于 `codeOrder`{.Agda}。
<!--ja-->
**補題** (`codeOrder-fill`{.Agda}) `u ≺ˡ v`{.Agda} ならば、`u .fst`{.Agda} と `v .fst`{.Agda} の順序対は `codeOrder`{.Agda} に属する。
<!--/-->

```agda
  codeOrder-fill : (u v : Limit) → u ≺ˡ v
                 → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
```

<!--en-->
**Proof** The order formula needs the first-appearance stages of `u` and `v`, which `firstStageExists`{.Agda} provides only as sheaf existentials. The goal is a membership, a truth value, so `recΩ`{.Agda} may open them: the function `atU` takes the first-appearance stage of `u`, and inside it `atV` takes the first-appearance stage of `v`.
<!--zh-->
**证明** 序公式需要 `u` 与 `v` 的首现层，而 `firstStageExists`{.Agda} 只以层化存在量化的形式提供它们。目标是成员关系，即真值，所以 `recΩ`{.Agda} 可以打开它们：函数 `atU` 取 `u` 的首现层，在它内部 `atV` 取 `v` 的首现层。
<!--ja-->
**証明** 順序の論理式には `u` と `v` の水準が要るが、`firstStageExists`{.Agda} はそれらを層化存在量化としてしか与えない。目標は所属、すなわち真理値なので、`recΩ`{.Agda} でそれらを開ける。関数 `atU` が `u` の水準を取り、その内側で `atV` が `v` の水準を取る。
<!--/-->

```agda
  codeOrder-fill u v h =
    recΩ (pr (u .fst) (v .fst) ∈ codeOrder .fst) atU (firstStageExists u)
    where
```

<!--en-->
Let `p` be the internal pair `prS (limitEl u) (limitEl v)`{.Agda}. It belongs to the container, because `pairsBound`{.Agda} puts the pair of `u` and `v` there, and `limitPair-fst`{.Agda} is used in the reverse direction.
<!--zh-->
设 `p` 是内部有序对 `prS (limitEl u) (limitEl v)`{.Agda}。它属于容器，因为 `pairsBound`{.Agda} 把 `u` 与 `v` 的有序对放在那里，并且 `limitPair-fst`{.Agda} 反向使用。
<!--ja-->
`p` を内部の順序対 `prS (limitEl u) (limitEl v)`{.Agda} とする。`p` は容器に属する。`pairsBound`{.Agda} が `u` と `v` の順序対をそこに入れており、`limitPair-fst`{.Agda} を逆向きに使うからである。
<!--/-->

```agda
    inBound : (prS (limitEl u) (limitEl v)) .fst ∈ᵗ (pairsBound .fst) .fst
    inBound = subst (λ t → t ∈ᵗ (pairsBound .fst) .fst) (sym (limitPair-fst u v))
      (pairsBound .snd u v)
```

<!--en-->
The pair clause of `Cond₀`{.Agda} holds in the environment `limitEl v ∷ limitEl u ∷ p ∷ []`. The adequacy theorem `prAtL-adequate`{.Agda} equates its satisfaction with the statement that the entry at `z` is the pair of the entries at `c` and `d`, and that statement is `prS-fst`{.Agda}.
<!--zh-->
`Cond₀`{.Agda} 的对子句在环境 `limitEl v ∷ limitEl u ∷ p ∷ []` 中成立。充分性定理 `prAtL-adequate`{.Agda} 把它的满足关系等同于「`z` 处的项是 `c` 与 `d` 处的项的有序对」，而这个陈述就是 `prS-fst`{.Agda}。
<!--ja-->
`Cond₀`{.Agda} の対の節は、環境 `limitEl v ∷ limitEl u ∷ p ∷ []` で成り立つ。妥当性定理 `prAtL-adequate`{.Agda} は、その充足を「`z` の項目が `c` と `d` の項目の順序対である」という主張と等しくし、その主張は `prS-fst`{.Agda} である。
<!--/-->

```agda
    hpr : ⟨ (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
          ⊨̃ prAtL (sh2 zero) (suc zero) zero ⟩♯
    hpr = subst ⟨_⟩♯ (sym (prAtL-adequate (sh2 zero) (suc zero) zero
      (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])))
      (prS-fst (limitEl u) (limitEl v))
```

<!--en-->
For the order clause, take first-appearance stages `ku` and `kv` of `u` and `v`.
<!--zh-->
对序子句，取 `u` 与 `v` 的首现层 `ku` 与 `kv`。
<!--ja-->
順序の節のために、`u` と `v` の水準 `ku` と `kv` を取る。
<!--/-->

```agda
    hord : (ku kv : ℕ) → IsFirstStage u ku → IsFirstStage v kv
         → ⟨ (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
             ⊨̃ LimitOrdAt (suc zero) zero ⟩♯
```

<!--en-->
The clause is the lemma `LimitOrdAt-in`{.Agda} of the module `Order`{.Agda}, instantiated at the positions `suc zero`{.Agda} and `zero`{.Agda}, where the entries are `limitEl u` and `limitEl v`. The equations `limitEl-fst u`{.Agda} and `limitEl-fst v`{.Agda} identify them with `u .fst`{.Agda} and `v .fst`{.Agda}, and the hypothesis `h` is the order itself.
<!--zh-->
这个子句是模块 `Order`{.Agda} 的引理 `LimitOrdAt-in`{.Agda} 在位置 `suc zero`{.Agda} 与 `zero`{.Agda} 处的实例，那里的项是 `limitEl u` 与 `limitEl v`。等式 `limitEl-fst u`{.Agda} 与 `limitEl-fst v`{.Agda} 把它们等同于 `u .fst`{.Agda} 与 `v .fst`{.Agda}，假设 `h` 就是序本身。
<!--ja-->
この節は、モジュール `Order`{.Agda} の補題 `LimitOrdAt-in`{.Agda} を位置 `suc zero`{.Agda} と `zero`{.Agda} で具体化したものであり、そこでの項目は `limitEl u` と `limitEl v` である。等式 `limitEl-fst u`{.Agda} と `limitEl-fst v`{.Agda} がそれらを `u .fst`{.Agda} と `v .fst`{.Agda} に同一視し、仮定 `h` が順序そのものである。
<!--/-->

```agda
    hord ku kv lu lv = Order.LimitOrdAt-in (suc zero) zero
      (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
      u v ku kv lu lv (limitEl-fst u) (limitEl-fst v) h
```

<!--en-->
With both first-appearance stages at hand, the membership in `codeOrder`{.Agda} is proved by the function `atV`. Its goal is the membership of the pair of `u .fst`{.Agda} and `v .fst`{.Agda} in `codeOrder`{.Agda}, and it is stated for the given pair of first-appearance stages `ku` and `kv`.
<!--zh-->
两个首现层都在手之后，属于 `codeOrder`{.Agda} 由函数 `atV` 证明。它的目标是 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对属于 `codeOrder`{.Agda}，并且针对给定的一对首现层 `ku` 与 `kv` 陈述。
<!--ja-->
両方の水準が手に入れば、`codeOrder`{.Agda} への所属は関数 `atV` で証明される。その目標は `u .fst`{.Agda} と `v .fst`{.Agda} の順序対が `codeOrder`{.Agda} に属することであり、与えられた水準の対 `ku` と `kv` について述べられる。
<!--/-->

```agda
    atV : (ku : ℕ) → IsFirstStage u ku → Σ[ kv ∶ ℕ ] IsFirstStage v kv
        → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
    atV ku lu (kv , lv) =
```

<!--en-->
By `codeOrder-mem`{.Agda}, the membership of `p` in `codeOrder`{.Agda} is the conjunction of two facts. The first is its membership in the container, `inBound`. The second is the satisfaction of `Cond₀`{.Agda}, which `cond-in`{.Agda} builds from the witnesses `limitEl u` and `limitEl v`, the pair clause `hpr` and the order clause `hord`. Transport along `limitPair-fst`{.Agda} then replaces `p` by the pair of `u .fst`{.Agda} and `v .fst`{.Agda}.
<!--zh-->
由 `codeOrder-mem`{.Agda}，`p` 属于 `codeOrder`{.Agda} 是两个事实的合取。第一个是它属于容器，即 `inBound`。第二个是 `Cond₀`{.Agda} 的满足，由 `cond-in`{.Agda} 以见证 `limitEl u` 与 `limitEl v`、对子句 `hpr` 和序子句 `hord` 构造。再沿 `limitPair-fst`{.Agda} 搬运，就把 `p` 换成 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对。
<!--ja-->
`codeOrder-mem`{.Agda} により、`p` が `codeOrder`{.Agda} に属することは二つの事実の論理積である。第一は容器への所属 `inBound` である。第二は `Cond₀`{.Agda} の充足であり、証人 `limitEl u` と `limitEl v`、対の節 `hpr`、順序の節 `hord` から `cond-in`{.Agda} が作る。続いて `limitPair-fst`{.Agda} に沿って運ぶと、`p` が `u .fst`{.Agda} と `v .fst`{.Agda} の順序対に置き換わる。
<!--/-->

```agda
      subst (λ t → t ∈ᵗ codeOrder .fst) (limitPair-fst u v)
        (subst ⟨_⟩♯ (sym (codeOrder-mem (prS (limitEl u) (limitEl v))))
          (inBound , cond-in (prS (limitEl u) (limitEl v))
                       (limitEl u) (limitEl v) (hpr , hord ku kv lu lv)))
```

<!--en-->
The function `atU` obtains the first-appearance stage of `u` and then, by `recΩ`{.Agda}, the first-appearance stage of `v`, and passes both to `atV`.
<!--zh-->
函数 `atU` 取得 `u` 的首现层，再用 `recΩ`{.Agda} 取得 `v` 的首现层，并把两者传给 `atV`。
<!--ja-->
関数 `atU` は `u` の水準を取り、続いて `recΩ`{.Agda} で `v` の水準を取り、両方を `atV` に渡す。
<!--/-->

```agda
    atU : Σ[ ku ∶ ℕ ] IsFirstStage u ku → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
    atU (ku , lu) =
      recΩ (pr (u .fst) (v .fst) ∈ codeOrder .fst) (atV ku lu) (firstStageExists v)
```

<!--en-->
**Lemma** (`codeOrder-rep`{.Agda}) If the ordered pair of `u .fst`{.Agda} and `v .fst`{.Agda} belongs to `codeOrder`{.Agda}, then `u ≺ˡ v`{.Agda}.
<!--zh-->
**引理** (`codeOrder-rep`{.Agda}) 如果 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对属于 `codeOrder`{.Agda}，则 `u ≺ˡ v`{.Agda}。
<!--ja-->
**補題** (`codeOrder-rep`{.Agda}) `u .fst`{.Agda} と `v .fst`{.Agda} の順序対が `codeOrder`{.Agda} に属するならば、`u ≺ˡ v`{.Agda} である。
<!--/-->

```agda
  codeOrder-rep : (u v : Limit)
                → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst → u ≺ˡ v
```

<!--en-->
**Proof** The membership of the internal pair `p` in `codeOrder`{.Agda} gives, by `codeOrder-mem`{.Agda}, the satisfaction of `Cond₀`{.Agda} in its second component. The function `cond-out`{.Agda} reads it as a sheaf existential of `Outer p`{.Agda}. The goal `u ≺ˡ v`{.Agda} is null, so `recL`{.Agda} opens it, and the function `atC` receives a witness `c`.
<!--zh-->
**证明** 内部有序对 `p` 属于 `codeOrder`{.Agda}，由 `codeOrder-mem`{.Agda} 在其第二个分量中给出 `Cond₀`{.Agda} 的满足。函数 `cond-out`{.Agda} 把它读作 `Outer p`{.Agda} 的层化存在量化。目标 `u ≺ˡ v`{.Agda} 是零化命题，所以 `recL`{.Agda} 可以打开它，函数 `atC` 接收见证 `c`。
<!--ja-->
**証明** 内部の順序対 `p` が `codeOrder`{.Agda} に属することから、`codeOrder-mem`{.Agda} により、その第二の成分に `Cond₀`{.Agda} の充足が得られる。関数 `cond-out`{.Agda} はそれを `Outer p`{.Agda} についての層化存在量化として読む。目標 `u ≺ˡ v`{.Agda} は零化命題なので、`recL`{.Agda} がそれを開き、関数 `atC` が証人 `c` を受け取る。
<!--/-->

```agda
  codeOrder-rep u v h = recL u v atC
    (cond-out (prS (limitEl u) (limitEl v))
      (subst ⟨_⟩♯ (codeOrder-mem (prS (limitEl u) (limitEl v))) inSet .snd))
    where
```

<!--en-->
The hypothesis `h` is about the pair of `u .fst`{.Agda} and `v .fst`{.Agda}. Transported along the reversed `limitPair-fst`{.Agda}, it is the membership of `p` in `codeOrder`{.Agda}, which the name `inSet` records.
<!--zh-->
假设 `h` 是关于 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对的。沿反向的 `limitPair-fst`{.Agda} 搬运，它就是 `p` 属于 `codeOrder`{.Agda}，名字 `inSet` 记录了这一点。
<!--ja-->
仮定 `h` は `u .fst`{.Agda} と `v .fst`{.Agda} の順序対についてのものである。逆向きの `limitPair-fst`{.Agda} に沿って運ぶと、`p` が `codeOrder`{.Agda} に属するという主張になり、名前 `inSet` がそれを記録する。
<!--/-->

```agda
    inSet : (prS (limitEl u) (limitEl v)) .fst ∈ᵗ codeOrder .fst
    inSet = subst (λ t → t ∈ᵗ codeOrder .fst) (sym (limitPair-fst u v)) h
```

<!--en-->
The function `atD` receives the witnesses `c` and `d` with the data `Inner`{.Agda}: the pair clause `hpr`, which says that `p` is the pair of `c` and `d`, and the order clause `hord` in the environment `d ∷ c ∷ p ∷ []`. The first-appearance stages of `u` and `v` are again available only as sheaf existentials, so `recL`{.Agda} opens `firstStageExists u`{.Agda} and `firstStageExists v`{.Agda} in turn, and gives the first-appearance stages `lu` and `lv`.
<!--zh-->
函数 `atD` 接收见证 `c` 与 `d` 以及数据 `Inner`{.Agda}：对子句 `hpr`，它说 `p` 是 `c` 与 `d` 的有序对；以及环境 `d ∷ c ∷ p ∷ []` 中的序子句 `hord`。`u` 与 `v` 的首现层仍然只以层化存在量化的形式可用，所以 `recL`{.Agda} 依次打开 `firstStageExists u`{.Agda} 与 `firstStageExists v`{.Agda}，给出首现层 `lu` 与 `lv`。
<!--ja-->
関数 `atD` は証人 `c` と `d` およびデータ `Inner`{.Agda} を受け取る。すなわち、`p` が `c` と `d` の順序対であると述べる対の節 `hpr` と、環境 `d ∷ c ∷ p ∷ []` での順序の節 `hord` である。`u` と `v` の水準はここでも層化存在量化としてしか使えないので、`recL`{.Agda} が `firstStageExists u`{.Agda} と `firstStageExists v`{.Agda} を順に開き、水準 `lu` と `lv` を与える。
<!--/-->

```agda
    atD : (c d : S) → Inner (prS (limitEl u) (limitEl v)) c d → u ≺ˡ v
    atD c d (hpr , hord) =
      recL u v (λ lu → recL u v (λ lv →
```

<!--en-->
With the first-appearance stages, the lemma `LimitOrdAt-out`{.Agda} of the module `Order`{.Agda} applies to `hord`, at the positions `suc zero`{.Agda} and `zero`{.Agda} of this environment. It requires that the entries at these positions, `c` and `d`, have underlying sets `u .fst`{.Agda} and `v .fst`{.Agda}. These equations are the reverses of the two components of `split`.
<!--zh-->
有了首现层，模块 `Order`{.Agda} 的引理 `LimitOrdAt-out`{.Agda} 就可以在这个环境的位置 `suc zero`{.Agda} 与 `zero`{.Agda} 处应用于 `hord`。它要求这两个位置上的项 `c` 与 `d` 的[底层]{.gloss}集合是 `u .fst`{.Agda} 与 `v .fst`{.Agda}。这些等式是 `split` 的两个分量的反向。
<!--ja-->
水準が得られると、モジュール `Order`{.Agda} の補題 `LimitOrdAt-out`{.Agda} を、この環境の位置 `suc zero`{.Agda} と `zero`{.Agda} で `hord` に適用できる。それには、この二つの位置の項目 `c` と `d` の基礎集合が `u .fst`{.Agda} と `v .fst`{.Agda} であることが必要である。これらの等式は `split` の二つの成分の逆である。
<!--/-->

```agda
        Order.LimitOrdAt-out (suc zero) zero
          (d ∷ c ∷ prS (limitEl u) (limitEl v) ∷ []) u v (lu .fst) (lv .fst)
          (lu .snd) (lv .snd) (sym (split .fst)) (sym (split .snd)) hord)
```

<!--en-->
The last line closes the two uses of `recL`{.Agda} with the first-appearance stages of `v` and of `u`.
<!--zh-->
最后一行用 `v` 与 `u` 的首现层结束对 `recL`{.Agda} 的两次使用。
<!--ja-->
最後の行は、`recL`{.Agda} の二回の使用を `v` と `u` の水準で閉じる。
<!--/-->

```agda
        (firstStageExists v)) (firstStageExists u)
      where
```

<!--en-->
The equations come from the pair clause. The adequacy theorem `prAtL-adequate`{.Agda} turns `hpr` into the equation that `p` has the pair of `c .fst`{.Agda} and `d .fst`{.Agda} as underlying set. Composing it with the reversed `limitPair-fst`{.Agda} gives that the pair of `u .fst`{.Agda} and `v .fst`{.Agda} equals the pair of `c .fst`{.Agda} and `d .fst`{.Agda}.
<!--zh-->
这些等式来自对子句。充分性定理 `prAtL-adequate`{.Agda} 把 `hpr` 化为等式：`p` 的[底层]{.gloss}集合是 `c .fst`{.Agda} 与 `d .fst`{.Agda} 的有序对。把它与反向的 `limitPair-fst`{.Agda} 复合，得到 `u .fst`{.Agda} 与 `v .fst`{.Agda} 的有序对等于 `c .fst`{.Agda} 与 `d .fst`{.Agda} 的有序对。
<!--ja-->
これらの等式は対の節から来る。妥当性定理 `prAtL-adequate`{.Agda} は `hpr` を、`p` の基礎集合が `c .fst`{.Agda} と `d .fst`{.Agda} の順序対であるという等式にする。それを逆向きの `limitPair-fst`{.Agda} と合成すると、`u .fst`{.Agda} と `v .fst`{.Agda} の順序対が `c .fst`{.Agda} と `d .fst`{.Agda} の順序対に等しいことが得られる。
<!--/-->

```agda
      qcd : pr (u .fst) (v .fst) ≡ pr (c .fst) (d .fst)
      qcd = sym (limitPair-fst u v)
        ∙ subst ⟨_⟩♯ (prAtL-adequate (sh2 zero) (suc zero) zero
            (d ∷ c ∷ prS (limitEl u) (limitEl v) ∷ [])) hpr
```

<!--en-->
Injectivity of ordered pairs, `pr-inj`{.Agda}, splits this equation into the equations of the two components: `u .fst`{.Agda} equals `c .fst`{.Agda}, and `v .fst`{.Agda} equals `d .fst`{.Agda}.
<!--zh-->
有序对的单射性 `pr-inj`{.Agda} 把这条等式拆成两个分量的等式：`u .fst`{.Agda} 等于 `c .fst`{.Agda}，`v .fst`{.Agda} 等于 `d .fst`{.Agda}。
<!--ja-->
順序対の単射性 `pr-inj`{.Agda} は、この等式を二つの成分の等式に分ける。`u .fst`{.Agda} は `c .fst`{.Agda} に等しく、`v .fst`{.Agda} は `d .fst`{.Agda} に等しい。
<!--/-->

```agda
      split : (u .fst ≡ c .fst) × (v .fst ≡ d .fst)
      split = pr-inj qcd
```

<!--en-->
Finally, `atC` opens the remaining sheaf existential, which gives the witness `d` with its `Inner`{.Agda} data, and hands both to `atD`. Together the two lemmas `codeOrder-fill`{.Agda} and `codeOrder-rep`{.Agda} say that `codeOrder`{.Agda} represents the order `≺ˡ`{.Agda}.
<!--zh-->
最后，`atC` 打开剩下的层化存在量化，得到见证 `d` 及其 `Inner`{.Agda} 数据，并把两者交给 `atD`。两条引理 `codeOrder-fill`{.Agda} 与 `codeOrder-rep`{.Agda} 合起来说，`codeOrder`{.Agda} 表示序 `≺ˡ`{.Agda}。
<!--ja-->
最後に `atC` が残りの層化存在量化を開き、証人 `d` とその `Inner`{.Agda} のデータを得て、両方を `atD` に渡す。二つの補題 `codeOrder-fill`{.Agda} と `codeOrder-rep`{.Agda} をあわせると、`codeOrder`{.Agda} が順序 `≺ˡ`{.Agda} を表すことになる。
<!--/-->

```agda
    atC : Outer (prS (limitEl u) (limitEl v)) → u ≺ˡ v
    atC (c , hd) = recL u v (λ { (d , hi) → atD c d hi }) hd
```

<!--en-->
The module `Adequacy.Keys`{.Agda} is parameterized by two sets of the constructible universe, each with two laws in the style of `Rrep`{.Agda} and `Rfill`{.Agda}: one represents the order `≺ˡ`{.Agda} on `Limit`{.Agda}, and the other represents an order `w` on the index type `⟪ A ⟫`{.Agda} of a constructible set `A`. The set `codeOrder`{.Agda} and the lemmas `codeOrder-rep`{.Agda} and `codeOrder-fill`{.Agda} supply the first. The module `CodeKeys`{.Agda} fixes `A`, a proof `pA` that it is constructible, and a well-order `w` on its index type.
<!--zh-->
模块 `Adequacy.Keys`{.Agda} 以可构造宇宙的两个集合为参数，每个集合带两条形如 `Rrep`{.Agda} 与 `Rfill`{.Agda} 的定律：一个表示 `Limit`{.Agda} 上的序 `≺ˡ`{.Agda}，另一个表示可构造集合 `A` 的索引类型 `⟪ A ⟫`{.Agda} 上的序 `w`。集合 `codeOrder`{.Agda} 以及引理 `codeOrder-rep`{.Agda} 与 `codeOrder-fill`{.Agda} 提供第一个。模块 `CodeKeys`{.Agda} 固定 `A`、它可构造的证明 `pA`，以及它的索引类型上的良序 `w`。
<!--ja-->
モジュール `Adequacy.Keys`{.Agda} は、構成可能宇宙の二つの集合を引数にとり、それぞれに `Rrep`{.Agda} と `Rfill`{.Agda} の形の二つの法則が付く。一方は `Limit`{.Agda} 上の順序 `≺ˡ`{.Agda} を表し、他方は構成可能集合 `A` の添字の型 `⟪ A ⟫`{.Agda} 上の順序 `w` を表す。集合 `codeOrder`{.Agda} と補題 `codeOrder-rep`{.Agda}、`codeOrder-fill`{.Agda} が第一のものを与える。モジュール `CodeKeys`{.Agda} は、`A`、それが構成可能であるという証明 `pA`、およびその添字の型上の整列順序 `w` を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module CodeKeys (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `Adequacy`{.Agda}, opened at `A`, `pA` and `w`, provides the indexing `Ad.ix`{.Agda} of the elements of `⟪ A ⟫`{.Agda} by sets of the hierarchy and the module `Ad.Keys`{.Agda}.
<!--zh-->
模块 `Adequacy`{.Agda} 在 `A`、`pA` 与 `w` 处打开，提供 `⟪ A ⟫`{.Agda} 的元素到[层级]{.term-ref #hierarchy}的集合的索引 `Ad.ix`{.Agda}，以及模块 `Ad.Keys`{.Agda}。
<!--ja-->
`A`、`pA`、`w` で開いたモジュール `Adequacy`{.Agda} は、`⟪ A ⟫`{.Agda} の要素を階層の集合へ移す添字づけ `Ad.ix`{.Agda} と、モジュール `Ad.Keys`{.Agda} を与える。
<!--/-->

```agda
    private module Ad = Adequacy A pA w
```

<!--en-->
The strict order of `w` is written `≺ₚ`{.Agda}.
<!--zh-->
`w` 的严格序记作 `≺ₚ`{.Agda}。
<!--ja-->
`w` の狭義の順序を `≺ₚ`{.Agda} と書く。
<!--/-->

```agda
    open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )
```

<!--en-->
It remains to represent the order `w` itself. The module `AtParams`{.Agda} takes a set `Ps` with the laws `Prep`{.Agda} and `Pfill`{.Agda}, which say that the ordered pair of the sets assigned to two indices belongs to `Ps` exactly when the first index precedes the second in `w`. It then opens `Ad.Keys`{.Agda} with `codeOrder`{.Agda} as the representation of the limit-stage order and `Ps` as that of `w`, and exports the result.
<!--zh-->
剩下的是表示序 `w` 本身。模块 `AtParams`{.Agda} 取一个集合 `Ps` 以及定律 `Prep`{.Agda} 与 `Pfill`{.Agda}，它们说两个索引所指派的集合的有序对属于 `Ps`，当且仅当在 `w` 中第一个索引先于第二个。然后它以 `codeOrder`{.Agda} 作为极限层之序的表示、以 `Ps` 作为 `w` 的表示来打开 `Ad.Keys`{.Agda}，并导出结果。
<!--ja-->
残るのは順序 `w` 自体を表すことである。モジュール `AtParams`{.Agda} は集合 `Ps` と法則 `Prep`{.Agda}、`Pfill`{.Agda} を取る。それらは、二つの添字に割り当てた集合の順序対が `Ps` に属することと、`w` で第一の添字が第二の添字に先行することが同値であると述べる。そして `codeOrder`{.Agda} を極限段階の順序の表現、`Ps` を `w` の表現として `Ad.Keys`{.Agda} を開き、結果を公開する。
<!--/-->

```agda
    module AtParams (Ps : S)
      (Prep : (a b : ⟪ A ⟫) → pr (Ad.ix a) (Ad.ix b) ∈ᵗ Ps .fst → a ≺ₚ b)
      (Pfill : (a b : ⟪ A ⟫) → a ≺ₚ b → pr (Ad.ix a) (Ad.ix b) ∈ᵗ Ps .fst)
      where
      open Ad.Keys codeOrder Ps codeOrder-rep codeOrder-fill Prep Pfill public
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The order `limitOrder`{.Agda} of the limit stage is said inside the constructible universe. The first-appearance stage of an element, the index of its first finite stage, is expressed by the formula `FirstStageAt`{.Agda}, correct in both directions (`FirstStageAt-in`{.Agda}, `FirstStageAt-out`{.Agda}). One step of earliest disagreement is expressed by `PrecedesAt`{.Agda}, again in both directions (`PrecedesAt-in`{.Agda}, `PrecedesAt-out`{.Agda}). Given a formula `BeforeAt`{.Agda} for the finite-stage order with its two laws, the formula `LimitOrdAt`{.Agda} combines the first-appearance stages and `BeforeAt`{.Agda} and is correct in both directions (`LimitOrdAt-in`{.Agda}, `LimitOrdAt-out`{.Agda}). Separation from the container `pairsBound`{.Agda} then yields the constructible set `codeOrder`{.Agda}, whose elements are exactly the ordered pairs of related elements (`codeOrder-fill`{.Agda}, `codeOrder-rep`{.Agda}). Thus the well-order of the limit stage is available to formulas of the constructible universe, once the order of the finite stages is. The next chapter supplies the formula `BeforeAt`{.Agda} and thereby instantiates `Described`{.Agda}.
<!--zh-->
## 小结

极限层的序 `limitOrder`{.Agda} 已在可构造宇宙内部说出。元素的首现层，即它首次出现的有限层的层索引，由公式 `FirstStageAt`{.Agda} 表达，两个方向都正确 (`FirstStageAt-in`{.Agda}、`FirstStageAt-out`{.Agda})。最早分歧的一步由 `PrecedesAt`{.Agda} 表达，同样两个方向都正确 (`PrecedesAt-in`{.Agda}、`PrecedesAt-out`{.Agda})。给定描述有限层之序的公式 `BeforeAt`{.Agda} 及其两条定律，公式 `LimitOrdAt`{.Agda} 把首现层与 `BeforeAt`{.Agda} 结合起来，两个方向都正确 (`LimitOrdAt-in`{.Agda}、`LimitOrdAt-out`{.Agda})。再从容器 `pairsBound`{.Agda} 分离，得到可构造集合 `codeOrder`{.Agda}，其元素恰是相关元素的有序对 (`codeOrder-fill`{.Agda}、`codeOrder-rep`{.Agda})。于是，只要有限层之序已有，极限层的良序就可供可构造宇宙的公式使用。下一章提供公式 `BeforeAt`{.Agda}，从而实例化 `Described`{.Agda}。
<!--ja-->
## まとめ

極限段階の順序 `limitOrder`{.Agda} は、構成可能宇宙の内部で述べられた。要素の水準、すなわちそれが最初に現れる有限段階は、論理式 `FirstStageAt`{.Agda} で表され、両方向で正しい (`FirstStageAt-in`{.Agda}、`FirstStageAt-out`{.Agda})。最初の相違の一段階は `PrecedesAt`{.Agda} で表され、これも両方向で正しい (`PrecedesAt-in`{.Agda}、`PrecedesAt-out`{.Agda})。有限段階の順序を表す論理式 `BeforeAt`{.Agda} とその二つの法則が与えられれば、論理式 `LimitOrdAt`{.Agda} は水準と `BeforeAt`{.Agda} を組み合わせ、両方向で正しい (`LimitOrdAt-in`{.Agda}、`LimitOrdAt-out`{.Agda})。容器 `pairsBound`{.Agda} からの分出により構成可能集合 `codeOrder`{.Agda} が得られ、その要素は関係にある要素の順序対にちょうど一致する (`codeOrder-fill`{.Agda}、`codeOrder-rep`{.Agda})。こうして、有限段階の順序が与えられれば、極限段階の整列順序は構成可能宇宙の論理式から使えるようになる。次章は論理式 `BeforeAt`{.Agda} を与え、それによって `Described`{.Agda} を具体化する。
<!--/-->
