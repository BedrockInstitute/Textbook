```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The comparison formulas mean what the names say
<!--zh-->
# 比较公式的含义即名字所言
<!--ja-->
# 比較の論理式は名前の言うとおりの意味をもつ
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that the formulas for name comparison are adequate: a concrete name can be inserted into the formulas (`NameAt-fill`{.Agda}), whereas a satisfying assignment is read back only as the sheaf existential statement that suitable names exist (`NameAt-read`{.Agda}). The same holds for leastness among the names of one set and for the comparison of least names. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明名字比较的公式是充分的：具体的名字可以填入公式 (`NameAt-fill`{.Agda})，而由一个满足的赋值反向读取，只得到适当名字存在这一层化存在量化的断言 (`NameAt-read`{.Agda})。对同一集合的名字中的最小性，以及对两个最小名字的比较，情形相同。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、名前の比較を表す論理式が妥当であることを証明する。具体的な名前は論理式に代入できる (`NameAt-fill`{.Agda}) が、充足する割り当てから読み戻せるのは、適切な名前が存在するという層化存在量化の主張だけである (`NameAt-read`{.Agda})。同じ集合を指示する名前の中での最小性と、二つの最小の名前の比較についても同様である。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.NameComparisonAdequacy {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; map♯; bind♯; recΩ; absurd♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp; embed )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Presentation {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #_; ω; ω→ )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; module VCode )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #∈ω; ω-ord )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅ʟ; LsetS )
open import L.Coding.Environment {ℓ} Ω♯⁺r using ( env )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( envOverAt; envOverAt-transport; domAt )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using ( extAt-in; extAt-out; numL; consAtL; sh2; sh3; sh5; sh6 )
open import L.Coding.EnvironmentSet {ℓ} Ω♯⁺r using ( module Recover; envS; envOver )
open import L.Coding.SatisfactionGraph {ℓ} Ω♯⁺r using ( satGraphAt )
open import L.Coding.Satisfaction {ℓ} Ω♯⁺r using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} Ω♯⁺r
  using ( consAtL-in; consAtL-out; asConst; values; envFor; envFor-graph )
  renaming ( graph to envGraph )
open import L.Coding.CodeSet {ℓ} Ω♯⁺r using ( keyS; AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} Ω♯⁺r
  using ( val-at; val-sat; keyIn; keyIn≡; keyIn∈; module Table )
open import L.Choice.CanonicalNames {ℓ} Ω♯⁺r using ( module Naming; limitCode )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯⁺r using ( Limit; limitOrder )
open import L.Choice.NameComparison {ℓ} Ω♯⁺r
  using ( NameAt; NameAt-in; LeastNameAt; ≺At; StepAt; StepOf; StepAt-in; StepAt-out; DenoteOf; DenoteBody; DenoteBody-in; DenoteBody-out
        ; FreeAt; codeFree-in; codeFree-out
        ; graphAt-value; graphAt-only
        ; domAt-numeral; domAt-fill; module Adequacy )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
```

<!--en-->
## What adequacy asks
<!--zh-->
## 充分性要问什么
<!--ja-->
## 妥当性が問うこと
<!--/-->

<!--en-->
A name is finite syntactic data: an arity `k`{.Agda}, a parameter-free formula with `suc k`{.Agda} variable positions, and `k`{.Agda} parameters from a set `A`{.Agda}. It denotes the subset of `A`{.Agda} where the formula holds at those parameters, and one definable subset can have many names. The chapter *Formulas for name comparison* describes names by formulas of the language of sets. The formula `NameAt`{.Agda} describes a name together with the set it denotes, `LeastNameAt`{.Agda} says that a name is least among the names of one set, and `StepAt`{.Agda} compares two least names. A description is adequate when it means what it says, and here this has two directions, filling and reading.
<!--zh-->
名字是有穷的语法数据：一个元数 `k`{.Agda}，一条带有 `suc k`{.Agda} 个变元位置的无参公式，以及取自集合 `A`{.Agda} 的 `k`{.Agda} 个参数。它指称 `A`{.Agda} 中使该公式在这些参数下成立的子集，而同一个可定义子集可以有许多名字。《名字比较的公式》一章用集合论语言的公式来描述名字：`NameAt`{.Agda} 描述一个名字及其所指称的集合，`LeastNameAt`{.Agda} 说明一个名字在指称同一集合的所有名字中最小，`StepAt`{.Agda} 比较两个最小名字。描述的含义与它所言一致时，它就是充分的；在这里，充分性有两个方向：填入与读取。
<!--ja-->
名前は有限な構文データである。アリティ `k`{.Agda}、`suc k`{.Agda} 個の変数位置をもつ無パラメータ論理式、集合 `A`{.Agda} から取った `k`{.Agda} 個のパラメータからなる。名前が指示するのは、その論理式がこれらのパラメータのもとで成り立つ `A`{.Agda} の部分集合であり、一つの定義可能部分集合が多くの名前をもつことがある。「名前の比較を表す論理式」の章は、名前を集合論の言語の論理式で記述した。`NameAt`{.Agda} は名前とそれが指示する集合を記述し、`LeastNameAt`{.Agda} は名前が同じ集合を指示する名前の中で最小であることを表し、`StepAt`{.Agda} は二つの最小の名前を比較する。記述の意味が述べるとおりであるとき、その記述は妥当である。ここでは妥当性に代入と読み戻しの二つの向きがある。
<!--/-->

<!--en-->
Filling goes from the meta-language into the formula. Given a name, we insert its data at the positions of the formula, and the formula is satisfied. Reading goes back: from a satisfied formula we want a name. A satisfied existential statement in the logic of null propositions is a [sheaf existential]{.term-ref #sheaf-existential}, which does not select a witness, so reading can conclude only `∥ X ∥♯[ ℓ ]`{.Agda}, where `X`{.Agda} is the type of names together with their data. This is enough for what follows. The goals are [null propositions]{.term-ref #null-proposition}, and a sheaf existential is eliminated by `recΩ`{.Agda} into a membership statement, by `absurd♯`{.Agda} into the empty type, and by `bind♯`{.Agda} and `map♯`{.Agda} into another sheaf existential. The adequacy theorems of the chapter all have this asymmetric shape, for names, for least names and for one comparison step.
<!--zh-->
填入由元语言走向公式：给定一个名字，把它的数据放进公式的各个位置，公式便得到满足。读取则反过来：由一条被满足的公式，我们希望得到一个名字。在零化命题的逻辑中，被满足的存在量化陈述是一个[层化存在量化]{.term-ref #sheaf-existential}，它并不选出见证，所以读取只能得出 `∥ X ∥♯[ ℓ ]`{.Agda}，其中 `X`{.Agda} 是名字连同其数据的类型。这对后文已经足够。后文的目标都是[零化命题]{.term-ref #null-proposition}，而层化存在量化可以消去到零化命题中：用 `recΩ`{.Agda} 消去到成员关系命题，用 `absurd♯`{.Agda} 消去到空类型，用 `bind♯`{.Agda} 与 `map♯`{.Agda} 消去到另一个层化存在量化。本章的各条充分性定理，对名字、对最小名字、对一步比较，都具有这种不对称的形状。
<!--ja-->
代入はメタ言語から論理式への向きである。名前が与えられたとき、そのデータを論理式の各位置に入れると、論理式が充足される。読み戻しはその逆で、充足された論理式から名前を得たい。零化命題の論理で充足された存在量化の主張は[層化存在量化]{.term-ref #sheaf-existential}であり、証人を選ばない。したがって読み戻しが結論できるのは `∥ X ∥♯[ ℓ ]`{.Agda} だけである。ここで `X`{.Agda} は名前とそのデータの型である。以下の目的にはこれで足りる。ゴールはいずれも[零化命題]{.term-ref #null-proposition}であり、層化存在量化は、`recΩ`{.Agda} によって所属の主張へ、`absurd♯`{.Agda} によって空型へ、`bind♯`{.Agda} と `map♯`{.Agda} によって別の層化存在量化へ除去できる。本章の妥当性の定理は、名前、最小の名前、一回の比較の段階のいずれについても、この非対称な形をしている。
<!--/-->

<!--en-->
We first fix the structure in which the formulas are interpreted and a few tools for vectors. Then we fix a constructible set `A`{.Agda} with a well-order of its members, show how a parameter vector passes between the meta-language and an environment, define the witnesses that fill the denotation clause, and prove the adequacy of `NameAt`{.Agda}. Least names and one comparison step follow from it. An element of `S`{.Agda} is a set of the hierarchy `V♯`{.Agda} together with a proof that it is constructible, and environments are vectors of such elements. For two of them, `x ∈ˢ y`{.Agda} is the null proposition that `x`{.Agda} belongs to `y`{.Agda} in the constructible structure. The relation `_∈ᵗ_`{.Agda} is the membership of the hierarchy itself, stated as a type for the underlying sets. It is the form in which membership is transported and compared below.
<!--zh-->
我们先固定解释公式的结构和几件处理向量的工具；然后固定一个可构造集合 `A`{.Agda} 及其元素上的良序，说明参数向量如何在元语言与环境之间往返，定义填充指称子句的见证，并证明 `NameAt`{.Agda} 的充分性；最小名字与一步比较随之而来。`S`{.Agda} 的元素是[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中的一个集合，连同它可构造的证明，环境就是这类元素的向量。对其中两个元素，`x ∈ˢ y`{.Agda} 是「在可构造结构中 `x`{.Agda} 属于 `y`{.Agda}」这一零化命题。关系 `_∈ᵗ_`{.Agda} 是[层级]{.term-ref #hierarchy}自身的成员关系，作为[底层]{.gloss}集合之间的类型陈述；下文传输与比较成员关系时，用的就是这一形式。
<!--ja-->
まず、論理式を解釈する構造と、ベクトルを扱う道具をいくつか固定する。次に、構成可能集合 `A`{.Agda} とその要素の整列順序を固定し、パラメータのベクトルがメタ言語と環境のあいだをどう行き来するかを示し、表示の節を満たす証人を定義して、`NameAt`{.Agda} の妥当性を証明する。最小の名前と一回の比較の段階はそこから導かれる。`S`{.Agda} の要素は、階層 `V♯`{.Agda} の集合と、それが構成可能であることの証明の組であり、環境はこの種の要素のベクトルである。その二つの要素について、`x ∈ˢ y`{.Agda} は、構成可能な構造で `x`{.Agda} が `y`{.Agda} に属するという零化命題である。関係 `_∈ᵗ_`{.Agda} は階層そのものの所属を、基礎となる集合の間の型として述べたものである。以下で所属を輸送したり比較したりするときは、この形を用いる。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Two tools from the Cubical library serve the vector arguments. `FinVec→Vec`{.Agda} tabulates a family `g : Fin k → X`{.Agda} as a vector of length `k`{.Agda}, and `FinVec→Vec→FinVec`{.Agda} says that reading the tabulation entry by entry returns the family. `constSubstCommSlice`{.Agda} says that a function into a fixed type, applied after transporting its argument along a path in the index, agrees with the same function applied to the original argument. It is used where the type of a formula depends on the carrier.
<!--zh-->
Cubical 库的两件工具服务于向量方面的论证。`FinVec→Vec`{.Agda} 把族 `g : Fin k → X`{.Agda} 列表化为长度为 `k`{.Agda} 的向量，`FinVec→Vec→FinVec`{.Agda} 说明逐项读回这个列表便得到原来的族。`constSubstCommSlice`{.Agda} 说明：取值于固定类型的函数，作用在沿指标上的路径传输过的自变量上，与作用在原自变量上的结果一致。公式的类型依赖于载体时，就要用到它。
<!--ja-->
Cubical ライブラリの二つの道具がベクトルの議論に使われる。`FinVec→Vec`{.Agda} は族 `g : Fin k → X`{.Agda} を長さ `k`{.Agda} のベクトルとして表にまとめ、`FinVec→Vec→FinVec`{.Agda} は、その表を成分ごとに読み戻すと元の族が得られることを述べる。`constSubstCommSlice`{.Agda} は、固定された型への関数を、添字上のパスに沿って輸送した引数に適用した結果が、元の引数に適用した結果と一致することを述べる。論理式の型が台に依存する場面で使う。
<!--/-->

```agda
open import Cubical.Data.Vec.Properties using ( FinVec→Vec; FinVec→Vec→FinVec )
open import Cubical.Foundations.Transport using ( constSubstCommSlice )
```

<!--en-->
The absoluteness module is instantiated at the class `isL`{.Agda} of constructible sets, which is closed under members by `isL-trans`{.Agda}. Opening it exposes the satisfaction relation of the constructible structure, which we write `_⊨_`{.Agda}. For an environment `γ`{.Agda} of elements of `S`{.Agda} and a formula `φ`{.Agda} with constants from `S`{.Agda}, `γ ⊨ φ`{.Agda} is a null proposition, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is its underlying type. Every satisfaction below is of this form.
<!--zh-->
绝对性模块在可构造集合的类 `isL`{.Agda} 处实例化，`isL-trans`{.Agda} 保证该类对元素封闭。打开它便得到可构造结构的满足关系，我们把它写作 `_⊨_`{.Agda}。对 `S`{.Agda} 的元素所成的环境 `γ`{.Agda} 和常元取自 `S`{.Agda} 的公式 `φ`{.Agda}，`γ ⊨ φ`{.Agda} 是一个零化命题，`⟨ γ ⊨ φ ⟩♯`{.Agda} 是它的底层类型。下文的每条满足关系都是这种形式。
<!--ja-->
絶対性のモジュールは、構成可能集合のクラス `isL`{.Agda} で具体化される。このクラスが要素について閉じていることは `isL-trans`{.Agda} が保証する。これを開くと構成可能な構造の充足関係が得られ、これを `_⊨_`{.Agda} と書く。`S`{.Agda} の要素の環境 `γ`{.Agda} と、定数を `S`{.Agda} から取る論理式 `φ`{.Agda} に対し、`γ ⊨ φ`{.Agda} は零化命題であり、`⟨ γ ⊨ φ ⟩♯`{.Agda} がその基礎型である。以下の充足関係はすべてこの形をしている。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## Positions and vectors
<!--zh-->
## 位置与向量
<!--ja-->
## 位置とベクトル
<!--/-->

<!--en-->
The step formula `StepAt`{.Agda} binds six witnesses before it compares anything: the code, the arity numeral and the parameter graph of a first name, and the same three data of a second name. Each witness is pushed onto the front of the environment, so beneath the last binder the environment reads `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda}, and the six data lie at the positions 5, 4, 3, 2, 1, 0 in the order in which they were bound. We name these positions once, so that every later use is aligned with the binders. The code, arity and graph of the first name are at `s6a`{.Agda}, `a6a`{.Agda} and `e6a`{.Agda}.
<!--zh-->
步进公式 `StepAt`{.Agda} 在作任何比较之前先绑定六个见证：第一个名字的码、元数数码和参数图，以及第二个名字的同样三项数据。每个见证都压在环境的最前端，所以在最后一个约束子之下，环境为 `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda}，六项数据按绑定的先后依次位于位置 5、4、3、2、1、0。我们把这些位置一次性命名，使后文的每次使用都与约束子对齐。第一个名字的码、元数与图分别位于 `s6a`{.Agda}、`a6a`{.Agda} 与 `e6a`{.Agda}。
<!--ja-->
ステップの論理式 `StepAt`{.Agda} は、何かを比較する前に六つの証人を束縛する。第一の名前の符号、アリティの数項、パラメータのグラフと、第二の名前の同じ三つのデータである。各証人は環境の先頭に積まれるので、最後の束縛子の下では環境は `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda} となり、六つのデータは束縛された順に位置 5、4、3、2、1、0 にある。これらの位置に一度だけ名前を付け、以後のすべての使用が束縛子と揃うようにする。第一の名前の符号、アリティ、グラフは `s6a`{.Agda}、`a6a`{.Agda}、`e6a`{.Agda} にある。
<!--/-->

```agda
private

  s6a a6a e6a s6b a6b e6b : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  s6a = suc (suc (suc (suc (suc zero))))
  a6a = suc (suc (suc (suc zero)))
  e6a = suc (suc (suc zero))
```

<!--en-->
The code, arity and graph of the second name lie at `s6b`{.Agda}, `a6b`{.Agda} and `e6b`{.Agda}, that is, at the positions 2, 1 and 0.
<!--zh-->
第二个名字的码、元数与图位于 `s6b`{.Agda}、`a6b`{.Agda} 与 `e6b`{.Agda}，即位置 2、1 与 0。
<!--ja-->
第二の名前の符号、アリティ、グラフは `s6b`{.Agda}、`a6b`{.Agda}、`e6b`{.Agda}、すなわち位置 2、1、0 にある。
<!--/-->

```agda
  s6b = suc (suc zero)
  a6b = suc zero
  e6b = zero
```

<!--en-->
The parameters of a name are presented in two ways in the arguments below. A vector of members of `A`{.Agda} is mapped entry by entry into model elements, and a family recovered from an environment is tabulated as a vector. In both cases an entry has to be read back, and one lemma removes each of the two layers of presentation.
<!--zh-->
下文的论证以两种方式呈现名字的参数。`A`{.Agda} 的元素所成的向量被逐项映射为模型元素，而从环境恢复出的族被列表化为向量。两种情形都要把条目读回来，每一重呈现各由一条引理消去。
<!--ja-->
以下の議論では、名前のパラメータが二通りに提示される。`A`{.Agda} の要素のベクトルは成分ごとにモデルの要素へ写され、環境から復元された族はベクトルとして表にまとめられる。どちらの場合も成分を読み戻す必要があり、提示の二つの段をそれぞれ一つの補題が取り除く。
<!--/-->

<!--en-->
**Lemma** (`lookup-map`{.Agda}) Looking up the index `i`{.Agda} in `map f v`{.Agda} gives `f`{.Agda} applied to the entry of `v`{.Agda} at `i`{.Agda}.
<!--zh-->
**引理** (`lookup-map`{.Agda}) 在 `map f v`{.Agda} 的索引 `i`{.Agda} 处读出的，是把 `f`{.Agda} 施于 `v`{.Agda} 在 `i`{.Agda} 处的条目所得的结果。
<!--ja-->
**補題** (`lookup-map`{.Agda}) `map f v`{.Agda} の添字 `i`{.Agda} にある成分は、`v`{.Agda} の `i`{.Agda} 番目の成分に `f`{.Agda} を適用したものである。
<!--/-->

```agda
lookup-map : {ℓ' ℓ'' : Level} {X : Type ℓ'} {Y : Type ℓ''} (f : X → Y)
             {k : ℕ} (v : Vec X k) (i : Fin k)
           → lookup i (map f v) ≡ f (lookup i v)
```

<!--en-->
**Proof** Induction on the vector. At the head the equation holds by `refl`{.Agda}, and at a tail it is the induction hypothesis.
<!--zh-->
**证明** 对向量归纳。首项处等式由 `refl`{.Agda} 成立，尾项处就是归纳假设。
<!--ja-->
**証明** ベクトルについて帰納法を用いる。先頭の場合は `refl`{.Agda} で成り立ち、後尾の場合は帰納法の仮定そのものである。
<!--/-->

```agda
lookup-map f (x ∷ v) zero    = refl
lookup-map f (x ∷ v) (suc i) = lookup-map f v i
```

<!--en-->
**Lemma** (`lookup-tab`{.Agda}) Looking up the index `i`{.Agda} in the tabulation `FinVec→Vec g`{.Agda} returns `g i`{.Agda}. The proof evaluates the path `FinVec→Vec→FinVec g`{.Agda}, an equality between functions, at the index `i`{.Agda}.
<!--zh-->
**引理** (`lookup-tab`{.Agda}) 在列表 `FinVec→Vec g`{.Agda} 的索引 `i`{.Agda} 处读出的就是 `g i`{.Agda}。证明是把函数之间的等式 `FinVec→Vec→FinVec g`{.Agda} 在索引 `i`{.Agda} 处取值。
<!--ja-->
**補題** (`lookup-tab`{.Agda}) 表 `FinVec→Vec g`{.Agda} の添字 `i`{.Agda} にある成分は `g i`{.Agda} である。証明は、関数の間の等式 `FinVec→Vec→FinVec g`{.Agda} を添字 `i`{.Agda} で評価することである。
<!--/-->

```agda
lookup-tab : {ℓ' : Level} {X : Type ℓ'} {k : ℕ} (g : Fin k → X) (i : Fin k)
           → lookup i (FinVec→Vec g) ≡ g i
lookup-tab g i j = FinVec→Vec→FinVec g j i
```

<!--en-->
## The fixed set and its names
<!--zh-->
## 固定的集合及其名字
<!--ja-->
## 固定した集合とその名前
<!--/-->

<!--en-->
From now on we fix a constructible set. The module `At`{.Agda} takes a set `A`{.Agda} of the hierarchy, a proof `pA`{.Agda} that it is constructible, and a strict well-order `w`{.Agda} of the small type `⟪ A ⟫`{.Agda} that indexes its members. Everything below lives inside this module, so the set and its order are available throughout without being passed as arguments.
<!--zh-->
从现在起我们固定一个可构造集合。模块 `At`{.Agda} 以[层级]{.term-ref #hierarchy}中的集合 `A`{.Agda}、它可构造的证明 `pA`{.Agda}，以及索引其元素的小类型 `⟪ A ⟫`{.Agda} 上的严格良序 `w`{.Agda} 为参数。下文都在这个模块之内，所以集合与它的序无需作为参数传递，处处可用。
<!--ja-->
ここから先は構成可能集合を一つ固定する。モジュール `At`{.Agda} は、階層の集合 `A`{.Agda}、それが構成可能であることの証明 `pA`{.Agda}、その要素を添字づける小さい型 `⟪ A ⟫`{.Agda} 上の狭義整列順序 `w`{.Agda} を引数にとる。以下はすべてこのモジュールの内部にあり、集合とその順序は引数として渡さなくてもいつでも使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We write `Aʟ`{.Agda} for the pair of `A`{.Agda} and its proof, an element of `S`{.Agda}. Formulas below use this element as their carrier, not only its underlying set: the type of a formula and of its satisfaction set depends on the whole element, including the proof of constructibility. The module `Naming A w`{.Agda} supplies the meta-language side against which adequacy is measured, and it is opened privately as `NM`{.Agda}.
<!--zh-->
我们把 `A`{.Agda} 与它的证明所成的序对记作 `Aʟ`{.Agda}，它是 `S`{.Agda} 的元素。下文的公式以这个元素而不仅仅是它的[底层]{.gloss}集合作载体：公式的类型及其满足关系集依赖于整个元素，包括可构造性的证明。模块 `Naming A w`{.Agda} 提供衡量充分性的元语言一侧，并以 `NM`{.Agda} 为名私有地打开。
<!--ja-->
`A`{.Agda} とその証明の対を `Aʟ`{.Agda} と書く。これは `S`{.Agda} の要素である。以下の論理式は、その基礎となる集合だけでなく、この要素を台として用いる。論理式の型とその充足関係集合は、構成可能性の証明も含めた要素全体に依存するからである。モジュール `Naming A w`{.Agda} は、妥当性の基準となるメタ言語の側を与え、`NM`{.Agda} という名前で非公開に開かれる。
<!--/-->

```agda
  private
    Aʟ : S
    Aʟ = A , pA

    module NM = Naming A w
```

<!--en-->
The module `Adequacy`{.Agda} of the chapter on name comparison provides what the formulas need from the carrier: the embedding `ix`{.Agda} of the members of `⟪ A ⟫`{.Agda} into the hierarchy, the family `pfam`{.Agda} of ambient sets underlying the parameters of a name, and the module `Keys`{.Agda} that compares two names by their three keys.
<!--zh-->
名字比较一章中的模块 `Adequacy`{.Agda} 提供公式从载体取用的东西：把 `⟪ A ⟫`{.Agda} 的元素嵌入[层级]{.term-ref #hierarchy}的映射 `ix`{.Agda}，名字的参数所对应的外围集合族 `pfam`{.Agda}，以及按三个键比较两个名字的模块 `Keys`{.Agda}。
<!--ja-->
名前の比較の章のモジュール `Adequacy`{.Agda} は、論理式が台から必要とするものを与える。`⟪ A ⟫`{.Agda} の要素を階層へ埋め込む `ix`{.Agda}、名前のパラメータの基礎となる外側の集合の族 `pfam`{.Agda}、二つの名前を三つの鍵で比較するモジュール `Keys`{.Agda} である。
<!--/-->

```agda
  open Adequacy A pA w using ( ix; pfam; module Keys )
```

<!--en-->
A name is a dependent triple `Name`{.Agda}: an arity `k`{.Agda}, a parameter-free formula with `suc k`{.Agda} variable positions, and a vector of exactly `k`{.Agda} members of `A`{.Agda}, which are read by `arity`{.Agda}, `formula`{.Agda} and `params`{.Agda}. Its code `codeOf`{.Agda} comes from the formula. Its denotation `denote`{.Agda} is the subset of `A`{.Agda} cut out by the formula at the parameters, where `environment t m`{.Agda} is the environment that places the candidate `m`{.Agda} in front of the parameters of `t`{.Agda}. The order `_≺ₙ_`{.Agda} compares codes first by `limitOrder`{.Agda}, then arities by the order of the natural numbers, and finally parameter vectors lexicographically by `w`{.Agda}.
<!--zh-->
名字是依值三元组 `Name`{.Agda}：元数 `k`{.Agda}、带有 `suc k`{.Agda} 个变元位置的无参公式，以及恰由 `A`{.Agda} 的 `k`{.Agda} 个元素组成的向量，分别由 `arity`{.Agda}、`formula`{.Agda} 与 `params`{.Agda} 读出。它的码 `codeOf`{.Agda} 取自公式。它的指称 `denote`{.Agda} 是该公式在这些参数下从 `A`{.Agda} 中界定出的子集，其中 `environment t m`{.Agda} 是把候选元素 `m`{.Agda} 放在 `t`{.Agda} 的参数之前所得的环境。序 `_≺ₙ_`{.Agda} 先用 `limitOrder`{.Agda} 比较码，再按自然数的序比较元数，最后用 `w`{.Agda} 按字典序比较参数向量。
<!--ja-->
名前は依存的な三つ組 `Name`{.Agda} である。アリティ `k`{.Agda}、`suc k`{.Agda} 個の変数位置をもつ無パラメータ論理式、`A`{.Agda} の要素をちょうど `k`{.Agda} 個並べたベクトルからなり、それぞれ `arity`{.Agda}、`formula`{.Agda}、`params`{.Agda} で読み出される。符号 `codeOf`{.Agda} は論理式から得られる。表示 `denote`{.Agda} は、そのパラメータのもとで論理式が `A`{.Agda} から切り出す部分集合で、ここで `environment t m`{.Agda} は候補の要素 `m`{.Agda} を `t`{.Agda} のパラメータの前に置いた環境である。順序 `_≺ₙ_`{.Agda} は、まず符号を `limitOrder`{.Agda} で比較し、次にアリティを自然数の順序で比較し、最後にパラメータのベクトルを `w`{.Agda} によって辞書式に比較する。
<!--/-->

```agda
  open NM using
    ( Name; arity; formula; params; codeOf; denote; environment
    ; _≺ₙ_ )
```

<!--en-->
## Parameters as an environment
<!--zh-->
## 参数作为环境
<!--ja-->
## パラメータを環境として
<!--/-->

<!--en-->
A parameter vector enters a formula as the graph of an environment. The formula `envOverAt e a B`{.Agda} says that the set at the position `e`{.Agda} is a single-valued graph whose domain is the set at `a`{.Agda}, whose values lie in the set at `B`{.Agda}, and which has no member that is not a pair.
<!--zh-->
参数向量以环境的图的形式进入公式。公式 `envOverAt e a B`{.Agda} 说明位置 `e`{.Agda} 处的集合是一个单值图，其定义域是 `a`{.Agda} 处的集合，取值落在 `B`{.Agda} 处的集合中，并且不含非有序对的元素。
<!--ja-->
パラメータのベクトルは、環境のグラフとして論理式に入る。論理式 `envOverAt e a B`{.Agda} は、位置 `e`{.Agda} の集合が一価のグラフであり、その定義域が `a`{.Agda} の集合、値が `B`{.Agda} の集合に属し、対でない要素を含まないことを述べる。
<!--/-->

<!--en-->
**Lemma** (`paramSeq-in`{.Agda}) Let `g : Fin k → ⟪ A ⟫`{.Agda} be a family of parameters. If the positions `e`{.Agda}, `a`{.Agda} and `B`{.Agda} of an environment `γ`{.Agda} hold the graph of `g`{.Agda}, the numeral `# k`{.Agda} and the set `A`{.Agda}, then `γ`{.Agda} satisfies `envOverAt e a B`{.Agda}.
<!--zh-->
**引理** (`paramSeq-in`{.Agda}) 设 `g : Fin k → ⟪ A ⟫`{.Agda} 是一族参数。若环境 `γ`{.Agda} 的位置 `e`{.Agda}、`a`{.Agda} 与 `B`{.Agda} 分别存放 `g`{.Agda} 的图、数码 `# k`{.Agda} 与集合 `A`{.Agda}，则 `γ`{.Agda} 满足 `envOverAt e a B`{.Agda}。
<!--ja-->
**補題** (`paramSeq-in`{.Agda}) `g : Fin k → ⟪ A ⟫`{.Agda} をパラメータの族とする。環境 `γ`{.Agda} の位置 `e`{.Agda}、`a`{.Agda}、`B`{.Agda} が、それぞれ `g`{.Agda} のグラフ、数項 `# k`{.Agda}、集合 `A`{.Agda} をもつならば、`γ`{.Agda} は `envOverAt e a B`{.Agda} を満たす。
<!--/-->

```agda
  paramSeq-in : ∀ {n} (e a B : Fin n) (γ : Vec S n) (k : ℕ) (g : Fin k → ⟪ A ⟫)
              → (lookup e γ) .fst ≡ env (λ i → ix (g i))
              → (lookup a γ) .fst ≡ # k
              → (lookup B γ) .fst ≡ A
              → ⟨ γ ⊨ envOverAt e a B ⟩♯
```

<!--en-->
**Proof** The canonical environment with the entries `Aʟ`{.Agda}, `# k`{.Agda} and `envS Aʟ g`{.Agda} satisfies the four conditions at its positions 2, 1 and 0, by `envOver Aʟ g`{.Agda}. The theorem `envOverAt-transport`{.Agda} carries this satisfaction to `γ`{.Agda} along the three equations `qe`{.Agda}, `qa`{.Agda} and `qB`{.Agda}. They are used reversed, because the transport starts at the canonical sets and ends at the sets stored in the requested positions.
<!--zh-->
**证明** 以 `Aʟ`{.Agda}、`# k`{.Agda}、`envS Aʟ g`{.Agda} 为条目的典范环境，由 `envOver Aʟ g`{.Agda}，在其位置 2、1、0 处满足这四个条件。定理 `envOverAt-transport`{.Agda} 沿三个等式 `qe`{.Agda}、`qa`{.Agda}、`qB`{.Agda} 把这一满足关系传输到 `γ`{.Agda}。这些等式要反过来用，因为传输从典范的集合出发，终于所求位置上存放的集合。
<!--ja-->
**証明** `Aʟ`{.Agda}、`# k`{.Agda}、`envS Aʟ g`{.Agda} を成分とする標準的な環境は、`envOver Aʟ g`{.Agda} により、位置 2、1、0 で四つの条件を満たす。定理 `envOverAt-transport`{.Agda} は、三つの等式 `qe`{.Agda}、`qa`{.Agda}、`qB`{.Agda} に沿って、この充足を `γ`{.Agda} へ輸送する。等式は逆向きに使う。輸送は標準的な集合から出発し、求める位置に置かれた集合で終わるからである。
<!--/-->

```agda
  paramSeq-in e a B γ k g qe qa qB =
    envOverAt-transport (Aʟ ∷ (# k , numL k) ∷ envS Aʟ g ∷ []) γ
      (suc (suc zero)) (suc zero) zero e a B
      (sym qe) (sym qa) (sym qB) (envOver Aʟ g)
```

<!--en-->
The recovery below produces a family `g`{.Agda}, whereas a name stores a vector. To compare them, the graph of the family and the graph of its tabulation must agree. The private lemma `ix-tab`{.Agda} shows that the graph of the family `λ i → ix (g i)`{.Agda} is the graph of the family read off the tabulation of `g`{.Agda}. At each index `lookup-tab`{.Agda} identifies the two entries, and function extensionality and congruence of `env`{.Agda} lift this to the graphs.
<!--zh-->
下面的恢复过程得到的是一个族 `g`{.Agda}，而名字存放的是向量。要比较二者，族的图与它的列表的图必须一致。私有引理 `ix-tab`{.Agda} 证明：族 `λ i → ix (g i)`{.Agda} 的图，就是由 `g`{.Agda} 的列表读出的族的图。在每个索引处，`lookup-tab`{.Agda} 把两个条目等同起来，再由函数外延性与 `env`{.Agda} 的同余性把它提升到图。
<!--ja-->
以下の復元で得られるのは族 `g`{.Agda} であるが、名前が保存しているのはベクトルである。両者を比べるには、族のグラフとその表のグラフが一致しなければならない。非公開の補題 `ix-tab`{.Agda} は、族 `λ i → ix (g i)`{.Agda} のグラフが、`g`{.Agda} の表から読み出した族のグラフに等しいことを示す。各添字で `lookup-tab`{.Agda} が二つの成分を同一視し、関数外延性と `env`{.Agda} の合同性がそれをグラフへ持ち上げる。
<!--/-->

```agda
  private
    ix-tab : {k : ℕ} (g : Fin k → ⟪ A ⟫)
           → env (λ i → ix (g i)) ≡ env (λ i → ix (lookup i (FinVec→Vec g)))
    ix-tab g = cong env (funExt (λ i → cong ix (sym (lookup-tab g i))))
```

<!--en-->
For the reverse direction, let `h`{.Agda} prove that the set at the position `e`{.Agda} satisfies `envOverAt e a B`{.Agda}, and let `qa`{.Agda} and `qB`{.Agda} identify the set at `a`{.Agda} with the numeral `# k`{.Agda} and the set at `B`{.Agda} with `A`{.Agda}. No presentation of the set at `e`{.Agda} as a graph is assumed. Finding one is the task.
<!--zh-->
反向的情形中，设 `h`{.Agda} 证明位置 `e`{.Agda} 处的集合满足 `envOverAt e a B`{.Agda}，并设 `qa`{.Agda} 与 `qB`{.Agda} 分别把 `a`{.Agda} 处的集合等同于数码 `# k`{.Agda}、把 `B`{.Agda} 处的集合等同于 `A`{.Agda}。我们并未假定 `e`{.Agda} 处的集合已经呈现为某个图，要做的正是找出这样一个图。
<!--ja-->
逆向きの場合には、`h`{.Agda} を位置 `e`{.Agda} の集合が `envOverAt e a B`{.Agda} を満たすことの証明とし、`qa`{.Agda} と `qB`{.Agda} が、`a`{.Agda} の集合を数項 `# k`{.Agda} と、`B`{.Agda} の集合を `A`{.Agda} と同一視するとする。`e`{.Agda} の集合がグラフとして提示されているとは仮定しない。そのような提示を見つけることが課題である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (e a B : Fin n) (γ : Vec S n) (k : ℕ)
           (qa : (lookup a γ) .fst ≡ # k) (qB : (lookup B γ) .fst ≡ A)
           (h : ⟨ γ ⊨ envOverAt e a B ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `Recover`{.Agda} constructs from these data a family `R.g`{.Agda} indexed by `Fin k`{.Agda}, together with a proof that the set at `e`{.Agda} is its graph. The family is data and not merely a sheaf existential. Each position has an entry, by the domain condition, and the entry is unique, by single-valuedness. Since `S`{.Agda} is a sheaf, the extraction theorem returns the entry itself, with no choice involved.
<!--zh-->
模块 `Recover`{.Agda} 由这些数据构造出一个以 `Fin k`{.Agda} 为指标的族 `R.g`{.Agda}，并证明 `e`{.Agda} 处的集合就是它的图。这个族是数据，而不只是层化存在量化：由定义域条件，每个位置都有条目；由单值性，条目唯一。由于 `S`{.Agda} 是[层]{.term-ref #sheaf}，抽取定理返回的就是条目本身，其间不涉及任何选取。
<!--ja-->
モジュール `Recover`{.Agda} は、これらのデータから `Fin k`{.Agda} で添字づけられた族 `R.g`{.Agda} と、`e`{.Agda} の集合がそのグラフであることの証明を構成する。この族は層化存在量化にとどまらず、データである。定義域の条件により各位置に項目があり、一価性によりその項目は一意である。`S`{.Agda} は層なので、取り出し定理が項目そのものを返し、選択は一切用いない。
<!--/-->

```agda
    private module R = Recover Aʟ k γ e a B qa qB h
```

<!--en-->
**Definition** (`paramSeq-out`{.Agda}) Tabulating `R.g`{.Agda} gives the vector of parameters, of length `k`{.Agda}.
<!--zh-->
**定义** (`paramSeq-out`{.Agda}) 把 `R.g`{.Agda} 列表化，得到长度为 `k`{.Agda} 的参数向量。
<!--ja-->
**定義** (`paramSeq-out`{.Agda}) `R.g`{.Agda} を表にまとめると、長さ `k`{.Agda} のパラメータのベクトルが得られる。
<!--/-->

```agda
    paramSeq-out : Vec ⟪ A ⟫ k
    paramSeq-out = FinVec→Vec R.g
```

<!--en-->
**Construction** (`paramSeq-rec`{.Agda} `paramSeq-tab`{.Agda})

- `paramSeq-rec`{.Agda} says that the set at the position `e`{.Agda} is the graph of the family `R.g`{.Agda}, by `R.recovers`{.Agda}.
- `paramSeq-tab`{.Agda} says that this graph equals the graph of the tabulated vector, by `ix-tab`{.Agda}.
<!--zh-->
**构造** (`paramSeq-rec`{.Agda} `paramSeq-tab`{.Agda})

- `paramSeq-rec`{.Agda} 说明位置 `e`{.Agda} 处的集合是族 `R.g`{.Agda} 的图，由 `R.recovers`{.Agda} 得到。
- `paramSeq-tab`{.Agda} 说明这个图等于列表化后向量的图，由 `ix-tab`{.Agda} 得到。
<!--ja-->
**構成** (`paramSeq-rec`{.Agda} `paramSeq-tab`{.Agda})

- `paramSeq-rec`{.Agda} は、位置 `e`{.Agda} の集合が族 `R.g`{.Agda} のグラフであることを述べる。これは `R.recovers`{.Agda} による。
- `paramSeq-tab`{.Agda} は、このグラフが表にしたベクトルのグラフに等しいことを述べる。これは `ix-tab`{.Agda} による。
<!--/-->

```agda
    paramSeq-rec : (lookup e γ) .fst ≡ env (λ i → ix (R.g i))
    paramSeq-rec = R.recovers

    paramSeq-tab : env (λ i → ix (R.g i)) ≡ env (λ i → ix (lookup i paramSeq-out))
    paramSeq-tab = ix-tab R.g
```

<!--en-->
**Lemma** (`paramSeq-graph`{.Agda}) The set at the position `e`{.Agda} is the graph of the vector `paramSeq-out`{.Agda}.
<!--zh-->
**引理** (`paramSeq-graph`{.Agda}) 位置 `e`{.Agda} 处的集合是向量 `paramSeq-out`{.Agda} 的图。
<!--ja-->
**補題** (`paramSeq-graph`{.Agda}) 位置 `e`{.Agda} の集合は、ベクトル `paramSeq-out`{.Agda} のグラフである。
<!--/-->

```agda
    paramSeq-graph : (lookup e γ) .fst
                   ≡ env (λ i → ix (lookup i paramSeq-out))
```

<!--en-->
**Proof** Compose the two equations. This is the form that a name stores: for the name with arity `k`{.Agda} and parameters `paramSeq-out`{.Agda}, the graph `env (pfam t)`{.Agda} is exactly the graph on the right.
<!--zh-->
**证明** 把两个等式复合。这正是名字所存放的形式：对于元数为 `k`{.Agda}、参数为 `paramSeq-out`{.Agda} 的名字，图 `env (pfam t)`{.Agda} 恰是右边这个图。
<!--ja-->
**証明** 二つの等式を合成する。これは名前が保存している形である。アリティ `k`{.Agda}、パラメータ `paramSeq-out`{.Agda} の名前については、グラフ `env (pfam t)`{.Agda} がちょうど右辺のグラフになる。
<!--/-->

```agda
    paramSeq-graph = paramSeq-rec ∙ paramSeq-tab
```

</div>
</details>

<!--en-->
## Four sealed witnesses
<!--zh-->
## 四个封存的见证
<!--ja-->
## 四つの封じられた証人
<!--/-->

<!--en-->
The denotation clause `DenoteBody`{.Agda} has four existential witnesses of its own, distinct from the four conjuncts of `NameAt`{.Agda}: an extended environment, its length numeral, a key in the code set, and the value of the uniform satisfaction table at that key. For a name `t`{.Agda} and a candidate member `m`{.Agda} we construct all four. Each construction is sealed with `opaque`{.Agda}, so that outside it only the equations proved next are available, and later arguments cannot depend on how a witness is built.
<!--zh-->
指称子句 `DenoteBody`{.Agda} 自带四个存在见证，它们不同于 `NameAt`{.Agda} 的四个合取项：一个扩张环境、它的长度数码、码集中的一个键，以及一致满足关系表在该键处的取值。对名字 `t`{.Agda} 和候选元素 `m`{.Agda}，我们把四者都构造出来。每个构造都用 `opaque`{.Agda} 封存，因此在它之外只能使用随后证明的等式，后文的论证不会依赖见证是如何构造的。
<!--ja-->
表示の節 `DenoteBody`{.Agda} は、`NameAt`{.Agda} の四つの連言肢とは別に、四つの存在証人をもつ。拡張された環境、その長さの数項、符号集合の鍵、その鍵における統一充足関係表の値である。名前 `t`{.Agda} と候補の要素 `m`{.Agda} に対し、この四つをすべて構成する。各構成は `opaque`{.Agda} で封じられ、その外では次に証明する等式だけが使える。そのため、後の議論は証人の作り方に依存しない。
<!--/-->

<!--en-->
**Construction** (`envAt`{.Agda}) The first witness is the environment obtained from `t`{.Agda} and `m`{.Agda}. The assignment `environment t m`{.Agda} places `m`{.Agda} before the parameters of `t`{.Agda}, and `envFor Aʟ`{.Agda} represents it as an element of `S`{.Agda}. The construction `envFor`{.Agda} includes the proof of constructibility, so `envAt t m`{.Agda} can occupy a position of an environment.
<!--zh-->
**构造** (`envAt`{.Agda}) 第一个见证是由 `t`{.Agda} 与 `m`{.Agda} 得到的环境。赋值 `environment t m`{.Agda} 把 `m`{.Agda} 放在 `t`{.Agda} 的参数之前，`envFor Aʟ`{.Agda} 把它表示为 `S`{.Agda} 的元素。构造 `envFor`{.Agda} 带有可构造性的证明，所以 `envAt t m`{.Agda} 可以占据环境中的一个位置。
<!--ja-->
**構成** (`envAt`{.Agda}) 第一の証人は、`t`{.Agda} と `m`{.Agda} から得られる環境である。割り当て `environment t m`{.Agda} は `m`{.Agda} を `t`{.Agda} のパラメータの前に置き、`envFor Aʟ`{.Agda} がそれを `S`{.Agda} の要素として表す。構成 `envFor`{.Agda} は構成可能性の証明を含むので、`envAt t m`{.Agda} は環境の位置を占めることができる。
<!--/-->

```agda
  opaque
    envAt : Name → ⟪ A ⟫ → S
    envAt t m = envFor Aʟ (environment t m)
```

<!--en-->
**Lemma** (`envAt-fst`{.Agda}) The underlying set of `envAt t m`{.Agda} is `envGraph Aʟ (environment t m)`{.Agda}, the canonical graph of the candidate followed by the parameters. Formulas inspect the underlying set of an element, and this is the presentation that the extension formula `consAtL`{.Agda} and the domain formula `domAt`{.Agda} both need. The proof is `envFor-graph`{.Agda}.
<!--zh-->
**引理** (`envAt-fst`{.Agda}) `envAt t m`{.Agda} 的[底层]{.gloss}集合是 `envGraph Aʟ (environment t m)`{.Agda}，即候选元素之后接参数的典范图。公式考察的是元素的[底层]{.gloss}集合，扩张公式 `consAtL`{.Agda} 与定义域公式 `domAt`{.Agda} 需要的都是这种呈现。证明是 `envFor-graph`{.Agda}。
<!--ja-->
**補題** (`envAt-fst`{.Agda}) `envAt t m`{.Agda} の基礎となる集合は `envGraph Aʟ (environment t m)`{.Agda} であり、これは候補の要素にパラメータが続く標準的なグラフである。論理式が調べるのは要素の基礎集合であり、拡張の論理式 `consAtL`{.Agda} も定義域の論理式 `domAt`{.Agda} も、この提示を必要とする。証明は `envFor-graph`{.Agda} である。
<!--/-->

```agda
    envAt-fst : (t : Name) (m : ⟪ A ⟫)
              → (envAt t m) .fst ≡ envGraph Aʟ (environment t m)
    envAt-fst t m = envFor-graph Aʟ (environment t m)
```

<!--en-->
**Construction** (`numAt`{.Agda} `numAt-fst`{.Agda})

- `numAt`{.Agda} is the second witness. For a number `j`{.Agda}, `numAt j`{.Agda} represents it by the von Neumann numeral `# j`{.Agda} together with its proof `numL j`{.Agda} of constructibility. The denotation argument uses it at `suc (arity t)`{.Agda}, the length of the extended environment: one position for the candidate and `arity t`{.Agda} for the parameters.
- `numAt-fst`{.Agda} says that the underlying set of `numAt j`{.Agda} is `# j`{.Agda}, by `refl`{.Agda}. It connects the length of the extended vector in the meta-language with the numeral that `domAt`{.Agda} sees.
<!--zh-->
**构造** (`numAt`{.Agda} `numAt-fst`{.Agda})

- `numAt`{.Agda} 是第二个见证。对数 `j`{.Agda}，`numAt j`{.Agda} 用冯·诺伊曼数码 `# j`{.Agda} 及其可构造性证明 `numL j`{.Agda} 表示它。指称论证在 `suc (arity t)`{.Agda} 处使用它，这是扩张环境的长度：候选元素占一个位置，`arity t`{.Agda} 个位置留给参数。
- `numAt-fst`{.Agda} 说明 `numAt j`{.Agda} 的[底层]{.gloss}集合是 `# j`{.Agda}，由 `refl`{.Agda} 得到。它把元语言中扩张向量的长度与 `domAt`{.Agda} 所见的数码连接起来。
<!--ja-->
**構成** (`numAt`{.Agda} `numAt-fst`{.Agda})

- `numAt`{.Agda} は第二の証人である。自然数 `j`{.Agda} に対し、`numAt j`{.Agda} は、フォン・ノイマンの数項 `# j`{.Agda} とその構成可能性の証明 `numL j`{.Agda} によってそれを表す。表示の議論はこれを `suc (arity t)`{.Agda} で使う。これは拡張された環境の長さであり、候補の要素に一つ、パラメータに `arity t`{.Agda} 個の位置がある。
- `numAt-fst`{.Agda} は、`numAt j`{.Agda} の基礎集合が `# j`{.Agda} であることを `refl`{.Agda} で述べる。メタ言語での拡張ベクトルの長さと、`domAt`{.Agda} が見る数項を結び付ける。
<!--/-->

```agda
    numAt : ℕ → S
    numAt j = # j , numL j

    numAt-fst : (j : ℕ) → (numAt j) .fst ≡ # j
    numAt-fst j = refl
```

<!--en-->
**Construction** (`keyAt`{.Agda}) The third witness is the key at which the uniform satisfaction table stores the formula of the name. The formula `formula t`{.Agda} has no constants, and `embed`{.Agda} regards it as a formula whose constants range over the members of `A`{.Agda}, without using any of them. The construction `keyIn Aʟ`{.Agda} packages its key as an element of `S`{.Agda}.
<!--zh-->
**构造** (`keyAt`{.Agda}) 第三个见证是一致满足关系表存放该名字公式的键。公式 `formula t`{.Agda} 不含常元，`embed`{.Agda} 把它看作常元取自 `A`{.Agda} 之元素的公式，而并未真正用到任何常元。构造 `keyIn Aʟ`{.Agda} 把它的键包装为 `S`{.Agda} 的元素。
<!--ja-->
**構成** (`keyAt`{.Agda}) 第三の証人は、統一充足関係表がその名前の論理式を保存する鍵である。論理式 `formula t`{.Agda} は定数を含まず、`embed`{.Agda} はそれを、定数が `A`{.Agda} の要素を動く論理式とみなすが、定数を実際に使うことはない。構成 `keyIn Aʟ`{.Agda} はその鍵を `S`{.Agda} の要素としてまとめる。
<!--/-->

```agda
    keyAt : Name → S
    keyAt t = keyIn Aʟ (embed (formula t))
```

<!--en-->
**Lemma** (`keyAt-fst`{.Agda}) The underlying set of `keyAt t`{.Agda} is the key `keyS Aʟ (embed (formula t))`{.Agda} of the code-set interface. Later arguments can therefore use the packaged element while reasoning about the concrete ordered pair supplied by `keyS`{.Agda}. The proof is `keyIn≡`{.Agda}.
<!--zh-->
**引理** (`keyAt-fst`{.Agda}) `keyAt t`{.Agda} 的[底层]{.gloss}集合是码集接口的键 `keyS Aʟ (embed (formula t))`{.Agda}。因此后文的论证可以使用包装好的元素，同时对 `keyS`{.Agda} 给出的具体有序对作推理。证明是 `keyIn≡`{.Agda}。
<!--ja-->
**補題** (`keyAt-fst`{.Agda}) `keyAt t`{.Agda} の基礎集合は、符号集合のインターフェースの鍵 `keyS Aʟ (embed (formula t))`{.Agda} である。したがって後の議論は、まとめられた要素を使いながら、`keyS`{.Agda} が与える具体的な順序対について推論できる。証明は `keyIn≡`{.Agda} である。
<!--/-->

```agda
    keyAt-fst : (t : Name)
              → (keyAt t) .fst ≡ (keyS Aʟ (embed (formula t))) .fst
    keyAt-fst t = keyIn≡ Aʟ (embed (formula t))
```

<!--en-->
**Lemma** (`keyAt-∈`{.Agda}) The key `keyAt t`{.Agda} belongs to `AllCodes Aʟ`{.Agda}. This is a semantic requirement. The satisfaction graph has its intended value at the keys of genuine formulas, whereas its behaviour away from the code set is not determined. So `keyAt-∈`{.Agda} is what allows the table value at `keyAt t`{.Agda} to be read as satisfaction of the formula of `t`{.Agda}.
<!--zh-->
**引理** (`keyAt-∈`{.Agda}) 键 `keyAt t`{.Agda} 属于 `AllCodes Aʟ`{.Agda}。这是语义上的要求：满足关系图在真实公式的键处取预期的值，而在码集之外的行为并无规定。因此正是 `keyAt-∈`{.Agda} 使表在 `keyAt t`{.Agda} 处的取值可以读作 `t`{.Agda} 的公式的满足关系。
<!--ja-->
**補題** (`keyAt-∈`{.Agda}) 鍵 `keyAt t`{.Agda} は `AllCodes Aʟ`{.Agda} に属する。これは意味論上の要請である。充足関係のグラフは、真正な論理式の鍵では意図した値をとるが、符号集合の外での振る舞いは定まらない。したがって、表の `keyAt t`{.Agda} における値を `t`{.Agda} の論理式の充足として読めるのは、`keyAt-∈`{.Agda} のおかげである。
<!--/-->

```agda
    keyAt-∈ : (t : Name) → ⟨ keyAt t ∈ˢ AllCodes Aʟ ⟩♯
    keyAt-∈ t = keyIn∈ Aʟ (embed (formula t))
```

<!--en-->
**Construction** (`valOf`{.Agda}) The fourth witness is a value of the uniform satisfaction table. The lookup `Table.val Aʟ Aʟ`{.Agda} takes a key `x`{.Agda} together with a proof that it belongs to `AllCodes Aʟ`{.Agda} and returns an element of `S`{.Agda}, and `valOf`{.Agda} is this lookup, sealed.
<!--zh-->
**构造** (`valOf`{.Agda}) 第四个见证是一致满足关系表的一个取值。查表 `Table.val Aʟ Aʟ`{.Agda} 接收键 `x`{.Agda} 及其属于 `AllCodes Aʟ`{.Agda} 的证明，返回 `S`{.Agda} 的一个元素；`valOf`{.Agda} 就是封存后的这次查表。
<!--ja-->
**構成** (`valOf`{.Agda}) 第四の証人は、統一充足関係表の値である。参照 `Table.val Aʟ Aʟ`{.Agda} は、鍵 `x`{.Agda} とそれが `AllCodes Aʟ`{.Agda} に属する証明を受け取り、`S`{.Agda} の要素を返す。`valOf`{.Agda} はこの参照を封じたものである。
<!--/-->

```agda
    valOf : (x : S) → ⟨ x ∈ˢ AllCodes Aʟ ⟩♯ → S
    valOf x x∈ = Table.val Aʟ Aʟ x x∈
```

<!--en-->
**Lemma** (`valOf-at`{.Agda}) Let `ψ`{.Agda} be a formula over the members of `A`{.Agda}, and let `x`{.Agda} be an element whose underlying set is the key of `ψ`{.Agda}. Then `valOf x x∈`{.Agda} is the satisfaction set `Sat Aʟ (mapFo (asConst Aʟ) ψ)`{.Agda} of `ψ`{.Agda}. The sealed block that proves it is opened by `unfolding valOf`{.Agda}, which makes the definition of `valOf`{.Agda} available there.
<!--zh-->
**引理** (`valOf-at`{.Agda}) 设 `ψ`{.Agda} 是常元取自 `A`{.Agda} 之元素的公式，`x`{.Agda} 是[底层]{.gloss}集合为 `ψ`{.Agda} 的键的元素。则 `valOf x x∈`{.Agda} 就是 `ψ`{.Agda} 的满足关系集 `Sat Aʟ (mapFo (asConst Aʟ) ψ)`{.Agda}。证明它的封存块以 `unfolding valOf`{.Agda} 打开，使 `valOf`{.Agda} 的定义在那里可用。
<!--ja-->
**補題** (`valOf-at`{.Agda}) `ψ`{.Agda} を `A`{.Agda} の要素を定数とする論理式とし、`x`{.Agda} を基礎集合が `ψ`{.Agda} の鍵である要素とする。このとき `valOf x x∈`{.Agda} は `ψ`{.Agda} の充足関係集合 `Sat Aʟ (mapFo (asConst Aʟ) ψ)`{.Agda} である。これを証明する封じられたブロックは `unfolding valOf`{.Agda} で開かれ、そこでは `valOf`{.Agda} の定義が使える。
<!--/-->

```agda
  opaque
    unfolding valOf

    valOf-at : ∀ {m} (ψ : Formula ⟪ A ⟫ m) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes Aʟ ⟩♯)
             → x .fst ≡ (keyS Aʟ ψ) .fst
             → valOf x x∈ ≡ Sat Aʟ (mapFo (asConst Aʟ) ψ)
```

<!--en-->
**Proof** This is the table law `val-at`{.Agda}, stated for the sealed `valOf`{.Agda}.
<!--zh-->
**证明** 这就是表的定律 `val-at`{.Agda}，针对封存后的 `valOf`{.Agda} 陈述。
<!--ja-->
**証明** これは表の法則 `val-at`{.Agda} を、封じられた `valOf`{.Agda} について述べたものである。
<!--/-->

```agda
    valOf-at ψ x x∈ q = val-at Aʟ Aʟ ψ x x∈ q
```

<!--en-->
**Lemma** (`valOf-sat`{.Agda}) Under the same assumptions, an element `z`{.Agda} whose underlying set is the graph of an assignment `δ`{.Agda} belongs to `valOf x x∈`{.Agda} exactly when `δ`{.Agda} satisfies `ψ`{.Agda} in the model. This is the table law `val-sat`{.Agda} for the sealed `valOf`{.Agda}, and the denotation argument reads it in both directions.
<!--zh-->
**引理** (`valOf-sat`{.Agda}) 在同样的假设下，[底层]{.gloss}集合是赋值 `δ`{.Agda} 的图的元素 `z`{.Agda}，属于 `valOf x x∈`{.Agda}，当且仅当 `δ`{.Agda} 在模型中满足 `ψ`{.Agda}。这是表的定律 `val-sat`{.Agda} 针对封存后的 `valOf`{.Agda} 的形式，指称论证会在两个方向上使用它。
<!--ja-->
**補題** (`valOf-sat`{.Agda}) 同じ仮定のもとで、基礎集合が割り当て `δ`{.Agda} のグラフである要素 `z`{.Agda} が `valOf x x∈`{.Agda} に属することは、`δ`{.Agda} がモデルで `ψ`{.Agda} を満たすことと同値である。これは表の法則 `val-sat`{.Agda} を封じられた `valOf`{.Agda} について述べたものであり、表示の議論はこれを両方の向きに読む。
<!--/-->

```agda
    valOf-sat : ∀ {m} (ψ : Formula ⟪ A ⟫ m) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes Aʟ ⟩♯)
              → x .fst ≡ (keyS Aʟ ψ) .fst
              → (δ : Vec NM.DA.SM m) (z : S) → z .fst ≡ envGraph Aʟ δ
              → (z ∈ˢ valOf x x∈) ≡ (δ NM.DA.⊨ᵐ ψ)
    valOf-sat ψ x x∈ q δ z qz = val-sat Aʟ ψ x x∈ q δ z qz
```

<!--en-->
**Construction** (`valAt`{.Agda} `valAt-val`{.Agda})

- `valAt`{.Agda} is the fourth witness: `valAt t`{.Agda} is the table value at the key `keyAt t`{.Agda}, with the proof `keyAt-∈ t`{.Agda} of membership in the code set.
- `valAt-val`{.Agda} says that `valAt t`{.Agda} equals this lookup. It holds by `refl`{.Agda}, and keeping the equation explicit lets the denotation argument pass between the sealed fourth witness and the general laws for `valOf`{.Agda}.

Together `envAt`{.Agda}, `numAt`{.Agda}, `keyAt`{.Agda} and `valAt`{.Agda} are the witnesses that `DenoteOf`{.Agda} binds.
<!--zh-->
**构造** (`valAt`{.Agda} `valAt-val`{.Agda})

- `valAt`{.Agda} 是第四个见证：`valAt t`{.Agda} 是表在键 `keyAt t`{.Agda} 处的取值，用到 `keyAt-∈ t`{.Agda} 给出的属于码集的证明。
- `valAt-val`{.Agda} 说明 `valAt t`{.Agda} 等于这次查表，由 `refl`{.Agda} 成立。把这个等式显式保留，指称论证便能在封存的第四个见证与关于 `valOf`{.Agda} 的一般定律之间来回转换。

`envAt`{.Agda}、`numAt`{.Agda}、`keyAt`{.Agda} 与 `valAt`{.Agda} 合起来，就是 `DenoteOf`{.Agda} 所绑定的各个见证。
<!--ja-->
**構成** (`valAt`{.Agda} `valAt-val`{.Agda})

- `valAt`{.Agda} は第四の証人である。`valAt t`{.Agda} は鍵 `keyAt t`{.Agda} における表の値であり、符号集合への所属の証明 `keyAt-∈ t`{.Agda} を使う。
- `valAt-val`{.Agda} は、`valAt t`{.Agda} がこの参照に等しいことを述べ、`refl`{.Agda} で成り立つ。この等式を明示しておくと、表示の議論は、封じられた第四の証人と `valOf`{.Agda} に関する一般の法則とのあいだを行き来できる。

`envAt`{.Agda}、`numAt`{.Agda}、`keyAt`{.Agda}、`valAt`{.Agda} は合わせて、`DenoteOf`{.Agda} が束縛する証人である。
<!--/-->

```agda
  opaque
    valAt : Name → S
    valAt t = valOf (keyAt t) (keyAt-∈ t)

    valAt-val : (t : Name) → valAt t ≡ valOf (keyAt t) (keyAt-∈ t)
    valAt-val t = refl
```

<!--en-->
## Keys, parameters and members
<!--zh-->
## 键、参数与元素
<!--ja-->
## 鍵、パラメータ、要素
<!--/-->

<!--en-->
To compare the key of a name's formula with the key used by the table, first observe what relabelling does to a parameter-free formula. The formula `χ`{.Agda} has constants in the empty type `⊥*`{.Agda}. Embedding it into the carrier of `A`{.Agda} and then mapping the carrier into the hierarchy by `⟪ A ⟫↪`{.Agda}, or embedding it directly into the hierarchy, uses two functions out of the empty type, and these are equal by function extensionality. With the composition law `mapFo-comp`{.Agda} this gives the lemma below.
<!--zh-->
要把名字公式的键与表所用的键作比较，先看常元改名对无参公式做了什么。公式 `χ`{.Agda} 的常元取自空类型 `⊥*`{.Agda}。先把它嵌入 `A`{.Agda} 的载体、再经 `⟪ A ⟫↪`{.Agda} 把载体映入[层级]{.term-ref #hierarchy}，或者直接把它嵌入[层级]{.term-ref #hierarchy}，用到的是两个以空类型为定义域的函数，由函数外延性二者相等。再配合复合律 `mapFo-comp`{.Agda}，便得到下面的引理。
<!--ja-->
名前の論理式の鍵を、表が使う鍵と比べるために、まず定数の改名が無パラメータ論理式に何をするかを見る。論理式 `χ`{.Agda} の定数は空型 `⊥*`{.Agda} に属する。これを `A`{.Agda} の台へ埋め込んでから `⟪ A ⟫↪`{.Agda} で台を階層へ写す場合と、階層へ直接埋め込む場合とでは、空型を定義域とする二つの関数が使われ、関数外延性によりそれらは等しい。合成則 `mapFo-comp`{.Agda} と合わせて、次の補題が得られる。
<!--/-->

<!--en-->
**Lemma** (`sameEmbed`{.Agda}) Relabelling the embedding of a parameter-free formula `χ`{.Agda} into the hierarchy by `⟪ A ⟫↪`{.Agda} gives `embed χ`{.Agda} again. The proof composes `mapFo-comp`{.Agda} with the equality of the two functions out of the empty type.
<!--zh-->
**引理** (`sameEmbed`{.Agda}) 对无参公式 `χ`{.Agda} 嵌入[层级]{.term-ref #hierarchy}的结果，再按 `⟪ A ⟫↪`{.Agda} 常元改名，得到的仍是 `embed χ`{.Agda}。证明把 `mapFo-comp`{.Agda} 与两个以空类型为定义域的函数的相等复合起来。
<!--ja-->
**補題** (`sameEmbed`{.Agda}) 無パラメータ論理式 `χ`{.Agda} を階層へ埋め込んだものを `⟪ A ⟫↪`{.Agda} で改名すると、再び `embed χ`{.Agda} になる。証明は、`mapFo-comp`{.Agda} と、空型を定義域とする二つの関数の等しさを合成するものである。
<!--/-->

```agda
  private
    sameEmbed : ∀ {m} (χ : Formula (⊥* {ℓ}) m)
              → mapFo ⟪ A ⟫↪ (embed χ) ≡ embed χ
    sameEmbed χ = mapFo-comp ⊥*-rec ⟪ A ⟫↪ χ
                ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b))
```

<!--en-->
**Lemma** (`keyCode`{.Agda}) The table key of `embed χ`{.Agda}, for a formula `χ`{.Agda} with `m`{.Agda} variable positions, is the ordered pair of the numeral `# m`{.Agda} with the underlying set of `limitCode χ`{.Agda}. The key pairs the number of variable positions with the code of the formula. By `sameEmbed`{.Agda} this code is the code of `embed χ`{.Agda}, and the proof is congruence of the pairing along `sameEmbed`{.Agda}. For a name, where `m`{.Agda} is `suc (arity t)`{.Agda}, this is the equation that aligns the table key with the pair of the length numeral and the code of the formula.
<!--zh-->
**引理** (`keyCode`{.Agda}) 对有 `m`{.Agda} 个变元位置的公式 `χ`{.Agda}，`embed χ`{.Agda} 的表键，是数码 `# m`{.Agda} 与 `limitCode χ`{.Agda} 的[底层]{.gloss}集合所成的有序对。键把变元位置的个数与公式的码配成对；由 `sameEmbed`{.Agda}，这个码就是 `embed χ`{.Agda} 的码，证明是配对运算沿 `sameEmbed`{.Agda} 的同余。对名字而言，`m`{.Agda} 取 `suc (arity t)`{.Agda}，这个等式使表键与「长度数码和公式码所成的对」对齐。
<!--ja-->
**補題** (`keyCode`{.Agda}) `m`{.Agda} 個の変数位置をもつ論理式 `χ`{.Agda} について、`embed χ`{.Agda} の表の鍵は、数項 `# m`{.Agda} と `limitCode χ`{.Agda} の基礎集合の順序対である。鍵は変数位置の個数と論理式の符号を組にしたものである。`sameEmbed`{.Agda} により、この符号は `embed χ`{.Agda} の符号であり、証明は `sameEmbed`{.Agda} に沿った対の構成の合同性である。名前については `m`{.Agda} が `suc (arity t)`{.Agda} であり、この等式が、表の鍵を、長さの数項と論理式の符号の対に揃える。
<!--/-->

```agda
    keyCode : ∀ {m} (χ : Formula (⊥* {ℓ}) m)
            → (keyS Aʟ (embed χ)) .fst ≡ pr (# m) ((limitCode χ) .fst)
    keyCode χ = cong (λ u → pr (# _) VCode.⌜ u ⌝) (sameEmbed χ)
```

<!--en-->
**Lemma** (`valuesOf`{.Agda}) The parameters of a name `t`{.Agda} are presented in two ways. The family `pfam t`{.Agda} sends each index to the ambient set underlying the parameter. Alternatively, mapping `NM.DA.ι`{.Agda} over `params t`{.Agda} gives a vector of model elements, whose canonical graph is `envGraph Aʟ`{.Agda}. The lemma says that the two graphs are equal. Its proof is the lookup law `lookup-map`{.Agda} at each index, followed by function extensionality and congruence of `env`{.Agda}.
<!--zh-->
**引理** (`valuesOf`{.Agda}) 名字 `t`{.Agda} 的参数有两种呈现。族 `pfam t`{.Agda} 把每个索引送到参数所对应的外围集合；另一种是把 `NM.DA.ι`{.Agda} 逐项作用于 `params t`{.Agda}，得到模型元素的向量，它的典范图是 `envGraph Aʟ`{.Agda}。引理说明这两个图相等。证明在每个索引处用查表定律 `lookup-map`{.Agda}，再用函数外延性与 `env`{.Agda} 的同余性。
<!--ja-->
**補題** (`valuesOf`{.Agda}) 名前 `t`{.Agda} のパラメータは二通りに提示される。族 `pfam t`{.Agda} は各添字をパラメータの基礎となる外側の集合へ送る。もう一つは、`NM.DA.ι`{.Agda} を `params t`{.Agda} に成分ごとに適用して得られるモデルの要素のベクトルで、その標準的なグラフが `envGraph Aʟ`{.Agda} である。補題は、この二つのグラフが等しいことを述べる。証明は、各添字での参照の法則 `lookup-map`{.Agda} と、それに続く関数外延性と `env`{.Agda} の合同性である。
<!--/-->

```agda
    valuesOf : (t : Name)
             → env (pfam t) ≡ envGraph Aʟ (map NM.DA.ι (params t))
    valuesOf t = cong env (funExt (λ i →
      sym (cong (λ p → p .fst) (lookup-map NM.DA.ι (params t) i))))
```

<!--en-->
**Lemma** (`valuesL`{.Agda}) Every entry of the extended environment is constructible. The entry at an index `i`{.Agda} is the candidate or one of the parameters, and either way it carries a proof that its underlying set belongs to `A`{.Agda}. Since `A`{.Agda} is constructible, `isL-trans`{.Agda} makes the entry constructible. This pointwise fact is the premise on constructibility that `domAt-fill`{.Agda} and `domAt-numeral`{.Agda} require.
<!--zh-->
**引理** (`valuesL`{.Agda}) 扩张环境的每个条目都是可构造的。索引 `i`{.Agda} 处的条目是候选元素或某个参数，无论哪种，它都带有「其[底层]{.gloss}集合属于 `A`{.Agda}」的证明。因为 `A`{.Agda} 可构造，`isL-trans`{.Agda} 使该条目可构造。这一逐点的事实，正是 `domAt-fill`{.Agda} 与 `domAt-numeral`{.Agda} 所要求的可构造性前提。
<!--ja-->
**補題** (`valuesL`{.Agda}) 拡張された環境のすべての成分は構成可能である。添字 `i`{.Agda} の成分は候補の要素かパラメータのいずれかで、どちらの場合も、その基礎集合が `A`{.Agda} に属する証明を伴う。`A`{.Agda} は構成可能なので、`isL-trans`{.Agda} によりその成分も構成可能である。この点ごとの事実が、`domAt-fill`{.Agda} と `domAt-numeral`{.Agda} の要求する構成可能性の前提である。
<!--/-->

```agda
    valuesL : (t : Name) (m : ⟪ A ⟫) (i : Fin (suc (arity t)))
            → ⟨ isL (values Aʟ (environment t m) i) ⟩
    valuesL t m i =
      isL-trans ((lookup i (environment t m)) .snd) pA
```

<!--en-->
**Lemma** (`denoteMem`{.Agda}) Every member `y`{.Agda} of `denote t`{.Agda} belongs to `A`{.Agda}.
<!--zh-->
**引理** (`denoteMem`{.Agda}) `denote t`{.Agda} 的每个元素 `y`{.Agda} 都属于 `A`{.Agda}。
<!--ja-->
**補題** (`denoteMem`{.Agda}) `denote t`{.Agda} のすべての要素 `y`{.Agda} は `A`{.Agda} に属する。
<!--/-->

```agda
  private
    denoteMem : (t : Name) (y : V♯) → y ∈ᵗ denote t → y ∈ᵗ A
    denoteMem t y = recΩ (y ∈ A) step
```

<!--en-->
**Proof** Membership in `denote t`{.Agda} is a sheaf existential. It presents an index `mm`{.Agda} of `⟪ A ⟫`{.Agda} whose extended environment satisfies the formula, together with a path from the represented member to `y`{.Agda}. The goal `y ∈ A`{.Agda} is a null proposition, so `recΩ`{.Agda} opens the existential. The canonical witness `member A (p .fst)`{.Agda} puts the image of the index in `A`{.Agda}, and transport along the path gives `y ∈ᵗ A`{.Agda}.
<!--zh-->
**证明** 属于 `denote t`{.Agda} 是一个层化存在量化。它给出 `⟪ A ⟫`{.Agda} 的一个索引 `mm`{.Agda}，其扩张环境满足该公式，并给出从所表示的元素到 `y`{.Agda} 的一条路径。目标 `y ∈ A`{.Agda} 是零化命题，所以 `recΩ`{.Agda} 可以打开这个存在量化。典范见证 `member A (p .fst)`{.Agda} 把该索引的像放进 `A`{.Agda}，再沿路径传输，便得到 `y ∈ᵗ A`{.Agda}。
<!--ja-->
**証明** `denote t`{.Agda} への所属は層化存在量化である。それは、拡張された環境が論理式を満たすような `⟪ A ⟫`{.Agda} の添字 `mm`{.Agda} と、表された要素から `y`{.Agda} へのパスを与える。ゴール `y ∈ A`{.Agda} は零化命題なので、`recΩ`{.Agda} がこの存在量化を開く。標準的な証人 `member A (p .fst)`{.Agda} が添字の像を `A`{.Agda} に入れ、パスに沿って輸送すれば `y ∈ᵗ A`{.Agda} が得られる。
<!--/-->

```agda
      where
      step : Σ[ p ∶ Σ[ mm ∶ ⟪ A ⟫ ] ⟨ NM.satAt t mm ⟩ ] (⟪ A ⟫↪ (p .fst) ≡ y)
           → y ∈ᵗ A
      step (p , q) = subst (λ u → u ∈ᵗ A) q (member A (p .fst))
```

<!--en-->
## A name against its description
<!--zh-->
## 名字与它的描述
<!--ja-->
## 名前とその記述
<!--/-->

<!--en-->
The denotation clause of `NameAt`{.Agda} is the formula `DenoteBody`{.Agda}. A set `z`{.Agda} satisfies it when `z`{.Agda} belongs to the carrier and there are four witnesses. The first is an extended environment `c`{.Agda} that extends the parameter graph by `z`{.Agda}. The second is a numeral `k`{.Agda} that is the length of `c`{.Agda}. The third is a key in the code set that is the pair of `k`{.Agda} with the code `s`{.Agda}. The fourth is the value `v`{.Agda} of the satisfaction graph at that key, and `c`{.Agda} must belong to `v`{.Agda}. The type `DenoteOf`{.Agda} collects the four witnesses and the six conditions that relate them, and `DenoteBody-in`{.Agda} and `DenoteBody-out`{.Agda} translate between it and satisfaction of `DenoteBody`{.Agda}. The second translation returns a sheaf existential.
<!--zh-->
`NameAt`{.Agda} 的指称子句是公式 `DenoteBody`{.Agda}。集合 `z`{.Agda} 满足它，当且仅当 `z`{.Agda} 属于载体，并且存在四个见证。第一个是用 `z`{.Agda} 扩张参数图所得的扩张环境 `c`{.Agda}。第二个是数码 `k`{.Agda}，它是 `c`{.Agda} 的长度。第三个是码集中的一个键，它是 `k`{.Agda} 与码 `s`{.Agda} 所成的有序对。第四个是满足关系图在该键处的取值 `v`{.Agda}，并且 `c`{.Agda} 属于 `v`{.Agda}。类型 `DenoteOf`{.Agda} 收集这四个见证以及联系它们的六个条件，`DenoteBody-in`{.Agda} 与 `DenoteBody-out`{.Agda} 在它与 `DenoteBody`{.Agda} 的满足关系之间互相转换，其中后一个方向返回层化存在量化。
<!--ja-->
`NameAt`{.Agda} の表示の節は論理式 `DenoteBody`{.Agda} である。集合 `z`{.Agda} がこれを満たすのは、`z`{.Agda} が台に属し、四つの証人があるときである。第一は、パラメータのグラフを `z`{.Agda} で拡張した環境 `c`{.Agda}。第二は、`c`{.Agda} の長さである数項 `k`{.Agda}。第三は、`k`{.Agda} と符号 `s`{.Agda} の対である符号集合の鍵。第四は、その鍵における充足関係グラフの値 `v`{.Agda} で、`c`{.Agda} は `v`{.Agda} に属さなければならない。型 `DenoteOf`{.Agda} はこの四つの証人とそれらを結ぶ六つの条件をまとめ、`DenoteBody-in`{.Agda} と `DenoteBody-out`{.Agda} がそれと `DenoteBody`{.Agda} の充足とのあいだを移す。後者の向きは層化存在量化を返す。
<!--/-->

<!--en-->
The module `Named`{.Agda} compares the positions of `NameAt`{.Agda} with one name `t`{.Agda}. The positions are the carrier `B`{.Agda}, the code sets `C`{.Agda} of the carrier and `C₀`{.Agda} of the empty alphabet, the code `s`{.Agda}, the arity `a`{.Agda}, the parameter graph `e`{.Agda} and the denotation `d`{.Agda}. The equation `qB`{.Agda} identifies the whole element at `B`{.Agda} with `Aʟ`{.Agda}, proof included, whereas `qC`{.Agda} and `q₀`{.Agda} identify only underlying sets. The difference is forced by the use: formulas below are typed over the members of the element at `B`{.Agda}, while membership in a code set observes only underlying sets.
<!--zh-->
模块 `Named`{.Agda} 把 `NameAt`{.Agda} 的各个位置与一个名字 `t`{.Agda} 作比较。这些位置是：载体 `B`{.Agda}，载体的码集 `C`{.Agda} 与空字母表的码集 `C₀`{.Agda}，码 `s`{.Agda}，元数 `a`{.Agda}，参数图 `e`{.Agda} 以及指称 `d`{.Agda}。等式 `qB`{.Agda} 把 `B`{.Agda} 处的整个元素 (包括证明) 等同于 `Aʟ`{.Agda}，而 `qC`{.Agda} 与 `q₀`{.Agda} 只等同[底层]{.gloss}集合。这个区别由用法决定：下文的公式以 `B`{.Agda} 处元素的成员为类型的基础，而码集的成员关系只观察[底层]{.gloss}集合。
<!--ja-->
モジュール `Named`{.Agda} は、`NameAt`{.Agda} の各位置を一つの名前 `t`{.Agda} と比べる。位置は、台 `B`{.Agda}、台の符号集合 `C`{.Agda} と空アルファベットの符号集合 `C₀`{.Agda}、符号 `s`{.Agda}、アリティ `a`{.Agda}、パラメータのグラフ `e`{.Agda}、表示 `d`{.Agda} である。等式 `qB`{.Agda} は `B`{.Agda} の要素全体を証明も含めて `Aʟ`{.Agda} と同一視し、`qC`{.Agda} と `q₀`{.Agda} は基礎集合だけを同一視する。この違いは使い方から決まる。以下の論理式の型は `B`{.Agda} の要素のメンバーを基にしており、符号集合への所属は基礎集合だけを観察するからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Named {n : ℕ} (B C C₀ s a e d : Fin n) (γ : Vec S n)
               (qB : lookup B γ ≡ Aʟ)
               (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
               (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The dependence on the carrier is isolated in `Fo`{.Agda}. For an element `X`{.Agda} of `S`{.Agda} and a number `j`{.Agda} of variable positions, `Fo X j`{.Agda} is the type of formulas whose constants range over the small type `⟪ X .fst ⟫`{.Agda}. A formula read over the carrier stored in a position therefore has the right type before any semantic comparison is made.
<!--zh-->
对载体的依赖被隔离在 `Fo`{.Agda} 中。对 `S`{.Agda} 的元素 `X`{.Agda} 和变元位置个数 `j`{.Agda}，`Fo X j`{.Agda} 是常元取自小类型 `⟪ X .fst ⟫`{.Agda} 的公式的类型。于是，在某个位置所存的载体上读出的公式，在作任何语义比较之前就已有正确的类型。
<!--ja-->
台への依存は `Fo`{.Agda} に隔離される。`S`{.Agda} の要素 `X`{.Agda} と変数位置の個数 `j`{.Agda} に対し、`Fo X j`{.Agda} は、定数が小さい型 `⟪ X .fst ⟫`{.Agda} を動く論理式の型である。こうして、ある位置に保存された台の上で読んだ論理式は、意味論的な比較を行う前に正しい型をもつ。
<!--/-->

```agda
    private
      Fo : S → ℕ → Type ℓ
      Fo X j = Formula ⟪ X .fst ⟫ j
```

<!--en-->
**Construction** (`ψAt`{.Agda}) For a name `t`{.Agda}, the formula `formula t`{.Agda} has no constants, and `embed`{.Agda} regards it as a formula over the carrier `Aʟ`{.Agda}. Transport along `sym qB`{.Agda} moves its type from `Fo Aʟ`{.Agda} to `Fo (lookup B γ)`{.Agda}, which gives `ψAt t`{.Agda}. The transport is possible because `qB`{.Agda} identifies the complete element, not only its underlying set.
<!--zh-->
**构造** (`ψAt`{.Agda}) 对名字 `t`{.Agda}，公式 `formula t`{.Agda} 不含常元，`embed`{.Agda} 把它看作载体 `Aʟ`{.Agda} 上的公式。沿 `sym qB`{.Agda} 传输，把它的类型从 `Fo Aʟ`{.Agda} 移到 `Fo (lookup B γ)`{.Agda}，便得到 `ψAt t`{.Agda}。这一传输之所以可行，是因为 `qB`{.Agda} 等同的是完整的元素，而不只是它的[底层]{.gloss}集合。
<!--ja-->
**構成** (`ψAt`{.Agda}) 名前 `t`{.Agda} について、論理式 `formula t`{.Agda} は定数を含まず、`embed`{.Agda} がそれを台 `Aʟ`{.Agda} 上の論理式とみなす。`sym qB`{.Agda} に沿った輸送がその型を `Fo Aʟ`{.Agda} から `Fo (lookup B γ)`{.Agda} へ移し、`ψAt t`{.Agda} が得られる。輸送が可能なのは、`qB`{.Agda} が基礎集合だけでなく完全な要素を同一視するからである。
<!--/-->

```agda
      ψAt : (t : Name) → Fo (lookup B γ) (suc (arity t))
      ψAt t = subst (λ X → Fo X (suc (arity t))) (sym qB) (embed (formula t))
```

<!--en-->
**Lemma** (`keyψ`{.Agda}) The key of `ψAt t`{.Agda} over the carrier at `B`{.Agda} has the same underlying set as the key of `embed (formula t)`{.Agda} over `Aʟ`{.Agda}.
<!--zh-->
**引理** (`keyψ`{.Agda}) `ψAt t`{.Agda} 在 `B`{.Agda} 处载体上的键，与 `embed (formula t)`{.Agda} 在 `Aʟ`{.Agda} 上的键具有相同的[底层]{.gloss}集合。
<!--ja-->
**補題** (`keyψ`{.Agda}) `B`{.Agda} の台の上での `ψAt t`{.Agda} の鍵は、`Aʟ`{.Agda} の上での `embed (formula t)`{.Agda} の鍵と同じ基礎集合をもつ。
<!--/-->

```agda
      keyψ : (t : Name)
           → (keyS (lookup B γ) (ψAt t)) .fst
           ≡ (keyS Aʟ (embed (formula t))) .fst
```

<!--en-->
**Proof** Forming the key commutes with transport of the formula along `sym qB`{.Agda}. This is `constSubstCommSlice`{.Agda}, with the key as the function into the fixed type `V♯`{.Agda}.
<!--zh-->
**证明** 取键与沿 `sym qB`{.Agda} 的公式传输可交换。这就是 `constSubstCommSlice`{.Agda}，取键是进入固定类型 `V♯`{.Agda} 的函数。
<!--ja-->
**証明** 鍵をとることは、論理式を `sym qB`{.Agda} に沿って輸送することと可換である。これは、鍵を固定された型 `V♯`{.Agda} への関数とした `constSubstCommSlice`{.Agda} にほかならない。
<!--/-->

```agda
      keyψ t = sym (constSubstCommSlice (λ X → Fo X (suc (arity t))) V♯
        (λ X ψ → (keyS X ψ) .fst) (sym qB) (embed (formula t)))
```

<!--en-->
**Lemma** (`satψ`{.Agda}) The same holds for satisfaction sets. The set `Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))`{.Agda} and the set `Sat Aʟ (mapFo (asConst Aʟ) (embed (formula t)))`{.Agda} have the same underlying set.
<!--zh-->
**引理** (`satψ`{.Agda}) 满足关系集也是如此：集合 `Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))`{.Agda} 与集合 `Sat Aʟ (mapFo (asConst Aʟ) (embed (formula t)))`{.Agda} 具有相同的[底层]{.gloss}集合。
<!--ja-->
**補題** (`satψ`{.Agda}) 充足関係集合についても同じことが成り立つ。集合 `Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))`{.Agda} と集合 `Sat Aʟ (mapFo (asConst Aʟ) (embed (formula t)))`{.Agda} は同じ基礎集合をもつ。
<!--/-->

```agda
      satψ : (t : Name)
           → (Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))) .fst
           ≡ (Sat Aʟ (mapFo (asConst Aʟ) (embed (formula t)))) .fst
```

<!--en-->
**Proof** Again `constSubstCommSlice`{.Agda}, now with the function that relabels a formula into the carrier and takes its satisfaction set. The equation follows only from substituting the carrier in a dependent construction.
<!--zh-->
**证明** 仍是 `constSubstCommSlice`{.Agda}，这次取的函数是把公式常元改名到载体中并取其满足关系集。该等式仅仅来自在依赖构造中替换载体。
<!--ja-->
**証明** ここでも `constSubstCommSlice`{.Agda} を用いる。今度は、論理式を台へ改名して充足関係集合をとる関数を使う。この等式は、依存的な構成の中で台を置き換えることだけから従う。
<!--/-->

```agda
      satψ t = sym (constSubstCommSlice (λ X → Fo X (suc (arity t))) V♯
        (λ X ψ → (Sat X (mapFo (asConst X) ψ)) .fst)
        (sym qB) (embed (formula t)))
```

<!--en-->
**Definition** (`Data`{.Agda}) For a name `t`{.Agda}, `Data t`{.Agda} records the four equations by which the positions represent it. The position `s`{.Agda} holds the code of `t`{.Agda}, the position `a`{.Agda} holds the numeral `# (arity t)`{.Agda}, the position `e`{.Agda} holds the graph `env (pfam t)`{.Agda} of the parameters, and the position `d`{.Agda} holds `denote t`{.Agda}. These equations mirror the four conjuncts of `NameAt`{.Agda}.
<!--zh-->
**定义** (`Data`{.Agda}) 对名字 `t`{.Agda}，`Data t`{.Agda} 记录各位置表示它所依据的四个等式。位置 `s`{.Agda} 存放 `t`{.Agda} 的码，位置 `a`{.Agda} 存放数码 `# (arity t)`{.Agda}，位置 `e`{.Agda} 存放参数的图 `env (pfam t)`{.Agda}，位置 `d`{.Agda} 存放 `denote t`{.Agda}。这四个等式对应 `NameAt`{.Agda} 的四个合取项。
<!--ja-->
**定義** (`Data`{.Agda}) 名前 `t`{.Agda} について、`Data t`{.Agda} は、各位置がそれを表すための四つの等式を記録する。位置 `s`{.Agda} には `t`{.Agda} の符号、位置 `a`{.Agda} には数項 `# (arity t)`{.Agda}、位置 `e`{.Agda} にはパラメータのグラフ `env (pfam t)`{.Agda}、位置 `d`{.Agda} には `denote t`{.Agda} がある。これらの等式は `NameAt`{.Agda} の四つの連言肢に対応する。
<!--/-->

```agda
    Data : Name → Type (ℓ-suc ℓ)
    Data t = ((lookup s γ) .fst ≡ (codeOf t) .fst)
           × ( ((lookup a γ) .fst ≡ # (arity t))
             × ( ((lookup e γ) .fst ≡ env (pfam t))
               × ((lookup d γ) .fst ≡ denote t) ) )
```

<!--en-->
To compare the denotation clause with `denote t`{.Agda}, the module `Body`{.Agda} fixes `t`{.Agda} and the first three equations of `Data t`{.Agda}: `qs`{.Agda} for the code, `qa`{.Agda} for the arity and `qe`{.Agda} for the parameter graph. Its results relate membership in `denote t`{.Agda} to the witnesses of `DenoteOf`{.Agda}. The fourth equation, for `d`{.Agda}, is used only when they are assembled into `NameAt`{.Agda}.
<!--zh-->
为了把指称子句与 `denote t`{.Agda} 作比较，模块 `Body`{.Agda} 固定 `t`{.Agda} 和 `Data t`{.Agda} 的前三个等式：码的 `qs`{.Agda}、元数的 `qa`{.Agda} 与参数图的 `qe`{.Agda}。它的结论把属于 `denote t`{.Agda} 与 `DenoteOf`{.Agda} 的各个见证联系起来。关于 `d`{.Agda} 的第四个等式，要到把它们装配成 `NameAt`{.Agda} 时才用到。
<!--ja-->
表示の節を `denote t`{.Agda} と比べるために、モジュール `Body`{.Agda} は `t`{.Agda} と `Data t`{.Agda} の最初の三つの等式、すなわち符号の `qs`{.Agda}、アリティの `qa`{.Agda}、パラメータのグラフの `qe`{.Agda} を固定する。その結果は、`denote t`{.Agda} への所属を `DenoteOf`{.Agda} の証人に結び付ける。`d`{.Agda} についての第四の等式は、それらを `NameAt`{.Agda} に組み立てるときにだけ使う。
<!--/-->

```agda
    module Body (t : Name) (qs : (lookup s γ) .fst ≡ (codeOf t) .fst)
                (qa : (lookup a γ) .fst ≡ # (arity t))
                (qe : (lookup e γ) .fst ≡ env (pfam t)) where
```

<!--en-->
The parameters of a name lie in the small type `⟪ A ⟫`{.Agda}. Mapping `NM.DA.ι`{.Agda} over them equips each represented set with its membership in `A`{.Agda}, and gives the vector `δp`{.Agda} of length `arity t`{.Agda} over the carrier `NM.DA.SM`{.Agda} of the restricted model. It is the tail of the environment in which the formula of `t`{.Agda} is evaluated.
<!--zh-->
名字的参数落在小类型 `⟪ A ⟫`{.Agda} 中。把 `NM.DA.ι`{.Agda} 逐项作用其上，就给每个所表示的集合配上它属于 `A`{.Agda} 的证明，得到限制模型的载体 `NM.DA.SM`{.Agda} 上长度为 `arity t`{.Agda} 的向量 `δp`{.Agda}。它是 `t`{.Agda} 的公式求值所在环境的尾部。
<!--ja-->
名前のパラメータは小さい型 `⟪ A ⟫`{.Agda} に属する。これに `NM.DA.ι`{.Agda} を成分ごとに適用すると、表された各集合に `A`{.Agda} への所属が付き、制限されたモデルの台 `NM.DA.SM`{.Agda} 上の長さ `arity t`{.Agda} のベクトル `δp`{.Agda} が得られる。これは `t`{.Agda} の論理式を評価する環境の尾部である。
<!--/-->

```agda
      private
        δp : Vec NM.DA.SM (arity t)
        δp = map NM.DA.ι (params t)
```

<!--en-->
**Lemma** (`qd'`{.Agda}) The position `e`{.Agda} holds the graph of `δp`{.Agda}. The equation `qe`{.Agda} describes the parameters through the family `pfam t`{.Agda}, whereas the satisfaction bridge speaks of the graph of the vector `δp`{.Agda}, and `valuesOf t`{.Agda} identifies the two. The composite `qe ∙ valuesOf t`{.Agda} is the form needed both to build an extended environment and to recognise one.
<!--zh-->
**引理** (`qd'`{.Agda}) 位置 `e`{.Agda} 处存放的是 `δp`{.Agda} 的图。等式 `qe`{.Agda} 通过族 `pfam t`{.Agda} 描述参数，而满足关系桥谈的是向量 `δp`{.Agda} 的图，`valuesOf t`{.Agda} 把二者等同起来。复合 `qe ∙ valuesOf t`{.Agda} 既用于构造扩张环境，也用于识别扩张环境。
<!--ja-->
**補題** (`qd'`{.Agda}) 位置 `e`{.Agda} にあるのは `δp`{.Agda} のグラフである。等式 `qe`{.Agda} は族 `pfam t`{.Agda} を通してパラメータを記述するが、充足関係の橋渡しが扱うのはベクトル `δp`{.Agda} のグラフであり、`valuesOf t`{.Agda} がこの二つを同一視する。合成 `qe ∙ valuesOf t`{.Agda} は、拡張された環境を組み立てるときにも、それを認識するときにも必要な形である。
<!--/-->

```agda
        qd' : (lookup e γ) .fst ≡ envGraph Aʟ δp
        qd' = qe ∙ valuesOf t
```

<!--en-->
**Lemma** (`qkey`{.Agda}) The key of the formula of `t`{.Agda} is the pair of the length numeral with the code at the position `s`{.Agda}.
<!--zh-->
**引理** (`qkey`{.Agda}) `t`{.Agda} 的公式的键，是长度数码与位置 `s`{.Agda} 处的码所成的有序对。
<!--ja-->
**補題** (`qkey`{.Agda}) `t`{.Agda} の論理式の鍵は、長さの数項と位置 `s`{.Agda} の符号の順序対である。
<!--/-->

```agda
        qkey : (keyAt t) .fst
             ≡ pr ((numAt (suc (arity t))) .fst) ((lookup s γ) .fst)
```

<!--en-->
**Proof** Start from the sealed key. `keyAt-fst`{.Agda} exposes the key of the code set, and `keyCode`{.Agda} computes it as the pair of `# (suc (arity t))`{.Agda} with the code of the formula. The equation `qs`{.Agda} replaces the code by the set at `s`{.Agda}. The last congruence uses `numAt-fst`{.Agda} in the reverse direction and replaces the numeral by the underlying set of `numAt (suc (arity t))`{.Agda}, which is the form that `DenoteOf`{.Agda} asks for.
<!--zh-->
**证明** 从封存的键出发。`keyAt-fst`{.Agda} 显露码集的键，`keyCode`{.Agda} 把它算作 `# (suc (arity t))`{.Agda} 与公式码所成的有序对。等式 `qs`{.Agda} 把码换成位置 `s`{.Agda} 处的集合。最后一步同余反向使用 `numAt-fst`{.Agda}，把数码换成 `numAt (suc (arity t))`{.Agda} 的[底层]{.gloss}集合，这正是 `DenoteOf`{.Agda} 所要求的形式。
<!--ja-->
**証明** 封じられた鍵から始める。`keyAt-fst`{.Agda} が符号集合の鍵を露わにし、`keyCode`{.Agda} がそれを `# (suc (arity t))`{.Agda} と論理式の符号の対として計算する。等式 `qs`{.Agda} が符号を位置 `s`{.Agda} の集合に置き換える。最後の合同では `numAt-fst`{.Agda} を逆向きに使い、数項を `numAt (suc (arity t))`{.Agda} の基礎集合に置き換える。これが `DenoteOf`{.Agda} の求める形である。
<!--/-->

```agda
        qkey = keyAt-fst t ∙ keyCode (formula t)
             ∙ cong (pr (# (suc (arity t)))) (sym qs)
             ∙ cong (λ u → pr u ((lookup s γ) .fst))
                 (sym (numAt-fst (suc (arity t))))
```

<!--en-->
**Lemma** (`denote-fill`{.Agda}) Let `m`{.Agda} be a member of `⟪ A ⟫`{.Agda} and let `z`{.Agda} be an element of `S`{.Agda} with the same underlying set. If this set belongs to `denote t`{.Agda}, then `DenoteOf B C s e γ z`{.Agda} holds.
<!--zh-->
**引理** (`denote-fill`{.Agda}) 设 `m`{.Agda} 是 `⟪ A ⟫`{.Agda} 的元素，`z`{.Agda} 是 `S`{.Agda} 中[底层]{.gloss}集合与之相同的元素。若这个集合属于 `denote t`{.Agda}，则 `DenoteOf B C s e γ z`{.Agda} 成立。
<!--ja-->
**補題** (`denote-fill`{.Agda}) `m`{.Agda} を `⟪ A ⟫`{.Agda} の要素とし、`z`{.Agda} を基礎集合が同じ `S`{.Agda} の要素とする。この集合が `denote t`{.Agda} に属するならば、`DenoteOf B C s e γ z`{.Agda} が成り立つ。
<!--/-->

```agda
      denote-fill : (z : S) (m : ⟪ A ⟫) → ⟪ A ⟫↪ m ≡ z .fst
                  → ⟪ A ⟫↪ m ∈ᵗ denote t → DenoteOf B C s e γ z
```

<!--en-->
**Proof** We supply the four witnesses of `DenoteOf`{.Agda} in the order of the formula: the extended environment `envAt t m`{.Agda}, its length numeral `numAt (suc (arity t))`{.Agda}, the key `keyAt t`{.Agda} and the table value `valAt t`{.Agda}. Six conditions relate them. Five concern their shape and alignment, and the sixth turns the assumed membership into membership of the environment in the table value. The `where` block proves them one by one.
<!--zh-->
**证明** 我们按公式中的次序给出 `DenoteOf`{.Agda} 的四个见证：扩张环境 `envAt t m`{.Agda}、它的长度数码 `numAt (suc (arity t))`{.Agda}、键 `keyAt t`{.Agda} 与表取值 `valAt t`{.Agda}。有六个条件把它们联系起来：五个涉及它们的形状与对齐，第六个把所假设的属于关系变成环境属于表取值。`where` 块逐一证明这些条件。
<!--ja-->
**証明** `DenoteOf`{.Agda} の四つの証人を、論理式の順に与える。拡張された環境 `envAt t m`{.Agda}、その長さの数項 `numAt (suc (arity t))`{.Agda}、鍵 `keyAt t`{.Agda}、表の値 `valAt t`{.Agda} である。これらを六つの条件が結ぶ。五つは形と整合に関するもので、六つ目は仮定された所属を、環境が表の値に属することに変える。`where` ブロックがそれらを一つずつ証明する。
<!--/-->

```agda
      denote-fill z m qm hz =
        envAt t m , (numAt (suc (arity t)) , (keyAt t , (valAt t
        , ( hcons , (hdom , (hkey , (qkey , (hgraph , hmem))))))))
        where
```

<!--en-->
The first condition says that the chosen environment is the parameter environment with the candidate adjoined. The inward reading `consAtL-in`{.Agda} receives `qd'`{.Agda} for the old graph, `sym qm`{.Agda} for the candidate stored at `z`{.Agda}, and `envAt-fst t m`{.Agda} for the new graph, and proves the extension formula.
<!--zh-->
第一个条件说明所选的环境是添入候选元素的参数环境。向内的读式 `consAtL-in`{.Agda} 接收旧图的 `qd'`{.Agda}、存放在 `z`{.Agda} 处的候选元素的 `sym qm`{.Agda}，以及新图的 `envAt-fst t m`{.Agda}，并证明扩张公式。
<!--ja-->
第一の条件は、選んだ環境がパラメータの環境に候補の要素を加えたものであることを述べる。内向きの読解 `consAtL-in`{.Agda} は、古いグラフについての `qd'`{.Agda}、`z`{.Agda} に保存された候補についての `sym qm`{.Agda}、新しいグラフについての `envAt-fst t m`{.Agda} を受け取り、拡張の論理式を証明する。
<!--/-->

```agda
        hcons : ⟨ (envAt t m ∷ z ∷ γ) ⊨ consAtL zero (suc zero) (sh2 e) ⟩♯
        hcons = consAtL-in Aʟ δp (NM.DA.ι m) (envAt t m ∷ z ∷ γ)
                  zero (suc zero) (sh2 e) qd' (sym qm) (envAt-fst t m)
```

<!--en-->
The second condition fixes the domain of the extended environment. Its length is `suc (arity t)`{.Agda}: one position for the candidate, followed by the `arity t`{.Agda} parameters. The lemma `domAt-fill`{.Agda} takes the values of `environment t m`{.Agda} together with `valuesL t m`{.Agda}, which proves that they are constructible.
<!--zh-->
第二个条件确定扩张环境的定义域。它的长度是 `suc (arity t)`{.Agda}：先是候选元素占的一个位置，再是 `arity t`{.Agda} 个参数。引理 `domAt-fill`{.Agda} 接收 `environment t m`{.Agda} 的各个取值，以及证明它们可构造的 `valuesL t m`{.Agda}。
<!--ja-->
第二の条件は、拡張された環境の定義域を定める。その長さは `suc (arity t)`{.Agda} で、候補の要素のための一つの位置に `arity t`{.Agda} 個のパラメータが続く。補題 `domAt-fill`{.Agda} は、`environment t m`{.Agda} の値と、それらが構成可能であることを示す `valuesL t m`{.Agda} を受け取る。
<!--/-->

```agda
        hdom : ⟨ (numAt (suc (arity t)) ∷ envAt t m ∷ z ∷ γ)
                 ⊨ domAt (suc zero) zero ⟩♯
```

<!--en-->
The domain lemma must also see the chosen witnesses as the sets it compares. The equation `envAt-fst t m`{.Agda} exposes the graph underlying `envAt t m`{.Agda}, and `numAt-fst (suc (arity t))`{.Agda} exposes the numeral underlying the length witness. With these two projections the domain formula says that the numeral is the length of the chosen environment.
<!--zh-->
定义域引理还必须把所选的见证看作它所比较的集合。等式 `envAt-fst t m`{.Agda} 显露 `envAt t m`{.Agda} 的[底层]{.gloss}图，`numAt-fst (suc (arity t))`{.Agda} 显露长度见证的[底层]{.gloss}数码。借助这两个投影，定义域公式说的就是该数码是所选环境的长度。
<!--ja-->
定義域の補題は、選んだ証人を、それが比べる集合として見ることもできなければならない。等式 `envAt-fst t m`{.Agda} は `envAt t m`{.Agda} の基礎となるグラフを、`numAt-fst (suc (arity t))`{.Agda} は長さの証人の基礎となる数項を露わにする。この二つの射影により、定義域の論理式は、その数項が選んだ環境の長さであることを述べる。
<!--/-->

```agda
        hdom = domAt-fill (suc zero) zero
                 (numAt (suc (arity t)) ∷ envAt t m ∷ z ∷ γ)
                 (suc (arity t)) (values Aʟ (environment t m)) (valuesL t m)
                 (envAt-fst t m) (numAt-fst (suc (arity t)))
```

<!--en-->
The third condition places the chosen key in the code set. The lemma `keyAt-∈`{.Agda} gives membership in `AllCodes Aʟ`{.Agda}, and the equation `qC`{.Agda} transports it to the set stored at `C`{.Agda}. The fourth condition is the equation `qkey`{.Agda}.
<!--zh-->
第三个条件把所选的键放进码集。引理 `keyAt-∈`{.Agda} 给出属于 `AllCodes Aʟ`{.Agda} 的证明，等式 `qC`{.Agda} 把它传输到 `C`{.Agda} 处存放的集合。第四个条件就是等式 `qkey`{.Agda}。
<!--ja-->
第三の条件は、選んだ鍵を符号集合に置く。補題 `keyAt-∈`{.Agda} が `AllCodes Aʟ`{.Agda} への所属を与え、等式 `qC`{.Agda} がそれを `C`{.Agda} に保存された集合へ輸送する。第四の条件は等式 `qkey`{.Agda} である。
<!--/-->

```agda
        hkey : (keyAt t) .fst ∈ᵗ (lookup C γ) .fst
        hkey = subst (λ u → (keyAt t) .fst ∈ᵗ u) (sym qC) (keyAt-∈ t)
```

<!--en-->
The fifth condition says that the chosen value is the value that the satisfaction graph admits at the chosen key. The graph formula is evaluated after five values have been placed in front of the original assignment: the value, the key, the length numeral, the extended environment and the candidate. This is why it refers to the carrier by `sh5 B`{.Agda}.
<!--zh-->
第五个条件说明所选的取值，就是满足关系图在所选键处允许的取值。图公式是在原赋值前面压入五个值之后求值的：取值、键、长度数码、扩张环境和候选元素。这就是它用 `sh5 B`{.Agda} 来指称载体的原因。
<!--ja-->
第五の条件は、選んだ値が、充足関係のグラフが選んだ鍵で認める値であることを述べる。グラフの論理式は、元の割り当ての前に五つの値、すなわち値、鍵、長さの数項、拡張された環境、候補の要素を置いた後で評価される。そのため、台は `sh5 B`{.Agda} で参照される。
<!--/-->

```agda
        hgraph : ⟨ (valAt t ∷ keyAt t ∷ numAt (suc (arity t)) ∷ envAt t m
                    ∷ z ∷ γ) ⊨ satGraphAt (sh5 B) (suc zero) zero ⟩♯
```

<!--en-->
The lemma `graphAt-value`{.Agda} needs two alignments. The first identifies the underlying set of `keyAt t`{.Agda} with the key of `ψAt t`{.Agda} over the carrier at `B`{.Agda}, by `keyAt-fst`{.Agda} followed by `keyψ`{.Agda} read backwards.
<!--zh-->
引理 `graphAt-value`{.Agda} 需要两个对齐。第一个把 `keyAt t`{.Agda} 的[底层]{.gloss}集合等同于 `ψAt t`{.Agda} 在 `B`{.Agda} 处载体上的键，办法是先用 `keyAt-fst`{.Agda}，再反向使用 `keyψ`{.Agda}。
<!--ja-->
補題 `graphAt-value`{.Agda} は二つの整合を必要とする。第一は、`keyAt t`{.Agda} の基礎集合を `B`{.Agda} の台の上での `ψAt t`{.Agda} の鍵と同一視するもので、`keyAt-fst`{.Agda} に続けて `keyψ`{.Agda} を逆向きに使う。
<!--/-->

```agda
        hgraph = graphAt-value (sh5 B) (suc zero) zero
                   (valAt t ∷ keyAt t ∷ numAt (suc (arity t)) ∷ envAt t m
                    ∷ z ∷ γ) (ψAt t)
                   (keyAt-fst t ∙ sym (keyψ t))
```

<!--en-->
The second alignment identifies the chosen value with the satisfaction set of `ψAt t`{.Agda}. First `valAt-val`{.Agda} exposes the table lookup, then `valOf-at`{.Agda} identifies it with the satisfaction set over `Aʟ`{.Agda}, and finally `satψ`{.Agda}, read backwards, moves that set to the carrier at `B`{.Agda}.
<!--zh-->
第二个对齐把所选的取值等同于 `ψAt t`{.Agda} 的满足关系集。先由 `valAt-val`{.Agda} 显露查表，再由 `valOf-at`{.Agda} 把它等同于 `Aʟ`{.Agda} 上的满足关系集，最后反向使用 `satψ`{.Agda}，把该集合移到 `B`{.Agda} 处的载体上。
<!--ja-->
第二の整合は、選んだ値を `ψAt t`{.Agda} の充足関係集合と同一視する。まず `valAt-val`{.Agda} が表の参照を露わにし、次に `valOf-at`{.Agda} がそれを `Aʟ`{.Agda} 上の充足関係集合と同一視し、最後に `satψ`{.Agda} を逆向きに使って、その集合を `B`{.Agda} の台へ移す。
<!--/-->

```agda
                   ( cong (λ p → p .fst) (valAt-val t)
                   ∙ cong (λ p → p .fst) (valOf-at (embed (formula t))
                                 (keyAt t) (keyAt-∈ t) (keyAt-fst t))
                   ∙ sym (satψ t) )
```

<!--en-->
The sixth condition is the decisive membership: the extended environment belongs to the table value. The final step replaces the explicit table value by the sealed `valAt t`{.Agda}, using `valAt-val`{.Agda}, so it only remains to prove membership in `valOf (keyAt t) (keyAt-∈ t)`{.Agda}.
<!--zh-->
第六个条件是决定性的属于关系：扩张环境属于表取值。最后一步用 `valAt-val`{.Agda} 把显式的表取值换成封存的 `valAt t`{.Agda}，所以只需证明属于 `valOf (keyAt t) (keyAt-∈ t)`{.Agda}。
<!--ja-->
第六の条件は決定的な所属、すなわち拡張された環境が表の値に属することである。最後の段階では、`valAt-val`{.Agda} を使って、明示的な表の値を封じられた `valAt t`{.Agda} に置き換えるので、残るのは `valOf (keyAt t) (keyAt-∈ t)`{.Agda} への所属の証明だけである。
<!--/-->

```agda
        hmem : (envAt t m) .fst ∈ᵗ (valAt t) .fst
        hmem = subst (λ u → ⟨ envAt t m ∈ˢ u ⟩♯) (sym (valAt-val t)) inTable
```

<!--en-->
The hypothesis says that the member represented by `m`{.Agda} belongs to `denote t`{.Agda}. The characterisation `NM.denote-mem t m`{.Agda} turns this into inner satisfaction of `embed (formula t)`{.Agda} by `environment t m`{.Agda}.
<!--zh-->
假设说 `m`{.Agda} 所表示的元素属于 `denote t`{.Agda}。刻画 `NM.denote-mem t m`{.Agda} 把它变成 `environment t m`{.Agda} 对 `embed (formula t)`{.Agda} 的内层满足关系。
<!--ja-->
仮定は、`m`{.Agda} が表す要素が `denote t`{.Agda} に属することを述べる。特徴づけ `NM.denote-mem t m`{.Agda} がこれを、`environment t m`{.Agda} による `embed (formula t)`{.Agda} の内側での充足に変える。
<!--/-->

```agda
          where
          inner : ⟨ environment t m NM.DA.⊨ᵐ embed (formula t) ⟩♯
          inner = subst ⟨_⟩♯ (NM.denote-mem t m) hz
```

<!--en-->
The table law `valOf-sat`{.Agda}, read backwards because the proof starts from satisfaction, identifies that satisfaction with membership of `envAt t m`{.Agda} in the table value at `keyAt t`{.Agda}. Thus denotation membership supplies exactly the semantic fact that the uniform table records. This completes `denote-fill`{.Agda}: all four witnesses and all six conditions come from the data of `t`{.Agda} and the assumed membership in its denotation.
<!--zh-->
表的定律 `valOf-sat`{.Agda} 因证明从满足关系出发而反向使用，它把这个满足关系等同于 `envAt t m`{.Agda} 属于表在 `keyAt t`{.Agda} 处的取值。可见属于指称恰好提供了一致满足关系表所记录的语义事实。这就完成了 `denote-fill`{.Agda}：四个见证与六个条件，都来自 `t`{.Agda} 的数据以及所假设的属于其指称的关系。
<!--ja-->
表の法則 `valOf-sat`{.Agda} は、証明が充足から始まるので逆向きに読まれ、その充足を、`envAt t m`{.Agda} が `keyAt t`{.Agda} における表の値に属することと同一視する。こうして表示への所属は、統一表が記録している意味論的な事実をちょうど供給する。これで `denote-fill`{.Agda} が完成する。四つの証人と六つの条件は、すべて `t`{.Agda} のデータと、その表示への所属の仮定から得られた。
<!--/-->

```agda
          inTable : ⟨ envAt t m ∈ˢ valOf (keyAt t) (keyAt-∈ t) ⟩♯
          inTable = subst ⟨_⟩♯
            (sym (valOf-sat (embed (formula t)) (keyAt t) (keyAt-∈ t)
                    (keyAt-fst t) (environment t m) (envAt t m)
                    (envAt-fst t m))) inner
```

<!--en-->
**Lemma** (`denote-read`{.Agda}) Conversely, if `z`{.Agda} has the same underlying set as the member represented by `m`{.Agda}, and a package `DenoteOf B C s e γ z`{.Agda} is given, then that member belongs to `denote t`{.Agda}.
<!--zh-->
**引理** (`denote-read`{.Agda}) 反过来，若 `z`{.Agda} 的[底层]{.gloss}集合与 `m`{.Agda} 所表示的元素相同，并且给定了包 `DenoteOf B C s e γ z`{.Agda}，则该元素属于 `denote t`{.Agda}。
<!--ja-->
**補題** (`denote-read`{.Agda}) 逆に、`z`{.Agda} の基礎集合が `m`{.Agda} の表す要素と同じで、パッケージ `DenoteOf B C s e γ z`{.Agda} が与えられているならば、その要素は `denote t`{.Agda} に属する。
<!--/-->

```agda
      denote-read : (z : S) (m : ⟪ A ⟫) → ⟪ A ⟫↪ m ≡ z .fst
                  → DenoteOf B C s e γ z → ⟪ A ⟫↪ m ∈ᵗ denote t
```

<!--en-->
**Proof** The package consists of four elements `c`{.Agda}, `k`{.Agda}, `key`{.Agda}, `v`{.Agda} and six conditions. By the reverse direction of `NM.denote-mem`{.Agda}, it is enough to prove inner satisfaction of the embedded formula at `environment t m`{.Agda}. The conditions identify, one after another, the arbitrary environment, numeral, key and value of the package with the canonical ones.
<!--zh-->
**证明** 这个包由四个元素 `c`{.Agda}、`k`{.Agda}、`key`{.Agda}、`v`{.Agda} 和六个条件组成。由 `NM.denote-mem`{.Agda} 的反向，只需证明嵌入公式在 `environment t m`{.Agda} 处的内层满足关系。这些条件依次把包中任意的环境、数码、键和取值，等同于典范的那几个。
<!--ja-->
**証明** パッケージは四つの要素 `c`{.Agda}、`k`{.Agda}、`key`{.Agda}、`v`{.Agda} と六つの条件からなる。`NM.denote-mem`{.Agda} の逆向きにより、埋め込まれた論理式が `environment t m`{.Agda} で内側で充足されることを示せば足りる。条件は、パッケージの任意の環境、数項、鍵、値を、順に標準的なものと同一視していく。
<!--/-->

```agda
      denote-read z m qm (c , (k , (key , (v , (hc , (hk , (hi , (hp , (hg , hm)))))))))
        = subst ⟨_⟩♯ (sym (NM.denote-mem t m)) inner
        where
```

<!--en-->
The extension condition is read first. The outward reading `consAtL-out`{.Agda} compares the old graph `qd'`{.Agda}, the identification `sym qm`{.Agda} of the candidate, and the proof `hc`{.Agda}. It follows that the underlying set of `c`{.Agda} is `envGraph Aʟ (environment t m)`{.Agda}. So the first witness is not an arbitrary extension of the parameter graph: its graph is the canonical environment with `m`{.Agda} in front of the parameters of `t`{.Agda}.
<!--zh-->
先读扩张条件。向外的读式 `consAtL-out`{.Agda} 比较旧图 `qd'`{.Agda}、候选元素的等同 `sym qm`{.Agda} 以及证明 `hc`{.Agda}，由此得出 `c`{.Agda} 的[底层]{.gloss}集合是 `envGraph Aʟ (environment t m)`{.Agda}。所以第一个见证并不是参数图的任意扩张：它的图是把 `m`{.Agda} 放在 `t`{.Agda} 的参数之前所得的典范环境。
<!--ja-->
まず拡張の条件を読む。外向きの読解 `consAtL-out`{.Agda} が、古いグラフ `qd'`{.Agda}、候補の同一視 `sym qm`{.Agda}、証明 `hc`{.Agda} を比べる。これにより `c`{.Agda} の基礎集合が `envGraph Aʟ (environment t m)`{.Agda} であることが従う。したがって第一の証人は、パラメータのグラフの任意の拡張ではなく、そのグラフは `m`{.Agda} を `t`{.Agda} のパラメータの前に置いた標準的な環境である。
<!--/-->

```agda
        qcg : c .fst ≡ envGraph Aʟ (environment t m)
        qcg = consAtL-out Aʟ δp (NM.DA.ι m) (c ∷ z ∷ γ)
                zero (suc zero) (sh2 e) qd' (sym qm) hc
```

<!--en-->
The domain condition then determines the numeral. Since `qcg`{.Agda} identifies `c`{.Agda} with the graph of `environment t m`{.Agda}, the lemma `domAt-numeral`{.Agda} reads `hk`{.Agda} as an equality between the underlying set of `k`{.Agda} and the numeral of the length of that environment, which is `suc (arity t)`{.Agda}. The premise on constructibility is again `valuesL t m`{.Agda}.
<!--zh-->
接着由定义域条件确定数码。因为 `qcg`{.Agda} 把 `c`{.Agda} 等同于 `environment t m`{.Agda} 的图，引理 `domAt-numeral`{.Agda} 把 `hk`{.Agda} 读作 `k`{.Agda} 的[底层]{.gloss}集合与该环境长度的数码之间的等式，而长度是 `suc (arity t)`{.Agda}。可构造性的前提仍是 `valuesL t m`{.Agda}。
<!--ja-->
次に定義域の条件が数項を定める。`qcg`{.Agda} が `c`{.Agda} を `environment t m`{.Agda} のグラフと同一視するので、補題 `domAt-numeral`{.Agda} は `hk`{.Agda} を、`k`{.Agda} の基礎集合とその環境の長さ `suc (arity t)`{.Agda} の数項とのあいだの等式として読む。構成可能性の前提はここでも `valuesL t m`{.Agda} である。
<!--/-->

```agda
        qk : k .fst ≡ # (suc (arity t))
        qk = domAt-numeral (suc zero) zero (k ∷ c ∷ z ∷ γ) (suc (arity t))
               (values Aʟ (environment t m)) (valuesL t m) qcg hk
```

<!--en-->
The condition `hp`{.Agda} says that the key is the pair of the numeral `k`{.Agda} with the code at the position `s`{.Agda}. Rewriting the first component by `qk`{.Agda} and the second by `qs`{.Agda} gives the pair of `# (suc (arity t))`{.Agda} with the code of the formula. Then `keyCode (formula t)`{.Agda}, read backwards, recognises this pair as the key of `embed (formula t)`{.Agda}. The result `qkey'`{.Agda} identifies the arbitrary key with the genuine one.
<!--zh-->
条件 `hp`{.Agda} 说明键是数码 `k`{.Agda} 与位置 `s`{.Agda} 处的码所成的有序对。用 `qk`{.Agda} 改写第一分量、用 `qs`{.Agda} 改写第二分量，得到 `# (suc (arity t))`{.Agda} 与公式码所成的对。然后反向使用 `keyCode (formula t)`{.Agda}，把这个对认作 `embed (formula t)`{.Agda} 的键。结果 `qkey'`{.Agda} 把任意的键等同于真实的键。
<!--ja-->
条件 `hp`{.Agda} は、鍵が数項 `k`{.Agda} と位置 `s`{.Agda} の符号の対であることを述べる。第一成分を `qk`{.Agda} で、第二成分を `qs`{.Agda} で書き換えると、`# (suc (arity t))`{.Agda} と論理式の符号の対が得られる。そこで `keyCode (formula t)`{.Agda} を逆向きに使い、この対を `embed (formula t)`{.Agda} の鍵と認める。結果 `qkey'`{.Agda} は、任意の鍵を真正な鍵と同一視する。
<!--/-->

```agda
        qkey' : key .fst ≡ (keyS Aʟ (embed (formula t))) .fst
        qkey' = hp ∙ cong (λ u → pr u ((lookup s γ) .fst)) qk
              ∙ cong (pr (# (suc (arity t)))) qs ∙ sym (keyCode (formula t))
```

<!--en-->
The condition `hi`{.Agda} places this key in the set stored at `C`{.Agda}. Transport along `qC`{.Agda} turns it into membership in `AllCodes Aʟ`{.Agda}, which is the proof `key∈`{.Agda} that the table needs. No new key is chosen: the key was supplied by the package and identified by `qkey'`{.Agda}.
<!--zh-->
条件 `hi`{.Agda} 把这个键放进 `C`{.Agda} 处存放的集合。沿 `qC`{.Agda} 传输，得到属于 `AllCodes Aʟ`{.Agda} 的证明 `key∈`{.Agda}，这是表所需要的。这里没有选取新的键：键由包给出，并由 `qkey'`{.Agda} 加以识别。
<!--ja-->
条件 `hi`{.Agda} は、この鍵を `C`{.Agda} に保存された集合に置く。`qC`{.Agda} に沿って輸送すると `AllCodes Aʟ`{.Agda} への所属が得られ、これが表の必要とする証明 `key∈`{.Agda} である。新しい鍵を選ぶのではない。鍵はパッケージが与え、`qkey'`{.Agda} が同定したものである。
<!--/-->

```agda
        key∈ : ⟨ key ∈ˢ AllCodes Aʟ ⟩♯
        key∈ = subst (λ u → key .fst ∈ᵗ u) qC hi
```

<!--en-->
It remains to identify the value `v`{.Agda}. The uniqueness reading `graphAt-only`{.Agda} applies to the graph condition `hg`{.Agda} once `qkey'`{.Agda} and `keyψ`{.Agda} have aligned its key with the key of `ψAt t`{.Agda}. It identifies the underlying set of `v`{.Agda} with the satisfaction set of `ψAt t`{.Agda} over the carrier at `B`{.Agda}.
<!--zh-->
还需要识别取值 `v`{.Agda}。当 `qkey'`{.Agda} 与 `keyψ`{.Agda} 把图条件 `hg`{.Agda} 的键与 `ψAt t`{.Agda} 的键对齐之后，唯一性读式 `graphAt-only`{.Agda} 便可作用于 `hg`{.Agda}，它把 `v`{.Agda} 的[底层]{.gloss}集合等同于 `ψAt t`{.Agda} 在 `B`{.Agda} 处载体上的满足关系集。
<!--ja-->
残るのは値 `v`{.Agda} の同定である。`qkey'`{.Agda} と `keyψ`{.Agda} がグラフの条件 `hg`{.Agda} の鍵を `ψAt t`{.Agda} の鍵に揃えると、一意性の読解 `graphAt-only`{.Agda} が `hg`{.Agda} に適用でき、`v`{.Agda} の基礎集合を、`B`{.Agda} の台の上での `ψAt t`{.Agda} の充足関係集合と同一視する。
<!--/-->

```agda
        qval₁ : v .fst ≡ (Sat (lookup B γ) (mapFo (asConst (lookup B γ)) (ψAt t))) .fst
        qval₁ = graphAt-only (sh5 B) (suc zero) zero
                 (v ∷ key ∷ k ∷ c ∷ z ∷ γ) (ψAt t) (qkey' ∙ sym (keyψ t)) hg
```

<!--en-->
The equation `satψ`{.Agda} moves that set back to `Aʟ`{.Agda}, and `valOf-at`{.Agda}, read backwards, identifies it with the table value at `key`{.Agda}. So `v`{.Agda} is the table value that the final membership needs.
<!--zh-->
等式 `satψ`{.Agda} 把该集合移回 `Aʟ`{.Agda}，再反向使用 `valOf-at`{.Agda}，把它等同于表在 `key`{.Agda} 处的取值。于是 `v`{.Agda} 就是最后的属于关系所需要的表取值。
<!--ja-->
等式 `satψ`{.Agda} がその集合を `Aʟ`{.Agda} へ戻し、`valOf-at`{.Agda} を逆向きに使って、それを `key`{.Agda} における表の値と同一視する。こうして `v`{.Agda} は、最後の所属が必要とする表の値になる。
<!--/-->

```agda
        qval : v .fst ≡ (valOf key key∈) .fst
        qval = (qval₁ ∙ satψ t)
             ∙ sym (cong (λ p → p .fst) (valOf-at (embed (formula t)) key key∈ qkey'))
```

<!--en-->
The last component `hm`{.Agda} says that `c`{.Agda} belongs to `v`{.Agda}. Transport along `qval`{.Agda} turns this into membership of `c`{.Agda} in the table value `valOf key key∈`{.Agda}.
<!--zh-->
最后一个分量 `hm`{.Agda} 说明 `c`{.Agda} 属于 `v`{.Agda}。沿 `qval`{.Agda} 传输，把它变成 `c`{.Agda} 属于表取值 `valOf key key∈`{.Agda}。
<!--ja-->
最後の成分 `hm`{.Agda} は、`c`{.Agda} が `v`{.Agda} に属することを述べる。`qval`{.Agda} に沿って輸送すると、`c`{.Agda} が表の値 `valOf key key∈`{.Agda} に属することになる。
<!--/-->

```agda
        inTable : ⟨ c ∈ˢ valOf key key∈ ⟩♯
        inTable = subst (λ u → c .fst ∈ᵗ u) qval hm
```

<!--en-->
The table law `valOf-sat`{.Agda} now reads this membership as satisfaction. Its hypotheses are the key equation `qkey'`{.Agda} and the identification `qcg`{.Agda} of `c`{.Agda} with the graph of the extended environment. The result `inner`{.Agda} says that `environment t m`{.Agda} satisfies the formula of `t`{.Agda}, and the enclosing clause uses `NM.denote-mem`{.Agda} backwards to conclude that the member represented by `m`{.Agda} belongs to `denote t`{.Agda}.
<!--zh-->
表的定律 `valOf-sat`{.Agda} 现在把这个属于关系读作满足关系。它的前提是键的等式 `qkey'`{.Agda} 与 `c`{.Agda} 等同于扩张环境之图的 `qcg`{.Agda}。结果 `inner`{.Agda} 说明 `environment t m`{.Agda} 满足 `t`{.Agda} 的公式，外层的子句再反向使用 `NM.denote-mem`{.Agda}，得出 `m`{.Agda} 所表示的元素属于 `denote t`{.Agda}。
<!--ja-->
表の法則 `valOf-sat`{.Agda} は、この所属を充足として読む。その仮定は、鍵の等式 `qkey'`{.Agda} と、`c`{.Agda} を拡張された環境のグラフと同一視する `qcg`{.Agda} である。結果 `inner`{.Agda} は `environment t m`{.Agda} が `t`{.Agda} の論理式を満たすことを述べ、外側の節が `NM.denote-mem`{.Agda} を逆向きに使って、`m`{.Agda} が表す要素が `denote t`{.Agda} に属することを結論する。
<!--/-->

```agda
        inner : ⟨ environment t m NM.DA.⊨ᵐ embed (formula t) ⟩♯
        inner = subst ⟨_⟩♯
          (valOf-sat (embed (formula t)) key key∈ qkey'
             (environment t m) c qcg) inTable
```

<!--en-->
**Lemma** (`member-fill`{.Agda}) The two lemmas above are stated for a member `m`{.Agda} of `⟪ A ⟫`{.Agda}. For an arbitrary element `z`{.Agda} of `S`{.Agda}, membership of its underlying set in `denote t`{.Agda} implies both membership in the carrier at `B`{.Agda} and the package `DenoteOf B C s e γ z`{.Agda}.
<!--zh-->
**引理** (`member-fill`{.Agda}) 上面两条引理是对 `⟪ A ⟫`{.Agda} 的元素 `m`{.Agda} 陈述的。对 `S`{.Agda} 的任意元素 `z`{.Agda}，它的[底层]{.gloss}集合属于 `denote t`{.Agda}，蕴涵它属于 `B`{.Agda} 处的载体，并且蕴涵包 `DenoteOf B C s e γ z`{.Agda}。
<!--ja-->
**補題** (`member-fill`{.Agda}) 上の二つの補題は、`⟪ A ⟫`{.Agda} の要素 `m`{.Agda} について述べられている。`S`{.Agda} の任意の要素 `z`{.Agda} については、その基礎集合が `denote t`{.Agda} に属すれば、`B`{.Agda} の台への所属とパッケージ `DenoteOf B C s e γ z`{.Agda} の両方が従う。
<!--/-->

```agda
      member-fill : (z : S) → z .fst ∈ᵗ denote t
                  → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
```

<!--en-->
**Proof** The first component is `denoteMem`{.Agda}, which puts the underlying set of `z`{.Agda} in `A`{.Agda}, followed by transport along `qB`{.Agda}. For the second component, the fibre presentation of membership provides a member `mm`{.Agda} of `⟪ A ⟫`{.Agda} with `⟪ A ⟫↪ mm ≡ z .fst`{.Agda}, and `denote-fill`{.Agda} applies at `mm`{.Agda}.
<!--zh-->
**证明** 第一个分量是 `denoteMem`{.Agda}，它把 `z`{.Agda} 的[底层]{.gloss}集合放进 `A`{.Agda}，再沿 `qB`{.Agda} 传输。对第二个分量，成员关系的纤维呈现给出 `⟪ A ⟫`{.Agda} 的元素 `mm`{.Agda}，满足 `⟪ A ⟫↪ mm ≡ z .fst`{.Agda}，然后在 `mm`{.Agda} 处应用 `denote-fill`{.Agda}。
<!--ja-->
**証明** 第一成分は、`z`{.Agda} の基礎集合を `A`{.Agda} に入れる `denoteMem`{.Agda} と、`qB`{.Agda} に沿った輸送である。第二成分については、所属のファイバー表示が `⟪ A ⟫↪ mm ≡ z .fst`{.Agda} を満たす `⟪ A ⟫`{.Agda} の要素 `mm`{.Agda} を与え、`mm`{.Agda} で `denote-fill`{.Agda} を適用する。
<!--/-->

```agda
      member-fill z hz = subst (λ u → z .fst ∈ᵗ u) (sym (cong (λ p → p .fst) qB)) hA
        , denote-fill z (fib .fst) (fib .snd)
            (subst (λ u → u ∈ᵗ denote t) (sym (fib .snd)) hz)
        where
```

<!--en-->
The membership of `z`{.Agda} in `A`{.Agda} comes from `denoteMem`{.Agda} at the underlying set of `z`{.Agda}.
<!--zh-->
`z`{.Agda} 属于 `A`{.Agda} 来自在 `z`{.Agda} 的[底层]{.gloss}集合处取的 `denoteMem`{.Agda}。
<!--ja-->
`z`{.Agda} の `A`{.Agda} への所属は、`z`{.Agda} の基礎集合での `denoteMem`{.Agda} から得られる。
<!--/-->

```agda
        hA : z .fst ∈ᵗ A
        hA = denoteMem t (z .fst) hz
```

<!--en-->
The fibre `fib`{.Agda} of the membership is ordinary dependent data, so no truncation is eliminated and no choice principle is involved.
<!--zh-->
成员关系的纤维 `fib`{.Agda} 是普通的依值数据，所以没有消去任何截断，也不涉及选择原理。
<!--ja-->
所属のファイバー `fib`{.Agda} は通常の依存データなので、切り詰めの除去は行われず、選択原理も関与しない。
<!--/-->

```agda
        fib : Σ[ mm ∶ ⟪ A ⟫ ] (⟪ A ⟫↪ mm ≡ z .fst)
        fib = ∈-asFiber {z = z .fst} {v = A} hA
```

<!--en-->
**Lemma** (`member-read`{.Agda}) Conversely, membership of the underlying set of `z`{.Agda} in the carrier at `B`{.Agda}, together with a package `DenoteOf B C s e γ z`{.Agda}, gives membership of that set in `denote t`{.Agda}.
<!--zh-->
**引理** (`member-read`{.Agda}) 反过来，`z`{.Agda} 的[底层]{.gloss}集合属于 `B`{.Agda} 处的载体，再加上包 `DenoteOf B C s e γ z`{.Agda}，就得出该集合属于 `denote t`{.Agda}。
<!--ja-->
**補題** (`member-read`{.Agda}) 逆に、`z`{.Agda} の基礎集合が `B`{.Agda} の台に属し、パッケージ `DenoteOf B C s e γ z`{.Agda} があるならば、その集合は `denote t`{.Agda} に属する。
<!--/-->

```agda
      member-read : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst
                  → DenoteOf B C s e γ z → z .fst ∈ᵗ denote t
```

<!--en-->
**Proof** First we recover the member of `⟪ A ⟫`{.Agda} that `z`{.Agda} represents. Then `denote-read`{.Agda} gives membership of the embedded member in `denote t`{.Agda}, and transport along the fibre equation returns the conclusion to the underlying set of `z`{.Agda}.
<!--zh-->
**证明** 先恢复出 `z`{.Agda} 所表示的 `⟪ A ⟫`{.Agda} 的元素。然后 `denote-read`{.Agda} 给出嵌入后的元素属于 `denote t`{.Agda}，再沿纤维等式传输，把结论带回 `z`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
**証明** まず、`z`{.Agda} が表す `⟪ A ⟫`{.Agda} の要素を復元する。次に `denote-read`{.Agda} が、埋め込まれた要素が `denote t`{.Agda} に属することを与え、ファイバーの等式に沿った輸送が、結論を `z`{.Agda} の基礎集合へ戻す。
<!--/-->

```agda
      member-read z hz hDen = subst (λ u → u ∈ᵗ denote t) (fib .snd)
        (denote-read z (fib .fst) (fib .snd) hDen)
        where
```

<!--en-->
Here the fibre comes from the carrier hypothesis. The equation `qB`{.Agda} identifies the underlying set at `B`{.Agda} with `A`{.Agda}, so transport first produces membership in `A`{.Agda}, and `∈-asFiber`{.Agda} then returns the member of `⟪ A ⟫`{.Agda} with its embedding equation. Consequently the two member lemmas apply to every element of the model that satisfies the relevant membership hypothesis, not only to an element already presented in the small type `⟪ A ⟫`{.Agda}.
<!--zh-->
这里的纤维来自关于载体的假设。等式 `qB`{.Agda} 把 `B`{.Agda} 处的[底层]{.gloss}集合等同于 `A`{.Agda}，所以传输先给出属于 `A`{.Agda}，然后 `∈-asFiber`{.Agda} 返回 `⟪ A ⟫`{.Agda} 的元素及其嵌入等式。因此这两条关于元素的引理适用于模型中满足相应属于关系假设的每个元素，而不限于已在小类型 `⟪ A ⟫`{.Agda} 中呈现的元素。
<!--ja-->
ここでは、ファイバーは台についての仮定から得られる。等式 `qB`{.Agda} が `B`{.Agda} の基礎集合を `A`{.Agda} と同一視するので、輸送はまず `A`{.Agda} への所属を与え、`∈-asFiber`{.Agda} がその埋め込みの等式とともに `⟪ A ⟫`{.Agda} の要素を返す。したがって、この二つの要素についての補題は、小さい型 `⟪ A ⟫`{.Agda} にすでに提示された要素に限らず、該当する所属の仮定を満たすモデルのすべての要素に適用できる。
<!--/-->

```agda
        fib : Σ[ mm ∶ ⟪ A ⟫ ] (⟪ A ⟫↪ mm ≡ z .fst)
        fib = ∈-asFiber {z = z .fst} {v = A}
          (subst (λ u → z .fst ∈ᵗ u) (cong (λ p → p .fst) qB) hz)
```

<!--en-->
## A name, assembled
<!--zh-->
## 名字的装配
<!--ja-->
## 名前の組み立て
<!--/-->

<!--en-->
**Theorem** (`NameAt-fill`{.Agda}) If the positions hold the data of a name `t`{.Agda}, then `NameAt B C C₀ s a e d`{.Agda} is satisfied.
<!--zh-->
**定理** (`NameAt-fill`{.Agda}) 若各位置存放着名字 `t`{.Agda} 的数据，则 `NameAt B C C₀ s a e d`{.Agda} 得到满足。
<!--ja-->
**定理** (`NameAt-fill`{.Agda}) 各位置が名前 `t`{.Agda} のデータをもつならば、`NameAt B C C₀ s a e d`{.Agda} は充足される。
<!--/-->

```agda
    NameAt-fill : (t : Name) → Data t → ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯
```

<!--en-->
**Proof** The introduction lemma `NameAt-in`{.Agda} asks for the four conjuncts of `NameAt`{.Agda}: freeness from constants, membership of the arity in `ω`{.Agda}, the environment condition, and the extensional account of the denotation, which is supplied by its two membership directions `into`{.Agda} and `back`{.Agda}. The `where` block provides them, after opening `Body`{.Agda} at `t`{.Agda} and its first three equations as `Bt`{.Agda}.
<!--zh-->
**证明** 引入引理 `NameAt-in`{.Agda} 要求 `NameAt`{.Agda} 的四个合取项：不含常元、元数属于 `ω`{.Agda}、环境条件，以及对指称的外延刻画，后者由它的两个成员关系方向 `into`{.Agda} 与 `back`{.Agda} 给出。`where` 块把它们提供出来，其前先以 `Bt`{.Agda} 为名在 `t`{.Agda} 及其前三个等式处打开 `Body`{.Agda}。
<!--ja-->
**証明** 導入補題 `NameAt-in`{.Agda} は `NameAt`{.Agda} の四つの連言肢を求める。定数を含まないこと、アリティが `ω`{.Agda} に属すること、環境の条件、そして表示の外延的な特徴づけで、最後のものは所属の二つの向き `into`{.Agda} と `back`{.Agda} で与えられる。`where` ブロックがそれらを供給する。その前に `Body`{.Agda} を `t`{.Agda} とその最初の三つの等式で `Bt`{.Agda} として開く。
<!--/-->

```agda
    NameAt-fill t (qs , (qa , (qe , qd))) =
      NameAt-in B C C₀ s a e d γ hf ha he into back
      where
      module Bt = Body t qs qa qe
```

<!--en-->
The first conjunct is obtained from the formula carried by `t`{.Agda}. The formula has `suc (arity t)`{.Agda} variable positions, and `qs`{.Agda} identifies its code with the position `s`{.Agda}. With `qa`{.Agda} for the arity and `q₀`{.Agda} for the code set of the empty alphabet, `codeFree-in`{.Agda} turns this formula and its code equation into satisfaction of `FreeAt`{.Agda}.
<!--zh-->
第一个合取项取自 `t`{.Agda} 所带的公式。该公式有 `suc (arity t)`{.Agda} 个变元位置，`qs`{.Agda} 把它的码等同于位置 `s`{.Agda} 处的集合。配合元数的 `qa`{.Agda} 与空字母表码集的 `q₀`{.Agda}，`codeFree-in`{.Agda} 把这条公式及其码等式变成 `FreeAt`{.Agda} 的满足关系。
<!--ja-->
第一の連言肢は、`t`{.Agda} がもつ論理式から得られる。この論理式は `suc (arity t)`{.Agda} 個の変数位置をもち、`qs`{.Agda} がその符号を位置 `s`{.Agda} と同一視する。アリティの `qa`{.Agda} と空アルファベットの符号集合の `q₀`{.Agda} を用いて、`codeFree-in`{.Agda} がこの論理式とその符号の等式を `FreeAt`{.Agda} の充足に変える。
<!--/-->

```agda
      hf : ⟨ γ ⊨ FreeAt C₀ s a ⟩♯
      hf = codeFree-in C₀ s a γ (arity t) q₀ qa (formula t) qs
```

<!--en-->
The arity conjunct only needs membership in `ω`{.Agda}. The fact `#∈ω (arity t)`{.Agda} gives membership of the numeral, and `qa`{.Agda} transports it to the position `a`{.Agda}.
<!--zh-->
元数合取项只需要属于 `ω`{.Agda}。事实 `#∈ω (arity t)`{.Agda} 给出该数码属于 `ω`{.Agda}，`qa`{.Agda} 再把它传输到位置 `a`{.Agda}。
<!--ja-->
アリティの連言肢に必要なのは `ω`{.Agda} への所属だけである。事実 `#∈ω (arity t)`{.Agda} が数項の所属を与え、`qa`{.Agda} がそれを位置 `a`{.Agda} へ輸送する。
<!--/-->

```agda
      ha : (lookup a γ) .fst ∈ᵗ ω
      ha = subst (λ u → u ∈ᵗ ω) (sym qa) (#∈ω (arity t))
```

<!--en-->
For the environment conjunct, the parameters of `t`{.Agda} form the family `λ i → lookup i (params t)`{.Agda}. Its graph equation is `qe`{.Agda}, its domain equation is `qa`{.Agda}, and `qB`{.Agda} identifies its range with `A`{.Agda} on underlying sets. The lemma `paramSeq-in`{.Agda} then gives satisfaction of `envOverAt`{.Agda}.
<!--zh-->
对环境合取项，`t`{.Agda} 的参数构成族 `λ i → lookup i (params t)`{.Agda}。它的图等式是 `qe`{.Agda}，定义域等式是 `qa`{.Agda}，值域则由 `qB`{.Agda} 在[底层]{.gloss}集合上等同于 `A`{.Agda}。于是引理 `paramSeq-in`{.Agda} 给出 `envOverAt`{.Agda} 的满足关系。
<!--ja-->
環境の連言肢については、`t`{.Agda} のパラメータが族 `λ i → lookup i (params t)`{.Agda} をなす。そのグラフの等式が `qe`{.Agda}、定義域の等式が `qa`{.Agda} で、値域は `qB`{.Agda} が基礎集合の上で `A`{.Agda} と同一視する。すると補題 `paramSeq-in`{.Agda} が `envOverAt`{.Agda} の充足を与える。
<!--/-->

```agda
      he : ⟨ γ ⊨ envOverAt e a B ⟩♯
      he = paramSeq-in e a B γ (arity t) (λ i → lookup i (params t)) qe qa
             (cong (λ p → p .fst) qB)
```

<!--en-->
The forward direction of the extensional conjunct starts from a member of the set at `d`{.Agda}. Transport along `qd`{.Agda} makes it a member of `denote t`{.Agda}, and `Bt.member-fill`{.Agda} supplies the two parts of the denotation body: membership in the carrier and the package `DenoteOf`{.Agda}.
<!--zh-->
外延合取项的正向从 `d`{.Agda} 处集合的一个元素出发。沿 `qd`{.Agda} 传输，使它成为 `denote t`{.Agda} 的元素，`Bt.member-fill`{.Agda} 再给出指称主体的两部分：属于载体，以及包 `DenoteOf`{.Agda}。
<!--ja-->
外延の連言肢の順方向は、`d`{.Agda} の集合の要素から始まる。`qd`{.Agda} に沿った輸送がそれを `denote t`{.Agda} の要素とし、`Bt.member-fill`{.Agda} が表示の本体の二つの部分、すなわち台への所属とパッケージ `DenoteOf`{.Agda} を与える。
<!--/-->

```agda
      into : (z : S) → z .fst ∈ᵗ (lookup d γ) .fst
           → z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
      into z hz = Bt.member-fill z (subst (λ u → z .fst ∈ᵗ u) qd hz)
```

<!--en-->
Conversely, carrier membership together with `DenoteOf`{.Agda} gives membership in `denote t`{.Agda} by `Bt.member-read`{.Agda}, and transport along the inverse of `qd`{.Agda} places the member back in the set at `d`{.Agda}. These two functions are the two directions that the single extensional conjunct of `NameAt`{.Agda} asks for.
<!--zh-->
反过来，属于载体加上 `DenoteOf`{.Agda}，由 `Bt.member-read`{.Agda} 得到属于 `denote t`{.Agda}，再沿 `qd`{.Agda} 的逆传输，把该元素放回 `d`{.Agda} 处的集合。这两个函数就是 `NameAt`{.Agda} 的那一个外延合取项所要求的两个方向。
<!--ja-->
逆に、台への所属と `DenoteOf`{.Agda} から、`Bt.member-read`{.Agda} が `denote t`{.Agda} への所属を与え、`qd`{.Agda} の逆に沿った輸送がその要素を `d`{.Agda} の集合に戻す。この二つの関数が、`NameAt`{.Agda} の一つの外延の連言肢が求める二つの向きである。
<!--/-->

```agda
      back : (z : S) → z .fst ∈ᵗ (lookup B γ) .fst → DenoteOf B C s e γ z
           → z .fst ∈ᵗ (lookup d γ) .fst
      back z hzB hDen = subst (λ u → z .fst ∈ᵗ u) (sym qd)
        (Bt.member-read z hzB hDen)
```

<!--en-->
**Theorem** (`NameAt-read`{.Agda}) If `NameAt B C C₀ s a e d`{.Agda} is satisfied, then a name with its data at the positions exists, as a sheaf existential: the result has type `∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]`{.Agda}.
<!--zh-->
**定理** (`NameAt-read`{.Agda}) 若 `NameAt B C C₀ s a e d`{.Agda} 得到满足，则存在一个其数据位于这些位置的名字，存在性以层化存在量化的形式给出：结果的类型是 `∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]`{.Agda}。
<!--ja-->
**定理** (`NameAt-read`{.Agda}) `NameAt B C C₀ s a e d`{.Agda} が充足されるならば、データが各位置にある名前が層化存在量化として存在する。結果の型は `∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]`{.Agda} である。
<!--/-->

```agda
    NameAt-read : ⟨ γ ⊨ NameAt B C C₀ s a e d ⟩♯ → ∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]
```

<!--en-->
**Proof** The arity conjunct `ha`{.Agda} is membership in `ω`{.Agda}. By `ω→`{.Agda} it gives a sheaf existential of a natural number `k`{.Agda} with an equation identifying the position `a`{.Agda} with `# k`{.Agda}. The goal is again a sheaf existential, so `bind♯`{.Agda} lets the continuation `atArity`{.Agda} work with an actual `k`{.Agda}.
<!--zh-->
**证明** 元数合取项 `ha`{.Agda} 是属于 `ω`{.Agda}。由 `ω→`{.Agda}，它给出一个自然数 `k`{.Agda} 以及把位置 `a`{.Agda} 等同于 `# k`{.Agda} 的等式的层化存在量化。目标仍是层化存在量化，所以 `bind♯`{.Agda} 允许后续的 `atArity`{.Agda} 用一个实际的 `k`{.Agda} 来工作。
<!--ja-->
**証明** アリティの連言肢 `ha`{.Agda} は `ω`{.Agda} への所属である。`ω→`{.Agda} により、これは自然数 `k`{.Agda} と、位置 `a`{.Agda} を `# k`{.Agda} と同一視する等式の層化存在量化を与える。ゴールも層化存在量化なので、`bind♯`{.Agda} により、後続の `atArity`{.Agda} は実際の `k`{.Agda} を使って進められる。
<!--/-->

```agda
    NameAt-read (hf , (ha , (he , hd))) =
      bind♯ (ω→ ha) atArity
      where
```

<!--en-->
Once `k`{.Agda} and the equation `qa`{.Agda} are fixed, the freeness conjunct gives a formula and an equation. The helper `atCode`{.Agda} takes the arity `k`{.Agda}, the equation `qa`{.Agda}, a formula `χ`{.Agda} with `suc k`{.Agda} variable positions, and an equation `qs`{.Agda} identifying the code at the position `s`{.Agda} with the code of `χ`{.Agda}. It assembles the name together with its four equations.
<!--zh-->
一旦固定 `k`{.Agda} 与等式 `qa`{.Agda}，无常元合取项就给出一条公式和一个等式。辅助函数 `atCode`{.Agda} 接收元数 `k`{.Agda}、等式 `qa`{.Agda}、带有 `suc k`{.Agda} 个变元位置的公式 `χ`{.Agda}，以及把位置 `s`{.Agda} 处的码等同于 `χ`{.Agda} 的码的等式 `qs`{.Agda}，并把名字连同它的四个等式装配起来。
<!--ja-->
`k`{.Agda} と等式 `qa`{.Agda} が定まれば、定数を含まないことの連言肢が論理式と等式を与える。補助関数 `atCode`{.Agda} は、アリティ `k`{.Agda}、等式 `qa`{.Agda}、`suc k`{.Agda} 個の変数位置をもつ論理式 `χ`{.Agda}、位置 `s`{.Agda} の符号を `χ`{.Agda} の符号と同一視する等式 `qs`{.Agda} を受け取り、名前とその四つの等式を組み立てる。
<!--/-->

```agda
      atCode : (k : ℕ) (qa : (lookup a γ) .fst ≡ # k)
             → Σ[ χ ∶ Formula (⊥* {ℓ}) (suc k) ]
                 ((lookup s γ) .fst ≡ (limitCode χ) .fst)
             → Σ[ t ∶ Name ] Data t
```

<!--en-->
The helper returns data, not a sheaf existential. The sheaf existentials have already been opened by the outer eliminations, and only the arguments remain.
<!--zh-->
这个辅助函数返回的是数据，而不是层化存在量化：层化存在量化已经被外层的消去所打开，剩下的只是各个参数。
<!--ja-->
この補助関数が返すのはデータであり、層化存在量化ではない。層化存在量化はすでに外側の除去で開かれており、残っているのは引数だけである。
<!--/-->

```agda
      atCode k qa (χ , qs) = t , (qs , (qa , (qe , qd)))
        where
```

<!--en-->
The name is built from the data at hand: the arity `k`{.Agda}, the formula `χ`{.Agda}, and the parameter vector `paramSeq-out`{.Agda} recovered from the environment condition `he`{.Agda}. This recovery is not truncated: it is the data returned by `Recover`{.Agda}.
<!--zh-->
名字由手头的数据构成：元数 `k`{.Agda}、公式 `χ`{.Agda}，以及由环境条件 `he`{.Agda} 恢复出的参数向量 `paramSeq-out`{.Agda}。这一恢复不带截断：它是 `Recover`{.Agda} 返回的数据。
<!--ja-->
名前は手元のデータから作られる。アリティ `k`{.Agda}、論理式 `χ`{.Agda}、環境の条件 `he`{.Agda} から復元されたパラメータのベクトル `paramSeq-out`{.Agda} である。この復元は切り詰めを伴わない。`Recover`{.Agda} が返すデータだからである。
<!--/-->

```agda
        t : Name
        t = k , (χ , paramSeq-out e a B γ k qa (cong (λ p → p .fst) qB) he)
```

<!--en-->
The lemma `paramSeq-graph`{.Agda} says that the position `e`{.Agda} holds the graph `env (pfam t)`{.Agda} of the recovered vector, which is the third equation `qe`{.Agda} of `Data t`{.Agda}.
<!--zh-->
引理 `paramSeq-graph`{.Agda} 说明位置 `e`{.Agda} 处存放的是所恢复向量的图 `env (pfam t)`{.Agda}，这就是 `Data t`{.Agda} 的第三个等式 `qe`{.Agda}。
<!--ja-->
補題 `paramSeq-graph`{.Agda} は、位置 `e`{.Agda} にあるのが復元したベクトルのグラフ `env (pfam t)`{.Agda} であることを述べる。これが `Data t`{.Agda} の第三の等式 `qe`{.Agda} である。
<!--/-->

```agda
        qe : (lookup e γ) .fst ≡ env (pfam t)
        qe = paramSeq-graph e a B γ k qa (cong (λ p → p .fst) qB) he
```

<!--en-->
The module `Bt`{.Agda} instantiates `Body`{.Agda} at the recovered name and its first three equations. The remaining component of `Data t`{.Agda} is the equation between the set at `d`{.Agda} and `denote t`{.Agda}, which is proved by comparing members in both directions.
<!--zh-->
模块 `Bt`{.Agda} 在恢复出的名字及其前三个等式处实例化 `Body`{.Agda}。`Data t`{.Agda} 剩下的分量是 `d`{.Agda} 处集合与 `denote t`{.Agda} 之间的等式，它通过在两个方向上比较元素来证明。
<!--ja-->
モジュール `Bt`{.Agda} は、復元した名前とその最初の三つの等式で `Body`{.Agda} を具体化する。`Data t`{.Agda} の残りの成分は、`d`{.Agda} の集合と `denote t`{.Agda} のあいだの等式であり、両方の向きに要素を比べて証明する。
<!--/-->

```agda
        module Bt = Body t qs qa qe
```

<!--en-->
For the forward inclusion, let `y`{.Agda} be a member of the set at `d`{.Agda}. That set is an element of the model, so by transitivity of constructibility `y`{.Agda} is constructible and can be packaged as an element `z`{.Agda} of `S`{.Agda}. Reading the extensional conjunct `hd`{.Agda} outward gives carrier membership together with a sheaf existential of a `DenoteOf`{.Agda} package. The goal `y ∈ denote t`{.Agda} is a null proposition, so `recΩ`{.Agda} lets us apply `Bt.member-read`{.Agda} to any representative of the package.
<!--zh-->
先看正向包含。设 `y`{.Agda} 是 `d`{.Agda} 处集合的元素。该集合是模型的元素，所以由可构造性的传递性，`y`{.Agda} 可构造，可以包装成 `S`{.Agda} 的元素 `z`{.Agda}。向外读取外延合取项 `hd`{.Agda}，得到属于载体，以及一个 `DenoteOf`{.Agda} 包的层化存在量化。目标 `y ∈ denote t`{.Agda} 是零化命题，所以 `recΩ`{.Agda} 允许我们对这个包的任一代表应用 `Bt.member-read`{.Agda}。
<!--ja-->
順方向の包含から始める。`y`{.Agda} を `d`{.Agda} の集合の要素とする。その集合はモデルの要素なので、構成可能性の推移性により `y`{.Agda} は構成可能であり、`S`{.Agda} の要素 `z`{.Agda} としてまとめられる。外延の連言肢 `hd`{.Agda} を外向きに読むと、台への所属と、`DenoteOf`{.Agda} のパッケージの層化存在量化が得られる。ゴール `y ∈ denote t`{.Agda} は零化命題なので、`recΩ`{.Agda} により、パッケージの任意の代表に `Bt.member-read`{.Agda} を適用できる。
<!--/-->

```agda
        fwd : (y : V♯) → y ∈ᵗ (lookup d γ) .fst → y ∈ᵗ denote t
        fwd y hy = recΩ (y ∈ denote t)
          (Bt.member-read z (body .fst)) (body .snd)
          where
```

<!--en-->
The constructibility of `y`{.Agda} comes from `isL-trans`{.Agda}, applied to the membership of `y`{.Agda} in the constructible set at `d`{.Agda}.
<!--zh-->
`y`{.Agda} 的可构造性来自 `isL-trans`{.Agda}，它作用于 `y`{.Agda} 属于可构造集合 `d`{.Agda} 的事实。
<!--ja-->
`y`{.Agda} の構成可能性は、`y`{.Agda} が構成可能な `d`{.Agda} の集合に属することに `isL-trans`{.Agda} を適用して得られる。
<!--/-->

```agda
          z : S
          z = y , isL-trans hy ((lookup d γ) .snd)
```

<!--en-->
The value `body`{.Agda} is obtained in two steps. The lemma `extAt-out`{.Agda} turns membership of `y`{.Agda} in the set at `d`{.Agda} into satisfaction of `DenoteBody`{.Agda}, and `DenoteBody-out`{.Agda} exposes its carrier conjunct and the sheaf existential of `DenoteOf`{.Agda} packages.
<!--zh-->
值 `body`{.Agda} 分两步得到。引理 `extAt-out`{.Agda} 把 `y`{.Agda} 属于 `d`{.Agda} 处集合变成 `DenoteBody`{.Agda} 的满足关系，`DenoteBody-out`{.Agda} 再显露它的载体合取项和 `DenoteOf`{.Agda} 包的层化存在量化。
<!--ja-->
値 `body`{.Agda} は二段階で得られる。補題 `extAt-out`{.Agda} が、`y`{.Agda} が `d`{.Agda} の集合に属することを `DenoteBody`{.Agda} の充足に変え、`DenoteBody-out`{.Agda} がその台の連言肢と `DenoteOf`{.Agda} のパッケージの層化存在量化を露わにする。
<!--/-->

```agda
          body : z .fst ∈ᵗ (lookup B γ) .fst × ∥ DenoteOf B C s e γ z ∥♯[ ℓ ]
          body = DenoteBody-out B C s e γ z
                   (extAt-out d (DenoteBody B C s e) γ hd z hy)
```

<!--en-->
For the reverse inclusion, let `y`{.Agda} be a member of `denote t`{.Agda}. We regard `y`{.Agda} as an element `z`{.Agda} of `S`{.Agda}, build the denotation body at `z`{.Agda} with `Bt.member-fill`{.Agda}, and rebuild membership in the set at `d`{.Agda} with `DenoteBody-in`{.Agda} and `extAt-in`{.Agda}.
<!--zh-->
再看反向包含。设 `y`{.Agda} 是 `denote t`{.Agda} 的元素。我们把 `y`{.Agda} 看作 `S`{.Agda} 的元素 `z`{.Agda}，用 `Bt.member-fill`{.Agda} 在 `z`{.Agda} 处构造指称主体，再用 `DenoteBody-in`{.Agda} 与 `extAt-in`{.Agda} 重建属于 `d`{.Agda} 处集合的关系。
<!--ja-->
逆方向の包含では、`y`{.Agda} を `denote t`{.Agda} の要素とする。`y`{.Agda} を `S`{.Agda} の要素 `z`{.Agda} とみなし、`Bt.member-fill`{.Agda} で `z`{.Agda} における表示の本体を作り、`DenoteBody-in`{.Agda} と `extAt-in`{.Agda} で `d`{.Agda} の集合への所属を組み立て直す。
<!--/-->

```agda
        bwd : (y : V♯) → y ∈ᵗ denote t → y ∈ᵗ (lookup d γ) .fst
        bwd y hy = extAt-in d (DenoteBody B C s e) γ hd z
          (DenoteBody-in B C s e γ z (body .fst) (body .snd))
          where
```

<!--en-->
The constructibility of `z`{.Agda} comes from two containments: `denoteMem`{.Agda} puts `y`{.Agda} in `A`{.Agda}, and `pA`{.Agda} says that `A`{.Agda} is constructible.
<!--zh-->
`z`{.Agda} 的可构造性来自两个包含关系：`denoteMem`{.Agda} 把 `y`{.Agda} 放进 `A`{.Agda}，而 `pA`{.Agda} 说明 `A`{.Agda} 可构造。
<!--ja-->
`z`{.Agda} の構成可能性は二つの包含から得られる。`denoteMem`{.Agda} が `y`{.Agda} を `A`{.Agda} に入れ、`pA`{.Agda} が `A`{.Agda} の構成可能性を述べる。
<!--/-->

```agda
          z : S
          z = y , isL-trans (denoteMem t y hy) pA
```

<!--en-->
With this `z`{.Agda}, `Bt.member-fill`{.Agda} gives carrier membership and an untruncated `DenoteOf`{.Agda} package. The reverse inclusion therefore eliminates no sheaf existential.
<!--zh-->
有了这个 `z`{.Agda}，`Bt.member-fill`{.Agda} 给出属于载体和一个不带截断的 `DenoteOf`{.Agda} 包。所以反向包含不需要消去任何层化存在量化。
<!--ja-->
この `z`{.Agda} について、`Bt.member-fill`{.Agda} は台への所属と、切り詰めのない `DenoteOf`{.Agda} のパッケージを与える。したがって逆方向の包含では、層化存在量化を除去する必要がない。
<!--/-->

```agda
          body : z .fst ∈ᵗ (lookup B γ) .fst × DenoteOf B C s e γ z
          body = Bt.member-fill z hy
```

<!--en-->
The functions `fwd`{.Agda} and `bwd`{.Agda} are the two implications between membership in the set at `d`{.Agda} and membership in `denote t`{.Agda}, for every set `y`{.Agda}. Extensionality of the hierarchy turns them into the fourth equation `qd`{.Agda}.
<!--zh-->
函数 `fwd`{.Agda} 与 `bwd`{.Agda} 是对每个集合 `y`{.Agda}，属于 `d`{.Agda} 处集合与属于 `denote t`{.Agda} 之间的两个蕴涵。[层级]{.term-ref #hierarchy}的外延性把它们变成第四个等式 `qd`{.Agda}。
<!--ja-->
関数 `fwd`{.Agda} と `bwd`{.Agda} は、すべての集合 `y`{.Agda} について、`d`{.Agda} の集合への所属と `denote t`{.Agda} への所属のあいだの二つの含意である。階層の外延性がそれらを第四の等式 `qd`{.Agda} に変える。
<!--/-->

```agda
        qd : (lookup d γ) .fst ≡ denote t
        qd = extensionality ((lookup d γ) .fst) (denote t) fwd bwd
```

<!--en-->
The continuation `atArity`{.Agda} combines the two sheaf existentials without selecting a witness. Given `k`{.Agda} and `qk`{.Agda}, the lemma `codeFree-out`{.Agda} yields a sheaf existential of a formula with its code equation, and `map♯`{.Agda} applies `atCode`{.Agda} inside it. The result is a name satisfying all four equations of `Data`{.Agda}, in the form that `NameAt-read`{.Agda} promises.
<!--zh-->
后续的 `atArity`{.Agda} 把两个层化存在量化结合起来，而不选出见证。给定 `k`{.Agda} 与 `qk`{.Agda}，引理 `codeFree-out`{.Agda} 给出一个公式及其码等式的层化存在量化，`map♯`{.Agda} 在其内部应用 `atCode`{.Agda}。结果是一个满足 `Data`{.Agda} 全部四个等式的名字，形式正是 `NameAt-read`{.Agda} 所陈述的。
<!--ja-->
続く `atArity`{.Agda} は、証人を選ばずに二つの層化存在量化を結合する。`k`{.Agda} と `qk`{.Agda} が与えられると、補題 `codeFree-out`{.Agda} が論理式とその符号の等式の層化存在量化を与え、`map♯`{.Agda} がその内側で `atCode`{.Agda} を適用する。結果は、`Data`{.Agda} の四つの等式をすべて満たす名前であり、その形は `NameAt-read`{.Agda} の述べるとおりである。
<!--/-->

```agda
      atArity : Σ[ k ∶ ℕ ] ((lookup a γ) .fst ≡ # k)
              → ∥ Σ[ t ∶ Name ] Data t ∥♯[ ℓ ]
      atArity (k , qk) = map♯ (atCode k qk)
        (codeFree-out C₀ s a γ k q₀ qk hf)
```

</div>
</details>

<!--en-->
## Least names
<!--zh-->
## 最小名字
<!--ja-->
## 最小の名前
<!--/-->

<!--en-->
A name is least when no earlier name denotes the same set. In `LeastNameAt`{.Agda} a competitor is described by three universally quantified data: the code, the arity numeral and the parameter graph of a name. To instantiate this clause at a particular competitor `t'`{.Agda}, we need these three data as elements of `S`{.Agda}, and the first is `codeEl`{.Agda}. The code of `t`{.Agda} belongs to the limit stage `LsetS ω ω-ord`{.Agda}, which is constructible, so `isL-trans`{.Agda} makes the code constructible.
<!--zh-->
一个名字是最小的，当且仅当没有更靠前的名字指称同一个集合。在 `LeastNameAt`{.Agda} 中，一个竞争者由三项被全称量化的数据描述：名字的码、元数数码和参数图。要在某个具体的竞争者 `t'`{.Agda} 处实例化这个子句，我们需要把这三项数据作为 `S`{.Agda} 的元素，第一项是 `codeEl`{.Agda}。`t`{.Agda} 的码属于极限层 `LsetS ω ω-ord`{.Agda}，而它是可构造的，所以 `isL-trans`{.Agda} 使这个码可构造。
<!--ja-->
名前が最小であるとは、それより前の名前が同じ集合を指示しないことである。`LeastNameAt`{.Agda} では、競合相手が三つの全称量化されたデータ、すなわち名前の符号、アリティの数項、パラメータのグラフで記述される。この節を具体的な競合相手 `t'`{.Agda} で具体化するには、この三つのデータを `S`{.Agda} の要素として用意する必要があり、その第一が `codeEl`{.Agda} である。`t`{.Agda} の符号は極限段階 `LsetS ω ω-ord`{.Agda} に属し、それは構成可能なので、`isL-trans`{.Agda} によって符号も構成可能になる。
<!--/-->

<!--en-->
**Construction** (`codeEl`{.Agda}) `codeEl t`{.Agda} is the element of `S`{.Agda} whose underlying set is the code of `t`{.Agda}, with the proof of constructibility just described. It is sealed with `opaque`{.Agda}.
<!--zh-->
**构造** (`codeEl`{.Agda}) `codeEl t`{.Agda} 是 `S`{.Agda} 的元素，其[底层]{.gloss}集合是 `t`{.Agda} 的码，并配有刚才所述的可构造性证明。它用 `opaque`{.Agda} 封存。
<!--ja-->
**構成** (`codeEl`{.Agda}) `codeEl t`{.Agda} は、基礎集合が `t`{.Agda} の符号である `S`{.Agda} の要素で、いま述べた構成可能性の証明をもつ。これは `opaque`{.Agda} で封じられる。
<!--/-->

```agda
  opaque
    codeEl : Name → S
    codeEl t = (codeOf t) .fst
             , isL-trans ((codeOf t) .snd) ((LsetS ω ω-ord) .snd)
```

<!--en-->
**Lemma** (`codeEl-fst`{.Agda}) The underlying set of `codeEl t`{.Agda} is the code of `t`{.Agda}, by `refl`{.Agda}. The proof of constructibility in the second component does not change the code. This is the only fact about `codeEl`{.Agda} that satisfaction arguments need.
<!--zh-->
**引理** (`codeEl-fst`{.Agda}) `codeEl t`{.Agda} 的[底层]{.gloss}集合是 `t`{.Agda} 的码，由 `refl`{.Agda} 成立。第二分量中的可构造性证明并不改变这个码。满足关系的论证只需要关于 `codeEl`{.Agda} 的这一条事实。
<!--ja-->
**補題** (`codeEl-fst`{.Agda}) `codeEl t`{.Agda} の基礎集合は `t`{.Agda} の符号であり、`refl`{.Agda} で成り立つ。第二成分の構成可能性の証明は符号を変えない。充足の議論が `codeEl`{.Agda} について必要とするのはこの事実だけである。
<!--/-->

```agda
    codeEl-fst : (t : Name) → (codeEl t) .fst ≡ (codeOf t) .fst
    codeEl-fst t = refl
```

<!--en-->
**Construction** (`envEl`{.Agda}) The parameters of `t`{.Agda} are represented by a third element. The family `λ i → lookup i (params t)`{.Agda} selects the member of `A`{.Agda} at each of the `arity t`{.Agda} positions, and `envS Aʟ`{.Agda} turns it into its coded environment graph. So `envEl t`{.Agda} has the form that the graph position of `NameAt`{.Agda} expects.
<!--zh-->
**构造** (`envEl`{.Agda}) `t`{.Agda} 的参数由第三个元素表示。族 `λ i → lookup i (params t)`{.Agda} 在 `arity t`{.Agda} 个位置的每一处选出 `A`{.Agda} 的元素，`envS Aʟ`{.Agda} 把它变成编码后的环境图。于是 `envEl t`{.Agda} 具有 `NameAt`{.Agda} 的图位置所期待的形式。
<!--ja-->
**構成** (`envEl`{.Agda}) `t`{.Agda} のパラメータは第三の要素で表される。族 `λ i → lookup i (params t)`{.Agda} が `arity t`{.Agda} 個の位置のそれぞれで `A`{.Agda} の要素を選び、`envS Aʟ`{.Agda} がそれを符号化された環境のグラフにする。こうして `envEl t`{.Agda} は、`NameAt`{.Agda} のグラフの位置が期待する形をもつ。
<!--/-->

```agda
    envEl : Name → S
    envEl t = envS Aʟ (λ i → lookup i (params t))
```

<!--en-->
**Lemma** (`envEl-fst`{.Agda}) The underlying set of `envEl t`{.Agda} is the graph `env (pfam t)`{.Agda}, by `refl`{.Agda}, because `pfam t`{.Agda} is the family obtained by looking up the entries of `params t`{.Agda}. Together with `codeEl-fst`{.Agda} and `numAt-fst`{.Agda}, this gives the three position equations used to insert a concrete name into the universal clause.
<!--zh-->
**引理** (`envEl-fst`{.Agda}) `envEl t`{.Agda} 的[底层]{.gloss}集合是图 `env (pfam t)`{.Agda}，由 `refl`{.Agda} 成立，因为 `pfam t`{.Agda} 正是逐项查 `params t`{.Agda} 所得的族。它与 `codeEl-fst`{.Agda}、`numAt-fst`{.Agda} 一起，给出把具体名字代入全称子句所用的三个位置等式。
<!--ja-->
**補題** (`envEl-fst`{.Agda}) `envEl t`{.Agda} の基礎集合はグラフ `env (pfam t)`{.Agda} であり、`refl`{.Agda} で成り立つ。`pfam t`{.Agda} が `params t`{.Agda} の成分を参照して得られる族だからである。これと `codeEl-fst`{.Agda}、`numAt-fst`{.Agda} は合わせて、具体的な名前を全称の節に代入するときに使う三つの位置の等式を与える。
<!--/-->

```agda
    envEl-fst : (t : Name) → (envEl t) .fst ≡ env (pfam t)
    envEl-fst t = refl
```

<!--en-->
Two strict well-orders enter the comparison of names, and we name their relations. The relation `_≺ˡ_`{.Agda} is the order `limitOrder`{.Agda} on the codes of formulas, and `_≺ₚ_`{.Agda} is the given order `w`{.Agda} on the parameters from the carrier. In `_≺ₙ_`{.Agda} codes are compared first, arities second and parameter vectors third. Only the first and third keys need a relation in the object language, because the arity comparison is expressed by membership of numerals.
<!--zh-->
名字的比较用到两个严格良序，我们给它们的关系命名。关系 `_≺ˡ_`{.Agda} 是公式码上的序 `limitOrder`{.Agda}，`_≺ₚ_`{.Agda} 是载体中参数上给定的序 `w`{.Agda}。在 `_≺ₙ_`{.Agda} 中，先比较码，再比较元数，最后比较参数向量。对象语言里只有第一个和第三个键需要关系，因为元数的比较可以用数码的成员关系表达。
<!--ja-->
名前の比較には二つの狭義整列順序が現れるので、それらの関係に名前を付ける。関係 `_≺ˡ_`{.Agda} は論理式の符号の上の順序 `limitOrder`{.Agda} であり、`_≺ₚ_`{.Agda} は台から取ったパラメータの上に与えられた順序 `w`{.Agda} である。`_≺ₙ_`{.Agda} では、符号、アリティ、パラメータのベクトルの順に比較される。対象言語で関係が必要なのは第一と第三の鍵だけである。アリティの比較は数項の所属で表せるからである。
<!--/-->

```agda
  open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )
  open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )
```

<!--en-->
The object language cannot mention an order directly. It represents the two relations by sets `Rs`{.Agda} and `Ps`{.Agda} of ordered pairs, and the module `Least`{.Agda} takes them together with four representation laws. For limits `u`{.Agda} and `v`{.Agda}, `Rrep`{.Agda} reads membership of their pair in `Rs`{.Agda} as `u ≺ˡ v`{.Agda}, and `Rfill`{.Agda} proves that membership from the comparison. The laws `Prep`{.Agda} and `Pfill`{.Agda} give the two directions for members of `⟪ A ⟫`{.Agda} and `Ps`{.Agda}. These four laws are hypotheses of the adequacy results below.
<!--zh-->
对象语言不能直接提及一个序。它用有序对的集合 `Rs`{.Agda} 与 `Ps`{.Agda} 来表示这两个关系，模块 `Least`{.Agda} 把它们连同四条表示定律作为参数。对极限 `u`{.Agda} 与 `v`{.Agda}，`Rrep`{.Agda} 把它们的对属于 `Rs`{.Agda} 读作 `u ≺ˡ v`{.Agda}，`Rfill`{.Agda} 则由比较证明该成员关系。定律 `Prep`{.Agda} 与 `Pfill`{.Agda} 对 `⟪ A ⟫`{.Agda} 的元素和 `Ps`{.Agda} 给出两个方向。这四条定律是下面各充分性结果的假设。
<!--ja-->
対象言語は順序を直接には扱えない。二つの関係は順序対の集合 `Rs`{.Agda} と `Ps`{.Agda} で表され、モジュール `Least`{.Agda} はそれらを四つの表現の法則とともに引数にとる。極限 `u`{.Agda}、`v`{.Agda} について、`Rrep`{.Agda} は二つの対が `Rs`{.Agda} に属することを `u ≺ˡ v`{.Agda} と読み、`Rfill`{.Agda} は比較からその所属を証明する。法則 `Prep`{.Agda} と `Pfill`{.Agda} は、`⟪ A ⟫`{.Agda} の要素と `Ps`{.Agda} について二つの向きを与える。この四つの法則が、以下の妥当性の結果の仮定である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Least (Rs Ps : S)
               (Rrep : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ Rs .fst → u ≺ˡ v)
               (Rfill : (u v : Limit) → u ≺ˡ v → pr (u .fst) (v .fst) ∈ᵗ Rs .fst)
               (Prep : (u v : ⟪ A ⟫) → pr (ix u) (ix v) ∈ᵗ Ps .fst → u ≺ₚ v)
               (Pfill : (u v : ⟪ A ⟫) → u ≺ₚ v → pr (ix u) (ix v) ∈ᵗ Ps .fst)
               where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `K`{.Agda} specialises the three-key comparison `Keys`{.Agda} to these sets and laws. Its `K.order-in`{.Agda} turns a proof of the meta-language comparison `t₁ ≺ₙ t₂`{.Agda} into satisfaction of `≺At`{.Agda}, and its `K.order-out`{.Agda} recovers the comparison from satisfaction, as a sheaf existential. The arguments below supply the code, numeral and graph equations of the names that are compared.
<!--zh-->
模块 `K`{.Agda} 把按三个键比较的 `Keys`{.Agda} 特化到这些集合与定律上。它的 `K.order-in`{.Agda} 把元语言比较 `t₁ ≺ₙ t₂`{.Agda} 的证明变成 `≺At`{.Agda} 的满足关系，`K.order-out`{.Agda} 则从满足关系恢复这个比较，结果是层化存在量化。下面的论证为被比较的名字提供码、数码与图的等式。
<!--ja-->
モジュール `K`{.Agda} は、三つの鍵による比較 `Keys`{.Agda} をこれらの集合と法則に特殊化する。その `K.order-in`{.Agda} はメタ言語での比較 `t₁ ≺ₙ t₂`{.Agda} の証明を `≺At`{.Agda} の充足に変え、`K.order-out`{.Agda} は充足から比較を層化存在量化として復元する。以下の議論は、比較される名前の符号、数項、グラフの等式を供給する。
<!--/-->

```agda
    private module K = Keys Rs Ps Rrep Rfill Prep Pfill
```

<!--en-->
The module `Min`{.Agda} fixes the nine positions of a least-name formula: the two relations `R`{.Agda} and `P`{.Agda}, the carrier `B`{.Agda}, the code sets `C`{.Agda} and `C₀`{.Agda}, and the code, arity, graph and denotation `s`{.Agda}, `a`{.Agda}, `e`{.Agda}, `d`{.Agda}. The equations `qR`{.Agda} and `qP`{.Agda} identify the underlying sets of the relations at `R`{.Agda} and `P`{.Agda} with `Rs`{.Agda} and `Ps`{.Agda}.
<!--zh-->
模块 `Min`{.Agda} 固定最小名字公式的九个位置：两个关系 `R`{.Agda} 与 `P`{.Agda}，载体 `B`{.Agda}，码集 `C`{.Agda} 与 `C₀`{.Agda}，以及码、元数、图和指称 `s`{.Agda}、`a`{.Agda}、`e`{.Agda}、`d`{.Agda}。等式 `qR`{.Agda} 与 `qP`{.Agda} 把 `R`{.Agda} 与 `P`{.Agda} 处关系的[底层]{.gloss}集合等同于 `Rs`{.Agda} 与 `Ps`{.Agda}。
<!--ja-->
モジュール `Min`{.Agda} は、最小の名前の論理式の九つの位置を固定する。二つの関係 `R`{.Agda}、`P`{.Agda}、台 `B`{.Agda}、符号集合 `C`{.Agda}、`C₀`{.Agda}、そして符号、アリティ、グラフ、表示の `s`{.Agda}、`a`{.Agda}、`e`{.Agda}、`d`{.Agda} である。等式 `qR`{.Agda} と `qP`{.Agda} は、`R`{.Agda} と `P`{.Agda} にある関係の基礎集合を `Rs`{.Agda} と `Ps`{.Agda} と同一視する。
<!--/-->

```agda
    module Min {n : ℕ} (R P B C C₀ s a e d : Fin n) (γ : Vec S n)
               (qR : (lookup R γ) .fst ≡ Rs .fst)
               (qP : (lookup P γ) .fst ≡ Ps .fst)
```

<!--en-->
The remaining equations are those of `Named`{.Agda}. The equation `qB`{.Agda} identifies the whole carrier element, and `qC`{.Agda} and `q₀`{.Agda} identify the underlying code sets.
<!--zh-->
其余的等式与 `Named`{.Agda} 中相同：`qB`{.Agda} 等同整个载体元素，`qC`{.Agda} 与 `q₀`{.Agda} 等同[底层]{.gloss}的码集。
<!--ja-->
残りの等式は `Named`{.Agda} のものと同じである。`qB`{.Agda} は台の要素全体を、`qC`{.Agda} と `q₀`{.Agda} は符号集合の基礎集合を同一視する。
<!--/-->

```agda
               (qB : lookup B γ ≡ Aʟ)
               (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
               (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
```

<!--en-->
With the three equations fixed, the private module `N`{.Agda} supplies the fill and read principles for `NameAt`{.Agda} at exactly these positions. The least-name results can therefore separate the claim that the data form a name from the additional claim of minimality.
<!--zh-->
固定这三个等式后，私有模块 `N`{.Agda} 恰在这些位置上给出 `NameAt`{.Agda} 的填入与读取原理。于是最小名字的结论可以把「数据构成一个名字」与额外的最小性断言分开处理。
<!--ja-->
この三つの等式が定まると、非公開モジュール `N`{.Agda} は、まさにこれらの位置での `NameAt`{.Agda} の代入と読み戻しの原理を与える。そのため、最小の名前についての結果では、データが名前をなすという主張と、最小性という追加の主張を分けて扱える。
<!--/-->

```agda
      private module N = Named B C C₀ s a e d γ qB qC q₀
```

<!--en-->
**Definition** (`IsMin`{.Agda}) For a name `t`{.Agda}, `IsMin t`{.Agda} says that no earlier name denotes the set at `d`{.Agda}. Any competitor `t'`{.Agda}, together with an equation showing that the set at `d`{.Agda} is `denote t'`{.Agda} and a proof of `t' ≺ₙ t`{.Agda}, gives a contradiction. Only names of the same set compete, and earlier refers to the full order `_≺ₙ_`{.Agda}.
<!--zh-->
**定义** (`IsMin`{.Agda}) 对名字 `t`{.Agda}，`IsMin t`{.Agda} 说明没有更靠前的名字指称 `d`{.Agda} 处的集合。任一竞争者 `t'`{.Agda}，连同「`d`{.Agda} 处的集合是 `denote t'`{.Agda}」的等式和 `t' ≺ₙ t`{.Agda} 的证明，都导出矛盾。只有指称同一集合的名字才相互竞争，「更靠前」指的是完整的序 `_≺ₙ_`{.Agda}。
<!--ja-->
**定義** (`IsMin`{.Agda}) 名前 `t`{.Agda} について、`IsMin t`{.Agda} は、`d`{.Agda} の集合を指示するそれより前の名前がないことを述べる。任意の競合相手 `t'`{.Agda} が、`d`{.Agda} の集合が `denote t'`{.Agda} であるという等式と `t' ≺ₙ t`{.Agda} の証明をもてば、矛盾が導かれる。競合するのは同じ集合を指示する名前だけで、「前」は完全な順序 `_≺ₙ_`{.Agda} を指す。
<!--/-->

```agda
      IsMin : Name → Type (ℓ-suc ℓ)
      IsMin t = (t' : Name) → (lookup d γ) .fst ≡ denote t'
              → t' ≺ₙ t → ⊥₀
```

<!--en-->
**Definition** (`Least`{.Agda}) `Least t`{.Agda} pairs `N.Data t`{.Agda} with `IsMin t`{.Agda}: the four equations that identify the positions with the data of `t`{.Agda}, and the exclusion of every smaller name of the same set. These are the two conjuncts of `LeastNameAt`{.Agda}, naming and universal minimality.
<!--zh-->
**定义** (`Least`{.Agda}) `Least t`{.Agda} 把 `N.Data t`{.Agda} 与 `IsMin t`{.Agda} 配成一对：前者是把各位置等同于 `t`{.Agda} 的数据的四个等式，后者是排除同一集合的每个更小的名字。这对应 `LeastNameAt`{.Agda} 的两个合取项：命名与全称的最小性。
<!--ja-->
**定義** (`Least`{.Agda}) `Least t`{.Agda} は `N.Data t`{.Agda} と `IsMin t`{.Agda} の対である。前者は各位置を `t`{.Agda} のデータと同一視する四つの等式、後者は同じ集合を指示するより小さい名前をすべて排除することである。これは `LeastNameAt`{.Agda} の二つの連言肢、命名と全称の最小性に対応する。
<!--/-->

```agda
      Least : Name → Type (ℓ-suc ℓ)
      Least t = N.Data t × IsMin t
```

<!--en-->
**Theorem** (`LeastAt-fill`{.Agda}) If `t`{.Agda} is a least name at the positions, then `LeastNameAt R P B C C₀ s a e d`{.Agda} is satisfied.
<!--zh-->
**定理** (`LeastAt-fill`{.Agda}) 若 `t`{.Agda} 是这些位置上的最小名字，则 `LeastNameAt R P B C C₀ s a e d`{.Agda} 得到满足。
<!--ja-->
**定理** (`LeastAt-fill`{.Agda}) `t`{.Agda} が各位置での最小の名前ならば、`LeastNameAt R P B C C₀ s a e d`{.Agda} は充足される。
<!--/-->

```agda
      LeastAt-fill : (t : Name) → Least t
                   → ⟨ γ ⊨ LeastNameAt R P B C C₀ s a e d ⟩♯
```

<!--en-->
**Proof** The first conjunct is `N.NameAt-fill`{.Agda} for `t`{.Agda} and its data `dt`{.Agda}. The second is a function that implements the three nested universal quantifiers. For arbitrary `s'`{.Agda}, `a'`{.Agda} and `e'`{.Agda}, it assumes that they describe a competitor of the same denotation and that this competitor precedes the current name, and it must derive a contradiction.
<!--zh-->
**证明** 第一个合取项是 `t`{.Agda} 及其数据 `dt`{.Agda} 的 `N.NameAt-fill`{.Agda}。第二个是实现三重嵌套全称量化的函数：对任意的 `s'`{.Agda}、`a'`{.Agda} 与 `e'`{.Agda}，它假设这三者描述一个同指称的竞争者，且该竞争者先于当前名字，然后必须导出矛盾。
<!--ja-->
**証明** 第一の連言肢は、`t`{.Agda} とそのデータ `dt`{.Agda} についての `N.NameAt-fill`{.Agda} である。第二は、三重の全称量化を実現する関数である。任意の `s'`{.Agda}、`a'`{.Agda}、`e'`{.Agda} について、それらが同じ表示をもつ競合相手を記述し、その競合相手が現在の名前に先行すると仮定し、矛盾を導かなければならない。
<!--/-->

```agda
      LeastAt-fill t (dt , mt) = N.NameAt-fill t dt , univ
        where
```

<!--en-->
After the three data of the competitor are added, the environment is `e' ∷ a' ∷ s' ∷ γ`{.Agda}. Their positions are zero, one and two, and every old position is shifted by `sh3`{.Agda}. The first premise is satisfaction of `NameAt`{.Agda} for the competitor, with the shared denotation `sh3 d`{.Agda}.
<!--zh-->
加入竞争者的三项数据之后，环境为 `e' ∷ a' ∷ s' ∷ γ`{.Agda}。它们的位置是 0、1、2，每个旧位置都按 `sh3`{.Agda} 位移。第一个前提是竞争者对 `NameAt`{.Agda} 的满足关系，其指称是共享的 `sh3 d`{.Agda}。
<!--ja-->
競合相手の三つのデータが加わった後の環境は `e' ∷ a' ∷ s' ∷ γ`{.Agda} である。それらの位置は 0、1、2 で、古い位置はすべて `sh3`{.Agda} でずらされる。第一の前提は、共有された表示 `sh3 d`{.Agda} をもつ競合相手についての `NameAt`{.Agda} の充足である。
<!--/-->

```agda
        univ : (s' a' e' : S)
             → ⟨ (e' ∷ a' ∷ s' ∷ γ) ⊨ NameAt (sh3 B) (sh3 C) (sh3 C₀)
                   (suc (suc zero)) (suc zero) zero (sh3 d) ⟩♯
```

<!--en-->
The second premise is satisfaction of `≺At`{.Agda} from the competitor to the shifted current triple. The result is the lifted empty type. The negation of the logic of null propositions is a function into `Lift`{.Agda} `⊥₀`{.Agda} at the level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
第二个前提是 `≺At`{.Agda} 从竞争者到位移后的当前三元组的满足关系。结果是被抬升的空类型：零化命题的逻辑中的否定，是取值于等级 `ℓ-suc ℓ`{.Agda} 上 `Lift`{.Agda} `⊥₀`{.Agda} 的函数。
<!--ja-->
第二の前提は、競合相手からずらされた現在の三つ組への `≺At`{.Agda} の充足である。結果は持ち上げられた空型である。零化命題の論理の否定は、レベル `ℓ-suc ℓ`{.Agda} での `Lift`{.Agda} `⊥₀`{.Agda} への関数だからである。
<!--/-->

```agda
             → ⟨ (e' ∷ a' ∷ s' ∷ γ) ⊨ ≺At (sh3 R) (sh3 P)
                   (suc (suc zero)) (suc zero) zero (sh3 s) (sh3 a) (sh3 e) ⟩♯
             → Lift {j = ℓ-suc ℓ} ⊥₀
```

<!--en-->
The proof first reads the competitor's naming with `Named.NameAt-read`{.Agda}. This gives a sheaf existential of a name `t'`{.Agda} with its four equations. The goal is a contradiction, which is a null proposition, so `absurd♯`{.Agda} eliminates the existential and no competitor is selected.
<!--zh-->
证明先用 `Named.NameAt-read`{.Agda} 读取竞争者的命名，得到一个名字 `t'`{.Agda} 连同其四个等式的层化存在量化。目标是矛盾，它是零化命题，所以 `absurd♯`{.Agda} 消去这个存在量化，而不会选出任何竞争者。
<!--ja-->
証明はまず `Named.NameAt-read`{.Agda} で競合相手の命名を読む。これは名前 `t'`{.Agda} とその四つの等式の層化存在量化を与える。ゴールは矛盾であり、零化命題なので、`absurd♯`{.Agda} がその存在量化を除去し、競合相手は選ばれない。
<!--/-->

```agda
        univ s' a' e' hn hlt = lift (absurd♯ step
          (Named.NameAt-read (sh3 B) (sh3 C) (sh3 C₀) (suc (suc zero))
             (suc zero) zero (sh3 d) (e' ∷ a' ∷ s' ∷ γ) qB qC q₀ hn))
          where
```

<!--en-->
In the remaining case the recovered competitor `t'`{.Agda} comes with the equations `qs'`{.Agda}, `qa'`{.Agda}, `qe'`{.Agda} and `qd'`{.Agda}, and we must reach the empty type.
<!--zh-->
在剩下的情形中，恢复出的竞争者 `t'`{.Agda} 带着等式 `qs'`{.Agda}、`qa'`{.Agda}、`qe'`{.Agda} 与 `qd'`{.Agda}，我们必须由此得到空类型。
<!--ja-->
残る場合では、復元された競合相手 `t'`{.Agda} が等式 `qs'`{.Agda}、`qa'`{.Agda}、`qe'`{.Agda}、`qd'`{.Agda} とともに与えられ、そこから空型に到達しなければならない。
<!--/-->

```agda
          step : Σ[ t' ∶ Name ] Named.Data (sh3 B) (sh3 C) (sh3 C₀)
                   (suc (suc zero)) (suc zero) zero (sh3 d)
                   (e' ∷ a' ∷ s' ∷ γ) qB qC q₀ t'
               → ⊥₀
```

<!--en-->
The last equation `qd'`{.Agda} says that the shared denotation is `denote t'`{.Agda}, so `mt t' qd'`{.Agda} refutes any proof of `t' ≺ₙ t`{.Agda}. That comparison is available only as a sheaf existential, and the target is again the empty type, so `absurd♯`{.Agda} is used once more.
<!--zh-->
最后一个等式 `qd'`{.Agda} 说明共享的指称是 `denote t'`{.Agda}，所以 `mt t' qd'`{.Agda} 驳倒 `t' ≺ₙ t`{.Agda} 的任何证明。这个比较只以层化存在量化的形式出现，目标又是空类型，所以再次使用 `absurd♯`{.Agda}。
<!--ja-->
最後の等式 `qd'`{.Agda} は、共有された表示が `denote t'`{.Agda} であることを述べるので、`mt t' qd'`{.Agda} は `t' ≺ₙ t`{.Agda} のあらゆる証明を反駁する。その比較は層化存在量化としてしか得られず、行き先はまた空型なので、もう一度 `absurd♯`{.Agda} を用いる。
<!--/-->

```agda
          step (t' , (qs' , (qa' , (qe' , qd')))) =
            absurd♯ (mt t' qd')
```

<!--en-->
The call `K.order-out`{.Agda} supplies this comparison. It uses the relation equations `qR`{.Agda} and `qP`{.Agda}, the code, numeral and graph equations of the recovered competitor, the corresponding equations for the current name from `dt`{.Agda}, and the assumed satisfaction `hlt`{.Agda}.
<!--zh-->
调用 `K.order-out`{.Agda} 提供这个比较。它用到关系等式 `qR`{.Agda} 与 `qP`{.Agda}、恢复出的竞争者的码、数码和图的等式、来自 `dt`{.Agda} 的当前名字的对应等式，以及所假设的满足关系 `hlt`{.Agda}。
<!--ja-->
呼び出し `K.order-out`{.Agda} がこの比較を供給する。それは、関係の等式 `qR`{.Agda} と `qP`{.Agda}、復元された競合相手の符号、数項、グラフの等式、`dt`{.Agda} から得られる現在の名前の対応する等式、そして仮定された充足 `hlt`{.Agda} を用いる。
<!--/-->

```agda
              (K.order-out (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
                 (sh3 s) (sh3 a) (sh3 e) (e' ∷ a' ∷ s' ∷ γ) t' t
                 qR qP qs' (dt .fst) qa' (dt .snd .fst)
                 qe' (dt .snd .snd .fst) hlt)
```

<!--en-->
**Theorem** (`LeastAt-read`{.Agda}) If `LeastNameAt R P B C C₀ s a e d`{.Agda} is satisfied, then a least name exists as a sheaf existential: the result has type `∥ Σ[ t ∶ Name ] Least t ∥♯[ ℓ ]`{.Agda}.
<!--zh-->
**定理** (`LeastAt-read`{.Agda}) 若 `LeastNameAt R P B C C₀ s a e d`{.Agda} 得到满足，则存在一个最小名字，存在性以层化存在量化的形式给出：结果的类型是 `∥ Σ[ t ∶ Name ] Least t ∥♯[ ℓ ]`{.Agda}。
<!--ja-->
**定理** (`LeastAt-read`{.Agda}) `LeastNameAt R P B C C₀ s a e d`{.Agda} が充足されるならば、最小の名前が層化存在量化として存在する。結果の型は `∥ Σ[ t ∶ Name ] Least t ∥♯[ ℓ ]`{.Agda} である。
<!--/-->

```agda
      LeastAt-read : ⟨ γ ⊨ LeastNameAt R P B C C₀ s a e d ⟩♯
                   → ∥ Σ[ t ∶ Name ] Least t ∥♯[ ℓ ]
```

<!--en-->
**Proof** Satisfaction splits into the naming evidence `hn`{.Agda} and the universal clause `hu`{.Agda}. Reading `hn`{.Agda} with `N.NameAt-read`{.Agda} gives a sheaf existential of a name `t`{.Agda} with its data. The map keeps this outer sheaf existential and, for each recovered `t`{.Agda}, adds a proof of `IsMin t`{.Agda}. Consequently `LeastAt-read`{.Agda} proves only the existence of a least name, as a sheaf existential.
<!--zh-->
**证明** 满足关系拆成命名的证据 `hn`{.Agda} 与全称子句 `hu`{.Agda}。用 `N.NameAt-read`{.Agda} 读取 `hn`{.Agda}，得到名字 `t`{.Agda} 连同其数据的层化存在量化。映射保留外面这一重层化存在量化，并对每个恢复出的 `t`{.Agda} 补上 `IsMin t`{.Agda} 的证明。因此 `LeastAt-read`{.Agda} 证明的只是最小名字的存在，而且是层化存在量化意义下的存在。
<!--ja-->
**証明** 充足は、命名の証拠 `hn`{.Agda} と全称の節 `hu`{.Agda} に分かれる。`hn`{.Agda} を `N.NameAt-read`{.Agda} で読むと、名前 `t`{.Agda} とそのデータの層化存在量化が得られる。写像はこの外側の層化存在量化を保ち、復元された各 `t`{.Agda} に `IsMin t`{.Agda} の証明を加える。したがって `LeastAt-read`{.Agda} が証明するのは、最小の名前の存在だけであり、それも層化存在量化としてである。
<!--/-->

```agda
      LeastAt-read (hn , hu) = map♯ step (N.NameAt-read hn)
        where
```

<!--en-->
For a recovered name `t`{.Agda} with data `dt`{.Agda}, we return `t`{.Agda} together with the pair of `dt`{.Agda} and a proof `mt`{.Agda} of minimality.
<!--zh-->
对恢复出的名字 `t`{.Agda} 及其数据 `dt`{.Agda}，我们返回 `t`{.Agda}，连同由 `dt`{.Agda} 与最小性证明 `mt`{.Agda} 所成的对。
<!--ja-->
復元された名前 `t`{.Agda} とそのデータ `dt`{.Agda} について、`t`{.Agda} を、`dt`{.Agda} と最小性の証明 `mt`{.Agda} の対とともに返す。
<!--/-->

```agda
        step : Σ[ t ∶ Name ] N.Data t → Σ[ t ∶ Name ] Least t
        step (t , dt) = t , (dt , mt)
          where
```

<!--en-->
To prove `IsMin t`{.Agda}, fix a competitor `t'`{.Agda}, an equation `qd'`{.Agda} saying that it denotes the set at `d`{.Agda}, and a comparison `lt : t' ≺ₙ t`{.Agda}. The universal clause `hu`{.Agda} is instantiated with `codeEl t'`{.Agda}, `numAt (arity t')`{.Agda} and `envEl t'`{.Agda}. Its result is a lifted contradiction, which `lower`{.Agda} returns to the empty type.
<!--zh-->
要证明 `IsMin t`{.Agda}，固定一个竞争者 `t'`{.Agda}、一个说明它指称 `d`{.Agda} 处集合的等式 `qd'`{.Agda}，以及比较 `lt : t' ≺ₙ t`{.Agda}。全称子句 `hu`{.Agda} 用 `codeEl t'`{.Agda}、`numAt (arity t')`{.Agda} 与 `envEl t'`{.Agda} 实例化。它的结果是被抬升的矛盾，由 `lower`{.Agda} 带回空类型。
<!--ja-->
`IsMin t`{.Agda} を証明するために、競合相手 `t'`{.Agda}、それが `d`{.Agda} の集合を指示することを述べる等式 `qd'`{.Agda}、比較 `lt : t' ≺ₙ t`{.Agda} を固定する。全称の節 `hu`{.Agda} は `codeEl t'`{.Agda}、`numAt (arity t')`{.Agda}、`envEl t'`{.Agda} で具体化される。その結果は持ち上げられた矛盾であり、`lower`{.Agda} が空型へ戻す。
<!--/-->

```agda
          mt : IsMin t
          mt t' qd' lt = lower (hu (codeEl t') (numAt (arity t')) (envEl t')
```

<!--en-->
The first premise of `hu`{.Agda} is built by `Named.NameAt-fill`{.Agda}. The equations `codeEl-fst`{.Agda}, `numAt-fst`{.Agda} and `envEl-fst`{.Agda} identify the three data positions of the competitor, and `qd'`{.Agda} identifies the shared denotation.
<!--zh-->
`hu`{.Agda} 的第一个前提由 `Named.NameAt-fill`{.Agda} 构造。等式 `codeEl-fst`{.Agda}、`numAt-fst`{.Agda} 与 `envEl-fst`{.Agda} 识别竞争者的三个数据位置，`qd'`{.Agda} 识别共享的指称。
<!--ja-->
`hu`{.Agda} の第一の前提は `Named.NameAt-fill`{.Agda} で作られる。等式 `codeEl-fst`{.Agda}、`numAt-fst`{.Agda}、`envEl-fst`{.Agda} が競合相手の三つのデータの位置を同定し、`qd'`{.Agda} が共有された表示を同定する。
<!--/-->

```agda
            (Named.NameAt-fill (sh3 B) (sh3 C) (sh3 C₀) (suc (suc zero))
               (suc zero) zero (sh3 d)
               (envEl t' ∷ numAt (arity t') ∷ codeEl t' ∷ γ) qB qC q₀ t'
               (codeEl-fst t' , (numAt-fst (arity t')
                              , (envEl-fst t' , qd'))))
```

<!--en-->
The second premise is `K.order-in`{.Agda} applied to `lt`{.Agda}. It also receives the three equations of the current name from `dt`{.Agda} and the relation equations `qR`{.Agda} and `qP`{.Agda}, and it proves the comparison formula in the extended environment that `hu`{.Agda} expects.
<!--zh-->
第二个前提是作用于 `lt`{.Agda} 的 `K.order-in`{.Agda}。它还接收来自 `dt`{.Agda} 的当前名字的三个等式和关系等式 `qR`{.Agda}、`qP`{.Agda}，在 `hu`{.Agda} 所期待的扩张环境中证明比较公式。
<!--ja-->
第二の前提は `lt`{.Agda} に適用した `K.order-in`{.Agda} である。それは `dt`{.Agda} から得られる現在の名前の三つの等式と関係の等式 `qR`{.Agda}、`qP`{.Agda} も受け取り、`hu`{.Agda} が期待する拡張された環境で比較の論理式を証明する。
<!--/-->

```agda
            (K.order-in (sh3 R) (sh3 P) (suc (suc zero)) (suc zero) zero
               (sh3 s) (sh3 a) (sh3 e)
               (envEl t' ∷ numAt (arity t') ∷ codeEl t' ∷ γ) t' t
               qR qP (codeEl-fst t') (dt .fst) (numAt-fst (arity t'))
               (dt .snd .fst) (envEl-fst t') (dt .snd .snd .fst) lt))
```

<!--en-->
## One step
<!--zh-->
## 一步比较
<!--ja-->
## 一回の比較の段階
<!--/-->

<!--en-->
A step compares the least names of two sets. The module `Step`{.Agda} keeps the relations, the carrier and the code sets of `Min`{.Agda}, and adds two positions `x`{.Agda} and `y`{.Agda} for the sets to be compared. The equations `qR`{.Agda} and `qP`{.Agda} interpret the two relation positions.
<!--zh-->
一步比较比较的是两个集合的最小名字。模块 `Step`{.Agda} 沿用 `Min`{.Agda} 的关系、载体与码集，并为被比较的两个集合添加位置 `x`{.Agda} 与 `y`{.Agda}。等式 `qR`{.Agda} 与 `qP`{.Agda} 解释两个关系位置。
<!--ja-->
一回の比較の段階は、二つの集合の最小の名前を比べる。モジュール `Step`{.Agda} は `Min`{.Agda} の関係、台、符号集合を引き継ぎ、比較される集合のための位置 `x`{.Agda} と `y`{.Agda} を加える。等式 `qR`{.Agda} と `qP`{.Agda} は二つの関係の位置を解釈する。
<!--/-->

```agda
    module Step {n : ℕ} (R P B C C₀ x y : Fin n) (γ : Vec S n)
                (qR : (lookup R γ) .fst ≡ Rs .fst)
                (qP : (lookup P γ) .fst ≡ Ps .fst)
```

<!--en-->
The remaining three equations have the same roles as in `Min`{.Agda}: `qB`{.Agda} identifies the carrier as a whole element, and `qC`{.Agda} and `q₀`{.Agda} identify the two code sets.
<!--zh-->
其余三个等式的作用与 `Min`{.Agda} 中相同：`qB`{.Agda} 把载体作为整个元素加以等同，`qC`{.Agda} 与 `q₀`{.Agda} 等同两个码集。
<!--ja-->
残りの三つの等式の役割は `Min`{.Agda} と同じである。`qB`{.Agda} は台を要素全体として同一視し、`qC`{.Agda} と `q₀`{.Agda} は二つの符号集合を同一視する。
<!--/-->

```agda
                (qB : lookup B γ ≡ Aʟ)
                (qC : (lookup C γ) .fst ≡ (AllCodes Aʟ) .fst)
                (q₀ : (lookup C₀ γ) .fst ≡ (AllCodes ∅ʟ) .fst) where
```

<!--en-->
**Definition** (`LeastOf`{.Agda}) `LeastOf i t`{.Agda} is the meta-language property needed at each endpoint of a step. The set at the position `i`{.Agda} is `denote t`{.Agda}, and no name `t'`{.Agda} of the same set precedes `t`{.Agda}. It says that `t`{.Agda} is a least name of the set at `i`{.Agda}, and it does not contain a satisfaction proof.
<!--zh-->
**定义** (`LeastOf`{.Agda}) `LeastOf i t`{.Agda} 是一步比较的每个端点所需要的元语言性质：位置 `i`{.Agda} 处的集合是 `denote t`{.Agda}，并且指称同一集合的名字 `t'`{.Agda} 都不先于 `t`{.Agda}。它说明 `t`{.Agda} 是 `i`{.Agda} 处集合的最小名字，不含任何满足关系的证明。
<!--ja-->
**定義** (`LeastOf`{.Agda}) `LeastOf i t`{.Agda} は、比較の段階の各端点で必要なメタ言語の性質である。位置 `i`{.Agda} の集合は `denote t`{.Agda} であり、同じ集合を指示する名前 `t'`{.Agda} で `t`{.Agda} に先行するものはない。これは `t`{.Agda} が `i`{.Agda} の集合の最小の名前であることを述べ、充足の証明は含まない。
<!--/-->

```agda
      LeastOf : Fin n → Name → Type (ℓ-suc ℓ)
      LeastOf i t = ((lookup i γ) .fst ≡ denote t)
                  × ((t' : Name) → (lookup i γ) .fst ≡ denote t'
                     → t' ≺ₙ t → ⊥₀)
```

<!--en-->
**Theorem** (`StepAt-fill`{.Agda}) If `t₁`{.Agda} is least for the set at `x`{.Agda}, `t₂`{.Agda} is least for the set at `y`{.Agda}, and `t₁ ≺ₙ t₂`{.Agda}, then `StepAt R P B C C₀ x y`{.Agda} is satisfied.
<!--zh-->
**定理** (`StepAt-fill`{.Agda}) 若 `t₁`{.Agda} 是 `x`{.Agda} 处集合的最小名字，`t₂`{.Agda} 是 `y`{.Agda} 处集合的最小名字，且 `t₁ ≺ₙ t₂`{.Agda}，则 `StepAt R P B C C₀ x y`{.Agda} 得到满足。
<!--ja-->
**定理** (`StepAt-fill`{.Agda}) `t₁`{.Agda} が `x`{.Agda} の集合の最小の名前、`t₂`{.Agda} が `y`{.Agda} の集合の最小の名前で、`t₁ ≺ₙ t₂`{.Agda} ならば、`StepAt R P B C C₀ x y`{.Agda} は充足される。
<!--/-->

```agda
      StepAt-fill : (t₁ t₂ : Name) → LeastOf x t₁ → LeastOf y t₂ → t₁ ≺ₙ t₂
                  → ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
```

<!--en-->
**Proof** The introduction `StepAt-in`{.Agda} takes the six witnesses in the order of the binders: the code, arity numeral and parameter graph of `t₁`{.Agda}, then the same three data of `t₂`{.Agda}. The body needs two least-name satisfactions and one comparison. No input is a sheaf existential, so the witnesses are given directly.
<!--zh-->
**证明** 引入函数 `StepAt-in`{.Agda} 按约束子的次序接收六个见证：`t₁`{.Agda} 的码、元数数码和参数图，然后是 `t₂`{.Agda} 的同样三项数据。主体需要两个最小名字的满足关系和一个比较的满足关系。没有任何输入是层化存在量化，所以这些见证可以直接给出。
<!--ja-->
**証明** 導入 `StepAt-in`{.Agda} は六つの証人を束縛子の順に受け取る。`t₁`{.Agda} の符号、アリティの数項、パラメータのグラフ、続いて `t₂`{.Agda} の同じ三つのデータである。本体は二つの最小の名前の充足と一つの比較の充足を必要とする。入力に層化存在量化はないので、証人は直接与えられる。
<!--/-->

```agda
      StepAt-fill t₁ t₂ l₁ l₂ lt = StepAt-in R P B C C₀ x y γ
        ( codeEl t₁ , (numAt (arity t₁) , (envEl t₁
        , ( codeEl t₂ , (numAt (arity t₂) , (envEl t₂
        , ( ln₁ , (ln₂ , cmp) )))))))
        where
```

<!--en-->
The six witnesses appear in the environment in reverse order of binding: `envEl t₂`{.Agda}, its numeral and its code, then `envEl t₁`{.Agda}, its numeral and its code, followed by `γ`{.Agda}. In this environment `s6a`{.Agda}, `a6a`{.Agda} and `e6a`{.Agda} locate the code, numeral and graph of the first name. The proof `ln₁`{.Agda} applies `Min.LeastAt-fill`{.Agda} at these positions, with the shifted set `sh6 x`{.Agda}.
<!--zh-->
六个见证在环境中按绑定的相反次序出现：先是 `envEl t₂`{.Agda}、它的数码和它的码，然后是 `envEl t₁`{.Agda}、它的数码和它的码，最后是 `γ`{.Agda}。在这个环境中，`s6a`{.Agda}、`a6a`{.Agda} 与 `e6a`{.Agda} 定位第一个名字的码、数码和图。证明 `ln₁`{.Agda} 在这些位置上应用 `Min.LeastAt-fill`{.Agda}，集合取位移后的 `sh6 x`{.Agda}。
<!--ja-->
六つの証人は、環境の中では束縛と逆の順に現れる。`envEl t₂`{.Agda}、その数項と符号、続いて `envEl t₁`{.Agda}、その数項と符号、最後に `γ`{.Agda} である。この環境では、`s6a`{.Agda}、`a6a`{.Agda}、`e6a`{.Agda} が第一の名前の符号、数項、グラフの位置を示す。証明 `ln₁`{.Agda} は、これらの位置で、ずらした集合 `sh6 x`{.Agda} について `Min.LeastAt-fill`{.Agda} を適用する。
<!--/-->

```agda
        ln₁ = Min.LeastAt-fill (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                s6a a6a e6a (sh6 x)
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ)
                qR qP qB qC q₀ t₁
```

<!--en-->
The record passed to `Min.LeastAt-fill`{.Agda} has the two expected parts. Its `Data` part consists of `codeEl-fst`{.Agda}, `numAt-fst`{.Agda}, `envEl-fst`{.Agda} and `l₁ .fst`{.Agda}, which identifies the set at `x`{.Agda} with `denote t₁`{.Agda}. Its minimality part is `l₁ .snd`{.Agda}. Thus `ln₁`{.Agda} proves that the first bound triple is a least name of the set at `x`{.Agda}.
<!--zh-->
传给 `Min.LeastAt-fill`{.Agda} 的记录有预期的两部分。`Data` 部分由 `codeEl-fst`{.Agda}、`numAt-fst`{.Agda}、`envEl-fst`{.Agda} 以及把 `x`{.Agda} 处集合等同于 `denote t₁`{.Agda} 的 `l₁ .fst`{.Agda} 组成，最小性部分是 `l₁ .snd`{.Agda}。于是 `ln₁`{.Agda} 证明第一个被绑定的三元组是 `x`{.Agda} 处集合的最小名字。
<!--ja-->
`Min.LeastAt-fill`{.Agda} に渡すレコードは、期待される二つの部分をもつ。`Data` の部分は `codeEl-fst`{.Agda}、`numAt-fst`{.Agda}、`envEl-fst`{.Agda} と、`x`{.Agda} の集合を `denote t₁`{.Agda} と同一視する `l₁ .fst`{.Agda} からなり、最小性の部分は `l₁ .snd`{.Agda} である。こうして `ln₁`{.Agda} は、最初に束縛された三つ組が `x`{.Agda} の集合の最小の名前であることを証明する。
<!--/-->

```agda
                ( (codeEl-fst t₁ , (numAt-fst (arity t₁)
                                 , (envEl-fst t₁ , l₁ .fst)))
                , l₁ .snd )
```

<!--en-->
The second least-name condition is the same construction for `t₂`{.Agda} and `l₂`{.Agda}, at the positions `s6b`{.Agda}, `a6b`{.Agda} and `e6b`{.Agda} and with the set `sh6 y`{.Agda}, in the same six-witness environment.
<!--zh-->
第二个最小名字条件是对 `t₂`{.Agda} 与 `l₂`{.Agda} 所作的同样构造，位置为 `s6b`{.Agda}、`a6b`{.Agda} 与 `e6b`{.Agda}，集合取 `sh6 y`{.Agda}，环境仍是同一个带六个见证的环境。
<!--ja-->
第二の最小の名前の条件は、`t₂`{.Agda} と `l₂`{.Agda} についての同じ構成であり、位置は `s6b`{.Agda}、`a6b`{.Agda}、`e6b`{.Agda}、集合は `sh6 y`{.Agda}、環境は同じ六つの証人をもつものである。
<!--/-->

```agda
        ln₂ = Min.LeastAt-fill (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                s6b a6b e6b (sh6 y)
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ)
                qR qP qB qC q₀ t₂
```

<!--en-->
Its record is built as before from the sealed code, numeral and graph of `t₂`{.Agda}, from `l₂ .fst`{.Agda}, which identifies the denotation with the set at `y`{.Agda}, and from `l₂ .snd`{.Agda}, which rules out every `t'`{.Agda} with the same denotation and `t' ≺ₙ t₂`{.Agda}.
<!--zh-->
它的记录与前面一样，由 `t₂`{.Agda} 的封存的码、数码和图，把指称等同于 `y`{.Agda} 处集合的 `l₂ .fst`{.Agda}，以及排除每个同指称且 `t' ≺ₙ t₂`{.Agda} 的 `t'`{.Agda} 的 `l₂ .snd`{.Agda} 构成。
<!--ja-->
そのレコードは前と同様に、`t₂`{.Agda} の封じられた符号、数項、グラフ、表示を `y`{.Agda} の集合と同一視する `l₂ .fst`{.Agda}、同じ表示をもち `t' ≺ₙ t₂`{.Agda} であるすべての `t'`{.Agda} を排除する `l₂ .snd`{.Agda} から作られる。
<!--/-->

```agda
                ( (codeEl-fst t₂ , (numAt-fst (arity t₂)
                                 , (envEl-fst t₂ , l₂ .fst)))
                , l₂ .snd )
```

<!--en-->
The comparison `cmp`{.Agda} is `K.order-in`{.Agda} at the positions of both triples in the six-witness environment, for the names `t₁`{.Agda} and `t₂`{.Agda}.
<!--zh-->
比较 `cmp`{.Agda} 是在带六个见证的环境中，对名字 `t₁`{.Agda} 与 `t₂`{.Agda}、在两个三元组所在的位置上作的 `K.order-in`{.Agda}。
<!--ja-->
比較 `cmp`{.Agda} は、六つの証人をもつ環境で、名前 `t₁`{.Agda} と `t₂`{.Agda} について、二つの三つ組の位置での `K.order-in`{.Agda} である。
<!--/-->

```agda
        cmp = K.order-in (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b
                (envEl t₂ ∷ numAt (arity t₂) ∷ codeEl t₂
                 ∷ envEl t₁ ∷ numAt (arity t₁) ∷ codeEl t₁ ∷ γ) t₁ t₂
```

<!--en-->
The comparison condition uses only the three ordering keys of each name. Its equations are `qR`{.Agda} and `qP`{.Agda} for the relations, the two code equations, the two numeral equations and the two graph equations. Denotation and leastness do not occur, because `_≺ₙ_`{.Agda} compares names by these three keys alone. The last argument `lt`{.Agda} is the comparison `t₁ ≺ₙ t₂`{.Agda} itself, so `cmp`{.Agda} is a satisfaction proof for the object-language comparison between the two triples.
<!--zh-->
比较条件只用到每个名字的三个排序键。它的等式是关系的 `qR`{.Agda} 与 `qP`{.Agda}、两个码等式、两个数码等式和两个图等式。指称与最小性不出现，因为 `_≺ₙ_`{.Agda} 只按这三个键比较名字。最后一个参数 `lt`{.Agda} 就是比较 `t₁ ≺ₙ t₂`{.Agda} 本身，所以 `cmp`{.Agda} 是两个三元组之间对象语言比较的满足关系证明。
<!--ja-->
比較の条件が使うのは、各名前の三つの順序の鍵だけである。その等式は、関係についての `qR`{.Agda} と `qP`{.Agda}、二つの符号の等式、二つの数項の等式、二つのグラフの等式である。表示と最小性は現れない。`_≺ₙ_`{.Agda} はこの三つの鍵だけで名前を比べるからである。最後の引数 `lt`{.Agda} は比較 `t₁ ≺ₙ t₂`{.Agda} そのものであり、したがって `cmp`{.Agda} は二つの三つ組の対象言語での比較の充足の証明である。
<!--/-->

```agda
                qR qP (codeEl-fst t₁) (codeEl-fst t₂)
                (numAt-fst (arity t₁)) (numAt-fst (arity t₂))
                (envEl-fst t₁) (envEl-fst t₂) lt
```

<!--en-->
**Theorem** (`StepAt-read`{.Agda}) If `StepAt R P B C C₀ x y`{.Agda} is satisfied, then names `t₁`{.Agda} and `t₂`{.Agda} exist, as a sheaf existential, such that `t₁`{.Agda} is least for the set at `x`{.Agda}, `t₂`{.Agda} is least for the set at `y`{.Agda}, and `t₁ ≺ₙ t₂`{.Agda}.
<!--zh-->
**定理** (`StepAt-read`{.Agda}) 若 `StepAt R P B C C₀ x y`{.Agda} 得到满足，则存在名字 `t₁`{.Agda} 与 `t₂`{.Agda} (存在性以层化存在量化的形式给出)，使 `t₁`{.Agda} 是 `x`{.Agda} 处集合的最小名字，`t₂`{.Agda} 是 `y`{.Agda} 处集合的最小名字，且 `t₁ ≺ₙ t₂`{.Agda}。
<!--ja-->
**定理** (`StepAt-read`{.Agda}) `StepAt R P B C C₀ x y`{.Agda} が充足されるならば、`t₁`{.Agda} が `x`{.Agda} の集合の最小の名前、`t₂`{.Agda} が `y`{.Agda} の集合の最小の名前で、`t₁ ≺ₙ t₂`{.Agda} であるような名前 `t₁`{.Agda}、`t₂`{.Agda} が層化存在量化として存在する。
<!--/-->

```agda
      StepAt-read : ⟨ γ ⊨ StepAt R P B C C₀ x y ⟩♯
                  → ∥ Σ[ t₁ ∶ Name ] Σ[ t₂ ∶ Name ]
                      (LeastOf x t₁ × (LeastOf y t₂ × (t₁ ≺ₙ t₂))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The lemma `StepAt-out`{.Agda} reads the six-fold existential as a sheaf existential of the six witnesses. The conclusion is again a sheaf existential, so `bind♯`{.Agda} opens the hypothesis and the continuation `atSix`{.Agda} works with an actual package.
<!--zh-->
**证明** 引理 `StepAt-out`{.Agda} 把六重存在量化读作六个见证的层化存在量化。结论仍是层化存在量化，所以 `bind♯`{.Agda} 打开假设，后续的 `atSix`{.Agda} 就能用一个实际的包来工作。
<!--ja-->
**証明** 補題 `StepAt-out`{.Agda} は、六重の存在量化を六つの証人の層化存在量化として読む。結論も層化存在量化なので、`bind♯`{.Agda} が仮定を開き、続く `atSix`{.Agda} は実際のパッケージを使って進められる。
<!--/-->

```agda
      StepAt-read h = bind♯ (StepAt-out R P B C C₀ x y γ h) atSix
        where
```

<!--en-->
The type `Goal`{.Agda} names the conclusion once, so that every elimination has the same target. It is a sheaf existential, hence a null proposition. This is why the outer elimination and the later ones can all be performed while the pair of names stays hidden inside one sheaf existential.
<!--zh-->
类型 `Goal`{.Agda} 把结论命名一次，使每次消去都有同一个目标。它是层化存在量化，因而是零化命题。这就是外层的消去与后面的消去都能进行、而那对名字始终隐藏在一个层化存在量化之内的原因。
<!--ja-->
型 `Goal`{.Agda} は結論に一度だけ名前を付け、すべての除去が同じ行き先をもつようにする。これは層化存在量化であり、したがって零化命題である。外側の除去も後の除去もすべて行えて、しかも名前の対が一つの層化存在量化の中に隠れたままなのは、そのためである。
<!--/-->

```agda
        Goal : Type (ℓ-suc ℓ)
        Goal = ∥ Σ[ t₁ ∶ Name ] Σ[ t₂ ∶ Name ]
                 (LeastOf x t₁ × (LeastOf y t₂ × (t₁ ≺ₙ t₂))) ∥♯[ ℓ ]
```

<!--en-->
The continuation `atSix`{.Agda} receives an ordinary package of the six witnesses and splits it into the triples `(s₁ , k₁ , p₁)`{.Agda} and `(s₂ , k₂ , p₂)`{.Agda} and the body `hb`{.Agda}.
<!--zh-->
后续的 `atSix`{.Agda} 接收六个见证的一个普通的包，把它拆成三元组 `(s₁ , k₁ , p₁)`{.Agda}、`(s₂ , k₂ , p₂)`{.Agda} 与主体 `hb`{.Agda}。
<!--ja-->
続く `atSix`{.Agda} は六つの証人の通常のパッケージを受け取り、それを三つ組 `(s₁ , k₁ , p₁)`{.Agda}、`(s₂ , k₂ , p₂)`{.Agda} と本体 `hb`{.Agda} に分ける。
<!--/-->

```agda
        atSix : StepOf R P B C C₀ x y γ → Goal
        atSix (s₁ , (k₁ , (p₁ , (s₂ , (k₂ , (p₂ , hb)))))) =
```

<!--en-->
The body is evaluated in the reversed environment `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda}. The first call of `Min.LeastAt-read`{.Agda} uses the positions `s6a`{.Agda}, `a6a`{.Agda} and `e6a`{.Agda} to read a least name of the set at `x`{.Agda} from the first conjunct `h₁`{.Agda}. Its continuation is `atFirst`{.Agda}.
<!--zh-->
主体在反转后的环境 `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda} 中求值。第一次调用 `Min.LeastAt-read`{.Agda}，用位置 `s6a`{.Agda}、`a6a`{.Agda} 与 `e6a`{.Agda}，从第一个合取项 `h₁`{.Agda} 读出 `x`{.Agda} 处集合的一个最小名字，它的后续是 `atFirst`{.Agda}。
<!--ja-->
本体は、反転した環境 `p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ`{.Agda} で評価される。最初の `Min.LeastAt-read`{.Agda} の呼び出しは、位置 `s6a`{.Agda}、`a6a`{.Agda}、`e6a`{.Agda} を使って、第一の連言肢 `h₁`{.Agda} から `x`{.Agda} の集合の最小の名前を読む。その続きが `atFirst`{.Agda} である。
<!--/-->

```agda
          bind♯
            (Min.LeastAt-read (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
               s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ h₁) atFirst
          where
```

<!--en-->
The body `hb`{.Agda} has three conjuncts, which projections name: `h₁`{.Agda}, the least-name condition for the first triple, `h₂`{.Agda}, the same for the second triple, and `hc`{.Agda}, the comparison from the first triple to the second. Only `h₁`{.Agda} is read at once. The other two are kept until both names have been recovered, because only then can `hc`{.Agda} be interpreted as a comparison of those names.
<!--zh-->
主体 `hb`{.Agda} 有三个合取项，由投影命名：`h₁`{.Agda} 是第一个三元组的最小名字条件，`h₂`{.Agda} 是第二个三元组的同样条件，`hc`{.Agda} 是从第一个三元组到第二个的比较。只有 `h₁`{.Agda} 立即被读取，另外两项保留到两个名字都已恢复，因为只有那时 `hc`{.Agda} 才能被解释为这两个名字的比较。
<!--ja-->
本体 `hb`{.Agda} は三つの連言肢をもち、射影がそれらに名前を与える。第一の三つ組についての最小の名前の条件 `h₁`{.Agda}、第二の三つ組についての同じ条件 `h₂`{.Agda}、第一の三つ組から第二への比較 `hc`{.Agda} である。すぐに読まれるのは `h₁`{.Agda} だけである。残りの二つは、両方の名前が復元されるまで保たれる。そうなって初めて `hc`{.Agda} をそれらの名前の比較として解釈できるからである。
<!--/-->

```agda
          h₁ = hb .fst
          h₂ = hb .snd .fst
          hc = hb .snd .snd
```

<!--en-->
The continuation `atSecond`{.Agda} is the last step. It accepts a name `t₁`{.Agda} together with a proof that it is least for `x`{.Agda} in the environment above.
<!--zh-->
后续的 `atSecond`{.Agda} 是最后一步。它接收一个名字 `t₁`{.Agda}，以及它在上述环境中是 `x`{.Agda} 的最小名字的证明。
<!--ja-->
続く `atSecond`{.Agda} は最後の段階である。名前 `t₁`{.Agda} と、それが上の環境で `x`{.Agda} について最小であることの証明を受け取る。
<!--/-->

```agda
          atSecond : (t₁ : Name)
                   → Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
                       s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₁
```

<!--en-->
It then accepts a name `t₂`{.Agda} with the analogous proof for `y`{.Agda}, and must produce `Goal`{.Agda}. Each record contains the four data equations together with the correctly directed minimality statement. So the continuation has enough information both to recover the two `LeastOf`{.Agda} facts and to interpret the comparison `hc`{.Agda}.
<!--zh-->
然后它接收一个名字 `t₂`{.Agda} 以及关于 `y`{.Agda} 的类似证明，并且必须产生 `Goal`{.Agda}。每条记录都包含四个数据等式以及方向正确的最小性陈述。所以这个后续既有足够的信息恢复两个 `LeastOf`{.Agda} 事实，也能解释比较 `hc`{.Agda}。
<!--ja-->
次に名前 `t₂`{.Agda} と `y`{.Agda} についての類似の証明を受け取り、`Goal`{.Agda} を作らなければならない。各レコードは四つのデータの等式と、向きの正しい最小性の主張を含む。したがってこの続きは、二つの `LeastOf`{.Agda} の事実を復元するにも、比較 `hc`{.Agda} を解釈するにも十分な情報をもつ。
<!--/-->

```agda
                   → Σ[ t₂ ∶ Name ] Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C)
                       (sh6 C₀) s6b a6b e6b (sh6 y)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₂
                   → Goal
```

<!--en-->
Only a proof `lt : t₁ ≺ₙ t₂`{.Agda} is missing. The function mapped over it keeps from each data record its denotation equation, `d₁ .snd .snd .snd`{.Agda} for the first name, and pairs it with the minimality proof `m₁`{.Agda}; the second name is treated alike. These are the two components of `LeastOf`{.Agda}. The pair of names is then inserted into `Goal`{.Agda} without leaving the sheaf existential.
<!--zh-->
只缺一个证明 `lt : t₁ ≺ₙ t₂`{.Agda}。映射在它上面的函数，从每条数据记录中取出指称等式 (第一个名字是 `d₁ .snd .snd .snd`{.Agda})，并与最小性证明 `m₁`{.Agda} 配对；第二个名字同样处理。这就是 `LeastOf`{.Agda} 的两个分量。然后这对名字被放进 `Goal`{.Agda}，而不离开层化存在量化。
<!--ja-->
欠けているのは証明 `lt : t₁ ≺ₙ t₂`{.Agda} だけである。それにわたって写される関数は、各データのレコードから表示の等式 (第一の名前では `d₁ .snd .snd .snd`{.Agda}) を取り出し、最小性の証明 `m₁`{.Agda} と組にする。第二の名前も同様に扱う。これが `LeastOf`{.Agda} の二つの成分である。名前の対は、層化存在量化から出ることなく `Goal`{.Agda} に入れられる。
<!--/-->

```agda
          atSecond t₁ (d₁ , m₁) (t₂ , (d₂ , m₂)) =
            map♯ (λ lt → t₁ , (t₂ , ( (d₁ .snd .snd .snd , m₁)
                                      , ( (d₂ .snd .snd .snd , m₂) , lt ))))
```

<!--en-->
The call `K.order-out`{.Agda} supplies that comparison. Besides `qR`{.Agda} and `qP`{.Agda}, it receives from `d₁`{.Agda} and `d₂`{.Agda} the code, numeral and graph equations of the two recovered names, and the hypothesis `hc`{.Agda}. The denotation equations are not needed for this three-key comparison. The result is only `∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]`{.Agda}, and `map♯`{.Agda} transforms each comparison inside it into the complete witness that `Goal`{.Agda} requires.
<!--zh-->
调用 `K.order-out`{.Agda} 提供这个比较。除 `qR`{.Agda} 与 `qP`{.Agda} 外，它从 `d₁`{.Agda} 与 `d₂`{.Agda} 接收两个恢复出的名字的码、数码和图的等式，以及假设 `hc`{.Agda}。这个三键比较不需要指称等式。结果只是 `∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]`{.Agda}，`map♯`{.Agda} 把其中的每个比较变成 `Goal`{.Agda} 所要求的完整见证。
<!--ja-->
呼び出し `K.order-out`{.Agda} がその比較を供給する。`qR`{.Agda} と `qP`{.Agda} のほかに、`d₁`{.Agda} と `d₂`{.Agda} から二つの復元された名前の符号、数項、グラフの等式を受け取り、さらに仮定 `hc`{.Agda} を受け取る。三つの鍵による比較なので、表示の等式は必要ない。結果は `∥ t₁ ≺ₙ t₂ ∥♯[ ℓ ]`{.Agda} にすぎず、`map♯`{.Agda} がその内側の各比較を `Goal`{.Agda} の要求する完全な証人に変える。
<!--/-->

```agda
              (K.order-out (sh6 R) (sh6 P) s6a a6a e6a s6b a6b e6b
                 (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) t₁ t₂
                 qR qP (d₁ .fst) (d₂ .fst) (d₁ .snd .fst) (d₂ .snd .fst)
                 (d₁ .snd .snd .fst) (d₂ .snd .snd .fst) hc)
```

<!--en-->
The continuation `atFirst`{.Agda} receives the name `t₁`{.Agda} that was recovered for `x`{.Agda}, together with its least-name record.
<!--zh-->
后续的 `atFirst`{.Agda} 接收为 `x`{.Agda} 恢复出的名字 `t₁`{.Agda}，以及它的最小名字记录。
<!--ja-->
続く `atFirst`{.Agda} は、`x`{.Agda} について復元された名前 `t₁`{.Agda} とその最小の名前のレコードを受け取る。
<!--/-->

```agda
          atFirst : Σ[ t₁ ∶ Name ] Min.Least (sh6 R) (sh6 P) (sh6 B) (sh6 C)
                      (sh6 C₀) s6a a6a e6a (sh6 x)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ t₁
                  → Goal
```

<!--en-->
Given the pair `(t₁ , l₁)`{.Agda}, it applies `Min.LeastAt-read`{.Agda} to `h₂`{.Agda} at the positions `s6b`{.Agda}, `a6b`{.Agda} and `e6b`{.Agda} of the second triple, and obtains the second pair only as a sheaf existential. Since the target `Goal`{.Agda} is a sheaf existential, `bind♯`{.Agda} passes the second pair to `atSecond t₁ l₁`{.Agda}. The chain of four readings, `StepAt-out`{.Agda}, the two calls of `Min.LeastAt-read`{.Agda} and `K.order-out`{.Agda}, is each a sheaf existential, and none of them selects a witness.
<!--zh-->
给定对 `(t₁ , l₁)`{.Agda}，它在第二个三元组的位置 `s6b`{.Agda}、`a6b`{.Agda}、`e6b`{.Agda} 处，对 `h₂`{.Agda} 应用 `Min.LeastAt-read`{.Agda}，得到的第二对只是层化存在量化。由于目标 `Goal`{.Agda} 是层化存在量化，`bind♯`{.Agda} 把第二对传给 `atSecond t₁ l₁`{.Agda}。四次读取的链条，即 `StepAt-out`{.Agda}、两次 `Min.LeastAt-read`{.Agda} 与 `K.order-out`{.Agda}，每一环都是层化存在量化，没有一环选出见证。
<!--ja-->
対 `(t₁ , l₁)`{.Agda} が与えられると、第二の三つ組の位置 `s6b`{.Agda}、`a6b`{.Agda}、`e6b`{.Agda} で `h₂`{.Agda} に `Min.LeastAt-read`{.Agda} を適用し、第二の対を層化存在量化としてだけ得る。行き先 `Goal`{.Agda} は層化存在量化なので、`bind♯`{.Agda} がその第二の対を `atSecond t₁ l₁`{.Agda} に渡す。四つの読み取り、すなわち `StepAt-out`{.Agda}、二回の `Min.LeastAt-read`{.Agda}、`K.order-out`{.Agda} の連鎖は、どれも層化存在量化であり、どれも証人を選ばない。
<!--/-->

```agda
          atFirst (t₁ , l₁) = bind♯
            (Min.LeastAt-read (sh6 R) (sh6 P) (sh6 B) (sh6 C) (sh6 C₀)
               s6b a6b e6b (sh6 y)
               (p₂ ∷ k₂ ∷ s₂ ∷ p₁ ∷ k₁ ∷ s₁ ∷ γ) qR qP qB qC q₀ h₂) (atSecond t₁ l₁)
```

</div>
</details>

</div>
</details>
<!--en-->
## Recap
<!--zh-->
## 回顾
<!--ja-->
## まとめ
<!--/-->

<!--en-->
This chapter proves both directions of the correspondence between the formulas and the names. In the filling direction, a concrete name satisfies `NameAt`{.Agda} by `NameAt-fill`{.Agda}, a name that is least among the names of its set satisfies `LeastNameAt`{.Agda} by `LeastAt-fill`{.Agda}, and two such least names with `t₁ ≺ₙ t₂`{.Agda} satisfy `StepAt`{.Agda} by `StepAt-fill`{.Agda}. In the reading direction, `NameAt-read`{.Agda}, `LeastAt-read`{.Agda} and `StepAt-read`{.Agda} recover the same data from satisfaction. Thus the formula comparing two least descriptions agrees with the comparison in the meta-language: codes are compared first, then arities when the codes agree, and finally parameter vectors when both earlier keys agree.
<!--zh-->
本章证明了公式与名字之间对应的两个方向。在填入方向上，具体的名字由 `NameAt-fill`{.Agda} 满足 `NameAt`{.Agda}，在其集合的名字中最小的名字由 `LeastAt-fill`{.Agda} 满足 `LeastNameAt`{.Agda}，满足 `t₁ ≺ₙ t₂`{.Agda} 的两个这样的最小名字由 `StepAt-fill`{.Agda} 满足 `StepAt`{.Agda}。在读取方向上，`NameAt-read`{.Agda}、`LeastAt-read`{.Agda} 与 `StepAt-read`{.Agda} 从满足关系恢复出同样的数据。因此，比较两个最小描述的公式与元语言中的比较一致：先比较码，码相同时比较元数，前两个键都相同时再比较参数向量。
<!--ja-->
本章は、論理式と名前の対応の二つの向きを証明した。代入の向きでは、具体的な名前は `NameAt-fill`{.Agda} によって `NameAt`{.Agda} を満たし、その集合の名前の中で最小の名前は `LeastAt-fill`{.Agda} によって `LeastNameAt`{.Agda} を満たし、`t₁ ≺ₙ t₂`{.Agda} を満たす二つの最小の名前は `StepAt-fill`{.Agda} によって `StepAt`{.Agda} を満たす。読み戻しの向きでは、`NameAt-read`{.Agda}、`LeastAt-read`{.Agda}、`StepAt-read`{.Agda} が充足から同じデータを復元する。したがって、二つの最小の記述を比べる論理式は、メタ言語での比較と一致する。まず符号が比較され、符号が等しいときはアリティが、先の二つの鍵が等しいときはパラメータのベクトルが比較される。
<!--/-->

<!--en-->
The reading theorems conclude only a sheaf existential. The parameter graph determines its vector without truncation, because its entries are unique and `S`{.Agda} is a sheaf, but a whole name, a least name or a pair of compared least names is available only as a sheaf existential. Every elimination goes into a null proposition, a membership, the empty type or another sheaf existential, and no particular name or pair of names is exported. The next chapter describes the well-order of the limit stage by formulas and realizes it as a set of the constructible universe.
<!--zh-->
读取方向的定理只得出层化存在量化。参数图决定它的向量而无需截断，因为它的条目唯一而 `S`{.Agda} 是[层]{.term-ref #sheaf}；但整个名字、最小名字或一对被比较的最小名字，都只以层化存在量化的形式出现。每次消去都进入零化命题：成员关系、空类型或另一个层化存在量化，没有导出任何具体的名字或名字对。下一章用公式描述极限层的良序，并把它实现为可构造宇宙中的一个集合。
<!--ja-->
読み戻しの定理が結論するのは層化存在量化だけである。パラメータのグラフは、その成分が一意で `S`{.Agda} が層なので、切り詰めなしにベクトルを定めるが、名前全体、最小の名前、比較された最小の名前の対は、層化存在量化としてしか得られない。除去はいつも零化命題、すなわち所属、空型、別の層化存在量化へ向かい、特定の名前や名前の対は取り出されない。次の章は、極限段階の整列順序を論理式で記述し、構成可能宇宙の集合として実現する。
<!--/-->

