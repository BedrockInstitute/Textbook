```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.Relativization where
```

<!--en-->
# Relativization
<!--zh-->
# 相对化
<!--ja-->
# 相対化
<!--/-->

```agda
open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.Syntax using
  ( con; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
```

<!--en-->

Set theory often reads a formula inside a set through its **[relativization]{.term-intro #relativization}** to that set: each quantifier is restricted to the members of that set. The chapter on absoluteness obtained such readings from a restricted structure, without changing the formula. Here we change the formula itself. Suppose that a constant `c`{.Agda} names the set. Can we bound the quantifiers of a formula by `con c`{.Agda} so that the rewritten formula, read in the whole structure, says what the original says inside the set? All its quantifiers would then be bounded, so it should be a Δ₀ formula.

We define the rewriting `relativize c`{.Agda} and construct a Δ₀ witness for its result. We then define a reading of a formula with its unbounded quantifiers restricted to the set. Finally we prove that this reading is the satisfaction of the rewritten formula.
<!--zh-->

集合论常常通过**[相对化]{.term-intro #relativization}**在一个集合内部读公式：把每个量词都限制到该集合的元素上。绝对性一章借助限制结构得到这样的读法，并不改动公式。这里我们改动公式本身。设常元 `c`{.Agda} 指称这个集合。能否用 `con c`{.Agda} 为公式的量词加界，使改写后的公式在整个结构中所说的，正是原公式在该集合内部所说的？那时它的量词全都有界，所以它应当是 Δ₀ 公式。

我们先定义改写 `relativize c`{.Agda}，并为其结果构造 Δ₀ 见证；再定义把无界量词限制到该集合上的读法，并证明这种读法就是改写后公式的满足关系。
<!--ja-->

集合論では、論理式をある集合の内部で読むとき、しばしばそれを**[相対化]{.term-intro #relativization}**する。すなわち各量化子をその集合の要素に制限する。絶対性の章では、論理式を変えずに、制限された構造からそのような読み方を得た。ここでは論理式そのものを変える。定数 `c`{.Agda} がその集合を指すとする。論理式の量化子を `con c`{.Agda} で有界にして、書き換えた論理式を構造全体で読んだとき、元の論理式がその集合の内部で述べることを述べるようにできるだろうか。そのとき量化子はすべて有界なので、書き換えた論理式は Δ₀ 論理式になるはずである。

まず書き換え `relativize c`{.Agda} を定義し、その結果の Δ₀ の証拠を構成する。次に、非有界量化子をその集合に制限して論理式を読む読み方を定義し、それが書き換えた論理式の充足関係であることを証明する。
<!--/-->

<!--en-->
## Bounding the unbounded quantifiers

Take a formula `∃̇ φ`{.Agda}. It says that some element of the whole carrier satisfies `φ`{.Agda}. To ask only for a member of the set named by `c`{.Agda}, we bound the quantifier by the term `con c`{.Agda}. This gives `∃̇∈ (con c) φ`{.Agda}, and `φ`{.Agda} is rewritten in the same way. A bounded quantifier already ranges over the members of one set, so it keeps its own bound, and only its body is rewritten. Nothing else in the formula changes.

**Definition** (`relativize`{.Agda}) For a constant `c : K`{.Agda} and a formula `φ : Formula K n`{.Agda}, define the formula `relativize c φ : Formula K n`{.Agda} by recursion on `φ`{.Agda}. An atomic formula contains no quantifier and is returned as it is.
<!--zh-->
## 为无界量词加界

取公式 `∃̇ φ`{.Agda}。它说整个载体中有某个元素满足 `φ`{.Agda}。要只问 `c`{.Agda} 所指称的集合中的元素，就用词项 `con c`{.Agda} 为这个量词加界，得到 `∃̇∈ (con c) φ`{.Agda}，再以同样的方式改写 `φ`{.Agda}。有界量词本来就只取一个集合的元素，所以它保留自己的界限，只改写其公式体。公式的其余部分都不变。

**定义** (`relativize`{.Agda}) 给定常元 `c : K`{.Agda} 与公式 `φ : Formula K n`{.Agda}，对 `φ`{.Agda} 递归，定义公式 `relativize c φ : Formula K n`{.Agda}。原子公式不含量词，原样返回。
<!--ja-->
## 非有界量化子の有界化

論理式 `∃̇ φ`{.Agda} を考える。これは台全体のある要素が `φ`{.Agda} を満たすことを述べる。`c`{.Agda} の指す集合の要素だけを問うには、この量化子を項 `con c`{.Agda} で有界にして `∃̇∈ (con c) φ`{.Agda} とし、さらに `φ`{.Agda} を同じように書き換える。有界量化子ははじめから一つの集合の要素だけを動くので、自分の限界を保ち、本体だけが書き換えられる。論理式のそれ以外の部分は変わらない。

**定義** (`relativize`{.Agda}) 定数 `c : K`{.Agda} と論理式 `φ : Formula K n`{.Agda} に対し、`φ`{.Agda} についての再帰で論理式 `relativize c φ : Formula K n`{.Agda} を定める。原子論理式は量化子を含まないので、そのまま返す。
<!--/-->

```agda
relativize : ∀ {ℓ} {K : Type ℓ} (c : K) {n} → Formula K n → Formula K n
relativize c (t ∈̇ u)  = t ∈̇ u
relativize c (t ≐ u)  = t ≐ u
```

<!--en-->
A connective is kept, and both of its parts are relativized. Falsity is returned as it is.
<!--zh-->
联结词保持不变，它的两部分各自相对化。假原样返回。
<!--ja-->
結合子はそのまま残し、その二つの部分をそれぞれ相対化する。偽はそのまま返す。
<!--/-->

```agda
relativize c (φ ∧̇ ψ)  = relativize c φ ∧̇ relativize c ψ
relativize c (φ ∨̇ ψ)  = relativize c φ ∨̇ relativize c ψ
relativize c (φ ⇒̇ ψ)  = relativize c φ ⇒̇ relativize c ψ
relativize c ⊥̇        = ⊥̇
```

<!--en-->
An unbounded quantifier receives the bound `con c`{.Agda}: `∃̇`{.Agda} becomes `∃̇∈ (con c)`{.Agda}, and `∀̇`{.Agda} becomes `∀̇∈ (con c)`{.Agda}. A bounded quantifier keeps its bound `t`{.Agda}. In every case the body is relativized.
<!--zh-->
无界量词得到界限 `con c`{.Agda}：`∃̇`{.Agda} 变为 `∃̇∈ (con c)`{.Agda}，`∀̇`{.Agda} 变为 `∀̇∈ (con c)`{.Agda}。有界量词保留其界限 `t`{.Agda}。每种情形下，公式体都被相对化。
<!--ja-->
非有界量化子は限界 `con c`{.Agda} を受け取る。`∃̇`{.Agda} は `∃̇∈ (con c)`{.Agda} に、`∀̇`{.Agda} は `∀̇∈ (con c)`{.Agda} になる。有界量化子は限界 `t`{.Agda} を保つ。いずれの場合も本体は相対化される。
<!--/-->

```agda
relativize c (∃̇ φ)    = ∃̇∈ (con c) (relativize c φ)
relativize c (∀̇ φ)    = ∀̇∈ (con c) (relativize c φ)
relativize c (∀̇∈ t φ) = ∀̇∈ t (relativize c φ)
relativize c (∃̇∈ t φ) = ∃̇∈ t (relativize c φ)
```

<!--en-->
Why is the set named by a constant? The recursion enters the body of each quantifier, whose context has one more variable position. A constant `con c`{.Agda} is a term in every context, so one bound serves at every depth. A bound given by a variable would have to be shifted at each quantifier that the recursion passes.
<!--zh-->
为什么用常元指称这个集合？递归会进入每个量词的公式体，那里的语境多一个变元位置。常元 `con c`{.Agda} 在每个语境中都是词项，所以同一个界限在任何深度都适用。若用变元给出界限，递归每经过一个量词，这个变元就要移动一次。
<!--ja-->
なぜ集合を定数で指すのか。再帰は各量化子の本体に入り、そこでは文脈の変数位置が一つ多い。定数 `con c`{.Agda} はどの文脈でも項なので、同じ限界がどの深さでも使える。限界を変数で与えると、再帰が量化子を一つ通るたびにその変数をずらさなければならない。
<!--/-->

<!--en-->
## A Δ₀ witness for the result

Every unbounded quantifier has received a bound, and no clause creates an unbounded quantifier. So every quantifier of `relativize c φ`{.Agda} is bounded, whatever `φ`{.Agda} is. Membership in Δ₀ is recorded by a witness, and we construct one by recursion on `φ`{.Agda}, following the clauses of `relativize`{.Agda}.

**Construction** (`Δ₀-relativize`{.Agda}) For a constant `c : K`{.Agda} and a formula `φ : Formula K n`{.Agda}, construct a Δ₀ witness for `relativize c φ`{.Agda}. For an atomic formula, the witnesses `δ-∈`{.Agda} and `δ-≐`{.Agda} apply outright.
<!--zh-->
## 结果的 Δ₀ 见证

每个无界量词都得到了界限，而没有哪个子句产生无界量词。所以无论 `φ`{.Agda} 是什么，`relativize c φ`{.Agda} 的每个量词都有界。属于 Δ₀ 由见证记录，我们沿 `relativize`{.Agda} 的子句，对 `φ`{.Agda} 递归构造这个见证。

**构造** (`Δ₀-relativize`{.Agda}) 给定常元 `c : K`{.Agda} 与公式 `φ : Formula K n`{.Agda}，构造 `relativize c φ`{.Agda} 的 Δ₀ 见证。对原子公式，见证 `δ-∈`{.Agda} 与 `δ-≐`{.Agda} 直接适用。
<!--ja-->
## 結果の Δ₀ の証拠

非有界量化子はすべて限界を受け取り、非有界量化子を作る節はない。したがって `φ`{.Agda} が何であっても、`relativize c φ`{.Agda} の量化子はすべて有界である。Δ₀ への所属は証拠によって記録されるので、`relativize`{.Agda} の節に従い、`φ`{.Agda} についての再帰でその証拠を構成する。

**構成** (`Δ₀-relativize`{.Agda}) 定数 `c : K`{.Agda} と論理式 `φ : Formula K n`{.Agda} に対し、`relativize c φ`{.Agda} の Δ₀ の証拠を構成する。原子論理式には、証拠 `δ-∈`{.Agda} と `δ-≐`{.Agda} がそのまま当てはまる。
<!--/-->

```agda
Δ₀-relativize : ∀ {ℓ} {K : Type ℓ} (c : K) {n} (φ : Formula K n) → Δ₀ (relativize c φ)
Δ₀-relativize c (t ∈̇ u)  = δ-∈
Δ₀-relativize c (t ≐ u)  = δ-≐
```

<!--en-->
For a connective, its constructor combines the witnesses for the two relativized parts. Falsity has the witness `δ-⊥`{.Agda}.
<!--zh-->
对联结词，用它的构造子组合两部分相对化后的见证。假的见证是 `δ-⊥`{.Agda}。
<!--ja-->
結合子では、その構成子が、相対化した二つの部分の証拠を組み合わせる。偽の証拠は `δ-⊥`{.Agda} である。
<!--/-->

```agda
Δ₀-relativize c (φ ∧̇ ψ)  = δ-∧ (Δ₀-relativize c φ) (Δ₀-relativize c ψ)
Δ₀-relativize c (φ ∨̇ ψ)  = δ-∨ (Δ₀-relativize c φ) (Δ₀-relativize c ψ)
Δ₀-relativize c (φ ⇒̇ ψ)  = δ-⇒ (Δ₀-relativize c φ) (Δ₀-relativize c ψ)
Δ₀-relativize c ⊥̇        = δ-⊥
```

<!--en-->
At a quantifier, `relativize`{.Agda} always returns a bounded one: it turns `∃̇`{.Agda} and `∀̇`{.Agda} into `∃̇∈`{.Agda} and `∀̇∈`{.Agda}, and keeps the bounded ones. So `δ-∃∈`{.Agda} or `δ-∀∈`{.Agda} applies to the witness for the relativized body. Unlike [checkΔ₀](FOL.LevyHierarchy.html#checkΔ₀){.Agda}, the construction asks nothing of `φ`{.Agda}: every formula has a relativization with a Δ₀ witness.
<!--zh-->
在量词处，`relativize`{.Agda} 总是返回有界量词：它把 `∃̇`{.Agda} 与 `∀̇`{.Agda} 变为 `∃̇∈`{.Agda} 与 `∀̇∈`{.Agda}，并保留原有的有界量词。所以 `δ-∃∈`{.Agda} 或 `δ-∀∈`{.Agda} 作用于相对化后公式体的见证即可。与 [checkΔ₀](FOL.LevyHierarchy.html#checkΔ₀){.Agda} 不同，这个构造对 `φ`{.Agda} 没有任何要求：每条公式的相对化都有 Δ₀ 见证。
<!--ja-->
量化子では、`relativize`{.Agda} は常に有界量化子を返す。`∃̇`{.Agda} と `∀̇`{.Agda} を `∃̇∈`{.Agda} と `∀̇∈`{.Agda} に変え、有界量化子はそのまま保つ。したがって、相対化した本体の証拠に `δ-∃∈`{.Agda} または `δ-∀∈`{.Agda} を適用すればよい。[checkΔ₀](FOL.LevyHierarchy.html#checkΔ₀){.Agda} とは異なり、この構成は `φ`{.Agda} に何も要求しない。どの論理式の相対化も Δ₀ の証拠をもつ。
<!--/-->

```agda
Δ₀-relativize c (∃̇ φ)    = δ-∃∈ (Δ₀-relativize c φ)
Δ₀-relativize c (∀̇ φ)    = δ-∀∈ (Δ₀-relativize c φ)
Δ₀-relativize c (∀̇∈ t φ) = δ-∀∈ (Δ₀-relativize c φ)
Δ₀-relativize c (∃̇∈ t φ) = δ-∃∈ (Δ₀-relativize c φ)
```

<!--en-->
## Correctness

What does the rewritten formula say? Ordinary satisfaction reads it in the whole structure under a constant interpretation `ι`{.Agda}, and `con c`{.Agda} then denotes `ι c`{.Agda}. We compare this with the original formula, read with its unbounded quantifiers restricted to the members of `ι c`{.Agda}. A restricted structure would give such a reading over a new carrier, and would need a truth-value object over that carrier. We define the reading over the same carrier instead: each unbounded quantifier is guarded by membership in `ι c`{.Agda}, and the given truth-value object suffices.

The module `Correct`{.Agda} fixes a [structure]{.term-ref #structure} `𝒮`{.Agda} whose relations take values in a type `Ω`{.Agda}, and a truth-value object `𝒯`{.Agda} over its carrier `S`{.Agda}. It also fixes a constant domain `K`{.Agda} with an interpretation `ι : K → S`{.Agda}, and the constant `c : K`{.Agda}. The book has two truth-value objects over a carrier. [stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} gives the [stable reading]{.term-ref #stable-reading}, in which the book states set theory; [sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} gives the strong form of the same propositions that constructions provide. The theorem below is proved for an arbitrary `𝒯`{.Agda}, so it holds for both.
<!--zh-->
## 正确性

改写后的公式说了什么？通常的满足关系在常元解释 `ι`{.Agda} 下于整个结构中读它，这时 `con c`{.Agda} 指称 `ι c`{.Agda}。我们把它与原公式的另一种读法比较：原公式的无界量词只取 `ι c`{.Agda} 的元素。限制结构能在一个新的载体上给出这样的读法，但需要这个载体上的真值对象。我们改为在同一个载体上定义这种读法：每个无界量词都加上「属于 `ι c`{.Agda}」这一守卫，给定的真值对象就够用了。

模块 `Correct`{.Agda} 固定一个关系取值于类型 `Ω`{.Agda} 的[结构]{.term-ref #structure} `𝒮`{.Agda}、其载体 `S`{.Agda} 上的真值对象 `𝒯`{.Agda}、常元域 `K`{.Agda} 及其解释 `ι : K → S`{.Agda}，以及常元 `c : K`{.Agda}。本书在载体上用到两个真值对象：[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} 给出[稳定读法]{.term-ref #stable-reading}，本书用它陈述集合论；[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} 给出构造所提供的、同一些命题的强形式。下面的定理对任意 `𝒯`{.Agda} 证明，所以对两者都成立。
<!--ja-->
## 正当性

書き換えた論理式は何を述べるのか。通常の充足関係は、定数解釈 `ι`{.Agda} のもとで構造全体においてこれを読み、そのとき `con c`{.Agda} は `ι c`{.Agda} を指す。これを、非有界量化子を `ι c`{.Agda} の要素に制限して元の論理式を読んだものと比べる。制限された構造でもそのような読み方は得られるが、それは新しい台の上の読み方であり、その台の上の真理値対象を必要とする。そこで同じ台の上でこの読み方を定める。各非有界量化子に `ι c`{.Agda} への所属というガードを付ければ、与えられた真理値対象で足りる。

モジュール `Correct`{.Agda} は、関係が型 `Ω`{.Agda} に値をとる[構造]{.term-ref #structure} `𝒮`{.Agda}、その台 `S`{.Agda} の上の真理値対象 `𝒯`{.Agda}、定数域 `K`{.Agda} とその解釈 `ι : K → S`{.Agda}、そして定数 `c : K`{.Agda} を固定する。本書は台の上の真理値対象を二つ使う。[stableTruth](FOL.ZFStructure.html#stableTruth){.Agda} は本書が集合論を述べる[安定な読み方]{.term-ref #stable-reading}を与え、[sheafTruth](FOL.ZFStructure.html#sheafTruth){.Agda} は構成が与える、同じ命題の強い形を与える。以下の定理は任意の `𝒯`{.Agda} について証明するので、どちらについても成り立つ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Correct {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
               (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT)
               {ℓc} {K : Type ℓc} (ι : K → ZFStructure.S 𝒮) (c : K) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open the structure, write `T`{.Agda} for the operations of `𝒯`{.Agda}, as in the semantics chapter, and take the submodule `At`{.Agda} of the semantics.
<!--zh-->
我们打开这个结构，像语义一章那样把 `𝒯`{.Agda} 的运算记作 `T`{.Agda}，并取出语义一章的子模块 `At`{.Agda}。
<!--ja-->
構造を開き、意味論の章と同じく `𝒯`{.Agda} の演算を `T`{.Agda} と書き、意味論の章の部分モジュール `At`{.Agda} を取り出す。
<!--/-->

```agda
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯
  open FOL.Semantics 𝒮 𝒯 using ( module At )
```

<!--en-->
Opening `At`{.Agda} at `K`{.Agda} and `ι`{.Agda} gives satisfaction `_⊨_`{.Agda} and term evaluation `⟦_⟧`{.Agda} for formulas over `K`{.Agda}. We name the value of the chosen constant `A`{.Agda}; it is the set to which the unbounded quantifiers are restricted.

**Definition** (`_⊨ᴬ_`{.Agda}) For an environment `γ : Vec S n`{.Agda} and a formula `φ : Formula K n`{.Agda}, define the truth value `γ ⊨ᴬ φ : Ω`{.Agda} by recursion on `φ`{.Agda}. It reads `φ`{.Agda} as satisfaction does, except that each unbounded quantifier ranges only over the members of `A`{.Agda}. It has the precedence of satisfaction.
<!--zh-->
在 `K`{.Agda} 与 `ι`{.Agda} 处打开 `At`{.Agda}，得到 `K`{.Agda} 上公式的满足关系 `_⊨_`{.Agda} 与词项求值 `⟦_⟧`{.Agda}。我们把所选常元的值记作 `A`{.Agda}，无界量词将被限制到这个集合上。

**定义** (`_⊨ᴬ_`{.Agda}) 给定环境 `γ : Vec S n`{.Agda} 与公式 `φ : Formula K n`{.Agda}，对 `φ`{.Agda} 递归，定义真值 `γ ⊨ᴬ φ : Ω`{.Agda}。它像满足关系那样读 `φ`{.Agda}，只是每个无界量词只取 `A`{.Agda} 的元素。它的优先级与满足关系相同。
<!--ja-->
`At`{.Agda} を `K`{.Agda} と `ι`{.Agda} で開くと、`K`{.Agda} 上の論理式の充足関係 `_⊨_`{.Agda} と項の評価 `⟦_⟧`{.Agda} が得られる。選んだ定数の値を `A`{.Agda} と名づける。非有界量化子はこの集合に制限される。

**定義** (`_⊨ᴬ_`{.Agda}) 環境 `γ : Vec S n`{.Agda} と論理式 `φ : Formula K n`{.Agda} に対し、`φ`{.Agda} についての再帰で真理値 `γ ⊨ᴬ φ : Ω`{.Agda} を定める。これは充足関係と同じように `φ`{.Agda} を読むが、各非有界量化子は `A`{.Agda} の要素だけを動く。優先順位は充足関係と同じである。
<!--/-->

```agda
  open At K ι using ( _⊨_; ⟦_⟧ )

  A : S
  A = ι c

  infix 4 _⊨ᴬ_
  _⊨ᴬ_ : ∀ {n} → Vec S n → Formula K n → Ω
```

<!--en-->
At atomic formulas and connectives, the clauses are those of satisfaction. A relation of the structure is applied to the values of the terms under `ι`{.Agda}, and an operation of `T`{.Agda} combines the readings of the parts.
<!--zh-->
在原子公式与联结词处，子句与满足关系的相同：把结构的关系应用于词项在 `ι`{.Agda} 下的值，用 `T`{.Agda} 的运算组合两部分的读法。
<!--ja-->
原子論理式と結合子では、節は充足関係のものと同じである。項の `ι`{.Agda} のもとでの値に構造の関係を適用し、二つの部分の読みを `T`{.Agda} の演算で組み合わせる。
<!--/-->

```agda
  γ ⊨ᴬ (t ∈̇ u)  = ⟦ t ⟧ γ ∈ˢ ⟦ u ⟧ γ
  γ ⊨ᴬ (t ≐ u)  = ⟦ t ⟧ γ ≈ˢ ⟦ u ⟧ γ
  γ ⊨ᴬ (φ ∧̇ ψ)  = (γ ⊨ᴬ φ) T.∧ (γ ⊨ᴬ ψ)
  γ ⊨ᴬ (φ ∨̇ ψ)  = (γ ⊨ᴬ φ) T.∨ (γ ⊨ᴬ ψ)
  γ ⊨ᴬ (φ ⇒̇ ψ)  = (γ ⊨ᴬ φ) T.⇒ (γ ⊨ᴬ ψ)
```

<!--en-->
Falsity is `T.⊥`{.Agda}. An unbounded quantifier lets `x`{.Agda} range over `S`{.Agda}, as in satisfaction, and adds the guard `x ∈ˢ A`{.Agda}: as a conjunct for `∃̇`{.Agda} and as a hypothesis for `∀̇`{.Agda}. A bounded quantifier keeps its guard `x ∈ˢ ⟦ t ⟧ γ`{.Agda}, with the bound evaluated in the outer environment `γ`{.Agda}, exactly as in satisfaction. So `_⊨ᴬ_`{.Agda} differs from `_⊨_`{.Agda} only at the unbounded quantifiers, which are the places where `relativize`{.Agda} changes a formula.
<!--zh-->
假是 `T.⊥`{.Agda}。无界量词像满足关系中那样让 `x`{.Agda} 遍历 `S`{.Agda}，并加上守卫 `x ∈ˢ A`{.Agda}：对 `∃̇`{.Agda} 作为合取项，对 `∀̇`{.Agda} 作为前提。有界量词保留其守卫 `x ∈ˢ ⟦ t ⟧ γ`{.Agda}，界限在外层环境 `γ`{.Agda} 中求值，与满足关系完全相同。所以 `_⊨ᴬ_`{.Agda} 与 `_⊨_`{.Agda} 只在无界量词处不同，而那正是 `relativize`{.Agda} 改动公式的地方。
<!--ja-->
偽は `T.⊥`{.Agda} である。非有界量化子は、充足関係と同じく `x`{.Agda} を `S`{.Agda} 全体で動かし、ガード `x ∈ˢ A`{.Agda} を加える。`∃̇`{.Agda} では連言の一方として、`∀̇`{.Agda} では仮定として加える。有界量化子はガード `x ∈ˢ ⟦ t ⟧ γ`{.Agda} を保ち、限界は外側の環境 `γ`{.Agda} で評価される。これは充足関係とまったく同じである。したがって `_⊨ᴬ_`{.Agda} が `_⊨_`{.Agda} と異なるのは非有界量化子だけであり、それはちょうど `relativize`{.Agda} が論理式を変える箇所である。
<!--/-->

```agda
  γ ⊨ᴬ ⊥̇        = T.⊥
  γ ⊨ᴬ (∃̇ φ)    = T.∃[ (λ x → (x ∈ˢ A) T.∧ ((x ∷ γ) ⊨ᴬ φ)) ]
  γ ⊨ᴬ (∀̇ φ)    = T.∀[ (λ x → (x ∈ˢ A) T.⇒ ((x ∷ γ) ⊨ᴬ φ)) ]
  γ ⊨ᴬ (∀̇∈ t φ) = T.∀[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.⇒ ((x ∷ γ) ⊨ᴬ φ)) ]
  γ ⊨ᴬ (∃̇∈ t φ) = T.∃[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.∧ ((x ∷ γ) ⊨ᴬ φ)) ]
```

<!--en-->
For a fixed environment `γ`{.Agda}, both readings send a formula over `K`{.Agda} to a truth value in `Ω`{.Agda}. In the figure, the top map is `relativize c`{.Agda}, the right map is satisfaction in `γ`{.Agda}, and the diagonal is the reading `_⊨ᴬ_`{.Agda} in `γ`{.Agda}. The theorem below says that the two routes from the upper left corner to `Ω`{.Agda} agree.
<!--zh-->
固定环境 `γ`{.Agda} 后，两种读法都把 `K`{.Agda} 上的公式送到 `Ω`{.Agda} 中的真值。图中的上方映射是 `relativize c`{.Agda}，右侧映射是 `γ`{.Agda} 中的满足关系，对角映射是 `γ`{.Agda} 中的读法 `_⊨ᴬ_`{.Agda}。下面的定理说，从左上角到 `Ω`{.Agda} 的两条路线一致。
<!--ja-->
環境 `γ`{.Agda} を固定すると、どちらの読み方も `K`{.Agda} 上の論理式を `Ω`{.Agda} の真理値へ送る。図中の上の写像は `relativize c`{.Agda}、右の写像は `γ`{.Agda} での充足関係、対角の写像は `γ`{.Agda} での読み方 `_⊨ᴬ_`{.Agda} である。次の定理は、左上の隅から `Ω`{.Agda} への二つの経路が一致することを述べる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-relativization-correct" aria-describedby="fig-relativization-correct-caption">
<div class="diagram-framed type-comparison-panel">

$$c : K, \qquad A = \iota\;c$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M160 50 H280"/>
<path class="diagram-map-tip" d="M271 45 L280 50 L271 55"/>
<path class="diagram-map-line" d="M385 76 V160"/>
<path class="diagram-map-tip" d="M380 151 L385 160 L390 151"/>
<path class="diagram-map-line" d="M100 74 L360 180"/>
<path class="diagram-map-tip" d="M348 180 L360 180 L352 171"/>
</svg>
<span class="factorization-label" style="left:14%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:77%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:77%;top:82.6%">$\Omega$</span>
<span class="factorization-label" style="left:44%;top:12%">$\mathsf{relativize}\;c$</span>
<span class="factorization-label" style="left:38%;top:66%">$\gamma \models^{A} -$</span>
<span class="factorization-label" style="left:88%;top:52%">$\gamma \models -$</span>
</div>

$$\gamma \models \mathsf{relativize}\;c\;\varphi \;\equiv\; \gamma \models^{A} \varphi$$

</div>
<figcaption id="fig-relativization-correct-caption">
<!--en-->
Relativizing and then reading in the whole structure gives the same truth value as reading the original formula with its unbounded quantifiers restricted to `A`{.Agda}
<!--zh-->
先相对化再在整个结构中读，与把原公式的无界量词限制到 `A`{.Agda} 上来读，得到同一个真值
<!--ja-->
相対化してから構造全体で読んでも、元の論理式の非有界量化子を `A`{.Agda} に制限して読んでも、同じ真理値が得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Theorem** (`relativize-correct`{.Agda}) For a formula `φ : Formula K n`{.Agda} and an environment `γ : Vec S n`{.Agda}, the relativized formula is satisfied in `γ`{.Agda} exactly as `φ`{.Agda} is read with its unbounded quantifiers restricted to `A`{.Agda}: `(γ ⊨ relativize c φ) ≡ (γ ⊨ᴬ φ)`{.Agda}. The equality is a path between truth values in `Ω`{.Agda}.
<!--zh-->
**定理** (`relativize-correct`{.Agda}) 给定公式 `φ : Formula K n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，相对化后的公式在 `γ`{.Agda} 中的满足，恰如把 `φ`{.Agda} 的无界量词限制到 `A`{.Agda} 上所得的读法：`(γ ⊨ relativize c φ) ≡ (γ ⊨ᴬ φ)`{.Agda}。这里的相等是 `Ω`{.Agda} 中真值之间的路径。
<!--ja-->
**定理** (`relativize-correct`{.Agda}) 論理式 `φ : Formula K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、相対化した論理式の `γ`{.Agda} での充足は、`φ`{.Agda} の非有界量化子を `A`{.Agda} に制限した読み方にちょうど一致する。すなわち `(γ ⊨ relativize c φ) ≡ (γ ⊨ᴬ φ)`{.Agda} である。この等しさは `Ω`{.Agda} における真理値の間のパスである。
<!--/-->

```agda
  relativize-correct : ∀ {n} (φ : Formula K n) (γ : Vec S n)
                     → (γ ⊨ relativize c φ) ≡ (γ ⊨ᴬ φ)
```

<!--en-->
**Proof** By induction on `φ`{.Agda}, for an arbitrary `γ`{.Agda}. An atomic formula is unchanged by `relativize c`{.Agda}, and both sides compute to the same relation between the values of its terms, so `refl`{.Agda} proves it. For a connective, both sides apply the same operation of `T`{.Agda} to the readings of the parts, and the induction hypotheses give the goal by `cong₂`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，`γ`{.Agda} 任意。原子公式在 `relativize c`{.Agda} 下不变，两边都计算为其词项的值之间的同一个关系，所以由 `refl`{.Agda} 证明。对于联结词，两边都把 `T`{.Agda} 的同一个运算应用于两部分的读法，两部分的归纳假设经 `cong₂`{.Agda} 给出目标。
<!--ja-->
**証明** 任意の `γ`{.Agda} について、`φ`{.Agda} についての帰納法で示す。原子論理式は `relativize c`{.Agda} で変わらず、両辺とも項の値の間の同じ関係に計算されるので、`refl`{.Agda} で証明できる。結合子では、両辺とも二つの部分の読みに `T`{.Agda} の同じ演算を適用するので、部分についての帰納法の仮定から `cong₂`{.Agda} によってゴールが得られる。
<!--/-->

```agda
  relativize-correct (t ∈̇ u)  γ = refl
  relativize-correct (t ≐ u)  γ = refl
  relativize-correct (φ ∧̇ ψ)  γ = cong₂ T._∧_ (relativize-correct φ γ) (relativize-correct ψ γ)
  relativize-correct (φ ∨̇ ψ)  γ = cong₂ T._∨_ (relativize-correct φ γ) (relativize-correct ψ γ)
  relativize-correct (φ ⇒̇ ψ)  γ = cong₂ T._⇒_ (relativize-correct φ γ) (relativize-correct ψ γ)
```

<!--en-->
Falsity is `T.⊥`{.Agda} on both sides. For `∃̇ φ`{.Agda}, the left side is the satisfaction of `∃̇∈ (con c) (relativize c φ)`{.Agda}. Its guard is `x ∈ˢ ⟦ con c ⟧ γ`{.Agda}, and `⟦ con c ⟧ γ`{.Agda} computes to `ι c`{.Agda}, which is `A`{.Agda} by definition. So both sides apply `T.∃[_]`{.Agda} to functions of `x`{.Agda} with the same guard. By function extensionality, the goal becomes the equality of the two bodies at each `x`{.Agda}. The induction hypothesis in the environment `x ∷ γ`{.Agda} equates the parts after the guard, and `cong`{.Agda} carries this equality through the guard. The universal quantifier is the same with `T.∀[_]`{.Agda} and `T._⇒_`{.Agda}.
<!--zh-->
假在两边都是 `T.⊥`{.Agda}。对于 `∃̇ φ`{.Agda}，左边是 `∃̇∈ (con c) (relativize c φ)`{.Agda} 的满足关系。它的守卫是 `x ∈ˢ ⟦ con c ⟧ γ`{.Agda}，而 `⟦ con c ⟧ γ`{.Agda} 计算为 `ι c`{.Agda}，按定义就是 `A`{.Agda}。所以两边都把 `T.∃[_]`{.Agda} 作用于守卫相同的 `x`{.Agda} 的函数，由函数外延性，目标化为两个公式体在每个 `x`{.Agda} 处的相等。环境 `x ∷ γ`{.Agda} 处的归纳假设使守卫之后的部分相等，`cong`{.Agda} 再把这一相等带过守卫。全称量词的情形相同，只是换成 `T.∀[_]`{.Agda} 与 `T._⇒_`{.Agda}。
<!--ja-->
偽は両辺とも `T.⊥`{.Agda} である。`∃̇ φ`{.Agda} では、左辺は `∃̇∈ (con c) (relativize c φ)`{.Agda} の充足関係である。そのガードは `x ∈ˢ ⟦ con c ⟧ γ`{.Agda} であり、`⟦ con c ⟧ γ`{.Agda} は `ι c`{.Agda} に計算され、これは定義により `A`{.Agda} である。したがって両辺とも、同じガードをもつ `x`{.Agda} の関数に `T.∃[_]`{.Agda} を適用し、関数外延性により、ゴールは各 `x`{.Agda} での二つの本体の等しさとなる。環境 `x ∷ γ`{.Agda} での帰納法の仮定がガードの後の部分を等しくし、`cong`{.Agda} がその等しさをガードの中へ運ぶ。全称量化子も `T.∀[_]`{.Agda} と `T._⇒_`{.Agda} で同様である。
<!--/-->

```agda
  relativize-correct ⊥̇        γ = refl
  relativize-correct (∃̇ φ)    γ = cong T.∃[_] (funExt (λ x →
    cong (λ q → (x ∈ˢ A) T.∧ q) (relativize-correct φ (x ∷ γ))))
  relativize-correct (∀̇ φ)    γ = cong T.∀[_] (funExt (λ x →
    cong (λ q → (x ∈ˢ A) T.⇒ q) (relativize-correct φ (x ∷ γ))))
```

<!--en-->
For a bounded quantifier `∀̇∈ t φ`{.Agda}, `relativize c`{.Agda} keeps the bound `t`{.Agda}, and both sides guard `x`{.Agda} by `x ∈ˢ ⟦ t ⟧ γ`{.Agda}. Only the bodies differ, and they are handled as in the unbounded case. The bounded existential is the same with `T.∃[_]`{.Agda} and `T._∧_`{.Agda}. Thus, for every formula, the satisfaction of `relativize c φ`{.Agda} is the reading of `φ`{.Agda} with its unbounded quantifiers restricted to `A`{.Agda}.
<!--zh-->
对于有界量词 `∀̇∈ t φ`{.Agda}，`relativize c`{.Agda} 保留界限 `t`{.Agda}，两边都用 `x ∈ˢ ⟦ t ⟧ γ`{.Agda} 守卫 `x`{.Agda}。只有公式体不同，处理方式与无界情形相同。有界存在量词的情形相同，只是换成 `T.∃[_]`{.Agda} 与 `T._∧_`{.Agda}。因此，对每条公式，`relativize c φ`{.Agda} 的满足关系就是把 `φ`{.Agda} 的无界量词限制到 `A`{.Agda} 上所得的读法。
<!--ja-->
有界量化子 `∀̇∈ t φ`{.Agda} では、`relativize c`{.Agda} は限界 `t`{.Agda} を保ち、両辺とも `x`{.Agda} を `x ∈ˢ ⟦ t ⟧ γ`{.Agda} でガードする。異なるのは本体だけであり、非有界の場合と同じように扱える。有界な存在量化子も `T.∃[_]`{.Agda} と `T._∧_`{.Agda} で同様である。したがって、すべての論理式について、`relativize c φ`{.Agda} の充足関係は、`φ`{.Agda} の非有界量化子を `A`{.Agda} に制限した読み方にほかならない。
<!--/-->

```agda
  relativize-correct (∀̇∈ t φ) γ = cong T.∀[_] (funExt (λ x →
    cong (λ q → (x ∈ˢ ⟦ t ⟧ γ) T.⇒ q) (relativize-correct φ (x ∷ γ))))
  relativize-correct (∃̇∈ t φ) γ = cong T.∃[_] (funExt (λ x →
    cong (λ q → (x ∈ˢ ⟦ t ⟧ γ) T.∧ q) (relativize-correct φ (x ∷ γ))))
```
</div>
</details>

<!--en-->
## Recap

`relativize c`{.Agda} bounds every unbounded quantifier of a formula by the constant `con c`{.Agda} and leaves the rest of the formula as it is. `Δ₀-relativize`{.Agda} gives the result a Δ₀ witness, for every formula. The relation `_⊨ᴬ_`{.Agda} reads a formula with its unbounded quantifiers restricted to the members of `A = ι c`{.Agda}. For any truth-value object, `relativize-correct`{.Agda} shows that this reading is the satisfaction of the rewritten formula. Thus the reading of a formula with its unbounded quantifiers restricted to the set named by a constant is the satisfaction of a Δ₀ formula in the whole structure. The next chapter returns to the constants of a formula and records, occurrence by occurrence, that each of them satisfies a given predicate.
<!--zh-->
## 小结

`relativize c`{.Agda} 用常元 `con c`{.Agda} 为公式的每个无界量词加界，公式的其余部分保持不变。`Δ₀-relativize`{.Agda} 为每条公式的结果给出 Δ₀ 见证。关系 `_⊨ᴬ_`{.Agda} 把公式的无界量词限制到 `A = ι c`{.Agda} 的元素上来读，`relativize-correct`{.Agda} 表明，对任意真值对象，这种读法就是改写后公式的满足关系。因此，把公式的无界量词限制到常元所指称的集合上来读，就是一条 Δ₀ 公式在整个结构中的满足关系。下一章回到公式的常元，对它们的每一处出现记录它满足给定的谓词。
<!--ja-->
## まとめ

`relativize c`{.Agda} は論理式の各非有界量化子を定数 `con c`{.Agda} で有界にし、論理式のそれ以外の部分はそのまま残す。`Δ₀-relativize`{.Agda} は、どの論理式についても結果に Δ₀ の証拠を与える。関係 `_⊨ᴬ_`{.Agda} は論理式の非有界量化子を `A = ι c`{.Agda} の要素に制限して読み、`relativize-correct`{.Agda} は、任意の真理値対象について、この読み方が書き換えた論理式の充足関係であることを示す。したがって、論理式の非有界量化子を定数の指す集合に制限して読むことは、構造全体における Δ₀ 論理式の充足関係にほかならない。次章では論理式の定数に戻り、その各出現が与えられた述語を満たすことを、出現ごとに記録する。
<!--/-->
