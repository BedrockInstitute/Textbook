```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.LevyHierarchy where
```

<!--en-->
# The Lévy hierarchy
<!--zh-->
# Lévy 层谱
<!--ja-->
# Lévy 階層
<!--/-->

```agda
open import Base.Prelude
open import FOL.Syntax using
  ( Term; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->

The previous chapter gave every quantifier its meaning. An unbounded quantifier lets its variable range over the whole carrier. A bounded quantifier adds a guard: the new value must be a member of the value of its bound. Set theory classifies formulas by their unbounded quantifiers in the [Lévy hierarchy]{.term-intro #levy-hierarchy}. A formula whose quantifiers are all bounded is a **Δ₀** formula. A **Σ₁** formula puts a block of unbounded existential quantifiers in front of a Δ₀ formula, and a **Π₁** formula a block of unbounded universal quantifiers. The classes **Σₙ** and **Πₙ** let such blocks alternate up to a given number of times.

This chapter records membership in these classes as data. For each class, an inductive family over formulas has one constructor for each permitted shape, and its element at a formula is a witness that the formula belongs to the class. We define the Δ₀ witnesses, compute boundedness by a Boolean test that produces a Δ₀ witness, then define the Σ₁ and Π₁ witnesses, and finally the witnesses for every level of the hierarchy. The classification depends only on how a formula is written; it says nothing yet about truth.
<!--zh-->

上一章为每个量词赋予了含义。无界量词让变元遍历整个载体；有界量词则加上一个守卫，要求新的取值属于其界限的值。集合论按无界量词给公式分类，这就是 [Lévy 层谱]{.term-intro #levy-hierarchy}。所有量词都有界的公式称为 **Δ₀** 公式。**Σ₁** 公式在 Δ₀ 公式前面加一段无界存在量词，**Π₁** 公式则加一段无界全称量词。**Σₙ** 与 **Πₙ** 类允许这样的量词段交替出现，交替次数不超过给定的数。

本章把公式对这些类的归属记录为数据。对每个类，我们定义公式上的一个归纳族，它对每种获准的形状各有一个构造子；它在某条公式处的元素，就是这条公式属于该类的见证。我们先定义 Δ₀ 见证，再用一个布尔检验计算有界性，并由检验结果得到 Δ₀ 见证，然后定义 Σ₁ 与 Π₁ 见证，最后定义 Lévy 层谱每个级别的见证。这种分类只取决于公式怎样写成，还不涉及真假。
<!--ja-->

前章では、各量化子に意味を与えた。非有界量化子は変数を台全体にわたって動かす。有界量化子はガードを加え、新しい値がその限界の値に属することを求める。集合論は、論理式を非有界量化子によって [Lévy 階層]{.term-intro #levy-hierarchy}に分類する。量化子がすべて有界である論理式を **Δ₀** 論理式と呼ぶ。**Σ₁** 論理式は Δ₀ 論理式の前に非有界な存在量化子の列を置き、**Π₁** 論理式は非有界な全称量化子の列を置く。**Σₙ** と **Πₙ** のクラスでは、そのような列が与えられた回数まで交替してよい。

本章では、これらのクラスへの所属をデータとして記録する。各クラスについて、許される形ごとに一つの構成子をもつ、論理式の上の帰納的な族を定める。ある論理式でのその元が、その論理式がクラスに属することの証拠である。まず Δ₀ の証拠を定め、次に有界性をブール値の判定で計算して Δ₀ の証拠を得る。続いて Σ₁ と Π₁ の証拠を定め、最後に Lévy 階層の各レベルの証拠を定める。この分類は論理式の書き方だけで決まり、真偽についてはまだ何も述べない。
<!--/-->

<!--en-->
The Boolean test of the second section uses two operations of the Cubical library: the conjunction `_and_`{.Agda} of Booleans and the function `Bool→Type`{.Agda}, which turns a Boolean into a type. The conjunction is defined by recursion on its first argument:

$$\mathsf{true}\mathbin{\mathsf{and}}b=b\qquad\mathsf{false}\mathbin{\mathsf{and}}b=\mathsf{false}$$

The function `Bool→Type`{.Agda} sends `true`{.Agda} to the unit type at level `ℓ-zero`{.Agda}, whose only element is `tt`{.Agda}, and `false`{.Agda} to the empty type `⊥₀`{.Agda}. Thus `Bool→Type b`{.Agda} has an element exactly when `b`{.Agda} is `true`{.Agda}, and a Boolean computed by a program can be required as a hypothesis.
<!--zh-->
第二节的布尔检验要用到 Cubical 库的两个运算：布尔值的合取 `_and_`{.Agda}，以及把布尔值变成类型的函数 `Bool→Type`{.Agda}。合取对第一个参数递归定义：

$$\mathsf{true}\mathbin{\mathsf{and}}b=b\qquad\mathsf{false}\mathbin{\mathsf{and}}b=\mathsf{false}$$

函数 `Bool→Type`{.Agda} 把 `true`{.Agda} 送到等级 `ℓ-zero`{.Agda} 上的单元类型，其唯一元素是 `tt`{.Agda}；把 `false`{.Agda} 送到空类型 `⊥₀`{.Agda}。因此，`Bool→Type b`{.Agda} 有元素当且仅当 `b`{.Agda} 是 `true`{.Agda}；程序算出的布尔值便可以作为前提提出要求。
<!--ja-->
第二節のブール値の判定は、Cubical ライブラリの二つの演算を使う。ブール値の連言 `_and_`{.Agda} と、ブール値を型に変える関数 `Bool→Type`{.Agda} である。連言は第一引数についての再帰で定義される。

$$\mathsf{true}\mathbin{\mathsf{and}}b=b\qquad\mathsf{false}\mathbin{\mathsf{and}}b=\mathsf{false}$$

関数 `Bool→Type`{.Agda} は `true`{.Agda} をレベル `ℓ-zero`{.Agda} の単元型へ送り、その唯一の元は `tt`{.Agda} である。`false`{.Agda} は空型 `⊥₀`{.Agda} へ送る。したがって `Bool→Type b`{.Agda} に元があるのは、`b`{.Agda} が `true`{.Agda} であるときに限る。こうして、プログラムが計算したブール値を仮定として要求できる。
<!--/-->

```agda
open import Cubical.Data.Bool using ( _and_; Bool→Type )
```

<!--en-->
## The Δ₀ witness

When is every quantifier of a formula bounded? The answer can be read off the construction of the formula. An atomic formula and falsity contain no quantifier. A conjunction, disjunction or implication has only bounded quantifiers when both of its parts do. A bounded quantifier keeps the property, whatever its bound, because a bound is a term and contains no quantifier. An unbounded quantifier destroys it.

**Definition** (`Δ₀`{.Agda}) For a constant domain `K : Type ℓc`{.Agda}, define the inductive family `Δ₀`{.Agda} over the formulas `Formula K n`{.Agda} of every [arity]{.term-ref #arity} `n`{.Agda}, with values in `Type ℓc`{.Agda}. An element of `Δ₀ φ`{.Agda} is a Δ₀ witness for `φ`{.Agda}. An atomic formula has a witness outright, and a conjunction or disjunction has one when both of its parts have one.
<!--zh-->
## Δ₀ 见证

一条公式的量词何时全都有界？答案可以从公式的构造中读出。原子公式与假不含量词。合取、析取或蕴涵只含有界量词，当且仅当它的两部分都是如此。有界量词保持这一性质，无论界限是什么，因为界限是词项，不含量词。无界量词则破坏这一性质。

**定义** (`Δ₀`{.Agda}) 给定常元域 `K : Type ℓc`{.Agda}，在各[元数]{.term-ref #arity} `n`{.Agda} 的公式 `Formula K n`{.Agda} 上定义归纳族 `Δ₀`{.Agda}，其值位于 `Type ℓc`{.Agda}。`Δ₀ φ`{.Agda} 的元素称为 `φ`{.Agda} 的 Δ₀ 见证。原子公式直接有见证；合取或析取在两部分都有见证时才有见证。
<!--ja-->
## Δ₀ の証拠

論理式の量化子がすべて有界になるのはいつだろうか。その答えは論理式の構成から読み取れる。原子論理式と偽は量化子を含まない。連言、選言、含意が有界な量化子だけを含むのは、二つの部分がともにそうであるときである。有界量化子は、限界が何であってもこの性質を保つ。限界は項であり、量化子を含まないからである。非有界量化子はこの性質を壊す。

**定義** (`Δ₀`{.Agda}) 定数域 `K : Type ℓc`{.Agda} に対し、各[アリティ]{.term-ref #arity} `n`{.Agda} の論理式 `Formula K n`{.Agda} の上の帰納的な族 `Δ₀`{.Agda} を、`Type ℓc`{.Agda} に値をとるものとして定める。`Δ₀ φ`{.Agda} の元を `φ`{.Agda} の Δ₀ の証拠と呼ぶ。原子論理式にはそのまま証拠があり、連言と選言は二つの部分に証拠があるときに証拠をもつ。
<!--/-->

```agda
data Δ₀ {ℓc} {K : Type ℓc} : ∀ {n} → Formula K n → Type ℓc where
  δ-∈  : ∀ {n} {t u : Term K n} → Δ₀ (t ∈̇ u)
  δ-≐  : ∀ {n} {t u : Term K n} → Δ₀ (t ≐ u)
  δ-∧  : ∀ {n} {φ ψ : Formula K n} → Δ₀ φ → Δ₀ ψ → Δ₀ (φ ∧̇ ψ)
  δ-∨  : ∀ {n} {φ ψ : Formula K n} → Δ₀ φ → Δ₀ ψ → Δ₀ (φ ∨̇ ψ)
```

<!--en-->
Implication is treated like conjunction, and falsity has a witness outright. A bounded quantifier over a term `t`{.Agda} has a witness when its body, a formula in `Formula K (suc n)`{.Agda}, has one.
<!--zh-->
蕴涵与合取的处理方式相同，假直接有见证。以词项 `t`{.Agda} 为界的有界量词，在其公式体 (`Formula K (suc n)`{.Agda} 中的公式) 有见证时才有见证。
<!--ja-->
含意は連言と同じように扱い、偽にはそのまま証拠がある。項 `t`{.Agda} を限界とする有界量化子は、その本体、すなわち `Formula K (suc n)`{.Agda} の論理式に証拠があるときに証拠をもつ。
<!--/-->

```agda
  δ-⇒  : ∀ {n} {φ ψ : Formula K n} → Δ₀ φ → Δ₀ ψ → Δ₀ (φ ⇒̇ ψ)
  δ-⊥  : ∀ {n} → Δ₀ {n = n} ⊥̇
  δ-∀∈ : ∀ {n} {t : Term K n} {φ : Formula K (suc n)} → Δ₀ φ → Δ₀ (∀̇∈ t φ)
  δ-∃∈ : ∀ {n} {t : Term K n} {φ : Formula K (suc n)} → Δ₀ φ → Δ₀ (∃̇∈ t φ)
```

<!--en-->
No constructor produces a witness for `∃̇ φ`{.Agda} or `∀̇ φ`{.Agda}. Every other constructor for a compound formula asks for witnesses of its parts, so a formula with an unbounded quantifier anywhere inside has no Δ₀ witness. Negation [¬̇_](FOL.Syntax.html#¬̇_){.Agda} and truth [⊤̇](FOL.Syntax.html#⊤̇){.Agda} need no constructors of their own, because the object language defines them as implications into `⊥̇`{.Agda}; their witnesses are built with `δ-⇒`{.Agda} and `δ-⊥`{.Agda}.

The family `Δ₀`{.Agda} has the type of a [FormulaClass](FOL.Hyperdoctrine.html#FormulaClass){.Agda}: a family of types over formulas of every [arity]{.term-ref #arity}, whose elements are the reasons that a formula belongs to the class.
<!--zh-->
没有构造子能为 `∃̇ φ`{.Agda} 或 `∀̇ φ`{.Agda} 给出见证。复合公式的其余构造子都要求其各部分的见证，所以只要公式内部某处有无界量词，它就没有 Δ₀ 见证。否定 [¬̇_](FOL.Syntax.html#¬̇_){.Agda} 与真 [⊤̇](FOL.Syntax.html#⊤̇){.Agda} 不需要自己的构造子，因为对象语言把它们定义为到 `⊥̇`{.Agda} 的蕴涵；它们的见证由 `δ-⇒`{.Agda} 与 `δ-⊥`{.Agda} 构成。

族 `Δ₀`{.Agda} 具有 [FormulaClass](FOL.Hyperdoctrine.html#FormulaClass){.Agda} 的类型：它是各[元数]{.term-ref #arity}的公式上的类型族，其元素是公式属于该类的理由。
<!--ja-->
`∃̇ φ`{.Agda} や `∀̇ φ`{.Agda} の証拠を作る構成子はない。複合論理式に対するほかの構成子はどれも部分の証拠を要求するので、内部のどこかに非有界量化子をもつ論理式には Δ₀ の証拠がない。否定 [¬̇_](FOL.Syntax.html#¬̇_){.Agda} と真 [⊤̇](FOL.Syntax.html#⊤̇){.Agda} には独自の構成子が要らない。対象言語はそれらを `⊥̇`{.Agda} への含意として定義しているので、その証拠は `δ-⇒`{.Agda} と `δ-⊥`{.Agda} で作れる。

族 `Δ₀`{.Agda} は [FormulaClass](FOL.Hyperdoctrine.html#FormulaClass){.Agda} の型をもつ。すなわち各[アリティ]{.term-ref #arity}の論理式の上の型の族であり、その元は論理式がそのクラスに属する理由である。
<!--/-->

<!--en-->
## Checking concrete formulas

A witness follows the construction of its formula step by step, so a program can build it. For a formula written out from its constructors, we first compute a Boolean answer and then turn the answer `true`{.Agda} into a witness.

**Definition** (`bounded`{.Agda}) For a formula `φ`{.Agda}, define the Boolean `bounded φ`{.Agda}, which is `true`{.Agda} when no unbounded quantifier occurs in `φ`{.Agda}. An atomic formula gives `true`{.Agda}, and a conjunction or disjunction gives the conjunction `_and_`{.Agda} of the answers for its parts.
<!--zh-->
## 检查具体公式

见证逐步跟随公式的构造，所以可以由程序来构造它。对于由构造子写出的公式，我们先计算一个布尔答案，再把答案 `true`{.Agda} 转换为见证。

**定义** (`bounded`{.Agda}) 给定公式 `φ`{.Agda}，定义布尔值 `bounded φ`{.Agda}，当 `φ`{.Agda} 中不出现无界量词时它为 `true`{.Agda}。原子公式给出 `true`{.Agda}；合取或析取给出其两部分答案的合取 `_and_`{.Agda}。
<!--ja-->
## 具体的な論理式を判定する

証拠は論理式の構成を一段ずつたどるので、プログラムで作ることができる。構成子で書き下された論理式について、まずブール値の答えを計算し、次に答え `true`{.Agda} を証拠に変える。

**定義** (`bounded`{.Agda}) 論理式 `φ`{.Agda} に対し、ブール値 `bounded φ`{.Agda} を定める。これは `φ`{.Agda} に非有界量化子が現れないとき `true`{.Agda} になる。原子論理式は `true`{.Agda} を与え、連言と選言は二つの部分の答えの連言 `_and_`{.Agda} を与える。
<!--/-->

```agda
bounded : ∀ {ℓc} {K : Type ℓc} {n} → Formula K n → Bool
bounded (t ∈̇ u) = true
bounded (t ≐ u) = true
bounded (φ ∧̇ ψ) = bounded φ and bounded ψ
bounded (φ ∨̇ ψ) = bounded φ and bounded ψ
```

<!--en-->
Implication is treated in the same way, and falsity gives `true`{.Agda}. Both unbounded quantifiers give `false`{.Agda}, whatever their body. A bounded quantifier gives the answer for its body, since its bound is a term and contains no quantifier.
<!--zh-->
蕴涵的处理方式相同，假给出 `true`{.Agda}。两种无界量词都给出 `false`{.Agda}，无论公式体是什么。有界量词给出其公式体的答案，因为它的界限是词项，不含量词。
<!--ja-->
含意も同じように扱い、偽は `true`{.Agda} を与える。二つの非有界量化子は、本体が何であっても `false`{.Agda} を与える。有界量化子は本体の答えを与える。限界は項であり、量化子を含まないからである。
<!--/-->

```agda
bounded (φ ⇒̇ ψ) = bounded φ and bounded ψ
bounded ⊥̇ = true
bounded (∃̇ φ) = false
bounded (∀̇ φ) = false
bounded (∀̇∈ t φ) = bounded φ
```

<!--en-->
The bounded existential is treated like the bounded universal.

**Lemma** (`and-out`{.Agda}) A true conjunction of Booleans splits into its two parts: an element of `Bool→Type (a and b)`{.Agda} gives elements of `Bool→Type a`{.Agda} and `Bool→Type b`{.Agda}. Split on `a`{.Agda}. If `a`{.Agda} is `false`{.Agda}, then `a and b`{.Agda} computes to `false`{.Agda}, and the input would lie in the empty type. Agda records such a case with the absurd pattern `()`{.Agda}, and the clause needs no right-hand side. If `a`{.Agda} is `true`{.Agda}, then `a and b`{.Agda} computes to `b`{.Agda}: the first component is `tt`{.Agda}, and the input itself is the second. The function is private to this chapter.
<!--zh-->
有界存在量词与有界全称量词的处理方式相同。

**引理** (`and-out`{.Agda}) 为真的布尔合取可以拆成两部分：`Bool→Type (a and b)`{.Agda} 的元素给出 `Bool→Type a`{.Agda} 与 `Bool→Type b`{.Agda} 的元素。对 `a`{.Agda} 分情形。若 `a`{.Agda} 为 `false`{.Agda}，则 `a and b`{.Agda} 计算为 `false`{.Agda}，输入将落在空类型中。Agda 用荒谬模式 (absurd pattern) `()`{.Agda} 记下这种情形，这一子句无须写出等号右边。若 `a`{.Agda} 为 `true`{.Agda}，则 `a and b`{.Agda} 计算为 `b`{.Agda}：第一个分量是 `tt`{.Agda}，第二个分量就是输入本身。这个函数是本章私有的。
<!--ja-->
有界な存在量化子は、有界な全称量化子と同じように扱う。

**補題** (`and-out`{.Agda}) 真であるブール値の連言は二つの部分に分かれる。`Bool→Type (a and b)`{.Agda} の元から、`Bool→Type a`{.Agda} と `Bool→Type b`{.Agda} の元が得られる。`a`{.Agda} について場合分けする。`a`{.Agda} が `false`{.Agda} なら `a and b`{.Agda} は `false`{.Agda} と計算され、入力は空型に属することになる。Agda はこのような場合を absurd パターン `()`{.Agda} で表し、その節には右辺が要らない。`a`{.Agda} が `true`{.Agda} なら `a and b`{.Agda} は `b`{.Agda} と計算される。第一成分は `tt`{.Agda} であり、入力そのものが第二成分である。この関数は本章の中で非公開である。
<!--/-->

```agda
bounded (∃̇∈ t φ) = bounded φ

private
  and-out : (a b : Bool) → Bool→Type (a and b) → Bool→Type a × Bool→Type b
  and-out false b ()
  and-out true b h = tt , h
```

<!--en-->
**Lemma** (`checkΔ₀`{.Agda}) For every formula `φ`{.Agda}, an element of `Bool→Type (bounded φ)`{.Agda} yields a Δ₀ witness for `φ`{.Agda}.
<!--zh-->
**引理** (`checkΔ₀`{.Agda}) 对每条公式 `φ`{.Agda}，`Bool→Type (bounded φ)`{.Agda} 的元素给出 `φ`{.Agda} 的 Δ₀ 见证。
<!--ja-->
**補題** (`checkΔ₀`{.Agda}) すべての論理式 `φ`{.Agda} について、`Bool→Type (bounded φ)`{.Agda} の元から `φ`{.Agda} の Δ₀ の証拠が得られる。
<!--/-->

```agda
checkΔ₀ : ∀ {ℓc} {K : Type ℓc} {n} (φ : Formula K n) → Bool→Type (bounded φ) → Δ₀ φ
```

<!--en-->
**Proof** By recursion on `φ`{.Agda}, with `h`{.Agda} the given element. An atomic formula has its witness outright, and `h`{.Agda} is not needed. For `φ ∧̇ ψ`{.Agda}, the type of `h`{.Agda} computes to `Bool→Type (bounded φ and bounded ψ)`{.Agda}. The lemma `and-out`{.Agda} splits `h`{.Agda} into a pair `p`{.Agda}, whose components serve the recursive calls for `φ`{.Agda} and `ψ`{.Agda}, and `δ-∧`{.Agda} combines the two witnesses.
<!--zh-->
**证明** 对 `φ`{.Agda} 递归，记给定的元素为 `h`{.Agda}。原子公式直接有见证，用不到 `h`{.Agda}。对于 `φ ∧̇ ψ`{.Agda}，`h`{.Agda} 的类型计算为 `Bool→Type (bounded φ and bounded ψ)`{.Agda}。引理 `and-out`{.Agda} 把 `h`{.Agda} 拆成序对 `p`{.Agda}，它的两个分量分别用于对 `φ`{.Agda} 与 `ψ`{.Agda} 的递归调用，再由 `δ-∧`{.Agda} 组合两个见证。
<!--ja-->
**証明** 与えられた元を `h`{.Agda} とし、`φ`{.Agda} についての再帰で構成する。原子論理式にはそのまま証拠があり、`h`{.Agda} は使わない。`φ ∧̇ ψ`{.Agda} では、`h`{.Agda} の型は `Bool→Type (bounded φ and bounded ψ)`{.Agda} と計算される。補題 `and-out`{.Agda} が `h`{.Agda} を対 `p`{.Agda} に分け、その二つの成分が `φ`{.Agda} と `ψ`{.Agda} についての再帰呼び出しに使われる。`δ-∧`{.Agda} が二つの証拠を組み合わせる。
<!--/-->

```agda
checkΔ₀ (t ∈̇ u) h = δ-∈
checkΔ₀ (t ≐ u) h = δ-≐
checkΔ₀ (φ ∧̇ ψ) h = δ-∧ (checkΔ₀ φ (p .fst)) (checkΔ₀ ψ (p .snd))
  where p = and-out (bounded φ) (bounded ψ) h
```

<!--en-->
Disjunction and implication repeat this step with `δ-∨`{.Agda} and `δ-⇒`{.Agda}, and falsity has the witness `δ-⊥`{.Agda}.
<!--zh-->
析取与蕴涵重复这一步，分别用 `δ-∨`{.Agda} 与 `δ-⇒`{.Agda}；假的见证是 `δ-⊥`{.Agda}。
<!--ja-->
選言と含意は、それぞれ `δ-∨`{.Agda} と `δ-⇒`{.Agda} で同じ手順を繰り返す。偽の証拠は `δ-⊥`{.Agda} である。
<!--/-->

```agda
checkΔ₀ (φ ∨̇ ψ) h = δ-∨ (checkΔ₀ φ (p .fst)) (checkΔ₀ ψ (p .snd))
  where p = and-out (bounded φ) (bounded ψ) h
checkΔ₀ (φ ⇒̇ ψ) h = δ-⇒ (checkΔ₀ φ (p .fst)) (checkΔ₀ ψ (p .snd))
  where p = and-out (bounded φ) (bounded ψ) h
checkΔ₀ ⊥̇ h = δ-⊥
```

<!--en-->
For an unbounded quantifier, the type of `h`{.Agda} computes to `Bool→Type false`{.Agda}, which is empty, so the absurd pattern closes the case. For a bounded quantifier with body `φ`{.Agda}, the type of `h`{.Agda} computes to `Bool→Type (bounded φ)`{.Agda}, so `h`{.Agda} passes unchanged to the recursive call, and `δ-∀∈`{.Agda} or `δ-∃∈`{.Agda} adds the quantifier.
<!--zh-->
对于无界量词，`h`{.Agda} 的类型计算为空类型 `Bool→Type false`{.Agda}，所以由荒谬模式结束这一情形。对于公式体为 `φ`{.Agda} 的有界量词，`h`{.Agda} 的类型计算为 `Bool→Type (bounded φ)`{.Agda}，所以 `h`{.Agda} 原样传给递归调用，再由 `δ-∀∈`{.Agda} 或 `δ-∃∈`{.Agda} 加上量词。
<!--ja-->
非有界量化子では、`h`{.Agda} の型は空型 `Bool→Type false`{.Agda} と計算されるので、absurd パターンでこの場合を閉じる。本体が `φ`{.Agda} の有界量化子では、`h`{.Agda} の型は `Bool→Type (bounded φ)`{.Agda} と計算されるので、`h`{.Agda} をそのまま再帰呼び出しに渡し、`δ-∀∈`{.Agda} か `δ-∃∈`{.Agda} で量化子を加える。
<!--/-->

```agda
checkΔ₀ (∃̇ φ) ()
checkΔ₀ (∀̇ φ) ()
checkΔ₀ (∀̇∈ t φ) h = δ-∀∈ (checkΔ₀ φ h)
checkΔ₀ (∃̇∈ t φ) h = δ-∃∈ (checkΔ₀ φ h)
```

<!--en-->
Thus a computed `true`{.Agda} yields a witness. For a formula written out from its constructors, with any terms, `bounded φ`{.Agda} computes to `true`{.Agda} when its quantifiers are bounded, `Bool→Type true`{.Agda} is the unit type, and `checkΔ₀ φ tt`{.Agda} is a Δ₀ witness for `φ`{.Agda} with no constructor written by hand.
<!--zh-->
因此，算出的 `true`{.Agda} 给出见证。对于由构造子写出的公式 (其中的词项任意)，只要量词都有界，`bounded φ`{.Agda} 就计算为 `true`{.Agda}，`Bool→Type true`{.Agda} 是单元类型，于是 `checkΔ₀ φ tt`{.Agda} 就是 `φ`{.Agda} 的 Δ₀ 见证，无须手写任何构造子。
<!--ja-->
したがって、計算された `true`{.Agda} から証拠が得られる。構成子で書き下された論理式では、項が何であっても、量化子がすべて有界なら `bounded φ`{.Agda} は `true`{.Agda} と計算され、`Bool→Type true`{.Agda} は単元型である。そのため `checkΔ₀ φ tt`{.Agda} が `φ`{.Agda} の Δ₀ の証拠となり、構成子を手で書く必要はない。
<!--/-->

<!--en-->
## Σ₁ and Π₁

A formula that is not Δ₀ has unbounded quantifiers. The simplest such formulas say that some objects exist with a bounded property: they put a block of unbounded existential quantifiers in front of a Δ₀ formula. These are the Σ₁ formulas. Dually, the Π₁ formulas put a block of unbounded universal quantifiers in front of a Δ₀ formula.

**Definition** (`Σ₁`{.Agda}) Define the inductive family `Σ₁`{.Agda} over formulas, with values in `Type ℓc`{.Agda} as for `Δ₀`{.Agda}. The constructor `σ-Δ₀`{.Agda} turns a Δ₀ witness into a Σ₁ witness, and `σ-∃`{.Agda} turns a Σ₁ witness for a body of [arity]{.term-ref #arity} `suc n`{.Agda} into one for `∃̇ φ`{.Agda}.
<!--zh-->
## Σ₁ 与 Π₁

不属于 Δ₀ 的公式含有无界量词。这类公式中最简单的，说的是存在一些具有某种有界性质的对象：它们在 Δ₀ 公式前面加一段无界存在量词。这就是 Σ₁ 公式。对偶地，Π₁ 公式在 Δ₀ 公式前面加一段无界全称量词。

**定义** (`Σ₁`{.Agda}) 在公式上定义归纳族 `Σ₁`{.Agda}，其值与 `Δ₀`{.Agda} 一样位于 `Type ℓc`{.Agda}。构造子 `σ-Δ₀`{.Agda} 把 Δ₀ 见证变为 Σ₁ 见证；`σ-∃`{.Agda} 把[元数]{.term-ref #arity}为 `suc n`{.Agda} 的公式体的 Σ₁ 见证变为 `∃̇ φ`{.Agda} 的 Σ₁ 见证。
<!--ja-->
## Σ₁ と Π₁

Δ₀ でない論理式は非有界量化子を含む。そのうち最も単純なものは、ある有界な性質をもつ対象が存在することを述べる。すなわち Δ₀ 論理式の前に非有界な存在量化子の列を置く。これが Σ₁ 論理式である。双対的に、Π₁ 論理式は Δ₀ 論理式の前に非有界な全称量化子の列を置く。

**定義** (`Σ₁`{.Agda}) 論理式の上の帰納的な族 `Σ₁`{.Agda} を、`Δ₀`{.Agda} と同じく `Type ℓc`{.Agda} に値をとるものとして定める。構成子 `σ-Δ₀`{.Agda} は Δ₀ の証拠を Σ₁ の証拠に変え、`σ-∃`{.Agda} は[アリティ]{.term-ref #arity} `suc n`{.Agda} の本体に対する Σ₁ の証拠を `∃̇ φ`{.Agda} に対する Σ₁ の証拠に変える。
<!--/-->

```agda
data Σ₁ {ℓc} {K : Type ℓc} : ∀ {n} → Formula K n → Type ℓc where
  σ-Δ₀ : ∀ {n} {φ : Formula K n} → Δ₀ φ → Σ₁ φ
  σ-∃  : ∀ {n} {φ : Formula K (suc n)} → Σ₁ φ → Σ₁ (∃̇ φ)
```

<!--en-->
Every Σ₁ witness is therefore a finite run of `σ-∃`{.Agda} ending in `σ-Δ₀`{.Agda}: a block of unbounded existentials in front of a Δ₀ formula. No constructor admits a universal quantifier in the block or a connective above it. For instance, `∃̇ φ ∧̇ ∃̇ ψ`{.Agda} has no Σ₁ witness: a conjunction can only receive one through `σ-Δ₀`{.Agda}, and a Δ₀ witness excludes `∃̇`{.Agda}.

**Definition** (`Π₁`{.Agda}) Dually, `π-Δ₀`{.Agda} turns a Δ₀ witness into a Π₁ witness, and `π-∀`{.Agda} adds one unbounded universal quantifier in front of a Π₁ formula.
<!--zh-->
因此，每个 Σ₁ 见证都是有限次 `σ-∃`{.Agda} 后接一个 `σ-Δ₀`{.Agda}：Δ₀ 公式前面的一段无界存在量词。没有构造子允许这段量词中出现全称量词，也没有构造子允许在它上方出现联结词。例如，`∃̇ φ ∧̇ ∃̇ ψ`{.Agda} 没有 Σ₁ 见证：合取只能经由 `σ-Δ₀`{.Agda} 得到见证，而 Δ₀ 见证排除了 `∃̇`{.Agda}。

**定义** (`Π₁`{.Agda}) 对偶地，`π-Δ₀`{.Agda} 把 Δ₀ 见证变为 Π₁ 见证，`π-∀`{.Agda} 则在 Π₁ 公式前面加一个无界全称量词。
<!--ja-->
したがって、Σ₁ の証拠はどれも `σ-∃`{.Agda} の有限回の繰り返しが `σ-Δ₀`{.Agda} で終わるものであり、Δ₀ 論理式の前に置かれた非有界な存在量化子の列を表す。この列に全称量化子を入れる構成子も、列の外側に結合子を置く構成子もない。たとえば `∃̇ φ ∧̇ ∃̇ ψ`{.Agda} には Σ₁ の証拠がない。連言が証拠を得る道は `σ-Δ₀`{.Agda} だけであり、Δ₀ の証拠は `∃̇`{.Agda} を許さないからである。

**定義** (`Π₁`{.Agda}) 双対的に、`π-Δ₀`{.Agda} は Δ₀ の証拠を Π₁ の証拠に変え、`π-∀`{.Agda} は Π₁ 論理式の前に非有界な全称量化子を一つ加える。
<!--/-->

```agda
data Π₁ {ℓc} {K : Type ℓc} : ∀ {n} → Formula K n → Type ℓc where
  π-Δ₀ : ∀ {n} {φ : Formula K n} → Δ₀ φ → Π₁ φ
  π-∀  : ∀ {n} {φ : Formula K (suc n)} → Π₁ φ → Π₁ (∀̇ φ)
```

<!--en-->
## The general hierarchy

Alternating blocks give the higher levels. In the usual presentation, a Σₖ₊₁ formula puts a block of unbounded existentials in front of a Πₖ formula, a Πₖ₊₁ formula puts a block of unbounded universals in front of a Σₖ formula, and Σ₀ and Π₀ are the Δ₀ formulas. Here the classes of all levels form two families, `Σₙ`{.Agda} and `Πₙ`{.Agda}, whose first explicit argument is the level `k : ℕ`{.Agda}; the implicit `n`{.Agda} remains the [arity]{.term-ref #arity} of the formula. An alternation passes from one family to the other, so each family refers to the other. Agda accepts such definitions when they are placed together in one `mutual`{.Agda} block.

**Definition** (`Σₙ`{.Agda}) An element of `Σₙ k φ`{.Agda} is built in three ways. The constructor `σ-Δ₀`{.Agda} places a Δ₀ witness at any level. The constructor `σ-Π`{.Agda} turns an element of `Πₙ k φ`{.Agda} into one of `Σₙ (suc k) φ`{.Agda}, so an alternation raises the level by one. The constructor `σ-∃`{.Agda} adds an unbounded existential at a level of the form `suc k`{.Agda}.
<!--zh-->
## 一般的 Lévy 层谱

交替出现的量词段给出更高的级别。在通常的表述中，Σₖ₊₁ 公式在 Πₖ 公式前面加一段无界存在量词，Πₖ₊₁ 公式在 Σₖ 公式前面加一段无界全称量词，而 Σ₀ 与 Π₀ 就是 Δ₀ 公式。这里把所有级别的类合成两个族 `Σₙ`{.Agda} 与 `Πₙ`{.Agda}，它们的第一个显式参数是级别 `k : ℕ`{.Agda}；隐式的 `n`{.Agda} 仍是公式的[元数]{.term-ref #arity}。一次交替就是从一个族转到另一个族，所以两个族互相引用。Agda 接受这种定义，只要把它们放在同一个 `mutual`{.Agda} 块中。

**定义** (`Σₙ`{.Agda}) `Σₙ k φ`{.Agda} 的元素有三种构造方式。构造子 `σ-Δ₀`{.Agda} 把 Δ₀ 见证放到任意级别。构造子 `σ-Π`{.Agda} 把 `Πₙ k φ`{.Agda} 的元素变为 `Σₙ (suc k) φ`{.Agda} 的元素，所以一次交替使级别加一。构造子 `σ-∃`{.Agda} 在形如 `suc k`{.Agda} 的级别上加一个无界存在量词。
<!--ja-->
## 一般の Lévy 階層

交替する量化子の列が、より高いレベルを与える。通常の定式化では、Σₖ₊₁ 論理式は Πₖ 論理式の前に非有界な存在量化子の列を置き、Πₖ₊₁ 論理式は Σₖ 論理式の前に非有界な全称量化子の列を置く。Σ₀ と Π₀ は Δ₀ 論理式である。ここでは全レベルのクラスを二つの族 `Σₙ`{.Agda} と `Πₙ`{.Agda} にまとめ、その最初の明示的な引数をレベル `k : ℕ`{.Agda} とする。暗黙の `n`{.Agda} は、これまでどおり論理式の[アリティ]{.term-ref #arity}である。交替は一方の族から他方の族へ移ることなので、二つの族は互いを参照する。Agda では、このような定義を一つの `mutual`{.Agda} ブロックにまとめて置けばよい。

**定義** (`Σₙ`{.Agda}) `Σₙ k φ`{.Agda} の元は三通りに作られる。構成子 `σ-Δ₀`{.Agda} は Δ₀ の証拠を任意のレベルに置く。構成子 `σ-Π`{.Agda} は `Πₙ k φ`{.Agda} の元を `Σₙ (suc k) φ`{.Agda} の元に変えるので、交替一回ごとにレベルが一つ上がる。構成子 `σ-∃`{.Agda} は、`suc k`{.Agda} の形のレベルで非有界な存在量化子を一つ加える。
<!--/-->

```agda
mutual
  data Σₙ {ℓc} {K : Type ℓc} : ℕ → ∀ {n} → Formula K n → Type ℓc where
    σ-Δ₀ : ∀ {k n} {φ : Formula K n} → Δ₀ φ → Σₙ k φ
    σ-Π  : ∀ {k n} {φ : Formula K n} → Πₙ k φ → Σₙ (suc k) φ
    σ-∃  : ∀ {k n} {φ : Formula K (suc n)} → Σₙ (suc k) φ → Σₙ (suc k) (∃̇ φ)
```

<!--en-->
**Definition** (`Πₙ`{.Agda}) Dually, `π-Δ₀`{.Agda} places a Δ₀ witness at any level, `π-Σ`{.Agda} turns an element of `Σₙ k φ`{.Agda} into one of `Πₙ (suc k) φ`{.Agda}, and `π-∀`{.Agda} adds an unbounded universal at a level of the form `suc k`{.Agda}.
<!--zh-->
**定义** (`Πₙ`{.Agda}) 对偶地，`π-Δ₀`{.Agda} 把 Δ₀ 见证放到任意级别，`π-Σ`{.Agda} 把 `Σₙ k φ`{.Agda} 的元素变为 `Πₙ (suc k) φ`{.Agda} 的元素，`π-∀`{.Agda} 在形如 `suc k`{.Agda} 的级别上加一个无界全称量词。
<!--ja-->
**定義** (`Πₙ`{.Agda}) 双対的に、`π-Δ₀`{.Agda} は Δ₀ の証拠を任意のレベルに置き、`π-Σ`{.Agda} は `Σₙ k φ`{.Agda} の元を `Πₙ (suc k) φ`{.Agda} の元に変え、`π-∀`{.Agda} は `suc k`{.Agda} の形のレベルで非有界な全称量化子を一つ加える。
<!--/-->

```agda
  data Πₙ {ℓc} {K : Type ℓc} : ℕ → ∀ {n} → Formula K n → Type ℓc where
    π-Δ₀ : ∀ {k n} {φ : Formula K n} → Δ₀ φ → Πₙ k φ
    π-Σ  : ∀ {k n} {φ : Formula K n} → Σₙ k φ → Πₙ (suc k) φ
    π-∀  : ∀ {k n} {φ : Formula K (suc n)} → Πₙ (suc k) φ → Πₙ (suc k) (∀̇ φ)
```

<!--en-->
The level is an upper bound, not an exact count: `σ-Δ₀`{.Agda} and `π-Δ₀`{.Agda} work at every level, and `σ-Π`{.Agda} and `π-Σ`{.Agda} may raise the level without adding a quantifier. An element of `Σₙ k φ`{.Agda} therefore records at most `k`{.Agda} alternating blocks of unbounded quantifiers in front of a Δ₀ formula, and when all `k`{.Agda} blocks occur, the outermost one is existential; for `Πₙ k φ`{.Agda} it is universal. At level `0`{.Agda} only `σ-Δ₀`{.Agda} and `π-Δ₀`{.Agda} apply, since the other constructors produce levels of the form `suc k`{.Agda}. At level `1`{.Agda}, `σ-Π`{.Agda} can only embed an element of `Πₙ 0 φ`{.Agda}, which comes from a Δ₀ witness, so the formulas with an element of `Σₙ 1 φ`{.Agda} are those with a Σ₁ witness; likewise for `Πₙ 1`{.Agda} and `Π₁`{.Agda}.
<!--zh-->
级别是上界，而不是确切的次数：`σ-Δ₀`{.Agda} 与 `π-Δ₀`{.Agda} 在每个级别都可用，`σ-Π`{.Agda} 与 `π-Σ`{.Agda} 可以只抬高级别而不添加量词。因此，`Σₙ k φ`{.Agda} 的元素记录的是 Δ₀ 公式前面至多 `k`{.Agda} 段交替的无界量词；当 `k`{.Agda} 段全部出现时，最外层的一段是存在量词；对 `Πₙ k φ`{.Agda} 而言则是全称量词。在级别 `0`{.Agda}，只有 `σ-Δ₀`{.Agda} 与 `π-Δ₀`{.Agda} 适用，因为其余构造子给出的级别都形如 `suc k`{.Agda}。在级别 `1`{.Agda}，`σ-Π`{.Agda} 只能嵌入 `Πₙ 0 φ`{.Agda} 的元素，而它来自 Δ₀ 见证；所以有 `Σₙ 1 φ`{.Agda} 的元素的公式，正是有 Σ₁ 见证的公式。`Πₙ 1`{.Agda} 与 `Π₁`{.Agda} 同理。
<!--ja-->
レベルは正確な回数ではなく上界である。`σ-Δ₀`{.Agda} と `π-Δ₀`{.Agda} はどのレベルでも使え、`σ-Π`{.Agda} と `π-Σ`{.Agda} は量化子を加えずにレベルだけを上げられる。したがって `Σₙ k φ`{.Agda} の元は、Δ₀ 論理式の前に置かれた、交替する非有界量化子の列を多くとも `k`{.Agda} 個記録する。`k`{.Agda} 個の列がすべて現れるとき、最も外側の列は存在量化子であり、`Πₙ k φ`{.Agda} では全称量化子である。レベル `0`{.Agda} では `σ-Δ₀`{.Agda} と `π-Δ₀`{.Agda} しか使えない。ほかの構成子が与えるレベルはどれも `suc k`{.Agda} の形だからである。レベル `1`{.Agda} では、`σ-Π`{.Agda} が埋め込めるのは `Πₙ 0 φ`{.Agda} の元だけであり、それは Δ₀ の証拠から来る。そのため `Σₙ 1 φ`{.Agda} の元をもつ論理式は、Σ₁ の証拠をもつ論理式にほかならない。`Πₙ 1`{.Agda} と `Π₁`{.Agda} も同様である。
<!--/-->

<!--en-->
## Recap

The Lévy hierarchy is represented by inductive witnesses over formulas. A Δ₀ witness exists only for a formula whose quantifiers are all bounded, because no constructor admits an unbounded quantifier. For a formula written out from its constructors, a Boolean test computes boundedness, and a computed `true`{.Agda} becomes a Δ₀ witness. Σ₁ and Π₁ witnesses add one block of unbounded quantifiers of a single kind in front of a Δ₀ formula. The mutually defined families `Σₙ`{.Agda} and `Πₙ`{.Agda} admit alternating blocks up to their level, which is separate from the [arity]{.term-ref #arity} of the formula. Each witness records the written shape of a formula, not its truth. The next chapter shows that a Δ₀ formula has the same truth value in a transitive substructure as in the whole structure.
<!--zh-->
## 小结

Lévy 层谱由公式上的归纳见证表示。只有量词全都有界的公式才有 Δ₀ 见证，因为没有构造子容纳无界量词。对于由构造子写出的公式，布尔检验计算有界性，算出的 `true`{.Agda} 再变为 Δ₀ 见证。Σ₁ 与 Π₁ 见证在 Δ₀ 公式前面加一段同一种类的无界量词。互定义的族 `Σₙ`{.Agda} 与 `Πₙ`{.Agda} 容纳交替的量词段，段数不超过其级别；级别与公式的[元数]{.term-ref #arity}是两回事。每个见证记录的是公式的写法，而不是它的真假。下一章证明，Δ₀ 公式在传递子结构中的真值与在整个结构中的真值相同。
<!--ja-->
## まとめ

Lévy 階層は、論理式の上の帰納的な証拠で表される。Δ₀ の証拠があるのは量化子がすべて有界な論理式だけである。非有界量化子を受け入れる構成子がないからである。構成子で書き下された論理式については、ブール値の判定が有界性を計算し、計算された `true`{.Agda} が Δ₀ の証拠になる。Σ₁ と Π₁ の証拠は、Δ₀ 論理式の前に一種類の非有界量化子の列を一つ加える。相互に定義された族 `Σₙ`{.Agda} と `Πₙ`{.Agda} は、レベルまでの回数だけ交替する列を受け入れ、このレベルは論理式の[アリティ]{.term-ref #arity}とは別のものである。各証拠が記録するのは論理式の書き方であり、真偽ではない。次章では、Δ₀ 論理式が推移的な部分構造でも構造全体でも同じ真理値をもつことを示す。
<!--/-->
