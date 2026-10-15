```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Semantics
<!--zh-->
# 语义
<!--ja-->
# 意味論
<!--/-->

```agda
open import Base.Prelude using ( Type )
open import FOL.ZFStructure using ( ZFStructure; module Semantic )
open import FOL.Hyperdoctrine using ( TruthValues; Hyperdoctrine; wkₜ )
```

<!--en-->
Fix a structure `𝒮 : ZFStructure ℓ Ω`{.Agda}, whose relations take values in a type `Ω`{.Agda}, and a [truth-value object]{.term-ref #truth-value-object} `𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT`{.Agda} over its carrier. The carrier supplies the objects under discussion, its two relations interpret equality and membership, and `𝒯`{.Agda} supplies the connectives and quantifiers that combine truth values.
<!--zh-->
固定结构 `𝒮 : ZFStructure ℓ Ω`{.Agda}，它的关系取值于类型 `Ω`{.Agda}；再在其载体上固定[真值对象]{.term-ref #truth-value-object} `𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT`{.Agda}。载体提供所讨论的对象，结构的两个关系解释相等与成员关系，`𝒯`{.Agda} 则提供组合真值的联结词与量词。
<!--ja-->
構造 `𝒮 : ZFStructure ℓ Ω`{.Agda} を固定する。その関係は型 `Ω`{.Agda} に値をとる。さらに、その台の上の[真理値対象]{.term-ref #truth-value-object} `𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT`{.Agda} を固定する。台は議論の対象を与え、構造の二つの関係は等号と所属を解釈し、`𝒯`{.Agda} は真理値を組み合わせる結合子と量化子を与える。
<!--/-->

```agda
module FOL.Semantics {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                     (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
```

```agda
open import Base.Prelude
open import FOL.Syntax using
  ( Term; con; var
  ; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->
The semantic hyperdoctrine of the previous chapter already interprets every formula: a formula with `n`{.Agda} variables becomes a predicate, which assigns a truth value to each function `Fin n → S`{.Agda}. Tarski's definition of truth instead reads a formula in a single environment, clause by clause. Once the names and variable positions of a formula have values, which truth value does the formula have? This chapter gives that reading. We first assign values to positions and to constant names, then evaluate terms and define the truth value of a formula clause by clause. We prove that this truth value is the one the semantic hyperdoctrine assigns, and finally describe when a given predicate is expressed by a formula. Giving a formula a truth value does not decide whether the formula holds.

We open the fixed structure, so that its carrier `S`{.Agda} and its relations `≈ˢ`{.Agda} and `∈ˢ`{.Agda} can be used directly, and refer to the truth-value object as `T`{.Agda}, as in the previous chapter. No set-theoretic axiom is assumed of the structure.
<!--zh-->
上一章的语义语境谓词预层已经解释了每条公式：含 `n`{.Agda} 个变元的公式成为一个谓词，为每个函数 `Fin n → S`{.Agda} 指定一个真值。Tarski 的真值定义则在单个环境中逐条子句地读公式。公式中的名字和变元位置有了取值以后，这条公式取什么真值？本章给出这种读法。我们先为位置和常元名指定取值，再求出词项的值，并逐条子句定义公式的真值；然后证明这个真值就是语义语境谓词预层所给的真值，最后说明给定的谓词何时由公式表达。赋予公式真值，并不等于判定它成立。

我们打开已固定的结构，以便直接使用载体 `S`{.Agda} 及关系 `≈ˢ`{.Agda} 和 `∈ˢ`{.Agda}；真值对象与上一章一样记作 `T`{.Agda}。这里不对结构假设任何集合论公理。
<!--ja-->
前章の意味論的なハイパードクトリンは、すでにすべての論理式を解釈している。変数を `n`{.Agda} 個もつ論理式は述語となり、各関数 `Fin n → S`{.Agda} に真理値を割り当てる。一方、Tarski の真理の定義は、論理式を一つの環境で節ごとに読む。論理式の名前と変数位置に値が与えられたとき、その論理式はどの真理値をとるだろうか。本章はこの読み方を与える。まず位置と定数名に値を割り当て、次に項を評価し、論理式の真理値を節ごとに定める。この真理値が意味論的なハイパードクトリンの与える真理値に等しいことを証明し、最後に、与えられた述語がいつ論理式で表されるかを述べる。論理式に真理値を与えることは、その論理式が成り立つかを判定することではない。

固定した構造を開き、台 `S`{.Agda} と関係 `≈ˢ`{.Agda}、`∈ˢ`{.Agda} を直接使えるようにする。真理値対象は前章と同じく `T`{.Agda} と書く。構造には集合論の公理を仮定しない。
<!--/-->

```agda
open ZFStructure 𝒮
private module T = TruthValues 𝒯
```

<!--en-->
## Environments

A variable position says where a value is to be found, but it does not name an object. To read a formula, we supply an object for each available position. For a context of length `n`{.Agda}, we record this assignment as a vector `γ : Vec S n`{.Agda}, whose entry at position `i : Fin n`{.Agda} is the value of the corresponding variable. Such a vector is called an **[environment]{.term-intro #variable-environment}**. The semantic hyperdoctrine records the same data as a function `Fin n → S`{.Agda}; the section on agreement below converts a vector into such a function.

For example, in the environment `a ∷ b ∷ []`{.Agda}, position `0` holds `a`{.Agda} and position `1` holds `b`{.Agda}. A formula may use only one of these positions, refer to the same position several times, or use neither. An environment therefore lists the values available to a formula, not one value for each occurrence of a variable: its length is the length of the context.
<!--zh-->
## 环境

变元位置只说明到哪里取值，并不指定对象。要读一条公式，就得为每个可用位置提供一个对象。对于长度为 `n`{.Agda} 的语境，我们用向量 `γ : Vec S n`{.Agda} 记录这份指派，其位置 `i : Fin n`{.Agda} 处的分量就是相应变元的取值。这样的向量称为**[环境]{.term-intro #variable-environment}**。语义语境谓词预层用函数 `Fin n → S`{.Agda} 记录同样的数据；下文讨论一致性的一节会把向量转换成这样的函数。

例如，在环境 `a ∷ b ∷ []`{.Agda} 中，`0` 号位置存放 `a`{.Agda}，`1` 号位置存放 `b`{.Agda}。一条公式可以只用其中一个位置，可以多次引用同一个位置，也可以两个都不用。因此，环境列出的是公式可用的取值，而不是为变元的每次出现各存一个值：它的长度就是语境的长度。
<!--ja-->
## 環境

変数位置は値を取り出す場所を示すが、対象そのものは指定しない。論理式を読むには、使える各位置に対象を一つずつ与える。長さ `n`{.Agda} の文脈では、この割当をベクトル `γ : Vec S n`{.Agda} で記録する。位置 `i : Fin n`{.Agda} の成分が、対応する変数の値である。このようなベクトルを**[環境]{.term-intro #variable-environment}**と呼ぶ。意味論的なハイパードクトリンは同じデータを関数 `Fin n → S`{.Agda} として記録する。後の一致の節で、ベクトルをそのような関数に変換する。

たとえば環境 `a ∷ b ∷ []`{.Agda} では、`0` 番の位置に `a`{.Agda}、`1` 番の位置に `b`{.Agda} が入る。論理式は一方の位置だけを使っても、同じ位置を何度参照しても、どちらも使わなくてもよい。したがって環境が並べるのは論理式が使える値であり、変数の出現ごとの値ではない。環境の長さは文脈の長さである。
<!--/-->

<!--en-->
## Interpreting terms and formulas

Constant names need values as well. A function `ι : K → S`{.Agda} that assigns a carrier element to each name is called a **[constant interpretation]{.term-intro #constant-interpretation}**. Unlike the values of variables, these values stay fixed when a quantifier extends the environment. With both kinds of values we evaluate terms, then define the truth value of every formula, and finally read a quantified formula in a concrete environment. The submodule `At`{.Agda} fixes `K : Type ℓc`{.Agda} and `ι : K → S`{.Agda} for the first two steps.
<!--zh-->
## 解释词项与公式

常元名也需要取值。为每个名字指定一个载体元素的函数 `ι : K → S`{.Agda} 称为**[常元解释]{.term-intro #constant-interpretation}**。与变元的取值不同，量词扩展环境时，常元的取值保持不变。有了这两种取值，我们先求词项的值，再定义每条公式的真值，最后在一个具体环境中读一条量化公式。子模块 `At`{.Agda} 固定 `K : Type ℓc`{.Agda} 和 `ι : K → S`{.Agda}，供前两步使用。
<!--ja-->
## 項と論理式の解釈

定数名にも値が要る。各名前に台の要素を割り当てる関数 `ι : K → S`{.Agda} を**[定数解釈]{.term-intro #constant-interpretation}**と呼ぶ。変数の値とは異なり、量化子が環境を拡張しても定数の値は変わらない。この二種類の値を使って、まず項を評価し、次にすべての論理式の真理値を定め、最後に具体的な環境で量化された論理式を読む。部分モジュール `At`{.Agda} は、最初の二つの段階のために `K : Type ℓc`{.Agda} と `ι : K → S`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At {ℓc} (K : Type ℓc) (ι : K → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### [Term evaluation]{.term-intro #term-evaluation}

**Definition** (`⟦_⟧`{.Agda}) For a term `t : Term K n`{.Agda} and an environment `γ : Vec S n`{.Agda}, define the carrier element `⟦ t ⟧ γ : S`{.Agda}, read as the value of `t`{.Agda} under `γ`{.Agda}. A constant takes its value from `ι`{.Agda}; a variable takes the entry of `γ`{.Agda} at its position.
<!--zh-->
### [词项求值]{.term-intro #term-evaluation}

**定义** (`⟦_⟧`{.Agda}) 给定词项 `t : Term K n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，定义载体元素 `⟦ t ⟧ γ : S`{.Agda}，读作「`t`{.Agda} 在 `γ`{.Agda} 下的值」。常元从 `ι`{.Agda} 取值；变元取 `γ`{.Agda} 在其位置上的分量。
<!--ja-->
### [項の評価]{.term-intro #term-evaluation}

**定義** (`⟦_⟧`{.Agda}) 項 `t : Term K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、台の要素 `⟦ t ⟧ γ : S`{.Agda} を定める。「`γ`{.Agda} のもとでの `t`{.Agda} の値」と読む。定数の値は `ι`{.Agda} から得て、変数の値はその位置にある `γ`{.Agda} の成分とする。
<!--/-->

```agda
  ⟦_⟧ : ∀ {n} → Term K n → Vec S n → S
  ⟦ con k ⟧ γ = ι k
  ⟦ var i ⟧ γ = lookup i γ
```

<!--en-->
The shared index `n`{.Agda} makes the environment exactly as long as the context of the term. The two kinds of names receive their values independently, just as the object language restricts them independently. If `K`{.Agda} is the carrier itself, `ι = id`{.Agda} lets each element name itself. If `K`{.Agda} is empty, no constant case arises, and every value comes from the environment.

### [Satisfaction]{.term-intro #formula-satisfaction}

**Definition** (`_⊨_`{.Agda}) For an environment `γ : Vec S n`{.Agda} and a formula `φ : Formula K n`{.Agda}, define the truth value `γ ⊨ φ : Ω`{.Agda} by recursion on `φ`{.Agda}. We read it as "`γ`{.Agda} satisfies `φ`{.Agda}". A proof that `φ`{.Agda} holds under `γ`{.Agda} is an element of the underlying proposition `T.⟨ γ ⊨ φ ⟩`{.Agda}. The relation binds more loosely than the extension of a vector, so `x ∷ γ ⊨ φ`{.Agda} is read as `(x ∷ γ) ⊨ φ`{.Agda}.
<!--zh-->
共同的下标 `n`{.Agda} 使环境的长度恰好等于词项的语境长度。两种名字各自取值，正如对象语言中可以分别限制它们。若常元域就是载体本身，取 `ι = id`{.Agda} 便让每个元素以自身为名字；若常元域为空，就不会出现常元情形，所有取值都来自环境。

### [满足关系]{.term-intro #formula-satisfaction}

**定义** (`_⊨_`{.Agda}) 给定环境 `γ : Vec S n`{.Agda} 与公式 `φ : Formula K n`{.Agda}，对 `φ`{.Agda} 递归地定义真值 `γ ⊨ φ : Ω`{.Agda}，读作「`γ`{.Agda} 满足 `φ`{.Agda}」。`φ`{.Agda} 在 `γ`{.Agda} 下成立的证明，就是[底层]{.gloss}命题 `T.⟨ γ ⊨ φ ⟩`{.Agda} 的元素。这个关系比向量的扩展结合得更松，所以 `x ∷ γ ⊨ φ`{.Agda} 读作 `(x ∷ γ) ⊨ φ`{.Agda}。
<!--ja-->
共通の添字 `n`{.Agda} により、環境の長さは項の文脈の長さとちょうど一致する。二種類の名前は互いに独立に値を受け取る。対象言語でもそれらは別々に制限できた。定数域を台そのものにとれば、`ι = id`{.Agda} として各要素を自分自身の名前にできる。定数域が空なら定数の場合は生じず、値はすべて環境から得る。

### [充足関係]{.term-intro #formula-satisfaction}

**定義** (`_⊨_`{.Agda}) 環境 `γ : Vec S n`{.Agda} と論理式 `φ : Formula K n`{.Agda} に対し、真理値 `γ ⊨ φ : Ω`{.Agda} を `φ`{.Agda} についての再帰で定める。「`γ`{.Agda} は `φ`{.Agda} を満たす」と読む。`γ`{.Agda} のもとで `φ`{.Agda} が成り立つことの証明は、基礎命題 `T.⟨ γ ⊨ φ ⟩`{.Agda} の元である。この関係はベクトルの拡張よりも弱く結合するので、`x ∷ γ ⊨ φ`{.Agda} は `(x ∷ γ) ⊨ φ`{.Agda} と読む。
<!--/-->

```agda
  infix 4 _⊨_
  _⊨_ : ∀ {n} → Vec S n → Formula K n → Ω
```

<!--en-->
For an atomic formula, evaluate the two terms and apply the corresponding relation of the structure: `∈̇`{.Agda} uses `∈ˢ`{.Agda}, and `≐`{.Agda} uses `≈ˢ`{.Agda}.
<!--zh-->
对于原子公式，先求出两个词项的值，再应用结构中相应的关系：`∈̇`{.Agda} 对应 `∈ˢ`{.Agda}，`≐`{.Agda} 对应 `≈ˢ`{.Agda}。
<!--ja-->
原子論理式では、まず二つの項を評価し、構造の対応する関係を適用する。`∈̇`{.Agda} には `∈ˢ`{.Agda}、`≐`{.Agda} には `≈ˢ`{.Agda} を使う。
<!--/-->

```agda
  γ ⊨ t ∈̇ u = ⟦ t ⟧ γ ∈ˢ ⟦ u ⟧ γ
  γ ⊨ t ≐ u = ⟦ t ⟧ γ ≈ˢ ⟦ u ⟧ γ
```

<!--en-->
For conjunction, disjunction and implication, read both subformulas in the same environment, then combine the two truth values with the corresponding operation of `T`{.Agda}.
<!--zh-->
对于合取、析取和蕴涵，在同一环境下读两个子公式，再用 `T`{.Agda} 中相应的运算组合所得的两个真值。
<!--ja-->
連言、選言、含意では、二つの部分論理式を同じ環境で読み、得られた二つの真理値を `T`{.Agda} の対応する演算で組み合わせる。
<!--/-->

```agda
  γ ⊨ φ ∧̇ ψ = (γ ⊨ φ) T.∧ (γ ⊨ ψ)
  γ ⊨ φ ∨̇ ψ = (γ ⊨ φ) T.∨ (γ ⊨ ψ)
  γ ⊨ φ ⇒̇ ψ = (γ ⊨ φ) T.⇒ (γ ⊨ ψ)
```

<!--en-->
Falsity is `T.⊥`{.Agda}. An unbounded quantifier lets `x : S`{.Agda} vary and reads its body in the extended environment `x ∷ γ`{.Agda}, with the new value at position `0`. A quantifier of `T`{.Agda} then acts on the resulting family of truth values over `S`{.Agda}: the existential says that the body holds for some value, the universal that it holds for every value.
<!--zh-->
假解释为 `T.⊥`{.Agda}。无界量词让 `x : S`{.Agda} 变动，在扩展后的环境 `x ∷ γ`{.Agda} 中读公式体，新值位于 `0` 号位置。随后由 `T`{.Agda} 的量词作用于所得的 `S`{.Agda} 上的真值族：存在量词说公式体对某个取值成立，全称量词说它对每个取值都成立。
<!--ja-->
偽は `T.⊥`{.Agda} である。非有界量化子は `x : S`{.Agda} を動かし、新しい値を `0` 番の位置に置いた拡張環境 `x ∷ γ`{.Agda} で本体を読む。得られた `S`{.Agda} 上の真理値の族に `T`{.Agda} の量化子を適用する。存在量化子は本体がある値について成り立つことを、全称量化子はすべての値について成り立つことを述べる。
<!--/-->

```agda
  γ ⊨ ⊥̇   = T.⊥
  γ ⊨ ∃̇ φ = T.∃[ (λ x → x ∷ γ ⊨ φ) ]
  γ ⊨ ∀̇ φ = T.∀[ (λ x → x ∷ γ ⊨ φ) ]
```

<!--en-->
For a bounded quantifier, the bound `t`{.Agda} is evaluated in the original environment `γ`{.Agda}; only the body is read in `x ∷ γ`{.Agda}. The universal form asks that membership in the value of `t`{.Agda} imply the body, the existential form that membership and the body hold together.
<!--zh-->
对于有界量词，界限 `t`{.Agda} 在原环境 `γ`{.Agda} 中求值，只有公式体在 `x ∷ γ`{.Agda} 中读。全称形式要求属于 `t`{.Agda} 的值蕴涵公式体成立，存在形式要求成员关系与公式体同时成立。
<!--ja-->
有界量化子では、限界 `t`{.Agda} をもとの環境 `γ`{.Agda} で評価し、本体だけを `x ∷ γ`{.Agda} で読む。全称の形は `t`{.Agda} の値への所属が本体を含意することを求め、存在の形は所属と本体がともに成り立つことを求める。
<!--/-->

```agda
  γ ⊨ ∀̇∈ t φ = T.∀[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.⇒ (x ∷ γ ⊨ φ)) ]
  γ ⊨ ∃̇∈ t φ = T.∃[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.∧ (x ∷ γ ⊨ φ)) ]
```
</div>
</details>

<!--en-->
These clauses give every formula a truth value. Whether the formula holds is a separate question: whether the underlying proposition of that truth value has a proof. The equality sign is read by the structure's relation `≈ˢ`{.Agda}, which need not be Agda's path equality. Negation and truth need no clauses of their own, because the object language defines them from implication and falsity. Disjunction and existence are those of `T`{.Agda}, and they are eliminated only into truth values (`T.∨-elim`{.Agda}, `T.∃-elim`{.Agda}). In the null propositions, which give the strong form, they are sheaf existentials; in the stable reading they are double negations. In general, a proof of a disjunction therefore provides no chosen side as data, and a proof of an existential provides no witness as data.

### Reading a quantified formula

The new position in the body of a quantifier now receives a value. Take the outer environment `γ = a ∷ []`{.Agda}. Extending it by `x`{.Agda} gives `x ∷ a ∷ []`{.Agda}: the old value is kept, and its position moves from `0` to `1`. The figure repeats the position diagram of the object language, now with the values supplied by an environment.
<!--zh-->
这些子句为每条公式给出一个真值。公式是否成立是另一个问题：这个真值的[底层]{.gloss}命题是否有证明。相等记号由结构的关系 `≈ˢ`{.Agda} 解释，它不必是 Agda 的路径相等。否定与真不需要单独的子句，因为对象语言用蕴涵与假定义它们。析取与存在量化取自 `T`{.Agda}，它们只消去到真值中 (`T.∨-elim`{.Agda}、`T.∃-elim`{.Agda})。在给出强形式的零化命题中，它们是层化存在量化；在稳定读法中，它们是双重否定。因此，一般而言，析取的证明并不以数据形式给出选中的一侧，存在量化的证明也不以数据形式给出见证。

### 读懂量化公式

量词在公式体中新增的位置，现在有了取值。以外层环境 `γ = a ∷ []`{.Agda} 为例，用 `x`{.Agda} 扩展后得到 `x ∷ a ∷ []`{.Agda}：原来的值保留下来，它的位置从 `0` 移到 `1`。下图重画对象语言中的位置图，这次由环境提供各位置的值。
<!--ja-->
これらの節は、すべての論理式に真理値を与える。論理式が成り立つかどうかは別の問題であり、その真理値の基礎命題に証明があるかどうかである。等号は構造の関係 `≈ˢ`{.Agda} で読み、これは Agda のパスによる等しさとは限らない。否定と真には独自の節が要らない。対象言語がそれらを含意と偽から定義しているからである。選言と存在は `T`{.Agda} のものであり、真理値へのみ除去される (`T.∨-elim`{.Agda}、`T.∃-elim`{.Agda})。強い形を与える零化命題では、それらは層化存在量化であり、安定な読み方では二重否定である。そのため一般には、選言の証明は選んだ側をデータとして与えず、存在の証明は証人をデータとして与えない。

### 量化された論理式を読む

量化子の本体に加わった位置にも、これで値が入る。外側の環境を `γ = a ∷ []`{.Agda} とすると、`x`{.Agda} で拡張した環境は `x ∷ a ∷ []`{.Agda} になる。もとの値はそのまま残り、その位置が `0` から `1` に移る。次の図は対象言語の位置の図を、環境が与える値とともに描き直したものである。
<!--/-->

<figure class="book-diagram quantifier-context-figure" id="fig-semantics-environment" aria-describedby="fig-semantics-environment-caption">
<div class="diagram-framed">
<div class="quantifier-context-scene" aria-hidden="true">
<svg class="quantifier-context-geometry" viewBox="0 0 360 275" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape quantifier-context-space" x="28" y="105" width="112" height="112"/>
<rect class="diagram-space-shape quantifier-context-space" x="205" y="74" width="126" height="174"/>
<path class="diagram-guide quantifier-context-divider" d="M218 162 H318"/>
<path class="diagram-map-line quantifier-context-old-path" d="M110 161 C159 161 167 205 247 205"/>
<path class="diagram-map-tip quantifier-context-old-tip" d="M238 199 L248 205 L238 211"/>
<path class="diagram-map-line quantifier-context-new-path" d="M187 98 C215 99 217 128 247 128"/>
<path class="diagram-map-tip quantifier-context-new-tip" d="M238 122 L248 128 L238 134"/>
<circle class="diagram-point quantifier-context-insert" cx="169" cy="98" r="18"/>
<circle class="diagram-point quantifier-context-old-node" cx="85" cy="161" r="25"/>
<circle class="diagram-point quantifier-context-new-node" cx="273" cy="128" r="25"/>
<circle class="diagram-point quantifier-context-old-node" cx="273" cy="205" r="25"/>
</svg>
<span class="quantifier-context-label quantifier-context-heading" style="left:23.33%;top:16.36%">$\gamma$</span>
<span class="quantifier-context-label quantifier-context-heading" style="left:74.17%;top:16.36%">$x\mathbin{∷}\gamma$</span>
<span class="quantifier-context-label quantifier-context-plus" style="left:46.94%;top:35.64%">$+$</span>
<span class="quantifier-context-label quantifier-context-value" style="left:23.61%;top:58.55%">$a$</span>
<span class="quantifier-context-label quantifier-context-value quantifier-context-new-value" style="left:75.83%;top:46.55%">$x$</span>
<span class="quantifier-context-label quantifier-context-value" style="left:75.83%;top:74.55%">$a$</span>
<span class="quantifier-context-label quantifier-context-index" style="left:13.05%;top:58.55%">$0$</span>
<span class="quantifier-context-label quantifier-context-index" style="left:87.5%;top:46.55%">$0$</span>
<span class="quantifier-context-label quantifier-context-index" style="left:87.5%;top:74.55%">$1$</span>
</div>
</div>
<figcaption id="fig-semantics-environment-caption">
<!--en-->
The extended environment puts the quantified value at position `0` and keeps the old value at position `1`
<!--zh-->
扩展后的环境把量化的取值放在 `0` 号位置，把原有取值保留在 `1` 号位置
<!--ja-->
拡張した環境では、量化する値が `0` 番に入り、もとの値は `1` 番に残る
<!--/-->
</figcaption>
</figure>

<!--en-->
For a concrete body, take `var zero ∈̇ var (suc zero)`{.Agda}. In the extended environment it means `x ∈ˢ a`{.Agda}. Prefixing `∀̇`{.Agda} gives the truth value that every carrier element belongs to `a`{.Agda}; prefixing `∃̇`{.Agda} gives the truth value that some carrier element belongs to `a`{.Agda}. The example determines what each formula says, not whether it holds.

In a bounded quantifier, the bound still refers to the outer environment. In `∀̇∈ (var zero) φ`{.Agda}, the bound denotes `a`{.Agda}, while position `0` inside `φ`{.Agda} denotes `x`{.Agda}. This is why the satisfaction clause evaluates the bound in `γ`{.Agda} rather than in `x ∷ γ`{.Agda}.
<!--zh-->
取具体的公式体 `var zero ∈̇ var (suc zero)`{.Agda}，它在扩展环境中的含义是 `x ∈ˢ a`{.Agda}。在前面加上 `∀̇`{.Agda}，得到「每个载体元素都属于 `a`{.Agda}」这一真值；加上 `∃̇`{.Agda}，得到「某个载体元素属于 `a`{.Agda}」这一真值。这个例子确定的是每条公式说什么，而不是它是否成立。

有界量词的界限仍然指向外层环境。在 `∀̇∈ (var zero) φ`{.Agda} 中，界限指的是 `a`{.Agda}，而 `φ`{.Agda} 内的 `0` 号位置指的是 `x`{.Agda}。正因为如此，满足关系的子句在 `γ`{.Agda} 而不是 `x ∷ γ`{.Agda} 中求界限的值。
<!--ja-->
具体的な本体として `var zero ∈̇ var (suc zero)`{.Agda} をとる。拡張した環境では、その意味は `x ∈ˢ a`{.Agda} である。前に `∀̇`{.Agda} を付ければ、台のすべての要素が `a`{.Agda} に属するという真理値が得られ、`∃̇`{.Agda} を付ければ、台のある要素が `a`{.Agda} に属するという真理値が得られる。この例で定まるのは各論理式が何を述べるかであり、それが成り立つかどうかではない。

有界量化子の限界は、外側の環境を指したままである。`∀̇∈ (var zero) φ`{.Agda} の限界は `a`{.Agda} を指すが、`φ`{.Agda} の内部の `0` 番の位置は `x`{.Agda} を指す。そのため充足関係の節は、限界の値を `x ∷ γ`{.Agda} ではなく `γ`{.Agda} で求める。
<!--/-->

<!--en-->
## Agreement with the hyperdoctrine

The structure, the truth-value object and a constant interpretation `ι`{.Agda} also determine the semantic hyperdoctrine `Semantic`{.Agda} of the previous chapter. It interprets a formula with `n`{.Agda} variables by a predicate, which assigns a truth value in `Ω`{.Agda} to each environment, there a function `Fin n → S`{.Agda}. Satisfaction reads the same formula at a vector. Do the two readings give the same truth value? The submodule `Agree`{.Agda} proves that they do, for every constant interpretation. Through this agreement, the results proved for every hyperdoctrine, such as the substitution lemma, apply to satisfaction.
<!--zh-->
## 与语境谓词预层的一致性

结构、真值对象与常元解释 `ι`{.Agda} 还确定了上一章的语义语境谓词预层 `Semantic`{.Agda}。它把含 `n`{.Agda} 个变元的公式解释为一个谓词，为每个环境指定 `Ω`{.Agda} 中的一个真值；那里的环境是函数 `Fin n → S`{.Agda}。满足关系则在向量处读同一条公式。两种读法给出的真值相同吗？子模块 `Agree`{.Agda} 证明，对每个常元解释都是如此。借助这种一致性，对一切语境谓词预层证明的结果，例如代入引理，都适用于满足关系。
<!--ja-->
## ハイパードクトリンとの一致

構造、真理値対象、定数解釈 `ι`{.Agda} は、前章の意味論的なハイパードクトリン `Semantic`{.Agda} も定める。それは変数を `n`{.Agda} 個もつ論理式を、各環境に `Ω`{.Agda} の真理値を割り当てる述語として解釈する。そこでの環境は関数 `Fin n → S`{.Agda} である。充足関係は、同じ論理式をベクトルで読む。二つの読み方は同じ真理値を与えるだろうか。部分モジュール `Agree`{.Agda} は、どの定数解釈についてもそうであることを証明する。この一致により、すべてのハイパードクトリンについて証明した結果、たとえば代入補題が、充足関係にも適用できる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Agree {ℓc} (K : Type ℓc) (ι : K → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside the module, we open `At K ι`{.Agda} for satisfaction and write `H`{.Agda} for `Semantic 𝒮 𝒯 ι`{.Agda}. Its environments, their extension and its term evaluation are `H.Env`{.Agda}, `H.cons`{.Agda} and `H.⟦_⟧ₜ`{.Agda}. We write `HD`{.Agda} for the hyperdoctrine `H.hyperdoctrine`{.Agda}, whose interpretation of formulas is `HD.⟦_⟧`{.Agda}.

**Construction** (`look`{.Agda}) For a vector `γ : Vec S n`{.Agda}, the environment `look γ`{.Agda} of the hyperdoctrine sends each position `i`{.Agda} to the entry `lookup i γ`{.Agda}.
<!--zh-->
在模块内部，我们为满足关系打开 `At K ι`{.Agda}，并把 `Semantic 𝒮 𝒯 ι`{.Agda} 记作 `H`{.Agda}。它的环境、环境的扩展与词项求值分别是 `H.Env`{.Agda}、`H.cons`{.Agda} 与 `H.⟦_⟧ₜ`{.Agda}。我们把语境谓词预层 `H.hyperdoctrine`{.Agda} 记作 `HD`{.Agda}，它对公式的解释是 `HD.⟦_⟧`{.Agda}。

**构造** (`look`{.Agda}) 给定向量 `γ : Vec S n`{.Agda}，语境谓词预层的环境 `look γ`{.Agda} 把每个位置 `i`{.Agda} 送到分量 `lookup i γ`{.Agda}。
<!--ja-->
モジュールの中では、充足関係のために `At K ι`{.Agda} を開き、`Semantic 𝒮 𝒯 ι`{.Agda} を `H`{.Agda} と書く。その環境、環境の拡張、項の評価は、それぞれ `H.Env`{.Agda}、`H.cons`{.Agda}、`H.⟦_⟧ₜ`{.Agda} である。ハイパードクトリン `H.hyperdoctrine`{.Agda} を `HD`{.Agda} と書き、その論理式の解釈は `HD.⟦_⟧`{.Agda} である。

**構成** (`look`{.Agda}) ベクトル `γ : Vec S n`{.Agda} に対し、ハイパードクトリンの環境 `look γ`{.Agda} は各位置 `i`{.Agda} を成分 `lookup i γ`{.Agda} へ送る。
<!--/-->

```agda
  open At K ι
  module H = Semantic 𝒮 𝒯 ι
  private module HD = Hyperdoctrine H.hyperdoctrine

  look : ∀ {n} → Vec S n → H.Env n
  look γ i = lookup i γ
```

<!--en-->
Three lemmas, private to the module, relate the two forms of environments and the two evaluations of terms. Each holds by definition once its argument is split into cases.

**Lemma** (`look-cons`{.Agda}) Extending `look γ`{.Agda} by `x`{.Agda} gives `look (x ∷ γ)`{.Agda}. Both functions give `x`{.Agda} at position `zero`{.Agda} and `lookup i γ`{.Agda} at position `suc i`{.Agda}, and function extensionality joins the two cases.
<!--zh-->
下面三个引理是模块私有的，它们把两种形式的环境以及词项的两种求值联系起来。每个引理在对参数分情形后都按定义成立。

**引理** (`look-cons`{.Agda}) 用 `x`{.Agda} 扩展 `look γ`{.Agda}，得到 `look (x ∷ γ)`{.Agda}。两个函数在位置 `zero`{.Agda} 处都给出 `x`{.Agda}，在位置 `suc i`{.Agda} 处都给出 `lookup i γ`{.Agda}，再由函数外延性合并这两种情形。
<!--ja-->
次の三つの補題はモジュールの中で非公開であり、二つの形の環境と、項の二通りの評価を結び付ける。どれも引数を場合分けすれば定義どおりに成り立つ。

**補題** (`look-cons`{.Agda}) `look γ`{.Agda} を `x`{.Agda} で拡張すると `look (x ∷ γ)`{.Agda} になる。二つの関数は位置 `zero`{.Agda} ではどちらも `x`{.Agda} を、位置 `suc i`{.Agda} ではどちらも `lookup i γ`{.Agda} を与え、関数外延性が二つの場合をまとめる。
<!--/-->

```agda
  private
    look-cons : ∀ {n} (x : S) (γ : Vec S n) → H.cons x (look γ) ≡ look (x ∷ γ)
    look-cons x γ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
**Lemma** (`ev-look`{.Agda}) Evaluating a term in the hyperdoctrine at `look γ`{.Agda} gives its value under `γ`{.Agda}. A constant is interpreted by `ι`{.Agda} in both evaluations, and a variable is looked up in both.
<!--zh-->
**引理** (`ev-look`{.Agda}) 在语境谓词预层中于 `look γ`{.Agda} 处对词项求值，得到它在 `γ`{.Agda} 下的值。两种求值都用 `ι`{.Agda} 解释常元，都通过查找给出变元的值。
<!--ja-->
**補題** (`ev-look`{.Agda}) ハイパードクトリンで項を `look γ`{.Agda} において評価すると、`γ`{.Agda} のもとでの値が得られる。どちらの評価でも定数は `ι`{.Agda} で解釈され、変数は参照される。
<!--/-->

```agda
    ev-look : ∀ {n} (t : Term K n) (γ : Vec S n) → H.⟦ t ⟧ₜ (look γ) ≡ ⟦ t ⟧ γ
    ev-look (con c) γ = refl
    ev-look (var i) γ = refl
```

<!--en-->
**Lemma** (`ev-wk-look`{.Agda}) The weakened term `wkₜ t`{.Agda}, evaluated at `look γ`{.Agda} extended by `x`{.Agda}, has the value of `t`{.Agda} under `γ`{.Agda}. Weakening shifts every variable past the new position `0`, so the value `x`{.Agda} stored there is never read.
<!--zh-->
**引理** (`ev-wk-look`{.Agda}) 弱化后的词项 `wkₜ t`{.Agda} 在用 `x`{.Agda} 扩展的 `look γ`{.Agda} 处求值，得到的就是 `t`{.Agda} 在 `γ`{.Agda} 下的值。弱化把每个变元移过新的 `0` 号位置，所以存放在那里的值 `x`{.Agda} 从不被读取。
<!--ja-->
**補題** (`ev-wk-look`{.Agda}) 弱化した項 `wkₜ t`{.Agda} を `x`{.Agda} で拡張した `look γ`{.Agda} で評価した値は、`γ`{.Agda} のもとでの `t`{.Agda} の値である。弱化はすべての変数を新しい `0` 番の位置の先へずらすので、そこに置かれた値 `x`{.Agda} は読まれない。
<!--/-->

```agda
    ev-wk-look : ∀ {n} (t : Term K n) (x : S) (γ : Vec S n) → H.⟦ wkₜ t ⟧ₜ (H.cons x (look γ)) ≡ ⟦ t ⟧ γ
    ev-wk-look (con c) x γ = refl
    ev-wk-look (var i) x γ = refl
```

<!--en-->
**Lemma** (`agree`{.Agda}) For every formula `φ : Formula K n`{.Agda} and every vector `γ : Vec S n`{.Agda}, the hyperdoctrine's interpretation of `φ`{.Agda} at `look γ`{.Agda} is `γ ⊨ φ`{.Agda}. The equality is a path in `Ω`{.Agda}, Agda's equality of truth values, not the structure's relation `≈ˢ`{.Agda}.
<!--zh-->
**引理** (`agree`{.Agda}) 对每条公式 `φ : Formula K n`{.Agda} 与每个向量 `γ : Vec S n`{.Agda}，语境谓词预层对 `φ`{.Agda} 的解释在 `look γ`{.Agda} 处的值就是 `γ ⊨ φ`{.Agda}。这里的相等是 `Ω`{.Agda} 中的路径，即 Agda 中真值的相等，而不是结构的关系 `≈ˢ`{.Agda}。
<!--ja-->
**補題** (`agree`{.Agda}) すべての論理式 `φ : Formula K n`{.Agda} とすべてのベクトル `γ : Vec S n`{.Agda} について、ハイパードクトリンによる `φ`{.Agda} の解釈の `look γ`{.Agda} での値は `γ ⊨ φ`{.Agda} である。この等しさは `Ω`{.Agda} のパス、すなわち Agda における真理値の等しさであり、構造の関係 `≈ˢ`{.Agda} ではない。
<!--/-->

```agda
  agree : ∀ {n} (φ : Formula K n) (γ : Vec S n) → HD.⟦ φ ⟧ (look γ) ≡ (γ ⊨ φ)
```

<!--en-->
**Proof** By induction on `φ`{.Agda}, for an arbitrary `γ`{.Agda}. For an atomic formula, both sides apply the same relation of the structure to the values of two terms, so the goal becomes the equality of those values, which `ev-look`{.Agda} supplies for each term.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，`γ`{.Agda} 任意。对于原子公式，两边都把结构的同一个关系应用于两个词项的值，所以目标化为这些值的相等，而 `ev-look`{.Agda} 对每个词项给出这一相等。
<!--ja-->
**証明** 任意の `γ`{.Agda} について、`φ`{.Agda} についての帰納法で示す。原子論理式では、両辺とも構造の同じ関係を二つの項の値に適用するので、ゴールはそれらの値の等しさとなり、`ev-look`{.Agda} が各項についてそれを与える。
<!--/-->

```agda
  agree (t ∈̇ u) γ = cong₂ _∈ˢ_ (ev-look t γ) (ev-look u γ)
  agree (t ≐ u) γ = cong₂ _≈ˢ_ (ev-look t γ) (ev-look u γ)
```

<!--en-->
For a connective, both sides combine the readings of the two parts with the same operation of `T`{.Agda}, so the induction hypotheses for the parts give the goal by congruence. Falsity is `T.⊥`{.Agda} on both sides, so `refl`{.Agda} proves it.
<!--zh-->
对于联结词，两边都用 `T`{.Agda} 的同一个运算组合两部分的读法，所以两部分的归纳假设经同余给出目标。假在两边都是 `T.⊥`{.Agda}，由 `refl`{.Agda} 证明。
<!--ja-->
結合子では、両辺とも二つの部分の読みを `T`{.Agda} の同じ演算で組み合わせるので、部分についての帰納法の仮定から合同性によってゴールが得られる。偽は両辺とも `T.⊥`{.Agda} なので、`refl`{.Agda} で証明できる。
<!--/-->

```agda
  agree (φ ∧̇ ψ) γ = cong₂ T._∧_ (agree φ γ) (agree ψ γ)
  agree (φ ∨̇ ψ) γ = cong₂ T._∨_ (agree φ γ) (agree ψ γ)
  agree (φ ⇒̇ ψ) γ = cong₂ T._⇒_ (agree φ γ) (agree ψ γ)
  agree ⊥̇ γ = refl
```

<!--en-->
For `∃̇ φ`{.Agda}, both sides apply `T.∃[_]`{.Agda} to a function of `x : S`{.Agda}, so by function extensionality the goal becomes the equality of the two bodies at each `x`{.Agda}. The left body reads `HD.⟦ φ ⟧`{.Agda} at `look γ`{.Agda} extended by `x`{.Agda}. The lemma `look-cons`{.Agda} rewrites this environment to `look (x ∷ γ)`{.Agda}, and the induction hypothesis at the vector `x ∷ γ`{.Agda} gives `x ∷ γ ⊨ φ`{.Agda}. The universal quantifier is the same with `T.∀[_]`{.Agda}.
<!--zh-->
对于 `∃̇ φ`{.Agda}，两边都把 `T.∃[_]`{.Agda} 作用于 `x : S`{.Agda} 的函数，所以由函数外延性，目标化为两个公式体在每个 `x`{.Agda} 处的相等。左边的公式体在用 `x`{.Agda} 扩展的 `look γ`{.Agda} 处读 `HD.⟦ φ ⟧`{.Agda}。引理 `look-cons`{.Agda} 把这个环境改写为 `look (x ∷ γ)`{.Agda}，再由向量 `x ∷ γ`{.Agda} 处的归纳假设得到 `x ∷ γ ⊨ φ`{.Agda}。全称量词的情形相同，只是换成 `T.∀[_]`{.Agda}。
<!--ja-->
`∃̇ φ`{.Agda} では、両辺とも `x : S`{.Agda} の関数に `T.∃[_]`{.Agda} を適用するので、関数外延性により、ゴールは各 `x`{.Agda} での二つの本体の等しさとなる。左辺の本体は、`x`{.Agda} で拡張した `look γ`{.Agda} で `HD.⟦ φ ⟧`{.Agda} を読む。補題 `look-cons`{.Agda} がこの環境を `look (x ∷ γ)`{.Agda} に書き換え、ベクトル `x ∷ γ`{.Agda} での帰納法の仮定が `x ∷ γ ⊨ φ`{.Agda} を与える。全称量化子も `T.∀[_]`{.Agda} で同様である。
<!--/-->

```agda
  agree (∃̇ φ) γ = cong T.∃[_] (funExt λ x → cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
  agree (∀̇ φ) γ = cong T.∀[_] (funExt λ x → cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
```

<!--en-->
For `∀̇∈ t φ`{.Agda}, the body at each `x`{.Agda} is an implication whose hypothesis is the guard. In the hyperdoctrine, the guard says that `x`{.Agda} belongs to the value of the weakened bound `wkₜ t`{.Agda} in the extended environment; `ev-wk-look`{.Agda} rewrites that value to `⟦ t ⟧ γ`{.Agda}, the bound used by satisfaction. The conclusion is treated as in the unbounded case, and congruence of `T._⇒_`{.Agda} joins the two parts.
<!--zh-->
对于 `∀̇∈ t φ`{.Agda}，每个 `x`{.Agda} 处的公式体是一个以守卫为前提的蕴涵。在语境谓词预层中，守卫说 `x`{.Agda} 属于弱化后的界限 `wkₜ t`{.Agda} 在扩展环境中的值；`ev-wk-look`{.Agda} 把这个值改写为满足关系所用的界限 `⟦ t ⟧ γ`{.Agda}。结论部分按无界情形处理，再由 `T._⇒_`{.Agda} 的同余合并两部分。
<!--ja-->
`∀̇∈ t φ`{.Agda} では、各 `x`{.Agda} での本体は、ガードを仮定とする含意である。ハイパードクトリンでは、ガードは `x`{.Agda} が弱化した限界 `wkₜ t`{.Agda} の拡張環境での値に属することを述べる。`ev-wk-look`{.Agda} はその値を、充足関係が使う限界 `⟦ t ⟧ γ`{.Agda} に書き換える。結論の部分は非有界の場合と同じく扱い、`T._⇒_`{.Agda} の合同性で二つの部分を合わせる。
<!--/-->

```agda
  agree (∀̇∈ t φ) γ = cong T.∀[_] (funExt λ x →
    cong₂ T._⇒_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
```

<!--en-->
The bounded existential is the same, with `T._∧_`{.Agda} in place of `T._⇒_`{.Agda}. Thus the two readings agree on every formula.
<!--zh-->
有界存在量词的情形相同，只是用 `T._∧_`{.Agda} 代替 `T._⇒_`{.Agda}。因此两种读法在每条公式上都一致。
<!--ja-->
有界な存在量化子も同様であり、`T._⇒_`{.Agda} の代わりに `T._∧_`{.Agda} を使う。したがって二つの読み方は、すべての論理式で一致する。
<!--/-->

```agda
  agree (∃̇∈ t φ) γ = cong T.∃[_] (funExt λ x →
    cong₂ T._∧_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
```

</div>
</details>

<!--en-->
## Predicates presented by formulas

So far we have started from a formula and obtained its truth value. Conversely, a predicate may be given first, and we may ask for a formula that expresses it. Let a type `A`{.Agda} index the cases under consideration; it need not be the carrier. Given `predicate : A → Ω`{.Agda}, a presentation keeps one formula fixed and supplies an environment for each `a : A`{.Agda}.

**Definition** (`FormulaPredicate`{.Agda}) For a type `A`{.Agda}, a constant interpretation `ι : K → S`{.Agda} and a predicate `predicate : A → Ω`{.Agda}, a formula presentation of `predicate`{.Agda} consists of an arity, a formula of that arity, an environment for each index, and a proof that at every index the truth value of the formula is the given one. Its constructor is `presented`{.Agda}.
<!--zh-->
## 由公式呈现的谓词

到这里，我们都是从公式出发，求出它的真值。反过来，也可以先给定谓词，再寻找表达它的公式。设类型 `A`{.Agda} 为所讨论的各个情形提供指标，它不必是载体。给定 `predicate : A → Ω`{.Agda}，一份呈现固定同一条公式，并为每个 `a : A`{.Agda} 提供一个环境。

**定义** (`FormulaPredicate`{.Agda}) 给定类型 `A`{.Agda}、常元解释 `ι : K → S`{.Agda} 与谓词 `predicate : A → Ω`{.Agda}，`predicate`{.Agda} 的一份公式呈现由以下数据组成：一个元数、该元数的一条公式、每个指标对应的环境，以及在每个指标处公式的真值都等于给定真值的证明。它的构造子是 `presented`{.Agda}。
<!--ja-->
## 論理式によって提示される述語

ここまでは論理式から出発し、その真理値を求めてきた。逆に、述語を先に与え、それを表す論理式を求めることもできる。型 `A`{.Agda} が考察する場合の添字を与えるとする。`A`{.Agda} は台でなくてもよい。`predicate : A → Ω`{.Agda} が与えられたとき、提示は一つの論理式を固定し、各 `a : A`{.Agda} に環境を一つずつ与える。

**定義** (`FormulaPredicate`{.Agda}) 型 `A`{.Agda}、定数解釈 `ι : K → S`{.Agda}、述語 `predicate : A → Ω`{.Agda} に対し、`predicate`{.Agda} の論理式による提示は、アリティ、そのアリティの論理式、各添字に対応する環境、および各添字で論理式の真理値が与えられた真理値に等しいことの証明からなる。構成子は `presented`{.Agda} である。
<!--/-->

```agda
record FormulaPredicate {ℓa ℓc} (A : Type ℓa) (K : Type ℓc)
                        (ι : K → S) (predicate : A → Ω)
    : Type (ℓ-max ℓa (ℓ-max ℓc (ℓ-max ℓ ℓΩ))) where
  constructor presented
```

<!--en-->
The four fields record these components in order. The arity `arity`{.Agda} counts the available variable positions, as the index `n`{.Agda} did above. In `reading`{.Agda}, the local module name `I`{.Agda} stands for `At K ι`{.Agda}, so `environment a I.⊨ formula`{.Agda} is the truth value of the formula in the environment assigned to `a`{.Agda}.
<!--zh-->
下面四个字段依次记录这些数据。元数 `arity`{.Agda} 与前面的下标 `n`{.Agda} 一样，计算可用的变元位置。在 `reading`{.Agda} 中，局部模块名 `I`{.Agda} 代表 `At K ι`{.Agda}，所以 `environment a I.⊨ formula`{.Agda} 是公式在指派给 `a`{.Agda} 的环境中的真值。
<!--ja-->
次の四つのフィールドが、これらのデータを順に記録する。アリティ `arity`{.Agda} は、これまでの添字 `n`{.Agda} と同じく、使える変数位置の数を数える。`reading`{.Agda} の中では局所的なモジュール名 `I`{.Agda} が `At K ι`{.Agda} を表すので、`environment a I.⊨ formula`{.Agda} は `a`{.Agda} に割り当てた環境での論理式の真理値である。
<!--/-->

```agda
  field
    arity       : ℕ
    formula     : Formula K arity
    environment : A → Vec S arity
    reading     : (a : A) → let module I = At K ι in predicate a ≡ (environment a I.⊨ formula)
```

<!--en-->
For example, fix `a : S`{.Agda} and consider the predicate `λ x → x ∈ˢ a`{.Agda} on the carrier. It is presented by the formula `var zero ∈̇ var (suc zero)`{.Agda} with the environment `x ∷ a ∷ []`{.Agda} at each `x`{.Agda}. The arity is two, although the predicate has one argument: the environment supplies both the argument and the fixed object `a`{.Agda}. Satisfaction computes to the predicate itself, so `reading`{.Agda} is `refl`{.Agda} at each `x`{.Agda}.

The predicate and the constant interpretation are parameters of the record, not fields. The field `reading`{.Agda} is a path between two truth values in `Ω`{.Agda}. Applying `T.⟨_⟩`{.Agda} gives a path between their underlying propositions, along which a proof of the predicate transports to a proof of satisfaction, and back. Neither the formula nor the environments need be unique.
<!--zh-->
例如，固定 `a : S`{.Agda}，考虑载体上的谓词 `λ x → x ∈ˢ a`{.Agda}。公式 `var zero ∈̇ var (suc zero)`{.Agda} 配上每个 `x`{.Agda} 处的环境 `x ∷ a ∷ []`{.Agda}，就呈现了这个谓词。谓词只有一个参数，元数却是二：环境既提供这个参数，也提供固定的对象 `a`{.Agda}。满足关系计算后就是谓词本身，所以 `reading`{.Agda} 在每个 `x`{.Agda} 处都是 `refl`{.Agda}。

待呈现的谓词与常元解释是记录的参数，不是字段。字段 `reading`{.Agda} 是 `Ω`{.Agda} 中两个真值之间的路径。作用 `T.⟨_⟩`{.Agda} 后，得到它们的[底层]{.gloss}命题之间的路径；沿这条路径，谓词的证明可以转换为满足关系的证明，也可以反向转换。公式与环境都不必唯一。
<!--ja-->
たとえば `a : S`{.Agda} を固定し、台の上の述語 `λ x → x ∈ˢ a`{.Agda} を考える。論理式 `var zero ∈̇ var (suc zero)`{.Agda} に、各 `x`{.Agda} での環境 `x ∷ a ∷ []`{.Agda} を組み合わせれば、この述語が提示される。述語の引数は一つだが、アリティは二である。環境がその引数と固定した対象 `a`{.Agda} の両方を与えるからである。充足関係を計算するとそのまま述語になるので、`reading`{.Agda} は各 `x`{.Agda} で `refl`{.Agda} である。

提示する述語と定数解釈はレコードのパラメータであり、フィールドではない。フィールド `reading`{.Agda} は `Ω`{.Agda} の二つの真理値を結ぶパスである。`T.⟨_⟩`{.Agda} を適用すると基礎命題を結ぶパスが得られ、それに沿って述語の証明を充足関係の証明へ移すことも、その逆もできる。論理式や環境は一意である必要はない。
<!--/-->

<!--en-->
## Recap

A constant interpretation and an environment give every term a value in the carrier. The two relations of the structure and the operations of the truth-value object then give every formula a truth value, clause by clause. A quantifier varies the value at the new position `0` and keeps the outer environment, while the bound of a bounded quantifier is read in the outer environment. This truth value is the one the semantic hyperdoctrine assigns, so the results proved for hyperdoctrines apply to satisfaction. A formula presentation records a formula and environments whose truth values form a given predicate. These meanings assume no set-theoretic axiom, and they do not yet say which formulas hold in a particular structure. The next chapter returns to the written formulas and classifies them by their unbounded quantifiers.
<!--zh-->
## 小结

常元解释与环境为每个词项给出载体中的值；结构的两个关系与真值对象的运算再逐条子句为每条公式给出真值。量词改变新的 `0` 号位置上的取值，保留外层环境；有界量词的界限则在外层环境中读。这个真值就是语义语境谓词预层所给的真值，所以对语境谓词预层证明的结果都适用于满足关系。公式呈现记录一条公式和一族环境，它们的真值构成给定的谓词。这些含义不假设任何集合论公理，也还没有说明在某个具体结构中哪些公式成立。下一章回到公式的写法，按无界量词给公式分类。
<!--ja-->
## まとめ

定数解釈と環境は、すべての項に台の中の値を与える。構造の二つの関係と真理値対象の演算は、節ごとにすべての論理式に真理値を与える。量化子は新しい `0` 番の位置の値を動かし、外側の環境を保つ。有界量化子の限界は外側の環境で読む。この真理値は意味論的なハイパードクトリンが与える真理値なので、ハイパードクトリンについて証明した結果は充足関係にも適用できる。論理式による提示は、真理値が与えられた述語をなすような論理式と環境の族を記録する。これらの意味は集合論の公理を仮定せず、特定の構造でどの論理式が成り立つかはまだ述べない。次章では書かれた論理式に戻り、非有界量化子によって分類する。
<!--/-->
