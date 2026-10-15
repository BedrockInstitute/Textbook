```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.ZFStructure where
```

<!--en-->
# Structures
<!--zh-->
# 结构
<!--ja-->
# 構造
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; Ω♯; ⟨_⟩♯; isSetHProp♯; Ω♯⁺≡; Ω♯≡; ∣_∣♯; rec♯; isSheaf; extract; module Connectives )
open import Base.InternalClassical using ( _∨̄_; ∃̄[∶]-syntax; null→stable )
open import FOL.Syntax using ( Term; con; var )
open import FOL.Hyperdoctrine
  using ( Subst; _⟨_⟩ₜ; wkₜ; wk; ⇑; TruthValues; Hyperdoctrine; Morphism )
```

<!--en-->

The chapter on syntax told us which claims about sets can be written, and the preceding chapter what a notion of truth must provide to interpret them. Neither says what the claims are about. Before asking whether a written claim holds, we must decide what objects its expressions can refer to and how to test the two basic claims: that two objects are equal or that one belongs to the other. A **[structure]{.term-ref #structure}** supplies those choices.

This chapter specifies the data of a structure and reads its relations in a truth-value object, which yields a hyperdoctrine and, for some truth-value objects, the unique witnesses of existentials as data. It then restricts a structure to the objects satisfying a chosen property, and finally compares two structures along a map between their carriers. No set-theoretic axiom is assumed here.
<!--zh-->

语法一章规定了关于集合的陈述可以怎样写，上一章又规定了解释这些陈述的真值概念需要提供什么，但两者都还没有说明陈述谈论的是什么。要讨论一条陈述是否成立，首先要选定它所谈论的对象，再为「两个对象相等」和「一个对象属于另一个」给出解释。这些数据合在一起，就构成一个**[结构]{.term-ref #structure}**。

本章先定义结构，再用真值对象读出它的关系，由此得到一个语境谓词预层；在某些真值对象中，存在量化的唯一见证还能作为数据取出。接着把对象的范围限制为满足某种性质的那些对象，构造相应的[限制结构]{.term-ref #structure}，最后沿载体之间的映射比较两个结构。整个过程不假设任何集合论公理。
<!--ja-->

構文の章では集合についてどのような主張を書けるかを定め、前章ではそれを解釈する真理の概念が何を備えるべきかを定めた。しかし、主張が何について述べるのかはまだ決めていない。書かれた主張の意味を定めるには、そこで指す対象の範囲と、二つの基本的な関係、すなわち対象どうしの等しさと所属をどう判定するかを選ぶ必要がある。その選択を与えるのが**[構造]{.term-ref #structure}**である。

本章ではまず構造に必要なデータを定め、その関係を真理値対象で読んでハイパードクトリンを得る。真理値対象によっては、存在量化の一意な証人をデータとして取り出すこともできる。続いて、ある性質を満たす対象だけに[制限した構造]{.term-ref #structure}を作り、最後に台の間の写像に沿って二つの構造を比べる。ここでは集合論の公理を仮定しない。
<!--/-->

<!--en-->
## Carrier and relations

In the [object language]{.term-ref #object-language}, joining two terms by [_≐_](FOL.Syntax.html#Formula._≐_){.Agda} or by [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} yields [formulas]{.term-ref #object-formula}, not yet propositions that can be proved. To interpret them, choose a type `S` of objects and two relations on it. We write `𝒮` for the resulting structure and `x`, `y` for elements of its **carrier** `S`. The superscript `ˢ` marks the relations supplied by `𝒮`.

Why supply an equality relation instead of using Agda's path equality `x ≡ y`{.Agda}? The object-language equality sign needs an interpretation of its own. The field `x ≈ˢ y`{.Agda} can assign a truth value even when no path `x ≡ y`{.Agda} is given. At this stage the field is just a binary relation; we have not required the laws of equality or any compatibility with membership.
<!--zh-->
## 载体与关系

在[对象语言]{.term-ref #object-language}中，用 [_≐_](FOL.Syntax.html#Formula._≐_){.Agda} 或 [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} 连接两个词项，得到的是[公式]{.term-ref #object-formula}，还不是可以证明的命题。要解释它们，先选定一个类型 `S`，用它的元素表示所讨论的对象，再在 `S` 上给出相等与成员关系。类型 `S` 称为结构的**载体**。我们把整个结构记作 `𝒮`，把载体中的元素记作 `x`、`y`；关系记号上的 `ˢ` 则表示该关系由 `𝒮` 提供。

为什么相等关系也要单独给出，而不直接采用 Agda 的路径相等 `x ≡ y`{.Agda}？因为[对象语言]{.term-ref #object-language}中的相等记号可以有自己的解释，不必预先等同于路径相等。结构中的 `x ≈ˢ y`{.Agda} 给出一个真值，并不要求先有一条路径 `x ≡ y`{.Agda}。在这个定义中，`≈ˢ`{.Agda} 只是一个二元关系：我们既不要求它满足相等关系的定律，也不要求它与成员关系相容。
<!--ja-->
## 台と関係

[対象言語]{.term-ref #object-language}で二つの項を [_≐_](FOL.Syntax.html#Formula._≐_){.Agda} や [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} で結んだものは[論理式]{.term-ref #object-formula}であり、まだ証明できる命題ではない。その意味を定めるには、対象の型 `S` と、その上の二つの関係を選ぶ。得られる構造を `𝒮`、その**台** `S` の元を `x`、`y` と書く。上付きの `ˢ` は、関係が構造 `𝒮` から与えられることを示す。

等号の関係まで別に与え、Agda のパス等式 `x ≡ y`{.Agda} をそのまま使わないのはなぜか。[対象言語]{.term-ref #object-language}の等号には独自の解釈が必要だからである。パス `x ≡ y`{.Agda} が与えられていなくても、フィールド `x ≈ˢ y`{.Agda} は真理値を与えられる。この段階では単なる二項関係であり、等号の法則も、所属との整合性もまだ要求しない。
<!--/-->

<!--en-->
**Definition** (`ZFStructure`{.Agda}) A [structure]{.term-intro #structure} at carrier level `ℓ` is a `record`{.Agda} that takes a truth-value type `Ω` as a parameter. Its fields are a carrier `S : Type ℓ`{.Agda}, a proof that `S` is an h-set, and two relations `S → S → Ω`{.Agda} for equality and membership. The level of `Ω` need not equal `ℓ`. Keeping this underlying definition general lets us choose the truth values separately. No laws for either relation are assumed.
<!--zh-->
**定义** (`ZFStructure`{.Agda}) 给定载体的等级 `ℓ` 和真值类型 `Ω`，用 `record`{.Agda} 定义[结构]{.term-intro #structure}。其字段包括载体 `S : Type ℓ`{.Agda}、`S` 为 h-集合的证明，以及两个类型为 `S → S → Ω`{.Agda} 的关系，分别解释相等与成员关系。`Ω` 的等级不必与 `ℓ` 相同。这样，[底层]{.gloss}定义保持一般性，真值类型可以独立选择。两种关系都不附加任何定律。
<!--ja-->
**定義** (`ZFStructure`{.Agda}) 台がレベル `ℓ` にある[構造]{.term-intro #structure}は、真理値の型 `Ω` を引数に取るレコードである。フィールドは台 `S : Type ℓ`{.Agda}、`S` が h-集合である証明、および等号と所属を解釈する二つの `S → S → Ω`{.Agda} 型の関係である。`Ω` のレベルは `ℓ` と一致しなくてもよい。基礎となる定義をこのように一般的に保ち、具体的な真理値は別に選ぶ。この時点で二つの関係には法則を課さない。
<!--/-->

```agda
record ZFStructure (ℓ : Level) {ℓΩ : Level} (Ω : Type ℓΩ)
  : Type (ℓ-max (ℓ-suc ℓ) ℓΩ) where
  field
    S         : Type ℓ
    isSetS    : isSet S
```

<!--en-->
The remaining fields give a truth value for any two carrier elements, taken in order. The value `x ∈ˢ y`{.Agda} belongs to `Ω`{.Agda}; a formula built by [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} in the chapter on syntax is still a piece of syntax. The `record`{.Agda} does not yet say how [terms]{.term-ref #object-term} denote elements, nor whether either relation obeys a set-theoretic axiom.
<!--zh-->
余下两个字段各自接收两个载体元素，并返回一个真值。因此，`x ∈ˢ y`{.Agda} 是 `Ω`{.Agda} 中的一个值，而语法一章用 [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} 构成的公式只是一段语法。这个 `record`{.Agda} 只提供载体和关系，不规定[词项]{.term-ref #object-term}怎样指代载体元素，也不要求两种关系满足集合论公理。
<!--ja-->
残る二つのフィールドは、台の元の組ごとに真理値を与える。`x ∈ˢ y`{.Agda} の値は `Ω`{.Agda} に属するが、構文の章で [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} から作る論理式はまだ構文にすぎない。このレコードは、[項]{.term-ref #object-term}が台の元をどう指すかも、二つの関係が集合論の公理を満たすかどうかも定めない。
<!--/-->

```agda
    _≈ˢ_ _∈ˢ_ : S → S → Ω

  infix 20 _≈ˢ_ _∈ˢ_
```

<!--en-->
The name `ZFStructure`{.Agda} identifies the language whose symbols are to be interpreted, not a [model]{.term-ref #model} already satisfying ZF. One could, for example, use natural numbers as the carrier and interpret the membership field by their usual order. That supplies the required data, but certainly does not prove the ZF axioms.
<!--zh-->
`ZFStructure`{.Agda} 这个名字表明它解释的是集合论语言，并不表示它已经是 ZF [模型]{.term-ref #model}。例如，可以用自然数作载体，用通常的大小关系解释成员关系。即使提供了定义所要求的全部数据，也不能仅凭这些数据断言 ZF 公理成立。
<!--ja-->
`ZFStructure`{.Agda} という名前は解釈する記号が集合論の言語に属することを示すのであって、すでに ZF の[モデル]{.term-ref #model}であるという意味ではない。たとえば自然数を台とし、通常の大小関係を所属のフィールドに入れても、ここで必要なデータはそろう。しかしそれだけで ZF の公理が証明されるわけではない。
<!--/-->

<!--en-->
## Truth values and interpretation

A structure gives a truth value to each atomic claim about two of its elements. To interpret every formula, these values must also be combined by connectives and quantified over the carrier, and a [truth-value object]{.term-ref #truth-value-object} provides exactly this. With one, a structure determines a [hyperdoctrine]{.term-ref #hyperdoctrine}: a predicate in a context assigns a truth value to each assignment of carrier elements to its variables, and every operation is computed at each assignment separately, as in Tarski's definition of truth. We first give the two truth-value objects in which this book reads its structures, then fix one to name the proofs of membership and define transitive classes, and finally construct the semantic hyperdoctrine of a structure.

### Two truth-value objects

This book reads its structures in two truth-value objects: the null propositions `Ω♯⁺ ℓ`{.Agda}, with disjunction and existence as sheaf existentials, and the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}, with disjunction and existence as double negations. In both, the quantifiers range over types at the level `ℓ-suc ℓ`{.Agda} of the propositions, so both are given for every carrier in `Type (ℓ-suc ℓ)`{.Agda}. The connectives do not depend on the carrier; only the quantifiers do. The two objects are not two logics. The second is the stable reading, the logic in which the book states set theory. The first gives the strong form of its propositions, which constructions provide and which implies the stable one.

**Construction** (`sheafTruth`{.Agda}) For a carrier `S : Type (ℓ-suc ℓ)`{.Agda}, define the truth-value object `sheafTruth S`{.Agda} whose truth values are the null propositions `Ω♯⁺ ℓ`{.Agda}. They form a set by `isSetHProp♯`{.Agda}. The underlying type of a truth value is `⟨_⟩♯`{.Agda}, and truth values with equivalent underlying types are equal by `Ω♯⁺≡`{.Agda}. The connectives are those of `Connectives`{.Agda}, so disjunction is `_∨̃_`{.Agda}, the sheaf existential of a sum.
<!--zh-->
## 真值与解释

结构为关于其中两个元素的每条原子陈述给出一个真值。要解释所有公式，还要用联结词组合这些真值，并在载体上作量化，而[真值对象]{.term-ref #truth-value-object}提供的正是这些运算。有了真值对象，结构就确定一个[语境谓词预层]{.term-ref #hyperdoctrine}：语境中的谓词给变元的每一种载体元素取值方式指派一个真值，每个运算都在每一种取值方式上分别计算，与 Tarski 的真值定义相同。我们先给出本书读结构所用的两个真值对象，再固定其中一个，为成员关系的证明命名并定义传递类，最后构造结构的语义语境谓词预层。

### 两个真值对象

本书用两个真值对象读结构：零化命题 `Ω♯⁺ ℓ`{.Agda}，其析取与存在是层化存在量化；稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}，其析取与存在是双重否定。两者的量化都在命题所在的等级 `ℓ-suc ℓ`{.Agda} 的类型上取值，所以两者都对 `Type (ℓ-suc ℓ)`{.Agda} 中的每个载体给出。联结词不依赖载体，只有量化依赖载体。这两个真值对象并不是两种逻辑。第二个是稳定读法，即本书陈述集合论所用的逻辑。第一个给出其命题的强形式，强形式由构造提供，并推出稳定的形式。

**构造** (`sheafTruth`{.Agda}) 给定载体 `S : Type (ℓ-suc ℓ)`{.Agda}，定义真值对象 `sheafTruth S`{.Agda}，其真值是零化命题 `Ω♯⁺ ℓ`{.Agda}。这些真值由 `isSetHProp♯`{.Agda} 构成集合。真值的底层类型是 `⟨_⟩♯`{.Agda}，底层类型等价的真值由 `Ω♯⁺≡`{.Agda} 相等。联结词取自 `Connectives`{.Agda}，所以析取是 `_∨̃_`{.Agda}，即和类型的层化存在量化。
<!--ja-->
## 真理値と解釈

構造は、その二つの元についての原子的な主張のそれぞれに真理値を与える。すべての論理式を解釈するには、これらの真理値を結合子で組み合わせ、台の上で量化しなければならない。それを与えるのが[真理値対象]{.term-ref #truth-value-object}である。真理値対象があれば、構造は[ハイパードクトリン]{.term-ref #hyperdoctrine}を定める。文脈の述語は、変数への台の元の割り当てのそれぞれに真理値を与え、各演算は割り当てごとに別々に計算される。これは Tarski の真理の定義と同じである。まず本書が構造を読む二つの真理値対象を与え、次にその一つを固定して所属の証明に名前を付け、推移的クラスを定義し、最後に構造の意味論的なハイパードクトリンを構成する。

### 二つの真理値対象

本書は二つの真理値対象で構造を読む。一つは零化命題 `Ω♯⁺ ℓ`{.Agda} で、選言と存在は層化存在量化である。もう一つは安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} で、選言と存在は二重否定である。どちらでも量化は命題のレベル `ℓ-suc ℓ`{.Agda} の型の上を動くので、どちらも `Type (ℓ-suc ℓ)`{.Agda} のすべての台に対して与えられる。結合子は台によらず、量化だけが台による。この二つの真理値対象は二つの論理ではない。二つ目は安定な読み方、すなわち本書が集合論を述べる論理である。一つ目はその命題の強い形を与える。強い形は構成が与えるものであり、安定な形を導く。

**構成** (`sheafTruth`{.Agda}) 台 `S : Type (ℓ-suc ℓ)`{.Agda} に対し、零化命題 `Ω♯⁺ ℓ`{.Agda} を真理値とする真理値対象 `sheafTruth S`{.Agda} を定める。これらの真理値は `isSetHProp♯`{.Agda} によって集合をなす。真理値の基礎型は `⟨_⟩♯`{.Agda} であり、基礎型が同値な真理値は `Ω♯⁺≡`{.Agda} によって等しい。結合子は `Connectives`{.Agda} のものなので、選言は直和型の層化存在量化 `_∨̃_`{.Agda} である。
<!--/-->

```agda
sheafTruth : ∀ {ℓ} (S : Type (ℓ-suc ℓ)) → TruthValues S (Ω♯⁺ ℓ) (ℓ-suc ℓ)
sheafTruth {ℓ} S = record
  { isSetΩ = isSetHProp♯ ℓ (ℓ-suc ℓ) ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → ⟨ a .fst ⟩isProp
  ; Ω-ext = Ω♯⁺≡ ; ⊤ = ⊤ ; ⊥ = ⊥ ; _∧_ = _∧_ ; _∨_ = _∨̃_ ; _⇒_ = _⇒_
```

<!--en-->
Truth is proved by `tt*`{.Agda} and falsity eliminates by `⊥*-rec`{.Agda}. Conjunction is introduced by a pair and eliminated by its projections.
<!--zh-->
真由 `tt*`{.Agda} 证明，假由 `⊥*-rec`{.Agda} 消去。合取由序对引入，由两个投影消去。
<!--ja-->
真は `tt*`{.Agda} で証明され、偽は `⊥*-rec`{.Agda} で除去される。連言は対で導入され、二つの射影で除去される。
<!--/-->

```agda
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec ; ∧-in = _,_ ; ∧-fst = λ p → p .fst ; ∧-snd = λ p → p .snd
```

<!--en-->
Disjunction is a sheaf existential. Its injections apply `∣_∣♯`{.Agda} to `inl`{.Agda} and `inr`{.Agda}. To eliminate it into a truth value `c`{.Agda}, split the sum by cases with `⊎-rec f g`{.Agda} and apply `rec♯`{.Agda}, which needs the nullness `c .snd`{.Agda} of the target.
<!--zh-->
析取是层化存在量化。它的两个注入把 `∣_∣♯`{.Agda} 作用于 `inl`{.Agda} 与 `inr`{.Agda}。要把析取消去到真值 `c`{.Agda} 中，先用 `⊎-rec f g`{.Agda} 对和类型分情形，再应用 `rec♯`{.Agda}；后者需要目标的零化性 `c .snd`{.Agda}。
<!--ja-->
選言は層化存在量化である。二つの導入は `∣_∣♯`{.Agda} を `inl`{.Agda} と `inr`{.Agda} に適用する。選言を真理値 `c`{.Agda} へ除去するには、`⊎-rec f g`{.Agda} で直和型を場合分けし、`rec♯`{.Agda} を適用する。`rec♯`{.Agda} には行き先の零化性 `c .snd`{.Agda} が要る。
<!--/-->

```agda
  ; ∨-inl = λ a → ∣ inl a ∣♯ ; ∨-inr = λ b → ∣ inr b ∣♯
  ; ∨-elim = λ {c = c} f g → rec♯ (c .fst) (c .snd) (⊎-rec f g)
```

<!--en-->
Implication is the function type, so it is introduced and eliminated by the identity. For a family `f`{.Agda} over the carrier `S`{.Agda}, the existential and universal quantifiers are the sheaf existential `∃̃[ x ∶ S ] f x`{.Agda} and the dependent function type `∀[ x ∶ S ] f x`{.Agda} of `Connectives`{.Agda}.
<!--zh-->
蕴涵就是函数类型，所以它的引入与消去都是恒等函数。对载体 `S`{.Agda} 上的族 `f`{.Agda}，存在量化与全称量化是 `Connectives`{.Agda} 中的层化存在量化 `∃̃[ x ∶ S ] f x`{.Agda} 与依值函数类型 `∀[ x ∶ S ] f x`{.Agda}。
<!--ja-->
含意は関数型なので、導入も除去も恒等関数である。台 `S`{.Agda} 上の族 `f`{.Agda} に対し、存在量化と全称量化は `Connectives`{.Agda} の層化存在量化 `∃̃[ x ∶ S ] f x`{.Agda} と依存関数型 `∀[ x ∶ S ] f x`{.Agda} である。
<!--/-->

```agda
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = λ f → ∃̃[ x ∶ S ] f x ; ∀[_] = λ f → ∀[ x ∶ S ] f x
```

<!--en-->
The existential is introduced by `∣_∣♯`{.Agda} applied to a witness and its property, and eliminated by `rec♯`{.Agda}, like disjunction. The universal quantifier is introduced and eliminated by the identity. The connectives and quantifiers used above come from `Connectives {ℓ}`{.Agda}, whose tests are the irrefutable propositions at level `ℓ`{.Agda}.
<!--zh-->
存在量化由 `∣_∣♯`{.Agda} 作用于见证及其性质而引入，与析取一样由 `rec♯`{.Agda} 消去。全称量化的引入与消去都是恒等函数。上面用到的联结词与量化取自 `Connectives {ℓ}`{.Agda}，其中作为检验的不可反驳命题位于等级 `ℓ`{.Agda}。
<!--ja-->
存在量化は、証人とその性質に `∣_∣♯`{.Agda} を適用して導入され、選言と同じく `rec♯`{.Agda} で除去される。全称量化の導入と除去は恒等関数である。上で使った結合子と量化は、検査とする反論不能な命題をレベル `ℓ`{.Agda} にとった `Connectives {ℓ}`{.Agda} による。
<!--/-->

```agda
  ; ∃-intro = λ x fx → ∣ x , fx ∣♯
  ; ∃-elim = λ {c = c} f → rec♯ (c .fst) (c .snd) (λ p → f (p .fst) (p .snd))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }
  where open Connectives {ℓ}
```

<!--en-->
The second object takes the truth values of the [stable reading]{.term-ref #stable-reading}. They are tested at their own level `ℓ-suc ℓ`{.Agda}, so each of them is stable: a double negation of a truth value already proves it (`null→stable`{.Agda}). The eliminations of this object use nothing else.

**Construction** (`stableTruth`{.Agda}) For a carrier `S : Type (ℓ-suc ℓ)`{.Agda}, define the truth-value object `stableTruth S`{.Agda} whose truth values are the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}. The underlying type is again `⟨_⟩♯`{.Agda}, and truth values with equivalent underlying types are equal by `Ω♯≡`{.Agda}. Each connective applies a type former and reflects the result into the truth values. For truth, falsity, conjunction and implication the type former already gives a truth value, so they are `⊤`{.Agda}, `⊥`{.Agda}, `_∧_`{.Agda} and `_⇒_`{.Agda} of `Connectives`{.Agda} with both levels at `ℓ-suc ℓ`{.Agda}. A sum of truth values is in general not even a proposition, so disjunction is `_∨̄_`{.Agda}, the reflection of the sum of the two underlying types.
<!--zh-->
第二个真值对象采用[稳定读法]{.term-ref #stable-reading}的真值。这些真值在自身等级 `ℓ-suc ℓ`{.Agda} 上接受检验，所以每个真值都是稳定的：一个真值的双重否定已经证明它 (`null→stable`{.Agda})。这个真值对象的消去规则只用到这一点。

**构造** (`stableTruth`{.Agda}) 给定载体 `S : Type (ℓ-suc ℓ)`{.Agda}，定义真值对象 `stableTruth S`{.Agda}，其真值是稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}。底层类型仍是 `⟨_⟩♯`{.Agda}，底层类型等价的真值由 `Ω♯≡`{.Agda} 相等。每个联结词先应用一个类型构造，再把结果反射到真值中。对真、假、合取与蕴涵，类型构造本身已经给出真值，所以它们就是两个等级都为 `ℓ-suc ℓ`{.Agda} 的 `Connectives`{.Agda} 中的 `⊤`{.Agda}、`⊥`{.Agda}、`_∧_`{.Agda} 与 `_⇒_`{.Agda}。真值的和类型一般连命题都不是，所以析取是 `_∨̄_`{.Agda}，即两个底层类型之和类型的反射。
<!--ja-->
二つ目の真理値対象は、[安定な読み方]{.term-ref #stable-reading}の真理値をとる。それらは自分のレベル `ℓ-suc ℓ`{.Agda} で検査されるので、どれも安定である。真理値の二重否定がすでにその真理値を証明する (`null→stable`{.Agda})。この真理値対象の除去則が使うのはこれだけである。

**構成** (`stableTruth`{.Agda}) 台 `S : Type (ℓ-suc ℓ)`{.Agda} に対し、安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} を真理値とする真理値対象 `stableTruth S`{.Agda} を定める。基礎型はやはり `⟨_⟩♯`{.Agda} であり、基礎型が同値な真理値は `Ω♯≡`{.Agda} によって等しい。各結合子は型の構成を適用し、その結果を真理値へ反射する。真、偽、連言、含意では型の構成がすでに真理値を与えるので、それらは二つのレベルをともに `ℓ-suc ℓ`{.Agda} とした `Connectives`{.Agda} の `⊤`{.Agda}、`⊥`{.Agda}、`_∧_`{.Agda}、`_⇒_`{.Agda} である。真理値の直和型は一般に命題ですらないので、選言は `_∨̄_`{.Agda}、すなわち二つの基礎型の直和型の反射である。
<!--/-->

```agda
stableTruth : ∀ {ℓ} (S : Type (ℓ-suc ℓ)) → TruthValues S (Ω♯ (ℓ-suc ℓ)) (ℓ-suc ℓ)
stableTruth {ℓ} S = record
  { isSetΩ = isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ) ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → ⟨ a .fst ⟩isProp
  ; Ω-ext = Ω♯≡ ; ⊤ = ⊤ ; ⊥ = ⊥ ; _∧_ = _∧_ ; _⇒_ = _⇒_
  ; _∨_ = _∨̄_
```

<!--en-->
Truth, falsity and conjunction obey the laws of the type formers, as before.
<!--zh-->
真、假与合取和前面一样服从类型构造的规律。
<!--ja-->
真、偽、連言は、前と同じく型の構成の法則に従う。
<!--/-->

```agda
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec ; ∧-in = _,_ ; ∧-fst = λ p → p .fst ; ∧-snd = λ p → p .snd
```

<!--en-->
A proof of the disjunction refutes every refutation of the sum. The left injection refutes a refutation `k`{.Agda} of the sum by applying it to `inl a`{.Agda}, and the right injection by applying it to `inr b`{.Agda}. To eliminate a disjunction `nn`{.Agda} into a truth value `c`{.Agda}, it suffices by `null→stable`{.Agda} to derive a contradiction from a refutation `nc`{.Agda} of `c`{.Agda}. Composed with `f`{.Agda} and `g`{.Agda}, the refutation `nc`{.Agda} refutes both summands and hence the sum, and `nn`{.Agda} refutes that refutation.
<!--zh-->
析取的证明反驳和类型的每个反驳。左注入把和类型的反驳 `k`{.Agda} 作用于 `inl a`{.Agda}，从而反驳它；右注入则作用于 `inr b`{.Agda}。要把析取 `nn`{.Agda} 消去到真值 `c`{.Agda} 中，由 `null→stable`{.Agda}，只需从 `c`{.Agda} 的一个反驳 `nc`{.Agda} 推出矛盾。把 `nc`{.Agda} 与 `f`{.Agda}、`g`{.Agda} 复合，就反驳了和类型的两个分支，从而反驳了和类型，而 `nn`{.Agda} 又反驳这个反驳。
<!--ja-->
選言の証明は、直和型のあらゆる反駁を反駁する。左の導入は直和型の反駁 `k`{.Agda} を `inl a`{.Agda} に適用して反駁し、右の導入は `inr b`{.Agda} に適用する。選言 `nn`{.Agda} を真理値 `c`{.Agda} へ除去するには、`null→stable`{.Agda} により、`c`{.Agda} の反駁 `nc`{.Agda} から矛盾を導けば足りる。`nc`{.Agda} を `f`{.Agda} と `g`{.Agda} に合成すれば直和型の両方の場合が反駁され、したがって直和型が反駁される。`nn`{.Agda} はその反駁を反駁する。
<!--/-->

```agda
  ; ∨-inl = λ a k → k (inl a) ; ∨-inr = λ b k → k (inr b)
  ; ∨-elim = λ {c = c} f g nn → null→stable c λ nc → nn (⊎-rec (λ x → nc (f x)) (λ y → nc (g y)))
```

<!--en-->
Implication is the function type, as in the strong form. For a family `f`{.Agda} over the carrier `S`{.Agda}, existence is `∃̄[ x ∶ S ] f x`{.Agda}, the reflection of the Σ type of witnesses. The universal quantifier is the dependent function type `∀[ x ∶ S ] f x`{.Agda} of `Connectives`{.Agda}, which is already a truth value.
<!--zh-->
蕴涵和强形式中一样是函数类型。对载体 `S`{.Agda} 上的族 `f`{.Agda}，存在是 `∃̄[ x ∶ S ] f x`{.Agda}，即见证的 Σ 类型的反射。全称量化是 `Connectives`{.Agda} 中的依值函数类型 `∀[ x ∶ S ] f x`{.Agda}，它本身已经是真值。
<!--ja-->
含意は強い形と同じく関数型である。台 `S`{.Agda} 上の族 `f`{.Agda} に対し、存在は `∃̄[ x ∶ S ] f x`{.Agda}、すなわち証人の Σ 型の反射である。全称量化は `Connectives`{.Agda} の依存関数型 `∀[ x ∶ S ] f x`{.Agda} であり、それ自体がすでに真理値である。
<!--/-->

```agda
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = λ f → ∃̄[ x ∶ S ] f x ; ∀[_] = λ f → ∀[ x ∶ S ] f x
```

<!--en-->
The existential is introduced by applying a refutation `k`{.Agda} of the Σ type to the pair of a witness and its property, and eliminated exactly like disjunction. The universal quantifier is introduced and eliminated by the identity. This truth-value object is classical with no assumption: excluded middle holds in it by the theorem [classical](Base.InternalClassical.html#classical){.Agda}.
<!--zh-->
存在量化的引入把 Σ 类型的反驳 `k`{.Agda} 作用于见证及其性质组成的序对，消去则与析取完全相同。全称量化的引入与消去都是恒等函数。这个真值对象无需任何假设就是经典的：由定理 [classical](Base.InternalClassical.html#classical){.Agda}，排中律在其中成立。
<!--ja-->
存在量化は、Σ 型の反駁 `k`{.Agda} を証人とその性質の対に適用することで導入され、選言とまったく同じに除去される。全称量化の導入と除去は恒等関数である。この真理値対象は仮定なしに古典的である。定理 [classical](Base.InternalClassical.html#classical){.Agda} により、その中で排中律が成り立つ。
<!--/-->

```agda
  ; ∃-intro = λ x fx k → k (x , fx)
  ; ∃-elim = λ {c = c} f nn → null→stable c λ nc → nn λ p → nc (f (p .fst) (p .snd))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }
  where open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( ⊤; ⊥; _∧_; _⇒_; ∀[∶]-syntax )
```

<!--en-->
### Membership proofs and transitive classes

A truth value in `Ω`{.Agda} is not itself a type of proofs. To use a proof that `x`{.Agda} belongs to `y`{.Agda} as an argument, we pass from `x ∈ˢ y`{.Agda} to its underlying type, which the truth-value object supplies. The module below fixes a structure and a truth-value object for its relations, and gives that type the notation `x ∈ᵗ y`{.Agda}.
<!--zh-->
### 成员关系证明与传递类

`Ω`{.Agda} 中的真值本身不是证明的类型。若要把「`x`{.Agda} 属于 `y`{.Agda}」的证明作为函数实参，就需要从 `x ∈ˢ y`{.Agda} 取出由真值对象给出的底层类型。下面的模块固定一个结构以及其关系所用的真值对象，并将这个类型简记为 `x ∈ᵗ y`{.Agda}。
<!--ja-->
### 所属の証明と推移的クラス

`Ω`{.Agda} の真理値は、それ自体では証明の型ではない。`x`{.Agda} が `y`{.Agda} に属することの証明を関数の引数として使うには、`x ∈ˢ y`{.Agda} から、真理値対象が与える基礎型を取り出す。次のモジュールは、構造とその関係のための真理値対象を固定し、この型を `x ∈ᵗ y`{.Agda} と書けるようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TruthView {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                 (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The structure's fields are re-exported, and the truth-value object is used under the name `T`{.Agda}.
<!--zh-->
结构的字段被重新导出，真值对象以名字 `T`{.Agda} 使用。
<!--ja-->
構造のフィールドは再エクスポートされ、真理値対象は名前 `T`{.Agda} のもとで使われる。
<!--/-->

```agda
  open ZFStructure 𝒮 public
  private module T = TruthValues 𝒯
```

<!--en-->
Suppose a class `M`{.Agda} selects some elements of the carrier. If `x`{.Agda} is selected and `y`{.Agda} belongs to `x`{.Agda} according to the structure, must `y`{.Agda} also be selected? A **transitive class** is one for which the answer is yes. This is closure under *members*, not under subsets. Transitivity is a condition on a class, not a field of the structure, and it is stated with the membership proofs `y ∈ᵗ x`{.Agda}, which exist only once a truth-value object is fixed.
<!--zh-->
设类 `M`{.Agda} 选出了载体中的一部分对象。若 `x`{.Agda} 已被选中，`y`{.Agda} 又按结构中的成员关系属于 `x`{.Agda}，那么 `y`{.Agda} 是否也被选中？如果答案总是肯定的，就称 `M`{.Agda} 为**传递类**。这里要求的是对*元素*闭合，而不是对子集闭合。传递性是对类的要求，不是结构的字段；它用成员关系证明 `y ∈ᵗ x`{.Agda} 来陈述，而这些证明只有在固定真值对象之后才存在。
<!--ja-->
クラス `M`{.Agda} が台の元をいくつか選ぶとする。選ばれた `x`{.Agda} に、構造の所属関係によって `y`{.Agda} が属するなら、`y`{.Agda} も選ばれるだろうか。常にそうなるクラスを**推移的クラス**という。これは*要素*についての閉性であり、部分集合についての閉性ではない。推移性はクラスに課す条件であって構造のフィールドではない。それは所属の証明 `y ∈ᵗ x`{.Agda} を使って述べられ、この証明は真理値対象を固定して初めて得られる。
<!--/-->

<!--en-->
**Construction** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} For carrier elements `x`{.Agda} and `y`{.Agda}, `x ∈ᵗ y`{.Agda} is the underlying type of the truth value `x ∈ˢ y`{.Agda}.
- `Transitive`{.Agda} For a class `M`{.Agda}, `Transitive M`{.Agda} gives a proof of `y ∈ᶜ M`{.Agda} from proofs of `y ∈ᵗ x`{.Agda} and `x ∈ᶜ M`{.Agda}, for any carrier elements `x`{.Agda} and `y`{.Agda}, which are implicit arguments.
<!--zh-->
**构造** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} 对载体元素 `x`{.Agda}、`y`{.Agda}，`x ∈ᵗ y`{.Agda} 是真值 `x ∈ˢ y`{.Agda} 的底层类型。
- `Transitive`{.Agda} 对类 `M`{.Agda}，`Transitive M`{.Agda} 对任意载体元素 `x`{.Agda}、`y`{.Agda}，由 `y ∈ᵗ x`{.Agda} 与 `x ∈ᶜ M`{.Agda} 的证明给出 `y ∈ᶜ M`{.Agda} 的证明；`x`{.Agda}、`y`{.Agda} 是隐式参数。
<!--ja-->
**構成** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} 台の元 `x`{.Agda}、`y`{.Agda} に対し、`x ∈ᵗ y`{.Agda} は真理値 `x ∈ˢ y`{.Agda} の基礎型である。
- `Transitive`{.Agda} クラス `M`{.Agda} に対し、`Transitive M`{.Agda} は、任意の台の元 `x`{.Agda}、`y`{.Agda} について、`y ∈ᵗ x`{.Agda} と `x ∈ᶜ M`{.Agda} の証明から `y ∈ᶜ M`{.Agda} の証明を与える。`x`{.Agda}、`y`{.Agda} は暗黙の引数である。
<!--/-->

```agda
  infix 20 _∈ᵗ_
  _∈ᵗ_ : S → S → Type ℓT
  x ∈ᵗ y = T.⟨ x ∈ˢ y ⟩
  Transitive : (S → hProp ℓ) → Type (ℓ-max ℓ ℓT)
  Transitive M = ∀ {x y} → y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M
```

</div>
</details>

<!--en-->
The similar membership signs play different roles. In particular, a [class]{.term-ref #class} is a predicate `M : S → hProp ℓ`{.Agda}, whose values are propositions in `hProp ℓ`{.Agda}, not truth values in `Ω`{.Agda}, so `x ∈ᶜ M`{.Agda} asks whether an element satisfies that predicate; it does not compare two carrier elements.

| notation | what it relates | what it gives |
| --- | --- | --- |
| object-language membership | two [terms]{.term-ref #object-term} | a [formula]{.term-ref #object-formula}, with no truth value yet |
| `x ∈ˢ y`{.Agda} | two carrier elements | a truth value in `Ω`{.Agda} |
| `x ∈ᵗ y`{.Agda} | the same two elements | the underlying proof type of `x ∈ˢ y`{.Agda}, given by the truth-value object |
| `x ∈ᶜ M`{.Agda} | an element and a class | the underlying proof type of `M x`{.Agda} |
: Four membership notations and their distinct roles
<!--zh-->
这几个成员关系记号写法相近，含义却不同。还要注意，[类]{.term-ref #class}由谓词 `M : S → hProp ℓ`{.Agda} 给出，取值于 `hProp ℓ`{.Agda} 中的命题，而不是 `Ω`{.Agda} 中的真值。因此，`x ∈ᶜ M`{.Agda} 表示元素 `x`{.Agda} 满足谓词 `M`{.Agda}，说的不是两个载体元素之间的关系。

| 记号 | 两侧的对象 | 得到的结果 |
| --- | --- | --- |
| 对象语言的成员关系 | 两个[词项]{.term-ref #object-term} | 尚未赋予真值的[公式]{.term-ref #object-formula} |
| `x ∈ˢ y`{.Agda} | 两个载体元素 | `Ω`{.Agda} 中的真值 |
| `x ∈ᵗ y`{.Agda} | 同样的两个元素 | 由真值对象给出的 `x ∈ˢ y`{.Agda} 的[底层]{.gloss}证明类型 |
| `x ∈ᶜ M`{.Agda} | 一个元素与一个类 | `M x`{.Agda} 的[底层]{.gloss}证明类型 |
: 四种成员关系记号各自的用途
<!--ja-->
よく似た所属の記法にも、それぞれ異なる役割がある。特に[クラス]{.term-ref #class}は述語 `M : S → hProp ℓ`{.Agda} であり、`Ω`{.Agda} の真理値ではなく `hProp ℓ`{.Agda} の命題に値をとる。したがって `x ∈ᶜ M`{.Agda} は元がその述語を満たすかを問い、台の二つの元を比較するものではない。

| 記法 | 関係するもの | 得られるもの |
| --- | --- | --- |
| 対象言語の所属 | 二つの[項]{.term-ref #object-term} | まだ真理値を与えていない[論理式]{.term-ref #object-formula} |
| `x ∈ˢ y`{.Agda} | 二つの台の元 | `Ω`{.Agda} の真理値 |
| `x ∈ᵗ y`{.Agda} | 同じ二つの元 | 真理値対象が与える、`x ∈ˢ y`{.Agda} の基礎となる証明の型 |
| `x ∈ᶜ M`{.Agda} | 元とクラス | `M x`{.Agda} の基礎となる証明の型 |
: 四つの所属記法とそれぞれの役割
<!--/-->

<!--en-->
### The semantic hyperdoctrine

Terms over a constant domain `K`{.Agda} may be constants, so evaluating them in a structure needs a carrier element for each constant, given by a function `ι : K → S`{.Agda}. The semantic hyperdoctrine of a structure therefore depends on the structure, a truth-value object over its carrier and the interpretation `ι`{.Agda} of the constants. The module below fixes the three.
<!--zh-->
### 语义语境谓词预层

常元域 `K`{.Agda} 上的词项可以是常元，所以在结构中对它们求值，需要为每个常元指定一个载体元素，这由函数 `ι : K → S`{.Agda} 给出。因此，结构的语义语境谓词预层取决于三者：结构、其载体上的真值对象，以及常元的解释 `ι`{.Agda}。下面的模块固定这三者。
<!--ja-->
### 意味論的なハイパードクトリン

定数域 `K`{.Agda} の上の項は定数でありうるので、構造の中でそれを評価するには、各定数に台の元を割り当てる関数 `ι : K → S`{.Agda} が要る。したがって構造の意味論的なハイパードクトリンは、構造、その台の上の真理値対象、定数の解釈 `ι`{.Agda} の三つで決まる。次のモジュールはこの三つを固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Semantic {ℓ ℓΩ ℓT ℓK} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
                (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT)
                {K : Type ℓK} (ι : K → ZFStructure.S 𝒮) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The structure is opened, and the truth-value object is used under the name `T`{.Agda}, because its operations carry the plain names of the logical connectives.
<!--zh-->
结构被打开，真值对象以名字 `T`{.Agda} 使用，因为它的运算使用逻辑联结词的普通名字。
<!--ja-->
構造を開き、真理値対象は名前 `T`{.Agda} のもとで使う。その演算は論理結合子の印のない名前をもつからである。
<!--/-->

```agda
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯
```

<!--en-->
**Construction** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} For a context `n`{.Agda}, an [environment]{.term-ref #variable-environment} `ρ : Env n`{.Agda} assigns an element of the carrier to each of the `n`{.Agda} variables.
- `cons`{.Agda} For an element `x`{.Agda} and an environment `ρ`{.Agda}, the environment `cons x ρ`{.Agda} gives the new variable `zero`{.Agda} the value `x`{.Agda} and each variable `suc i`{.Agda} the value `ρ i`{.Agda}.
<!--zh-->
**构造** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} 给定语境 `n`{.Agda}，[环境]{.term-ref #variable-environment} `ρ : Env n`{.Agda} 给 `n`{.Agda} 个变元中的每一个指派载体的一个元素。
- `cons`{.Agda} 给定元素 `x`{.Agda} 与环境 `ρ`{.Agda}，扩展后的环境 `cons x ρ`{.Agda} 让新变元 `zero`{.Agda} 取值 `x`{.Agda}，让每个变元 `suc i`{.Agda} 取值 `ρ i`{.Agda}。
<!--ja-->
**構成** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} 文脈 `n`{.Agda} に対し、[環境]{.term-ref #variable-environment} `ρ : Env n`{.Agda} は `n`{.Agda} 個の変数のそれぞれに台の元を割り当てる。
- `cons`{.Agda} 元 `x`{.Agda} と環境 `ρ`{.Agda} に対し、拡張した環境 `cons x ρ`{.Agda} は新しい変数 `zero`{.Agda} に値 `x`{.Agda} を、各変数 `suc i`{.Agda} に値 `ρ i`{.Agda} を与える。
<!--/-->

```agda
  Env : ℕ → Type ℓ
  Env n = Fin n → S
  cons : {n : ℕ} → S → Env n → Env (suc n)
  cons x ρ zero = x
  cons x ρ (suc i) = ρ i
```

<!--en-->
**Construction** (`⟦_⟧ₜ`{.Agda} `env`{.Agda})

- `⟦_⟧ₜ`{.Agda} For a term `t`{.Agda} and an environment `ρ`{.Agda}, `⟦ t ⟧ₜ ρ`{.Agda} is the value of `t`{.Agda}: a constant `con c`{.Agda} has the value `ι c`{.Agda}, and a variable `var i`{.Agda} the value `ρ i`{.Agda}.
- `env`{.Agda} For a substitution `σ`{.Agda} from `n`{.Agda} to `m`{.Agda} variables and an environment `ρ`{.Agda} of `m`{.Agda} variables, `env σ ρ`{.Agda} gives each of the `n`{.Agda} variables `i`{.Agda} the value of the term `σ i`{.Agda} in `ρ`{.Agda}.
<!--zh-->
**构造** (`⟦_⟧ₜ`{.Agda} `env`{.Agda})

- `⟦_⟧ₜ`{.Agda} 给定词项 `t`{.Agda} 与环境 `ρ`{.Agda}，`⟦ t ⟧ₜ ρ`{.Agda} 是 `t`{.Agda} 的值：常元 `con c`{.Agda} 取值 `ι c`{.Agda}，变元 `var i`{.Agda} 取值 `ρ i`{.Agda}。
- `env`{.Agda} 给定从 `n`{.Agda} 个变元到 `m`{.Agda} 个变元的代入 `σ`{.Agda} 与 `m`{.Agda} 个变元的环境 `ρ`{.Agda}，`env σ ρ`{.Agda} 让 `n`{.Agda} 个变元中的每个 `i`{.Agda} 取词项 `σ i`{.Agda} 在 `ρ`{.Agda} 中的值。
<!--ja-->
**構成** (`⟦_⟧ₜ`{.Agda} `env`{.Agda})

- `⟦_⟧ₜ`{.Agda} 項 `t`{.Agda} と環境 `ρ`{.Agda} に対し、`⟦ t ⟧ₜ ρ`{.Agda} は `t`{.Agda} の値である。定数 `con c`{.Agda} の値は `ι c`{.Agda}、変数 `var i`{.Agda} の値は `ρ i`{.Agda} である。
- `env`{.Agda} `n`{.Agda} 個の変数から `m`{.Agda} 個の変数への代入 `σ`{.Agda} と、`m`{.Agda} 個の変数の環境 `ρ`{.Agda} に対し、`env σ ρ`{.Agda} は `n`{.Agda} 個の変数のそれぞれ `i`{.Agda} に、項 `σ i`{.Agda} の `ρ`{.Agda} での値を与える。
<!--/-->

```agda
  ⟦_⟧ₜ : {n : ℕ} → Term K n → Env n → S
  ⟦ con c ⟧ₜ ρ = ι c
  ⟦ var i ⟧ₜ ρ = ρ i
  env : {n m : ℕ} → Subst {K = K} n m → Env m → Env n
  env σ ρ i = ⟦ σ i ⟧ₜ ρ
```

<!--en-->
The laws of reindexing and of the quantifiers below rest on four equations between evaluation and substitution. First, evaluating a substituted term is evaluating the original term in the environment of the substitution. For a constant and for a variable, both sides compute to the same element.
<!--zh-->
下文中重新索引与量化的规律依赖于求值与代入之间的四个等式。第一，求代入后的词项的值，就是在代入所给的环境中求原词项的值。对常元和变元，两边都计算为同一个元素。
<!--ja-->
以下の再添字付けと量化の法則は、評価と代入の間の四つの等式に基づく。第一に、代入した項を評価することは、代入の環境で元の項を評価することである。定数でも変数でも、両辺は同じ元に計算される。
<!--/-->

```agda
  private
    ev-sub : {n m : ℕ} (t : Term K n) (σ : Subst n m) (ρ : Env m)
           → ⟦ t ⟨ σ ⟩ₜ ⟧ₜ ρ ≡ ⟦ t ⟧ₜ (env σ ρ)
    ev-sub (con c) σ ρ = refl
    ev-sub (var i) σ ρ = refl
```

<!--en-->
Second, a weakened term ignores the value of the new variable, again by computation in both cases.
<!--zh-->
第二，弱化后的词项不理会新变元的值；两种情形同样按计算成立。
<!--ja-->
第二に、弱化した項は新しい変数の値を無視する。これもどちらの場合も計算で成り立つ。
<!--/-->

```agda
  ev-wk : {n : ℕ} (t : Term K n) (x : S) (ρ : Env n) → ⟦ wkₜ t ⟧ₜ (cons x ρ) ≡ ⟦ t ⟧ₜ ρ
  ev-wk (con c) x ρ = refl
  ev-wk (var i) x ρ = refl
```

<!--en-->
Third, the environment of a lifted substitution `⇑ σ`{.Agda} is the environment of the original one extended by `x`{.Agda}: at `zero`{.Agda} both sides are `x`{.Agda}, and at `suc i`{.Agda} this is the second equation. Fourth, an environment is recovered from its first value and its weakened rest, by computation at each variable.
<!--zh-->
第三，提升后的代入 `⇑ σ`{.Agda} 的环境，就是原代入的环境再用 `x`{.Agda} 扩展所得的环境：在 `zero`{.Agda} 处两边都是 `x`{.Agda}，在 `suc i`{.Agda} 处这就是第二个等式。第四，环境可由它的第一个值与弱化后的其余部分复原，在每个变元处都按计算成立。
<!--ja-->
第三に、持ち上げた代入 `⇑ σ`{.Agda} の環境は、元の代入の環境を `x`{.Agda} で拡張したものである。`zero`{.Agda} では両辺とも `x`{.Agda} であり、`suc i`{.Agda} では第二の等式になる。第四に、環境はその最初の値と弱化した残りから復元される。これは各変数で計算によって成り立つ。
<!--/-->

```agda
  private
    env-⇑ : {n m : ℕ} (σ : Subst n m) (x : S) (ρ : Env m) → env (⇑ σ) (cons x ρ) ≡ cons x (env σ ρ)
    env-⇑ σ x ρ = funExt λ { zero → refl ; (suc i) → ev-wk (σ i) x ρ }
    env-wk : {n : ℕ} (ρ : Env (suc n)) → cons (ρ zero) (env wk ρ) ≡ ρ
    env-wk ρ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
Collecting the truth values of a formula over all environments gives a function on environments.

**Definition** (`Predicate`{.Agda}) For a context `n`{.Agda}, a predicate in `Predicate n`{.Agda} assigns a truth value in `Ω`{.Agda} to each environment of `n`{.Agda} variables.
<!--zh-->
把一个公式在所有环境中的真值汇集起来，就得到环境上的一个函数。

**定义** (`Predicate`{.Agda}) 给定语境 `n`{.Agda}，`Predicate n`{.Agda} 中的谓词给 `n`{.Agda} 个变元的每个环境指派 `Ω`{.Agda} 中的一个真值。
<!--ja-->
論理式の真理値をすべての環境にわたって集めると、環境の上の関数が得られる。

**定義** (`Predicate`{.Agda}) 文脈 `n`{.Agda} に対し、`Predicate n`{.Agda} の述語は、`n`{.Agda} 個の変数の各環境に `Ω`{.Agda} の真理値を割り当てる。
<!--/-->

```agda
  Predicate : ℕ → Type (ℓ-max ℓ ℓΩ)
  Predicate n = Env n → Ω
```

<!--en-->
**Construction** (`hyperdoctrine`{.Agda}) For the fixed structure, truth-value object and interpretation of the constants, define the semantic hyperdoctrine `hyperdoctrine`{.Agda} whose predicates in context `n`{.Agda} are those of `Predicate n`{.Agda}. Each of its operations applies the corresponding operation of `T`{.Agda} in each environment, and each of its laws follows from the corresponding law of `T`{.Agda}.
<!--zh-->
**构造** (`hyperdoctrine`{.Agda}) 对固定的结构、真值对象与常元的解释，定义语义语境谓词预层 `hyperdoctrine`{.Agda}，其语境 `n`{.Agda} 中的谓词就是 `Predicate n`{.Agda} 中的谓词。它的每个运算都在每个环境中应用 `T`{.Agda} 的相应运算，每条规律都由 `T`{.Agda} 的相应规律得到。
<!--ja-->
**構成** (`hyperdoctrine`{.Agda}) 固定した構造、真理値対象、定数の解釈に対し、文脈 `n`{.Agda} の述語を `Predicate n`{.Agda} の述語とする意味論的なハイパードクトリン `hyperdoctrine`{.Agda} を定める。その各演算は各環境で `T`{.Agda} の対応する演算を適用し、各法則は `T`{.Agda} の対応する法則から従う。
<!--/-->

```agda
  open import Cubical.Foundations.HLevels using ( isSetΠ )

  hyperdoctrine : Hyperdoctrine K (ℓ-max ℓ ℓΩ) (ℓ-max ℓ ℓT)
  hyperdoctrine = record
    { Pred      = Predicate
```

<!--en-->
The predicates form a set by `isSetΠ`{.Agda}, because `Ω`{.Agda} is a set. A predicate `p`{.Agda} entails `q`{.Agda} when, in every environment `ρ`{.Agda}, a proof of `p ρ`{.Agda} gives a proof of `q ρ`{.Agda}. This is a proposition because each underlying type is one, and reflexivity and transitivity are the identity and composition.
<!--zh-->
由于 `Ω`{.Agda} 是集合，谓词由 `isSetΠ`{.Agda} 构成集合。谓词 `p`{.Agda} 蕴含 `q`{.Agda}，是说在每个环境 `ρ`{.Agda} 中，`p ρ`{.Agda} 的证明都给出 `q ρ`{.Agda} 的证明。由于每个[底层]{.gloss}类型都是命题，这是一个命题；自反性与传递性就是恒等函数与复合。
<!--ja-->
`Ω`{.Agda} が集合なので、述語は `isSetΠ`{.Agda} によって集合をなす。述語 `p`{.Agda} が `q`{.Agda} を帰結するとは、どの環境 `ρ`{.Agda} でも `p ρ`{.Agda} の証明から `q ρ`{.Agda} の証明が得られることである。各基礎型が命題なのでこれは命題であり、反射律と推移律は恒等関数と合成である。
<!--/-->

```agda
    ; isSetPred = isSetΠ λ _ → T.isSetΩ
    ; _≤_       = λ p q → (ρ : Env _) → T.⟨ p ρ ⟩ → T.⟨ q ρ ⟩
    ; isProp≤   = isPropΠ2 λ ρ _ → T.⟨ _ ⟩isProp
    ; ≤-refl    = λ ρ x → x
    ; ≤-trans   = λ f g ρ x → g ρ (f ρ x)
```

<!--en-->
Two predicates that entail each other are equal: in each environment the two truth values are equal by the extensionality `T.Ω-ext`{.Agda}. The connectives are those of `T`{.Agda}, applied in each environment.
<!--zh-->
相互蕴含的两个谓词相等：在每个环境中，两个真值由外延性 `T.Ω-ext`{.Agda} 相等。联结词就是 `T`{.Agda} 的联结词，在每个环境中作用。
<!--ja-->
互いに帰結し合う二つの述語は等しい。各環境で二つの真理値が外延性 `T.Ω-ext`{.Agda} によって等しいからである。結合子は、各環境で適用した `T`{.Agda} の結合子である。
<!--/-->

```agda
    ; ≤-antisym = λ f g → funExt λ ρ → T.Ω-ext (f ρ) (g ρ)
    ; ⊤         = λ _ → T.⊤
    ; ⊥         = λ _ → T.⊥
    ; _∧_       = λ p q ρ → p ρ T.∧ q ρ
    ; _∨_       = λ p q ρ → p ρ T.∨ q ρ
```

<!--en-->
Implication is likewise applied in each environment. The rules come from the laws of `T`{.Agda} in each environment: truth from `T.⊤-in`{.Agda}, falsity from `T.⊥-out`{.Agda}, and conjunction from `T.∧-in`{.Agda} and its projections.
<!--zh-->
蕴涵也同样逐个环境作用。各条规则来自 `T`{.Agda} 在每个环境中的规律：真来自 `T.⊤-in`{.Agda}，假来自 `T.⊥-out`{.Agda}，合取来自 `T.∧-in`{.Agda} 及其投影。
<!--ja-->
含意も同じく各環境で適用する。規則は各環境での `T`{.Agda} の法則から得られる。真は `T.⊤-in`{.Agda} から、偽は `T.⊥-out`{.Agda} から、連言は `T.∧-in`{.Agda} とその射影から得られる。
<!--/-->

```agda
    ; _⇒_       = λ p q ρ → p ρ T.⇒ q ρ
    ; ⊤-max     = λ ρ _ → T.⊤-in
    ; ⊥-min     = λ ρ x → ⊥₀-rec (T.⊥-out x)
    ; ∧-intro   = λ f g ρ x → T.∧-in (f ρ x) (g ρ x)
    ; ∧-fst     = λ ρ → T.∧-fst
```

<!--en-->
The rules of disjunction are likewise those of `T`{.Agda}. Implication introduction turns an entailment from `c ∧ a`{.Agda} into one from `c`{.Agda}: in each environment, pair a proof of `c`{.Agda} with the hypothesis `a`{.Agda} by `T.∧-in`{.Agda} and apply the given entailment.
<!--zh-->
析取的规则同样是 `T`{.Agda} 的规则。蕴涵引入把从 `c ∧ a`{.Agda} 出发的蕴含变成从 `c`{.Agda} 出发的蕴含：在每个环境中，用 `T.∧-in`{.Agda} 把 `c`{.Agda} 的证明与假设 `a`{.Agda} 配成序对，再应用给定的蕴含。
<!--ja-->
選言の規則も同様に `T`{.Agda} の規則である。含意の導入は、`c ∧ a`{.Agda} からの帰結を `c`{.Agda} からの帰結に変える。各環境で `c`{.Agda} の証明と仮定 `a`{.Agda} を `T.∧-in`{.Agda} で対にし、与えられた帰結を適用すればよい。
<!--/-->

```agda
    ; ∧-snd     = λ ρ → T.∧-snd
    ; ∨-inl     = λ ρ → T.∨-inl
    ; ∨-inr     = λ ρ → T.∨-inr
    ; ∨-elim    = λ f g ρ → T.∨-elim (f ρ) (g ρ)
    ; ⇒-intro   = λ f ρ c → T.⇒-intro λ a → f ρ (T.∧-in c a)
```

<!--en-->
Implication elimination applies the first component of a proof of `(a ⇒ b) ∧ a`{.Agda} to the second. Reindexing along `σ`{.Agda} precomposes a predicate with `env σ`{.Agda}. Its laws hold by computation, except composition, which uses `ev-sub`{.Agda} at each variable.
<!--zh-->
蕴涵消去把 `(a ⇒ b) ∧ a`{.Agda} 的证明的第一分量作用于第二分量。沿 `σ`{.Agda} 的重新索引就是把谓词与 `env σ`{.Agda} 预复合。它的规律按计算成立，只有复合律要在每个变元处用到 `ev-sub`{.Agda}。
<!--ja-->
含意の除去は、`(a ⇒ b) ∧ a`{.Agda} の証明の第一成分を第二成分に適用する。`σ`{.Agda} に沿った再添字付けは、述語に `env σ`{.Agda} を前合成することである。その法則は計算で成り立つが、合成則だけは各変数で `ev-sub`{.Agda} を使う。
<!--/-->

```agda
    ; ⇒-elim    = λ ρ x → T.⇒-elim (T.∧-fst x) (T.∧-snd x)
    ; _[_]      = λ p σ ρ → p (env σ ρ)
    ; []-mono   = λ σ f ρ → f (env σ ρ)
    ; []-id     = λ a → refl
    ; []-comp   = λ a σ τ → funExt λ ρ → cong a (funExt λ i → sym (ev-sub (σ i) τ ρ))
```

<!--en-->
Reindexing commutes with each connective by computation, since both sides apply the same operation in the environment `env σ ρ`{.Agda}.
<!--zh-->
重新索引与每个联结词按计算交换，因为两边都在环境 `env σ ρ`{.Agda} 中作用同一个运算。
<!--ja-->
再添字付けは計算によって各結合子と可換である。両辺とも環境 `env σ ρ`{.Agda} で同じ演算を適用するからである。
<!--/-->

```agda
    ; []-⊤      = λ σ → refl
    ; []-⊥      = λ σ → refl
    ; []-∧      = λ a b σ → refl
    ; []-∨      = λ a b σ → refl
    ; []-⇒      = λ a b σ → refl
```

<!--en-->
The quantifiers apply those of `T`{.Agda} to the family that gives the new variable `zero`{.Agda} each value `x`{.Agda}, through `cons x ρ`{.Agda}. The existential is eliminated without transport, because a weakened environment extended by `x`{.Agda} computes back to `ρ`{.Agda}. The introduction `∃-unit`{.Agda} uses the witness `ρ zero`{.Agda}, and `∀-counit`{.Agda} eliminates the universal there. Both transport along `env-wk`{.Agda}, which rebuilds `ρ`{.Agda} from `ρ zero`{.Agda} and its weakened rest.
<!--zh-->
量化把 `T`{.Agda} 的量化作用于这样一个族：它通过 `cons x ρ`{.Agda} 让新变元 `zero`{.Agda} 取每个值 `x`{.Agda}。存在量化的消去不需要传输，因为弱化后的环境再用 `x`{.Agda} 扩展，会按计算回到 `ρ`{.Agda}。引入 `∃-unit`{.Agda} 以 `ρ zero`{.Agda} 为见证，`∀-counit`{.Agda} 在同一处消去全称量化。两者都沿 `env-wk`{.Agda} 传输，它由 `ρ zero`{.Agda} 与弱化后的其余部分重建 `ρ`{.Agda}。
<!--ja-->
量化は、`cons x ρ`{.Agda} によって新しい変数 `zero`{.Agda} に各値 `x`{.Agda} を与える族に `T`{.Agda} の量化を適用する。弱化した環境を `x`{.Agda} で拡張すると計算によって `ρ`{.Agda} に戻るので、存在量化の除去には輸送が要らない。導入 `∃-unit`{.Agda} は証人 `ρ zero`{.Agda} を使い、`∀-counit`{.Agda} は同じ点で全称量化を除去する。どちらも、`ρ zero`{.Agda} と弱化した残りから `ρ`{.Agda} を復元する `env-wk`{.Agda} に沿って輸送する。
<!--/-->

```agda
    ; ∃[_]      = λ p ρ → T.∃[ (λ x → p (cons x ρ)) ]
    ; ∀[_]      = λ p ρ → T.∀[ (λ x → p (cons x ρ)) ]
    ; ∃-unit    = λ a ρ x → T.∃-intro (ρ zero) (subst (λ r → T.⟨ a r ⟩) (sym (env-wk ρ)) x)
    ; ∃-elim    = λ f ρ → T.∃-elim λ x h → f (cons x ρ) h
    ; ∀-counit  = λ a ρ h → subst (λ r → T.⟨ a r ⟩) (env-wk ρ) (T.∀-elim h (ρ zero))
```

<!--en-->
The universal is introduced pointwise, and both Beck–Chevalley equations follow from `env-⇑`{.Agda} under the quantifier.
<!--zh-->
全称逐点引入，两个 Beck–Chevalley 等式都由量化之下的 `env-⇑`{.Agda} 得到。
<!--ja-->
全称は各点で導入され、二つの Beck–Chevalley 等式はどちらも量化の下での `env-⇑`{.Agda} から従う。
<!--/-->

```agda
    ; ∀-intro   = λ f ρ h → T.∀-intro λ x → f (cons x ρ) h
    ; BC-∃      = λ a σ → funExt λ ρ → cong T.∃[_] (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
    ; BC-∀      = λ a σ → funExt λ ρ → cong T.∀[_] (funExt λ x → cong a (sym (env-⇑ σ x ρ)))
```

<!--en-->
The atoms are the two relations of the structure, applied to the values of the variables `zero`{.Agda} and `suc zero`{.Agda} of a context of two variables.
<!--zh-->
原子就是结构的两种关系，作用于两个变元的语境中变元 `zero`{.Agda} 与 `suc zero`{.Agda} 的值。
<!--ja-->
原子は構造の二つの関係であり、二つの変数からなる文脈の変数 `zero`{.Agda} と `suc zero`{.Agda} の値に適用される。
<!--/-->

```agda
    ; ∈         = λ ρ → ρ zero ∈ˢ ρ (suc zero)
    ; ≈         = λ ρ → ρ zero ≈ˢ ρ (suc zero)
    }
```

<!--en-->
**Lemma** (`boolean`{.Agda}) If the truth-value object is classical, the semantic hyperdoctrine is Boolean: excluded middle holds in every environment.
<!--zh-->
**引理** (`boolean`{.Agda}) 若真值对象是经典的，语义语境谓词预层就是布尔的：排中律在每个环境中都成立。
<!--ja-->
**補題** (`boolean`{.Agda}) 真理値対象が古典的なら、意味論的なハイパードクトリンはブール的である。排中律が各環境で成り立つからである。
<!--/-->

```agda
  boolean : T.isClassical → Hyperdoctrine.isBoolean hyperdoctrine
  boolean em a ρ _ = em (a ρ)
```

</div>
</details>

<!--en-->
## Unique witnesses

A truth value of an existential states that a witness exists; it does not supply the witness. When at most one element can satisfy the condition, the solutions form a proposition, and some truth-value objects then give the solution as data. In the stable reading over a type at level `ℓ-suc ℓ`{.Agda}, this is the extraction principle of the chapter on internal classical logic, and that chapter proves it for every sheaf one level up. The definition below states it for any truth-value object.

**Definition** (`Extracts`{.Agda}) A truth-value object `𝒯`{.Agda} over `S`{.Agda} extracts unique witnesses when, for every family `f : S → Ω`{.Agda} that holds of at most one element and whose existential holds, a solution of `f`{.Agda} is given as data.
<!--zh-->
## 唯一的见证

存在量化的真值陈述见证存在，却不给出见证本身。当至多一个元素满足条件时，所有的解构成一个命题；在某些真值对象中，这时真值就以数据的形式给出这个解。对等级 `ℓ-suc ℓ`{.Agda} 上的类型，在稳定读法中这就是内部经典逻辑一章的提取原理，该章证明了每个高一级的层都满足它。下面的定义对任意真值对象陈述这一性质。

**定义** (`Extracts`{.Agda}) 载体 `S`{.Agda} 上的真值对象 `𝒯`{.Agda} 能提取唯一的见证，是说：对每个至多在一个元素处成立、且其存在量化成立的族 `f : S → Ω`{.Agda}，`f`{.Agda} 的一个解作为数据给出。
<!--ja-->
## 一意な証人

存在量化の真理値は、証人が存在すると述べるだけで、証人そのものは与えない。条件を満たす元が高々一つしかないとき、解の全体は命題をなし、真理値対象によっては真理値がその解をデータとして与える。レベル `ℓ-suc ℓ`{.Agda} の型の上の安定な読み方では、これは内部古典論理の章の抽出原理であり、その章は一つ上のレベルの層がどれもそれを満たすことを示した。以下の定義は、これを任意の真理値対象について述べる。

**定義** (`Extracts`{.Agda}) 台 `S`{.Agda} の上の真理値対象 `𝒯`{.Agda} が一意な証人を取り出せるとは、高々一つの元でしか成り立たず、その存在量化が成り立つ族 `f : S → Ω`{.Agda} のそれぞれについて、`f`{.Agda} の解がデータとして与えられることである。
<!--/-->

```agda
Extracts : ∀ {ℓ ℓΩ ℓT} {S : Type ℓ} {Ω : Type ℓΩ} → TruthValues S Ω ℓT → Type (ℓ-max (ℓ-max ℓ ℓΩ) ℓT)
Extracts {S = S} {Ω} 𝒯 = (f : S → Ω) → ((y z : S) → T.⟨ f y ⟩ → T.⟨ f z ⟩ → y ≡ z)
                       → T.⟨ T.∃[ f ] ⟩ → Σ[ y ∶ S ] T.⟨ f y ⟩
  where module T = TruthValues 𝒯
```

<!--en-->
**Lemma** (`sheafExtracts`{.Agda}) For a carrier `S : Type (ℓ-suc ℓ)`{.Agda} that is a [sheaf]{.term-ref #sheaf} for the irrefutable propositions at level `ℓ`{.Agda}, the strong form `sheafTruth S`{.Agda} extracts unique witnesses.

**Proof** Let a family `f`{.Agda} with uniqueness `unique`{.Agda} and a proof of its existential be given. In the strong form this existential is the sheaf existential of the Σ type of solutions. Each truth value `f y`{.Agda} is a proposition `f y .fst`{.Agda} together with its nullness `f y .snd`{.Agda}. The [definite description]{.term-ref #definite-description} `extract`{.Agda} of the chapter on double-negation sheaves takes exactly these data over a sheaf and turns the sheaf existential into a solution.
<!--zh-->
**引理** (`sheafExtracts`{.Agda}) 给定载体 `S : Type (ℓ-suc ℓ)`{.Agda}，若它相对于等级 `ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}，则强形式 `sheafTruth S`{.Agda} 能提取唯一的见证。

**证明** 设族 `f`{.Agda}、它的唯一性 `unique`{.Agda} 以及其存在量化的证明已给出。在强形式中，这个存在量化是解的 Σ 类型的层化存在量化。每个真值 `f y`{.Agda} 由命题 `f y .fst`{.Agda} 及其零化性 `f y .snd`{.Agda} 组成。双重否定层一章的[限定摹状词]{.term-ref #definite-description} `extract`{.Agda} 恰好在[层]{.term-ref #sheaf}上接受这些数据，并把层化存在量化变为一个解。
<!--ja-->
**補題** (`sheafExtracts`{.Agda}) 台 `S : Type (ℓ-suc ℓ)`{.Agda} がレベル `ℓ`{.Agda} の反論不能な命題に関して[層]{.term-ref #sheaf}であれば、強い形 `sheafTruth S`{.Agda} は一意な証人を取り出せる。

**証明** 族 `f`{.Agda}、その一意性 `unique`{.Agda}、その存在量化の証明が与えられたとする。強い形では、この存在量化は解の Σ 型の層化存在量化である。各真理値 `f y`{.Agda} は命題 `f y .fst`{.Agda} とその零化性 `f y .snd`{.Agda} からなる。二重否定層の章の[確定記述]{.term-ref #definite-description} `extract`{.Agda} は、層の上でまさにこれらのデータを受け取り、層化存在量化を解に変える。
<!--/-->

```agda
sheafExtracts : ∀ {ℓ} {S : Type (ℓ-suc ℓ)} → isSheaf ℓ S → Extracts (sheafTruth S)
sheafExtracts sS f unique = extract sS (λ y → f y .fst) (λ y → f y .snd) unique
```

<!--en-->
## Substructures

To make the variables range over only the elements selected by `M`, we need a new carrier. It is not enough to keep the old type `S` and merely remember `M` alongside it: a variable of type `S` could still denote an unselected element. Instead, each element of the new carrier includes both an `x : S`{.Agda} and evidence that `x ∈ᶜ M`{.Agda}. The notation `𝒮 ↾ M`{.Agda} means the structure `𝒮` restricted to this class.
<!--zh-->
## 子结构

若要让变元只在 `M` 选中的元素中取值，就需要更换载体。仅仅给出谓词 `M`，却仍以整个 `S` 为载体，并不能限制取值范围。因此，新载体的每个元素都由两部分组成：一个 `x : S`{.Agda}，以及 `x ∈ᶜ M`{.Agda} 的证明。把结构 `𝒮` 限制到类 `M` 所得的结构，记作 `𝒮 ↾ M`{.Agda}。
<!--ja-->
## 部分構造

変数が `M` に選ばれた元だけを動くようにするには、台を作り直す必要がある。元の型 `S` を残して横に `M` を添えるだけでは、`S` 型の変数は選ばれなかった元も指せてしまう。そこで新しい台の各元を、`x : S`{.Agda} と `x ∈ᶜ M`{.Agda} の証拠の組にする。`𝒮 ↾ M`{.Agda} は、構造 `𝒮` をこのクラスへ制限したものを表す。
<!--/-->

<!--en-->
Restriction does not require transitivity or proposition-valued relations: the structure may use any truth-value type `Ω`{.Agda}. Only the predicate selecting carrier elements must be proposition-valued. We open the carrier-related field projections at module scope, leaving the two relations to be opened at a fixed structure where needed. Unlike the opening inside `TruthView`{.Agda}, this does not fix a structure: each projection takes it as an argument, as in `S 𝒮`{.Agda}. Here `𝒮`{.Agda} plays the role of a subscript on `S`{.Agda} in mathematical notation, specifying whose carrier we mean; in Agda it is an ordinary function argument.
<!--zh-->
限制结构不要求类具有传递性，也不要求原结构的关系取命题值：真值类型 `Ω`{.Agda} 可以任意选择，只有筛选载体元素的谓词需要取命题值。下面在本模块中打开载体相关的字段投影，两个关系则留到使用时再针对具体结构打开。与 `TruthView`{.Agda} 内的打开方式不同，这里不固定结构，而是在使用各投影时传入结构，例如用 `S 𝒮`{.Agda} 取得 `𝒮`{.Agda} 的载体。其中，`𝒮`{.Agda} 的作用相当于数学记号中 `S`{.Agda} 的下标，指明这是哪个结构的载体；在 Agda 中，它仍是普通的函数实参。
<!--ja-->
構造の制限には、クラスの推移性も、関係が命題に値を取るという条件も要らない。真理値の型 `Ω`{.Agda} は任意であり、台の元を選ぶ述語だけが命題値であればよい。以下では台に関するフィールドの射影をモジュールのスコープで開き、二つの関係は使う場所で構造を固定して開く。`TruthView`{.Agda} の内部とは異なり、構造は固定せず、`S 𝒮`{.Agda} のように各射影へ構造を引数として渡す。ここで `𝒮`{.Agda} は、数学の記法で `S`{.Agda} に付ける添字に相当し、どの構造の台かを指定する。ただし Agda では通常の関数の引数である。
<!--/-->

```agda
open ZFStructure using ( S; isSetS )
```

<!--en-->
**Definition** (`_↾_`{.Agda}) For any class `M : S → hProp ℓ`{.Agda}, the restricted structure has carrier `Σ[ x ∶ S ] (x ∈ᶜ M)`{.Agda}. This is a type of dependent pairs, not a set within the structure representing the class. The previously introduced `isSetClass`{.Agda} supplies its h-set proof from `isSetS`{.Agda} and the propositionhood of each membership type.
<!--zh-->
**定义** (`_↾_`{.Agda}) 给定类 `M : S → hProp ℓ`{.Agda}，限制结构的载体为 `Σ[ x ∶ S ] (x ∈ᶜ M)`{.Agda}。这是一个依值对类型，并不是在原结构内部找到了一个代表类 `M` 的集合。原载体是 h-集合，而每个元素属于 `M` 的证明类型都是命题，因此可用前文引入的 `isSetClass`{.Agda} 证明新载体也是 h-集合。
<!--ja-->
**定義** (`_↾_`{.Agda}) 任意のクラス `M : S → hProp ℓ`{.Agda} に対し、制限された構造の台を `Σ[ x ∶ S ] (x ∈ᶜ M)`{.Agda} とする。これは依存対の型であり、構造の内部でそのクラスを表す集合ではない。先に導入した `isSetClass`{.Agda} を `isSetS`{.Agda} と各点で所属の型が命題であることに適用し、新しい台の h-集合性を得る。
<!--/-->

```agda
infixl 21 _↾_
_↾_ : ∀ {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
    → (S 𝒮 → hProp ℓ) → ZFStructure ℓ Ω
```

<!--en-->
The carrier of the restricted structure is the type of dependent pairs, and the proof that it is a set is `isSetClass`{.Agda}.
<!--zh-->
限制结构的载体是依值对类型，它是集合的证明就是 `isSetClass`{.Agda}。
<!--ja-->
制限された構造の台は依存対の型であり、それが集合であることの証明が `isSetClass`{.Agda} である。
<!--/-->

```agda
_↾_ {ℓ} 𝒮 M = record
  { S      = Σ[ x ∶ S 𝒮 ] (x ∈ᶜ M)
  ; isSetS = isSetClass (isSetS 𝒮) (λ x → ⟨ M x ⟩isProp)
```

<!--en-->
How should the two relations act on these pairs? For restricted elements `a` and `b`, apply the relations of `𝒮` to their first projections: `a .fst ≈ˢ b .fst`{.Agda} and `a .fst ∈ˢ b .fst`{.Agda}. We open just these two relations locally in the definition below. The proofs stored in the second components certify that the elements lie in `M`; they do not alter the truth values of equality or membership. Thus the relation fields are pulled back from `𝒮` along `fst`{.Agda}.
<!--zh-->
新载体上的两种关系怎样定义？给定其中的元素 `a`、`b`，先取出各自的第一分量，再应用 `𝒮` 的关系，得到 `a .fst ≈ˢ b .fst`{.Agda} 与 `a .fst ∈ˢ b .fst`{.Agda}。下面的定义只在局部打开原结构的这两个关系。第二分量只证明第一分量属于 `M`，不影响这两种关系的真值。也就是说，新关系是原关系沿第一投影 `fst`{.Agda} 的拉回。
<!--ja-->
新しい台の上で二つの関係をどう定めるか。制限された元 `a`、`b` の第一射影に `𝒮` の関係を適用し、`a .fst ≈ˢ b .fst`{.Agda} と `a .fst ∈ˢ b .fst`{.Agda} を得る。以下の定義では、元の構造のこの二つの関係だけを局所的に開く。第二成分の証拠は元が `M` に属することを保証するだけで、等号や所属の真理値を変えない。つまり二つの関係を `fst`{.Agda} に沿って `𝒮` から引き戻す。
<!--/-->

```agda
  ; _≈ˢ_   = λ a b → a .fst ≈ˢ b .fst
  ; _∈ˢ_   = λ a b → a .fst ∈ˢ b .fst }
  where open ZFStructure 𝒮 using ( _≈ˢ_; _∈ˢ_ )
```

<!--en-->
The relations use only the first components. Does equality of the dependent pairs themselves depend on the certificates in their second components? Here we mean Agda's path equality, not the freely chosen structure relation `≈ˢ`{.Agda}.
<!--zh-->
这两种关系都只用到第一分量。那么，两个依值对本身是否相等，会不会受到第二分量的影响？这里讨论的是 Agda 的路径相等，而不是结构中另行指定的关系 `≈ˢ`{.Agda}。
<!--ja-->
二つの関係は第一成分だけを使う。それでは、依存対そのものの等しさは第二成分の証拠に左右されるだろうか。ここで扱うのは Agda のパス等式であり、自由に与えた構造の関係 `≈ˢ`{.Agda} ではない。
<!--/-->

<!--en-->
**Lemma** (`↾-reflects`{.Agda}) For `a` and `b` in the restricted carrier, a path `a .fst ≡ b .fst`{.Agda} determines a path `a ≡ b`{.Agda}.
<!--zh-->
**引理** (`↾-reflects`{.Agda}) 给定限制结构的载体元素 `a`、`b`，由路径 `a .fst ≡ b .fst`{.Agda} 可得路径 `a ≡ b`{.Agda}。
<!--ja-->
**補題** (`↾-reflects`{.Agda}) 制限された台の `a`、`b` について、パス `a .fst ≡ b .fst`{.Agda} からパス `a ≡ b`{.Agda} が定まる。
<!--/-->

<!--en-->
**Proof** Transport one certificate along the given path between the first components. The two certificates then inhabit the same proposition and hence are equal, yielding a path between the dependent pairs. The library lemma `Σ≡Prop`{.Agda} carries out this construction; `⟨ M x ⟩isProp`{.Agda} supplies its required proof that each fibre is a proposition.
<!--zh-->
**证明** 沿第一分量之间的给定路径，传输其中一份证明。传输后，两份证明属于同一个命题，因而相等，由此得到两个依值对之间的路径。库引理 `Σ≡Prop`{.Agda} 完成这一构造；所需的条件由 `⟨ M x ⟩isProp`{.Agda} 给出，即每个第二分量的类型都是命题。
<!--ja-->
**証明** 第一成分の間に与えられたパスに沿って、一方の証拠を移す。移した後の二つの証拠は同じ命題に属するので等しく、依存対の間のパスが得られる。この構成はライブラリの補題 `Σ≡Prop`{.Agda} が行う。その前提である各ファイバーの命題性は `⟨ M x ⟩isProp`{.Agda} が与える。
<!--/-->

```agda
↾-reflects : ∀ {ℓ ℓΩ} {Ω : Type ℓΩ} {𝒮 : ZFStructure ℓ Ω}
             {M : S 𝒮 → hProp ℓ} {a b : S (𝒮 ↾ M)}
           → a .fst ≡ b .fst → a ≡ b
↾-reflects {M = M} = Σ≡Prop (λ x → ⟨ M x ⟩isProp)
```

<!--en-->
The converse needs no special lemma: applying `fst`{.Agda} to a path `a ≡ b`{.Agda} gives `a .fst ≡ b .fst`{.Agda}.
<!--zh-->
反方向更直接：将 `fst`{.Agda} 作用于路径 `a ≡ b`{.Agda}，就得到 `a .fst ≡ b .fst`{.Agda}，无需另设引理。
<!--ja-->
逆向きに特別な補題は要らない。パス `a ≡ b`{.Agda} に `fst`{.Agda} を作用させれば `a .fst ≡ b .fst`{.Agda} が得られる。
<!--/-->

<!--en-->
## Pulling back along a map

The restricted structure reads the relations of `𝒮`{.Agda} at first projections. The same reading works along any map between carriers. Let `𝒮₁`{.Agda} and `𝒮₂`{.Agda} be structures that interpret the same constants, and let `g`{.Agda} send the carrier of `𝒮₁`{.Agda} to the carrier of `𝒮₂`{.Agda}. Composing an environment of `𝒮₁`{.Agda} with `g`{.Agda} gives an environment of `𝒮₂`{.Agda}, so every predicate of `𝒮₂`{.Agda} can be read in `𝒮₁`{.Agda}. When does this reading respect the logic? Both structures compute the connectives pointwise, so only the atoms and the constants need checking: `g`{.Agda} must preserve the truth values of membership and equality, and send each constant of `𝒮₁`{.Agda} to the corresponding constant of `𝒮₂`{.Agda}. The quantifiers are a different matter, because a variable of `𝒮₂`{.Agda} may take a value outside the image of `g`{.Agda}. In the terms of the preceding chapter, such a reading is a `Morphism`{.Agda} of hyperdoctrines, which commutes with the connectives and the atoms but not necessarily with the quantifiers.

Each structure is read with its own truth-value object, and both objects take values in the same set `Ω`{.Agda}. Pointwise computation then compares a connective of one object with the same connective of the other, so the two objects must agree on which truth values hold. We first define this agreement and check it for the two truth-value objects of this book, then construct the reading along `g`{.Agda} as a morphism between the semantic hyperdoctrines.

**Definition** (`Agree`{.Agda}) Two truth-value objects with the same set `Ω`{.Agda} of truth values agree when every truth value holds in the one exactly when it holds in the other.
<!--zh-->
## 沿映射拉回

限制结构在第一投影上读取 `𝒮`{.Agda} 的关系。同样的读法适用于载体之间的任何映射。设结构 `𝒮₁`{.Agda} 与 `𝒮₂`{.Agda} 解释同一组常元，映射 `g`{.Agda} 把 `𝒮₁`{.Agda} 的载体送到 `𝒮₂`{.Agda} 的载体。把 `𝒮₁`{.Agda} 的环境与 `g`{.Agda} 复合，就得到 `𝒮₂`{.Agda} 的环境，因此 `𝒮₂`{.Agda} 的每个谓词都可以在 `𝒮₁`{.Agda} 中读出。这种读法何时尊重逻辑？两个结构都逐点计算联结词，所以只需检查原子与常元：`g`{.Agda} 必须保持成员关系与相等的真值，并把 `𝒮₁`{.Agda} 的每个常元送到 `𝒮₂`{.Agda} 中相应的常元。量词则不同，因为 `𝒮₂`{.Agda} 的变元可以取 `g`{.Agda} 的像之外的值。用上一章的话说，这种读法是语境谓词预层之间的态射 `Morphism`{.Agda}，它与联结词和原子交换，却不一定与量化交换。

每个结构用自己的真值对象来读，而两个真值对象取值于同一个集合 `Ω`{.Agda}。逐点计算于是要把一个对象的联结词与另一个对象的同一联结词相比较，所以两个对象必须在哪些真值成立这一点上相符。我们先定义这种相符，并对本书的两个真值对象验证它，再把沿 `g`{.Agda} 的读法构造为语义语境谓词预层之间的态射。

**定义** (`Agree`{.Agda}) 真值集合同为 `Ω`{.Agda} 的两个真值对象相符，是说每个真值在一个对象中成立当且仅当它在另一个对象中成立。
<!--ja-->
## 写像に沿った引き戻し

制限された構造は、第一射影の上で `𝒮`{.Agda} の関係を読む。同じ読み方は、台の間の任意の写像に沿って行える。構造 `𝒮₁`{.Agda} と `𝒮₂`{.Agda} が同じ定数を解釈し、写像 `g`{.Agda} が `𝒮₁`{.Agda} の台を `𝒮₂`{.Agda} の台へ送るとする。`𝒮₁`{.Agda} の環境に `g`{.Agda} を合成すれば `𝒮₂`{.Agda} の環境が得られるので、`𝒮₂`{.Agda} のどの述語も `𝒮₁`{.Agda} の中で読める。この読み方はいつ論理を尊重するか。どちらの構造も結合子を各点で計算するので、確かめるべきは原子と定数だけである。`g`{.Agda} は所属と等号の真理値を保ち、`𝒮₁`{.Agda} の各定数を `𝒮₂`{.Agda} の対応する定数へ送らなければならない。量化子は事情が異なる。`𝒮₂`{.Agda} の変数は `g`{.Agda} の像の外の値もとりうるからである。前章の言葉でいえば、この読み方はハイパードクトリンの射 `Morphism`{.Agda} であり、結合子と原子とは可換だが、量化子と可換とは限らない。

各構造はそれぞれの真理値対象で読まれ、二つの対象は同じ集合 `Ω`{.Agda} に値をとる。各点ごとの計算では一方の対象の結合子を他方の同じ結合子と比べることになるので、二つの対象はどの真理値が成り立つかについて一致していなければならない。まずこの一致を定義して本書の二つの真理値対象について確かめ、次に `g`{.Agda} に沿った読み方を意味論的なハイパードクトリンの間の射として構成する。

**定義** (`Agree`{.Agda}) 真理値の集合が同じ `Ω`{.Agda} である二つの真理値対象が一致するとは、どの真理値も、一方で成り立つときちょうど他方でも成り立つことである。
<!--/-->

```agda
Agree : ∀ {ℓ₁ ℓ₂ ℓΩ ℓT} {S₁ : Type ℓ₁} {S₂ : Type ℓ₂} {Ω : Type ℓΩ}
      → TruthValues S₁ Ω ℓT → TruthValues S₂ Ω ℓT → Type (ℓ-max ℓΩ ℓT)
Agree {Ω = Ω} 𝒯₁ 𝒯₂ = (a : Ω) → (T₁.⟨ a ⟩ → T₂.⟨ a ⟩) × (T₂.⟨ a ⟩ → T₁.⟨ a ⟩)
  where module T₁ = TruthValues 𝒯₁
        module T₂ = TruthValues 𝒯₂
```

<!--en-->
The truth-value objects of this book come as families, one over each carrier in `Type (ℓ-suc ℓ)`{.Agda}, and the two structures of a pullback usually have different carriers. A family can serve every such pair when any two of its members agree.

**Definition** (`Uniform`{.Agda}) A family of truth-value objects, one over each carrier in a universe, is uniform when any two of its members agree.
<!--zh-->
本书的真值对象以族的形式出现，`Type (ℓ-suc ℓ)`{.Agda} 中的每个载体上各有一个，而拉回所涉及的两个结构通常有不同的载体。只要族中任意两个成员都相符，这个族就能用于每一对这样的结构。

**定义** (`Uniform`{.Agda}) 一族真值对象 (对宇宙中的每个载体各有一个) 是一致的，是说它的任意两个成员都相符。
<!--ja-->
本書の真理値対象は、`Type (ℓ-suc ℓ)`{.Agda} の各台の上に一つずつある族として現れ、引き戻しに関わる二つの構造はふつう台が異なる。族の任意の二つの成員が一致すれば、その族はそのような組のどれにも使える。

**定義** (`Uniform`{.Agda}) 宇宙の各台の上に一つずつある真理値対象の族が一様であるとは、その任意の二つの成員が一致することである。
<!--/-->

```agda
Uniform : ∀ {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} → ((X : Type ℓ) → TruthValues X Ω ℓT) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-max ℓΩ ℓT))
Uniform {ℓ} 𝒯 = (X Y : Type ℓ) → Agree (𝒯 X) (𝒯 Y)
```

<!--en-->
**Lemma** (`sheafUniform`{.Agda}) The strong form is uniform.

**Proof** Over every carrier a truth value holds when its underlying type `⟨_⟩♯`{.Agda} is inhabited, and this type does not mention the carrier. Both directions are the identity.
<!--zh-->
**引理** (`sheafUniform`{.Agda}) 强形式是一致的。

**证明** 在每个载体上，真值成立就是它的底层类型 `⟨_⟩♯`{.Agda} 有居民，而这个类型不涉及载体。两个方向都是恒等函数。
<!--ja-->
**補題** (`sheafUniform`{.Agda}) 強い形は一様である。

**証明** どの台の上でも、真理値が成り立つとはその基礎型 `⟨_⟩♯`{.Agda} に元があることであり、この型は台に言及しない。両方向とも恒等関数である。
<!--/-->

```agda
sheafUniform : ∀ {ℓ} → Uniform (sheafTruth {ℓ})
sheafUniform X Y a = (λ p → p) , (λ p → p)
```

<!--en-->
**Lemma** (`stableUniform`{.Agda}) The stable reading is uniform.

**Proof** The argument is the same: over every carrier, a truth value of `stableTruth`{.Agda} holds when its underlying type `⟨_⟩♯`{.Agda} is inhabited. Only the quantifiers depend on the carrier, and agreement compares truth values, not quantifiers.
<!--zh-->
**引理** (`stableUniform`{.Agda}) 稳定读法是一致的。

**证明** 论证相同：在每个载体上，`stableTruth`{.Agda} 的真值成立就是它的底层类型 `⟨_⟩♯`{.Agda} 有居民。只有量化依赖于载体，而相符比较的是真值，不是量化。
<!--ja-->
**補題** (`stableUniform`{.Agda}) 安定な読み方は一様である。

**証明** 議論は同じである。どの台の上でも、`stableTruth`{.Agda} の真理値が成り立つとはその基礎型 `⟨_⟩♯`{.Agda} に元があることである。台に依存するのは量化だけであり、一致が比べるのは真理値であって量化ではない。
<!--/-->

```agda
stableUniform : ∀ {ℓ} → Uniform (stableTruth {ℓ})
stableUniform X Y a = (λ p → p) , (λ p → p)
```

<!--en-->
The module below fixes the two structures, a truth-value object for each, a proof that the two objects agree, and the interpretations `ι₁`{.Agda} and `ι₂`{.Agda} of a common constant domain `K`{.Agda}.
<!--zh-->
下面的模块固定这两个结构、各自的真值对象、两个真值对象相符的证明，以及它们对共同常元域 `K`{.Agda} 的解释 `ι₁`{.Agda} 与 `ι₂`{.Agda}。
<!--ja-->
次のモジュールは、二つの構造、それぞれの真理値対象、二つの対象が一致することの証明、そして共通の定数域 `K`{.Agda} についての解釈 `ι₁`{.Agda}、`ι₂`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Pullback {ℓ ℓΩ ℓT ℓK} {Ω : Type ℓΩ} {K : Type ℓK} (𝒮₁ 𝒮₂ : ZFStructure ℓ Ω)
                (𝒯₁ : TruthValues (S 𝒮₁) Ω ℓT) (𝒯₂ : TruthValues (S 𝒮₂) Ω ℓT) (agree : Agree 𝒯₁ 𝒯₂)
                (ι₁ : K → S 𝒮₁) (ι₂ : K → S 𝒮₂) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The relations of the two structures are opened with the indices `₁` and `₂`.
<!--zh-->
两个结构的关系以下标 `₁` 与 `₂` 打开。
<!--ja-->
二つの構造の関係は、添字 `₁` と `₂` を付けて開く。
<!--/-->

```agda
  open ZFStructure 𝒮₁ using () renaming ( _∈ˢ_ to _∈₁_ ; _≈ˢ_ to _≈₁_ )
  open ZFStructure 𝒮₂ using () renaming ( _∈ˢ_ to _∈₂_ ; _≈ˢ_ to _≈₂_ )
```

<!--en-->
The semantic hyperdoctrines of the two structures are `Sem₁`{.Agda} and `Sem₂`{.Agda}, with the truth-value objects `𝒯₁`{.Agda} and `𝒯₂`{.Agda}. They are public, so that a module applying `Pullback`{.Agda} works in exactly these hyperdoctrines. A semantic hyperdoctrine built again with `Semantic`{.Agda} is a separate record, and Agda identifies it with these only by comparing the two field by field, which is slow.
<!--zh-->
两个结构的语义语境谓词预层是 `Sem₁`{.Agda} 与 `Sem₂`{.Agda}，真值对象分别为 `𝒯₁`{.Agda} 与 `𝒯₂`{.Agda}。它们是公开的，这样应用 `Pullback`{.Agda} 的模块就恰好在这两个语境谓词预层中工作。用 `Semantic`{.Agda} 重新构造的语义语境谓词预层是另一个记录，Agda 只有逐个字段比较两者，才能把它与这里的语境谓词预层等同起来，而这种比较很慢。
<!--ja-->
二つの構造の意味論的なハイパードクトリンは `Sem₁`{.Agda} と `Sem₂`{.Agda} であり、真理値対象はそれぞれ `𝒯₁`{.Agda} と `𝒯₂`{.Agda} である。これらは公開されているので、`Pullback`{.Agda} を適用するモジュールはまさにこれらのハイパードクトリンの中で作業する。`Semantic`{.Agda} で作り直した意味論的なハイパードクトリンは別のレコードであり、Agda はそれをここでのものとフィールドごとに比較して初めて同一視する。この比較は遅い。
<!--/-->

```agda
  module Sem₁ = Semantic 𝒮₁ 𝒯₁ ι₁
  module Sem₂ = Semantic 𝒮₂ 𝒯₂ ι₂
```

<!--en-->
Agreement determines the connectives. In a truth-value object, two truth values with the same underlying proposition are equal (`Ω-ext`{.Agda}), and the laws of each connective fix its underlying proposition. So each connective of `𝒯₂`{.Agda} equals the same connective of `𝒯₁`{.Agda}: a proof is carried across by `agree`{.Agda}, taken apart by the laws of one object, and put together by the laws of the other. The operations of the two objects are written with the prefixes `T₁`{.Agda} and `T₂`{.Agda}.
<!--zh-->
相符决定了联结词。在真值对象中，底层命题相同的两个真值相等 (`Ω-ext`{.Agda})，而每个联结词的规律确定了它的底层命题。所以 `𝒯₂`{.Agda} 的每个联结词都等于 `𝒯₁`{.Agda} 的同一联结词：证明经 `agree`{.Agda} 搬过去，按一个对象的规律拆开，再按另一个对象的规律拼起来。两个对象的运算分别带前缀 `T₁`{.Agda} 与 `T₂`{.Agda}。
<!--ja-->
一致性は結合子を決める。真理値対象では、基礎命題が同じ二つの真理値は等しく (`Ω-ext`{.Agda})、各結合子の法則はその基礎命題を定める。したがって `𝒯₂`{.Agda} の各結合子は `𝒯₁`{.Agda} の同じ結合子に等しい。証明を `agree`{.Agda} で移し、一方の対象の法則で分解し、他方の対象の法則で組み立てればよい。二つの対象の演算には、それぞれ接頭辞 `T₁`{.Agda} と `T₂`{.Agda} を付けて書く。
<!--/-->

```agda
  private module T₁ = TruthValues 𝒯₁
  private module T₂ = TruthValues 𝒯₂
```

<!--en-->
Name the two directions of agreement: `up`{.Agda}, from `𝒯₂`{.Agda} to `𝒯₁`{.Agda}, is the second component of `agree`{.Agda}, and `down`{.Agda}, from `𝒯₁`{.Agda} to `𝒯₂`{.Agda}, is the first.
<!--zh-->
为相符的两个方向命名：从 `𝒯₂`{.Agda} 到 `𝒯₁`{.Agda} 的 `up`{.Agda} 是 `agree`{.Agda} 的第二分量，从 `𝒯₁`{.Agda} 到 `𝒯₂`{.Agda} 的 `down`{.Agda} 是第一分量。
<!--ja-->
一致性の二つの向きに名前を付ける。`𝒯₂`{.Agda} から `𝒯₁`{.Agda} への `up`{.Agda} は `agree`{.Agda} の第二成分であり、`𝒯₁`{.Agda} から `𝒯₂`{.Agda} への `down`{.Agda} は第一成分である。
<!--/-->

```agda
  private
    up : (a : Ω) → T₂.⟨ a ⟩ → T₁.⟨ a ⟩
    up a = agree a .snd
    down : (a : Ω) → T₁.⟨ a ⟩ → T₂.⟨ a ⟩
    down a = agree a .fst
```

<!--en-->
Truth holds in both objects and falsity in neither, so by extensionality in `T₁`{.Agda} each is the same truth value on both sides.
<!--zh-->
真在两个对象中都成立，假在两个对象中都不成立，所以由 `T₁`{.Agda} 中的外延性，两侧的真与假分别是同一个真值。
<!--ja-->
真はどちらの対象でも成り立ち、偽はどちらでも成り立たない。したがって `T₁`{.Agda} での外延性により、真も偽も両側で同じ真理値である。
<!--/-->

```agda
    ⊤-agree : T₂.⊤ ≡ T₁.⊤
    ⊤-agree = T₁.Ω-ext (λ _ → T₁.⊤-in) (λ _ → up T₂.⊤ T₂.⊤-in)
    ⊥-agree : T₂.⊥ ≡ T₁.⊥
    ⊥-agree = T₁.Ω-ext (λ h → ⊥₀-rec (T₂.⊥-out (down T₂.⊥ h))) (λ h → ⊥₀-rec (T₁.⊥-out h))
```

<!--en-->
A conjunction is taken apart into its two halves and put together again in the other object.
<!--zh-->
合取被拆成两半，再在另一个对象中拼起来。
<!--ja-->
連言は二つの半分に分解され、他方の対象で組み立て直される。
<!--/-->

```agda
    ∧-agree : (a b : Ω) → a T₂.∧ b ≡ a T₁.∧ b
    ∧-agree a b = T₁.Ω-ext
      (λ h → T₁.∧-in (up a (T₂.∧-fst (down (a T₂.∧ b) h))) (up b (T₂.∧-snd (down (a T₂.∧ b) h))))
      (λ h → up (a T₂.∧ b) (T₂.∧-in (down a (T₁.∧-fst h)) (down b (T₁.∧-snd h))))
```

<!--en-->
A disjunction of `T₂`{.Agda} is eliminated in `T₂`{.Agda} itself, with the disjunction of `T₁`{.Agda} as its target. Both objects share the truth values `Ω`{.Agda}, so this target is available, and agreement carries each disjunct across and the result back.
<!--zh-->
`T₂`{.Agda} 的析取在 `T₂`{.Agda} 自身中消去，目标是 `T₁`{.Agda} 的析取。两个对象共用真值集合 `Ω`{.Agda}，所以这个目标可用；相符把每个析取支搬过去，再把结果搬回来。
<!--ja-->
`T₂`{.Agda} の選言は `T₂`{.Agda} 自身の中で、`T₁`{.Agda} の選言を行き先として除去される。二つの対象は真理値 `Ω`{.Agda} を共有するので、この行き先をとることができる。一致性が各選言肢を移し、結果を戻す。
<!--/-->

```agda
    ∨-agree : (a b : Ω) → a T₂.∨ b ≡ a T₁.∨ b
    ∨-agree a b = T₁.Ω-ext
      (λ h → up (a T₁.∨ b) (T₂.∨-elim {c = a T₁.∨ b} (λ x → down (a T₁.∨ b) (T₁.∨-inl (up a x)))
                                                     (λ y → down (a T₁.∨ b) (T₁.∨-inr (up b y)))
                                                     (down (a T₂.∨ b) h)))
```

<!--en-->
In the other direction the roles of the two objects are exchanged.
<!--zh-->
反方向上，两个对象的角色互换。
<!--ja-->
逆向きでは、二つの対象の役割が入れ替わる。
<!--/-->

```agda
      (T₁.∨-elim {c = a T₂.∨ b} (λ x → up (a T₂.∨ b) (T₂.∨-inl (down a x)))
                                (λ y → up (a T₂.∨ b) (T₂.∨-inr (down b y))))
```

<!--en-->
An implication is applied in one object and abstracted in the other.
<!--zh-->
蕴涵在一个对象中被应用，在另一个对象中被抽象。
<!--ja-->
含意は一方の対象で適用され、他方の対象で抽象される。
<!--/-->

```agda
    ⇒-agree : (a b : Ω) → a T₂.⇒ b ≡ a T₁.⇒ b
    ⇒-agree a b = T₁.Ω-ext
      (λ h → T₁.⇒-intro λ x → up b (T₂.⇒-elim (down (a T₂.⇒ b) h) (down a x)))
      (λ h → up (a T₂.⇒ b) (T₂.⇒-intro λ x → down b (T₁.⇒-elim h (up a x))))
```

<!--en-->
Now fix the map `g`{.Agda} and the three conditions on it: `g-con`{.Agda} says that `g`{.Agda} sends the constants of `𝒮₁`{.Agda} to those of `𝒮₂`{.Agda}, while `g-∈`{.Agda} and `g-≈`{.Agda} say that it preserves the truth values of membership and equality.
<!--zh-->
现在固定映射 `g`{.Agda} 及其三个条件：`g-con`{.Agda} 说 `g`{.Agda} 把 `𝒮₁`{.Agda} 的常元送到 `𝒮₂`{.Agda} 的常元，`g-∈`{.Agda} 与 `g-≈`{.Agda} 说它保持成员关系与相等的真值。
<!--ja-->
ここで写像 `g`{.Agda} とそれについての三つの条件を固定する。`g-con`{.Agda} は `g`{.Agda} が `𝒮₁`{.Agda} の定数を `𝒮₂`{.Agda} の定数へ送ることを、`g-∈`{.Agda} と `g-≈`{.Agda} は所属と等号の真理値を保つことを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Along (g : S 𝒮₁ → S 𝒮₂) (g-con : (c : K) → g (ι₁ c) ≡ ι₂ c)
               (g-∈ : (x y : S 𝒮₁) → g x ∈₂ g y ≡ x ∈₁ y)
               (g-≈ : (x y : S 𝒮₁) → g x ≈₂ g y ≡ x ≈₁ y) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Evaluating a term commutes with `g`{.Agda}. A variable is looked up on both sides, and for a constant the equation is `g-con`{.Agda} read backwards.
<!--zh-->
词项的求值与 `g`{.Agda} 交换。变元在两侧都是查找；对常元，等式就是反过来读的 `g-con`{.Agda}。
<!--ja-->
項を評価する操作は `g`{.Agda} と可換である。変数はどちらの側でも参照であり、定数については等式は逆向きに読んだ `g-con`{.Agda} である。
<!--/-->

```agda
    private
      tm-g : {n : ℕ} (t : Term K n) (ρ : Sem₁.Env n) → Sem₂.⟦ t ⟧ₜ (λ i → g (ρ i)) ≡ g (Sem₁.⟦ t ⟧ₜ ρ)
      tm-g (con c) ρ = sym (g-con c)
      tm-g (var i) ρ = refl
```

<!--en-->
**Construction** (`morphism`{.Agda}) For `g`{.Agda} with these three conditions, define the pullback along `g`{.Agda}, a morphism from the semantic hyperdoctrine of `𝒮₂`{.Agda} to that of `𝒮₁`{.Agda}. Its action reads a predicate `p`{.Agda} of `𝒮₂`{.Agda} in an environment `ρ`{.Agda} of `𝒮₁`{.Agda} as `p`{.Agda} at the environment `λ i → g (ρ i)`{.Agda}.
<!--zh-->
**构造** (`morphism`{.Agda}) 给定满足这三个条件的 `g`{.Agda}，定义沿 `g`{.Agda} 的拉回，即从 `𝒮₂`{.Agda} 的语义语境谓词预层到 `𝒮₁`{.Agda} 的语义语境谓词预层的态射。它的作用在 `𝒮₁`{.Agda} 的环境 `ρ`{.Agda} 中把 `𝒮₂`{.Agda} 的谓词 `p`{.Agda} 读作 `p`{.Agda} 在环境 `λ i → g (ρ i)`{.Agda} 处的值。
<!--ja-->
**構成** (`morphism`{.Agda}) この三つの条件を満たす `g`{.Agda} に対し、`g`{.Agda} に沿った引き戻し、すなわち `𝒮₂`{.Agda} の意味論的なハイパードクトリンから `𝒮₁`{.Agda} のそれへの射を定める。その作用は、`𝒮₁`{.Agda} の環境 `ρ`{.Agda} において、`𝒮₂`{.Agda} の述語 `p`{.Agda} を環境 `λ i → g (ρ i)`{.Agda} での `p`{.Agda} の値として読む。
<!--/-->

```agda
    morphism : Morphism Sem₂.hyperdoctrine Sem₁.hyperdoctrine
    morphism = record
      { act    = λ p ρ → p (λ i → g (ρ i))
```

<!--en-->
Reindexing evaluates the terms of a substitution, so commutation with reindexing is `tm-g`{.Agda} at each variable. Truth and falsity are constant predicates, and their values agree.
<!--zh-->
重新索引对代入中的项求值，所以与重新索引的交换就是在每个变元处应用 `tm-g`{.Agda}。真与假是常值谓词，两侧的值相等。
<!--ja-->
再添字付けは代入の項を評価するので、再添字付けとの可換性は各変数での `tm-g`{.Agda} である。真と偽は定数の述語であり、両側の値は一致する。
<!--/-->

```agda
      ; act-[] = λ a σ → funExt λ ρ → cong a (funExt λ i → tm-g (σ i) ρ)
      ; act-⊤  = funExt λ _ → ⊤-agree
      ; act-⊥  = funExt λ _ → ⊥-agree
```

<!--en-->
The binary connectives are computed pointwise, so they commute at each environment by `∧-agree`{.Agda}, `∨-agree`{.Agda} and `⇒-agree`{.Agda}.
<!--zh-->
二元联结词逐点计算，所以在每个环境处由 `∧-agree`{.Agda}、`∨-agree`{.Agda} 与 `⇒-agree`{.Agda} 交换。
<!--ja-->
二項結合子は各点ごとに計算されるので、各環境で `∧-agree`{.Agda}、`∨-agree`{.Agda}、`⇒-agree`{.Agda} によって可換である。
<!--/-->

```agda
      ; act-∧  = λ a b → funExt λ ρ → ∧-agree (a (λ i → g (ρ i))) (b (λ i → g (ρ i)))
      ; act-∨  = λ a b → funExt λ ρ → ∨-agree (a (λ i → g (ρ i))) (b (λ i → g (ρ i)))
      ; act-⇒  = λ a b → funExt λ ρ → ⇒-agree (a (λ i → g (ρ i))) (b (λ i → g (ρ i)))
```

<!--en-->
The atoms read the two relations at the first two variables, so here the conditions `g-∈`{.Agda} and `g-≈`{.Agda} are used.
<!--zh-->
原子在前两个变元处读取两种关系，所以这里要用到条件 `g-∈`{.Agda} 与 `g-≈`{.Agda}。
<!--ja-->
原子は最初の二つの変数で二つの関係を読むので、ここで条件 `g-∈`{.Agda} と `g-≈`{.Agda} を使う。
<!--/-->

```agda
      ; act-∈  = funExt λ ρ → g-∈ (ρ zero) (ρ (suc zero))
      ; act-≈  = funExt λ ρ → g-≈ (ρ zero) (ρ (suc zero)) }
```

</div>
</details>

</div>
</details>

<!--en-->
Restriction is the instance of this construction along `fst`{.Agda}: the relations of `𝒮 ↾ M`{.Agda} are by definition those of `𝒮`{.Agda} at first projections, so both conditions on the relations hold by `refl`{.Agda}. The construction asks nothing of the quantifiers, and the morphism need not commute with them: a variable of `𝒮`{.Agda} may take a value outside `M`{.Agda}. For a formula with quantifiers, the preservation theorem [preserve](FOL.Hyperdoctrine.html#Morphism.preserve){.Agda} of the preceding chapter applies only once the obligations at its quantifiers are met.
<!--zh-->
限制是这一构造沿 `fst`{.Agda} 的实例：`𝒮 ↾ M`{.Agda} 的关系按定义就是 `𝒮`{.Agda} 在第一投影上的关系，所以两个关系条件都由 `refl`{.Agda} 成立。这一构造对量化没有任何要求，所得的态射也不一定与量化交换：`𝒮`{.Agda} 的变元可以取 `M`{.Agda} 之外的值。对含量词的公式，上一章的保持定理 [preserve](FOL.Hyperdoctrine.html#Morphism.preserve){.Agda} 只有在其量词处的义务得到满足后才适用。
<!--ja-->
制限は、この構成の `fst`{.Agda} に沿った例である。`𝒮 ↾ M`{.Agda} の関係は定義により第一射影の上での `𝒮`{.Agda} の関係なので、関係についての二つの条件はどちらも `refl`{.Agda} で成り立つ。この構成は量化には何も要求せず、得られる射も量化と可換とは限らない。`𝒮`{.Agda} の変数は `M`{.Agda} の外の値もとりうるからである。量化子を含む論理式については、前章の保存定理 [preserve](FOL.Hyperdoctrine.html#Morphism.preserve){.Agda} は、その量化子での義務が満たされて初めて適用できる。
<!--/-->

<!--en-->
## Recap

A structure supplies a carrier and interpretations of equality and membership, with values in a chosen type of truth values and with no laws. A truth-value object combines these values by connectives and quantifiers. The book reads its structures in two of them: the stable propositions, which give the stable reading in which set theory is stated, and the null propositions, which give the strong form of the same propositions. Once a truth-value object is fixed, membership has proof types, and a transitive class contains every member of each of its elements. With an interpretation of the constants, the structure then determines a semantic hyperdoctrine whose operations are computed in each environment. In the strong form over a sheaf, the unique witness of an existential is given as data. Restricting the carrier by a proposition-valued predicate keeps both relations, and dependent pairs with equal first components are equal. A map between carriers that preserves the constants and both relations pulls predicates back. When the two truth-value objects agree on which truth values hold, as the two families of the book do over all carriers, this pullback is a morphism between the semantic hyperdoctrines. Such a morphism need not commute with the quantifiers. Through the semantic hyperdoctrine every formula already has a truth value in each environment. The next chapter defines this truth value directly, by recursion on [formulas]{.term-ref #object-formula}, and shows that the two agree.
<!--zh-->
## 小结

结构给出载体以及相等和成员关系的解释，其值取在选定的真值类型中，并且不附加任何定律。真值对象用联结词和量化组合这些真值。本书用两个真值对象读结构：稳定命题，它给出陈述集合论所用的稳定读法；以及零化命题，它给出同一些命题的强形式。固定真值对象之后，成员关系就有了证明类型，而传递类包含其每个元素的所有元素。再给出常元的解释，结构就确定一个语义语境谓词预层，它的运算在每个环境中逐个计算。在[层]{.term-ref #sheaf}上的强形式中，存在量化的唯一见证作为数据给出。用命题值谓词限制载体时，两种关系都保留下来，而第一分量相等的依值对相等。保持常元与两种关系的载体映射可以拉回谓词。当两个真值对象在哪些真值成立上相符时 (本书的两族真值对象在所有载体上都如此)，这个拉回就是语义语境谓词预层之间的态射。这样的态射不一定与量化交换。借助语义语境谓词预层，每个公式在每个环境中都已经有了真值。下一章将对[公式]{.term-ref #object-formula}递归地直接定义这个真值，并证明两者一致。
<!--ja-->
## まとめ

構造は、台と、等号・所属の解釈を与える。その値は選んだ真理値の型にとられ、どの法則も課されない。真理値対象は、これらの真理値を結合子と量化で組み合わせる。本書は二つの真理値対象で構造を読む。一つは安定な命題で、集合論を述べる安定な読み方を与える。もう一つは零化命題で、同じ命題の強い形を与える。真理値対象を固定すれば所属は証明の型をもち、推移的クラスはその各元のすべての要素を含む。さらに定数の解釈を与えれば、構造は意味論的なハイパードクトリンを定め、その演算は各環境で計算される。層の上の強い形では、存在量化の一意な証人がデータとして与えられる。命題値の述語で台を制限しても二つの関係は保たれ、第一成分が等しい依存対は等しい。定数と二つの関係を保つ台の間の写像は述語を引き戻す。二つの真理値対象がどの真理値が成り立つかについて一致するとき (本書の二つの族はすべての台の上でそうである)、この引き戻しは意味論的なハイパードクトリンの間の射である。そのような射は量化と可換とは限らない。意味論的なハイパードクトリンを通じて、どの論理式もすでに各環境で真理値をもつ。次章では、この真理値を[論理式]{.term-ref #object-formula}についての再帰で直接定め、二つが一致することを示す。
<!--/-->
