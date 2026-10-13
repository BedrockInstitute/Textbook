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

The preceding chapter told us which claims about sets can be written, but not what would make one true. Before asking whether a written claim holds, we must decide what objects its expressions can refer to and how to test the two basic claims: that two objects are equal or that one belongs to the other. A **[structure]{.term-ref #structure}** supplies those choices.

This chapter specifies the data of a structure, then constructs its restriction to the objects satisfying a chosen property, and finally compares two structures along a map between their carriers. No set-theoretic axiom is assumed here.
<!--zh-->

上一章规定了关于集合的陈述可以怎样写，却还没有说明它们何时成立。要讨论一条陈述是否成立，首先要选定它所谈论的对象，再为「两个对象相等」和「一个对象属于另一个」给出解释。这些数据合在一起，就构成一个**[结构]{.term-ref #structure}**。

本章先定义结构，再把对象的范围限制为满足某种性质的那些对象，构造相应的[限制结构]{.term-ref #structure}，最后沿载体之间的映射比较两个结构。整个过程不假设任何集合论公理。
<!--ja-->

前章では集合についてどのような主張を書けるかを定めたが、その主張がいつ成り立つかはまだ決めていない。書かれた主張の意味を定めるには、そこで指す対象の範囲と、二つの基本的な関係、すなわち対象どうしの等しさと所属をどう判定するかを選ぶ必要がある。その選択を与えるのが**[構造]{.term-ref #structure}**である。

本章ではまず構造に必要なデータを定め、続いて、ある性質を満たす対象だけに[制限した構造]{.term-ref #structure}を作り、最後に台の間の写像に沿って二つの構造を比べる。ここでは集合論の公理を仮定しない。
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
The remaining fields give a truth value for each [ordered pair]{.term-ref #ordered-pair} of carrier elements. The value `x ∈ˢ y`{.Agda} belongs to `Ω`; a formula built by [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} in the previous chapter is still a piece of syntax. The `record`{.Agda} does not yet say how [terms]{.term-ref #object-term} denote elements, nor whether either relation obeys a set-theoretic axiom.
<!--zh-->
余下两个字段各自接收两个载体元素，并返回一个真值。因此，`x ∈ˢ y`{.Agda} 是 `Ω` 中的一个值，而上一章用 [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} 构成的公式只是一段语法。这个 `record`{.Agda} 只提供载体和关系，不规定[词项]{.term-ref #object-term}怎样指代载体元素，也不要求两种关系满足集合论公理。
<!--ja-->
残る二つのフィールドは、台の元の組ごとに真理値を与える。`x ∈ˢ y`{.Agda} の値は `Ω` に属するが、前章で [_∈̇_](FOL.Syntax.html#Formula._∈̇_){.Agda} から作る論理式はまだ構文にすぎない。このレコードは、[項]{.term-ref #object-term}が台の元をどう指すかも、二つの関係が集合論の公理を満たすかどうかも定めない。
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

The relations of a structure take values in `Ω`{.Agda}. When `Ω`{.Agda} carries the operations of a [truth-value object]{.term-ref #truth-value-object}, the structure determines a [hyperdoctrine]{.term-ref #hyperdoctrine} whose predicates are functions from environments to `Ω`{.Agda}. This section constructs it; its operations are computed pointwise, exactly as in Tarski's definition of truth.

Host propositions with the Prelude's connectives form one such object; in it, disjunction and existence are propositional truncations. This book reads its structures in two other objects over the same carriers: the null propositions `Ω♯⁺ ℓ`{.Agda}, with disjunction and existence as sheaf existentials, and the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}, with disjunction and existence as double negations. Both are given for every carrier in `Type (ℓ-suc ℓ)`{.Agda}, and in both the connectives do not depend on the carrier; only the quantifiers range over it. They are not two logics: the second is the stable reading, the logic in which the book states set theory, and the first gives the strong form of its propositions, which constructions provide and which implies the stable one.

**Construction** (`sheafTruth`{.Agda}) Over a carrier in `Type (ℓ-suc ℓ)`{.Agda}, the null propositions `Ω♯⁺ ℓ`{.Agda} form a truth-value object. The underlying type is `⟨_⟩♯`{.Agda}, and truth values with equivalent underlying types are equal by `Ω♯⁺≡`{.Agda}. The connectives and quantifiers come from `Connectives`{.Agda}. Disjunction and existence are sheaf existentials, introduced by `∣_∣♯`{.Agda} and eliminated into a null proposition with `rec♯`{.Agda}. The remaining laws are those of host propositions: truth is proved by `tt*`{.Agda}, conjunction is a pair, and implication and universal quantification are functions.
<!--zh-->
## 真值与解释

结构的关系取值于 `Ω`{.Agda}。当 `Ω`{.Agda} 带有[真值对象]{.term-ref #truth-value-object}的运算时，结构就确定一个[语境谓词预层]{.term-ref #hyperdoctrine}，其谓词是从环境到 `Ω`{.Agda} 的函数。本节构造它；它的运算逐点计算，与 Tarski 的真值定义完全一致。

宿主的命题连同基础词汇中的联结词也构成一个真值对象，其中析取与存在量化都是命题截断。本书则在同样的载体上用另外两个真值对象读结构：零化命题 `Ω♯⁺ ℓ`{.Agda}，其析取与存在量化是层化存在量化；稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}，其析取与存在量化是双重否定。两者都对 `Type (ℓ-suc ℓ)`{.Agda} 中的每个载体给出，并且联结词都不依赖载体，只有量化在载体上取值。它们不是两种逻辑：第二个是稳定读法，即本书陈述集合论所用的逻辑；第一个给出其命题的强形式，强形式由构造提供，并推出稳定的形式。

**构造** (`sheafTruth`{.Agda}) 对 `Type (ℓ-suc ℓ)`{.Agda} 中的载体，零化命题 `Ω♯⁺ ℓ`{.Agda} 构成真值对象。底层类型是 `⟨_⟩♯`{.Agda}，底层类型等价的真值由 `Ω♯⁺≡`{.Agda} 相等。联结词与量化取自 `Connectives`{.Agda}。析取与存在量化是层化存在量化，由 `∣_∣♯`{.Agda} 引入，用 `rec♯`{.Agda} 消去到零化命题中。其余规律与宿主的命题相同：真由 `tt*`{.Agda} 证明，合取是序对，蕴涵与全称量化是函数。
<!--ja-->
## 真理値と解釈

構造の関係は `Ω`{.Agda} に値をとる。`Ω`{.Agda} が[真理値対象]{.term-ref #truth-value-object}の演算を備えるとき、構造は、環境から `Ω`{.Agda} への関数を述語とする[ハイパードクトリン]{.term-ref #hyperdoctrine}を定める。本節ではそれを構成する。その演算は各点で計算され、Tarski の真理の定義とまったく同じである。

ホストの命題も、基礎語彙の結合子とともに真理値対象をなす。そこでは選言と存在量化は命題的切り詰めである。本書は同じ台の上の別の二つの真理値対象で構造を読む。一つは零化命題 `Ω♯⁺ ℓ`{.Agda} で、選言と存在量化は層化存在量化である。もう一つは安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} で、選言と存在量化は二重否定である。どちらも `Type (ℓ-suc ℓ)`{.Agda} のすべての台に対して与えられ、どちらでも結合子は台によらず、量化だけが台の上を動く。これらは二つの論理ではない。二つ目は安定な読み方、すなわち本書が集合論を述べる論理であり、一つ目はその命題の強い形を与える。強い形は構成が与えるものであり、安定な形を導く。

**構成** (`sheafTruth`{.Agda}) `Type (ℓ-suc ℓ)`{.Agda} の台の上で、零化命題 `Ω♯⁺ ℓ`{.Agda} は真理値対象をなす。基礎型は `⟨_⟩♯`{.Agda} であり、基礎型が同値な真理値は `Ω♯⁺≡`{.Agda} によって等しい。結合子と量化は `Connectives`{.Agda} による。選言と存在量化は層化存在量化であり、`∣_∣♯`{.Agda} で導入され、`rec♯`{.Agda} で零化命題へ除去される。残りの法則はホストの命題の場合と同じである。真は `tt*`{.Agda} で証明され、連言は対であり、含意と全称量化は関数である。
<!--/-->

```agda
sheafTruth : ∀ {ℓ} (S : Type (ℓ-suc ℓ)) → TruthValues S (Ω♯⁺ ℓ) (ℓ-suc ℓ)
sheafTruth {ℓ} S = record
  { isSetΩ = isSetHProp♯ ℓ (ℓ-suc ℓ) ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → ⟨ a .fst ⟩isProp
  ; Ω-ext = Ω♯⁺≡ ; ⊤ = ⊤̃ ; ⊥ = ⊥̃ ; _∧_ = _∧̃_ ; _∨_ = _∨̃_ ; _⇒_ = _⇒̃_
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
Disjunction is a sheaf existential. Its injections apply `∣_∣♯`{.Agda} to `inl`{.Agda} and `inr`{.Agda}, and its elimination applies `rec♯`{.Agda} with the nullness proof of the target.
<!--zh-->
析取是层化存在量化。它的两个注入把 `∣_∣♯`{.Agda} 作用于 `inl`{.Agda} 与 `inr`{.Agda}，它的消去则用目标的零化性证明应用 `rec♯`{.Agda}。
<!--ja-->
選言は層化存在量化である。二つの導入は `∣_∣♯`{.Agda} を `inl`{.Agda} と `inr`{.Agda} に適用し、除去は行き先の零化性の証明とともに `rec♯`{.Agda} を適用する。
<!--/-->

```agda
  ; ∨-inl = λ a → ∣ inl a ∣♯ ; ∨-inr = λ b → ∣ inr b ∣♯
  ; ∨-elim = λ {c = c} f g → rec♯ (c .fst) (c .snd) (⊎-rec f g)
```

<!--en-->
Implication needs only functions. The existential and universal quantifiers over the carrier `S`{.Agda} are the sheaf existential `∃̃[ x ∶ S ] P`{.Agda} and the universal quantifier `∀̃[ x ∶ S ] P`{.Agda} of `Connectives`{.Agda}.
<!--zh-->
蕴涵只需要函数。载体 `S`{.Agda} 上的存在量词与全称量词，是 `Connectives`{.Agda} 中的层化存在量化 `∃̃[ x ∶ S ] P`{.Agda} 与全称量词 `∀̃[ x ∶ S ] P`{.Agda}。
<!--ja-->
含意には関数だけが要る。台 `S`{.Agda} 上の存在量化と全称量化は、`Connectives`{.Agda} の層化存在量化 `∃̃[ x ∶ S ] P`{.Agda} と全称量化 `∀̃[ x ∶ S ] P`{.Agda} である。
<!--/-->

```agda
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = λ f → ∃̃[ x ∶ S ] f x ; ∀[_] = λ f → ∀̃[ x ∶ S ] f x
```

<!--en-->
The existential is introduced by `∣_∣♯`{.Agda} applied to a witness and its property, and eliminated by `rec♯`{.Agda}. The universal quantifier is a function. The last line opens `Connectives {ℓ}`{.Agda} for the notation used above.
<!--zh-->
存在量词由 `∣_∣♯`{.Agda} 作用于见证及其性质而引入，由 `rec♯`{.Agda} 消去。全称量词是函数。最后一行为上面用到的记号打开 `Connectives {ℓ}`{.Agda}。
<!--ja-->
存在量化は、証人とその性質に `∣_∣♯`{.Agda} を適用して導入され、`rec♯`{.Agda} で除去される。全称量化は関数である。最終行は、上で使った記法のために `Connectives {ℓ}`{.Agda} を開く。
<!--/-->

```agda
  ; ∃-intro = λ x fx → ∣ x , fx ∣♯
  ; ∃-elim = λ {c = c} f → rec♯ (c .fst) (c .snd) (λ p → f (p .fst) (p .snd))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }
  where open Connectives {ℓ}
```

<!--en-->
The second object gives the [stable reading]{.term-ref #stable-reading} of the chapter on internal classical logic. Its truth values are tested at their own level `ℓ-suc ℓ`{.Agda}, so each of them is stable: a double negation of a truth value already proves it (`null→stable`{.Agda}). This is all its eliminations need.

**Construction** (`stableTruth`{.Agda}) Over a carrier in `Type (ℓ-suc ℓ)`{.Agda}, the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda} form a truth-value object. The underlying type is again `⟨_⟩♯`{.Agda}, and truth values with equivalent underlying types are equal by `Ω♯≡`{.Agda}. Each connective is a type former reflected into the truth values. Truth, falsity, conjunction and implication need no reflection: they are `⊤̃`{.Agda}, `⊥̃`{.Agda}, `_∧̃_`{.Agda} and `_⇒̃_`{.Agda} of `Connectives`{.Agda} at level `ℓ-suc ℓ`{.Agda}. Disjunction is `_∨̄_`{.Agda} of the chapter on internal classical logic, the reflection of the sum of the two underlying types.
<!--zh-->
第二个真值对象给出内部经典逻辑一章的[稳定读法]{.term-ref #stable-reading}。它的真值在自身等级 `ℓ-suc ℓ`{.Agda} 上接受检验，所以每个真值都是稳定的：一个真值的双重否定已经证明它 (`null→stable`{.Agda})。它的消去规则只需要这一点。

**构造** (`stableTruth`{.Agda}) 对 `Type (ℓ-suc ℓ)`{.Agda} 中的载体，稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda} 构成真值对象。底层类型仍是 `⟨_⟩♯`{.Agda}，底层类型等价的真值由 `Ω♯≡`{.Agda} 相等。每个联结词都是反射到真值中的类型构造。真、假、合取与蕴涵不需要反射：它们就是等级 `ℓ-suc ℓ`{.Agda} 上 `Connectives`{.Agda} 的 `⊤̃`{.Agda}、`⊥̃`{.Agda}、`_∧̃_`{.Agda} 与 `_⇒̃_`{.Agda}。析取是内部经典逻辑一章的 `_∨̄_`{.Agda}，即两个底层类型之和类型的反射。
<!--ja-->
二つ目の真理値対象は、内部古典論理の章の[安定な読み方]{.term-ref #stable-reading}を与える。その真理値は自分のレベル `ℓ-suc ℓ`{.Agda} で検査されるので、どれも安定である。真理値の二重否定がすでにその真理値を証明する (`null→stable`{.Agda})。除去則に必要なのはこれだけである。

**構成** (`stableTruth`{.Agda}) `Type (ℓ-suc ℓ)`{.Agda} の台の上で、安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} は真理値対象をなす。基礎型はやはり `⟨_⟩♯`{.Agda} であり、基礎型が同値な真理値は `Ω♯≡`{.Agda} によって等しい。各結合子は、真理値へ反射した型の構成である。真、偽、連言、含意には反射が要らない。それらはレベル `ℓ-suc ℓ`{.Agda} の `Connectives`{.Agda} の `⊤̃`{.Agda}、`⊥̃`{.Agda}、`_∧̃_`{.Agda}、`_⇒̃_`{.Agda} である。選言は内部古典論理の章の `_∨̄_`{.Agda}、すなわち二つの基礎型の直和型の反射である。
<!--/-->

```agda
stableTruth : ∀ {ℓ} (S : Type (ℓ-suc ℓ)) → TruthValues S (Ω♯ (ℓ-suc ℓ)) (ℓ-suc ℓ)
stableTruth {ℓ} S = record
  { isSetΩ = isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ) ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → ⟨ a .fst ⟩isProp
  ; Ω-ext = Ω♯≡ ; ⊤ = ⊤̃ ; ⊥ = ⊥̃ ; _∧_ = _∧̃_ ; _⇒_ = _⇒̃_
  ; _∨_ = _∨̄_
```

<!--en-->
Truth, falsity and conjunction obey the laws of host propositions, as before.
<!--zh-->
真、假与合取和前面一样服从宿主命题的规律。
<!--ja-->
真、偽、連言は、前と同じくホストの命題の法則に従う。
<!--/-->

```agda
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec ; ∧-in = _,_ ; ∧-fst = λ p → p .fst ; ∧-snd = λ p → p .snd
```

<!--en-->
A proof of the disjunction refutes every refutation of the truncated sum. An injection refutes every refutation of `inl a`{.Agda} or of `inr b`{.Agda}. To eliminate a disjunction into a truth value `c`{.Agda}, it suffices by `null→stable`{.Agda} to refute a refutation `nc`{.Agda} of `c`{.Agda}: composed with `f`{.Agda} and `g`{.Agda}, it refutes both disjuncts, and the disjunction refutes that.
<!--zh-->
析取的证明反驳截断的和类型的每个反驳。注入反驳对 `inl a`{.Agda} 或 `inr b`{.Agda} 的每个反驳。要把析取消去到真值 `c`{.Agda} 中，由 `null→stable`{.Agda}，只需反驳 `c`{.Agda} 的一个反驳 `nc`{.Agda}：把它与 `f`{.Agda}、`g`{.Agda} 复合，就反驳了两个析取项，而析取又反驳这一点。
<!--ja-->
選言の証明は、切り詰めた直和型のあらゆる反駁を反駁する。導入は `inl a`{.Agda} または `inr b`{.Agda} のあらゆる反駁を反駁する。選言を真理値 `c`{.Agda} へ除去するには、`null→stable`{.Agda} により、`c`{.Agda} の反駁 `nc`{.Agda} を反駁すれば足りる。それを `f`{.Agda} と `g`{.Agda} に合成すれば両方の選言肢が反駁され、選言がそれを反駁する。
<!--/-->

```agda
  ; ∨-inl = λ a k → k ∣ inl a ∣₁ ; ∨-inr = λ b k → k ∣ inr b ∣₁
  ; ∨-elim = λ {c = c} f g nn → null→stable c λ nc →
      nn (rec₁ isProp⊥ (⊎-rec (λ x → nc (f x)) (λ y → nc (g y))))
```

<!--en-->
Implication is a function, as in the strong form. Over the carrier `S`{.Agda}, existence is `∃̄[ x ∶ S ] f x`{.Agda}, the reflection of the Σ type of witnesses, and the universal quantifier is the dependent function type `∀̃[ x ∶ S ] f x`{.Agda} of `Connectives`{.Agda}, which needs no reflection.
<!--zh-->
蕴涵和强形式中一样是函数。在载体 `S`{.Agda} 上，存在是 `∃̄[ x ∶ S ] f x`{.Agda}，即见证的 Σ 类型的反射，全称量词则是 `Connectives`{.Agda} 中的依值函数类型 `∀̃[ x ∶ S ] f x`{.Agda}，它不需要反射。
<!--ja-->
含意は強い形と同じく関数である。台 `S`{.Agda} の上では、存在は `∃̄[ x ∶ S ] f x`{.Agda}、すなわち証人の Σ 型の反射であり、全称量化は `Connectives`{.Agda} の依存関数型 `∀̃[ x ∶ S ] f x`{.Agda} であって、反射は要らない。
<!--/-->

```agda
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = λ f → ∃̄[ x ∶ S ] f x ; ∀[_] = λ f → ∀̃[ x ∶ S ] f x
```

<!--en-->
The existential is introduced by refuting every refutation of a witness, and eliminated exactly like disjunction; the universal quantifier is a function. By the chapter on internal classical logic, this truth-value object is classical with no assumption.
<!--zh-->
存在量词通过反驳对见证的每个反驳而引入，消去则与析取完全相同；全称量词是函数。由内部经典逻辑一章，这个真值对象无需任何假设就是经典的。
<!--ja-->
存在量化は、証人のあらゆる反駁を反駁することで導入され、選言とまったく同じに除去される。全称量化は関数である。内部古典論理の章により、この真理値対象は仮定なしに古典的である。
<!--/-->

```agda
  ; ∃-intro = λ x fx k → k ∣ x , fx ∣₁
  ; ∃-elim = λ {c = c} f nn → null→stable c λ nc → nn (rec₁ isProp⊥ λ p → nc (f (p .fst) (p .snd)))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }
  where open Connectives {ℓ-suc ℓ} {ℓ-suc ℓ} using ( ⊤̃; ⊥̃; _∧̃_; _⇒̃_; ∀̃[∶]-syntax )
```

<!--en-->
A truth value in `Ω`{.Agda} is not itself a type of proofs. To use a proof that `x`{.Agda} belongs to `y`{.Agda} as an argument, we pass from `x ∈ˢ y`{.Agda} to its underlying type, which the truth-value object supplies. The module below fixes a structure and a truth-value object for its relations, and gives that type the notation `x ∈ᵗ y`{.Agda}.
<!--zh-->
`Ω`{.Agda} 中的真值本身不是证明的类型。若要把「`x`{.Agda} 属于 `y`{.Agda}」的证明作为函数实参，就需要从 `x ∈ˢ y`{.Agda} 取出由真值对象给出的底层类型。下面的模块固定一个结构以及其关系所用的真值对象，并将这个类型简记为 `x ∈ᵗ y`{.Agda}。
<!--ja-->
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
Suppose a class `M`{.Agda} selects some elements of the carrier. If `x`{.Agda} is selected and `y`{.Agda} belongs to `x`{.Agda} according to the structure, must `y`{.Agda} also be selected? A **transitive class** is one for which the answer is yes. This is closure under *members*, not under subsets. Transitivity is a condition on a class, not a field of the structure, and it uses the underlying membership proof type, so it is stated here, where the truth-value object is fixed.
<!--zh-->
设类 `M`{.Agda} 选出了载体中的一部分对象。若 `x`{.Agda} 已被选中，`y`{.Agda} 又按结构中的成员关系属于 `x`{.Agda}，那么 `y`{.Agda} 是否也被选中？如果答案总是肯定的，就称 `M`{.Agda} 为**传递类**。这里要求的是对*元素*闭合，而不是对子集闭合。传递性是对类的要求，不是结构的字段；它使用成员关系的[底层]{.gloss}证明类型，因此在这里陈述，此处真值对象已经固定。
<!--ja-->
クラス `M`{.Agda} が台の元をいくつか選ぶとする。選ばれた `x`{.Agda} に、構造の所属関係によって `y`{.Agda} が属するなら、`y`{.Agda} も選ばれるだろうか。常にそうなるクラスを**推移的クラス**という。これは*要素*についての閉性であり、部分集合についての閉性ではない。推移性はクラスに課す条件であって構造のフィールドではなく、所属の基礎となる証明の型を使うので、真理値対象を固定したここで述べる。
<!--/-->

<!--en-->
**Construction** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} is the underlying type of a membership truth value.
- `Transitive`{.Agda} says that a class contains every member of each of its elements.
<!--zh-->
**构造** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} 是成员关系真值的底层类型。
- `Transitive`{.Agda} 说一个类包含其每个元素的所有成员。
<!--ja-->
**構成** (`_∈ᵗ_`{.Agda} `Transitive`{.Agda})

- `_∈ᵗ_`{.Agda} は所属の真理値の基礎型である。
- `Transitive`{.Agda} は、クラスがその各元のすべての要素を含むことを述べる。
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
The similar membership signs play different roles. In particular, a [class]{.term-ref #class} is a predicate `M : S → hProp ℓ`{.Agda}, with values in host propositions rather than in `Ω`{.Agda}, so `x ∈ᶜ M`{.Agda} asks whether an element satisfies that predicate; it does not compare two carrier elements.

| notation | what it relates | what it gives |
| --- | --- | --- |
| object-language membership | two [terms]{.term-ref #object-term} | a [formula]{.term-ref #object-formula}, with no truth value yet |
| `x ∈ˢ y`{.Agda} | two carrier elements | a truth value in `Ω`{.Agda} |
| `x ∈ᵗ y`{.Agda} | the same two elements | the underlying proof type of `x ∈ˢ y`{.Agda}, given by the truth-value object |
| `x ∈ᶜ M`{.Agda} | an element and a class | the underlying proof type of `M x`{.Agda} |
: Four membership notations and their distinct roles
<!--zh-->
这几个成员关系记号写法相近，含义却不同。还要注意，[类]{.term-ref #class}由谓词 `M : S → hProp ℓ`{.Agda} 给出，取值于宿主的命题，而不是 `Ω`{.Agda}。因此，`x ∈ᶜ M`{.Agda} 表示元素 `x`{.Agda} 满足谓词 `M`{.Agda}，说的不是两个载体元素之间的关系。

| 记号 | 两侧的对象 | 得到的结果 |
| --- | --- | --- |
| 对象语言的成员关系 | 两个[词项]{.term-ref #object-term} | 尚未赋予真值的[公式]{.term-ref #object-formula} |
| `x ∈ˢ y`{.Agda} | 两个载体元素 | `Ω`{.Agda} 中的真值 |
| `x ∈ᵗ y`{.Agda} | 同样的两个元素 | 由真值对象给出的 `x ∈ˢ y`{.Agda} 的[底层]{.gloss}证明类型 |
| `x ∈ᶜ M`{.Agda} | 一个元素与一个类 | `M x`{.Agda} 的[底层]{.gloss}证明类型 |
: 四种成员关系记号各自的用途
<!--ja-->
よく似た所属の記法にも、それぞれ異なる役割がある。特に[クラス]{.term-ref #class}は述語 `M : S → hProp ℓ`{.Agda} であり、`Ω`{.Agda} ではなくホストの命題に値をとる。したがって `x ∈ᶜ M`{.Agda} は元がその述語を満たすかを問い、台の二つの元を比較するものではない。

| 記法 | 関係するもの | 得られるもの |
| --- | --- | --- |
| 対象言語の所属 | 二つの[項]{.term-ref #object-term} | まだ真理値を与えていない[論理式]{.term-ref #object-formula} |
| `x ∈ˢ y`{.Agda} | 二つの台の元 | `Ω`{.Agda} の真理値 |
| `x ∈ᵗ y`{.Agda} | 同じ二つの元 | 真理値対象が与える、`x ∈ˢ y`{.Agda} の基礎となる証明の型 |
| `x ∈ᶜ M`{.Agda} | 元とクラス | `M x`{.Agda} の基礎となる証明の型 |
: 四つの所属記法とそれぞれの役割
<!--/-->

<!--en-->
The semantic hyperdoctrine of a structure needs, besides the structure and a truth-value object, an interpretation `ι`{.Agda} of the constants. The module below fixes the three.
<!--zh-->
结构的语义语境谓词预层，除了结构与真值对象之外，还需要常元的解释 `ι`{.Agda}。下面的模块固定这三者。
<!--ja-->
構造の意味論的なハイパードクトリンには、構造と真理値対象に加えて、定数の解釈 `ι`{.Agda} が必要である。次のモジュールはこの三つを固定する。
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
The structure is opened, and the truth-value object is used under the name `T`{.Agda}, because its operations share their names with the Prelude's.
<!--zh-->
结构被打开，真值对象以名字 `T`{.Agda} 使用，因为它的运算与基础词汇中的运算同名。
<!--ja-->
構造を開き、真理値対象は名前 `T`{.Agda} のもとで使う。その演算は基礎語彙の演算と同じ名前だからである。
<!--/-->

```agda
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯
```

<!--en-->
**Construction** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} The type `Env n`{.Agda} assigns an element of the carrier to each of `n`{.Agda} variables.
- `cons`{.Agda} extends an environment by a value for the new variable `zero`{.Agda}.
<!--zh-->
**构造** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} 类型 `Env n`{.Agda} 给 `n`{.Agda} 个变元中的每一个指派载体的一个元素。
- `cons`{.Agda} 用新变元 `zero`{.Agda} 的值扩展环境。
<!--ja-->
**構成** (`Env`{.Agda} `cons`{.Agda})

- `Env`{.Agda} 型 `Env n`{.Agda} は、`n`{.Agda} 個の変数のそれぞれに台の元を割り当てる。
- `cons`{.Agda} は、新しい変数 `zero`{.Agda} の値で環境を拡張する。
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

- `⟦_⟧ₜ`{.Agda} evaluates a term in an environment: a constant by `ι`{.Agda}, a variable by lookup.
- `env`{.Agda} The environment `env σ ρ`{.Agda} is the one obtained by evaluating the terms of a substitution `σ`{.Agda} in `ρ`{.Agda}.
<!--zh-->
**构造** (`⟦_⟧ₜ`{.Agda} `env`{.Agda})

- `⟦_⟧ₜ`{.Agda} 在环境中对项求值：常元由 `ι`{.Agda} 求值，变元通过查找求值。
- `env`{.Agda} 环境 `env σ ρ`{.Agda} 是把代入 `σ`{.Agda} 的各项在 `ρ`{.Agda} 中求值所得的环境。
<!--ja-->
**構成** (`⟦_⟧ₜ`{.Agda} `env`{.Agda})

- `⟦_⟧ₜ`{.Agda} は環境の中で項を評価する。定数は `ι`{.Agda} で、変数は参照で評価する。
- `env`{.Agda} 環境 `env σ ρ`{.Agda} は、代入 `σ`{.Agda} の項を `ρ`{.Agda} で評価して得られる環境である。
<!--/-->

```agda
  ⟦_⟧ₜ : {n : ℕ} → Term K n → Env n → S
  ⟦ con c ⟧ₜ ρ = ι c
  ⟦ var i ⟧ₜ ρ = ρ i
  env : {n m : ℕ} → Subst {K = K} n m → Env m → Env n
  env σ ρ i = ⟦ σ i ⟧ₜ ρ
```

<!--en-->
Four computations relate evaluation to substitution; each holds by definition at constants and variables. First, evaluating a substituted term is evaluating the term in the environment of the substitution.
<!--zh-->
四个计算把求值与代入联系起来；每一个在常元与变元处都按定义成立。第一，对代入后的项求值，就是在代入所给的环境中对原项求值。
<!--ja-->
四つの計算が評価と代入を結びつける。どれも定数と変数で定義どおりに成り立つ。第一に、代入した項を評価することは、代入の環境で元の項を評価することである。
<!--/-->

```agda
  private
    ev-sub : {n m : ℕ} (t : Term K n) (σ : Subst n m) (ρ : Env m)
           → ⟦ t ⟨ σ ⟩ₜ ⟧ₜ ρ ≡ ⟦ t ⟧ₜ (env σ ρ)
    ev-sub (con c) σ ρ = refl
    ev-sub (var i) σ ρ = refl
```

<!--en-->
Second, a weakened term ignores the value of the new variable.
<!--zh-->
第二，弱化后的项不理会新变元的值。
<!--ja-->
第二に、弱化した項は新しい変数の値を無視する。
<!--/-->

```agda
  ev-wk : {n : ℕ} (t : Term K n) (x : S) (ρ : Env n) → ⟦ wkₜ t ⟧ₜ (cons x ρ) ≡ ⟦ t ⟧ₜ ρ
  ev-wk (con c) x ρ = refl
  ev-wk (var i) x ρ = refl
```

<!--en-->
Third, the environment of a lifted substitution is the [extended environment]{.term-ref #variable-environment} of the original one. Fourth, an environment is recovered from its first value and its weakened rest.
<!--zh-->
第三，提升后代入的环境，就是原代入环境的扩展。第四，环境可由它的第一个值与弱化后的其余部分复原。
<!--ja-->
第三に、持ち上げた代入の環境は、元の代入の環境を拡張したものである。第四に、環境はその最初の値と弱化した残りから復元される。
<!--/-->

```agda
  private
    env-⇑ : {n m : ℕ} (σ : Subst n m) (x : S) (ρ : Env m) → env (⇑ σ) (cons x ρ) ≡ cons x (env σ ρ)
    env-⇑ σ x ρ = funExt λ { zero → refl ; (suc i) → ev-wk (σ i) x ρ }
    env-wk : {n : ℕ} (ρ : Env (suc n)) → cons (ρ zero) (env wk ρ) ≡ ρ
    env-wk ρ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
**Definition** (`Predicate`{.Agda}) A predicate in context `n`{.Agda} assigns a truth value to each environment.
<!--zh-->
**定义** (`Predicate`{.Agda}) 语境 `n`{.Agda} 中的谓词给每个环境指派一个真值。
<!--ja-->
**定義** (`Predicate`{.Agda}) 文脈 `n`{.Agda} の述語は、各環境に真理値を割り当てる。
<!--/-->

```agda
  Predicate : ℕ → Type (ℓ-max ℓ ℓΩ)
  Predicate n = Env n → Ω
```

<!--en-->
**Construction** (`hyperdoctrine`{.Agda}) The semantic hyperdoctrine of the structure. Its predicates form a set because `Ω`{.Agda} is one; entailment is pointwise implication of underlying propositions, and antisymmetry is extensionality of truth values.
<!--zh-->
**构造** (`hyperdoctrine`{.Agda}) 结构的语义语境谓词预层。由于 `Ω`{.Agda} 是集合，谓词构成集合；蕴含关系是[底层]{.gloss}命题的逐点蕴涵，反对称性就是真值的外延性。
<!--ja-->
**構成** (`hyperdoctrine`{.Agda}) 構造の意味論的なハイパードクトリン。`Ω`{.Agda} が集合なので述語は集合をなす。含意関係は基礎命題の各点での含意であり、反対称律は真理値の外延性である。
<!--/-->

```agda
  open import Cubical.Foundations.HLevels using ( isSetΠ )

  hyperdoctrine : Hyperdoctrine K (ℓ-max ℓ ℓΩ) (ℓ-max ℓ ℓT)
  hyperdoctrine = record
    { Pred      = Predicate
```

<!--en-->
The predicates form a set, entailment is pointwise implication of underlying propositions, and the order laws hold pointwise.
<!--zh-->
谓词构成集合，蕴含关系是[底层]{.gloss}命题的逐点蕴涵，序的规律逐点成立。
<!--ja-->
述語は集合をなし、含意関係は基礎命題の各点での含意であり、順序の法則は各点で成り立つ。
<!--/-->

```agda
    ; isSetPred = isSetΠ λ _ → T.isSetΩ
    ; _≤_       = λ p q → (ρ : Env _) → T.⟨ p ρ ⟩ → T.⟨ q ρ ⟩
    ; isProp≤   = isPropΠ2 λ ρ _ → T.⟨ _ ⟩isProp
    ; ≤-refl    = λ ρ x → x
    ; ≤-trans   = λ f g ρ x → g ρ (f ρ x)
```

<!--en-->
The connectives are those of `T`{.Agda}, applied in each environment.
<!--zh-->
联结词就是 `T`{.Agda} 的联结词，在每个环境中作用。
<!--ja-->
結合子は、各環境で適用した `T`{.Agda} の結合子である。
<!--/-->

```agda
    ; ≤-antisym = λ f g → funExt λ ρ → T.Ω-ext (f ρ) (g ρ)
    ; ⊤         = λ _ → T.⊤
    ; ⊥         = λ _ → T.⊥
    ; _∧_       = λ p q ρ → p ρ T.∧ q ρ
    ; _∨_       = λ p q ρ → p ρ T.∨ q ρ
```

<!--en-->
Their rules follow from the introduction and elimination laws of `T`{.Agda} in each environment.
<!--zh-->
它们的规则由 `T`{.Agda} 在每个环境中的引入与消去规律得到。
<!--ja-->
それらの規則は、各環境での `T`{.Agda} の導入則と除去則から従う。
<!--/-->

```agda
    ; _⇒_       = λ p q ρ → p ρ T.⇒ q ρ
    ; ⊤-max     = λ ρ _ → T.⊤-in
    ; ⊥-min     = λ ρ x → ⊥₀-rec (T.⊥-out x)
    ; ∧-intro   = λ f g ρ x → T.∧-in (f ρ x) (g ρ x)
    ; ∧-fst     = λ ρ → T.∧-fst
```

<!--en-->
The remaining rules of conjunction, disjunction and implication are likewise those of `T`{.Agda}.
<!--zh-->
合取、析取与蕴涵的其余规则同样是 `T`{.Agda} 的规则。
<!--ja-->
連言、選言、含意の残りの規則も同様に `T`{.Agda} の規則である。
<!--/-->

```agda
    ; ∧-snd     = λ ρ → T.∧-snd
    ; ∨-inl     = λ ρ → T.∨-inl
    ; ∨-inr     = λ ρ → T.∨-inr
    ; ∨-elim    = λ f g ρ → T.∨-elim (f ρ) (g ρ)
    ; ⇒-intro   = λ f ρ c → T.⇒-intro λ a → f ρ (T.∧-in c a)
```

<!--en-->
Reindexing along `σ`{.Agda} precomposes a predicate with `env σ`{.Agda}. Its laws hold by computation, except composition, which uses `ev-sub`{.Agda}.
<!--zh-->
沿 `σ`{.Agda} 的重新索引就是把谓词与 `env σ`{.Agda} 预复合。它的规律按计算成立，只有复合律要用到 `ev-sub`{.Agda}。
<!--ja-->
`σ`{.Agda} に沿った再添字付けは、述語に `env σ`{.Agda} を前合成することである。その法則は計算で成り立つが、合成則だけは `ev-sub`{.Agda} を使う。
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
The quantifiers range over the value of the new variable through `cons`{.Agda}. Their unit and counit use `env-wk`{.Agda}, and Beck–Chevalley uses `env-⇑`{.Agda}.
<!--zh-->
量化通过 `cons`{.Agda} 遍历新变元的值。它们的单位与余单位用到 `env-wk`{.Agda}，Beck–Chevalley 条件用到 `env-⇑`{.Agda}。
<!--ja-->
量化は `cons`{.Agda} を通じて新しい変数の値を動く。その単位と余単位は `env-wk`{.Agda} を、Beck–Chevalley 条件は `env-⇑`{.Agda} を使う。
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
The atoms read the structure's relations at the two variables.
<!--zh-->
原子在两个变元处读取结构的关系。
<!--ja-->
原子は、二つの変数で構造の関係を読む。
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

A truth value of an existential is a statement that a witness exists, not the witness itself. When at most one element can satisfy the condition, the type of solutions is a proposition, and in some truth-value objects the truth value then yields its solution as data. The axiom of replacement in a later chapter uses exactly this passage.

**Definition** (`Extracts`{.Agda}) A truth-value object `𝒯`{.Agda} over `S`{.Agda} extracts unique witnesses when, for every family `f : S → Ω`{.Agda} that holds of at most one element and whose existential holds, a solution of `f`{.Agda} is given as data.
<!--zh-->
## 唯一的见证

存在量化的真值说的是见证存在，而不是见证本身。当至多一个元素满足条件时，解的类型是命题；在某些真值对象中，这时真值就以数据的形式给出它的解。后面一章的替换公理恰好用到这一步。

**定义** (`Extracts`{.Agda}) 载体 `S`{.Agda} 上的真值对象 `𝒯`{.Agda} 能提取唯一的见证，是说：对每个至多在一个元素处成立、且其存在量化成立的族 `f : S → Ω`{.Agda}，`f`{.Agda} 的一个解作为数据给出。
<!--ja-->
## 一意な証人

存在量化の真理値は、証人が存在するという主張であって、証人そのものではない。条件を満たす元が高々一つしかないとき、解の型は命題であり、真理値対象によっては真理値がその解をデータとして与える。後の章の置換公理は、まさにこの移行を使う。

**定義** (`Extracts`{.Agda}) 台 `S`{.Agda} の上の真理値対象 `𝒯`{.Agda} が一意な証人を取り出せるとは、高々一つの元でしか成り立たず、その存在量化が成り立つ族 `f : S → Ω`{.Agda} のそれぞれについて、`f`{.Agda} の解がデータとして与えられることである。
<!--/-->

```agda
Extracts : ∀ {ℓ ℓΩ ℓT} {S : Type ℓ} {Ω : Type ℓΩ} → TruthValues S Ω ℓT → Type (ℓ-max (ℓ-max ℓ ℓΩ) ℓT)
Extracts {S = S} {Ω} 𝒯 = (f : S → Ω) → ((y z : S) → T.⟨ f y ⟩ → T.⟨ f z ⟩ → y ≡ z)
                       → T.⟨ T.∃[ f ] ⟩ → Σ[ y ∶ S ] T.⟨ f y ⟩
  where module T = TruthValues 𝒯
```

<!--en-->
**Lemma** (`sheafExtracts`{.Agda}) The strong form over a carrier that is a [sheaf]{.term-ref #sheaf} for the irrefutable propositions at level `ℓ`{.Agda} extracts unique witnesses.

**Proof** The existential of the strong form is the sheaf existential of the underlying propositions of `f`{.Agda}, and these are null. The [definite description]{.term-ref #definite-description} `extract`{.Agda} of the chapter on double-negation sheaves takes such an existential of a unique element of a sheaf to the element.
<!--zh-->
**引理** (`sheafExtracts`{.Agda}) 若载体相对于等级 `ℓ`{.Agda} 上的不可反驳命题是[层]{.term-ref #sheaf}，则其上的强形式能提取唯一的见证。

**证明** 强形式的存在量化是 `f`{.Agda} 的底层命题的层化存在量化，而这些命题是零化的。双重否定层一章的[限定摹状词]{.term-ref #definite-description} `extract`{.Agda} 把[层]{.term-ref #sheaf}中唯一元素的这种存在量化变为该元素。
<!--ja-->
**補題** (`sheafExtracts`{.Agda}) 台がレベル `ℓ`{.Agda} の反論不能な命題に関して[層]{.term-ref #sheaf}であれば、その上の強い形は一意な証人を取り出せる。

**証明** 強い形の存在量化は `f`{.Agda} の基礎命題の層化存在量化であり、それらの命題は零化命題である。二重否定層の章の[確定記述]{.term-ref #definite-description} `extract`{.Agda} は、層の一意な元についてのそのような存在量化をその元に変える。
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

The restricted structure reads the relations of `𝒮`{.Agda} at first projections. The same reading works along any map between carriers. Let `𝒮₁`{.Agda} and `𝒮₂`{.Agda} be structures that interpret the same constants, and let `g`{.Agda} send the carrier of `𝒮₁`{.Agda} to the carrier of `𝒮₂`{.Agda}. Composing an environment of `𝒮₁`{.Agda} with `g`{.Agda} gives an environment of `𝒮₂`{.Agda}, so every predicate of `𝒮₂`{.Agda} can be read in `𝒮₁`{.Agda}. When does this reading respect the logic? Both structures compute the connectives pointwise, so only the atoms and the constants need checking: `g`{.Agda} must preserve the truth values of membership and equality, and send each constant of `𝒮₁`{.Agda} to the corresponding constant of `𝒮₂`{.Agda}. The quantifiers are a different matter, because a variable of `𝒮₂`{.Agda} may take a value outside the image of `g`{.Agda}.

Each structure is read with its own truth-value object, and both objects take values in the same set `Ω`{.Agda}. Pointwise computation then compares a connective of one object with the same connective of the other, so the two objects must agree on which truth values hold.

**Definition** (`Agree`{.Agda}) Two truth-value objects with the same set `Ω`{.Agda} of truth values agree when every truth value holds in the one exactly when it holds in the other.
<!--zh-->
## 沿映射拉回

限制结构在第一投影上读取 `𝒮`{.Agda} 的关系。同样的读法适用于载体之间的任何映射。设结构 `𝒮₁`{.Agda} 与 `𝒮₂`{.Agda} 解释同一组常元，映射 `g`{.Agda} 把 `𝒮₁`{.Agda} 的载体送到 `𝒮₂`{.Agda} 的载体。把 `𝒮₁`{.Agda} 的环境与 `g`{.Agda} 复合，就得到 `𝒮₂`{.Agda} 的环境，因此 `𝒮₂`{.Agda} 的每个谓词都可以在 `𝒮₁`{.Agda} 中读出。这种读法何时尊重逻辑？两个结构都逐点计算联结词，所以只需检查原子与常元：`g`{.Agda} 必须保持成员关系与相等的真值，并把 `𝒮₁`{.Agda} 的每个常元送到 `𝒮₂`{.Agda} 中相应的常元。量词则不同，因为 `𝒮₂`{.Agda} 的变元可以取 `g`{.Agda} 的像之外的值。

每个结构用自己的真值对象来读，而两个真值对象取值于同一个集合 `Ω`{.Agda}。逐点计算于是要把一个对象的联结词与另一个对象的同一联结词相比较，所以两个对象必须在哪些真值成立这一点上相符。

**定义** (`Agree`{.Agda}) 真值集合同为 `Ω`{.Agda} 的两个真值对象相符，是说每个真值在一个对象中成立当且仅当它在另一个对象中成立。
<!--ja-->
## 写像に沿った引き戻し

制限された構造は、第一射影の上で `𝒮`{.Agda} の関係を読む。同じ読み方は、台の間の任意の写像に沿って行える。構造 `𝒮₁`{.Agda} と `𝒮₂`{.Agda} が同じ定数を解釈し、写像 `g`{.Agda} が `𝒮₁`{.Agda} の台を `𝒮₂`{.Agda} の台へ送るとする。`𝒮₁`{.Agda} の環境に `g`{.Agda} を合成すれば `𝒮₂`{.Agda} の環境が得られるので、`𝒮₂`{.Agda} のどの述語も `𝒮₁`{.Agda} の中で読める。この読み方はいつ論理を尊重するか。どちらの構造も結合子を各点で計算するので、確かめるべきは原子と定数だけである。`g`{.Agda} は所属と等号の真理値を保ち、`𝒮₁`{.Agda} の各定数を `𝒮₂`{.Agda} の対応する定数へ送らなければならない。量化子は事情が異なる。`𝒮₂`{.Agda} の変数は `g`{.Agda} の像の外の値もとりうるからである。

各構造はそれぞれの真理値対象で読まれ、二つの対象は同じ集合 `Ω`{.Agda} に値をとる。各点ごとの計算では一方の対象の結合子を他方の同じ結合子と比べることになるので、二つの対象はどの真理値が成り立つかについて一致していなければならない。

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
**Definition** (`Uniform`{.Agda}) A family of truth-value objects, one over each carrier in a universe, is uniform when any two of its members agree.
<!--zh-->
**定义** (`Uniform`{.Agda}) 一族真值对象 (对宇宙中的每个载体各有一个) 是一致的，是说它的任意两个成员都相符。
<!--ja-->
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

**Proof** The argument is the same: a truth value of `stableTruth`{.Agda} holds when its underlying type `⟨_⟩♯`{.Agda} is inhabited, over every carrier. Only the existential depends on the carrier, and agreement compares truth values, not quantifiers.
<!--zh-->
**引理** (`stableUniform`{.Agda}) 稳定读法是一致的。

**证明** 论证相同：在每个载体上，`stableTruth`{.Agda} 的真值成立就是它的底层类型 `⟨_⟩♯`{.Agda} 有居民。只有存在量词依赖于载体，而相符比较的是真值，不是量词。
<!--ja-->
**補題** (`stableUniform`{.Agda}) 安定な読み方は一様である。

**証明** 議論は同じである。どの台の上でも、`stableTruth`{.Agda} の真理値が成り立つとはその基礎型 `⟨_⟩♯`{.Agda} に元があることである。台に依存するのは存在量化子だけであり、一致が比べるのは真理値であって量化子ではない。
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
The semantic hyperdoctrines of the two structures are `Sem₁`{.Agda} and `Sem₂`{.Agda}, with the truth-value objects `𝒯₁`{.Agda} and `𝒯₂`{.Agda}. They are public, so that a module applying `Pullback`{.Agda} can work in exactly these hyperdoctrines.

Performance note: two semantic hyperdoctrines that were built separately are compared field by field. In a consumer, one such comparison cost 68 to 84 ms with identically written arguments, and it did not finish within 180 s when a truth-value object was written as a name that only unfolds to the same type. A consumer that takes the hyperdoctrines from its application of `Pullback`{.Agda} avoids the comparison.
<!--zh-->
两个结构的语义语境谓词预层是 `Sem₁`{.Agda} 与 `Sem₂`{.Agda}，真值对象分别为 `𝒯₁`{.Agda} 与 `𝒯₂`{.Agda}。它们是公开的，这样应用 `Pullback`{.Agda} 的模块就可以恰好在这两个语境谓词预层中工作。

性能说明：分别构造的两个语义语境谓词预层要逐个字段比较。在使用它们的模块中，参数写法完全相同时，一次比较耗时 68 至 84 毫秒；若真值对象写成只在展开后才是同一类型的名字，比较在 180 秒内没有完成。从自己对 `Pullback`{.Agda} 的应用中取得语境谓词预层的模块可以避免这一比较。
<!--ja-->
二つの構造の意味論的なハイパードクトリンは `Sem₁`{.Agda} と `Sem₂`{.Agda} であり、真理値対象はそれぞれ `𝒯₁`{.Agda} と `𝒯₂`{.Agda} である。これらは公開されているので、`Pullback`{.Agda} を適用するモジュールはまさにこれらのハイパードクトリンの中で作業できる。

性能についての注記：別々に作った二つの意味論的なハイパードクトリンは、フィールドごとに比較される。これらを使うモジュールでは、引数を同じに書いても一回の比較に 68 から 84 ミリ秒かかり、真理値対象を展開して初めて同じ型になる名前で書いたときには 180 秒以内に終わらなかった。自分の `Pullback`{.Agda} の適用からハイパードクトリンを取り出すモジュールは、この比較を避けられる。
<!--/-->

```agda
  module Sem₁ = Semantic 𝒮₁ 𝒯₁ ι₁
  module Sem₂ = Semantic 𝒮₂ 𝒯₂ ι₂
```

<!--en-->
Agreement determines the connectives. In a truth-value object, two truth values with the same underlying proposition are equal (`Ω-ext`{.Agda}), and the laws of each connective fix its underlying proposition. So each connective of `𝒯₂`{.Agda} equals the same connective of `𝒯₁`{.Agda}: a proof is carried across by `agree`{.Agda}, taken apart by the laws of one object, and put together by the laws of the other. The two directions of agreement are named `up`{.Agda}, from `𝒯₂`{.Agda} to `𝒯₁`{.Agda}, and `down`{.Agda}.
<!--zh-->
相符决定了联结词。在真值对象中，底层命题相同的两个真值相等 (`Ω-ext`{.Agda})，而每个联结词的规律确定了它的底层命题。所以 `𝒯₂`{.Agda} 的每个联结词都等于 `𝒯₁`{.Agda} 的同一联结词：证明经 `agree`{.Agda} 搬过去，按一个对象的规律拆开，再按另一个对象的规律拼起来。相符的两个方向分别命名为 `up`{.Agda} (从 `𝒯₂`{.Agda} 到 `𝒯₁`{.Agda}) 与 `down`{.Agda}。
<!--ja-->
一致性は結合子を決める。真理値対象では、基礎命題が同じ二つの真理値は等しく (`Ω-ext`{.Agda})、各結合子の法則はその基礎命題を定める。したがって `𝒯₂`{.Agda} の各結合子は `𝒯₁`{.Agda} の同じ結合子に等しい。証明を `agree`{.Agda} で移し、一方の対象の法則で分解し、他方の対象の法則で組み立てればよい。一致性の二つの向きを `up`{.Agda} (`𝒯₂`{.Agda} から `𝒯₁`{.Agda} へ) と `down`{.Agda} と名づける。
<!--/-->

```agda
  private module T₁ = TruthValues 𝒯₁
  private module T₂ = TruthValues 𝒯₂
```

<!--en-->
The direction `up`{.Agda} reads the second component of `agree`{.Agda}, and `down`{.Agda} the first.
<!--zh-->
方向 `up`{.Agda} 取 `agree`{.Agda} 的第二分量，`down`{.Agda} 取第一分量。
<!--ja-->
向き `up`{.Agda} は `agree`{.Agda} の第二成分を、`down`{.Agda} は第一成分を読む。
<!--/-->

```agda
  private
    up : (a : Ω) → T₂.⟨ a ⟩ → T₁.⟨ a ⟩
    up a = agree a .snd
    down : (a : Ω) → T₁.⟨ a ⟩ → T₂.⟨ a ⟩
    down a = agree a .fst
```

<!--en-->
Truth holds in both objects, and falsity in neither.
<!--zh-->
真在两个对象中都成立，假在两个对象中都不成立。
<!--ja-->
真はどちらの対象でも成り立ち、偽はどちらでも成り立たない。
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
A disjunction is eliminated, in its own object, into the disjunction of the other object, which is a truth value there by agreement.
<!--zh-->
析取在它自己的对象中被消去到另一个对象的析取之中；由相符，后者在这个对象中也是真值。
<!--ja-->
選言は自分の対象の中で、他方の対象の選言へ除去される。一致性により、後者はこの対象でも真理値である。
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
项的求值与 `g`{.Agda} 交换。变元在两侧都是查找；对常元，等式就是反过来读的 `g-con`{.Agda}。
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
**Construction** (`morphism`{.Agda}) The pullback along `g`{.Agda} is a morphism from the semantic hyperdoctrine of `𝒮₂`{.Agda} to that of `𝒮₁`{.Agda}. It reads a predicate of `𝒮₂`{.Agda} at the image of the environment under `g`{.Agda}.
<!--zh-->
**构造** (`morphism`{.Agda}) 沿 `g`{.Agda} 的拉回是从 `𝒮₂`{.Agda} 的语义语境谓词预层到 `𝒮₁`{.Agda} 的语义语境谓词预层的态射。它在环境经 `g`{.Agda} 所得的像处读取 `𝒮₂`{.Agda} 的谓词。
<!--ja-->
**構成** (`morphism`{.Agda}) `g`{.Agda} に沿った引き戻しは、`𝒮₂`{.Agda} の意味論的なハイパードクトリンから `𝒮₁`{.Agda} のそれへの射である。`𝒮₂`{.Agda} の述語を、環境の `g`{.Agda} による像で読む。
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
The binary connectives are computed pointwise, so they commute at each environment by the agreement of the connectives.
<!--zh-->
二元联结词逐点计算，所以在每个环境处因联结词彼此相等而交换。
<!--ja-->
二項結合子は各点ごとに計算されるので、各環境で結合子の一致によって可換である。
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
Restriction is the instance of this construction along `fst`{.Agda}: the relations of `𝒮 ↾ M`{.Agda} are by definition those of `𝒮`{.Agda} at first projections, so both conditions on the relations hold by `refl`{.Agda}. The construction says nothing about the quantifiers: a variable of `𝒮`{.Agda} may take a value outside `M`{.Agda}, so the quantifiers of a restricted structure need separate attention.
<!--zh-->
限制是这一构造沿 `fst`{.Agda} 的实例：`𝒮 ↾ M`{.Agda} 的关系按定义就是 `𝒮`{.Agda} 在第一投影上的关系，所以两个关系条件都由 `refl`{.Agda} 成立。这一构造不涉及量词：`𝒮`{.Agda} 的变元可以取 `M`{.Agda} 之外的值，所以限制结构的量词需要另行处理。
<!--ja-->
制限は、この構成の `fst`{.Agda} に沿った例である。`𝒮 ↾ M`{.Agda} の関係は定義により第一射影の上での `𝒮`{.Agda} の関係なので、関係についての二つの条件はどちらも `refl`{.Agda} で成り立つ。この構成は量化子については何も述べない。`𝒮`{.Agda} の変数は `M`{.Agda} の外の値もとりうるので、制限された構造の量化子には別の扱いが要る。
<!--/-->

<!--en-->
## Recap

A structure supplies a carrier and interpretations of equality and membership. Its truth values are read by a truth-value object; the book has two, `sheafTruth`{.Agda} in the null propositions, which gives the strong form, and `stableTruth`{.Agda} in the stable propositions one level up, which gives the stable reading in which set theory is stated. Where unique witnesses are extracted (`Extracts`{.Agda}), as in the strong form over a sheaf (`sheafExtracts`{.Agda}), a unique existence yields its witness as data. For any truth-value type, we can restrict the carrier by a proposition-valued predicate while inheriting both relations; membership proofs do not distinguish dependent pairs whose first components are equal. Given a truth-value object, transitivity is a separate condition: members of selected objects must also be selected. A map between carriers that preserves the constants and both relations pulls predicates back and gives a morphism between the semantic hyperdoctrines (`morphism`{.Agda}), when the truth-value objects of the two carriers agree on which truth values hold (`Agree`{.Agda}, `Uniform`{.Agda}). The next chapter uses a chosen structure to interpret [terms]{.term-ref #object-term} and [formulas]{.term-ref #object-formula}.
<!--zh-->
## 小结

结构给出了所讨论的对象，以及相等和成员关系的解释。它的真值由真值对象来读；本书有两个真值对象：零化命题中的 `sheafTruth`{.Agda}，它给出强形式；以及高一级的稳定命题中的 `stableTruth`{.Agda}，它给出陈述集合论所用的稳定读法。在能提取唯一见证的地方 (`Extracts`{.Agda})，例如[层]{.term-ref #sheaf}上的强形式 (`sheafExtracts`{.Agda})，唯一存在给出作为数据的见证。无论结构选用什么真值，都可以用命题值谓词限制载体，并继承原来的两种关系；附带的成员关系证明不会区分第一分量相等的依值对。给定真值对象后，传递性是另一项独立条件，要求被选中对象的元素也留在选定范围内。保持常元与两种关系的载体映射可以拉回谓词；当两个载体上的真值对象在哪些真值成立上相符时 (`Agree`{.Agda}、`Uniform`{.Agda})，它给出语义语境谓词预层之间的态射 (`morphism`{.Agda})。下一章将在选定的结构中解释[词项]{.term-ref #object-term}与[公式]{.term-ref #object-formula}。
<!--ja-->
## まとめ

構造は、考察する対象の台と、等号・所属の解釈を与える。その真理値は真理値対象で読まれる。本書の真理値対象は二つあり、強い形を与える零化命題での `sheafTruth`{.Agda} と、集合論を述べる安定な読み方を与える、一つ上のレベルの安定な命題での `stableTruth`{.Agda} である。一意な証人を取り出せるところでは (`Extracts`{.Agda})、たとえば層の上の強い形では (`sheafExtracts`{.Agda})、一意存在がその証人をデータとして与える。真理値の型によらず、二つの関係を受け継ぎながら、命題値の述語で台を制限できる。添えられた所属の証拠は、第一成分が等しい依存対を区別しない。真理値対象を固定すれば、推移性はこれとは独立の条件であり、選ばれた対象に属する要素も選ばれた範囲に残ることを要求する。定数と二つの関係を保つ台の間の写像は述語を引き戻し、二つの台の上の真理値対象がどの真理値が成り立つかについて一致するとき (`Agree`{.Agda}、`Uniform`{.Agda})、意味論的なハイパードクトリンの間の射を与える (`morphism`{.Agda})。次章では、選んだ構造の中で[項]{.term-ref #object-term}と[論理式]{.term-ref #object-formula}に意味を与える。
<!--/-->
