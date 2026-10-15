```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Hyperdoctrine where
```

<!--en-->
# First-order hyperdoctrines
<!--zh-->
# 一阶语境谓词预层
<!--ja-->
# 一階ハイパードクトリン
<!--/-->

```agda
open import Base.Prelude hiding ( ⟨_⟩; ⟨_⟩isProp )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->
The preceding chapter fixed which formulas can be written; it did not say what makes one true. For that we need truth values, together with connectives and quantifiers that obey the rules of logic. The book states set theory in the [stable reading]{.term-ref #stable-reading}, in which each truth value is a [stable proposition]{.term-ref #stable-proposition}, while constructions often provide the strong form of the same propositions among the [null propositions]{.term-ref #null-proposition}. In both, the connectives and quantifiers obey the same introduction and elimination rules. Rather than interpret formulas once for each, this chapter states what a type of truth values must provide for first-order formulas to be interpreted, and proves the basic facts about interpretation once for every such type. It answers three questions:

- What operations on truth values are needed to interpret connectives and quantifiers?
- How does substituting terms into a formula affect its interpretation?
- When does a map between two interpretations preserve the meaning of formulas?

We first define substitutions of terms for variables. We then define [truth-value objects]{.term-ref #truth-value-object}, which give a truth value for each assignment of objects to the variables, and [hyperdoctrines]{.term-intro #hyperdoctrine}, which give predicates on whole contexts. In a hyperdoctrine we interpret formulas and prove the [substitution lemma]{.term-ref #substitution}. Finally we show that a map between hyperdoctrines preserves the interpretation of a formula as soon as it commutes with the quantifiers in it.
<!--zh-->
上一章规定了哪些公式可以写出，却没有说明什么使公式为真。为此需要真值，以及服从逻辑规则的联结词与量化。本书用[稳定读法]{.term-ref #stable-reading}陈述集合论，其真值是[稳定命题]{.term-ref #stable-proposition}；构造则常常在[零化命题]{.term-ref #null-proposition}中给出同一类命题的强形式。两者的联结词与量化服从相同的引入与消去规则。本章不为每一种真值分别解释公式，而是陈述一种真值为解释一阶公式所必须提供的东西，并对所有这样的真值一次性证明解释的基本性质。本章回答三个问题：

- 解释联结词与量化需要真值上的哪些运算？
- 把词项代入公式会怎样影响它的解释？
- 两种解释之间的映射何时保持公式的含义？

我们先定义词项对变元的代入，再定义[真值对象]{.term-ref #truth-value-object}与[语境谓词预层]{.term-intro #hyperdoctrine}：前者对变元的每一种对象指派给出一个真值，后者给出整个语境上的谓词。然后在语境谓词预层中解释公式，并证明[代入引理]{.term-ref #substitution}。最后证明，语境谓词预层之间的映射只要与公式中的量化交换，就保持该公式的解释。
<!--ja-->
前章は書ける論理式を定めたが、何が論理式を真にするかは述べなかった。そのためには真理値と、論理の規則に従う結合子と量化が要る。本書は集合論を[安定な読み方]{.term-ref #stable-reading}で述べ、その真理値は[安定な命題]{.term-ref #stable-proposition}である。一方、構成はしばしば同じ命題の強い形を[零化命題]{.term-ref #null-proposition}の中で与える。どちらでも、結合子と量化は同じ導入則と除去則に従う。本章はそれぞれについて別々に論理式を解釈するのではなく、一階論理式を解釈するために真理値の型が備えるべきものを述べ、解釈の基本的な性質をそのようなすべての型について一度に証明する。本章は三つの問いに答える。

- 結合子と量化を解釈するには、真理値にどんな演算が必要か。
- 論理式に項を代入すると、その解釈はどう変わるか。
- 二つの解釈の間の写像は、いつ論理式の意味を保つか。

まず項の変数への代入を定義する。次に、変数への対象の割り当てごとに真理値を与える[真理値対象]{.term-ref #truth-value-object}と、文脈全体の上の述語を与える[ハイパードクトリン]{.term-intro #hyperdoctrine}を定義する。ハイパードクトリンの中で論理式を解釈し、[代入補題]{.term-ref #substitution}を証明する。最後に、ハイパードクトリンの間の写像が、論理式に現れる量化と可換でありさえすればその論理式の解釈を保つことを示す。
<!--/-->

<!--en-->
Throughout the chapter, `n`{.Agda}, `m`{.Agda} and `k`{.Agda} count the variables of a context; the remaining variables below are universe levels.
<!--zh-->
本章中 `n`{.Agda}、`m`{.Agda} 与 `k`{.Agda} 表示语境中变元的个数；下面其余的变量都是宇宙等级。
<!--ja-->
本章では `n`{.Agda}、`m`{.Agda}、`k`{.Agda} で文脈の変数の個数を表す。下の残りの変数は宇宙レベルである。
<!--/-->

```agda
private variable
  ℓK ℓP₁ ℓ≤₁ ℓP₂ ℓ≤₂ ℓC : Level
  n m k : ℕ
```

<!--en-->
## [Substitutions]{.term-intro #substitution}

How does a term act on the meaning of a formula? In the familiar reading of Tarski, a formula becomes true or false once an object is assigned to each of its free variables, and a term then denotes an object. A hyperdoctrine has no such assignments: it interprets a formula with `n`{.Agda} free variables directly, as a predicate on the context of `n`{.Agda} variables. Terms must therefore act on formulas themselves. Assigning to each of the `n`{.Agda} variables a term with `m`{.Agda} variables moves a formula from context `n`{.Agda} to context `m`{.Agda}. Throughout this section the type `K`{.Agda} of constant names is fixed.
<!--zh-->
## [代入]{.term-intro #substitution}

词项怎样作用于公式的含义？按 Tarski 的通常读法，给公式的每个自由变元指派一个对象之后，公式才有真假，词项则指称一个对象。语境谓词预层没有这样的指派：它把含 `n`{.Agda} 个自由变元的公式直接解释为含 `n`{.Agda} 个变元的语境上的谓词。因此词项必须作用于公式本身。给 `n`{.Agda} 个变元中的每一个指派一个含 `m`{.Agda} 个变元的词项，就把公式从语境 `n`{.Agda} 移到语境 `m`{.Agda}。本节固定常元名的类型 `K`{.Agda}。
<!--ja-->
## [代入]{.term-intro #substitution}

項は論理式の意味にどう作用するか。Tarski のふつうの読み方では、論理式の各自由変数に対象を割り当てて初めて論理式は真か偽になり、項はそのとき一つの対象を指す。ハイパードクトリンにはそのような割り当てがない。自由変数を `n`{.Agda} 個もつ論理式を、変数 `n`{.Agda} 個の文脈の上の述語として直接解釈する。したがって項は論理式そのものに作用しなければならない。`n`{.Agda} 個の変数のそれぞれに変数を `m`{.Agda} 個もつ項を割り当てれば、論理式は文脈 `n`{.Agda} から文脈 `m`{.Agda} へ移る。本節では定数名の型 `K`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓK} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Subst`{.Agda}) For natural numbers `n`{.Agda} and `m`{.Agda}, a substitution `σ : Subst n m`{.Agda} assigns to each of the `n`{.Agda} variables a term with `m`{.Agda} variables.
<!--zh-->
**定义** (`Subst`{.Agda}) 给定自然数 `n`{.Agda} 与 `m`{.Agda}，代入 `σ : Subst n m`{.Agda} 给 `n`{.Agda} 个变元中的每一个指派一个含 `m`{.Agda} 个变元的词项。
<!--ja-->
**定義** (`Subst`{.Agda}) 自然数 `n`{.Agda} と `m`{.Agda} に対し、代入 `σ : Subst n m`{.Agda} は `n`{.Agda} 個の変数のそれぞれに、変数を `m`{.Agda} 個もつ項を割り当てる。
<!--/-->

```agda
  Subst : ℕ → ℕ → Type ℓK
  Subst n m = Fin n → Term K m
```

<!--en-->
**Construction** (`_⟨_⟩ₜ`{.Agda}) Applying a substitution to a term leaves a constant unchanged and replaces a variable by its assigned term.
<!--zh-->
**构造** (`_⟨_⟩ₜ`{.Agda}) 把代入作用于词项时，常元保持不变，变元换成指派给它的词项。
<!--ja-->
**構成** (`_⟨_⟩ₜ`{.Agda}) 代入を項に適用すると、定数はそのままで、変数は割り当てられた項に置き換わる。
<!--/-->

```agda
  infixl 20 _⟨_⟩ₜ
  _⟨_⟩ₜ : Term K n → Subst n m → Term K m
  con c ⟨ σ ⟩ₜ = con c
  var i ⟨ σ ⟩ₜ = σ i
```

<!--en-->
**Construction** (`ids`{.Agda}) The identity substitution assigns each variable to itself.
<!--zh-->
**构造** (`ids`{.Agda}) 恒等代入把每个变元指派给它自己。
<!--ja-->
**構成** (`ids`{.Agda}) 恒等代入は各変数をそれ自身に割り当てる。
<!--/-->

```agda
  ids : Subst n n
  ids = var
```

<!--en-->
**Construction** (`_⨾_`{.Agda}) Substitutions compose in diagrammatic order: `σ ⨾ τ`{.Agda} first assigns the terms of `σ`{.Agda} and then applies `τ`{.Agda} to them.
<!--zh-->
**构造** (`_⨾_`{.Agda}) 代入按图示顺序复合：`σ ⨾ τ`{.Agda} 先指派 `σ`{.Agda} 的词项，再对它们作用 `τ`{.Agda}。
<!--ja-->
**構成** (`_⨾_`{.Agda}) 代入は図式の順に合成する。`σ ⨾ τ`{.Agda} はまず `σ`{.Agda} の項を割り当て、それらに `τ`{.Agda} を適用する。
<!--/-->

```agda
  infixl 7 _⨾_
  _⨾_ : Subst n m → Subst m k → Subst n k
  (σ ⨾ τ) i = σ i ⟨ τ ⟩ₜ
```

<!--en-->
**Construction** (`wkₜ`{.Agda}) Under a quantifier the context grows by one variable. [Weakening]{.term-intro #weakening} moves a term into a context with one more variable without using the new one. The new variable is `zero`{.Agda}, the one a quantifier binds, so under de Bruijn indexing every existing variable shifts up by one.
<!--zh-->
**构造** (`wkₜ`{.Agda}) 在量词之下，语境多出一个变元。[弱化]{.term-intro #weakening}把词项移到多一个变元的语境中，而不使用这个新变元。新变元是量词所约束的 `zero`{.Agda}，所以按 de Bruijn 索引，原有的每个变元都后移一位。
<!--ja-->
**構成** (`wkₜ`{.Agda}) 量化子の下では、文脈の変数が一つ増える。[弱化]{.term-intro #weakening}は、新しい変数を使わずに、項を変数が一つ多い文脈へ移す。新しい変数は量化子が束縛する `zero`{.Agda} なので、de Bruijn 添字では既存の変数がすべて一つずれる。
<!--/-->

```agda
  wkₜ : Term K n → Term K (suc n)
  wkₜ (con c) = con c
  wkₜ (var i) = var (suc i)
```

<!--en-->
**Construction** (`wk`{.Agda}) The weakening substitution sends each variable to its shifted copy.
<!--zh-->
**构造** (`wk`{.Agda}) 弱化代入把每个变元送到它后移后的副本。
<!--ja-->
**構成** (`wk`{.Agda}) 弱化の代入は、各変数をずらした複製へ送る。
<!--/-->

```agda
  wk : Subst n (suc n)
  wk i = var (suc i)
```

<!--en-->
What does a substitution do under a quantifier? The body has one more variable, `zero`{.Agda}, which the quantifier binds and the substitution must leave in place.

**Construction** (`⇑`{.Agda}) The lifted substitution `⇑ σ`{.Agda} keeps `zero`{.Agda} and sends each other variable to the term that `σ`{.Agda} assigns it, weakened past the new variable.
<!--zh-->
在量词之下，代入做什么？量词体多一个变元 `zero`{.Agda}，它由量词约束，代入必须保留它。

**构造** (`⇑`{.Agda}) 提升后的代入 `⇑ σ`{.Agda} 保留 `zero`{.Agda}，把其余每个变元送到 `σ`{.Agda} 指派给它的词项，并越过新变元加以弱化。
<!--ja-->
量化子の下で、代入は何をするか。本体には変数 `zero`{.Agda} が一つ増え、それは量化子が束縛するので、代入はそのまま残さなければならない。

**構成** (`⇑`{.Agda}) 持ち上げた代入 `⇑ σ`{.Agda} は `zero`{.Agda} を保ち、他の各変数を、`σ`{.Agda} がそれに割り当てる項を新しい変数の分だけ弱化したものへ送る。
<!--/-->

```agda
  ⇑ : Subst n m → Subst (suc n) (suc m)
  ⇑ σ zero = var zero
  ⇑ σ (suc i) = wkₜ (σ i)
```

<!--en-->
**Construction** (`pair`{.Agda}) An atomic formula has two terms. Two terms in context `n`{.Agda} form a substitution from the context of two variables, which plugs them into the two argument places of a binary predicate.
<!--zh-->
**构造** (`pair`{.Agda}) 原子公式含两个词项。语境 `n`{.Agda} 中的两个词项构成一个从两变元语境出发的代入，它把这两个词项填入二元谓词的两个参数位置。
<!--ja-->
**構成** (`pair`{.Agda}) 原子論理式は二つの項をもつ。文脈 `n`{.Agda} の二つの項は、変数が二つの文脈からの代入をなし、二項述語の二つの引数の位置にそれらを入れる。
<!--/-->

```agda
  pair : Term K n → Term K n → Subst 2 n
  pair t u zero = t
  pair t u (suc zero) = u
```

<!--en-->
**Lemma** (`wk-lift`{.Agda}) Weakening a term and then substituting under a quantifier agrees with substituting and then weakening. Both sides compute to the same term for a constant and for a variable, so each case is `refl`{.Agda}.
<!--zh-->
**引理** (`wk-lift`{.Agda}) 先弱化词项再在量词之下代入，与先代入再弱化结果相同。对常元和变元，两边都计算为同一个词项，所以每种情形都是 `refl`{.Agda}。
<!--ja-->
**補題** (`wk-lift`{.Agda}) 項を弱化してから量化子の下で代入しても、代入してから弱化しても、結果は同じである。定数でも変数でも両辺は同じ項に計算されるので、どの場合も `refl`{.Agda} である。
<!--/-->

```agda
  wk-lift : (t : Term K n) (σ : Subst n m) → wkₜ t ⟨ ⇑ σ ⟩ₜ ≡ wkₜ (t ⟨ σ ⟩ₜ)
  wk-lift (con c) σ = refl
  wk-lift (var i) σ = refl
```

<!--en-->
**Lemma** (`pair-⨾`{.Agda}) Composing a pair with a substitution substitutes into both of its terms. The two substitutions agree at both variables by computation, and function extensionality makes them equal.
<!--zh-->
**引理** (`pair-⨾`{.Agda}) 把序对代入与另一代入复合，就是对它的两个词项分别代入。两个代入在两个变元处按计算一致，函数外延性使它们相等。
<!--ja-->
**補題** (`pair-⨾`{.Agda}) 対の代入を別の代入と合成することは、その二つの項にそれぞれ代入することである。二つの代入は計算によって二つの変数で一致し、関数外延性によって等しくなる。
<!--/-->

```agda
  pair-⨾ : (t u : Term K n) (σ : Subst n m) → pair t u ⨾ σ ≡ pair (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  pair-⨾ t u σ = funExt λ { zero → refl ; (suc zero) → refl }
```

<!--en-->
**Definition** (`_⟪_⟫`{.Agda}) For a formula `φ`{.Agda} in context `n`{.Agda} and a substitution `σ : Subst n m`{.Agda}, define the formula `φ ⟪ σ ⟫`{.Agda} in context `m`{.Agda} by recursion on `φ`{.Agda}.
<!--zh-->
**定义** (`_⟪_⟫`{.Agda}) 给定语境 `n`{.Agda} 中的公式 `φ`{.Agda} 与代入 `σ : Subst n m`{.Agda}，对 `φ`{.Agda} 递归定义语境 `m`{.Agda} 中的公式 `φ ⟪ σ ⟫`{.Agda}。
<!--ja-->
**定義** (`_⟪_⟫`{.Agda}) 文脈 `n`{.Agda} の論理式 `φ`{.Agda} と代入 `σ : Subst n m`{.Agda} に対し、文脈 `m`{.Agda} の論理式 `φ ⟪ σ ⟫`{.Agda} を `φ`{.Agda} についての再帰で定める。
<!--/-->

```agda
  infixl 20 _⟪_⟫
  _⟪_⟫ : Formula K n → Subst n m → Formula K m
```

<!--en-->
In atomic formulas it substitutes into both terms.
<!--zh-->
在原子公式中，它对两个词项分别代入。
<!--ja-->
原子論理式では、二つの項にそれぞれ代入する。
<!--/-->

```agda
  (t ∈̇ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ∈̇ (u ⟨ σ ⟩ₜ)
  (t ≐ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ≐ (u ⟨ σ ⟩ₜ)
```

<!--en-->
It passes through the connectives and leaves falsity unchanged.
<!--zh-->
它穿过联结词，并使假保持不变。
<!--ja-->
結合子はそのまま通り抜け、偽は変えない。
<!--/-->

```agda
  (φ ∧̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∧̇ ψ ⟪ σ ⟫
  (φ ∨̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∨̇ ψ ⟪ σ ⟫
  (φ ⇒̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ⇒̇ ψ ⟪ σ ⟫
  ⊥̇ ⟪ σ ⟫ = ⊥̇
```

<!--en-->
Under a quantifier it continues with the lifted substitution `⇑ σ`{.Agda}. The term `t`{.Agda} of a bounded quantifier is written before the new variable is opened, so it receives `σ`{.Agda} itself.
<!--zh-->
在量词之下，它以提升后的代入 `⇑ σ`{.Agda} 继续。有界量词中的词项 `t`{.Agda} 写在新变元引入之前，所以它接受的是 `σ`{.Agda} 本身。
<!--ja-->
量化子の下では、持ち上げた代入 `⇑ σ`{.Agda} で続ける。有界量化子の項 `t`{.Agda} は新しい変数を開く前に書かれるので、`σ`{.Agda} そのものを受け取る。
<!--/-->

```agda
  (∃̇ φ) ⟪ σ ⟫ = ∃̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇ φ) ⟪ σ ⟫ = ∀̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇∈ t φ) ⟪ σ ⟫ = ∀̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)
  (∃̇∈ t φ) ⟪ σ ⟫ = ∃̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)
```

</div>
</details>

<!--en-->
## [Truth-value objects]{.term-intro #truth-value-object}

What must a type of truth values provide to interpret a formula for one assignment of objects to its variables? Each truth value needs an underlying proposition, which says when it holds. The connectives need their introduction and elimination rules, and the quantifiers range over a carrier `S`{.Agda}, the type of the objects that variables denote. Disjunction and existence are eliminated only into truth values. A sum type or a Σ type could be eliminated into any type, but disjunction and existence in the [stable reading]{.term-ref #stable-reading} and among the [null propositions]{.term-ref #null-proposition} are not sums or Σ types: the [sheaf existential]{.term-ref #sheaf-existential}, for instance, is eliminated only into [null propositions]{.term-ref #null-proposition} ([rec♯](Base.DoubleNegationSheaf.html#rec♯){.Agda}).

**Definition** (`TruthValues`{.Agda}) For a carrier `S`{.Agda}, a type `Ω`{.Agda} and a level `ℓT`{.Agda}, the record `TruthValues S Ω ℓT`{.Agda} collects the following data, which make `Ω`{.Agda} a set of truth values over `S`{.Agda} whose underlying propositions lie at level `ℓT`{.Agda}.
<!--zh-->
## [真值对象]{.term-intro #truth-value-object}

要在变元的一种对象指派下解释公式，一种真值必须提供什么？每个真值需要一个[底层]{.gloss}命题，说明它何时成立。联结词需要各自的引入与消去规则，量化则遍历载体 `S`{.Agda}，即变元所指称的对象的类型。析取与存在只消去到真值中。和类型与 Σ 类型可以消去到任意类型中，但[稳定读法]{.term-ref #stable-reading}和[零化命题]{.term-ref #null-proposition}中的析取与存在都不是和类型或 Σ 类型：例如[层化存在量化]{.term-ref #sheaf-existential}只消去到[零化命题]{.term-ref #null-proposition}中 ([rec♯](Base.DoubleNegationSheaf.html#rec♯){.Agda})。

**定义** (`TruthValues`{.Agda}) 给定载体 `S`{.Agda}、类型 `Ω`{.Agda} 与等级 `ℓT`{.Agda}，记录 `TruthValues S Ω ℓT`{.Agda} 汇集以下数据，它们使 `Ω`{.Agda} 成为 `S`{.Agda} 上的真值集合，其底层命题位于等级 `ℓT`{.Agda}。
<!--ja-->
## [真理値対象]{.term-intro #truth-value-object}

変数への対象の一つの割り当てのもとで論理式を解釈するには、真理値の型は何を備えるべきか。各真理値には、それがいつ成り立つかを述べる基礎命題が要る。結合子にはそれぞれの導入則と除去則が要り、量化は台 `S`{.Agda}、すなわち変数が指す対象の型の上を動く。選言と存在は真理値へのみ除去される。直和型や Σ 型ならどんな型へも除去できるが、[安定な読み方]{.term-ref #stable-reading}や[零化命題]{.term-ref #null-proposition}での選言と存在は直和型でも Σ 型でもない。たとえば[層化存在量化]{.term-ref #sheaf-existential}は[零化命題]{.term-ref #null-proposition}へのみ除去される ([rec♯](Base.DoubleNegationSheaf.html#rec♯){.Agda})。

**定義** (`TruthValues`{.Agda}) 台 `S`{.Agda}、型 `Ω`{.Agda}、レベル `ℓT`{.Agda} に対し、レコード `TruthValues S Ω ℓT`{.Agda} は次のデータをまとめる。これらのデータは `Ω`{.Agda} を、基礎命題がレベル `ℓT`{.Agda} にある `S`{.Agda} の上の真理値の集合にする。
<!--/-->

```agda
record TruthValues {ℓ ℓΩ} (S : Type ℓ) (Ω : Type ℓΩ) (ℓT : Level)
  : Type (ℓ-max (ℓ-max ℓ ℓΩ) (ℓ-suc ℓT)) where
```

<!--en-->
The operations take the precedences of logic, as the connectives of the object language do: negation binds most tightly, then conjunction and disjunction, then implication.
<!--zh-->
这些运算采用逻辑中的优先级，与对象语言的联结词相同：否定结合得最紧，其次是合取与析取，再次是蕴涵。
<!--ja-->
これらの演算は、対象言語の結合子と同じく論理の優先順位をとる。否定が最も強く結合し、次に連言と選言、その次が含意である。
<!--/-->

```agda
  infixr 12 _∧_ _∨_
  infixr 10 _⇒_
  infix  13 ¬_
```

<!--en-->
The underlying proposition `⟨ a ⟩`{.Agda} of a truth value `a`{.Agda} is a proposition, and two truth values with equivalent underlying propositions are equal. Here `⟨_⟩`{.Agda} and `⟨_⟩isProp`{.Agda} are fields of the record, not the Prelude's projections for `hProp`{.Agda}, which this chapter hides. Outside the record, the operations of a truth-value object are written with a module name in front.
<!--zh-->
真值 `a`{.Agda} 的[底层]{.gloss}命题 `⟨ a ⟩`{.Agda} 是命题，[底层]{.gloss}命题等价的两个真值相等。这里的 `⟨_⟩`{.Agda} 与 `⟨_⟩isProp`{.Agda} 是记录的字段，不是基础词汇中 `hProp`{.Agda} 的投影，本章隐藏了那两个投影。在记录之外，真值对象的运算前面要加上模块名。
<!--ja-->
真理値 `a`{.Agda} の基礎命題 `⟨ a ⟩`{.Agda} は命題であり、基礎命題が同値な二つの真理値は等しい。ここでの `⟨_⟩`{.Agda} と `⟨_⟩isProp`{.Agda} はレコードのフィールドであり、基礎語彙の `hProp`{.Agda} の射影ではなく、本章ではその射影を隠す。レコードの外では、真理値対象の演算の前にモジュール名を付ける。
<!--/-->

```agda
  field
    isSetΩ    : isSet Ω
    ⟨_⟩       : Ω → Type ℓT
    ⟨_⟩isProp : (a : Ω) → isProp ⟨ a ⟩
    Ω-ext     : {a b : Ω} → (⟨ a ⟩ → ⟨ b ⟩) → (⟨ b ⟩ → ⟨ a ⟩) → a ≡ b
```

<!--en-->
There are truth, falsity, conjunction, disjunction and implication.
<!--zh-->
有真、假、合取、析取与蕴涵。
<!--ja-->
真、偽、連言、選言、含意がある。
<!--/-->

```agda
    ⊤ ⊥       : Ω
    _∧_ _∨_ _⇒_ : Ω → Ω → Ω
```

<!--en-->
Truth holds, falsity yields the empty type, and a conjunction holds exactly when both conjuncts do.
<!--zh-->
真成立，假导出空类型，合取成立当且仅当两个合取项都成立。
<!--ja-->
真は成り立ち、偽からは空型が導かれ、連言は二つの連言肢がともに成り立つときちょうど成り立つ。
<!--/-->

```agda
    ⊤-in      : ⟨ ⊤ ⟩
    ⊥-out     : ⟨ ⊥ ⟩ → ⊥₀
    ∧-in      : {a b : Ω} → ⟨ a ⟩ → ⟨ b ⟩ → ⟨ a ∧ b ⟩
    ∧-fst     : {a b : Ω} → ⟨ a ∧ b ⟩ → ⟨ a ⟩
    ∧-snd     : {a b : Ω} → ⟨ a ∧ b ⟩ → ⟨ b ⟩
```

<!--en-->
A disjunction is introduced by either disjunct and eliminated into a truth value by cases; an implication is introduced by a function and eliminated by application.
<!--zh-->
析取由任一析取项引入，并按情形消去到真值中；蕴涵由函数引入，由应用消去。
<!--ja-->
選言はどちらかの選言肢から導入され、場合分けによって真理値へ除去される。含意は関数から導入され、適用によって除去される。
<!--/-->

```agda
    ∨-inl     : {a b : Ω} → ⟨ a ⟩ → ⟨ a ∨ b ⟩
    ∨-inr     : {a b : Ω} → ⟨ b ⟩ → ⟨ a ∨ b ⟩
    ∨-elim    : {a b c : Ω} → (⟨ a ⟩ → ⟨ c ⟩) → (⟨ b ⟩ → ⟨ c ⟩) → ⟨ a ∨ b ⟩ → ⟨ c ⟩
    ⇒-intro   : {a b : Ω} → (⟨ a ⟩ → ⟨ b ⟩) → ⟨ a ⇒ b ⟩
    ⇒-elim    : {a b : Ω} → ⟨ a ⇒ b ⟩ → ⟨ a ⟩ → ⟨ b ⟩
```

<!--en-->
The quantifiers take a family of truth values over the carrier. The existential is introduced by a witness and eliminated into a truth value; the universal is introduced by a function and eliminated by application to an element.
<!--zh-->
量化取载体上的真值族。存在由见证引入，并消去到真值中；全称由函数引入，由作用于元素消去。
<!--ja-->
量化は台の上の真理値の族をとる。存在は証人から導入され、真理値へ除去される。全称は関数から導入され、元への適用によって除去される。
<!--/-->

```agda
    ∃[_] ∀[_] : (S → Ω) → Ω
    ∃-intro   : {f : S → Ω} (x : S) → ⟨ f x ⟩ → ⟨ ∃[ f ] ⟩
    ∃-elim    : {f : S → Ω} {c : Ω} → ((x : S) → ⟨ f x ⟩ → ⟨ c ⟩) → ⟨ ∃[ f ] ⟩ → ⟨ c ⟩
    ∀-intro   : {f : S → Ω} → ((x : S) → ⟨ f x ⟩) → ⟨ ∀[ f ] ⟩
    ∀-elim    : {f : S → Ω} → ⟨ ∀[ f ] ⟩ → (x : S) → ⟨ f x ⟩
```

<!--en-->
**Construction** (`¬_`{.Agda}) Negation is implication into falsity.
<!--zh-->
**构造** (`¬_`{.Agda}) 否定是到假的蕴涵。
<!--ja-->
**構成** (`¬_`{.Agda}) 否定は偽への含意である。
<!--/-->

```agda
  ¬_ : Ω → Ω
  ¬ a = a ⇒ ⊥
```

<!--en-->
**Definition** (`isClassical`{.Agda}) A truth-value object is classical when `a ∨ ¬ a`{.Agda} holds for every truth value `a`{.Agda}.
<!--zh-->
**定义** (`isClassical`{.Agda}) 若对每个真值 `a`{.Agda}，`a ∨ ¬ a`{.Agda} 都成立，就称真值对象是经典的。
<!--ja-->
**定義** (`isClassical`{.Agda}) すべての真理値 `a`{.Agda} について `a ∨ ¬ a`{.Agda} が成り立つとき、真理値対象は古典的であるという。
<!--/-->

```agda
  isClassical : Type (ℓ-max ℓΩ ℓT)
  isClassical = (a : Ω) → ⟨ a ∨ ¬ a ⟩
```

<!--en-->
The [stable reading]{.term-ref #stable-reading} is classical in this sense with no assumption: excluded middle holds in it ([classical](Base.InternalClassical.html#classical){.Agda}).

## Hyperdoctrines

A truth-value object gives a truth value for one assignment of objects at a time. Collecting these values over all assignments gives a predicate on the context of `n`{.Agda} variables. A hyperdoctrine takes such predicates as primitive. For each context it has a [Heyting algebra]{.term-intro #heyting-algebra} of predicates, it moves predicates between contexts along substitutions, and it has quantifiers that remove the variable `zero`{.Agda} of a context. In categorical terms, a hyperdoctrine is a [presheaf]{.term-intro #presheaf} of Heyting algebras over contexts whose quantifiers are adjoint to [reindexing]{.term-ref #reindexing}; the notion is due to Lawvere. Below, each operation comes with the logical rule it obeys. The substitution lemma and the preservation theorems are proved from these rules alone, so they hold in every hyperdoctrine at once.

We first list the data of a hyperdoctrine, then interpret formulas in it and prove the substitution lemma, record which predicates come from formulas, and finally derive the laws that the preservation theorems use.

**Definition** (`Hyperdoctrine`{.Agda}) For a type `K`{.Agda} of constant names and levels `ℓP`{.Agda} and `ℓ≤`{.Agda}, the record `Hyperdoctrine K ℓP ℓ≤`{.Agda} collects the following data, with predicates at level `ℓP`{.Agda} and entailments at level `ℓ≤`{.Agda}.
<!--zh-->
[稳定读法]{.term-ref #stable-reading}在这个意义下是经典的，无需任何假设：排中律在其中成立 ([classical](Base.InternalClassical.html#classical){.Agda})。

## 语境谓词预层

真值对象一次只对变元的一种对象指派给出真值。把这些值在所有指派上汇集起来，就得到含 `n`{.Agda} 个变元的语境上的谓词。语境谓词预层把这样的谓词当作原始概念：每个语境上有谓词构成的[海廷代数]{.term-intro #heyting-algebra}，谓词沿代入在语境之间移动，并且有去掉语境中变元 `zero`{.Agda} 的量化。用范畴论的话说，语境谓词预层是语境上的海廷代数的[预层]{.term-intro #presheaf}，其量化是[重新索引]{.term-ref #reindexing}的伴随；这一概念由 Lawvere 提出，原名 hyperdoctrine。下面给出每个运算时，都写出它所服从的逻辑规则。代入引理与保持定理只用这些规则证明，所以它们对每个语境谓词预层同时成立。

我们先列出语境谓词预层的数据，再在其中解释公式并证明代入引理，然后记录哪些谓词来自公式，最后推出保持定理所用的规律。

**定义** (`Hyperdoctrine`{.Agda}) 给定常元名的类型 `K`{.Agda} 与等级 `ℓP`{.Agda}、`ℓ≤`{.Agda}，记录 `Hyperdoctrine K ℓP ℓ≤`{.Agda} 汇集以下数据，其中谓词位于等级 `ℓP`{.Agda}，蕴含关系位于等级 `ℓ≤`{.Agda}。
<!--ja-->
[安定な読み方]{.term-ref #stable-reading}は、仮定なしにこの意味で古典的である。そこでは排中律が成り立つ ([classical](Base.InternalClassical.html#classical){.Agda})。

## ハイパードクトリン

真理値対象は、変数への対象の割り当て一つごとに真理値を与える。これらの値をすべての割り当てにわたって集めると、変数を `n`{.Agda} 個もつ文脈の上の述語が得られる。ハイパードクトリンはそのような述語を原始概念とする。各文脈に述語の[ハイティング代数]{.term-intro #heyting-algebra}があり、述語を代入に沿って文脈の間で移し、文脈の変数 `zero`{.Agda} を取り除く量化をもつ。圏論の言葉では、ハイパードクトリンは文脈の上のハイティング代数の[前層]{.term-intro #presheaf}であり、その量化は[再添字付け]{.term-ref #reindexing}の随伴である。この概念は Lawvere による。以下では、各演算をそれが従う論理の規則とともに与える。代入補題と保存定理はこれらの規則だけから証明するので、どのハイパードクトリンでも一度に成り立つ。

まずハイパードクトリンのデータを並べ、次にその中で論理式を解釈して代入補題を証明し、どの述語が論理式から来るかを記録し、最後に保存定理が使う法則を導く。

**定義** (`Hyperdoctrine`{.Agda}) 定数名の型 `K`{.Agda} とレベル `ℓP`{.Agda}、`ℓ≤`{.Agda} に対し、レコード `Hyperdoctrine K ℓP ℓ≤`{.Agda} は次のデータをまとめる。述語はレベル `ℓP`{.Agda} に、含意関係はレベル `ℓ≤`{.Agda} にある。
<!--/-->

```agda
record Hyperdoctrine (K : Type ℓK) (ℓP ℓ≤ : Level) : Type (ℓ-max ℓK (ℓ-suc (ℓ-max ℓP ℓ≤))) where
```

<!--en-->
Entailment binds more loosely than the connectives, and [reindexing]{.term-ref #reindexing} more tightly.
<!--zh-->
蕴含关系 `_≤_`{.Agda} 的结合比联结词松，[重新索引]{.term-ref #reindexing}的结合比联结词紧。
<!--ja-->
含意関係 `_≤_`{.Agda} は結合子より弱く結合し、[再添字付け]{.term-ref #reindexing}は結合子より強く結合する。
<!--/-->

```agda
  infix  4 _≤_
  infixr 12 _∧_ _∨_
  infixr 10 _⇒_
  infix  13 ¬_
  infixl 20 _[_]
```

<!--en-->
For each context `n`{.Agda} there is a set `Pred n`{.Agda} of predicates with an entailment `a ≤ b`{.Agda}, read as "`a`{.Agda} entails `b`{.Agda}". Entailment is a proposition.
<!--zh-->
每个语境 `n`{.Agda} 上有谓词集合 `Pred n`{.Agda}，以及蕴含关系 `a ≤ b`{.Agda}，读作「`a`{.Agda} 蕴含 `b`{.Agda}」。蕴含关系是命题。
<!--ja-->
各文脈 `n`{.Agda} に述語の集合 `Pred n`{.Agda} と含意関係 `a ≤ b`{.Agda} があり、「`a`{.Agda} は `b`{.Agda} を帰結する」と読む。含意関係は命題である。
<!--/-->

```agda
  field
    Pred      : ℕ → Type ℓP
    isSetPred : isSet (Pred n)
    _≤_       : Pred n → Pred n → Type ℓ≤
    isProp≤   : {a b : Pred n} → isProp (a ≤ b)
```

<!--en-->
Entailment is a partial order: two predicates that entail each other are equal.
<!--zh-->
蕴含关系是偏序：互相蕴含的两个谓词相等。
<!--ja-->
含意関係は半順序である。互いに帰結し合う二つの述語は等しい。
<!--/-->

```agda
    ≤-refl    : {a : Pred n} → a ≤ a
    ≤-trans   : {a b c : Pred n} → a ≤ b → b ≤ c → a ≤ c
    ≤-antisym : {a b : Pred n} → a ≤ b → b ≤ a → a ≡ b
```

<!--en-->
Each set of predicates has truth, falsity, conjunction, disjunction and implication.
<!--zh-->
每个谓词集合上有真、假、合取、析取与蕴涵。
<!--ja-->
述語の各集合には、真、偽、連言、選言、含意がある。
<!--/-->

```agda
    ⊤ ⊥     : Pred n
    _∧_ _∨_ _⇒_ : Pred n → Pred n → Pred n
```

<!--en-->
Truth is the greatest predicate and falsity the least; conjunction is introduced by entailing both conjuncts and eliminated by projection.
<!--zh-->
真是最大的谓词，假是最小的；合取由同时蕴含两个合取项而引入，由投影消去。
<!--ja-->
真は最大の述語、偽は最小の述語である。連言は両方の連言肢を帰結することで導入され、射影によって除去される。
<!--/-->

```agda
    ⊤-max    : {a : Pred n} → a ≤ ⊤
    ⊥-min    : {a : Pred n} → ⊥ ≤ a
    ∧-intro  : {a b c : Pred n} → c ≤ a → c ≤ b → c ≤ a ∧ b
    ∧-fst    : {a b : Pred n} → a ∧ b ≤ a
    ∧-snd    : {a b : Pred n} → a ∧ b ≤ b
```

<!--en-->
Disjunction is introduced by either disjunct and eliminated by cases. Implication is characterized by `c ∧ a ≤ b`{.Agda} exactly when `c ≤ a ⇒ b`{.Agda}. The field `⇒-intro`{.Agda} gives the direction from left to right. The field `⇒-elim`{.Agda} is the converse for `c`{.Agda} equal to `a ⇒ b`{.Agda} itself, and the general converse follows from it (`uncurry≤`{.Agda} below). Thus each `Pred n`{.Agda} is a Heyting algebra.
<!--zh-->
析取由任一析取项引入，按情形消去。蕴涵由「`c ∧ a ≤ b`{.Agda} 当且仅当 `c ≤ a ⇒ b`{.Agda}」刻画。字段 `⇒-intro`{.Agda} 给出从左到右的方向。字段 `⇒-elim`{.Agda} 是 `c`{.Agda} 取 `a ⇒ b`{.Agda} 本身时的反方向，一般的反方向由它推出 (见下面的 `uncurry≤`{.Agda})。因此每个 `Pred n`{.Agda} 都是海廷代数。
<!--ja-->
選言はどちらかの選言肢から導入され、場合分けによって除去される。含意は「`c ∧ a ≤ b`{.Agda} と `c ≤ a ⇒ b`{.Agda} が同値」によって特徴づけられる。フィールド `⇒-intro`{.Agda} は左から右への向きを与える。フィールド `⇒-elim`{.Agda} は `c`{.Agda} が `a ⇒ b`{.Agda} 自身である場合の逆向きであり、一般の逆向きはそこから従う (下の `uncurry≤`{.Agda})。したがって各 `Pred n`{.Agda} はハイティング代数である。
<!--/-->

```agda
    ∨-inl    : {a b : Pred n} → a ≤ a ∨ b
    ∨-inr    : {a b : Pred n} → b ≤ a ∨ b
    ∨-elim   : {a b c : Pred n} → a ≤ c → b ≤ c → a ∨ b ≤ c
    ⇒-intro  : {a b c : Pred n} → c ∧ a ≤ b → c ≤ a ⇒ b
    ⇒-elim   : {a b : Pred n} → (a ⇒ b) ∧ a ≤ b
```

<!--en-->
[Reindexing]{.term-intro #reindexing} `a [ σ ]`{.Agda} moves a predicate along a substitution `σ : Subst n m`{.Agda}; it is the semantic counterpart of substitution into a formula. It is monotone, reindexing along the identity substitution changes nothing, and reindexing twice is reindexing along the composite.
<!--zh-->
[重新索引]{.term-intro #reindexing} `a [ σ ]`{.Agda} 沿代入 `σ : Subst n m`{.Agda} 移动谓词；它是对公式代入在语义上的对应物。它是单调的，沿恒等代入的重新索引不改变谓词，两次重新索引等于沿复合代入的一次重新索引。
<!--ja-->
[再添字付け]{.term-intro #reindexing} `a [ σ ]`{.Agda} は代入 `σ : Subst n m`{.Agda} に沿って述語を移す。これは論理式への代入の意味論的な対応物である。再添字付けは単調であり、恒等代入に沿った再添字付けは述語を変えず、二回の再添字付けは合成した代入に沿った一回の再添字付けに等しい。
<!--/-->

```agda
    _[_]      : Pred n → Subst {K = K} n m → Pred m
    []-mono   : {a b : Pred n} (σ : Subst n m) → a ≤ b → a [ σ ] ≤ b [ σ ]
    []-id     : (a : Pred n) → a [ ids ] ≡ a
    []-comp   : (a : Pred n) (σ : Subst n m) (τ : Subst m k) → a [ σ ] [ τ ] ≡ a [ σ ⨾ τ ]
```

<!--en-->
Reindexing commutes with the connectives, just as substitution into a formula passes through them.
<!--zh-->
重新索引与联结词交换，正如对公式的代入穿过联结词。
<!--ja-->
再添字付けは結合子と可換である。論理式への代入が結合子を通り抜けるのと同じである。
<!--/-->

```agda
    []-⊤      : (σ : Subst n m) → ⊤ [ σ ] ≡ ⊤
    []-⊥      : (σ : Subst n m) → ⊥ [ σ ] ≡ ⊥
    []-∧      : (a b : Pred n) (σ : Subst n m) → (a ∧ b) [ σ ] ≡ a [ σ ] ∧ b [ σ ]
    []-∨      : (a b : Pred n) (σ : Subst n m) → (a ∨ b) [ σ ] ≡ a [ σ ] ∨ b [ σ ]
    []-⇒      : (a b : Pred n) (σ : Subst n m) → (a ⇒ b) [ σ ] ≡ a [ σ ] ⇒ b [ σ ]
```

<!--en-->
The quantifiers turn a predicate on `suc n`{.Agda} variables into one on `n`{.Agda}, binding the variable `zero`{.Agda}. Their laws are the rules of natural deduction, with weakening along `wk`{.Agda} expressing that the conclusion does not mention the bound variable. The existential is introduced by `∃-unit`{.Agda} and eliminated by `∃-elim`{.Agda}; the universal is eliminated by `∀-counit`{.Agda} and introduced by `∀-intro`{.Agda}. In categorical terms, the existential is left adjoint and the universal right adjoint to weakening.
<!--zh-->
量化把 `suc n`{.Agda} 个变元上的谓词变为 `n`{.Agda} 个变元上的谓词，约束变元 `zero`{.Agda}。它们的规律就是自然演绎的规则，其中沿 `wk`{.Agda} 的弱化表达结论不涉及被约束的变元。存在由 `∃-unit`{.Agda} 引入，由 `∃-elim`{.Agda} 消去；全称由 `∀-counit`{.Agda} 消去，由 `∀-intro`{.Agda} 引入。用范畴论的话说，存在是弱化的左伴随，全称是弱化的右伴随。
<!--ja-->
量化は、変数 `suc n`{.Agda} 個の述語を変数 `n`{.Agda} 個の述語に変え、変数 `zero`{.Agda} を束縛する。その法則は自然演繹の規則であり、`wk`{.Agda} に沿った弱化は、結論が束縛変数に言及しないことを表す。存在は `∃-unit`{.Agda} で導入され `∃-elim`{.Agda} で除去される。全称は `∀-counit`{.Agda} で除去され `∀-intro`{.Agda} で導入される。圏論の言葉では、存在は弱化の左随伴、全称は右随伴である。
<!--/-->

```agda
    ∃[_] ∀[_] : Pred (suc n) → Pred n
    ∃-unit    : (a : Pred (suc n)) → a ≤ ∃[ a ] [ wk ]
    ∃-elim    : {a : Pred (suc n)} {b : Pred n} → a ≤ b [ wk ] → ∃[ a ] ≤ b
    ∀-counit  : (a : Pred (suc n)) → ∀[ a ] [ wk ] ≤ a
    ∀-intro   : {a : Pred (suc n)} {b : Pred n} → b [ wk ] ≤ a → b ≤ ∀[ a ]
```

<!--en-->
The [Beck–Chevalley condition]{.term-intro #beck-chevalley-condition} says that the quantifiers commute with reindexing: substituting into a quantified predicate is the same as substituting under the quantifier with the lifted substitution. The substitution lemma below uses it at every quantifier.
<!--zh-->
[Beck–Chevalley 条件]{.term-intro #beck-chevalley-condition}说量化与重新索引交换：对量化后的谓词代入，等于用提升后的代入在量词之下代入。下面的代入引理在每个量词处都要用到它。
<!--ja-->
[Beck–Chevalley 条件]{.term-intro #beck-chevalley-condition}は、量化と再添字付けが可換であることを述べる。量化された述語への代入は、持ち上げた代入で量化子の下に代入することと同じである。下の代入補題は、各量化子でこれを使う。
<!--/-->

```agda
    BC-∃      : (a : Pred (suc n)) (σ : Subst n m) → ∃[ a ] [ σ ] ≡ ∃[ a [ ⇑ σ ] ]
    BC-∀      : (a : Pred (suc n)) (σ : Subst n m) → ∀[ a ] [ σ ] ≡ ∀[ a [ ⇑ σ ] ]
```

<!--en-->
Finally, membership `∈`{.Agda} and equality `≈`{.Agda} are predicates on the context of two variables.
<!--zh-->
最后，成员关系 `∈`{.Agda} 与相等 `≈`{.Agda} 是两变元语境上的谓词。
<!--ja-->
最後に、所属関係 `∈`{.Agda} と等号 `≈`{.Agda} は、変数が二つの文脈の上の述語である。
<!--/-->

```agda
    ∈ ≈     : Pred 2
```

<!--en-->
**Construction** (`¬_`{.Agda}) Negation is implication into falsity.
<!--zh-->
**构造** (`¬_`{.Agda}) 否定是到假的蕴涵。
<!--ja-->
**構成** (`¬_`{.Agda}) 否定は偽への含意である。
<!--/-->

```agda
  ¬_ : Pred n → Pred n
  ¬ a = a ⇒ ⊥
```

<!--en-->
**Definition** (`isBoolean`{.Agda}) A hyperdoctrine is Boolean when every predicate satisfies excluded middle: `a ∨ ¬ a`{.Agda} is the greatest predicate for every `a`{.Agda}. Each `Pred n`{.Agda} is then a [Boolean algebra]{.term-intro #boolean-algebra}.
<!--zh-->
**定义** (`isBoolean`{.Agda}) 若每个谓词都满足排中律，即对每个 `a`{.Agda}，`a ∨ ¬ a`{.Agda} 都是最大的谓词，就称语境谓词预层是布尔的。此时每个 `Pred n`{.Agda} 都是[布尔代数]{.term-intro #boolean-algebra}。
<!--ja-->
**定義** (`isBoolean`{.Agda}) すべての述語が排中律を満たすとき、すなわちすべての `a`{.Agda} について `a ∨ ¬ a`{.Agda} が最大の述語であるとき、ハイパードクトリンはブール的であるという。このとき各 `Pred n`{.Agda} は[ブール代数]{.term-intro #boolean-algebra}である。
<!--/-->

```agda
  isBoolean : Type (ℓ-max ℓP ℓ≤)
  isBoolean = {n : ℕ} (a : Pred n) → ⊤ ≤ a ∨ ¬ a
```

<!--en-->
### Interpretation of formulas

A formula in context `n`{.Agda} is interpreted as a predicate in `Pred n`{.Agda}, by recursion on the formula. Atomic formulas need their terms plugged into `∈`{.Agda} or `≈`{.Agda}, and bounded quantifiers need a guard; we construct these two pieces first.

**Construction** (`atom`{.Agda}) For a binary predicate `r : Pred 2`{.Agda} and terms `t`{.Agda} and `u`{.Agda} in context `n`{.Agda}, define `atom r t u`{.Agda} by reindexing `r`{.Agda} along `pair t u`{.Agda}. An atomic formula `t ∈̇ u`{.Agda} or `t ≐ u`{.Agda} is interpreted in this way, with `∈`{.Agda} or `≈`{.Agda} for `r`{.Agda}.
<!--zh-->
### 公式的解释

语境 `n`{.Agda} 中的公式通过对公式的递归，解释为 `Pred n`{.Agda} 中的谓词。原子公式要把词项填入 `∈`{.Agda} 或 `≈`{.Agda}，有界量词需要守卫；我们先构造这两部分。

**构造** (`atom`{.Agda}) 给定二元谓词 `r : Pred 2`{.Agda} 与语境 `n`{.Agda} 中的词项 `t`{.Agda}、`u`{.Agda}，把 `r`{.Agda} 沿 `pair t u`{.Agda} 重新索引，定义 `atom r t u`{.Agda}。原子公式 `t ∈̇ u`{.Agda} 或 `t ≐ u`{.Agda} 就这样解释，其中 `r`{.Agda} 取 `∈`{.Agda} 或 `≈`{.Agda}。
<!--ja-->
### 論理式の解釈

文脈 `n`{.Agda} の論理式は、論理式についての再帰で `Pred n`{.Agda} の述語として解釈される。原子論理式では項を `∈`{.Agda} または `≈`{.Agda} に入れる必要があり、有界量化子にはガードが要る。まずこの二つを構成する。

**構成** (`atom`{.Agda}) 二項述語 `r : Pred 2`{.Agda} と文脈 `n`{.Agda} の項 `t`{.Agda}、`u`{.Agda} に対し、`r`{.Agda} を `pair t u`{.Agda} に沿って再添字付けして `atom r t u`{.Agda} を定める。原子論理式 `t ∈̇ u`{.Agda} や `t ≐ u`{.Agda} はこうして解釈され、`r`{.Agda} は `∈`{.Agda} または `≈`{.Agda} である。
<!--/-->

```agda
  atom : Pred 2 → Term K n → Term K n → Pred n
  atom r t u = r [ pair t u ]
```

<!--en-->
**Construction** (`bound`{.Agda}) A bounded quantifier over `t`{.Agda} ranges over the members of `t`{.Agda}. Its body lies in context `suc n`{.Agda}, where `t`{.Agda} must first be weakened. The guard `bound t`{.Agda} says that the bound variable `zero`{.Agda} is a member of `wkₜ t`{.Agda}.
<!--zh-->
**构造** (`bound`{.Agda}) 以 `t`{.Agda} 为界的有界量词遍历 `t`{.Agda} 的元素。它的量词体位于语境 `suc n`{.Agda}，`t`{.Agda} 在那里须先弱化。守卫 `bound t`{.Agda} 说约束变元 `zero`{.Agda} 属于 `wkₜ t`{.Agda}。
<!--ja-->
**構成** (`bound`{.Agda}) `t`{.Agda} で範囲を限った有界量化子は、`t`{.Agda} の要素の上を動く。その本体は文脈 `suc n`{.Agda} にあり、そこでは `t`{.Agda} をまず弱化しなければならない。ガード `bound t`{.Agda} は、束縛変数 `zero`{.Agda} が `wkₜ t`{.Agda} に属することを述べる。
<!--/-->

```agda
  bound : Term K n → Pred (suc n)
  bound t = atom ∈ (var zero) (wkₜ t)
```

<!--en-->
**Definition** (`⟦_⟧`{.Agda}) For a formula `φ`{.Agda} in context `n`{.Agda}, define its interpretation `⟦ φ ⟧`{.Agda} in `Pred n`{.Agda} by recursion on `φ`{.Agda}.
<!--zh-->
**定义** (`⟦_⟧`{.Agda}) 给定语境 `n`{.Agda} 中的公式 `φ`{.Agda}，对 `φ`{.Agda} 递归定义它在 `Pred n`{.Agda} 中的解释 `⟦ φ ⟧`{.Agda}。
<!--ja-->
**定義** (`⟦_⟧`{.Agda}) 文脈 `n`{.Agda} の論理式 `φ`{.Agda} に対し、`Pred n`{.Agda} におけるその解釈 `⟦ φ ⟧`{.Agda} を `φ`{.Agda} についての再帰で定める。
<!--/-->

```agda
  ⟦_⟧ : Formula K n → Pred n
```

<!--en-->
Atomic formulas are interpreted by `atom`{.Agda}.
<!--zh-->
原子公式由 `atom`{.Agda} 解释。
<!--ja-->
原子論理式は `atom`{.Agda} によって解釈される。
<!--/-->

```agda
  ⟦ t ∈̇ u ⟧    = atom ∈ t u
  ⟦ t ≐ u ⟧    = atom ≈ t u
```

<!--en-->
The connectives and falsity are interpreted by the operations of `Pred n`{.Agda}.
<!--zh-->
联结词与假由 `Pred n`{.Agda} 中的运算解释。
<!--ja-->
結合子と偽は、`Pred n`{.Agda} の演算によって解釈される。
<!--/-->

```agda
  ⟦ φ ∧̇ ψ ⟧    = ⟦ φ ⟧ ∧ ⟦ ψ ⟧
  ⟦ φ ∨̇ ψ ⟧    = ⟦ φ ⟧ ∨ ⟦ ψ ⟧
  ⟦ φ ⇒̇ ψ ⟧    = ⟦ φ ⟧ ⇒ ⟦ ψ ⟧
  ⟦ ⊥̇ ⟧        = ⊥
```

<!--en-->
The quantifiers are interpreted by the quantifiers of the hyperdoctrine. A bounded quantifier adds its guard as in the usual reading: by implication under the universal, by conjunction under the existential.
<!--zh-->
量词由语境谓词预层的量化解释。有界量词按通常的读法加上守卫：在全称量化之下用蕴涵，在存在量化之下用合取。
<!--ja-->
量化子はハイパードクトリンの量化によって解釈される。有界量化子は、ふつうの読み方どおりにガードを加える。全称の下では含意で、存在の下では連言で加える。
<!--/-->

```agda
  ⟦ ∃̇ φ ⟧      = ∃[ ⟦ φ ⟧ ]
  ⟦ ∀̇ φ ⟧      = ∀[ ⟦ φ ⟧ ]
  ⟦ ∀̇∈ t φ ⟧   = ∀[ bound t ⇒ ⟦ φ ⟧ ]
  ⟦ ∃̇∈ t φ ⟧   = ∃[ bound t ∧ ⟦ φ ⟧ ]
```

<!--en-->
**Lemma** (`atom-sub`{.Agda}) Reindexing an atom substitutes into its terms. The two reindexings, along `pair t u`{.Agda} and then `σ`{.Agda}, combine into one along the composite by `[]-comp`{.Agda}, and `pair-⨾`{.Agda} computes the composite substitution.
<!--zh-->
**引理** (`atom-sub`{.Agda}) 对原子重新索引，就是对它的词项代入。先沿 `pair t u`{.Agda} 再沿 `σ`{.Agda} 的两次重新索引，由 `[]-comp`{.Agda} 合并为沿复合代入的一次，再由 `pair-⨾`{.Agda} 计算复合代入。
<!--ja-->
**補題** (`atom-sub`{.Agda}) 原子を再添字付けすることは、その項に代入することである。`pair t u`{.Agda} に沿い、続いて `σ`{.Agda} に沿う二回の再添字付けは、`[]-comp`{.Agda} によって合成した代入に沿う一回にまとまり、`pair-⨾`{.Agda} がその合成した代入を計算する。
<!--/-->

```agda
  atom-sub : (r : Pred 2) (t u : Term K n) (σ : Subst n m)
           → atom r t u [ σ ] ≡ atom r (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  atom-sub r t u σ = []-comp r (pair t u) σ ∙ cong (r [_]) (pair-⨾ t u σ)
```

<!--en-->
**Lemma** (`bound-lift`{.Agda}) Reindexing a guard along a lifted substitution substitutes into its term `t`{.Agda}. The guard is an atom, so `atom-sub`{.Agda} applies, and `wk-lift`{.Agda} moves the substitution past the weakening of `t`{.Agda}.
<!--zh-->
**引理** (`bound-lift`{.Agda}) 沿提升后的代入对守卫重新索引，就是对其中的词项 `t`{.Agda} 代入。守卫是原子，所以可用 `atom-sub`{.Agda}；再由 `wk-lift`{.Agda} 让代入越过 `t`{.Agda} 的弱化。
<!--ja-->
**補題** (`bound-lift`{.Agda}) 持ち上げた代入に沿ってガードを再添字付けすることは、その項 `t`{.Agda} に代入することである。ガードは原子なので `atom-sub`{.Agda} が使え、`wk-lift`{.Agda} が代入を `t`{.Agda} の弱化の先へ移す。
<!--/-->

```agda
  bound-lift : (t : Term K n) (σ : Subst n m) → bound t [ ⇑ σ ] ≡ bound (t ⟨ σ ⟩ₜ)
  bound-lift t σ = atom-sub ∈ (var zero) (wkₜ t) (⇑ σ)
                 ∙ cong (atom ∈ (var zero)) (wk-lift t σ)
```

<!--en-->
**Theorem** (`sub-lemma`{.Agda}) The substitution lemma: interpretation turns substitution into reindexing. For every formula `φ`{.Agda} in context `n`{.Agda} and every substitution `σ : Subst n m`{.Agda}, the predicate `⟦ φ ⟪ σ ⟫ ⟧`{.Agda} equals `⟦ φ ⟧ [ σ ]`{.Agda}.
<!--zh-->
**定理** (`sub-lemma`{.Agda}) 代入引理：解释把代入变为重新索引。对语境 `n`{.Agda} 中的每个公式 `φ`{.Agda} 与每个代入 `σ : Subst n m`{.Agda}，谓词 `⟦ φ ⟪ σ ⟫ ⟧`{.Agda} 等于 `⟦ φ ⟧ [ σ ]`{.Agda}。
<!--ja-->
**定理** (`sub-lemma`{.Agda}) 代入補題。解釈は代入を再添字付けに変える。文脈 `n`{.Agda} のすべての論理式 `φ`{.Agda} とすべての代入 `σ : Subst n m`{.Agda} について、述語 `⟦ φ ⟪ σ ⟫ ⟧`{.Agda} は `⟦ φ ⟧ [ σ ]`{.Agda} に等しい。
<!--/-->

```agda
  sub-lemma : (φ : Formula K n) (σ : Subst n m) → ⟦ φ ⟪ σ ⟫ ⟧ ≡ ⟦ φ ⟧ [ σ ]
```

<!--en-->
In the figure, the top map sends a formula `φ`{.Agda} to `φ ⟪ σ ⟫`{.Agda}, the bottom map sends a predicate `a`{.Agda} to `a [ σ ]`{.Agda}, and both vertical maps are the interpretation `⟦_⟧`{.Agda}. The theorem says that the two routes from the upper left corner to the lower right corner agree.
<!--zh-->
图中的上方映射把公式 `φ`{.Agda} 送到 `φ ⟪ σ ⟫`{.Agda}，下方映射把谓词 `a`{.Agda} 送到 `a [ σ ]`{.Agda}，两个竖直映射都是解释 `⟦_⟧`{.Agda}。定理说的是，从左上角到右下角的两条路线一致。
<!--ja-->
図中の上の写像は論理式 `φ`{.Agda} を `φ ⟪ σ ⟫`{.Agda} へ、下の写像は述語 `a`{.Agda} を `a [ σ ]`{.Agda} へ送り、二本の縦の写像はどちらも解釈 `⟦_⟧`{.Agda} である。定理は、左上の隅から右下の隅への二つの経路が一致することを述べる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-substitution-lemma" aria-describedby="fig-substitution-lemma-caption">
<div class="diagram-framed type-comparison-panel">

$$\varphi : \mathsf{Formula}\;K\;n, \qquad \sigma : \mathsf{Subst}\;n\;m$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M150 50 H340"/>
<path class="diagram-map-tip" d="M331 45 L340 50 L331 55"/>
<path class="diagram-map-line" d="M150 190 H340"/>
<path class="diagram-map-tip" d="M331 185 L340 190 L331 195"/>
<path class="diagram-map-line" d="M80 76 V160"/>
<path class="diagram-map-tip" d="M75 151 L80 160 L85 151"/>
<path class="diagram-map-line" d="M420 76 V160"/>
<path class="diagram-map-tip" d="M415 151 L420 160 L425 151"/>
</svg>
<span class="factorization-label" style="left:16%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:84%;top:21.7%">$\mathsf{Formula}\;K\;m$</span>
<span class="factorization-label" style="left:16%;top:82.6%">$\mathsf{Pred}\;n$</span>
<span class="factorization-label" style="left:84%;top:82.6%">$\mathsf{Pred}\;m$</span>
<span class="factorization-label" style="left:49%;top:10%">$-\langle\!\langle\sigma\rangle\!\rangle$</span>
<span class="factorization-label" style="left:49%;top:93%">$-\,[\sigma]$</span>
<span class="factorization-label" style="left:8%;top:51%">$[\![-]\!]$</span>
<span class="factorization-label" style="left:92%;top:51%">$[\![-]\!]$</span>
</div>

$$[\![\,\varphi\langle\!\langle\sigma\rangle\!\rangle\,]\!] = [\![\,\varphi\,]\!]\,[\sigma]$$

</div>
<figcaption id="fig-substitution-lemma-caption">
<!--en-->
Substituting and then interpreting gives the same predicate as interpreting and then reindexing
<!--zh-->
先代入再解释，与先解释再重新索引，得到同一个谓词
<!--ja-->
代入してから解釈しても、解釈してから再添字付けしても、同じ述語が得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Proof** By induction on `φ`{.Agda}, for all substitutions at once. For an atom, the claim is `atom-sub`{.Agda} read from right to left.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，同时对所有代入进行。对原子公式，结论就是从右向左读的 `atom-sub`{.Agda}。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法により、すべての代入について同時に示す。原子論理式については、主張は `atom-sub`{.Agda} を右から左へ読んだものにほかならない。
<!--/-->

```agda
  sub-lemma (t ∈̇ u) σ = sym (atom-sub ∈ t u σ)
  sub-lemma (t ≐ u) σ = sym (atom-sub ≈ t u σ)
```

<!--en-->
For a conjunction the goal is `⟦ φ ⟪ σ ⟫ ⟧ ∧ ⟦ ψ ⟪ σ ⟫ ⟧ ≡ (⟦ φ ⟧ ∧ ⟦ ψ ⟧) [ σ ]`{.Agda}. The induction hypotheses rewrite the two conjuncts to `⟦ φ ⟧ [ σ ]`{.Agda} and `⟦ ψ ⟧ [ σ ]`{.Agda}, and `[]-∧`{.Agda} moves the reindexing outside. Disjunction and implication are handled in the same way, and falsity by `[]-⊥`{.Agda}.
<!--zh-->
对合取，目标是 `⟦ φ ⟪ σ ⟫ ⟧ ∧ ⟦ ψ ⟪ σ ⟫ ⟧ ≡ (⟦ φ ⟧ ∧ ⟦ ψ ⟧) [ σ ]`{.Agda}。归纳假设把两个合取项改写为 `⟦ φ ⟧ [ σ ]`{.Agda} 与 `⟦ ψ ⟧ [ σ ]`{.Agda}，再由 `[]-∧`{.Agda} 把重新索引移到外面。析取与蕴涵同样处理，假则由 `[]-⊥`{.Agda} 处理。
<!--ja-->
連言についてのゴールは `⟦ φ ⟪ σ ⟫ ⟧ ∧ ⟦ ψ ⟪ σ ⟫ ⟧ ≡ (⟦ φ ⟧ ∧ ⟦ ψ ⟧) [ σ ]`{.Agda} である。帰納法の仮定が二つの連言肢を `⟦ φ ⟧ [ σ ]`{.Agda} と `⟦ ψ ⟧ [ σ ]`{.Agda} に書き換え、`[]-∧`{.Agda} が再添字付けを外へ移す。選言と含意も同様であり、偽は `[]-⊥`{.Agda} で扱う。
<!--/-->

```agda
  sub-lemma (φ ∧̇ ψ) σ = cong₂ _∧_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∧ _ _ σ)
  sub-lemma (φ ∨̇ ψ) σ = cong₂ _∨_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∨ _ _ σ)
  sub-lemma (φ ⇒̇ ψ) σ = cong₂ _⇒_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-⇒ _ _ σ)
  sub-lemma ⊥̇ σ = sym ([]-⊥ σ)
```

<!--en-->
For `∃̇ φ`{.Agda} the goal is `∃[ ⟦ φ ⟪ ⇑ σ ⟫ ⟧ ] ≡ ∃[ ⟦ φ ⟧ ] [ σ ]`{.Agda}. The induction hypothesis for the body, taken at the lifted substitution `⇑ σ`{.Agda}, rewrites the left side to `∃[ ⟦ φ ⟧ [ ⇑ σ ] ]`{.Agda}, and the Beck–Chevalley condition `BC-∃`{.Agda} moves the reindexing outside. The universal quantifier uses `BC-∀`{.Agda}. The induction hypothesis is needed at `⇑ σ`{.Agda}, not at `σ`{.Agda}; this is why the induction runs over all substitutions at once.
<!--zh-->
对 `∃̇ φ`{.Agda}，目标是 `∃[ ⟦ φ ⟪ ⇑ σ ⟫ ⟧ ] ≡ ∃[ ⟦ φ ⟧ ] [ σ ]`{.Agda}。量词体的归纳假设取在提升后的代入 `⇑ σ`{.Agda} 上，把左边改写为 `∃[ ⟦ φ ⟧ [ ⇑ σ ] ]`{.Agda}，再由 Beck–Chevalley 条件 `BC-∃`{.Agda} 把重新索引移到外面。全称量词用 `BC-∀`{.Agda}。归纳假设要用在 `⇑ σ`{.Agda} 而不是 `σ`{.Agda} 上，所以归纳要同时对所有代入进行。
<!--ja-->
`∃̇ φ`{.Agda} についてのゴールは `∃[ ⟦ φ ⟪ ⇑ σ ⟫ ⟧ ] ≡ ∃[ ⟦ φ ⟧ ] [ σ ]`{.Agda} である。本体についての帰納法の仮定を持ち上げた代入 `⇑ σ`{.Agda} でとると、左辺は `∃[ ⟦ φ ⟧ [ ⇑ σ ] ]`{.Agda} に書き換わり、Beck–Chevalley 条件 `BC-∃`{.Agda} が再添字付けを外へ移す。全称量化子では `BC-∀`{.Agda} を使う。帰納法の仮定は `σ`{.Agda} ではなく `⇑ σ`{.Agda} で必要になるので、帰納法はすべての代入について同時に行う。
<!--/-->

```agda
  sub-lemma (∃̇ φ) σ = cong ∃[_] (sub-lemma φ (⇑ σ)) ∙ sym (BC-∃ _ σ)
  sub-lemma (∀̇ φ) σ = cong ∀[_] (sub-lemma φ (⇑ σ)) ∙ sym (BC-∀ _ σ)
```

<!--en-->
For `∀̇∈ t φ`{.Agda} the body under the quantifier is `bound t ⇒ ⟦ φ ⟧`{.Agda}. At the lifted substitution, `bound-lift`{.Agda} substitutes into the guard and the induction hypothesis into `φ`{.Agda}; `[]-⇒`{.Agda} joins the two, and `BC-∀`{.Agda} moves the reindexing outside.
<!--zh-->
对 `∀̇∈ t φ`{.Agda}，量词之下的公式体是 `bound t ⇒ ⟦ φ ⟧`{.Agda}。在提升后的代入下，`bound-lift`{.Agda} 处理守卫，归纳假设处理 `φ`{.Agda}；`[]-⇒`{.Agda} 把两者合在一起，再由 `BC-∀`{.Agda} 把重新索引移到外面。
<!--ja-->
`∀̇∈ t φ`{.Agda} では、量化子の下の本体は `bound t ⇒ ⟦ φ ⟧`{.Agda} である。持ち上げた代入のもとで、`bound-lift`{.Agda} がガードを、帰納法の仮定が `φ`{.Agda} を扱い、`[]-⇒`{.Agda} が二つをまとめ、`BC-∀`{.Agda} が再添字付けを外へ移す。
<!--/-->

```agda
  sub-lemma (∀̇∈ t φ) σ =
    cong ∀[_] (cong₂ _⇒_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-⇒ _ _ (⇑ σ)))
    ∙ sym (BC-∀ _ σ)
```

<!--en-->
The bounded existential is the same argument with conjunction in place of implication. Thus the equation holds for every formula and every substitution.
<!--zh-->
有界存在量化的论证相同，只是用合取代替蕴涵。因此等式对每个公式与每个代入都成立。
<!--ja-->
有界な存在量化も、含意の代わりに連言を用いる同じ論証である。したがって等式はすべての論理式とすべての代入について成り立つ。
<!--/-->

```agda
  sub-lemma (∃̇∈ t φ) σ =
    cong ∃[_] (cong₂ _∧_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-∧ _ _ (⇑ σ)))
    ∙ sym (BC-∃ _ σ)
```

<!--en-->
### Definable predicates

Which predicates of a hyperdoctrine are interpretations of formulas? A predicate that is the interpretation of some formula is called *definable*. To show that a predicate is definable, we give the formula together with the equation saying that its interpretation is the predicate.

**Definition** (`Definable`{.Agda}) For a predicate `a : Pred n`{.Agda}, an element of `Definable a`{.Agda}, a definability witness, is a formula in context `n`{.Agda} together with a path from its interpretation to `a`{.Agda}.
<!--zh-->
### 可定义谓词

语境谓词预层中的哪些谓词是公式的解释？若一个谓词是某个公式的解释，就称它是*可定义的*。要表明一个谓词可定义，就给出公式，以及说明其解释就是该谓词的等式。

**定义** (`Definable`{.Agda}) 给定谓词 `a : Pred n`{.Agda}，`Definable a`{.Agda} 的元素称为可定义性见证，它由语境 `n`{.Agda} 中的一个公式与从其解释到 `a`{.Agda} 的路径组成。
<!--ja-->
### 定義可能な述語

ハイパードクトリンのどの述語が論理式の解釈になっているだろうか。ある論理式の解釈である述語を*定義可能*と呼ぶ。述語が定義可能であることを示すには、論理式と、その解釈がその述語であることを述べる等式を与える。

**定義** (`Definable`{.Agda}) 述語 `a : Pred n`{.Agda} に対し、`Definable a`{.Agda} の元を定義可能性の証人と呼ぶ。それは文脈 `n`{.Agda} の論理式と、その解釈から `a`{.Agda} へのパスの組である。
<!--/-->

```agda
  Definable : Pred n → Type (ℓ-max ℓK ℓP)
  Definable {n} a = Σ[ φ ∶ Formula K n ] ⟦ φ ⟧ ≡ a
```

<!--en-->
Definable predicates are closed under the operations that interpret formulas: each constructor of formulas combines witnesses for its parts into a witness for the whole. The module `Def`{.Agda} collects these combinators.
<!--zh-->
可定义谓词在解释公式所用的运算下封闭：公式的每个构造子都把各部分的见证组合成整体的见证。模块 `Def`{.Agda} 汇集这些组合子。
<!--ja-->
定義可能な述語は、論理式を解釈する演算について閉じている。論理式の各構成子は、部分の証人を組み合わせて全体の証人を作る。モジュール `Def`{.Agda} はこれらの組合せ子をまとめる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Def where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`formula`{.Agda}) Every formula is a definability witness for its own interpretation, with the path `refl`{.Agda}. In particular, the atoms and falsity are definable, by `formula (t ∈̇ u)`{.Agda}, `formula (t ≐ u)`{.Agda} and `formula ⊥̇`{.Agda}.
<!--zh-->
**构造** (`formula`{.Agda}) 每个公式都是它自身解释的可定义性见证，路径是 `refl`{.Agda}。特别地，原子与假都是可定义的，见证分别是 `formula (t ∈̇ u)`{.Agda}、`formula (t ≐ u)`{.Agda} 与 `formula ⊥̇`{.Agda}。
<!--ja-->
**構成** (`formula`{.Agda}) どの論理式も、自身の解釈の定義可能性の証人であり、パスは `refl`{.Agda} である。特に、原子と偽は定義可能であり、証人はそれぞれ `formula (t ∈̇ u)`{.Agda}、`formula (t ≐ u)`{.Agda}、`formula ⊥̇`{.Agda} である。
<!--/-->

```agda
    formula : (φ : Formula K n) → Definable ⟦ φ ⟧
    formula φ = φ , refl
```

<!--en-->
**Construction** (`and`{.Agda}) A conjunction of definable predicates is defined by the conjunction of their formulas; the two paths combine by `cong₂ _∧_`{.Agda}.
<!--zh-->
**构造** (`and`{.Agda}) 可定义谓词的合取由它们公式的合取定义；两条路径由 `cong₂ _∧_`{.Agda} 合并。
<!--ja-->
**構成** (`and`{.Agda}) 定義可能な述語の連言は、それらの論理式の連言で定義される。二つのパスは `cong₂ _∧_`{.Agda} でまとめる。
<!--/-->

```agda
    and : {a b : Pred n} → Definable a → Definable b → Definable (a ∧ b)
    and (φ , e) (ψ , f) = (φ ∧̇ ψ) , cong₂ _∧_ e f
```

<!--en-->
**Construction** (`or`{.Agda} `imp`{.Agda})

- `or`{.Agda} Disjunction is defined by the disjunction of the formulas.
- `imp`{.Agda} Implication is defined by the implication of the formulas.
<!--zh-->
**构造** (`or`{.Agda} `imp`{.Agda})

- `or`{.Agda} 析取由公式的析取定义。
- `imp`{.Agda} 蕴涵由公式的蕴涵定义。
<!--ja-->
**構成** (`or`{.Agda} `imp`{.Agda})

- `or`{.Agda} 選言は論理式の選言で定義される。
- `imp`{.Agda} 含意は論理式の含意で定義される。
<!--/-->

```agda
    or : {a b : Pred n} → Definable a → Definable b → Definable (a ∨ b)
    or (φ , e) (ψ , f) = (φ ∨̇ ψ) , cong₂ _∨_ e f
    imp : {a b : Pred n} → Definable a → Definable b → Definable (a ⇒ b)
    imp (φ , e) (ψ , f) = (φ ⇒̇ ψ) , cong₂ _⇒_ e f
```

<!--en-->
**Construction** (`exists`{.Agda} `every`{.Agda})

- `exists`{.Agda} An existential quantification of a definable predicate is defined by `∃̇`{.Agda}.
- `every`{.Agda} A universal quantification is defined by `∀̇`{.Agda}.
<!--zh-->
**构造** (`exists`{.Agda} `every`{.Agda})

- `exists`{.Agda} 可定义谓词的存在量化由 `∃̇`{.Agda} 定义。
- `every`{.Agda} 全称量化由 `∀̇`{.Agda} 定义。
<!--ja-->
**構成** (`exists`{.Agda} `every`{.Agda})

- `exists`{.Agda} 定義可能な述語の存在量化は `∃̇`{.Agda} で定義される。
- `every`{.Agda} 全称量化は `∀̇`{.Agda} で定義される。
<!--/-->

```agda
    exists : {a : Pred (suc n)} → Definable a → Definable ∃[ a ]
    exists (φ , e) = (∃̇ φ) , cong ∃[_] e
    every : {a : Pred (suc n)} → Definable a → Definable ∀[ a ]
    every (φ , e) = (∀̇ φ) , cong ∀[_] e
```

<!--en-->
**Construction** (`reindex`{.Agda}) A reindexed definable predicate is defined by the substituted formula. The substitution lemma supplies the path: `⟦ φ ⟪ σ ⟫ ⟧`{.Agda} is `⟦ φ ⟧ [ σ ]`{.Agda}, which is `a [ σ ]`{.Agda}. Thus definable predicates are closed under every operation that interprets formulas, and under reindexing.
<!--zh-->
**构造** (`reindex`{.Agda}) 重新索引后的可定义谓词由代入后的公式定义。代入引理给出路径：`⟦ φ ⟪ σ ⟫ ⟧`{.Agda} 就是 `⟦ φ ⟧ [ σ ]`{.Agda}，也就是 `a [ σ ]`{.Agda}。因此可定义谓词在解释公式所用的每个运算下封闭，在重新索引下也封闭。
<!--ja-->
**構成** (`reindex`{.Agda}) 再添字付けした定義可能な述語は、代入した論理式で定義される。パスは代入補題が与える。`⟦ φ ⟪ σ ⟫ ⟧`{.Agda} は `⟦ φ ⟧ [ σ ]`{.Agda}、すなわち `a [ σ ]`{.Agda} である。したがって定義可能な述語は、論理式を解釈するすべての演算について閉じており、再添字付けについても閉じている。
<!--/-->

```agda
    reindex : {a : Pred n} → Definable a → (σ : Subst n m) → Definable (a [ σ ])
    reindex (φ , e) σ = φ ⟪ σ ⟫ , sub-lemma φ σ ∙ cong (_[ σ ]) e
```

</div>
</details>

<!--en-->
### Derived laws

The fields state each rule in its most economical form. The proofs below need some of their consequences: commutativity and monotonicity of the connectives, monotonicity of the existential, the converse of `⇒-intro`{.Agda}, distributivity and [Frobenius reciprocity]{.term-ref #frobenius-reciprocity}, and, in a Boolean hyperdoctrine, double-negation elimination and the duality of the two quantifiers.

**Lemma** (`∧-comm`{.Agda}) Conjunction is commutative up to entailment: pair the two projections in the other order.
<!--zh-->
### 导出的规律

字段以最精简的形式陈述每条规则。下面的证明要用到它们的一些推论：联结词的交换性与单调性，存在量化的单调性，`⇒-intro`{.Agda} 的逆，分配律与 [Frobenius 互反律]{.term-ref #frobenius-reciprocity}，以及在布尔语境谓词预层中的双重否定消去与两种量化的对偶。

**引理** (`∧-comm`{.Agda}) 合取在蕴含关系下可交换：把两个投影按相反顺序配对。
<!--ja-->
### 導かれる法則

フィールドは各規則を最も簡潔な形で述べる。以下の証明はその帰結のいくつかを必要とする。結合子の可換性と単調性、存在量化の単調性、`⇒-intro`{.Agda} の逆、分配律と[Frobenius 相互律]{.term-ref #frobenius-reciprocity}、そしてブール的なハイパードクトリンでの二重否定除去と二つの量化の双対性である。

**補題** (`∧-comm`{.Agda}) 連言は含意関係について可換である。二つの射影を逆の順に組にすればよい。
<!--/-->

```agda
  ∧-comm : {a b : Pred n} → a ∧ b ≤ b ∧ a
  ∧-comm = ∧-intro ∧-snd ∧-fst
```

<!--en-->
**Construction** (`∧-mono`{.Agda} `∨-mono`{.Agda}) Conjunction and disjunction are monotone in both arguments.

- `∧-mono`{.Agda} combines the two entailments componentwise.
- `∨-mono`{.Agda} combines them by cases.
<!--zh-->
**构造** (`∧-mono`{.Agda} `∨-mono`{.Agda}) 合取与析取在两个参数上都单调。

- `∧-mono`{.Agda} 逐分量合并两个蕴含。
- `∨-mono`{.Agda} 按情形合并它们。
<!--ja-->
**構成** (`∧-mono`{.Agda} `∨-mono`{.Agda}) 連言と選言はどちらの引数についても単調である。

- `∧-mono`{.Agda} は二つの含意を成分ごとに組み合わせる。
- `∨-mono`{.Agda} はそれらを場合分けで組み合わせる。
<!--/-->

```agda
  ∧-mono : {a b c d : Pred n} → a ≤ c → b ≤ d → a ∧ b ≤ c ∧ d
  ∧-mono h k = ∧-intro (≤-trans ∧-fst h) (≤-trans ∧-snd k)
  ∨-mono : {a b c d : Pred n} → a ≤ c → b ≤ d → a ∨ b ≤ c ∨ d
  ∨-mono h k = ∨-elim (≤-trans h ∨-inl) (≤-trans k ∨-inr)
```

<!--en-->
**Lemma** (`∃-mono`{.Agda}) The existential is monotone: eliminate `∃[ a ]`{.Agda} into `∃[ b ]`{.Agda} through `a ≤ b`{.Agda} and the introduction `∃-unit b`{.Agda}.
<!--zh-->
**引理** (`∃-mono`{.Agda}) 存在是单调的：经由 `a ≤ b`{.Agda} 与引入 `∃-unit b`{.Agda}，把 `∃[ a ]`{.Agda} 消去到 `∃[ b ]`{.Agda} 中。
<!--ja-->
**補題** (`∃-mono`{.Agda}) 存在は単調である。`a ≤ b`{.Agda} と導入 `∃-unit b`{.Agda} を経て、`∃[ a ]`{.Agda} を `∃[ b ]`{.Agda} へ除去する。
<!--/-->

```agda
  ∃-mono : {a b : Pred (suc n)} → a ≤ b → ∃[ a ] ≤ ∃[ b ]
  ∃-mono {b = b} h = ∃-elim (≤-trans h (∃-unit b))
```

<!--en-->
**Lemma** (`≡→≤`{.Agda}) Equal predicates entail each other: transport `≤-refl`{.Agda} along the path.
<!--zh-->
**引理** (`≡→≤`{.Agda}) 相等的谓词互相蕴含：沿路径搬运 `≤-refl`{.Agda} 即可。
<!--ja-->
**補題** (`≡→≤`{.Agda}) 等しい述語は互いに帰結し合う。`≤-refl`{.Agda} をパスに沿って輸送すればよい。
<!--/-->

```agda
  ≡→≤ : {a b : Pred n} → a ≡ b → a ≤ b
  ≡→≤ {a = a} p = subst (a ≤_) p ≤-refl
```

<!--en-->
**Lemma** (`uncurry≤`{.Agda}) The converse of `⇒-intro`{.Agda}: from `b ≤ a ⇒ c`{.Agda}, conjoin `a`{.Agda} and apply `⇒-elim`{.Agda}.
<!--zh-->
**引理** (`uncurry≤`{.Agda}) `⇒-intro`{.Agda} 的逆：由 `b ≤ a ⇒ c`{.Agda}，合取上 `a`{.Agda}，再使用 `⇒-elim`{.Agda}。
<!--ja-->
**補題** (`uncurry≤`{.Agda}) `⇒-intro`{.Agda} の逆である。`b ≤ a ⇒ c`{.Agda} から、`a`{.Agda} との連言をとって `⇒-elim`{.Agda} を適用する。
<!--/-->

```agda
  uncurry≤ : {a b c : Pred n} → b ≤ a ⇒ c → b ∧ a ≤ c
  uncurry≤ h = ≤-trans (∧-mono h ≤-refl) ⇒-elim
```

<!--en-->
**Lemma** (`distrib`{.Agda}) Conjunction distributes over disjunction. Commute the conjunction so that `a ∨ b`{.Agda} comes first, and use `uncurry≤`{.Agda}: it suffices that `a ∨ b`{.Agda} entails the implication from `c`{.Agda} to the right side. Prove this by cases; in each case introduce the implication and inject the conjunction into the matching disjunct.
<!--zh-->
**引理** (`distrib`{.Agda}) 合取对析取分配。先交换合取，使 `a ∨ b`{.Agda} 在前，再用 `uncurry≤`{.Agda}：只需证明 `a ∨ b`{.Agda} 蕴含从 `c`{.Agda} 到右边的蕴涵。按情形证明这一点；在每种情形中引入蕴涵，再把合取送入相应的析取项。
<!--ja-->
**補題** (`distrib`{.Agda}) 連言は選言の上に分配する。連言を入れ替えて `a ∨ b`{.Agda} を前に置き、`uncurry≤`{.Agda} を使う。すると、`a ∨ b`{.Agda} が `c`{.Agda} から右辺への含意を帰結することを示せばよい。これを場合分けで示す。どちらの場合も含意を導入し、連言を対応する選言肢へ入れる。
<!--/-->

```agda
  distrib : {a b c : Pred n} → c ∧ (a ∨ b) ≤ (c ∧ a) ∨ (c ∧ b)
  distrib = ≤-trans ∧-comm (uncurry≤ (∨-elim
    (⇒-intro (≤-trans ∧-comm ∨-inl)) (⇒-intro (≤-trans ∧-comm ∨-inr))))
```

<!--en-->
**Lemma** (`frobenius`{.Agda}) [Frobenius reciprocity]{.term-intro #frobenius-reciprocity}: a conjunct `b`{.Agda} from the context outside the quantifier may be moved under the existential, where it appears weakened as `b [ wk ]`{.Agda}. Uncurry the goal into an implication from `∃[ c ]`{.Agda}, eliminate the existential, and use that reindexing along `wk`{.Agda} commutes with implication.
<!--zh-->
**引理** (`frobenius`{.Agda}) [Frobenius 互反律]{.term-intro #frobenius-reciprocity}：来自量词外语境的合取项 `b`{.Agda} 可以移到存在量化之下，在那里它以弱化后的 `b [ wk ]`{.Agda} 出现。把目标改写成从 `∃[ c ]`{.Agda} 出发的蕴涵，消去存在，再用沿 `wk`{.Agda} 的重新索引与蕴涵交换。
<!--ja-->
**補題** (`frobenius`{.Agda}) [Frobenius 相互律]{.term-intro #frobenius-reciprocity}。量化子の外の文脈の連言肢 `b`{.Agda} は存在量化の下へ移せ、そこでは弱化した `b [ wk ]`{.Agda} として現れる。ゴールを `∃[ c ]`{.Agda} からの含意に書き直し、存在を除去し、`wk`{.Agda} に沿った再添字付けが含意と可換であることを使う。
<!--/-->

```agda
  frobenius : (b : Pred n) (c : Pred (suc n)) → b ∧ ∃[ c ] ≤ ∃[ b [ wk ] ∧ c ]
  frobenius b c = ≤-trans ∧-comm (uncurry≤ (∃-elim
    (subst (c ≤_) (sym ([]-⇒ b _ wk))
      (⇒-intro (≤-trans ∧-comm (∃-unit (b [ wk ] ∧ c)))))))
```

<!--en-->
**Lemma** (`¬¬-elim`{.Agda}) In a Boolean hyperdoctrine, double negation entails the predicate. Conjoin `¬ ¬ a`{.Agda} with excluded middle for `a`{.Agda} and distribute. In the branch with `a`{.Agda}, project to `a`{.Agda}. In the branch with `¬ a`{.Agda}, applying `¬ ¬ a`{.Agda} gives falsity, which entails `a`{.Agda}.
<!--zh-->
**引理** (`¬¬-elim`{.Agda}) 在布尔语境谓词预层中，双重否定蕴含原谓词。把 `¬ ¬ a`{.Agda} 与 `a`{.Agda} 的排中律作合取，再分配。在含 `a`{.Agda} 的分支中投影到 `a`{.Agda}；在含 `¬ a`{.Agda} 的分支中，应用 `¬ ¬ a`{.Agda} 得到假，而假蕴含 `a`{.Agda}。
<!--ja-->
**補題** (`¬¬-elim`{.Agda}) ブール的なハイパードクトリンでは、二重否定は元の述語を帰結する。`¬ ¬ a`{.Agda} と `a`{.Agda} の排中律との連言をとり、分配する。`a`{.Agda} を含む分岐では `a`{.Agda} へ射影する。`¬ a`{.Agda} を含む分岐では、`¬ ¬ a`{.Agda} を適用すると偽が得られ、偽は `a`{.Agda} を帰結する。
<!--/-->

```agda
  ¬¬-elim : isBoolean → (a : Pred n) → ¬ ¬ a ≤ a
  ¬¬-elim em a =
    ≤-trans (∧-intro ≤-refl (≤-trans ⊤-max (em a)))
      (≤-trans distrib (∨-elim ∧-snd (≤-trans ⇒-elim ⊥-min)))
```

<!--en-->
**Lemma** (`∀≡¬∃¬`{.Agda}) In a Boolean hyperdoctrine the universal quantifier is the dual of the existential: `∀[ a ]`{.Agda} equals `¬ ∃[ ¬ a ]`{.Agda}, so a predicate holds for every value of the bound variable exactly when no value refutes it.
<!--zh-->
**引理** (`∀≡¬∃¬`{.Agda}) 在布尔语境谓词预层中，全称量化是存在量化的对偶：`∀[ a ]`{.Agda} 等于 `¬ ∃[ ¬ a ]`{.Agda}，即谓词对约束变元的每个值都成立，恰好当没有值反驳它。
<!--ja-->
**補題** (`∀≡¬∃¬`{.Agda}) ブール的なハイパードクトリンでは、全称量化は存在量化の双対である。`∀[ a ]`{.Agda} は `¬ ∃[ ¬ a ]`{.Agda} に等しい。すなわち、述語が束縛変数のすべての値について成り立つのは、それを反駁する値がないときちょうどである。
<!--/-->

```agda
  ∀≡¬∃¬ : isBoolean → (a : Pred (suc n)) → ∀[ a ] ≡ ¬ ∃[ ¬ a ]
```

<!--en-->
**Proof** By antisymmetry. For `∀[ a ]`{.Agda} entailing `¬ ∃[ ¬ a ]`{.Agda}, introduce the implication, move `∀[ a ]`{.Agda} under the existential by Frobenius reciprocity, and refute `a ∧ ¬ a`{.Agda} below it.
<!--zh-->
**证明** 由反对称性。对 `∀[ a ]`{.Agda} 蕴含 `¬ ∃[ ¬ a ]`{.Agda} 这一方向，引入蕴涵，用 Frobenius 互反律把 `∀[ a ]`{.Agda} 移到存在之下，并在其下反驳 `a ∧ ¬ a`{.Agda}。
<!--ja-->
**証明** 反対称律による。`∀[ a ]`{.Agda} が `¬ ∃[ ¬ a ]`{.Agda} を帰結する向きでは、含意を導入し、Frobenius 相互律で `∀[ a ]`{.Agda} を存在の下へ移し、その下で `a ∧ ¬ a`{.Agda} を反駁する。
<!--/-->

```agda
  ∀≡¬∃¬ em a = ≤-antisym
    (⇒-intro (≤-trans (frobenius ∀[ a ] (¬ a))
      (∃-elim (subst ((∀[ a ] [ wk ] ∧ ¬ a) ≤_) (sym ([]-⊥ wk))
        (≤-trans (∧-mono (∀-counit a) ≤-refl) (≤-trans ∧-comm ⇒-elim))))))
```

<!--en-->
For the converse, introduce the universal; after weakening, `¬ ∃[ ¬ a ]`{.Agda} refutes `¬ a`{.Agda}, and `¬¬-elim`{.Agda} gives `a`{.Agda}. Thus the two predicates are equal.
<!--zh-->
对反方向，引入全称；弱化之后，`¬ ∃[ ¬ a ]`{.Agda} 反驳了 `¬ a`{.Agda}，再由 `¬¬-elim`{.Agda} 得到 `a`{.Agda}。因此两个谓词相等。
<!--ja-->
逆向きでは全称を導入する。弱化の後、`¬ ∃[ ¬ a ]`{.Agda} は `¬ a`{.Agda} を反駁し、`¬¬-elim`{.Agda} が `a`{.Agda} を与える。したがって二つの述語は等しい。
<!--/-->

```agda
    (∀-intro (≤-trans (≡→≤ ([]-⇒ ∃[ ¬ a ] ⊥ wk ∙ cong (∃[ ¬ a ] [ wk ] ⇒_) ([]-⊥ wk)))
      (≤-trans (⇒-intro (≤-trans (∧-mono ≤-refl (∃-unit (¬ a))) ⇒-elim)) (¬¬-elim em a))))
```

<!--en-->
## Morphisms and preservation

A map between two hyperdoctrines acts on predicates. If it commutes with reindexing and the connectives and sends atoms to atoms, it carries the interpretation of a quantifier-free formula to the interpretation of the same formula. Quantifiers are a different matter. Restrict a predicate on all assignments to the assignments whose values lie in some part of the carrier, for instance: this commutes with the connectives, but a witness for an existential need not lie in that part. A morphism is therefore not required to commute with the quantifiers. The theorem below asks for commutation only at the quantifiers that occur in the formula, and these obligations can be discharged for a whole class of formulas at once.

We first define morphisms and prove that they preserve every formula whose obligations are met. We then weaken the obligations at existential quantifiers to obtain preservation in one direction, and finally show that between Boolean hyperdoctrines one condition on existentials, the [Tarski–Vaught test]{.term-ref #tarski-vaught-test}, meets every obligation.

Obligations are often met by all formulas of one kind at once, so we name classes of formulas.

**Definition** (`FormulaClass`{.Agda}) For a type `K`{.Agda} of constant names and a level `ℓC`{.Agda}, a class of formulas `FormulaClass K ℓC`{.Agda} is a family of types over formulas of every [arity]{.term-intro #arity}; its elements are the reasons a formula belongs to the class.
<!--zh-->
## 态射与保持

两个语境谓词预层之间的映射作用在谓词上。若它与重新索引及联结词交换，并把原子送到原子，就把无量词公式的解释送到同一公式的解释。量词则不同。例如，把所有指派上的谓词限制到取值都落在载体某一部分中的指派上：这与联结词交换，但存在量化的见证不一定落在那一部分中。因此态射不要求与量化交换。下面的定理只在公式中出现的量词处要求交换，而这些义务可以对一整类公式一次性满足。

我们先定义态射，并证明它保持每个义务得到满足的公式；再在存在量词处放宽义务，得到单向的保持；最后证明，在布尔语境谓词预层之间，关于存在量化的一个条件，即[塔斯基-沃特判别准则]{.term-ref #tarski-vaught-test}，满足所有义务。

义务常常对某一种公式全体一次性得到满足，所以我们为公式类命名。

**定义** (`FormulaClass`{.Agda}) 给定常元名的类型 `K`{.Agda} 与等级 `ℓC`{.Agda}，公式类 `FormulaClass K ℓC`{.Agda} 是在各[元数]{.term-intro #arity}的公式上的类型族；它的元素是公式属于该类的理由。
<!--ja-->
## 射と保存

二つのハイパードクトリンの間の写像は述語に作用する。再添字付けと結合子に可換で原子を原子へ送るなら、量化子のない論理式の解釈を同じ論理式の解釈へ運ぶ。量化子は事情が異なる。たとえば、すべての割り当ての上の述語を、値が台のある部分に収まる割り当てに制限するとしよう。これは結合子と可換だが、存在量化の証人がその部分にあるとは限らない。そこで射には量化との可換性を要求しない。下の定理は論理式に現れる量化子でだけ可換性を求め、この義務は論理式のクラス全体について一度に果たせる。

まず射を定義し、義務が満たされたすべての論理式を射が保つことを証明する。次に存在量化子での義務を弱めて一方向の保存を得る。最後に、ブール的なハイパードクトリンの間では、存在についての一つの条件、すなわち[タルスキ-ヴォート判定法]{.term-ref #tarski-vaught-test}がすべての義務を果たすことを示す。

義務は、ある種類の論理式すべてについて一度に満たされることが多い。そこで論理式のクラスに名前を与える。

**定義** (`FormulaClass`{.Agda}) 定数名の型 `K`{.Agda} とレベル `ℓC`{.Agda} に対し、論理式のクラス `FormulaClass K ℓC`{.Agda} とは、各[アリティ]{.term-intro #arity}の論理式の上の型の族であり、その元は論理式がそのクラスに属する理由である。
<!--/-->

```agda
FormulaClass : Type ℓK → (ℓC : Level) → Type (ℓ-max ℓK (ℓ-suc ℓC))
FormulaClass K ℓC = {n : ℕ} → Formula K n → Type ℓC
```

<!--en-->
**Definition** (`Morphism`{.Agda}) For hyperdoctrines `H₁`{.Agda} and `H₂`{.Agda} with the same constant names `K`{.Agda}, a morphism `Morphism H₁ H₂`{.Agda} maps the predicates of `H₁`{.Agda} in each context to those of `H₂`{.Agda}. The two hyperdoctrines are opened under module names, so their operations are written `H₁._∧_`{.Agda} and `H₂._∧_`{.Agda}.
<!--zh-->
**定义** (`Morphism`{.Agda}) 给定常元名同为 `K`{.Agda} 的语境谓词预层 `H₁`{.Agda} 与 `H₂`{.Agda}，态射 `Morphism H₁ H₂`{.Agda} 把 `H₁`{.Agda} 在每个语境中的谓词映到 `H₂`{.Agda} 的谓词。两个语境谓词预层以模块名打开，所以它们的运算写作 `H₁._∧_`{.Agda} 与 `H₂._∧_`{.Agda}。
<!--ja-->
**定義** (`Morphism`{.Agda}) 定数名がともに `K`{.Agda} であるハイパードクトリン `H₁`{.Agda} と `H₂`{.Agda} に対し、射 `Morphism H₁ H₂`{.Agda} は各文脈で `H₁`{.Agda} の述語を `H₂`{.Agda} の述語へ写す。二つのハイパードクトリンはモジュール名のもとで開くので、その演算は `H₁._∧_`{.Agda} と `H₂._∧_`{.Agda} のように書く。
<!--/-->

```agda
record Morphism {K : Type ℓK} (H₁ : Hyperdoctrine K ℓP₁ ℓ≤₁) (H₂ : Hyperdoctrine K ℓP₂ ℓ≤₂)
  : Type (ℓ-max ℓK (ℓ-max ℓP₁ ℓP₂)) where
  private module H₁ = Hyperdoctrine H₁
  private module H₂ = Hyperdoctrine H₂
```

<!--en-->
The action `act`{.Agda} commutes with reindexing,
<!--zh-->
作用 `act`{.Agda} 与重新索引交换，
<!--ja-->
作用 `act`{.Agda} は再添字付けと可換であり、
<!--/-->

```agda
  field
    act     : H₁.Pred n → H₂.Pred n
    act-[]  : (a : H₁.Pred n) (σ : Subst n m) → act (a H₁.[ σ ]) ≡ act a H₂.[ σ ]
```

<!--en-->
with truth, falsity and the binary connectives,
<!--zh-->
与真、假及二元联结词交换，
<!--ja-->
真、偽、二項結合子と可換であり、
<!--/-->

```agda
    act-⊤   : act {n} H₁.⊤ ≡ H₂.⊤
    act-⊥   : act {n} H₁.⊥ ≡ H₂.⊥
    act-∧   : (a b : H₁.Pred n) → act (a H₁.∧ b) ≡ act a H₂.∧ act b
    act-∨   : (a b : H₁.Pred n) → act (a H₁.∨ b) ≡ act a H₂.∨ act b
    act-⇒   : (a b : H₁.Pred n) → act (a H₁.⇒ b) ≡ act a H₂.⇒ act b
```

<!--en-->
and sends the membership and equality predicates of `H₁`{.Agda} to those of `H₂`{.Agda}.
<!--zh-->
并把 `H₁`{.Agda} 的成员关系与相等谓词送到 `H₂`{.Agda} 的对应谓词。
<!--ja-->
`H₁`{.Agda} の所属と等号の述語を `H₂`{.Agda} のものへ送る。
<!--/-->

```agda
    act-∈   : act H₁.∈ ≡ H₂.∈
    act-≈   : act H₁.≈ ≡ H₂.≈
```

<!--en-->
**Lemma** (`act-atom`{.Agda}) A morphism carries an atom to the atom of the image of its binary predicate. An atom is a reindexing along `pair t u`{.Agda}, so this is `act-[]`{.Agda}.
<!--zh-->
**引理** (`act-atom`{.Agda}) 态射把原子送到其二元谓词之像的原子。原子是沿 `pair t u`{.Agda} 的重新索引，所以这就是 `act-[]`{.Agda}。
<!--ja-->
**補題** (`act-atom`{.Agda}) 射は原子を、その二項述語の像の原子へ運ぶ。原子は `pair t u`{.Agda} に沿った再添字付けなので、これは `act-[]`{.Agda} である。
<!--/-->

```agda
  act-atom : (r : H₁.Pred 2) (t u : Term K n) → act (H₁.atom r t u) ≡ H₂.atom (act r) t u
  act-atom r t u = act-[] r (pair t u)
```

<!--en-->
**Lemma** (`act-bound`{.Agda}) A morphism carries the guard of a bounded quantifier to the corresponding guard, by `act-atom`{.Agda} and `act-∈`{.Agda}.
<!--zh-->
**引理** (`act-bound`{.Agda}) 态射把有界量词的守卫送到相应的守卫，这由 `act-atom`{.Agda} 与 `act-∈`{.Agda} 得到。
<!--ja-->
**補題** (`act-bound`{.Agda}) 射は有界量化子のガードを対応するガードへ運ぶ。これは `act-atom`{.Agda} と `act-∈`{.Agda} から従う。
<!--/-->

```agda
  act-bound : (t : Term K n) → act (H₁.bound t) ≡ H₂.bound t
  act-bound t = act-atom H₁.∈ (var zero) (wkₜ t) ∙ cong (λ r → H₂.atom r (var zero) (wkₜ t)) act-∈
```

<!--en-->
Which equations does preserving a given formula need? The proof goes through the formula node by node, and only the quantifier nodes need more than the fields of a morphism.

**Definition** (`Obligation`{.Agda}) For a formula `φ`{.Agda}, the obligation `Obligation φ`{.Agda} collects, at each quantifier node of `φ`{.Agda}, the equation saying that the morphism commutes with that quantifier on the interpretation of the body.
<!--zh-->
保持一个给定的公式需要哪些等式？证明逐个结点地走过公式，只有量词结点需要态射的字段之外的东西。

**定义** (`Obligation`{.Agda}) 给定公式 `φ`{.Agda}，义务 `Obligation φ`{.Agda} 在 `φ`{.Agda} 的每个量词结点处收集一个等式，说态射在量词体的解释上与该量化交换。
<!--ja-->
与えられた論理式を保つには、どんな等式が要るだろうか。証明は論理式を節点ごとにたどり、射のフィールド以上のものが要るのは量化子の節点だけである。

**定義** (`Obligation`{.Agda}) 論理式 `φ`{.Agda} に対し、義務 `Obligation φ`{.Agda} は、`φ`{.Agda} の各量化子の節点で、本体の解釈において射がその量化と可換であることを述べる等式を集めたものである。
<!--/-->

```agda
  Obligation : Formula K n → Type ℓP₂
```

<!--en-->
Atoms impose nothing, and a connective imposes the obligations of its two parts.
<!--zh-->
原子不带来义务，联结词带来其两部分的义务。
<!--ja-->
原子は何も課さず、結合子はその二つの部分の義務を課す。
<!--/-->

```agda
  Obligation (t ∈̇ u)   = ⊤*
  Obligation (t ≐ u)   = ⊤*
  Obligation (φ ∧̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ∨̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ⇒̇ ψ)   = Obligation φ × Obligation ψ
```

<!--en-->
Falsity imposes nothing; a quantifier adds commutation with that quantifier.
<!--zh-->
假不带来义务；量词加上与该量化的交换。
<!--ja-->
偽は何も課さない。量化子は、その量化との可換性を加える。
<!--/-->

```agda
  Obligation ⊥̇         = ⊤*
  Obligation (∃̇ φ)     = Obligation φ × (act H₁.∃[ H₁.⟦ φ ⟧ ] ≡ H₂.∃[ act H₁.⟦ φ ⟧ ])
  Obligation (∀̇ φ)     = Obligation φ × (act H₁.∀[ H₁.⟦ φ ⟧ ] ≡ H₂.∀[ act H₁.⟦ φ ⟧ ])
```

<!--en-->
A bounded quantifier adds commutation on the guarded body.
<!--zh-->
有界量词加上在带守卫的公式体上的交换。
<!--ja-->
有界量化子は、ガード付きの本体での可換性を加える。
<!--/-->

```agda
  Obligation (∀̇∈ t φ)  = Obligation φ ×
    (act H₁.∀[ H₁.bound t H₁.⇒ H₁.⟦ φ ⟧ ] ≡ H₂.∀[ act (H₁.bound t H₁.⇒ H₁.⟦ φ ⟧) ])
  Obligation (∃̇∈ t φ)  = Obligation φ ×
    (act H₁.∃[ H₁.bound t H₁.∧ H₁.⟦ φ ⟧ ] ≡ H₂.∃[ act (H₁.bound t H₁.∧ H₁.⟦ φ ⟧) ])
```

<!--en-->
**Theorem** (`preserve`{.Agda}) A morphism preserves the interpretation of every formula whose obligation is met: given `φ`{.Agda} and a proof of `Obligation φ`{.Agda}, the morphism sends the interpretation of `φ`{.Agda} in `H₁`{.Agda} to its interpretation in `H₂`{.Agda}.
<!--zh-->
**定理** (`preserve`{.Agda}) 态射保持每个义务得到满足的公式的解释：给定 `φ`{.Agda} 与 `Obligation φ`{.Agda} 的证明，态射把 `φ`{.Agda} 在 `H₁`{.Agda} 中的解释送到它在 `H₂`{.Agda} 中的解释。
<!--ja-->
**定理** (`preserve`{.Agda}) 射は、義務が満たされたすべての論理式の解釈を保つ。`φ`{.Agda} と `Obligation φ`{.Agda} の証明が与えられれば、射は `H₁`{.Agda} での `φ`{.Agda} の解釈を `H₂`{.Agda} での解釈へ送る。
<!--/-->

```agda
  preserve : (φ : Formula K n) → Obligation φ → act H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
```

<!--en-->
In the figure, $\mathsf{Pred}_1$ and $\mathsf{Pred}_2$ are `H₁.Pred`{.Agda} and `H₂.Pred`{.Agda}, $[\![-]\!]_1$ and $[\![-]\!]_2$ are the interpretations `H₁.⟦_⟧`{.Agda} and `H₂.⟦_⟧`{.Agda}, and $\mathit{act}$ is the action of the morphism. The two routes from a formula `φ`{.Agda} agree when `φ`{.Agda} meets its obligation; for other formulas they may differ.
<!--zh-->
图中的 $\mathsf{Pred}_1$ 与 $\mathsf{Pred}_2$ 是 `H₁.Pred`{.Agda} 与 `H₂.Pred`{.Agda}，$[\![-]\!]_1$ 与 $[\![-]\!]_2$ 是解释 `H₁.⟦_⟧`{.Agda} 与 `H₂.⟦_⟧`{.Agda}，$\mathit{act}$ 是态射的作用。当公式 `φ`{.Agda} 满足其义务时，从它出发的两条路线一致；对其他公式，两者可能不同。
<!--ja-->
図中の $\mathsf{Pred}_1$ と $\mathsf{Pred}_2$ は `H₁.Pred`{.Agda} と `H₂.Pred`{.Agda}、$[\![-]\!]_1$ と $[\![-]\!]_2$ は解釈 `H₁.⟦_⟧`{.Agda} と `H₂.⟦_⟧`{.Agda} であり、$\mathit{act}$ は射の作用である。論理式 `φ`{.Agda} が義務を満たすとき、そこから出る二つの経路は一致する。他の論理式では異なることがある。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-preservation" aria-describedby="fig-preservation-caption">
<div class="diagram-framed type-comparison-panel">

$$\varphi : \mathsf{Formula}\;K\;n, \qquad o : \mathsf{Obligation}\;\varphi$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M135 50 H305"/>
<path class="diagram-map-tip" d="M296 45 L305 50 L296 55"/>
<path class="diagram-map-line" d="M358 76 V160"/>
<path class="diagram-map-tip" d="M353 151 L358 160 L363 151"/>
<path class="diagram-map-line" d="M90 74 L305 177"/>
<path class="diagram-map-tip" d="M293 179 L305 177 L298 167"/>
</svg>
<span class="factorization-label" style="left:14%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label factorization-truncated">$\mathsf{Pred}_1\;n$</span>
<span class="factorization-label factorization-target">$\mathsf{Pred}_2\;n$</span>
<span class="factorization-label factorization-top-map">$[\![-]\!]_1$</span>
<span class="factorization-label factorization-long-map">$[\![-]\!]_2$</span>
<span class="factorization-label" style="left:79%;top:52%">$\mathit{act}$</span>
</div>

$$\mathit{act}\,[\![\,\varphi\,]\!]_1 = [\![\,\varphi\,]\!]_2$$

</div>
<figcaption id="fig-preservation-caption">
<!--en-->
For a formula whose obligation is met, interpreting it in `H₁`{.Agda} and applying the morphism gives its interpretation in `H₂`{.Agda}
<!--zh-->
对义务得到满足的公式，先在 `H₁`{.Agda} 中解释再作用态射，得到的就是它在 `H₂`{.Agda} 中的解释
<!--ja-->
義務を満たす論理式では、`H₁`{.Agda} で解釈してから射を作用させると、`H₂`{.Agda} での解釈が得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Proof** By induction on `φ`{.Agda}. For an atom, `act-atom`{.Agda} moves the morphism onto the binary predicate, and `act-∈`{.Agda} or `act-≈`{.Agda} replaces its image by the predicate of `H₂`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。对原子，`act-atom`{.Agda} 把态射移到二元谓词上，再由 `act-∈`{.Agda} 或 `act-≈`{.Agda} 把其像换成 `H₂`{.Agda} 的谓词。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子については、`act-atom`{.Agda} が射を二項述語の上へ移し、`act-∈`{.Agda} または `act-≈`{.Agda} がその像を `H₂`{.Agda} の述語に置き換える。
<!--/-->

```agda
  preserve (t ∈̇ u) _ = act-atom H₁.∈ t u ∙ cong (λ r → H₂.atom r t u) act-∈
  preserve (t ≐ u) _ = act-atom H₁.≈ t u ∙ cong (λ r → H₂.atom r t u) act-≈
```

<!--en-->
For a connective, `act-∧`{.Agda}, `act-∨`{.Agda} or `act-⇒`{.Agda} moves the morphism onto the two parts, and the induction hypotheses finish. Falsity is `act-⊥`{.Agda}.
<!--zh-->
对联结词，`act-∧`{.Agda}、`act-∨`{.Agda} 或 `act-⇒`{.Agda} 把态射移到两个部分上，再由归纳假设完成。假就是 `act-⊥`{.Agda}。
<!--ja-->
結合子については、`act-∧`{.Agda}、`act-∨`{.Agda}、`act-⇒`{.Agda} のいずれかが射を二つの部分へ移し、帰納法の仮定が仕上げる。偽は `act-⊥`{.Agda} である。
<!--/-->

```agda
  preserve (φ ∧̇ ψ) (o , p) = act-∧ _ _ ∙ cong₂ H₂._∧_ (preserve φ o) (preserve ψ p)
  preserve (φ ∨̇ ψ) (o , p) = act-∨ _ _ ∙ cong₂ H₂._∨_ (preserve φ o) (preserve ψ p)
  preserve (φ ⇒̇ ψ) (o , p) = act-⇒ _ _ ∙ cong₂ H₂._⇒_ (preserve φ o) (preserve ψ p)
  preserve ⊥̇ _ = act-⊥
```

<!--en-->
For `∃̇ φ`{.Agda}, the second component of the obligation is the equation that moves the morphism under the quantifier, and the induction hypothesis for `φ`{.Agda} finishes. The universal quantifier is the same.
<!--zh-->
对 `∃̇ φ`{.Agda}，义务的第二个分量正是把态射移到量词之下的等式，再由 `φ`{.Agda} 的归纳假设完成。全称量词相同。
<!--ja-->
`∃̇ φ`{.Agda} については、義務の第二成分がちょうど射を量化子の下へ移す等式であり、`φ`{.Agda} についての帰納法の仮定が仕上げる。全称量化子も同じである。
<!--/-->

```agda
  preserve (∃̇ φ) (o , q) = q ∙ cong H₂.∃[_] (preserve φ o)
  preserve (∀̇ φ) (o , q) = q ∙ cong H₂.∀[_] (preserve φ o)
```

<!--en-->
For a bounded quantifier, the obligation moves the morphism under the quantifier. There it passes through the implication or conjunction, the guard is handled by `act-bound`{.Agda} and the body by the induction hypothesis. Thus the interpretation is preserved in every case.
<!--zh-->
对有界量词，义务把态射移到量词之下。在那里态射穿过蕴涵或合取，守卫由 `act-bound`{.Agda} 处理，量词体由归纳假设处理。因此在每种情形下解释都被保持。
<!--ja-->
有界量化子については、義務が射を量化子の下へ移す。そこで射は含意または連言を通り抜け、ガードは `act-bound`{.Agda} が、本体は帰納法の仮定が扱う。したがって、どの場合にも解釈は保たれる。
<!--/-->

```agda
  preserve (∀̇∈ t φ) (o , q) =
    q ∙ cong H₂.∀[_] (act-⇒ _ _ ∙ cong₂ H₂._⇒_ (act-bound t) (preserve φ o))
  preserve (∃̇∈ t φ) (o , q) =
    q ∙ cong H₂.∃[_] (act-∧ _ _ ∙ cong₂ H₂._∧_ (act-bound t) (preserve φ o))
```

<!--en-->
**Corollary** (`preservation`{.Agda}) If every member of a class of formulas meets its obligation, the morphism preserves the interpretation of every member.
<!--zh-->
**推论** (`preservation`{.Agda}) 若某公式类中的每个公式都满足其义务，态射就保持其中每个公式的解释。
<!--ja-->
**系** (`preservation`{.Agda}) 論理式のクラスのどの元も義務を満たすなら、射はそのクラスのどの元の解釈も保つ。
<!--/-->

```agda
  preservation : (C : FormulaClass K ℓC)
               → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
               → {φ : Formula K n} → C φ → act H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
  preservation C obl {φ = φ} c = preserve φ (obl c)
```

<!--en-->
### One-sided preservation

Some morphisms preserve a formula only in one direction: its interpretation in the target entails the image of its interpretation in the source. In the restriction example above, a witness found in the part of the carrier is also a witness in the whole carrier, but not conversely. The one-sided obligation therefore asks for an entailment at an existential quantifier, in place of an equation. Implication reverses entailment in its antecedent, so a one-sided bound on `φ`{.Agda} gives no bound on `φ ⇒̇ ψ`{.Agda}; at an implication, and at a universal quantifier, the one-sided obligation is the exact one.

**Definition** (`UpObligation`{.Agda}) For a formula `φ`{.Agda}, define its one-sided obligation `UpObligation φ`{.Agda} by recursion on `φ`{.Agda}.
<!--zh-->
### 单向保持

有些态射只在一个方向上保持公式：公式在目标中的解释，蕴含它在源中的解释经态射所得的像。在上面限制的例子中，在载体那一部分中找到的见证也是整个载体中的见证，反之则不然。因此单向义务在存在量词处要求一个蕴含，而不是等式。蕴涵在前件上颠倒蕴含关系，所以对 `φ`{.Agda} 的单向界不能给出对 `φ ⇒̇ ψ`{.Agda} 的界；在蕴涵处和全称量词处，单向义务就是精确义务。

**定义** (`UpObligation`{.Agda}) 给定公式 `φ`{.Agda}，对 `φ`{.Agda} 递归定义它的单向义务 `UpObligation φ`{.Agda}。
<!--ja-->
### 片側の保存

射によっては、論理式を一方向にしか保たない。目標での論理式の解釈が、源での解釈の射による像を帰結するという向きである。上の制限の例では、台のその部分で見つかった証人は台全体でも証人だが、逆は成り立たない。そこで片側の義務は、存在量化子で等式の代わりに含意を求める。含意は前件について含意関係の向きを逆にするので、`φ`{.Agda} についての片側の評価からは `φ ⇒̇ ψ`{.Agda} についての評価が得られない。含意と全称量化子では、片側の義務は正確な義務そのものである。

**定義** (`UpObligation`{.Agda}) 論理式 `φ`{.Agda} に対し、その片側の義務 `UpObligation φ`{.Agda} を `φ`{.Agda} についての再帰で定める。
<!--/-->

```agda
  UpObligation : Formula K n → Type (ℓ-max ℓP₂ ℓ≤₂)
```

<!--en-->
Atoms impose nothing; conjunction and disjunction impose the one-sided obligations of their parts.
<!--zh-->
原子不带来义务；合取与析取带来其各部分的单向义务。
<!--ja-->
原子は何も課さない。連言と選言は、その部分の片側の義務を課す。
<!--/-->

```agda
  UpObligation (t ∈̇ u)  = ⊤*
  UpObligation (t ≐ u)  = ⊤*
  UpObligation (φ ∧̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ∨̇ ψ)  = UpObligation φ × UpObligation ψ
```

<!--en-->
An implication imposes the exact obligation, lifted to the level of entailment; falsity imposes nothing.
<!--zh-->
蕴涵带来精确义务，并抬升到蕴含关系的等级；假不带来义务。
<!--ja-->
含意は正確な義務を課し、それは含意関係のレベルへ持ち上げられる。偽は何も課さない。
<!--/-->

```agda
  UpObligation (φ ⇒̇ ψ)  = Lift {j = ℓ≤₂} (Obligation (φ ⇒̇ ψ))
  UpObligation ⊥̇        = ⊤*
```

<!--en-->
An existential asks that the target's quantifier, applied to the image of the body, entail the image of the source's quantifier. Universal quantifiers impose the exact obligation.
<!--zh-->
存在量化要求：目标中的量化作用于量词体的像所得的谓词，蕴含源中量化的像。全称量化带来精确义务。
<!--ja-->
存在量化は、本体の像に目標の量化を施したものが、源の量化の像を帰結することを求める。全称量化は正確な義務を課す。
<!--/-->

```agda
  UpObligation (∃̇ φ)    = UpObligation φ × (H₂.∃[ act H₁.⟦ φ ⟧ ] H₂.≤ act H₁.∃[ H₁.⟦ φ ⟧ ])
  UpObligation (∀̇ φ)    = Lift {j = ℓ≤₂} (Obligation (∀̇ φ))
  UpObligation (∀̇∈ t φ) = Lift {j = ℓ≤₂} (Obligation (∀̇∈ t φ))
```

<!--en-->
A bounded existential asks the same on its guarded body.
<!--zh-->
有界存在量化在带守卫的公式体上提出同样的要求。
<!--ja-->
有界な存在量化は、ガード付きの本体で同じことを求める。
<!--/-->

```agda
  UpObligation (∃̇∈ t φ) = UpObligation φ ×
    (H₂.∃[ act (H₁.bound t H₁.∧ H₁.⟦ φ ⟧) ] H₂.≤ act H₁.∃[ H₁.bound t H₁.∧ H₁.⟦ φ ⟧ ])
```

<!--en-->
**Theorem** (`preserve-up`{.Agda}) If the one-sided obligation of `φ`{.Agda} is met, the interpretation of `φ`{.Agda} in `H₂`{.Agda} entails the image of its interpretation in `H₁`{.Agda}.
<!--zh-->
**定理** (`preserve-up`{.Agda}) 若 `φ`{.Agda} 的单向义务得到满足，`φ`{.Agda} 在 `H₂`{.Agda} 中的解释就蕴含它在 `H₁`{.Agda} 中的解释的像。
<!--ja-->
**定理** (`preserve-up`{.Agda}) `φ`{.Agda} の片側の義務が満たされれば、`H₂`{.Agda} での `φ`{.Agda} の解釈は、`H₁`{.Agda} での解釈の像を帰結する。
<!--/-->

```agda
  preserve-up : (φ : Formula K n) → UpObligation φ → H₂.⟦ φ ⟧ H₂.≤ act H₁.⟦ φ ⟧
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. Atoms are preserved exactly by `preserve`{.Agda}, so the entailment follows from the equation by `≡→≤`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。原子由 `preserve`{.Agda} 精确保持，所以蕴含由等式经 `≡→≤`{.Agda} 得到。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子は `preserve`{.Agda} によって正確に保たれるので、含意は等式から `≡→≤`{.Agda} で従う。
<!--/-->

```agda
  preserve-up (t ∈̇ u) _ = H₂.≡→≤ (sym (preserve (t ∈̇ u) tt*))
  preserve-up (t ≐ u) _ = H₂.≡→≤ (sym (preserve (t ≐ u) tt*))
```

<!--en-->
Conjunction and disjunction are monotone, so `∧-mono`{.Agda} and `∨-mono`{.Agda} combine the induction hypotheses, and `act-∧`{.Agda} or `act-∨`{.Agda} moves the morphism back outside.
<!--zh-->
合取与析取是单调的，所以 `∧-mono`{.Agda} 与 `∨-mono`{.Agda} 合并归纳假设，再由 `act-∧`{.Agda} 或 `act-∨`{.Agda} 把态射移回外面。
<!--ja-->
連言と選言は単調なので、`∧-mono`{.Agda} と `∨-mono`{.Agda} が帰納法の仮定を組み合わせ、`act-∧`{.Agda} または `act-∨`{.Agda} が射を外へ戻す。
<!--/-->

```agda
  preserve-up (φ ∧̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∧-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∧ _ _)))
  preserve-up (φ ∨̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∨-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∨ _ _)))
```

<!--en-->
An implication carries its exact obligation, so `preserve`{.Agda} gives an equation; falsity is `act-⊥`{.Agda}.
<!--zh-->
蕴涵带有精确义务，所以 `preserve`{.Agda} 给出等式；假就是 `act-⊥`{.Agda}。
<!--ja-->
含意は正確な義務をもつので、`preserve`{.Agda} が等式を与える。偽は `act-⊥`{.Agda} である。
<!--/-->

```agda
  preserve-up (φ ⇒̇ ψ) (lift o) = H₂.≡→≤ (sym (preserve (φ ⇒̇ ψ) o))
  preserve-up ⊥̇ _ = H₂.≡→≤ (sym act-⊥)
```

<!--en-->
For an existential, `∃-mono`{.Agda} applies the induction hypothesis under the target's quantifier, and the entailment in the obligation finishes. Universal quantifiers carry their exact obligations and are preserved exactly.
<!--zh-->
对存在量化，`∃-mono`{.Agda} 在目标的量化之下使用归纳假设，再由义务中的蕴含完成。全称量化带有精确义务，被精确保持。
<!--ja-->
存在量化については、`∃-mono`{.Agda} が目標の量化の下で帰納法の仮定を適用し、義務の中の含意が仕上げる。全称量化は正確な義務をもち、正確に保たれる。
<!--/-->

```agda
  preserve-up (∃̇ φ) (o , q) = H₂.≤-trans (H₂.∃-mono (preserve-up φ o)) q
  preserve-up (∀̇ φ) (lift o) = H₂.≡→≤ (sym (preserve (∀̇ φ) o))
  preserve-up (∀̇∈ t φ) (lift o) = H₂.≡→≤ (sym (preserve (∀̇∈ t φ) o))
```

<!--en-->
A bounded existential combines the guard, preserved exactly, with the body below the quantifier. Thus the entailment holds in every case.
<!--zh-->
有界存在量化把被精确保持的守卫与量化之下的公式体结合起来。因此在每种情形下蕴含都成立。
<!--ja-->
有界な存在量化は、正確に保たれるガードと量化の下の本体を組み合わせる。したがって、どの場合にも含意が成り立つ。
<!--/-->

```agda
  preserve-up (∃̇∈ t φ) (o , q) =
    H₂.≤-trans (H₂.∃-mono (H₂.≤-trans (H₂.∧-mono (H₂.≡→≤ (sym (act-bound t))) (preserve-up φ o))
                                       (H₂.≡→≤ (sym (act-∧ _ _))))) q
```

<!--en-->
**Lemma** (`exact→up`{.Agda}) The exact obligation implies the one-sided one.
<!--zh-->
**引理** (`exact→up`{.Agda}) 精确义务蕴涵单向义务。
<!--ja-->
**補題** (`exact→up`{.Agda}) 正確な義務は片側の義務を含意する。
<!--/-->

```agda
  exact→up : (φ : Formula K n) → Obligation φ → UpObligation φ
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. Atoms need nothing, conjunction and disjunction recurse, and an implication keeps its exact obligation under `lift`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。原子无需任何东西，合取与析取递归，蕴涵在 `lift`{.Agda} 之下保留其精确义务。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子には何も要らず、連言と選言は再帰し、含意は `lift`{.Agda} のもとで正確な義務を保つ。
<!--/-->

```agda
  exact→up (t ∈̇ u) _ = tt*
  exact→up (t ≐ u) _ = tt*
  exact→up (φ ∧̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ∨̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ⇒̇ ψ) o = lift o
```

<!--en-->
Falsity needs nothing, and universal quantifiers keep their exact obligations. At an existential, plain or bounded, recurse into the body and turn the reversed equation into an entailment by `≡→≤`{.Agda}.
<!--zh-->
假无需任何东西，全称量词保留其精确义务。在存在量词处，无论有界与否，都对量词体递归，并把反转后的等式由 `≡→≤`{.Agda} 变为蕴含。
<!--ja-->
偽には何も要らず、全称量化子は正確な義務を保つ。存在量化子では、有界かどうかによらず本体について再帰し、向きを逆にした等式を `≡→≤`{.Agda} で含意に変える。
<!--/-->

```agda
  exact→up ⊥̇ _ = tt*
  exact→up (∃̇ φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)
  exact→up (∀̇ φ) o = lift o
  exact→up (∀̇∈ t φ) o = lift o
  exact→up (∃̇∈ t φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)
```

<!--en-->
**Corollary** (`preservation-up`{.Agda}) If every member of a class of formulas meets its one-sided obligation, then for every member the interpretation in `H₂`{.Agda} entails the image of the interpretation in `H₁`{.Agda}.
<!--zh-->
**推论** (`preservation-up`{.Agda}) 若某公式类中的每个公式都满足其单向义务，则对其中每个公式，它在 `H₂`{.Agda} 中的解释都蕴含它在 `H₁`{.Agda} 中的解释的像。
<!--ja-->
**系** (`preservation-up`{.Agda}) 論理式のクラスのどの元も片側の義務を満たすなら、どの元についても、`H₂`{.Agda} での解釈は `H₁`{.Agda} での解釈の像を帰結する。
<!--/-->

```agda
  preservation-up : (C : FormulaClass K ℓC)
                  → ({n : ℕ} {φ : Formula K n} → C φ → UpObligation φ)
                  → {φ : Formula K n} → C φ → H₂.⟦ φ ⟧ H₂.≤ act H₁.⟦ φ ⟧
  preservation-up C obl {φ = φ} c = preserve-up φ (obl c)
```

<!--en-->
### Boolean hyperdoctrines and elementarity

In a Boolean hyperdoctrine the universal quantifier is the dual of the existential (`∀≡¬∃¬`{.Agda}). When both hyperdoctrines are Boolean, commutation with existential quantifiers therefore suffices.

**Lemma** (`∀-from-∃`{.Agda}) Between Boolean hyperdoctrines, commutation with `∃[ ¬ a ]`{.Agda} implies commutation with `∀[ a ]`{.Agda}.
<!--zh-->
### 布尔语境谓词预层与初等性

在布尔语境谓词预层中，全称量化是存在量化的对偶 (`∀≡¬∃¬`{.Agda})。因此当两个语境谓词预层都是布尔的，与存在量化交换就足够了。

**引理** (`∀-from-∃`{.Agda}) 在布尔语境谓词预层之间，与 `∃[ ¬ a ]`{.Agda} 交换蕴涵与 `∀[ a ]`{.Agda} 交换。
<!--ja-->
### ブール的なハイパードクトリンと初等性

ブール的なハイパードクトリンでは、全称量化は存在量化の双対である (`∀≡¬∃¬`{.Agda})。したがって二つのハイパードクトリンがどちらもブール的なら、存在量化との可換性で足りる。

**補題** (`∀-from-∃`{.Agda}) ブール的なハイパードクトリンの間では、`∃[ ¬ a ]`{.Agda} との可換性から `∀[ a ]`{.Agda} との可換性が従う。
<!--/-->

```agda
  ∀-from-∃ : H₁.isBoolean → H₂.isBoolean → (a : H₁.Pred (suc n))
           → act H₁.∃[ H₁.¬ a ] ≡ H₂.∃[ act (H₁.¬ a) ]
           → act H₁.∀[ a ] ≡ H₂.∀[ act a ]
```

<!--en-->
**Proof** Rewrite `∀[ a ]`{.Agda} as `¬ ∃[ ¬ a ]`{.Agda} in the source, move the morphism through the negation and the existential by the hypothesis, through the inner negation by `act-⇒`{.Agda} and `act-⊥`{.Agda}, and rewrite back in the target.
<!--zh-->
**证明** 在源中把 `∀[ a ]`{.Agda} 改写为 `¬ ∃[ ¬ a ]`{.Agda}，由假设把态射移过否定与存在，再由 `act-⇒`{.Agda} 与 `act-⊥`{.Agda} 移过内层否定，最后在目标中改写回去。
<!--ja-->
**証明** 源で `∀[ a ]`{.Agda} を `¬ ∃[ ¬ a ]`{.Agda} に書き換え、仮定によって射を否定と存在の内側へ移し、`act-⇒`{.Agda} と `act-⊥`{.Agda} で内側の否定を通し、目標で書き戻す。
<!--/-->

```agda
  ∀-from-∃ b₁ b₂ a q =
    cong act (H₁.∀≡¬∃¬ b₁ a)
    ∙ act-⇒ _ _ ∙ cong₂ H₂._⇒_ q act-⊥
    ∙ cong (λ x → H₂.¬ H₂.∃[ x ]) (act-⇒ a H₁.⊥ ∙ cong (act a H₂.⇒_) act-⊥)
    ∙ sym (H₂.∀≡¬∃¬ b₂ (act a))
```

<!--en-->
**Definition** (`TarskiVaught`{.Agda}) In model theory, the [Tarski–Vaught test]{.term-intro #tarski-vaught-test} reduces elementarity, the preservation of every formula, to a condition on existential formulas. For a morphism, the test says that it commutes with the existential quantifier on the interpretation of every formula.
<!--zh-->
**定义** (`TarskiVaught`{.Agda}) 在模型论中，[塔斯基-沃特判别准则]{.term-intro #tarski-vaught-test}把初等性，即每个公式都被保持，归结为关于存在公式的一个条件。对态射而言，这一准则说的是：它在每个公式的解释上都与存在量化交换。
<!--ja-->
**定義** (`TarskiVaught`{.Agda}) モデル理論では、[タルスキ-ヴォート判定法]{.term-intro #tarski-vaught-test}は初等性、すなわちすべての論理式が保たれることを、存在論理式についての条件に帰着させる。射に対しては、この判定法は、すべての論理式の解釈において射が存在量化と可換であることを述べる。
<!--/-->

```agda
  TarskiVaught : Type (ℓ-max ℓK ℓP₂)
  TarskiVaught = {n : ℕ} (ψ : Formula K (suc n)) → act H₁.∃[ H₁.⟦ ψ ⟧ ] ≡ H₂.∃[ act H₁.⟦ ψ ⟧ ]
```

<!--en-->
Between Boolean hyperdoctrines, the Tarski–Vaught test meets every obligation. The module `Elementary`{.Agda} fixes the proofs that both hyperdoctrines are Boolean and a proof of the test.
<!--zh-->
在布尔语境谓词预层之间，塔斯基-沃特判别准则满足所有义务。模块 `Elementary`{.Agda} 固定两个语境谓词预层都是布尔的证明，以及该判别准则的证明。
<!--ja-->
ブール的なハイパードクトリンの間では、タルスキ-ヴォート判定法がすべての義務を果たす。モジュール `Elementary`{.Agda} は、二つのハイパードクトリンがブール的であることの証明と、判定法の証明を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Elementary (b₁ : H₁.isBoolean) (b₂ : H₂.isBoolean) (tv : TarskiVaught) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The test speaks of formulas, while the guard of a bounded quantifier is a predicate. The formula `mem0 t`{.Agda} has the guard `bound t`{.Agda} as its interpretation, so a bounded quantifier can be presented to the test as an unbounded one over a guarded body.
<!--zh-->
判别准则谈论的是公式，而有界量词的守卫是谓词。公式 `mem0 t`{.Agda} 的解释正是守卫 `bound t`{.Agda}，所以有界量词可以写成对带守卫公式体的无界量词，交给判别准则处理。
<!--ja-->
判定法が語るのは論理式であるが、有界量化子のガードは述語である。論理式 `mem0 t`{.Agda} の解釈はちょうどガード `bound t`{.Agda} なので、有界量化子は、ガード付きの本体に対する非有界な量化子として判定法に渡せる。
<!--/-->

```agda
    private
      mem0 : (t : Term K n) → Formula K (suc n)
      mem0 t = var zero ∈̇ wkₜ t
```

<!--en-->
**Construction** (`obligation`{.Agda}) For every formula `φ`{.Agda}, construct a proof of `Obligation φ`{.Agda} by recursion on `φ`{.Agda}.
<!--zh-->
**构造** (`obligation`{.Agda}) 对每个公式 `φ`{.Agda}，对 `φ`{.Agda} 递归构造 `Obligation φ`{.Agda} 的证明。
<!--ja-->
**構成** (`obligation`{.Agda}) すべての論理式 `φ`{.Agda} に対し、`Obligation φ`{.Agda} の証明を `φ`{.Agda} についての再帰で構成する。
<!--/-->

```agda
    obligation : (φ : Formula K n) → Obligation φ
```

<!--en-->
Atoms need nothing, and connectives recurse.
<!--zh-->
原子无需任何东西，联结词递归。
<!--ja-->
原子には何も要らず、結合子は再帰する。
<!--/-->

```agda
    obligation (t ∈̇ u) = tt*
    obligation (t ≐ u) = tt*
    obligation (φ ∧̇ ψ) = obligation φ , obligation ψ
    obligation (φ ∨̇ ψ) = obligation φ , obligation ψ
    obligation (φ ⇒̇ ψ) = obligation φ , obligation ψ
```

<!--en-->
Falsity needs nothing. At an existential, the equation is the test itself. At a universal, the test applied to the negated body `φ ⇒̇ ⊥̇`{.Agda}, whose interpretation is `¬ ⟦ φ ⟧`{.Agda}, feeds `∀-from-∃`{.Agda}. Bounded quantifiers do the same with the guarded body.
<!--zh-->
假无需任何东西。在存在量词处，等式就是判别准则本身。在全称量词处，把判别准则用于否定后的公式体 `φ ⇒̇ ⊥̇`{.Agda}，其解释是 `¬ ⟦ φ ⟧`{.Agda}，再交给 `∀-from-∃`{.Agda}。有界量词对带守卫的公式体作同样的处理。
<!--ja-->
偽には何も要らない。存在量化子では、等式は判定法そのものである。全称量化子では、解釈が `¬ ⟦ φ ⟧`{.Agda} である否定した本体 `φ ⇒̇ ⊥̇`{.Agda} に判定法を適用し、それを `∀-from-∃`{.Agda} に渡す。有界量化子は、ガード付きの本体で同じことをする。
<!--/-->

```agda
    obligation ⊥̇ = tt*
    obligation (∃̇ φ) = obligation φ , tv φ
    obligation (∀̇ φ) = obligation φ , ∀-from-∃ b₁ b₂ _ (tv (φ ⇒̇ ⊥̇))
    obligation (∀̇∈ t φ) = obligation φ , ∀-from-∃ b₁ b₂ _ (tv ((mem0 t ⇒̇ φ) ⇒̇ ⊥̇))
    obligation (∃̇∈ t φ) = obligation φ , tv (mem0 t ∧̇ φ)
```

<!--en-->
**Theorem** (`elementary`{.Agda}) Between Boolean hyperdoctrines, a morphism that passes the Tarski–Vaught test preserves the interpretation of every formula.
<!--zh-->
**定理** (`elementary`{.Agda}) 在布尔语境谓词预层之间，通过塔斯基-沃特判别准则的态射保持每个公式的解释。
<!--ja-->
**定理** (`elementary`{.Agda}) ブール的なハイパードクトリンの間では、タルスキ-ヴォート判定法を満たす射はすべての論理式の解釈を保つ。
<!--/-->

```agda
    elementary : (φ : Formula K n) → act H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
    elementary φ = preserve φ (obligation φ)
```

</div>
</details>

<!--en-->
## Recap

Substitutions (`Subst`{.Agda}, `_⟨_⟩ₜ`{.Agda}, `_⟪_⟫`{.Agda}) move terms and formulas between contexts, and under a quantifier they are lifted (`⇑`{.Agda}). A truth-value object (`TruthValues`{.Agda}) lists what a set of truth values provides for one assignment of objects at a time. A hyperdoctrine (`Hyperdoctrine`{.Agda}) lists what predicates on whole contexts provide: a Heyting algebra in each context, reindexing along substitutions, and quantifiers that obey the rules of natural deduction and the Beck–Chevalley condition. Formulas are interpreted by `⟦_⟧`{.Agda}, and the substitution lemma (`sub-lemma`{.Agda}) turns substitution into reindexing; predicates that are interpretations of formulas are definable (`Definable`{.Agda}). A morphism (`Morphism`{.Agda}) need not commute with the quantifiers. It preserves the interpretation of every formula whose obligations at the quantifiers are met (`preserve`{.Agda}, `preservation`{.Agda}), preserves it in one direction under a weaker obligation at existentials (`preserve-up`{.Agda}, `preservation-up`{.Agda}), and, between Boolean hyperdoctrines, preserves every formula once it passes the Tarski–Vaught test (`elementary`{.Agda}). Thus interpretation needs exactly the operations of a hyperdoctrine, substitution becomes reindexing, and preservation reduces to commutation with the quantifiers. The next chapter defines [structures]{.term-ref #structure} for the language of set theory, builds the truth-value objects of the strong form and of the [stable reading]{.term-ref #stable-reading}, and obtains a hyperdoctrine from each structure.
<!--zh-->
## 小结

代入 (`Subst`{.Agda}、`_⟨_⟩ₜ`{.Agda}、`_⟪_⟫`{.Agda}) 在语境之间移动词项与公式，在量词之下则要提升 (`⇑`{.Agda})。真值对象 (`TruthValues`{.Agda}) 列出真值集合对变元的每一种对象指派所提供的东西。语境谓词预层 (`Hyperdoctrine`{.Agda}) 列出整个语境上的谓词所提供的东西：每个语境上的海廷代数、沿代入的重新索引，以及服从自然演绎规则与 Beck–Chevalley 条件的量化。公式由 `⟦_⟧`{.Agda} 解释，代入引理 (`sub-lemma`{.Agda}) 把代入变为重新索引；作为公式解释的谓词是可定义的 (`Definable`{.Agda})。态射 (`Morphism`{.Agda}) 不必与量化交换。它保持每个在量词处的义务得到满足的公式的解释 (`preserve`{.Agda}、`preservation`{.Agda})；在存在量词处较弱的义务下单向地保持它 (`preserve-up`{.Agda}、`preservation-up`{.Agda})；在布尔语境谓词预层之间，一旦通过塔斯基-沃特判别准则就保持每个公式 (`elementary`{.Agda})。因此，解释所需的恰好是语境谓词预层的运算，代入变为重新索引，保持归结为与量化交换。下一章为集合论语言定义[结构]{.term-ref #structure}，构造强形式与[稳定读法]{.term-ref #stable-reading}的真值对象，并由每个[结构]{.term-ref #structure}得到一个语境谓词预层。
<!--ja-->
## まとめ

代入 (`Subst`{.Agda}、`_⟨_⟩ₜ`{.Agda}、`_⟪_⟫`{.Agda}) は項と論理式を文脈の間で移し、量化子の下では持ち上げられる (`⇑`{.Agda})。真理値対象 (`TruthValues`{.Agda}) は、変数への対象の割り当て一つごとに真理値の集合が備えるものを並べる。ハイパードクトリン (`Hyperdoctrine`{.Agda}) は文脈全体の上の述語が備えるものを並べる。すなわち、各文脈のハイティング代数、代入に沿った再添字付け、自然演繹の規則と Beck–Chevalley 条件に従う量化である。論理式は `⟦_⟧`{.Agda} で解釈され、代入補題 (`sub-lemma`{.Agda}) が代入を再添字付けに変える。論理式の解釈である述語は定義可能である (`Definable`{.Agda})。射 (`Morphism`{.Agda}) は量化と可換である必要はない。射は、量化子での義務が満たされた論理式の解釈を保ち (`preserve`{.Agda}、`preservation`{.Agda})、存在量化子でのより弱い義務のもとで一方向に保ち (`preserve-up`{.Agda}、`preservation-up`{.Agda})、ブール的なハイパードクトリンの間ではタルスキ-ヴォート判定法を満たせばすべての論理式を保つ (`elementary`{.Agda})。したがって、解釈に必要なのはちょうどハイパードクトリンの演算であり、代入は再添字付けになり、保存は量化との可換性に帰着する。次章では、集合論の言語の[構造]{.term-ref #structure}を定義し、強い形と[安定な読み方]{.term-ref #stable-reading}の真理値対象を作り、それぞれの[構造]{.term-ref #structure}からハイパードクトリンを得る。
<!--/-->
