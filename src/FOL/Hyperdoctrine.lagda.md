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
open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->
The preceding chapter fixed which formulas can be written; it did not say what makes one true. The book needs more than one notion of truth: the propositions of the host, and the propositions of the logic built on sheaves. Rather than fix one, this chapter states what any notion of truth must provide for first-order formulas to be interpreted, and proves once, for all such notions, the facts about interpretation that the later chapters use. We introduce substitutions of terms for variables, define [truth-value objects]{.term-ref #truth-value-object} and [hyperdoctrines]{.term-intro #hyperdoctrine}, interpret formulas and prove the substitution lemma, and show that a map between hyperdoctrines preserves the interpretation of a formula as soon as it commutes with the quantifiers in it. The chapter answers three questions:

- What structure on truth values is needed to interpret connectives and quantifiers?
- How does substituting terms into a formula affect its interpretation?
- When does a translation between two notions of truth preserve the meaning of formulas?

The Prelude's names for the logical operations are hidden in this chapter, because the two interfaces below declare operations with the same names; outside them those operations are used with a module name in front.
<!--zh-->
上一章规定了哪些公式可以写出，却没有说明什么使公式为真。本书需要不止一种真的概念：宿主的命题，以及建立在层之上的逻辑中的命题。本章不固定其中某一种，而是陈述任何真的概念为解释一阶公式所必须提供的东西，并对所有这样的概念一次性证明后续章节要用到的解释性质。我们引入项对变元的代入，定义[真值对象]{.term-ref #truth-value-object}与[语境谓词预层]{.term-intro #hyperdoctrine}，解释公式并证明代入引理，再证明语境谓词预层之间的映射只要与公式中的量化交换，就保持该公式的解释。本章回答三个问题：

- 解释联结词与量化需要真值上的什么结构？
- 把项代入公式会怎样影响它的解释？
- 两种真的概念之间的翻译何时保持公式的含义？

本章隐藏了基础词汇中逻辑运算的名字，因为下面两个接口声明了同名的运算；在接口之外使用这些运算时，前面要加上模块名。
<!--ja-->
前章は書ける論理式を定めたが、何が論理式を真にするかは述べなかった。本書は真の概念を一つ以上必要とする。ホストの命題と、層の上に築いた論理の命題である。本章はどれか一つに固定せず、一階論理式を解釈するためにどの真の概念も備えるべきものを述べ、後の章で使う解釈の性質を、そのようなすべての概念について一度に証明する。項の変数への代入を導入し、[真理値対象]{.term-ref #truth-value-object}と[ハイパードクトリン]{.term-intro #hyperdoctrine}を定義し、論理式を解釈して代入補題を証明し、ハイパードクトリンの間の写像が、論理式に現れる量化と可換でありさえすればその論理式の解釈を保つことを示す。本章は三つの問いに答える。

- 結合子と量化を解釈するには、真理値にどんな構造が必要か。
- 論理式に項を代入すると、その解釈はどう変わるか。
- 二つの真の概念の間の翻訳は、いつ論理式の意味を保つか。

下の二つのインターフェースが同じ名前の演算を宣言するので、本章では基礎語彙の論理演算の名前を隠す。インターフェースの外でそれらの演算を使うときは、前にモジュール名を付ける。
<!--/-->

```agda
private variable
  ℓK ℓP₁ ℓ≤₁ ℓP₂ ℓ≤₂ ℓC : Level
  n m k : ℕ
```

<!--en-->
## [Substitutions]{.term-intro #substitution}

Tarski's semantics evaluates a formula in an environment, and a quantifier simply extends the environment. The predicates of a hyperdoctrine carry no environment, so terms enter them in another way: a formula with `n`{.Agda} free variables is moved into a context of `m`{.Agda} variables by assigning a term to each of its variables. The module below fixes the type `K`{.Agda} of constants.
<!--zh-->
## [代入]{.term-intro #substitution}

Tarski 语义在一个环境中对公式求值，量词只是扩展环境。语境谓词预层的谓词不带环境，所以项要以另一种方式进入谓词：把一个项指派给每个变元，含 `n`{.Agda} 个自由变元的公式就被移到含 `m`{.Agda} 个变元的语境中。下面的模块固定常元的类型 `K`{.Agda}。
<!--ja-->
## [代入]{.term-intro #substitution}

Tarski の意味論は環境の中で論理式を評価し、量化子は環境を拡張するだけである。ハイパードクトリンの述語は環境をもたないので、項は別の仕方で述語に入る。各変数に項を割り当てれば、自由変数を `n`{.Agda} 個もつ論理式は `m`{.Agda} 個の変数の文脈へ移される。次のモジュールは定数の型 `K`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓK} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Subst`{.Agda}) A substitution from `n`{.Agda} to `m`{.Agda} assigns a term with `m`{.Agda} variables to each of the `n`{.Agda} variables.
<!--zh-->
**定义** (`Subst`{.Agda}) 从 `n`{.Agda} 到 `m`{.Agda} 的代入给 `n`{.Agda} 个变元中的每一个指派一个含 `m`{.Agda} 个变元的项。
<!--ja-->
**定義** (`Subst`{.Agda}) `n`{.Agda} から `m`{.Agda} への代入は、`n`{.Agda} 個の変数のそれぞれに、変数を `m`{.Agda} 個もつ項を割り当てる。
<!--/-->

```agda
  Subst : ℕ → ℕ → Type ℓK
  Subst n m = Fin n → Term K m
```

<!--en-->
**Construction** (`_⟨_⟩ₜ`{.Agda}) Applying a substitution to a term leaves a constant unchanged and replaces a variable by its assigned term.
<!--zh-->
**构造** (`_⟨_⟩ₜ`{.Agda}) 把代入作用于项时，常元保持不变，变元换成指派给它的项。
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
**构造** (`_⨾_`{.Agda}) 代入按图示顺序复合：`σ ⨾ τ`{.Agda} 先指派 `σ`{.Agda} 的项，再对它们作用 `τ`{.Agda}。
<!--ja-->
**構成** (`_⨾_`{.Agda}) 代入は図式の順に合成する。`σ ⨾ τ`{.Agda} はまず `σ`{.Agda} の項を割り当て、それらに `τ`{.Agda} を適用する。
<!--/-->

```agda
  infixl 7 _⨾_
  _⨾_ : Subst n m → Subst m k → Subst n k
  (σ ⨾ τ) i = σ i ⟨ τ ⟩ₜ
```

<!--en-->
**Construction** (`wkₜ`{.Agda}) [Weakening]{.term-intro #weakening} moves a term into a context with one more variable without using the new one. Variables are de Bruijn indices, and the new variable is `zero`{.Agda}, so every existing variable is shifted by one.
<!--zh-->
**构造** (`wkₜ`{.Agda}) [弱化]{.term-intro #weakening}把项移到多一个变元的语境中，而不使用这个新变元。变元是 de Bruijn 索引，新变元是 `zero`{.Agda}，所以原有的每个变元都后移一位。
<!--ja-->
**構成** (`wkₜ`{.Agda}) [弱化]{.term-intro #weakening}は、新しい変数を使わずに、項を変数が一つ多い文脈へ移す。変数は de Bruijn 添字であり、新しい変数は `zero`{.Agda} なので、既存の変数はすべて一つずれる。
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
**Construction** (`⇑`{.Agda}) Under a binder a substitution must keep the bound variable `zero`{.Agda} and weaken the terms it assigns to the other variables.
<!--zh-->
**构造** (`⇑`{.Agda}) 在约束子之下，代入必须保留被约束的变元 `zero`{.Agda}，并弱化它指派给其他变元的项。
<!--ja-->
**構成** (`⇑`{.Agda}) 束縛子の下では、代入は束縛された変数 `zero`{.Agda} を保ち、他の変数に割り当てる項を弱化しなければならない。
<!--/-->

```agda
  ⇑ : Subst n m → Subst (suc n) (suc m)
  ⇑ σ zero = var zero
  ⇑ σ (suc i) = wkₜ (σ i)
```

<!--en-->
**Construction** (`pair`{.Agda}) Two terms form a substitution from a context of two variables; it plugs the terms into the two argument places of a binary predicate.
<!--zh-->
**构造** (`pair`{.Agda}) 两个项构成一个从两变元语境出发的代入；它把这两个项填入二元谓词的两个参数位置。
<!--ja-->
**構成** (`pair`{.Agda}) 二つの項は、変数が二つの文脈からの代入をなす。これは二項述語の二つの引数の位置に項を入れる。
<!--/-->

```agda
  pair : Term K n → Term K n → Subst 2 n
  pair t u zero = t
  pair t u (suc zero) = u
```

<!--en-->
**Lemma** (`wk-lift`{.Agda}) Weakening a term and then substituting under a binder agrees with substituting and then weakening. Both sides compute to the same term for a constant and for a variable.
<!--zh-->
**引理** (`wk-lift`{.Agda}) 先弱化项再在约束子之下代入，与先代入再弱化结果相同。对常元和变元，两边都计算为同一个项。
<!--ja-->
**補題** (`wk-lift`{.Agda}) 項を弱化してから束縛子の下で代入しても、代入してから弱化しても、結果は同じである。定数でも変数でも、両辺は同じ項に計算される。
<!--/-->

```agda
  wk-lift : (t : Term K n) (σ : Subst n m) → wkₜ t ⟨ ⇑ σ ⟩ₜ ≡ wkₜ (t ⟨ σ ⟩ₜ)
  wk-lift (con c) σ = refl
  wk-lift (var i) σ = refl
```

<!--en-->
**Lemma** (`pair-⨾`{.Agda}) Composing a pair with a substitution substitutes into both of its terms; the two substitutions agree at both variables by computation.
<!--zh-->
**引理** (`pair-⨾`{.Agda}) 把序对代入与另一代入复合，就是对它的两个项分别代入；两个代入在两个变元处按计算一致。
<!--ja-->
**補題** (`pair-⨾`{.Agda}) 対の代入を別の代入と合成することは、その二つの項にそれぞれ代入することである。二つの代入は、計算によって二つの変数で一致する。
<!--/-->

```agda
  pair-⨾ : (t u : Term K n) (σ : Subst n m) → pair t u ⨾ σ ≡ pair (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  pair-⨾ t u σ = funExt λ { zero → refl ; (suc zero) → refl }
```

<!--en-->
**Definition** (`_⟪_⟫`{.Agda}) Substitution into a formula proceeds by structure.
<!--zh-->
**定义** (`_⟪_⟫`{.Agda}) 对公式的代入按结构进行。
<!--ja-->
**定義** (`_⟪_⟫`{.Agda}) 論理式への代入は構造に沿って行う。
<!--/-->

```agda
  infixl 20 _⟪_⟫
  _⟪_⟫ : Formula K n → Subst n m → Formula K m
```

<!--en-->
In atomic formulas it substitutes into both terms.
<!--zh-->
在原子公式中，它对两个项分别代入。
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
Under a quantifier it continues with the lifted substitution `⇑ σ`{.Agda}; a bounding term is outside the binder and receives `σ`{.Agda} itself.
<!--zh-->
在量词之下，它以提升后的代入 `⇑ σ`{.Agda} 继续；界定项位于约束子之外，接受的是 `σ`{.Agda} 本身。
<!--ja-->
量化子の下では、持ち上げた代入 `⇑ σ`{.Agda} で続ける。範囲を限る項は束縛子の外にあるので、`σ`{.Agda} そのものを受け取る。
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

The simplest notion of truth gives each formula, in each environment, a truth value. A truth-value object collects what such a set of truth values must provide: each truth value has an underlying proposition, the connectives have their introduction and elimination rules, and there are quantifiers over the carrier `S`{.Agda} of a structure. Disjunction and existence are eliminated only into truth values, which is exactly what both the host propositions and those of the sheaf logic allow.

**Definition** (`TruthValues`{.Agda}) A truth-value object over a carrier `S`{.Agda} is a set `Ω`{.Agda} with the following data.
<!--zh-->
## [真值对象]{.term-intro #truth-value-object}

最简单的真的概念是在每个环境中给每个公式一个真值。真值对象汇集这样一个真值集合必须提供的东西：每个真值有底层命题，联结词有各自的引入与消去规则，并且有结构载体 `S`{.Agda} 上的量化。析取与存在只消去到真值中，这正是宿主命题与层逻辑中的命题都允许的。

**定义** (`TruthValues`{.Agda}) 载体 `S`{.Agda} 上的真值对象是一个带有以下资料的集合 `Ω`{.Agda}。
<!--ja-->
## [真理値対象]{.term-intro #truth-value-object}

最も単純な真の概念は、各環境で各論理式に真理値を与える。真理値対象は、そのような真理値の集合が備えるべきものをまとめる。各真理値には基礎命題があり、結合子にはそれぞれの導入則と除去則があり、構造の台 `S`{.Agda} の上の量化がある。選言と存在は真理値へのみ除去される。これはまさに、ホストの命題と層の論理の命題の両方が許すことである。

**定義** (`TruthValues`{.Agda}) 台 `S`{.Agda} の上の真理値対象とは、次のデータをもつ集合 `Ω`{.Agda} である。
<!--/-->

```agda
record TruthValues {ℓ ℓΩ} (S : Type ℓ) (Ω : Type ℓΩ) (ℓT : Level)
  : Type (ℓ-max (ℓ-max ℓ ℓΩ) (ℓ-suc ℓT)) where
```

<!--en-->
The operations take the precedences of the Prelude's connectives.
<!--zh-->
这些运算采用基础词汇中联结词的优先级。
<!--ja-->
これらの演算は、基礎語彙の結合子の優先順位をとる。
<!--/-->

```agda
  infixr 12 _∧_ _∨_
  infixr 10 _⇒_
  infix  13 ¬_
```

<!--en-->
The underlying proposition `⟨ a ⟩`{.Agda} of a truth value `a`{.Agda} is a proposition, and two truth values with equivalent underlying propositions are equal.
<!--zh-->
真值 `a`{.Agda} 的底层命题 `⟨ a ⟩`{.Agda} 是命题，底层命题等价的两个真值相等。
<!--ja-->
真理値 `a`{.Agda} の基礎命題 `⟨ a ⟩`{.Agda} は命題であり、基礎命題が同値な二つの真理値は等しい。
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
真は成り立ち、偽からは空型が導かれ、連言は二つの項がともに成り立つときちょうど成り立つ。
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
選言はどちらかの項から導入され、場合分けによって真理値へ除去される。含意は関数から導入され、適用によって除去される。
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
The host propositions form a truth-value object over any carrier, and so do the propositions of the sheaf logic; when propositions are resized, the latter form a classical one.

## Hyperdoctrines

A truth-value object interprets a formula in one environment at a time. Collecting these values over all environments gives a predicate on the contexts of `n`{.Agda} variables. A hyperdoctrine takes such predicates as primitive: for each context it has a [Heyting algebra]{.term-intro #heyting-algebra} of predicates, it moves predicates between contexts along substitutions, and it has quantifiers that remove the last variable of a context. In categorical terms it is a presheaf of Heyting algebras over contexts whose quantifiers are adjoint to reindexing; the notion is due to Lawvere, under the name hyperdoctrine. The presentation below states every operation as a rule of the logic.

**Definition** (`Hyperdoctrine`{.Agda}) A first-order hyperdoctrine for the constants `K`{.Agda} consists of the following data.
<!--zh-->
宿主命题在任意载体上构成真值对象，层逻辑中的命题亦然；当命题可以换级时，后者构成一个经典的真值对象。

## 语境谓词预层

真值对象一次在一个环境中解释公式。把所有环境上的这些值汇集起来，就得到含 `n`{.Agda} 个变元的语境上的谓词。语境谓词预层把这样的谓词当作原始概念：每个语境上有谓词构成的[海廷代数]{.term-intro #heyting-algebra}，谓词沿代入在语境之间移动，并且有去掉语境最后一个变元的量化。语境谓词预层是语境上的海廷代数的预层，量化是重新索引的伴随；这一概念由 Lawvere 提出，原名 hyperdoctrine。下面的表述把每个运算都写成逻辑规则。

**定义** (`Hyperdoctrine`{.Agda}) 常元为 `K`{.Agda} 的一阶语境谓词预层由以下资料构成。
<!--ja-->
ホストの命題は任意の台の上で真理値対象をなし、層の論理の命題も同様である。命題がリサイズできるとき、後者は古典的な真理値対象をなす。

## ハイパードクトリン

真理値対象は、一度に一つの環境で論理式を解釈する。これらの値をすべての環境にわたって集めると、変数を `n`{.Agda} 個もつ文脈上の述語が得られる。ハイパードクトリンはそのような述語を原始概念とする。各文脈に述語の[ハイティング代数]{.term-intro #heyting-algebra}があり、述語を代入に沿って文脈の間で移し、文脈の最後の変数を取り除く量化をもつ。圏論の言葉では、文脈の上のハイティング代数の前層であり、その量化は再添字付けの随伴である。この概念は Lawvere による。以下の提示では、各演算を論理の規則として述べる。

**定義** (`Hyperdoctrine`{.Agda}) 定数 `K`{.Agda} に対する一階ハイパードクトリンは、次のデータからなる。
<!--/-->

```agda
record Hyperdoctrine (K : Type ℓK) (ℓP ℓ≤ : Level) : Type (ℓ-max ℓK (ℓ-suc (ℓ-max ℓP ℓ≤))) where
```

<!--en-->
Entailment binds more loosely than the connectives, and reindexing more tightly.
<!--zh-->
蕴含关系 `_≤_`{.Agda} 的结合比联结词松，重新索引的结合比联结词紧。
<!--ja-->
含意関係 `_≤_`{.Agda} は結合子より弱く結合し、再添字付けは結合子より強く結合する。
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
真は最大の述語、偽は最小の述語である。連言は両方の項を帰結することで導入され、射影によって除去される。
<!--/-->

```agda
    ⊤-max    : {a : Pred n} → a ≤ ⊤
    ⊥-min    : {a : Pred n} → ⊥ ≤ a
    ∧-intro  : {a b c : Pred n} → c ≤ a → c ≤ b → c ≤ a ∧ b
    ∧-fst    : {a b : Pred n} → a ∧ b ≤ a
    ∧-snd    : {a b : Pred n} → a ∧ b ≤ b
```

<!--en-->
Disjunction is introduced by either disjunct and eliminated by cases. Implication is characterized by `c ∧ a ≤ b`{.Agda} exactly when `c ≤ a ⇒ b`{.Agda}; the two fields give the two directions, which makes each `Pred n`{.Agda} a Heyting algebra.
<!--zh-->
析取由任一析取项引入，按情形消去。蕴涵由「`c ∧ a ≤ b`{.Agda} 当且仅当 `c ≤ a ⇒ b`{.Agda}」刻画；两个字段给出两个方向，从而每个 `Pred n`{.Agda} 都是海廷代数。
<!--ja-->
選言はどちらかの項から導入され、場合分けによって除去される。含意は「`c ∧ a ≤ b`{.Agda} と `c ≤ a ⇒ b`{.Agda} が同値」によって特徴づけられる。二つのフィールドがその二つの向きを与え、各 `Pred n`{.Agda} はハイティング代数になる。
<!--/-->

```agda
    ∨-inl    : {a b : Pred n} → a ≤ a ∨ b
    ∨-inr    : {a b : Pred n} → b ≤ a ∨ b
    ∨-elim   : {a b c : Pred n} → a ≤ c → b ≤ c → a ∨ b ≤ c
    ⇒-intro  : {a b c : Pred n} → c ∧ a ≤ b → c ≤ a ⇒ b
    ⇒-elim   : {a b : Pred n} → (a ⇒ b) ∧ a ≤ b
```

<!--en-->
[Reindexing]{.term-intro #reindexing} `a [ σ ]`{.Agda} moves a predicate along a substitution `σ : Subst n m`{.Agda}; it is the semantic counterpart of substitution into a formula. It preserves entailment, the identity substitution and composition.
<!--zh-->
[重新索引]{.term-intro #reindexing} `a [ σ ]`{.Agda} 沿代入 `σ : Subst n m`{.Agda} 移动谓词；它是对公式代入在语义上的对应物。它保持蕴含关系、恒等代入与复合。
<!--ja-->
[再添字付け]{.term-intro #reindexing} `a [ σ ]`{.Agda} は代入 `σ : Subst n m`{.Agda} に沿って述語を移す。これは論理式への代入の意味論的な対応物である。再添字付けは含意関係、恒等代入、合成を保つ。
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
The [Beck–Chevalley condition]{.term-intro #beck-chevalley-condition} says that the quantifiers commute with reindexing: substituting into a quantified predicate is the same as substituting under the quantifier with the lifted substitution.
<!--zh-->
[Beck–Chevalley 条件]{.term-intro #beck-chevalley-condition}说量化与重新索引交换：对量化后的谓词代入，等于用提升后的代入在量词之下代入。
<!--ja-->
[Beck–Chevalley 条件]{.term-intro #beck-chevalley-condition}は、量化と再添字付けが可換であることを述べる。量化された述語への代入は、持ち上げた代入で量化子の下に代入することと同じである。
<!--/-->

```agda
    BC-∃      : (a : Pred (suc n)) (σ : Subst n m) → ∃[ a ] [ σ ] ≡ ∃[ a [ ⇑ σ ] ]
    BC-∀      : (a : Pred (suc n)) (σ : Subst n m) → ∀[ a ] [ σ ] ≡ ∀[ a [ ⇑ σ ] ]
```

<!--en-->
Finally, membership and equality are predicates on a context of two variables.
<!--zh-->
最后，成员关系与相等是两变元语境上的谓词。
<!--ja-->
最後に、所属関係と等号は、変数が二つの文脈上の述語である。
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
**Definition** (`isBoolean`{.Agda}) A hyperdoctrine is Boolean when every predicate satisfies excluded middle, so that each `Pred n`{.Agda} is a [Boolean algebra]{.term-intro #boolean-algebra}.
<!--zh-->
**定义** (`isBoolean`{.Agda}) 若每个谓词都满足排中律，就称语境谓词预层是布尔的，此时每个 `Pred n`{.Agda} 都是[布尔代数]{.term-intro #boolean-algebra}。
<!--ja-->
**定義** (`isBoolean`{.Agda}) すべての述語が排中律を満たすとき、ハイパードクトリンはブール的であるという。このとき各 `Pred n`{.Agda} は[ブール代数]{.term-intro #boolean-algebra}である。
<!--/-->

```agda
  isBoolean : Type (ℓ-max ℓP ℓ≤)
  isBoolean = {n : ℕ} (a : Pred n) → ⊤ ≤ a ∨ ¬ a
```

<!--en-->
**Fact** (`isPropIsBoolean`{.Agda}) Being Boolean is a proposition, since entailment is.
<!--zh-->
**事实** (`isPropIsBoolean`{.Agda}) 布尔性是命题，因为蕴含关系是命题。
<!--ja-->
**事実** (`isPropIsBoolean`{.Agda}) ブール的であることは命題である。含意関係が命題だからである。
<!--/-->

```agda
  isPropIsBoolean : isProp isBoolean
  isPropIsBoolean = isPropImplicitΠ λ _ → isPropΠ λ _ → isProp≤
    where open import Cubical.Foundations.HLevels using ( isPropImplicitΠ )
```

<!--en-->
### Interpretation of formulas

**Construction** (`atom`{.Agda}) An atomic formula `t ∈̇ u`{.Agda} or `t ≐ u`{.Agda} is interpreted by reindexing the binary predicate along the pair of its terms.
<!--zh-->
### 公式的解释

**构造** (`atom`{.Agda}) 原子公式 `t ∈̇ u`{.Agda} 或 `t ≐ u`{.Agda} 的解释，是把二元谓词沿它的两个项构成的序对重新索引。
<!--ja-->
### 論理式の解釈

**構成** (`atom`{.Agda}) 原子論理式 `t ∈̇ u`{.Agda} や `t ≐ u`{.Agda} は、二項述語をその二つの項の対に沿って再添字付けすることで解釈される。
<!--/-->

```agda
  atom : Pred 2 → Term K n → Term K n → Pred n
  atom r t u = r [ pair t u ]
```

<!--en-->
**Construction** (`bound`{.Agda}) The guard of a bounded quantifier over `t`{.Agda} says that the new variable `zero`{.Agda} is a member of the weakened term `t`{.Agda}.
<!--zh-->
**构造** (`bound`{.Agda}) 以 `t`{.Agda} 为界的有界量化，其守卫说新变元 `zero`{.Agda} 属于弱化后的项 `t`{.Agda}。
<!--ja-->
**構成** (`bound`{.Agda}) `t`{.Agda} で範囲を限った有界量化のガードは、新しい変数 `zero`{.Agda} が弱化した項 `t`{.Agda} に属することを述べる。
<!--/-->

```agda
  bound : Term K n → Pred (suc n)
  bound t = atom ∈ (var zero) (wkₜ t)
```

<!--en-->
**Definition** (`⟦_⟧`{.Agda}) The interpretation of a formula with `n`{.Agda} free variables is a predicate in `Pred n`{.Agda}, defined by structure.
<!--zh-->
**定义** (`⟦_⟧`{.Agda}) 含 `n`{.Agda} 个自由变元的公式的解释是 `Pred n`{.Agda} 中的一个谓词，按结构定义。
<!--ja-->
**定義** (`⟦_⟧`{.Agda}) 自由変数を `n`{.Agda} 個もつ論理式の解釈は `Pred n`{.Agda} の述語であり、構造に沿って定義される。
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
The connectives and falsity are interpreted by the operations of the fibre.
<!--zh-->
联结词与假由纤维中的运算解释。
<!--ja-->
結合子と偽は、ファイバーの演算によって解釈される。
<!--/-->

```agda
  ⟦ φ ∧̇ ψ ⟧    = ⟦ φ ⟧ ∧ ⟦ ψ ⟧
  ⟦ φ ∨̇ ψ ⟧    = ⟦ φ ⟧ ∨ ⟦ ψ ⟧
  ⟦ φ ⇒̇ ψ ⟧    = ⟦ φ ⟧ ⇒ ⟦ ψ ⟧
  ⟦ ⊥̇ ⟧        = ⊥
```

<!--en-->
The quantifiers are interpreted by the quantifiers of the hyperdoctrine; a bounded quantifier adds its guard by implication or conjunction.
<!--zh-->
量词由语境谓词预层的量化解释；有界量词通过蕴涵或合取加上它的守卫。
<!--ja-->
量化子はハイパードクトリンの量化によって解釈される。有界量化子は、含意または連言によってガードを加える。
<!--/-->

```agda
  ⟦ ∃̇ φ ⟧      = ∃[ ⟦ φ ⟧ ]
  ⟦ ∀̇ φ ⟧      = ∀[ ⟦ φ ⟧ ]
  ⟦ ∀̇∈ t φ ⟧   = ∀[ bound t ⇒ ⟦ φ ⟧ ]
  ⟦ ∃̇∈ t φ ⟧   = ∃[ bound t ∧ ⟦ φ ⟧ ]
```

<!--en-->
**Lemma** (`atom-sub`{.Agda}) Reindexing an atom substitutes into its terms: compose the two reindexings by `[]-comp`{.Agda}, then compute the composite substitution with `pair-⨾`{.Agda}.
<!--zh-->
**引理** (`atom-sub`{.Agda}) 对原子重新索引，就是对它的项代入：先用 `[]-comp`{.Agda} 合并两次重新索引，再用 `pair-⨾`{.Agda} 计算复合代入。
<!--ja-->
**補題** (`atom-sub`{.Agda}) 原子を再添字付けすることは、その項に代入することである。`[]-comp`{.Agda} で二つの再添字付けを合成し、`pair-⨾`{.Agda} で合成した代入を計算する。
<!--/-->

```agda
  atom-sub : (r : Pred 2) (t u : Term K n) (σ : Subst n m)
           → atom r t u [ σ ] ≡ atom r (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  atom-sub r t u σ = []-comp r (pair t u) σ ∙ cong (r [_]) (pair-⨾ t u σ)
```

<!--en-->
**Lemma** (`bound-lift`{.Agda}) Reindexing a guard along a lifted substitution substitutes into its bounding term, by `atom-sub`{.Agda} and `wk-lift`{.Agda}.
<!--zh-->
**引理** (`bound-lift`{.Agda}) 沿提升后的代入对守卫重新索引，就是对其界定项代入；这由 `atom-sub`{.Agda} 与 `wk-lift`{.Agda} 得到。
<!--ja-->
**補題** (`bound-lift`{.Agda}) 持ち上げた代入に沿ってガードを再添字付けすることは、範囲を限る項に代入することである。これは `atom-sub`{.Agda} と `wk-lift`{.Agda} から従う。
<!--/-->

```agda
  bound-lift : (t : Term K n) (σ : Subst n m) → bound t [ ⇑ σ ] ≡ bound (t ⟨ σ ⟩ₜ)
  bound-lift t σ = atom-sub ∈ (var zero) (wkₜ t) (⇑ σ)
                 ∙ cong (atom ∈ (var zero)) (wk-lift t σ)
```

<!--en-->
**Theorem** (`sub-lemma`{.Agda}) Interpretation turns substitution into reindexing: `⟦ φ ⟪ σ ⟫ ⟧`{.Agda} equals `⟦ φ ⟧ [ σ ]`{.Agda}.
<!--zh-->
**定理** (`sub-lemma`{.Agda}) 解释把代入变为重新索引：`⟦ φ ⟪ σ ⟫ ⟧`{.Agda} 等于 `⟦ φ ⟧ [ σ ]`{.Agda}。
<!--ja-->
**定理** (`sub-lemma`{.Agda}) 解釈は代入を再添字付けに変える。`⟦ φ ⟪ σ ⟫ ⟧`{.Agda} は `⟦ φ ⟧ [ σ ]`{.Agda} に等しい。
<!--/-->

```agda
  sub-lemma : (φ : Formula K n) (σ : Subst n m) → ⟦ φ ⟪ σ ⟫ ⟧ ≡ ⟦ φ ⟧ [ σ ]
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. For atoms the claim is `atom-sub`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。对原子公式，结论就是 `atom-sub`{.Agda}。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子論理式については、主張は `atom-sub`{.Agda} にほかならない。
<!--/-->

```agda
  sub-lemma (t ∈̇ u) σ = sym (atom-sub ∈ t u σ)
  sub-lemma (t ≐ u) σ = sym (atom-sub ≈ t u σ)
```

<!--en-->
For a connective, apply the induction hypotheses to both sides and the commutation of reindexing with the connective; falsity is preserved by `[]-⊥`{.Agda}.
<!--zh-->
对联结词，把归纳假设用于两边，再用重新索引与该联结词的交换律；假由 `[]-⊥`{.Agda} 保持。
<!--ja-->
結合子については、両辺に帰納法の仮定を適用し、再添字付けとその結合子の可換性を用いる。偽は `[]-⊥`{.Agda} によって保たれる。
<!--/-->

```agda
  sub-lemma (φ ∧̇ ψ) σ = cong₂ _∧_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∧ _ _ σ)
  sub-lemma (φ ∨̇ ψ) σ = cong₂ _∨_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∨ _ _ σ)
  sub-lemma (φ ⇒̇ ψ) σ = cong₂ _⇒_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-⇒ _ _ σ)
  sub-lemma ⊥̇ σ = sym ([]-⊥ σ)
```

<!--en-->
For a quantifier, apply the induction hypothesis with the lifted substitution under the quantifier, then move the reindexing outside by the Beck–Chevalley condition.
<!--zh-->
对量词，在量词之下以提升后的代入使用归纳假设，再由 Beck–Chevalley 条件把重新索引移到外面。
<!--ja-->
量化子については、量化子の下で持ち上げた代入に対して帰納法の仮定を用い、Beck–Chevalley 条件によって再添字付けを外へ移す。
<!--/-->

```agda
  sub-lemma (∃̇ φ) σ = cong ∃[_] (sub-lemma φ (⇑ σ)) ∙ sym (BC-∃ _ σ)
  sub-lemma (∀̇ φ) σ = cong ∀[_] (sub-lemma φ (⇑ σ)) ∙ sym (BC-∀ _ σ)
```

<!--en-->
A bounded quantifier combines the two previous cases with `bound-lift`{.Agda} for its guard. Thus the equation holds for every formula.
<!--zh-->
有界量词把前两种情形结合起来，并对其守卫使用 `bound-lift`{.Agda}。因此等式对每个公式都成立。
<!--ja-->
有界量化子は前の二つの場合を組み合わせ、ガードには `bound-lift`{.Agda} を用いる。したがって等式はすべての論理式について成り立つ。
<!--/-->

```agda
  sub-lemma (∀̇∈ t φ) σ =
    cong ∀[_] (cong₂ _⇒_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-⇒ _ _ (⇑ σ)))
    ∙ sym (BC-∀ _ σ)
```

<!--en-->
The bounded existential is the same argument with conjunction in place of implication.
<!--zh-->
有界存在量化的论证相同，只是用合取代替蕴涵。
<!--ja-->
有界な存在量化も、含意の代わりに連言を用いる同じ論証である。
<!--/-->

```agda
  sub-lemma (∃̇∈ t φ) σ =
    cong ∃[_] (cong₂ _∧_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-∧ _ _ (⇑ σ)))
    ∙ sym (BC-∃ _ σ)
```

<!--en-->
### Definable predicates

A predicate is definable when it is the interpretation of some formula. Recording the formula alongside the predicate lets later chapters build definable predicates from definable pieces and keep track of the defining formula.

**Definition** (`Definable`{.Agda}) A definability witness for `a : Pred n`{.Agda} is a formula whose interpretation is `a`{.Agda}.
<!--zh-->
### 可定义谓词

若一个谓词是某个公式的解释，它就是可定义的。把公式与谓词一起记录下来，后续章节就能由可定义的部件构造可定义谓词，并始终掌握定义它的公式。

**定义** (`Definable`{.Agda}) `a : Pred n`{.Agda} 的可定义性见证是一个解释为 `a`{.Agda} 的公式。
<!--ja-->
### 定義可能な述語

述語がある論理式の解釈であるとき、その述語は定義可能である。論理式を述語と一緒に記録しておけば、後の章で定義可能な部品から定義可能な述語を組み立て、定義する論理式を追跡できる。

**定義** (`Definable`{.Agda}) `a : Pred n`{.Agda} の定義可能性の証拠とは、解釈が `a`{.Agda} である論理式である。
<!--/-->

```agda
  Definable : Pred n → Type (ℓ-max ℓK ℓP)
  Definable {n} a = Σ[ φ ∶ Formula K n ] ⟦ φ ⟧ ≡ a
```

<!--en-->
Each constructor of formulas gives a combinator on definability witnesses. They are collected in the module `Def`{.Agda}.
<!--zh-->
公式的每个构造子都给出可定义性见证上的一个组合子。它们收在模块 `Def`{.Agda} 中。
<!--ja-->
論理式の各構成子は、定義可能性の証拠に対する組合せ子を与える。それらはモジュール `Def`{.Agda} にまとめる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Def where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`mem-at`{.Agda} `eq-at`{.Agda})

- `mem-at`{.Agda} An atom of membership is defined by `t ∈̇ u`{.Agda}, by definition of the interpretation.
- `eq-at`{.Agda} An atom of equality is defined by `t ≐ u`{.Agda}.
<!--zh-->
**构造** (`mem-at`{.Agda} `eq-at`{.Agda})

- `mem-at`{.Agda} 成员关系原子由 `t ∈̇ u`{.Agda} 定义，这由解释的定义直接得到。
- `eq-at`{.Agda} 相等原子由 `t ≐ u`{.Agda} 定义。
<!--ja-->
**構成** (`mem-at`{.Agda} `eq-at`{.Agda})

- `mem-at`{.Agda} 所属の原子は、解釈の定義によって `t ∈̇ u`{.Agda} で定義される。
- `eq-at`{.Agda} 等号の原子は `t ≐ u`{.Agda} で定義される。
<!--/-->

```agda
    mem-at : (t u : Term K n) → Definable (atom ∈ t u)
    mem-at t u = (t ∈̇ u) , refl
    eq-at : (t u : Term K n) → Definable (atom ≈ t u)
    eq-at t u = (t ≐ u) , refl
```

<!--en-->
**Construction** (`bottom`{.Agda} `and`{.Agda})

- `bottom`{.Agda} Falsity is defined by `⊥̇`{.Agda}.
- `and`{.Agda} A conjunction of definable predicates is defined by the conjunction of their formulas.
<!--zh-->
**构造** (`bottom`{.Agda} `and`{.Agda})

- `bottom`{.Agda} 假由 `⊥̇`{.Agda} 定义。
- `and`{.Agda} 可定义谓词的合取由它们公式的合取定义。
<!--ja-->
**構成** (`bottom`{.Agda} `and`{.Agda})

- `bottom`{.Agda} 偽は `⊥̇`{.Agda} で定義される。
- `and`{.Agda} 定義可能な述語の連言は、それらの論理式の連言で定義される。
<!--/-->

```agda
    bottom : Definable {n} ⊥
    bottom = ⊥̇ , refl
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
**Construction** (`reindex`{.Agda}) A reindexed definable predicate is defined by the substituted formula; this is where the substitution lemma is used.
<!--zh-->
**构造** (`reindex`{.Agda}) 重新索引后的可定义谓词由代入后的公式定义；代入引理就用在这里。
<!--ja-->
**構成** (`reindex`{.Agda}) 再添字付けした定義可能な述語は、代入した論理式で定義される。代入補題はここで使われる。
<!--/-->

```agda
    reindex : {a : Pred n} → Definable a → (σ : Subst n m) → Definable (a [ σ ])
    reindex (φ , e) σ = φ ⟪ σ ⟫ , sub-lemma φ σ ∙ cong (_[ σ ]) e
```

</div>
</details>

<!--en-->
### Algebra in the fibres

A few laws of the fibres follow from the fields and are used repeatedly.

**Lemma** (`∧-comm`{.Agda}) Conjunction is commutative up to entailment: pair the two projections in the other order.
<!--zh-->
### 纤维中的代数

纤维的若干规律可由字段推出，并会反复用到。

**引理** (`∧-comm`{.Agda}) 合取在蕴含关系下可交换：把两个投影按相反顺序配对。
<!--ja-->
### ファイバーの代数

ファイバーのいくつかの法則はフィールドから導かれ、繰り返し使われる。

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
**Lemma** (`≡→≤`{.Agda}) Equal predicates entail each other, by transporting reflexivity.
<!--zh-->
**引理** (`≡→≤`{.Agda}) 相等的谓词互相蕴含，只需搬运自反性。
<!--ja-->
**補題** (`≡→≤`{.Agda}) 等しい述語は互いに帰結し合う。反射律を輸送すればよい。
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
**Lemma** (`distrib`{.Agda}) Conjunction distributes over disjunction. Uncurry the goal into an implication from `a ∨ b`{.Agda}, and prove that implication by cases.
<!--zh-->
**引理** (`distrib`{.Agda}) 合取对析取分配。把目标改写成从 `a ∨ b`{.Agda} 出发的蕴涵，再按情形证明这个蕴涵。
<!--ja-->
**補題** (`distrib`{.Agda}) 連言は選言の上に分配する。ゴールを `a ∨ b`{.Agda} からの含意に書き直し、その含意を場合分けで証明する。
<!--/-->

```agda
  distrib : {a b c : Pred n} → c ∧ (a ∨ b) ≤ (c ∧ a) ∨ (c ∧ b)
  distrib = ≤-trans ∧-comm (uncurry≤ (∨-elim
    (⇒-intro (≤-trans ∧-comm ∨-inl)) (⇒-intro (≤-trans ∧-comm ∨-inr))))
```

<!--en-->
**Lemma** (`frobenius`{.Agda}) [Frobenius reciprocity]{.term-intro #frobenius-reciprocity}: a conjunct `b`{.Agda} that does not mention the bound variable may be moved under the existential quantifier. Uncurry the goal into an implication from `∃[ c ]`{.Agda}, eliminate the existential, and use that reindexing along `wk`{.Agda} commutes with implication.
<!--zh-->
**引理** (`frobenius`{.Agda}) [Frobenius 互反律]{.term-intro #frobenius-reciprocity}：不涉及被约束变元的合取项 `b`{.Agda} 可以移到存在量化之下。把目标改写成从 `∃[ c ]`{.Agda} 出发的蕴涵，消去存在，再用沿 `wk`{.Agda} 的重新索引与蕴涵交换。
<!--ja-->
**補題** (`frobenius`{.Agda}) [Frobenius 相互律]{.term-intro #frobenius-reciprocity}。束縛変数に言及しない連言の項 `b`{.Agda} は、存在量化の下へ移せる。ゴールを `∃[ c ]`{.Agda} からの含意に書き直し、存在を除去し、`wk`{.Agda} に沿った再添字付けが含意と可換であることを使う。
<!--/-->

```agda
  frobenius : (b : Pred n) (c : Pred (suc n)) → b ∧ ∃[ c ] ≤ ∃[ b [ wk ] ∧ c ]
  frobenius b c = ≤-trans ∧-comm (uncurry≤ (∃-elim
    (subst (c ≤_) (sym ([]-⇒ b _ wk))
      (⇒-intro (≤-trans ∧-comm (∃-unit (b [ wk ] ∧ c)))))))
```

<!--en-->
**Lemma** (`¬¬-elim`{.Agda}) In a Boolean hyperdoctrine, double negation entails the predicate. Conjoin excluded middle for `a`{.Agda}, distribute, and refute the branch `¬ a`{.Agda}.
<!--zh-->
**引理** (`¬¬-elim`{.Agda}) 在布尔语境谓词预层中，双重否定蕴含原谓词。合取上 `a`{.Agda} 的排中律，再分配，并反驳分支 `¬ a`{.Agda}。
<!--ja-->
**補題** (`¬¬-elim`{.Agda}) ブール的なハイパードクトリンでは、二重否定は元の述語を帰結する。`a`{.Agda} の排中律との連言をとり、分配して、分岐 `¬ a`{.Agda} を反駁する。
<!--/-->

```agda
  ¬¬-elim : isBoolean → (a : Pred n) → ¬ ¬ a ≤ a
  ¬¬-elim em a =
    ≤-trans (∧-intro ≤-refl (≤-trans ⊤-max (em a)))
      (≤-trans distrib (∨-elim ∧-snd (≤-trans ⇒-elim ⊥-min)))
```

<!--en-->
**Lemma** (`∀≡¬∃¬`{.Agda}) In a Boolean hyperdoctrine the universal quantifier is the dual of the existential.
<!--zh-->
**引理** (`∀≡¬∃¬`{.Agda}) 在布尔语境谓词预层中，全称量化是存在量化的对偶。
<!--ja-->
**補題** (`∀≡¬∃¬`{.Agda}) ブール的なハイパードクトリンでは、全称量化は存在量化の双対である。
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

A translation between two notions of truth acts on predicates. If it respects reindexing, the connectives and the atoms, it carries the interpretation of a quantifier-free formula to the interpretation of the same formula. Quantifiers are a different matter: a translation from truth in a substructure to truth in the whole structure, for instance, need not preserve existence. The theorem below therefore asks for commutation with the quantifiers only where they occur in the formula, and the obligation can be discharged for a whole class of formulas at once.

**Definition** (`FormulaClass`{.Agda}) A class of formulas is a family of types over formulas of every arity; its elements are the reasons a formula belongs to the class.
<!--zh-->
## 态射与保持

两种真的概念之间的翻译作用在谓词上。若它尊重重新索引、联结词与原子，就把无量词公式的解释送到同一公式的解释。量词则不同：例如，从子结构中的真到整个结构中的真的翻译，不必保持存在。因此下面的定理只在公式中出现量词之处要求与量化交换，而这些义务可以对一整类公式一次性满足。

**定义** (`FormulaClass`{.Agda}) 公式类是在各元数的公式上的类型族；它的元素是公式属于该类的理由。
<!--ja-->
## 射と保存

二つの真の概念の間の翻訳は述語に作用する。再添字付け、結合子、原子を尊重するなら、量化子のない論理式の解釈を同じ論理式の解釈へ運ぶ。量化子は事情が異なる。たとえば部分構造での真から構造全体での真への翻訳は、存在を保つとは限らない。そこで下の定理は、論理式に量化子が現れる箇所でだけ量化との可換性を求め、この義務は論理式のクラス全体について一度に果たせるようにする。

**定義** (`FormulaClass`{.Agda}) 論理式のクラスとは、各アリティの論理式の上の型の族であり、その元は論理式がそのクラスに属する理由である。
<!--/-->

```agda
FormulaClass : Type ℓK → (ℓC : Level) → Type (ℓ-max ℓK (ℓ-suc ℓC))
FormulaClass K ℓC = {n : ℕ} → Formula K n → Type ℓC
```

<!--en-->
**Definition** (`Morphism`{.Agda}) A morphism from `H₁`{.Agda} to `H₂`{.Agda} acts on predicates of each context. The two hyperdoctrines are opened under module names, so their operations are written `H₁._∧_`{.Agda} and `H₂._∧_`{.Agda}.
<!--zh-->
**定义** (`Morphism`{.Agda}) 从 `H₁`{.Agda} 到 `H₂`{.Agda} 的态射作用在每个语境的谓词上。两个语境谓词预层以模块名打开，所以它们的运算写作 `H₁._∧_`{.Agda} 与 `H₂._∧_`{.Agda}。
<!--ja-->
**定義** (`Morphism`{.Agda}) `H₁`{.Agda} から `H₂`{.Agda} への射は、各文脈の述語に作用する。二つのハイパードクトリンはモジュール名のもとで開くので、その演算は `H₁._∧_`{.Agda} と `H₂._∧_`{.Agda} のように書く。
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
and sends the atoms to the atoms.
<!--zh-->
并把原子送到原子。
<!--ja-->
原子を原子へ送る。
<!--/-->

```agda
    act-∈   : act H₁.∈ ≡ H₂.∈
    act-≈   : act H₁.≈ ≡ H₂.≈
```

<!--en-->
**Lemma** (`act-atom`{.Agda}) A morphism carries an atom to the atom of its image predicate, since atoms are reindexings.
<!--zh-->
**引理** (`act-atom`{.Agda}) 态射把原子送到其像谓词的原子，因为原子就是重新索引。
<!--ja-->
**補題** (`act-atom`{.Agda}) 原子は再添字付けなので、射は原子をその像の述語の原子へ運ぶ。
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
**Definition** (`Obligation`{.Agda}) The obligation of a formula collects, at each quantifier node, the equation saying that the morphism commutes with that quantifier on the interpretation of the body.
<!--zh-->
**定义** (`Obligation`{.Agda}) 公式的义务在每个量词结点处收集一个等式，说态射在公式体的解释上与该量化交换。
<!--ja-->
**定義** (`Obligation`{.Agda}) 論理式の義務は、各量化子の節点で、本体の解釈において射がその量化と可換であることを述べる等式を集めたものである。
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
**Theorem** (`preserve`{.Agda}) A morphism preserves the interpretation of every formula whose obligation is met.
<!--zh-->
**定理** (`preserve`{.Agda}) 态射保持每个义务得到满足的公式的解释。
<!--ja-->
**定理** (`preserve`{.Agda}) 射は、義務が満たされたすべての論理式の解釈を保つ。
<!--/-->

```agda
  preserve : (φ : Formula K n) → Obligation φ → act H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
```

<!--en-->
**Proof** By induction on the formula. For atoms, use `act-atom`{.Agda} and the preservation of the atomic predicate.
<!--zh-->
**证明** 对公式归纳。对原子，使用 `act-atom`{.Agda} 与原子谓词的保持。
<!--ja-->
**証明** 論理式についての帰納法による。原子については、`act-atom`{.Agda} と原子述語の保存を使う。
<!--/-->

```agda
  preserve (t ∈̇ u) _ = act-atom H₁.∈ t u ∙ cong (λ r → H₂.atom r t u) act-∈
  preserve (t ≐ u) _ = act-atom H₁.≈ t u ∙ cong (λ r → H₂.atom r t u) act-≈
```

<!--en-->
For a connective, the morphism commutes with it and the induction hypotheses apply to both parts; falsity is preserved directly.
<!--zh-->
对联结词，态射与之交换，归纳假设作用于两个部分；假直接被保持。
<!--ja-->
結合子については、射がそれと可換であり、帰納法の仮定が二つの部分に適用される。偽は直接保たれる。
<!--/-->

```agda
  preserve (φ ∧̇ ψ) (o , p) = act-∧ _ _ ∙ cong₂ H₂._∧_ (preserve φ o) (preserve ψ p)
  preserve (φ ∨̇ ψ) (o , p) = act-∨ _ _ ∙ cong₂ H₂._∨_ (preserve φ o) (preserve ψ p)
  preserve (φ ⇒̇ ψ) (o , p) = act-⇒ _ _ ∙ cong₂ H₂._⇒_ (preserve φ o) (preserve ψ p)
  preserve ⊥̇ _ = act-⊥
```

<!--en-->
For a quantifier, the obligation moves the morphism inside, and the induction hypothesis finishes.
<!--zh-->
对量词，义务把态射移到里面，再由归纳假设完成。
<!--ja-->
量化子については、義務が射を内側へ移し、帰納法の仮定が仕上げる。
<!--/-->

```agda
  preserve (∃̇ φ) (o , q) = q ∙ cong H₂.∃[_] (preserve φ o)
  preserve (∀̇ φ) (o , q) = q ∙ cong H₂.∀[_] (preserve φ o)
```

<!--en-->
For a bounded quantifier, the obligation moves the morphism inside, which then passes through the connective and the guard. Thus the interpretation is preserved in every case.
<!--zh-->
对有界量词，义务把态射移到里面，然后它穿过联结词与守卫。因此在每种情形下解释都被保持。
<!--ja-->
有界量化子については、義務が射を内側へ移し、射は結合子とガードを通り抜ける。したがって、どの場合にも解釈は保たれる。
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
**推论** (`preservation`{.Agda}) 若某公式类的每个成员都满足其义务，态射就保持每个成员的解释。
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
**Corollary** (`transfer`{.Agda}) Definability transfers along a morphism for formulas of such a class: the image of a predicate defined by `φ`{.Agda} is defined by the same `φ`{.Agda}.
<!--zh-->
**推论** (`transfer`{.Agda}) 对这样一类公式，可定义性沿态射转移：由 `φ`{.Agda} 定义的谓词，其像由同一个 `φ`{.Agda} 定义。
<!--ja-->
**系** (`transfer`{.Agda}) このようなクラスの論理式については、定義可能性は射に沿って移る。`φ`{.Agda} で定義される述語の像は、同じ `φ`{.Agda} で定義される。
<!--/-->

```agda
  transfer : (C : FormulaClass K ℓC) → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
           → {a : H₁.Pred n} → ((φ , _) : H₁.Definable a) → C φ → H₂.Definable (act a)
  transfer C obl (φ , e) c = φ , sym (preservation C obl c) ∙ cong act e
```

<!--en-->
### One-sided preservation

Some translations preserve formulas only in one direction: what holds in the target already holds after translation from the source. The one-sided obligation asks only for an entailment at the existential quantifiers, which occur in positive positions, and falls back to the exact obligation under implication and universal quantification.

**Definition** (`UpObligation`{.Agda}) The one-sided obligation of a formula.
<!--zh-->
### 单向保持

有些翻译只在一个方向上保持公式：在目标中成立的，从源翻译过来后已经成立。单向义务只在处于正位置的存在量化处要求一个蕴含，而在蕴涵与全称量化之下退回到精确义务。

**定义** (`UpObligation`{.Agda}) 公式的单向义务。
<!--ja-->
### 片側の保存

翻訳によっては、論理式を一方向にしか保たない。目標で成り立つことが、源から翻訳した後ですでに成り立つ、という向きである。片側の義務は、正の位置に現れる存在量化でだけ含意を求め、含意と全称量化の下では正確な義務に戻る。

**定義** (`UpObligation`{.Agda}) 論理式の片側の義務。
<!--/-->

```agda
  UpObligation : Formula K n → Type (ℓ-max ℓP₂ ℓ≤₂)
```

<!--en-->
Atoms and falsity impose nothing; conjunction and disjunction impose the one-sided obligations of their parts.
<!--zh-->
原子与假不带来义务；合取与析取带来其各部分的单向义务。
<!--ja-->
原子と偽は何も課さない。連言と選言は、その部分の片側の義務を課す。
<!--/-->

```agda
  UpObligation (t ∈̇ u)  = ⊤*
  UpObligation (t ≐ u)  = ⊤*
  UpObligation (φ ∧̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ∨̇ ψ)  = UpObligation φ × UpObligation ψ
```

<!--en-->
An implication falls back to the exact obligation, lifted to the level of entailment.
<!--zh-->
蕴涵退回到精确义务，并抬升到蕴含关系的层级。
<!--ja-->
含意は正確な義務に戻り、含意関係のレベルへ持ち上げられる。
<!--/-->

```agda
  UpObligation (φ ⇒̇ ψ)  = Lift {j = ℓ≤₂} (Obligation (φ ⇒̇ ψ))
  UpObligation ⊥̇        = ⊤*
```

<!--en-->
An existential asks that the target's quantifier entail the translated one; universal quantifiers fall back to the exact obligation.
<!--zh-->
存在量化要求目标中的量化蕴含翻译过来的量化；全称量化退回到精确义务。
<!--ja-->
存在量化は、目標の量化が翻訳された量化を帰結することを求める。全称量化は正確な義務に戻る。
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
**Theorem** (`preserve-up`{.Agda}) If the one-sided obligation is met, the interpretation in the target entails the translated interpretation.
<!--zh-->
**定理** (`preserve-up`{.Agda}) 若单向义务得到满足，目标中的解释就蕴含翻译过来的解释。
<!--ja-->
**定理** (`preserve-up`{.Agda}) 片側の義務が満たされれば、目標での解釈は翻訳された解釈を帰結する。
<!--/-->

```agda
  preserve-up : (φ : Formula K n) → UpObligation φ → H₂.⟦ φ ⟧ H₂.≤ act H₁.⟦ φ ⟧
```

<!--en-->
**Proof** By induction. Atoms are preserved exactly, so the entailment follows from the equation.
<!--zh-->
**证明** 归纳。原子被精确保持，所以蕴含由等式得到。
<!--ja-->
**証明** 帰納法による。原子は正確に保たれるので、含意は等式から従う。
<!--/-->

```agda
  preserve-up (t ∈̇ u) _ = H₂.≡→≤ (sym (preserve (t ∈̇ u) tt*))
  preserve-up (t ≐ u) _ = H₂.≡→≤ (sym (preserve (t ≐ u) tt*))
```

<!--en-->
Conjunction and disjunction are monotone, so the induction hypotheses combine.
<!--zh-->
合取与析取是单调的，所以归纳假设可以合并。
<!--ja-->
連言と選言は単調なので、帰納法の仮定を組み合わせられる。
<!--/-->

```agda
  preserve-up (φ ∧̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∧-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∧ _ _)))
  preserve-up (φ ∨̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∨-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∨ _ _)))
```

<!--en-->
Implication and falsity are preserved exactly.
<!--zh-->
蕴涵与假被精确保持。
<!--ja-->
含意と偽は正確に保たれる。
<!--/-->

```agda
  preserve-up (φ ⇒̇ ψ) (lift o) = H₂.≡→≤ (sym (preserve (φ ⇒̇ ψ) o))
  preserve-up ⊥̇ _ = H₂.≡→≤ (sym act-⊥)
```

<!--en-->
For an existential, monotonicity of the target's quantifier applies the induction hypothesis under it, and the obligation finishes. Universal quantifiers are preserved exactly.
<!--zh-->
对存在量化，借助目标中量化的单调性在其下使用归纳假设，再由义务完成。全称量化被精确保持。
<!--ja-->
存在量化については、目標の量化の単調性によってその下で帰納法の仮定を適用し、義務が仕上げる。全称量化は正確に保たれる。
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
**Proof** By induction; positive positions recurse, and each existential equation gives an entailment by `≡→≤`{.Agda}.
<!--zh-->
**证明** 归纳；正位置上递归，每个存在等式由 `≡→≤`{.Agda} 给出蕴含。
<!--ja-->
**証明** 帰納法による。正の位置では再帰し、存在の各等式は `≡→≤`{.Agda} によって含意を与える。
<!--/-->

```agda
  exact→up (t ∈̇ u) _ = tt*
  exact→up (t ≐ u) _ = tt*
  exact→up (φ ∧̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ∨̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ⇒̇ ψ) o = lift o
```

<!--en-->
The remaining positions keep the exact obligation.
<!--zh-->
其余位置保留精确义务。
<!--ja-->
残りの位置は正確な義務を保つ。
<!--/-->

```agda
  exact→up ⊥̇ _ = tt*
  exact→up (∃̇ φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)
  exact→up (∀̇ φ) o = lift o
  exact→up (∀̇∈ t φ) o = lift o
  exact→up (∃̇∈ t φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)
```

<!--en-->
**Corollary** (`preservation-up`{.Agda}) If every member of a class meets its one-sided obligation, the target entails the translated interpretation of every member.
<!--zh-->
**推论** (`preservation-up`{.Agda}) 若某类的每个成员都满足其单向义务，目标就蕴含每个成员被翻译过来的解释。
<!--ja-->
**系** (`preservation-up`{.Agda}) クラスのどの元も片側の義務を満たすなら、目標はどの元についても翻訳された解釈を帰結する。
<!--/-->

```agda
  preservation-up : (C : FormulaClass K ℓC)
                  → ({n : ℕ} {φ : Formula K n} → C φ → UpObligation φ)
                  → {φ : Formula K n} → C φ → H₂.⟦ φ ⟧ H₂.≤ act H₁.⟦ φ ⟧
  preservation-up C obl {φ = φ} c = preserve-up φ (obl c)
```

<!--en-->
### Boolean fibres and elementarity

When both hyperdoctrines are Boolean, the universal quantifier is the dual of the existential, so commutation with existential quantifiers suffices.

**Lemma** (`∀-from-∃`{.Agda}) Between Boolean hyperdoctrines, commutation with `∃[ ¬ a ]`{.Agda} implies commutation with `∀[ a ]`{.Agda}.
<!--zh-->
### 布尔纤维与初等性

当两个语境谓词预层都是布尔的，全称量化是存在量化的对偶，所以与存在量化交换就足够了。

**引理** (`∀-from-∃`{.Agda}) 在布尔语境谓词预层之间，与 `∃[ ¬ a ]`{.Agda} 交换蕴涵与 `∀[ a ]`{.Agda} 交换。
<!--ja-->
### ブール的なファイバーと初等性

二つのハイパードクトリンがどちらもブール的なら、全称量化は存在量化の双対なので、存在量化との可換性で足りる。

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
**Definition** (`TarskiVaught`{.Agda}) The [Tarski–Vaught test]{.term-intro #tarski-vaught-test} for a morphism: it commutes with the existential quantifier on the interpretation of every formula.
<!--zh-->
**定义** (`TarskiVaught`{.Agda}) 态射的[塔斯基-沃特判别准则]{.term-intro #tarski-vaught-test}：它在每个公式的解释上都与存在量化交换。
<!--ja-->
**定義** (`TarskiVaught`{.Agda}) 射に対する[タルスキ-ヴォート判定法]{.term-intro #tarski-vaught-test}。すべての論理式の解釈において、射が存在量化と可換であることである。
<!--/-->

```agda
  TarskiVaught : Type (ℓ-max ℓK ℓP₂)
  TarskiVaught = {n : ℕ} (ψ : Formula K (suc n)) → act H₁.∃[ H₁.⟦ ψ ⟧ ] ≡ H₂.∃[ act H₁.⟦ ψ ⟧ ]
```

<!--en-->
Between Boolean hyperdoctrines, the Tarski–Vaught test discharges every obligation. The module below fixes the two Boolean proofs and the test.
<!--zh-->
在布尔语境谓词预层之间，塔斯基-沃特判别准则满足所有义务。下面的模块固定两个布尔性证明与该判别准则。
<!--ja-->
ブール的なハイパードクトリンの間では、タルスキ-ヴォート判定法がすべての義務を果たす。次のモジュールは、二つのブール性の証明と判定法を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Elementary (b₁ : H₁.isBoolean) (b₂ : H₂.isBoolean) (tv : TarskiVaught) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
A bounded quantifier is rewritten as an unbounded one over a guarded body, whose guard is the formula `mem0 t`{.Agda}.
<!--zh-->
有界量词被改写成对带守卫公式体的无界量词，其守卫是公式 `mem0 t`{.Agda}。
<!--ja-->
有界量化子は、ガード付きの本体に対する非有界な量化子に書き換えられる。そのガードは論理式 `mem0 t`{.Agda} である。
<!--/-->

```agda
    private
      mem0 : (t : Term K n) → Formula K (suc n)
      mem0 t = var zero ∈̇ wkₜ t
```

<!--en-->
**Construction** (`obligation`{.Agda}) The obligation of every formula.
<!--zh-->
**构造** (`obligation`{.Agda}) 每个公式的义务。
<!--ja-->
**構成** (`obligation`{.Agda}) すべての論理式の義務。
<!--/-->

```agda
    obligation : (φ : Formula K n) → Obligation φ
```

<!--en-->
Atoms and falsity need nothing, and connectives recurse.
<!--zh-->
原子与假无需任何东西，联结词递归。
<!--ja-->
原子と偽には何も要らず、結合子は再帰する。
<!--/-->

```agda
    obligation (t ∈̇ u) = tt*
    obligation (t ≐ u) = tt*
    obligation (φ ∧̇ ψ) = obligation φ , obligation ψ
    obligation (φ ∨̇ ψ) = obligation φ , obligation ψ
    obligation (φ ⇒̇ ψ) = obligation φ , obligation ψ
```

<!--en-->
An existential is the test itself; a universal uses the test at the negated body and `∀-from-∃`{.Agda}; bounded quantifiers do the same with the guard.
<!--zh-->
存在量化就是判别准则本身；全称量化在否定后的公式体上使用判别准则与 `∀-from-∃`{.Agda}；有界量词带着守卫作同样的处理。
<!--ja-->
存在量化は判定法そのものである。全称量化は否定した本体で判定法と `∀-from-∃`{.Agda} を使う。有界量化子はガード付きで同じことをする。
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

Substitutions (`Subst`{.Agda}, `_⟪_⟫`{.Agda}) move formulas between contexts. A truth-value object (`TruthValues`{.Agda}) lists what a set of truth values provides, and a hyperdoctrine (`Hyperdoctrine`{.Agda}) lists what predicates over contexts provide: Heyting algebras, reindexing along substitutions, and quantifiers that obey natural deduction and the Beck–Chevalley condition. Formulas are interpreted by `⟦_⟧`{.Agda}, and the substitution lemma (`sub-lemma`{.Agda}) turns substitution into reindexing. A morphism (`Morphism`{.Agda}) preserves the interpretation of a formula when it commutes with the quantifiers that occur in it (`preserve`{.Agda}, `preservation`{.Agda}), preserves it in one direction under a weaker obligation (`preserve-up`{.Agda}), and preserves every formula between Boolean hyperdoctrines once it passes the Tarski–Vaught test (`elementary`{.Agda}). Thus the structure needed for interpretation is that of a hyperdoctrine, substitution is reindexing, and preservation reduces to commutation with quantifiers. The next chapter equips set-theoretic structures with truth values and obtains a hyperdoctrine from each.
<!--zh-->
## 小结

代入 (`Subst`{.Agda}、`_⟪_⟫`{.Agda}) 在语境之间移动公式。真值对象 (`TruthValues`{.Agda}) 列出真值集合所提供的东西，语境谓词预层 (`Hyperdoctrine`{.Agda}) 列出语境上的谓词所提供的东西：海廷代数、沿代入的重新索引，以及服从自然演绎与 Beck–Chevalley 条件的量化。公式由 `⟦_⟧`{.Agda} 解释，代入引理 (`sub-lemma`{.Agda}) 把代入变为重新索引。态射 (`Morphism`{.Agda}) 只要与公式中出现的量化交换，就保持该公式的解释 (`preserve`{.Agda}、`preservation`{.Agda})；在较弱的义务下单向地保持它 (`preserve-up`{.Agda})；在布尔语境谓词预层之间，一旦通过塔斯基-沃特判别准则就保持每个公式 (`elementary`{.Agda})。因此，解释所需的结构就是语境谓词预层的结构，代入就是重新索引，保持归结为与量化交换。下一章为集合论结构配上真值，并由每个结构得到一个语境谓词预层。
<!--ja-->
## まとめ

代入 (`Subst`{.Agda}、`_⟪_⟫`{.Agda}) は論理式を文脈の間で移す。真理値対象 (`TruthValues`{.Agda}) は真理値の集合が備えるものを並べ、ハイパードクトリン (`Hyperdoctrine`{.Agda}) は文脈上の述語が備えるものを並べる。すなわち、ハイティング代数、代入に沿った再添字付け、自然演繹と Beck–Chevalley 条件に従う量化である。論理式は `⟦_⟧`{.Agda} で解釈され、代入補題 (`sub-lemma`{.Agda}) が代入を再添字付けに変える。射 (`Morphism`{.Agda}) は、論理式に現れる量化と可換であればその解釈を保ち (`preserve`{.Agda}、`preservation`{.Agda})、より弱い義務のもとで一方向に保ち (`preserve-up`{.Agda})、ブール的なハイパードクトリンの間ではタルスキ-ヴォート判定法を満たせばすべての論理式を保つ (`elementary`{.Agda})。したがって、解釈に必要な構造はハイパードクトリンの構造であり、代入は再添字付けであり、保存は量化との可換性に帰着する。次章では、集合論的構造に真理値を備え、それぞれからハイパードクトリンを得る。
<!--/-->
