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
固定结构 `𝒮 : ZFStructure ℓ Ω`{.Agda}，它的关系取值于类型 `Ω`{.Agda}；再在其载体上固定[真值对象]{.term-ref #truth-value-object} `𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT`{.Agda}。以载体元素为讨论对象，以结构的两个关系解释相等和成员关系，以 `𝒯`{.Agda} 提供组合真值的联结词与量词。
<!--ja-->
構造 `𝒮 : ZFStructure ℓ Ω`{.Agda} を固定する。その関係は型 `Ω`{.Agda} に値をとる。さらに、その台の上の[真理値対象]{.term-ref #truth-value-object} `𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT`{.Agda} を固定する。台の要素を議論の対象とし、二つの関係で等号と所属を解釈し、`𝒯`{.Agda} が真理値を組み合わせる結合子と量化子を与える。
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
We now have both a language for writing claims and a structure in which to read them. This chapter connects the two: first we specify which objects the names and numbered positions refer to, then interpret each formula as a truth value about those objects. Giving a claim this meaning is different from deciding whether it holds, and the interpretation uses no excluded middle. We then check that it agrees with the interpretation in the semantic hyperdoctrine of the previous chapter.

Open the fixed structure to use its carrier `S`{.Agda} and relations `≈ˢ`{.Agda} and `∈ˢ`{.Agda} directly. The truth-value object is used under the name `T`{.Agda}, because its operations carry the plain names of the logical connectives. No set-theoretic axioms are assumed.
<!--zh-->
我们已经有了写出陈述的语言，也有了解释这些陈述所需的结构。本章把二者接起来：先指定名字和带编号的位置各自指向什么对象，再把每条公式解释成关于这些对象的真值。赋予陈述含义，与判定它是否成立，是不同的两步，这里的解释也不用排中律。随后我们验证，这一解释与上一章的语义语境谓词预层所给的解释一致。

打开已固定的结构，便可直接使用载体 `S`{.Agda}，以及关系 `≈ˢ`{.Agda} 和 `∈ˢ`{.Agda}。真值对象以名字 `T`{.Agda} 使用，因为它的运算使用逻辑联结词的普通名字。这里不假设任何集合论公理。
<!--ja-->
主張を書くための言語と、それを解釈するための構造がそろった。本章では両者を結び付ける。まず名前や番号付きの位置がどの対象を指すかを定め、次に各論理式を、それらの対象についての真理値として解釈する。主張に意味を与えることと、その主張が成り立つかを判定することは別であり、この解釈に排中律は使わない。その後、この解釈が前章の意味論的なハイパードクトリンによる解釈と一致することを確かめる。

固定した構造を開き、台 `S`{.Agda} と関係 `≈ˢ`{.Agda}、`∈ˢ`{.Agda} を直接使えるようにする。真理値対象は名前 `T`{.Agda} のもとで使う。その演算は論理結合子の印のない名前をもつからである。集合論の公理は仮定しない。
<!--/-->

```agda
open ZFStructure 𝒮
private module T = TruthValues 𝒯
```

<!--en-->
## Environments

A variable position tells us where to look for a value, but does not specify an object. An **[environment]{.term-intro #variable-environment}** supplies this information by assigning a carrier element to each available position in the context. For a context of length `n`{.Agda}, we record the assignment as a vector `γ : Vec S n`{.Agda}; its entry at position `i : Fin n`{.Agda} is the value of the corresponding variable.

For example, in the environment `a ∷ b ∷ []`{.Agda}, position `0` holds `a`{.Agda} and position `1` holds `b`{.Agda}. A formula may use just one of these positions, refer to the same position several times, or use neither. The environment therefore records the values available when interpreting the formula, rather than one value for each variable occurrence; its length agrees with the context length, not the number of occurrences.
<!--zh-->
## 环境

变元位置只告诉我们从哪里取值，并不指定具体的对象。为语境中的每个可用位置指定一个载体元素，就得到一个**[环境]{.term-intro #variable-environment}**。对于长度为 `n`{.Agda} 的语境，我们用向量 `γ : Vec S n`{.Agda} 记录这份赋值；其中位置 `i : Fin n`{.Agda} 处的分量，就是相应变元的取值。

例如，在环境 `a ∷ b ∷ []`{.Agda} 中，`0` 号位置存放 `a`{.Agda}，`1` 号位置存放 `b`{.Agda}。一条公式可以只使用其中一个位置，也可以多次引用同一个位置，或两个位置都不用。因此，环境记录的是解释公式时可用的取值，并不是为变元的每次出现各存一个值；它的长度与语境长度一致，而不是变元出现的次数。
<!--ja-->
## 環境

変数位置は値を取り出す場所を示すが、具体的な対象までは指定しない。文脈内で利用できる各位置に台の要素を割り当てたものを**[環境]{.term-intro #variable-environment}**という。長さ `n`{.Agda} の文脈に対しては、この割当をベクトル `γ : Vec S n`{.Agda} で表す。位置 `i : Fin n`{.Agda} の成分が、対応する変数の値である。

たとえば環境 `a ∷ b ∷ []`{.Agda} では、`0` 番の位置に `a`{.Agda}、`1` 番の位置に `b`{.Agda} が入る。論理式は一方の位置だけを使っても、同じ位置を何度参照しても、どちらも使わなくてもよい。環境が記録するのは論理式の解釈で参照できる値であり、変数の出現ごとに値を一つずつ並べるわけではない。その長さは文脈の長さと一致し、変数の出現回数とは異なる。
<!--/-->

<!--en-->
## Interpreting terms and formulas

Constant names need values too. A **[constant interpretation]{.term-intro #constant-interpretation}** is a function `ι : K → S`{.Agda}, assigning a carrier element to each name. Unlike variable values, these assignments remain fixed when a quantifier extends the environment. The submodule `At`{.Agda} fixes `K : Type ℓc`{.Agda} and `ι : K → S`{.Agda} for the definitions that follow.
<!--zh-->
## 解释词项与公式

常元名也需要指定取值。函数 `ι : K → S`{.Agda} 为每个名字指定一个载体元素，称为**[常元解释]{.term-intro #constant-interpretation}**。它与变元取值的区别在于：量词扩展环境时，常元的取值保持不变。子模块 `At`{.Agda} 固定 `K : Type ℓc`{.Agda} 和 `ι : K → S`{.Agda}，供下面的定义共同使用。
<!--ja-->
## 項と論理式の解釈

定数名にも値を与える必要がある。各名前に台の要素を割り当てる関数 `ι : K → S`{.Agda} を**[定数解釈]{.term-intro #constant-interpretation}**という。変数の値とは異なり、量化子によって環境が拡張されても、定数の値は変わらない。部分モジュール `At`{.Agda} で `K : Type ℓc`{.Agda} と `ι : K → S`{.Agda} を固定し、以下の定義で共通に使う。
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

**Definition** (`⟦_⟧`{.Agda}) Term evaluation assigns to `t : Term K n`{.Agda} and `γ : Vec S n`{.Agda} an element `⟦ t ⟧ γ : S`{.Agda}, read as the value of `t`{.Agda} under `γ`{.Agda}. A constant takes its value from `ι`{.Agda}; a variable takes its value from `γ`{.Agda}.
<!--zh-->
### [词项求值]{.term-intro #term-evaluation}

**定义** (`⟦_⟧`{.Agda}) 词项求值将词项 `t : Term K n`{.Agda} 与环境 `γ : Vec S n`{.Agda} 映到载体元素 `⟦ t ⟧ γ : S`{.Agda}，读作「`t`{.Agda} 在 `γ`{.Agda} 下的值」。常元从 `ι`{.Agda} 取值，变元从 `γ`{.Agda} 取值。
<!--ja-->
### [項の評価]{.term-intro #term-evaluation}

**定義** (`⟦_⟧`{.Agda}) 項の評価は、項 `t : Term K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に台の要素 `⟦ t ⟧ γ : S`{.Agda} を対応させる。「`γ`{.Agda} のもとでの `t`{.Agda} の値」と読む。定数の値は `ι`{.Agda} から、変数の値は `γ`{.Agda} から得る。
<!--/-->

```agda
  ⟦_⟧ : ∀ {n} → Term K n → Vec S n → S
  ⟦ con k ⟧ γ = ι k
  ⟦ var i ⟧ γ = lookup i γ
```

<!--en-->
The common index `n`{.Agda} requires the environment to have exactly the length expected by the term. If `K`{.Agda} is the carrier itself, `ι = id`{.Agda} lets each element name itself. If `K`{.Agda} is empty, no constant case can arise; variable values still come from the environment. These choices are independent of the context length.

### [Satisfaction]{.term-intro #formula-satisfaction}

**Definition** (`_⊨_`{.Agda}) The satisfaction relation assigns to `γ : Vec S n`{.Agda} and `φ : Formula K n`{.Agda} a truth value `γ ⊨ φ : Ω`{.Agda}. We read it as `γ`{.Agda} satisfies `φ`{.Agda}; an element of `T.⟨ γ ⊨ φ ⟩`{.Agda} is a proof that the formula holds under that assignment. Define this truth value recursively on the formula as follows.
<!--zh-->
共同的下标 `n`{.Agda} 要求环境长度恰好与词项所需的语境长度一致。若常元域就是载体本身，可以取 `ι = id`{.Agda}，让每个元素以自身为名字；若常元域为空，就不可能出现常元情形，但变元仍从环境取值。这两种选择都与语境长度无关。

### [满足关系]{.term-intro #formula-satisfaction}

**定义** (`_⊨_`{.Agda}) 满足关系将环境 `γ : Vec S n`{.Agda} 与公式 `φ : Formula K n`{.Agda} 映到真值 `γ ⊨ φ : Ω`{.Agda}，读作「`γ`{.Agda} 满足 `φ`{.Agda}」。`T.⟨ γ ⊨ φ ⟩`{.Agda} 的元素就是该公式在此取值下成立的证明。按公式的构造方式递归定义这个真值如下。
<!--ja-->
共通の添字 `n`{.Agda} により、環境の長さは項が必要とする文脈の長さと一致する。定数域を台そのものに取れば、`ι = id`{.Agda} として各要素を自分自身の名前にできる。定数域が空なら定数の場合は生じないが、変数の値は引き続き環境から得る。どちらの選択も文脈の長さとは独立である。

### [充足関係]{.term-intro #formula-satisfaction}

**定義** (`_⊨_`{.Agda}) 充足関係は、環境 `γ : Vec S n`{.Agda} と論理式 `φ : Formula K n`{.Agda} に真理値 `γ ⊨ φ : Ω`{.Agda} を対応させる。「`γ`{.Agda} は `φ`{.Agda} を満たす」と読み、`T.⟨ γ ⊨ φ ⟩`{.Agda} の要素は、その割当のもとで式が成り立つことの証明である。この真理値を、論理式の構成に沿って次のように再帰的に定める。
<!--/-->

```agda
  infix 4 _⊨_
  _⊨_ : ∀ {n} → Vec S n → Formula K n → Ω
```

<!--en-->
For an atomic formula, evaluate the two terms and apply the corresponding relation of the structure: `∈̇`{.Agda} uses `∈ˢ`{.Agda}, and `≐`{.Agda} uses `≈ˢ`{.Agda}.
<!--zh-->
对于原子公式，先求出两个词项的值，再应用结构中的相应关系：`∈̇`{.Agda} 对应 `∈ˢ`{.Agda}，`≐`{.Agda} 对应 `≈ˢ`{.Agda}。
<!--ja-->
原子論理式では、まず二つの項を評価し、構造の対応する関係を適用する。`∈̇`{.Agda} には `∈ˢ`{.Agda}、`≐`{.Agda} には `≈ˢ`{.Agda} を使う。
<!--/-->

```agda
  γ ⊨ t ∈̇ u = ⟦ t ⟧ γ ∈ˢ ⟦ u ⟧ γ
  γ ⊨ t ≐ u = ⟦ t ⟧ γ ≈ˢ ⟦ u ⟧ γ
```

<!--en-->
For conjunction, disjunction and implication, interpret the two subformulas in the same environment, then combine the resulting truth values with the corresponding operation of `T`{.Agda}.
<!--zh-->
对于合取、析取和蕴涵，在同一环境下解释两个子公式，再用 `T`{.Agda} 中相应的运算组合所得真值。
<!--ja-->
連言・選言・含意では、二つの部分式を同じ環境で解釈し、得られた真理値を `T`{.Agda} の対応する演算で組み合わせる。
<!--/-->

```agda
  γ ⊨ φ ∧̇ ψ = (γ ⊨ φ) T.∧ (γ ⊨ ψ)
  γ ⊨ φ ∨̇ ψ = (γ ⊨ φ) T.∨ (γ ⊨ ψ)
  γ ⊨ φ ⇒̇ ψ = (γ ⊨ φ) T.⇒ (γ ⊨ ψ)
```

<!--en-->
Falsity always yields `T.⊥`{.Agda}. An unbounded quantifier ranges over `x : S`{.Agda} and interprets its body in `x ∷ γ`{.Agda}, with the new value at the front; the quantifiers of `T`{.Agda} then act on the resulting family of truth values over `S`{.Agda}. The existential holds when some value makes the body hold, without singling out which; the universal requires the body to hold for every value.
<!--zh-->
假始终解释为 `T.⊥`{.Agda}。无界量词遍历 `x : S`{.Agda}，把当前的值加到环境最前面，在 `x ∷ γ`{.Agda} 下解释公式体，再由 `T`{.Agda} 的量词作用于所得的 `S`{.Agda} 上的真值族。存在量词断言某个取值使公式体成立，但不指明是哪一个；全称量词要求每个取值都使公式体成立。
<!--ja-->
偽は常に `T.⊥`{.Agda} と解釈する。非有界量化子では `x : S`{.Agda} を動かし、その値を先頭に加えた `x ∷ γ`{.Agda} のもとで本体を解釈し、得られた `S`{.Agda} 上の真理値の族に `T`{.Agda} の量化子を適用する。存在量化子は、どの値かを特定せずに、ある値で本体が成り立つことを述べ、全称量化子はどの値でも本体が成り立つことを求める。
<!--/-->

```agda
  γ ⊨ ⊥̇   = T.⊥
  γ ⊨ ∃̇ φ = T.∃[ (λ x → x ∷ γ ⊨ φ) ]
  γ ⊨ ∀̇ φ = T.∀[ (λ x → x ∷ γ ⊨ φ) ]
```

<!--en-->
For bounded quantifiers, evaluate the bound `t`{.Agda} in the original environment. Universal quantification requires membership in that value to imply the body; existential quantification requires membership and the body together. Only the body uses the extended environment.
<!--zh-->
对于有界量词，先在原环境下求出界限词项 `t`{.Agda} 的值。全称情形要求：属于该值就蕴含公式体成立；存在情形要求：成员关系与公式体同时成立。只有公式体使用扩展后的环境。
<!--ja-->
有界量化子では、限界を表す項 `t`{.Agda} をもとの環境で評価する。全称の場合は、その値に属するならば本体が成り立つことを求める。存在の場合は、所属と本体がともに成り立つことを求める。拡張した環境を使うのは本体だけである。
<!--/-->

```agda
  γ ⊨ ∀̇∈ t φ = T.∀[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.⇒ (x ∷ γ ⊨ φ)) ]
  γ ⊨ ∃̇∈ t φ = T.∃[ (λ x → (x ∈ˢ ⟦ t ⟧ γ) T.∧ (x ∷ γ ⊨ φ)) ]
```
</div>
</details>

<!--en-->
These clauses give every formula a meaning without deciding its truth. The equality clause uses the supplied relation `≈ˢ`{.Agda}, not necessarily Agda path equality. Disjunction and existential quantification are those of `T`{.Agda}, which eliminate only into truth values (`T.∨-elim`{.Agda}, `T.∃-elim`{.Agda}); for host propositions they would be propositional truncations, and for the book's null propositions they are sheaf existentials. Their proofs therefore do not in general provide a branch or a witness that can be extracted as data. None of these clauses requires excluded middle.

### Reading a quantified formula

The extra position in a quantifier's body now receives a value. Take the outer environment `γ = a ∷ []`{.Agda}. Prepending `x`{.Agda} produces `x ∷ a ∷ []`{.Agda}: the old value is preserved, while its index shifts. The figure shows the same position convention as in the object-language chapter, now with actual values supplied by an environment.
<!--zh-->
这些子句为每条公式赋予含义，并没有判定它的真假。相等子句采用给定的关系 `≈ˢ`{.Agda}，不一定是 Agda 的路径相等。析取与存在量化取 `T`{.Agda} 中的运算，它们只消去到真值中 (`T.∨-elim`{.Agda}、`T.∃-elim`{.Agda})；若以宿主的命题为真值，它们就是命题截断，对本书所用的零化命题而言，它们则是层化存在量化。因此一般不能从它们的证明中取出具体的分支或见证作为数据。以上定义都不需要排中律。

### 读懂量化公式

量词在公式体中增加的位置，现在有了取值。以外层环境 `γ = a ∷ []`{.Agda} 为例，在最前面加入 `x`{.Agda} 后，得到 `x ∷ a ∷ []`{.Agda}：原来的值保留不变，只是编号向后挪了一位。下图沿用《对象语言》的位置约定，但这次由环境实际提供各处的值。
<!--ja-->
これらの節は各論理式に意味を与えるが、その真偽を判定するわけではない。等号の節が使うのは与えられた関係 `≈ˢ`{.Agda} であり、Agda のパスによる等しさとは限らない。選言と存在量化は `T`{.Agda} の演算であり、真理値へのみ除去される (`T.∨-elim`{.Agda}、`T.∃-elim`{.Agda})。ホストの命題を真理値とすれば命題的切り詰めであり、本書で用いる零化命題では層化存在量化である。そのため、その証明から分岐や証人をデータとして取り出せるとは一般にはいえない。ここまでの定義に排中律は要らない。

### 量化された論理式を読む

量化子の本体に増やした位置にも、これで値が入る。外側の環境を `γ = a ∷ []`{.Agda} とすると、先頭に `x`{.Agda} を加えた環境は `x ∷ a ∷ []`{.Agda} になる。もとの値はそのままで、番号だけが一つ後ろへずれる。次の図は「対象言語」と同じ位置の規則を、環境が与える値とともに示している。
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
The extended environment puts the quantified value at position `0` and preserves the old value at position `1`
<!--zh-->
扩展后的环境把量化取值放在 `0` 号位置，把原有取值保留在 `1` 号位置
<!--ja-->
拡張した環境では、量化する値が `0` 番に入り、もとの値は `1` 番に残る
<!--/-->
</figcaption>
</figure>

<!--en-->
For a concrete example, let the body be `var zero ∈̇ var (suc zero)`{.Agda}. In the extended environment it means `x ∈ˢ a`{.Agda}. Prefixing `∀̇`{.Agda} therefore says that every carrier element belongs to `a`{.Agda}; prefixing `∃̇`{.Agda} says that some carrier element belongs to `a`{.Agda}. Neither is asserted to hold: the example identifies the proposition expressed by each formula.

For a bounded quantifier, the bound still refers to the old environment. In `∀̇∈ (var zero) φ`{.Agda}, the bound denotes `a`{.Agda}, but the first position inside `φ`{.Agda} denotes `x`{.Agda}. This is why the code evaluates the bound in the original environment. Finally, negation and truth need no extra clauses: their definitions in the object language already expand into implication and falsity.
<!--zh-->
取一个具体的公式体 `var zero ∈̇ var (suc zero)`{.Agda}，它在扩展环境下表达的就是 `x ∈ˢ a`{.Agda}。在前面加上 `∀̇`{.Agda}，就表示每个载体元素都属于 `a`{.Agda}；加上 `∃̇`{.Agda}，就表示存在一个属于 `a`{.Agda} 的载体元素。这里没有断言其中哪条成立，只是说明每条公式表达了什么命题。

有界量词的界限仍按原环境解释。在 `∀̇∈ (var zero) φ`{.Agda} 中，界限指的是 `a`{.Agda}，而 `φ`{.Agda} 内的首位指的是 `x`{.Agda}。这就是代码用原环境求界限值的原因。至于否定与真，无须另写子句：它们在对象语言中的定义已经展开为蕴涵与假。
<!--ja-->
具体的に、本体を `var zero ∈̇ var (suc zero)`{.Agda} とすると、拡張した環境での意味は `x ∈ˢ a`{.Agda} になる。前に `∀̇`{.Agda} を付ければ、台のどの要素も `a`{.Agda} に属するという命題になり、`∃̇`{.Agda} を付ければ、`a`{.Agda} に属する台の要素が存在するという命題になる。どちらかが成り立つと主張しているのではなく、それぞれの式が表す命題を確かめている。

有界量化子の限界は、もとの環境で解釈する。`∀̇∈ (var zero) φ`{.Agda} の限界は `a`{.Agda} を指すが、`φ`{.Agda} の内部の先頭位置は `x`{.Agda} を指す。このためコードでは、もとの環境で限界の値を求める。なお、否定と真には別の節を設けなくてよい。対象言語での定義を展開すると、含意と偽になるからである。
<!--/-->

<!--en-->
## Agreement with the hyperdoctrine

The structure and the truth-value object also determine the semantic hyperdoctrine of the previous chapter. There a formula with `n`{.Agda} variables is interpreted by `⟦_⟧`{.Agda} as a function from environments, which are functions `Fin n → S`{.Agda}, to `Ω`{.Agda}. Satisfaction above reads the same formula in a vector instead. The two readings must give the same truth value, and the submodule `Agree`{.Agda} proves this for a constant interpretation `ι`{.Agda}.
<!--zh-->
## 与语境谓词预层的一致性

结构与真值对象同样确定上一章的语义语境谓词预层。在那里，含 `n`{.Agda} 个变元的公式由 `⟦_⟧`{.Agda} 解释为从环境 (即函数 `Fin n → S`{.Agda}) 到 `Ω`{.Agda} 的函数。上文的满足关系则在向量中读取同一条公式。两种读法应当给出同一个真值，子模块 `Agree`{.Agda} 就对常元解释 `ι`{.Agda} 证明了这一点。
<!--ja-->
## ハイパードクトリンとの一致

構造と真理値対象は、前章の意味論的なハイパードクトリンも定める。そこでは `n`{.Agda} 個の変数をもつ論理式が、`⟦_⟧`{.Agda} によって、環境 (関数 `Fin n → S`{.Agda}) から `Ω`{.Agda} への関数として解釈される。上の充足関係は、同じ論理式をベクトルで読む。二つの読み方は同じ真理値を与えるはずであり、部分モジュール `Agree`{.Agda} が定数解釈 `ι`{.Agda} についてそれを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Agree {ℓc} (K : Type ℓc) (ι : K → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`agree`{.Agda}) For every formula `φ : Formula K n`{.Agda} and vector `γ : Vec S n`{.Agda}, the value of the hyperdoctrine's interpretation of `φ`{.Agda} at the environment `look γ`{.Agda} equals `γ ⊨ φ`{.Agda}, that is, `HD.⟦ φ ⟧ (look γ) ≡ (γ ⊨ φ)`{.Agda}. Here `look`{.Agda} turns a vector into an environment by lookup, and `HD`{.Agda} is the semantic hyperdoctrine `H.hyperdoctrine`{.Agda}.

**Proof** By induction on `φ`{.Agda}. The two evaluations of a term agree because both apply `ι`{.Agda} to a constant and look up a variable (`ev-look`{.Agda}); this gives the atomic cases, and the connectives follow by congruence. A quantifier extends the environment, and `look-cons`{.Agda} says that extending `look γ`{.Agda} by `x`{.Agda} is looking up in `x ∷ γ`{.Agda}, so the induction hypothesis applies to the extended vector. For a bounded quantifier, the hyperdoctrine's guard uses the weakened bound `wkₜ t`{.Agda}; `ev-wk-look`{.Agda} shows that in the extended environment it has the value of `t`{.Agda} in `γ`{.Agda}. All the equalities are paths in `Ω`{.Agda}.
<!--zh-->
**引理** (`agree`{.Agda}) 对每条公式 `φ : Formula K n`{.Agda} 和向量 `γ : Vec S n`{.Agda}，语境谓词预层对 `φ`{.Agda} 的解释在环境 `look γ`{.Agda} 处的值等于 `γ ⊨ φ`{.Agda}，即 `HD.⟦ φ ⟧ (look γ) ≡ (γ ⊨ φ)`{.Agda}。这里 `look`{.Agda} 通过查找把向量变成环境，`HD`{.Agda} 是语义语境谓词预层 `H.hyperdoctrine`{.Agda}。

**证明** 对 `φ`{.Agda} 归纳。词项的两种求值一致，因为它们对常元都应用 `ι`{.Agda}，对变元都做查找 (`ev-look`{.Agda})；这给出原子情形，联结词由同余得到。量词扩展环境，而 `look-cons`{.Agda} 说明用 `x`{.Agda} 扩展 `look γ`{.Agda}，就是在 `x ∷ γ`{.Agda} 中查找，因此归纳假设可用于扩展后的向量。对有界量词，语境谓词预层的守卫用的是弱化后的界限 `wkₜ t`{.Agda}；`ev-wk-look`{.Agda} 表明它在扩展后的环境中的值，就是 `t`{.Agda} 在 `γ`{.Agda} 中的值。所有等式都是 `Ω`{.Agda} 中的路径。
<!--ja-->
**補題** (`agree`{.Agda}) 任意の論理式 `φ : Formula K n`{.Agda} とベクトル `γ : Vec S n`{.Agda} について、ハイパードクトリンによる `φ`{.Agda} の解釈の環境 `look γ`{.Agda} での値は `γ ⊨ φ`{.Agda} に等しい。すなわち `HD.⟦ φ ⟧ (look γ) ≡ (γ ⊨ φ)`{.Agda} である。ここで `look`{.Agda} は参照によってベクトルを環境にし、`HD`{.Agda} は意味論的なハイパードクトリン `H.hyperdoctrine`{.Agda} である。

**証明** `φ`{.Agda} についての帰納法による。項の二通りの評価が一致するのは、どちらも定数には `ι`{.Agda} を適用し、変数は参照するからである (`ev-look`{.Agda})。これで原子の場合が得られ、結合子は合同性から従う。量化子は環境を拡張するが、`look-cons`{.Agda} により、`look γ`{.Agda} を `x`{.Agda} で拡張することは `x ∷ γ`{.Agda} で参照することに等しいので、拡張したベクトルに帰納法の仮定が使える。有界量化子では、ハイパードクトリンのガードが弱化した限界 `wkₜ t`{.Agda} を使う。`ev-wk-look`{.Agda} は、拡張した環境でのその値が `γ`{.Agda} での `t`{.Agda} の値であることを示す。すべての等式は `Ω`{.Agda} のパスである。
<!--/-->

```agda
  open At K ι
  module H = Semantic 𝒮 𝒯 ι
  private module HD = Hyperdoctrine H.hyperdoctrine

  look : ∀ {n} → Vec S n → H.Env n
  look γ i = lookup i γ
```

<!--en-->
Three helper facts are private. The first, `look-cons`{.Agda}, says that extending the environment `look γ`{.Agda} by `x`{.Agda} is looking up in `x ∷ γ`{.Agda}. It holds by cases on the index.
<!--zh-->
有三个辅助事实是私有的。第一个 `look-cons`{.Agda} 说，用 `x`{.Agda} 扩展环境 `look γ`{.Agda}，就是在 `x ∷ γ`{.Agda} 中查找。它对下标分情形即得。
<!--ja-->
三つの補助的な事実は非公開である。第一の `look-cons`{.Agda} は、環境 `look γ`{.Agda} を `x`{.Agda} で拡張することが `x ∷ γ`{.Agda} で参照することに等しいと述べる。添字についての場合分けで成り立つ。
<!--/-->

```agda
  private
    look-cons : ∀ {n} (x : S) (γ : Vec S n) → H.cons x (look γ) ≡ look (x ∷ γ)
    look-cons x γ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
The second, `ev-look`{.Agda}, says that the two evaluations of a term agree. A constant is interpreted by `ι`{.Agda} in both, and a variable is looked up in both.
<!--zh-->
第二个 `ev-look`{.Agda} 说词项的两种求值一致。常元在两者中都由 `ι`{.Agda} 解释，变元在两者中都是查找。
<!--ja-->
第二の `ev-look`{.Agda} は、項の二通りの評価が一致すると述べる。定数はどちらでも `ι`{.Agda} で解釈され、変数はどちらでも参照される。
<!--/-->

```agda
    ev-look : ∀ {n} (t : Term K n) (γ : Vec S n) → H.⟦ t ⟧ₜ (look γ) ≡ ⟦ t ⟧ γ
    ev-look (con c) γ = refl
    ev-look (var i) γ = refl
```

<!--en-->
The third, `ev-wk-look`{.Agda}, says that a weakened term, evaluated in an environment extended by `x`{.Agda}, has the value that the original term has in `γ`{.Agda}.
<!--zh-->
第三个 `ev-wk-look`{.Agda} 说弱化后的词项在用 `x`{.Agda} 扩展的环境中的值，就是原词项在 `γ`{.Agda} 中的值。
<!--ja-->
第三の `ev-wk-look`{.Agda} は、弱化した項を `x`{.Agda} で拡張した環境で評価した値が、もとの項の `γ`{.Agda} での値であると述べる。
<!--/-->

```agda
    ev-wk-look : ∀ {n} (t : Term K n) (x : S) (γ : Vec S n) → H.⟦ wkₜ t ⟧ₜ (H.cons x (look γ)) ≡ ⟦ t ⟧ γ
    ev-wk-look (con c) x γ = refl
    ev-wk-look (var i) x γ = refl
```

<!--en-->
The lemma itself is proved by induction on `φ`{.Agda}. The atomic cases rewrite both arguments of `_∈ˢ_`{.Agda} or `_≈ˢ_`{.Agda} by `ev-look`{.Agda}.
<!--zh-->
引理本身对 `φ`{.Agda} 归纳证明。原子情形用 `ev-look`{.Agda} 改写 `_∈ˢ_`{.Agda} 或 `_≈ˢ_`{.Agda} 的两个参数。
<!--ja-->
補題そのものは `φ`{.Agda} についての帰納法で証明する。原子の場合は、`_∈ˢ_`{.Agda} または `_≈ˢ_`{.Agda} の二つの引数を `ev-look`{.Agda} で書き換える。
<!--/-->

```agda
  agree : ∀ {n} (φ : Formula K n) (γ : Vec S n) → HD.⟦ φ ⟧ (look γ) ≡ (γ ⊨ φ)
  agree (t ∈̇ u) γ = cong₂ _∈ˢ_ (ev-look t γ) (ev-look u γ)
  agree (t ≐ u) γ = cong₂ _≈ˢ_ (ev-look t γ) (ev-look u γ)
```

<!--en-->
The connectives follow by congruence from the induction hypotheses, and falsity holds by `refl`{.Agda}.
<!--zh-->
联结词由归纳假设经同余得到，假由 `refl`{.Agda} 成立。
<!--ja-->
結合子は帰納法の仮定から合同性によって従い、偽は `refl`{.Agda} で成り立つ。
<!--/-->

```agda
  agree (φ ∧̇ ψ) γ = cong₂ T._∧_ (agree φ γ) (agree ψ γ)
  agree (φ ∨̇ ψ) γ = cong₂ T._∨_ (agree φ γ) (agree ψ γ)
  agree (φ ⇒̇ ψ) γ = cong₂ T._⇒_ (agree φ γ) (agree ψ γ)
  agree ⊥̇ γ = refl
```

<!--en-->
For `∃̇`{.Agda} and `∀̇`{.Agda}, the quantifier of the truth-value object applies to a function of `x`{.Agda}. `look-cons`{.Agda} identifies the extended environment, and the induction hypothesis at `x ∷ γ`{.Agda} finishes.
<!--zh-->
对 `∃̇`{.Agda} 与 `∀̇`{.Agda}，真值对象的量词作用于 `x`{.Agda} 的函数。`look-cons`{.Agda} 等同扩展后的环境，再用 `x ∷ γ`{.Agda} 处的归纳假设完成。
<!--ja-->
`∃̇`{.Agda} と `∀̇`{.Agda} では、真理値対象の量化子が `x`{.Agda} の関数に適用される。`look-cons`{.Agda} が拡張した環境を同一視し、`x ∷ γ`{.Agda} での帰納法の仮定で完成する。
<!--/-->

```agda
  agree (∃̇ φ) γ = cong T.∃[_] (funExt λ x → cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
  agree (∀̇ φ) γ = cong T.∀[_] (funExt λ x → cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ))
```

<!--en-->
For a bounded universal quantifier, the guard `x ∈ˢ t`{.Agda} is rewritten by `ev-wk-look`{.Agda} and the body as before. The two are combined by congruence of implication.
<!--zh-->
对有界全称量词，守卫 `x ∈ˢ t`{.Agda} 由 `ev-wk-look`{.Agda} 改写，主体同前。两者再由蕴涵的同余合并。
<!--ja-->
有界全称量化子では、ガード `x ∈ˢ t`{.Agda} を `ev-wk-look`{.Agda} で書き換え、本体は前と同様に扱う。両者は含意の合同性で合わせる。
<!--/-->

```agda
  agree (∀̇∈ t φ) γ = cong T.∀[_] (funExt λ x →
    cong₂ T._⇒_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
```

<!--en-->
A bounded existential quantifier is the same with conjunction in place of implication.
<!--zh-->
有界存在量词相同，只是以合取代替蕴涵。
<!--ja-->
有界存在量化子も同様で、含意の代わりに連言を用いる。
<!--/-->

```agda
  agree (∃̇∈ t φ) γ = cong T.∃[_] (funExt λ x →
    cong₂ T._∧_ (cong (x ∈ˢ_) (ev-wk-look t x γ)) (cong HD.⟦ φ ⟧ (look-cons x γ) ∙ agree φ (x ∷ γ)))
```

</div>
</details>

<!--en-->
## Predicates presented by formulas

So far we have started with a formula and obtained a truth value. We can also start with a given predicate `predicate : A → Ω`{.Agda} and supply a formula presentation for it. Here `A`{.Agda} indexes the cases under consideration; it need not be the carrier. One formula is kept fixed, while an environment is supplied for each `a : A`{.Agda}.

**Definition** (`FormulaPredicate`{.Agda}) Given `A`{.Agda}, `K`{.Agda}, `ι`{.Agda} and `predicate`{.Agda}, a formula presentation consists of an arity, a formula of that arity, an environment for each index, and a proof that its meaning equals the given predicate at every index. The constructor is `presented`{.Agda}.
<!--zh-->
## 由公式呈现的谓词

到这里，我们都是从公式出发，得到它所表达的真值。反过来，也可以先给定谓词 `predicate : A → Ω`{.Agda}，再提供它的一份公式呈现。这里的 `A`{.Agda} 为要讨论的各个情形提供指标，不必就是载体。我们固定同一条公式，为每个 `a : A`{.Agda} 提供相应的环境。

**定义** (`FormulaPredicate`{.Agda}) 给定 `A`{.Agda}、`K`{.Agda}、`ι`{.Agda} 与 `predicate`{.Agda}。它的一份公式呈现由以下数据组成：元数、该元数上的公式、每个指标对应的环境，以及公式的含义逐点等于给定谓词的证明。构造子记作 `presented`{.Agda}。
<!--ja-->
## 論理式によって提示される述語

ここまでは論理式から出発し、それが表す真理値を求めてきた。逆に、述語 `predicate : A → Ω`{.Agda} を先に与え、その論理式による提示を用意することもできる。`A`{.Agda} は考察する場合の添字の型であり、台と同じでなくてもよい。一つの論理式を固定し、各 `a : A`{.Agda} に環境を与える。

**定義** (`FormulaPredicate`{.Agda}) `A`{.Agda}、`K`{.Agda}、`ι`{.Agda}、`predicate`{.Agda} を与える。その論理式による提示は、アリティ、そのアリティの論理式、各添字に対応する環境、および各添字で論理式の意味が与えられた述語と等しいことの証明からなる。構成子を `presented`{.Agda} とする。
<!--/-->

```agda
record FormulaPredicate {ℓa ℓc} (A : Type ℓa) (K : Type ℓc)
                        (ι : K → S) (predicate : A → Ω)
    : Type (ℓ-max ℓa (ℓ-max ℓc (ℓ-max ℓ ℓΩ))) where
  constructor presented
```

<!--en-->
The fields record these four components in order. The arity `arity`{.Agda} counts available variable positions, just as the index `n`{.Agda} did above. In `reading`{.Agda}, the local module name `I`{.Agda} selects the interpretation `At K ι`{.Agda}; thus `environment a I.⊨ formula`{.Agda} is the formula's meaning in the environment assigned to `a`{.Agda}.
<!--zh-->
下面四个字段依次记录这些数据。元数 `arity`{.Agda} 与前面的下标 `n`{.Agda} 一样，表示可用变元位置的数量。`reading`{.Agda} 中的局部模块名 `I`{.Agda} 指定解释 `At K ι`{.Agda}；因此，`environment a I.⊨ formula`{.Agda} 就是公式在 `a`{.Agda} 所对应环境下的含义。
<!--ja-->
次の四つのフィールドが、これらのデータを順に記録する。アリティ `arity`{.Agda} は、これまでの添字 `n`{.Agda} と同じく、使える変数位置の数を表す。`reading`{.Agda} 内の局所的なモジュール名 `I`{.Agda} は解釈 `At K ι`{.Agda} を指定する。したがって `environment a I.⊨ formula`{.Agda} は、`a`{.Agda} に割り当てた環境での論理式の意味である。
<!--/-->

```agda
  field
    arity       : ℕ
    formula     : Formula K arity
    environment : A → Vec S arity
    reading     : (a : A) → let module I = At K ι in predicate a ≡ (environment a I.⊨ formula)
```

<!--en-->
For example, fix `a : S`{.Agda} and consider the predicate `λ x → x ∈ˢ a`{.Agda}. It has a presentation using the formula `var zero ∈̇ var (suc zero)`{.Agda} and the environment `x ∷ a ∷ []`{.Agda} at each `x`{.Agda}. The arity is two, even though the predicate has one argument: the environment supplies both that argument and the fixed object. Evaluating the formula gives the predicate directly, so `reading`{.Agda} can use `refl`{.Agda}.

The predicate and constant interpretation are parameters, not additional fields. The field `reading`{.Agda} supplies a path between two truth values in `Ω`{.Agda}; its image under `T.⟨_⟩`{.Agda} is a path between the underlying propositions, along which proofs of the given predicate can be transported to proofs of satisfaction, and conversely. Neither the formula nor its environments need be unique.
<!--zh-->
例如，固定 `a : S`{.Agda}，考虑谓词 `λ x → x ∈ˢ a`{.Agda}。可以用公式 `var zero ∈̇ var (suc zero)`{.Agda} 呈现它，并为每个 `x`{.Agda} 配上环境 `x ∷ a ∷ []`{.Agda}。谓词只有一个实参，公式的元数却是二：环境同时提供变化的实参与固定的对象。公式求值后直接得到原谓词，因此 `reading`{.Agda} 可用 `refl`{.Agda} 证明。

待呈现的谓词与常元解释是参数，不是额外的字段。字段 `reading`{.Agda} 给出 `Ω`{.Agda} 中两个真值之间的路径；它在 `T.⟨_⟩`{.Agda} 下的像是[底层]{.gloss}命题之间的路径，沿这条路径，可以把给定谓词的证明转换为满足关系的证明，也可以反向转换。公式与环境都不要求唯一。
<!--ja-->
たとえば `a : S`{.Agda} を固定し、述語 `λ x → x ∈ˢ a`{.Agda} を考える。論理式 `var zero ∈̇ var (suc zero)`{.Agda} を使い、各 `x`{.Agda} に環境 `x ∷ a ∷ []`{.Agda} を与えれば、この述語を提示できる。述語の引数は一つだが、論理式のアリティは二である。環境が、変化する引数と固定した対象の両方を与えるからである。論理式を解釈するとそのまま元の述語が得られるので、`reading`{.Agda} は `refl`{.Agda} で証明できる。

提示する述語と定数解釈はパラメータであり、追加のフィールドではない。`reading`{.Agda} は `Ω`{.Agda} の二つの真理値を結ぶパスを与える。その `T.⟨_⟩`{.Agda} による像は基礎命題を結ぶパスであり、それに沿って、与えられた述語の証明を充足の証明に移すことも、その逆もできる。論理式や環境の一意性は要求しない。
<!--/-->

<!--en-->
## Recap

Constant interpretations and environments give terms their values; the structure's relations and the operations of the truth-value object then give formulas their meanings. Quantifiers vary the new first entry while preserving the outer assignment, and `agree`{.Agda} shows that the result is the interpretation of the semantic hyperdoctrine read at a vector. `FormulaPredicate`{.Agda} records a formula presentation of a given predicate. Defining meaning itself requires neither excluded middle nor set-theoretic axioms. The next chapter returns to the written formulas and classifies them by the arrangement of their quantifiers.
<!--zh-->
## 小结

常元解释与环境确定词项的取值，结构中的关系与真值对象的运算再确定公式的含义。量词改变新加入的首位取值，同时保留外层已有的取值；`agree`{.Agda} 表明，所得结果就是语义语境谓词预层的解释在向量处的读法。`FormulaPredicate`{.Agda} 记录给定谓词的一份公式呈现。定义含义本身，既不需要排中律，也不需要集合论公理。下一章回到公式的写法，按量词的组成方式给公式分类。
<!--ja-->
## まとめ

定数解釈と環境が項の値を定め、構造の関係と真理値対象の演算が論理式の意味を定める。量化子は新しく加えた先頭の値を動かし、外側の割当は保つ。`agree`{.Agda} は、その結果が意味論的なハイパードクトリンの解釈をベクトルで読んだものであることを示す。`FormulaPredicate`{.Agda} は与えられた述語の論理式による提示を記録する。意味を定義すること自体には、排中律も集合論の公理も要らない。次章では論理式の書き方に戻り、量化子の組み立て方に応じて分類する。
<!--/-->
