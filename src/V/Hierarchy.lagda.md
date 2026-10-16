```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The cumulative hierarchy
<!--zh-->
# 累积层级
<!--ja-->
# 累積階層
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
The chapters on first-order logic say what a [structure]{.term-ref #structure} is and how a formula is read in it, but they offer no structure whose elements behave like sets. Set theory describes a set as built from sets that are already available, in what is called the iterative conception: given sets indexed by some type, collect them into one set. This chapter turns that description into a type `V♯`{.Agda} of sets, the [cumulative hierarchy]{.term-intro #cumulative-hierarchy}, or the [hierarchy]{.term-intro #hierarchy} for short, with a membership relation `_∈_`{.Agda}. Three questions guide the construction:

- Can equality and membership of these sets be truth values of the book's logic, the null propositions, without excluded middle?
- Is membership well-founded, so that statements about sets can be proved by induction and functions on sets defined by recursion?
- A set lies one universe level above the types that index its members. Do its equality and membership nevertheless have small copies at the level of those types?

We define `V♯`{.Agda} as a higher inductive type with its membership and its structure `𝒮̃ᵥ`{.Agda}, and eliminate out of it into propositions. We then prove extensionality and the well-foundedness of membership, and construct small copies of equality and membership. Finally we show that every set comes from a family and can be cut down by a small condition. The chapter uses no assumption. It is parameterized by a universe level `ℓ`{.Agda}: the types that index the members of a set lie at this level, and the sets themselves one level up.
<!--zh-->
一阶逻辑的各章说明了什么是[结构]{.term-ref #structure}，以及公式在结构中怎样解读，但还没有给出元素表现得像集合的结构。集合论把集合看作由已有的集合构成，这称为迭代的集合观：给定以某个类型为索引的一族集合，把它们收集成一个集合。本章把这一描述变成集合的类型 `V♯`{.Agda}，即[累积层级]{.term-intro #cumulative-hierarchy}，简称[层级]{.term-intro #hierarchy}，并给出成员关系 `_∈_`{.Agda}。以下三个问题引导这一构造：

- 不用排中律，这些集合的相等与成员关系能否成为本书逻辑的真值，即零化命题？
- 成员关系是否良基，从而可以对集合归纳地证明陈述、递归地定义函数？
- 集合比索引其元素的类型高一个宇宙等级。它的相等与成员关系是否仍在这些类型的等级上有小副本？

我们先把 `V♯`{.Agda} 定义为高阶归纳类型，给出它的成员关系与结构 `𝒮̃ᵥ`{.Agda}，并从它消去到命题；再证明外延性与成员关系的良基性，构造相等与成员关系的小副本；最后证明每个集合都来自某一族，并且可以按小条件缩小。本章不使用任何假设。本章以宇宙等级 `ℓ`{.Agda} 为参数：索引集合元素的类型位于这一等级，集合本身位于高一级的等级。
<!--ja-->
一階論理の各章は、[構造]{.term-ref #structure}とは何か、論理式を構造の中でどう読むかを述べたが、要素が集合のようにふるまう構造はまだ与えていない。集合論は、集合をすでにある集合から作られるものとみなす。ある型で添字づけられた集合の族が与えられたとき、それらを一つの集合に集めるのである。この見方を反復的な集合観と呼ぶ。本章はこの描像を、集合の型 `V♯`{.Agda} とその帰属関係 `_∈_`{.Agda} にする。`V♯`{.Agda} を[累積階層]{.term-intro #cumulative-hierarchy}、略して[階層]{.term-intro #hierarchy}と呼ぶ。次の三つの問いが構成を導く。

- 排中律なしに、これらの集合の等しさと帰属関係を本書の論理の真理値、すなわち零化命題にできるだろうか。
- 帰属関係は整礎であり、集合についての主張を帰納法で証明し、集合上の関数を再帰で定義できるだろうか。
- 集合は、その要素を添字づける型より一つ上の宇宙レベルにある。それでも等しさと帰属関係は、それらの型のレベルに小さな複製をもつだろうか。

まず `V♯`{.Agda} を高階帰納型として定義し、その帰属関係と構造 `𝒮̃ᵥ`{.Agda} を与え、命題への除去を導く。次に外延性と帰属関係の整礎性を証明し、等しさと帰属関係の小さな複製を構成する。最後に、すべての集合がある族から来ること、そして小さな条件で切り詰められることを示す。本章は仮定を用いない。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。集合の要素を添字づける型はこのレベルにあり、集合そのものは一つ上のレベルにある。
<!--/-->

```agda
module V.Hierarchy {ℓ : Level} where
```

```agda
open import Base.InternalClassical using ( hasSize; isPropHasSize; ¬¬♯; ¬¬→∥∥♯₀ )
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; isSheafFrom; null×; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSetHProp♯
        ; glueHProp♯; glueHProp♯-β; sepHProp♯; Ω♯; Ω♯≡
        ; ∥_∥♯[_]; ∣_∣♯; ∥_∥♯ₚ[_]; squash♯; irrefutable♯; null∥∥♯; rec♯; recΩ; bind♯; map♯; absurd♯
        ; module Connectives )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
```

<!--en-->
## Sets as a higher inductive type

A type `X : Type ℓ`{.Agda} together with a family `ix : X → V♯`{.Agda} of sets describes one set, the set of the values of `ix`{.Agda}. Such a description is called a [presentation]{.term-intro #presentation} of that set, and `X`{.Agda} its [index type]{.term-intro #index-type}. Different presentations can describe the same set, for instance when two index types list the same values in different orders or with repetitions. The type of sets must identify them. In type theory this calls for a [higher inductive type]{.term-ref #higher-inductive-type}: one constructor forms the set of a presentation, and a path constructor identifies two presentations with the same values.

Whether a set is a value of a family is a question about a [fibre]{.term-ref #fiber}: for `ix : X → V♯`{.Agda} and a set `A`{.Agda}, the fibre `fiber ix A`{.Agda} is the type of indices `a`{.Agda} with `ix a ≡ A`{.Agda}.
<!--zh-->
## 作为高阶归纳类型的集合

类型 `X : Type ℓ`{.Agda} 连同一族集合 `ix : X → V♯`{.Agda} 描述一个集合，即 `ix`{.Agda} 的取值所成的集合。这样的描述称为该集合的一个[呈现]{.term-intro #presentation}，`X`{.Agda} 称为它的[索引类型]{.term-intro #index-type}。不同的呈现可以描述同一个集合，例如两个索引类型以不同的次序或带重复地列出相同的取值；集合的类型必须把它们等同起来。在类型论中，这需要一个[高阶归纳类型]{.term-ref #higher-inductive-type}：一个构造子由呈现形成集合，一个路径构造子把取值相同的两个呈现等同起来。

一个集合是否为某族的取值，是关于[纤维]{.term-ref #fiber}的问题：对 `ix : X → V♯`{.Agda} 与集合 `A`{.Agda}，纤维 `fiber ix A`{.Agda} 是满足 `ix a ≡ A`{.Agda} 的索引 `a`{.Agda} 的类型。
<!--ja-->
## 高階帰納型としての集合

型 `X : Type ℓ`{.Agda} と集合の族 `ix : X → V♯`{.Agda} の組は、一つの集合、すなわち `ix`{.Agda} の値からなる集合を記述する。このような記述をその集合の[提示]{.term-intro #presentation}と呼び、`X`{.Agda} をその[添字型]{.term-intro #index-type}と呼ぶ。異なる提示が同じ集合を記述することがある。たとえば二つの添字型が、同じ値を異なる順序で、あるいは重複を含めて並べる場合である。集合の型はそれらを同一視しなければならない。型理論では、これには[高階帰納型]{.term-ref #higher-inductive-type}が必要である。一つの構成子が提示から集合を作り、パスの構成子が同じ値をもつ二つの提示を同一視する。

集合がある族の値であるかどうかは、[ファイバー]{.term-ref #fiber}についての問いである。`ix : X → V♯`{.Agda} と集合 `A`{.Agda} に対し、ファイバー `fiber ix A`{.Agda} は `ix a ≡ A`{.Agda} を満たす添字 `a`{.Agda} の型である。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber )
```

<!--en-->
**Definition** (`V♯`{.Agda}) Define the higher inductive type `V♯ : Type (ℓ-suc ℓ)`{.Agda} of sets by six constructors. The point constructor `sett`{.Agda} forms the set of a presentation `ix : X → V♯`{.Agda} with `X : Type ℓ`{.Agda}. It quantifies over `Type ℓ`{.Agda}, a type at level `ℓ-suc ℓ`{.Agda}, so `V♯`{.Agda} lies one level above its index types.
<!--zh-->
**定义** (`V♯`{.Agda}) 以六个构造子定义集合的高阶归纳类型 `V♯ : Type (ℓ-suc ℓ)`{.Agda}。点构造子 `sett`{.Agda} 由呈现 `ix : X → V♯`{.Agda} (其中 `X : Type ℓ`{.Agda}) 形成集合。它对 `Type ℓ`{.Agda} 量化，而 `Type ℓ`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上的类型，所以 `V♯`{.Agda} 比它的索引类型高一级。
<!--ja-->
**定義** (`V♯`{.Agda}) 集合の高階帰納型 `V♯ : Type (ℓ-suc ℓ)`{.Agda} を六つの構成子で定める。点の構成子 `sett`{.Agda} は、`X : Type ℓ`{.Agda} による提示 `ix : X → V♯`{.Agda} から集合を作る。この構成子はレベル `ℓ-suc ℓ`{.Agda} の型 `Type ℓ`{.Agda} について量化するので、`V♯`{.Agda} は添字型より一つ上のレベルにある。
<!--/-->

```agda
data V♯ : Type (ℓ-suc ℓ) where
  sett   : (X : Type ℓ) → (X → V♯) → V♯
```

<!--en-->
The path constructor `seteq`{.Agda} identifies the sets of two presentations `ix`{.Agda} and `iy`{.Agda} with the same values. Each `ix a`{.Agda} is, in the sense of the sheaf existential `∥_∥♯[_]`{.Agda}, a value of `iy`{.Agda}, and each `iy b`{.Agda} is a value of `ix`{.Agda}.
<!--zh-->
路径构造子 `seteq`{.Agda} 把取值相同的两个呈现 `ix`{.Agda} 与 `iy`{.Agda} 的集合等同起来：每个 `ix a`{.Agda} 在层化存在量化 `∥_∥♯[_]`{.Agda} 的意义下是 `iy`{.Agda} 的取值，每个 `iy b`{.Agda} 也是 `ix`{.Agda} 的取值。
<!--ja-->
パスの構成子 `seteq`{.Agda} は、同じ値をもつ二つの提示 `ix`{.Agda} と `iy`{.Agda} の集合を同一視する。各 `ix a`{.Agda} は層化存在量化 `∥_∥♯[_]`{.Agda} の意味で `iy`{.Agda} の値であり、各 `iy b`{.Agda} も `ix`{.Agda} の値である。
<!--/-->

```agda
  seteq  : (X Y : Type ℓ) (ix : X → V♯) (iy : Y → V♯)
         → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ])
         → ((b : Y) → ∥ fiber ix (iy b) ∥♯[ ℓ ])
         → sett X ix ≡ sett Y iy
```

<!--en-->
The point constructor `glue`{.Agda} glues a family `h`{.Agda} of sets over an irrefutable proposition `P`{.Agda}, whose irrefutability is proved by `d`{.Agda}. The path constructor `glue-β`{.Agda} is the gluing law: under each proof `p`{.Agda} of `P`{.Agda}, the glued set equals `h p`{.Agda}.
<!--zh-->
点构造子 `glue`{.Agda} 沿不可反驳命题 `P`{.Agda} 粘合一族集合 `h`{.Agda}，其中 `d`{.Agda} 证明 `P`{.Agda} 不可反驳。路径构造子 `glue-β`{.Agda} 是粘合定律：在 `P`{.Agda} 的每个证明 `p`{.Agda} 之下，粘合所得的集合等于 `h p`{.Agda}。
<!--ja-->
点の構成子 `glue`{.Agda} は、反論不能な命題 `P`{.Agda} の上の集合の族 `h`{.Agda} を貼り合わせる。ここで `d`{.Agda} は `P`{.Agda} が反論不能であることの証明である。パスの構成子 `glue-β`{.Agda} は貼り合わせの法則であり、`P`{.Agda} の各証明 `p`{.Agda} のもとで、貼り合わせた集合は `h p`{.Agda} に等しい。
<!--/-->

```agda
  glue   : (P : hProp ℓ) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → V♯) → V♯
  glue-β : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯) (p : ⟨ P ⟩) → glue P d h ≡ h p
```

<!--en-->
The path constructor `sep`{.Agda} is separation: two sets that are equal under every proof of an irrefutable proposition are equal. Finally, `trunc`{.Agda} makes `V♯`{.Agda} an h-set, so that equality of sets is a proposition.
<!--zh-->
路径构造子 `sep`{.Agda} 是分离：在不可反驳命题的每个证明之下都相等的两个集合相等。最后，`trunc`{.Agda} 使 `V♯`{.Agda} 成为 h-集合，于是集合之间的相等是命题。
<!--ja-->
パスの構成子 `sep`{.Agda} は分離である。反論不能な命題のすべての証明のもとで等しい二つの集合は等しい。最後に `trunc`{.Agda} が `V♯`{.Agda} を h-集合にするので、集合の間の等しさは命題になる。
<!--/-->

```agda
  sep    : (P : hProp ℓ) → isIrrefutable ⟨ P ⟩ → (x y : V♯) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet V♯
```

<!--en-->
In the figure, the left box is an index type `X`{.Agda} with three indices and the right box an index type `Y`{.Agda} with four; the middle box is `V♯`{.Agda}. The arrows are the families `ix`{.Agda} and `iy`{.Agda}, and the points they reach in the middle box are the members. Every value of `ix`{.Agda} is a value of `iy`{.Agda} and conversely, although `iy`{.Agda} reaches one member twice. So `seteq`{.Agda} identifies the sets of the two presentations, as the formula at the bottom states.
<!--zh-->
图中的左框是有三个索引的索引类型 `X`{.Agda}，右框是有四个索引的索引类型 `Y`{.Agda}，中框是 `V♯`{.Agda}。箭头是两族 `ix`{.Agda} 与 `iy`{.Agda}，它们在中框里到达的点就是元素。`ix`{.Agda} 的每个取值都是 `iy`{.Agda} 的取值，反之亦然，尽管 `iy`{.Agda} 两次到达同一个元素。因此 `seteq`{.Agda} 把两个呈现的集合等同起来，即底部的公式。
<!--ja-->
図中の左の枠は三つの添字をもつ添字型 `X`{.Agda}、右の枠は四つの添字をもつ添字型 `Y`{.Agda}、中央の枠は `V♯`{.Agda} である。矢印は族 `ix`{.Agda} と `iy`{.Agda} であり、それらが中央の枠で行き着く点が要素である。`iy`{.Agda} は一つの要素に二度行き着くが、`ix`{.Agda} のどの値も `iy`{.Agda} の値であり、逆も成り立つ。したがって `seteq`{.Agda} は二つの提示の集合を同一視する。それが下の式である。
<!--/-->

<figure class="book-diagram path-figure" id="fig-presentations" aria-describedby="fig-presentations-caption">
<div class="diagram-framed">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:400/250">
<svg viewBox="0 0 400 250" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="10" y="40" width="90" height="200"/>
<rect class="diagram-space-shape" x="155" y="40" width="90" height="200"/>
<rect class="diagram-space-shape" x="300" y="40" width="90" height="200"/>
<path class="diagram-map-line" d="M59 85 L195 85"/><path class="diagram-map-tip" d="M188 89 L195 85 L188 81"/>
<path class="diagram-map-line" d="M59 140 L195 140"/><path class="diagram-map-tip" d="M188 144 L195 140 L188 136"/>
<path class="diagram-map-line" d="M59 195 L195 195"/><path class="diagram-map-tip" d="M188 199 L195 195 L188 191"/>
<path class="diagram-map-line" d="M341 85 L205 85"/><path class="diagram-map-tip" d="M212 81 L205 85 L212 89"/>
<path class="diagram-map-line" d="M341 140 L205 140"/><path class="diagram-map-tip" d="M212 136 L205 140 L212 144"/>
<path class="diagram-map-line" d="M341 180.4 L205 194.5"/><path class="diagram-map-tip" d="M211.5 189.8 L205 194.5 L212.3 197.7"/>
<path class="diagram-map-line" d="M341.1 219.3 L204.9 195.8"/><path class="diagram-map-tip" d="M212.5 193.1 L204.9 195.8 L211.1 201"/>
<circle class="diagram-point" cx="55" cy="85" r="4"/>
<circle class="diagram-point" cx="55" cy="140" r="4"/>
<circle class="diagram-point" cx="55" cy="195" r="4"/>
<circle class="diagram-point" cx="200" cy="85" r="4"/>
<circle class="diagram-point" cx="200" cy="140" r="4"/>
<circle class="diagram-point" cx="200" cy="195" r="4"/>
<circle class="diagram-point" cx="345" cy="85" r="4"/>
<circle class="diagram-point" cx="345" cy="140" r="4"/>
<circle class="diagram-point" cx="345" cy="180" r="4"/>
<circle class="diagram-point" cx="345" cy="220" r="4"/>
</svg>
<span class="path-label" style="left:13.75%;top:8.8%">$X$</span>
<span class="path-label" style="left:50%;top:8.8%">$V_\sharp$</span>
<span class="path-label" style="left:86.25%;top:8.8%">$Y$</span>
<span class="path-label" style="left:31.75%;top:28.8%">$\mathit{ix}$</span>
<span class="path-label" style="left:68%;top:28.8%">$\mathit{iy}$</span>
</div>

$$\operatorname{sett}\,X\,\mathit{ix}\;\equiv\;\operatorname{sett}\,Y\,\mathit{iy}$$

</div>
<figcaption id="fig-presentations-caption">
<!--en-->
The two presentations reach the same members; `seteq`{.Agda} identifies their sets, whatever the index types
<!--zh-->
两个呈现到达相同的元素；无论索引类型如何，`seteq`{.Agda} 都把它们的集合等同起来
<!--ja-->
二つの提示は同じ要素に行き着く。添字型によらず、`seteq`{.Agda} はそれらの集合を同一視する
<!--/-->
</figcaption>
</figure>

<!--en-->
In homotopy type theory, the cumulative hierarchy is a higher inductive type with only the counterparts of `sett`{.Agda}, `seteq`{.Agda} and `trunc`{.Agda}, and the hypotheses of its path constructor use the propositional truncation. This book assumes no excluded middle, and its truth values are the null propositions. A propositional truncation is a proposition, but in general not a null one, so a membership defined from it would not be a truth value. The sheaf existential is null by construction, and the membership defined from it below is a null proposition.

The constructors `glue`{.Agda}, `glue-β`{.Agda} and `sep`{.Agda} give `V♯`{.Agda} the gluing operation of a sheaf with its two laws, and so make `V♯`{.Agda} a sheaf. By [caseSheaf](Base.DoubleNegationSheaf.html#caseSheaf){.Agda}, a set can then be defined by cases on an undecided proposition. The separation constructor also makes equality of sets a null proposition (`nullPath`{.Agda} below).

**Lemma** (`isSheafV♯`{.Agda}) `V♯`{.Agda} is a sheaf. The lemma `isSheafFrom`{.Agda} turns a gluing operation with its two laws (the gluing law and separation) into the sheaf condition. For `V♯`{.Agda}, these are the constructors `glue`{.Agda}, `glue-β`{.Agda} and `sep`{.Agda}.
<!--zh-->
在同伦类型论中，累积层级是只含 `sett`{.Agda}、`seteq`{.Agda} 与 `trunc`{.Agda} 的对应物的高阶归纳类型，其路径构造子的假设使用命题截断。本书不假设排中律，它的真值是零化命题。命题截断是命题，但一般不是零化命题，所以由它定义的成员关系不会是真值。层化存在量化按其构造就是零化的，下面由它定义的成员关系是零化命题。

构造子 `glue`{.Agda}、`glue-β`{.Agda} 与 `sep`{.Agda} 给 `V♯`{.Agda} 配上[层]{.term-ref #sheaf}的粘合运算及其两条定律，从而使 `V♯`{.Agda} 成为[层]{.term-ref #sheaf}。于是由 [caseSheaf](Base.DoubleNegationSheaf.html#caseSheaf){.Agda}，可以对一个未判定的命题分情形定义集合。分离构造子还使集合之间的相等成为零化命题 (见下面的 `nullPath`{.Agda})。

**引理** (`isSheafV♯`{.Agda}) `V♯`{.Agda} 是[层]{.term-ref #sheaf}。引理 `isSheafFrom`{.Agda} 把一个粘合运算连同它的两条定律 (粘合定律与分离) 变成[层]{.term-ref #sheaf}条件。对 `V♯`{.Agda}，它们就是构造子 `glue`{.Agda}、`glue-β`{.Agda} 与 `sep`{.Agda}。
<!--ja-->
ホモトピー型理論では、累積階層は `sett`{.Agda}、`seteq`{.Agda}、`trunc`{.Agda} に対応する構成子だけをもつ高階帰納型であり、そのパスの構成子の仮定には命題的切り詰めが使われる。本書は排中律を仮定せず、その真理値は零化命題である。命題的切り詰めは命題であるが、一般には零化命題ではないので、それから定めた帰属関係は真理値にならない。層化存在量化は構成により零化的であり、以下でそれから定める帰属関係は零化命題である。

構成子 `glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda} は、層の貼り合わせの操作とその二つの法則を `V♯`{.Agda} に与え、こうして `V♯`{.Agda} を層にする。すると [caseSheaf](Base.DoubleNegationSheaf.html#caseSheaf){.Agda} により、決定されていない命題について場合分けして集合を定義できる。分離の構成子は、集合の間の等しさも零化命題にする (下の `nullPath`{.Agda})。

**補題** (`isSheafV♯`{.Agda}) `V♯`{.Agda} は層である。補題 `isSheafFrom`{.Agda} は、貼り合わせの操作とその二つの法則 (貼り合わせの法則と分離) から層の条件を導く。`V♯`{.Agda} では、それらは構成子 `glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda} である。
<!--/-->

```agda
isSheafV♯ : isSheaf ℓ V♯
isSheafV♯ = isSheafFrom glue glue-β sep
```

<!--en-->
## Membership

Membership `A ∈ x`{.Agda} is defined by recursion on the set `x`{.Agda}, with values in the null propositions `Ω♯⁺ ℓ`{.Agda}, so each constructor of `V♯`{.Agda} needs a clause. For a presented set `sett X ix`{.Agda}, the set `A`{.Agda} is a member when it is, in the sense of the sheaf existential, a value of `ix`{.Agda}. For `seteq`{.Agda}, the memberships in the two presentations must be equal, and by `Ω♯⁺≡`{.Agda} it suffices that each implies the other. The other four constructors go to the gluing operation of the null propositions, its law, separation, and the fact that the null propositions form an h-set.

**Lemma** (`transfer`{.Agda}) Let presentations `ix : X → V♯`{.Agda} and `iy : Y → V♯`{.Agda} be such that every `ix a`{.Agda} is a value of `iy`{.Agda}, in the sense of the sheaf existential. Then every value `A`{.Agda} of `ix`{.Agda} is a value of `iy`{.Agda} in the same sense. A witness `u`{.Agda} gives `ix (u .fst) ≡ A`{.Agda}, and the covering at `u .fst`{.Agda} gives a witness `v`{.Agda} with `iy (v .fst) ≡ ix (u .fst)`{.Agda}. The composite `v .snd ∙ u .snd`{.Agda} shows that `v .fst`{.Agda} is the required index, and `bind♯`{.Agda} carries both steps through the sheaf existentials.
<!--zh-->
## 成员关系

成员关系 `A ∈ x`{.Agda} 对集合 `x`{.Agda} 递归地定义，取值于零化命题 `Ω♯⁺ ℓ`{.Agda}，所以 `V♯`{.Agda} 的每个构造子都需要一个子句。对呈现集合 `sett X ix`{.Agda}，集合 `A`{.Agda} 属于它，是指 `A`{.Agda} 在层化存在量化的意义下是 `ix`{.Agda} 的取值。对 `seteq`{.Agda}，两个呈现中的成员关系必须相等；由 `Ω♯⁺≡`{.Agda}，只需二者互相蕴涵。其余四个构造子分别送到零化命题的粘合运算、粘合定律、分离，以及零化命题构成 h-集合这一事实。

**引理** (`transfer`{.Agda}) 给定呈现 `ix : X → V♯`{.Agda} 与 `iy : Y → V♯`{.Agda}，若每个 `ix a`{.Agda} 在层化存在量化的意义下是 `iy`{.Agda} 的取值，则 `ix`{.Agda} 的每个取值 `A`{.Agda} 在同样的意义下也是 `iy`{.Agda} 的取值。见证 `u`{.Agda} 给出 `ix (u .fst) ≡ A`{.Agda}，`u .fst`{.Agda} 处的覆盖给出见证 `v`{.Agda}，使 `iy (v .fst) ≡ ix (u .fst)`{.Agda}。复合路径 `v .snd ∙ u .snd`{.Agda} 说明 `v .fst`{.Agda} 就是所需的索引，`bind♯`{.Agda} 让这两步穿过层化存在量化。
<!--ja-->
## 帰属関係

帰属 `A ∈ x`{.Agda} は集合 `x`{.Agda} についての再帰で定義され、零化命題 `Ω♯⁺ ℓ`{.Agda} に値をとる。したがって `V♯`{.Agda} の各構成子に一つずつ節が要る。提示された集合 `sett X ix`{.Agda} では、集合 `A`{.Agda} が要素であるとは、層化存在量化の意味で `A`{.Agda} が `ix`{.Agda} の値であることである。`seteq`{.Agda} では、二つの提示への帰属が等しくなければならず、`Ω♯⁺≡`{.Agda} により互いに含意すれば足りる。残りの四つの構成子は、零化命題の貼り合わせの操作、その法則、分離、そして零化命題が h-集合をなすことへ送られる。

**補題** (`transfer`{.Agda}) 提示 `ix : X → V♯`{.Agda} と `iy : Y → V♯`{.Agda} について、各 `ix a`{.Agda} が層化存在量化の意味で `iy`{.Agda} の値であるとする。このとき `ix`{.Agda} の値 `A`{.Agda} はどれも、同じ意味で `iy`{.Agda} の値である。証人 `u`{.Agda} は `ix (u .fst) ≡ A`{.Agda} を与え、`u .fst`{.Agda} での被覆は `iy (v .fst) ≡ ix (u .fst)`{.Agda} を満たす証人 `v`{.Agda} を与える。合成 `v .snd ∙ u .snd`{.Agda} は `v .fst`{.Agda} が求める添字であることを示し、`bind♯`{.Agda} がこの二段階を層化存在量化の中で進める。
<!--/-->

```agda
private
  transfer : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯} {A : V♯}
           → ((a : X) → ∥ fiber iy (ix a) ∥♯[ ℓ ]) → ∥ fiber ix A ∥♯[ ℓ ] → ∥ fiber iy A ∥♯[ ℓ ]
  transfer f t = bind♯ t λ u → bind♯ (f (u .fst)) λ v → ∣ v .fst , v .snd ∙ u .snd ∣♯
```

<!--en-->
**Definition** (`_∈_`{.Agda}) For sets `A`{.Agda} and `x`{.Agda}, define the null proposition `A ∈ x`{.Agda} by recursion on `x`{.Agda}.
<!--zh-->
**定义** (`_∈_`{.Agda}) 给定集合 `A`{.Agda} 与 `x`{.Agda}，对 `x`{.Agda} 递归地定义零化命题 `A ∈ x`{.Agda}。
<!--ja-->
**定義** (`_∈_`{.Agda}) 集合 `A`{.Agda} と `x`{.Agda} に対し、零化命題 `A ∈ x`{.Agda} を `x`{.Agda} についての再帰で定める。
<!--/-->

```agda
infix 5 _∈_
_∈_ : V♯ → V♯ → Ω♯⁺ ℓ
```

<!--en-->
For a presented set, membership is the sheaf existential of the fibre, a null proposition by `null∥∥♯`{.Agda}.
<!--zh-->
对呈现集合，成员关系是纤维的层化存在量化，由 `null∥∥♯`{.Agda} 是零化命题。
<!--ja-->
提示された集合では、帰属はファイバーの層化存在量化であり、`null∥∥♯`{.Agda} により零化命題である。
<!--/-->

```agda
A ∈ sett X ix = ∥ fiber ix A ∥♯ₚ[ ℓ ] , null∥∥♯ (fiber ix A)
```

<!--en-->
On the path constructor `seteq`{.Agda}, `transfer`{.Agda} applied to each of the two coverings gives the two implications, and `Ω♯⁺≡`{.Agda} turns them into the required path; the variable `i`{.Agda} runs along it.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，把 `transfer`{.Agda} 分别作用于两个覆盖，得到两个蕴涵，`Ω♯⁺≡`{.Agda} 再把它们变成所需的路径；变量 `i`{.Agda} 沿这条路径变动。
<!--ja-->
パスの構成子 `seteq`{.Agda} では、二つの被覆それぞれに `transfer`{.Agda} を適用して二つの含意を得て、`Ω♯⁺≡`{.Agda} がそれらを求めるパスに変える。変数 `i`{.Agda} はこのパスに沿って動く。
<!--/-->

```agda
A ∈ seteq X Y ix iy f g i =
  Ω♯⁺≡ {A = A ∈ sett X ix} {B = A ∈ sett Y iy} (transfer f) (transfer g) i
```

<!--en-->
For a glued set, `A`{.Agda} is a member when it is a member of every part `h p`{.Agda}: the gluing `glueHProp♯`{.Agda} of null propositions is the dependent function type over the proofs of `P`{.Agda}. Its law `glueHProp♯-β`{.Agda} handles `glue-β`{.Agda}.
<!--zh-->
对粘合集合，`A`{.Agda} 属于它，是指 `A`{.Agda} 属于每个部分 `h p`{.Agda}：零化命题的粘合 `glueHProp♯`{.Agda} 就是 `P`{.Agda} 的证明上的依值函数类型。它的定律 `glueHProp♯-β`{.Agda} 处理 `glue-β`{.Agda}。
<!--ja-->
貼り合わせた集合では、`A`{.Agda} が要素であるとは、すべての部分 `h p`{.Agda} の要素であることである。零化命題の貼り合わせ `glueHProp♯`{.Agda} は、`P`{.Agda} の証明の上の依存関数型だからである。その法則 `glueHProp♯-β`{.Agda} が `glue-β`{.Agda} を扱う。
<!--/-->

```agda
A ∈ glue P d h = glueHProp♯ P d (λ p → A ∈ h p)
A ∈ glue-β P d h p i = glueHProp♯-β P d (λ p → A ∈ h p) p i
```

<!--en-->
Separation goes to `sepHProp♯`{.Agda}, and `trunc`{.Agda} goes to the square that `isSetHProp♯`{.Agda} provides, because the null propositions form an h-set.
<!--zh-->
分离送到 `sepHProp♯`{.Agda}；`trunc`{.Agda} 送到 `isSetHProp♯`{.Agda} 提供的方块，因为零化命题构成 h-集合。
<!--ja-->
分離は `sepHProp♯`{.Agda} へ送られる。零化命題は h-集合をなすので、`trunc`{.Agda} は `isSetHProp♯`{.Agda} が与える正方形へ送られる。
<!--/-->

```agda
A ∈ sep P d x y k i = sepHProp♯ P d (A ∈ x) (A ∈ y) (λ p j → A ∈ k p j) i
A ∈ trunc x y p q i j =
  isSetHProp♯ ℓ (ℓ-suc ℓ) (A ∈ x) (A ∈ y) (λ k → A ∈ p k) (λ k → A ∈ q k) i j
```

<!--en-->
## Equality and the structure of sets

A [structure]{.term-ref #structure} with truth values `Ω♯⁺ ℓ`{.Agda} needs, besides membership, an equality relation valued in null propositions. Can the path equality of sets serve? Since `V♯`{.Agda} is an h-set, each path type `x ≡ y`{.Agda} is a proposition, at level `ℓ-suc ℓ`{.Agda}. It remains to show that it is null.

**Construction** (`Path♯`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, let `Path♯ x y`{.Agda} be the path type `x ≡ y`{.Agda} as a proposition, with certificate `trunc x y`{.Agda}.
<!--zh-->
## 相等与集合的结构

真值为 `Ω♯⁺ ℓ`{.Agda} 的[结构]{.term-ref #structure}除了成员关系，还需要一个取值于零化命题的相等关系。集合之间的路径相等能否充当这个关系？由于 `V♯`{.Agda} 是 h-集合，每个路径类型 `x ≡ y`{.Agda} 都是等级 `ℓ-suc ℓ`{.Agda} 上的命题。剩下要证明它是零化的。

**构造** (`Path♯`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，令 `Path♯ x y`{.Agda} 为路径类型 `x ≡ y`{.Agda} 作为命题，其证书是 `trunc x y`{.Agda}。
<!--ja-->
## 等しさと集合の構造

真理値を `Ω♯⁺ ℓ`{.Agda} にとる[構造]{.term-ref #structure}には、帰属関係のほかに、零化命題に値をとる等号関係が必要である。集合の間のパスによる等しさはその役を果たせるだろうか。`V♯`{.Agda} は h-集合なので、各パス型 `x ≡ y`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の命題である。残るのは、それが零化的であることを示すことである。

**構成** (`Path♯`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`Path♯ x y`{.Agda} を、証明書 `trunc x y`{.Agda} とともに命題とみなしたパス型 `x ≡ y`{.Agda} とする。
<!--/-->

```agda
Path♯ : V♯ → V♯ → hProp (ℓ-suc ℓ)
Path♯ x y = (x ≡ y) , trunc x y
```

<!--en-->
**Lemma** (`nullPath`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, `Path♯ x y`{.Agda} is null. Given an irrefutable `P`{.Agda} and a path from `x`{.Agda} to `y`{.Agda} under each proof of `P`{.Agda}, the separation constructor `sep`{.Agda} gives the path.
<!--zh-->
**引理** (`nullPath`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，`Path♯ x y`{.Agda} 是零化的。给定不可反驳的 `P`{.Agda}，以及在 `P`{.Agda} 的每个证明之下从 `x`{.Agda} 到 `y`{.Agda} 的路径，分离构造子 `sep`{.Agda} 给出所需的路径。
<!--ja-->
**補題** (`nullPath`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`Path♯ x y`{.Agda} は零化的である。反論不能な `P`{.Agda} と、`P`{.Agda} の各証明のもとでの `x`{.Agda} から `y`{.Agda} へのパスが与えられると、分離の構成子 `sep`{.Agda} が求めるパスを与える。
<!--/-->

```agda
nullPath : (x y : V♯) → isNull ℓ (Path♯ x y)
nullPath x y P d f = sep P d x y f
```

<!--en-->
**Construction** (`PathΩ`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, `PathΩ x y`{.Agda} is their equality as a truth value of `Ω♯⁺ ℓ`{.Agda}: the proposition `Path♯ x y`{.Agda} together with its nullness.
<!--zh-->
**构造** (`PathΩ`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，`PathΩ x y`{.Agda} 是二者的相等作为 `Ω♯⁺ ℓ`{.Agda} 的真值：命题 `Path♯ x y`{.Agda} 连同它的零化性。
<!--ja-->
**構成** (`PathΩ`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`PathΩ x y`{.Agda} は `Ω♯⁺ ℓ`{.Agda} の真理値としての両者の等しさであり、命題 `Path♯ x y`{.Agda} とその零化性の組である。
<!--/-->

```agda
PathΩ : V♯ → V♯ → Ω♯⁺ ℓ
PathΩ x y = Path♯ x y , nullPath x y
```

<!--en-->
**Lemma** (`recPath`{.Agda}) An equation between sets can be proved from a sheaf existential: if every witness in `X`{.Agda} gives a path from `u`{.Agda} to `v`{.Agda}, then so does `∥ X ∥♯[ ℓ ]`{.Agda}. This is `recΩ`{.Agda} at the truth value `PathΩ u v`{.Agda}.
<!--zh-->
**引理** (`recPath`{.Agda}) 集合之间的等式可以由层化存在量化证明：若 `X`{.Agda} 中的每个见证都给出从 `u`{.Agda} 到 `v`{.Agda} 的路径，则 `∥ X ∥♯[ ℓ ]`{.Agda} 也给出这样的路径。这就是在真值 `PathΩ u v`{.Agda} 上的 `recΩ`{.Agda}。
<!--ja-->
**補題** (`recPath`{.Agda}) 集合の間の等式は層化存在量化から証明できる。`X`{.Agda} のどの証人も `u`{.Agda} から `v`{.Agda} へのパスを与えるなら、`∥ X ∥♯[ ℓ ]`{.Agda} もそのようなパスを与える。これは真理値 `PathΩ u v`{.Agda} での `recΩ`{.Agda} である。
<!--/-->

```agda
recPath : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
recPath u v f t = recΩ (PathΩ u v) f t
```

<!--en-->
**Construction** (`𝒮̃ᵥ`{.Agda}) The hierarchy carries a structure with carrier `V♯`{.Agda} and truth values `Ω♯⁺ ℓ`{.Agda}, those of `sheafTruth`{.Agda}. They give the strong form of a claim, and the tilde in the name marks it.
<!--zh-->
**构造** (`𝒮̃ᵥ`{.Agda}) [层级]{.term-ref #hierarchy}带有一个结构，其载体是 `V♯`{.Agda}，真值是 `sheafTruth`{.Agda} 的真值 `Ω♯⁺ ℓ`{.Agda}。这些真值给出陈述的强形式，名称上的波浪号标示这一点。
<!--ja-->
**構成** (`𝒮̃ᵥ`{.Agda}) 階層は、台を `V♯`{.Agda}、真理値を `sheafTruth`{.Agda} の真理値 `Ω♯⁺ ℓ`{.Agda} とする構造をもつ。これらの真理値は主張の強い形を与え、名前のチルダがそれを示す。
<!--/-->

```agda
𝒮̃ᵥ : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
```

<!--en-->
The carrier is an h-set by `trunc`{.Agda}. The equality relation is `PathΩ`{.Agda}, and the membership relation is `_∈_`{.Agda}.
<!--zh-->
载体由 `trunc`{.Agda} 是 h-集合。相等关系是 `PathΩ`{.Agda}，成员关系是 `_∈_`{.Agda}。
<!--ja-->
台は `trunc`{.Agda} により h-集合である。等号関係は `PathΩ`{.Agda}、帰属関係は `_∈_`{.Agda} である。
<!--/-->

```agda
𝒮̃ᵥ = record
  { S      = V♯
  ; isSetS = trunc
  ; _≈ˢ_   = PathΩ
  ; _∈ˢ_   = _∈_ }
```

<!--en-->
A proof of `x ∈ y`{.Agda} is an element of its underlying type, written `x ∈ᵗ y`{.Agda} in the view `TruthView`{.Agda} of `𝒮̃ᵥ`{.Agda} through `sheafTruth`{.Agda}. The rest of the chapter states membership hypotheses in this form.
<!--zh-->
`x ∈ y`{.Agda} 的证明是它的底层类型的元素，这个类型在 `𝒮̃ᵥ`{.Agda} 经 `sheafTruth`{.Agda} 的视图 `TruthView`{.Agda} 中记作 `x ∈ᵗ y`{.Agda}。本章其余部分都以这种形式陈述成员关系的假设。
<!--ja-->
`x ∈ y`{.Agda} の証明はその基礎型の元であり、この型を、`sheafTruth`{.Agda} を通した `𝒮̃ᵥ`{.Agda} の見方 `TruthView`{.Agda} で `x ∈ᵗ y`{.Agda} と書く。本章の残りは、帰属の仮定をこの形で述べる。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
To treat the members of a set as data, we collect them into one type.

**Definition** (`Mem`{.Agda}) For a set `v`{.Agda}, the type `Mem v`{.Agda} consists of the pairs of a set `z`{.Agda} and a proof of `z ∈ᵗ v`{.Agda}. It lies in `Type (ℓ-suc ℓ)`{.Agda}, like `V♯`{.Agda} itself, whereas a presented set `sett X ix`{.Agda} indexes its members by the type `X`{.Agda} at level `ℓ`{.Agda}.
<!--zh-->
要把集合的元素当作数据处理，就把它们收集到一个类型中。

**定义** (`Mem`{.Agda}) 给定集合 `v`{.Agda}，类型 `Mem v`{.Agda} 由集合 `z`{.Agda} 与 `z ∈ᵗ v`{.Agda} 的证明所成的对构成。它与 `V♯`{.Agda} 一样位于 `Type (ℓ-suc ℓ)`{.Agda}，而呈现集合 `sett X ix`{.Agda} 用等级 `ℓ`{.Agda} 上的类型 `X`{.Agda} 索引它的元素。
<!--ja-->
集合の要素をデータとして扱うために、それらを一つの型にまとめる。

**定義** (`Mem`{.Agda}) 集合 `v`{.Agda} に対し、型 `Mem v`{.Agda} は、集合 `z`{.Agda} と `z ∈ᵗ v`{.Agda} の証明との対からなる。これは `V♯`{.Agda} と同じく `Type (ℓ-suc ℓ)`{.Agda} にある。一方、提示された集合 `sett X ix`{.Agda} は、レベル `ℓ`{.Agda} の型 `X`{.Agda} でその要素を添字づける。
<!--/-->

```agda
Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v
```

<!--en-->
**Fact** (`isProp∈ᵗ`{.Agda}) For sets `z`{.Agda} and `v`{.Agda}, `z ∈ᵗ v`{.Agda} is a proposition. It is the underlying type of the null proposition `z ∈ v`{.Agda}, and its certificate is the second component of `(z ∈ v) .fst`{.Agda}.
<!--zh-->
**事实** (`isProp∈ᵗ`{.Agda}) 给定集合 `z`{.Agda} 与 `v`{.Agda}，`z ∈ᵗ v`{.Agda} 是命题。它是零化命题 `z ∈ v`{.Agda} 的底层类型，它的证书是 `(z ∈ v) .fst`{.Agda} 的第二分量。
<!--ja-->
**事実** (`isProp∈ᵗ`{.Agda}) 集合 `z`{.Agda} と `v`{.Agda} に対し、`z ∈ᵗ v`{.Agda} は命題である。これは零化命題 `z ∈ v`{.Agda} の基礎型であり、その証明書は `(z ∈ v) .fst`{.Agda} の第二成分である。
<!--/-->

```agda
isProp∈ᵗ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ᵗ z v = (z ∈ v) .fst .snd
```

<!--en-->
## Eliminating out of the hierarchy

To prove a statement about every set, we need an [eliminator]{.term-ref #eliminator} with a case for each constructor. The proofs of this chapter eliminate only into families of propositions, as for [sheafified accessibility]{.term-ref #sheafified-accessibility}. There the path constructors need no separate case, and only the two point constructors remain. Over a path constructor, the goal is a dependent path or a dependent square in a family of propositions, and such a family has a dependent path over every path (`isProp→PathP`{.Agda}) and a dependent square over every square (`isProp→SquareP`{.Agda}).
<!--zh-->
## 从[层级]{.term-ref #hierarchy}出发的消去

要对每个集合证明一个陈述，需要一个对每个构造子都有一种情形的[消去子]{.term-ref #eliminator}。本章的证明只消去到命题族之中，与[层化可及性]{.term-ref #sheafified-accessibility}的情形一样。这时路径构造子不需要单独的情形，只剩两个点构造子。在路径构造子之上，目标是命题族中的依值路径或依值方块，而命题族在每条路径之上都有依值路径 (`isProp→PathP`{.Agda})，在每个方块之上都有依值方块 (`isProp→SquareP`{.Agda})。
<!--ja-->
## 階層からの除去

すべての集合についての主張を証明するには、各構成子に場合をもつ[除去子]{.term-ref #eliminator}が必要である。本章の証明は、[層化された到達可能性]{.term-ref #sheafified-accessibility}の場合と同じく、命題の族へだけ除去する。このときパスの構成子には別個の場合が要らず、二つの点の構成子だけが残る。パスの構成子の上では、ゴールは命題の族の中の依存パスまたは依存した正方形であり、命題の族はどのパスの上にも依存パスをもち (`isProp→PathP`{.Agda})、どの正方形の上にも依存した正方形をもつ (`isProp→SquareP`{.Agda})。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

<!--en-->
**Theorem** (`elimProp`{.Agda}) For a family `Z`{.Agda} of propositions over `V♯`{.Agda}, `Z s`{.Agda} holds for every set `s`{.Agda} as soon as two steps are given. The step `st`{.Agda} proves `Z (sett X ix)`{.Agda} from `Z (ix x)`{.Agda} for every index `x`{.Agda}, and the step `gl`{.Agda} proves `Z (glue P d h)`{.Agda} from `Z (h p)`{.Agda} for every proof `p`{.Agda}.
<!--zh-->
**定理** (`elimProp`{.Agda}) 给定 `V♯`{.Agda} 上的命题族 `Z`{.Agda}，只要给出两步，`Z s`{.Agda} 就对每个集合 `s`{.Agda} 成立。步 `st`{.Agda} 由对每个索引 `x`{.Agda} 的 `Z (ix x)`{.Agda} 证明 `Z (sett X ix)`{.Agda}；步 `gl`{.Agda} 由对每个证明 `p`{.Agda} 的 `Z (h p)`{.Agda} 证明 `Z (glue P d h)`{.Agda}。
<!--ja-->
**定理** (`elimProp`{.Agda}) `V♯`{.Agda} 上の命題の族 `Z`{.Agda} は、二つの段が与えられれば、すべての集合 `s`{.Agda} について `Z s`{.Agda} が成り立つ。段 `st`{.Agda} は、各添字 `x`{.Agda} での `Z (ix x)`{.Agda} から `Z (sett X ix)`{.Agda} を証明し、段 `gl`{.Agda} は、各証明 `p`{.Agda} での `Z (h p)`{.Agda} から `Z (glue P d h)`{.Agda} を証明する。
<!--/-->

```agda
elimProp : ∀ {ℓz} {Z : V♯ → Type ℓz} → ((s : V♯) → isProp (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix))
         → ((P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
            → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
         → (s : V♯) → Z s
```

<!--en-->
**Proof** Define `elimProp`{.Agda} constructor by constructor, as for the eliminator of sheafified accessibility. On `sett X ix`{.Agda}, apply `st`{.Agda} to the results at the sets `ix x`{.Agda}.
<!--zh-->
**证明** 与层化可及性的消去子一样，逐个构造子地定义 `elimProp`{.Agda}。在 `sett X ix`{.Agda} 上，把 `st`{.Agda} 作用于各集合 `ix x`{.Agda} 处的结果。
<!--ja-->
**証明** 層化された到達可能性の除去子と同じく、`elimProp`{.Agda} を構成子ごとに定める。`sett X ix`{.Agda} では、集合 `ix x`{.Agda} での結果に `st`{.Agda} を適用する。
<!--/-->

```agda
elimProp pZ st gl (sett X ix) = st X ix (λ x → elimProp pZ st gl (ix x))
```

<!--en-->
Over the path constructor `seteq`{.Agda}, the goal is a dependent path in `Z`{.Agda} between the results at the two presentations. Every `Z s`{.Agda} is a proposition, so `isProp→PathP`{.Agda} gives it.
<!--zh-->
在路径构造子 `seteq`{.Agda} 之上，目标是 `Z`{.Agda} 中两个呈现处的结果之间的依值路径。每个 `Z s`{.Agda} 都是命题，所以 `isProp→PathP`{.Agda} 给出这条路径。
<!--ja-->
パスの構成子 `seteq`{.Agda} の上では、ゴールは二つの提示での結果を結ぶ `Z`{.Agda} の中の依存パスである。どの `Z s`{.Agda} も命題なので、`isProp→PathP`{.Agda} がそれを与える。
<!--/-->

```agda
elimProp pZ st gl (seteq X Y ix iy f g i) =
  isProp→PathP (λ i → pZ (seteq X Y ix iy f g i))
    (st X ix (λ x → elimProp pZ st gl (ix x)))
    (st Y iy (λ y → elimProp pZ st gl (iy y))) i
```

<!--en-->
On `glue P d h`{.Agda}, apply `gl`{.Agda} to the results at the parts `h p`{.Agda}. Over `glue-β`{.Agda}, the goal is again a dependent path between propositions.
<!--zh-->
在 `glue P d h`{.Agda} 上，把 `gl`{.Agda} 作用于各部分 `h p`{.Agda} 处的结果。在 `glue-β`{.Agda} 之上，目标同样是命题之间的依值路径。
<!--ja-->
`glue P d h`{.Agda} では、部分 `h p`{.Agda} での結果に `gl`{.Agda} を適用する。`glue-β`{.Agda} の上では、ゴールはやはり命題の間の依存パスである。
<!--/-->

```agda
elimProp pZ st gl (glue P d h) = gl P d h (λ p → elimProp pZ st gl (h p))
elimProp pZ st gl (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (gl P d h (λ p → elimProp pZ st gl (h p))) (elimProp pZ st gl (h p)) i
```

<!--en-->
Over `sep`{.Agda}, likewise, `isProp→PathP`{.Agda} joins the results at the two ends.
<!--zh-->
在 `sep`{.Agda} 之上，`isProp→PathP`{.Agda} 同样连接两端的结果。
<!--ja-->
`sep`{.Agda} の上でも同様に、`isProp→PathP`{.Agda} が両端での結果を結ぶ。
<!--/-->

```agda
elimProp pZ st gl (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (elimProp pZ st gl x) (elimProp pZ st gl y) i
```

<!--en-->
Over `trunc`{.Agda}, the goal is a dependent square whose sides are the results along the two paths, and `isProp→SquareP`{.Agda} fills it.
<!--zh-->
在 `trunc`{.Agda} 之上，目标是一个依值方块，它的边是沿两条路径的结果，由 `isProp→SquareP`{.Agda} 把它填满。
<!--ja-->
`trunc`{.Agda} の上では、ゴールは二つのパスに沿った結果を辺とする依存した正方形であり、`isProp→SquareP`{.Agda} がそれを埋める。
<!--/-->

```agda
elimProp pZ st gl (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → elimProp pZ st gl x) (λ _ → elimProp pZ st gl y)
    (cong (elimProp pZ st gl) p) (cong (elimProp pZ st gl) q) i j
```

<!--en-->
For a family of null propositions, even the step for glued sets is free. Nullness says that a claim which holds under every proof of an irrefutable proposition holds outright, and the parts of a glued set are given exactly under such proofs.

**Theorem** (`elimNull`{.Agda}) For a family `Z`{.Agda} of propositions over `V♯`{.Agda} that are null for level `ℓ`{.Agda}, `Z s`{.Agda} holds for every set `s`{.Agda} as soon as the step for presented sets is given.
<!--zh-->
对零化命题族，连粘合集合的那一步也是免费的。零化性说的是：在不可反驳命题的每个证明之下成立的断言无条件成立；而粘合集合的各部分恰好是在这样的证明之下给出的。

**定理** (`elimNull`{.Agda}) 给定 `V♯`{.Agda} 上对等级 `ℓ`{.Agda} 零化的命题族 `Z`{.Agda}，只要给出呈现集合的那一步，`Z s`{.Agda} 就对每个集合 `s`{.Agda} 成立。
<!--ja-->
零化命題の族では、貼り合わせた集合の段さえ無償で得られる。零化性とは、反論不能な命題のすべての証明のもとで成り立つ主張が無条件に成り立つということであり、貼り合わせた集合の部分はまさにそのような証明のもとで与えられるからである。

**定理** (`elimNull`{.Agda}) `V♯`{.Agda} 上の、レベル `ℓ`{.Agda} について零化的な命題の族 `Z`{.Agda} は、提示された集合の段が与えられれば、すべての集合 `s`{.Agda} について `Z s`{.Agda} が成り立つ。
<!--/-->

```agda
elimNull : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((s : V♯) → isNull ℓ (Z s))
         → ((X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ Z (ix x) ⟩) → ⟨ Z (sett X ix) ⟩)
         → (s : V♯) → ⟨ Z s ⟩
```

<!--en-->
**Proof** Apply `elimProp`{.Agda} with the given step for presented sets and the step `glueCase`{.Agda} for glued sets, defined below.
<!--zh-->
**证明** 应用 `elimProp`{.Agda}：呈现集合用给定的步，粘合集合用下面定义的步 `glueCase`{.Agda}。
<!--ja-->
**証明** `elimProp`{.Agda} を適用する。提示された集合には与えられた段を、貼り合わせた集合には以下で定める段 `glueCase`{.Agda} を使う。
<!--/-->

```agda
elimNull Z n st = elimProp (λ s → ⟨ Z s ⟩isProp) st glueCase
  where
```

<!--en-->
Let `P`{.Agda}, `d`{.Agda}, `h`{.Agda} and the claims `r p`{.Agda} for the parts `h p`{.Agda} be given. Transported along `glue-β`{.Agda}, each `r p`{.Agda} becomes a claim for the glued set under the proof `p`{.Agda}. The nullness `n`{.Agda} of `Z (glue P d h)`{.Agda}, applied at `P`{.Agda}, removes the hypothesis.
<!--zh-->
给定 `P`{.Agda}、`d`{.Agda}、`h`{.Agda}，以及对各部分 `h p`{.Agda} 的断言 `r p`{.Agda}。沿 `glue-β`{.Agda} 搬运后，每个 `r p`{.Agda} 成为证明 `p`{.Agda} 之下对粘合集合的断言。再把 `Z (glue P d h)`{.Agda} 的零化性 `n`{.Agda} 应用于 `P`{.Agda}，就去掉了这个假设。
<!--ja-->
`P`{.Agda}、`d`{.Agda}、`h`{.Agda} と、部分 `h p`{.Agda} についての主張 `r p`{.Agda} が与えられたとする。`glue-β`{.Agda} に沿って輸送すると、各 `r p`{.Agda} は証明 `p`{.Agda} のもとでの貼り合わせた集合についての主張になる。`Z (glue P d h)`{.Agda} の零化性 `n`{.Agda} を `P`{.Agda} に適用すれば、この仮定が外れる。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → ⟨ Z (h p) ⟩) → ⟨ Z (glue P d h) ⟩
  glueCase P d h r = n (glue P d h) P d λ p → subst (λ s → ⟨ Z s ⟩) (sym (glue-β P d h p)) (r p)
```

<!--en-->
## Extensionality

Two sets with the same members are equal. The statement concerns two arbitrary sets, so we eliminate twice, first on one set and then on the other. Both eliminations go into null propositions, so `elimNull`{.Agda} leaves only presented sets. For two presented sets, the hypotheses supply exactly the coverings that `seteq`{.Agda} asks for.

**Construction** (`Ext`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, the proposition `Ext x y`{.Agda} says that if every member of `x`{.Agda} is a member of `y`{.Agda} and conversely, then `x ≡ y`{.Agda}. It is a proposition because its conclusion is one.
<!--zh-->
## 外延性

有相同元素的两个集合相等。这个陈述涉及两个任意的集合，所以消去两次，先对一个集合，再对另一个。两次消去都到零化命题之中，于是 `elimNull`{.Agda} 只留下呈现集合。对两个呈现集合，假设恰好提供 `seteq`{.Agda} 所要求的覆盖。

**构造** (`Ext`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，命题 `Ext x y`{.Agda} 说：若 `x`{.Agda} 的每个元素都是 `y`{.Agda} 的元素，反之亦然，则 `x ≡ y`{.Agda}。它是命题，因为它的结论是命题。
<!--ja-->
## 外延性

同じ要素をもつ二つの集合は等しい。この主張は任意の二つの集合にかかわるので、まず一方の集合について、次に他方について、二度除去する。どちらの除去も零化命題への除去なので、`elimNull`{.Agda} により提示された集合だけが残る。二つの提示された集合では、仮定がちょうど `seteq`{.Agda} の求める被覆を与える。

**構成** (`Ext`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、命題 `Ext x y`{.Agda} は、`x`{.Agda} のすべての要素が `y`{.Agda} の要素であり逆も成り立つなら `x ≡ y`{.Agda} である、と述べる。結論が命題なので、これは命題である。
<!--/-->

```agda
private
  Ext : V♯ → V♯ → hProp (ℓ-suc ℓ)
  Ext x y = (((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y)
          , isPropΠ2 λ _ _ → trunc x y
```

<!--en-->
**Lemma** (`nullExt`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, `Ext x y`{.Agda} is null. Let an irrefutable `P`{.Agda}, a proof `f p`{.Agda} of `Ext x y`{.Agda} under each proof `p`{.Agda}, and the two hypotheses `s`{.Agda} and `t`{.Agda} be given. Each `f p s t`{.Agda} is a path from `x`{.Agda} to `y`{.Agda}, and `sep`{.Agda} turns this family into one path.
<!--zh-->
**引理** (`nullExt`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，`Ext x y`{.Agda} 是零化的。给定不可反驳的 `P`{.Agda}、每个证明 `p`{.Agda} 之下 `Ext x y`{.Agda} 的证明 `f p`{.Agda}，以及两个假设 `s`{.Agda} 与 `t`{.Agda}。每个 `f p s t`{.Agda} 都是从 `x`{.Agda} 到 `y`{.Agda} 的路径，`sep`{.Agda} 把这一族路径变成一条路径。
<!--ja-->
**補題** (`nullExt`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、`Ext x y`{.Agda} は零化的である。反論不能な `P`{.Agda}、各証明 `p`{.Agda} のもとでの `Ext x y`{.Agda} の証明 `f p`{.Agda}、そして二つの仮定 `s`{.Agda} と `t`{.Agda} が与えられたとする。各 `f p s t`{.Agda} は `x`{.Agda} から `y`{.Agda} へのパスであり、`sep`{.Agda} がこのパスの族を一つのパスにする。
<!--/-->

```agda
  nullExt : (x y : V♯) → isNull ℓ (Ext x y)
  nullExt x y P d f s t = sep P d x y λ p → f p s t
```

<!--en-->
**Theorem** (`extensionality`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, if every member of `x`{.Agda} is a member of `y`{.Agda} and conversely, then `x ≡ y`{.Agda}.
<!--zh-->
**定理** (`extensionality`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，若 `x`{.Agda} 的每个元素都是 `y`{.Agda} 的元素，反之亦然，则 `x ≡ y`{.Agda}。
<!--ja-->
**定理** (`extensionality`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} について、`x`{.Agda} のすべての要素が `y`{.Agda} の要素であり、逆も成り立つなら、`x ≡ y`{.Agda} である。
<!--/-->

```agda
extensionality : (x y : V♯)
               → ((z : V♯) → z ∈ᵗ x → z ∈ᵗ y) → ((z : V♯) → z ∈ᵗ y → z ∈ᵗ x) → x ≡ y
```

<!--en-->
**Proof** For a set `x`{.Agda}, let `ExtAll x`{.Agda} say that `Ext x y`{.Agda} holds for every set `y`{.Agda}. It is the universal quantification `∀[ y ∶ V♯ ] (Ext x y , nullExt x y)`{.Agda} of `Connectives`{.Agda}, null because each instance is. Eliminate on `x`{.Agda} into `ExtAll x`{.Agda} with `elimNull`{.Agda}; only the step `settCase`{.Agda} for presented sets remains.
<!--zh-->
**证明** 对集合 `x`{.Agda}，令 `ExtAll x`{.Agda} 表示 `Ext x y`{.Agda} 对每个集合 `y`{.Agda} 成立。它是 `Connectives`{.Agda} 的全称量化 `∀[ y ∶ V♯ ] (Ext x y , nullExt x y)`{.Agda}，因为每个实例都是零化的，所以它是零化的。用 `elimNull`{.Agda} 对 `x`{.Agda} 消去到 `ExtAll x`{.Agda}，只剩呈现集合的步 `settCase`{.Agda}。
<!--ja-->
**証明** 集合 `x`{.Agda} に対し、`ExtAll x`{.Agda} を、すべての集合 `y`{.Agda} について `Ext x y`{.Agda} が成り立つという命題とする。これは `Connectives`{.Agda} の全称量化 `∀[ y ∶ V♯ ] (Ext x y , nullExt x y)`{.Agda} であり、各実例が零化的なので零化的である。`elimNull`{.Agda} で `x`{.Agda} について `ExtAll x`{.Agda} へ除去すると、提示された集合の段 `settCase`{.Agda} だけが残る。
<!--/-->

```agda
extensionality = elimNull (λ x → ExtAll x .fst) (λ x → ExtAll x .snd) settCase
  where
  open Connectives {ℓ} {ℓ-suc ℓ} using ( ∀[∶]-syntax )
  ExtAll : V♯ → Ω♯⁺ ℓ
  ExtAll x = ∀[ y ∶ V♯ ] (Ext x y , nullExt x y)
```

<!--en-->
For `sett X ix`{.Agda}, eliminate on `y`{.Agda} in the same way into `Ext (sett X ix) y`{.Agda}, so that `y`{.Agda} is a presented set `sett Y iy`{.Agda}. The member `ix a`{.Agda} belongs to `sett X ix`{.Agda} by `∣ a , refl ∣♯`{.Agda}, so the hypothesis `s`{.Agda} gives that it belongs to `sett Y iy`{.Agda}: a covering of `ix a`{.Agda} by `iy`{.Agda}. Likewise `t`{.Agda} gives the coverings in the other direction, and `seteq`{.Agda} concludes.
<!--zh-->
对 `sett X ix`{.Agda}，同样地对 `y`{.Agda} 消去到 `Ext (sett X ix) y`{.Agda}，于是 `y`{.Agda} 是呈现集合 `sett Y iy`{.Agda}。元素 `ix a`{.Agda} 由 `∣ a , refl ∣♯`{.Agda} 属于 `sett X ix`{.Agda}，所以假设 `s`{.Agda} 给出它属于 `sett Y iy`{.Agda}，这正是 `iy`{.Agda} 对 `ix a`{.Agda} 的覆盖。同样，`t`{.Agda} 给出另一方向的覆盖，由 `seteq`{.Agda} 完成证明。
<!--ja-->
`sett X ix`{.Agda} では、`y`{.Agda} についても同じように `Ext (sett X ix) y`{.Agda} へ除去し、`y`{.Agda} を提示された集合 `sett Y iy`{.Agda} とする。要素 `ix a`{.Agda} は `∣ a , refl ∣♯`{.Agda} によって `sett X ix`{.Agda} に属するので、仮定 `s`{.Agda} はそれが `sett Y iy`{.Agda} に属することを与える。これが `iy`{.Agda} による `ix a`{.Agda} の被覆である。同様に `t`{.Agda} が逆向きの被覆を与え、`seteq`{.Agda} が結論を与える。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ ExtAll (ix x) ⟩♯)
           → ⟨ ExtAll (sett X ix) ⟩♯
  settCase X ix _ = elimNull (Ext (sett X ix)) (nullExt (sett X ix)) λ Y iy _ s t →
    seteq X Y ix iy (λ a → s (ix a) ∣ a , refl ∣♯) (λ b → t (iy b) ∣ b , refl ∣♯)
```

<!--en-->
**Corollary** (`extensionalV`{.Agda}) For sets `a`{.Agda} and `b`{.Agda}, if the truth values `x ∈ a`{.Agda} and `x ∈ b`{.Agda} are equal for every set `x`{.Agda}, then `a ≡ b`{.Agda}. Transport along each of these equations gives the two implications that `extensionality`{.Agda} needs.
<!--zh-->
**推论** (`extensionalV`{.Agda}) 给定集合 `a`{.Agda} 与 `b`{.Agda}，若对每个集合 `x`{.Agda}，真值 `x ∈ a`{.Agda} 与 `x ∈ b`{.Agda} 相等，则 `a ≡ b`{.Agda}。沿这些等式搬运，就得到 `extensionality`{.Agda} 所需的两个蕴涵。
<!--ja-->
**系** (`extensionalV`{.Agda}) 集合 `a`{.Agda} と `b`{.Agda} について、すべての集合 `x`{.Agda} で真理値 `x ∈ a`{.Agda} と `x ∈ b`{.Agda} が等しいなら、`a ≡ b`{.Agda} である。これらの等式に沿って輸送すれば、`extensionality`{.Agda} が必要とする二つの含意が得られる。
<!--/-->

```agda
extensionalV : {a b : V♯} → ((x : V♯) → (x ∈ a) ≡ (x ∈ b)) → a ≡ b
extensionalV {a} {b} h =
  extensionality a b (λ z → subst ⟨_⟩♯ (h z)) (λ z → subst ⟨_⟩♯ (sym (h z)))
```

<!--en-->
## Well-foundedness of membership

The axiom of foundation makes membership well-founded, which supports induction along membership and excludes, for instance, a set that is a member of itself. Constructively, well-foundedness is stated through accessibility, here in the sense of sheafified accessibility, whose evidence also glues along irrefutable propositions. We apply the module `Sheafified`{.Agda} to the relation `_∈ᵗ_`{.Agda} on `V♯`{.Agda}, with tests at level `ℓ`{.Agda}, and call the instance `W`{.Agda}.
<!--zh-->
## 成员关系的良基性

基础公理使成员关系成为良基的：它支持沿成员关系的归纳，并且排除诸如属于自身的集合。在构造性数学中，良基性借助可及性来陈述；这里用的是层化可及性，其证据也能沿不可反驳命题粘合。我们把模块 `Sheafified`{.Agda} 应用于 `V♯`{.Agda} 上的关系 `_∈ᵗ_`{.Agda}，检验取在等级 `ℓ`{.Agda}，并把这个实例命名为 `W`{.Agda}。
<!--ja-->
## 帰属関係の整礎性

基礎の公理は帰属関係を整礎にする。これにより帰属に沿った帰納法が使え、たとえば自分自身の要素であるような集合は排除される。構成的には、整礎性は到達可能性によって述べられる。ここでは層化された到達可能性を用い、その証拠は反論不能な命題に沿っても貼り合わされる。モジュール `Sheafified`{.Agda} を `V♯`{.Agda} 上の関係 `_∈ᵗ_`{.Agda} に、検査をレベル `ℓ`{.Agda} として適用し、その実例を `W`{.Agda} と名づける。
<!--/-->

```agda
private module W = Sheafified _∈ᵗ_ ℓ
```

<!--en-->
**Theorem** (`foundationV`{.Agda}) Every set is accessible for membership: `V♯`{.Agda} with `_∈ᵗ_`{.Agda} is well-founded in the sheafified sense.
<!--zh-->
**定理** (`foundationV`{.Agda}) 每个集合对成员关系都是可及的：`V♯`{.Agda} 连同 `_∈ᵗ_`{.Agda} 在层化的意义下是良基的。
<!--ja-->
**定理** (`foundationV`{.Agda}) すべての集合は帰属に関して到達可能である。すなわち `_∈ᵗ_`{.Agda} をもつ `V♯`{.Agda} は層化された意味で整礎である。
<!--/-->

```agda
foundationV : W.WellFounded♯
```

<!--en-->
**Proof** Accessibility is a proposition (`W.isPropAcc♯`{.Agda}), so `elimProp`{.Agda} applies, with one step for presented sets and one for glued sets.
<!--zh-->
**证明** 可及性是命题 (`W.isPropAcc♯`{.Agda})，所以 `elimProp`{.Agda} 适用，呈现集合与粘合集合各有一步。
<!--ja-->
**証明** 到達可能性は命題である (`W.isPropAcc♯`{.Agda}) ので `elimProp`{.Agda} が使え、提示された集合と貼り合わせた集合に一つずつ段がある。
<!--/-->

```agda
foundationV = elimProp (λ x → W.isPropAcc♯) settCase glueCase
  where
```

<!--en-->
Let `sett X ix`{.Agda} be given, with the accessibility `ih a`{.Agda} of every `ix a`{.Agda}. By `W.acc`{.Agda}, it suffices to show that every member `y`{.Agda} is accessible. A membership `m`{.Agda} is a sheaf existential of an index `a`{.Agda} with `ix a ≡ y`{.Agda}, and the accessibility of `y`{.Agda} is null (`W.nullAcc♯`{.Agda}), so `rec♯`{.Agda} lets us assume an actual index. Then `ih`{.Agda} at that index, transported along the path, gives the accessibility of `y`{.Agda}.
<!--zh-->
给定 `sett X ix`{.Agda}，以及每个 `ix a`{.Agda} 的可及性 `ih a`{.Agda}。由 `W.acc`{.Agda}，只需证明每个元素 `y`{.Agda} 都可及。成员关系的证明 `m`{.Agda} 是满足 `ix a ≡ y`{.Agda} 的索引 `a`{.Agda} 的层化存在量化，而 `y`{.Agda} 的可及性是零化的 (`W.nullAcc♯`{.Agda})，所以 `rec♯`{.Agda} 允许我们假设有一个实际的索引。于是该索引处的 `ih`{.Agda} 沿路径搬运后，给出 `y`{.Agda} 的可及性。
<!--ja-->
`sett X ix`{.Agda} と、各 `ix a`{.Agda} の到達可能性 `ih a`{.Agda} が与えられたとする。`W.acc`{.Agda} により、すべての要素 `y`{.Agda} が到達可能であることを示せばよい。帰属の証明 `m`{.Agda} は `ix a ≡ y`{.Agda} を満たす添字 `a`{.Agda} の層化存在量化であり、`y`{.Agda} の到達可能性は零化的である (`W.nullAcc♯`{.Agda}) ので、`rec♯`{.Agda} により実際の添字を仮定できる。その添字での `ih`{.Agda} をパスに沿って輸送すれば、`y`{.Agda} の到達可能性が得られる。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯) → ((a : X) → W.Acc♯ (ix a)) → W.Acc♯ (sett X ix)
  settCase X ix ih = W.acc λ y m →
    rec♯ (W.Acc♯ y , W.isPropAcc♯) (W.nullAcc♯ y) (λ u → subst W.Acc♯ (u .snd) (ih (u .fst))) m
```

<!--en-->
Let `glue P d h`{.Agda} be given, with the accessibility `ih p`{.Agda} of every part. A member `y`{.Agda} of `glue P d h`{.Agda} is a member of every `h p`{.Agda}, so `W.access`{.Agda} gives the accessibility of `y`{.Agda} under each proof `p`{.Agda}. The gluing constructor `W.glue`{.Agda} of accessibility combines these into one piece of evidence.
<!--zh-->
给定 `glue P d h`{.Agda}，以及每个部分的可及性 `ih p`{.Agda}。`glue P d h`{.Agda} 的元素 `y`{.Agda} 是每个 `h p`{.Agda} 的元素，所以 `W.access`{.Agda} 给出每个证明 `p`{.Agda} 之下 `y`{.Agda} 的可及性。可及性的粘合构造子 `W.glue`{.Agda} 把它们合成一个证据。
<!--ja-->
`glue P d h`{.Agda} と、各部分の到達可能性 `ih p`{.Agda} が与えられたとする。`glue P d h`{.Agda} の要素 `y`{.Agda} はどの `h p`{.Agda} の要素でもあるので、`W.access`{.Agda} が各証明 `p`{.Agda} のもとでの `y`{.Agda} の到達可能性を与える。到達可能性の貼り合わせの構成子 `W.glue`{.Agda} が、それらを一つの証拠にまとめる。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → W.Acc♯ (h p)) → W.Acc♯ (glue P d h)
  glueCase P d h ih = W.acc λ y m → W.glue P d (λ p → W.access (ih p) y (m p))
```

<!--en-->
Accessibility gives recursion along membership. Recursion out of sheafified accessibility lands in a family of sheaves that are h-sets. The module below fixes such a family `Y`{.Agda} over `V♯`{.Agda}, with proofs `setY`{.Agda} and `sY`{.Agda} of the two properties, and a step `step`{.Agda} that computes a value at `x`{.Agda} from the values at its members.
<!--zh-->
可及性给出沿成员关系的递归。层化可及性的递归以取值为 h-集合的[层]{.term-ref #sheaf}族为目标。下面的模块固定 `V♯`{.Agda} 上这样的一族 `Y`{.Agda}、这两个性质的证明 `setY`{.Agda} 与 `sY`{.Agda}，以及由各元素处的值算出 `x`{.Agda} 处的值的步 `step`{.Agda}。
<!--ja-->
到達可能性は帰属に沿った再帰を与える。層化された到達可能性による再帰の行き先は、h-集合である層の族である。次のモジュールは、`V♯`{.Agda} 上のそのような族 `Y`{.Agda}、二つの性質の証明 `setY`{.Agda} と `sY`{.Agda}、そして要素での値から `x`{.Agda} での値を計算する段 `step`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓy} {Y : V♯ → Type ℓy} (setY : (x : V♯) → isSet (Y x))
         (sY : (x : V♯) → isSheaf ℓ (Y x))
         (step : (x : V♯) → ((y : V♯) → y ∈ᵗ x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The recursion `W.Rec`{.Agda} of sheafified accessibility is applied to this family under the name `R`{.Agda}.
<!--zh-->
把层化可及性的递归 `W.Rec`{.Agda} 应用于这一族，命名为 `R`{.Agda}。
<!--ja-->
層化された到達可能性の再帰 `W.Rec`{.Agda} をこの族に適用し、`R`{.Agda} と名づける。
<!--/-->

```agda
  private module R = W.Rec setY sY step
```

<!--en-->
**Construction** (`∈-rec`{.Agda}) For every set `x`{.Agda}, define `∈-rec x`{.Agda} by applying the recursion `R.rec`{.Agda} to the accessibility evidence `foundationV x`{.Agda}.
<!--zh-->
**构造** (`∈-rec`{.Agda}) 对每个集合 `x`{.Agda}，把递归 `R.rec`{.Agda} 作用于可及性证据 `foundationV x`{.Agda}，以此定义 `∈-rec x`{.Agda}。
<!--ja-->
**構成** (`∈-rec`{.Agda}) 各集合 `x`{.Agda} に対し、再帰 `R.rec`{.Agda} を到達可能性の証拠 `foundationV x`{.Agda} に適用して `∈-rec x`{.Agda} を定める。
<!--/-->

```agda
  ∈-rec : (x : V♯) → Y x
  ∈-rec x = R.rec (foundationV x)
```

<!--en-->
**Lemma** (`∈-rec-eq`{.Agda}) For every set `x`{.Agda}, the value `∈-rec x`{.Agda} is `step`{.Agda} applied to the values at the members of `x`{.Agda}. The recursion equation of sheafified accessibility gives this equation with the evidence `W.access (foundationV x) y r`{.Agda} at a member `y`{.Agda}, while `∈-rec y`{.Agda} uses `foundationV y`{.Agda}. The two pieces of evidence are equal because accessibility is a proposition (`W.isPropAcc♯`{.Agda}).
<!--zh-->
**引理** (`∈-rec-eq`{.Agda}) 对每个集合 `x`{.Agda}，值 `∈-rec x`{.Agda} 等于把 `step`{.Agda} 作用于 `x`{.Agda} 各元素处的值。层化可及性的递归方程给出这个等式，但其中元素 `y`{.Agda} 处用的是证据 `W.access (foundationV x) y r`{.Agda}，而 `∈-rec y`{.Agda} 用的是 `foundationV y`{.Agda}。由于可及性是命题 (`W.isPropAcc♯`{.Agda})，这两个证据相等。
<!--ja-->
**補題** (`∈-rec-eq`{.Agda}) 各集合 `x`{.Agda} について、値 `∈-rec x`{.Agda} は `x`{.Agda} の要素での値に `step`{.Agda} を適用したものである。層化された到達可能性の再帰の等式からこの等式が得られるが、そこでは要素 `y`{.Agda} での証拠として `W.access (foundationV x) y r`{.Agda} が使われ、一方 `∈-rec y`{.Agda} は `foundationV y`{.Agda} を使う。到達可能性は命題である (`W.isPropAcc♯`{.Agda}) ので、二つの証拠は等しい。
<!--/-->

```agda
  ∈-rec-eq : (x : V♯) → ∈-rec x ≡ step x (λ y _ → ∈-rec y)
  ∈-rec-eq x = W.RecLaw.rec-eq setY sY step (foundationV x)
    ∙ cong (step x) (funExt λ y → funExt λ r →
        cong (R.rec {y}) (W.isPropAcc♯ (W.access (foundationV x) y r) (foundationV y)))
```

</div>
</details>

<!--en-->
**Theorem** (`∈-induction`{.Agda}) Induction along membership into null propositions: for a family `Z`{.Agda} of propositions over `V♯`{.Agda} that are null for level `ℓ`{.Agda}, if `Z x`{.Agda} follows from `Z y`{.Agda} for all members `y`{.Agda} of `x`{.Agda}, then `Z x`{.Agda} holds for every set `x`{.Agda}. It is the induction of sheafified accessibility applied to `foundationV`{.Agda}.
<!--zh-->
**定理** (`∈-induction`{.Agda}) 沿成员关系到零化命题的归纳：给定 `V♯`{.Agda} 上对等级 `ℓ`{.Agda} 零化的命题族 `Z`{.Agda}，若由 `x`{.Agda} 的所有元素 `y`{.Agda} 处的 `Z y`{.Agda} 能推出 `Z x`{.Agda}，则 `Z x`{.Agda} 对每个集合 `x`{.Agda} 成立。它就是层化可及性的归纳应用于 `foundationV`{.Agda}。
<!--ja-->
**定理** (`∈-induction`{.Agda}) 帰属に沿った零化命題への帰納法。`V♯`{.Agda} 上の、レベル `ℓ`{.Agda} について零化的な命題の族 `Z`{.Agda} について、`x`{.Agda} のすべての要素 `y`{.Agda} での `Z y`{.Agda} から `Z x`{.Agda} が従うなら、すべての集合 `x`{.Agda} について `Z x`{.Agda} が成り立つ。これは層化された到達可能性の帰納法を `foundationV`{.Agda} に適用したものである。
<!--/-->

```agda
∈-induction : ∀ {ℓz} (Z : V♯ → hProp ℓz) → ((x : V♯) → isNull ℓ (Z x))
            → ((x : V♯) → ((y : V♯) → y ∈ᵗ x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : V♯) → ⟨ Z x ⟩
∈-induction = W.induction foundationV
```

<!--en-->
**Corollary** (`∈-irrefl`{.Agda}) No set is a member of itself: for every set `A`{.Agda}, `A ∈ᵗ A`{.Agda} is refuted. A refutation is null, so `∈-induction`{.Agda} applies to the family `Irr`{.Agda} of these refutations. In the induction step, let a membership `m : x ∈ᵗ x`{.Agda} be given. Then `x`{.Agda} is one of its own members, and the induction hypothesis at `x`{.Agda}, applied to `m`{.Agda}, refutes `m`{.Agda}.
<!--zh-->
**推论** (`∈-irrefl`{.Agda}) 没有集合属于它自身：对每个集合 `A`{.Agda}，`A ∈ᵗ A`{.Agda} 被反驳。反驳是零化的，所以 `∈-induction`{.Agda} 适用于这些反驳构成的族 `Irr`{.Agda}。在归纳步骤中，给定成员关系的证明 `m : x ∈ᵗ x`{.Agda}。这时 `x`{.Agda} 是它自己的元素，于是 `x`{.Agda} 处的归纳假设作用于 `m`{.Agda}，就反驳了 `m`{.Agda}。
<!--ja-->
**系** (`∈-irrefl`{.Agda}) どの集合も自分自身の要素ではない。すなわち各集合 `A`{.Agda} について `A ∈ᵗ A`{.Agda} は反証される。反証は零化的なので、これらの反証の族 `Irr`{.Agda} に `∈-induction`{.Agda} が使える。帰納法の段で、帰属の証明 `m : x ∈ᵗ x`{.Agda} が与えられたとする。このとき `x`{.Agda} は自分自身の要素なので、`x`{.Agda} での帰納法の仮定を `m`{.Agda} に適用すると `m`{.Agda} が反証される。
<!--/-->

```agda
∈-irrefl : (A : V♯) → A ∈ᵗ A → ⊥₀
∈-irrefl = ∈-induction Irr (λ x P d f m → d λ p → f p m) λ x ih m → ih x m m
  where
  Irr : V♯ → hProp (ℓ-suc ℓ)
  Irr x = (x ∈ᵗ x → ⊥₀) , isPropΠ λ _ → isProp⊥
```

<!--en-->
## Equality is small

Equality of sets and membership are propositions at level `ℓ-suc ℓ`{.Agda}, one level above the index types. Do they have small copies at level `ℓ`{.Agda}? For equality, we compare two sets through their presentations. For presented sets, the comparison asks that every index of one set have a counterpart in the other whose value is comparable with its own value, and conversely. Such a comparison is called a [bisimulation]{.term-intro #bisimulation}.

The obvious way to say that a counterpart exists is the sheaf existential, but it lies at level `ℓ-suc ℓ`{.Agda}, because its gluing constructor quantifies over `hProp ℓ`{.Agda}. The double negation `¬¬♯`{.Agda} of the existence stays at level `ℓ`{.Agda} and is again a null proposition. The bisimulation therefore takes values in the small truth values `Ω♯ ℓ`{.Agda}, the propositions at level `ℓ`{.Agda} that are null for irrefutable propositions at the same level. The index types lie at that level too, so `¬¬→∥∥♯₀`{.Agda} turns the double negation back into the sheaf existential that `seteq`{.Agda} requires.

We first collect the operations on small truth values, then define the bisimulation of a presented set to an arbitrary set, then the bisimulation of two arbitrary sets, and finally prove that it is equivalent to equality.
<!--zh-->
## 相等是小的

集合之间的相等与成员关系都是等级 `ℓ-suc ℓ`{.Agda} 上的命题，比索引类型高一级。它们在等级 `ℓ`{.Agda} 上有小副本吗？对相等，我们通过呈现来比较两个集合。对呈现集合，这种比较要求一个集合的每个索引在另一个集合中都有对应者，其取值与原索引的取值可以比较，反之亦然。这样的比较称为[互模拟]{.term-intro #bisimulation}。

表达「存在对应者」最直接的方式是层化存在量化，但它位于等级 `ℓ-suc ℓ`{.Agda}，因为它的粘合构造子对 `hProp ℓ`{.Agda} 量化。存在的双重否定 `¬¬♯`{.Agda} 则留在等级 `ℓ`{.Agda}，并且仍是零化命题。因此互模拟取值于小真值 `Ω♯ ℓ`{.Agda}，即对同一等级的不可反驳命题零化的、等级 `ℓ`{.Agda} 上的命题。索引类型也位于这一等级，所以 `¬¬→∥∥♯₀`{.Agda} 能把双重否定变回 `seteq`{.Agda} 所要求的层化存在量化。

我们先汇集小真值上的运算，再定义呈现集合到任意集合的互模拟，然后定义任意两个集合的互模拟，最后证明它等价于相等。
<!--ja-->
## 等しさは小さい

集合の間の等しさと帰属は、添字型より一つ上のレベル `ℓ-suc ℓ`{.Agda} の命題である。それらはレベル `ℓ`{.Agda} に小さな複製をもつだろうか。等しさについては、二つの集合をその提示を通して比べる。提示された集合では、この比較は、一方の集合の各添字が他方に対応者をもち、その値がもとの添字の値と比較できること、そして逆も成り立つことを求める。このような比較を[双模倣]{.term-intro #bisimulation}と呼ぶ。

対応者が存在することを表す素直な方法は層化存在量化であるが、それはレベル `ℓ-suc ℓ`{.Agda} にある。その貼り合わせの構成子が `hProp ℓ`{.Agda} について量化するからである。存在の二重否定 `¬¬♯`{.Agda} はレベル `ℓ`{.Agda} にとどまり、やはり零化命題である。したがって双模倣は小さな真理値 `Ω♯ ℓ`{.Agda}、すなわち同じレベルの反論不能な命題について零化的な、レベル `ℓ`{.Agda} の命題に値をとる。添字型もこのレベルにあるので、`¬¬→∥∥♯₀`{.Agda} は二重否定を `seteq`{.Agda} の求める層化存在量化へ戻せる。

まず小さな真理値の上の演算を集め、次に提示された集合から任意の集合への双模倣を定め、続いて任意の二つの集合の双模倣を定め、最後にそれが等しさと同値であることを証明する。
<!--/-->

<!--en-->
### Small truth values

The bisimulation is defined by recursion into `Ω♯ ℓ`{.Agda}, so it needs the gluing operation of the small truth values, its law and separation. These are `glueHProp♯`{.Agda}, `glueHProp♯-β`{.Agda} and `sepHProp♯`{.Agda} with both levels at `ℓ`{.Agda}. The level `ℓ-max ℓ ℓ`{.Agda} of the underlying proposition reduces to `ℓ`{.Agda}, so Agda cannot recover the two levels from `Ω♯ ℓ`{.Agda}, and we fix them once in private names.

**Construction** (`glue₀`{.Agda} `glue₀-β`{.Agda}) Small truth values glue along irrefutable propositions at level `ℓ`{.Agda}.

- `glue₀`{.Agda} glues a family of small truth values over an irrefutable `⟨ P ⟩`{.Agda}.
- `glue₀-β`{.Agda} is the gluing law: the glued value equals each member of the family.
<!--zh-->
### 小真值

互模拟是到 `Ω♯ ℓ`{.Agda} 的递归，所以需要小真值的粘合运算、粘合定律与分离。它们是两个等级都取 `ℓ`{.Agda} 的 `glueHProp♯`{.Agda}、`glueHProp♯-β`{.Agda} 与 `sepHProp♯`{.Agda}。底层命题的等级 `ℓ-max ℓ ℓ`{.Agda} 化简为 `ℓ`{.Agda}，所以 Agda 无法从 `Ω♯ ℓ`{.Agda} 恢复这两个等级，我们用私有的名字一次性固定它们。

**构造** (`glue₀`{.Agda} `glue₀-β`{.Agda}) 小真值沿等级 `ℓ`{.Agda} 上的不可反驳命题粘合。

- `glue₀`{.Agda} 粘合不可反驳的 `⟨ P ⟩`{.Agda} 上的一族小真值。
- `glue₀-β`{.Agda} 是粘合定律：粘合所得的值等于族中的每个成员。
<!--ja-->
### 小さな真理値

双模倣は `Ω♯ ℓ`{.Agda} への再帰で定義されるので、小さな真理値の貼り合わせの操作、その法則、分離が必要である。これらは、二つのレベルをともに `ℓ`{.Agda} とした `glueHProp♯`{.Agda}、`glueHProp♯-β`{.Agda}、`sepHProp♯`{.Agda} である。基礎となる命題のレベル `ℓ-max ℓ ℓ`{.Agda} は `ℓ`{.Agda} に簡約されるので、Agda は `Ω♯ ℓ`{.Agda} から二つのレベルを復元できない。そこで私的な名前で一度だけ固定する。

**構成** (`glue₀`{.Agda} `glue₀-β`{.Agda}) 小さな真理値は、レベル `ℓ`{.Agda} の反論不能な命題に沿って貼り合わされる。

- `glue₀`{.Agda} は、反論不能な `⟨ P ⟩`{.Agda} の上の小さな真理値の族を貼り合わせる。
- `glue₀-β`{.Agda} は貼り合わせの法則であり、貼り合わせた値は族の各成員に等しい。
<!--/-->

```agda
private
  glue₀ : (P : hProp ℓ) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Ω♯ ℓ) → Ω♯ ℓ
  glue₀ = glueHProp♯ {ℓ} {ℓ}
  glue₀-β : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Ω♯ ℓ) (p : ⟨ P ⟩) → glue₀ P d h ≡ h p
  glue₀-β = glueHProp♯-β {ℓ} {ℓ}
```

<!--en-->
**Construction** (`sep₀`{.Agda}) Separation for small truth values: two of them that are equal under an irrefutable hypothesis at level `ℓ`{.Agda} are equal.
<!--zh-->
**构造** (`sep₀`{.Agda}) 小真值的分离：在等级 `ℓ`{.Agda} 上的不可反驳假设之下相等的两个小真值相等。
<!--ja-->
**構成** (`sep₀`{.Agda}) 小さな真理値の分離。レベル `ℓ`{.Agda} の反論不能な仮定のもとで等しい二つの小さな真理値は等しい。
<!--/-->

```agda
  sep₀ : (P : hProp ℓ) → isIrrefutable ⟨ P ⟩ → (A B : Ω♯ ℓ) → (⟨ P ⟩ → A ≡ B) → A ≡ B
  sep₀ = sepHProp♯ {ℓ} {ℓ}
```

<!--en-->
The connectives need no new definitions. Existence is the reflection `¬¬♯`{.Agda} of the chapter on internal classical logic: for a type `A`{.Agda} at level `ℓ`{.Agda}, `¬¬♯ A`{.Agda} is the double negation `isIrrefutable A`{.Agda}, a small truth value because refutations are null. Conjunction and universal quantification are `_∧_`{.Agda} and `∀[∶]-syntax`{.Agda} of `Connectives`{.Agda} with both levels at `ℓ`{.Agda}.
<!--zh-->
联结词不需要新的定义。存在取内部经典逻辑一章的反射 `¬¬♯`{.Agda}：对等级 `ℓ`{.Agda} 上的类型 `A`{.Agda}，`¬¬♯ A`{.Agda} 是双重否定 `isIrrefutable A`{.Agda}，因为反驳是零化的，所以它是小真值。合取与全称量化是两个等级都取 `ℓ`{.Agda} 时 `Connectives`{.Agda} 的 `_∧_`{.Agda} 与 `∀[∶]-syntax`{.Agda}。
<!--ja-->
論理結合子に新しい定義は要らない。存在は、内部古典論理の章の反射 `¬¬♯`{.Agda} でとる。レベル `ℓ`{.Agda} の型 `A`{.Agda} に対し、`¬¬♯ A`{.Agda} は二重否定 `isIrrefutable A`{.Agda} であり、反証は零化的なので小さな真理値である。連言と全称量化は、二つのレベルをともに `ℓ`{.Agda} とした `Connectives`{.Agda} の `_∧_`{.Agda} と `∀[∶]-syntax`{.Agda} である。
<!--/-->

```agda
open Connectives {ℓ} {ℓ} using ( _∧_; ∀[∶]-syntax )
```

<!--en-->
### Bisimulation from a presented set

The bisimulation `x ~ y`{.Agda} recurses on both sets. For a presented first set `sett X ix`{.Agda}, the recursion on the first set has already defined the relations `ix a ~_`{.Agda} for the indices `a`{.Agda}, and it remains to recurse on the second set. The module `Inner`{.Agda} does this for an index type `X`{.Agda} and any family `r`{.Agda} of relations from `V♯`{.Agda} to the small truth values, which will be `λ a → ix a ~_`{.Agda}.
<!--zh-->
### 从呈现集合出发的互模拟

互模拟 `x ~ y`{.Agda} 对两个集合都递归。对呈现的第一个集合 `sett X ix`{.Agda}，对第一个集合的递归已经为各索引 `a`{.Agda} 定义了关系 `ix a ~_`{.Agda}，剩下的是对第二个集合递归。模块 `Inner`{.Agda} 对索引类型 `X`{.Agda} 以及任意一族从 `V♯`{.Agda} 到小真值的关系 `r`{.Agda} 做这件事；这一族将是 `λ a → ix a ~_`{.Agda}。
<!--ja-->
### 提示された集合からの双模倣

双模倣 `x ~ y`{.Agda} は両方の集合について再帰する。第一の集合が提示された集合 `sett X ix`{.Agda} のとき、第一の集合についての再帰が各添字 `a`{.Agda} の関係 `ix a ~_`{.Agda} をすでに定めており、残るのは第二の集合についての再帰である。モジュール `Inner`{.Agda} は、添字型 `X`{.Agda} と、`V♯`{.Agda} から小さな真理値への関係の任意の族 `r`{.Agda} についてこれを行う。この族は後に `λ a → ix a ~_`{.Agda} となる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Inner (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Rel`{.Agda}) For a presentation `iy`{.Agda} indexed by `Y`{.Agda}, `Rel Y iy`{.Agda} is the conjunction of two clauses. The first says that every index `x`{.Agda} of `X`{.Agda} has, up to double negation, a counterpart `y`{.Agda} with `r x (iy y)`{.Agda}. The second says that every index `y`{.Agda} of `Y`{.Agda} has such a counterpart `x`{.Agda}.
<!--zh-->
**构造** (`Rel`{.Agda}) 给定由 `Y`{.Agda} 索引的呈现 `iy`{.Agda}，`Rel Y iy`{.Agda} 是两个子句的合取。第一个子句说 `X`{.Agda} 的每个索引 `x`{.Agda} 在双重否定的意义下都有对应者 `y`{.Agda}，使 `r x (iy y)`{.Agda}；第二个子句说 `Y`{.Agda} 的每个索引 `y`{.Agda} 都有这样的对应者 `x`{.Agda}。
<!--ja-->
**構成** (`Rel`{.Agda}) `Y`{.Agda} で添字づけられた提示 `iy`{.Agda} に対し、`Rel Y iy`{.Agda} は二つの節の連言である。第一の節は、`X`{.Agda} の各添字 `x`{.Agda} が、二重否定の意味で、`r x (iy y)`{.Agda} を満たす対応者 `y`{.Agda} をもつことを述べる。第二の節は、`Y`{.Agda} の各添字 `y`{.Agda} がそのような対応者 `x`{.Agda} をもつことを述べる。
<!--/-->

```agda
  Rel : (Y : Type ℓ) (iy : Y → V♯) → Ω♯ ℓ
  Rel Y iy = (∀[ x ∶ X ] ¬¬♯ (Σ[ y ∶ Y ] ⟨ r x (iy y) ⟩♯))
           ∧ (∀[ y ∶ Y ] ¬¬♯ (Σ[ x ∶ X ] ⟨ r x (iy y) ⟩♯))
```

<!--en-->
Different presentations of the same set must give the same truth value, as in the definition of membership.

**Lemma** (`transferRel`{.Agda}) If the presentations `iy`{.Agda} and `iy'`{.Agda} cover each other as in `seteq`{.Agda}, then `Rel Y iy`{.Agda} implies `Rel Y' iy'`{.Agda}.
<!--zh-->
与成员关系的定义一样，同一个集合的不同呈现必须给出同一个真值。

**引理** (`transferRel`{.Agda}) 若呈现 `iy`{.Agda} 与 `iy'`{.Agda} 像 `seteq`{.Agda} 中那样相互覆盖，则 `Rel Y iy`{.Agda} 蕴涵 `Rel Y' iy'`{.Agda}。
<!--ja-->
帰属関係の定義と同じく、同じ集合の異なる提示は同じ真理値を与えなければならない。

**補題** (`transferRel`{.Agda}) 提示 `iy`{.Agda} と `iy'`{.Agda} が `seteq`{.Agda} のように互いに被覆しあうなら、`Rel Y iy`{.Agda} は `Rel Y' iy'`{.Agda} を含意する。
<!--/-->

```agda
  transferRel : {Y Y' : Type ℓ} {iy : Y → V♯} {iy' : Y' → V♯}
           → ((y : Y) → ∥ fiber iy' (iy y) ∥♯[ ℓ ])
           → ((y' : Y') → ∥ fiber iy (iy' y') ∥♯[ ℓ ])
           → ⟨ Rel Y iy ⟩♯ → ⟨ Rel Y' iy' ⟩♯
```

<!--en-->
**Proof** Let the coverings `f`{.Agda} and `g`{.Agda} and the two clauses `a`{.Agda} and `b`{.Agda} for `Y`{.Agda} be given. We build the two clauses `a'`{.Agda} and `b'`{.Agda} for `Y'`{.Agda}.
<!--zh-->
**证明** 给定覆盖 `f`{.Agda} 与 `g`{.Agda}，以及 `Y`{.Agda} 的两个子句 `a`{.Agda} 与 `b`{.Agda}。我们构造 `Y'`{.Agda} 的两个子句 `a'`{.Agda} 与 `b'`{.Agda}。
<!--ja-->
**証明** 被覆 `f`{.Agda} と `g`{.Agda}、そして `Y`{.Agda} についての二つの節 `a`{.Agda} と `b`{.Agda} が与えられたとする。`Y'`{.Agda} についての二つの節 `a'`{.Agda} と `b'`{.Agda} を作る。
<!--/-->

```agda
  transferRel {Y} {Y'} {iy} {iy'} f g (a , b) = a' , b'
    where
```

<!--en-->
For the first clause, let an index `x`{.Agda} and a refutation `k`{.Agda} of its counterparts in `Y'`{.Agda} be given; the goal is a contradiction. By the clause `a x`{.Agda}, it suffices to refute every counterpart `u`{.Agda} of `x`{.Agda} in `Y`{.Agda}. The covering `f`{.Agda} gives, in the sense of the sheaf existential, an index `y'`{.Agda} with `iy' y' ≡ iy (u .fst)`{.Agda}. Transported along this path, `u`{.Agda} makes `y'`{.Agda} a counterpart in `Y'`{.Agda}, which `k`{.Agda} refutes. Thus `absurd♯`{.Agda} refutes the covering, and with it `u`{.Agda}.
<!--zh-->
对第一个子句，给定索引 `x`{.Agda} 以及对它在 `Y'`{.Agda} 中的对应者的反驳 `k`{.Agda}；目标是矛盾。由子句 `a x`{.Agda}，只需反驳 `x`{.Agda} 在 `Y`{.Agda} 中的每个对应者 `u`{.Agda}。覆盖 `f`{.Agda} 在层化存在量化的意义下给出索引 `y'`{.Agda}，使 `iy' y' ≡ iy (u .fst)`{.Agda}。沿这条路径搬运后，`u`{.Agda} 使 `y'`{.Agda} 成为 `Y'`{.Agda} 中的对应者，而 `k`{.Agda} 反驳了它。因此 `absurd♯`{.Agda} 反驳了这个覆盖，从而反驳了 `u`{.Agda}。
<!--ja-->
第一の節について、添字 `x`{.Agda} と、`Y'`{.Agda} におけるその対応者の反証 `k`{.Agda} が与えられたとする。ゴールは矛盾である。節 `a x`{.Agda} により、`Y`{.Agda} における `x`{.Agda} の対応者 `u`{.Agda} をすべて反証すればよい。被覆 `f`{.Agda} は、層化存在量化の意味で、`iy' y' ≡ iy (u .fst)`{.Agda} を満たす添字 `y'`{.Agda} を与える。このパスに沿って輸送すると、`u`{.Agda} により `y'`{.Agda} は `Y'`{.Agda} における対応者となり、`k`{.Agda} がそれを反証する。したがって `absurd♯`{.Agda} が被覆を反証し、それとともに `u`{.Agda} を反証する。
<!--/-->

```agda
    a' : (x : X) → ⟨ ¬¬♯ (Σ[ y' ∶ Y' ] ⟨ r x (iy' y') ⟩♯) ⟩♯
    a' x k = a x (λ u → absurd♯
      (λ v → k (v .fst , subst (λ w → ⟨ r x w ⟩♯) (sym (v .snd)) (u .snd))) (f (u .fst)))
```

<!--en-->
For the second clause, let an index `y'`{.Agda} of `Y'`{.Agda} and a refutation `k`{.Agda} of its counterparts be given. The covering `g`{.Agda} gives, in the sense of the sheaf existential, an index `y`{.Agda} of `Y`{.Agda} with the same value, so it suffices to refute every such `y`{.Agda}. The clause `b y`{.Agda} does so: every counterpart of `y`{.Agda} is, after transport, a counterpart of `y'`{.Agda}, which `k`{.Agda} refutes.
<!--zh-->
对第二个子句，给定 `Y'`{.Agda} 的索引 `y'`{.Agda} 以及对它的对应者的反驳 `k`{.Agda}。覆盖 `g`{.Agda} 在层化存在量化的意义下给出 `Y`{.Agda} 中取值相同的索引 `y`{.Agda}，所以只需反驳每个这样的 `y`{.Agda}。子句 `b y`{.Agda} 做到这一点：`y`{.Agda} 的每个对应者经搬运后都是 `y'`{.Agda} 的对应者，而 `k`{.Agda} 反驳了它。
<!--ja-->
第二の節について、`Y'`{.Agda} の添字 `y'`{.Agda} と、その対応者の反証 `k`{.Agda} が与えられたとする。被覆 `g`{.Agda} は、層化存在量化の意味で、同じ値をもつ `Y`{.Agda} の添字 `y`{.Agda} を与えるので、そのような `y`{.Agda} をすべて反証すればよい。それを行うのが節 `b y`{.Agda} である。`y`{.Agda} の対応者はどれも、輸送すれば `y'`{.Agda} の対応者になり、`k`{.Agda} がそれを反証する。
<!--/-->

```agda
    b' : (y' : Y') → ⟨ ¬¬♯ (Σ[ x ∶ X ] ⟨ r x (iy' y') ⟩♯) ⟩♯
    b' y' k = absurd♯
      (λ v → b (v .fst) (λ u →
        k (u .fst , subst (λ w → ⟨ r (u .fst) w ⟩♯) (v .snd) (u .snd)))) (g y')
```

<!--en-->
**Definition** (`inner`{.Agda}) For a set `y`{.Agda}, define the small truth value `inner y`{.Agda} by recursion on `y`{.Agda}. For a presented set it is `Rel`{.Agda}.
<!--zh-->
**定义** (`inner`{.Agda}) 给定集合 `y`{.Agda}，对 `y`{.Agda} 递归地定义小真值 `inner y`{.Agda}。对呈现集合，它就是 `Rel`{.Agda}。
<!--ja-->
**定義** (`inner`{.Agda}) 集合 `y`{.Agda} に対し、小さな真理値 `inner y`{.Agda} を `y`{.Agda} についての再帰で定める。提示された集合では、それは `Rel`{.Agda} である。
<!--/-->

```agda
  inner : V♯ → Ω♯ ℓ
  inner (sett Y iy) = Rel Y iy
```

<!--en-->
On the path constructor `seteq`{.Agda}, `transferRel`{.Agda} gives the implications in both directions, and `Ω♯≡`{.Agda} gives the path.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，`transferRel`{.Agda} 给出两个方向的蕴涵，`Ω♯≡`{.Agda} 给出路径。
<!--ja-->
パスの構成子 `seteq`{.Agda} では、`transferRel`{.Agda} が両向きの含意を与え、`Ω♯≡`{.Agda} がパスを与える。
<!--/-->

```agda
  inner (seteq Y Y' iy iy' f g i) =
    Ω♯≡ {A = Rel Y iy} {B = Rel Y' iy'} (transferRel f g) (transferRel g f) i
```

<!--en-->
The other four constructors go to the gluing `glue₀`{.Agda}, its law, separation `sep₀`{.Agda}, and the h-set structure `isSetHProp♯`{.Agda} of the small truth values.
<!--zh-->
其余四个构造子分别送到小真值的粘合 `glue₀`{.Agda}、它的定律、分离 `sep₀`{.Agda}，以及 h-集合结构 `isSetHProp♯`{.Agda}。
<!--ja-->
残りの四つの構成子は、小さな真理値の貼り合わせ `glue₀`{.Agda}、その法則、分離 `sep₀`{.Agda}、そして h-集合の構造 `isSetHProp♯`{.Agda} へ送られる。
<!--/-->

```agda
  inner (glue P d h) = glue₀ P d (λ p → inner (h p))
  inner (glue-β P d h p i) = glue₀-β P d (λ p → inner (h p)) p i
  inner (sep P d x y k i) = sep₀ P d (inner x) (inner y) (λ p j → inner (k p j)) i
  inner (trunc x y p q i j) =
    isSetHProp♯ ℓ ℓ (inner x) (inner y) (λ k → inner (p k)) (λ k → inner (q k)) i j
```

</div>
</details>

<!--en-->
The first set may also change its presentation, and the family `r`{.Agda} changes with it. Two families `r`{.Agda} and `r'`{.Agda} over index types `X`{.Agda} and `X'`{.Agda} give the same relation when they cover each other. That is, in the sense of the sheaf existential, every `r x`{.Agda} equals some `r' x'`{.Agda}, and conversely. The module `InnerExt`{.Agda} fixes the two families with the covering hypotheses `H`{.Agda} and `H'`{.Agda}.
<!--zh-->
第一个集合也可以改变它的呈现，这时族 `r`{.Agda} 随之改变。索引类型 `X`{.Agda} 与 `X'`{.Agda} 上的两族 `r`{.Agda} 与 `r'`{.Agda}，若在层化存在量化的意义下相互覆盖，即每个 `r x`{.Agda} 都等于某个 `r' x'`{.Agda}，反之亦然，则它们给出同一个关系。模块 `InnerExt`{.Agda} 固定这两族以及覆盖假设 `H`{.Agda} 与 `H'`{.Agda}。
<!--ja-->
第一の集合もその提示を変えうるので、そのとき族 `r`{.Agda} も変わる。添字型 `X`{.Agda} と `X'`{.Agda} の上の二つの族 `r`{.Agda} と `r'`{.Agda} は、層化存在量化の意味で互いに被覆しあうなら、すなわち各 `r x`{.Agda} がある `r' x'`{.Agda} に等しく、逆も成り立つなら、同じ関係を与える。モジュール `InnerExt`{.Agda} は、二つの族と被覆の仮定 `H`{.Agda} と `H'`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module InnerExt (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω♯ ℓ) (H : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ]) (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`fwd`{.Agda}) For a presentation `iy`{.Agda}, the clauses `(a , b)`{.Agda} for `r`{.Agda} imply the clauses `a'`{.Agda} and `b'`{.Agda} for `r'`{.Agda}.
<!--zh-->
**引理** (`fwd`{.Agda}) 给定呈现 `iy`{.Agda}，`r`{.Agda} 的子句 `(a , b)`{.Agda} 蕴涵 `r'`{.Agda} 的子句 `a'`{.Agda} 与 `b'`{.Agda}。
<!--ja-->
**補題** (`fwd`{.Agda}) 提示 `iy`{.Agda} に対し、`r`{.Agda} についての節 `(a , b)`{.Agda} は、`r'`{.Agda} についての節 `a'`{.Agda} と `b'`{.Agda} を含意する。
<!--/-->

```agda
  fwd : (Y : Type ℓ) (iy : Y → V♯) → ⟨ Inner.Rel X r Y iy ⟩♯ → ⟨ Inner.Rel X' r' Y iy ⟩♯
  fwd Y iy (a , b) = a' , b'
    where
```

<!--en-->
Let an index `x'`{.Agda} of `X'`{.Agda} and a refutation `k`{.Agda} of its counterparts be given. In the sense of the sheaf existential, the covering `H' x'`{.Agda} gives an index `x`{.Agda} with `r x ≡ r' x'`{.Agda}. Every counterpart that `a x`{.Agda} provides for `x`{.Agda} is, transported along this path, a counterpart of `x'`{.Agda}, which `k`{.Agda} refutes. So `a x`{.Agda} yields a contradiction for each such `x`{.Agda}, and `absurd♯`{.Agda} refutes the covering.
<!--zh-->
给定 `X'`{.Agda} 的索引 `x'`{.Agda} 以及对它的对应者的反驳 `k`{.Agda}。覆盖 `H' x'`{.Agda} 在层化存在量化的意义下给出索引 `x`{.Agda}，使 `r x ≡ r' x'`{.Agda}。`a x`{.Agda} 为 `x`{.Agda} 提供的每个对应者，沿这条路径搬运后都是 `x'`{.Agda} 的对应者，而 `k`{.Agda} 反驳了它。于是对每个这样的 `x`{.Agda}，`a x`{.Agda} 都导出矛盾，`absurd♯`{.Agda} 反驳了这个覆盖。
<!--ja-->
`X'`{.Agda} の添字 `x'`{.Agda} と、その対応者の反証 `k`{.Agda} が与えられたとする。被覆 `H' x'`{.Agda} は、層化存在量化の意味で、`r x ≡ r' x'`{.Agda} を満たす添字 `x`{.Agda} を与える。`a x`{.Agda} が `x`{.Agda} に与える対応者はどれも、このパスに沿って輸送すれば `x'`{.Agda} の対応者であり、`k`{.Agda} がそれを反証する。したがってそのような各 `x`{.Agda} について `a x`{.Agda} から矛盾が導かれ、`absurd♯`{.Agda} が被覆を反証する。
<!--/-->

```agda
    a' : (x' : X') → ⟨ ¬¬♯ (Σ[ y ∶ Y ] ⟨ r' x' (iy y) ⟩♯) ⟩♯
    a' x' k = absurd♯
      (λ v → a (v .fst) (λ u →
        k (u .fst , subst (λ R → ⟨ R (iy (u .fst)) ⟩♯) (v .snd) (u .snd))))
      (H' x')
```

<!--en-->
Let an index `y`{.Agda} of `Y`{.Agda} and a refutation `k`{.Agda} of its counterparts in `X'`{.Agda} be given. The clause `b y`{.Agda} reduces the goal to refuting every counterpart `u`{.Agda} of `y`{.Agda} in `X`{.Agda}. The covering `H (u .fst)`{.Agda} gives an index `x'`{.Agda} with `r' x' ≡ r (u .fst)`{.Agda}, which after transport is a counterpart of `y`{.Agda} in `X'`{.Agda}. Then `k`{.Agda} refutes it, and `absurd♯`{.Agda} refutes the covering.
<!--zh-->
给定 `Y`{.Agda} 的索引 `y`{.Agda} 以及对它在 `X'`{.Agda} 中的对应者的反驳 `k`{.Agda}。子句 `b y`{.Agda} 把目标化为反驳 `y`{.Agda} 在 `X`{.Agda} 中的每个对应者 `u`{.Agda}。覆盖 `H (u .fst)`{.Agda} 给出索引 `x'`{.Agda}，使 `r' x' ≡ r (u .fst)`{.Agda}，经搬运后它是 `y`{.Agda} 在 `X'`{.Agda} 中的对应者。于是 `k`{.Agda} 反驳了它，`absurd♯`{.Agda} 反驳了这个覆盖。
<!--ja-->
`Y`{.Agda} の添字 `y`{.Agda} と、`X'`{.Agda} におけるその対応者の反証 `k`{.Agda} が与えられたとする。節 `b y`{.Agda} により、ゴールは `X`{.Agda} における `y`{.Agda} の対応者 `u`{.Agda} をすべて反証することになる。被覆 `H (u .fst)`{.Agda} は `r' x' ≡ r (u .fst)`{.Agda} を満たす添字 `x'`{.Agda} を与え、輸送すればそれは `X'`{.Agda} における `y`{.Agda} の対応者である。すると `k`{.Agda} がそれを反証し、`absurd♯`{.Agda} が被覆を反証する。
<!--/-->

```agda
    b' : (y : Y) → ⟨ ¬¬♯ (Σ[ x' ∶ X' ] ⟨ r' x' (iy y) ⟩♯) ⟩♯
    b' y k = b y (λ u → absurd♯
      (λ v → k (v .fst , subst (λ R → ⟨ R (iy y) ⟩♯) (sym (v .snd)) (u .snd)))
      (H (u .fst)))
```

<!--en-->
**Lemma** (`innerExt→`{.Agda}) For every set `y`{.Agda}, the relation defined from `r`{.Agda} implies the relation defined from `r'`{.Agda}. The statement is a proposition, so `elimProp`{.Agda} applies: for a presented set it is `fwd`{.Agda}, and for a glued set the induction hypothesis applies under each proof.
<!--zh-->
**引理** (`innerExt→`{.Agda}) 对每个集合 `y`{.Agda}，由 `r`{.Agda} 定义的关系蕴涵由 `r'`{.Agda} 定义的关系。该陈述是命题，所以 `elimProp`{.Agda} 适用：对呈现集合它就是 `fwd`{.Agda}，对粘合集合则在每个证明之下应用归纳假设。
<!--ja-->
**補題** (`innerExt→`{.Agda}) すべての集合 `y`{.Agda} で、`r`{.Agda} から定まる関係は `r'`{.Agda} から定まる関係を含意する。主張は命題なので `elimProp`{.Agda} が使える。提示された集合ではそれは `fwd`{.Agda} であり、貼り合わせた集合では各証明のもとで帰納法の仮定を使う。
<!--/-->

```agda
  innerExt→ : (y : V♯) → ⟨ Inner.inner X r y ⟩♯ → ⟨ Inner.inner X' r' y ⟩♯
  innerExt→ = elimProp (λ y → isPropΠ λ _ → ⟨ Inner.inner X' r' y .fst ⟩isProp)
    (λ Y iy _ → fwd Y iy)
    (λ P d h ih s p → ih p (s p))
```

</div>
</details>

<!--en-->
**Lemma** (`innerExt`{.Agda}) If the families `r`{.Agda} and `r'`{.Agda} cover each other in the sense of the sheaf existential, they define the same relation `inner`{.Agda} at every set `y`{.Agda}.
<!--zh-->
**引理** (`innerExt`{.Agda}) 若两族 `r`{.Agda} 与 `r'`{.Agda} 在层化存在量化的意义下相互覆盖，则它们在每个集合 `y`{.Agda} 处定义同一个关系 `inner`{.Agda}。
<!--ja-->
**補題** (`innerExt`{.Agda}) 族 `r`{.Agda} と `r'`{.Agda} が層化存在量化の意味で互いに被覆しあうなら、それらはすべての集合 `y`{.Agda} で同じ関係 `inner`{.Agda} を定める。
<!--/-->

```agda
private
  innerExt : (X : Type ℓ) (r : X → V♯ → Ω♯ ℓ) (X' : Type ℓ) (r' : X' → V♯ → Ω♯ ℓ)
             (H  : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ])
             (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ])
           → (y : V♯) → Inner.inner X r y ≡ Inner.inner X' r' y
```

<!--en-->
**Proof** One implication is `innerExt→`{.Agda}, and the other is the same lemma with the two families and the two coverings exchanged; `Ω♯≡`{.Agda} combines them.
<!--zh-->
**证明** 一个蕴涵是 `innerExt→`{.Agda}，另一个是把两族与两个覆盖互换后的同一引理；`Ω♯≡`{.Agda} 把二者合在一起。
<!--ja-->
**証明** 一方の含意は `innerExt→`{.Agda} であり、他方は二つの族と二つの被覆を入れ替えた同じ補題である。`Ω♯≡`{.Agda} がそれらをまとめる。
<!--/-->

```agda
  innerExt X r X' r' H H' y =
    Ω♯≡ (InnerExt.innerExt→ X r X' r' H H' y) (InnerExt.innerExt→ X' r' X r H' H y)
```

<!--en-->
### The bisimulation

**Definition** (`_~_`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, define the small truth value `x ~ y`{.Agda}, read "`x`{.Agda} and `y`{.Agda} are bisimilar", by recursion on `x`{.Agda}. For a presented set `sett X ix`{.Agda}, it is `inner`{.Agda} for the family of relations `ix a ~_`{.Agda}, which the recursion has already defined.
<!--zh-->
### 互模拟

**定义** (`_~_`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，对 `x`{.Agda} 递归地定义小真值 `x ~ y`{.Agda}，读作「`x`{.Agda} 与 `y`{.Agda} 互模拟」。对呈现集合 `sett X ix`{.Agda}，它是关系族 `ix a ~_`{.Agda} 的 `inner`{.Agda}，这些关系已由递归定义好。
<!--ja-->
### 双模倣

**定義** (`_~_`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、「`x`{.Agda} と `y`{.Agda} は双模倣である」と読む小さな真理値 `x ~ y`{.Agda} を `x`{.Agda} についての再帰で定める。提示された集合 `sett X ix`{.Agda} では、それは再帰がすでに定めた関係の族 `ix a ~_`{.Agda} に対する `inner`{.Agda} である。
<!--/-->

```agda
infix 20 _~_
_~_ : V♯ → V♯ → Ω♯ ℓ
sett X ix ~ y = Inner.inner X (λ x → ix x ~_) y
```

<!--en-->
On the path constructor `seteq`{.Agda}, `innerExt`{.Agda} shows that the relation does not depend on the presentation. Its covering hypotheses `H`{.Agda} and `H'`{.Agda} are built from the coverings `f`{.Agda} and `g`{.Agda} that `seteq`{.Agda} provides.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，`innerExt`{.Agda} 说明关系不依赖于呈现。它的覆盖假设 `H`{.Agda} 与 `H'`{.Agda} 由 `seteq`{.Agda} 提供的覆盖 `f`{.Agda} 与 `g`{.Agda} 构造出来。
<!--ja-->
パスの構成子 `seteq`{.Agda} では、`innerExt`{.Agda} により関係は提示に依存しない。その被覆の仮定 `H`{.Agda} と `H'`{.Agda} は、`seteq`{.Agda} が与える被覆 `f`{.Agda} と `g`{.Agda} から作られる。
<!--/-->

```agda
seteq X X' ix ix' f g i ~ y =
  innerExt X (λ x → ix x ~_) X' (λ x' → ix' x' ~_) H H' y i
  where
```

<!--en-->
Both hypotheses come from one conversion `relCover`{.Agda}. For a family `iu`{.Agda} and a set `v`{.Agda}, it turns a covering stated through a fibre of `iu`{.Agda} over `v`{.Agda} into a covering of relations: a path `p : iu u ≡ v`{.Agda} gives the path of relations `λ j z → p j ~ z`{.Agda}. It recurses on the three constructors of the sheaf existential: it maps a witness along its path and carries `squash♯`{.Agda} and `irrefutable♯`{.Agda} through unchanged.
<!--zh-->
两个假设都来自同一个转换 `relCover`{.Agda}。对一族 `iu`{.Agda} 与集合 `v`{.Agda}，它把用 `iu`{.Agda} 在 `v`{.Agda} 上的纤维陈述的覆盖转换成关系的覆盖：路径 `p : iu u ≡ v`{.Agda} 给出关系的路径 `λ j z → p j ~ z`{.Agda}。它对层化存在量化的三个构造子递归：沿路径映射见证，并原样带过 `squash♯`{.Agda} 与 `irrefutable♯`{.Agda}。
<!--ja-->
二つの仮定は一つの変換 `relCover`{.Agda} から得られる。族 `iu`{.Agda} と集合 `v`{.Agda} に対し、これは `v`{.Agda} 上の `iu`{.Agda} のファイバーで述べられた被覆を関係の被覆に変える。パス `p : iu u ≡ v`{.Agda} は関係のパス `λ j z → p j ~ z`{.Agda} を与える。この変換は層化存在量化の三つの構成子について再帰する。証人をそのパスに沿って写し、`squash♯`{.Agda} と `irrefutable♯`{.Agda} はそのまま引き継ぐ。
<!--/-->

```agda
  relCover : {U : Type ℓ} (iu : U → V♯) (v : V♯)
           → ∥ fiber iu v ∥♯[ ℓ ] → ∥ Σ[ u ∶ U ] ((iu u ~_) ≡ (v ~_)) ∥♯[ ℓ ]
  relCover iu v ∣ u , p ∣♯ = ∣ u , (λ j z → p j ~ z) ∣♯
  relCover iu v (squash♯ s t j) = squash♯ (relCover iu v s) (relCover iu v t) j
  relCover iu v (irrefutable♯ P d h) = irrefutable♯ P d (λ p → relCover iu v (h p))
```

<!--en-->
The hypothesis `H`{.Agda} applies `relCover`{.Agda} to the covering `f x`{.Agda} of `ix x`{.Agda} by `ix'`{.Agda}, and `H'`{.Agda} to the covering `g x'`{.Agda} in the other direction.
<!--zh-->
假设 `H`{.Agda} 把 `relCover`{.Agda} 作用于 `ix'`{.Agda} 对 `ix x`{.Agda} 的覆盖 `f x`{.Agda}，`H'`{.Agda} 则作用于另一方向的覆盖 `g x'`{.Agda}。
<!--ja-->
仮定 `H`{.Agda} は、`ix'`{.Agda} による `ix x`{.Agda} の被覆 `f x`{.Agda} に `relCover`{.Agda} を適用し、`H'`{.Agda} は逆向きの被覆 `g x'`{.Agda} に適用する。
<!--/-->

```agda
  H : (x : X) → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
  H x = relCover ix' (ix x) (f x)
  H' : (x' : X') → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
  H' x' = relCover ix (ix' x') (g x')
```

<!--en-->
For a glued first set, the bisimulation is the gluing of the bisimulations of its parts, and the path constructor `glue-β`{.Agda} goes to the gluing law.
<!--zh-->
对粘合的第一个集合，互模拟是各部分的互模拟的粘合，路径构造子 `glue-β`{.Agda} 送到粘合定律。
<!--ja-->
第一の集合が貼り合わせたものなら、双模倣はその部分の双模倣の貼り合わせであり、パスの構成子 `glue-β`{.Agda} は貼り合わせの法則へ送られる。
<!--/-->

```agda
glue P d h ~ y = glue₀ P d (λ p → h p ~ y)
glue-β P d h p i ~ y = glue₀-β P d (λ p → h p ~ y) p i
```

<!--en-->
Separation goes to `sep₀`{.Agda}, and `trunc`{.Agda} to the h-set structure of `Ω♯ ℓ`{.Agda}.
<!--zh-->
分离送到 `sep₀`{.Agda}，`trunc`{.Agda} 送到 `Ω♯ ℓ`{.Agda} 的 h-集合结构。
<!--ja-->
分離は `sep₀`{.Agda} へ、`trunc`{.Agda} は `Ω♯ ℓ`{.Agda} の h-集合の構造へ送られる。
<!--/-->

```agda
sep P d x x' k i ~ y = sep₀ P d (x ~ y) (x' ~ y) (λ p j → k p j ~ y) i
trunc x x' p q i j ~ y = isSetHProp♯ ℓ ℓ (x ~ y) (x' ~ y) (λ k → p k ~ y) (λ k → q k ~ y) i j
```

<!--en-->
### Bisimilarity is equality

It remains to show that bisimilar sets are equal and conversely. Equal sets are bisimilar once every set is bisimilar to itself, and for a glued set this needs the bisimulation to a glued set. The converse turns double negations back into sheaf existentials.

The next lemma is proved by elimination into a statement quantified over three arguments, the data `P`{.Agda}, `d`{.Agda} and `h`{.Agda} of a glued set. Such a statement is a proposition by `isPropΠ3`{.Agda}, which closes propositions under dependent functions of three arguments.
<!--zh-->
### 互模拟就是相等

剩下要证明互模拟的集合相等，反之亦然。只要每个集合都与自身互模拟，相等的集合就互模拟；对粘合集合，这需要到粘合集合的互模拟。反方向则把双重否定变回层化存在量化。

下一个引理通过消去到一个对三个参数量化的陈述来证明，这三个参数是粘合集合的数据 `P`{.Agda}、`d`{.Agda} 与 `h`{.Agda}。由 `isPropΠ3`{.Agda}，这样的陈述是命题：三个参数、取值于命题的依值函数仍是命题。
<!--ja-->
### 双模倣は等しさである

残るのは、双模倣な集合が等しいこととその逆を示すことである。すべての集合が自分自身と双模倣であれば、等しい集合は双模倣である。貼り合わせた集合についてこれを示すには、貼り合わせた集合への双模倣が必要になる。逆向きでは、二重否定を層化存在量化へ戻す。

次の補題は、三つの引数、すなわち貼り合わせた集合のデータ `P`{.Agda}、`d`{.Agda}、`h`{.Agda} について量化した主張への除去で証明する。そのような主張は `isPropΠ3`{.Agda} により命題である。`isPropΠ3`{.Agda} は、命題に値をとる三引数の依存関数が再び命題であることを述べる。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
```

<!--en-->
**Lemma** (`~glue`{.Agda}) For a set `x`{.Agda} and a glued set `glue P d h`{.Agda}, the bisimulation `x ~ glue P d h`{.Agda} is the gluing of the bisimulations `x ~ h p`{.Agda}.
<!--zh-->
**引理** (`~glue`{.Agda}) 给定集合 `x`{.Agda} 与粘合集合 `glue P d h`{.Agda}，互模拟 `x ~ glue P d h`{.Agda} 是各互模拟 `x ~ h p`{.Agda} 的粘合。
<!--ja-->
**補題** (`~glue`{.Agda}) 集合 `x`{.Agda} と貼り合わせた集合 `glue P d h`{.Agda} に対し、双模倣 `x ~ glue P d h`{.Agda} は双模倣 `x ~ h p`{.Agda} の貼り合わせである。
<!--/-->

```agda
private
  ~glue : (x : V♯) (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
        → (x ~ glue P d h) ≡ glue₀ P d (λ p → x ~ h p)
```

<!--en-->
**Proof** The statement is a proposition about `x`{.Agda}, so `elimProp`{.Agda} applies. For a presented `x`{.Agda}, both sides agree by computation: `inner`{.Agda} recurses on its argument, and its clause for `glue`{.Agda} is `glue₀`{.Agda}. For a glued `x`{.Agda}, written `glue Q e h'`{.Agda}, both sides glue over the two irrefutable propositions `Q`{.Agda} and `P`{.Agda}, in different orders. The induction hypothesis rewrites the inner parts, and `Ω♯≡`{.Agda} exchanges the order of the two universal quantifications over proofs.
<!--zh-->
**证明** 该陈述是关于 `x`{.Agda} 的命题，所以 `elimProp`{.Agda} 适用。对呈现的 `x`{.Agda}，两边按计算一致：`inner`{.Agda} 对它的参数递归，它对 `glue`{.Agda} 的子句就是 `glue₀`{.Agda}。对粘合的 `x`{.Agda}，记作 `glue Q e h'`{.Agda}，两边都沿两个不可反驳命题 `Q`{.Agda} 与 `P`{.Agda} 粘合，只是次序不同。归纳假设改写内层各部分，`Ω♯≡`{.Agda} 交换两个对证明的全称量化的次序。
<!--ja-->
**証明** 主張は `x`{.Agda} についての命題なので `elimProp`{.Agda} が使える。提示された `x`{.Agda} では、両辺は計算によって一致する。`inner`{.Agda} は引数について再帰し、その `glue`{.Agda} の節は `glue₀`{.Agda} だからである。貼り合わせた `x`{.Agda} を `glue Q e h'`{.Agda} と書くと、両辺は二つの反論不能な命題 `Q`{.Agda} と `P`{.Agda} に沿って、異なる順序で貼り合わされる。帰納法の仮定が内側の部分を書き換え、`Ω♯≡`{.Agda} が証明にわたる二つの全称量化の順序を入れ替える。
<!--/-->

```agda
  ~glue = elimProp (λ x → isPropΠ3 λ P d h → isSetHProp♯ ℓ ℓ _ _)
    (λ X ix _ P d h → refl)
    (λ Q e h' ih P d h →
      cong (glue₀ Q e) (funExt λ q → ih q P d h)
      ∙ Ω♯≡ (λ s p q → s q p) (λ s q p → s p q))
```

<!--en-->
**Lemma** (`~refl`{.Agda}) Every set is bisimilar to itself.
<!--zh-->
**引理** (`~refl`{.Agda}) 每个集合都与自身互模拟。
<!--ja-->
**補題** (`~refl`{.Agda}) すべての集合は自分自身と双模倣である。
<!--/-->

```agda
  ~refl : (x : V♯) → ⟨ x ~ x ⟩♯
```

<!--en-->
**Proof** By `elimProp`{.Agda}. For a presented set `sett X ix`{.Agda}, each index `x`{.Agda} is its own counterpart, with `ix x ~ ix x`{.Agda} given by the induction hypothesis `ih x`{.Agda}; this refutes every refutation `k`{.Agda} in both clauses. For a glued set, the goal unfolds to a proof of `h p ~ glue P d h`{.Agda} for every proof `p`{.Agda}. By `~glue`{.Agda}, this is the gluing of `h p ~ h p'`{.Agda} over the proofs `p'`{.Agda}. Since `P`{.Agda} is a proposition, `p`{.Agda} equals `p'`{.Agda}, and the induction hypothesis `ih p`{.Agda} is transported along the image of this path under `h`{.Agda}.
<!--zh-->
**证明** 用 `elimProp`{.Agda}。对呈现集合 `sett X ix`{.Agda}，每个索引 `x`{.Agda} 是它自己的对应者，`ix x ~ ix x`{.Agda} 由归纳假设 `ih x`{.Agda} 给出；这在两个子句中都反驳了每个反驳 `k`{.Agda}。对粘合集合，目标展开为对每个证明 `p`{.Agda} 给出 `h p ~ glue P d h`{.Agda} 的证明。由 `~glue`{.Agda}，这是 `h p ~ h p'`{.Agda} 在各证明 `p'`{.Agda} 上的粘合。由于 `P`{.Agda} 是命题，`p`{.Agda} 等于 `p'`{.Agda}，于是把归纳假设 `ih p`{.Agda} 沿这条路径在 `h`{.Agda} 下的像搬运即可。
<!--ja-->
**証明** `elimProp`{.Agda} による。提示された集合 `sett X ix`{.Agda} では、各添字 `x`{.Agda} が自分自身の対応者であり、`ix x ~ ix x`{.Agda} は帰納法の仮定 `ih x`{.Agda} が与える。これが両方の節で反証 `k`{.Agda} をすべて反証する。貼り合わせた集合では、ゴールは各証明 `p`{.Agda} について `h p ~ glue P d h`{.Agda} の証明を与えることに展開される。`~glue`{.Agda} により、これは証明 `p'`{.Agda} にわたる `h p ~ h p'`{.Agda} の貼り合わせである。`P`{.Agda} は命題なので `p`{.Agda} は `p'`{.Agda} に等しく、帰納法の仮定 `ih p`{.Agda} をこのパスの `h`{.Agda} による像に沿って輸送すればよい。
<!--/-->

```agda
  ~refl = elimProp (λ x → ⟨ (x ~ x) .fst ⟩isProp)
    (λ X ix ih → (λ x k → k (x , ih x)) , (λ x k → k (x , ih x)))
    (λ P d h ih p → subst ⟨_⟩♯ (sym (~glue (h p) P d h))
       (λ p' → subst (λ z → ⟨ h p ~ z ⟩♯) (cong h (⟨ P ⟩isProp p p')) (ih p)))
```

<!--en-->
**Lemma** (`≡→~`{.Agda}) Equal sets are bisimilar: transport `~refl x`{.Agda} along the path.
<!--zh-->
**引理** (`≡→~`{.Agda}) 相等的集合互模拟：沿路径搬运 `~refl x`{.Agda}。
<!--ja-->
**補題** (`≡→~`{.Agda}) 等しい集合は双模倣である。パスに沿って `~refl x`{.Agda} を輸送すればよい。
<!--/-->

```agda
≡→~ : {x y : V♯} → x ≡ y → ⟨ x ~ y ⟩♯
≡→~ {x} p = subst (λ z → ⟨ x ~ z ⟩♯) p (~refl x)
```

<!--en-->
**Lemma** (`~→≡`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, if `x ~ y`{.Agda} then `x ≡ y`{.Agda}.
<!--zh-->
**引理** (`~→≡`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，若 `x ~ y`{.Agda}，则 `x ≡ y`{.Agda}。
<!--ja-->
**補題** (`~→≡`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} について、`x ~ y`{.Agda} なら `x ≡ y`{.Agda} である。
<!--/-->

```agda
~→≡ : (x y : V♯) → ⟨ x ~ y ⟩♯ → x ≡ y
```

<!--en-->
**Proof** The statement is a proposition by `trunc`{.Agda}. Eliminate on `x`{.Agda} with `elimProp`{.Agda}, and for a presented `x`{.Agda} eliminate on `y`{.Agda} as well. Three cases remain: a glued `x`{.Agda}, two presented sets, and a presented `x`{.Agda} with a glued `y`{.Agda}.
<!--zh-->
**证明** 由 `trunc`{.Agda}，该陈述是命题。用 `elimProp`{.Agda} 对 `x`{.Agda} 消去；对呈现的 `x`{.Agda}，再对 `y`{.Agda} 消去。于是有三种情形：粘合的 `x`{.Agda}；两个呈现集合；呈现的 `x`{.Agda} 与粘合的 `y`{.Agda}。
<!--ja-->
**証明** 主張は `trunc`{.Agda} により命題である。`elimProp`{.Agda} で `x`{.Agda} について除去し、`x`{.Agda} が提示された集合なら `y`{.Agda} についても除去する。残るのは三つの場合である。貼り合わせた `x`{.Agda}、二つの提示された集合、そして提示された `x`{.Agda} と貼り合わせた `y`{.Agda} である。
<!--/-->

```agda
~→≡ = elimProp (λ x → isPropΠ2 λ y _ → trunc x y) settCase glueCase
  where
```

<!--en-->
If `x`{.Agda} is `glue P d h`{.Agda}, the bisimulation `glue P d h ~ y`{.Agda} gives `h p ~ y`{.Agda} under each proof `p`{.Agda}, and the induction hypothesis turns it into a path `h p ≡ y`{.Agda}. Preceded by `glue-β`{.Agda}, it is a path from `glue P d h`{.Agda} to `y`{.Agda} under each `p`{.Agda}, and `sep`{.Agda} removes the hypothesis.
<!--zh-->
若 `x`{.Agda} 是 `glue P d h`{.Agda}，互模拟 `glue P d h ~ y`{.Agda} 在每个证明 `p`{.Agda} 之下给出 `h p ~ y`{.Agda}，归纳假设把它变成路径 `h p ≡ y`{.Agda}。在它前面接上 `glue-β`{.Agda}，就得到每个 `p`{.Agda} 之下从 `glue P d h`{.Agda} 到 `y`{.Agda} 的路径，`sep`{.Agda} 再去掉这个假设。
<!--ja-->
`x`{.Agda} が `glue P d h`{.Agda} なら、双模倣 `glue P d h ~ y`{.Agda} は各証明 `p`{.Agda} のもとで `h p ~ y`{.Agda} を与え、帰納法の仮定がそれをパス `h p ≡ y`{.Agda} に変える。その前に `glue-β`{.Agda} をつなげば、各 `p`{.Agda} のもとでの `glue P d h`{.Agda} から `y`{.Agda} へのパスになり、`sep`{.Agda} がこの仮定を外す。
<!--/-->

```agda
  glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) (y : V♯) → ⟨ h p ~ y ⟩♯ → h p ≡ y)
           → (y : V♯) → ⟨ glue P d h ~ y ⟩♯ → glue P d h ≡ y
  glueCase P d h ih y s = sep P d (glue P d h) y λ p → glue-β P d h p ∙ ih p y (s p)
```

<!--en-->
If `x`{.Agda} is `sett X ix`{.Agda}, the induction hypothesis says that each `ix x`{.Agda} equals every set bisimilar to it. Eliminate on `y`{.Agda}, again with `elimProp`{.Agda}.
<!--zh-->
若 `x`{.Agda} 是 `sett X ix`{.Agda}，归纳假设说每个 `ix x`{.Agda} 都等于与它互模拟的每个集合。再用 `elimProp`{.Agda} 对 `y`{.Agda} 消去。
<!--ja-->
`x`{.Agda} が `sett X ix`{.Agda} なら、帰納法の仮定は、各 `ix x`{.Agda} がそれと双模倣なすべての集合に等しいことを述べる。再び `elimProp`{.Agda} で `y`{.Agda} について除去する。
<!--/-->

```agda
  settCase : (X : Type ℓ) (ix : X → V♯)
           → ((x : X) (y : V♯) → ⟨ ix x ~ y ⟩♯ → ix x ≡ y)
           → (y : V♯) → ⟨ sett X ix ~ y ⟩♯ → sett X ix ≡ y
  settCase X ix ih = elimProp (λ y → isPropΠ λ _ → trunc _ y) settsett settglue
    where
```

<!--en-->
If `y`{.Agda} is also presented, as `sett Y iy`{.Agda}, the bisimulation is a pair `(a , b)`{.Agda} of the two clauses. The goal follows from `seteq`{.Agda}, which asks for a covering in each direction.
<!--zh-->
若 `y`{.Agda} 也是呈现集合 `sett Y iy`{.Agda}，互模拟就是两个子句的对 `(a , b)`{.Agda}，目标由 `seteq`{.Agda} 给出，它要求每个方向上的覆盖。
<!--ja-->
`y`{.Agda} も提示された集合 `sett Y iy`{.Agda} なら、双模倣は二つの節の対 `(a , b)`{.Agda} であり、ゴールは各向きの被覆を求める `seteq`{.Agda} で得られる。
<!--/-->

```agda
    settsett : (Y : Type ℓ) (iy : Y → V♯) → ((y : Y) → ⟨ sett X ix ~ iy y ⟩♯ → sett X ix ≡ iy y)
             → ⟨ sett X ix ~ sett Y iy ⟩♯ → sett X ix ≡ sett Y iy
    settsett Y iy _ (a , b) = seteq X Y ix iy fw bw
      where
```

<!--en-->
The covering `fw x`{.Agda} of `ix x`{.Agda} by `iy`{.Agda} is a sheaf existential. The clause `a x`{.Agda} is the double negation of the existence of an index of `Y`{.Agda} bisimilar to `x`{.Agda}. That existence is a Σ type at level `ℓ`{.Agda}, the level of the tests, so `¬¬→∥∥♯₀`{.Agda} turns the double negation into a sheaf existential. For each witness `u`{.Agda}, the induction hypothesis turns the bisimilarity into a path between `ix x`{.Agda} and `iy (u .fst)`{.Agda}, and `map♯`{.Agda} applies this to the witness.
<!--zh-->
`iy`{.Agda} 对 `ix x`{.Agda} 的覆盖 `fw x`{.Agda} 是层化存在量化。子句 `a x`{.Agda} 是「`Y`{.Agda} 中存在与 `x`{.Agda} 互模拟的索引」的双重否定。这个存在是等级 `ℓ`{.Agda} 上的 Σ 类型，而 `ℓ`{.Agda} 正是检验所在的等级，所以 `¬¬→∥∥♯₀`{.Agda} 把双重否定变成层化存在量化。对每个见证 `u`{.Agda}，归纳假设把互模拟变成 `ix x`{.Agda} 与 `iy (u .fst)`{.Agda} 之间的路径，`map♯`{.Agda} 把它作用于见证。
<!--ja-->
`iy`{.Agda} による `ix x`{.Agda} の被覆 `fw x`{.Agda} は層化存在量化である。節 `a x`{.Agda} は、`x`{.Agda} と双模倣な `Y`{.Agda} の添字の存在の二重否定である。この存在はレベル `ℓ`{.Agda} の Σ 型であり、`ℓ`{.Agda} は検査のレベルなので、`¬¬→∥∥♯₀`{.Agda} が二重否定を層化存在量化に変える。各証人 `u`{.Agda} について、帰納法の仮定が双模倣を `ix x`{.Agda} と `iy (u .fst)`{.Agda} の間のパスに変え、`map♯`{.Agda} がそれを証人に適用する。
<!--/-->

```agda
      fw : (x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ]
      fw x = map♯ (λ u → u .fst , sym (ih x (iy (u .fst)) (u .snd))) (¬¬→∥∥♯₀ (a x))
```

<!--en-->
The covering `bw`{.Agda} in the other direction uses the clause `b`{.Agda} in the same way.
<!--zh-->
另一方向的覆盖 `bw`{.Agda} 以同样的方式用子句 `b`{.Agda}。
<!--ja-->
逆向きの被覆 `bw`{.Agda} は、同じように節 `b`{.Agda} を使う。
<!--/-->

```agda
      bw : (y : Y) → ∥ fiber ix (iy y) ∥♯[ ℓ ]
      bw y = map♯ (λ u → u .fst , ih (u .fst) (iy y) (u .snd)) (¬¬→∥∥♯₀ (b y))
```

<!--en-->
If `y`{.Agda} is `glue P d h`{.Agda}, the bisimulation gives `sett X ix ~ h p`{.Agda} under each proof `p`{.Agda}, and the induction hypothesis on `y`{.Agda} turns it into a path. Followed by `glue-β`{.Agda} reversed, it is a path to `glue P d h`{.Agda} under each `p`{.Agda}, and `sep`{.Agda} concludes. Thus bisimilar sets are equal in every case.
<!--zh-->
若 `y`{.Agda} 是 `glue P d h`{.Agda}，互模拟在每个证明 `p`{.Agda} 之下给出 `sett X ix ~ h p`{.Agda}，对 `y`{.Agda} 的归纳假设把它变成路径。在它后面接上反向的 `glue-β`{.Agda}，就得到每个 `p`{.Agda} 之下到 `glue P d h`{.Agda} 的路径，由 `sep`{.Agda} 完成。因此在每种情形下，互模拟的集合都相等。
<!--ja-->
`y`{.Agda} が `glue P d h`{.Agda} なら、双模倣は各証明 `p`{.Agda} のもとで `sett X ix ~ h p`{.Agda} を与え、`y`{.Agda} についての帰納法の仮定がそれをパスに変える。その後に逆向きの `glue-β`{.Agda} をつなげば、各 `p`{.Agda} のもとでの `glue P d h`{.Agda} へのパスになり、`sep`{.Agda} が結論を与える。こうしてどの場合にも、双模倣な集合は等しい。
<!--/-->

```agda
    settglue : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ sett X ix ~ h p ⟩♯ → sett X ix ≡ h p)
             → ⟨ sett X ix ~ glue P d h ⟩♯ → sett X ix ≡ glue P d h
    settglue P d h ihy s = sep P d (sett X ix) (glue P d h) λ p → ihy p (s p) ∙ sym (glue-β P d h p)
```

<!--en-->
Two propositions that imply each other are equivalent types: the library tool `propBiimpl→Equiv`{.Agda} builds the equivalence from the two implications.
<!--zh-->
互相蕴涵的两个命题是等价的类型：库工具 `propBiimpl→Equiv`{.Agda} 由这两个蕴涵构造出等价。
<!--ja-->
互いに含意しあう二つの命題は同値な型である。ライブラリの道具 `propBiimpl→Equiv`{.Agda} が、二つの含意からその同値を作る。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
```

<!--en-->
**Theorem** (`≡≃~`{.Agda}) For sets `x`{.Agda} and `y`{.Agda}, the path type `x ≡ y`{.Agda} is equivalent to the underlying type of `x ~ y`{.Agda}. Both are propositions, and `≡→~`{.Agda} and `~→≡`{.Agda} are the two implications that `propBiimpl→Equiv`{.Agda} combines.
<!--zh-->
**定理** (`≡≃~`{.Agda}) 给定集合 `x`{.Agda} 与 `y`{.Agda}，路径类型 `x ≡ y`{.Agda} 等价于 `x ~ y`{.Agda} 的底层类型。两边都是命题，`≡→~`{.Agda} 与 `~→≡`{.Agda} 是由 `propBiimpl→Equiv`{.Agda} 合在一起的两个蕴涵。
<!--ja-->
**定理** (`≡≃~`{.Agda}) 集合 `x`{.Agda} と `y`{.Agda} に対し、パス型 `x ≡ y`{.Agda} は `x ~ y`{.Agda} の基礎型と同値である。両者とも命題であり、`≡→~`{.Agda} と `~→≡`{.Agda} が、`propBiimpl→Equiv`{.Agda} のまとめる二つの含意である。
<!--/-->

```agda
≡≃~ : (x y : V♯) → (x ≡ y) ≃ ⟨ x ~ y ⟩♯
≡≃~ x y = propBiimpl→Equiv (trunc x y) ⟨ (x ~ y) .fst ⟩isProp ≡→~ (~→≡ x y)
```

<!--en-->
**Corollary** (`locallySmall`{.Agda}) Equality of sets has a small copy: for sets `x`{.Agda} and `y`{.Agda}, the bisimulation `x ~ y`{.Agda} is a proposition at level `ℓ`{.Agda} equivalent to `Path♯ x y`{.Agda}. A type whose path types all have small copies is called [locally small]{.term-intro #locally-small}, so the hierarchy is locally small.
<!--zh-->
**推论** (`locallySmall`{.Agda}) 集合之间的相等有小副本：给定集合 `x`{.Agda} 与 `y`{.Agda}，互模拟 `x ~ y`{.Agda} 是等级 `ℓ`{.Agda} 上与 `Path♯ x y`{.Agda} 等价的命题。所有路径类型都有小副本的类型称为[局部小的]{.term-intro #locally-small}，所以[层级]{.term-ref #hierarchy}是局部小的。
<!--ja-->
**系** (`locallySmall`{.Agda}) 集合の間の等しさは小さな複製をもつ。集合 `x`{.Agda} と `y`{.Agda} に対し、双模倣 `x ~ y`{.Agda} は `Path♯ x y`{.Agda} と同値なレベル `ℓ`{.Agda} の命題である。すべてのパス型が小さな複製をもつ型を[局所的に小さい]{.term-intro #locally-small}と呼ぶ。したがって階層は局所的に小さい。
<!--/-->

```agda
locallySmall : (x y : V♯) → hasSize ℓ (Path♯ x y)
locallySmall x y = (x ~ y) .fst , ≡≃~ x y
```

<!--en-->
## Small membership

Membership in a presented set `sett X ix`{.Agda} is the sheaf existential of an index whose value is the given set, a proposition at level `ℓ-suc ℓ`{.Agda}. Replacing the path by the bisimulation and the sheaf existential by double negation gives a small truth value. We show that the two agree, and glued sets follow by `elimProp`{.Agda}.

**Lemma** (`∈sett≃`{.Agda}) For a set `z`{.Agda} and a presented set `sett X ix`{.Agda}, the type `z ∈ᵗ sett X ix`{.Agda} is equivalent to the double negation of the existence of an index `x`{.Agda} with `ix x ~ z`{.Agda}. Both sides are propositions, so an implication in each direction suffices (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
## 小成员关系

属于呈现集合 `sett X ix`{.Agda}，是「存在一个索引，其取值是给定的集合」的层化存在量化，这是等级 `ℓ-suc ℓ`{.Agda} 上的命题。把其中的路径换成互模拟、把层化存在量化换成双重否定，就得到一个小真值。我们证明二者一致，粘合集合的情形则由 `elimProp`{.Agda} 得到。

**引理** (`∈sett≃`{.Agda}) 给定集合 `z`{.Agda} 与呈现集合 `sett X ix`{.Agda}，类型 `z ∈ᵗ sett X ix`{.Agda} 等价于「存在索引 `x`{.Agda} 使 `ix x ~ z`{.Agda}」的双重否定。两边都是命题，所以只需给出每个方向的蕴涵 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
## 小さな帰属

提示された集合 `sett X ix`{.Agda} への帰属は、値が与えられた集合であるような添字の層化存在量化であり、レベル `ℓ-suc ℓ`{.Agda} の命題である。パスを双模倣に、層化存在量化を二重否定に置き換えると、小さな真理値が得られる。両者が一致することを示し、貼り合わせた集合は `elimProp`{.Agda} から従う。

**補題** (`∈sett≃`{.Agda}) 集合 `z`{.Agda} と提示された集合 `sett X ix`{.Agda} に対し、型 `z ∈ᵗ sett X ix`{.Agda} は、`ix x ~ z`{.Agda} を満たす添字 `x`{.Agda} の存在の二重否定と同値である。両辺とも命題なので、各向きの含意を与えれば足りる (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
private
  ∈sett≃ : (z : V♯) (X : Type ℓ) (ix : X → V♯)
         → (z ∈ᵗ sett X ix) ≃ ⟨ ¬¬♯ (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯
  ∈sett≃ z X ix = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) to from
    where
```

<!--en-->
For the forward implication, let a membership `m`{.Agda} and a refutation `k`{.Agda} of the existence be given. Each witness of `m`{.Agda} is an index with a path to `z`{.Agda}, which `≡→~`{.Agda} turns into a bisimilar index, refuted by `k`{.Agda}. Thus `absurd♯`{.Agda} refutes `m`{.Agda}.
<!--zh-->
对正向的蕴涵，给定成员关系的证明 `m`{.Agda} 与对该存在的反驳 `k`{.Agda}。`m`{.Agda} 的每个见证都是带有通往 `z`{.Agda} 的路径的索引，`≡→~`{.Agda} 把它变成互模拟的索引，而 `k`{.Agda} 反驳了它。因此 `absurd♯`{.Agda} 反驳了 `m`{.Agda}。
<!--ja-->
順向きの含意では、帰属の証明 `m`{.Agda} と、その存在の反証 `k`{.Agda} が与えられたとする。`m`{.Agda} の各証人は `z`{.Agda} へのパスをもつ添字であり、`≡→~`{.Agda} がそれを双模倣な添字に変え、`k`{.Agda} がそれを反証する。したがって `absurd♯`{.Agda} が `m`{.Agda} を反証する。
<!--/-->

```agda
    to : z ∈ᵗ sett X ix → ⟨ ¬¬♯ (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯
    to m k = absurd♯ (λ u → k (u .fst , ≡→~ (u .snd))) m
```

<!--en-->
For the converse, the index type `X`{.Agda} lies at the level of the tests, so `¬¬→∥∥♯₀`{.Agda} turns the double negation into a sheaf existential. Each bisimilar index `u`{.Agda} gives a path to `z`{.Agda} by `~→≡`{.Agda}, and `map♯`{.Agda} applies this to the witness.
<!--zh-->
反方向上，索引类型 `X`{.Agda} 位于检验所在的等级，所以 `¬¬→∥∥♯₀`{.Agda} 把双重否定变成层化存在量化。每个互模拟的索引 `u`{.Agda} 由 `~→≡`{.Agda} 给出通往 `z`{.Agda} 的路径，`map♯`{.Agda} 把它作用于见证。
<!--ja-->
逆向きでは、添字型 `X`{.Agda} が検査のレベルにあるので、`¬¬→∥∥♯₀`{.Agda} が二重否定を層化存在量化に変える。双模倣な添字 `u`{.Agda} はそれぞれ `~→≡`{.Agda} により `z`{.Agda} へのパスを与え、`map♯`{.Agda} がそれを証人に適用する。
<!--/-->

```agda
    from : ⟨ ¬¬♯ (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯ → z ∈ᵗ sett X ix
    from nnu = map♯ (λ u → u .fst , ~→≡ _ _ (u .snd)) (¬¬→∥∥♯₀ nnu)
```

<!--en-->
Membership in a glued set is a dependent function type over the proofs of an irrefutable proposition, so its small copy needs equivalences of dependent function types. The library tool `equivΠCod`{.Agda} builds one from equivalences of the values, pointwise on the codomain.
<!--zh-->
属于粘合集合是不可反驳命题的证明上的依值函数类型，所以它的小副本需要依值函数类型之间的等价。库工具 `equivΠCod`{.Agda} 由取值之间的等价，在值域上逐点构造这样的等价。
<!--ja-->
貼り合わせた集合への帰属は、反論不能な命題の証明の上の依存関数型である。そのためその小さな複製には、依存関数型の間の同値が要る。ライブラリの道具 `equivΠCod`{.Agda} は、値の間の同値から、値域で各点ごとにそのような同値を作る。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( equivΠCod )
```

<!--en-->
**Theorem** (`∈-small`{.Agda}) Membership has a small copy: for sets `z`{.Agda} and `v`{.Agda}, the proposition `(z ∈ v) .fst`{.Agda} has size `ℓ`{.Agda}. Having a small copy is a proposition (`isPropHasSize`{.Agda}), so `elimProp`{.Agda} applies to `v`{.Agda}.

Performance note: `∈-small`{.Agda} is sealed with `opaque`{.Agda} where it is defined. When it was transparent, its `elimProp`{.Agda} body was unfolded at every comparison of small memberships between projected members, and one consumer went from 0.4 s to 9.7 s.
<!--zh-->
**定理** (`∈-small`{.Agda}) 成员关系有小副本：给定集合 `z`{.Agda} 与 `v`{.Agda}，命题 `(z ∈ v) .fst`{.Agda} 具有大小 `ℓ`{.Agda}。具有小副本是命题 (`isPropHasSize`{.Agda})，所以 `elimProp`{.Agda} 可用于 `v`{.Agda}。

性能说明：`∈-small`{.Agda} 在定义处用 `opaque`{.Agda} 封住。它透明时，每次比较投影出的元素之间的小成员关系，都会展开它的 `elimProp`{.Agda} 定义体，一个使用者因此从 0.4 秒变为 9.7 秒。
<!--ja-->
**定理** (`∈-small`{.Agda}) 帰属は小さな複製をもつ。集合 `z`{.Agda} と `v`{.Agda} に対し、命題 `(z ∈ v) .fst`{.Agda} は大きさ `ℓ`{.Agda} をもつ。小さな複製をもつことは命題である (`isPropHasSize`{.Agda}) ので、`v`{.Agda} について `elimProp`{.Agda} が使える。

性能についての注記：`∈-small`{.Agda} は定義の場所で `opaque`{.Agda} によって封じられている。透明だったときは、射影した要素の間の小さな帰属を比べるたびにその `elimProp`{.Agda} の本体が展開され、ある使用者は 0.4 秒から 9.7 秒になった。
<!--/-->

```agda
opaque
  ∈-small : (z v : V♯) → hasSize ℓ ((z ∈ v) .fst)
```

<!--en-->
For a presented set, the copy is the double negation of `∈sett≃`{.Agda}. For a glued set, membership is the universal quantification, over the proofs `p`{.Agda}, of membership in the parts. Its copy is the universal quantification of the copies `ih p`{.Agda}, and `equivΠCod`{.Agda} combines their equivalences pointwise.
<!--zh-->
对呈现集合，副本是 `∈sett≃`{.Agda} 中的双重否定。对粘合集合，成员关系是属于各部分的成员关系对证明 `p`{.Agda} 的全称量化；它的副本是各副本 `ih p`{.Agda} 的全称量化，`equivΠCod`{.Agda} 逐点合成它们的等价。
<!--ja-->
提示された集合では、複製は `∈sett≃`{.Agda} の二重否定である。貼り合わせた集合では、帰属は部分への帰属の、証明 `p`{.Agda} にわたる全称量化である。その複製は複製 `ih p`{.Agda} の全称量化であり、`equivΠCod`{.Agda} がそれらの同値を各点でまとめる。
<!--/-->

```agda
  ∈-small z = elimProp (λ v → isPropHasSize ℓ ((z ∈ v) .fst))
    (λ X ix _ → ¬¬♯ (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) .fst , ∈sett≃ z X ix)
    (λ P d h ih → (((p : ⟨ P ⟩) → ⟨ ih p .fst ⟩) , isPropΠ λ p → ⟨ ih p .fst ⟩isProp) , equivΠCod λ p → ih p .snd)
```

<!--en-->
**Lemma** (`∈-smallNull`{.Agda}) The small copy of membership is null. Let an irrefutable `P`{.Agda} and a proof `f p`{.Agda} of the copy under each proof `p`{.Agda} be given, and write `e`{.Agda} for the equivalence of membership with its copy. The inverse of `e`{.Agda} turns each `f p`{.Agda} into a membership, the nullness of membership removes the hypothesis, and `e`{.Agda} carries the result back to the copy.
<!--zh-->
**引理** (`∈-smallNull`{.Agda}) 成员关系的小副本是零化的。给定不可反驳的 `P`{.Agda}，以及每个证明 `p`{.Agda} 之下副本的证明 `f p`{.Agda}，并把成员关系与其副本之间的等价记作 `e`{.Agda}。`e`{.Agda} 的逆把每个 `f p`{.Agda} 变成成员关系的证明，成员关系的零化性去掉假设，`e`{.Agda} 再把结果带回副本。
<!--ja-->
**補題** (`∈-smallNull`{.Agda}) 帰属の小さな複製は零化的である。反論不能な `P`{.Agda} と、各証明 `p`{.Agda} のもとでの複製の証明 `f p`{.Agda} が与えられたとし、帰属とその複製の間の同値を `e`{.Agda} と書く。`e`{.Agda} の逆が各 `f p`{.Agda} を帰属の証明に変え、帰属の零化性が仮定を外し、`e`{.Agda} が結果を複製へ戻す。
<!--/-->

```agda
∈-smallNull : (z v : V♯) → isNull ℓ (∈-small z v .fst)
∈-smallNull z v P d f = equivFun e ((z ∈ v) .snd P d λ p → invEq e (f p))
  where e = ∈-small z v .snd
```

<!--en-->
## Presentations and separation by a condition

A set built by `glue`{.Agda} is not of the form `sett X ix`{.Agda}. Every set nevertheless equals a presented set in the sense of the sheaf existential. A presented set can be cut down to the members that satisfy a small condition by restricting its index type.

**Definition** (`isPresented`{.Agda}) For a set `v`{.Agda}, `isPresented v`{.Agda} is the proposition that, in the sense of the sheaf existential, `v`{.Agda} equals `sett X ix`{.Agda} for some type `X : Type ℓ`{.Agda} and family `ix`{.Agda}.
<!--zh-->
## 呈现与按条件分离

由 `glue`{.Agda} 构造的集合不具有 `sett X ix`{.Agda} 的形式。尽管如此，每个集合在层化存在量化的意义下都等于某个呈现集合；而呈现集合可以通过限制它的索引类型，缩小到满足某个小条件的元素。

**定义** (`isPresented`{.Agda}) 给定集合 `v`{.Agda}，`isPresented v`{.Agda} 是这样的命题：在层化存在量化的意义下，对某个类型 `X : Type ℓ`{.Agda} 与族 `ix`{.Agda}，`v`{.Agda} 等于 `sett X ix`{.Agda}。
<!--ja-->
## 提示と条件による分出

`glue`{.Agda} で作った集合は `sett X ix`{.Agda} の形をしていない。それでもすべての集合は、層化存在量化の意味で、ある提示された集合に等しい。また提示された集合は、添字型を制限することで、小さな条件を満たす要素だけに切り詰められる。

**定義** (`isPresented`{.Agda}) 集合 `v`{.Agda} に対し、`isPresented v`{.Agda} は、層化存在量化の意味で、ある型 `X : Type ℓ`{.Agda} と族 `ix`{.Agda} について `v`{.Agda} が `sett X ix`{.Agda} に等しい、という命題である。
<!--/-->

```agda
isPresented : V♯ → hProp (ℓ-suc ℓ)
isPresented v = ∥ Σ[ X ∶ Type ℓ ] Σ[ ix ∶ (X → V♯) ] (sett X ix ≡ v) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Theorem** (`presented`{.Agda}) Every set is presented. The statement is a proposition, so `elimProp`{.Agda} applies. The set `sett X ix`{.Agda} is presented by `X`{.Agda} and `ix`{.Agda} themselves. For a glued set, the sheaf existential is null (`null∥∥♯`{.Agda}), so it suffices to give a presentation under each proof `p`{.Agda}: that of `h p`{.Agda}, transported along `glue-β`{.Agda}.
<!--zh-->
**定理** (`presented`{.Agda}) 每个集合都是呈现的。该陈述是命题，所以 `elimProp`{.Agda} 适用。集合 `sett X ix`{.Agda} 由 `X`{.Agda} 与 `ix`{.Agda} 本身呈现。对粘合集合，层化存在量化是零化的 (`null∥∥♯`{.Agda})，所以只需在每个证明 `p`{.Agda} 之下给出一个呈现：取 `h p`{.Agda} 的呈现，沿 `glue-β`{.Agda} 搬运。
<!--ja-->
**定理** (`presented`{.Agda}) すべての集合は提示されている。主張は命題なので `elimProp`{.Agda} が使える。集合 `sett X ix`{.Agda} は `X`{.Agda} と `ix`{.Agda} そのものによって提示される。貼り合わせた集合では、層化存在量化は零化的である (`null∥∥♯`{.Agda}) ので、各証明 `p`{.Agda} のもとで提示を与えれば足りる。`h p`{.Agda} の提示を `glue-β`{.Agda} に沿って輸送すればよい。
<!--/-->

```agda
presented : (v : V♯) → ⟨ isPresented v ⟩
presented = elimProp (λ v → isPresented v .snd)
  (λ X ix _ → ∣ X , ix , refl ∣♯)
  (λ P d h ih → null∥∥♯ _ P d λ p →
     subst (λ v → ⟨ isPresented v ⟩) (sym (glue-β P d h p)) (ih p))
```

<!--en-->
Separation here is the operation of set theory that keeps the members satisfying a condition, not the constructor `sep`{.Agda}. Fix a condition `φ`{.Agda} on sets valued in the small truth values. Because each `φ (ix x)`{.Agda} is small, the indices `x`{.Agda} of a presentation `ix`{.Agda} that satisfy it form a type at level `ℓ`{.Agda}, which indexes a set. The module below defines this separation `separate₀`{.Agda} by recursion and proves that its members are exactly the members of the original set that satisfy `φ`{.Agda}.
<!--zh-->
这里的分离是集合论中保留满足某个条件的元素的运算，而不是构造子 `sep`{.Agda}。固定一个取值于小真值的集合上的条件 `φ`{.Agda}。因为每个 `φ (ix x)`{.Agda} 都是小的，呈现 `ix`{.Agda} 中满足它的索引 `x`{.Agda} 构成等级 `ℓ`{.Agda} 上的类型，可以索引一个集合。下面的模块递归地定义这一分离 `separate₀`{.Agda}，并证明它的元素恰是原集合中满足 `φ`{.Agda} 的元素。
<!--ja-->
ここでの分出は、条件を満たす要素を残す集合論の操作であり、構成子 `sep`{.Agda} のことではない。小さな真理値に値をとる集合上の条件 `φ`{.Agda} を固定する。各 `φ (ix x)`{.Agda} は小さいので、提示 `ix`{.Agda} の添字 `x`{.Agda} のうちそれを満たすものはレベル `ℓ`{.Agda} の型をなし、集合を添字づける。次のモジュールは、この分出 `separate₀`{.Agda} を再帰で定め、その要素がちょうど元の集合の要素のうち `φ`{.Agda} を満たすものであることを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : V♯ → Ω♯ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Sub`{.Agda}) For a presentation `ix : X → V♯`{.Agda}, `Sub X ix`{.Agda} is the type of indices `x`{.Agda} together with a proof of `φ (ix x)`{.Agda}. It lies at level `ℓ`{.Agda} because the truth value `φ (ix x)`{.Agda} is small.
<!--zh-->
**构造** (`Sub`{.Agda}) 给定呈现 `ix : X → V♯`{.Agda}，`Sub X ix`{.Agda} 是索引 `x`{.Agda} 连同 `φ (ix x)`{.Agda} 的证明所成的类型。它位于等级 `ℓ`{.Agda}，因为真值 `φ (ix x)`{.Agda} 是小的。
<!--ja-->
**構成** (`Sub`{.Agda}) 提示 `ix : X → V♯`{.Agda} に対し、`Sub X ix`{.Agda} は添字 `x`{.Agda} と `φ (ix x)`{.Agda} の証明との組の型である。真理値 `φ (ix x)`{.Agda} が小さいので、これはレベル `ℓ`{.Agda} にある。
<!--/-->

```agda
  private
    Sub : (X : Type ℓ) → (X → V♯) → Type ℓ
    Sub X ix = Σ[ x ∶ X ] ⟨ φ (ix x) ⟩♯
```

<!--en-->
**Lemma** (`transfer₀`{.Agda}) Coverings pass to the subtypes. If every `ix x`{.Agda} is a value of `iy`{.Agda} in the sense of the sheaf existential, the same holds for the presentations restricted to `Sub X ix`{.Agda} and `Sub Y iy`{.Agda}. For `u : Sub X ix`{.Agda}, the covering gives an index `y`{.Agda} with `iy y ≡ ix (u .fst)`{.Agda}, and transporting the proof of `φ`{.Agda} back along this path puts `y`{.Agda} into `Sub Y iy`{.Agda}.
<!--zh-->
**引理** (`transfer₀`{.Agda}) 覆盖传到子类型上：若每个 `ix x`{.Agda} 在层化存在量化的意义下是 `iy`{.Agda} 的取值，则限制到 `Sub X ix`{.Agda} 与 `Sub Y iy`{.Agda} 的呈现也是如此。对 `u : Sub X ix`{.Agda}，覆盖给出索引 `y`{.Agda}，使 `iy y ≡ ix (u .fst)`{.Agda}；把 `φ`{.Agda} 的证明沿这条路径反向搬运，就使 `y`{.Agda} 属于 `Sub Y iy`{.Agda}。
<!--ja-->
**補題** (`transfer₀`{.Agda}) 被覆は部分型へ移る。各 `ix x`{.Agda} が層化存在量化の意味で `iy`{.Agda} の値なら、`Sub X ix`{.Agda} と `Sub Y iy`{.Agda} に制限した提示についても同じことが成り立つ。`u : Sub X ix`{.Agda} に対し、被覆は `iy y ≡ ix (u .fst)`{.Agda} を満たす添字 `y`{.Agda} を与え、`φ`{.Agda} の証明をこのパスに沿って逆向きに輸送すれば、`y`{.Agda} は `Sub Y iy`{.Agda} に入る。
<!--/-->

```agda
    transfer₀ : {X Y : Type ℓ} {ix : X → V♯} {iy : Y → V♯}
              → ((x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ])
              → (u : Sub X ix) → ∥ fiber (λ (t : Sub Y iy) → iy (t .fst)) (ix (u .fst)) ∥♯[ ℓ ]
    transfer₀ f u = map♯
      (λ v → (v .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (v .snd)) (u .snd)) , v .snd) (f (u .fst))
```

<!--en-->
**Definition** (`separate₀`{.Agda}) For a set `v`{.Agda}, define the set `separate₀ v`{.Agda} of the members of `v`{.Agda} that satisfy `φ`{.Agda} by recursion on `v`{.Agda}. A presented set `sett X ix`{.Agda} goes to the set presented by `Sub X ix`{.Agda}.
<!--zh-->
**定义** (`separate₀`{.Agda}) 给定集合 `v`{.Agda}，对 `v`{.Agda} 递归地定义由 `v`{.Agda} 中满足 `φ`{.Agda} 的元素所成的集合 `separate₀ v`{.Agda}。呈现集合 `sett X ix`{.Agda} 送到由 `Sub X ix`{.Agda} 呈现的集合。
<!--ja-->
**定義** (`separate₀`{.Agda}) 集合 `v`{.Agda} に対し、`v`{.Agda} の要素のうち `φ`{.Agda} を満たすものの集合 `separate₀ v`{.Agda} を、`v`{.Agda} についての再帰で定める。提示された集合 `sett X ix`{.Agda} は、`Sub X ix`{.Agda} で提示された集合へ送られる。
<!--/-->

```agda
  separate₀ : V♯ → V♯
  separate₀ (sett X ix) = sett (Sub X ix) (λ u → ix (u .fst))
```

<!--en-->
On the path constructor `seteq`{.Agda}, the two restricted presentations give equal sets by `seteq`{.Agda} again, with the coverings given by `transfer₀`{.Agda}.
<!--zh-->
在路径构造子 `seteq`{.Agda} 上，两个限制后的呈现再由 `seteq`{.Agda} 给出相等的集合，覆盖由 `transfer₀`{.Agda} 给出。
<!--ja-->
パスの構成子 `seteq`{.Agda} では、制限した二つの提示は再び `seteq`{.Agda} により等しい集合を与え、被覆は `transfer₀`{.Agda} が与える。
<!--/-->

```agda
  separate₀ (seteq X Y ix iy f g i) =
    seteq (Sub X ix) (Sub Y iy) (λ u → ix (u .fst)) (λ u → iy (u .fst)) (transfer₀ f) (transfer₀ g) i
```

<!--en-->
A glued set goes to the gluing of the separated parts, and `glue-β`{.Agda} goes to the gluing law.
<!--zh-->
粘合集合送到各部分分离后的粘合，`glue-β`{.Agda} 送到粘合定律。
<!--ja-->
貼り合わせた集合は、分出した部分の貼り合わせへ送られ、`glue-β`{.Agda} は貼り合わせの法則へ送られる。
<!--/-->

```agda
  separate₀ (glue P d h) = glue P d (λ p → separate₀ (h p))
  separate₀ (glue-β P d h p i) = glue-β P d (λ p → separate₀ (h p)) p i
```

<!--en-->
The constructors `sep`{.Agda} and `trunc`{.Agda} go to themselves.
<!--zh-->
构造子 `sep`{.Agda} 与 `trunc`{.Agda} 送到它们自身。
<!--ja-->
構成子 `sep`{.Agda} と `trunc`{.Agda} は、それ自身へ送られる。
<!--/-->

```agda
  separate₀ (sep P d x y k i) = sep P d (separate₀ x) (separate₀ y) (λ p j → separate₀ (k p j)) i
  separate₀ (trunc x y p q i j) =
    trunc (separate₀ x) (separate₀ y) (λ k → separate₀ (p k)) (λ k → separate₀ (q k)) i j
```

<!--en-->
Membership, the bisimulation and separation are the recursions out of `V♯`{.Agda} in this chapter. In each, `sett`{.Agda} and `seteq`{.Agda} need a construction of their own. The four constructors that make `V♯`{.Agda} a sheaf and an h-set go to the same structure of the target. Each target is therefore an h-set with a gluing operation and its two laws, and hence a sheaf.

| constructor | `_∈_`{.Agda} into `Ω♯⁺ ℓ`{.Agda} | `_~_`{.Agda} into `Ω♯ ℓ`{.Agda} | `separate₀`{.Agda} into `V♯`{.Agda} |
| --- | --- | --- | --- |
| `glue`{.Agda} | `glueHProp♯`{.Agda} | `glue₀`{.Agda} | `glue`{.Agda} |
| `glue-β`{.Agda} | `glueHProp♯-β`{.Agda} | `glue₀-β`{.Agda} | `glue-β`{.Agda} |
| `sep`{.Agda} | `sepHProp♯`{.Agda} | `sep₀`{.Agda} | `sep`{.Agda} |
| `trunc`{.Agda} | `isSetHProp♯`{.Agda} | `isSetHProp♯`{.Agda} | `trunc`{.Agda} |
: The constructors `glue`{.Agda}, `glue-β`{.Agda}, `sep`{.Agda} and `trunc`{.Agda} go to the gluing, its law, separation and the h-set structure of each target

**Lemma** (`separate₀→`{.Agda}) A member of `separate₀ v`{.Agda} is a member of `v`{.Agda} that satisfies `φ`{.Agda}. The statement is a proposition, so `elimProp`{.Agda} applies.
<!--zh-->
成员关系、互模拟与分离是本章中从 `V♯`{.Agda} 出发的递归。在每一个递归中，`sett`{.Agda} 与 `seteq`{.Agda} 都需要专门的构造，而使 `V♯`{.Agda} 成为[层]{.term-ref #sheaf}与 h-集合的四个构造子，都送到目标的相应结构。因此每个目标都是带有粘合运算及其两条定律的 h-集合，从而是[层]{.term-ref #sheaf}。

| 构造子 | `_∈_`{.Agda} 到 `Ω♯⁺ ℓ`{.Agda} | `_~_`{.Agda} 到 `Ω♯ ℓ`{.Agda} | `separate₀`{.Agda} 到 `V♯`{.Agda} |
| --- | --- | --- | --- |
| `glue`{.Agda} | `glueHProp♯`{.Agda} | `glue₀`{.Agda} | `glue`{.Agda} |
| `glue-β`{.Agda} | `glueHProp♯-β`{.Agda} | `glue₀-β`{.Agda} | `glue-β`{.Agda} |
| `sep`{.Agda} | `sepHProp♯`{.Agda} | `sep₀`{.Agda} | `sep`{.Agda} |
| `trunc`{.Agda} | `isSetHProp♯`{.Agda} | `isSetHProp♯`{.Agda} | `trunc`{.Agda} |
: 构造子 `glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda} 与 `trunc`{.Agda} 分别送到每个目标的粘合、粘合定律、分离与 h-集合结构

**引理** (`separate₀→`{.Agda}) `separate₀ v`{.Agda} 的元素是 `v`{.Agda} 中满足 `φ`{.Agda} 的元素。该陈述是命题，所以 `elimProp`{.Agda} 适用。
<!--ja-->
帰属関係、双模倣、分出が、本章における `V♯`{.Agda} からの再帰である。どの再帰でも `sett`{.Agda} と `seteq`{.Agda} には固有の構成が要るが、`V♯`{.Agda} を層と h-集合にする四つの構成子は、行き先の同じ構造へ送られる。したがってどの行き先も、貼り合わせの操作とその二つの法則をもつ h-集合であり、それゆえ層である。

| 構成子 | `Ω♯⁺ ℓ`{.Agda} への `_∈_`{.Agda} | `Ω♯ ℓ`{.Agda} への `_~_`{.Agda} | `V♯`{.Agda} への `separate₀`{.Agda} |
| --- | --- | --- | --- |
| `glue`{.Agda} | `glueHProp♯`{.Agda} | `glue₀`{.Agda} | `glue`{.Agda} |
| `glue-β`{.Agda} | `glueHProp♯-β`{.Agda} | `glue₀-β`{.Agda} | `glue-β`{.Agda} |
| `sep`{.Agda} | `sepHProp♯`{.Agda} | `sep₀`{.Agda} | `sep`{.Agda} |
| `trunc`{.Agda} | `isSetHProp♯`{.Agda} | `isSetHProp♯`{.Agda} | `trunc`{.Agda} |
: 構成子 `glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda}、`trunc`{.Agda} は、それぞれの行き先の貼り合わせ、その法則、分離、h-集合の構造へ送られる

**補題** (`separate₀→`{.Agda}) `separate₀ v`{.Agda} の要素は、`v`{.Agda} の要素で `φ`{.Agda} を満たすものである。主張は命題なので `elimProp`{.Agda} が使える。
<!--/-->

```agda
  separate₀→ : (z v : V♯) → z ∈ᵗ separate₀ v → (z ∈ᵗ v) × ⟨ φ z ⟩♯
```

<!--en-->
**Proof** Eliminate on `v`{.Agda}, with one step for presented sets and one for glued sets.
<!--zh-->
**证明** 对 `v`{.Agda} 消去，呈现集合与粘合集合各有一步。
<!--ja-->
**証明** `v`{.Agda} について除去し、提示された集合と貼り合わせた集合に一つずつ段がある。
<!--/-->

```agda
  separate₀→ z = elimProp (λ v → isPropΠ λ _ → isProp× (isProp∈ᵗ z v) ⟨ φ z .fst ⟩isProp)
    settCase glueCase
    where
```

<!--en-->
For a presented set, membership of `z`{.Agda} in the restricted presentation is a sheaf existential. Its witnesses are indices `x`{.Agda} with `φ (ix x)`{.Agda}, each with a path from `ix x`{.Agda} to `z`{.Agda}. The goal is a product of two null propositions, null by `null×`{.Agda}, so `rec♯`{.Agda} lets us use an actual such index. It witnesses membership in `sett X ix`{.Agda}, and transporting `φ (ix x)`{.Agda} along the path gives `φ z`{.Agda}.
<!--zh-->
对呈现集合，`z`{.Agda} 属于限制后的呈现，在层化存在量化的意义下，是指存在满足 `φ (ix x)`{.Agda} 的索引 `x`{.Agda} 以及从 `ix x`{.Agda} 到 `z`{.Agda} 的路径。目标是两个零化命题的积，由 `null×`{.Agda} 是零化的，所以 `rec♯`{.Agda} 允许我们使用一个实际的这样的索引。它见证 `z`{.Agda} 属于 `sett X ix`{.Agda}，而把 `φ (ix x)`{.Agda} 沿路径搬运就得到 `φ z`{.Agda}。
<!--ja-->
提示された集合では、制限した提示への `z`{.Agda} の帰属は、層化存在量化の意味で、`φ (ix x)`{.Agda} を満たす添字 `x`{.Agda} と `ix x`{.Agda} から `z`{.Agda} へのパスである。ゴールは二つの零化命題の積であり、`null×`{.Agda} により零化的なので、`rec♯`{.Agda} によりそのような実際の添字を使える。それが `sett X ix`{.Agda} への帰属の証人となり、`φ (ix x)`{.Agda} をパスに沿って輸送すれば `φ z`{.Agda} が得られる。
<!--/-->

```agda
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ separate₀ (sett X ix) → (z ∈ᵗ sett X ix) × ⟨ φ z ⟩♯
    settCase X ix _ = rec♯ (((z ∈ᵗ sett X ix) × ⟨ φ z ⟩♯) , isProp× (isProp∈ᵗ z (sett X ix)) ⟨ φ z .fst ⟩isProp)
      (null× ℓ ((z ∈ sett X ix) .fst) (φ z .fst) ((z ∈ sett X ix) .snd) (φ z .snd))
      λ u → ∣ u .fst .fst , u .snd ∣♯ , subst (λ w → ⟨ φ w ⟩♯) (u .snd) (u .fst .snd)
```

<!--en-->
For a glued set, membership in `separate₀ (glue P d h)`{.Agda} gives membership in each `separate₀ (h p)`{.Agda}. The induction hypothesis turns it into membership in `h p`{.Agda} and a proof of `φ z`{.Agda} under each proof `p`{.Agda}. The memberships together form membership in `glue P d h`{.Agda}, and `φ z`{.Agda} holds outright because it is null.
<!--zh-->
对粘合集合，属于 `separate₀ (glue P d h)`{.Agda} 给出属于每个 `separate₀ (h p)`{.Agda}。归纳假设在每个证明 `p`{.Agda} 之下把它变成属于 `h p`{.Agda} 以及 `φ z`{.Agda} 的证明。这些成员关系合在一起就是属于 `glue P d h`{.Agda}，而 `φ z`{.Agda} 因为是零化的而无条件成立。
<!--ja-->
貼り合わせた集合では、`separate₀ (glue P d h)`{.Agda} への帰属は各 `separate₀ (h p)`{.Agda} への帰属を与える。帰納法の仮定が、各証明 `p`{.Agda} のもとで、それを `h p`{.Agda} への帰属と `φ z`{.Agda} の証明に変える。それらの帰属を合わせたものが `glue P d h`{.Agda} への帰属であり、`φ z`{.Agda} は零化的なので無条件に成り立つ。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ separate₀ (h p) → (z ∈ᵗ h p) × ⟨ φ z ⟩♯)
             → z ∈ᵗ separate₀ (glue P d h) → (z ∈ᵗ glue P d h) × ⟨ φ z ⟩♯
    glueCase P d h ih m = (λ p → ih p (m p) .fst) , φ z .snd P d (λ p → ih p (m p) .snd)
```

<!--en-->
**Lemma** (`separate₀←`{.Agda}) Conversely, a member of `v`{.Agda} that satisfies `φ`{.Agda} is a member of `separate₀ v`{.Agda}. Again `elimProp`{.Agda} applies.
<!--zh-->
**引理** (`separate₀←`{.Agda}) 反过来，`v`{.Agda} 中满足 `φ`{.Agda} 的元素是 `separate₀ v`{.Agda} 的元素。同样由 `elimProp`{.Agda} 证明。
<!--ja-->
**補題** (`separate₀←`{.Agda}) 逆に、`v`{.Agda} の要素で `φ`{.Agda} を満たすものは `separate₀ v`{.Agda} の要素である。これも `elimProp`{.Agda} で示す。
<!--/-->

```agda
  separate₀← : (z v : V♯) → z ∈ᵗ v → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ v
  separate₀← z = elimProp (λ v → isPropΠ2 λ _ _ → isProp∈ᵗ z (separate₀ v)) settCase glueCase
    where
```

<!--en-->
For a presented set, membership of `z`{.Agda} is a sheaf existential of an index `x`{.Agda} with a path from `ix x`{.Agda} to `z`{.Agda}. Given `φ z`{.Agda}, transporting it back along the path puts `x`{.Agda} into `Sub X ix`{.Agda}, and `map♯`{.Agda} does this to every witness.
<!--zh-->
对呈现集合，`z`{.Agda} 的成员关系是带有从 `ix x`{.Agda} 到 `z`{.Agda} 的路径的索引 `x`{.Agda} 的层化存在量化。给定 `φ z`{.Agda}，把它沿路径反向搬运就使 `x`{.Agda} 属于 `Sub X ix`{.Agda}，`map♯`{.Agda} 对每个见证都这样做。
<!--ja-->
提示された集合では、`z`{.Agda} の帰属は、`ix x`{.Agda} から `z`{.Agda} へのパスをもつ添字 `x`{.Agda} の層化存在量化である。`φ z`{.Agda} が与えられれば、それをパスに沿って逆向きに輸送すると `x`{.Agda} は `Sub X ix`{.Agda} に入り、`map♯`{.Agda} がこれを各証人に施す。
<!--/-->

```agda
    settCase : (X : Type ℓ) (ix : X → V♯) → _ → z ∈ᵗ sett X ix → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (sett X ix)
    settCase X ix _ m q = map♯ (λ u → (u .fst , subst (λ w → ⟨ φ w ⟩♯) (sym (u .snd)) q) , u .snd) m
```

<!--en-->
For a glued set, membership in `glue P d h`{.Agda} and in its separation are universal quantifications over the proofs `p`{.Agda}, and under each `p`{.Agda} the induction hypothesis applies.
<!--zh-->
对粘合集合，属于 `glue P d h`{.Agda} 与属于它分离后的集合都是对证明 `p`{.Agda} 的全称量化，在每个 `p`{.Agda} 之下应用归纳假设即可。
<!--ja-->
貼り合わせた集合では、`glue P d h`{.Agda} への帰属もその分出への帰属も、証明 `p`{.Agda} にわたる全称量化であり、各 `p`{.Agda} のもとで帰納法の仮定を使えばよい。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → z ∈ᵗ h p → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (h p))
             → z ∈ᵗ glue P d h → ⟨ φ z ⟩♯ → z ∈ᵗ separate₀ (glue P d h)
    glueCase P d h ih m q p = ih p (m p) q
```

</div>
</details>

<!--en-->
## Recap

The cumulative hierarchy `V♯`{.Agda} is the higher inductive type of presented sets. Its constructor `seteq`{.Agda} identifies presentations with the same values, in the sense of the sheaf existential. The constructors `glue`{.Agda}, `glue-β`{.Agda} and `sep`{.Agda} glue along irrefutable propositions and make `V♯`{.Agda} a sheaf (`isSheafV♯`{.Agda}), and `trunc`{.Agda} makes it an h-set. Its membership `_∈_`{.Agda} and its equality (`nullPath`{.Agda}) are null propositions, which form the structure `𝒮̃ᵥ`{.Agda}, and the members of a set form the type `Mem`{.Agda}. Elimination into propositions (`elimProp`{.Agda}) and into null propositions (`elimNull`{.Agda}) needs only the point constructors. Sets with the same members are equal (`extensionality`{.Agda}, `extensionalV`{.Agda}). Membership is well-founded in the sheafified sense (`foundationV`{.Agda}), which gives recursion (`∈-rec`{.Agda}, `∈-rec-eq`{.Agda}) and induction (`∈-induction`{.Agda}) along membership, and no set is a member of itself (`∈-irrefl`{.Agda}). The bisimulation `_~_`{.Agda}, valued in the small truth values, is equivalent to equality (`≡≃~`{.Agda}). So the hierarchy is locally small (`locallySmall`{.Agda}), and membership has a small copy too (`∈-small`{.Agda}, `∈-smallNull`{.Agda}). Every set is presented (`presented`{.Agda}), and separation by a small condition (`separate₀`{.Agda}) has exactly the expected members (`separate₀→`{.Agda}, `separate₀←`{.Agda}).

Thus the iterative conception yields a sheaf of sets, with no assumption. Its equality and membership are null propositions with small copies, and its membership is well-founded. The next chapter turns to the type `Mem v`{.Agda} of the members of a set, which lies one level up, and asks for a copy of it at level `ℓ`{.Agda}.
<!--zh-->
## 小结

累积层级 `V♯`{.Agda} 是呈现集合的高阶归纳类型：`seteq`{.Agda} 在层化存在量化的意义下把取值相同的呈现等同起来，`glue`{.Agda}、`glue-β`{.Agda} 与 `sep`{.Agda} 沿不可反驳命题粘合，并使 `V♯`{.Agda} 成为[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，`trunc`{.Agda} 使它成为 h-集合。它的成员关系 `_∈_`{.Agda} 与相等 (`nullPath`{.Agda}) 都是零化命题，二者构成结构 `𝒮̃ᵥ`{.Agda}；集合的元素构成类型 `Mem`{.Agda}。到命题的消去 (`elimProp`{.Agda}) 与到零化命题的消去 (`elimNull`{.Agda}) 只需要点构造子的情形。有相同元素的集合相等 (`extensionality`{.Agda}、`extensionalV`{.Agda})。成员关系在层化的意义下是良基的 (`foundationV`{.Agda})，由此得到沿成员关系的递归 (`∈-rec`{.Agda}、`∈-rec-eq`{.Agda}) 与归纳 (`∈-induction`{.Agda})，并且没有集合属于它自身 (`∈-irrefl`{.Agda})。取值于小真值的互模拟 `_~_`{.Agda} 等价于相等 (`≡≃~`{.Agda})，所以[层级]{.term-ref #hierarchy}是局部小的 (`locallySmall`{.Agda})，成员关系也有小副本 (`∈-small`{.Agda}、`∈-smallNull`{.Agda})。每个集合都是呈现的 (`presented`{.Agda})，按小条件的分离 (`separate₀`{.Agda}) 恰有预期的元素 (`separate₀→`{.Agda}、`separate₀←`{.Agda})。

因此，迭代的集合观无需任何假设就给出一个集合的[层]{.term-ref #sheaf}：其中相等与成员关系都是带有小副本的零化命题，成员关系是良基的。下一章转向集合的元素类型 `Mem v`{.Agda}，它位于高一级的等级，下一章要问它在等级 `ℓ`{.Agda} 上是否有副本。
<!--ja-->
## まとめ

累積階層 `V♯`{.Agda} は提示された集合の高階帰納型である。`seteq`{.Agda} は層化存在量化の意味で同じ値をもつ提示を同一視し、`glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda} は反論不能な命題に沿って貼り合わせ、`V♯`{.Agda} を層にする (`isSheafV♯`{.Agda})。`trunc`{.Agda} はそれを h-集合にする。その帰属 `_∈_`{.Agda} と等しさ (`nullPath`{.Agda}) は零化命題であり、構造 `𝒮̃ᵥ`{.Agda} をなす。集合の要素は型 `Mem`{.Agda} をなす。命題への除去 (`elimProp`{.Agda}) と零化命題への除去 (`elimNull`{.Agda}) には点の構成子の場合だけが要る。同じ要素をもつ集合は等しい (`extensionality`{.Agda}、`extensionalV`{.Agda})。帰属は層化された意味で整礎であり (`foundationV`{.Agda})、帰属に沿った再帰 (`∈-rec`{.Agda}、`∈-rec-eq`{.Agda}) と帰納法 (`∈-induction`{.Agda}) を与え、どの集合も自分自身の要素ではない (`∈-irrefl`{.Agda})。小さな真理値に値をとる双模倣 `_~_`{.Agda} は等しさと同値であり (`≡≃~`{.Agda})、したがって階層は局所的に小さく (`locallySmall`{.Agda})、帰属も小さな複製をもつ (`∈-small`{.Agda}、`∈-smallNull`{.Agda})。すべての集合は提示されており (`presented`{.Agda})、小さな条件による分出 (`separate₀`{.Agda}) はちょうど期待される要素をもつ (`separate₀→`{.Agda}、`separate₀←`{.Agda})。

こうして反復的な集合観は、仮定なしに集合の層を与える。その等しさと帰属は小さな複製をもつ零化命題であり、帰属は整礎である。次章は、一つ上のレベルにある集合の要素の型 `Mem v`{.Agda} を取り上げ、そのレベル `ℓ`{.Agda} での複製を問う。
<!--/-->
