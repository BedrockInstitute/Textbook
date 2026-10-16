```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Absoluteness where
```

<!--en-->
# Absoluteness
<!--zh-->
# 绝对性
<!--ja-->
# 絶対性
<!--/-->

```agda
open import Base.Prelude
open import FOL.Hyperdoctrine using ( TruthValues; Hyperdoctrine; Morphism; wkₜ )
open import FOL.ZFStructure using ( ZFStructure; Uniform; module TruthView; _↾_; module Pullback )
open import FOL.Syntax using ( Term; con; var; Formula )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈
  ; Σ₁; σ-Δ₀; σ-∃; Π₁; π-Δ₀; π-∀ )
import FOL.Semantics
```

<!--en-->

Restricting a structure `𝒮`{.Agda} to a class `M`{.Agda} gives the restricted structure `𝒮 ↾ M`{.Agda}, whose carrier contains only the elements that lie in `M`{.Agda}. A formula whose constants name members of `M`{.Agda} can then be read in two ways. Inside, in `𝒮 ↾ M`{.Agda}, its variables range over the members of `M`{.Agda}; outside, in `𝒮`{.Agda}, they range over the whole carrier. Do the two readings give the same truth value? When they do for every assignment of members of `M`{.Agda} to the free variables, the formula is called **absolute** for `M`{.Agda}.

Atomic formulas agree, since the restricted structure reads the membership and equality of `𝒮`{.Agda} at first projections, and the connectives combine the same truth values in both readings. Only a quantifier can make a difference, because a variable of `𝒮`{.Agda} may take a value outside `M`{.Agda}. A bounded quantifier ranges over the members of one set, the value of its bound. Suppose that `M`{.Agda} is transitive: every member of an element of `M`{.Agda} lies in `M`{.Agda}. Then a bound in `M`{.Agda} has all its members in `M`{.Agda}, and the bounded quantifier ranges over the same elements in both readings. Hence every Δ₀ formula, which quantifies only boundedly, is absolute for a transitive class. An unbounded quantifier keeps one direction: a witness found inside is also a witness outside, and what holds for every element outside holds for every member of `M`{.Agda}. So Σ₁ truth passes upward from `𝒮 ↾ M`{.Agda} to `𝒮`{.Agda}, and Π₁ truth passes downward.

The earlier chapters reduce these laws to a few equations. Restriction is a morphism between the semantic hyperdoctrines of the two structures. The preservation theorem asks of a morphism only one equation at each quantifier of a formula, and its one-sided version only an entailment at an existential. We set up the two readings, present restriction as such a morphism, meet the obligations of Δ₀ and Σ₁ formulas, and derive the three laws. The chapter uses no assumption: the transitivity of `M`{.Agda} and the uniformity of the truth values are hypotheses of the results.
<!--zh-->

把结构 `𝒮`{.Agda} 限制到类 `M`{.Agda}，得到限制结构 `𝒮 ↾ M`{.Agda}，它的载体只含属于 `M`{.Agda} 的元素。常元都命名 `M`{.Agda} 中元素的公式于是有两种读法：在内层的 `𝒮 ↾ M`{.Agda} 中读，变元只取 `M`{.Agda} 的元素；在外层的 `𝒮`{.Agda} 中读，变元取遍整个载体。两种读法给出的真值相同吗？如果无论怎样把 `M`{.Agda} 的元素指派给自由变元，两种读法给出的真值都相同，就称这条公式对 `M`{.Agda} 是**绝对的**。

原子公式在两种读法下一致：限制结构在第一投影上读取 `𝒮`{.Agda} 的成员关系与相等，而联结词在两种读法中组合的是同样的真值。只有量词可能造成差别，因为 `𝒮`{.Agda} 的变元可以取 `M`{.Agda} 之外的值。有界量词的取值范围是一个集合的元素，这个集合就是界限的值。设 `M`{.Agda} 是传递的，即 `M`{.Agda} 中元素的元素仍属于 `M`{.Agda}。那么属于 `M`{.Agda} 的界限，其元素也都属于 `M`{.Agda}，有界量词在两种读法中遍历同样的元素。因此，只作有界量化的 Δ₀ 公式对传递类都是绝对的。无界量词保留一个方向：在内层找到的见证在外层也是见证，对外层每个元素成立的命题对 `M`{.Agda} 的每个元素也成立。所以 Σ₁ 真值从 `𝒮 ↾ M`{.Agda} 向上传到 `𝒮`{.Agda}，Π₁ 真值则向下传递。

前面几章已把这些规律归结为少数几个等式。限制是两个结构的语义语境谓词预层之间的态射，而保持定理只要求态射在公式的每个量词处满足一个等式；它的单向版本在存在量化处只要求一个蕴含。本章先建立两种读法，再把限制表示为这样的态射，然后满足 Δ₀ 公式与 Σ₁ 公式的义务，最后推出三条规律。本章不使用任何假设：`M`{.Agda} 的传递性与真值的一致性都是结果的前提。
<!--ja-->

構造 `𝒮`{.Agda} をクラス `M`{.Agda} に制限すると、制限された構造 `𝒮 ↾ M`{.Agda} が得られ、その台には `M`{.Agda} に属する元だけが含まれる。定数がすべて `M`{.Agda} の元を名指す論理式は、こうして二通りに読める。内側では `𝒮 ↾ M`{.Agda} の中で読み、変数は `M`{.Agda} の元だけを動く。外側では `𝒮`{.Agda} の中で読み、変数は台全体を動く。二つの読み方は同じ真理値を与えるだろうか。自由変数に `M`{.Agda} の元をどう割り当てても二つの読み方が同じ真理値を与えるとき、その論理式を `M`{.Agda} について**絶対的**と呼ぶ。

原子論理式では二つの読み方は一致する。制限された構造は `𝒮`{.Agda} の所属と等号を第一射影の上で読み、結合子はどちらの読み方でも同じ真理値を組み合わせるからである。`𝒮`{.Agda} の変数は `M`{.Agda} の外の値もとりうるので、違いが生じうるのは量化子だけである。有界量化子が動くのは一つの集合の要素であり、その集合は範囲を与える項の値である。`M`{.Agda} が推移的、すなわち `M`{.Agda} の元の要素がまた `M`{.Agda} に属するとする。すると `M`{.Agda} に属する範囲の要素はすべて `M`{.Agda} に属し、有界量化子はどちらの読み方でも同じ元を動く。したがって、有界な量化しか使わない Δ₀ 論理式は、推移的クラスについてすべて絶対的である。非有界量化子は一方向だけを保つ。内側で見つかった証人は外側でも証人であり、外側のすべての元について成り立つことは `M`{.Agda} のすべての元について成り立つ。こうして Σ₁ の真理は `𝒮 ↾ M`{.Agda} から `𝒮`{.Agda} へ上向きに、Π₁ の真理は下向きに伝わる。

これまでの章によって、これらの法則はいくつかの等式に帰着する。制限は二つの構造の意味論的なハイパードクトリンの間の射であり、保存定理は射に対して、論理式の各量化子で等式を一つ求めるだけである。その片側の版は、存在量化では含意を一つ求めるだけである。本章では、まず二つの読み方を設定し、次に制限をそのような射として表し、Δ₀ 論理式と Σ₁ 論理式の義務を満たし、最後に三つの法則を導く。本章は仮定を使わない。`M`{.Agda} の推移性と真理値の一様性は、結果の前提である。
<!--/-->

<!--en-->
## One formula, two readings

Set theory usually reads a formula inside `M`{.Agda} by relativizing it, that is, by bounding each of its quantifiers by `M`{.Agda}. The restricted structure makes this syntactic step unnecessary. The carrier of `𝒮 ↾ M`{.Agda} consists of the elements of `S`{.Agda} that lie in `M`{.Agda}, each paired with a proof of it. The quantifiers of the inner reading therefore already range over the members of `M`{.Agda}, and satisfaction is defined for every structure. The constants of a formula are taken from the same inner carrier. Each constant then names a member of `M`{.Agda}, as the definition of absoluteness requires of the parameters, and one formula can be read in both structures.

The two readings use different truth-value objects, since their quantifiers range over different carriers. The module `Worlds`{.Agda} therefore fixes, besides `𝒮`{.Agda} and `M`{.Agda}, a family `𝒯`{.Agda} of truth-value objects, one over every carrier in `Type (ℓ-suc ℓ)`{.Agda}. All of them take values in the same set `Ω`{.Agda}. Transitivity is not yet assumed; the two readings exist for every class.
<!--zh-->
## 一条公式，两种读法

集合论通常通过[相对化]{.term-ref #relativization}在 `M`{.Agda} 中读公式，即把公式的每个量词都限制到 `M`{.Agda} 上。限制结构省去了这一句法步骤。`𝒮 ↾ M`{.Agda} 的载体由 `S`{.Agda} 中属于 `M`{.Agda} 的元素组成，每个元素都配有属于 `M`{.Agda} 的证明。所以内层读法的量词本来就只取 `M`{.Agda} 的元素，而满足关系对任何结构都有定义。公式的常元也取自这个内层载体。于是每个常元都命名 `M`{.Agda} 的一个元素，这正是绝对性的定义对参数的要求，同一条公式也就能在两个结构中读。

两种读法要用不同的真值对象，因为它们的量词取遍不同的载体。因此，模块 `Worlds`{.Agda} 除了结构 `𝒮`{.Agda} 与类 `M`{.Agda} 之外，还固定一族 `𝒯`{.Agda}：它在 `Type (ℓ-suc ℓ)`{.Agda} 中的每个载体上给出一个真值对象，这些真值对象都取值于同一个集合 `Ω`{.Agda}。这里还不假设传递性；两种读法对任何类都存在。
<!--ja-->
## 一つの論理式、二つの読み方

集合論では通常、論理式を `M`{.Agda} の中で読むために[相対化]{.term-ref #relativization}を行い、論理式の各量化子を `M`{.Agda} に制限する。制限された構造を使えば、この構文上の手順はいらない。`𝒮 ↾ M`{.Agda} の台は、`S`{.Agda} の元のうち `M`{.Agda} に属するものに、そのことの証明を組にしたものからなる。したがって内側の読み方の量化子ははじめから `M`{.Agda} の元だけを動き、充足関係はどの構造についても定義されている。論理式の定数もこの内側の台からとる。すると各定数は `M`{.Agda} の元を名指し、これは絶対性の定義がパラメータに課す条件にほかならない。こうして同じ論理式を二つの構造で読める。

二つの読み方では量化子が異なる台を動くので、異なる真理値対象を使う。そこでモジュール `Worlds`{.Agda} は、構造 `𝒮`{.Agda} とクラス `M`{.Agda} に加えて、`Type (ℓ-suc ℓ)`{.Agda} の各台の上に真理値対象を一つずつ与える族 `𝒯`{.Agda} を固定する。これらの真理値対象はすべて同じ集合 `Ω`{.Agda} に値をとる。推移性はまだ仮定しない。二つの読み方はどのクラスについても存在する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Worlds {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
              (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ))
              (M : ZFStructure.S 𝒮 → hProp (ℓ-suc ℓ)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside the module, the carrier `S`{.Agda} and the relations of `𝒮`{.Agda} are used without qualification.
<!--zh-->
在模块内部，直接使用 `𝒮`{.Agda} 的载体 `S`{.Agda} 及其关系，不加限定。
<!--ja-->
モジュールの中では、`𝒮`{.Agda} の台 `S`{.Agda} とその関係を修飾なしで使う。
<!--/-->

```agda
  open ZFStructure 𝒮
```

<!--en-->
**Construction** (`SM`{.Agda} `𝒮M`{.Agda})

- `SM`{.Agda} is the inner carrier: its elements are pairs of an `x : S`{.Agda} and a proof of `x ∈ᶜ M`{.Agda}.
- `𝒮M`{.Agda} is the restricted structure `𝒮 ↾ M`{.Agda}, whose relations are those of `𝒮`{.Agda} read at first projections.

The module `SemV`{.Agda} is the semantics of the outer structure `𝒮`{.Agda}, with the truth-value object `𝒯 S`{.Agda} over its carrier.
<!--zh-->
**构造** (`SM`{.Agda} `𝒮M`{.Agda})

- `SM`{.Agda} 是内层载体：它的元素是由 `x : S`{.Agda} 与 `x ∈ᶜ M`{.Agda} 的证明组成的对。
- `𝒮M`{.Agda} 是限制结构 `𝒮 ↾ M`{.Agda}，它的关系就是在第一投影上读取的 `𝒮`{.Agda} 的关系。

模块 `SemV`{.Agda} 是外层结构 `𝒮`{.Agda} 的语义，使用其载体上的真值对象 `𝒯 S`{.Agda}。
<!--ja-->
**構成** (`SM`{.Agda} `𝒮M`{.Agda})

- `SM`{.Agda} は内側の台である。その元は `x : S`{.Agda} と `x ∈ᶜ M`{.Agda} の証明の対である。
- `𝒮M`{.Agda} は制限された構造 `𝒮 ↾ M`{.Agda} であり、その関係は第一射影の上で読んだ `𝒮`{.Agda} の関係である。

モジュール `SemV`{.Agda} は外側の構造 `𝒮`{.Agda} の意味論であり、その台の上の真理値対象 `𝒯 S`{.Agda} を使う。
<!--/-->

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)

  𝒮M : ZFStructure (ℓ-suc ℓ) Ω
  𝒮M = 𝒮 ↾ M

  module SemV = FOL.Semantics 𝒮 (𝒯 S)
```

<!--en-->
The semantics `SemM`{.Agda} of the inner structure uses the truth-value object `𝒯 SM`{.Agda}. Both semantics are taken at the constant domain `SM`{.Agda}, and they differ in the constant interpretation. The outer reading interprets a constant by its first projection, `ι = (λ p → p .fst)`{.Agda}, so in `𝒮`{.Agda} a constant denotes the member of `M`{.Agda} that it names. Its satisfaction relation and term evaluation are written `_⊨ᵛ_`{.Agda} and `⟦_⟧ᵛ`{.Agda}, read *evaluated outside*.
<!--zh-->
内层结构的语义 `SemM`{.Agda} 使用真值对象 `𝒯 SM`{.Agda}。两套语义都取常元域 `SM`{.Agda}，区别在于常元解释。外层读法用第一投影解释常元，即 `ι = (λ p → p .fst)`{.Agda}，所以常元在 `𝒮`{.Agda} 中指称它所命名的 `M`{.Agda} 的元素。它的满足关系与词项求值记作 `_⊨ᵛ_`{.Agda} 与 `⟦_⟧ᵛ`{.Agda}，读作「在外层求值」。
<!--ja-->
内側の構造の意味論 `SemM`{.Agda} は真理値対象 `𝒯 SM`{.Agda} を使う。どちらの意味論も定数域を `SM`{.Agda} とし、違いは定数解釈にある。外側の読み方は定数を第一射影で解釈する。すなわち `ι = (λ p → p .fst)`{.Agda} であり、定数は `𝒮`{.Agda} の中で、それが名指す `M`{.Agda} の元を指す。その充足関係と項の評価を `_⊨ᵛ_`{.Agda} と `⟦_⟧ᵛ`{.Agda} と書き、「外側で評価する」と読む。
<!--/-->

```agda
  module SemM = FOL.Semantics 𝒮M (𝒯 SM)

  open module V = SemV.At SM (λ p → p .fst) public
    renaming ( _⊨_ to _⊨ᵛ_ ; ⟦_⟧ to ⟦_⟧ᵛ )
```

<!--en-->
The inner reading interprets a constant as itself, `ι = id`{.Agda}: in `𝒮 ↾ M`{.Agda} a constant is the pair that it names. Its notation is `_⊨ᵐ_`{.Agda} and `⟦_⟧ᵐ`{.Agda}, read *evaluated inside*. For an inner environment `δ : Vec SM n`{.Agda}, a formula `φ`{.Agda} thus has two truth values. The inner one is `δ ⊨ᵐ φ`{.Agda}; the outer one, `(map (λ p → p .fst) δ) ⊨ᵛ φ`{.Agda}, replaces each entry of `δ`{.Agda} by its first projection. On atomic formulas the two agree, because the relations of `𝒮 ↾ M`{.Agda} are those of `𝒮`{.Agda} at first projections.
<!--zh-->
内层读法把常元解释为其自身，即 `ι = id`{.Agda}：在 `𝒮 ↾ M`{.Agda} 中，常元就是它所命名的对。它的记号是 `_⊨ᵐ_`{.Agda} 与 `⟦_⟧ᵐ`{.Agda}，读作「在内层求值」。于是，给定内层环境 `δ : Vec SM n`{.Agda}，公式 `φ`{.Agda} 既有内层真值 `δ ⊨ᵐ φ`{.Agda}，也有外层真值 `(map (λ p → p .fst) δ) ⊨ᵛ φ`{.Agda}，后者把 `δ`{.Agda} 的每一项换成它的第一投影。在原子公式上两者一致，因为 `𝒮 ↾ M`{.Agda} 的关系就是在第一投影上读取的 `𝒮`{.Agda} 的关系。
<!--ja-->
内側の読み方は定数をそれ自身として解釈する。すなわち `ι = id`{.Agda} であり、`𝒮 ↾ M`{.Agda} の中では、定数はそれが名指す対そのものである。記号は `_⊨ᵐ_`{.Agda} と `⟦_⟧ᵐ`{.Agda} で、「内側で評価する」と読む。こうして内側の環境 `δ : Vec SM n`{.Agda} に対し、論理式 `φ`{.Agda} は内側の真理値 `δ ⊨ᵐ φ`{.Agda} と、`δ`{.Agda} の各成分を第一射影に置き換えた外側の真理値 `(map (λ p → p .fst) δ) ⊨ᵛ φ`{.Agda} をもつ。`𝒮 ↾ M`{.Agda} の関係は第一射影の上で読んだ `𝒮`{.Agda} の関係なので、原子論理式では両者は一致する。
<!--/-->

```agda
  open module Mse = SemM.At SM id public
    renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
```

</div>
</details>

<!--en-->
## Absoluteness for a transitive class

The module `Single`{.Agda} adds two hypotheses to the parameters of `Worlds`{.Agda}. The first, `uniform`{.Agda}, says that the family `𝒯`{.Agda} is uniform (`Uniform`{.Agda}): a truth value holds over one carrier exactly when it holds over any other. The proofs below need it: they carry the fact that a truth value holds from one reading to the other, and the truth-value objects of the two readings lie over different carriers. Both families of the book are uniform: the stable reading by [stableUniform](FOL.ZFStructure.html#stableUniform){.Agda}, and its strong form by [sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda}. In each, a truth value holds when its underlying type [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} is inhabited, and this type does not mention the carrier. The second hypothesis, `trans`{.Agda}, says that `M`{.Agda} is [transitive](FOL.ZFStructure.html#TruthView.Transitive){.Agda} for the truth-value object over `S`{.Agda}: a member of an element of `M`{.Agda} lies in `M`{.Agda}. Transitivity is used only at bounded quantifiers, through the lemma `inM`{.Agda} below.
<!--zh-->
## 传递类上的绝对性

模块 `Single`{.Agda} 在 `Worlds`{.Agda} 的参数之外再加两个前提。第一个是 `uniform`{.Agda}，它说族 `𝒯`{.Agda} 是一致的 (`Uniform`{.Agda})：一个真值在某个载体上成立，当且仅当它在任何其他载体上成立。证明需要这一前提，因为证明要在两种读法之间搬运真值成立的证明，而两种读法的真值对象位于不同的载体上。本书的两族真值都是一致的：稳定读法由 [stableUniform](FOL.ZFStructure.html#stableUniform){.Agda} 给出，它的强形式由 [sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda} 给出。在两者中，真值成立都是指它的底层类型 [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} 有居民，而这个类型不涉及载体。第二个前提是 `trans`{.Agda}，它说 `M`{.Agda} 对载体 `S`{.Agda} 上的真值对象是[传递的](FOL.ZFStructure.html#TruthView.Transitive){.Agda}：`M`{.Agda} 中元素的元素仍属于 `M`{.Agda}。传递性只在有界量词处使用，经由下面的引理 `inM`{.Agda}。
<!--ja-->
## 推移的クラスについての絶対性

モジュール `Single`{.Agda} は、`Worlds`{.Agda} のパラメータに二つの前提を加える。第一の `uniform`{.Agda} は、族 `𝒯`{.Agda} が一様 (`Uniform`{.Agda}) であることを述べる。すなわち、ある真理値が一つの台の上で成り立つことと、他のどの台の上で成り立つことは同値である。以下の証明は、真理値が成り立つことの証明を二つの読み方の間で移すので、この前提を必要とする。二つの読み方の真理値対象は異なる台の上にあるからである。本書の二つの族はどちらも一様であり、安定な読み方は [stableUniform](FOL.ZFStructure.html#stableUniform){.Agda} により、その強い形は [sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda} による。どちらでも、真理値が成り立つとはその基礎型 [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} に元があることであり、この型は台に言及しない。第二の前提 `trans`{.Agda} は、`M`{.Agda} が台 `S`{.Agda} の上の真理値対象について[推移的](FOL.ZFStructure.html#TruthView.Transitive){.Agda}であること、すなわち `M`{.Agda} の元の要素が `M`{.Agda} に属することを述べる。推移性は有界量化子でだけ、後の補題 `inM`{.Agda} を通して使われる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Single {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
              (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ)) (uniform : Uniform 𝒯)
              (M : ZFStructure.S 𝒮 → hProp (ℓ-suc ℓ))
              (trans : TruthView.Transitive 𝒮 (𝒯 (ZFStructure.S 𝒮)) M) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside `Single`{.Agda}, the two readings are those of `Worlds`{.Agda} at the same structure, family and class. `Single`{.Agda} re-exports them, so that one application supplies the readings together with the theorems.

Performance note: inside `Single`{.Agda}, with its two further parameters, the readings made a consumer about 7 % slower. `L.Coding.CodeDomainAdequacy` took 10.3 s against 9.7 s for a version specialized to the strong form, with the same number of conversion checks. In their own module with three parameters, the difference is within 3 %.
<!--zh-->
在 `Single`{.Agda} 中，两种读法就是 `Worlds`{.Agda} 在同一结构、同一族与同一类处的读法。`Single`{.Agda} 把它们重新导出，于是一次应用就同时给出两种读法与各条定理。

性能说明：若在带有另外两个参数的 `Single`{.Agda} 内定义，两种读法会使一个使用它们的模块慢约 7 %。`L.Coding.CodeDomainAdequacy` 耗时 10.3 秒，专用于强形式的版本耗时 9.7 秒，转换检查的次数相同。放在只有三个参数的独立模块中，差别在 3 % 以内。
<!--ja-->
`Single`{.Agda} の中では、二つの読み方は同じ構造、族、クラスでの `Worlds`{.Agda} の読み方である。`Single`{.Agda} はそれらを再エクスポートするので、一回の適用で読み方と定理がそろって得られる。

性能についての注記：二つの読み方を、さらに二つのパラメータをもつ `Single`{.Agda} の中で定義すると、それを使うモジュールが約 7 % 遅くなった。`L.Coding.CodeDomainAdequacy` では 10.3 秒かかり、強い形に特化した版では 9.7 秒であった。変換検査の回数は同じである。パラメータが三つだけの独立したモジュールに置くと、差は 3 % 以内である。
<!--/-->

```agda
  open ZFStructure 𝒮
  open Worlds 𝒮 𝒯 M public
```

<!--en-->
### Restriction as a morphism

How does restriction act on predicates? In the semantic hyperdoctrine of a structure, a predicate in a context of length `n`{.Agda} is a function from environments `Fin n → S`{.Agda} to truth values. Reading an outer predicate at the first projections of an inner environment gives an inner predicate; this is the pullback along the first projection. We apply `Pullback`{.Agda} to the inner structure `𝒮M`{.Agda} and the outer structure `𝒮`{.Agda}. The other arguments are their truth-value objects `𝒯 SM`{.Agda} and `𝒯 S`{.Agda}, the agreement `uniform SM S`{.Agda}, and the constant interpretations: `id`{.Agda} inside and the first projection outside. Its two semantic hyperdoctrines are named `HV`{.Agda}, outside, and `HM`{.Agda}, inside.

Performance note: `restrict`{.Agda} below is declared with the hyperdoctrines of this application `P`{.Agda}, so its type is literally that of `P.Along.morphism`{.Agda}. Two separately built hyperdoctrines would be compared field by field.
<!--zh-->
### 限制作为态射

限制如何作用于谓词？在结构的语义语境谓词预层中，长度为 `n`{.Agda} 的语境上的谓词是从环境 `Fin n → S`{.Agda} 到真值的函数。在内层环境的第一投影处读取外层谓词，就得到内层谓词；这就是沿第一投影的拉回。我们把 `Pullback`{.Agda} 应用于内层结构 `𝒮M`{.Agda} 与外层结构 `𝒮`{.Agda}。其余参数是二者的真值对象 `𝒯 SM`{.Agda} 与 `𝒯 S`{.Agda}、它们的相符 `uniform SM S`{.Agda}，以及常元解释：内层为 `id`{.Agda}，外层为第一投影。它的两个语义语境谓词预层分别命名为外层的 `HV`{.Agda} 与内层的 `HM`{.Agda}。

性能说明：下面的 `restrict`{.Agda} 用这一应用 `P`{.Agda} 中的语境谓词预层来声明，所以它的类型与 `P.Along.morphism`{.Agda} 的类型字面相同；分别构造的两个语境谓词预层会被逐个字段比较。
<!--ja-->
### 射としての制限

制限は述語にどう作用するか。構造の意味論的なハイパードクトリンでは、長さ `n`{.Agda} の文脈の述語は、環境 `Fin n → S`{.Agda} から真理値への関数である。外側の述語を内側の環境の第一射影で読むと内側の述語が得られる。これは第一射影に沿った引き戻しである。`Pullback`{.Agda} を、内側の構造 `𝒮M`{.Agda} と外側の構造 `𝒮`{.Agda}、真理値対象 `𝒯 SM`{.Agda} と `𝒯 S`{.Agda}、その一致 `uniform SM S`{.Agda}、そして内側では `id`{.Agda}、外側では第一射影という定数解釈に適用する。その二つの意味論的なハイパードクトリンを、外側のものを `HV`{.Agda}、内側のものを `HM`{.Agda} と名づける。

性能についての注記：下の `restrict`{.Agda} は、この適用 `P`{.Agda} のハイパードクトリンを使って宣言されるので、その型は `P.Along.morphism`{.Agda} の型と字句どおり一致する。別々に作った二つのハイパードクトリンなら、フィールドごとに比較されることになる。
<!--/-->

```agda
  private module P = Pullback {K = SM} 𝒮M 𝒮 (𝒯 SM) (𝒯 S) (uniform SM S) (λ m → m) (λ p → p .fst)
  open P using () renaming ( module Sem₂ to HV ; module Sem₁ to HM )
```

<!--en-->
The theorems are stated with satisfaction on vectors, while the hyperdoctrines interpret formulas on environments. In the semantics, [look](FOL.Semantics.html#Agree.look){.Agda} turns a vector into an environment, and [agree](FOL.Semantics.html#Agree.agree){.Agda} identifies the interpretation of a formula at that environment with its satisfaction at the vector. The modules `AV`{.Agda} and `AM`{.Agda} provide them for the outer and the inner reading, and `HVd`{.Agda} and `HMd`{.Agda} open the operations of the two hyperdoctrines.

Performance note: `AM`{.Agda} writes its truth-value object as `𝒯 SM`{.Agda}, the spelling passed to `Pullback`{.Agda} for `HM`{.Agda}. In the strong form, a spelling that only unfolds to the same object made the comparison of the two hyperdoctrines run past 180 s.
<!--zh-->
各定理以向量上的满足关系陈述，而语境谓词预层在环境上解释公式。在语义中，[look](FOL.Semantics.html#Agree.look){.Agda} 把向量变成环境，[agree](FOL.Semantics.html#Agree.agree){.Agda} 则把公式在这个环境处的解释等同于它在该向量处的满足关系。模块 `AV`{.Agda} 与 `AM`{.Agda} 为外层读法与内层读法提供这两者，`HVd`{.Agda} 与 `HMd`{.Agda} 打开两个语境谓词预层的运算。

性能说明：`AM`{.Agda} 把真值对象写作 `𝒯 SM`{.Agda}，与为 `HM`{.Agda} 传给 `Pullback`{.Agda} 的写法相同。在强形式中，若写法只在展开后才是同一个对象，两个语境谓词预层之间的比较会超过 180 秒。
<!--ja-->
定理はベクトル上の充足関係で述べられるが、ハイパードクトリンは論理式を環境の上で解釈する。意味論の [look](FOL.Semantics.html#Agree.look){.Agda} はベクトルを環境に変え、[agree](FOL.Semantics.html#Agree.agree){.Agda} は論理式のその環境での解釈を、そのベクトルでの充足と同一視する。モジュール `AV`{.Agda} と `AM`{.Agda} はこれらを外側と内側の読み方について与え、`HVd`{.Agda} と `HMd`{.Agda} は二つのハイパードクトリンの演算を開く。

性能についての注記：`AM`{.Agda} は真理値対象を、`HM`{.Agda} のために `Pullback`{.Agda} へ渡すのと同じく `𝒯 SM`{.Agda} と書く。強い形で、展開して初めて同じ対象になる書き方をすると、二つのハイパードクトリンの比較が 180 秒を超えた。
<!--/-->

```agda
  private module HVd = Hyperdoctrine HV.hyperdoctrine
  private module HMd = Hyperdoctrine HM.hyperdoctrine
  private module AV = SemV.Agree SM (λ p → p .fst)
  private module AM = FOL.Semantics.Agree 𝒮M (𝒯 SM) SM (λ m → m)
```

<!--en-->
We write `TV`{.Agda} for the truth-value object over `S`{.Agda}, whose quantifiers range over the whole carrier. `TM`{.Agda} is the one over `SM`{.Agda}, whose quantifiers range over the members of `M`{.Agda}.
<!--zh-->
我们把 `S`{.Agda} 上的真值对象记作 `TV`{.Agda}，它的量词取遍整个载体；把 `SM`{.Agda} 上的真值对象记作 `TM`{.Agda}，它的量词只取 `M`{.Agda} 的元素。
<!--ja-->
`S`{.Agda} の上の真理値対象を `TV`{.Agda} と書く。その量化子は台全体を動く。`SM`{.Agda} の上の真理値対象を `TM`{.Agda} と書き、その量化子は `M`{.Agda} の元だけを動く。
<!--/-->

```agda
  private module TV = TruthValues (𝒯 S)
  private module TM = TruthValues (𝒯 SM)
```

<!--en-->
**Construction** (`toM`{.Agda} `toV`{.Agda}) Uniformity moves a proof that a truth value holds between the two objects.

- `toM`{.Agda} goes from `TV`{.Agda} to `TM`{.Agda}, that is, from outside to inside.
- `toV`{.Agda} goes from `TM`{.Agda} to `TV`{.Agda}.
<!--zh-->
**构造** (`toM`{.Agda} `toV`{.Agda}) 一致性在两个真值对象之间搬运「某个真值成立」的证明。

- `toM`{.Agda} 从 `TV`{.Agda} 到 `TM`{.Agda}，即从外层到内层。
- `toV`{.Agda} 从 `TM`{.Agda} 到 `TV`{.Agda}。
<!--ja-->
**構成** (`toM`{.Agda} `toV`{.Agda}) 一様性は、真理値が成り立つことの証明を二つの対象の間で移す。

- `toM`{.Agda} は `TV`{.Agda} から `TM`{.Agda} へ、つまり外側から内側へ移す。
- `toV`{.Agda} は `TM`{.Agda} から `TV`{.Agda} へ移す。
<!--/-->

```agda
  private
    toM : (a : Ω) → TV.⟨ a ⟩ → TM.⟨ a ⟩
    toM a = uniform S SM a .fst
    toV : (a : Ω) → TM.⟨ a ⟩ → TV.⟨ a ⟩
    toV a = uniform S SM a .snd
```

<!--en-->
**Definition** (`fsts`{.Agda}) For an inner environment `δ`{.Agda}, the outer environment `fsts δ`{.Agda} projects each entry of `δ`{.Agda} to its first component. The lemmas below compare evaluation at `δ`{.Agda} with evaluation at `fsts δ`{.Agda}.
<!--zh-->
**定义** (`fsts`{.Agda}) 给定内层环境 `δ`{.Agda}，外层环境 `fsts δ`{.Agda} 把 `δ`{.Agda} 的每一项投影到第一分量。下面的引理比较在 `δ`{.Agda} 处与在 `fsts δ`{.Agda} 处的求值。
<!--ja-->
**定義** (`fsts`{.Agda}) 内側の環境 `δ`{.Agda} に対し、外側の環境 `fsts δ`{.Agda} は `δ`{.Agda} の各成分を第一成分へ射影する。以下の補題は、`δ`{.Agda} での評価と `fsts δ`{.Agda} での評価を比べる。
<!--/-->

```agda
    fsts : ∀ {n} → HM.Env n → HV.Env n
    fsts δ i = δ i .fst
```

<!--en-->
**Lemma** (`tm-fst`{.Agda}) For a term `t`{.Agda} and an inner environment `δ`{.Agda}, the outer value of `t`{.Agda} at `fsts δ`{.Agda} is the first projection of its inner value at `δ`{.Agda}. A constant evaluates on both sides to its first projection, and a variable is looked up on both sides, so both cases hold by `refl`{.Agda}.
<!--zh-->
**引理** (`tm-fst`{.Agda}) 给定词项 `t`{.Agda} 与内层环境 `δ`{.Agda}，`t`{.Agda} 在 `fsts δ`{.Agda} 处的外层取值，就是它在 `δ`{.Agda} 处的内层取值的第一投影。常元在两侧都以自己的第一投影为值，变元在两侧都是查表，所以两种情形都由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`tm-fst`{.Agda}) 項 `t`{.Agda} と内側の環境 `δ`{.Agda} に対し、`fsts δ`{.Agda} での `t`{.Agda} の外側の値は、`δ`{.Agda} での内側の値の第一射影である。定数はどちらの側でも自分の第一射影を値とし、変数はどちらの側でも参照されるので、どちらの場合も `refl`{.Agda} で成り立つ。
<!--/-->

```agda
    tm-fst : ∀ {n} (t : Term SM n) (δ : HM.Env n) → HV.⟦ t ⟧ₜ (fsts δ) ≡ HM.⟦ t ⟧ₜ δ .fst
    tm-fst (con c) δ = refl
    tm-fst (var i) δ = refl
```

<!--en-->
**Lemma** (`cons-fst`{.Agda}) For an inner element `xm`{.Agda} and an inner environment `δ`{.Agda}, projecting the extended environment `HM.cons xm δ`{.Agda} gives the projected environment extended by `xm .fst`{.Agda}. A case split on the position gives `refl`{.Agda} in both cases.
<!--zh-->
**引理** (`cons-fst`{.Agda}) 给定内层元素 `xm`{.Agda} 与内层环境 `δ`{.Agda}，扩展环境 `HM.cons xm δ`{.Agda} 的投影，就是用 `xm .fst`{.Agda} 扩展投影后的环境。对位置分情形，两种情形都是 `refl`{.Agda}。
<!--ja-->
**補題** (`cons-fst`{.Agda}) 内側の元 `xm`{.Agda} と内側の環境 `δ`{.Agda} に対し、拡張した環境 `HM.cons xm δ`{.Agda} の射影は、射影後の環境を `xm .fst`{.Agda} で拡張したものである。位置で場合分けすると、どちらの場合も `refl`{.Agda} である。
<!--/-->

```agda
    cons-fst : ∀ {n} (xm : SM) (δ : HM.Env n) → fsts (HM.cons xm δ) ≡ HV.cons (xm .fst) (fsts δ)
    cons-fst xm δ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
Where does transitivity enter? Consider a bounded quantifier over a term `t`{.Agda}. The outer reading ranges over the members of the outer value of `t`{.Agda}, and the inner reading over the inner elements whose first projections are such members. In the figure, the upper box is the inner carrier `SM`{.Agda} and the lower box the outer carrier `S`{.Agda}. The dashed region collects the elements of `S`{.Agda} that lie in `M`{.Agda}, and the arrows are first projections. The inner value of `t`{.Agda} is a pair $(b, p)$, where $p$ proves that $b$ lies in $M$, and its first projection $b$ is the outer value of `t`{.Agda}. Let $x$ be a member of $b$ in $\mathcal S$, written $x \in^{\mathrm s} b$. Transitivity places $x$ in $M$ with a proof $q$, so the pair $(x, q)$ is an inner element above $x$. An element $y$ outside $M$, which an unbounded quantifier of $\mathcal S$ can reach, has no inner element above it.
<!--zh-->
传递性在哪里起作用？考虑以词项 `t`{.Agda} 为界限的有界量词。外层读法取遍 `t`{.Agda} 的外层值的元素，内层读法则取遍第一投影为这种元素的内层元素。图中的上方方框是内层载体 `SM`{.Agda}，下方方框是外层载体 `S`{.Agda}；虚线区域汇集 `S`{.Agda} 中属于 `M`{.Agda} 的元素，箭头是第一投影。`t`{.Agda} 的内层值是一个对 $(b, p)$，其中 $p$ 证明 $b$ 属于 $M$，它的第一投影 $b$ 就是 `t`{.Agda} 的外层值。设 $x$ 在 $\mathcal S$ 中属于 $b$，记作 $x \in^{\mathrm s} b$。传递性给出 $x$ 属于 $M$ 的证明 $q$，于是对 $(x, q)$ 是位于 $x$ 上方的内层元素。$M$ 之外的元素 $y$ 可以被 $\mathcal S$ 的无界量词取到，它上方没有内层元素。
<!--ja-->
推移性はどこで効くのか。項 `t`{.Agda} を範囲とする有界量化子を考える。外側の読み方は `t`{.Agda} の外側の値の要素を動き、内側の読み方は第一射影がそのような要素になる内側の元を動く。図中の上の箱は内側の台 `SM`{.Agda}、下の箱は外側の台 `S`{.Agda} である。破線の領域は `S`{.Agda} の元のうち `M`{.Agda} に属するものを集め、矢印は第一射影である。`t`{.Agda} の内側の値は対 $(b, p)$ であり、$p$ は $b$ が $M$ に属することの証明である。その第一射影 $b$ が `t`{.Agda} の外側の値である。$x$ が $\mathcal S$ で $b$ の要素であるとし、これを $x \in^{\mathrm s} b$ と書く。推移性により $x$ が $M$ に属することの証明 $q$ が得られ、対 $(x, q)$ が $x$ の上にある内側の元となる。$M$ の外の元 $y$ には $\mathcal S$ の非有界量化子が到達しうるが、その上に内側の元はない。
<!--/-->

<figure class="book-diagram path-figure" id="fig-absoluteness-bound" aria-describedby="fig-absoluteness-bound-caption">
<div class="diagram-framed">
<div class="path-stage diagram-compact-stage" style="aspect-ratio:420/330">
<svg viewBox="0 0 420 330" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="15" y="10" width="390" height="105"/>
<rect class="diagram-space-shape" x="15" y="185" width="390" height="135"/>
<path class="diagram-guide" d="M35 218 H300 V308 H35 Z"/>
<path class="diagram-map-line" d="M95 84 L95 246"/>
<path class="diagram-map-tip" d="M91 239 L95 246 L99 239"/>
<path class="diagram-map-line" d="M225 84 L225 246"/>
<path class="diagram-map-tip" d="M221 239 L225 246 L229 239"/>
<circle class="diagram-point" cx="95" cy="80" r="4"/>
<circle class="diagram-point" cx="225" cy="80" r="4"/>
<circle class="diagram-point" cx="95" cy="250" r="4"/>
<circle class="diagram-point" cx="225" cy="250" r="4"/>
<circle class="diagram-point" cx="355" cy="250" r="4"/>
</svg>
<span class="path-label" style="left:50%;top:9.697%">$\mathit{SM}$</span>
<span class="path-label" style="left:22.619%;top:16.9697%">$(b, p)$</span>
<span class="path-label" style="left:53.5714%;top:16.9697%">$(x, q)$</span>
<span class="path-label" style="left:38.0952%;top:49.3939%">$\operatorname{fst}$</span>
<span class="path-label" style="left:50%;top:61.2121%">$S$</span>
<span class="path-label" style="left:67.1429%;top:70.9091%">$M$</span>
<span class="path-label" style="left:22.619%;top:83.0303%">$b$</span>
<span class="path-label" style="left:53.5714%;top:83.0303%">$x$</span>
<span class="path-label" style="left:84.5238%;top:83.0303%">$y$</span>
<span class="path-label" style="left:38.0952%;top:75.7576%">$x \in^{\mathrm s} b$</span>
</div>
</div>
<figcaption id="fig-absoluteness-bound-caption">
<!--en-->
The members of a bound in `M`{.Agda} lie in `M`{.Agda} and are first projections of inner elements; an element outside `M`{.Agda} is not
<!--zh-->
属于 `M`{.Agda} 的界限，其元素都属于 `M`{.Agda}，并且都是内层元素的第一投影；`M`{.Agda} 之外的元素则不是
<!--ja-->
`M`{.Agda} に属する範囲の要素はすべて `M`{.Agda} に属し、内側の元の第一射影になるが、`M`{.Agda} の外の元はそうならない
<!--/-->
</figcaption>
</figure>

<!--en-->
**Lemma** (`inM`{.Agda}) For a term `t`{.Agda}, an inner environment `δ`{.Agda} and an element `x : S`{.Agda}, if `x`{.Agda} satisfies the outer guard of the bounded quantifier over `t`{.Agda}, read in `fsts δ`{.Agda} extended by `x`{.Agda}, then `x`{.Agda} lies in `M`{.Agda}. The guard compares `x`{.Agda} with the weakened bound `wkₜ t`{.Agda}, which ignores the new variable: for the outer hyperdoctrine this is `HV.ev-wk`{.Agda}, the lemma [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda} of every semantic hyperdoctrine. Together with `tm-fst`{.Agda}, it identifies the value of the bound with the first projection of the inner value `HM.⟦ t ⟧ₜ δ`{.Agda}, whose second component proves that it lies in `M`{.Agda}. After the guard `hx`{.Agda} is transported along this path, `trans`{.Agda} passes membership in `M`{.Agda} from the bound to `x`{.Agda}.
<!--zh-->
**引理** (`inM`{.Agda}) 给定词项 `t`{.Agda}、内层环境 `δ`{.Agda} 与元素 `x : S`{.Agda}，若在以 `x`{.Agda} 扩展的 `fsts δ`{.Agda} 中，`x`{.Agda} 满足以 `t`{.Agda} 为界限的有界量词的外层守卫，则 `x`{.Agda} 属于 `M`{.Agda}。守卫把 `x`{.Agda} 与弱化后的界限 `wkₜ t`{.Agda} 相比，而弱化后的词项不理会新变元：对外层语境谓词预层，这就是 `HV.ev-wk`{.Agda}，即每个语义语境谓词预层都有的引理 [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda}。它与 `tm-fst`{.Agda} 一起把界限的值等同于内层值 `HM.⟦ t ⟧ₜ δ`{.Agda} 的第一投影，而这个内层值的第二分量证明它属于 `M`{.Agda}。把守卫的证明 `hx`{.Agda} 沿这条路径传输之后，`trans`{.Agda} 就把「属于 `M`{.Agda}」从界限传给 `x`{.Agda}。
<!--ja-->
**補題** (`inM`{.Agda}) 項 `t`{.Agda}、内側の環境 `δ`{.Agda}、元 `x : S`{.Agda} に対し、`fsts δ`{.Agda} を `x`{.Agda} で拡張した環境で読んだ、`t`{.Agda} を範囲とする有界量化子の外側のガードを `x`{.Agda} が満たすなら、`x`{.Agda} は `M`{.Agda} に属する。ガードは `x`{.Agda} を弱化した範囲 `wkₜ t`{.Agda} と比べるが、弱化した項は新しい変数を無視する。外側のハイパードクトリンではこれが `HV.ev-wk`{.Agda} であり、どの意味論的なハイパードクトリンにもある補題 [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda} である。これと `tm-fst`{.Agda} により、範囲の値は内側の値 `HM.⟦ t ⟧ₜ δ`{.Agda} の第一射影と同一視され、この内側の値の第二成分がそれが `M`{.Agda} に属することを証明する。ガードの証明 `hx`{.Agda} をこのパスに沿って移すと、`trans`{.Agda} が `M`{.Agda} への所属を範囲から `x`{.Agda} へ渡す。
<!--/-->

```agda
    inM : ∀ {n} (t : Term SM n) (δ : HM.Env n) (x : S)
        → TV.⟨ x ∈ˢ HV.⟦ wkₜ t ⟧ₜ (HV.cons x (fsts δ)) ⟩ → x ∈ᶜ M
    inM t δ x hx = trans (subst (λ s → TV.⟨ x ∈ˢ s ⟩) (HV.ev-wk t x (fsts δ) ∙ tm-fst t δ) hx)
                         (HM.⟦ t ⟧ₜ δ .snd)
```

<!--en-->
**Lemma** (`lookup-map`{.Agda}) For an inner vector `δ`{.Agda}, projecting its environment `AM.look δ`{.Agda} gives the environment `AV.look`{.Agda} of the projected vector. The lemma connects the two agreement modules: `AM`{.Agda} reads an inner vector, and `AV`{.Agda} its projection.
<!--zh-->
**引理** (`lookup-map`{.Agda}) 给定内层向量 `δ`{.Agda}，投影它的环境 `AM.look δ`{.Agda}，得到投影后向量的环境 `AV.look`{.Agda}。这条引理连接两个相符模块：`AM`{.Agda} 读内层向量，`AV`{.Agda} 读它的投影。
<!--ja-->
**補題** (`lookup-map`{.Agda}) 内側のベクトル `δ`{.Agda} に対し、その環境 `AM.look δ`{.Agda} を射影すると、射影したベクトルの環境 `AV.look`{.Agda} になる。この補題は二つの一致のモジュールを結ぶ。`AM`{.Agda} は内側のベクトルを、`AV`{.Agda} はその射影を読む。
<!--/-->

```agda
    lookup-map : ∀ {n} (δ : Vec SM n) → fsts (AM.look δ) ≡ AV.look (map (λ p → p .fst) δ)
```

<!--en-->
**Proof** Both sides read the `i`{.Agda}-th entry, so we split on the index. At the head both sides are the first projection of the head, and the case is `refl`{.Agda}. At a successor the goal concerns the tail, and the recursion proves it.
<!--zh-->
**证明** 两侧都读取第 `i`{.Agda} 项，所以对下标分情形。在表头处，两侧都是表头的第一投影，这一情形是 `refl`{.Agda}；在后继处，目标只涉及尾部，由递归证明。
<!--ja-->
**証明** 両辺とも第 `i`{.Agda} 成分を読むので、添字で場合分けする。先頭では両辺とも先頭の第一射影であり、この場合は `refl`{.Agda} である。後続では目標は尾だけにかかわり、再帰がそれを証明する。
<!--/-->

```agda
    lookup-map δ = funExt λ i → go i δ
      where
      go : ∀ {n} (i : Fin n) (δ : Vec SM n) → lookup i δ .fst ≡ lookup i (map (λ p → p .fst) δ)
      go zero    (m ∷ δ) = refl
      go (suc i) (m ∷ δ) = go i δ
```

<!--en-->
**Construction** (`restrict`{.Agda}) Restriction is the morphism from `HV`{.Agda} to `HM`{.Agda} that `Pullback`{.Agda} builds along the first projection. It sends an outer predicate `p`{.Agda} to the inner predicate that reads `p`{.Agda} at the projected environment. Its three conditions hold by `refl`{.Agda}. A constant is interpreted inside as itself, and its first projection is its outer interpretation; the relations of `𝒮M`{.Agda} are those of `𝒮`{.Agda} at first projections.
<!--zh-->
**构造** (`restrict`{.Agda}) 限制是 `Pullback`{.Agda} 沿第一投影构造的从 `HV`{.Agda} 到 `HM`{.Agda} 的态射。它把外层谓词 `p`{.Agda} 送到在投影后的环境处读取 `p`{.Agda} 的内层谓词。它的三个条件都由 `refl`{.Agda} 成立：常元在内层解释为自身，其第一投影就是它的外层解释；`𝒮M`{.Agda} 的关系就是在第一投影上读取的 `𝒮`{.Agda} 的关系。
<!--ja-->
**構成** (`restrict`{.Agda}) 制限は、`Pullback`{.Agda} が第一射影に沿って作る `HV`{.Agda} から `HM`{.Agda} への射である。外側の述語 `p`{.Agda} を、射影後の環境で `p`{.Agda} を読む内側の述語へ送る。その三つの条件はどれも `refl`{.Agda} で成り立つ。内側でそれ自身として解釈される定数の第一射影はその外側の解釈であり、`𝒮M`{.Agda} の関係は第一射影の上で読んだ `𝒮`{.Agda} の関係だからである。
<!--/-->

```agda
  restrict : Morphism HV.hyperdoctrine HM.hyperdoctrine
  restrict = P.Along.morphism (λ p → p .fst) (λ c → refl) (λ x y → refl) (λ x y → refl)
```

<!--en-->
A morphism preserves atoms and connectives, but it need not commute with a quantifier. Here it does not in general, because the outer quantifier ranges over all of `S`{.Agda}. The preservation theorem therefore asks, for each formula, only for its obligation: one equation at each quantifier node. The module of `restrict`{.Agda} defines this obligation `Obligation`{.Agda} and its one-sided form `UpObligation`{.Agda}, which asks only for an entailment at an existential. The function `exact→up`{.Agda} obtains the second from the first. For a class of formulas whose members meet their obligations, `preservation`{.Agda} gives equal interpretations, and `preservation-up`{.Agda} gives an entailment from the inner interpretation to the restricted outer one.
<!--zh-->
态射保持原子与联结词，但不必与量化交换；这里一般也不交换，因为外层量词取遍整个 `S`{.Agda}。因此，保持定理对每条公式只要求它的义务，即每个量词结点处的一个等式。`restrict`{.Agda} 的模块定义了这一义务 `Obligation`{.Agda} 及其单向形式 `UpObligation`{.Agda}，后者在存在量化处只要求一个蕴含；`exact→up`{.Agda} 由前者得到后者。对一类成员都满足义务的公式，`preservation`{.Agda} 给出相等的解释，`preservation-up`{.Agda} 则给出从内层解释到限制后的外层解释的蕴含。
<!--ja-->
射は原子と結合子を保つが、量化と可換であるとは限らず、ここでも一般には可換でない。外側の量化子は `S`{.Agda} 全体を動くからである。そこで保存定理は、各論理式についてその義務、すなわち各量化子の節点での等式だけを求める。`restrict`{.Agda} のモジュールは、この義務 `Obligation`{.Agda} と、存在量化で含意だけを求めるその片側の形 `UpObligation`{.Agda} を定め、`exact→up`{.Agda} は `Obligation`{.Agda} から `UpObligation`{.Agda} を得る。どの元も義務を満たす論理式のクラスについて、`preservation`{.Agda} は解釈が等しいことを、`preservation-up`{.Agda} は内側の解釈から制限した外側の解釈への含意を与える。
<!--/-->

```agda
  private
    open Morphism restrict using ( Obligation; preservation; UpObligation; exact→up; preservation-up )
```

<!--en-->
### Bounded quantifiers

The Δ₀ formulas are built from atomic formulas by connectives and bounded quantifiers. A witness `d : Δ₀ φ`{.Agda} of the Lévy hierarchy records this construction, one constructor for each step.

**Lemma** (`Δ₀-obligation`{.Agda}) For a formula `φ`{.Agda} with a Δ₀ witness `d`{.Agda}, `Δ₀-obligation d`{.Agda} meets the obligation of `φ`{.Agda}.
<!--zh-->
### 有界量词

Δ₀ 公式由原子公式经联结词与有界量词构成，Lévy 层谱中的见证 `d : Δ₀ φ`{.Agda} 记录了这一构成过程，每一步对应一个构造子。

**引理** (`Δ₀-obligation`{.Agda}) 给定带有 Δ₀ 见证 `d`{.Agda} 的公式 `φ`{.Agda}，`Δ₀-obligation d`{.Agda} 满足 `φ`{.Agda} 的义务。
<!--ja-->
### 有界量化子

Δ₀ 論理式は原子論理式から結合子と有界量化子で作られ、Lévy 階層の証拠 `d : Δ₀ φ`{.Agda} はこの構成を一段ごとに一つの構成子で記録する。

**補題** (`Δ₀-obligation`{.Agda}) Δ₀ の証拠 `d`{.Agda} をもつ論理式 `φ`{.Agda} に対し、`Δ₀-obligation d`{.Agda} は `φ`{.Agda} の義務を満たす。
<!--/-->

```agda
    Δ₀-obligation : ∀ {n} {φ : Formula SM n} → Δ₀ φ → Obligation φ
```

<!--en-->
**Proof** By recursion on the witness. Atoms impose no obligation.
<!--zh-->
**证明** 对见证递归。原子不施加义务。
<!--ja-->
**証明** 証拠についての再帰による。原子は義務を課さない。
<!--/-->

```agda
    Δ₀-obligation δ-∈ = tt*
    Δ₀-obligation δ-≐ = tt*
```

<!--en-->
A connective imposes the obligations of its two parts, and falsity imposes none.
<!--zh-->
联结词施加其两部分的义务，假则不施加义务。
<!--ja-->
結合子はその二つの部分の義務を課し、偽は義務を課さない。
<!--/-->

```agda
    Δ₀-obligation (δ-∧ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-∨ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-⇒ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation δ-⊥ = tt*
```

<!--en-->
A bounded universal with bound `t`{.Agda} and body `φ`{.Agda} adds one equation. Its guarded body `B`{.Agda} says that membership in the bound implies the body. The equation says that the outer universal of `B`{.Agda}, read at the projected environment, is the inner universal of the restricted `B`{.Agda}. At each inner environment `δ`{.Agda} this is an equation of truth values, and `TM.Ω-ext`{.Agda} reduces it to the two implications `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
以 `t`{.Agda} 为界限、以 `φ`{.Agda} 为公式体的有界全称量词增加一个等式。它的带守卫的公式体 `B`{.Agda} 说「属于界限」蕴涵公式体；等式说，`B`{.Agda} 的外层全称量化在投影后的环境处的值，等于限制后的 `B`{.Agda} 的内层全称量化。在每个内层环境 `δ`{.Agda} 处，这是真值之间的等式，`TM.Ω-ext`{.Agda} 把它归结为两个蕴涵 `fwd`{.Agda} 与 `bwd`{.Agda}。
<!--ja-->
範囲 `t`{.Agda} と本体 `φ`{.Agda} をもつ有界全称量化子は、等式を一つ加える。ガード付きの本体 `B`{.Agda} は、範囲への所属が本体を含意することを述べる。等式は、射影後の環境で読んだ `B`{.Agda} の外側の全称量化が、制限した `B`{.Agda} の内側の全称量化に等しいことを述べる。各内側の環境 `δ`{.Agda} でこれは真理値の等式であり、`TM.Ω-ext`{.Agda} がこれを二つの含意 `fwd`{.Agda} と `bwd`{.Agda} に帰着させる。
<!--/-->

```agda
    Δ₀-obligation (δ-∀∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ →
      TM.Ω-ext (λ h → fwd δ (toV (HVd.∀[ B ] (fsts δ)) h)) (λ h → toM (HVd.∀[ B ] (fsts δ)) (bwd δ h))
      where
      B : HVd.Pred _
      B = HVd.bound t HVd.⇒ HVd.⟦ φ ⟧
```

<!--en-->
The direction `fwd`{.Agda} goes from outside to inside. It instantiates the outer universal at the first projection of an inner element `xm`{.Agda}; `cons-fst`{.Agda} identifies the two extended environments, and `toM`{.Agda} moves the result inside.
<!--zh-->
方向 `fwd`{.Agda} 从外层到内层。它在内层元素 `xm`{.Agda} 的第一投影处实例化外层全称量化；`cons-fst`{.Agda} 等同两个扩展环境，`toM`{.Agda} 把结果移到内层。
<!--ja-->
向き `fwd`{.Agda} は外側から内側へ進む。外側の全称量化を内側の元 `xm`{.Agda} の第一射影で具体化し、`cons-fst`{.Agda} が二つの拡張した環境を同一視し、`toM`{.Agda} が結果を内側へ移す。
<!--/-->

```agda
      fwd : (δ : HM.Env _) → TV.⟨ HVd.∀[ B ] (fsts δ) ⟩ → TM.⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩
      fwd δ h = TM.∀-intro λ xm → toM (B (fsts (HM.cons xm δ)))
        (subst (λ r → TV.⟨ B r ⟩) (sym (cons-fst xm δ)) (TV.∀-elim h (xm .fst)))
```

<!--en-->
The direction `bwd`{.Agda} goes from inside to outside, and it must handle an arbitrary outer element `x`{.Agda} with a proof `hx`{.Agda} of the guard. Here transitivity is used: `inM`{.Agda} turns `hx`{.Agda} into a proof that `x`{.Agda} lies in `M`{.Agda}, so `x`{.Agda} with that proof is an inner element. The inner universal applies to it, `cons-fst`{.Agda} and `toV`{.Agda} bring the result outside, and `hx`{.Agda} discharges its guard.
<!--zh-->
方向 `bwd`{.Agda} 从内层到外层，它必须处理任意的外层元素 `x`{.Agda} 及其守卫的证明 `hx`{.Agda}。这里用到传递性：`inM`{.Agda} 把 `hx`{.Agda} 变成 `x`{.Agda} 属于 `M`{.Agda} 的证明，于是 `x`{.Agda} 配上这个证明就是内层元素。内层全称量化适用于它，`cons-fst`{.Agda} 与 `toV`{.Agda} 把结果带到外层，`hx`{.Agda} 再满足其中的守卫。
<!--ja-->
向き `bwd`{.Agda} は内側から外側へ進み、任意の外側の元 `x`{.Agda} とそのガードの証明 `hx`{.Agda} を扱わなければならない。ここで推移性を使う。`inM`{.Agda} が `hx`{.Agda} を `x`{.Agda} が `M`{.Agda} に属することの証明に変えるので、`x`{.Agda} とその証明の対は内側の元である。内側の全称量化をそれに適用し、`cons-fst`{.Agda} と `toV`{.Agda} が結果を外側へ運び、`hx`{.Agda} がそのガードを満たす。
<!--/-->

```agda
      bwd : (δ : HM.Env _) → TM.⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩ → TV.⟨ HVd.∀[ B ] (fsts δ) ⟩
      bwd δ h = TV.∀-intro λ x → TV.⇒-intro λ hx → TV.⇒-elim
        (subst (λ r → TV.⟨ B r ⟩) (cons-fst (x , inM t δ x hx) δ)
          (toV (B (fsts (HM.cons (x , inM t δ x hx) δ))) (TM.∀-elim h (x , inM t δ x hx)))) hx
```

<!--en-->
For a bounded existential, the guarded body `C`{.Agda} is the conjunction of the guard with the body. `TM.Ω-ext`{.Agda} again reduces the equation to two implications, and now transitivity serves the direction from outside to inside.
<!--zh-->
对有界存在量词，带守卫的公式体 `C`{.Agda} 是守卫与公式体的合取。`TM.Ω-ext`{.Agda} 同样把等式归结为两个蕴涵，这一次传递性用于从外层到内层的方向。
<!--ja-->
有界存在量化子では、ガード付きの本体 `C`{.Agda} はガードと本体の連言である。`TM.Ω-ext`{.Agda} はここでも等式を二つの含意に帰着させ、今度は推移性が外側から内側への向きに使われる。
<!--/-->

```agda
    Δ₀-obligation (δ-∃∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ →
      TM.Ω-ext (λ h → fwd δ (toV (HVd.∃[ C ] (fsts δ)) h)) (λ h → toM (HVd.∃[ C ] (fsts δ)) (bwd δ h))
      where
      C : HVd.Pred _
      C = HVd.bound t HVd.∧ HVd.⟦ φ ⟧
```

<!--en-->
The direction `fwd`{.Agda} eliminates the outer existential with `TV.∃-elim`{.Agda} into the truth value `E`{.Agda} of the inner existential. Both objects take values in `Ω`{.Agda}, so `E`{.Agda} can be the target of this elimination, and `toM`{.Agda} then moves the result inside.
<!--zh-->
方向 `fwd`{.Agda} 用 `TV.∃-elim`{.Agda} 把外层存在量化消去到内层存在量化的真值 `E`{.Agda} 中。两个真值对象都取值于 `Ω`{.Agda}，所以 `E`{.Agda} 可以作为这一消去的目标，`toM`{.Agda} 再把结果移到内层。
<!--ja-->
向き `fwd`{.Agda} は、外側の存在量化を `TV.∃-elim`{.Agda} で内側の存在量化の真理値 `E`{.Agda} へ除去する。二つの対象はともに `Ω`{.Agda} に値をとるので `E`{.Agda} をこの除去の行き先にでき、そのあと `toM`{.Agda} が結果を内側へ移す。
<!--/-->

```agda
      fwd : (δ : HM.Env _) → TV.⟨ HVd.∃[ C ] (fsts δ) ⟩ → TM.⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩
      fwd δ h = toM E (TV.∃-elim {c = E} step h)
        where
        E : Ω
        E = HMd.∃[ (λ ρ → C (fsts ρ)) ] δ
```

<!--en-->
At an outer witness `x`{.Agda} with its guarded body `c`{.Agda}, the guard `TV.∧-fst c`{.Agda} and `inM`{.Agda} put `x`{.Agda} in `M`{.Agda}. The pair of `x`{.Agda} with this proof is the inner witness, and `c`{.Agda} is transported along `cons-fst`{.Agda}.
<!--zh-->
在外层见证 `x`{.Agda} 及其带守卫的公式体 `c`{.Agda} 处，守卫 `TV.∧-fst c`{.Agda} 与 `inM`{.Agda} 说明 `x`{.Agda} 属于 `M`{.Agda}。`x`{.Agda} 配上这个证明就是内层见证，`c`{.Agda} 则沿 `cons-fst`{.Agda} 传输。
<!--ja-->
外側の証人 `x`{.Agda} とそのガード付きの本体 `c`{.Agda} では、ガード `TV.∧-fst c`{.Agda} と `inM`{.Agda} が `x`{.Agda} を `M`{.Agda} に入れる。`x`{.Agda} とこの証明の対が内側の証人となり、`c`{.Agda} は `cons-fst`{.Agda} に沿って移される。
<!--/-->

```agda
        step : (x : S) → TV.⟨ C (HV.cons x (fsts δ)) ⟩ → TV.⟨ E ⟩
        step x c = toV E (TM.∃-intro (x , inM t δ x (TV.∧-fst c))
          (toM (C (fsts (HM.cons (x , inM t δ x (TV.∧-fst c)) δ)))
            (subst (λ r → TV.⟨ C r ⟩) (sym (cons-fst (x , inM t δ x (TV.∧-fst c)) δ)) c)))
```

<!--en-->
The direction `bwd`{.Agda} eliminates the inner existential with `TM.∃-elim`{.Agda} into the outer existential.
<!--zh-->
方向 `bwd`{.Agda} 用 `TM.∃-elim`{.Agda} 把内层存在量化消去到外层存在量化中。
<!--ja-->
向き `bwd`{.Agda} は、内側の存在量化を `TM.∃-elim`{.Agda} で外側の存在量化へ除去する。
<!--/-->

```agda
      bwd : (δ : HM.Env _) → TM.⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩ → TV.⟨ HVd.∃[ C ] (fsts δ) ⟩
      bwd δ h = toV E (TM.∃-elim {c = E} step h)
        where
        E : Ω
        E = HVd.∃[ C ] (fsts δ)
```

<!--en-->
An inner witness `xm`{.Agda} gives the outer witness `xm .fst`{.Agda}, with its guarded body transported along `cons-fst`{.Agda}.
<!--zh-->
内层见证 `xm`{.Agda} 给出外层见证 `xm .fst`{.Agda}，其带守卫的公式体沿 `cons-fst`{.Agda} 传输。
<!--ja-->
内側の証人 `xm`{.Agda} は外側の証人 `xm .fst`{.Agda} を与え、そのガード付きの本体は `cons-fst`{.Agda} に沿って移される。
<!--/-->

```agda
        step : (xm : SM) → TM.⟨ C (fsts (HM.cons xm δ)) ⟩ → TM.⟨ E ⟩
        step xm c = toM E (TV.∃-intro (xm .fst)
          (toV (C (HV.cons (xm .fst) (fsts δ))) (subst (λ r → TM.⟨ C r ⟩) (cons-fst xm δ) c)))
```

<!--en-->
### Unbounded quantifiers

What remains of these arguments when a quantifier ranges over the whole carrier? At each bounded quantifier, one direction only projects an inner element to its first component, while the other admits an outer element into `SM`{.Agda} by transitivity. An unbounded quantifier keeps the projecting direction and loses the other, because an outer element need not lie in `M`{.Agda}.

| Quantifier | From inside to outside | From outside to inside |
| --- | --- | --- |
| bounded universal | the members of the bound lie in `M`{.Agda} (`inM`{.Agda}) | instantiate at first projections |
| bounded existential | project the witness | the witness lies in `M`{.Agda} (`inM`{.Agda}) |
| unbounded existential | project the witness | fails: the witness may lie outside `M`{.Agda} |
| unbounded universal | fails: elements outside `M`{.Agda} are not covered | instantiate at first projections |
: How truth passes between the two readings at each quantifier; transitivity serves the bounded cases, and each unbounded quantifier keeps one direction

Hence Σ₁ formulas meet only the one-sided obligation, an entailment at each unbounded existential. The unbounded quantifiers of Π₁ formulas are universal, and `π₁-down`{.Agda} below treats those formulas directly, by recursion.

**Lemma** (`Σ₁-obligation`{.Agda}) For a formula `φ`{.Agda} with a Σ₁ witness `s`{.Agda}, `Σ₁-obligation s`{.Agda} meets the one-sided obligation of `φ`{.Agda}. At a Δ₀ core, `exact→up`{.Agda} weakens `Δ₀-obligation`{.Agda}. At an unbounded existential `σ-∃`{.Agda}, the entailment eliminates the inner existential with `TM.∃-elim`{.Agda}. As in the bounded case, it introduces the outer existential at the first projection of the inner witness.
<!--zh-->
### 无界量词

当量词取遍整个载体时，这些论证还剩下什么？在每个有界量词处，一个方向只把内层元素投影到第一分量，另一个方向则借助传递性把外层元素纳入 `SM`{.Agda}。无界量词保留投影的方向，失去另一个方向，因为外层元素未必属于 `M`{.Agda}。

| 量词 | 从内层到外层 | 从外层到内层 |
| --- | --- | --- |
| 有界全称 | 界限的元素属于 `M`{.Agda} (`inM`{.Agda}) | 在第一投影处实例化 |
| 有界存在 | 投影见证 | 见证属于 `M`{.Agda} (`inM`{.Agda}) |
| 无界存在 | 投影见证 | 不成立：见证可能在 `M`{.Agda} 之外 |
| 无界全称 | 不成立：`M`{.Agda} 之外的元素未被涉及 | 在第一投影处实例化 |
: 真值在各种量词处怎样在两种读法之间传递；传递性服务于有界情形，每种无界量词保留一个方向

因此，Σ₁ 公式只满足单向义务，即在每个无界存在量词处的一个蕴含。Π₁ 公式的无界量词是全称量词，下面的 `π₁-down`{.Agda} 直接用递归处理这类公式。

**引理** (`Σ₁-obligation`{.Agda}) 给定带有 Σ₁ 见证 `s`{.Agda} 的公式 `φ`{.Agda}，`Σ₁-obligation s`{.Agda} 满足 `φ`{.Agda} 的单向义务。在 Δ₀ 核心处，`exact→up`{.Agda} 把 `Δ₀-obligation`{.Agda} 减弱为单向义务。在无界存在量词 `σ-∃`{.Agda} 处，所需的蕴含先用 `TM.∃-elim`{.Agda} 消去内层存在量化，再在内层见证的第一投影处引入外层存在量化，与有界情形相同。
<!--ja-->
### 非有界量化子

量化子が台全体を動くとき、これらの議論の何が残るだろうか。各有界量化子では、一方の向きは内側の元を第一成分へ射影するだけであり、他方の向きは推移性によって外側の元を `SM`{.Agda} に入れる。非有界量化子は射影する向きを保ち、もう一方を失う。外側の元は `M`{.Agda} に属するとは限らないからである。

| 量化子 | 内側から外側へ | 外側から内側へ |
| --- | --- | --- |
| 有界全称 | 範囲の要素は `M`{.Agda} に属する (`inM`{.Agda}) | 第一射影で具体化する |
| 有界存在 | 証人を射影する | 証人は `M`{.Agda} に属する (`inM`{.Agda}) |
| 非有界存在 | 証人を射影する | 成り立たない：証人は `M`{.Agda} の外にありうる |
| 非有界全称 | 成り立たない：`M`{.Agda} の外の元が扱われない | 第一射影で具体化する |
: 各量化子で真理が二つの読み方の間をどう移るか：推移性は有界の場合に働き、非有界量化子はそれぞれ一方向を保つ

したがって Σ₁ 論理式が満たすのは片側の義務、すなわち各非有界存在量化子での含意だけである。Π₁ 論理式の非有界量化子は全称量化子であり、これらの論理式は後の `π₁-down`{.Agda} が再帰によって直接扱う。

**補題** (`Σ₁-obligation`{.Agda}) Σ₁ の証拠 `s`{.Agda} をもつ論理式 `φ`{.Agda} に対し、`Σ₁-obligation s`{.Agda} は `φ`{.Agda} の片側の義務を満たす。Δ₀ の核では、`exact→up`{.Agda} が `Δ₀-obligation`{.Agda} を片側の義務に弱める。非有界存在量化子 `σ-∃`{.Agda} では、求める含意は内側の存在量化を `TM.∃-elim`{.Agda} で除去し、内側の証人の第一射影で外側の存在量化を導入する。これは有界の場合と同じである。
<!--/-->

```agda
    Σ₁-obligation : ∀ {n} {φ : Formula SM n} → Σ₁ φ → UpObligation φ
    Σ₁-obligation (σ-Δ₀ d) = exact→up _ (Δ₀-obligation d)
    Σ₁-obligation (σ-∃ {φ = φ} s) = Σ₁-obligation s , λ δ → TM.∃-elim {c = HVd.∃[ HVd.⟦ φ ⟧ ] (fsts δ)}
      λ xm c → toM (HVd.∃[ HVd.⟦ φ ⟧ ] (fsts δ)) (TV.∃-intro (xm .fst)
        (toV (HVd.⟦ φ ⟧ (HV.cons (xm .fst) (fsts δ))) (subst (λ r → TM.⟨ HVd.⟦ φ ⟧ r ⟩) (cons-fst xm δ) c)))
```

<!--en-->
### Δ₀ absoluteness and the one-way laws

**Theorem** (`abs₀`{.Agda}) For a formula `φ`{.Agda} with a Δ₀ witness and an inner environment `δ`{.Agda}, the inner satisfaction `δ ⊨ᵐ φ`{.Agda} equals the outer satisfaction at the projected environment. The equation holds in `Ω`{.Agda}, so the two truth values can replace each other in any statement. The theorem is declared `opaque`{.Agda}, so its proof is not unfolded where it is used.
<!--zh-->
### Δ₀ 绝对性与单向规律

**定理** (`abs₀`{.Agda}) 给定带有 Δ₀ 见证的公式 `φ`{.Agda} 与内层环境 `δ`{.Agda}，内层满足 `δ ⊨ᵐ φ`{.Agda} 等于投影后的环境处的外层满足。这一等式在 `Ω`{.Agda} 中成立，所以两个真值可以在任何陈述中互相替换。该定理声明为 `opaque`{.Agda}，使用处不会展开它的证明。
<!--ja-->
### Δ₀ の絶対性と一方向の法則

**定理** (`abs₀`{.Agda}) Δ₀ の証拠をもつ論理式 `φ`{.Agda} と内側の環境 `δ`{.Agda} に対し、内側の充足 `δ ⊨ᵐ φ`{.Agda} は射影後の環境での外側の充足に等しい。この等式は `Ω`{.Agda} で成り立つので、二つの真理値はどの主張の中でも互いに置き換えられる。この定理は `opaque`{.Agda} と宣言されているので、使用箇所でその証明は展開されない。
<!--/-->

```agda
  opaque
    abs₀ : ∀ {n} {φ : Formula SM n} → Δ₀ φ → (δ : Vec SM n)
         → (δ ⊨ᵐ φ) ≡ ((map (λ p → p .fst) δ) ⊨ᵛ φ)
```

<!--en-->
**Proof** We pass from inner to outer satisfaction in four equations. `AM.agree`{.Agda} turns inner satisfaction into the inner interpretation at `AM.look δ`{.Agda}. `preservation`{.Agda}, applied to the class Δ₀ with `Δ₀-obligation`{.Agda}, identifies the inner interpretation with the outer one at `fsts (AM.look δ)`{.Agda}. `lookup-map`{.Agda} rewrites this environment as `AV.look`{.Agda} of the projected vector, and `AV.agree`{.Agda} returns to outer satisfaction.
<!--zh-->
**证明** 从内层满足出发，经四个等式到达外层满足。`AM.agree`{.Agda} 把内层满足变为 `AM.look δ`{.Agda} 处的内层解释。`preservation`{.Agda} 以 `Δ₀-obligation`{.Agda} 应用于 Δ₀ 类，把内层解释等同于 `fsts (AM.look δ)`{.Agda} 处的外层解释。`lookup-map`{.Agda} 把这个环境改写为投影后向量的 `AV.look`{.Agda}，`AV.agree`{.Agda} 再回到外层满足。
<!--ja-->
**証明** 内側の充足から四つの等式で外側の充足へ進む。`AM.agree`{.Agda} が内側の充足を `AM.look δ`{.Agda} での内側の解釈に変える。`Δ₀-obligation`{.Agda} とともに Δ₀ のクラスに適用した `preservation`{.Agda} が、内側の解釈を `fsts (AM.look δ)`{.Agda} での外側の解釈と同一視する。`lookup-map`{.Agda} がこの環境を射影したベクトルの `AV.look`{.Agda} に書き換え、`AV.agree`{.Agda} が外側の充足へ戻る。
<!--/-->

```agda
    abs₀ {φ = φ} d δ =
        sym (AM.agree φ δ)
      ∙ sym (cong (λ h → h (AM.look δ)) (preservation Δ₀ Δ₀-obligation d))
      ∙ cong HVd.⟦ φ ⟧ (lookup-map δ)
      ∙ AV.agree φ (map (λ p → p .fst) δ)
```

<!--en-->
**Theorem** (`σ₁-up`{.Agda}) For a formula `φ`{.Agda} with a Σ₁ witness and an inner environment `δ`{.Agda}, if `φ`{.Agda} holds inside at `δ`{.Agda}, then it holds outside at the projected environment: Σ₁ truth passes upward.
<!--zh-->
**定理** (`σ₁-up`{.Agda}) 给定带有 Σ₁ 见证的公式 `φ`{.Agda} 与内层环境 `δ`{.Agda}，若 `φ`{.Agda} 在内层于 `δ`{.Agda} 处成立，则它在外层于投影后的环境处成立：Σ₁ 真值向上传递。
<!--ja-->
**定理** (`σ₁-up`{.Agda}) Σ₁ の証拠をもつ論理式 `φ`{.Agda} と内側の環境 `δ`{.Agda} に対し、`φ`{.Agda} が `δ`{.Agda} で内側で成り立つなら、射影後の環境で外側でも成り立つ。すなわち Σ₁ の真理は上向きに伝わる。
<!--/-->

```agda
  σ₁-up : ∀ {n} {φ : Formula SM n} → Σ₁ φ → (δ : Vec SM n)
        → TM.⟨ δ ⊨ᵐ φ ⟩ → TV.⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩
```

<!--en-->
**Proof** Read the hypothesis as the inner interpretation at `AM.look δ`{.Agda} by `AM.agree`{.Agda}. `preservation-up`{.Agda}, applied to the class Σ₁ with `Σ₁-obligation`{.Agda}, carries it to the outer interpretation at `fsts (AM.look δ)`{.Agda}, still as a proof in `TM`{.Agda}. `lookup-map`{.Agda} rewrites the environment, `toV`{.Agda} moves the proof outside, and `AV.agree`{.Agda} returns to outer satisfaction.
<!--zh-->
**证明** 先由 `AM.agree`{.Agda} 把假设读作 `AM.look δ`{.Agda} 处的内层解释。`preservation-up`{.Agda} 以 `Σ₁-obligation`{.Agda} 应用于 Σ₁ 类，把它传到 `fsts (AM.look δ)`{.Agda} 处的外层解释，此时它仍是 `TM`{.Agda} 中的证明。`lookup-map`{.Agda} 改写环境，`toV`{.Agda} 把证明移到外层，`AV.agree`{.Agda} 再回到外层满足。
<!--ja-->
**証明** まず `AM.agree`{.Agda} により仮定を `AM.look δ`{.Agda} での内側の解釈として読む。`Σ₁-obligation`{.Agda} とともに Σ₁ のクラスに適用した `preservation-up`{.Agda} が、それを `fsts (AM.look δ)`{.Agda} での外側の解釈へ運ぶ。この時点ではまだ `TM`{.Agda} での証明である。`lookup-map`{.Agda} が環境を書き換え、`toV`{.Agda} が証明を外側へ移し、`AV.agree`{.Agda} が外側の充足へ戻る。
<!--/-->

```agda
  σ₁-up {φ = φ} s δ h = subst TV.⟨_⟩ (AV.agree φ (map (λ p → p .fst) δ))
    (toV (HVd.⟦ φ ⟧ (AV.look (map (λ p → p .fst) δ))) (subst (λ r → TM.⟨ HVd.⟦ φ ⟧ r ⟩) (lookup-map δ)
      (preservation-up Σ₁ Σ₁-obligation s (AM.look δ) (subst TM.⟨_⟩ (sym (AM.agree φ δ)) h))))
```

<!--en-->
**Theorem** (`π₁-down`{.Agda}) For a formula `φ`{.Agda} with a Π₁ witness and an inner environment `δ`{.Agda}, if `φ`{.Agda} holds outside at the projected environment, then it holds inside at `δ`{.Agda}: Π₁ truth passes downward.
<!--zh-->
**定理** (`π₁-down`{.Agda}) 给定带有 Π₁ 见证的公式 `φ`{.Agda} 与内层环境 `δ`{.Agda}，若 `φ`{.Agda} 在外层于投影后的环境处成立，则它在内层于 `δ`{.Agda} 处成立：Π₁ 真值向下传递。
<!--ja-->
**定理** (`π₁-down`{.Agda}) Π₁ の証拠をもつ論理式 `φ`{.Agda} と内側の環境 `δ`{.Agda} に対し、`φ`{.Agda} が射影後の環境で外側で成り立つなら、`δ`{.Agda} で内側でも成り立つ。すなわち Π₁ の真理は下向きに伝わる。
<!--/-->

```agda
  π₁-down : ∀ {n} {φ : Formula SM n} → Π₁ φ → (δ : Vec SM n)
          → TV.⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩ → TM.⟨ δ ⊨ᵐ φ ⟩
```

<!--en-->
**Proof** By recursion on the witness. For a Δ₀ formula `π-Δ₀ d`{.Agda}, transport the hypothesis along `sym (abs₀ d δ)`{.Agda} and move it inside with `toM`{.Agda}. For an unbounded universal `π-∀ s`{.Agda}, the goal is an inner universal. Given an inner element `xm`{.Agda}, instantiate the outer hypothesis `h`{.Agda} at `xm .fst`{.Agda}; the recursive call then proves the body at the extended environment `xm ∷ δ`{.Agda}. The unbounded case uses no transitivity. The inner universal asks only about members of `M`{.Agda}, and the outer universal covers each of them through its first projection.
<!--zh-->
**证明** 对见证递归。对 Δ₀ 公式 `π-Δ₀ d`{.Agda}，沿 `sym (abs₀ d δ)`{.Agda} 传输假设，再用 `toM`{.Agda} 移到内层。对无界全称量词 `π-∀ s`{.Agda}，目标是内层全称量化。给定内层元素 `xm`{.Agda}，在 `xm .fst`{.Agda} 处实例化外层假设 `h`{.Agda}，递归调用便在扩展环境 `xm ∷ δ`{.Agda} 处证明公式体。无界情形不用传递性：内层全称量化只涉及 `M`{.Agda} 的元素，而它们经第一投影都是外层全称量化所取遍的元素。
<!--ja-->
**証明** 証拠についての再帰による。Δ₀ 論理式 `π-Δ₀ d`{.Agda} では、仮定を `sym (abs₀ d δ)`{.Agda} に沿って移し、`toM`{.Agda} で内側へ移す。非有界全称量化子 `π-∀ s`{.Agda} では、目標は内側の全称量化である。内側の元 `xm`{.Agda} が与えられたとし、外側の仮定 `h`{.Agda} を `xm .fst`{.Agda} で具体化すると、再帰呼び出しが拡張した環境 `xm ∷ δ`{.Agda} で本体を証明する。非有界の場合に推移性は使わない。内側の全称量化が問うのは `M`{.Agda} の元だけであり、それらは第一射影を通して、外側の全称量化が動く元だからである。
<!--/-->

```agda
  π₁-down {φ = φ} (π-Δ₀ d) δ h = toM (δ ⊨ᵐ φ) (subst TV.⟨_⟩ (sym (abs₀ d δ)) h)
  π₁-down (π-∀ s)          δ h = TM.∀-intro λ xm → π₁-down s (xm ∷ δ) (TV.∀-elim h (xm .fst))
```
</div>
</details>

<!--en-->
## Recap

Restricting a structure `𝒮`{.Agda} to a class `M`{.Agda} gives every formula with constants in `M`{.Agda} an inner reading beside its outer one. Restriction is a morphism `restrict`{.Agda} between the semantic hyperdoctrines of the two readings. By the preservation theorem, the two readings can differ only at quantifiers. When `M`{.Agda} is transitive, `inM`{.Agda} places every member of a bound in `M`{.Agda}. So `Δ₀-obligation`{.Agda} meets the obligation of every Δ₀ formula, and `abs₀`{.Agda} gives it the same truth value in both readings. An unbounded quantifier keeps only the direction that projects: `σ₁-up`{.Agda} carries Σ₁ truth from `𝒮 ↾ M`{.Agda} up to `𝒮`{.Agda}, and `π₁-down`{.Agda} carries Π₁ truth from `𝒮`{.Agda} down to `𝒮 ↾ M`{.Agda}. The reverse directions fail in general: an outer existential witness need not lie in `M`{.Agda}, and an inner universal says nothing about elements outside `M`{.Agda}. Thus transitivity makes the two readings agree exactly where a formula quantifies boundedly. The next chapter states the axioms of ZF for a structure.
<!--zh-->
## 小结

把结构 `𝒮`{.Agda} 限制到类 `M`{.Agda}，常元都命名 `M`{.Agda} 中元素的每条公式在外层读法之外又有了内层读法。限制是两种读法的语义语境谓词预层之间的态射 `restrict`{.Agda}。由保持定理，两种读法只可能在量词处不同。当 `M`{.Agda} 传递时，`inM`{.Agda} 把界限的每个元素放进 `M`{.Agda}；于是 `Δ₀-obligation`{.Agda} 满足每条 Δ₀ 公式的义务，`abs₀`{.Agda} 使这条公式在两种读法下有相同的真值。无界量词只保留投影的方向：`σ₁-up`{.Agda} 把 Σ₁ 真值从 `𝒮 ↾ M`{.Agda} 向上传到 `𝒮`{.Agda}，`π₁-down`{.Agda} 把 Π₁ 真值从 `𝒮`{.Agda} 向下传到 `𝒮 ↾ M`{.Agda}。反方向一般不成立：外层的存在见证未必属于 `M`{.Agda}，内层的全称量化也不涉及 `M`{.Agda} 之外的元素。因此，传递性使两种读法恰好在公式作有界量化之处一致。下一章陈述结构上的 ZF 公理。
<!--ja-->
## まとめ

構造 `𝒮`{.Agda} をクラス `M`{.Agda} に制限すると、定数が `M`{.Agda} の元を名指すどの論理式にも、外側の読み方とならんで内側の読み方が与えられる。制限は二つの読み方の意味論的なハイパードクトリンの間の射 `restrict`{.Agda} である。保存定理により、二つの読み方が異なりうるのは量化子だけである。`M`{.Agda} が推移的なら、`inM`{.Agda} が範囲のすべての要素を `M`{.Agda} に入れる。そこで `Δ₀-obligation`{.Agda} がすべての Δ₀ 論理式の義務を満たし、`abs₀`{.Agda} がその論理式に二つの読み方で同じ真理値を与える。非有界量化子は射影する向きだけを保つ。`σ₁-up`{.Agda} は Σ₁ の真理を `𝒮 ↾ M`{.Agda} から `𝒮`{.Agda} へ上向きに、`π₁-down`{.Agda} は Π₁ の真理を `𝒮`{.Agda} から `𝒮 ↾ M`{.Agda} へ下向きに運ぶ。逆向きは一般には成り立たない。外側の存在証人は `M`{.Agda} に属するとは限らず、内側の全称量化は `M`{.Agda} の外の元について何も述べないからである。したがって推移性は、論理式が有界に量化する箇所でちょうど二つの読み方を一致させる。次章では、構造についての ZF の公理を述べる。
<!--/-->
