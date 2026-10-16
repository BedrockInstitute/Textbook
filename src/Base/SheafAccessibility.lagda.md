```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module Base.SheafAccessibility where
```

<!--en-->
# Sheafified accessibility
<!--zh-->
# 层化可及性
<!--ja-->
# 層化された到達可能性
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf )
```

<!--en-->
[Accessibility]{.term-intro #accessibility} is the standard constructive form of well-foundedness: an element is accessible when every element below it is, and induction over accessibility needs no minimal elements. A [sheaf]{.term-ref #sheaf} glues every family of its elements indexed by the proofs of an [irrefutable proposition]{.term-ref #irrefutable-proposition} into one element, and a [null proposition]{.term-ref #null-proposition} holds as soon as it follows from such a proposition. Ordinary accessibility has no such gluing. This chapter adds gluing to accessibility evidence, which gives [sheafified accessibility]{.term-intro #sheafified-accessibility}, and checks that the result still does the work of well-foundedness. We define `Acc♯`{.Agda} and `WellFounded♯`{.Agda}, construct recursion into families of sheaves, prove that the evidence forms a proposition, prove induction into null propositions, and show that no infinite descent remains. We ask:

- Can accessibility evidence glue along irrefutable propositions and still be a proposition?
- Which recursion and induction principles does it support?
- Does this well-foundedness still exclude infinite descending sequences?

The irrefutable propositions range over a fixed level `ℓ₀`{.Agda}, and the chapter uses no assumption. The signatures below also mention the levels `ℓa`{.Agda} and `ℓr`{.Agda} of the type and the relation, and the levels `ℓy`{.Agda} and `ℓz`{.Agda} of the targets of recursion and induction. The `variable`{.Agda} declaration lets Agda quantify over them implicitly. Two lemmas of the Cubical library supply the paths that the path constructors require in a family of propositions. Over a path, `isProp→PathP`{.Agda} gives a dependent path between any two endpoints; over a square, `isProp→SquareP`{.Agda} fills the square from any four sides.
<!--zh-->
[可及性]{.term-intro #accessibility}是良基性的标准构造性表述：当一个元素之下的每个元素都可及时，它本身就可及；对可及性的归纳不需要极小元。[层]{.term-ref #sheaf}把以[不可反驳命题]{.term-ref #irrefutable-proposition}的证明为索引的元素族粘合成它的一个元素，[零化命题]{.term-ref #null-proposition}则只要能由这样的命题推出就成立。普通的可及性没有这种粘合。本章为可及性的证据加入粘合，得到[层化可及性]{.term-intro #sheafified-accessibility}，并检验它是否仍能完成良基性的工作。我们先定义 `Acc♯`{.Agda} 与 `WellFounded♯`{.Agda}，再构造到[层]{.term-ref #sheaf}族的递归，证明证据构成命题，证明到零化命题的归纳，最后证明不存在无穷下降。我们要问：

- 可及性的证据能否沿不可反驳命题粘合而仍是命题？
- 它支持哪些递归与归纳原理？
- 这种良基性是否仍然排除无穷下降序列？

不可反驳命题取在一个固定等级 `ℓ₀`{.Agda} 上，本章不用任何假设。下面的类型签名还用到类型与关系的等级 `ℓa`{.Agda}、`ℓr`{.Agda}，以及递归与归纳目标的等级 `ℓy`{.Agda}、`ℓz`{.Agda}。`variable`{.Agda} 声明让 Agda 对它们作隐式量化。Cubical 库的两条引理在命题族中提供路径构造子所需的路径。在一条路径之上，`isProp→PathP`{.Agda} 给出任意两个端点之间的依值路径；在一个方块之上，`isProp→SquareP`{.Agda} 由任意四条边把方块填满。
<!--ja-->
[到達可能性]{.term-intro #accessibility}は整礎性の標準的な構成的定式化である。元は、それより下のすべての元が到達可能であるとき到達可能であり、到達可能性に関する帰納法は極小元を必要としない。[層]{.term-ref #sheaf}は、[反論不能な命題]{.term-ref #irrefutable-proposition}の証明で添字づけられた元の族を一つの元に貼り合わせ、[零化命題]{.term-ref #null-proposition}はそのような命題から導かれさえすれば成り立つ。通常の到達可能性にはこの貼り合わせがない。本章は到達可能性の証拠に貼り合わせを加えて[層化された到達可能性]{.term-intro #sheafified-accessibility}を得て、それがなお整礎性の役目を果たすかを確かめる。まず `Acc♯`{.Agda} と `WellFounded♯`{.Agda} を定義し、層の族への再帰を構成し、証拠が命題をなすことを示し、零化命題への帰納を証明し、最後に無限降下が存在しないことを示す。問いは次のとおりである。

- 到達可能性の証拠は、反論不能な命題に沿って貼り合わせられ、しかも命題のままでいられるか。
- どのような再帰と帰納の原理を支えるか。
- この整礎性は、無限に降下する列を依然として排除するか。

反論不能な命題は固定したレベル `ℓ₀`{.Agda} でとり、本章は仮定を何も用いない。以下の型シグネチャには、型と関係のレベル `ℓa`{.Agda}、`ℓr`{.Agda} と、再帰と帰納の行き先のレベル `ℓy`{.Agda}、`ℓz`{.Agda} も現れる。`variable`{.Agda} 宣言により、Agda はこれらについて暗黙に量化する。Cubical ライブラリの二つの補題が、命題の族の中でパスの構成子に必要なパスを与える。パスの上では、`isProp→PathP`{.Agda} が任意の二つの端点の間の依存パスを与える。正方形の上では、`isProp→SquareP`{.Agda} が任意の四辺からその内部を埋める。
<!--/-->

```agda
private variable ℓa ℓr ℓy ℓz : Level

open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

<!--en-->
## Accessibility that glues

For a relation `_<_`{.Agda} on a type `A`{.Agda}, ordinary accessibility is the inductive family `Acc _<_`{.Agda} of the Cubical library. Its one constructor `acc`{.Agda} gives evidence for `x`{.Agda} from evidence for every `y`{.Agda} with `y < x`{.Agda}:

$$\frac{h : \prod_{y:A}\,\bigl(y < x \to \operatorname{Acc}\,y\bigr)}{\operatorname{acc}\,h : \operatorname{Acc}\,x}$$

An element `y`{.Agda} with `y < x`{.Agda} is called a [predecessor]{.term-intro #predecessor} of `x`{.Agda}. Suppose that, for an irrefutable `P`{.Agda}, we have evidence for `x`{.Agda} under every proof of `P`{.Agda}, as a family `⟨ P ⟩ → Acc _<_ x`{.Agda}. The constructor `acc`{.Agda} asks for evidence at every predecessor outright, while the family supplies evidence only under `P`{.Agda}. To combine such evidence, accessibility must be null. We therefore add gluing as a constructor, as the sheaf existential does with its gluing constructor. The module below fixes `A`{.Agda}, the relation, and the level `ℓ₀`{.Agda} of the irrefutable propositions along which evidence is glued.
<!--zh-->
## 会粘合的可及性

对类型 `A`{.Agda} 上的关系 `_<_`{.Agda}，普通的可及性是 Cubical 库中的归纳类型族 `Acc _<_`{.Agda}。它唯一的构造子 `acc`{.Agda} 由每个满足 `y < x`{.Agda} 的 `y`{.Agda} 的证据给出 `x`{.Agda} 的证据：

$$\frac{h : \prod_{y:A}\,\bigl(y < x \to \operatorname{Acc}\,y\bigr)}{\operatorname{acc}\,h : \operatorname{Acc}\,x}$$

满足 `y < x`{.Agda} 的元素 `y`{.Agda} 称为 `x`{.Agda} 的[前驱]{.term-intro #predecessor}。设对某个不可反驳的 `P`{.Agda}，在 `P`{.Agda} 的每个证明下都有 `x`{.Agda} 的证据，即有一族 `⟨ P ⟩ → Acc _<_ x`{.Agda}。构造子 `acc`{.Agda} 要求直接给出每个前驱处的证据，而这一族只在 `P`{.Agda} 之下提供证据。要把这样的证据合起来，可及性必须是零化命题。因此我们把粘合加为构造子，就像层化存在量化以它的粘合构造子所做的那样。下面的模块固定 `A`{.Agda}、关系，以及证据沿之粘合的不可反驳命题所在的等级 `ℓ₀`{.Agda}。
<!--ja-->
## 貼り合わされる到達可能性

型 `A`{.Agda} 上の関係 `_<_`{.Agda} に対し、通常の到達可能性は Cubical ライブラリの帰納型の族 `Acc _<_`{.Agda} である。その唯一の構成子 `acc`{.Agda} は、`y < x`{.Agda} を満たすすべての `y`{.Agda} の証拠から `x`{.Agda} の証拠を与える。

$$\frac{h : \prod_{y:A}\,\bigl(y < x \to \operatorname{Acc}\,y\bigr)}{\operatorname{acc}\,h : \operatorname{Acc}\,x}$$

`y < x`{.Agda} を満たす元 `y`{.Agda} を `x`{.Agda} の[前者]{.term-intro #predecessor}と呼ぶ。反論不能な `P`{.Agda} について、`P`{.Agda} の各証明のもとで `x`{.Agda} の証拠があるとし、それを族 `⟨ P ⟩ → Acc _<_ x`{.Agda} として持っているとする。構成子 `acc`{.Agda} は各前者での証拠をじかに要求するが、この族は `P`{.Agda} のもとでしか証拠を与えない。このような証拠をまとめるには、到達可能性が零化命題でなければならない。そこで、層化存在量化がその貼り合わせの構成子で行うように、貼り合わせを構成子として加える。次のモジュールは、`A`{.Agda}、関係、および証拠を貼り合わせる反論不能な命題のレベル `ℓ₀`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sheafified {A : Type ℓa} (_<_ : A → A → Type ℓr) (ℓ₀ : Level) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Acc♯`{.Agda}) For `x : A`{.Agda}, the type `Acc♯ x`{.Agda} of accessibility evidence for `x`{.Agda} is a [higher inductive type]{.term-ref #higher-inductive-type} with five constructors. Two of them produce evidence:

- `acc`{.Agda} is the constructor of ordinary accessibility: evidence for every predecessor of `x`{.Agda} gives evidence for `x`{.Agda}.
- `glue`{.Agda} takes an irrefutable `P : hProp ℓ₀`{.Agda}, a proof of its irrefutability and a family of evidence for `x`{.Agda} indexed by the proofs of `P`{.Agda}, and returns one piece of evidence for `x`{.Agda}.

Because `glue`{.Agda} quantifies over `hProp ℓ₀`{.Agda}, a type one level above `ℓ₀`{.Agda}, the level of `Acc♯ x`{.Agda} is the maximum of `ℓ-suc ℓ₀`{.Agda} and the levels of `A`{.Agda} and the relation.
<!--zh-->
**定义** (`Acc♯`{.Agda}) 给定 `x : A`{.Agda}，`x`{.Agda} 的可及性证据的类型 `Acc♯ x`{.Agda} 是一个有五个构造子的[高阶归纳类型]{.term-ref #higher-inductive-type}。其中两个产生证据：

- `acc`{.Agda} 是普通可及性的构造子：`x`{.Agda} 的每个前驱的证据给出 `x`{.Agda} 的证据。
- `glue`{.Agda} 取一个不可反驳的 `P : hProp ℓ₀`{.Agda}、它的不可反驳性证明，以及一族以 `P`{.Agda} 的证明为索引的 `x`{.Agda} 的证据，返回 `x`{.Agda} 的一个证据。

由于 `glue`{.Agda} 对 `hProp ℓ₀`{.Agda} 量化，而这个类型比 `ℓ₀`{.Agda} 高一级，`Acc♯ x`{.Agda} 的等级是 `ℓ-suc ℓ₀`{.Agda} 与 `A`{.Agda}、关系的等级中的最大者。
<!--ja-->
**定義** (`Acc♯`{.Agda}) `x : A`{.Agda} に対し、`x`{.Agda} の到達可能性の証拠の型 `Acc♯ x`{.Agda} を、五つの構成子をもつ[高階帰納型]{.term-ref #higher-inductive-type}として定める。そのうち二つは証拠を作る。

- `acc`{.Agda} は通常の到達可能性の構成子である。`x`{.Agda} のすべての前者の証拠から `x`{.Agda} の証拠が得られる。
- `glue`{.Agda} は、反論不能な `P : hProp ℓ₀`{.Agda}、その反論不能性の証明、および `P`{.Agda} の証明で添字づけられた `x`{.Agda} の証拠の族を取り、`x`{.Agda} の証拠を一つ返す。

`glue`{.Agda} は `ℓ₀`{.Agda} より一つ上のレベルの型 `hProp ℓ₀`{.Agda} 上で量化するので、`Acc♯ x`{.Agda} のレベルは `ℓ-suc ℓ₀`{.Agda} と、`A`{.Agda} および関係のレベルとの最大値である。
<!--/-->

```agda
  data Acc♯ : A → Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀)) where
    acc    : {x : A} → ((y : A) → y < x → Acc♯ y) → Acc♯ x
    glue   : {x : A} (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Acc♯ x) → Acc♯ x
```

<!--en-->
The other three constructors produce paths rather than evidence:

- `glue-β`{.Agda} says that the glued evidence equals the family at every proof `p`{.Agda};
- `sep`{.Agda} says that two pieces of evidence that are equal under an irrefutable hypothesis are equal;
- `trunc`{.Agda} makes `Acc♯ x`{.Agda} an [h-set]{.term-ref #h-set}.
<!--zh-->
另外三个构造子产生的是路径，而不是证据：

- `glue-β`{.Agda} 说粘合所得的证据在每个证明 `p`{.Agda} 处等于该族的值；
- `sep`{.Agda} 说在不可反驳的假设下相等的两个证据相等；
- `trunc`{.Agda} 使 `Acc♯ x`{.Agda} 成为 [h-集合]{.term-ref #h-set}。
<!--ja-->
残りの三つの構成子は、証拠ではなくパスを作る。

- `glue-β`{.Agda} は、貼り合わせた証拠が各証明 `p`{.Agda} で族の値に等しいことを述べる。
- `sep`{.Agda} は、反論不能な仮定のもとで等しい二つの証拠は等しいことを述べる。
- `trunc`{.Agda} は `Acc♯ x`{.Agda} を [h-集合]{.term-ref #h-set}にする。
<!--/-->

```agda
    glue-β : {x : A} (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Acc♯ x) (p : ⟨ P ⟩)
           → glue P d h ≡ h p
    sep    : {x : A} (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : Acc♯ x) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    trunc  : {x : A} → isSet (Acc♯ x)
```

<!--en-->
Together with `glue`{.Agda}, the constructors `glue-β`{.Agda} and `sep`{.Agda} give `Acc♯ x`{.Agda} the gluing operation of a sheaf and its two laws. The constructor `trunc`{.Agda} serves the proof below that `Acc♯ x`{.Agda} is a proposition. That proof eliminates into the path types between pieces of evidence, and elimination into propositions needs these path types to be propositions; `trunc`{.Agda} makes them so. In return, recursion out of `Acc♯ x`{.Agda} must land in an h-set.

**Definition** (`WellFounded♯`{.Agda}) The relation is well-founded in the sheafified sense when every element has accessibility evidence.
<!--zh-->
连同 `glue`{.Agda}，构造子 `glue-β`{.Agda} 与 `sep`{.Agda} 赋予 `Acc♯ x`{.Agda} [层]{.term-ref #sheaf}的粘合运算及其两条规律。构造子 `trunc`{.Agda} 服务于下文对 `Acc♯ x`{.Agda} 是命题的证明。那个证明消去到证据之间的路径类型中，而消去到命题要求这些路径类型都是命题；`trunc`{.Agda} 保证了这一点。相应的代价是：从 `Acc♯ x`{.Agda} 出发的递归必须取值于 h-集合。

**定义** (`WellFounded♯`{.Agda}) 当每个元素都有可及性证据时，称关系在层化的意义下是良基的。
<!--ja-->
`glue`{.Agda} とともに、構成子 `glue-β`{.Agda} と `sep`{.Agda} は `Acc♯ x`{.Agda} に層の貼り合わせの演算とその二つの法則を与える。構成子 `trunc`{.Agda} は、`Acc♯ x`{.Agda} が命題であることの後の証明のためにある。その証明は証拠の間のパスの型へ除去し、命題への除去にはそれらの型が命題であることが要る。`trunc`{.Agda} がそれを保証する。その代わり、`Acc♯ x`{.Agda} からの再帰は h-集合に値をとらなければならない。

**定義** (`WellFounded♯`{.Agda}) すべての元が到達可能性の証拠をもつとき、関係は層化した意味で整礎であるという。
<!--/-->

```agda
  WellFounded♯ : Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  WellFounded♯ = (x : A) → Acc♯ x
```

<!--en-->
## Recursion and elimination

Recursion defines functions out of accessibility evidence, and elimination proves statements about it. A function out of `Acc♯ x`{.Agda} is given by its values at the five constructors, and each constructor asks the target for one piece of structure:

| Constructor | What it gives `Acc♯ x`{.Agda} | What it asks of the target `Y x`{.Agda} |
| --- | --- | --- |
| `acc`{.Agda} | evidence from evidence for the predecessors | a step from the values at the predecessors |
| `glue`{.Agda} | gluing along an irrefutable proposition | gluing, as in a sheaf |
| `glue-β`{.Agda} | the gluing law | the gluing law of a sheaf |
| `sep`{.Agda} | equality from equality under an irrefutable hypothesis | the same, in a sheaf |
| `trunc`{.Agda} | an h-set | an h-set |
: Each constructor of `Acc♯ x`{.Agda} asks one piece of structure of the target of recursion

The target of recursion is therefore a family of sheaves that are h-sets. The module below fixes such a family `Y`{.Agda} over `A`{.Agda}, with proofs `setY`{.Agda} and `sY`{.Agda} of the two properties, and the step `step`{.Agda} that computes a value at `x`{.Agda} from the values at all its predecessors.
<!--zh-->
## 递归与消去

递归定义从可及性证据出发的函数，消去则证明关于证据的陈述。从 `Acc♯ x`{.Agda} 出发的函数由它在五个构造子处的值给出，而每个构造子都向目标要求一项结构：

| 构造子 | 它给 `Acc♯ x`{.Agda} 带来什么 | 它向目标 `Y x`{.Agda} 要求什么 |
| --- | --- | --- |
| `acc`{.Agda} | 由前驱的证据得到证据 | 由前驱处的值算出值的步骤 |
| `glue`{.Agda} | 沿不可反驳命题的粘合 | [层]{.term-ref #sheaf}中的粘合 |
| `glue-β`{.Agda} | 粘合律 | [层]{.term-ref #sheaf}中的粘合律 |
| `sep`{.Agda} | 由不可反驳假设下的相等得到相等 | [层]{.term-ref #sheaf}中的同一性质 |
| `trunc`{.Agda} | h-集合 | h-集合 |
: `Acc♯ x`{.Agda} 的每个构造子都向递归的目标要求一项结构

因此递归的目标是一族本身为 h-集合的[层]{.term-ref #sheaf}。下面的模块固定 `A`{.Agda} 上这样的一族 `Y`{.Agda}、这两个性质的证明 `setY`{.Agda} 与 `sY`{.Agda}，以及步骤 `step`{.Agda}，它由 `x`{.Agda} 所有前驱处的值算出 `x`{.Agda} 处的值。
<!--ja-->
## 再帰と除去

再帰は到達可能性の証拠からの関数を定義し、除去は証拠についての主張を証明する。`Acc♯ x`{.Agda} からの関数は五つの構成子での値で与えられ、各構成子は行き先に一つの構造を要求する。

| 構成子 | `Acc♯ x`{.Agda} に与えるもの | 行き先 `Y x`{.Agda} に要求するもの |
| --- | --- | --- |
| `acc`{.Agda} | 前者たちの証拠からの証拠 | 前者たちでの値から値を計算する段階 |
| `glue`{.Agda} | 反論不能な命題に沿った貼り合わせ | 層としての貼り合わせ |
| `glue-β`{.Agda} | 貼り合わせ則 | 層での貼り合わせ則 |
| `sep`{.Agda} | 反論不能な仮定のもとでの等しさからの等しさ | 層での同じ性質 |
| `trunc`{.Agda} | h-集合であること | h-集合であること |
: `Acc♯ x`{.Agda} の各構成子は、再帰の行き先に一つの構造を要求する

したがって再帰の行き先は、h-集合である層の族である。次のモジュールは、`A`{.Agda} 上のそのような族 `Y`{.Agda}、二つの性質の証明 `setY`{.Agda} と `sY`{.Agda}、そして `x`{.Agda} のすべての前者での値から `x`{.Agda} での値を計算する段階 `step`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Rec {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
             (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`rec`{.Agda}) For these data, define the function `rec`{.Agda} that sends evidence for `x`{.Agda} to a value in `Y x`{.Agda}.
<!--zh-->
**构造** (`rec`{.Agda}) 给定这些数据，定义函数 `rec`{.Agda}，它把 `x`{.Agda} 的证据送到 `Y x`{.Agda} 中的一个值。
<!--ja-->
**構成** (`rec`{.Agda}) これらのデータに対し、`x`{.Agda} の証拠を `Y x`{.Agda} の値へ送る関数 `rec`{.Agda} を定める。
<!--/-->

```agda
    rec : {x : A} → Acc♯ x → Y x
```

<!--en-->
**Proof** Define `rec`{.Agda} constructor by constructor. On `acc f`{.Agda}, apply `step`{.Agda} to the values of `rec`{.Agda} at the evidence `f y r`{.Agda} for the predecessors. On `glue P d h`{.Agda}, the values `rec (h p)`{.Agda} form a family over the proofs of `P`{.Agda} in the sheaf `Y x`{.Agda}, and `glueSheaf`{.Agda} glues it.
<!--zh-->
**证明** 逐个构造子定义 `rec`{.Agda}。对 `acc f`{.Agda}，把 `step`{.Agda} 作用于 `rec`{.Agda} 在各前驱的证据 `f y r`{.Agda} 上的值。对 `glue P d h`{.Agda}，各个值 `rec (h p)`{.Agda} 构成[层]{.term-ref #sheaf} `Y x`{.Agda} 中以 `P`{.Agda} 的证明为索引的一族，由 `glueSheaf`{.Agda} 把它粘合。
<!--ja-->
**証明** 構成子ごとに `rec`{.Agda} を定義する。`acc f`{.Agda} では、前者たちの証拠 `f y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用する。`glue P d h`{.Agda} では、値 `rec (h p)`{.Agda} が層 `Y x`{.Agda} の中で `P`{.Agda} の証明で添字づけられた族をなし、`glueSheaf`{.Agda} がそれを貼り合わせる。
<!--/-->

```agda
    rec {x} (acc f) = step x (λ y r → rec (f y r))
    rec {x} (glue P d h) = glueSheaf (sY x) P d (λ p → rec (h p))
```

<!--en-->
The three path constructors go to the corresponding structure of `Y x`{.Agda} in the table: `glue-β`{.Agda} to `glueSheaf-β`{.Agda}, and `sep`{.Agda} to `sepSheaf`{.Agda}. For `trunc`{.Agda}, the proof `setY x`{.Agda} that `Y x`{.Agda} is an h-set fills the square between the images `cong rec p`{.Agda} and `cong rec q`{.Agda} of the two paths.
<!--zh-->
三个路径构造子对应表中 `Y x`{.Agda} 的相应结构：`glue-β`{.Agda} 对应 `glueSheaf-β`{.Agda}，`sep`{.Agda} 对应 `sepSheaf`{.Agda}。对 `trunc`{.Agda}，`Y x`{.Agda} 是 h-集合的证明 `setY x`{.Agda} 填满两条路径的像 `cong rec p`{.Agda} 与 `cong rec q`{.Agda} 之间的方块。
<!--ja-->
三つのパスの構成子は、表にある `Y x`{.Agda} の対応する構造へ送られる。`glue-β`{.Agda} は `glueSheaf-β`{.Agda} へ、`sep`{.Agda} は `sepSheaf`{.Agda} へ送られる。`trunc`{.Agda} では、`Y x`{.Agda} が h-集合であることの証明 `setY x`{.Agda} が、二つのパスの像 `cong rec p`{.Agda} と `cong rec q`{.Agda} の間の正方形を埋める。
<!--/-->

```agda
    rec {x} (glue-β P d h p i) = glueSheaf-β (sY x) P d (λ p → rec (h p)) p i
    rec {x} (sep P d a b k i) = sepSheaf (sY x) P d (rec a) (rec b) (λ p j → rec (k p j)) i
    rec {x} (trunc a b p q i j) = setY x (rec a) (rec b) (cong rec p) (cong rec q) i j
```

</div>
</details>

<!--en-->
To prove a statement about every piece of evidence, we eliminate into a family of propositions. The family `Z`{.Agda} may depend on the evidence itself, not only on the element. The module below fixes `Z`{.Agda} with a proof `pZ`{.Agda} that its values are propositions, and one hypothesis for each constructor that produces evidence. The hypothesis `acc*`{.Agda} proves `Z (acc f)`{.Agda} from `Z`{.Agda} at the evidence for all predecessors, and `glue*`{.Agda} proves `Z (glue P d h)`{.Agda} from `Z (h p)`{.Agda} for every proof `p`{.Agda}. The path constructors need no hypothesis, because in a family of propositions the two lemmas `isProp→PathP`{.Agda} and `isProp→SquareP`{.Agda} supply the required paths.
<!--zh-->
要证明关于每个证据的陈述，就消去到一族命题中。这一族 `Z`{.Agda} 可以依赖证据本身，而不只依赖元素。下面的模块固定 `Z`{.Agda}、其值都是命题的证明 `pZ`{.Agda}，以及每个产生证据的构造子各一条假设。假设 `acc*`{.Agda} 由 `Z`{.Agda} 在所有前驱的证据处成立证明 `Z (acc f)`{.Agda}，`glue*`{.Agda} 则由每个证明 `p`{.Agda} 处的 `Z (h p)`{.Agda} 证明 `Z (glue P d h)`{.Agda}。路径构造子不需要假设，因为在命题族中，所需的路径由两条引理 `isProp→PathP`{.Agda} 与 `isProp→SquareP`{.Agda} 给出。
<!--ja-->
証拠のすべてについての主張を証明するには、命題の族へ除去する。この族 `Z`{.Agda} は、元だけでなく証拠そのものに依存してよい。次のモジュールは、`Z`{.Agda}、その値が命題であることの証明 `pZ`{.Agda}、そして証拠を作る構成子ごとに一つの仮定を固定する。仮定 `acc*`{.Agda} は、すべての前者の証拠で `Z`{.Agda} が成り立つことから `Z (acc f)`{.Agda} を示し、`glue*`{.Agda} は各証明 `p`{.Agda} での `Z (h p)`{.Agda} から `Z (glue P d h)`{.Agda} を示す。パスの構成子には仮定が要らない。命題の族の中では、必要なパスを二つの補題 `isProp→PathP`{.Agda} と `isProp→SquareP`{.Agda} が与えるからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module ElimProp {Z : {x : A} → Acc♯ x → Type ℓz} (pZ : {x : A} (a : Acc♯ x) → isProp (Z a))
    (acc* : {x : A} (f : (y : A) → y < x → Acc♯ y) → ((y : A) (r : y < x) → Z (f y r)) → Z (acc f))
    (glue* : {x : A} (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Acc♯ x)
           → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`elim`{.Agda}) For these data, define the function `elim`{.Agda} that proves `Z a`{.Agda} for every piece of evidence `a`{.Agda}.
<!--zh-->
**构造** (`elim`{.Agda}) 给定这些数据，定义函数 `elim`{.Agda}，它对每个证据 `a`{.Agda} 证明 `Z a`{.Agda}。
<!--ja-->
**構成** (`elim`{.Agda}) これらのデータに対し、各証拠 `a`{.Agda} について `Z a`{.Agda} を示す関数 `elim`{.Agda} を定める。
<!--/-->

```agda
    elim : {x : A} (a : Acc♯ x) → Z a
```

<!--en-->
**Proof** On `acc f`{.Agda} and on `glue P d h`{.Agda}, apply `acc*`{.Agda} and `glue*`{.Agda} to the results of `elim`{.Agda} on the components.
<!--zh-->
**证明** 对 `acc f`{.Agda} 与 `glue P d h`{.Agda}，把 `acc*`{.Agda} 与 `glue*`{.Agda} 分别作用于 `elim`{.Agda} 在各分量上的结果。
<!--ja-->
**証明** `acc f`{.Agda} と `glue P d h`{.Agda} では、それぞれ `acc*`{.Agda} と `glue*`{.Agda} を、成分に対する `elim`{.Agda} の結果に適用する。
<!--/-->

```agda
    elim (acc f) = acc* f (λ y r → elim (f y r))
    elim (glue P d h) = glue* P d h (λ p → elim (h p))
```

<!--en-->
For the path constructors `glue-β`{.Agda} and `sep`{.Agda}, the goal is a dependent path in `Z`{.Agda} over the path constructor itself, between the values of `elim`{.Agda} at its two ends. Every `Z a`{.Agda} is a proposition, so `isProp→PathP`{.Agda} gives it.
<!--zh-->
对路径构造子 `glue-β`{.Agda} 与 `sep`{.Agda}，目标是 `Z`{.Agda} 中位于该路径构造子之上的依值路径，连接 `elim`{.Agda} 在其两端的值。每个 `Z a`{.Agda} 都是命题，所以 `isProp→PathP`{.Agda} 给出这条路径。
<!--ja-->
パスの構成子 `glue-β`{.Agda} と `sep`{.Agda} では、ゴールは、そのパスの構成子自身の上にある `Z`{.Agda} の依存パスであり、両端での `elim`{.Agda} の値を結ぶ。各 `Z a`{.Agda} は命題なので、`isProp→PathP`{.Agda} がそれを与える。
<!--/-->

```agda
    elim (glue-β P d h p i) =
      isProp→PathP (λ i → pZ (glue-β P d h p i)) (glue* P d h (λ p → elim (h p))) (elim (h p)) i
    elim (sep P d a b k i) = isProp→PathP (λ i → pZ (sep P d a b k i)) (elim a) (elim b) i
```

<!--en-->
For `trunc`{.Agda}, the goal is a dependent square whose four sides are the values of `elim`{.Agda} on the sides of the square in `Acc♯ x`{.Agda}, and `isProp→SquareP`{.Agda} fills it.
<!--zh-->
对 `trunc`{.Agda}，目标是一个依值方块，它的四条边是 `elim`{.Agda} 在 `Acc♯ x`{.Agda} 中那个方块各边上的值，由 `isProp→SquareP`{.Agda} 把它填满。
<!--ja-->
`trunc`{.Agda} では、ゴールは依存した正方形であり、その四辺は `Acc♯ x`{.Agda} の中の正方形の各辺での `elim`{.Agda} の値である。`isProp→SquareP`{.Agda} がそれを埋める。
<!--/-->

```agda
    elim (trunc a b p q i j) =
      isProp→SquareP (λ i j → pZ (trunc a b p q i j))
        (λ _ → elim a) (λ _ → elim b) (cong elim p) (cong elim q) i j
```

</div>
</details>

<!--en-->
## Accessibility is a proposition

Ordinary accessibility is a proposition: any two pieces of evidence for the same element are equal. Can gluing create evidence for `x`{.Agda} that differs from the rest? The constructor `sep`{.Agda} excludes it. Evidence given by gluing is determined by its pieces under an irrefutable hypothesis, and evidence given by `acc`{.Agda} is determined by the evidence for the predecessors. The proof eliminates into the statement that every other piece of evidence equals the given one.

**Lemma** (`isPropAcc♯`{.Agda}) For every `x`{.Agda}, the type `Acc♯ x`{.Agda} is a proposition.
<!--zh-->
## 可及性是命题

普通的可及性是命题：同一元素的任意两个证据都相等。粘合会不会产生与其余证据不同的 `x`{.Agda} 的证据？构造子 `sep`{.Agda} 排除了这种可能。由粘合给出的证据由它在不可反驳的假设下的各部分决定，由 `acc`{.Agda} 给出的证据由前驱的证据决定。证明消去到这样的陈述：其他每个证据都等于给定的证据。

**引理** (`isPropAcc♯`{.Agda}) 对每个 `x`{.Agda}，类型 `Acc♯ x`{.Agda} 是命题。
<!--ja-->
## 到達可能性は命題である

通常の到達可能性は命題である。同じ元の任意の二つの証拠は等しい。貼り合わせによって、ほかと異なる `x`{.Agda} の証拠が生じることはあるだろうか。構成子 `sep`{.Agda} がそれを排除する。貼り合わせで与えられた証拠は反論不能な仮定のもとでのその断片で定まり、`acc`{.Agda} で与えられた証拠は前者たちの証拠で定まる。証明は、ほかのすべての証拠が与えられた証拠に等しいという主張へ除去することで行う。

**補題** (`isPropAcc♯`{.Agda}) 各 `x`{.Agda} について、型 `Acc♯ x`{.Agda} は命題である。
<!--/-->

```agda
  isPropAcc♯ : {x : A} → isProp (Acc♯ x)
```

<!--en-->
**Proof** Let evidence `a`{.Agda} for `x`{.Agda} be given. Eliminate it with `ElimProp.elim`{.Agda} into the family that sends `a : Acc♯ y`{.Agda} to the statement that every `b : Acc♯ y`{.Agda} equals `a`{.Agda}. Each such statement is a proposition by `isPropΠ`{.Agda}, because `trunc`{.Agda} makes every path type of `Acc♯ y`{.Agda} a proposition. Two cases remain: `accCase`{.Agda} for `acc f`{.Agda} and `glueCase`{.Agda} for `glue P d h`{.Agda}.
<!--zh-->
**证明** 给定 `x`{.Agda} 的证据 `a`{.Agda}。用 `ElimProp.elim`{.Agda} 把它消去到这样一族陈述中：它把 `a : Acc♯ y`{.Agda} 送到「每个 `b : Acc♯ y`{.Agda} 都等于 `a`{.Agda}」这一陈述。由于 `trunc`{.Agda} 使 `Acc♯ y`{.Agda} 的每个路径类型都是命题，由 `isPropΠ`{.Agda}，每个这样的陈述都是命题。还剩两种情形：`acc f`{.Agda} 的 `accCase`{.Agda}，以及 `glue P d h`{.Agda} 的 `glueCase`{.Agda}。
<!--ja-->
**証明** `x`{.Agda} の証拠 `a`{.Agda} が与えられたとする。それを `ElimProp.elim`{.Agda} によって、`a : Acc♯ y`{.Agda} を「すべての `b : Acc♯ y`{.Agda} が `a`{.Agda} に等しい」という主張へ送る族へ除去する。`trunc`{.Agda} が `Acc♯ y`{.Agda} のすべてのパスの型を命題にするので、`isPropΠ`{.Agda} により、そのような主張はどれも命題である。残るのは二つの場合、`acc f`{.Agda} に対する `accCase`{.Agda} と、`glue P d h`{.Agda} に対する `glueCase`{.Agda} である。
<!--/-->

```agda
  isPropAcc♯ a = ElimProp.elim {Z = λ {y} a → (b : Acc♯ y) → a ≡ b}
    (λ a → isPropΠ λ b → trunc a b) accCase glueCase a
    where
```

<!--en-->
In the first case, the induction hypothesis `ihf`{.Agda} says that the evidence `f y r`{.Agda} for each predecessor `y`{.Agda} equals every piece of evidence for `y`{.Agda}. The goal is `acc f ≡ b`{.Agda} for every `b : Acc♯ x`{.Agda}.
<!--zh-->
在第一种情形中，归纳假设 `ihf`{.Agda} 说每个前驱 `y`{.Agda} 的证据 `f y r`{.Agda} 等于 `y`{.Agda} 的每个证据。目标是对每个 `b : Acc♯ x`{.Agda} 证明 `acc f ≡ b`{.Agda}。
<!--ja-->
第一の場合、帰納法の仮定 `ihf`{.Agda} は、各前者 `y`{.Agda} の証拠 `f y r`{.Agda} が `y`{.Agda} のすべての証拠に等しいと述べる。ゴールは、すべての `b : Acc♯ x`{.Agda} について `acc f ≡ b`{.Agda} である。
<!--/-->

```agda
    accCase : {x : A} (f : (y : A) → y < x → Acc♯ y)
            → ((y : A) (r : y < x) (b : Acc♯ y) → f y r ≡ b) → (b : Acc♯ x) → acc f ≡ b
```

<!--en-->
The function `go`{.Agda} proves it by splitting on `b`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 对 `b`{.Agda} 分情形证明它。
<!--ja-->
関数 `go`{.Agda} は、`b`{.Agda} について場合分けしてこれを示す。
<!--/-->

```agda
    accCase {x} f ihf = go
      where
      go : (b : Acc♯ x) → acc f ≡ b
```

<!--en-->
If `b`{.Agda} is `acc g`{.Agda}, then `ihf`{.Agda} makes the two families of evidence for the predecessors equal pointwise, and `cong acc`{.Agda} concludes. If `b`{.Agda} is `glue P d k`{.Agda}, the constructor `sep`{.Agda} reduces the goal `acc f ≡ glue P d k`{.Agda} to the same equation under each proof `p`{.Agda}. There `go (k p)`{.Agda} gives `acc f ≡ k p`{.Agda}, and the inverse of the gluing law gives `k p ≡ glue P d k`{.Agda}.
<!--zh-->
若 `b`{.Agda} 是 `acc g`{.Agda}，则由 `ihf`{.Agda}，两族前驱证据逐点相等，再由 `cong acc`{.Agda} 得出结论。若 `b`{.Agda} 是 `glue P d k`{.Agda}，构造子 `sep`{.Agda} 把目标 `acc f ≡ glue P d k`{.Agda} 化为在每个证明 `p`{.Agda} 下的同一等式。此时 `go (k p)`{.Agda} 给出 `acc f ≡ k p`{.Agda}，粘合律的逆给出 `k p ≡ glue P d k`{.Agda}。
<!--ja-->
`b`{.Agda} が `acc g`{.Agda} なら、`ihf`{.Agda} により前者たちの証拠の二つの族は各点で等しく、`cong acc`{.Agda} で結論が出る。`b`{.Agda} が `glue P d k`{.Agda} なら、構成子 `sep`{.Agda} により、ゴール `acc f ≡ glue P d k`{.Agda} は各証明 `p`{.Agda} のもとでの同じ等式に帰着する。そこでは `go (k p)`{.Agda} が `acc f ≡ k p`{.Agda} を与え、貼り合わせ則の逆が `k p ≡ glue P d k`{.Agda} を与える。
<!--/-->

```agda
      go (acc g) = cong acc (funExt λ y → funExt λ r → ihf y r (g y r))
      go (glue P d k) = sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)
```

<!--en-->
For the path constructor `glue-β`{.Agda}, the goal is a dependent path over `glue-β P d k p`{.Agda} in the family of path types `acc f ≡ b`{.Agda}. These path types are propositions by `trunc`{.Agda}, so `isProp→PathP`{.Agda} gives the path from its two ends.
<!--zh-->
对路径构造子 `glue-β`{.Agda}，目标是路径类型族 `acc f ≡ b`{.Agda} 中位于 `glue-β P d k p`{.Agda} 之上的依值路径。由 `trunc`{.Agda}，这些路径类型都是命题，所以 `isProp→PathP`{.Agda} 由两个端点给出该路径。
<!--ja-->
パスの構成子 `glue-β`{.Agda} では、ゴールはパスの型の族 `acc f ≡ b`{.Agda} の中の、`glue-β P d k p`{.Agda} の上の依存パスである。`trunc`{.Agda} によりこれらのパスの型は命題なので、`isProp→PathP`{.Agda} が両端からそのパスを与える。
<!--/-->

```agda
      go (glue-β P d k p i) =
        isProp→PathP (λ i → trunc (acc f) (glue-β P d k p i))
          (sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)) (go (k p)) i
```

<!--en-->
The constructors `sep`{.Agda} and `trunc`{.Agda} are handled in the same way, from the recursive calls on their components.
<!--zh-->
构造子 `sep`{.Agda} 与 `trunc`{.Agda} 以同样的方式处理，利用对其分量的递归调用。
<!--ja-->
構成子 `sep`{.Agda} と `trunc`{.Agda} も、その成分に対する再帰呼び出しから同じ仕方で扱われる。
<!--/-->

```agda
      go (sep P d a b k i) = isProp→PathP (λ i → trunc (acc f) (sep P d a b k i)) (go a) (go b) i
      go (trunc a b p q i j) =
        isProp→SquareP (λ i j → trunc (acc f) (trunc a b p q i j))
          (λ _ → go a) (λ _ → go b) (cong go p) (cong go q) i j
```

<!--en-->
In the second case, the given evidence is `glue P d h`{.Agda}, and the induction hypothesis `ih`{.Agda} equates each `h p`{.Agda} with every `b`{.Agda}. The constructor `sep`{.Agda} reduces the goal `glue P d h ≡ b`{.Agda} to the same equation under each proof `p`{.Agda}, which is the gluing law `glue-β`{.Agda} followed by `ih p b`{.Agda}. Thus every piece of evidence equals every other, in both cases.
<!--zh-->
在第二种情形中，给定的证据是 `glue P d h`{.Agda}，而归纳假设 `ih`{.Agda} 说每个 `h p`{.Agda} 都等于每个 `b`{.Agda}。构造子 `sep`{.Agda} 把目标 `glue P d h ≡ b`{.Agda} 化为在每个证明 `p`{.Agda} 下的同一等式，这就是粘合律 `glue-β`{.Agda} 后接 `ih p b`{.Agda}。因此在两种情形中，任意两个证据都相等。
<!--ja-->
第二の場合、与えられた証拠は `glue P d h`{.Agda} であり、帰納法の仮定 `ih`{.Agda} は各 `h p`{.Agda} がすべての `b`{.Agda} に等しいと述べる。構成子 `sep`{.Agda} により、ゴール `glue P d h ≡ b`{.Agda} は各証明 `p`{.Agda} のもとでの同じ等式に帰着し、それは貼り合わせ則 `glue-β`{.Agda} に `ih p b`{.Agda} を続けたものである。したがって、どちらの場合も任意の二つの証拠は等しい。
<!--/-->

```agda
    glueCase : {x : A} (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Acc♯ x)
             → ((p : ⟨ P ⟩) (b : Acc♯ x) → h p ≡ b) → (b : Acc♯ x) → glue P d h ≡ b
    glueCase P d h ih b = sep P d (glue P d h) b λ p → glue-β P d h p ∙ ih p b
```

<!--en-->
## The recursion equation

On evidence built with `acc`{.Agda}, the recursion `rec`{.Agda} computes by `step`{.Agda} by definition. Arbitrary evidence may be glued, and is only equal to evidence of that form. To state the equation for every piece of evidence, we first extract the evidence for the predecessors from an arbitrary `a`{.Agda}.

**Construction** (`access`{.Agda}) For evidence `a`{.Agda} for `x`{.Agda} and `r : y < x`{.Agda}, define the evidence `access a y r`{.Agda} for `y`{.Agda} by recursion on `a`{.Agda}: on `acc f`{.Agda} it returns `f y r`{.Agda}, and on `glue`{.Agda} it glues the results.
<!--zh-->
## 递归方程

对由 `acc`{.Agda} 构造的证据，递归 `rec`{.Agda} 按定义由 `step`{.Agda} 计算。任意的证据可能是粘合而来的，只是等于这种形式的证据。为了对每个证据陈述这个方程，我们先从任意的 `a`{.Agda} 中取出前驱的证据。

**构造** (`access`{.Agda}) 给定 `x`{.Agda} 的证据 `a`{.Agda} 与 `r : y < x`{.Agda}，对 `a`{.Agda} 递归定义 `y`{.Agda} 的证据 `access a y r`{.Agda}：对 `acc f`{.Agda} 返回 `f y r`{.Agda}，对 `glue`{.Agda} 则粘合各个结果。
<!--ja-->
## 再帰の等式

`acc`{.Agda} で作られた証拠に対しては、再帰 `rec`{.Agda} は定義により `step`{.Agda} で計算する。任意の証拠は貼り合わされたものでありうるので、そのような形の証拠に等しいだけである。すべての証拠についてこの等式を述べるために、まず任意の `a`{.Agda} から前者たちの証拠を取り出す。

**構成** (`access`{.Agda}) `x`{.Agda} の証拠 `a`{.Agda} と `r : y < x`{.Agda} に対し、`y`{.Agda} の証拠 `access a y r`{.Agda} を `a`{.Agda} についての再帰で定める。`acc f`{.Agda} では `f y r`{.Agda} を返し、`glue`{.Agda} では結果を貼り合わせる。
<!--/-->

```agda
  access : {x : A} → Acc♯ x → (y : A) → y < x → Acc♯ y
  access (acc f) y r = f y r
  access (glue P d h) y r = glue P d (λ p → access (h p) y r)
```

<!--en-->
Each path constructor is sent to the same path constructor at `y`{.Agda}, applied to the results of `access`{.Agda} on its components, so that `access`{.Agda} commutes with the gluing structure.
<!--zh-->
每个路径构造子都被送到 `y`{.Agda} 处的同一路径构造子，作用于 `access`{.Agda} 在其各分量上的结果，从而 `access`{.Agda} 与粘合结构交换。
<!--ja-->
各パスの構成子は、`y`{.Agda} での同じパスの構成子へ送られ、その成分に対する `access`{.Agda} の結果に適用される。こうして `access`{.Agda} は貼り合わせの構造と可換になる。
<!--/-->

```agda
  access (glue-β P d h p i) y r = glue-β P d (λ p → access (h p) y r) p i
  access (sep P d a b k i) y r = sep P d (access a y r) (access b y r) (λ p j → access (k p j) y r) i
  access (trunc a b p q i j) y r =
    trunc (access a y r) (access b y r) (λ k → access (p k) y r) (λ k → access (q k) y r) i j
```

<!--en-->
The module below takes the hypotheses of `rec`{.Agda} again.
<!--zh-->
下面的模块再次取 `rec`{.Agda} 的假设。
<!--ja-->
次のモジュールは、`rec`{.Agda} の仮定をあらためてとる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module RecLaw {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
                (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`rec-eq`{.Agda}) For evidence `a`{.Agda} for `x`{.Agda}, the value `rec a`{.Agda} equals `step`{.Agda} applied to the values of `rec`{.Agda} at `access a y r`{.Agda}. Here `rec`{.Agda} is the recursion of `Rec`{.Agda} at the same hypotheses. Since `Acc♯ x`{.Agda} is a proposition, `a`{.Agda} equals `acc (access a)`{.Agda}, on which `rec`{.Agda} computes by `step`{.Agda} by definition.
<!--zh-->
**引理** (`rec-eq`{.Agda}) 给定 `x`{.Agda} 的证据 `a`{.Agda}，值 `rec a`{.Agda} 等于把 `step`{.Agda} 作用于 `rec`{.Agda} 在 `access a y r`{.Agda} 上的值。这里 `rec`{.Agda} 是 `Rec`{.Agda} 在同样假设下的递归。由于 `Acc♯ x`{.Agda} 是命题，`a`{.Agda} 等于 `acc (access a)`{.Agda}，而 `rec`{.Agda} 在后者上按定义由 `step`{.Agda} 计算。
<!--ja-->
**補題** (`rec-eq`{.Agda}) `x`{.Agda} の証拠 `a`{.Agda} に対し、値 `rec a`{.Agda} は、`access a y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用したものに等しい。ここで `rec`{.Agda} は、同じ仮定のもとでの `Rec`{.Agda} の再帰である。`Acc♯ x`{.Agda} は命題なので `a`{.Agda} は `acc (access a)`{.Agda} に等しく、`rec`{.Agda} はこの証拠の上で定義により `step`{.Agda} で計算する。
<!--/-->

```agda
    open Rec setY sY step using ( rec )

    rec-eq : {x : A} (a : Acc♯ x) → rec a ≡ step x (λ y r → rec (access a y r))
    rec-eq {x} a = cong rec (isPropAcc♯ a (acc (access a)))
```

</div>
</details>

<!--en-->
## Induction into null propositions

Recursion needs a target that is a sheaf and an h-set. Induction proves statements about elements, and a statement compatible with gluing is a null proposition: it holds as soon as it follows from an irrefutable hypothesis. Nullness is exactly what the constructor `glue`{.Agda} asks of the statement, so induction along a relation that is well-founded in the sheafified sense works for every family of null propositions.

**Theorem** (`induction`{.Agda}) For a proof `wf`{.Agda} of `WellFounded♯`{.Agda} and a family `Z`{.Agda} of propositions that are null for `ℓ₀`{.Agda}: if `Z x`{.Agda} follows from `Z y`{.Agda} for all predecessors `y`{.Agda} of `x`{.Agda}, then `Z x`{.Agda} holds for every `x`{.Agda}.
<!--zh-->
## 到零化命题的归纳

递归需要一个既是[层]{.term-ref #sheaf}又是 h-集合的目标。归纳证明关于元素的陈述，而与粘合相容的陈述就是零化命题：只要它能从某个不可反驳的假设推出，它就成立。构造子 `glue`{.Agda} 对陈述的要求恰好是零化性，所以沿层化意义下良基的关系所作的归纳适用于每一族零化命题。

**定理** (`induction`{.Agda}) 给定 `WellFounded♯`{.Agda} 的证明 `wf`{.Agda}，以及一族对 `ℓ₀`{.Agda} 零化的命题 `Z`{.Agda}：若 `Z x`{.Agda} 可由 `x`{.Agda} 的所有前驱 `y`{.Agda} 处的 `Z y`{.Agda} 推出，则 `Z x`{.Agda} 对每个 `x`{.Agda} 成立。
<!--ja-->
## 零化命題への帰納

再帰の行き先は、層であり h-集合でもなければならない。帰納法は元についての主張を証明する。貼り合わせと両立する主張とは零化命題、すなわち反論不能な仮定から導かれさえすれば成り立つ命題である。構成子 `glue`{.Agda} が主張に求めるのはちょうど零化性なので、層化した意味で整礎な関係に沿った帰納法は、零化命題のどの族にも使える。

**定理** (`induction`{.Agda}) `WellFounded♯`{.Agda} の証明 `wf`{.Agda} と、`ℓ₀`{.Agda} について零化である命題の族 `Z`{.Agda} に対し、`x`{.Agda} のすべての前者 `y`{.Agda} での `Z y`{.Agda} から `Z x`{.Agda} が導かれるなら、すべての `x`{.Agda} について `Z x`{.Agda} が成り立つ。
<!--/-->

```agda
  induction : (wf : WellFounded♯) (Z : A → hProp ℓz) → ((x : A) → isNull ℓ₀ (Z x))
            → ((x : A) → ((y : A) → y < x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : A) → ⟨ Z x ⟩
```

<!--en-->
**Proof** Let `x`{.Agda} be given, and eliminate the evidence `wf x`{.Agda} with `ElimProp.elim`{.Agda} into the family `⟨ Z x ⟩`{.Agda}, which does not depend on the evidence. In the `acc`{.Agda} case, the induction step `step`{.Agda} applies to the induction hypotheses `ih`{.Agda}. In the `glue`{.Agda} case, the nullness `nZ`{.Agda} of `Z x`{.Agda} applies at the irrefutable proposition `P`{.Agda} to the family `ih`{.Agda} of induction hypotheses.
<!--zh-->
**证明** 给定 `x`{.Agda}，用 `ElimProp.elim`{.Agda} 把证据 `wf x`{.Agda} 消去到不依赖证据的命题族 `⟨ Z x ⟩`{.Agda} 中。在 `acc`{.Agda} 情形，归纳步骤 `step`{.Agda} 作用于归纳假设 `ih`{.Agda}。在 `glue`{.Agda} 情形，`Z x`{.Agda} 的零化性 `nZ`{.Agda} 在不可反驳命题 `P`{.Agda} 处作用于归纳假设族 `ih`{.Agda}。
<!--ja-->
**証明** `x`{.Agda} が与えられたとし、証拠 `wf x`{.Agda} を `ElimProp.elim`{.Agda} で、証拠に依存しない族 `⟨ Z x ⟩`{.Agda} へ除去する。`acc`{.Agda} の場合は、帰納法の段階 `step`{.Agda} を帰納法の仮定 `ih`{.Agda} に適用する。`glue`{.Agda} の場合は、`Z x`{.Agda} の零化性 `nZ`{.Agda} を、反論不能な命題 `P`{.Agda} において帰納法の仮定の族 `ih`{.Agda} に適用する。
<!--/-->

```agda
  induction wf Z nZ step x = go (wf x)
    where
    go : {x : A} → Acc♯ x → ⟨ Z x ⟩
    go = ElimProp.elim {Z = λ {x} _ → ⟨ Z x ⟩} (λ {x} _ → ⟨ Z x ⟩isProp)
      (λ {x} f ih → step x ih) (λ {x} P d h ih → nZ x P d ih)
```

<!--en-->
**Lemma** (`nullAcc♯`{.Agda}) For every `x`{.Agda}, the proposition `Acc♯ x`{.Agda} is null: the constructor `glue`{.Agda} has exactly the type of the nullness condition. Thus accessibility itself can be the family `Z`{.Agda} of an induction.
<!--zh-->
**引理** (`nullAcc♯`{.Agda}) 对每个 `x`{.Agda}，命题 `Acc♯ x`{.Agda} 是零化命题：构造子 `glue`{.Agda} 的类型恰好就是零化性条件。因此可及性本身可以充当归纳中的族 `Z`{.Agda}。
<!--ja-->
**補題** (`nullAcc♯`{.Agda}) 各 `x`{.Agda} について、命題 `Acc♯ x`{.Agda} は零化命題である。構成子 `glue`{.Agda} の型がちょうど零化性の条件になっている。したがって到達可能性そのものが帰納法の族 `Z`{.Agda} になれる。
<!--/-->

```agda
  nullAcc♯ : (x : A) → isNull ℓ₀ (Acc♯ x , isPropAcc♯)
  nullAcc♯ x P d f = glue P d f
```

<!--en-->
## Ordinary accessibility

Every piece of ordinary accessibility evidence gives evidence in the sheafified sense. Applied at every element, this turns a relation that is well-founded in the ordinary sense into one that is well-founded in the sheafified sense. Inside the module below, `Acc.acc`{.Agda} is the constructor of the library and `acc`{.Agda} is ours.
<!--zh-->
## 普通的可及性

普通可及性的每个证据都给出层化意义下的证据。把这一点用于每个元素，就把在普通意义下良基的关系变成在层化意义下良基的关系。在下面的模块中，`Acc.acc`{.Agda} 是库中的构造子，`acc`{.Agda} 则是本章的构造子。
<!--ja-->
## 通常の到達可能性

通常の到達可能性の証拠は、どれも層化した意味での証拠を与える。これをすべての元に適用すれば、通常の意味で整礎な関係は層化した意味でも整礎になる。次のモジュールの中では、`Acc.acc`{.Agda} はライブラリの構成子であり、`acc`{.Agda} は本章の構成子である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`fromAcc`{.Agda}) For ordinary evidence `Acc _<_ x`{.Agda}, define evidence `Acc♯ x`{.Agda} by recursion: convert the evidence for the predecessors, and apply `acc`{.Agda} to the result.
<!--zh-->
**构造** (`fromAcc`{.Agda}) 给定普通的证据 `Acc _<_ x`{.Agda}，递归地定义证据 `Acc♯ x`{.Agda}：先转换前驱的证据，再把 `acc`{.Agda} 作用于结果。
<!--ja-->
**構成** (`fromAcc`{.Agda}) 通常の証拠 `Acc _<_ x`{.Agda} に対し、証拠 `Acc♯ x`{.Agda} を再帰で定める。前者たちの証拠を変換し、その結果に `acc`{.Agda} を適用する。
<!--/-->

```agda
    open import Cubical.Induction.WellFounded using ( Acc; acc )
    fromAcc : {x : A} → Acc _<_ x → Acc♯ x
    fromAcc (Acc.acc r) = acc (λ y s → fromAcc (r y s))
```

</div>
</details>

<!--en-->
## No infinite descent

An infinite descending sequence is a function `f : ℕ → A`{.Agda} with `f (suc n) < f n`{.Agda} for every `n`{.Agda}. The usual argument that a well-founded relation has none proves by induction that no element occurs in such a sequence. For an element `x`{.Agda}, that statement gives a refutation of `f n ≡ x`{.Agda} at every index `n`{.Agda}. A refutation is null, since a family of refutations indexed by the proofs of an irrefutable `P`{.Agda} refutes `P`{.Agda}, which is impossible. A dependent function into null propositions is null as well, so the induction principle above applies.

**Theorem** (`no-descent`{.Agda}) If `_<_`{.Agda} is well-founded in the sheafified sense, then no sequence `f : ℕ → A`{.Agda} has `f (suc n) < f n`{.Agda} for every `n`{.Agda}: such a sequence yields an element of the empty type `⊥₀`{.Agda}.
<!--zh-->
## 无穷下降不存在

无穷下降序列是一个函数 `f : ℕ → A`{.Agda}，对每个 `n`{.Agda} 都有 `f (suc n) < f n`{.Agda}。要说明良基关系没有这种序列，通常的论证是用归纳证明任何元素都不出现在这样的序列中。对元素 `x`{.Agda}，这个陈述在每个索引 `n`{.Agda} 处给出 `f n ≡ x`{.Agda} 的一个反驳。反驳是零化命题，因为以不可反驳的 `P`{.Agda} 的证明为索引的一族反驳会反驳 `P`{.Agda}，而这是不可能的。取值于零化命题的依值函数也是零化命题，所以上面的归纳原理适用。

**定理** (`no-descent`{.Agda}) 若 `_<_`{.Agda} 在层化意义下良基，则没有序列 `f : ℕ → A`{.Agda} 能对每个 `n`{.Agda} 都满足 `f (suc n) < f n`{.Agda}：这样的序列会给出空类型 `⊥₀`{.Agda} 的元素。
<!--ja-->
## 無限降下の不在

無限降下列とは、すべての `n`{.Agda} について `f (suc n) < f n`{.Agda} を満たす関数 `f : ℕ → A`{.Agda} である。整礎な関係がそのような列をもたないというふつうの議論は、どの元もそのような列に現れないことを帰納法で示す。元 `x`{.Agda} について、この主張は各添字 `n`{.Agda} で `f n ≡ x`{.Agda} の反駁を与える。反駁は零化命題である。反論不能な `P`{.Agda} の証明で添字づけられた反駁の族は `P`{.Agda} を反駁するが、それは不可能だからである。零化命題に値をとる依存関数も零化命題なので、上の帰納法の原理が使える。

**定理** (`no-descent`{.Agda}) `_<_`{.Agda} が層化した意味で整礎なら、すべての `n`{.Agda} について `f (suc n) < f n`{.Agda} を満たす列 `f : ℕ → A`{.Agda} は存在しない。そのような列からは空の型 `⊥₀`{.Agda} の元が得られる。
<!--/-->

```agda
  no-descent : WellFounded♯ → (f : ℕ → A) → ((n : ℕ) → f (suc n) < f n) → ⊥₀
```

<!--en-->
**Proof** Let `wf`{.Agda}, a sequence `f`{.Agda} and a proof `desc`{.Agda} of its descent be given. Let `Avoid x`{.Agda} be the proposition that every index `n`{.Agda} gives a refutation of `f n ≡ x`{.Agda}. Induction proves `Avoid x`{.Agda} for every `x`{.Agda}. Applied at `f zero`{.Agda} to the index `zero`{.Agda} and the path `refl`{.Agda}, it gives the element of `⊥₀`{.Agda}.
<!--zh-->
**证明** 给定 `wf`{.Agda}、序列 `f`{.Agda} 及其下降性的证明 `desc`{.Agda}。令 `Avoid x`{.Agda} 为这样的命题：每个索引 `n`{.Agda} 都给出 `f n ≡ x`{.Agda} 的一个反驳。归纳对每个 `x`{.Agda} 证明 `Avoid x`{.Agda}。在 `f zero`{.Agda} 处把它作用于索引 `zero`{.Agda} 与路径 `refl`{.Agda}，就得到 `⊥₀`{.Agda} 的元素。
<!--ja-->
**証明** `wf`{.Agda}、列 `f`{.Agda}、その降下の証明 `desc`{.Agda} が与えられたとする。`Avoid x`{.Agda} を、各添字 `n`{.Agda} が `f n ≡ x`{.Agda} の反駁を与えるという命題とする。帰納法により、すべての `x`{.Agda} について `Avoid x`{.Agda} が示される。それを `f zero`{.Agda} で、添字 `zero`{.Agda} とパス `refl`{.Agda} に適用すれば `⊥₀`{.Agda} の元が得られる。
<!--/-->

```agda
  no-descent wf f desc = induction wf Avoid nullAvoid step (f zero) zero refl
    where
    Avoid : A → hProp ℓa
    Avoid x = ((n : ℕ) → f n ≡ x → ⊥₀) , isPropΠ2 λ _ _ → isProp⊥
```

<!--en-->
The proposition `Avoid x`{.Agda} is null, by the argument above. Let an irrefutable `P`{.Agda} with irrefutability proof `d`{.Agda}, a family `g`{.Agda} of proofs of `Avoid x`{.Agda} over the proofs of `P`{.Agda}, an index `n`{.Agda} and `e : f n ≡ x`{.Agda} be given. The function sending `p`{.Agda} to `g p n e`{.Agda} refutes `P`{.Agda}, and `d`{.Agda} turns that refutation into an element of `⊥₀`{.Agda}.
<!--zh-->
由上面的论证，命题 `Avoid x`{.Agda} 是零化命题。给定不可反驳的 `P`{.Agda} 及其不可反驳性证明 `d`{.Agda}、以 `P`{.Agda} 的证明为索引的一族 `Avoid x`{.Agda} 的证明 `g`{.Agda}、索引 `n`{.Agda} 以及 `e : f n ≡ x`{.Agda}。把 `p`{.Agda} 送到 `g p n e`{.Agda} 的函数反驳了 `P`{.Agda}，而 `d`{.Agda} 把这个反驳变成 `⊥₀`{.Agda} 的元素。
<!--ja-->
上の議論により、命題 `Avoid x`{.Agda} は零化命題である。反論不能な `P`{.Agda} とその反論不能性の証明 `d`{.Agda}、`P`{.Agda} の証明で添字づけられた `Avoid x`{.Agda} の証明の族 `g`{.Agda}、添字 `n`{.Agda}、`e : f n ≡ x`{.Agda} が与えられたとする。`p`{.Agda} を `g p n e`{.Agda} へ送る関数は `P`{.Agda} を反駁し、`d`{.Agda} がその反駁を `⊥₀`{.Agda} の元に変える。
<!--/-->

```agda
    nullAvoid : (x : A) → isNull ℓ₀ (Avoid x)
    nullAvoid x P d g n e = ⊥₀-rec (d λ p → g p n e)
```

<!--en-->
For the induction step, the hypothesis `ih`{.Agda} says that `Avoid`{.Agda} holds at every predecessor of `x`{.Agda}. Let an index `n`{.Agda} and `e : f n ≡ x`{.Agda} be given. Transporting the descent `desc n : f (suc n) < f n`{.Agda} along `e`{.Agda} shows that `f (suc n)`{.Agda} is a predecessor of `x`{.Agda}. Then `ih`{.Agda} at `f (suc n)`{.Agda}, applied to the index `suc n`{.Agda} and `refl`{.Agda}, gives the element of `⊥₀`{.Agda}.
<!--zh-->
对于归纳步骤，假设 `ih`{.Agda} 说 `Avoid`{.Agda} 在 `x`{.Agda} 的每个前驱处成立。给定索引 `n`{.Agda} 与 `e : f n ≡ x`{.Agda}。沿 `e`{.Agda} 传送下降性 `desc n : f (suc n) < f n`{.Agda}，可知 `f (suc n)`{.Agda} 是 `x`{.Agda} 的前驱。于是 `ih`{.Agda} 在 `f (suc n)`{.Agda} 处作用于索引 `suc n`{.Agda} 与 `refl`{.Agda}，给出 `⊥₀`{.Agda} 的元素。
<!--ja-->
帰納法の段階では、仮定 `ih`{.Agda} は `x`{.Agda} のすべての前者で `Avoid`{.Agda} が成り立つと述べる。添字 `n`{.Agda} と `e : f n ≡ x`{.Agda} が与えられたとする。降下 `desc n : f (suc n) < f n`{.Agda} を `e`{.Agda} に沿って移すと、`f (suc n)`{.Agda} が `x`{.Agda} の前者であることがわかる。そこで `f (suc n)`{.Agda} での `ih`{.Agda} を添字 `suc n`{.Agda} と `refl`{.Agda} に適用すれば、`⊥₀`{.Agda} の元が得られる。
<!--/-->

```agda
    step : (x : A) → ((y : A) → y < x → ⟨ Avoid y ⟩) → ⟨ Avoid x ⟩
    step x ih n e = ih (f (suc n)) (subst (f (suc n) <_) e (desc n)) (suc n) refl
```

</div>
</details>

<!--en-->
## Recap

Accessibility that glues is the higher inductive type `Acc♯`{.Agda}: besides the constructor `acc`{.Agda} of ordinary accessibility, it glues evidence along irrefutable propositions (`glue`{.Agda}, `glue-β`{.Agda}, `sep`{.Agda}) and is an h-set (`trunc`{.Agda}). `WellFounded♯`{.Agda} asks for it at every element. Functions out of it are defined by recursion into families of sheaves that are h-sets (`rec`{.Agda}), and statements about it are proved by elimination into propositions (`elim`{.Agda}). It is a proposition (`isPropAcc♯`{.Agda}), and recursion satisfies its equation on arbitrary evidence (`access`{.Agda}, `rec-eq`{.Agda}). Induction holds into null propositions (`induction`{.Agda}), and accessibility is itself null (`nullAcc♯`{.Agda}). Ordinary accessibility maps into it (`fromAcc`{.Agda}), and a relation that is well-founded in its sense has no infinite descent (`no-descent`{.Agda}). Ordinary accessibility supports recursion into every type family, but has no constructor that combines evidence given under an irrefutable hypothesis. The sheafified notion has one, and in return its recursion and induction reach only sheaves that are h-sets and null propositions. Thus accessibility can glue along irrefutable propositions without ceasing to be a proposition, and the well-foundedness built from it keeps recursion, induction and the exclusion of infinite descent.

The next chapter treats the written claims of set theory themselves as mathematical objects.
<!--zh-->
## 小结

会粘合的可及性是高阶归纳类型 `Acc♯`{.Agda}：除了普通可及性的构造子 `acc`{.Agda}，它还沿不可反驳命题粘合证据 (`glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda})，并且是 h-集合 (`trunc`{.Agda})。`WellFounded♯`{.Agda} 要求每个元素都有它。从它出发的函数由到一族本身为 h-集合的[层]{.term-ref #sheaf}的递归定义 (`rec`{.Agda})，关于它的陈述由到命题的消去证明 (`elim`{.Agda})。它是命题 (`isPropAcc♯`{.Agda})，递归在任意证据上满足递归方程 (`access`{.Agda}、`rec-eq`{.Agda})。到零化命题的归纳成立 (`induction`{.Agda})，可及性本身也是零化命题 (`nullAcc♯`{.Agda})。普通的可及性可以映入它 (`fromAcc`{.Agda})，在它的意义下良基的关系没有无穷下降 (`no-descent`{.Agda})。普通的可及性支持到任意类型族的递归，却没有把在不可反驳假设下给出的证据合起来的构造子；层化的可及性有这样的构造子，代价是递归与归纳只能以本身为 h-集合的[层]{.term-ref #sheaf}和零化命题为目标。因此，可及性可以沿不可反驳命题粘合而不失为命题，由它得到的良基性保留了递归、归纳以及对无穷下降的排除。

下一章把集合论的书面陈述本身当作数学对象来研究。
<!--ja-->
## まとめ

貼り合わされる到達可能性は高階帰納型 `Acc♯`{.Agda} である。通常の到達可能性の構成子 `acc`{.Agda} に加えて、反論不能な命題に沿って証拠を貼り合わせ (`glue`{.Agda}、`glue-β`{.Agda}、`sep`{.Agda})、h-集合でもある (`trunc`{.Agda})。`WellFounded♯`{.Agda} はそれをすべての元で要求する。そこからの関数は h-集合である層の族への再帰で定義され (`rec`{.Agda})、それについての主張は命題への除去で証明される (`elim`{.Agda})。それは命題であり (`isPropAcc♯`{.Agda})、再帰は任意の証拠の上で再帰の等式を満たす (`access`{.Agda}、`rec-eq`{.Agda})。零化命題への帰納が成り立ち (`induction`{.Agda})、到達可能性そのものも零化命題である (`nullAcc♯`{.Agda})。通常の到達可能性はそこへ写り (`fromAcc`{.Agda})、その意味で整礎な関係には無限降下がない (`no-descent`{.Agda})。通常の到達可能性は任意の型の族への再帰を支えるが、反論不能な仮定のもとで与えられた証拠をまとめる構成子をもたない。層化された到達可能性はそれをもち、その代わり再帰と帰納の行き先は h-集合である層と零化命題に限られる。したがって、到達可能性は命題のまま反論不能な命題に沿って貼り合わせられ、それから得られる整礎性は、再帰、帰納、無限降下の排除を保つ。

次の章は、集合論の書かれた主張そのものを数学的対象として扱う。
<!--/-->
