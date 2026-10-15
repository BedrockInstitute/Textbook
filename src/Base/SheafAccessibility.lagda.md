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
[Accessibility]{.term-intro #accessibility} is the standard route to well-foundedness: an element is accessible when every element below it is, and induction over accessibility needs no minimal elements. When elements can also be produced by gluing along an [irrefutable proposition]{.term-ref #irrefutable-proposition}, accessibility evidence has to be glued as well. This chapter defines an accessibility whose evidence glues, the [sheafified accessibility]{.term-intro #sheafified-accessibility}, and derives the tools that well-foundedness is used for. We define `Acc♯`{.Agda} and `WellFounded♯`{.Agda}, construct recursion into [sheaf]{.term-ref #sheaf}-valued families, prove induction into [null propositions]{.term-ref #null-proposition}, and show that such a well-founded relation admits no infinite descent. Three questions guide the chapter:

- Can accessibility evidence glue along irrefutable propositions and still be a proposition?
- Which recursion and induction principles does it support?
- Does this well-foundedness still exclude infinite descending sequences?

The irrefutable propositions range over a fixed level `ℓ₀`{.Agda}, and no resizing assumption is needed.
<!--zh-->
[可及性]{.term-intro #accessibility}是通向良基性的标准途径：当一个元素之下的每个元素都可及时，它就是可及的，对可及性的归纳不需要极小元。当元素还可以通过沿[不可反驳命题]{.term-ref #irrefutable-proposition}粘合而产生时，可及性的证据也必须能够粘合。本章定义证据可粘合的可及性，即[层化可及性]{.term-intro #sheafified-accessibility}，并推出良基性通常用到的工具。我们定义 `Acc♯`{.Agda} 与 `WellFounded♯`{.Agda}，构造到[层]{.term-ref #sheaf}族的递归，证明到[零化命题]{.term-ref #null-proposition}的归纳，并证明这种良基关系不允许无穷下降。贯穿本章的有三个问题：

- 可及性的证据能否沿不可反驳命题粘合而仍是命题？
- 它支持哪些递归与归纳原理？
- 这种良基性是否仍然排除无穷下降序列？

不可反驳命题取在一个固定等级 `ℓ₀`{.Agda} 上，不需要任何降级假设。
<!--ja-->
[到達可能性]{.term-intro #accessibility}は整礎性へ至る標準的な道筋である。元は、それより下のすべての元が到達可能であるとき到達可能であり、到達可能性に関する帰納法は極小元を必要としない。元が[反論不能な命題]{.term-ref #irrefutable-proposition}に沿った貼り合わせによっても作られるなら、到達可能性の証拠も貼り合わせられなければならない。本章は証拠が貼り合わされる到達可能性、すなわち[層化された到達可能性]{.term-intro #sheafified-accessibility}を定義し、整礎性が通常用いられる道具を導く。`Acc♯`{.Agda} と `WellFounded♯`{.Agda} を定義し、[層]{.term-ref #sheaf}の族への再帰を構成し、[零化命題]{.term-ref #null-proposition}への帰納を証明し、この種の整礎関係が無限降下を許さないことを示す。本章を導く問いは三つである。

- 到達可能性の証拠は、反論不能な命題に沿って貼り合わせられ、しかも命題のままでいられるか。
- どのような再帰と帰納の原理を支えるか。
- この整礎性は、無限に降下する列を依然として排除するか。

反論不能な命題は固定したレベル `ℓ₀`{.Agda} でとり、リサイズの仮定は要らない。
<!--/-->

```agda
private variable ℓa ℓr ℓy ℓz : Level

open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
```

<!--en-->
## Accessibility that glues

Accessibility is a predicate on the elements of a type `A`{.Agda} with a relation `_<_`{.Agda}. Here it also carries the structure of a sheaf, so that the evidence for one element can be assembled from evidence that is available only under an irrefutable hypothesis. The module below fixes `A`{.Agda}, the relation, and the level `ℓ₀`{.Agda} of the irrefutable propositions along which evidence is glued.
<!--zh-->
## 会粘合的可及性

可及性是类型 `A`{.Agda} 的元素在关系 `_<_`{.Agda} 下的谓词。这里它还带有[层]{.term-ref #sheaf}的结构，使一个元素的证据可以由只在某个不可反驳的假设下才有的证据粘合而成。下面的模块固定 `A`{.Agda}、关系，以及证据沿之粘合的不可反驳命题所在的等级 `ℓ₀`{.Agda}。
<!--ja-->
## 貼り合わされる到達可能性

到達可能性は、関係 `_<_`{.Agda} をもつ型 `A`{.Agda} の元についての述語である。ここではそれが層の構造も備え、一つの元の証拠を、反論不能な仮定のもとでしか得られない証拠から組み立てられるようにする。次のモジュールは、`A`{.Agda}、関係、および証拠を貼り合わせる反論不能な命題のレベル `ℓ₀`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sheafified {A : Type ℓa} (_<_ : A → A → Type ℓr) (ℓ₀ : Level) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Acc♯`{.Agda}) The type `Acc♯ x`{.Agda} of accessibility evidence for `x`{.Agda} is a [higher inductive type]{.term-ref #higher-inductive-type} with five constructors. The first two produce evidence.

- `acc`{.Agda} is the usual constructor: evidence for every `y`{.Agda} below `x`{.Agda} gives evidence for `x`{.Agda}.
- `glue`{.Agda} takes an irrefutable `P : hProp ℓ₀`{.Agda} and a family of evidence for `x`{.Agda} indexed by the proofs of `P`{.Agda}, and returns one piece of evidence.

Because `glue`{.Agda} quantifies over `hProp ℓ₀`{.Agda}, the type lives one level above `ℓ₀`{.Agda}.
<!--zh-->
**定义** (`Acc♯`{.Agda}) 关于 `x`{.Agda} 的可及性证据的类型 `Acc♯ x`{.Agda} 是一个有五个构造子的[高阶归纳类型]{.term-ref #higher-inductive-type}。前两个构造子产生证据。

- `acc`{.Agda} 是通常的构造子：`x`{.Agda} 之下每个 `y`{.Agda} 的证据给出 `x`{.Agda} 的证据。
- `glue`{.Agda} 取一个不可反驳的 `P : hProp ℓ₀`{.Agda}，以及一族以 `P`{.Agda} 的证明为指标的 `x`{.Agda} 的证据，返回一个证据。

由于 `glue`{.Agda} 对 `hProp ℓ₀`{.Agda} 量化，这个类型位于 `ℓ₀`{.Agda} 之上一级。
<!--ja-->
**定義** (`Acc♯`{.Agda}) `x`{.Agda} についての到達可能性の証拠の型 `Acc♯ x`{.Agda} は、五つの構成子をもつ[高階帰納型]{.term-ref #higher-inductive-type}である。最初の二つは証拠を作る。

- `acc`{.Agda} は通常の構成子である。`x`{.Agda} より下のすべての `y`{.Agda} の証拠から `x`{.Agda} の証拠が得られる。
- `glue`{.Agda} は、反論不能な `P : hProp ℓ₀`{.Agda} と、`P`{.Agda} の証明で添字づけられた `x`{.Agda} の証拠の族を取り、一つの証拠を返す。

`glue`{.Agda} が `hProp ℓ₀`{.Agda} 上で量化するので、この型は `ℓ₀`{.Agda} より一つ上のレベルにある。
<!--/-->

```agda
  data Acc♯ : A → Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀)) where
    acc    : {x : A} → ((y : A) → y < x → Acc♯ y) → Acc♯ x
    glue   : {x : A} (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → Acc♯ x) → Acc♯ x
```

<!--en-->
The last three constructors produce paths rather than evidence.

- `glue-β`{.Agda} says that the glued evidence agrees with the family at every proof `p`{.Agda}.
- `sep`{.Agda} says that two pieces of evidence that are equal under an irrefutable hypothesis are equal.
- `trunc`{.Agda} makes `Acc♯ x`{.Agda} a set, so that a function out of it into a set is determined by its values on the other constructors.

With `glue`{.Agda}, the first two of them give `Acc♯ x`{.Agda} the gluing operation of a sheaf together with its two laws.
<!--zh-->
后三个构造子产生的是路径，而不是证据。

- `glue-β`{.Agda} 说粘合所得的证据在每个证明 `p`{.Agda} 处与该族一致。
- `sep`{.Agda} 说在不可反驳的假设下相等的两个证据相等。
- `trunc`{.Agda} 使 `Acc♯ x`{.Agda} 成为集合，于是从它到集合的函数由它在其余构造子上的取值决定。

连同 `glue`{.Agda}，其中前两个赋予 `Acc♯ x`{.Agda} [层]{.term-ref #sheaf}的粘合运算及其两条规律。
<!--ja-->
最後の三つの構成子は、証拠ではなくパスを作る。

- `glue-β`{.Agda} は、貼り合わせた証拠が各証明 `p`{.Agda} で族と一致することを述べる。
- `sep`{.Agda} は、反論不能な仮定のもとで等しい二つの証拠は等しいことを述べる。
- `trunc`{.Agda} は `Acc♯ x`{.Agda} を集合にする。これにより、そこから集合への関数は、残りの構成子での値で定まる。

`glue`{.Agda} とともに、そのうち最初の二つが `Acc♯ x`{.Agda} に層の貼り合わせの演算とその二つの法則を与える。
<!--/-->

```agda
    glue-β : {x : A} (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Acc♯ x) (p : ⟨ P ⟩)
           → glue P d h ≡ h p
    sep    : {x : A} (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : Acc♯ x) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    trunc  : {x : A} → isSet (Acc♯ x)
```

<!--en-->
**Definition** (`WellFounded♯`{.Agda}) The relation is well-founded in this sense when every element has accessibility evidence.
<!--zh-->
**定义** (`WellFounded♯`{.Agda}) 当每个元素都有可及性证据时，关系在这个意义下是良基的。
<!--ja-->
**定義** (`WellFounded♯`{.Agda}) すべての元が到達可能性の証拠をもつとき、関係はこの意味で整礎である。
<!--/-->

```agda
  WellFounded♯ : Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  WellFounded♯ = (x : A) → Acc♯ x
```

<!--en-->
## Recursion and elimination

Recursion defines a function on `Acc♯ x`{.Agda} by saying what it does at each constructor. The target must be able to receive the gluing constructors, so it is a family of sheaves, and it must be a family of sets for `trunc`{.Agda}. The module below fixes such a family `Y`{.Agda} over `A`{.Agda}, with the recursion step `step`{.Agda} that computes a value at `x`{.Agda} from the values at all `y`{.Agda} below it.
<!--zh-->
## 递归与消去

递归通过说明一个函数在每个构造子处做什么，来定义 `Acc♯ x`{.Agda} 上的函数。目标必须能接收粘合构造子，所以它是一族[层]{.term-ref #sheaf}；为了处理 `trunc`{.Agda}，它还必须是一族集合。下面的模块固定 `A`{.Agda} 上这样的一族 `Y`{.Agda}，以及递归步骤 `step`{.Agda}，后者由 `x`{.Agda} 之下所有 `y`{.Agda} 处的值算出 `x`{.Agda} 处的值。
<!--ja-->
## 再帰と除去

再帰は、各構成子で何をするかを述べることで `Acc♯ x`{.Agda} 上の関数を定義する。行き先は貼り合わせの構成子を受け取れなければならないので層の族であり、`trunc`{.Agda} のために集合の族でなければならない。次のモジュールは、`A`{.Agda} 上のそのような族 `Y`{.Agda} と、`x`{.Agda} より下のすべての `y`{.Agda} での値から `x`{.Agda} での値を計算する再帰の段階 `step`{.Agda} を固定する。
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
**Construction** (`rec`{.Agda}) The function `rec`{.Agda} sends evidence for `x`{.Agda} to a value in `Y x`{.Agda}.
<!--zh-->
**构造** (`rec`{.Agda}) 函数 `rec`{.Agda} 把 `x`{.Agda} 的证据送到 `Y x`{.Agda} 中的一个值。
<!--ja-->
**構成** (`rec`{.Agda}) 関数 `rec`{.Agda} は、`x`{.Agda} の証拠を `Y x`{.Agda} の値へ送る。
<!--/-->

```agda
    rec : {x : A} → Acc♯ x → Y x
```

<!--en-->
**Proof** On `acc f`{.Agda}, apply `step`{.Agda} to the values of `rec`{.Agda} on the [predecessors]{.term-intro #predecessor}' evidence `f y r`{.Agda}. On `glue P d h`{.Agda}, glue the values `rec (h p)`{.Agda} in the sheaf `Y x`{.Agda} with `glueSheaf`{.Agda}.
<!--zh-->
**证明** 对 `acc f`{.Agda}，把 `step`{.Agda} 作用于 `rec`{.Agda} 在[前驱]{.term-intro #predecessor}证据 `f y r`{.Agda} 上的值。对 `glue P d h`{.Agda}，用 `glueSheaf`{.Agda} 在[层]{.term-ref #sheaf} `Y x`{.Agda} 中粘合各个值 `rec (h p)`{.Agda}。
<!--ja-->
**証明** `acc f`{.Agda} では、各[前者]{.term-intro #predecessor} `y`{.Agda} についての証拠 `f y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用する。`glue P d h`{.Agda} では、層 `Y x`{.Agda} の中で値 `rec (h p)`{.Agda} を `glueSheaf`{.Agda} によって貼り合わせる。
<!--/-->

```agda
    rec {x} (acc f) = step x (λ y r → rec (f y r))
    rec {x} (glue P d h) = glueSheaf (sY x) P d (λ p → rec (h p))
```

<!--en-->
The three path constructors remain. The law `glue-β`{.Agda} goes to `glueSheaf-β`{.Agda}, the constructor `sep`{.Agda} goes to `sepSheaf`{.Agda}, and `trunc`{.Agda} goes to the fact that `Y x`{.Agda} is a set, which fills the square between two paths.
<!--zh-->
还剩三个路径构造子。规律 `glue-β`{.Agda} 对应 `glueSheaf-β`{.Agda}，构造子 `sep`{.Agda} 对应 `sepSheaf`{.Agda}，`trunc`{.Agda} 对应 `Y x`{.Agda} 是集合这一事实，它填满两条路径之间的方块。
<!--ja-->
残るのは三つのパスの構成子である。法則 `glue-β`{.Agda} は `glueSheaf-β`{.Agda} に、構成子 `sep`{.Agda} は `sepSheaf`{.Agda} に、`trunc`{.Agda} は `Y x`{.Agda} が集合であるという事実に対応し、この事実が二つのパスの間の正方形を埋める。
<!--/-->

```agda
    rec {x} (glue-β P d h p i) = glueSheaf-β (sY x) P d (λ p → rec (h p)) p i
    rec {x} (sep P d a b k i) = sepSheaf (sY x) P d (rec a) (rec b) (λ p j → rec (k p j)) i
    rec {x} (trunc a b p q i j) = setY x (rec a) (rec b) (cong rec p) (cong rec q) i j
```

</div>
</details>

<!--en-->
Induction is recursion into propositions, with the target depending on the evidence. The module below fixes a family `Z`{.Agda} of propositions over the evidence, and the two hypotheses that matter. The step `acc*`{.Agda} proves `Z (acc f)`{.Agda} from `Z`{.Agda} at all predecessors, and `glue*`{.Agda} proves `Z (glue P d h)`{.Agda} from `Z (h p)`{.Agda} for every proof `p`{.Agda}. The path constructors need no hypothesis, because paths in a family of propositions are unique.
<!--zh-->
归纳是目标依赖于证据的、到命题的递归。下面的模块固定证据上的一族命题 `Z`{.Agda}，以及两条起作用的假设。步骤 `acc*`{.Agda} 由 `Z`{.Agda} 在所有前驱处成立证明 `Z (acc f)`{.Agda}，`glue*`{.Agda} 则由每个证明 `p`{.Agda} 处的 `Z (h p)`{.Agda} 证明 `Z (glue P d h)`{.Agda}。路径构造子不需要假设，因为命题族中的路径是唯一的。
<!--ja-->
帰納法は、行き先が証拠に依存する、命題への再帰である。次のモジュールは、証拠の上の命題の族 `Z`{.Agda} と、意味をもつ二つの仮定を固定する。段階 `acc*`{.Agda} はすべての前者で `Z`{.Agda} が成り立つことから `Z (acc f)`{.Agda} を示し、`glue*`{.Agda} は各証明 `p`{.Agda} での `Z (h p)`{.Agda} から `Z (glue P d h)`{.Agda} を示す。パスの構成子には仮定が要らない。命題の族の中のパスは一意だからである。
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
**Construction** (`elim`{.Agda}) The function `elim`{.Agda} proves `Z a`{.Agda} for every piece of evidence `a`{.Agda}.
<!--zh-->
**构造** (`elim`{.Agda}) 函数 `elim`{.Agda} 对每个证据 `a`{.Agda} 证明 `Z a`{.Agda}。
<!--ja-->
**構成** (`elim`{.Agda}) 関数 `elim`{.Agda} は、各証拠 `a`{.Agda} について `Z a`{.Agda} を示す。
<!--/-->

```agda
    elim : {x : A} (a : Acc♯ x) → Z a
```

<!--en-->
**Proof** For `acc f`{.Agda} and `glue P d h`{.Agda}, the hypotheses `acc*`{.Agda} and `glue*`{.Agda} apply to the recursive results.
<!--zh-->
**证明** 对 `acc f`{.Agda} 与 `glue P d h`{.Agda}，假设 `acc*`{.Agda} 与 `glue*`{.Agda} 作用于递归得到的结果。
<!--ja-->
**証明** `acc f`{.Agda} と `glue P d h`{.Agda} では、仮定 `acc*`{.Agda} と `glue*`{.Agda} を再帰の結果に適用する。
<!--/-->

```agda
    elim (acc f) = acc* f (λ y r → elim (f y r))
    elim (glue P d h) = glue* P d h (λ p → elim (h p))
```

<!--en-->
For the one-dimensional constructors `glue-β`{.Agda} and `sep`{.Agda}, the required dependent path lies over a path in the base, and `isProp→PathP`{.Agda} supplies it from the two endpoints, since each fibre is a proposition.
<!--zh-->
对一维构造子 `glue-β`{.Agda} 与 `sep`{.Agda}，所需的依赖路径位于底空间的一条路径之上，由于每个纤维都是命题，`isProp→PathP`{.Agda} 由两个端点给出它。
<!--ja-->
一次元の構成子 `glue-β`{.Agda} と `sep`{.Agda} では、必要な依存パスは底のパスの上にあり、各ファイバーが命題なので、`isProp→PathP`{.Agda} が両端点からそれを与える。
<!--/-->

```agda
    elim (glue-β P d h p i) =
      isProp→PathP (λ i → pZ (glue-β P d h p i)) (glue* P d h (λ p → elim (h p))) (elim (h p)) i
    elim (sep P d a b k i) = isProp→PathP (λ i → pZ (sep P d a b k i)) (elim a) (elim b) i
```

<!--en-->
The two-dimensional constructor `trunc`{.Agda} gives a square, and `isProp→SquareP`{.Agda} fills it in the same way from the four sides.
<!--zh-->
二维构造子 `trunc`{.Agda} 给出一个方块，`isProp→SquareP`{.Agda} 以同样的方式由四条边把它填满。
<!--ja-->
二次元の構成子 `trunc`{.Agda} は正方形を与え、`isProp→SquareP`{.Agda} が同じ仕方で四辺からそれを埋める。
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

Ordinary accessibility is a proposition, and so is the sheafified one. The constructor `sep`{.Agda} does the work: evidence given by gluing is determined by its pieces under an irrefutable hypothesis, and evidence given by `acc`{.Agda} is determined by the evidence for the predecessors. The proof eliminates into the statement that every other piece of evidence equals the given one.

**Lemma** (`isPropAcc♯`{.Agda}) For every `x`{.Agda}, the type `Acc♯ x`{.Agda} is a proposition.
<!--zh-->
## 可及性是命题

普通的可及性是命题，层化的可及性也是命题。构造子 `sep`{.Agda} 起关键作用：由粘合给出的证据由它在不可反驳的假设下的各部分决定，由 `acc`{.Agda} 给出的证据由前驱的证据决定。证明消去到这样的陈述：其他每个证据都等于给定的证据。

**引理** (`isPropAcc♯`{.Agda}) 对每个 `x`{.Agda}，类型 `Acc♯ x`{.Agda} 是命题。
<!--ja-->
## 到達可能性は命題である

通常の到達可能性は命題であり、層化した到達可能性もそうである。構成子 `sep`{.Agda} が要となる。貼り合わせで与えられた証拠は反論不能な仮定のもとでのその断片で定まり、`acc`{.Agda} で与えられた証拠は前者たちについての証拠で定まる。証明は、ほかのすべての証拠が与えられた証拠に等しいという主張へ除去することで行う。

**補題** (`isPropAcc♯`{.Agda}) 各 `x`{.Agda} について、型 `Acc♯ x`{.Agda} は命題である。
<!--/-->

```agda
  isPropAcc♯ : {x : A} → isProp (Acc♯ x)
```

<!--en-->
**Proof** Eliminate with `ElimProp.elim`{.Agda} into the family of statements that every `b : Acc♯ y`{.Agda} equals the given `a`{.Agda}. This family is propositional by `trunc`{.Agda}. Two cases remain, `accCase`{.Agda} for `acc f`{.Agda} and `glueCase`{.Agda} for `glue P d h`{.Agda}.
<!--zh-->
**证明** 用 `ElimProp.elim`{.Agda} 消去到这样的一族陈述：每个 `b : Acc♯ y`{.Agda} 都等于给定的 `a`{.Agda}。由于 `trunc`{.Agda}，这族陈述是命题族。还剩两种情形：`acc f`{.Agda} 的 `accCase`{.Agda}，以及 `glue P d h`{.Agda} 的 `glueCase`{.Agda}。
<!--ja-->
**証明** `ElimProp.elim`{.Agda} を用いて、すべての `b : Acc♯ y`{.Agda} が与えられた `a`{.Agda} に等しいという主張の族へ除去する。この族は `trunc`{.Agda} により命題的である。残るのは、`acc f`{.Agda} の場合 `accCase`{.Agda} と、`glue P d h`{.Agda} の場合 `glueCase`{.Agda} である。
<!--/-->

```agda
  isPropAcc♯ a = ElimProp.elim {Z = λ {y} a → (b : Acc♯ y) → a ≡ b}
    (λ a → isPropΠ λ b → trunc a b) accCase glueCase a
    where
```

<!--en-->
In the first case the induction hypothesis `ihf`{.Agda} says that the evidence `f y r`{.Agda} for each predecessor equals every piece of evidence for `y`{.Agda}. We must show that `acc f`{.Agda} equals every `b`{.Agda}.
<!--zh-->
在第一种情形中，归纳假设 `ihf`{.Agda} 说每个前驱的证据 `f y r`{.Agda} 等于 `y`{.Agda} 的每个证据。我们要证明 `acc f`{.Agda} 等于每个 `b`{.Agda}。
<!--ja-->
第一の場合、帰納法の仮定 `ihf`{.Agda} は、各前者 `y`{.Agda} についての証拠 `f y r`{.Agda} が `y`{.Agda} のすべての証拠に等しいと述べる。示すべきことは、`acc f`{.Agda} がすべての `b`{.Agda} に等しいことである。
<!--/-->

```agda
    accCase : {x : A} (f : (y : A) → y < x → Acc♯ y)
            → ((y : A) (r : y < x) (b : Acc♯ y) → f y r ≡ b) → (b : Acc♯ x) → acc f ≡ b
```

<!--en-->
The function `go`{.Agda} proves this by cases on `b`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 对 `b`{.Agda} 分情形来证明它。
<!--ja-->
関数 `go`{.Agda} は、`b`{.Agda} についての場合分けでこれを示す。
<!--/-->

```agda
    accCase {x} f ihf = go
      where
      go : (b : Acc♯ x) → acc f ≡ b
```

<!--en-->
If `b`{.Agda} is `acc g`{.Agda}, the two families of predecessor evidence are equal pointwise by `ihf`{.Agda}, and `cong acc`{.Agda} concludes. If `b`{.Agda} is `glue P d k`{.Agda}, separation applies: it suffices to show `acc f ≡ glue P d k`{.Agda} under each proof `p`{.Agda}, which is `go (k p)`{.Agda} followed by the inverse of the gluing law.
<!--zh-->
若 `b`{.Agda} 是 `acc g`{.Agda}，则由 `ihf`{.Agda}，两族前驱证据逐点相等，再由 `cong acc`{.Agda} 得出结论。若 `b`{.Agda} 是 `glue P d k`{.Agda}，则用分离性：只需在每个证明 `p`{.Agda} 下证明 `acc f ≡ glue P d k`{.Agda}，这就是 `go (k p)`{.Agda} 后接粘合律的逆。
<!--ja-->
`b`{.Agda} が `acc g`{.Agda} なら、前者についての証拠の二つの族は、`ihf`{.Agda} により各点で等しく、`cong acc`{.Agda} で結論が出る。`b`{.Agda} が `glue P d k`{.Agda} なら分離性を使う。各証明 `p`{.Agda} のもとで `acc f ≡ glue P d k`{.Agda} を示せばよく、それは `go (k p)`{.Agda} に貼り合わせ則の逆を続けたものである。
<!--/-->

```agda
      go (acc g) = cong acc (funExt λ y → funExt λ r → ihf y r (g y r))
      go (glue P d k) = sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)
```

<!--en-->
For the path constructor `glue-β`{.Agda} the goal is a dependent path in a family of equalities between elements of a set. That family is propositional, so `isProp→PathP`{.Agda} gives the path from its two ends.
<!--zh-->
对路径构造子 `glue-β`{.Agda}，目标是集合中元素之间的等式所成族里的依赖路径。这个族是命题族，所以 `isProp→PathP`{.Agda} 由两个端点给出该路径。
<!--ja-->
パスの構成子 `glue-β`{.Agda} では、ゴールは集合の元の間の等式の族の中の依存パスである。この族は命題的なので、`isProp→PathP`{.Agda} が両端からそのパスを与える。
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
In the second case the first piece of evidence is `glue P d h`{.Agda}, and `ih`{.Agda} equates each `h p`{.Agda} with every `b`{.Agda}. Separation reduces `glue P d h ≡ b`{.Agda} to the equation under each proof `p`{.Agda}, which is the gluing law `glue-β`{.Agda} followed by `ih p b`{.Agda}.
<!--zh-->
在第二种情形中，第一个证据是 `glue P d h`{.Agda}，而 `ih`{.Agda} 把每个 `h p`{.Agda} 与每个 `b`{.Agda} 等同起来。分离性把 `glue P d h ≡ b`{.Agda} 化为每个证明 `p`{.Agda} 下的等式，这就是粘合律 `glue-β`{.Agda} 后接 `ih p b`{.Agda}。
<!--ja-->
第二の場合、最初の証拠は `glue P d h`{.Agda} であり、`ih`{.Agda} は各 `h p`{.Agda} をすべての `b`{.Agda} と等しくする。分離性により `glue P d h ≡ b`{.Agda} は各証明 `p`{.Agda} のもとでの等式に帰着し、それは貼り合わせ則 `glue-β`{.Agda} に `ih p b`{.Agda} を続けたものである。
<!--/-->

```agda
    glueCase : {x : A} (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → Acc♯ x)
             → ((p : ⟨ P ⟩) (b : Acc♯ x) → h p ≡ b) → (b : Acc♯ x) → glue P d h ≡ b
    glueCase P d h ih b = sep P d (glue P d h) b λ p → glue-β P d h p ∙ ih p b
```

<!--en-->
## The recursion equation

The recursion `rec`{.Agda} computes by `step`{.Agda} on evidence built with `acc`{.Agda}, but arbitrary evidence is only equal to such a form. To state the equation for every piece of evidence, we first extract the evidence for the predecessors from an arbitrary `a`{.Agda}.

**Construction** (`access`{.Agda}) For evidence `a`{.Agda} for `x`{.Agda} and `r : y < x`{.Agda}, the evidence `access a y r`{.Agda} is evidence for `y`{.Agda}. It is defined by recursion on `a`{.Agda}: on `acc f`{.Agda} it returns `f y r`{.Agda}, and on `glue`{.Agda} it glues the results.
<!--zh-->
## 递归方程

递归 `rec`{.Agda} 对由 `acc`{.Agda} 构造的证据按 `step`{.Agda} 计算，但任意证据只是等于这样的形式。为了对每个证据陈述这个方程，我们先从任意的 `a`{.Agda} 中取出前驱的证据。

**构造** (`access`{.Agda}) 对 `x`{.Agda} 的证据 `a`{.Agda} 与 `r : y < x`{.Agda}，证据 `access a y r`{.Agda} 是 `y`{.Agda} 的证据。它通过对 `a`{.Agda} 递归来定义：对 `acc f`{.Agda} 返回 `f y r`{.Agda}，对 `glue`{.Agda} 则粘合各个结果。
<!--ja-->
## 再帰の等式

再帰 `rec`{.Agda} は、`acc`{.Agda} で作られた証拠に対しては `step`{.Agda} によって計算するが、任意の証拠はそのような形に等しいだけである。すべての証拠についてこの等式を述べるために、まず任意の `a`{.Agda} から、前者たちについての証拠を取り出す。

**構成** (`access`{.Agda}) `x`{.Agda} の証拠 `a`{.Agda} と `r : y < x`{.Agda} に対し、証拠 `access a y r`{.Agda} は `y`{.Agda} の証拠である。これは `a`{.Agda} についての再帰で定義される。`acc f`{.Agda} では `f y r`{.Agda} を返し、`glue`{.Agda} では結果を貼り合わせる。
<!--/-->

```agda
  access : {x : A} → Acc♯ x → (y : A) → y < x → Acc♯ y
  access (acc f) y r = f y r
  access (glue P d h) y r = glue P d (λ p → access (h p) y r)
```

<!--en-->
The path constructors are sent to the corresponding path constructors, so that `access`{.Agda} commutes with the gluing structure.
<!--zh-->
路径构造子被送到对应的路径构造子，使 `access`{.Agda} 与粘合结构交换。
<!--ja-->
パスの構成子は対応するパスの構成子へ送られ、`access`{.Agda} は貼り合わせの構造と可換になる。
<!--/-->

```agda
  access (glue-β P d h p i) y r = glue-β P d (λ p → access (h p) y r) p i
  access (sep P d a b k i) y r = sep P d (access a y r) (access b y r) (λ p j → access (k p j) y r) i
  access (trunc a b p q i j) y r =
    trunc (access a y r) (access b y r) (λ k → access (p k) y r) (λ k → access (q k) y r) i j
```

<!--en-->
The module below repeats the hypotheses of `rec`{.Agda}.

**Lemma** (`rec-eq`{.Agda}) For evidence `a`{.Agda} for `x`{.Agda}, the value `rec a`{.Agda} is `step`{.Agda} applied to the values of `rec`{.Agda} on `access a y r`{.Agda}. Since `Acc♯ x`{.Agda} is a proposition, `a`{.Agda} equals `acc (access a)`{.Agda}, and `rec`{.Agda} computes on `acc`{.Agda} by definition.
<!--zh-->
下面的模块重复 `rec`{.Agda} 的假设。

**引理** (`rec-eq`{.Agda}) 对 `x`{.Agda} 的证据 `a`{.Agda}，值 `rec a`{.Agda} 等于把 `step`{.Agda} 作用于 `rec`{.Agda} 在 `access a y r`{.Agda} 上的值。由于 `Acc♯ x`{.Agda} 是命题，`a`{.Agda} 等于 `acc (access a)`{.Agda}，而 `rec`{.Agda} 在 `acc`{.Agda} 上按定义计算。
<!--ja-->
次のモジュールは `rec`{.Agda} の仮定を繰り返す。

**補題** (`rec-eq`{.Agda}) `x`{.Agda} の証拠 `a`{.Agda} に対し、値 `rec a`{.Agda} は、`access a y r`{.Agda} での `rec`{.Agda} の値に `step`{.Agda} を適用したものに等しい。`Acc♯ x`{.Agda} は命題なので `a`{.Agda} は `acc (access a)`{.Agda} に等しく、`rec`{.Agda} は `acc`{.Agda} 上で定義どおりに計算する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module RecLaw {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
                (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Rec setY sY step using ( rec )

    rec-eq : {x : A} (a : Acc♯ x) → rec a ≡ step x (λ y r → rec (access a y r))
    rec-eq {x} a = cong rec (isPropAcc♯ a (acc (access a)))
```

</div>
</details>

<!--en-->
## Induction into null propositions

Recursion needs a sheaf that is a set as its target. Induction proves statements, and a statement that is compatible with gluing is a null proposition: it holds as soon as it follows from an irrefutable hypothesis. So induction over `Acc♯`{.Agda} works for every family of null propositions.

**Theorem** (`induction`{.Agda}) Let `wf`{.Agda} be a proof of `WellFounded♯`{.Agda}, and let `Z x`{.Agda} be a null proposition for every `x`{.Agda}. If `Z x`{.Agda} follows from `Z y`{.Agda} for all `y`{.Agda} below `x`{.Agda}, then `Z x`{.Agda} holds for every `x`{.Agda}.
<!--zh-->
## 到零化命题的归纳

递归需要一个作为集合的[层]{.term-ref #sheaf}来当目标。归纳证明陈述，而与粘合相容的陈述就是零化命题：只要它能从某个不可反驳的假设推出，它就成立。所以对 `Acc♯`{.Agda} 的归纳适用于每一族零化命题。

**定理** (`induction`{.Agda}) 设 `wf`{.Agda} 是 `WellFounded♯`{.Agda} 的证明，且对每个 `x`{.Agda}，`Z x`{.Agda} 是零化命题。若 `Z x`{.Agda} 可由 `x`{.Agda} 之下所有 `y`{.Agda} 处的 `Z y`{.Agda} 推出，则 `Z x`{.Agda} 对每个 `x`{.Agda} 成立。
<!--ja-->
## 零化命題への帰納

再帰は行き先として、集合である層を必要とする。帰納法は主張を証明するものであり、貼り合わせと両立する主張とは零化命題、すなわち反論不能な仮定から導かれさえすれば成り立つ命題である。したがって `Acc♯`{.Agda} に関する帰納法は、零化命題のどの族にも使える。

**定理** (`induction`{.Agda}) `wf`{.Agda} を `WellFounded♯`{.Agda} の証明とし、各 `x`{.Agda} について `Z x`{.Agda} を零化命題とする。`x`{.Agda} より下のすべての `y`{.Agda} での `Z y`{.Agda} から `Z x`{.Agda} が導かれるなら、すべての `x`{.Agda} について `Z x`{.Agda} が成り立つ。
<!--/-->

```agda
  induction : (wf : WellFounded♯) (Z : A → hProp ℓz) → ((x : A) → isNull ℓ₀ (Z x))
            → ((x : A) → ((y : A) → y < x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : A) → ⟨ Z x ⟩
```

<!--en-->
**Proof** Eliminate the evidence `wf x`{.Agda} with `ElimProp.elim`{.Agda}. In the `acc`{.Agda} case, the induction step `step`{.Agda} applies to the hypotheses `ih`{.Agda}. In the `glue`{.Agda} case, the nullness `nZ`{.Agda} of `Z x`{.Agda} applies at the irrefutable proposition `P`{.Agda} to the family of induction hypotheses `ih`{.Agda}.
<!--zh-->
**证明** 用 `ElimProp.elim`{.Agda} 消去证据 `wf x`{.Agda}。在 `acc`{.Agda} 情形，归纳步骤 `step`{.Agda} 作用于假设 `ih`{.Agda}。在 `glue`{.Agda} 情形，`Z x`{.Agda} 的零化性 `nZ`{.Agda} 在不可反驳命题 `P`{.Agda} 处作用于归纳假设族 `ih`{.Agda}。
<!--ja-->
**証明** 証拠 `wf x`{.Agda} を `ElimProp.elim`{.Agda} で除去する。`acc`{.Agda} の場合は、帰納法の段階 `step`{.Agda} を仮定 `ih`{.Agda} に適用する。`glue`{.Agda} の場合は、`Z x`{.Agda} の零化性 `nZ`{.Agda} を反論不能な命題 `P`{.Agda} で帰納法の仮定の族 `ih`{.Agda} に適用する。
<!--/-->

```agda
  induction wf Z nZ step x = go (wf x)
    where
    go : {x : A} → Acc♯ x → ⟨ Z x ⟩
    go = ElimProp.elim {Z = λ {x} _ → ⟨ Z x ⟩} (λ {x} _ → ⟨ Z x ⟩isProp)
      (λ {x} f ih → step x ih) (λ {x} P d h ih → nZ x P d ih)
```

<!--en-->
**Lemma** (`nullAcc♯`{.Agda}) Accessibility evidence is itself a null proposition, by the constructor `glue`{.Agda}. Thus `Acc♯`{.Agda} can be the family `Z`{.Agda} of an induction.
<!--zh-->
**引理** (`nullAcc♯`{.Agda}) 可及性证据本身是零化命题，由构造子 `glue`{.Agda} 得出。因此 `Acc♯`{.Agda} 可以充当归纳中的族 `Z`{.Agda}。
<!--ja-->
**補題** (`nullAcc♯`{.Agda}) 到達可能性の証拠はそれ自体が零化命題であり、これは構成子 `glue`{.Agda} による。したがって `Acc♯`{.Agda} は帰納法の族 `Z`{.Agda} になれる。
<!--/-->

```agda
  nullAcc♯ : (x : A) → isNull ℓ₀ (Acc♯ x , isPropAcc♯)
  nullAcc♯ x P d f = glue P d f
```

<!--en-->
Ordinary accessibility is included. Evidence for the usual predicate gives evidence in the sheafified sense, by recursion on the usual constructor, so a relation that is well-founded in the usual sense is well-founded in the sheafified sense. The module below imports the ordinary predicate.
<!--zh-->
普通的可及性包含在其中。通常谓词的证据给出层化意义下的证据，做法是对通常的构造子递归，所以在通常意义下良基的关系在层化意义下也是良基的。下面的模块引入普通的谓词。
<!--ja-->
通常の到達可能性はこの中に含まれる。通常の述語の証拠は、通常の構成子についての再帰によって層化した意味での証拠を与えるので、通常の意味で整礎な関係は層化した意味でも整礎である。次のモジュールは通常の述語を取り込む。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`fromAcc`{.Agda}) Evidence `Acc _<_ x`{.Agda} of ordinary accessibility becomes evidence `Acc♯ x`{.Agda}: apply `acc`{.Agda} to the converted evidence for the predecessors.
<!--zh-->
**构造** (`fromAcc`{.Agda}) 普通可及性的证据 `Acc _<_ x`{.Agda} 变成证据 `Acc♯ x`{.Agda}：把 `acc`{.Agda} 作用于转换后的前驱证据。
<!--ja-->
**構成** (`fromAcc`{.Agda}) 通常の到達可能性の証拠 `Acc _<_ x`{.Agda} は、証拠 `Acc♯ x`{.Agda} になる。前者たちについての証拠を変換し、それに `acc`{.Agda} を適用すればよい。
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

The usual argument that a well-founded relation has no infinite descent proves by induction that no element occurs in the descending sequence. That statement is a negation, and a negation is a null proposition: given an irrefutable `P`{.Agda}, a family of refutations indexed by the proofs of `P`{.Agda} refutes `P`{.Agda}, which the irrefutability of `P`{.Agda} excludes. So the induction principle above applies.

**Theorem** (`no-descent`{.Agda}) If `_<_`{.Agda} is well-founded in the sheafified sense, there is no sequence `f : ℕ → A`{.Agda} with `f (suc n) < f n`{.Agda} for every `n`{.Agda}.
<!--zh-->
## 无穷下降不存在

良基关系没有无穷下降的通常论证，是通过归纳证明下降序列中不出现任何元素。这个陈述是一个否定，而否定是零化命题：给定不可反驳的 `P`{.Agda}，以 `P`{.Agda} 的证明为指标的一族反驳反驳了 `P`{.Agda}，而 `P`{.Agda} 的不可反驳性排除了这一点。所以上面的归纳原理适用。

**定理** (`no-descent`{.Agda}) 若 `_<_`{.Agda} 在层化意义下良基，则不存在序列 `f : ℕ → A`{.Agda} 使得对每个 `n`{.Agda} 都有 `f (suc n) < f n`{.Agda}。
<!--ja-->
## 無限降下の不在

整礎な関係が無限降下をもたないというふつうの議論は、降下列にはどの元も現れないことを帰納法で示す。この主張は否定であり、否定は零化命題である。反論不能な `P`{.Agda} について、`P`{.Agda} の証明で添字づけられた反駁の族は `P`{.Agda} を反駁するが、`P`{.Agda} の反論不能性がそれを排除するからである。したがって上の帰納法の原理が使える。

**定理** (`no-descent`{.Agda}) `_<_`{.Agda} が層化した意味で整礎なら、すべての `n`{.Agda} について `f (suc n) < f n`{.Agda} を満たす列 `f : ℕ → A`{.Agda} は存在しない。
<!--/-->

```agda
  no-descent : WellFounded♯ → (f : ℕ → A) → ((n : ℕ) → f (suc n) < f n) → ⊥₀
```

<!--en-->
**Proof** Let `Avoid x`{.Agda} say that no index `n`{.Agda} has `f n ≡ x`{.Agda}. Induction proves `Avoid x`{.Agda} for every `x`{.Agda}. Applying it at `f zero`{.Agda} to the index `zero`{.Agda} and `refl`{.Agda} gives the contradiction.
<!--zh-->
**证明** 令 `Avoid x`{.Agda} 表示没有指标 `n`{.Agda} 使 `f n ≡ x`{.Agda}。归纳对每个 `x`{.Agda} 证明 `Avoid x`{.Agda}。在 `f zero`{.Agda} 处把它作用于指标 `zero`{.Agda} 与 `refl`{.Agda}，就得到矛盾。
<!--ja-->
**証明** `Avoid x`{.Agda} を、`f n ≡ x`{.Agda} となる添字 `n`{.Agda} が存在しないという主張とする。帰納法により、すべての `x`{.Agda} について `Avoid x`{.Agda} が示される。それを `f zero`{.Agda} で添字 `zero`{.Agda} と `refl`{.Agda} に適用すれば矛盾が得られる。
<!--/-->

```agda
  no-descent wf f desc = induction wf Avoid nullAvoid step (f zero) zero refl
    where
    Avoid : A → hProp ℓa
    Avoid x = ((n : ℕ) → f n ≡ x → ⊥₀) , isPropΠ2 λ _ _ → isProp⊥
```

<!--en-->
The statement `Avoid x`{.Agda} is null. Given an irrefutable `P`{.Agda}, a family `g`{.Agda} of proofs of `Avoid x`{.Agda}, an index `n`{.Agda} and `e : f n ≡ x`{.Agda}, the function sending `p`{.Agda} to `g p n e`{.Agda} refutes `P`{.Agda}, and the irrefutability `d`{.Agda} turns that into a contradiction.
<!--zh-->
陈述 `Avoid x`{.Agda} 是零化命题。给定不可反驳的 `P`{.Agda}、`Avoid x`{.Agda} 的一族证明 `g`{.Agda}、指标 `n`{.Agda} 以及 `e : f n ≡ x`{.Agda}，把 `p`{.Agda} 送到 `g p n e`{.Agda} 的函数反驳了 `P`{.Agda}，而不可反驳性 `d`{.Agda} 把这变成矛盾。
<!--ja-->
主張 `Avoid x`{.Agda} は零化命題である。反論不能な `P`{.Agda}、`Avoid x`{.Agda} の証明の族 `g`{.Agda}、添字 `n`{.Agda}、`e : f n ≡ x`{.Agda} が与えられたとき、`p`{.Agda} を `g p n e`{.Agda} へ送る関数は `P`{.Agda} を反駁し、反論不能性 `d`{.Agda} がそれを矛盾に変える。
<!--/-->

```agda
    nullAvoid : (x : A) → isNull ℓ₀ (Avoid x)
    nullAvoid x P d g n e = ⊥₀-rec (d λ p → g p n e)
```

<!--en-->
For the induction step, `ih`{.Agda} says that no index reaches any predecessor of `x`{.Agda}. If `f n ≡ x`{.Agda}, the descent hypothesis transported along `e`{.Agda} puts `f (suc n)`{.Agda} below `x`{.Agda}, and `ih`{.Agda} at the index `suc n`{.Agda} gives the contradiction.
<!--zh-->
对于归纳步骤，`ih`{.Agda} 说没有指标到达 `x`{.Agda} 的任何前驱。若 `f n ≡ x`{.Agda}，则沿 `e`{.Agda} 传送的下降假设使 `f (suc n)`{.Agda} 位于 `x`{.Agda} 之下，而 `ih`{.Agda} 在指标 `suc n`{.Agda} 处给出矛盾。
<!--ja-->
帰納法の段階では、`ih`{.Agda} は、どの添字も `x`{.Agda} の前者に達しないと述べる。`f n ≡ x`{.Agda} なら、`e`{.Agda} に沿って移した降下の仮定により `f (suc n)`{.Agda} は `x`{.Agda} より下にあり、添字 `suc n`{.Agda} での `ih`{.Agda} が矛盾を与える。
<!--/-->

```agda
    step : (x : A) → ((y : A) → y < x → ⟨ Avoid y ⟩) → ⟨ Avoid x ⟩
    step x ih n e = ih (f (suc n)) (subst (f (suc n) <_) e (desc n)) (suc n) refl
```

</div>
</details>

<!--en-->
## Recap

Accessibility that glues is the higher inductive type `Acc♯`{.Agda}, and `WellFounded♯`{.Agda} asks for it at every element. It is a proposition (`isPropAcc♯`{.Agda}) and a null proposition (`nullAcc♯`{.Agda}), and ordinary accessibility is included (`fromAcc`{.Agda}). Recursion into families of sheaves that are sets (`rec`{.Agda}) satisfies the recursion equation (`rec-eq`{.Agda}), induction holds into null propositions (`induction`{.Agda}), and there is no infinite descent (`no-descent`{.Agda}). Thus accessibility can glue along irrefutable propositions without ceasing to be a proposition, and the well-foundedness built from it keeps the recursion, induction and descent arguments of the ordinary notion.
<!--zh-->
## 小结

会粘合的可及性是高阶归纳类型 `Acc♯`{.Agda}，`WellFounded♯`{.Agda} 要求每个元素都有它。它是命题 (`isPropAcc♯`{.Agda})，也是零化命题 (`nullAcc♯`{.Agda})，并且包含普通的可及性 (`fromAcc`{.Agda})。到作为集合的[层]{.term-ref #sheaf}族的递归 (`rec`{.Agda}) 满足递归方程 (`rec-eq`{.Agda})，到零化命题的归纳成立 (`induction`{.Agda})，且不存在无穷下降 (`no-descent`{.Agda})。因此，可及性可以沿不可反驳命题粘合而不失为命题，由它得到的良基性保留了普通概念的递归、归纳与下降论证。
<!--ja-->
## まとめ

貼り合わされる到達可能性は高階帰納型 `Acc♯`{.Agda} であり、`WellFounded♯`{.Agda} はそれをすべての元で要求する。それは命題 (`isPropAcc♯`{.Agda}) であり零化命題 (`nullAcc♯`{.Agda}) でもあり、通常の到達可能性を含む (`fromAcc`{.Agda})。集合である層の族への再帰 (`rec`{.Agda}) は再帰の等式 (`rec-eq`{.Agda}) を満たし、零化命題への帰納が成り立ち (`induction`{.Agda})、無限降下は存在しない (`no-descent`{.Agda})。したがって、到達可能性は命題のまま反論不能な命題に沿って貼り合わせられ、それから得られる整礎性は、通常の概念がもつ再帰、帰納、降下の議論を保つ。
<!--/-->
