```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.ConstantMapping where
```

<!--en-->
# Mapping constants
<!--zh-->
# 映射常元
<!--ja-->
# 定数の写像
<!--/-->

```agda
open import Base.Prelude
open import FOL.Syntax using
  ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->

So far each formula has been written over one constant domain `K`{.Agda} and one context of `n`{.Agda} variable positions, and [satisfaction]{.term-ref #formula-satisfaction} has read it in one [structure]{.term-ref #structure}. Arguments about [models]{.term-ref #model} move formulas between such settings. They read a parameter-free formula with the elements of a carrier as constants, place a formula in a longer context or under a new quantifier, restrict its quantifiers to the members of a set, and replace its constants by variables. Each of these operations rewrites the formula, and each raises the same question: how does the rewriting change what the formula says? Such operations on formulas are the subject from here on. This chapter begins with the one that changes only the constants, and studies it as syntax.
<!--zh-->

到目前为止，每个公式都写在一个常元域 `K`{.Agda} 和一个含 `n`{.Agda} 个变元位置的语境之上，[满足关系]{.term-ref #formula-satisfaction}在一个[结构]{.term-ref #structure}中解读它。关于[模型]{.term-ref #model}的论证要在不同的设定之间移动公式：用载体的元素作常元来解读无参公式，把公式放进更长的语境或新的量词之下，把它的量词限制在某个集合的元素上，或把它的常元换成变元。每种操作都改写公式，也都引出同一个问题：改写怎样改变公式所说的内容？从这里开始讨论的就是这些公式操作。本章先看只改变常元的操作，并把它当作语法来研究。
<!--ja-->

ここまで論理式は、一つの定数域 `K`{.Agda} と、`n`{.Agda} 個の変数位置からなる一つの文脈の上で書かれ、[充足関係]{.term-ref #formula-satisfaction}が一つの[構造]{.term-ref #structure}の中でそれを読んできた。[モデル]{.term-ref #model}についての論証では、論理式をこうした設定の間で移す。台の元を定数に使ってパラメータを持たない論理式を読み、論理式をより長い文脈や新しい量化子の下に置き、量化子をある集合の元に制限し、定数を変数に置き換える。どの操作も論理式を書き換え、同じ問いを生む。書き換えは論理式の述べる内容をどう変えるのだろうか。ここからは、このような論理式の操作を扱う。本章ではまず、定数だけを変える操作を構文として調べる。
<!--/-->

<!--en-->
Let `f : K → K'`{.Agda} be a function between constant domains. A formula such as `var i ∈̇ con k`{.Agda} refers to one object through the variable position `i`{.Agda} and to another through the constant name `k`{.Agda}. What should the corresponding formula over `K'`{.Agda} be? Only the constant should change: `con k`{.Agda} becomes `con (f k)`{.Agda}, while the variable, the membership sign and the shape of the formula stay as they are. Changing the constants of a formula in this way is called **[relabelling]{.term-intro #relabelling}**. We define this action on terms and formulas, prove that mapping along two functions in turn is mapping once along their composite, and use the action to carry parameter-free formulas into every constant domain.
<!--zh-->
设 `f : K → K'`{.Agda} 是常元域之间的函数。公式 `var i ∈̇ con k`{.Agda} 通过变元位置 `i`{.Agda} 指代一个对象，通过常元名 `k`{.Agda} 指代另一个对象。`K'`{.Agda} 上与之对应的公式应当是什么？应当只有常元改变：`con k`{.Agda} 变为 `con (f k)`{.Agda}，变元、成员关系记号和公式的形状都保持原样。这样改变公式的常元，称为**[常元改名]{.term-intro #relabelling}**。我们先在词项与公式上定义这个作用，再证明先后沿两个函数映射等于沿它们的复合一次映射，最后用它把无参公式送入任意常元域。
<!--ja-->
`f : K → K'`{.Agda} を定数域の間の関数とする。論理式 `var i ∈̇ con k`{.Agda} は、変数位置 `i`{.Agda} を通して一つの対象を、定数名 `k`{.Agda} を通してもう一つの対象を指す。`K'`{.Agda} の上でこれに対応する論理式はどうあるべきだろうか。変わるのは定数だけであるべきである。`con k`{.Agda} は `con (f k)`{.Agda} になり、変数、所属の記号、論理式の形はそのまま残る。このように論理式の定数を変えることを**[定数の改名]{.term-intro #relabelling}**と呼ぶ。まずこの作用を項と論理式の上で定義し、次に二つの関数に沿って順に写すことはその合成に沿って一度写すことに等しいと証明し、最後にこの作用を使ってパラメータを持たない論理式を任意の定数域へ移す。
<!--/-->

<!--en-->
## Mapping terms and formulas

On a term there is nothing to decide: a constant `con k`{.Agda} becomes `con (f k)`{.Agda}, and a variable `var i`{.Agda} stays `var i`{.Agda} in the same context `n`{.Agda}. A formula is mapped by mapping the terms in it, while its constructors are rebuilt unchanged around the mapped parts.

**Construction** (`mapTm`{.Agda} `mapFo`{.Agda}) For a function `f : K → K'`{.Agda}, define its action on terms and on formulas in a context `n`{.Agda}.

- `mapTm`{.Agda} sends a term `t : Term K n`{.Agda} to `mapTm f t : Term K' n`{.Agda}, by cases on `t`{.Agda}.
- `mapFo`{.Agda} sends a formula `φ : Formula K n`{.Agda} to `mapFo f φ : Formula K' n`{.Agda}, by recursion on `φ`{.Agda}.
<!--zh-->
## 映射词项与公式

在词项上无可选择：常元 `con k`{.Agda} 变为 `con (f k)`{.Agda}，变元 `var i`{.Agda} 仍是同一语境 `n`{.Agda} 中的 `var i`{.Agda}。映射公式，就是映射其中的词项，公式的构造子保持不变，只在映射后的部分上重建。

**构造** (`mapTm`{.Agda} `mapFo`{.Agda}) 给定函数 `f : K → K'`{.Agda}，定义它在语境 `n`{.Agda} 中对词项与公式的作用。

- `mapTm`{.Agda} 对 `t`{.Agda} 分情形，把词项 `t : Term K n`{.Agda} 送到 `mapTm f t : Term K' n`{.Agda}。
- `mapFo`{.Agda} 对 `φ`{.Agda} 递归，把公式 `φ : Formula K n`{.Agda} 送到 `mapFo f φ : Formula K' n`{.Agda}。
<!--ja-->
## 項と論理式の写像

項の上では選ぶ余地がない。定数 `con k`{.Agda} は `con (f k)`{.Agda} になり、変数 `var i`{.Agda} は同じ文脈 `n`{.Agda} の `var i`{.Agda} のままである。論理式を写すにはそこに現れる項を写せばよく、論理式の構成子は変わらずに、写された部分の上で組み直される。

**構成** (`mapTm`{.Agda} `mapFo`{.Agda}) 関数 `f : K → K'`{.Agda} に対し、文脈 `n`{.Agda} の項と論理式への作用を定める。

- `mapTm`{.Agda} は項 `t : Term K n`{.Agda} を、`t`{.Agda} についての場合分けで `mapTm f t : Term K' n`{.Agda} へ送る。
- `mapFo`{.Agda} は論理式 `φ : Formula K n`{.Agda} を、`φ`{.Agda} についての再帰で `mapFo f φ : Formula K' n`{.Agda} へ送る。
<!--/-->

```agda
mapTm : ∀ {ℓ ℓ'} {K : Type ℓ} {K' : Type ℓ'} {n}
      → (K → K') → Term K n → Term K' n
```

<!--en-->
The term map is not a [substitution]{.term-ref #substitution}: a substitution replaces variables by terms and leaves constants unchanged, while `mapTm f`{.Agda} replaces constants by constants and leaves variables unchanged. The formula map has the corresponding type, from formulas over `K`{.Agda} to formulas over `K'`{.Agda} in the same context.
<!--zh-->
词项映射不是[代入]{.term-ref #substitution}：代入把变元换成词项，常元保持不变；`mapTm f`{.Agda} 则把常元换成常元，变元保持不变。公式映射的类型与之相应，把 `K`{.Agda} 上的公式送到同一语境中 `K'`{.Agda} 上的公式。
<!--ja-->
項の写像は[代入]{.term-ref #substitution}ではない。代入は変数を項に置き換え、定数を変えない。`mapTm f`{.Agda} は定数を定数に置き換え、変数を変えない。論理式の写像の型もこれに対応し、`K`{.Agda} の上の論理式を同じ文脈の `K'`{.Agda} の上の論理式へ送る。
<!--/-->

```agda
mapTm f (con k) = con (f k)
mapTm f (var i) = var i

mapFo : ∀ {ℓ ℓ'} {K : Type ℓ} {K' : Type ℓ'} {n}
      → (K → K') → Formula K n → Formula K' n
```

<!--en-->
An atomic formula keeps its relation and maps its two terms.
<!--zh-->
原子公式保留其关系，映射其中的两个词项。
<!--ja-->
原子論理式は関係を保ち、二つの項を写す。
<!--/-->

```agda
mapFo f (t ∈̇ u)  = mapTm f t ∈̇ mapTm f u
mapFo f (t ≐ u)  = mapTm f t ≐ mapTm f u
```

<!--en-->
A connective is rebuilt on the mapped subformulas. Falsity `⊥̇`{.Agda} contains no constant and stays `⊥̇`{.Agda}.
<!--zh-->
联结词在映射后的子公式上重建。假 `⊥̇`{.Agda} 不含常元，仍是 `⊥̇`{.Agda}。
<!--ja-->
結合子は写された部分式の上で組み直される。偽 `⊥̇`{.Agda} は定数を含まないので、`⊥̇`{.Agda} のままである。
<!--/-->

```agda
mapFo f (φ ∧̇ ψ)  = mapFo f φ ∧̇ mapFo f ψ
mapFo f (φ ∨̇ ψ)  = mapFo f φ ∨̇ mapFo f ψ
mapFo f (φ ⇒̇ ψ)  = mapFo f φ ⇒̇ mapFo f ψ
mapFo f ⊥̇        = ⊥̇
```

<!--en-->
A quantifier stays in place, and its body is mapped in the extended context `suc n`{.Agda}. A bounded quantifier also carries the term `t`{.Agda} that bounds it, and `mapTm f`{.Agda} maps that term.
<!--zh-->
量词本身不变，量词体在扩展后的语境 `suc n`{.Agda} 中映射。有界量词还带有作为界的词项 `t`{.Agda}，由 `mapTm f`{.Agda} 映射。
<!--ja-->
量化子はそのまま残り、本体は拡張された文脈 `suc n`{.Agda} で写される。有界量化子はさらに範囲を限る項 `t`{.Agda} をもち、それは `mapTm f`{.Agda} で写される。
<!--/-->

```agda
mapFo f (∃̇ φ)    = ∃̇ mapFo f φ
mapFo f (∀̇ φ)    = ∀̇ mapFo f φ
mapFo f (∀̇∈ t φ) = ∀̇∈ (mapTm f t) (mapFo f φ)
mapFo f (∃̇∈ t φ) = ∃̇∈ (mapTm f t) (mapFo f φ)
```

<!--en-->
Thus the formula `var i ∈̇ con k`{.Agda} of the opening becomes `var i ∈̇ con (f k)`{.Agda}. Every clause returns a formula in the same context `n`{.Agda}: no quantifier is added or removed, and no variable position moves. The mapped formula is still only written; nothing here assigns it a meaning.

## Composition

What happens when the constants are mapped twice? Mapping along `f : K → K'`{.Agda} and then along `g : K' → K''`{.Agda} turns each `con k`{.Agda} into `con (g (f k))`{.Agda}. Mapping once along the composite `λ k → g (f k)`{.Agda} gives each constant the same image, so the two results should be the same formula. We prove this first for terms and then for formulas.

**Lemma** (`mapTm-comp`{.Agda}) For functions `f : K → K'`{.Agda} and `g : K' → K''`{.Agda} and a term `t : Term K n`{.Agda}, mapping `t`{.Agda} along `f`{.Agda} and then along `g`{.Agda} gives the term obtained by mapping it once along `λ k → g (f k)`{.Agda}. Both sides compute to `con (g (f k))`{.Agda} for a constant and to `var i`{.Agda} for a variable, so each case is `refl`{.Agda}.
<!--zh-->
于是开头的公式 `var i ∈̇ con k`{.Agda} 变为 `var i ∈̇ con (f k)`{.Agda}。每个子句返回的公式都在同一语境 `n`{.Agda} 中：既不增减量词，也不移动变元位置。映射后的公式仍然只是写法，这里还没有赋予它任何含义。

## 复合

常元映射两次会怎样？先沿 `f : K → K'`{.Agda} 再沿 `g : K' → K''`{.Agda} 映射，每个 `con k`{.Agda} 都变为 `con (g (f k))`{.Agda}。沿复合函数 `λ k → g (f k)`{.Agda} 一次映射，每个常元得到同样的像，所以两个结果应当是同一个公式。我们先对词项、再对公式证明这一点。

**引理** (`mapTm-comp`{.Agda}) 给定函数 `f : K → K'`{.Agda}、`g : K' → K''`{.Agda} 与词项 `t : Term K n`{.Agda}，先沿 `f`{.Agda} 再沿 `g`{.Agda} 映射 `t`{.Agda}，等于沿 `λ k → g (f k)`{.Agda} 一次映射 `t`{.Agda}。对常元，两边都计算为 `con (g (f k))`{.Agda}；对变元，两边都计算为 `var i`{.Agda}。所以每种情形都是 `refl`{.Agda}。
<!--ja-->
こうして冒頭の論理式 `var i ∈̇ con k`{.Agda} は `var i ∈̇ con (f k)`{.Agda} になる。どの節も同じ文脈 `n`{.Agda} の論理式を返す。量化子を増やしも減らしもせず、変数位置も動かさない。写された論理式はまだ書かれた形にすぎず、ここではそれに意味を与えていない。

## 合成

定数を二度写すとどうなるだろうか。`f : K → K'`{.Agda} に沿って写し、次に `g : K' → K''`{.Agda} に沿って写すと、各 `con k`{.Agda} は `con (g (f k))`{.Agda} になる。合成 `λ k → g (f k)`{.Agda} に沿って一度写しても各定数の像は同じなので、二つの結果は同じ論理式になるはずである。これをまず項について、次に論理式について証明する。

**補題** (`mapTm-comp`{.Agda}) 関数 `f : K → K'`{.Agda}、`g : K' → K''`{.Agda} と項 `t : Term K n`{.Agda} に対し、`t`{.Agda} を `f`{.Agda} に沿って写してから `g`{.Agda} に沿って写した項は、`λ k → g (f k)`{.Agda} に沿って一度写した項に等しい。両辺は定数では `con (g (f k))`{.Agda} に、変数では `var i`{.Agda} に計算されるので、どの場合も `refl`{.Agda} である。
<!--/-->

```agda
mapTm-comp : ∀ {ℓ ℓ' ℓ''} {K : Type ℓ} {K' : Type ℓ'} {K'' : Type ℓ''} {n}
             (f : K → K') (g : K' → K'') (t : Term K n)
           → mapTm g (mapTm f t) ≡ mapTm (λ k → g (f k)) t
mapTm-comp f g (con k) = refl
mapTm-comp f g (var i) = refl
```

<!--en-->
**Lemma** (`mapFo-comp`{.Agda}) For the same `f`{.Agda} and `g`{.Agda} and a formula `φ : Formula K n`{.Agda}, mapping `φ`{.Agda} along `f`{.Agda} and then along `g`{.Agda} gives the formula obtained by mapping it once along `λ k → g (f k)`{.Agda}. The equality is a path in `Formula K'' n`{.Agda}.
<!--zh-->
**引理** (`mapFo-comp`{.Agda}) 给定同样的 `f`{.Agda}、`g`{.Agda} 与公式 `φ : Formula K n`{.Agda}，先沿 `f`{.Agda} 再沿 `g`{.Agda} 映射 `φ`{.Agda}，等于沿 `λ k → g (f k)`{.Agda} 一次映射 `φ`{.Agda}。这个相等是 `Formula K'' n`{.Agda} 中的路径。
<!--ja-->
**補題** (`mapFo-comp`{.Agda}) 同じ `f`{.Agda}、`g`{.Agda} と論理式 `φ : Formula K n`{.Agda} に対し、`φ`{.Agda} を `f`{.Agda} に沿って写してから `g`{.Agda} に沿って写した論理式は、`λ k → g (f k)`{.Agda} に沿って一度写した論理式に等しい。この等しさは `Formula K'' n`{.Agda} のパスである。
<!--/-->

```agda
mapFo-comp : ∀ {ℓ ℓ' ℓ''} {K : Type ℓ} {K' : Type ℓ'} {K'' : Type ℓ''} {n}
             (f : K → K') (g : K' → K'') (φ : Formula K n)
           → mapFo g (mapFo f φ) ≡ mapFo (λ k → g (f k)) φ
```

<!--en-->
In the figure, the three types are the formulas over `K`{.Agda}, `K'`{.Agda} and `K''`{.Agda} in the same context `n`{.Agda}. The upper map is `mapFo f`{.Agda}, the right map is `mapFo g`{.Agda}, and the diagonal map is `mapFo (λ k → g (f k))`{.Agda}, written $\mathsf{mapFo}\,(g \circ f)$. The lemma says that the two routes from the upper left type to the lower right type agree on every formula.
<!--zh-->
图中的三个类型是同一语境 `n`{.Agda} 中、常元域分别为 `K`{.Agda}、`K'`{.Agda}、`K''`{.Agda} 的公式。上方映射是 `mapFo f`{.Agda}，右侧映射是 `mapFo g`{.Agda}，对角映射是 `mapFo (λ k → g (f k))`{.Agda}，记作 $\mathsf{mapFo}\,(g \circ f)$。引理说的是，从左上角的类型到右下角的类型的两条路线在每个公式上一致。
<!--ja-->
図中の三つの型は、同じ文脈 `n`{.Agda} における、定数域がそれぞれ `K`{.Agda}、`K'`{.Agda}、`K''`{.Agda} の論理式の型である。上の写像は `mapFo f`{.Agda}、右の写像は `mapFo g`{.Agda}、対角線の写像は `mapFo (λ k → g (f k))`{.Agda} で、$\mathsf{mapFo}\,(g \circ f)$ と書く。補題は、左上の型から右下の型への二つの経路が、どの論理式でも一致することを述べる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-map-composition" aria-describedby="fig-map-composition-caption">
<div class="diagram-framed type-comparison-panel">

$$f : K \to K', \qquad g : K' \to K''$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M140 50 H295"/>
<path class="diagram-map-tip" d="M286 45 L295 50 L286 55"/>
<path class="diagram-map-line" d="M375 76 V160"/>
<path class="diagram-map-tip" d="M370 151 L375 160 L380 151"/>
<path class="diagram-map-line" d="M100 74 L300 177"/>
<path class="diagram-map-tip" d="M288 179 L300 177 L293 167"/>
</svg>
<span class="factorization-label" style="left:14%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:75%;top:21.7%">$\mathsf{Formula}\;K'\;n$</span>
<span class="factorization-label" style="left:75%;top:82.6%">$\mathsf{Formula}\;K''\;n$</span>
<span class="factorization-label" style="left:43%;top:10%">$\mathsf{mapFo}\;f$</span>
<span class="factorization-label" style="left:28%;top:66%">$\mathsf{mapFo}\,(g \circ f)$</span>
<span class="factorization-label" style="left:87%;top:52%">$\mathsf{mapFo}\;g$</span>
</div>

$$\mathsf{mapFo}\;g\;(\mathsf{mapFo}\;f\;\varphi) = \mathsf{mapFo}\,(g \circ f)\;\varphi$$

</div>
<figcaption id="fig-map-composition-caption">
<!--en-->
Mapping the constants of a formula along `f`{.Agda} and then along `g`{.Agda} gives the same formula as mapping them once along the composite
<!--zh-->
先沿 `f`{.Agda} 再沿 `g`{.Agda} 映射公式的常元，与沿复合函数一次映射，得到同一个公式
<!--ja-->
論理式の定数を `f`{.Agda} で写してから `g`{.Agda} で写しても、合成で一度に写しても、同じ論理式が得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Proof** By induction on `φ`{.Agda}. In an atomic formula both sides apply the same constructor to two terms, and `mapTm-comp`{.Agda} gives a path between the corresponding terms. `cong₂`{.Agda} combines the two paths into a path between the atomic formulas.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。在原子公式中，两边对两个词项施加同一个构造子，`mapTm-comp`{.Agda} 给出对应词项之间的路径，`cong₂`{.Agda} 把这两条路径合成原子公式之间的路径。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子論理式では、両辺は同じ構成子を二つの項に適用したものであり、`mapTm-comp`{.Agda} が対応する項の間のパスを与える。`cong₂`{.Agda} がこの二つのパスを原子論理式の間のパスにまとめる。
<!--/-->

```agda
mapFo-comp f g (t ∈̇ u)  = cong₂ _∈̇_ (mapTm-comp f g t) (mapTm-comp f g u)
mapFo-comp f g (t ≐ u)  = cong₂ _≐_ (mapTm-comp f g t) (mapTm-comp f g u)
```

<!--en-->
For a connective, the induction hypothesis gives a path for each subformula, and `cong₂`{.Agda} rebuilds the connective on both. Falsity contains no constant, so both sides are `⊥̇`{.Agda} and the case is `refl`{.Agda}.
<!--zh-->
对联结词，归纳假设给出每个子公式的路径，`cong₂`{.Agda} 在两者之上重建联结词。假不含常元，两边都是 `⊥̇`{.Agda}，该情形就是 `refl`{.Agda}。
<!--ja-->
結合子では、帰納法の仮定が各部分式のパスを与え、`cong₂`{.Agda} がその上で結合子を組み直す。偽は定数を含まないので両辺とも `⊥̇`{.Agda} であり、この場合は `refl`{.Agda} である。
<!--/-->

```agda
mapFo-comp f g (φ ∧̇ ψ)  = cong₂ _∧̇_ (mapFo-comp f g φ) (mapFo-comp f g ψ)
mapFo-comp f g (φ ∨̇ ψ)  = cong₂ _∨̇_ (mapFo-comp f g φ) (mapFo-comp f g ψ)
mapFo-comp f g (φ ⇒̇ ψ)  = cong₂ _⇒̇_ (mapFo-comp f g φ) (mapFo-comp f g ψ)
mapFo-comp f g ⊥̇        = refl
```

<!--en-->
For a quantifier, `cong`{.Agda} carries the path for the body under the quantifier. A bounded quantifier also has a term, and `cong₂`{.Agda} combines the term path from `mapTm-comp`{.Agda} with the path for the body. Thus the two routes in the triangle agree on every formula.
<!--zh-->
对量词，`cong`{.Agda} 把量词体的路径带到量词之下。有界量词还有一个词项，`cong₂`{.Agda} 把 `mapTm-comp`{.Agda} 给出的词项路径与量词体的路径合在一起。因此三角形中的两条路线在每个公式上一致。
<!--ja-->
量化子では、`cong`{.Agda} が本体のパスを量化子の下へ運ぶ。有界量化子には項もあり、`cong₂`{.Agda} が `mapTm-comp`{.Agda} による項のパスと本体のパスを組み合わせる。したがって三角形の二つの経路は、どの論理式でも一致する。
<!--/-->

```agda
mapFo-comp f g (∃̇ φ)    = cong ∃̇_ (mapFo-comp f g φ)
mapFo-comp f g (∀̇ φ)    = cong ∀̇_ (mapFo-comp f g φ)
mapFo-comp f g (∀̇∈ t φ) = cong₂ ∀̇∈ (mapTm-comp f g t) (mapFo-comp f g φ)
mapFo-comp f g (∃̇∈ t φ) = cong₂ ∃̇∈ (mapTm-comp f g t) (mapFo-comp f g φ)
```

<!--en-->
## Parameter-free formulas

A parameter-free formula has the empty constant domain `⊥*`{.Agda}: it may use its variable positions but contains no constant. To read it among the formulas over a constant domain `K`{.Agda}, we map it along a function `⊥* → K`{.Agda}. Such a function needs no case at all, since `⊥*`{.Agda} has no elements, and the eliminator `⊥*-rec`{.Agda} supplies it.

**Definition** (`embed`{.Agda}) For a parameter-free formula `φ : Formula (⊥* {ℓ}) n`{.Agda}, define `embed φ : Formula K n`{.Agda} by mapping `φ`{.Agda} along `⊥*-rec`{.Agda}.
<!--zh-->
## 无参公式

无参公式的常元域是空类型 `⊥*`{.Agda}：它可以使用变元位置，但不含常元。要把它放到常元域 `K`{.Agda} 上的公式之中，就沿一个函数 `⊥* → K`{.Agda} 映射它。由于 `⊥*`{.Agda} 没有元素，这样的函数无需任何分支，消去子 `⊥*-rec`{.Agda} 就提供了它。

**定义** (`embed`{.Agda}) 给定无参公式 `φ : Formula (⊥* {ℓ}) n`{.Agda}，沿 `⊥*-rec`{.Agda} 映射 `φ`{.Agda}，定义 `embed φ : Formula K n`{.Agda}。
<!--ja-->
## パラメータを持たない論理式

パラメータを持たない論理式の定数域は空型 `⊥*`{.Agda} である。変数位置は使えるが、定数は含まない。これを定数域 `K`{.Agda} の上の論理式の中で読むには、関数 `⊥* → K`{.Agda} に沿って写せばよい。`⊥*`{.Agda} には元がないので、そのような関数には場合分けが一つも要らず、除去子 `⊥*-rec`{.Agda} がそれを与える。

**定義** (`embed`{.Agda}) パラメータを持たない論理式 `φ : Formula (⊥* {ℓ}) n`{.Agda} に対し、`φ`{.Agda} を `⊥*-rec`{.Agda} に沿って写して `embed φ : Formula K n`{.Agda} を定める。
<!--/-->

```agda
embed : ∀ {ℓ ℓ'} {K : Type ℓ'} {n} → Formula (⊥* {ℓ}) n → Formula K n
embed = mapFo ⊥*-rec
```

<!--en-->
The image still contains no constant, and its context is still `n`{.Agda}. So `embed`{.Agda} neither closes the formula nor assigns values to its variables; it changes only the constant domain in the type of the formula.

## Recap

A function between constant domains maps a term or formula by replacing each constant `con k`{.Agda} with `con (f k)`{.Agda}; variables, connectives, quantifiers and the context stay as they were. Mapping along two functions in turn is mapping once along their composite. A parameter-free formula maps into every constant domain along the eliminator of the empty type, and the result still contains no constant. These operations change only how a formula is written: whether a mapped formula says what the original says has not yet been asked. The next chapter keeps the constants fixed and moves the variables.
<!--zh-->
像仍然不含常元，语境仍是 `n`{.Agda}。所以 `embed`{.Agda} 既不封闭公式，也不给变元赋值；它只改变公式类型中的常元域。

## 小结

常元域之间的函数映射词项或公式时，把每个常元 `con k`{.Agda} 换成 `con (f k)`{.Agda}，变元、联结词、量词与语境都保持原样。先后沿两个函数映射，等于沿它们的复合一次映射。无参公式沿空类型的消去子映入任意常元域，结果仍不含常元。这些操作只改变公式的写法；映射后的公式与原公式是否说的是同一件事，还没有讨论。下一章保持常元不动，转而移动变元。
<!--ja-->
像もやはり定数を含まず、文脈も `n`{.Agda} のままである。したがって `embed`{.Agda} は論理式を閉じることも、変数に値を割り当てることもしない。変えるのは論理式の型に現れる定数域だけである。

## まとめ

定数域の間の関数は、各定数 `con k`{.Agda} を `con (f k)`{.Agda} に置き換えることで項と論理式を写す。変数、結合子、量化子、文脈はそのまま残る。二つの関数に沿って順に写すことは、その合成に沿って一度写すことに等しい。パラメータを持たない論理式は空型の除去子に沿って任意の定数域へ写り、その結果も定数を含まない。これらの操作が変えるのは論理式の書き方だけであり、写された論理式が元の論理式と同じことを述べるかどうかは、まだ問うていない。次章では定数を固定し、変数を動かす。
<!--/-->
