```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.ConstantOccurrences where
```

<!--en-->
# Constants by occurrence
<!--zh-->
# 逐次出现地处理常元
<!--ja-->
# 出現ごとに扱う定数
<!--/-->

```agda
open import Base.Prelude
open import FOL.Syntax using
  ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
```

<!--en-->

Which constants does a formula mention? For `con a ∈̇ con a`{.Agda} the expected answer is the single constant `a`{.Agda}. Giving it means recognizing that the two occurrences carry the same constant, which is a question of equality in the constant domain `K`{.Agda}. That domain is an arbitrary type, and its equality need not be decidable. We therefore record the constants occurrence by occurrence, in the order in which they are written: the formula above has two **[occurrences]{.term-intro #occurrence}**, both of `a`{.Agda}. No two constants are ever compared.

We first count the occurrences in a term or formula, then list their constants in a vector whose length is that count. The list of a compound formula is the concatenation of the lists of its parts, so we next relate positions in a concatenation to positions in each part. Finally we show that a formula without occurrences is, up to a path, a parameter-free formula relabelled into `K`{.Agda}.
<!--zh-->

一条公式提到了哪些常元？对 `con a ∈̇ con a`{.Agda}，自然的答案是单个常元 `a`{.Agda}。但要这样回答，就得先认出两次出现带的是同一个常元，这是常元域 `K`{.Agda} 中的相等问题。`K`{.Agda} 是任意类型，它的相等未必可判定。因此，我们按书写的次序逐次记录常元的出现：上面的公式有两次**[出现]{.term-intro #occurrence}**，都是 `a`{.Agda}。整个过程从不比较两个常元。

我们先计数词项与公式中的出现，再把它们的常元列成长度恰为该计数的向量。复合公式的列表是其各部分列表的拼接，所以接着说明拼接中的位置与各部分中的位置如何对应。最后证明：没有出现的公式，在相差一条路径的意义下，就是一条改名到 `K`{.Agda} 中的无参公式。
<!--ja-->

論理式はどの定数に言及しているのか。`con a ∈̇ con a`{.Agda} なら、答えは定数 `a`{.Agda} 一つに見える。しかしそう答えるには、二つの出現が同じ定数であると見分けなければならない。これは定数域 `K`{.Agda} における等しさの問題であり、`K`{.Agda} は任意の型なので、その等号が決定可能とは限らない。そこで定数を、書かれた順に出現ごとに記録する。上の論理式には**[出現]{.term-intro #occurrence}**が二つあり、どちらも `a`{.Agda} である。二つの定数を比較することは一度もない。

まず項と論理式の出現を数え、次にそれらの定数を、その個数をちょうど長さとするベクトルに並べる。複合論理式のリストは部分のリストの連結なので、続いて連結の中の位置と各部分の中の位置の対応を述べる。最後に、出現を持たない論理式は、パスの違いを除いて、`K`{.Agda} へ改名したパラメータを持たない論理式であることを示す。
<!--/-->

<!--en-->
## Counting occurrences

Every occurrence counts once, wherever it stands: in an atomic formula, in the bounding term of a bounded quantifier, or under any number of binders. Both `con a ∈̇ con a`{.Agda} and `∀̇∈ (con a) (con b ∈̇ var i)`{.Agda} have two occurrences.

**Construction** (`countTm`{.Agda} `countFo`{.Agda}) For a constant domain `K : Type ℓc`{.Agda} and a context length `n`{.Agda}, define the number of constant occurrences in a term and in a formula.

- `countTm`{.Agda} For a term `t : Term K n`{.Agda}, `countTm t : ℕ`{.Agda} is `1`{.Agda} if `t`{.Agda} is a constant and `0`{.Agda} if it is a variable.
- `countFo`{.Agda} For a formula `φ : Formula K n`{.Agda}, `countFo φ : ℕ`{.Agda} adds the counts of the parts of `φ`{.Agda}, left part first.
<!--zh-->
## 计数出现

每次出现都计一次，不论它在哪里：在原子公式中，在有界量词的界定词项中，或者在任意多个约束子之下。`con a ∈̇ con a`{.Agda} 与 `∀̇∈ (con a) (con b ∈̇ var i)`{.Agda} 都有两次出现。

**构造** (`countTm`{.Agda} `countFo`{.Agda}) 给定常元域 `K : Type ℓc`{.Agda} 和语境长度 `n`{.Agda}，定义词项与公式中常元出现的次数。

- `countTm`{.Agda} 给定词项 `t : Term K n`{.Agda}，`countTm t : ℕ`{.Agda} 在 `t`{.Agda} 是常元时为 `1`{.Agda}，是变元时为 `0`{.Agda}。
- `countFo`{.Agda} 给定公式 `φ : Formula K n`{.Agda}，`countFo φ : ℕ`{.Agda} 把 `φ`{.Agda} 各部分的计数相加，左边的部分在前。
<!--ja-->
## 出現を数える

出現は、どこにあっても一回と数える。原子論理式の中でも、有界量化子の範囲を表す項の中でも、いくつの束縛子の下でも同じである。`con a ∈̇ con a`{.Agda} と `∀̇∈ (con a) (con b ∈̇ var i)`{.Agda} は、どちらも出現を二つ持つ。

**構成** (`countTm`{.Agda} `countFo`{.Agda}) 定数域 `K : Type ℓc`{.Agda} と文脈の長さ `n`{.Agda} に対し、項と論理式に含まれる定数の出現の個数を定める。

- `countTm`{.Agda} 項 `t : Term K n`{.Agda} に対し、`countTm t : ℕ`{.Agda} は、`t`{.Agda} が定数なら `1`{.Agda}、変数なら `0`{.Agda} である。
- `countFo`{.Agda} 論理式 `φ : Formula K n`{.Agda} に対し、`countFo φ : ℕ`{.Agda} は `φ`{.Agda} の部分の個数を、左の部分を先にして足し合わせる。
<!--/-->

```agda
countTm : ∀ {ℓc} {K : Type ℓc} {n} → Term K n → ℕ
countTm (con c) = 1
countTm (var i) = 0

countFo : ∀ {ℓc} {K : Type ℓc} {n} → Formula K n → ℕ
```

<!--en-->
An atomic formula adds the counts of its two terms.
<!--zh-->
原子公式把两个词项的计数相加。
<!--ja-->
原子論理式は二つの項の個数を足す。
<!--/-->

```agda
countFo (t ∈̇ u)  = countTm t + countTm u
countFo (t ≐ u)  = countTm t + countTm u
```

<!--en-->
A connective adds the counts of its two subformulas, and `⊥̇`{.Agda} has no occurrence.
<!--zh-->
联结词把两个子公式的计数相加，`⊥̇`{.Agda} 没有出现。
<!--ja-->
結合子は二つの部分論理式の個数を足し、`⊥̇`{.Agda} は出現を持たない。
<!--/-->

```agda
countFo (φ ∧̇ ψ)  = countFo φ + countFo ψ
countFo (φ ∨̇ ψ)  = countFo φ + countFo ψ
countFo (φ ⇒̇ ψ)  = countFo φ + countFo ψ
countFo ⊥̇        = 0
```

<!--en-->
An unbounded quantifier binds a variable but writes no constant, so it keeps the count of its body. A bounded quantifier adds the count of its bounding term in front of the count of its body.
<!--zh-->
无界量词约束一个变元，却不写下常元，所以沿用公式体的计数。有界量词把界定词项的计数加在公式体的计数之前。
<!--ja-->
非有界量化子は変数を束縛するが定数を書かないので、本体の個数をそのまま使う。有界量化子は、範囲を表す項の個数を本体の個数の前に足す。
<!--/-->

```agda
countFo (∃̇ φ)    = countFo φ
countFo (∀̇ φ)    = countFo φ
countFo (∀̇∈ t φ) = countTm t + countFo φ
countFo (∃̇∈ t φ) = countTm t + countFo φ
```

<!--en-->
For the second formula above, the count is `countTm (con a) + countFo (con b ∈̇ var i)`{.Agda}, which computes to `1 + (1 + 0)`{.Agda}, that is, `2`{.Agda}.

## Listing occurrences

Which constant stands at each occurrence? We answer with a vector of length `countFo φ`{.Agda} whose entries are the constants in the order of their occurrences. Its positions are the elements of `Fin (countFo φ)`{.Agda}, one for each occurrence.

Vectors are concatenated by `_++_`{.Agda}, which adds their lengths:

$$\mathbin{+\!\!+}:A^{m}\to A^{n}\to A^{m+n}$$

$$[]\mathbin{+\!\!+}w=w\qquad(a\mathbin{∷}v)\mathbin{+\!\!+}w=a\mathbin{∷}(v\mathbin{+\!\!+}w)$$
<!--zh-->
对上面第二条公式，计数是 `countTm (con a) + countFo (con b ∈̇ var i)`{.Agda}，它计算为 `1 + (1 + 0)`{.Agda}，即 `2`{.Agda}。

## 列出出现

每次出现处是哪个常元？我们用一个长度为 `countFo φ`{.Agda} 的向量回答，其分量是按出现次序排列的常元。它的位置就是 `Fin (countFo φ)`{.Agda} 的元素，每次出现对应一个位置。

向量由 `_++_`{.Agda} 拼接，长度相加：

$$\mathbin{+\!\!+}:A^{m}\to A^{n}\to A^{m+n}$$

$$[]\mathbin{+\!\!+}w=w\qquad(a\mathbin{∷}v)\mathbin{+\!\!+}w=a\mathbin{∷}(v\mathbin{+\!\!+}w)$$
<!--ja-->
上の二つ目の論理式の個数は `countTm (con a) + countFo (con b ∈̇ var i)`{.Agda} であり、これは `1 + (1 + 0)`{.Agda}、すなわち `2`{.Agda} に計算される。

## 出現を並べる

各出現にある定数はどれか。長さ `countFo φ`{.Agda} のベクトルで答える。その成分は、出現の順に並んだ定数である。位置は `Fin (countFo φ)`{.Agda} の元であり、出現一つにつき一つある。

ベクトルは `_++_`{.Agda} で連結され、長さは足し合わされる。

$$\mathbin{+\!\!+}:A^{m}\to A^{n}\to A^{m+n}$$

$$[]\mathbin{+\!\!+}w=w\qquad(a\mathbin{∷}v)\mathbin{+\!\!+}w=a\mathbin{∷}(v\mathbin{+\!\!+}w)$$
<!--/-->

```agda
open import Cubical.Data.Vec using ( _++_ )
```

<!--en-->
The count is defined first because the type of the list names it. Each clause below has the required length by computation. `_++_`{.Agda} adds lengths, so `constantsTm t ++ constantsTm u`{.Agda} has length `countTm t + countTm u`{.Agda}, which is `countFo (t ∈̇ u)`{.Agda} by definition. This is why `countFo`{.Agda} adds its summands in the order in which the list concatenates them. With the summands swapped, the two lengths would agree only through a proof that addition is commutative, not by computation.

**Construction** (`constantsTm`{.Agda} `constantsFo`{.Agda}) For a constant domain `K`{.Agda} and a context length `n`{.Agda}, define the list of constant occurrences in a term and in a formula.

- `constantsTm`{.Agda} For a term `t`{.Agda}, `constantsTm t : Vec K (countTm t)`{.Agda} is `c ∷ []`{.Agda} for `con c`{.Agda} and `[]`{.Agda} for a variable.
- `constantsFo`{.Agda} For a formula `φ`{.Agda}, `constantsFo φ : Vec K (countFo φ)`{.Agda} concatenates the lists of the parts of `φ`{.Agda}, left part first.
<!--zh-->
计数要先定义，因为列表的类型中写着它。下面每条子句的长度都由计算得出。`_++_`{.Agda} 把长度相加，所以 `constantsTm t ++ constantsTm u`{.Agda} 的长度是 `countTm t + countTm u`{.Agda}，按定义这正是 `countFo (t ∈̇ u)`{.Agda}。正因如此，`countFo`{.Agda} 相加的次序与列表拼接的次序相同。若交换两个加数，两个长度就只能借助加法交换律的证明才相等，不再由计算直接相等。

**构造** (`constantsTm`{.Agda} `constantsFo`{.Agda}) 给定常元域 `K`{.Agda} 和语境长度 `n`{.Agda}，定义词项与公式中常元出现的列表。

- `constantsTm`{.Agda} 给定词项 `t`{.Agda}，`constantsTm t : Vec K (countTm t)`{.Agda} 对 `con c`{.Agda} 为 `c ∷ []`{.Agda}，对变元为 `[]`{.Agda}。
- `constantsFo`{.Agda} 给定公式 `φ`{.Agda}，`constantsFo φ : Vec K (countFo φ)`{.Agda} 把 `φ`{.Agda} 各部分的列表拼接起来，左边的部分在前。
<!--ja-->
個数を先に定義するのは、リストの型がそれに言及するからである。以下の各節は、計算によって必要な長さを持つ。`_++_`{.Agda} は長さを足すので、`constantsTm t ++ constantsTm u`{.Agda} の長さは `countTm t + countTm u`{.Agda} であり、定義によりこれが `countFo (t ∈̇ u)`{.Agda} である。`countFo`{.Agda} が、リストを連結する順に加数を足すのはこのためである。加数を入れ替えると、二つの長さは加法の交換律の証明を通してしか一致せず、計算では一致しない。

**構成** (`constantsTm`{.Agda} `constantsFo`{.Agda}) 定数域 `K`{.Agda} と文脈の長さ `n`{.Agda} に対し、項と論理式に含まれる定数の出現のリストを定める。

- `constantsTm`{.Agda} 項 `t`{.Agda} に対し、`constantsTm t : Vec K (countTm t)`{.Agda} は、`con c`{.Agda} なら `c ∷ []`{.Agda}、変数なら `[]`{.Agda} である。
- `constantsFo`{.Agda} 論理式 `φ`{.Agda} に対し、`constantsFo φ : Vec K (countFo φ)`{.Agda} は `φ`{.Agda} の部分のリストを、左の部分を先にして連結する。
<!--/-->

```agda
constantsTm : ∀ {ℓc} {K : Type ℓc} {n} (t : Term K n) → Vec K (countTm t)
constantsTm (con c) = c ∷ []
constantsTm (var i) = []

constantsFo : ∀ {ℓc} {K : Type ℓc} {n} (φ : Formula K n) → Vec K (countFo φ)
```

<!--en-->
An atomic formula concatenates the lists of its two terms.
<!--zh-->
原子公式拼接两个词项的列表。
<!--ja-->
原子論理式は二つの項のリストを連結する。
<!--/-->

```agda
constantsFo (t ∈̇ u)  = constantsTm t ++ constantsTm u
constantsFo (t ≐ u)  = constantsTm t ++ constantsTm u
```

<!--en-->
A connective concatenates the lists of its two subformulas, and `⊥̇`{.Agda} gives the empty vector.
<!--zh-->
联结词拼接两个子公式的列表，`⊥̇`{.Agda} 给出空向量。
<!--ja-->
結合子は二つの部分論理式のリストを連結し、`⊥̇`{.Agda} は空ベクトルを与える。
<!--/-->

```agda
constantsFo (φ ∧̇ ψ)  = constantsFo φ ++ constantsFo ψ
constantsFo (φ ∨̇ ψ)  = constantsFo φ ++ constantsFo ψ
constantsFo (φ ⇒̇ ψ)  = constantsFo φ ++ constantsFo ψ
constantsFo ⊥̇        = []
```

<!--en-->
The quantifiers follow the count: an unbounded quantifier keeps the list of its body, and a bounded quantifier puts the list of its bounding term in front.
<!--zh-->
量词与计数一致：无界量词沿用公式体的列表，有界量词把界定词项的列表放在前面。
<!--ja-->
量化子は個数と同じ形をとる。非有界量化子は本体のリストをそのまま使い、有界量化子は範囲を表す項のリストを前に置く。
<!--/-->

```agda
constantsFo (∃̇ φ)    = constantsFo φ
constantsFo (∀̇ φ)    = constantsFo φ
constantsFo (∀̇∈ t φ) = constantsTm t ++ constantsFo φ
constantsFo (∃̇∈ t φ) = constantsTm t ++ constantsFo φ
```

<!--en-->
For `∀̇∈ (con a) (con b ∈̇ var i)`{.Agda} the list is `(a ∷ []) ++ ((b ∷ []) ++ [])`{.Agda}, which computes to `a ∷ b ∷ []`{.Agda}. For `con a ∈̇ con a`{.Agda} it is `a ∷ a ∷ []`{.Agda}: the same constant stands at two positions.

## Positions in a concatenation

The list of `φ ∧̇ ψ`{.Agda} is `constantsFo φ ++ constantsFo ψ`{.Agda}. An occurrence in `φ`{.Agda} has a position in the list of `φ`{.Agda}. Which position does it have in the whole list, and does the whole list hold the same constant there? The same questions arise for an occurrence in `ψ`{.Agda}. We answer them for arbitrary vectors `p : Vec A a`{.Agda} and `q : Vec A b`{.Agda}. We first send the positions of `p`{.Agda} and of `q`{.Agda} to positions of `p ++ q`{.Agda}, then prove that `p ++ q`{.Agda} holds the same entries at the positions reached, and finally show that reading an entry commutes with `map`{.Agda}.

**Construction** (`padRight`{.Agda} `padLeft`{.Agda}) For natural numbers `a`{.Agda} and `b`{.Agda}, define the two embeddings of indices into `Fin (a + b)`{.Agda}.

- `padRight`{.Agda} For an index `i : Fin a`{.Agda}, `padRight b i : Fin (a + b)`{.Agda} keeps the index of the left part in place, with `b`{.Agda} positions added on its right.
- `padLeft`{.Agda} For an index `j : Fin b`{.Agda}, `padLeft a j : Fin (a + b)`{.Agda} moves the index of the right part past the `a`{.Agda} positions added on its left.

In each map the explicit number is the one that the index does not determine: an index in `Fin a`{.Agda} fixes `a`{.Agda} but not `b`{.Agda}, and an index in `Fin b`{.Agda} fixes `b`{.Agda} but not `a`{.Agda}. Both recursions follow the computation of `a + b`{.Agda}, in which `suc a + b`{.Agda} is `suc (a + b)`{.Agda}. Hence `padRight`{.Agda} recurses on the index: `zero`{.Agda} stays `zero`{.Agda}, and `suc i`{.Agda} becomes `suc (padRight b i)`{.Agda}.
<!--zh-->
对 `∀̇∈ (con a) (con b ∈̇ var i)`{.Agda}，列表是 `(a ∷ []) ++ ((b ∷ []) ++ [])`{.Agda}，它计算为 `a ∷ b ∷ []`{.Agda}。对 `con a ∈̇ con a`{.Agda}，列表是 `a ∷ a ∷ []`{.Agda}：同一个常元占据两个位置。

## 拼接中的位置

`φ ∧̇ ψ`{.Agda} 的列表是 `constantsFo φ ++ constantsFo ψ`{.Agda}。`φ`{.Agda} 中的一次出现在 `φ`{.Agda} 的列表中有一个位置。它在整个列表中位于何处？整个列表在那里存放的还是同一个常元吗？对 `ψ`{.Agda} 中的出现也有同样的问题。我们对任意向量 `p : Vec A a`{.Agda} 与 `q : Vec A b`{.Agda} 回答这些问题：先把 `p`{.Agda} 和 `q`{.Agda} 的位置送到 `p ++ q`{.Agda} 的位置，再证明 `p ++ q`{.Agda} 在所到的位置存放相同的分量，最后说明读取分量与 `map`{.Agda} 可以交换。

**构造** (`padRight`{.Agda} `padLeft`{.Agda}) 给定自然数 `a`{.Agda} 和 `b`{.Agda}，定义把索引嵌入 `Fin (a + b)`{.Agda} 的两个映射。

- `padRight`{.Agda} 给定索引 `i : Fin a`{.Agda}，`padRight b i : Fin (a + b)`{.Agda} 保持左段索引的位置不变，并在其右侧补上 `b`{.Agda} 个位置。
- `padLeft`{.Agda} 给定索引 `j : Fin b`{.Agda}，`padLeft a j : Fin (a + b)`{.Agda} 把右段的索引移过左侧补上的 `a`{.Agda} 个位置。

两个映射中显式给出的数，都是索引本身确定不了的那个数：`Fin a`{.Agda} 中的索引确定 `a`{.Agda}，却不确定 `b`{.Agda}；`Fin b`{.Agda} 中的索引确定 `b`{.Agda}，却不确定 `a`{.Agda}。两个递归都跟随 `a + b`{.Agda} 的计算，其中 `suc a + b`{.Agda} 就是 `suc (a + b)`{.Agda}。因此 `padRight`{.Agda} 对索引递归：`zero`{.Agda} 仍是 `zero`{.Agda}，`suc i`{.Agda} 变为 `suc (padRight b i)`{.Agda}。
<!--ja-->
`∀̇∈ (con a) (con b ∈̇ var i)`{.Agda} のリストは `(a ∷ []) ++ ((b ∷ []) ++ [])`{.Agda} であり、これは `a ∷ b ∷ []`{.Agda} に計算される。`con a ∈̇ con a`{.Agda} のリストは `a ∷ a ∷ []`{.Agda} で、同じ定数が二つの位置を占める。

## 連結の中の位置

`φ ∧̇ ψ`{.Agda} のリストは `constantsFo φ ++ constantsFo ψ`{.Agda} である。`φ`{.Agda} の中の出現は、`φ`{.Agda} のリストに位置を持つ。リスト全体ではどの位置にあり、全体のリストはそこに同じ定数を保持しているだろうか。`ψ`{.Agda} の中の出現についても同じ問いが生じる。任意のベクトル `p : Vec A a`{.Agda} と `q : Vec A b`{.Agda} について、これらに答える。まず `p`{.Agda} と `q`{.Agda} の位置を `p ++ q`{.Agda} の位置へ送り、次に `p ++ q`{.Agda} が送り先に同じ成分を保持することを証明し、最後に成分の参照が `map`{.Agda} と交換することを示す。

**構成** (`padRight`{.Agda} `padLeft`{.Agda}) 自然数 `a`{.Agda} と `b`{.Agda} に対し、添字を `Fin (a + b)`{.Agda} へ埋め込む二つの写像を定める。

- `padRight`{.Agda} 添字 `i : Fin a`{.Agda} に対し、`padRight b i : Fin (a + b)`{.Agda} は左側の添字をその場に保ち、その右に `b`{.Agda} 個の位置を補う。
- `padLeft`{.Agda} 添字 `j : Fin b`{.Agda} に対し、`padLeft a j : Fin (a + b)`{.Agda} は右側の添字を、左に補った `a`{.Agda} 個の位置の先へ移す。

どちらの写像でも、明示的に与える数は、添字からは決まらない方の数である。`Fin a`{.Agda} の添字は `a`{.Agda} を決めるが `b`{.Agda} を決めず、`Fin b`{.Agda} の添字は `b`{.Agda} を決めるが `a`{.Agda} を決めない。二つの再帰はどちらも `a + b`{.Agda} の計算に従い、そこでは `suc a + b`{.Agda} は `suc (a + b)`{.Agda} である。したがって `padRight`{.Agda} は添字について再帰する。`zero`{.Agda} は `zero`{.Agda} のままで、`suc i`{.Agda} は `suc (padRight b i)`{.Agda} になる。
<!--/-->

```agda
padRight : ∀ {a} b → Fin a → Fin (a + b)
padRight b zero    = zero
padRight b (suc i) = suc (padRight b i)

padLeft : ∀ a {b} → Fin b → Fin (a + b)
```

<!--en-->
`padLeft`{.Agda} recurses on `a`{.Agda}. With no position on the left, `0 + b`{.Agda} computes to `b`{.Agda}, and `j`{.Agda} is already a position of the result. Each position added on the left adds one `suc`{.Agda}.
<!--zh-->
`padLeft`{.Agda} 对 `a`{.Agda} 递归。左侧没有位置时，`0 + b`{.Agda} 计算为 `b`{.Agda}，`j`{.Agda} 已是结果中的位置。左侧每多一个位置，就多一层 `suc`{.Agda}。
<!--ja-->
`padLeft`{.Agda} は `a`{.Agda} について再帰する。左に位置がなければ `0 + b`{.Agda} は `b`{.Agda} に計算され、`j`{.Agda} はすでに結果の位置である。左の位置が一つ増えるごとに `suc`{.Agda} が一つ加わる。
<!--/-->

```agda
padLeft 0    j = j
padLeft (suc a) j = suc (padLeft a j)
```

<!--en-->
In the figure, `a`{.Agda} is `2`{.Agda} and `b`{.Agda} is `3`{.Agda}; the vector `p`{.Agda} holds $x_0, x_1$ and `q`{.Agda} holds $y_0, y_1, y_2$. The upper boxes are `Fin 2`{.Agda} and `Fin 3`{.Agda}, and the lower box is `Fin 5`{.Agda}. Each index is labelled with the entry it reads: in `p`{.Agda} at the upper left, in `q`{.Agda} at the upper right, and in `p ++ q`{.Agda} below. The line above the boxes names the arrows: `padRight 3`{.Agda} on the left and `padLeft 2`{.Agda} on the right.
<!--zh-->
图中的 `a`{.Agda} 取 `2`{.Agda}，`b`{.Agda} 取 `3`{.Agda}；向量 `p`{.Agda} 存放 $x_0, x_1$，`q`{.Agda} 存放 $y_0, y_1, y_2$。上方两个框是 `Fin 2`{.Agda} 与 `Fin 3`{.Agda}，下方的框是 `Fin 5`{.Agda}。每个索引旁标出它读到的分量：左上读 `p`{.Agda}，右上读 `q`{.Agda}，下方读 `p ++ q`{.Agda}。框上方的一行标出箭头：左边一组是 `padRight 3`{.Agda}，右边一组是 `padLeft 2`{.Agda}。
<!--ja-->
図中の `a`{.Agda} は `2`{.Agda}、`b`{.Agda} は `3`{.Agda} であり、ベクトル `p`{.Agda} は $x_0, x_1$ を、`q`{.Agda} は $y_0, y_1, y_2$ を保持する。上の二つの枠は `Fin 2`{.Agda} と `Fin 3`{.Agda}、下の枠は `Fin 5`{.Agda} である。各添字には、それが読む成分を添えてある。左上は `p`{.Agda}、右上は `q`{.Agda}、下は `p ++ q`{.Agda} を読む。枠の上の行が矢印を示す。左の組は `padRight 3`{.Agda}、右の組は `padLeft 2`{.Agda} である。
<!--/-->

<figure class="book-diagram path-figure" id="fig-concatenation-positions" aria-describedby="fig-concatenation-positions-caption">
<div class="diagram-framed">
<div class="diagram-indexed">

$$\mathsf{padRight}\;3\qquad\qquad\mathsf{padLeft}\;2$$

<div class="path-stage diagram-compact-stage" style="aspect-ratio:440/365">
<svg viewBox="0 0 440 365" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="20" y="15" width="155" height="130"/>
<rect class="diagram-space-shape" x="185" y="15" width="235" height="130"/>
<rect class="diagram-space-shape" x="20" y="220" width="400" height="130"/>
<path class="diagram-map-line" d="M60 132 L60 228"/>
<path class="diagram-map-tip" d="M56 221 L60 228 L64 221"/>
<path class="diagram-map-line" d="M140 132 L140 228"/>
<path class="diagram-map-tip" d="M136 221 L140 228 L144 221"/>
<path class="diagram-map-line" d="M220 132 L220 228"/>
<path class="diagram-map-tip" d="M216 221 L220 228 L224 221"/>
<path class="diagram-map-line" d="M300 132 L300 228"/>
<path class="diagram-map-tip" d="M296 221 L300 228 L304 221"/>
<path class="diagram-map-line" d="M380 132 L380 228"/>
<path class="diagram-map-tip" d="M376 221 L380 228 L384 221"/>
<circle class="diagram-point" cx="60" cy="128" r="4"/>
<circle class="diagram-point" cx="140" cy="128" r="4"/>
<circle class="diagram-point" cx="220" cy="128" r="4"/>
<circle class="diagram-point" cx="300" cy="128" r="4"/>
<circle class="diagram-point" cx="380" cy="128" r="4"/>
<circle class="diagram-point" cx="60" cy="232" r="4"/>
<circle class="diagram-point" cx="140" cy="232" r="4"/>
<circle class="diagram-point" cx="220" cy="232" r="4"/>
<circle class="diagram-point" cx="300" cy="232" r="4"/>
<circle class="diagram-point" cx="380" cy="232" r="4"/>
</svg>
<span class="path-label" style="left:22.16%;top:9.86%">$\operatorname{Fin}(2)$</span>
<span class="path-label" style="left:68.75%;top:9.86%">$\operatorname{Fin}(3)$</span>
<span class="path-label" style="left:13.64%;top:18.63%">$x_0$</span>
<span class="path-label" style="left:31.82%;top:18.63%">$x_1$</span>
<span class="path-label" style="left:50%;top:18.63%">$y_0$</span>
<span class="path-label" style="left:68.18%;top:18.63%">$y_1$</span>
<span class="path-label" style="left:86.36%;top:18.63%">$y_2$</span>
<span class="path-label" style="left:13.64%;top:26.85%">$0$</span>
<span class="path-label" style="left:31.82%;top:26.85%">$1$</span>
<span class="path-label" style="left:50%;top:26.85%">$0$</span>
<span class="path-label" style="left:68.18%;top:26.85%">$1$</span>
<span class="path-label" style="left:86.36%;top:26.85%">$2$</span>
<span class="path-label" style="left:13.64%;top:71.78%">$0$</span>
<span class="path-label" style="left:31.82%;top:71.78%">$1$</span>
<span class="path-label" style="left:50%;top:71.78%">$2$</span>
<span class="path-label" style="left:68.18%;top:71.78%">$3$</span>
<span class="path-label" style="left:86.36%;top:71.78%">$4$</span>
<span class="path-label" style="left:13.64%;top:80%">$x_0$</span>
<span class="path-label" style="left:31.82%;top:80%">$x_1$</span>
<span class="path-label" style="left:50%;top:80%">$y_0$</span>
<span class="path-label" style="left:68.18%;top:80%">$y_1$</span>
<span class="path-label" style="left:86.36%;top:80%">$y_2$</span>
<span class="path-label" style="left:50%;top:89.32%">$\operatorname{Fin}(5)$</span>
</div>
</div>
</div>
<figcaption id="fig-concatenation-positions-caption">
<!--en-->
`padRight 3`{.Agda} keeps the indices of `p`{.Agda} and `padLeft 2`{.Agda} shifts those of `q`{.Agda} by two; either way, `p ++ q`{.Agda} holds the same entry at the image
<!--zh-->
`padRight 3`{.Agda} 保持 `p`{.Agda} 的索引，`padLeft 2`{.Agda} 把 `q`{.Agda} 的索引后移两位；无论哪种情形，`p ++ q`{.Agda} 在像处存放相同的分量
<!--ja-->
`padRight 3`{.Agda} は `p`{.Agda} の添字を保ち、`padLeft 2`{.Agda} は `q`{.Agda} の添字を二つずらす。どちらの場合も、`p ++ q`{.Agda} は像の位置に同じ成分を保持する
<!--/-->
</figcaption>
</figure>

<!--en-->
**Lemma** (`lookup-padRight`{.Agda}) For vectors `p : Vec A a`{.Agda} and `q : Vec A b`{.Agda} and an index `i : Fin a`{.Agda}, the entry of `p ++ q`{.Agda} at `padRight b i`{.Agda} is the entry of `p`{.Agda} at `i`{.Agda}.
<!--zh-->
**引理** (`lookup-padRight`{.Agda}) 给定向量 `p : Vec A a`{.Agda}、`q : Vec A b`{.Agda} 和索引 `i : Fin a`{.Agda}，`p ++ q`{.Agda} 在 `padRight b i`{.Agda} 处的分量就是 `p`{.Agda} 在 `i`{.Agda} 处的分量。
<!--ja-->
**補題** (`lookup-padRight`{.Agda}) ベクトル `p : Vec A a`{.Agda}、`q : Vec A b`{.Agda} と添字 `i : Fin a`{.Agda} に対し、`p ++ q`{.Agda} の `padRight b i`{.Agda} における成分は、`p`{.Agda} の `i`{.Agda} における成分である。
<!--/-->

```agda
lookup-padRight : ∀ {ℓa} {A : Type ℓa} {a b} (p : Vec A a) (q : Vec A b) (i : Fin a)
                → lookup (padRight b i) (p ++ q) ≡ lookup i p
```

<!--en-->
**Proof** Split on `p`{.Agda} and `i`{.Agda} together. If `p`{.Agda} is `[]`{.Agda}, the type `Fin 0`{.Agda} has no element, and there is no case. If `p`{.Agda} is `x ∷ p`{.Agda}, then `(x ∷ p) ++ q`{.Agda} computes to `x ∷ (p ++ q)`{.Agda}. For the index `zero`{.Agda}, both sides read `x`{.Agda}, and the path is `refl`{.Agda}. For `suc i`{.Agda}, both lookups pass over `x`{.Agda}, so the goal becomes `lookup (padRight b i) (p ++ q) ≡ lookup i p`{.Agda}, the induction hypothesis.
<!--zh-->
**证明** 对 `p`{.Agda} 与 `i`{.Agda} 一起分情形。若 `p`{.Agda} 为 `[]`{.Agda}，则 `Fin 0`{.Agda} 没有元素，没有需要处理的情形。若 `p`{.Agda} 为 `x ∷ p`{.Agda}，则 `(x ∷ p) ++ q`{.Agda} 计算为 `x ∷ (p ++ q)`{.Agda}。索引为 `zero`{.Agda} 时，两边都读到 `x`{.Agda}，路径是 `refl`{.Agda}。索引为 `suc i`{.Agda} 时，两次查找都越过 `x`{.Agda}，所以目标化为 `lookup (padRight b i) (p ++ q) ≡ lookup i p`{.Agda}，即归纳假设。
<!--ja-->
**証明** `p`{.Agda} と `i`{.Agda} について同時に場合分けする。`p`{.Agda} が `[]`{.Agda} なら `Fin 0`{.Agda} は元を持たず、扱う場合はない。`p`{.Agda} が `x ∷ p`{.Agda} なら、`(x ∷ p) ++ q`{.Agda} は `x ∷ (p ++ q)`{.Agda} に計算される。添字が `zero`{.Agda} なら両辺とも `x`{.Agda} を読み、パスは `refl`{.Agda} である。添字が `suc i`{.Agda} なら二つの参照はどちらも `x`{.Agda} を飛ばすので、ゴールは `lookup (padRight b i) (p ++ q) ≡ lookup i p`{.Agda}、すなわち帰納法の仮定となる。
<!--/-->

```agda
lookup-padRight []      q ()
lookup-padRight (x ∷ p) q zero    = refl
lookup-padRight (x ∷ p) q (suc i) = lookup-padRight p q i
```

<!--en-->
**Lemma** (`lookup-padLeft`{.Agda}) For a number `a`{.Agda}, vectors `p : Vec A a`{.Agda} and `q : Vec A b`{.Agda} and an index `j : Fin b`{.Agda}, the entry of `p ++ q`{.Agda} at `padLeft a j`{.Agda} is the entry of `q`{.Agda} at `j`{.Agda}.
<!--zh-->
**引理** (`lookup-padLeft`{.Agda}) 给定数 `a`{.Agda}、向量 `p : Vec A a`{.Agda}、`q : Vec A b`{.Agda} 和索引 `j : Fin b`{.Agda}，`p ++ q`{.Agda} 在 `padLeft a j`{.Agda} 处的分量就是 `q`{.Agda} 在 `j`{.Agda} 处的分量。
<!--ja-->
**補題** (`lookup-padLeft`{.Agda}) 数 `a`{.Agda}、ベクトル `p : Vec A a`{.Agda}、`q : Vec A b`{.Agda} と添字 `j : Fin b`{.Agda} に対し、`p ++ q`{.Agda} の `padLeft a j`{.Agda} における成分は、`q`{.Agda} の `j`{.Agda} における成分である。
<!--/-->

```agda
lookup-padLeft : ∀ {ℓa} {A : Type ℓa} a {b} (p : Vec A a) (q : Vec A b) (j : Fin b)
               → lookup (padLeft a j) (p ++ q) ≡ lookup j q
```

<!--en-->
**Proof** Split on `a`{.Agda} and `p`{.Agda} together. If `a`{.Agda} is `0`{.Agda}, then `p`{.Agda} is `[]`{.Agda}; `padLeft 0 j`{.Agda} is `j`{.Agda} and `[] ++ q`{.Agda} is `q`{.Agda}, so both sides are `lookup j q`{.Agda}, and the path is `refl`{.Agda}. If `a`{.Agda} is `suc a`{.Agda} and `p`{.Agda} is `x ∷ p`{.Agda}, the left side reads `x ∷ (p ++ q)`{.Agda} at `suc (padLeft a j)`{.Agda}, that is, `p ++ q`{.Agda} at `padLeft a j`{.Agda}; the goal is the induction hypothesis. Thus each part of `p ++ q`{.Agda} keeps its entries at the positions given by `padRight`{.Agda} and `padLeft`{.Agda}.
<!--zh-->
**证明** 对 `a`{.Agda} 与 `p`{.Agda} 一起分情形。若 `a`{.Agda} 为 `0`{.Agda}，则 `p`{.Agda} 为 `[]`{.Agda}；`padLeft 0 j`{.Agda} 就是 `j`{.Agda}，`[] ++ q`{.Agda} 就是 `q`{.Agda}，所以两边都是 `lookup j q`{.Agda}，路径是 `refl`{.Agda}。若 `a`{.Agda} 为 `suc a`{.Agda} 且 `p`{.Agda} 为 `x ∷ p`{.Agda}，左边在 `suc (padLeft a j)`{.Agda} 处读 `x ∷ (p ++ q)`{.Agda}，也就是在 `padLeft a j`{.Agda} 处读 `p ++ q`{.Agda}，目标即为归纳假设。因此，`p ++ q`{.Agda} 的每一段都在 `padRight`{.Agda} 或 `padLeft`{.Agda} 给出的位置上保留原来的分量。
<!--ja-->
**証明** `a`{.Agda} と `p`{.Agda} について同時に場合分けする。`a`{.Agda} が `0`{.Agda} なら `p`{.Agda} は `[]`{.Agda} である。`padLeft 0 j`{.Agda} は `j`{.Agda}、`[] ++ q`{.Agda} は `q`{.Agda} なので、両辺とも `lookup j q`{.Agda} となり、パスは `refl`{.Agda} である。`a`{.Agda} が `suc a`{.Agda} で `p`{.Agda} が `x ∷ p`{.Agda} なら、左辺は `x ∷ (p ++ q)`{.Agda} を `suc (padLeft a j)`{.Agda} で読む。これは `p ++ q`{.Agda} を `padLeft a j`{.Agda} で読むことであり、ゴールは帰納法の仮定となる。したがって `p ++ q`{.Agda} の各部分は、`padRight`{.Agda} と `padLeft`{.Agda} が与える位置に元の成分を保つ。
<!--/-->

```agda
lookup-padLeft 0    []      q j = refl
lookup-padLeft (suc a) (x ∷ p) q j = lookup-padLeft a p q j
```

<!--en-->
If a function `f`{.Agda} is applied to every entry, for instance to every constant of a list, what does a position then hold?

**Lemma** (`lookup-map`{.Agda}) For a function `f : A → B`{.Agda}, a vector `v : Vec A n`{.Agda} and an index `j : Fin n`{.Agda}, the entry of `map f v`{.Agda} at `j`{.Agda} is `f (lookup j v)`{.Agda}.
<!--zh-->
若对每个分量施加同一个函数 `f`{.Agda}，例如对列表中的每个常元，某个位置上存放的又是什么？

**引理** (`lookup-map`{.Agda}) 给定函数 `f : A → B`{.Agda}、向量 `v : Vec A n`{.Agda} 和索引 `j : Fin n`{.Agda}，`map f v`{.Agda} 在 `j`{.Agda} 处的分量是 `f (lookup j v)`{.Agda}。
<!--ja-->
各成分に、たとえばリストの各定数に、同じ関数 `f`{.Agda} を施すと、ある位置には何が入るだろうか。

**補題** (`lookup-map`{.Agda}) 関数 `f : A → B`{.Agda}、ベクトル `v : Vec A n`{.Agda} と添字 `j : Fin n`{.Agda} に対し、`map f v`{.Agda} の `j`{.Agda} における成分は `f (lookup j v)`{.Agda} である。
<!--/-->

```agda
lookup-map : ∀ {ℓa ℓb} {A : Type ℓa} {B : Type ℓb} {n}
             (f : A → B) (v : Vec A n) (j : Fin n)
           → lookup j (map f v) ≡ f (lookup j v)
```

<!--en-->
**Proof** Split on `v`{.Agda} and `j`{.Agda}, as for `lookup-padRight`{.Agda}. The empty vector has no index. For `x ∷ v`{.Agda}, `map f (x ∷ v)`{.Agda} computes to `f x ∷ map f v`{.Agda}: at `zero`{.Agda} both sides are `f x`{.Agda}, and at `suc j`{.Agda} the goal is the induction hypothesis for `v`{.Agda}.
<!--zh-->
**证明** 与 `lookup-padRight`{.Agda} 一样，对 `v`{.Agda} 与 `j`{.Agda} 分情形。空向量没有索引。对 `x ∷ v`{.Agda}，`map f (x ∷ v)`{.Agda} 计算为 `f x ∷ map f v`{.Agda}：在 `zero`{.Agda} 处两边都是 `f x`{.Agda}，在 `suc j`{.Agda} 处目标是关于 `v`{.Agda} 的归纳假设。
<!--ja-->
**証明** `lookup-padRight`{.Agda} と同じく、`v`{.Agda} と `j`{.Agda} について場合分けする。空ベクトルは添字を持たない。`x ∷ v`{.Agda} では `map f (x ∷ v)`{.Agda} が `f x ∷ map f v`{.Agda} に計算されるので、`zero`{.Agda} では両辺とも `f x`{.Agda} であり、`suc j`{.Agda} ではゴールは `v`{.Agda} についての帰納法の仮定である。
<!--/-->

```agda
lookup-map f []      ()
lookup-map f (x ∷ v) zero    = refl
lookup-map f (x ∷ v) (suc j) = lookup-map f v j
```

<!--en-->
## Formulas with no constant occurrences

What does a count of zero say about a formula? No constant is written in it, so every term in it is a variable. Such a formula still has type `Formula K n`{.Agda}, but it makes no use of `K`{.Agda}. We rebuild it as a parameter-free formula over the empty constant domain `⊥*`{.Agda}, and prove that relabelling the result back into `K`{.Agda} along `⊥*-rec`{.Agda} returns the original. This relabelling `mapFo ⊥*-rec`{.Agda} is [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda}. No decidable equality on `K`{.Agda} is needed, because no constant is ever compared.

We fix `K : Type ℓ`{.Agda} in the submodule `ZeroOccurrences`{.Agda}. In it, we first split a zero count of a compound formula into zero counts of its parts, then rebuild terms and formulas over `⊥*`{.Agda}, and finally prove that relabelling back returns the original.
<!--zh-->
## 无常元出现的公式

计数为零说明了公式的什么？公式中没有写下任何常元，因此其中的词项都是变元。这样的公式仍属于 `Formula K n`{.Agda}，却用不到 `K`{.Agda}。我们在空常元域 `⊥*`{.Agda} 上把它重建为无参公式，并证明沿 `⊥*-rec`{.Agda} 把结果改名回 `K`{.Agda} 后得到原公式。这个改名 `mapFo ⊥*-rec`{.Agda} 正是 [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda}。由于从不比较常元，全程不需要 `K`{.Agda} 上的可判定相等。

我们在子模块 `ZeroOccurrences`{.Agda} 中固定 `K : Type ℓ`{.Agda}。在其中，先把复合公式的零计数拆成各部分的零计数，再在 `⊥*`{.Agda} 上重建词项与公式，最后证明改名回去即得原来的词项与公式。
<!--ja-->
## 定数が出現しない論理式

個数が零であることは、論理式について何を述べるのか。論理式には定数が一つも書かれていないので、その中の項はすべて変数である。このような論理式は `Formula K n`{.Agda} 型のままだが、`K`{.Agda} を使っていない。そこで、空の定数域 `⊥*`{.Agda} の上にパラメータを持たない論理式として組み立て直し、結果を `⊥*-rec`{.Agda} に沿って `K`{.Agda} へ改名し戻すと元の論理式が得られることを証明する。この改名 `mapFo ⊥*-rec`{.Agda} は [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda} である。定数を比較することはないので、`K`{.Agda} 上の決定可能な等号は要らない。

`K : Type ℓ`{.Agda} は部分モジュール `ZeroOccurrences`{.Agda} で固定する。その中で、まず複合論理式の零の個数を部分の零の個数に分け、次に項と論理式を `⊥*`{.Agda} の上に組み立て直し、最後に改名し戻すと元に戻ることを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ZeroOccurrences {ℓ : Level} (K : Type ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The count of a compound formula is the sum of the counts of its parts, so a zero count has to be split into zero counts of the parts. A sum of natural numbers is zero only when both summands are. A natural number of the form `suc n`{.Agda} is never `0`{.Agda}: `snotz`{.Agda} turns a path `suc n ≡ 0`{.Agda} into an element of `⊥₀`{.Agda}.
<!--zh-->
复合公式的计数是各部分计数之和，所以零计数必须拆成各部分的零计数。自然数之和为零时，两个加数都为零。形如 `suc n`{.Agda} 的自然数永远不是 `0`{.Agda}：`snotz`{.Agda} 把路径 `suc n ≡ 0`{.Agda} 变成 `⊥₀`{.Agda} 的元素。
<!--ja-->
複合論理式の個数は部分の個数の和なので、零の個数は部分の零の個数に分けなければならない。自然数の和が零なら、二つの加数はどちらも零である。`suc n`{.Agda} の形の自然数は決して `0`{.Agda} にならない。`snotz`{.Agda} はパス `suc n ≡ 0`{.Agda} を `⊥₀`{.Agda} の元に変える。
<!--/-->

```agda
  open import Cubical.Data.Nat using ( snotz )
```

<!--en-->
**Construction** (`plus-zero-l`{.Agda} `plus-zero-r`{.Agda}) For natural numbers `a`{.Agda} and `b`{.Agda} and a path `p : a + b ≡ 0`{.Agda}, construct a path to `0`{.Agda} for each summand.

- `plus-zero-l`{.Agda} gives `a ≡ 0`{.Agda}.
- `plus-zero-r`{.Agda} gives `b ≡ 0`{.Agda}.

Both split on `a`{.Agda}, an implicit argument. If `a`{.Agda} is `0`{.Agda}, then `0 + b`{.Agda} computes to `b`{.Agda}: the first goal `0 ≡ 0`{.Agda} is `refl`{.Agda}, and the second goal `b ≡ 0`{.Agda} is `p`{.Agda} itself. If `a`{.Agda} is `suc a`{.Agda}, then `suc a + b`{.Agda} computes to `suc (a + b)`{.Agda}, so `p`{.Agda} is a path from a number of the form `suc n`{.Agda} to `0`{.Agda}. `snotz p`{.Agda} is then an element of `⊥₀`{.Agda}, from which `⊥₀-rec`{.Agda} gives either goal. They are private to this chapter.
<!--zh-->
**构造** (`plus-zero-l`{.Agda} `plus-zero-r`{.Agda}) 给定自然数 `a`{.Agda}、`b`{.Agda} 和路径 `p : a + b ≡ 0`{.Agda}，为每个加数构造到 `0`{.Agda} 的路径。

- `plus-zero-l`{.Agda} 给出 `a ≡ 0`{.Agda}。
- `plus-zero-r`{.Agda} 给出 `b ≡ 0`{.Agda}。

两者都对隐式参数 `a`{.Agda} 分情形。若 `a`{.Agda} 为 `0`{.Agda}，则 `0 + b`{.Agda} 计算为 `b`{.Agda}：第一个目标 `0 ≡ 0`{.Agda} 由 `refl`{.Agda} 给出，第二个目标 `b ≡ 0`{.Agda} 就是 `p`{.Agda} 本身。若 `a`{.Agda} 为 `suc a`{.Agda}，则 `suc a + b`{.Agda} 计算为 `suc (a + b)`{.Agda}，`p`{.Agda} 便是从形如 `suc n`{.Agda} 的数到 `0`{.Agda} 的路径。于是 `snotz p`{.Agda} 是 `⊥₀`{.Agda} 的元素，`⊥₀-rec`{.Agda} 由它给出任一目标。它们是本章私有的。
<!--ja-->
**構成** (`plus-zero-l`{.Agda} `plus-zero-r`{.Agda}) 自然数 `a`{.Agda}、`b`{.Agda} とパス `p : a + b ≡ 0`{.Agda} に対し、各加数から `0`{.Agda} へのパスを構成する。

- `plus-zero-l`{.Agda} は `a ≡ 0`{.Agda} を与える。
- `plus-zero-r`{.Agda} は `b ≡ 0`{.Agda} を与える。

どちらも暗黙の引数 `a`{.Agda} について場合分けする。`a`{.Agda} が `0`{.Agda} なら `0 + b`{.Agda} は `b`{.Agda} に計算される。一つ目のゴール `0 ≡ 0`{.Agda} は `refl`{.Agda} で、二つ目のゴール `b ≡ 0`{.Agda} は `p`{.Agda} そのものである。`a`{.Agda} が `suc a`{.Agda} なら `suc a + b`{.Agda} は `suc (a + b)`{.Agda} に計算されるので、`p`{.Agda} は `suc n`{.Agda} の形の数から `0`{.Agda} へのパスである。このとき `snotz p`{.Agda} は `⊥₀`{.Agda} の元であり、`⊥₀-rec`{.Agda} がそこからどちらのゴールも与える。どちらも本章の中で非公開である。
<!--/-->

```agda
  private
    plus-zero-l : {a b : ℕ} → a + b ≡ 0 → a ≡ 0
    plus-zero-l {0} {b} p = refl
    plus-zero-l {suc a} {b} p = ⊥₀-rec (snotz p)
```

<!--en-->
`plus-zero-r`{.Agda} splits on `a`{.Agda} in the same way.
<!--zh-->
`plus-zero-r`{.Agda} 以同样方式对 `a`{.Agda} 分情形。
<!--ja-->
`plus-zero-r`{.Agda} も同じように `a`{.Agda} について場合分けする。
<!--/-->

```agda
    plus-zero-r : {a b : ℕ} → a + b ≡ 0 → b ≡ 0
    plus-zero-r {0} {b} p = p
    plus-zero-r {suc a} {b} p = ⊥₀-rec (snotz p)
```

<!--en-->
**Construction** (`eraseTm`{.Agda} `erase`{.Agda}) For a context length `n`{.Agda}, define the rebuilding over `⊥*`{.Agda} of a term and of a formula with count zero.

- `eraseTm`{.Agda} For a term `t : Term K n`{.Agda} and a path `p : countTm t ≡ 0`{.Agda}, `eraseTm t p : Term ⊥* n`{.Agda} keeps a variable `var i`{.Agda} unchanged. For a constant `con a`{.Agda}, `countTm (con a)`{.Agda} is `1`{.Agda}, so `p`{.Agda} is a path `1 ≡ 0`{.Agda}; `snotz p`{.Agda} refutes it, and `⊥₀-rec`{.Agda} gives the required term.
- `erase`{.Agda} For a formula `φ : Formula K n`{.Agda} and a path `p : countFo φ ≡ 0`{.Agda}, `erase φ p : Formula ⊥* n`{.Agda} applies the constructor of `φ`{.Agda} to the rebuilt parts.
<!--zh-->
**构造** (`eraseTm`{.Agda} `erase`{.Agda}) 给定语境长度 `n`{.Agda}，定义计数为零的词项与公式在 `⊥*`{.Agda} 上的重建。

- `eraseTm`{.Agda} 给定词项 `t : Term K n`{.Agda} 和路径 `p : countTm t ≡ 0`{.Agda}，`eraseTm t p : Term ⊥* n`{.Agda} 保持变元 `var i`{.Agda} 不变。对常元 `con a`{.Agda}，`countTm (con a)`{.Agda} 为 `1`{.Agda}，`p`{.Agda} 便是路径 `1 ≡ 0`{.Agda}；`snotz p`{.Agda} 反驳它，`⊥₀-rec`{.Agda} 给出所需的词项。
- `erase`{.Agda} 给定公式 `φ : Formula K n`{.Agda} 和路径 `p : countFo φ ≡ 0`{.Agda}，`erase φ p : Formula ⊥* n`{.Agda} 把 `φ`{.Agda} 的构造子施加于重建后的各部分。
<!--ja-->
**構成** (`eraseTm`{.Agda} `erase`{.Agda}) 文脈の長さ `n`{.Agda} に対し、個数が零の項と論理式を `⊥*`{.Agda} の上に組み立て直す。

- `eraseTm`{.Agda} 項 `t : Term K n`{.Agda} とパス `p : countTm t ≡ 0`{.Agda} に対し、`eraseTm t p : Term ⊥* n`{.Agda} は変数 `var i`{.Agda} をそのまま保つ。定数 `con a`{.Agda} では `countTm (con a)`{.Agda} が `1`{.Agda} なので、`p`{.Agda} はパス `1 ≡ 0`{.Agda} である。`snotz p`{.Agda} がこれを反証し、`⊥₀-rec`{.Agda} が必要な項を与える。
- `erase`{.Agda} 論理式 `φ : Formula K n`{.Agda} とパス `p : countFo φ ≡ 0`{.Agda} に対し、`erase φ p : Formula ⊥* n`{.Agda} は組み立て直した部分に `φ`{.Agda} の構成子を施す。
<!--/-->

```agda
  eraseTm : {n : ℕ} (t : Term K n) → countTm t ≡ 0 → Term (⊥* {ℓ}) n
  eraseTm (con a) p = ⊥₀-rec {A = Term (⊥* {ℓ}) _} (snotz p)
  eraseTm (var i) _ = var i

  erase : {n : ℕ} (φ : Formula K n) → countFo φ ≡ 0 → Formula (⊥* {ℓ}) n
```

<!--en-->
For a constructor with two parts, the count is the sum of the counts of the parts, so `plus-zero-l p`{.Agda} and `plus-zero-r p`{.Agda} are the zero counts of the left and the right part.
<!--zh-->
对有两个部分的构造子，整体的计数是两部分计数之和，所以 `plus-zero-l p`{.Agda} 与 `plus-zero-r p`{.Agda} 分别是左右两部分的零计数。
<!--ja-->
二つの部分を持つ構成子では、全体の個数が部分の個数の和なので、`plus-zero-l p`{.Agda} と `plus-zero-r p`{.Agda} がそれぞれ左右の部分の零の個数になる。
<!--/-->

```agda
  erase (t ∈̇ u) p = eraseTm t (plus-zero-l p) ∈̇ eraseTm u (plus-zero-r p)
  erase (t ≐ u) p = eraseTm t (plus-zero-l p) ≐ eraseTm u (plus-zero-r p)
  erase (φ ∧̇ ψ) p = erase φ (plus-zero-l p) ∧̇ erase ψ (plus-zero-r p)
  erase (φ ∨̇ ψ) p = erase φ (plus-zero-l p) ∨̇ erase ψ (plus-zero-r p)
  erase (φ ⇒̇ ψ) p = erase φ (plus-zero-l p) ⇒̇ erase ψ (plus-zero-r p)
```

<!--en-->
`⊥̇`{.Agda} has no part. An unbounded quantifier has the count of its body, so `p`{.Agda} passes to the body unchanged; a bounded quantifier splits `p`{.Agda} between its bounding term and its body.
<!--zh-->
`⊥̇`{.Agda} 没有部分。无界量词的计数就是公式体的计数，所以 `p`{.Agda} 原样传给公式体；有界量词把 `p`{.Agda} 拆给界定词项与公式体。
<!--ja-->
`⊥̇`{.Agda} は部分を持たない。非有界量化子の個数は本体の個数なので、`p`{.Agda} はそのまま本体へ渡る。有界量化子は `p`{.Agda} を範囲を表す項と本体に分ける。
<!--/-->

```agda
  erase ⊥̇ _ = ⊥̇
  erase (∃̇ φ) p = ∃̇ erase φ p
  erase (∀̇ φ) p = ∀̇ erase φ p
  erase (∀̇∈ t φ) p = ∀̇∈ (eraseTm t (plus-zero-l p)) (erase φ (plus-zero-r p))
  erase (∃̇∈ t φ) p = ∃̇∈ (eraseTm t (plus-zero-l p)) (erase φ (plus-zero-r p))
```

<!--en-->
Does the rebuilding lose anything? We relabel the result back into `K`{.Agda} along `⊥*-rec`{.Agda}, first for terms and then for formulas.

**Lemma** (`eraseTm-inv`{.Agda}) For a term `t : Term K n`{.Agda} and a path `p : countTm t ≡ 0`{.Agda}, `mapTm ⊥*-rec (eraseTm t p) ≡ t`{.Agda}.

**Proof** Split on `t`{.Agda}. For a constant, `snotz p`{.Agda} again refutes the count. For a variable `var i`{.Agda}, `eraseTm`{.Agda} returns `var i`{.Agda} and `mapTm`{.Agda} leaves variables unchanged, so the path is `refl`{.Agda}.
<!--zh-->
重建会丢失什么吗？我们沿 `⊥*-rec`{.Agda} 把结果改名回 `K`{.Agda}，先处理词项，再处理公式。

**引理** (`eraseTm-inv`{.Agda}) 给定词项 `t : Term K n`{.Agda} 和路径 `p : countTm t ≡ 0`{.Agda}，有 `mapTm ⊥*-rec (eraseTm t p) ≡ t`{.Agda}。

**证明** 对 `t`{.Agda} 分情形。对常元，`snotz p`{.Agda} 再次反驳计数。对变元 `var i`{.Agda}，`eraseTm`{.Agda} 返回 `var i`{.Agda}，而 `mapTm`{.Agda} 保持变元不变，所以路径是 `refl`{.Agda}。
<!--ja-->
組み立て直しで何かが失われるだろうか。結果を `⊥*-rec`{.Agda} に沿って `K`{.Agda} へ改名し戻す。まず項について、次に論理式について調べる。

**補題** (`eraseTm-inv`{.Agda}) 項 `t : Term K n`{.Agda} とパス `p : countTm t ≡ 0`{.Agda} に対し、`mapTm ⊥*-rec (eraseTm t p) ≡ t`{.Agda} である。

**証明** `t`{.Agda} について場合分けする。定数では、`snotz p`{.Agda} が再び個数を反証する。変数 `var i`{.Agda} では、`eraseTm`{.Agda} は `var i`{.Agda} を返し、`mapTm`{.Agda} は変数を変えないので、パスは `refl`{.Agda} である。
<!--/-->

```agda
  eraseTm-inv : {n : ℕ} (t : Term K n) (p : countTm t ≡ 0)
              → mapTm ⊥*-rec (eraseTm t p) ≡ t
  eraseTm-inv (con a) p = ⊥₀-rec (snotz p)
  eraseTm-inv (var i) _ = refl
```

<!--en-->
**Lemma** (`erase-inv`{.Agda}) For a formula `φ : Formula K n`{.Agda} and a path `p : countFo φ ≡ 0`{.Agda}, `mapFo ⊥*-rec (erase φ p) ≡ φ`{.Agda}.

**Proof** Split on `φ`{.Agda}. `mapFo`{.Agda} relabels the parts that `erase`{.Agda} rebuilt, so in each case the goal is a path between two formulas with the same outermost constructor. For an atomic formula, `cong₂`{.Agda} combines the two term paths given by `eraseTm-inv`{.Agda}; as in `erase`{.Agda}, `plus-zero-l`{.Agda} and `plus-zero-r`{.Agda} split the zero count between the terms.
<!--zh-->
**引理** (`erase-inv`{.Agda}) 给定公式 `φ : Formula K n`{.Agda} 和路径 `p : countFo φ ≡ 0`{.Agda}，有 `mapFo ⊥*-rec (erase φ p) ≡ φ`{.Agda}。

**证明** 对 `φ`{.Agda} 分情形。`mapFo`{.Agda} 改名 `erase`{.Agda} 重建的各部分，所以每种情形的目标都是两条最外层构造子相同的公式之间的路径。对原子公式，`cong₂`{.Agda} 合并 `eraseTm-inv`{.Agda} 给出的两条词项路径；与 `erase`{.Agda} 中一样，由 `plus-zero-l`{.Agda} 和 `plus-zero-r`{.Agda} 把零计数拆给两个词项。
<!--ja-->
**補題** (`erase-inv`{.Agda}) 論理式 `φ : Formula K n`{.Agda} とパス `p : countFo φ ≡ 0`{.Agda} に対し、`mapFo ⊥*-rec (erase φ p) ≡ φ`{.Agda} である。

**証明** `φ`{.Agda} について場合分けする。`mapFo`{.Agda} が `erase`{.Agda} の組み立て直した部分を改名するので、どの場合もゴールは、最も外側の構成子が同じ二つの論理式の間のパスである。原子論理式では、`cong₂`{.Agda} が `eraseTm-inv`{.Agda} の与える二つの項のパスを組み合わせる。`erase`{.Agda} と同じく、`plus-zero-l`{.Agda} と `plus-zero-r`{.Agda} が零の個数を二つの項に分ける。
<!--/-->

```agda
  erase-inv : {n : ℕ} (φ : Formula K n) (p : countFo φ ≡ 0)
            → mapFo ⊥*-rec (erase φ p) ≡ φ
  erase-inv (t ∈̇ u) p =
    cong₂ _∈̇_ (eraseTm-inv t (plus-zero-l p)) (eraseTm-inv u (plus-zero-r p))
```

<!--en-->
An equation is handled in the same way.
<!--zh-->
等式的情形相同。
<!--ja-->
等式の場合も同じである。
<!--/-->

```agda
  erase-inv (t ≐ u) p =
    cong₂ _≐_ (eraseTm-inv t (plus-zero-l p)) (eraseTm-inv u (plus-zero-r p))
```

<!--en-->
A connective combines the induction hypotheses for its two subformulas in the same way.
<!--zh-->
联结词以同样方式合并两个子公式的归纳假设。
<!--ja-->
結合子も、二つの部分論理式についての帰納法の仮定を同じように組み合わせる。
<!--/-->

```agda
  erase-inv (φ ∧̇ ψ) p =
    cong₂ _∧̇_ (erase-inv φ (plus-zero-l p)) (erase-inv ψ (plus-zero-r p))
  erase-inv (φ ∨̇ ψ) p =
    cong₂ _∨̇_ (erase-inv φ (plus-zero-l p)) (erase-inv ψ (plus-zero-r p))
```

<!--en-->
Implication is the third connective. For `⊥̇`{.Agda} both sides compute to `⊥̇`{.Agda}, and the path is `refl`{.Agda}. An unbounded quantifier has one part, so `cong`{.Agda} applies the quantifier to the induction hypothesis for its body, with the same `p`{.Agda}.
<!--zh-->
蕴涵是第三个联结词。对 `⊥̇`{.Agda}，两边都计算为 `⊥̇`{.Agda}，路径是 `refl`{.Agda}。无界量词只有一个部分，所以 `cong`{.Agda} 把量词施加于公式体的归纳假设，`p`{.Agda} 保持不变。
<!--ja-->
含意は三つ目の結合子である。`⊥̇`{.Agda} では両辺とも `⊥̇`{.Agda} に計算され、パスは `refl`{.Agda} である。非有界量化子は部分を一つしか持たないので、`cong`{.Agda} が本体についての帰納法の仮定に量化子を施す。`p`{.Agda} は変わらない。
<!--/-->

```agda
  erase-inv (φ ⇒̇ ψ) p =
    cong₂ _⇒̇_ (erase-inv φ (plus-zero-l p)) (erase-inv ψ (plus-zero-r p))
  erase-inv ⊥̇ _ = refl
  erase-inv (∃̇ φ) p = cong ∃̇_ (erase-inv φ p)
  erase-inv (∀̇ φ) p = cong ∀̇_ (erase-inv φ p)
```

<!--en-->
A bounded quantifier combines the path for its bounding term with the induction hypothesis for its body. Thus every formula over `K`{.Agda} with count zero is, up to a path, the image under [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda} of a parameter-free formula, namely its rebuilt form.
<!--zh-->
有界量词合并界定词项的路径与公式体的归纳假设。因此，`K`{.Agda} 上每条计数为零的公式，在相差一条路径的意义下，都是一条无参公式在 [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda} 下的像，这条无参公式就是它的重建形式。
<!--ja-->
有界量化子は、範囲を表す項のパスと本体についての帰納法の仮定を組み合わせる。したがって `K`{.Agda} 上の個数が零の論理式はどれも、パスの違いを除いて、パラメータを持たない論理式の [embed](FOL.Manipulation.ConstantMapping.html#embed){.Agda} による像であり、その論理式とは組み立て直した形である。
<!--/-->

```agda
  erase-inv (∀̇∈ t φ) p =
    cong₂ ∀̇∈ (eraseTm-inv t (plus-zero-l p)) (erase-inv φ (plus-zero-r p))
  erase-inv (∃̇∈ t φ) p =
    cong₂ ∃̇∈ (eraseTm-inv t (plus-zero-l p)) (erase-inv φ (plus-zero-r p))
```
</div>
</details>

<!--en-->
## Recap

We recorded the constants of a formula occurrence by occurrence, so no two constants are ever compared. `countFo`{.Agda} counts the occurrences, and `constantsFo`{.Agda} lists their constants from left to right in a vector of exactly that length, with a repeated constant at each of its positions. `padRight`{.Agda} and `padLeft`{.Agda} send the positions of the two parts of a concatenation to positions of the whole. `lookup-padRight`{.Agda} and `lookup-padLeft`{.Agda} show that the whole holds the same entries there, and `lookup-map`{.Agda} moves a function on the entries through a lookup. A formula with count zero is rebuilt by `erase`{.Agda} as a parameter-free formula, and `erase-inv`{.Agda} shows that relabelling it back returns the original. The next chapter replaces each occurrence by a new variable placed after the existing free variables.
<!--zh-->
## 小结

我们逐次出现地记录公式的常元，所以从不比较两个常元。`countFo`{.Agda} 计数出现，`constantsFo`{.Agda} 把它们的常元自左向右列成长度恰为该计数的向量，重复的常元在它的每个位置上各出现一次。`padRight`{.Agda} 与 `padLeft`{.Agda} 把拼接中两段的位置送到整体的位置。`lookup-padRight`{.Agda} 与 `lookup-padLeft`{.Agda} 说明整体在那里存放相同的分量，`lookup-map`{.Agda} 让作用于分量的函数穿过查找。计数为零的公式由 `erase`{.Agda} 重建为无参公式，`erase-inv`{.Agda} 说明把它改名回去即得原公式。下一章把每次出现替换为一个新变元，并把这些变元放在原有自由变元之后。
<!--ja-->
## まとめ

論理式の定数を出現ごとに記録したので、二つの定数を比較することは一度もない。`countFo`{.Agda} は出現を数え、`constantsFo`{.Agda} はその定数を左から右へ、ちょうどその長さのベクトルに並べる。重複する定数は、その出現の位置ごとに現れる。`padRight`{.Agda} と `padLeft`{.Agda} は連結の二つの部分の位置を全体の位置へ送る。`lookup-padRight`{.Agda} と `lookup-padLeft`{.Agda} は全体がそこに同じ成分を保持することを示し、`lookup-map`{.Agda} は成分への関数を参照の内側へ通す。個数が零の論理式は `erase`{.Agda} によってパラメータを持たない論理式に組み立て直され、`erase-inv`{.Agda} は改名し戻すと元の論理式になることを示す。次章では、各出現を新しい変数に置き換え、それらを元の自由変数の後ろに置く。
<!--/-->
