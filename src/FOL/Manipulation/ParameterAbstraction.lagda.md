```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.ParameterAbstraction where
```

<!--en-->
# Parameter abstraction
<!--zh-->
# 参数抽象
<!--ja-->
# パラメータ抽象
<!--/-->

```agda
open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.Syntax using
  ( Term; con; var
  ; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import FOL.Semantics
open import FOL.Manipulation.ConstantOccurrences using
  ( countTm; countFo; constantsTm; constantsFo; padRight; padLeft
  ; lookup-padRight; lookup-padLeft; lookup-map )
```

<!--en-->
A formula can refer to a fixed object in two ways. A constant can name the object, and a constant interpretation gives its value. A free variable can leave a place for the object, and the [environment]{.term-ref #variable-environment} gives its value. In set theory, definability from parameters is commonly stated the second way. A set is **[definable from parameters]{.term-intro #definable-from-parameters}** when a parameter-free formula defines it once fixed objects, the parameters, are assigned to some of its free variables. A formula over a constant domain `K`{.Agda} may instead mention such objects as constants. Can every formula with constants be rewritten as a parameter-free formula, with the constants supplied by the environment, without changing its truth value?

This chapter shows that it can. We replace each occurrence of a constant by a new free variable, placed after the original free variables. We first define this replacement, then prove that the new formula, read in the environment extended by the interpreted constants, has the same truth value as the original.

The new variables correspond to occurrences, not to distinct constants. A formula that mentions a constant `a`{.Agda} twice receives two new variables, and both take the value `ι a`{.Agda}. One variable for each distinct constant would require deciding whether two constant names are equal. The constant domain is an arbitrary type, and its equality need not be decidable. The occurrences are those that `countFo`{.Agda} counts and `constantsFo`{.Agda} lists from left to right. A formula `φ`{.Agda} thus receives `countFo φ`{.Agda} new variables, and `constantsFo φ`{.Agda} records the constant that each of them replaces. The values of the new variables form a vector, which the concatenation `_++_`{.Agda} appends to the original environment.
<!--zh-->
公式可以用两种方式指称一个固定的对象：一是用常元名指称它，其值来自常元解释；二是为它留一个自由变元，其值由[环境]{.term-ref #variable-environment}提供。在集合论中，带参数的可定义性通常按第二种方式陈述：把一些固定对象，即「参数」，指派给某条无参公式的若干自由变元后，如果这条公式定义出某个集合，就说这个集合是**[带参数可定义]{.term-intro #definable-from-parameters}**的。而常元域 `K`{.Agda} 上的公式可以把这样的对象写成常元。能否把每条带常元的公式改写为一条无参公式，由环境提供原来的常元，而不改变它的真值？

本章给出肯定的回答。我们把常元的每次出现替换为一个新的自由变元，放在原有自由变元之后。先定义这种替换，再证明：在以经解释的常元扩张后的环境中读新公式，所得真值与原公式的真值相同。

新变元对应的是常元的出现，而不是互不相同的常元。两次提到常元 `a`{.Agda} 的公式会得到两个新变元，它们都取值 `ι a`{.Agda}。若要让每个不同的常元只对应一个变元，就得判断两个常元名是否相等；而常元域是任意类型，其上的相等未必可判定。这里的出现，正是 `countFo`{.Agda} 所数、`constantsFo`{.Agda} 自左向右列出的那些出现。于是公式 `φ`{.Agda} 得到 `countFo φ`{.Agda} 个新变元，`constantsFo φ`{.Agda} 记录每个新变元所替换的常元。新变元的值组成一个向量，由拼接 `_++_`{.Agda} 接在原环境之后。
<!--ja-->
論理式が固定された対象を指す方法は二つある。定数名で名指して、その値を定数解釈から得るか、自由変数を残して、その値を[環境]{.term-ref #variable-environment}から得るかである。集合論では、パラメータ付きの定義可能性はふつう後者の方法で述べられる。パラメータを持たない論理式のいくつかの自由変数に、パラメータと呼ばれる固定された対象を割り当てたとき、その論理式がある集合を定義するなら、その集合は**[パラメータ付きで定義可能]{.term-intro #definable-from-parameters}**であるという。一方、定数域 `K`{.Agda} 上の論理式は、そのような対象を定数として書くことができる。定数を含むどの論理式も、真理値を変えずに、定数を環境から与えるパラメータを持たない論理式に書き換えられるだろうか。

本章はこの問いに肯定的に答える。定数の各出現を新しい自由変数に置き換え、元の自由変数の後ろに置く。まずこの置き換えを定義し、次に、解釈した定数で拡張した環境で新しい論理式を読むと、元の論理式と同じ真理値が得られることを証明する。

新しい変数は、相異なる定数ではなく出現に対応する。定数 `a`{.Agda} に二度言及する論理式は新しい変数を二つ受け取り、どちらも値 `ι a`{.Agda} をとる。相異なる定数ごとに変数を一つにするには、二つの定数名が等しいかを判定しなければならないが、定数域は任意の型であり、その等しさは決定可能とは限らない。ここでの出現は、`countFo`{.Agda} が数え、`constantsFo`{.Agda} が左から右へ並べるものである。したがって論理式 `φ`{.Agda} は新しい変数を `countFo φ`{.Agda} 個受け取り、`constantsFo φ`{.Agda} はそれぞれが置き換える定数を記録する。新しい変数の値はベクトルをなし、連結 `_++_`{.Agda} によって元の環境の後ろにつながれる。
<!--/-->

```agda
open import Cubical.Data.Vec using ( _++_ )
```

<!--en-->
## Replacing constants by variables

Which variable should replace a given occurrence? In the formula we aim at, occurrence `j`{.Agda} of `φ : Formula K n`{.Agda} becomes the variable at position `padLeft n j`{.Agda}, past the `n`{.Agda} original positions. A recursion on `φ`{.Agda} cannot produce this final form directly. In a conjunction `φ ∧̇ ψ`{.Agda}, the occurrences of `ψ`{.Agda} follow those of `φ`{.Agda}, so occurrence `j`{.Agda} of `ψ`{.Agda} must become the variable at position `padLeft n (padLeft (countFo φ) j)`{.Agda}. This position lies in the context `n + (countFo φ + countFo ψ)`{.Agda}, not in the context `n + countFo ψ`{.Agda} that `ψ`{.Agda} alone would give. The recursion therefore also receives the target context `n + k`{.Agda} and the choice of positions. A function `θ`{.Agda} that assigns to each occurrence a variable position of the target context is called a **[placement]{.term-intro #placement}**. We first define the replacement for an arbitrary placement, then take the placement that puts the new variables after the original ones.

**Construction** (`placeTm`{.Agda} `placeFo`{.Agda}) For a placement `θ`{.Agda} into the context `n + k`{.Agda}, the two traversals replace each occurrence by the variable that `θ`{.Agda} assigns to it. They keep every original variable at its position, and their results are parameter-free.

- `placeTm`{.Agda} For a term `t : Term K n`{.Agda} and a placement `θ : Fin (countTm t) → Fin (n + k)`{.Agda}, it gives a term in `Term ⊥* (n + k)`{.Agda}.
- `placeFo`{.Agda} For a formula `φ : Formula K n`{.Agda} and a placement `θ : Fin (countFo φ) → Fin (n + k)`{.Agda}, it gives a formula in `Formula ⊥* (n + k)`{.Agda}.
<!--zh-->
## 用变元替换常元

某次出现应当由哪个变元替换？在我们要得到的公式中，`φ : Formula K n`{.Agda} 的出现 `j`{.Agda} 变为位置 `padLeft n j`{.Agda} 上的变元，这个位置越过了 `n`{.Agda} 个原有位置。但对 `φ`{.Agda} 的递归不能直接产生这种最终形式。在合取 `φ ∧̇ ψ`{.Agda} 中，`ψ`{.Agda} 的出现排在 `φ`{.Agda} 的出现之后，所以 `ψ`{.Agda} 的出现 `j`{.Agda} 必须变为位置 `padLeft n (padLeft (countFo φ) j)`{.Agda} 上的变元。这个位置属于语境 `n + (countFo φ + countFo ψ)`{.Agda}，而不属于单看 `ψ`{.Agda} 时得到的语境 `n + countFo ψ`{.Agda}。因此递归还要接受目标语境 `n + k`{.Agda} 与位置的选择。为每次出现指定目标语境中一个变元位置的函数 `θ`{.Agda} 称为**[安置]{.term-intro #placement}**。我们先对任意安置定义替换，再取把新变元放在原变元之后的那个安置。

**构造** (`placeTm`{.Agda} `placeFo`{.Agda}) 给定到语境 `n + k`{.Agda} 中的安置 `θ`{.Agda}，下面两个遍历把每次出现替换为 `θ`{.Agda} 指定的变元，并让每个原有变元留在原位。结果都是无参的。

- `placeTm`{.Agda} 给定词项 `t : Term K n`{.Agda} 与安置 `θ : Fin (countTm t) → Fin (n + k)`{.Agda}，给出 `Term ⊥* (n + k)`{.Agda} 中的词项。
- `placeFo`{.Agda} 给定公式 `φ : Formula K n`{.Agda} 与安置 `θ : Fin (countFo φ) → Fin (n + k)`{.Agda}，给出 `Formula ⊥* (n + k)`{.Agda} 中的公式。
<!--ja-->
## 定数を変数に置き換える

ある出現は、どの変数で置き換えるべきだろうか。目指す論理式では、`φ : Formula K n`{.Agda} の出現 `j`{.Agda} は位置 `padLeft n j`{.Agda} の変数になる。この位置は元の `n`{.Agda} 個の位置を越えた先にある。しかし `φ`{.Agda} についての再帰では、この最終形を直接作れない。連言 `φ ∧̇ ψ`{.Agda} では `ψ`{.Agda} の出現が `φ`{.Agda} の出現の後に並ぶので、`ψ`{.Agda} の出現 `j`{.Agda} は位置 `padLeft n (padLeft (countFo φ) j)`{.Agda} の変数にならなければならない。この位置は文脈 `n + (countFo φ + countFo ψ)`{.Agda} に属し、`ψ`{.Agda} だけから得られる文脈 `n + countFo ψ`{.Agda} には属さない。そこで再帰は、目標の文脈 `n + k`{.Agda} と位置の選び方も受け取る。各出現に目標の文脈の変数位置を割り当てる関数 `θ`{.Agda} を**[配置]{.term-intro #placement}**と呼ぶ。まず任意の配置について置き換えを定義し、次に新しい変数を元の変数の後ろに置く配置をとる。

**構成** (`placeTm`{.Agda} `placeFo`{.Agda}) 文脈 `n + k`{.Agda} への配置 `θ`{.Agda} に対し、次の二つの走査は各出現を `θ`{.Agda} が割り当てる変数に置き換え、元の変数をそれぞれの位置に残す。結果は無パラメータの項と論理式である。

- `placeTm`{.Agda} 項 `t : Term K n`{.Agda} と配置 `θ : Fin (countTm t) → Fin (n + k)`{.Agda} に対し、`Term ⊥* (n + k)`{.Agda} の項を与える。
- `placeFo`{.Agda} 論理式 `φ : Formula K n`{.Agda} と配置 `θ : Fin (countFo φ) → Fin (n + k)`{.Agda} に対し、`Formula ⊥* (n + k)`{.Agda} の論理式を与える。
<!--/-->

```agda
placeTm : ∀ {ℓz ℓc} {K : Type ℓc} {n k} (t : Term K n)
        → (Fin (countTm t) → Fin (n + k)) → Term (⊥* {ℓz}) (n + k)
```

<!--en-->
A constant `con c`{.Agda} is a single occurrence, the occurrence `zero`{.Agda}, and becomes `var (θ zero)`{.Agda}. A variable `var i`{.Agda} contains no occurrence and keeps its position: `padRight k i`{.Agda} is the position `i`{.Agda} among the first `n`{.Agda} positions of the larger context. The type of `placeFo`{.Agda} has the same shape as that of `placeTm`{.Agda}.
<!--zh-->
常元 `con c`{.Agda} 恰是一次出现，即出现 `zero`{.Agda}，它变为 `var (θ zero)`{.Agda}。变元 `var i`{.Agda} 不含出现，位置也不变：`padRight k i`{.Agda} 就是较大语境前 `n`{.Agda} 个位置中的位置 `i`{.Agda}。`placeFo`{.Agda} 的类型与 `placeTm`{.Agda} 的类型形状相同。
<!--ja-->
定数 `con c`{.Agda} はちょうど一つの出現、すなわち出現 `zero`{.Agda} であり、`var (θ zero)`{.Agda} になる。変数 `var i`{.Agda} は出現を含まず、位置も変わらない。`padRight k i`{.Agda} は、大きな文脈の先頭 `n`{.Agda} 個の位置のうちの位置 `i`{.Agda} である。`placeFo`{.Agda} の型は `placeTm`{.Agda} の型と同じ形をしている。
<!--/-->

```agda
placeTm         (con c) θ = var (θ zero)
placeTm {k = k} (var i) θ = var (padRight k i)

placeFo : ∀ {ℓz ℓc} {K : Type ℓc} {n k} (φ : Formula K n)
        → (Fin (countFo φ) → Fin (n + k)) → Formula (⊥* {ℓz}) (n + k)
```

<!--en-->
An atom `t ∈̇ u`{.Agda} lists the occurrences of `t`{.Agda} before those of `u`{.Agda}, as `constantsFo`{.Agda} does. The term `t`{.Agda} therefore receives `θ`{.Agda} read through `padRight (countTm u)`{.Agda}, which sends the occurrences of `t`{.Agda} to the first part of the list. The term `u`{.Agda} receives `θ`{.Agda} read through `padLeft (countTm t)`{.Agda}, which skips the occurrences of `t`{.Agda}. For instance, `con c ∈̇ con d`{.Agda} has two occurrences, `c`{.Agda} first and `d`{.Agda} second, and becomes `var (θ zero) ∈̇ var (θ (suc zero))`{.Agda}. The equality atom is replaced in the same way.
<!--zh-->
原子 `t ∈̇ u`{.Agda} 先列 `t`{.Agda} 的出现，再列 `u`{.Agda} 的出现，与 `constantsFo`{.Agda} 一致。因此词项 `t`{.Agda} 得到经 `padRight (countTm u)`{.Agda} 读取的 `θ`{.Agda}，它把 `t`{.Agda} 的出现送到列表的前一部分；词项 `u`{.Agda} 得到经 `padLeft (countTm t)`{.Agda} 读取的 `θ`{.Agda}，它跳过 `t`{.Agda} 的出现。例如 `con c ∈̇ con d`{.Agda} 有两次出现，`c`{.Agda} 在前，`d`{.Agda} 在后，它变为 `var (θ zero) ∈̇ var (θ (suc zero))`{.Agda}。相等原子按同样的方式替换。
<!--ja-->
原子 `t ∈̇ u`{.Agda} は、`constantsFo`{.Agda} と同じく、`t`{.Agda} の出現を `u`{.Agda} の出現より先に並べる。そこで項 `t`{.Agda} は、`padRight (countTm u)`{.Agda} を通して読んだ `θ`{.Agda} を受け取る。これは `t`{.Agda} の出現をリストの前の部分へ送る。項 `u`{.Agda} は、`padLeft (countTm t)`{.Agda} を通して読んだ `θ`{.Agda} を受け取る。これは `t`{.Agda} の出現を飛ばす。たとえば `con c ∈̇ con d`{.Agda} には出現が二つあり、`c`{.Agda} が先、`d`{.Agda} が後である。これは `var (θ zero) ∈̇ var (θ (suc zero))`{.Agda} になる。等号の原子も同じように置き換える。
<!--/-->

```agda
placeFo (t ∈̇ u)  θ = placeTm t (λ i → θ (padRight (countTm u) i))
                   ∈̇ placeTm u (λ j → θ (padLeft (countTm t) j))
placeFo (t ≐ u)  θ = placeTm t (λ i → θ (padRight (countTm u) i))
                   ≐ placeTm u (λ j → θ (padLeft (countTm t) j))
```

<!--en-->
Conjunction and disjunction split the occurrences between their two subformulas in the same way, with `countFo`{.Agda} in place of `countTm`{.Agda}.
<!--zh-->
合取与析取以同样的方式在两个子公式之间分配出现，只是用 `countFo`{.Agda} 代替 `countTm`{.Agda}。
<!--ja-->
連言と選言も、同じ方法で二つの部分論理式に出現を分ける。ただし `countTm`{.Agda} の代わりに `countFo`{.Agda} を使う。
<!--/-->

```agda
placeFo (φ ∧̇ ψ)  θ = placeFo φ (λ i → θ (padRight (countFo ψ) i))
                   ∧̇ placeFo ψ (λ j → θ (padLeft (countFo φ) j))
placeFo (φ ∨̇ ψ)  θ = placeFo φ (λ i → θ (padRight (countFo ψ) i))
                   ∨̇ placeFo ψ (λ j → θ (padLeft (countFo φ) j))
```

<!--en-->
Implication splits them in the same way as well. Falsity contains no occurrence and is replaced by itself.
<!--zh-->
蕴涵也这样分配出现。假不含出现，替换后仍是自身。
<!--ja-->
含意も同じように出現を分ける。偽は出現を含まず、それ自身に置き換えられる。
<!--/-->

```agda
placeFo (φ ⇒̇ ψ)  θ = placeFo φ (λ i → θ (padRight (countFo ψ) i))
                   ⇒̇ placeFo ψ (λ j → θ (padLeft (countFo φ) j))
placeFo ⊥̇        θ = ⊥̇
```

<!--en-->
A quantifier opens a new position 0 for its bound variable, and every outer position moves up by one. The body `φ : Formula K (suc n)`{.Agda} becomes a formula in the context `suc n + k`{.Agda}, which computes to `suc (n + k)`{.Agda}. Each occurrence must therefore go to the position after the one that `θ`{.Agda} assigns, and the body receives the placement `λ j → suc (θ j)`{.Agda}. The variables of the body need no adjustment, since `padRight k`{.Agda} keeps the bound variable at position 0 and the outer variables at their shifted positions.
<!--zh-->
量词为约束变元开辟新的 0 号位置，外层位置都上移一位。公式体 `φ : Formula K (suc n)`{.Agda} 替换后成为语境 `suc n + k`{.Agda} 中的公式，按计算这个语境就是 `suc (n + k)`{.Agda}。因此每次出现都应去往 `θ`{.Agda} 所指定位置的下一个位置，公式体得到的安置是 `λ j → suc (θ j)`{.Agda}。公式体中的变元无须调整，因为 `padRight k`{.Agda} 让约束变元留在 0 号位置，让外层变元留在上移后的位置。
<!--ja-->
量化子は束縛変数のために新しい 0 番の位置を開き、外側の位置はすべて一つずれる。本体 `φ : Formula K (suc n)`{.Agda} は置き換えにより文脈 `suc n + k`{.Agda} の論理式になり、この文脈は計算により `suc (n + k)`{.Agda} である。したがって各出現は `θ`{.Agda} が割り当てる位置の次の位置へ行くべきであり、本体は配置 `λ j → suc (θ j)`{.Agda} を受け取る。本体の変数は調整を要しない。`padRight k`{.Agda} は束縛変数を 0 番の位置に、外側の変数をずれた後の位置に保つからである。
<!--/-->

```agda
placeFo (∃̇ φ)    θ = ∃̇ placeFo φ (λ j → suc (θ j))
placeFo (∀̇ φ)    θ = ∀̇ placeFo φ (λ j → suc (θ j))
```

<!--en-->
A bounded quantifier combines both moves. Its bound `t`{.Agda} is written before the new position opens, so it is replaced in the outer context. The occurrences of the bound come first, and the bound receives `θ`{.Agda} read through `padRight (countFo φ)`{.Agda}. The body is replaced with `θ`{.Agda} read through `padLeft (countTm t)`{.Agda}, which skips the occurrences of the bound, and then shifted by `suc`{.Agda}. Every clause adjusts the placement before its recursive call, so a replaced subformula never needs a renaming afterwards.
<!--zh-->
有界量词结合了这两种处理。它的界限 `t`{.Agda} 写在新位置开辟之前，所以在外层语境中替换，所用安置是经 `padRight (countFo φ)`{.Agda} 读取的 `θ`{.Agda}；界限的出现排在前面。公式体所用的安置先经 `padLeft (countTm t)`{.Agda} 读取 `θ`{.Agda}，跳过界限的出现，再以 `suc`{.Agda} 上移。每条子句都在递归调用之前调整安置，所以替换后的子公式事后不需要任何改名。
<!--ja-->
有界量化子は二つの動きを組み合わせる。限界 `t`{.Agda} は新しい位置が開く前に書かれるので、外側の文脈で、`padRight (countFo φ)`{.Agda} を通して読んだ `θ`{.Agda} によって置き換えられる。限界の出現が先に来る。本体は、限界の出現を飛ばす `padLeft (countTm t)`{.Agda} を通して `θ`{.Agda} を読み、さらに `suc`{.Agda} でずらした配置で置き換えられる。どの節も再帰呼び出しの前に配置を調整するので、置き換えた部分論理式を後から改名する必要はない。
<!--/-->

```agda
placeFo (∀̇∈ t φ) θ = ∀̇∈ (placeTm t (λ i → θ (padRight (countFo φ) i)))
                        (placeFo φ (λ j → suc (θ (padLeft (countTm t) j))))
placeFo (∃̇∈ t φ) θ = ∃̇∈ (placeTm t (λ i → θ (padRight (countFo φ) i)))
                        (placeFo φ (λ j → suc (θ (padLeft (countTm t) j))))
```

<!--en-->
The abstraction itself uses the placement that puts the new variables right after the original ones, exactly one for each occurrence.

**Definition** (`absFo`{.Agda}) For a formula `φ : Formula K n`{.Agda}, its **[parameter abstraction]{.term-intro #parameter-abstraction}** `absFo φ`{.Agda} is the parameter-free formula `placeFo φ (padLeft n)`{.Agda} in the context `n + countFo φ`{.Agda}. The placement `padLeft n`{.Agda} sends occurrence `j`{.Agda} past the `n`{.Agda} original positions, so the new variables follow the original ones in the order in which `constantsFo φ`{.Agda} lists their constants.
<!--zh-->
抽象本身所用的安置把新变元紧接着放在原变元之后，每次出现恰占一个位置。

**定义** (`absFo`{.Agda}) 给定公式 `φ : Formula K n`{.Agda}，它的**[参数抽象]{.term-intro #parameter-abstraction}** `absFo φ`{.Agda} 是语境 `n + countFo φ`{.Agda} 中的无参公式 `placeFo φ (padLeft n)`{.Agda}。安置 `padLeft n`{.Agda} 让出现 `j`{.Agda} 越过 `n`{.Agda} 个原有位置，所以新变元排在原变元之后，次序与 `constantsFo φ`{.Agda} 列出其常元的次序相同。
<!--ja-->
抽象化そのものは、新しい変数を元の変数のすぐ後ろに、出現ごとにちょうど一つずつ置く配置を使う。

**定義** (`absFo`{.Agda}) 論理式 `φ : Formula K n`{.Agda} に対し、その**[パラメータ抽象]{.term-intro #parameter-abstraction}** `absFo φ`{.Agda} を、文脈 `n + countFo φ`{.Agda} の無パラメータ論理式 `placeFo φ (padLeft n)`{.Agda} と定める。配置 `padLeft n`{.Agda} は出現 `j`{.Agda} を元の `n`{.Agda} 個の位置の先へ送るので、新しい変数は元の変数の後ろに、`constantsFo φ`{.Agda} が定数を並べる順に並ぶ。
<!--/-->

```agda
absFo : ∀ {ℓz ℓc} {K : Type ℓc} {n} (φ : Formula K n) → Formula (⊥* {ℓz}) (n + countFo φ)
absFo {n = n} φ = placeFo φ (padLeft n)
```

<!--en-->
For example, let `a`{.Agda} and `b`{.Agda} be constants, and take the formula `var zero ∈̇ con a ∧̇ con a ∈̇ con b`{.Agda} in the context of length one. It has three occurrences, which `constantsFo`{.Agda} lists as `a ∷ a ∷ b ∷ []`{.Agda}. Its abstraction has four variable positions. Position 0 keeps the original variable, and positions 1, 2 and 3 replace the occurrences, as the table shows. The first atom of the abstraction compares positions 0 and 1, and the second compares positions 2 and 3. The constant `a`{.Agda} has become two different variables.

| Occurrence | Constant | Variable position |
| --- | --- | --- |
| 0 | `a`{.Agda} | 1 |
| 1 | `a`{.Agda} | 2 |
| 2 | `b`{.Agda} | 3 |
: Each occurrence of a constant receives its own variable position after the original variable
<!--zh-->
例如，设 `a`{.Agda} 与 `b`{.Agda} 是常元，取长度为一的语境中的公式 `var zero ∈̇ con a ∧̇ con a ∈̇ con b`{.Agda}。它有三次出现，`constantsFo`{.Agda} 把它们列为 `a ∷ a ∷ b ∷ []`{.Agda}。它的抽象有四个变元位置：0 号位置保留原变元，1、2、3 号位置替换各次出现，如下表所示。抽象的第一个原子比较 0 号与 1 号位置，第二个原子比较 2 号与 3 号位置。常元 `a`{.Agda} 变成了两个不同的变元。

| 出现 | 常元 | 变元位置 |
| --- | --- | --- |
| 0 | `a`{.Agda} | 1 |
| 1 | `a`{.Agda} | 2 |
| 2 | `b`{.Agda} | 3 |
: 常元的每次出现各得一个变元位置，排在原变元之后
<!--ja-->
たとえば `a`{.Agda} と `b`{.Agda} を定数とし、長さ一の文脈の論理式 `var zero ∈̇ con a ∧̇ con a ∈̇ con b`{.Agda} をとる。出現は三つあり、`constantsFo`{.Agda} はそれらを `a ∷ a ∷ b ∷ []`{.Agda} と並べる。抽象化の変数位置は四つである。表のとおり、0 番の位置は元の変数を保ち、1、2、3 番の位置が各出現を置き換える。抽象化の最初の原子は 0 番と 1 番の位置を比べ、二番目の原子は 2 番と 3 番の位置を比べる。定数 `a`{.Agda} は二つの異なる変数になった。

| 出現 | 定数 | 変数位置 |
| --- | --- | --- |
| 0 | `a`{.Agda} | 1 |
| 1 | `a`{.Agda} | 2 |
| 2 | `b`{.Agda} | 3 |
: 定数の各出現は、元の変数の後ろにそれぞれ自分の変数位置を受け取る
<!--/-->

<!--en-->
## Adequacy

Does the abstraction say what the original formula says? Read the original formula `φ : Formula K n`{.Agda} in an environment `γ : Vec S n`{.Agda}, with its constants interpreted by `ι : K → S`{.Agda}. Read its abstraction in the environment `γ ++ map ι (constantsFo φ)`{.Agda}, which appends the interpreted constants to `γ`{.Agda} in the order of their occurrences. The **adequacy** of the abstraction states that the two truth values are equal. We first state the corresponding equality for an arbitrary placement and prove it by induction on terms and formulas, then specialize it to the placement of `absFo`{.Agda}.

Fix a [structure]{.term-ref #structure} `𝒮`{.Agda}, whose relations take values in a type `Ω`{.Agda}, and a truth-value object `𝒯`{.Agda} over its carrier `S`{.Agda}. Each step of the proof applies an operation of `𝒯`{.Agda} or a relation of `𝒮`{.Agda} to equal inputs, and no law of `𝒯`{.Agda} is used. The result therefore holds for every truth-value object, in the [stable reading]{.term-ref #stable-reading} and in the strong form alike. Inside the module we open `𝒮`{.Agda}, write `T`{.Agda} for the truth-value object as in the semantics chapter, and write `Sem`{.Agda} for the semantics of `𝒮`{.Agda} and `𝒯`{.Agda}.
<!--zh-->
## 充分性

抽象所说的与原公式相同吗？在环境 `γ : Vec S n`{.Agda} 中读原公式 `φ : Formula K n`{.Agda}，其常元由 `ι : K → S`{.Agda} 解释；在环境 `γ ++ map ι (constantsFo φ)`{.Agda} 中读它的抽象，这个环境按出现的次序把经解释的常元接在 `γ`{.Agda} 之后。抽象的**充分性**是说这两个真值相等。我们先对任意安置陈述相应的等式，并对词项与公式归纳证明，再把它特化到 `absFo`{.Agda} 所用的安置。

固定一个[结构]{.term-ref #structure} `𝒮`{.Agda}，它的关系取值于类型 `Ω`{.Agda}；再固定其载体 `S`{.Agda} 上的真值对象 `𝒯`{.Agda}。证明的每一步都只是把 `𝒯`{.Agda} 的运算或 `𝒮`{.Agda} 的关系作用于相等的输入，不用到 `𝒯`{.Agda} 的任何规律。因此结论对每个真值对象都成立，对[稳定读法]{.term-ref #stable-reading}与强形式同样适用。在模块内部，我们打开 `𝒮`{.Agda}，与语义一章一样把真值对象记作 `T`{.Agda}，并把 `𝒮`{.Agda} 与 `𝒯`{.Agda} 的语义记作 `Sem`{.Agda}。
<!--ja-->
## 妥当性

抽象化は元の論理式と同じことを述べているだろうか。元の論理式 `φ : Formula K n`{.Agda} を環境 `γ : Vec S n`{.Agda} で読み、その定数を `ι : K → S`{.Agda} で解釈する。その抽象化は環境 `γ ++ map ι (constantsFo φ)`{.Agda} で読む。この環境は、解釈した定数を出現の順に `γ`{.Agda} の後ろへつないだものである。抽象化の**妥当性**とは、この二つの真理値が等しいという主張である。まず任意の配置について対応する等式を述べ、項と論理式についての帰納法で証明し、次にそれを `absFo`{.Agda} の配置に特殊化する。

[構造]{.term-ref #structure} `𝒮`{.Agda} を固定する。その関係は型 `Ω`{.Agda} に値をとる。さらにその台 `S`{.Agda} の上の真理値対象 `𝒯`{.Agda} を固定する。証明の各段階は、`𝒯`{.Agda} の演算か `𝒮`{.Agda} の関係を等しい入力に適用するだけで、`𝒯`{.Agda} の法則は一つも使わない。したがって結果はどの真理値対象についても成り立ち、[安定な読み方]{.term-ref #stable-reading}にも強い形にも同じように当てはまる。モジュールの中では `𝒮`{.Agda} を開き、意味論の章と同じく真理値対象を `T`{.Agda} と書き、`𝒮`{.Agda} と `𝒯`{.Agda} の意味論を `Sem`{.Agda} と書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ ℓΩ ℓT} {Ω : Type ℓΩ} (𝒮 : ZFStructure ℓ Ω)
         (𝒯 : TruthValues (ZFStructure.S 𝒮) Ω ℓT) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ZFStructure 𝒮
  private module T = TruthValues 𝒯

  private module Sem = FOL.Semantics 𝒮 𝒯
```

<!--en-->
Fix also a constant domain `K`{.Agda} and a constant interpretation `ι : K → S`{.Agda}. Two readings are needed. Formulas over `K`{.Agda} are read by the satisfaction `_⊨_`{.Agda} and the term evaluation `⟦_⟧`{.Agda} of `Sem.At K ι`{.Agda}. Parameter-free formulas are read by `_⊨₀_`{.Agda} and `⟦_⟧₀`{.Agda}, satisfaction and evaluation over the empty constant domain, still read as *satisfies* and *the value of*. The subscript marks that no constant is interpreted. The semantics nevertheless requires a constant interpretation `⊥* → S`{.Agda}. The eliminator `⊥*-rec`{.Agda} provides it, and it is never applied, because a parameter-free formula contains no constant.
<!--zh-->
再固定常元域 `K`{.Agda} 与常元解释 `ι : K → S`{.Agda}。这里需要两种读法。`K`{.Agda} 上的公式由 `Sem.At K ι`{.Agda} 的满足关系 `_⊨_`{.Agda} 与词项求值 `⟦_⟧`{.Agda} 来读。无参公式由 `_⊨₀_`{.Agda} 与 `⟦_⟧₀`{.Agda} 来读，它们是空常元域上的满足关系与求值，仍读作「满足」与「……的值」。下标表示没有常元需要解释。语义仍要求一个常元解释 `⊥* → S`{.Agda}。消去子 `⊥*-rec`{.Agda} 提供了它，而它从不被调用，因为无参公式不含常元。
<!--ja-->
さらに定数域 `K`{.Agda} と定数解釈 `ι : K → S`{.Agda} を固定する。ここでは二つの読み方が要る。`K`{.Agda} 上の論理式は、`Sem.At K ι`{.Agda} の充足関係 `_⊨_`{.Agda} と項の評価 `⟦_⟧`{.Agda} で読む。無パラメータ論理式は、空の定数域の上の充足関係と評価である `_⊨₀_`{.Agda} と `⟦_⟧₀`{.Agda} で読み、やはり「満たす」と「…の値」と読む。添字は解釈すべき定数がないことを示す。それでも意味論は定数解釈 `⊥* → S`{.Agda} を要求する。除去子 `⊥*-rec`{.Agda} がそれを与え、しかも一度も適用されない。無パラメータ論理式は定数を含まないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓz ℓc} {K : Type ℓc} (ι : K → S) where
```
</summary>
<div class="submodule-fold-content">

```agda
    open Sem.At K ι using ( _⊨_; ⟦_⟧ )
    open Sem.At (⊥* {ℓz}) ⊥*-rec using ()
      renaming ( _⊨_ to _⊨₀_ ; ⟦_⟧ to ⟦_⟧₀ )
```

<!--en-->
The equality for an arbitrary placement `θ`{.Agda} needs a hypothesis that ties `θ`{.Agda} to the environment. Let `γ : Vec S n`{.Agda} hold the values of the original variables and `σ : Vec S k`{.Agda} values for the new positions. The hypothesis says that at every occurrence `j`{.Agda}, the position `θ j`{.Agda} of `γ ++ σ`{.Agda} holds the interpretation of the constant recorded at `j`{.Agda}:

<div class="single-line-code"><code>`lookup (θ j) (γ ++ σ) ≡ ι (lookup j (constantsFo φ))`{.Agda}</code></div>

At a node with two parts, the list of occurrences is a concatenation `p ++ q`{.Agda}, and each part needs the hypothesis for its own occurrences. Two private lemmas restrict it.

**Lemma** (`leftHalf`{.Agda}) Let `p : Vec K a`{.Agda} and `q : Vec K b`{.Agda}. Given a placement `θ : Fin (a + b) → Fin (n + k)`{.Agda} on the occurrences `p ++ q`{.Agda} and the hypothesis `h`{.Agda} for `p ++ q`{.Agda}, the hypothesis holds for `p`{.Agda} with `θ`{.Agda} read through `padRight b`{.Agda}.
<!--zh-->
对任意安置 `θ`{.Agda} 的等式需要一条把 `θ`{.Agda} 与环境联系起来的假设。设 `γ : Vec S n`{.Agda} 存放原变元的值，`σ : Vec S k`{.Agda} 存放新位置的值。这条假设说：在每次出现 `j`{.Agda} 处，`γ ++ σ`{.Agda} 的位置 `θ j`{.Agda} 上存放着在 `j`{.Agda} 处记录的常元的解释：

<div class="single-line-code"><code>`lookup (θ j) (γ ++ σ) ≡ ι (lookup j (constantsFo φ))`{.Agda}</code></div>

在由两部分构成的节点处，出现列表是拼接 `p ++ q`{.Agda}，每一部分都需要关于自身出现的假设。下面两个私有引理负责限制这条假设。

**引理** (`leftHalf`{.Agda}) 给定 `p : Vec K a`{.Agda}、`q : Vec K b`{.Agda}、出现 `p ++ q`{.Agda} 上的安置 `θ : Fin (a + b) → Fin (n + k)`{.Agda} 以及关于 `p ++ q`{.Agda} 的假设 `h`{.Agda}，则对 `p`{.Agda} 和经 `padRight b`{.Agda} 读取的 `θ`{.Agda}，假设成立。
<!--ja-->
任意の配置 `θ`{.Agda} についての等式には、`θ`{.Agda} を環境に結び付ける仮定が要る。`γ : Vec S n`{.Agda} が元の変数の値を、`σ : Vec S k`{.Agda} が新しい位置の値を保持するとする。仮定は、各出現 `j`{.Agda} で、`γ ++ σ`{.Agda} の位置 `θ j`{.Agda} に `j`{.Agda} で記録された定数の解釈が入っている、というものである。

<div class="single-line-code"><code>`lookup (θ j) (γ ++ σ) ≡ ι (lookup j (constantsFo φ))`{.Agda}</code></div>

二つの部分からなる節点では、出現のリストは連結 `p ++ q`{.Agda} であり、それぞれの部分は自分の出現についての仮定を必要とする。次の二つの非公開の補題がこの仮定を制限する。

**補題** (`leftHalf`{.Agda}) `p : Vec K a`{.Agda}、`q : Vec K b`{.Agda}、出現 `p ++ q`{.Agda} の上の配置 `θ : Fin (a + b) → Fin (n + k)`{.Agda}、`p ++ q`{.Agda} についての仮定 `h`{.Agda} に対し、`p`{.Agda} と、`padRight b`{.Agda} を通して読んだ `θ`{.Agda} について仮定が成り立つ。
<!--/-->

```agda
    private
      leftHalf : ∀ {n k a b} (θ : Fin (a + b) → Fin (n + k))
                 (γ : Vec S n) (σ : Vec S k) (p : Vec K a) (q : Vec K b)
               → (∀ j → lookup (θ j) (γ ++ σ) ≡ ι (lookup j (p ++ q)))
               → (∀ i → lookup (θ (padRight b i)) (γ ++ σ) ≡ ι (lookup i p))
```

<!--en-->
**Proof** At an occurrence `i`{.Agda} of `p`{.Agda}, apply `h`{.Agda} at `padRight b i`{.Agda}. The law `lookup-padRight`{.Agda} identifies the entry of `p ++ q`{.Agda} found there with `lookup i p`{.Agda}, and `cong ι`{.Agda} turns this into an identification of the images under `ι`{.Agda}.
<!--zh-->
**证明** 在 `p`{.Agda} 的出现 `i`{.Agda} 处，把 `h`{.Agda} 用于 `padRight b i`{.Agda}。定律 `lookup-padRight`{.Agda} 把在那里找到的 `p ++ q`{.Agda} 的分量等同于 `lookup i p`{.Agda}，`cong ι`{.Agda} 再把这一等同移到 `ι`{.Agda} 的像之间。
<!--ja-->
**証明** `p`{.Agda} の出現 `i`{.Agda} では、`h`{.Agda} を `padRight b i`{.Agda} に適用する。法則 `lookup-padRight`{.Agda} がそこで見つかる `p ++ q`{.Agda} の成分を `lookup i p`{.Agda} と同一視し、`cong ι`{.Agda} がこの同一視を `ι`{.Agda} による像の同一視に移す。
<!--/-->

```agda
      leftHalf θ γ σ p q h i = h (padRight _ i) ∙ cong ι (lookup-padRight p q i)
```

<!--en-->
**Lemma** (`rightHalf`{.Agda}) For the same data, the hypothesis holds for `q`{.Agda} with `θ`{.Agda} read through `padLeft a`{.Agda}, which skips the `a`{.Agda} occurrences of `p`{.Agda}.
<!--zh-->
**引理** (`rightHalf`{.Agda}) 对同样的数据，假设对 `q`{.Agda} 和经 `padLeft a`{.Agda} 读取的 `θ`{.Agda} 成立；`padLeft a`{.Agda} 跳过 `p`{.Agda} 的 `a`{.Agda} 次出现。
<!--ja-->
**補題** (`rightHalf`{.Agda}) 同じデータに対し、`q`{.Agda} と、`padLeft a`{.Agda} を通して読んだ `θ`{.Agda} について仮定が成り立つ。`padLeft a`{.Agda} は `p`{.Agda} の `a`{.Agda} 個の出現を飛ばす。
<!--/-->

```agda
      rightHalf : ∀ {n k a b} (θ : Fin (a + b) → Fin (n + k))
                  (γ : Vec S n) (σ : Vec S k) (p : Vec K a) (q : Vec K b)
                → (∀ j → lookup (θ j) (γ ++ σ) ≡ ι (lookup j (p ++ q)))
                → (∀ j → lookup (θ (padLeft a j)) (γ ++ σ) ≡ ι (lookup j q))
```

<!--en-->
**Proof** At an occurrence `j`{.Agda} of `q`{.Agda}, apply `h`{.Agda} at `padLeft a j`{.Agda}. The law `lookup-padLeft`{.Agda} identifies the entry found there with `lookup j q`{.Agda}, and `cong ι`{.Agda} carries this to the images under `ι`{.Agda}, as before. The induction below uses `leftHalf`{.Agda} for the first part and `rightHalf`{.Agda} for the second part of every node with two parts.
<!--zh-->
**证明** 在 `q`{.Agda} 的出现 `j`{.Agda} 处，把 `h`{.Agda} 用于 `padLeft a j`{.Agda}。定律 `lookup-padLeft`{.Agda} 把在那里找到的分量等同于 `lookup j q`{.Agda}，`cong ι`{.Agda} 再像前面一样把它移到 `ι`{.Agda} 的像之间。下面的归纳在每个由两部分构成的节点处，对前一部分用 `leftHalf`{.Agda}，对后一部分用 `rightHalf`{.Agda}。
<!--ja-->
**証明** `q`{.Agda} の出現 `j`{.Agda} では、`h`{.Agda} を `padLeft a j`{.Agda} に適用する。法則 `lookup-padLeft`{.Agda} がそこで見つかる成分を `lookup j q`{.Agda} と同一視し、先ほどと同じく `cong ι`{.Agda} がそれを `ι`{.Agda} による像の同一視に移す。以下の帰納法は、二つの部分からなるすべての節点で、前の部分に `leftHalf`{.Agda} を、後の部分に `rightHalf`{.Agda} を使う。
<!--/-->

```agda
      rightHalf {a = a} θ γ σ p q h j = h (padLeft a j) ∙ cong ι (lookup-padLeft a p q j)
```

<!--en-->
**Lemma** (`⟦⟧-place`{.Agda}) For a term `t : Term K n`{.Agda}, a placement `θ`{.Agda}, environments `γ : Vec S n`{.Agda} and `σ : Vec S k`{.Agda}, and the hypothesis for `constantsTm t`{.Agda}, the value of `t`{.Agda} at `γ`{.Agda} equals the value of `placeTm t θ`{.Agda} at `γ ++ σ`{.Agda}.
<!--zh-->
**引理** (`⟦⟧-place`{.Agda}) 给定词项 `t : Term K n`{.Agda}、安置 `θ`{.Agda}、环境 `γ : Vec S n`{.Agda} 与 `σ : Vec S k`{.Agda}，以及关于 `constantsTm t`{.Agda} 的假设，则 `t`{.Agda} 在 `γ`{.Agda} 处的值等于 `placeTm t θ`{.Agda} 在 `γ ++ σ`{.Agda} 处的值。
<!--ja-->
**補題** (`⟦⟧-place`{.Agda}) 項 `t : Term K n`{.Agda}、配置 `θ`{.Agda}、環境 `γ : Vec S n`{.Agda} と `σ : Vec S k`{.Agda}、`constantsTm t`{.Agda} についての仮定に対し、`γ`{.Agda} での `t`{.Agda} の値は、`γ ++ σ`{.Agda} での `placeTm t θ`{.Agda} の値に等しい。
<!--/-->

```agda
    ⟦⟧-place : ∀ {n k} (t : Term K n) (θ : Fin (countTm t) → Fin (n + k))
               (γ : Vec S n) (σ : Vec S k)
             → (∀ j → lookup (θ j) (γ ++ σ) ≡ ι (lookup j (constantsTm t)))
             → ⟦ t ⟧ γ ≡ ⟦ placeTm t θ ⟧₀ (γ ++ σ)
```

<!--en-->
**Proof** Split on `t`{.Agda}. For a constant `con c`{.Agda}, the left side is `ι c`{.Agda} and the right side is the entry of `γ ++ σ`{.Agda} at `θ zero`{.Agda}. The hypothesis at the only occurrence `zero`{.Agda} equates them in the opposite direction, so `sym (h zero)`{.Agda} proves this case. For a variable `var i`{.Agda}, the left side is `lookup i γ`{.Agda} and the right side is the entry at `padRight k i`{.Agda}. The law `lookup-padRight`{.Agda} equates them, again in the opposite direction.
<!--zh-->
**证明** 对 `t`{.Agda} 分情形。对常元 `con c`{.Agda}，左边是 `ι c`{.Agda}，右边是 `γ ++ σ`{.Agda} 在 `θ zero`{.Agda} 处的分量。唯一一次出现 `zero`{.Agda} 处的假设以相反的方向等同二者，所以 `sym (h zero)`{.Agda} 证明这一情形。对变元 `var i`{.Agda}，左边是 `lookup i γ`{.Agda}，右边是位置 `padRight k i`{.Agda} 上的分量。定律 `lookup-padRight`{.Agda} 等同二者，方向同样相反。
<!--ja-->
**証明** `t`{.Agda} について場合分けする。定数 `con c`{.Agda} では、左辺は `ι c`{.Agda}、右辺は `γ ++ σ`{.Agda} の `θ zero`{.Agda} での成分である。ただ一つの出現 `zero`{.Agda} での仮定が両者を逆向きに等しいとするので、`sym (h zero)`{.Agda} がこの場合を証明する。変数 `var i`{.Agda} では、左辺は `lookup i γ`{.Agda}、右辺は位置 `padRight k i`{.Agda} の成分である。法則 `lookup-padRight`{.Agda} が両者を、やはり逆向きに等しいとする。
<!--/-->

```agda
    ⟦⟧-place (con c) θ γ σ h = sym (h zero)
    ⟦⟧-place (var i) θ γ σ h = sym (lookup-padRight γ σ i)
```

<!--en-->
**Lemma** (`⊨-place`{.Agda}) For a formula `φ : Formula K n`{.Agda}, a placement `θ`{.Agda}, environments `γ`{.Agda} and `σ`{.Agda}, and the hypothesis for `constantsFo φ`{.Agda}, the truth value `γ ⊨ φ`{.Agda} equals the truth value of `placeFo φ θ`{.Agda} at `γ ++ σ`{.Agda}. The equality is a path in `Ω`{.Agda}.
<!--zh-->
**引理** (`⊨-place`{.Agda}) 给定公式 `φ : Formula K n`{.Agda}、安置 `θ`{.Agda}、环境 `γ`{.Agda} 与 `σ`{.Agda}，以及关于 `constantsFo φ`{.Agda} 的假设，则真值 `γ ⊨ φ`{.Agda} 等于 `placeFo φ θ`{.Agda} 在 `γ ++ σ`{.Agda} 处的真值。这里的相等是 `Ω`{.Agda} 中的路径。
<!--ja-->
**補題** (`⊨-place`{.Agda}) 論理式 `φ : Formula K n`{.Agda}、配置 `θ`{.Agda}、環境 `γ`{.Agda} と `σ`{.Agda}、`constantsFo φ`{.Agda} についての仮定に対し、真理値 `γ ⊨ φ`{.Agda} は、`γ ++ σ`{.Agda} での `placeFo φ θ`{.Agda} の真理値に等しい。この等しさは `Ω`{.Agda} のパスである。
<!--/-->

```agda
    ⊨-place : ∀ {n k} (φ : Formula K n) (θ : Fin (countFo φ) → Fin (n + k))
              (γ : Vec S n) (σ : Vec S k)
            → (∀ j → lookup (θ j) (γ ++ σ) ≡ ι (lookup j (constantsFo φ)))
            → (γ ⊨ φ) ≡ ((γ ++ σ) ⊨₀ placeFo φ θ)
```

<!--en-->
**Proof** By induction on `φ`{.Agda}, for arbitrary `θ`{.Agda}, `γ`{.Agda} and `σ`{.Agda}. For an atom `t ∈̇ u`{.Agda}, both sides apply `∈ˢ`{.Agda} to the values of two terms, so by `cong₂ _∈ˢ_`{.Agda} the goal becomes two equalities of values. The term lemma proves each of them at the placement that `placeFo`{.Agda} used for that term. The hypothesis is restricted by `leftHalf`{.Agda} for `t`{.Agda} and by `rightHalf`{.Agda} for `u`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳，`θ`{.Agda}、`γ`{.Agda} 与 `σ`{.Agda} 任意。对原子 `t ∈̇ u`{.Agda}，两边都把 `∈ˢ`{.Agda} 作用于两个词项的值，所以经 `cong₂ _∈ˢ_`{.Agda}，目标化为两个值的相等。词项引理在 `placeFo`{.Agda} 为相应词项所用的安置处证明每个相等。假设对 `t`{.Agda} 经 `leftHalf`{.Agda} 限制，对 `u`{.Agda} 经 `rightHalf`{.Agda} 限制。
<!--ja-->
**証明** 任意の `θ`{.Agda}、`γ`{.Agda}、`σ`{.Agda} について、`φ`{.Agda} についての帰納法で示す。原子 `t ∈̇ u`{.Agda} では、両辺とも二つの項の値に `∈ˢ`{.Agda} を適用するので、`cong₂ _∈ˢ_`{.Agda} によりゴールは二つの値の等しさとなる。項の補題が、`placeFo`{.Agda} がその項に用いた配置で、それぞれを証明する。仮定は、`t`{.Agda} については `leftHalf`{.Agda} で、`u`{.Agda} については `rightHalf`{.Agda} で制限する。
<!--/-->

```agda
    ⊨-place (t ∈̇ u) θ γ σ h = cong₂ _∈ˢ_
      (⟦⟧-place t (λ i → θ (padRight (countTm u) i)) γ σ
        (leftHalf θ γ σ (constantsTm t) (constantsTm u) h))
      (⟦⟧-place u (λ j → θ (padLeft (countTm t) j)) γ σ
        (rightHalf θ γ σ (constantsTm t) (constantsTm u) h))
```

<!--en-->
The equality atom is the same, with `≈ˢ`{.Agda} in place of `∈ˢ`{.Agda}.
<!--zh-->
相等原子的情形相同，只是以 `≈ˢ`{.Agda} 代替 `∈ˢ`{.Agda}。
<!--ja-->
等号の原子も同様であり、`∈ˢ`{.Agda} の代わりに `≈ˢ`{.Agda} を使う。
<!--/-->

```agda
    ⊨-place (t ≐ u) θ γ σ h = cong₂ _≈ˢ_
      (⟦⟧-place t (λ i → θ (padRight (countTm u) i)) γ σ
        (leftHalf θ γ σ (constantsTm t) (constantsTm u) h))
      (⟦⟧-place u (λ j → θ (padLeft (countTm t) j)) γ σ
        (rightHalf θ γ σ (constantsTm t) (constantsTm u) h))
```

<!--en-->
For a conjunction `φ ∧̇ ψ`{.Agda}, both sides combine the readings of the two parts with `T._∧_`{.Agda}. With the hypothesis split between `constantsFo φ`{.Agda} and `constantsFo ψ`{.Agda}, the induction hypotheses for `φ`{.Agda} and `ψ`{.Agda} give the goal by `cong₂ T._∧_`{.Agda}.
<!--zh-->
对合取 `φ ∧̇ ψ`{.Agda}，两边都用 `T._∧_`{.Agda} 组合两部分的读法。把假设在 `constantsFo φ`{.Agda} 与 `constantsFo ψ`{.Agda} 之间拆分后，`φ`{.Agda} 与 `ψ`{.Agda} 的归纳假设经 `cong₂ T._∧_`{.Agda} 给出目标。
<!--ja-->
連言 `φ ∧̇ ψ`{.Agda} では、両辺とも二つの部分の読みを `T._∧_`{.Agda} で組み合わせる。仮定を `constantsFo φ`{.Agda} と `constantsFo ψ`{.Agda} に分ければ、`φ`{.Agda} と `ψ`{.Agda} についての帰納法の仮定から、`cong₂ T._∧_`{.Agda} によってゴールが得られる。
<!--/-->

```agda
    ⊨-place (φ ∧̇ ψ) θ γ σ h = cong₂ T._∧_
      (⊨-place φ (λ i → θ (padRight (countFo ψ) i)) γ σ
        (leftHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
      (⊨-place ψ (λ j → θ (padLeft (countFo φ) j)) γ σ
        (rightHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
```

<!--en-->
Disjunction is the same, with `T._∨_`{.Agda}.
<!--zh-->
析取的情形相同，只是换成 `T._∨_`{.Agda}。
<!--ja-->
選言も同様であり、`T._∨_`{.Agda} を使う。
<!--/-->

```agda
    ⊨-place (φ ∨̇ ψ) θ γ σ h = cong₂ T._∨_
      (⊨-place φ (λ i → θ (padRight (countFo ψ) i)) γ σ
        (leftHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
      (⊨-place ψ (λ j → θ (padLeft (countFo φ) j)) γ σ
        (rightHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
```

<!--en-->
Implication is the same, with `T._⇒_`{.Agda}.
<!--zh-->
蕴涵的情形相同，只是换成 `T._⇒_`{.Agda}。
<!--ja-->
含意も同様であり、`T._⇒_`{.Agda} を使う。
<!--/-->

```agda
    ⊨-place (φ ⇒̇ ψ) θ γ σ h = cong₂ T._⇒_
      (⊨-place φ (λ i → θ (padRight (countFo ψ) i)) γ σ
        (leftHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
      (⊨-place ψ (λ j → θ (padLeft (countFo φ) j)) γ σ
        (rightHalf θ γ σ (constantsFo φ) (constantsFo ψ) h))
```

<!--en-->
Falsity is `T.⊥`{.Agda} on both sides, so `refl`{.Agda} proves it. For `∃̇ φ`{.Agda}, both sides apply `T.∃[_]`{.Agda} to a function of `x : S`{.Agda}, so by function extensionality the goal becomes the equality of the two bodies at each `x`{.Agda}. The left body is read at `x ∷ γ`{.Agda}. The right body is the replacement at the placement `λ j → suc (θ j)`{.Agda}, read at `x ∷ (γ ++ σ)`{.Agda}, which is `(x ∷ γ) ++ σ`{.Agda} by the definition of `_++_`{.Agda}. Looking up `suc (θ j)`{.Agda} there computes to looking up `θ j`{.Agda} in `γ ++ σ`{.Agda}, so the induction hypothesis at `x ∷ γ`{.Agda} applies with the same `h`{.Agda}. The universal quantifier is the same, with `T.∀[_]`{.Agda}.
<!--zh-->
假在两边都是 `T.⊥`{.Agda}，由 `refl`{.Agda} 证明。对 `∃̇ φ`{.Agda}，两边都把 `T.∃[_]`{.Agda} 作用于 `x : S`{.Agda} 的函数，所以由函数外延性，目标化为两个公式体在每个 `x`{.Agda} 处的相等。左边的公式体在 `x ∷ γ`{.Agda} 处读。右边的公式体是安置 `λ j → suc (θ j)`{.Agda} 下的替换结果，在 `x ∷ (γ ++ σ)`{.Agda} 处读；按 `_++_`{.Agda} 的定义，这就是 `(x ∷ γ) ++ σ`{.Agda}。在那里查 `suc (θ j)`{.Agda}，按计算就是在 `γ ++ σ`{.Agda} 中查 `θ j`{.Agda}，所以 `x ∷ γ`{.Agda} 处的归纳假设可以沿用同一个 `h`{.Agda}。全称量词的情形相同，只是换成 `T.∀[_]`{.Agda}。
<!--ja-->
偽は両辺とも `T.⊥`{.Agda} なので、`refl`{.Agda} で証明できる。`∃̇ φ`{.Agda} では、両辺とも `x : S`{.Agda} の関数に `T.∃[_]`{.Agda} を適用するので、関数外延性により、ゴールは各 `x`{.Agda} での二つの本体の等しさとなる。左辺の本体は `x ∷ γ`{.Agda} で読む。右辺の本体は配置 `λ j → suc (θ j)`{.Agda} での置き換えの結果であり、`x ∷ (γ ++ σ)`{.Agda} で読む。これは `_++_`{.Agda} の定義により `(x ∷ γ) ++ σ`{.Agda} である。そこで `suc (θ j)`{.Agda} を参照することは、計算により `γ ++ σ`{.Agda} で `θ j`{.Agda} を参照することになるので、`x ∷ γ`{.Agda} での帰納法の仮定は同じ `h`{.Agda} のまま使える。全称量化子も `T.∀[_]`{.Agda} で同様である。
<!--/-->

```agda
    ⊨-place ⊥̇       θ γ σ h = refl
    ⊨-place (∃̇ φ)   θ γ σ h = cong T.∃[_] (funExt (λ x →
      ⊨-place φ (λ j → suc (θ j)) (x ∷ γ) σ h))
    ⊨-place (∀̇ φ)   θ γ σ h = cong T.∀[_] (funExt (λ x →
      ⊨-place φ (λ j → suc (θ j)) (x ∷ γ) σ h))
```

<!--en-->
For `∀̇∈ t φ`{.Agda}, the body at each `x`{.Agda} is an implication whose premise is the guard `x ∈ˢ ⟦ t ⟧ γ`{.Agda}. With the hypothesis restricted by `leftHalf`{.Agda}, the term lemma rewrites the value of the bound. With the hypothesis restricted by `rightHalf`{.Agda}, the induction hypothesis at `x ∷ γ`{.Agda} rewrites the body, where the shift by `suc`{.Agda} cancels as before. Congruence of `T._⇒_`{.Agda} joins the two parts.
<!--zh-->
对 `∀̇∈ t φ`{.Agda}，每个 `x`{.Agda} 处的公式体是以守卫 `x ∈ˢ ⟦ t ⟧ γ`{.Agda} 为前提的蕴涵。把假设经 `leftHalf`{.Agda} 限制后，词项引理改写界限的值；把假设经 `rightHalf`{.Agda} 限制后，`x ∷ γ`{.Agda} 处的归纳假设改写公式体，其中 `suc`{.Agda} 的移位同前面一样抵消。`T._⇒_`{.Agda} 的同余合并两部分。
<!--ja-->
`∀̇∈ t φ`{.Agda} では、各 `x`{.Agda} での本体は、ガード `x ∈ˢ ⟦ t ⟧ γ`{.Agda} を前提とする含意である。仮定を `leftHalf`{.Agda} で制限すれば、項の補題が限界の値を書き換える。仮定を `rightHalf`{.Agda} で制限すれば、`x ∷ γ`{.Agda} での帰納法の仮定が本体を書き換え、`suc`{.Agda} によるずれは先ほどと同じく打ち消される。`T._⇒_`{.Agda} の合同性が二つの部分を合わせる。
<!--/-->

```agda
    ⊨-place (∀̇∈ t φ) θ γ σ h = cong T.∀[_] (funExt (λ x → cong₂ T._⇒_
      (cong (x ∈ˢ_) (⟦⟧-place t (λ i → θ (padRight (countFo φ) i)) γ σ
        (leftHalf θ γ σ (constantsTm t) (constantsFo φ) h)))
      (⊨-place φ (λ j → suc (θ (padLeft (countTm t) j))) (x ∷ γ) σ
        (rightHalf θ γ σ (constantsTm t) (constantsFo φ) h))))
```

<!--en-->
The bounded existential is the same, with `T.∃[_]`{.Agda} and `T._∧_`{.Agda}. Thus satisfaction is preserved for every formula and every placement that satisfies the hypothesis.
<!--zh-->
有界存在量词的情形相同，只是换成 `T.∃[_]`{.Agda} 与 `T._∧_`{.Agda}。因此，对每条公式以及满足假设的每个安置，满足关系都得到保持。
<!--ja-->
有界な存在量化子も同様であり、`T.∃[_]`{.Agda} と `T._∧_`{.Agda} を使う。したがって、すべての論理式と、仮定を満たすすべての配置について、充足関係は保たれる。
<!--/-->

```agda
    ⊨-place (∃̇∈ t φ) θ γ σ h = cong T.∃[_] (funExt (λ x → cong₂ T._∧_
      (cong (x ∈ˢ_) (⟦⟧-place t (λ i → θ (padRight (countFo φ) i)) γ σ
        (leftHalf θ γ σ (constantsTm t) (constantsFo φ) h)))
      (⊨-place φ (λ j → suc (θ (padLeft (countTm t) j))) (x ∷ γ) σ
        (rightHalf θ γ σ (constantsTm t) (constantsFo φ) h))))
```

<!--en-->
The abstraction uses the placement `padLeft n`{.Agda}, and its parameters are the interpreted constants. For these choices the hypothesis is no longer an assumption: it follows from the laws `lookup-padLeft`{.Agda} and `lookup-map`{.Agda}.

**Theorem** (`⊨-abs`{.Agda}) For a formula `φ : Formula K n`{.Agda} and an environment `γ : Vec S n`{.Agda}, the truth value `γ ⊨ φ`{.Agda} equals the truth value of `absFo φ`{.Agda} at `γ ++ map ι (constantsFo φ)`{.Agda}.
<!--zh-->
抽象使用安置 `padLeft n`{.Agda}，其参数是经解释的常元。对这样的选择，假设不再是前提，而是由定律 `lookup-padLeft`{.Agda} 与 `lookup-map`{.Agda} 得到。

**定理** (`⊨-abs`{.Agda}) 给定公式 `φ : Formula K n`{.Agda} 与环境 `γ : Vec S n`{.Agda}，真值 `γ ⊨ φ`{.Agda} 等于 `absFo φ`{.Agda} 在 `γ ++ map ι (constantsFo φ)`{.Agda} 处的真值。
<!--ja-->
抽象化は配置 `padLeft n`{.Agda} を使い、そのパラメータは解釈した定数である。この選び方では、仮定はもはや前提ではなく、法則 `lookup-padLeft`{.Agda} と `lookup-map`{.Agda} から従う。

**定理** (`⊨-abs`{.Agda}) 論理式 `φ : Formula K n`{.Agda} と環境 `γ : Vec S n`{.Agda} に対し、真理値 `γ ⊨ φ`{.Agda} は、`γ ++ map ι (constantsFo φ)`{.Agda} での `absFo φ`{.Agda} の真理値に等しい。
<!--/-->

```agda
    ⊨-abs : ∀ {n} (φ : Formula K n) (γ : Vec S n)
          → (γ ⊨ φ) ≡ ((γ ++ map ι (constantsFo φ)) ⊨₀ absFo φ)
```

<!--en-->
**Proof** Apply `⊨-place`{.Agda} at the placement `padLeft n`{.Agda}, which defines `absFo φ`{.Agda}, with `σ`{.Agda} taken to be `map ι (constantsFo φ)`{.Agda}. It remains to prove the hypothesis, called `hyp`{.Agda}: at each occurrence `j`{.Agda}, the entry of the extended environment at `padLeft n j`{.Agda} is `ι (lookup j (constantsFo φ))`{.Agda}.
<!--zh-->
**证明** 在定义 `absFo φ`{.Agda} 的安置 `padLeft n`{.Agda} 处应用 `⊨-place`{.Agda}，并取 `σ`{.Agda} 为 `map ι (constantsFo φ)`{.Agda}。接下来要证明这条假设，记作 `hyp`{.Agda}：在每次出现 `j`{.Agda} 处，扩张后的环境在 `padLeft n j`{.Agda} 处的分量是 `ι (lookup j (constantsFo φ))`{.Agda}。
<!--ja-->
**証明** `absFo φ`{.Agda} を定める配置 `padLeft n`{.Agda} で `⊨-place`{.Agda} を適用し、`σ`{.Agda} として `map ι (constantsFo φ)`{.Agda} をとる。残るのは仮定 `hyp`{.Agda} の証明である。すなわち各出現 `j`{.Agda} で、拡張した環境の `padLeft n j`{.Agda} での成分が `ι (lookup j (constantsFo φ))`{.Agda} であることを示す。
<!--/-->

```agda
    ⊨-abs {n} φ γ = ⊨-place φ (padLeft n) γ (map ι (constantsFo φ)) hyp
      where
      hyp : ∀ j → lookup (padLeft n j) (γ ++ map ι (constantsFo φ))
                ≡ ι (lookup j (constantsFo φ))
```

<!--en-->
The law `lookup-padLeft`{.Agda} finds this entry at `j`{.Agda} in the appended vector `map ι (constantsFo φ)`{.Agda}, and `lookup-map`{.Agda} moves `ι`{.Agda} outside the lookup.
<!--zh-->
定律 `lookup-padLeft`{.Agda} 在接上的向量 `map ι (constantsFo φ)`{.Agda} 的位置 `j`{.Agda} 处找到这个分量，`lookup-map`{.Agda} 再把 `ι`{.Agda} 移到查找之外。
<!--ja-->
法則 `lookup-padLeft`{.Agda} がこの成分を、つないだベクトル `map ι (constantsFo φ)`{.Agda} の位置 `j`{.Agda} に見つけ、`lookup-map`{.Agda} が `ι`{.Agda} を参照の外へ出す。
<!--/-->

```agda
      hyp j = lookup-padLeft n γ (map ι (constantsFo φ)) j
            ∙ lookup-map ι (constantsFo φ) j
```

<!--en-->
In the example of the previous section, take `γ = x ∷ []`{.Agda}. The extended environment is `x ∷ ι a ∷ ι a ∷ ι b ∷ []`{.Agda}, and on both sides the truth value is the conjunction, in `𝒯`{.Agda}, of `x ∈ˢ ι a`{.Agda} and `ι a ∈ˢ ι b`{.Agda}.

A formula with one free variable is how set theory defines a subset: its elements are the objects that satisfy the formula. For this case the theorem gives the form of definability from parameters with which the chapter began. The element under test comes first, and the parameters follow.

**Corollary** (`⊨-abs₁`{.Agda}) For a formula `φ : Formula K 1`{.Agda} and an element `x : S`{.Agda}, the truth value of `φ`{.Agda} at `x ∷ []`{.Agda} equals the truth value of `absFo φ`{.Agda} at `x ∷ map ι (constantsFo φ)`{.Agda}. It is the theorem at `γ = x ∷ []`{.Agda}, since `(x ∷ []) ++ σ`{.Agda} computes to `x ∷ σ`{.Agda}.
<!--zh-->
在上一节的例子中取 `γ = x ∷ []`{.Agda}。扩张后的环境是 `x ∷ ι a ∷ ι a ∷ ι b ∷ []`{.Agda}，两边的真值都是 `x ∈ˢ ι a`{.Agda} 与 `ι a ∈ˢ ι b`{.Agda} 在 `𝒯`{.Agda} 中的合取。

集合论正是用含一个自由变元的公式来定义子集：子集的元素就是满足该公式的对象。对这种情形，定理给出本章开头所说的带参数可定义的形式：受检验的元素在前，参数在后。

**推论** (`⊨-abs₁`{.Agda}) 给定公式 `φ : Formula K 1`{.Agda} 与元素 `x : S`{.Agda}，`φ`{.Agda} 在 `x ∷ []`{.Agda} 处的真值等于 `absFo φ`{.Agda} 在 `x ∷ map ι (constantsFo φ)`{.Agda} 处的真值。这就是定理在 `γ = x ∷ []`{.Agda} 处的情形，因为 `(x ∷ []) ++ σ`{.Agda} 按计算就是 `x ∷ σ`{.Agda}。
<!--ja-->
前節の例で `γ = x ∷ []`{.Agda} とする。拡張した環境は `x ∷ ι a ∷ ι a ∷ ι b ∷ []`{.Agda} であり、両辺の真理値はどちらも `x ∈ˢ ι a`{.Agda} と `ι a ∈ˢ ι b`{.Agda} の `𝒯`{.Agda} における連言である。

集合論は、自由変数を一つ持つ論理式によって部分集合を定義する。その要素は、論理式を満たす対象である。この場合について、定理は本章の初めに述べたパラメータ付きの定義可能性の形を与える。検査される要素が先に来て、パラメータがその後に続く。

**系** (`⊨-abs₁`{.Agda}) 論理式 `φ : Formula K 1`{.Agda} と要素 `x : S`{.Agda} に対し、`x ∷ []`{.Agda} での `φ`{.Agda} の真理値は、`x ∷ map ι (constantsFo φ)`{.Agda} での `absFo φ`{.Agda} の真理値に等しい。これは `γ = x ∷ []`{.Agda} での定理である。`(x ∷ []) ++ σ`{.Agda} は計算により `x ∷ σ`{.Agda} になるからである。
<!--/-->

```agda
    ⊨-abs₁ : (φ : Formula K 1) (x : S)
           → ((x ∷ []) ⊨ φ) ≡ ((x ∷ map ι (constantsFo φ)) ⊨₀ absFo φ)
    ⊨-abs₁ φ x = ⊨-abs φ (x ∷ [])
```
</div>
</details>

</div>
</details>

<!--en-->
## Recap

`placeTm`{.Agda} and `placeFo`{.Agda} replace each constant occurrence by the variable that a placement assigns to it, and keep every original variable in place. `absFo`{.Agda} uses the placement that puts one new variable for each occurrence after the original ones, so no equality of constant names is ever decided. For every placement, `⟦⟧-place`{.Agda} and `⊨-place`{.Agda} show that the replacement preserves values and truth values, provided the new positions hold the interpreted constants. `⊨-abs`{.Agda} establishes this proviso for the abstraction, whose environment is extended by the interpreted constants in order. Thus every formula with constants has the same truth value as a parameter-free formula whose parameters are its interpreted constants. `⊨-abs₁`{.Agda} gives this form for formulas with one free variable.
<!--zh-->
## 小结

`placeTm`{.Agda} 与 `placeFo`{.Agda} 把常元的每次出现替换为安置所指定的变元，并让每个原有变元留在原位。`absFo`{.Agda} 所用的安置为每次出现在原变元之后放一个新变元，因此从不需要判断常元名是否相等。对每个安置，只要新位置上存放着经解释的常元，`⟦⟧-place`{.Agda} 与 `⊨-place`{.Agda} 就表明替换保持值与真值。`⊨-abs`{.Agda} 对抽象确立了这个条件，抽象的环境按次序接上经解释的常元。因此每条带常元的公式都与一条无参公式具有相同的真值，这条无参公式的参数就是原公式经解释的常元；`⊨-abs₁`{.Agda} 对含一个自由变元的公式给出这种形式。
<!--ja-->
## まとめ

`placeTm`{.Agda} と `placeFo`{.Agda} は、定数の各出現を配置が割り当てる変数に置き換え、元の変数はそれぞれの位置に残す。`absFo`{.Agda} は、出現ごとに新しい変数を一つずつ元の変数の後ろに置く配置を使うので、定数名の等しさを判定する必要は一度も生じない。新しい位置に解釈した定数が入っていれば、どの配置についても、`⟦⟧-place`{.Agda} と `⊨-place`{.Agda} は置き換えが値と真理値を保つことを示す。`⊨-abs`{.Agda} は抽象化についてこの条件を確かめる。抽象化の環境には、解釈した定数が順に付け加えられる。したがって、定数を含むどの論理式も、解釈した定数をパラメータとする無パラメータ論理式と同じ真理値を持つ。`⊨-abs₁`{.Agda} は、自由変数を一つ持つ論理式についてこの形を与える。
<!--/-->
