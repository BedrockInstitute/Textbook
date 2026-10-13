```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Describing the closed domain of formula codes
<!--zh-->
# 描述封闭的公式码定义域
<!--ja-->
# 閉じた論理式符号の定義域を記述する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter writes `codesAt`{.Agda}, a bounded formula describing the closed domain of formula codes. Its shape half `shapeAt`{.Agda} says that every key in a candidate set has one of the ten constructor forms, its closure half `closeAt`{.Agda} says that the set contains the keys of the subformulas each constructor demands, and `Δ₀-codesAt`{.Agda} shows the whole formula is bounded. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章写出 `codesAt`{.Agda}，这是一条描述封闭的公式码定义域的有界公式。其形状部分 `shapeAt`{.Agda} 说候选集中每个键都具有十种构造子形式之一，其封闭部分 `closeAt`{.Agda} 说该集合包含各构造子所要求的子公式的键，而 `Δ₀-codesAt`{.Agda} 证明整条公式是有界的。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、閉じた論理式符号の定義域を記述する有界な論理式 `codesAt`{.Agda} を書き下す。その形の部分 `shapeAt`{.Agda} は、候補集合のすべての鍵が十個の構成子の形のいずれかを持つことを述べ、閉性の部分 `closeAt`{.Agda} は、各構成子が要求する部分式の鍵を集合が含むことを述べる。`Δ₀-codesAt`{.Agda} は式全体が有界であることを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.CodeDomain {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Syntax using
  ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using
  ( checkΔ₀; Δ₀ )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; appAt )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; i0; i1; i2; i3; i4; i5; i6; i7; i8; sh )
import L.Coding.Expressions {ℓ} Ω♯r as CodingExpressions
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; sndEx; sndAll; bothEx; bothAll; bigOr )
```

<!--en-->
## What the description must say

The formulas of the object language are coded as sets, and a recursion over formulas needs a set that contains the keys of all of them. The key of a formula pairs its arity with its code, and a code pairs a tag, one of the ten numerals from zero to nine that name the constructors, with a payload. To use such a set inside the model, we need a formula in the language of set theory that recognizes it, and the formula should only use bounded quantifiers so that it means the same in every transitive class. This chapter writes that formula for a candidate set `C`{.Agda} of keys. It takes three more parameters: a set `w`{.Agda} of constants, a set `E`{.Agda} whose entries supply the arities as first components, and ten positions `N`{.Agda} that hold the tags, so that the formula names no constant of its own.

The formulas are read over `S`{.Agda}, the constructible sets. Keys are nested pairs, and the expression language of [PairExpression](L.Coding.Expressions.html#PairExpression){.Agda}, with the constructors `E.slot`{.Agda} and `E.pair`{.Agda}, writes such a nested pair once; `E.member`{.Agda} turns it into a membership formula.
<!--zh-->
## 描述必须说什么

对象语言的公式被编码为集合，对公式的递归需要一个含有所有这些公式的键的集合。公式的键把它的元数与它的码配成对，而码把一个标签与一个载荷配成对，标签是命名十个构造子的从零到九的十个数码之一。要在模型内部使用这样的集合，我们需要一条集合论语言中的公式来识别它，并且这条公式只使用有界量词，使它在每个传递类中含义相同。本章为候选的键集合 `C`{.Agda} 写出这条公式。它还有三个参数：提供常元的集合 `w`{.Agda}、以元数为第一分量的条目所成的集合 `E`{.Agda}，以及保存标签的十个位置 `N`{.Agda}，因此公式本身不命名任何常元。

公式在 `S`{.Agda}，即可构造集合上读出。键是嵌套的有序对，[PairExpression](L.Coding.Expressions.html#PairExpression){.Agda} 的表达式语言用构造子 `E.slot`{.Agda} 与 `E.pair`{.Agda} 把这样的嵌套对写一次，`E.member`{.Agda} 再把它变成成员关系公式。
<!--ja-->
## 記述が述べるべきこと

対象言語の論理式は集合として符号化され、論理式についての再帰には、そのすべての鍵を含む集合が必要である。論理式の鍵はそのアリティと符号の対であり、符号は、構成子に名前を与える 0 から 9 までの十個の数項のいずれかであるタグと、ペイロードの対である。このような集合をモデルの内部で使うには、集合論の言語でそれを認識する論理式が要る。その論理式は有界量化子しか使わないようにして、どの推移的クラスでも同じ意味をもつようにする。本章は、鍵の候補の集合 `C`{.Agda} についてこの論理式を書く。パラメータはさらに三つある。定数を与える集合 `w`{.Agda}、アリティを第一成分とする項目の集合 `E`{.Agda}、タグを保持する十個の位置 `N`{.Agda} であり、論理式自身はどの定数も名指さない。

論理式は構成可能集合 `S`{.Agda} 上で読まれる。鍵は入れ子の順序対であり、[PairExpression](L.Coding.Expressions.html#PairExpression){.Agda} の式の言語は、構成子 `E.slot`{.Agda} と `E.pair`{.Agda} によってその入れ子の対を一度だけ書き、`E.member`{.Agda} がそれを所属の論理式にする。
<!--/-->

```agda
module E = CodingExpressions.PairExpression
open ZFStructure 𝒮̃ʟ using ( S )
```

<!--en-->
## Term codes and key templates

Both the shape and the closure clauses ask whether a set is the code of a term at a given arity, and whether a key of a stated form lies in `C`{.Agda}. We give these questions names first, so that the two halves of the description can state them in one line.

**Construction** (`isTm`{.Agda}) The formula `isTm t ar w N0 N1`{.Agda} says that `t`{.Agda} codes a term at the arity `ar`{.Agda}. By `sndEx`{.Agda}, it is either a pair whose tag is held in position `N0`{.Agda} and whose payload lies in `w`{.Agda}, the code of a constant, or a pair whose tag is held in position `N1`{.Agda} and whose payload lies in `ar`{.Agda}, the code of a variable. The arity is the numeral of the number of available variables, so a payload in `ar`{.Agda} is exactly a variable position below it.
<!--zh-->
## 词项码与键的模板

形状子句与封闭子句都要问：一个集合是否是给定元数下某个词项的码，以及某个给定形式的键是否属于 `C`{.Agda}。我们先给这些问题命名，使描述的两部分可以用一行陈述它们。

**构造** (`isTm`{.Agda}) 公式 `isTm t ar w N0 N1`{.Agda} 说 `t`{.Agda} 是元数 `ar`{.Agda} 下某个词项的码。由 `sndEx`{.Agda}，它或者是一个对，其标签保存在位置 `N0`{.Agda}，载荷属于 `w`{.Agda}，这是常元的码；或者是一个对，其标签保存在位置 `N1`{.Agda}，载荷属于 `ar`{.Agda}，这是变元的码。元数是可用变元个数的数码，所以属于 `ar`{.Agda} 的载荷恰是低于它的变元位置。
<!--ja-->
## 項の符号と鍵の雛形

形の節も閉性の節も、集合が与えられたアリティでの項の符号かどうか、および指定された形の鍵が `C`{.Agda} に属するかどうかを問う。まずこれらの問いに名前を与え、記述の二つの部分が一行でそれらを述べられるようにする。

**構成** (`isTm`{.Agda}) 論理式 `isTm t ar w N0 N1`{.Agda} は、`t`{.Agda} がアリティ `ar`{.Agda} での項の符号であることを述べる。`sndEx`{.Agda} により、それはタグが位置 `N0`{.Agda} に保持され、ペイロードが `w`{.Agda} に属する対、すなわち定数の符号であるか、タグが位置 `N1`{.Agda} に保持され、ペイロードが `ar`{.Agda} に属する対、すなわち変数の符号であるかのどちらかである。アリティは利用できる変数の個数の数項なので、`ar`{.Agda} に属するペイロードは、それより小さい変数位置にほかならない。
<!--/-->

```agda
isTm : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → Formula S m
isTm t ar w N0 N1 =
    sndEx t N0 (var i0 ∈̇ var (sh 2 w))
  ∨̇ sndEx t N1 (var i0 ∈̇ var (sh 2 ar))
```

<!--en-->
**Construction** (`keyUp`{.Agda}) The body of a quantifier lives one arity up, so the quantifier clauses ask for a key at the successor arity. The formula `keyUp C ar r`{.Agda} says that the key of arity one more than `ar`{.Agda} with code `r`{.Agda} belongs to `C`{.Agda}. Three bounded quantifiers reach inside `C`{.Agda} to a key, to the set that holds its two coordinates, and to its first coordinate; the pair atom `prAtL`{.Agda} identifies the key as a pair of that coordinate with `r`{.Agda}, and `sucAtL`{.Agda} identifies the coordinate as the successor of `ar`{.Agda}.
<!--zh-->
**构造** (`keyUp`{.Agda}) 量词的主体位于高一级的元数，所以量词子句要求后继元数处的键。公式 `keyUp C ar r`{.Agda} 说，元数比 `ar`{.Agda} 大一、码为 `r`{.Agda} 的键属于 `C`{.Agda}。三个有界量词依次进入 `C`{.Agda}，到达一个键、保存其两个坐标的集合，以及它的第一坐标；对原子 `prAtL`{.Agda} 把这个键认作该坐标与 `r`{.Agda} 的有序对，`sucAtL`{.Agda} 把该坐标认作 `ar`{.Agda} 的后继。
<!--ja-->
**構成** (`keyUp`{.Agda}) 量化子の本体はアリティが一つ上にあるので、量化子の節は後者のアリティでの鍵を要求する。論理式 `keyUp C ar r`{.Agda} は、アリティが `ar`{.Agda} より一大きく符号が `r`{.Agda} である鍵が `C`{.Agda} に属することを述べる。三つの有界量化子が `C`{.Agda} の内側の、鍵、その二つの座標を保持する集合、そして第一座標へと進む。対原子 `prAtL`{.Agda} はこの鍵がその座標と `r`{.Agda} の順序対であることを、`sucAtL`{.Agda} はその座標が `ar`{.Agda} の後者であることを述べる。
<!--/-->

```agda
keyUp : ∀ {m} → Fin m → Fin m → Fin m → Formula S m
keyUp C ar r =
  ∃̇∈ (var C) (∃̇∈ (var i0) (∃̇∈ (var i0)
    (prAtL i2 i0 (sh 3 r) ∧̇ sucAtL (sh 3 ar) i0)))
```

<!--en-->
**Construction** (`keyExpr`{.Agda}) The expression `keyExpr ar N p`{.Agda} writes the key `(ar , (N , p))`{.Agda}: the arity in one slot, the tag in another, and an arbitrary payload expression `p`{.Agda}.
<!--zh-->
**构造** (`keyExpr`{.Agda}) 表达式 `keyExpr ar N p`{.Agda} 写出键 `(ar , (N , p))`{.Agda}：元数在一个槽位，标签在另一个槽位，载荷是任意的表达式 `p`{.Agda}。
<!--ja-->
**構成** (`keyExpr`{.Agda}) 式 `keyExpr ar N p`{.Agda} は鍵 `(ar , (N , p))`{.Agda} を書く。アリティは一つのスロットに、タグは別のスロットにあり、ペイロードは任意の式 `p`{.Agda} である。
<!--/-->

```agda
keyExpr : ∀ {m} → Fin m → Fin m → E.Expr m → E.Expr m
keyExpr ar N p = E.pair (E.slot ar) (E.pair (E.slot N) p)
```

<!--en-->
**Construction** (`atomKeyExpr`{.Agda}) The payload of an atomic formula holds two term codes, each a pair of its own tag with its own payload. The expression `atomKeyExpr ar N Nx x Ny y`{.Agda} is `keyExpr`{.Agda} at the payload `((Nx , x) , (Ny , y))`{.Agda}, so the tags `Nx`{.Agda} and `Ny`{.Agda} can independently say that each side is a constant or a variable.
<!--zh-->
**构造** (`atomKeyExpr`{.Agda}) 原子公式的载荷含两个词项码，每个都是自己的标签与自己的载荷的对。表达式 `atomKeyExpr ar N Nx x Ny y`{.Agda} 是载荷为 `((Nx , x) , (Ny , y))`{.Agda} 处的 `keyExpr`{.Agda}，所以标签 `Nx`{.Agda} 与 `Ny`{.Agda} 可以各自说明两侧是常元还是变元。
<!--ja-->
**構成** (`atomKeyExpr`{.Agda}) 原子論理式のペイロードは二つの項の符号を含み、それぞれが自分のタグと自分のペイロードの対である。式 `atomKeyExpr ar N Nx x Ny y`{.Agda} はペイロードが `((Nx , x) , (Ny , y))`{.Agda} のときの `keyExpr`{.Agda} であり、タグ `Nx`{.Agda} と `Ny`{.Agda} が、両側がそれぞれ定数か変数かを独立に述べる。
<!--/-->

```agda
atomKeyExpr : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → E.Expr m
atomKeyExpr ar N Nx x Ny y = keyExpr ar N
  (E.pair (E.pair (E.slot Nx) (E.slot x))
    (E.pair (E.slot Ny) (E.slot y)))
```

<!--en-->
**Construction** (`bndKeyExpr`{.Agda}) A bounded quantifier carries a term code and a body code. The expression `bndKeyExpr ar N Nx x a`{.Agda} is `keyExpr`{.Agda} at the payload `((Nx , x) , a)`{.Agda}.
<!--zh-->
**构造** (`bndKeyExpr`{.Agda}) 有界量词带有一个词项码和一个主体码。表达式 `bndKeyExpr ar N Nx x a`{.Agda} 是载荷为 `((Nx , x) , a)`{.Agda} 处的 `keyExpr`{.Agda}。
<!--ja-->
**構成** (`bndKeyExpr`{.Agda}) 有界量化子は項の符号と本体の符号を運ぶ。式 `bndKeyExpr ar N Nx x a`{.Agda} はペイロードが `((Nx , x) , a)`{.Agda} のときの `keyExpr`{.Agda} である。
<!--/-->

```agda
bndKeyExpr : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → E.Expr m
bndKeyExpr ar N Nx x a = keyExpr ar N
  (E.pair (E.pair (E.slot Nx) (E.slot x)) (E.slot a))
```

<!--en-->
**Construction** (`unKey`{.Agda} `binKey`{.Agda}) Two of the membership templates are for the connectives and quantifiers whose payload is a code or a pair of codes.

- `unKey`{.Agda} The formula `unKey C ar N a`{.Agda} says that the key with tag `N`{.Agda} and the single payload `a`{.Agda} belongs to `C`{.Agda}.
- `binKey`{.Agda} The formula `binKey C ar N a b`{.Agda} says the same for the payload `(a , b)`{.Agda}.
<!--zh-->
**构造** (`unKey`{.Agda} `binKey`{.Agda}) 两个成员关系模板对应载荷是一个码或一对码的联结词与量词。

- `unKey`{.Agda} 公式 `unKey C ar N a`{.Agda} 说标签为 `N`{.Agda}、载荷为单个 `a`{.Agda} 的键属于 `C`{.Agda}。
- `binKey`{.Agda} 公式 `binKey C ar N a b`{.Agda} 对载荷 `(a , b)`{.Agda} 作同样的陈述。
<!--ja-->
**構成** (`unKey`{.Agda} `binKey`{.Agda}) 二つの所属の雛形は、ペイロードが一つの符号または符号の対である結合子と量化子のためのものである。

- `unKey`{.Agda} 論理式 `unKey C ar N a`{.Agda} は、タグが `N`{.Agda} でペイロードが単独の `a`{.Agda} である鍵が `C`{.Agda} に属することを述べる。
- `binKey`{.Agda} 論理式 `binKey C ar N a b`{.Agda} は、ペイロード `(a , b)`{.Agda} について同じことを述べる。
<!--/-->

```agda
unKey : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Formula S m
unKey C ar N a = E.member (keyExpr ar N (E.slot a)) (var C)
binKey : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → Formula S m
binKey C ar N a b = E.member (keyExpr ar N (E.pair (E.slot a) (E.slot b))) (var C)
```

<!--en-->
**Construction** (`atomKey`{.Agda} `bndKey`{.Agda}) The other two templates are for the atomic formulas and the bounded quantifiers.

- `atomKey`{.Agda} The formula `atomKey C ar N Nx x Ny y`{.Agda} says that the atomic key built by `atomKeyExpr`{.Agda} belongs to `C`{.Agda}.
- `bndKey`{.Agda} The formula `bndKey C ar N Nx x a`{.Agda} says that the bounded key built by `bndKeyExpr`{.Agda} belongs to `C`{.Agda}.
<!--zh-->
**构造** (`atomKey`{.Agda} `bndKey`{.Agda}) 另外两个模板对应原子公式与有界量词。

- `atomKey`{.Agda} 公式 `atomKey C ar N Nx x Ny y`{.Agda} 说由 `atomKeyExpr`{.Agda} 建立的原子键属于 `C`{.Agda}。
- `bndKey`{.Agda} 公式 `bndKey C ar N Nx x a`{.Agda} 说由 `bndKeyExpr`{.Agda} 建立的有界键属于 `C`{.Agda}。
<!--ja-->
**構成** (`atomKey`{.Agda} `bndKey`{.Agda}) 残る二つの雛形は、原子論理式と有界量化子のためのものである。

- `atomKey`{.Agda} 論理式 `atomKey C ar N Nx x Ny y`{.Agda} は、`atomKeyExpr`{.Agda} が作る原子の鍵が `C`{.Agda} に属することを述べる。
- `bndKey`{.Agda} 論理式 `bndKey C ar N Nx x a`{.Agda} は、`bndKeyExpr`{.Agda} が作る有界量化子の鍵が `C`{.Agda} に属することを述べる。
<!--/-->

```agda
atomKey : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → Formula S m
atomKey C ar N Nx x Ny y = E.member (atomKeyExpr ar N Nx x Ny y) (var C)
bndKey : ∀ {m} → Fin m → Fin m → Fin m → Fin m → Fin m → Fin m → Formula S m
bndKey C ar N Nx x a = E.member (bndKeyExpr ar N Nx x a) (var C)
```

<!--en-->
**Definition** (`Tags`{.Agda}) The formulas refer to the ten tags only through the positions `N`{.Agda}. The statement `Tags γ N`{.Agda} says that, in the environment `γ`{.Agda}, position `N k`{.Agda} holds the numeral `# (toℕ k)`{.Agda} for each `k`{.Agda}. It is not used to build the formula; it is the hypothesis under which the formula has its intended meaning.
<!--zh-->
**定义** (`Tags`{.Agda}) 这些公式只通过位置 `N`{.Agda} 提及十个标签。陈述 `Tags γ N`{.Agda} 说，在环境 `γ`{.Agda} 中，对每个 `k`{.Agda}，位置 `N k`{.Agda} 保存数码 `# (toℕ k)`{.Agda}。它不用于构造公式，而是公式具有预期含义所依赖的假设。
<!--ja-->
**定義** (`Tags`{.Agda}) 論理式は十個のタグに位置 `N`{.Agda} を通してのみ言及する。主張 `Tags γ N`{.Agda} は、環境 `γ`{.Agda} で、各 `k`{.Agda} について位置 `N k`{.Agda} が数項 `# (toℕ k)`{.Agda} を保持することを述べる。これは論理式を作るために使われるのではなく、論理式が意図した意味をもつための仮定である。
<!--/-->

```agda
Tags : ∀ {m} (γ : Vec S m) (N : Fin 10 → Fin m) → Type (ℓ-suc ℓ)
Tags γ N = (k : Fin 10) → (lookup (N k) γ) .fst ≡ # (toℕ k)
```

<!--en-->
**Construction** (`shN`{.Agda}) When the formula passes under `j`{.Agda} quantifiers, every position moves inward by `j`{.Agda}. The map `shN j N`{.Agda} shifts all ten tag positions at once.
<!--zh-->
**构造** (`shN`{.Agda}) 当公式经过 `j`{.Agda} 个量词时，每个位置都向内移动 `j`{.Agda}。映射 `shN j N`{.Agda} 一次移动全部十个标签位置。
<!--ja-->
**構成** (`shN`{.Agda}) 論理式が `j`{.Agda} 個の量化子の下を通るとき、すべての位置は `j`{.Agda} だけ内側へ動く。写像 `shN j N`{.Agda} は十個のタグ位置を一度にずらす。
<!--/-->

```agda
shN : ∀ {m} (j : ℕ) → (Fin 10 → Fin m) → Fin 10 → Fin (j + m)
shN j N k = sh j (N k)
```

<!--en-->
## The shape of a key

Every member of `C`{.Agda} must have the shape of a key. Its arity must occur among the entries of `E`{.Agda}, and its code must be one of the ten tagged forms. The tags and what each demands of its payload are these.

| Tag | Constructor | Payload condition |
| --- | --- | --- |
| 0, 1 | membership, equality | two term codes at the arity |
| 2, 3, 4 | conjunction, disjunction, implication | two codes whose keys at the same arity lie in `C`{.Agda} |
| 5 | falsity | the numeral zero |
| 6, 7 | existential, universal quantifier | a code whose key at the successor arity lies in `C`{.Agda} |
| 8, 9 | bounded universal, bounded existential | a term code at the arity and a code whose key at the successor arity lies in `C`{.Agda} |
: The ten tags and their payload conditions

Only five conditions occur, because constructors of one kind share one. The module `Shape`{.Agda} writes them in context, as formulas about the payload `r`{.Agda}, once for each condition and then for each tag.
<!--zh-->
## 键的形状

`C`{.Agda} 的每个成员都必须具有键的形状：它的元数必须出现在 `E`{.Agda} 的条目之中，它的码必须是十种带标签形式之一。各标签及其对载荷的要求如下。

| 标签 | 构造子 | 载荷条件 |
| --- | --- | --- |
| 0, 1 | 成员关系、相等 | 该元数下的两个词项码 |
| 2, 3, 4 | 合取、析取、蕴涵 | 两个码，它们在同一元数下的键属于 `C`{.Agda} |
| 5 | 假 | 数码零 |
| 6, 7 | 存在量词、全称量词 | 一个码，它在后继元数下的键属于 `C`{.Agda} |
| 8, 9 | 有界全称量词、有界存在量词 | 该元数下的一个词项码，以及一个在后继元数下的键属于 `C`{.Agda} 的码 |
: 十个标签及其载荷条件

实际只出现五种条件，因为同一类的构造子共用一种。模块 `Shape`{.Agda} 把它们作为关于载荷 `r`{.Agda} 的公式在语境中写出，先对每种条件写一次，再对每个标签写一次。
<!--ja-->
## 鍵の形

`C`{.Agda} の各要素は鍵の形をもたなければならない。そのアリティは `E`{.Agda} の項目の中に現れ、その符号は十種のタグ付きの形のいずれかでなければならない。タグと、それぞれがペイロードに要求することは次のとおりである。

| タグ | 構成子 | ペイロードの条件 |
| --- | --- | --- |
| 0, 1 | 所属、等号 | そのアリティでの二つの項の符号 |
| 2, 3, 4 | 連言、選言、含意 | 同じアリティでの鍵が `C`{.Agda} に属する二つの符号 |
| 5 | 偽 | 数項の零 |
| 6, 7 | 存在量化子、全称量化子 | 後者のアリティでの鍵が `C`{.Agda} に属する符号 |
| 8, 9 | 有界全称量化子、有界存在量化子 | そのアリティでの項の符号と、後者のアリティでの鍵が `C`{.Agda} に属する符号 |
: 十個のタグとそのペイロードの条件

現れる条件は五つだけである。同じ種類の構成子が一つの条件を共有するからである。モジュール `Shape`{.Agda} は、それらをペイロード `r`{.Agda} についての論理式として文脈の中に書く。まず各条件について一度、次に各タグについて書く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Shape {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The formulas for the payload sit under nine binders, which bring the candidate key, its arity, its two coordinates and the tag into scope, so the set `C`{.Agda} must be shifted by nine positions. The private abbreviation `C9`{.Agda} names the shifted position.
<!--zh-->
载荷的公式位于九个约束子之下，它们把候选的键、其元数、两个坐标与标签引入语境，所以集合 `C`{.Agda} 必须移动九个位置。私有的缩写 `C9`{.Agda} 为移动后的位置命名。
<!--ja-->
ペイロードの論理式は九つの束縛子の下にあり、それらが候補の鍵、そのアリティ、二つの座標、タグを文脈に導入するので、集合 `C`{.Agda} は九つ分ずらさなければならない。非公開の略記 `C9`{.Agda} がずらした位置に名前を与える。
<!--/-->

```agda
  private
    C9 : Fin (9 + m)
    C9 = sh 9 C
```

<!--en-->
**Construction** (`atomPay`{.Agda} `binPay`{.Agda} `conPay`{.Agda} `quPay`{.Agda} `bqPay`{.Agda}) The five conditions on the payload `r`{.Agda}.

- `atomPay`{.Agda} The condition says that `r`{.Agda} is a pair of two term codes, each satisfying `isTm`{.Agda} at the arity.
- `binPay`{.Agda} The condition says that `r`{.Agda} is a pair of two codes whose keys at the same arity belong to `C`{.Agda}.
- `conPay`{.Agda} The condition says that `r`{.Agda} is the numeral zero.
- `quPay`{.Agda} The condition says that the key of `r`{.Agda} at the successor arity belongs to `C`{.Agda}.
- `bqPay`{.Agda} The condition says that `r`{.Agda} is a pair of a term code at the arity with a code whose key at the successor arity belongs to `C`{.Agda}.

An atomic formula takes two term codes. We split `r`{.Agda} into its two coordinates by `bothEx`{.Agda}, which quantifies over a pair and its two coordinates with bounded quantifiers, and apply `isTm`{.Agda} to each.
<!--zh-->
**构造** (`atomPay`{.Agda} `binPay`{.Agda} `conPay`{.Agda} `quPay`{.Agda} `bqPay`{.Agda}) 载荷 `r`{.Agda} 上的五种条件。

- `atomPay`{.Agda} 该条件说 `r`{.Agda} 是两个词项码的对，二者在该元数下各自满足 `isTm`{.Agda}。
- `binPay`{.Agda} 该条件说 `r`{.Agda} 是两个码的对，它们在同一元数下的键属于 `C`{.Agda}。
- `conPay`{.Agda} 该条件说 `r`{.Agda} 是数码零。
- `quPay`{.Agda} 该条件说 `r`{.Agda} 在后继元数下的键属于 `C`{.Agda}。
- `bqPay`{.Agda} 该条件说 `r`{.Agda} 是该元数下的一个词项码与一个码的对，后者在后继元数下的键属于 `C`{.Agda}。

原子公式取两个词项码。我们用 `bothEx`{.Agda} 把 `r`{.Agda} 分成两个坐标，它用有界量词对一个对及其两个坐标量化，再对每个坐标应用 `isTm`{.Agda}。
<!--ja-->
**構成** (`atomPay`{.Agda} `binPay`{.Agda} `conPay`{.Agda} `quPay`{.Agda} `bqPay`{.Agda}) ペイロード `r`{.Agda} に対する五つの条件。

- `atomPay`{.Agda} 条件は、`r`{.Agda} が二つの項の符号の対で、それぞれがそのアリティで `isTm`{.Agda} を満たすことを述べる。
- `binPay`{.Agda} 条件は、`r`{.Agda} が二つの符号の対で、それらの同じアリティでの鍵が `C`{.Agda} に属することを述べる。
- `conPay`{.Agda} 条件は、`r`{.Agda} が数項の零であることを述べる。
- `quPay`{.Agda} 条件は、`r`{.Agda} の後者のアリティでの鍵が `C`{.Agda} に属することを述べる。
- `bqPay`{.Agda} 条件は、`r`{.Agda} がそのアリティでの項の符号と、後者のアリティでの鍵が `C`{.Agda} に属する符号との対であることを述べる。

原子論理式は二つの項の符号を取る。`bothEx`{.Agda} で `r`{.Agda} を二つの座標に分ける。これは有界量化子によって対とその二つの座標を量化する。そして各座標に `isTm`{.Agda} を適用する。
<!--/-->

```agda
  atomPay binPay conPay quPay bqPay : Formula S (9 + m)
  atomPay = bothEx i0 (isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ isTm i0 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)))
```

<!--en-->
A binary connective takes two codes at the same arity. The formula `appAt`{.Agda} says that a pair belongs to a set, so `appAt (sh 12 C) i8 i1`{.Agda} says that the key whose arity is in position eight and whose code is the first coordinate lies in `C`{.Agda}, and the second conjunct says the same for the second coordinate.
<!--zh-->
二元联结词取同一元数下的两个码。公式 `appAt`{.Agda} 说一个对属于某个集合，所以 `appAt (sh 12 C) i8 i1`{.Agda} 说元数在八号位置、码为第一坐标的键属于 `C`{.Agda}，第二个合取项对第二坐标作同样的陈述。
<!--ja-->
二項結合子は同じアリティの二つの符号を取る。論理式 `appAt`{.Agda} は対が集合に属することを述べるので、`appAt (sh 12 C) i8 i1`{.Agda} は、アリティが位置 8 にあり符号が第一座標である鍵が `C`{.Agda} に属することを述べ、第二の連言項は第二座標について同じことを述べる。
<!--/-->

```agda
  binPay  = bothEx i0 (appAt (sh 12 C) i8 i1 ∧̇ appAt (sh 12 C) i8 i0)
```

<!--en-->
Falsity has no parts. Its payload is the dummy numeral zero, which the tag position `N f0`{.Agda} holds, so the condition is an equality of the payload with that position.
<!--zh-->
「假」没有部分。它的载荷是虚设的数码零，位置 `N f0`{.Agda} 保存着它，所以这个条件是载荷与该位置的相等。
<!--ja-->
偽は部分をもたない。そのペイロードは仮の数項の零であり、タグ位置 `N f0`{.Agda} がそれを保持するので、条件はペイロードとその位置の等式である。
<!--/-->

```agda
  conPay  = var i0 ≐ var (sh 9 (N f0))
```

<!--en-->
An unbounded quantifier binds one variable, so its body lies one arity up. This is `keyUp`{.Agda} at the arity in position five and the payload in position zero. A bounded quantifier combines the two previous ideas: its payload is a term code at the arity, checked by `isTm`{.Agda}, together with a body code, checked by `keyUp`{.Agda}.
<!--zh-->
无界量词约束一个变元，所以它的主体位于高一级的元数。这就是以五号位置的元数和零号位置的载荷为参数的 `keyUp`{.Agda}。有界量词结合前面两种想法：它的载荷是该元数下的一个词项码，由 `isTm`{.Agda} 检查，外加一个主体码，由 `keyUp`{.Agda} 检查。
<!--ja-->
非有界量化子は一つの変数を束縛するので、その本体はアリティが一つ上にある。これが、位置 5 のアリティと位置 0 のペイロードに対する `keyUp`{.Agda} である。有界量化子はこれまでの二つの考えを組み合わせる。そのペイロードは、`isTm`{.Agda} が確かめるそのアリティでの項の符号と、`keyUp`{.Agda} が確かめる本体の符号からなる。
<!--/-->

```agda
  quPay   = keyUp C9 i5 i0
  bqPay   = bothEx i0 (isTm i1 i8 (sh 12 w) (sh 12 (N f0)) (sh 12 (N f1)) ∧̇ keyUp (sh 12 C) i8 i0)
```

<!--en-->
**Construction** (`payN`{.Agda}) The function `payN`{.Agda} chooses the condition by the number of the tag, following the table above. It is defined on natural numbers so that clauses can be written with numerals; the first ten cases are the ten tags.
<!--zh-->
**构造** (`payN`{.Agda}) 函数 `payN`{.Agda} 按标签的编号选择条件，依照上表。它定义在自然数上，使子句可以用数字书写；前十种情形就是十个标签。
<!--ja-->
**構成** (`payN`{.Agda}) 関数 `payN`{.Agda} は、上の表に従って、タグの番号により条件を選ぶ。自然数上で定義されるので、節を数字で書ける。最初の十個の場合が十個のタグである。
<!--/-->

```agda
  payN : ℕ → Formula S (9 + m)
```

<!--en-->
Tags zero and one, membership and equality, share the atomic condition.
<!--zh-->
标签零与一，即成员关系与相等，共用原子条件。
<!--ja-->
タグ 0 と 1、すなわち所属と等号は原子の条件を共有する。
<!--/-->

```agda
  payN 0 = atomPay
  payN 1 = atomPay
```

<!--en-->
Tags two, three and four, conjunction, disjunction and implication, share the binary condition.
<!--zh-->
标签二、三、四，即合取、析取与蕴涵，共用二元条件。
<!--ja-->
タグ 2、3、4、すなわち連言、選言、含意は二項の条件を共有する。
<!--/-->

```agda
  payN 2 = binPay
  payN 3 = binPay
  payN 4 = binPay
```

<!--en-->
Tag five is falsity.
<!--zh-->
标签五是「假」。
<!--ja-->
タグ 5 は偽である。
<!--/-->

```agda
  payN 5 = conPay
```

<!--en-->
Tags six and seven, the existential and universal quantifiers, share the unbounded quantifier condition.
<!--zh-->
标签六与七，即存在量词与全称量词，共用无界量词条件。
<!--ja-->
タグ 6 と 7、すなわち存在量化子と全称量化子は、非有界量化子の条件を共有する。
<!--/-->

```agda
  payN 6 = quPay
  payN 7 = quPay
```

<!--en-->
Tags eight and nine, the bounded universal and bounded existential quantifiers, share the bounded quantifier condition.
<!--zh-->
标签八与九，即有界全称量词与有界存在量词，共用有界量词条件。
<!--ja-->
タグ 8 と 9、すなわち有界全称量化子と有界存在量化子は、有界量化子の条件を共有する。
<!--/-->

```agda
  payN 8 = bqPay
  payN 9 = bqPay
```

<!--en-->
The last clause makes `payN`{.Agda} total on natural numbers by returning falsity above nine. Only indices of `Fin 10`{.Agda} reach `payN`{.Agda} through `pay`{.Agda}, so this case never occurs in the shape test.
<!--zh-->
最后一条子句让 `payN`{.Agda} 在自然数上处处有定义：九以上时返回假。只有 `Fin 10`{.Agda} 的下标经 `pay`{.Agda} 到达 `payN`{.Agda}，所以这个情形不会出现在形状检验中。
<!--ja-->
最後の節は、9 より大きい数に偽を返すことで `payN`{.Agda} を自然数上の全域関数にする。`pay`{.Agda} を通して `payN`{.Agda} に届くのは `Fin 10`{.Agda} の添字だけなので、この場合は形の検査には現れない。
<!--/-->

```agda
  payN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) = ⊥̇
```

<!--en-->
**Construction** (`pay`{.Agda}) The condition at a tag `k : Fin 10`{.Agda} is `payN`{.Agda} at the number of `k`{.Agda}.
<!--zh-->
**构造** (`pay`{.Agda}) 标签 `k : Fin 10`{.Agda} 处的条件是 `payN`{.Agda} 在 `k`{.Agda} 的编号处的值。
<!--ja-->
**構成** (`pay`{.Agda}) タグ `k : Fin 10`{.Agda} での条件は、`k`{.Agda} の番号での `payN`{.Agda} である。
<!--/-->

```agda
  pay : Fin 10 → Formula S (9 + m)
  pay k = payN (toℕ k)
```

<!--en-->
**Construction** (`at`{.Agda}) For a tag `k`{.Agda}, the formula `at k`{.Agda} says that the code is a pair of the tag held in position `N k`{.Agda} with a payload satisfying `pay k`{.Agda}. The code is split by `sndEx`{.Agda}, which fixes the first coordinate and quantifies only over the second.
<!--zh-->
**构造** (`at`{.Agda}) 对标签 `k`{.Agda}，公式 `at k`{.Agda} 说码是位置 `N k`{.Agda} 所保存的标签与一个满足 `pay k`{.Agda} 的载荷的对。码由 `sndEx`{.Agda} 拆开，它固定第一坐标，只对第二坐标量化。
<!--ja-->
**構成** (`at`{.Agda}) タグ `k`{.Agda} について、論理式 `at k`{.Agda} は、符号が位置 `N k`{.Agda} に保持されたタグと、`pay k`{.Agda} を満たすペイロードの対であることを述べる。符号は `sndEx`{.Agda} で分けられ、これは第一座標を固定して第二座標だけを量化する。
<!--/-->

```agda
  at : Fin 10 → Formula S (7 + m)
  at k = sndEx i0 (sh 7 (N k)) (pay k)
```

<!--en-->
**Construction** (`ten`{.Agda}) The shape test is the finite disjunction of the ten alternatives. The function `bigOr`{.Agda} forms it without any further quantifier, so the whole test stays bounded.
<!--zh-->
**构造** (`ten`{.Agda}) 形状检验是十个选项的有穷析取。函数 `bigOr`{.Agda} 不再引入量词就形成它，所以整个检验仍然有界。
<!--ja-->
**構成** (`ten`{.Agda}) 形の検査は十個の選択肢の有限選言である。関数 `bigOr`{.Agda} は量化子を加えずにそれを作るので、検査全体は有界のままである。
<!--/-->

```agda
  ten : Formula S (7 + m)
  ten = bigOr 9 at
```

</div>
</details>

<!--en-->
**Construction** (`shapeAt`{.Agda}) The shape half of the description quantifies over the members of `C`{.Agda}. For each member `c`{.Agda}, there is an entry of `E`{.Agda} that splits into an arity and a second coordinate, `c`{.Agda} is a pair of that arity with some code, and the code passes the ten-way test `ten`{.Agda}. The arity is taken from `E`{.Agda} so that no unbounded quantifier is needed to find it. The witnesses are sheaf existentials, so the formula picks no decomposition and asserts nothing about uniqueness.
<!--zh-->
**构造** (`shapeAt`{.Agda}) 描述的形状部分对 `C`{.Agda} 的成员量化。对每个成员 `c`{.Agda}，`E`{.Agda} 中有一个条目拆成元数与第二坐标，`c`{.Agda} 是该元数与某个码的对，且该码通过十选一的检验 `ten`{.Agda}。元数取自 `E`{.Agda}，因此寻找它不需要无界量词。这些见证是层化存在量化，所以公式不选定任何分解，也不断言唯一性。
<!--ja-->
**構成** (`shapeAt`{.Agda}) 記述の形の部分は `C`{.Agda} の要素を量化する。各要素 `c`{.Agda} について、`E`{.Agda} の項目でアリティと第二座標に分かれるものがあり、`c`{.Agda} はそのアリティとある符号の対で、その符号は十通りの検査 `ten`{.Agda} を通る。アリティは `E`{.Agda} から取るので、それを見つけるのに非有界量化子は要らない。証人は層化存在量化なので、論理式は分解を選ばず、一意性についても何も主張しない。
<!--/-->

```agda
shapeAt : ∀ {m} → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
shapeAt C w E N =
  ∀̇∈ (var C) (∃̇∈ (var (sh 1 E)) (bothEx i0 (sndEx i4 i1 (Shape.ten C w N))))
```

<!--en-->
## Closure under constructors

The shape half only reads keys that are already in `C`{.Agda}. It cannot force `C`{.Agda} to contain a genuine key, so the description also needs a closure half in the other direction: whenever the pieces that a constructor demands are present, the key built from them is present. The module `Close`{.Agda} writes one clause for each way of building a key, and conjoins them for every entry `(ar , F)`{.Agda} of `E`{.Agda}. The clauses fall into five families: atomic formulas, binary connectives, falsity, unbounded quantifiers and bounded quantifiers.
<!--zh-->
## 在构造子下封闭

形状部分只读取已经在 `C`{.Agda} 中的键。它不能强迫 `C`{.Agda} 含有真正的键，所以描述还需要方向相反的封闭部分：只要某个构造子所要求的部件都在，由它们造出的键也在。模块 `Close`{.Agda} 为造出键的每种方式写一条子句，并对 `E`{.Agda} 的每个条目 `(ar , F)`{.Agda} 合取这些子句。这些子句分成五族：原子公式、二元联结词、「假」、无界量词与有界量词。
<!--ja-->
## 構成子のもとでの閉性

形の部分はすでに `C`{.Agda} にある鍵を読むだけである。それは `C`{.Agda} が本物の鍵を含むことを強制できないので、記述には逆向きの閉性の部分も要る。構成子が要求する部品がそろっているとき、それらから作られる鍵も存在する、というものである。モジュール `Close`{.Agda} は、鍵を作るそれぞれの仕方に対して一つの節を書き、`E`{.Agda} の各項目 `(ar , F)`{.Agda} についてそれらを連言する。節は五つの族、すなわち原子論理式、二項結合子、偽、非有界量化子、有界量化子に分かれる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Close {m : ℕ} (C w : Fin m) (N : Fin 10 → Fin m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Each clause is read under four binders, which bring an entry of `E`{.Agda}, its two coordinates and the set that holds them into scope. The set `C`{.Agda} and the constants `w`{.Agda} must be shifted by four positions, and the private abbreviations `C4`{.Agda} and `w4`{.Agda} name the shifted positions.
<!--zh-->
每条子句都在四个约束子之下读出，它们把 `E`{.Agda} 的一个条目、它的两个坐标以及保存它们的集合引入语境。集合 `C`{.Agda} 与常元集合 `w`{.Agda} 必须移动四个位置，私有的缩写 `C4`{.Agda} 与 `w4`{.Agda} 为移动后的位置命名。
<!--ja-->
各節は四つの束縛子の下で読まれ、それらが `E`{.Agda} の一つの項目、その二つの座標、それらを保持する集合を文脈に導入する。集合 `C`{.Agda} と定数の集合 `w`{.Agda} は四つ分ずらさなければならず、非公開の略記 `C4`{.Agda} と `w4`{.Agda} がずらした位置に名前を与える。
<!--/-->

```agda
  private
    C4 w4 : Fin (4 + m)
    C4 = sh 4 C
    w4 = sh 4 w
```

<!--en-->
**Construction** (`atomClose`{.Agda}) The atomic clause fixes an outer tag `k`{.Agda}, one term tag `Nx`{.Agda} and `Ny`{.Agda} for each side, and two bounds `X`{.Agda} and `Y`{.Agda}. It says that for every `x`{.Agda} in `X`{.Agda} and every `y`{.Agda} in `Y`{.Agda}, the atomic key with these tags and payloads belongs to `C`{.Agda}. Each bound is either the constants `w`{.Agda}, when the term tag is the constant tag, or the arity, when it is the variable tag.
<!--zh-->
**构造** (`atomClose`{.Agda}) 原子子句固定外层标签 `k`{.Agda}、两侧各自的词项标签 `Nx`{.Agda} 与 `Ny`{.Agda}，以及两个界 `X`{.Agda} 与 `Y`{.Agda}。它说，对 `X`{.Agda} 中的每个 `x`{.Agda} 和 `Y`{.Agda} 中的每个 `y`{.Agda}，带这些标签与载荷的原子键属于 `C`{.Agda}。每个界或者是常元集合 `w`{.Agda}，此时词项标签是常元标签；或者是元数，此时词项标签是变元标签。
<!--ja-->
**構成** (`atomClose`{.Agda}) 原子の節は、外側のタグ `k`{.Agda}、両側のそれぞれの項のタグ `Nx`{.Agda} と `Ny`{.Agda}、二つの上界 `X`{.Agda} と `Y`{.Agda} を固定する。節は、`X`{.Agda} の各 `x`{.Agda} と `Y`{.Agda} の各 `y`{.Agda} について、これらのタグとペイロードをもつ原子の鍵が `C`{.Agda} に属することを述べる。各上界は、項のタグが定数のタグなら定数の集合 `w`{.Agda}、変数のタグならアリティである。
<!--/-->

```agda
  atomClose : (k Nx Ny : Fin 10) (X : Fin (4 + m)) (Y : Fin (5 + m)) → Formula S (4 + m)
  atomClose k Nx Ny X Y =
    ∀̇∈ (var X) (∀̇∈ (var Y) (atomKey (sh 6 C) i3 (sh 6 (N k)) (sh 6 (N Nx)) i1 (sh 6 (N Ny)) i0))
```

<!--en-->
**Construction** (`binClose`{.Agda}) The binary clause says that any two members of `C`{.Agda} that are keys of the same arity, with codes `a`{.Agda} and `b`{.Agda}, generate the key of the connective with tag `k`{.Agda} applied to `a`{.Agda} and `b`{.Agda}. The two members are split by `sndAll`{.Agda}, the universal counterpart of `sndEx`{.Agda}.
<!--zh-->
**构造** (`binClose`{.Agda}) 二元子句说，`C`{.Agda} 中元数相同、码分别为 `a`{.Agda} 与 `b`{.Agda} 的任意两个键，生成标签为 `k`{.Agda} 的联结词作用于 `a`{.Agda} 与 `b`{.Agda} 的键。这两个成员由 `sndAll`{.Agda} 拆开，它是 `sndEx`{.Agda} 的全称对应物。
<!--ja-->
**構成** (`binClose`{.Agda}) 二項の節は、`C`{.Agda} の中で同じアリティをもち符号がそれぞれ `a`{.Agda} と `b`{.Agda} である任意の二つの鍵が、タグ `k`{.Agda} の結合子を `a`{.Agda} と `b`{.Agda} に適用した鍵を生み出すことを述べる。二つの要素は `sndAll`{.Agda} で分けられ、これは `sndEx`{.Agda} の全称版である。
<!--/-->

```agda
  binClose : (k : Fin 10) → Formula S (4 + m)
  binClose k =
    ∀̇∈ (var C4) (sndAll i0 i2 (∀̇∈ (var (sh 7 C)) (sndAll i0 i5 (binKey (sh 10 C) i7 (sh 10 (N k)) i3 i0))))
```

<!--en-->
**Construction** (`conClose`{.Agda}) The falsity clause places the key with tag `k`{.Agda} and the zero payload in `C`{.Agda}, at the arity of the current entry.
<!--zh-->
**构造** (`conClose`{.Agda}) 对「假」的子句把标签为 `k`{.Agda}、载荷为零的键放入 `C`{.Agda}，其元数是当前条目的元数。
<!--ja-->
**構成** (`conClose`{.Agda}) 偽の節は、タグが `k`{.Agda} でペイロードが零の鍵を、現在の項目のアリティで `C`{.Agda} に入れる。
<!--/-->

```agda
  conClose : (k : Fin 10) → Formula S (4 + m)
  conClose k = unKey C4 i1 (sh 4 (N k)) (sh 4 (N f0))
```

<!--en-->
**Construction** (`quClose`{.Agda}) The unbounded quantifier clause goes from the body to the quantifier. If a member of `C`{.Agda} is a key one arity up from the current entry, with code `a`{.Agda}, then the key with tag `k`{.Agda} and payload `a`{.Agda} at the current arity belongs to `C`{.Agda}. The successor relation is stated by `sucAtL`{.Agda}.
<!--zh-->
**构造** (`quClose`{.Agda}) 无界量词子句从主体走向量词。如果 `C`{.Agda} 的某个成员是比当前条目高一级元数的键，其码为 `a`{.Agda}，那么当前元数下标签为 `k`{.Agda}、载荷为 `a`{.Agda} 的键属于 `C`{.Agda}。后继关系由 `sucAtL`{.Agda} 陈述。
<!--ja-->
**構成** (`quClose`{.Agda}) 非有界量化子の節は本体から量化子へ進む。`C`{.Agda} の要素が現在の項目より一つ上のアリティの鍵で符号が `a`{.Agda} なら、現在のアリティでタグが `k`{.Agda} でペイロードが `a`{.Agda} の鍵が `C`{.Agda} に属する。後者の関係は `sucAtL`{.Agda} が述べる。
<!--/-->

```agda
  quClose : (k : Fin 10) → Formula S (4 + m)
  quClose k = ∀̇∈ (var C4) (bothAll i0 (sucAtL i5 i1 ⇒̇ unKey (sh 8 C) i5 (sh 8 (N k)) i0))
```

<!--en-->
**Construction** (`bqClose`{.Agda}) The bounded quantifier clause adds a bound term to the previous one. For each key in `C`{.Agda} one arity up, with code `a`{.Agda}, and each `x`{.Agda} in the bound `X`{.Agda}, the bounded key with tag `k`{.Agda}, term tag `Nx`{.Agda}, term payload `x`{.Agda} and body `a`{.Agda} belongs to `C`{.Agda}.
<!--zh-->
**构造** (`bqClose`{.Agda}) 有界量词子句在前一条的基础上增加一个界项。对 `C`{.Agda} 中高一级元数、码为 `a`{.Agda} 的每个键，以及界 `X`{.Agda} 中的每个 `x`{.Agda}，标签为 `k`{.Agda}、词项标签为 `Nx`{.Agda}、词项载荷为 `x`{.Agda}、主体为 `a`{.Agda} 的有界键属于 `C`{.Agda}。
<!--ja-->
**構成** (`bqClose`{.Agda}) 有界量化子の節は、前の節に上界の項を加える。`C`{.Agda} の中の、アリティが一つ上で符号が `a`{.Agda} の各鍵と、上界 `X`{.Agda} の各 `x`{.Agda} について、タグが `k`{.Agda}、項のタグが `Nx`{.Agda}、項のペイロードが `x`{.Agda}、本体が `a`{.Agda} である有界の鍵が `C`{.Agda} に属する。
<!--/-->

```agda
  bqClose : (k Nx : Fin 10) (X : Fin (8 + m)) → Formula S (4 + m)
  bqClose k Nx X =
    ∀̇∈ (var C4) (bothAll i0 (sucAtL i5 i1 ⇒̇ ∀̇∈ (var X) (bndKey (sh 9 C) i6 (sh 9 (N k)) (sh 9 (N Nx)) i0 i1)))
```

<!--en-->
**Construction** (`all`{.Agda}) The closure at one entry is the conjunction of eighteen clauses, one for each shape of formula that the entry may code.
<!--zh-->
**构造** (`all`{.Agda}) 一个条目处的封闭是十八条子句的合取，条目可能编码的每种公式形状各对应一条。
<!--ja-->
**構成** (`all`{.Agda}) 一つの項目での閉性は十八個の節の連言であり、項目が符号化しうる論理式の形ごとに一つずつある。
<!--/-->

```agda
  all : Formula S (4 + m)
  all =
```

<!--en-->
The first eight are the atomic clauses: two outer tags, and for each side a choice between constant and variable.
<!--zh-->
前八条是原子子句：两个外层标签，每一侧在常元与变元之间选择。
<!--ja-->
最初の八個は原子の節である。二つの外側のタグと、各側についての定数と変数の選択による。
<!--/-->

```agda
      atomClose f0 f0 f0 w4 (sh 1 w4) ∧̇ (atomClose f0 f0 f1 w4 i2
    ∧̇ (atomClose f0 f1 f0 i1 (sh 1 w4) ∧̇ (atomClose f0 f1 f1 i1 i2
    ∧̇ (atomClose f1 f0 f0 w4 (sh 1 w4) ∧̇ (atomClose f1 f0 f1 w4 i2
    ∧̇ (atomClose f1 f1 f0 i1 (sh 1 w4) ∧̇ (atomClose f1 f1 f1 i1 i2
```

<!--en-->
Then come three binary clauses, for the tags two, three and four, one falsity clause, for the tag five, and two unbounded quantifier clauses, for the tags six and seven.
<!--zh-->
接着是三条二元子句，对应标签二、三、四；一条「假」子句，对应标签五；以及两条无界量词子句，对应标签六与七。
<!--ja-->
続いて、タグ 2、3、4 に対応する三個の二項の節、タグ 5 に対応する一個の偽の節、タグ 6 と 7 に対応する二個の非有界量化子の節が来る。
<!--/-->

```agda
    ∧̇ (binClose f2 ∧̇ (binClose f3 ∧̇ (binClose f4
    ∧̇ (conClose f5 ∧̇ (quClose f6 ∧̇ (quClose f7
```

<!--en-->
The last four are the bounded quantifier clauses: the tags eight and nine, each with a constant bound and a variable bound.
<!--zh-->
最后四条是有界量词子句：标签八与九，各带一个常元界和一个变元界。
<!--ja-->
最後の四個は有界量化子の節である。タグ 8 と 9 のそれぞれに、定数の上界と変数の上界を付ける。
<!--/-->

```agda
    ∧̇ (bqClose f8 f0 (sh 8 w) ∧̇ (bqClose f8 f1 i5
    ∧̇ (bqClose f9 f0 (sh 8 w) ∧̇ bqClose f9 f1 i5))))))))))))))))
```

</div>
</details>

<!--en-->
## The whole description

**Construction** (`closeAt`{.Agda}) The closure half applies the eighteen clauses at every entry of `E`{.Agda}: it splits the entry into its arity and second coordinate with `bothAll`{.Agda} and then states `Close.all`{.Agda}. The direction runs from legal pieces to the compound key, never from an arbitrary member of `C`{.Agda} back to its parts.
<!--zh-->
## 完整的描述

**构造** (`closeAt`{.Agda}) 封闭部分在 `E`{.Agda} 的每个条目处应用这十八条子句：它用 `bothAll`{.Agda} 把条目拆成元数与第二坐标，再陈述 `Close.all`{.Agda}。方向是从合法的部件走向复合的键，从不从 `C`{.Agda} 的任意成员回到它的部件。
<!--ja-->
## 記述の全体

**構成** (`closeAt`{.Agda}) 閉性の部分は、`E`{.Agda} の各項目で十八個の節を適用する。`bothAll`{.Agda} で項目をアリティと第二座標に分け、次に `Close.all`{.Agda} を述べる。向きは正当な部品から複合の鍵へ向かい、`C`{.Agda} の任意の要素からその部品へ戻ることはない。
<!--/-->

```agda
closeAt : ∀ {m} → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
closeAt C w E N = ∀̇∈ (var E) (bothAll i0 (Close.all C w N))
```

<!--en-->
**Construction** (`codesAt`{.Agda}) The full description conjoins the two halves. Neither is enough alone: the shape half may omit genuine keys, and the closure half may allow extra members. Together they describe a candidate set of keys, relative to the parameters `w`{.Agda}, `E`{.Agda} and `N`{.Agda}. The formula itself does not construct the set, and it does not claim that `E`{.Agda} is a particular set of entries or that the positions `N`{.Agda} hold the tags; those facts are hypotheses on the environment.
<!--zh-->
**构造** (`codesAt`{.Agda}) 完整的描述合取两个部分。单独任何一部分都不够：形状部分可能漏掉真正的键，封闭部分可能允许多余的成员。两者合起来，才相对于参数 `w`{.Agda}、`E`{.Agda} 与 `N`{.Agda} 描述一个候选的键集合。公式本身并不构造这个集合，也不断言 `E`{.Agda} 是某个特定的条目集合，或位置 `N`{.Agda} 保存着标签；这些事实是对环境的假设。
<!--ja-->
**構成** (`codesAt`{.Agda}) 記述全体は二つの部分の連言である。どちらか一方では足りない。形の部分は本物の鍵を落とすかもしれず、閉性の部分は余分な要素を許すかもしれない。両者をあわせて初めて、パラメータ `w`{.Agda}、`E`{.Agda}、`N`{.Agda} に関する鍵の候補の集合が記述される。論理式自身はその集合を構成せず、`E`{.Agda} が特定の項目の集合であることや、位置 `N`{.Agda} がタグを保持することも主張しない。それらは環境に関する仮定である。
<!--/-->

```agda
codesAt : ∀ {m} → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
codesAt C w E N = shapeAt C w E N ∧̇ closeAt C w E N
```

<!--en-->
**Theorem** (`Δ₀-codesAt`{.Agda}) The description is a Δ₀ formula: all of its quantifiers are bounded. The proof is a computation, `checkΔ₀`{.Agda} on `codesAt C w E N`{.Agda}. This classifies the formula only. It does not say that the keys it describes are Δ₀, and it does not prove that the described set exists.
<!--zh-->
**定理** (`Δ₀-codesAt`{.Agda}) 这条描述是 Δ₀ 公式：它的所有量词都有界。证明是一次计算，即对 `codesAt C w E N`{.Agda} 运行 `checkΔ₀`{.Agda}。这只是对公式的分类。它并不说它所描述的键是 Δ₀ 的，也不证明所描述的集合存在。
<!--ja-->
**定理** (`Δ₀-codesAt`{.Agda}) この記述は Δ₀ 論理式である。すべての量化子が有界だからである。証明は計算であり、`codesAt C w E N`{.Agda} への `checkΔ₀`{.Agda} である。これは論理式の分類にすぎない。記述される鍵が Δ₀ であるとも、記述される集合が存在するとも主張しない。
<!--/-->

```agda
Δ₀-codesAt : ∀ {m} (C w E : Fin m) (N : Fin 10 → Fin m) → Δ₀ (codesAt C w E N)
Δ₀-codesAt C w E N = checkΔ₀ (codesAt C w E N) tt
```

<!--en-->
## Recap

The formula `codesAt`{.Agda} describes a candidate set of keys in two directions. The shape half `shapeAt`{.Agda} reads each member of the set as one of the ten tagged forms and asks that the keys of its parts lie in the set. The closure half `closeAt`{.Agda} collects eighteen generation clauses that build the key of a compound formula from legal pieces. Together they give a bounded specification relative to the parameters, and `Δ₀-codesAt`{.Agda} certifies that every quantifier is bounded. The next chapter writes a bounded formula that says a candidate table of keys and values obeys the constructor clauses of satisfaction.
<!--zh-->
## 小结

公式 `codesAt`{.Agda} 从两个方向描述候选的键集合。形状部分 `shapeAt`{.Agda} 把集合的每个成员读作十种带标签形式之一，并要求它的各部分的键属于该集合。封闭部分 `closeAt`{.Agda} 汇集十八条生成子句，由合法的部件造出复合公式的键。两者合起来，给出相对于参数的有界规格，`Δ₀-codesAt`{.Agda} 证明其中每个量词都有界。下一章写出一条有界公式，说一个候选的键与取值的表遵守满足关系的构造子子句。
<!--ja-->
## まとめ

論理式 `codesAt`{.Agda} は、鍵の候補の集合を二つの向きから記述する。形の部分 `shapeAt`{.Agda} は、集合の各要素を十種のタグ付きの形のいずれかとして読み、その部分の鍵が集合に属することを要求する。閉性の部分 `closeAt`{.Agda} は、正当な部品から複合論理式の鍵を作る十八個の生成の節を集める。両者をあわせて、パラメータに関する有界な仕様が得られ、`Δ₀-codesAt`{.Agda} がすべての量化子が有界であることを証明する。次の章は、鍵と値の候補の表が充足の構成子の節に従うことを述べる有界な論理式を書く。
<!--/-->
