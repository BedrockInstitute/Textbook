```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Describing the satisfaction table
<!--zh-->
# 描述满足关系表
<!--ja-->
# 充足関係表を記述する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter writes `tableAt`{.Agda}, a bounded formula stating that a candidate table of keys and values obeys the ten constructor clauses of satisfaction together with conditions on its domain, and shows with `Δ₀-tableAt`{.Agda} that it is bounded. The formula says only what a table must satisfy; it asserts neither that such a table exists nor that it is unique. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章写出 `tableAt`{.Agda}，这是一条有界公式，说由键与取值构成的候选表服从满足关系的十条构造子子句以及关于其定义域的条件，并用 `Δ₀-tableAt`{.Agda} 证明它是有界的。该公式只陈述表必须满足的条件，既不断言这样的表存在，也不断言它唯一。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は有界な論理式 `tableAt`{.Agda} を書き下す。これは、鍵と値からなる候補の表が、充足関係の十個の構成子の節と、その定義域についての条件に従うことを述べるものであり、`Δ₀-tableAt`{.Agda} によってそれが有界であることを示す。この式は表が満たすべき条件を述べるだけであり、そのような表が存在することも、一意であることも主張しない。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.SatisfactionClauses {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Syntax using
  ( Formula; Term; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊤̇; ⊥̇; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; consAtL; i0; i1; i2; i3; i4; i5; i6; i8; i9; i11; sh )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; i12; i14; i16; i17; i19; sndEx; sndAll; bothEx; bothAll; bigAnd )
```

<!--en-->
## A table of keys and values

The recursion that defines satisfaction runs over formulas, and a formula of the object language cannot call it. What a formula can do is describe the graph of that recursion: a set `T`{.Agda} whose entries pair a key, which stands for a formula with its arity, with a value, which should be the set of environments of that arity satisfying the formula. This chapter writes the formula that says a set has the properties of such a graph. The sets involved are members of the constructible universe, so the formula is over its carrier `S`{.Agda}, with one variable position for each set it mentions: the table `T`{.Agda}, a bounding set `w`{.Agda} for the unbounded quantifiers of the coded formulas, the set `C`{.Agda} of keys, the tower `E`{.Agda} of environment sets, and ten positions `N`{.Agda} that hold the numerals tagging the ten constructors.

Everything is built from ordered pairs, which a bounded formula recognizes with `prAtL`{.Agda}. An entry of the tower `E`{.Agda} pairs an arity `ar`{.Agda} with a set `F`{.Agda} of environments of that arity. A key `c`{.Agda} pairs an arity with the code `p`{.Agda} of a formula, and the code `p`{.Agda} pairs the tag of a constructor with the payload `r`{.Agda}, the data that depends on the constructor. An entry of the table `T`{.Agda} pairs a key `c`{.Agda} with its value `y`{.Agda}. The formula reads these entries as given; it does not check that `E`{.Agda} contains the right environment sets.

Variable positions are de Bruijn indices in `Fin j`{.Agda}. The names `i0`{.Agda}, `i1`{.Agda} and so on denote the innermost positions, and `sh k`{.Agda} moves an outer position past `k`{.Agda} new binders, so every formula below has to point its shifts at the intended sets. We first open the carrier `S`{.Agda}.
<!--zh-->
## 键与值的表

定义满足关系的递归以公式为对象，而对象语言的公式不能调用它。公式能做的，是描述这个递归的图：一个集合 `T`{.Agda}，其条目把键与值配成对，键代表一条公式及其元数，值应当是该元数下满足这条公式的环境所成的集合。本章写出的公式，说的就是一个集合具有这样的图所应有的性质。涉及的集合都是可构造宇宙的元素，所以这条公式是该宇宙载体 `S`{.Agda} 上的公式，并为它提到的每个集合各设一个变元位置：表 `T`{.Agda}、为被编码公式的无界量词设定界限的集合 `w`{.Agda}、键的集合 `C`{.Agda}、环境集合之塔 `E`{.Agda}，以及十个位置 `N`{.Agda}，它们存放给十种构造子加标签的数码。

一切都由有序对构成，有界公式用 `prAtL`{.Agda} 识别有序对。塔 `E`{.Agda} 的一个条目把元数 `ar`{.Agda} 与该元数下的环境集合 `F`{.Agda} 配成对。键 `c`{.Agda} 把元数与公式的码 `p`{.Agda} 配成对，码 `p`{.Agda} 又把构造子的标签与载荷 `r`{.Agda} 配成对，载荷是随构造子而定的数据。表 `T`{.Agda} 的一个条目把键 `c`{.Agda} 与它的值 `y`{.Agda} 配成对。公式把这些条目当作已给的东西来读，并不检查 `E`{.Agda} 是否含有正确的环境集合。

变元位置是 `Fin j`{.Agda} 中的 de Bruijn 索引。名字 `i0`{.Agda}、`i1`{.Agda} 等表示最内层的位置，`sh k`{.Agda} 把外层位置移过 `k`{.Agda} 个新的约束，所以下面每条公式都要让它的移位指向预期的集合。我们先打开载体 `S`{.Agda}。
<!--ja-->
## 鍵と値の表

充足関係を定義する再帰は論理式の上を走るが、対象言語の論理式はそれを呼び出せない。論理式にできるのは、この再帰のグラフを記述することである。すなわち、鍵と値を対にした項目をもつ集合 `T`{.Agda} であり、鍵は論理式とそのアリティを表し、値はそのアリティの環境のうちその論理式を充足するものの集合であるべきものである。本章は、集合がそのようなグラフの性質をもつことを述べる論理式を書く。関わる集合はすべて構成可能宇宙の要素なので、論理式はその台 `S`{.Agda} 上のものであり、言及する各集合に一つずつ変数位置をもつ。表 `T`{.Agda}、符号化された論理式の非有界量化子のための上限の集合 `w`{.Agda}、鍵の集合 `C`{.Agda}、環境集合の塔 `E`{.Agda}、そして十個の構成子に付けるタグの数項を保持する十個の位置 `N`{.Agda} である。

すべては順序対から作られ、有界な論理式は `prAtL`{.Agda} で順序対を認識する。塔 `E`{.Agda} の項目は、アリティ `ar`{.Agda} とそのアリティの環境の集合 `F`{.Agda} を対にする。鍵 `c`{.Agda} はアリティと論理式の符号 `p`{.Agda} を対にし、符号 `p`{.Agda} は構成子のタグとペイロード `r`{.Agda} を対にする。ペイロードは構成子に応じて決まるデータである。表 `T`{.Agda} の項目は、鍵 `c`{.Agda} とその値 `y`{.Agda} を対にする。論理式はこれらの項目を与えられたものとして読み、`E`{.Agda} が正しい環境集合を含むかどうかは検査しない。

変数位置は `Fin j`{.Agda} の de Bruijn 添字である。名前 `i0`{.Agda}、`i1`{.Agda} などは最も内側の位置を表し、`sh k`{.Agda} は外側の位置を `k`{.Agda} 個の新しい束縛の分だけ移すので、以下の各論理式は、その移動が意図した集合を指すように書かなければならない。まず台 `S`{.Agda} を開く。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
```

<!--en-->
## Describing a set by extension

A bounded formula cannot construct a set, but it can say which members a set has. The first formula does this for the sets that carry the values of the table. For positions `y`{.Agda} and `F`{.Agda} and a formula `φ`{.Agda} with one more free variable, `extB y F φ`{.Agda} says that `y`{.Agda} is exactly the part of `F`{.Agda} cut out by `φ`{.Agda}.

**Definition** (`extB`{.Agda}) The first conjunct says that every member of `y`{.Agda} lies in `F`{.Agda} and satisfies `φ`{.Agda}, which gives one inclusion. The second says that every member of `F`{.Agda} that satisfies `φ`{.Agda} lies in `y`{.Agda}, which gives the other. The new variable of `φ`{.Agda} is the candidate member, so the positions of the outer context appear in `φ`{.Agda} shifted by one. The formula restricts `y`{.Agda}; it does not build it.
<!--zh-->
## 按外延描述集合

有界公式不能构造集合，但能说出集合有哪些元素。第一条公式对承载表中值的集合做这件事。对位置 `y`{.Agda} 与 `F`{.Agda}，以及多含一个自由变元的公式 `φ`{.Agda}，`extB y F φ`{.Agda} 说 `y`{.Agda} 恰是 `F`{.Agda} 中由 `φ`{.Agda} 截出的部分。

**定义** (`extB`{.Agda}) 第一个合取项说 `y`{.Agda} 的每个元素都属于 `F`{.Agda} 且满足 `φ`{.Agda}，这给出一个包含关系；第二个合取项说 `F`{.Agda} 中每个满足 `φ`{.Agda} 的元素都属于 `y`{.Agda}，这给出另一个。`φ`{.Agda} 的新变元是候选元素，所以外层语境的位置在 `φ`{.Agda} 中要后移一位。这条公式只是限制 `y`{.Agda}，并不构造它。
<!--ja-->
## 外延による集合の記述

有界な論理式は集合を構成できないが、集合がどんな要素をもつかを述べることはできる。最初の論理式は、表の値を担う集合についてそれを行う。位置 `y`{.Agda} と `F`{.Agda}、および自由変数をもう一つ多くもつ論理式 `φ`{.Agda} に対し、`extB y F φ`{.Agda} は `y`{.Agda} がちょうど `F`{.Agda} のうち `φ`{.Agda} で切り出される部分であることを述べる。

**定義** (`extB`{.Agda}) 第一の連言肢は、`y`{.Agda} のすべての要素が `F`{.Agda} に属して `φ`{.Agda} を満たすと述べ、これが一方の包含を与える。第二の連言肢は、`F`{.Agda} の要素で `φ`{.Agda} を満たすものがすべて `y`{.Agda} に属すると述べ、これがもう一方を与える。`φ`{.Agda} の新しい変数が候補の要素なので、外側の文脈の位置は `φ`{.Agda} の中で一つずれる。この論理式は `y`{.Agda} を制限するだけで、構成はしない。
<!--/-->

```agda
extB : ∀ {j} → Fin j → Fin j → Formula S (1 + j) → Formula S j
extB y F φ = ∀̇∈ (var y) ((var i0 ∈̇ var (sh 1 F)) ∧̇ φ)
           ∧̇ ∀̇∈ (var F) (φ ⇒̇ (var i0 ∈̇ var (sh 1 y)))
```

<!--en-->
## Looking up values in the table

The value of a compound formula is computed from the values of its immediate subformulas, and these are entries of the table, found through pairs. A bounded quantifier ranges over the members of a set, whereas the two components of a Kuratowski pair are members of its members, so a reader of pairs has to quantify twice.

**Definition** (`fstAll`{.Agda}) The reader `fstAll d d₂ body`{.Agda} quantifies over a member `s`{.Agda} of `d`{.Agda} and a member `d₁`{.Agda} of `s`{.Agda}, and under the hypothesis, recognized by `prAtL`{.Agda}, that `d`{.Agda} is the pair of `d₁`{.Agda} and the given `d₂`{.Agda}, it demands `body`{.Agda}. In `body`{.Agda}, position 0 is the first component `d₁`{.Agda} and position 1 is the container `s`{.Agda}. The formula therefore demands `body`{.Agda} for every way of taking `d`{.Agda} apart with second component `d₂`{.Agda}.
<!--zh-->
## 在表中查找值

复合公式的值由它的直接子公式的值算出，这些值是表的条目，要通过有序对去找。有界量词只取遍一个集合的元素，而 Kuratowski 有序对的两个分量却是它的元素的元素，所以读取有序对的公式要量化两次。

**定义** (`fstAll`{.Agda}) 读取式 `fstAll d d₂ body`{.Agda} 对 `d`{.Agda} 的一个元素 `s`{.Agda} 和 `s`{.Agda} 的一个元素 `d₁`{.Agda} 量化，并在由 `prAtL`{.Agda} 识别的假设「`d`{.Agda} 是 `d₁`{.Agda} 与给定的 `d₂`{.Agda} 的有序对」之下，要求 `body`{.Agda}。在 `body`{.Agda} 中，位置 0 是第一分量 `d₁`{.Agda}，位置 1 是容器 `s`{.Agda}。因此公式对 `d`{.Agda} 以 `d₂`{.Agda} 为第二分量的每一种拆法，都要求 `body`{.Agda}。
<!--ja-->
## 表の中の値を参照する

複合論理式の値は直接の部分論理式の値から計算され、それらは表の項目であり、対を通して見つかる。有界量化子は集合の要素の上を走るが、Kuratowski 対の二つの成分はその要素の要素なので、対を読む論理式は二重に量化しなければならない。

**定義** (`fstAll`{.Agda}) 読み取り式 `fstAll d d₂ body`{.Agda} は、`d`{.Agda} の要素 `s`{.Agda} と `s`{.Agda} の要素 `d₁`{.Agda} について量化し、`prAtL`{.Agda} が認識する「`d`{.Agda} は `d₁`{.Agda} と与えられた `d₂`{.Agda} の対である」という仮定の下で `body`{.Agda} を要求する。`body`{.Agda} では、位置 0 が第一成分 `d₁`{.Agda}、位置 1 が容器 `s`{.Agda} である。したがってこの論理式は、`d`{.Agda} を第二成分 `d₂`{.Agda} で分解するあらゆる仕方について `body`{.Agda} を要求する。
<!--/-->

```agda
fstAll : ∀ {j} → Fin j → Fin j → Formula S (2 + j) → Formula S j
fstAll d d₂ body = ∀̇∈ (var d) (∀̇∈ (var i0) (prAtL (sh 2 d) i0 (sh 2 d₂) ⇒̇ body))
```

<!--en-->
**Definition** (`subAt`{.Agda}) For positions `T`{.Agda}, `ar`{.Agda} and `a`{.Agda}, the lookup `subAt T ar a body`{.Agda} quantifies over every entry `e`{.Agda} of `T`{.Agda} that is a pair `(c₁ , y₁)`{.Agda} whose key `c₁`{.Agda} is the pair of `ar`{.Agda} and `a`{.Agda}, and demands `body`{.Agda}. In `body`{.Agda}, position 0 is the value `y₁`{.Agda}, position 1 the key `c₁`{.Agda}, position 2 the container of the pair, and position 3 the entry `e`{.Agda}. The subscript 1 marks the value of a subformula, the first one if there are two: the payload position `a`{.Agda} holds the code of that subformula, and a second subformula `b`{.Agda} has its key `c₂`{.Agda} and value `y₂`{.Agda}. The plain names `c`{.Agda} and `y`{.Agda} remain for the key and the value of the formula itself. The lookup is universal: it selects no entry, and when no entry has the key it holds vacuously.
<!--zh-->
**定义** (`subAt`{.Agda}) 对位置 `T`{.Agda}、`ar`{.Agda} 与 `a`{.Agda}，查找 `subAt T ar a body`{.Agda} 对 `T`{.Agda} 中每个形如 `(c₁ , y₁)`{.Agda} 的条目 `e`{.Agda} 量化，其键 `c₁`{.Agda} 是 `ar`{.Agda} 与 `a`{.Agda} 的有序对，并要求 `body`{.Agda}。在 `body`{.Agda} 中，位置 0 是值 `y₁`{.Agda}，位置 1 是键 `c₁`{.Agda}，位置 2 是这个有序对的容器，位置 3 是条目 `e`{.Agda}。下标 1 标记子公式的值，有两个子公式时标记第一个：载荷位置 `a`{.Agda} 存放这个子公式的码，第二个子公式 `b`{.Agda} 则有键 `c₂`{.Agda} 与值 `y₂`{.Agda}。不带下标的 `c`{.Agda} 与 `y`{.Agda} 留给公式本身的键与值。这种查找是全称的：它不挑选任何条目，没有条目具有该键时，它平凡地成立。
<!--ja-->
**定義** (`subAt`{.Agda}) 位置 `T`{.Agda}、`ar`{.Agda}、`a`{.Agda} に対し、参照 `subAt T ar a body`{.Agda} は `T`{.Agda} の項目 `e`{.Agda} で `(c₁ , y₁)`{.Agda} の形をもち、鍵 `c₁`{.Agda} が `ar`{.Agda} と `a`{.Agda} の対であるもののすべてについて量化し、`body`{.Agda} を要求する。`body`{.Agda} では、位置 0 が値 `y₁`{.Agda}、位置 1 が鍵 `c₁`{.Agda}、位置 2 がその対の容器、位置 3 が項目 `e`{.Agda} である。添字 1 は部分論理式の値を表し、部分論理式が二つあるときはその一つ目を表す。ペイロードの位置 `a`{.Agda} がその部分論理式の符号を保持し、二つ目の部分論理式 `b`{.Agda} は鍵 `c₂`{.Agda} と値 `y₂`{.Agda} をもつ。添字のない `c`{.Agda} と `y`{.Agda} は、論理式自身の鍵と値のために残しておく。この参照は全称的であり、どの項目も選ばず、その鍵をもつ項目がなければ空虚に成り立つ。
<!--/-->

```agda
subAt : ∀ {j} → Fin j → Fin j → Fin j → Formula S (4 + j) → Formula S j
subAt T ar a body = ∀̇∈ (var T) (bothAll i0 (prAtL i1 (sh 4 ar) (sh 4 a) ⇒̇ body))
```

<!--en-->
**Definition** (`subSucAt`{.Agda}) The body of a quantified formula has one more free variable, so its value stands in the table at the next arity. The lookup `subSucAt T ar a body`{.Agda} makes the same universal statement for entries `(c₁ , y₁)`{.Agda} whose key `c₁`{.Agda} is the pair of some arity and `a`{.Agda}, and adds the requirement, written with `sucAtL`{.Agda}, that this arity is the successor of `ar`{.Agda}. Six new positions are available in `body`{.Agda}: the successor arity and its container, then `y₁`{.Agda}, `c₁`{.Agda}, the container and `e`{.Agda} as before. Here too nothing is selected, and no entry is required to exist.
<!--zh-->
**定义** (`subSucAt`{.Agda}) 量化公式的主体多含一个自由变元，所以主体的值在表中位于下一个元数处。查找 `subSucAt T ar a body`{.Agda} 对键 `c₁`{.Agda} 是某个元数与 `a`{.Agda} 的有序对的条目 `(c₁ , y₁)`{.Agda} 作同样的全称陈述，另加一条用 `sucAtL`{.Agda} 写出的要求：这个元数是 `ar`{.Agda} 的后继。`body`{.Agda} 里有六个新位置：后继元数与它的容器，然后是和前面一样的 `y₁`{.Agda}、`c₁`{.Agda}、容器与 `e`{.Agda}。这里同样不挑选任何条目，也不要求条目存在。
<!--ja-->
**定義** (`subSucAt`{.Agda}) 量化された論理式の本体は自由変数が一つ多いので、本体の値は表の中で次のアリティの所にある。参照 `subSucAt T ar a body`{.Agda} は、鍵 `c₁`{.Agda} があるアリティと `a`{.Agda} の対である項目 `(c₁ , y₁)`{.Agda} について同じ全称的な主張を行い、さらに `sucAtL`{.Agda} で書かれた、そのアリティが `ar`{.Agda} の後者であるという要求を加える。`body`{.Agda} には六つの新しい位置がある。後者のアリティとその容器、続いて先と同じ `y₁`{.Agda}、`c₁`{.Agda}、容器、`e`{.Agda} である。ここでも何も選ばれず、項目の存在も要求されない。
<!--/-->

```agda
subSucAt : ∀ {j} → Fin j → Fin j → Fin j → Formula S (6 + j) → Formula S j
subSucAt T ar a body =
  ∀̇∈ (var T) (bothAll i0 (fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body)))
```

<!--en-->
## The value of a term

Terms are not subformulas, so their values are not looked up in the table. A term is coded by a tag and its data: a constant by the pair of the tag 0 and the constant, and a variable by the pair of the tag 1 and its index.

**Definition** (`tmIs`{.Agda}) The formula `tmIs t z v N0 N1`{.Agda} says that the term coded by `t`{.Agda} has the value `v`{.Agda} in the environment whose graph is `z`{.Agda}. Either `t`{.Agda} is the pair of the tag at `N0`{.Agda} and `v`{.Agda}, a constant whose value is its own datum, or `t`{.Agda} is the pair of the tag at `N1`{.Agda} and some index `i`{.Agda}, and the pair `(i , v)`{.Agda} belongs to `z`{.Agda}. The positions `N0`{.Agda} and `N1`{.Agda} stand for the numerals 0 and 1. As long as they are only positions, the formula speaks of tagged pairs without fixing which numerals tag them, and for an arbitrary set `z`{.Agda} the same variable code may be satisfied by several values `v`{.Agda}.
<!--zh-->
## 词项的值

词项不是子公式，所以词项的值不在表中查找。词项由标签与数据编码：常元编码为标签 0 与该常元的有序对，变元编码为标签 1 与它的下标的有序对。

**定义** (`tmIs`{.Agda}) 公式 `tmIs t z v N0 N1`{.Agda} 说，由 `t`{.Agda} 编码的词项在图为 `z`{.Agda} 的环境中取值 `v`{.Agda}。或者 `t`{.Agda} 是 `N0`{.Agda} 处的标签与 `v`{.Agda} 的有序对，即常元，其值就是它自己的数据；或者 `t`{.Agda} 是 `N1`{.Agda} 处的标签与某个下标 `i`{.Agda} 的有序对，并且有序对 `(i , v)`{.Agda} 属于 `z`{.Agda}。位置 `N0`{.Agda} 与 `N1`{.Agda} 代表数码 0 与 1。只要它们还只是位置，这条公式谈论的就只是带标签的有序对，而不固定用哪些数码作标签；对任意的集合 `z`{.Agda}，同一个变元码也可能被多个值 `v`{.Agda} 满足。
<!--ja-->
## 項の値

項は部分論理式ではないので、その値は表の中では参照されない。項はタグとデータで符号化される。定数はタグ 0 とその定数の対で、変数はタグ 1 とその添字の対で符号化される。

**定義** (`tmIs`{.Agda}) 論理式 `tmIs t z v N0 N1`{.Agda} は、`t`{.Agda} が符号化する項が、グラフが `z`{.Agda} である環境で値 `v`{.Agda} をもつことを述べる。すなわち、`t`{.Agda} が `N0`{.Agda} のタグと `v`{.Agda} の対であって定数であり、その値が自身のデータであるか、あるいは `t`{.Agda} が `N1`{.Agda} のタグとある添字 `i`{.Agda} の対であり、対 `(i , v)`{.Agda} が `z`{.Agda} に属する。位置 `N0`{.Agda} と `N1`{.Agda} は数項 0 と 1 を表す。それらが単なる位置である間は、この論理式はタグ付きの対について語るだけで、どの数項がタグになるかを固定せず、任意の集合 `z`{.Agda} に対しては、同じ変数の符号が複数の値 `v`{.Agda} で満たされることもある。
<!--/-->

```agda
tmIs : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Fin j → Formula S j
tmIs t z v N0 N1 =
  prAtL t N0 v ∨̇ sndEx t N1 (∃̇∈ (var (sh 2 z)) (prAtL i0 i1 (sh 3 v)))
```

<!--en-->
## One relation for each constructor

A formula is built by one of ten constructors, and each has a relation that says how the value `y`{.Agda} of a coded formula is determined by the values of its subformulas. The module `Rel`{.Agda} collects them, for a table `T`{.Agda}, a bounding set `w`{.Agda} and the ten tag positions `N`{.Agda}. Every relation is read in the same frame of twelve positions added in front of the `m`{.Agda} outer ones, which the clauses of the last section build one decomposition at a time.

| Position | Content |
|---|---|
| 0 | the value `y`{.Agda} |
| 1 | the container of the entry `(c , y)`{.Agda} |
| 2 | the entry of `T`{.Agda} |
| 3 | the payload `r`{.Agda} |
| 4 | the container of the code `p`{.Agda} |
| 5 | the code `p`{.Agda} of the formula |
| 6 | the container of the key |
| 7 | the key `c`{.Agda} |
| 8 | the environment set `F`{.Agda} |
| 9 | the arity `ar`{.Agda} |
| 10 | the container of the tower entry |
| 11 | the entry of the tower `E`{.Agda} |
: The twelve positions of the frame in which every relation is read

The relations use the value at position 0, the payload at position 3, the set `F`{.Agda} at position 8 and the arity at position 9. The other positions are the containers and codes through which the clause reached them. A relation never constructs `y`{.Agda}. It describes the members of `y`{.Agda} by `extB`{.Agda}, in terms of the values of the subformulas, which it looks up with `subAt`{.Agda} and `subSucAt`{.Agda}.
<!--zh-->
## 每种构造子一条关系

公式由十种构造子之一构成，每种构造子都有一条关系，说明被编码公式的值 `y`{.Agda} 如何由其子公式的值决定。模块 `Rel`{.Agda} 为一个表 `T`{.Agda}、一个界集 `w`{.Agda} 和十个标签位置 `N`{.Agda} 收集这些关系。每条关系都在同一个框架中读取：在 `m`{.Agda} 个外层位置之前添上十二个位置，最后一节的各条子句会一重一重地拆开有序对来搭起这个框架。

| 位置 | 内容 |
|---|---|
| 0 | 值 `y`{.Agda} |
| 1 | 条目 `(c , y)`{.Agda} 的容器 |
| 2 | `T`{.Agda} 的条目 |
| 3 | 载荷 `r`{.Agda} |
| 4 | 码 `p`{.Agda} 的容器 |
| 5 | 公式的码 `p`{.Agda} |
| 6 | 键的容器 |
| 7 | 键 `c`{.Agda} |
| 8 | 环境集合 `F`{.Agda} |
| 9 | 元数 `ar`{.Agda} |
| 10 | 塔的条目的容器 |
| 11 | 塔 `E`{.Agda} 的条目 |
: 每条关系所在框架的十二个位置

关系用到位置 0 的值、位置 3 的载荷、位置 8 的集合 `F`{.Agda} 和位置 9 的元数。其余位置是子句到达这些对象时所经过的容器与码。关系从不构造 `y`{.Agda}，它按外延用 `extB`{.Agda} 描述 `y`{.Agda} 的元素，依据的是子公式的值，这些值用 `subAt`{.Agda} 与 `subSucAt`{.Agda} 查找。
<!--ja-->
## 構成子ごとの関係

論理式は十個の構成子のどれかで作られ、各構成子には、符号化された論理式の値 `y`{.Agda} が部分論理式の値からどう決まるかを述べる関係がある。モジュール `Rel`{.Agda} は、表 `T`{.Agda}、上限の集合 `w`{.Agda}、十個のタグ位置 `N`{.Agda} に対してそれらを集める。どの関係も、`m`{.Agda} 個の外側の位置の前に十二個の位置を加えた同じ枠の中で読まれ、この枠は最後の節の各節が、分解を一段ずつ重ねて作る。

| 位置 | 内容 |
|---|---|
| 0 | 値 `y`{.Agda} |
| 1 | 項目 `(c , y)`{.Agda} の容器 |
| 2 | `T`{.Agda} の項目 |
| 3 | ペイロード `r`{.Agda} |
| 4 | 符号 `p`{.Agda} の容器 |
| 5 | 論理式の符号 `p`{.Agda} |
| 6 | 鍵の容器 |
| 7 | 鍵 `c`{.Agda} |
| 8 | 環境集合 `F`{.Agda} |
| 9 | アリティ `ar`{.Agda} |
| 10 | 塔の項目の容器 |
| 11 | 塔 `E`{.Agda} の項目 |
: 各関係が読まれる枠の十二個の位置

関係が使うのは、位置 0 の値、位置 3 のペイロード、位置 8 の集合 `F`{.Agda}、位置 9 のアリティである。他の位置は、節がそれらに到達するときに通った容器と符号である。関係は `y`{.Agda} を構成せず、`extB`{.Agda} によって `y`{.Agda} の要素を記述する。その根拠は部分論理式の値であり、それらは `subAt`{.Agda} と `subSucAt`{.Agda} で参照される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Rel {m : ℕ} (T w : Fin m) (N : Fin 10 → Fin m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Terms are tagged by the numerals 0 and 1, which are the first two of the ten tag positions. A body sits under some number `j`{.Agda} of binders, so the positions `N0`{.Agda} and `N1`{.Agda} that it uses are the tag positions shifted past `j`{.Agda} binders, whatever `j`{.Agda} is. The two names are private to the module.
<!--zh-->
词项用数码 0 与 1 作标签，它们是十个标签位置中的前两个。主体位于 `j`{.Agda} 个约束之下，`j`{.Agda} 可以是任意的数，所以它用到的位置 `N0`{.Agda} 与 `N1`{.Agda}，是移过 `j`{.Agda} 个约束之后的标签位置。这两个名字是模块的私有名字。
<!--ja-->
項は数項 0 と 1 でタグ付けされ、これらは十個のタグ位置の最初の二つである。本体はある数 `j`{.Agda} の束縛の下にあるので、それが使う位置 `N0`{.Agda} と `N1`{.Agda} は、`j`{.Agda} 個の束縛の分だけ移したタグ位置であり、`j`{.Agda} が何であっても成り立つ。この二つの名前はモジュールの内部のものである。
<!--/-->

```agda
  private
    N0 N1 : ∀ {j} → Fin (j + m)
    N0 {j} = sh j (N f0)
    N1 {j} = sh j (N f1)
```

<!--en-->
We begin with the bodies of the extensional descriptions, since the relations only wrap them in lookups.

**Definition** (`binBody`{.Agda}) For a binary connective, the body at a candidate member `z`{.Agda} compares `z`{.Agda} with the two values already looked up. It joins the statements `var i0 ∈̇ var i5`{.Agda} and `var i0 ∈̇ var i1`{.Agda} by the connective `op`{.Agda}, which is later instantiated with conjunction, disjunction or implication. In terms of positions, `z`{.Agda} is position 0, `y₂`{.Agda} is position 1 and `y₁`{.Agda} is position 5, because the second lookup has opened four positions after the first.
<!--zh-->
先看外延描述的主体，因为这些关系只是把它们包进查找里。

**定义** (`binBody`{.Agda}) 对二元联结词，主体在候选元素 `z`{.Agda} 处把 `z`{.Agda} 与前面已查到的两个值作比较：它用联结词 `op`{.Agda} 连接陈述 `var i0 ∈̇ var i5`{.Agda} 与 `var i0 ∈̇ var i1`{.Agda}，`op`{.Agda} 之后会取合取、析取或蕴涵。按位置说，`z`{.Agda} 是位置 0，`y₂`{.Agda} 是位置 1，`y₁`{.Agda} 是位置 5，因为第二次查找在第一次之后又打开了四个位置。
<!--ja-->
外延的記述の本体から始める。関係はそれらを参照で包むだけだからである。

**定義** (`binBody`{.Agda}) 二項結合子の場合、本体は候補の要素 `z`{.Agda} において、`z`{.Agda} を既に参照した二つの値と比べる。結合子 `op`{.Agda} で二つの主張 `var i0 ∈̇ var i5`{.Agda} と `var i0 ∈̇ var i1`{.Agda} を結び、`op`{.Agda} は後で連言、選言、含意で具体化される。位置で言えば、`z`{.Agda} が位置 0、`y₂`{.Agda} が位置 1、`y₁`{.Agda} が位置 5 である。二回目の参照が、一回目の後にさらに四つの位置を開いているからである。
<!--/-->

```agda
  binBody : (∀ {j} → Formula S j → Formula S j → Formula S j) → Formula S (24 + m)
  binBody op = op (var i0 ∈̇ var i5) (var i0 ∈̇ var i1)
```

<!--en-->
**Definition** (`quBody`{.Agda}) An unbounded quantifier is described through the value `y₁`{.Agda} of its body, whose members are environments one entry longer. At a candidate environment `z`{.Agda}, the body applies the quantifier `q`{.Agda}, later instantiated with `∃̇∈`{.Agda} or `∀̇∈`{.Agda}, to the bounding set `w`{.Agda}. For the element `x`{.Agda} it binds, some member `e'`{.Agda} of `y₁`{.Agda} must be the extension of `z`{.Agda} by `x`{.Agda}, which is what `consAtL`{.Agda} says: its first position holds the graph of the environment obtained by adding the value at its second position to the environment whose graph is at its third. The bound `w`{.Agda} replaces a quantifier over the whole universe, and it is what keeps the description bounded.
<!--zh-->
**定义** (`quBody`{.Agda}) 无界量词通过其主体的值 `y₁`{.Agda} 来描述，`y₁`{.Agda} 的元素是长一项的环境。在候选环境 `z`{.Agda} 处，主体把量词 `q`{.Agda} 作用于界集 `w`{.Agda}，`q`{.Agda} 之后取 `∃̇∈`{.Agda} 或 `∀̇∈`{.Agda}。对于它所约束的元素 `x`{.Agda}，`y₁`{.Agda} 的某个元素 `e'`{.Agda} 必须是 `z`{.Agda} 加上 `x`{.Agda} 所得的扩展，这正是 `consAtL`{.Agda} 的内容：它的第一个位置存放的图所对应的环境，是把第二个位置的值加到第三个位置的图所对应的环境上得到的。界集 `w`{.Agda} 代替了对整个宇宙的量化，描述因此保持有界。
<!--ja-->
**定義** (`quBody`{.Agda}) 非有界量化子は、その本体の値 `y₁`{.Agda} を通して記述される。`y₁`{.Agda} の要素は一項長い環境である。候補の環境 `z`{.Agda} において、本体は量化子 `q`{.Agda} を上限の集合 `w`{.Agda} に適用し、`q`{.Agda} は後で `∃̇∈`{.Agda} または `∀̇∈`{.Agda} で具体化される。束縛される要素 `x`{.Agda} について、`y₁`{.Agda} のある要素 `e'`{.Agda} が `z`{.Agda} を `x`{.Agda} で拡張したものでなければならず、これが `consAtL`{.Agda} の述べることである。その第一の位置のグラフは、第三の位置のグラフの環境に、第二の位置の値を加えて得られる環境のグラフである。上限 `w`{.Agda} が宇宙全体にわたる量化の代わりとなり、これが記述を有界に保つ。
<!--/-->

```agda
  quBody : (∀ {j} → Term S j → Formula S (suc j) → Formula S j) → Formula S (19 + m)
  quBody q = q (var (sh 19 w)) (∃̇∈ (var i4) (consAtL i0 i1 i2))
```

<!--en-->
**Definition** (`bqBody`{.Agda}) A bounded quantifier evaluates its bounding term before it quantifies. The body first quantifies, with `q`{.Agda}, over a candidate value `v`{.Agda} in `w`{.Agda}, and combines with the connective `op`{.Agda} the statement `tmIs`{.Agda} that `v`{.Agda} is the value in `z`{.Agda} of the term coded at position 9 with a second quantification over an element `x`{.Agda} of `w`{.Agda} that belongs to `v`{.Agda}. For such an `x`{.Agda}, a member `e'`{.Agda} of `y₁`{.Agda} must again be the extension of `z`{.Agda} by `x`{.Agda}. With `∀̇∈`{.Agda} and implication this says that every element of the bounding set extends to a member of `y₁`{.Agda}, and with `∃̇∈`{.Agda} and conjunction that some element does.
<!--zh-->
**定义** (`bqBody`{.Agda}) 有界量词在量化之前先对它的界词项求值。主体先用 `q`{.Agda} 对 `w`{.Agda} 中的候选值 `v`{.Agda} 量化，并用联结词 `op`{.Agda} 把陈述 `tmIs`{.Agda} 与对属于 `v`{.Agda} 的 `w`{.Agda} 中元素 `x`{.Agda} 的第二次量化连接起来，该陈述说 `v`{.Agda} 是位置 9 处编码的词项在 `z`{.Agda} 中的值。对这样的 `x`{.Agda}，`y₁`{.Agda} 的某个元素 `e'`{.Agda} 同样必须是 `z`{.Agda} 加上 `x`{.Agda} 所得的扩展。取 `∀̇∈`{.Agda} 与蕴涵时，这说界集的每个元素的扩展都是 `y₁`{.Agda} 的元素；取 `∃̇∈`{.Agda} 与合取时，这说某个元素的扩展是 `y₁`{.Agda} 的元素。
<!--ja-->
**定義** (`bqBody`{.Agda}) 有界量化子は量化の前に上限の項を評価する。本体はまず `q`{.Agda} で `w`{.Agda} の候補の値 `v`{.Agda} について量化し、結合子 `op`{.Agda} によって、`v`{.Agda} が位置 9 で符号化された項の `z`{.Agda} での値であるという主張 `tmIs`{.Agda} と、`v`{.Agda} に属する `w`{.Agda} の要素 `x`{.Agda} についての二度目の量化とを結ぶ。そのような `x`{.Agda} について、`y₁`{.Agda} のある要素 `e'`{.Agda} がやはり `z`{.Agda} を `x`{.Agda} で拡張したものでなければならない。`∀̇∈`{.Agda} と含意の場合は、上限の集合のすべての要素の拡張が `y₁`{.Agda} の要素であることを、`∃̇∈`{.Agda} と連言の場合は、ある要素の拡張が `y₁`{.Agda} の要素であることを述べる。
<!--/-->

```agda
  bqBody : (∀ {j} → Term S j → Formula S (suc j) → Formula S j)
         → (∀ {j} → Formula S j → Formula S j → Formula S j) → Formula S (22 + m)
  bqBody q op =
    q (var (sh 22 w)) (op (tmIs i9 i1 i0 N0 N1)
      (q (var (sh 23 w)) (op (var i0 ∈̇ var i1) (∃̇∈ (var i5) (consAtL i0 i1 i3)))))
```

<!--en-->
**Definition** (`atomBody`{.Agda}) An atomic formula has two terms and no subformula, so nothing is looked up in the table. The body chooses candidate values `v`{.Agda} and `x`{.Agda} in `w`{.Agda}, requires by `tmIs`{.Agda} that they are the values in `z`{.Agda} of the two terms coded at positions 4 and 3, and then requires the given relation `rel`{.Agda}, which will be instantiated with membership or with equality of `v`{.Agda} and `x`{.Agda}.
<!--zh-->
**定义** (`atomBody`{.Agda}) 原子公式含两个词项而没有子公式，所以不需要在表中查找任何东西。主体在 `w`{.Agda} 中选取候选值 `v`{.Agda} 与 `x`{.Agda}，用 `tmIs`{.Agda} 要求它们是位置 4 与位置 3 处编码的两个词项在 `z`{.Agda} 中的值，然后要求给定的关系 `rel`{.Agda}，它之后会取 `v`{.Agda} 与 `x`{.Agda} 的成员关系或相等。
<!--ja-->
**定義** (`atomBody`{.Agda}) 原子論理式は二つの項をもち、部分論理式をもたないので、表の中では何も参照されない。本体は `w`{.Agda} の中の候補の値 `v`{.Agda} と `x`{.Agda} を選び、`tmIs`{.Agda} によってそれらが位置 4 と位置 3 で符号化された二つの項の `z`{.Agda} での値であることを要求し、そのうえで与えられた関係 `rel`{.Agda} を要求する。`rel`{.Agda} は後で、`v`{.Agda} と `x`{.Agda} の帰属関係または等号で具体化される。
<!--/-->

```agda
  atomBody : Formula S (18 + m) → Formula S (16 + m)
  atomBody rel =
    ∃̇∈ (var (sh 16 w)) (∃̇∈ (var (sh 17 w))
      (tmIs i4 i2 i1 N0 N1 ∧̇ (tmIs i3 i2 i0 N0 N1 ∧̇ rel)))
```

<!--en-->
**Definition** (`botRel`{.Agda}) Falsity has no subformula either. Its relation applies `extB`{.Agda} to the property of being false: the members of `y`{.Agda} are the members of `F`{.Agda} that satisfy falsity, so there are none, and `y`{.Agda} is described as empty.
<!--zh-->
**定义** (`botRel`{.Agda}) 假也没有子公式。它的关系把 `extB`{.Agda} 用于「为假」这一性质：`y`{.Agda} 的元素是 `F`{.Agda} 中满足假的元素，也就是没有元素，于是 `y`{.Agda} 被描述为空集。
<!--ja-->
**定義** (`botRel`{.Agda}) 偽にも部分論理式はない。その関係は `extB`{.Agda} を「偽である」という性質に適用する。`y`{.Agda} の要素は `F`{.Agda} の要素のうち偽を満たすものであり、そのようなものはないので、`y`{.Agda} は空として記述される。
<!--/-->

```agda
  botRel : Formula S (12 + m)
  botRel = extB i0 i8 ⊥̇
```

<!--en-->
**Definition** (`binRel`{.Agda}) The payload of a binary connective is the pair `(a , b)`{.Agda} of the codes of its two subformulas. The relation opens this pair with `bothAll`{.Agda}, looks up the value `y₁`{.Agda} of the key `(ar , a)`{.Agda} with `subAt`{.Agda}, then the value `y₂`{.Agda} of `(ar , b)`{.Agda} with a second `subAt`{.Agda}, and describes `y`{.Agda} by `extB`{.Agda} with the body `binBody op`{.Agda}.
<!--zh-->
**定义** (`binRel`{.Agda}) 二元联结词的载荷是两个子公式的码的有序对 `(a , b)`{.Agda}。这条关系用 `bothAll`{.Agda} 拆开这个有序对，用 `subAt`{.Agda} 查找键 `(ar , a)`{.Agda} 的值 `y₁`{.Agda}，再用第二个 `subAt`{.Agda} 查找 `(ar , b)`{.Agda} 的值 `y₂`{.Agda}，最后用 `extB`{.Agda} 与主体 `binBody op`{.Agda} 描述 `y`{.Agda}。
<!--ja-->
**定義** (`binRel`{.Agda}) 二項結合子のペイロードは、二つの部分論理式の符号の対 `(a , b)`{.Agda} である。この関係は `bothAll`{.Agda} でこの対を開き、`subAt`{.Agda} で鍵 `(ar , a)`{.Agda} の値 `y₁`{.Agda} を参照し、二つ目の `subAt`{.Agda} で `(ar , b)`{.Agda} の値 `y₂`{.Agda} を参照して、`extB`{.Agda} と本体 `binBody op`{.Agda} で `y`{.Agda} を記述する。
<!--/-->

```agda
  binRel : (∀ {j} → Formula S j → Formula S j → Formula S j) → Formula S (12 + m)
  binRel op =
    bothAll i3 (subAt (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (binBody op))))
```

<!--en-->
**Definition** (`quRel`{.Agda}) An unbounded quantifier has the code of its body as payload, so no pair needs to be opened. The payload at position 3 is itself the second component of the key looked up by `subSucAt`{.Agda} at the successor arity, and `extB`{.Agda} describes `y`{.Agda} with the body `quBody q`{.Agda}.
<!--zh-->
**定义** (`quRel`{.Agda}) 无界量词的载荷就是其主体的码，所以无需拆开有序对。位置 3 的载荷本身就是 `subSucAt`{.Agda} 在后继元数处所查键的第二分量，`extB`{.Agda} 用主体 `quBody q`{.Agda} 描述 `y`{.Agda}。
<!--ja-->
**定義** (`quRel`{.Agda}) 非有界量化子のペイロードはその本体の符号なので、対を開く必要はない。位置 3 のペイロードそのものが、`subSucAt`{.Agda} が後者のアリティで参照する鍵の第二成分であり、`extB`{.Agda} が本体 `quBody q`{.Agda} で `y`{.Agda} を記述する。
<!--/-->

```agda
  quRel : (∀ {j} → Term S j → Formula S (suc j) → Formula S j) → Formula S (12 + m)
  quRel q = subSucAt (sh 12 T) i9 i3 (extB i6 i14 (quBody q))
```

<!--en-->
**Definition** (`bqRel`{.Agda}) The payload of a bounded quantifier is a pair `(t , a)`{.Agda} of the code of the bounding term and the code of the body. The relation opens the pair, looks up only the body `a`{.Agda}, at the successor arity, and leaves the term `t`{.Agda} to be evaluated by `tmIs`{.Agda} inside the description.
<!--zh-->
**定义** (`bqRel`{.Agda}) 有界量词的载荷是界词项的码与主体的码的有序对 `(t , a)`{.Agda}。这条关系拆开该有序对，只在后继元数处查找主体 `a`{.Agda}，而把词项 `t`{.Agda} 留给描述内部的 `tmIs`{.Agda} 去求值。
<!--ja-->
**定義** (`bqRel`{.Agda}) 有界量化子のペイロードは、上限の項の符号と本体の符号の対 `(t , a)`{.Agda} である。この関係は対を開き、後者のアリティで本体 `a`{.Agda} だけを参照し、項 `t`{.Agda} は記述の内部で `tmIs`{.Agda} によって評価されるようにしておく。
<!--/-->

```agda
  bqRel : (∀ {j} → Term S j → Formula S (suc j) → Formula S j)
        → (∀ {j} → Formula S j → Formula S j → Formula S j) → Formula S (12 + m)
  bqRel q op = bothAll i3 (subSucAt (sh 15 T) i12 i0 (extB i9 i17 (bqBody q op)))
```

<!--en-->
**Definition** (`atomRel`{.Agda}) The payload of an atomic formula is the pair `(t , u)`{.Agda} of the codes of its two terms. The relation opens it and describes `y`{.Agda} directly by `extB`{.Agda} with the body `atomBody rel`{.Agda}, since there is nothing to look up.
<!--zh-->
**定义** (`atomRel`{.Agda}) 原子公式的载荷是它的两个词项的码的有序对 `(t , u)`{.Agda}。这条关系拆开它，由于无物可查，直接用 `extB`{.Agda} 与主体 `atomBody rel`{.Agda} 描述 `y`{.Agda}。
<!--ja-->
**定義** (`atomRel`{.Agda}) 原子論理式のペイロードは、二つの項の符号の対 `(t , u)`{.Agda} である。この関係はそれを開き、参照するものがないので、`extB`{.Agda} と本体 `atomBody rel`{.Agda} で直接 `y`{.Agda} を記述する。
<!--/-->

```agda
  atomRel : Formula S (18 + m) → Formula S (12 + m)
  atomRel rel = bothAll i3 (extB i3 i11 (atomBody rel))
```

<!--en-->
**Definition** (`relN`{.Agda}) The ten relations are indexed by the tag, a natural number, and the clause of constructor `k`{.Agda} uses `relN`{.Agda} at `toℕ k`{.Agda}. The first two tags are the atomic formulas, whose relation requires membership or equality between the value `v`{.Agda} of the first term and the value `x`{.Agda} of the second.
<!--zh-->
**定义** (`relN`{.Agda}) 这十条关系由标签这个自然数编号，构造子 `k`{.Agda} 的子句在 `toℕ k`{.Agda} 处使用 `relN`{.Agda}。前两个标签是原子公式，它们的关系要求第一个词项的值 `v`{.Agda} 与第二个词项的值 `x`{.Agda} 之间成员关系或相等。
<!--ja-->
**定義** (`relN`{.Agda}) 十個の関係はタグという自然数で添字づけられ、構成子 `k`{.Agda} の節は `toℕ k`{.Agda} における `relN`{.Agda} を使う。最初の二つのタグは原子論理式で、その関係は、第一の項の値 `v`{.Agda} と第二の項の値 `x`{.Agda} の間の帰属関係または等号を要求する。
<!--/-->

```agda
  relN : ℕ → Formula S (12 + m)
  relN 0 = atomRel (var i1 ∈̇ var i0)
  relN 1 = atomRel (var i1 ≐ var i0)
```

<!--en-->
The connectives come next, in the order of their tags: conjunction, disjunction and implication all use `binRel`{.Agda}, each with its own connective as `op`{.Agda}, and falsity uses `botRel`{.Agda}.
<!--zh-->
接着是联结词，按标签的顺序：合取、析取与蕴涵都用 `binRel`{.Agda}，各以自己的联结词作 `op`{.Agda}，假则用 `botRel`{.Agda}。
<!--ja-->
次は結合子で、タグの順に並ぶ。連言、選言、含意はいずれも `binRel`{.Agda} を使い、それぞれ自分の結合子を `op`{.Agda} とし、偽は `botRel`{.Agda} を使う。
<!--/-->

```agda
  relN 2 = binRel _∧̇_
  relN 3 = binRel _∨̇_
  relN 4 = binRel _⇒̇_
  relN 5 = botRel
```

<!--en-->
The unbounded quantifiers use `quRel`{.Agda}: tag 6 is the existential quantifier, instantiated with `∃̇∈`{.Agda}, and tag 7 the universal one, instantiated with `∀̇∈`{.Agda}.
<!--zh-->
无界量词用 `quRel`{.Agda}：标签 6 是存在量词，取 `∃̇∈`{.Agda}；标签 7 是全称量词，取 `∀̇∈`{.Agda}。
<!--ja-->
非有界量化子は `quRel`{.Agda} を使う。タグ 6 は存在量化子で `∃̇∈`{.Agda} で具体化され、タグ 7 は全称量化子で `∀̇∈`{.Agda} で具体化される。
<!--/-->

```agda
  relN 6 = quRel ∃̇∈
  relN 7 = quRel ∀̇∈
```

<!--en-->
The bounded quantifiers use `bqRel`{.Agda}: tag 8 is the bounded universal quantifier, with `∀̇∈`{.Agda} and implication, and tag 9 the bounded existential one, with `∃̇∈`{.Agda} and conjunction.
<!--zh-->
有界量词用 `bqRel`{.Agda}：标签 8 是有界全称量词，取 `∀̇∈`{.Agda} 与蕴涵；标签 9 是有界存在量词，取 `∃̇∈`{.Agda} 与合取。
<!--ja-->
有界量化子は `bqRel`{.Agda} を使う。タグ 8 は有界全称量化子で、`∀̇∈`{.Agda} と含意をとり、タグ 9 は有界存在量化子で、`∃̇∈`{.Agda} と連言をとる。
<!--/-->

```agda
  relN 8 = bqRel ∀̇∈ _⇒̇_
  relN 9 = bqRel ∃̇∈ _∧̇_
```

<!--en-->
A tag of 10 or more falls under the last equation, which returns truth. No clause reaches it, because a clause is indexed by `k : Fin 10`{.Agda}, and `toℕ k`{.Agda} is below 10.
<!--zh-->
不小于 10 的标签落在最后一个等式上，它返回真。没有哪条子句会到达这里，因为子句由 `k : Fin 10`{.Agda} 编号，而 `toℕ k`{.Agda} 小于 10。
<!--ja-->
10 以上のタグは最後の等式に当たり、それは真を返す。節は `k : Fin 10`{.Agda} で添字づけられ、`toℕ k`{.Agda} は 10 未満なので、どの節もここには到達しない。
<!--/-->

```agda
  relN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) = ⊤̇
```

</div>
</details>

<!--en-->
## The clauses and the table formula

The relations say what a value must be once its key and the surrounding frame are known. The clauses say that this is required of every entry of the table. The module `Clause`{.Agda} fixes the table `T`{.Agda}, the bounding set `w`{.Agda}, the key set `C`{.Agda}, the tower `E`{.Agda} and the tags `N`{.Agda}. For a constructor `k`{.Agda}, the clause peels the frame one layer at a time. It takes each entry `(ar , F)`{.Agda} of the tower, each key `(ar , p)`{.Agda} in `C`{.Agda} over the same arity, each code `p`{.Agda} that is a pair of the tag at `N k`{.Agda} and a payload `r`{.Agda}, and each entry `(c , y)`{.Agda} of the table at that key, and demands the relation of `k`{.Agda} at the resulting frame of twelve positions. All four steps are universal, so a clause constrains the entries that exist and produces none.
<!--zh-->
## 子句与表公式

关系说明：一旦键和周围的框架已知，值必须是什么。子句则说明：表的每个条目都被要求如此。模块 `Clause`{.Agda} 固定表 `T`{.Agda}、界集 `w`{.Agda}、键的集合 `C`{.Agda}、塔 `E`{.Agda} 与标签 `N`{.Agda}。对构造子 `k`{.Agda}，子句一重一重地拆开框架：取塔的每个条目 `(ar , F)`{.Agda}，取 `C`{.Agda} 中同一元数上的每个键 `(ar , p)`{.Agda}，取是 `N k`{.Agda} 处标签与载荷 `r`{.Agda} 的有序对的每个码 `p`{.Agda}，再取该键下表的每个条目 `(c , y)`{.Agda}，并在所得的十二个位置的框架处要求 `k`{.Agda} 的关系。四个步骤都是全称的，所以子句只约束已有的条目，并不产生任何条目。
<!--ja-->
## 節と表の論理式

関係は、鍵と周囲の枠が分かったとき値が何でなければならないかを述べる。節は、それが表のすべての項目に要求されることを述べる。モジュール `Clause`{.Agda} は、表 `T`{.Agda}、上限の集合 `w`{.Agda}、鍵の集合 `C`{.Agda}、塔 `E`{.Agda}、タグ `N`{.Agda} を固定する。構成子 `k`{.Agda} の節は、枠を一段ずつ剥がす。塔の各項目 `(ar , F)`{.Agda}、`C`{.Agda} の中で同じアリティの各鍵 `(ar , p)`{.Agda}、`N k`{.Agda} のタグとペイロード `r`{.Agda} の対である各符号 `p`{.Agda}、その鍵における表の各項目 `(c , y)`{.Agda} を取り、得られる十二個の位置の枠で `k`{.Agda} の関係を要求する。四つの段階はすべて全称的なので、節は存在する項目を制約するだけで、項目を生み出すことはない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Clause {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The private module `R`{.Agda} instantiates the relations at the table and the bounding set, so that `R.relN`{.Agda} is the relation of a tag.
<!--zh-->
私有模块 `R`{.Agda} 在表和界集处实例化这些关系，于是 `R.relN`{.Agda} 就是一个标签的关系。
<!--ja-->
内部モジュール `R`{.Agda} は表と上限の集合で関係を具体化するので、`R.relN`{.Agda} はタグの関係になる。
<!--/-->

```agda
  private module R = Rel T w N
```

<!--en-->
**Definition** (`clause`{.Agda}) The clause of a constructor `k`{.Agda} is the nested universal statement just described. Each of its four steps opens a pair with `bothAll`{.Agda} or `sndAll`{.Agda}, and the innermost one demands `R.relN (toℕ k)`{.Agda}.
<!--zh-->
**定义** (`clause`{.Agda}) 构造子 `k`{.Agda} 的子句就是刚才描述的嵌套的全称陈述。它的四个步骤各用 `bothAll`{.Agda} 或 `sndAll`{.Agda} 拆开一个有序对，最内层要求 `R.relN (toℕ k)`{.Agda}。
<!--ja-->
**定義** (`clause`{.Agda}) 構成子 `k`{.Agda} の節は、いま述べた入れ子の全称的な主張である。四つの段階はそれぞれ `bothAll`{.Agda} または `sndAll`{.Agda} で対を開き、最も内側で `R.relN (toℕ k)`{.Agda} を要求する。
<!--/-->

```agda
  clause : Fin 10 → Formula S m
  clause k =
    ∀̇∈ (var E) (bothAll i0 (∀̇∈ (var (sh 4 C)) (sndAll i0 i2 (sndAll i0 (sh 7 (N k))
      (∀̇∈ (var (sh 9 T)) (sndAll i0 i5 (R.relN (toℕ k))))))))
```

<!--en-->
**Construction** (`total`{.Agda} `onC`{.Agda}) The clauses constrain the entries that are present, and two conditions on the domain of `T`{.Agda} say which keys are present.

- `total`{.Agda} Every key `c`{.Agda} in `C`{.Agda} has an entry `(c , y)`{.Agda} in `T`{.Agda} for some `y`{.Agda}.
- `onC`{.Agda} Every entry of `T`{.Agda} has the form `(c , y)`{.Agda} with `c`{.Agda} in `C`{.Agda}.

Together they say that the keys of `T`{.Agda} are exactly the members of `C`{.Agda}. The existential quantifiers are bounded by `T`{.Agda}, and a key may still have more than one value.
<!--zh-->
**构造** (`total`{.Agda} `onC`{.Agda}) 子句约束已有的条目，而关于 `T`{.Agda} 的定义域的两个条件说明哪些键已有条目。

- `total`{.Agda} `C`{.Agda} 中每个键 `c`{.Agda} 在 `T`{.Agda} 中都有条目 `(c , y)`{.Agda}，其中 `y`{.Agda} 为某个集合。
- `onC`{.Agda} `T`{.Agda} 的每个条目都形如 `(c , y)`{.Agda}，其中 `c`{.Agda} 属于 `C`{.Agda}。

两者合起来说，`T`{.Agda} 的键恰是 `C`{.Agda} 的元素。存在量词由 `T`{.Agda} 限定，而一个键仍可以有多个值。
<!--ja-->
**構成** (`total`{.Agda} `onC`{.Agda}) 節は存在する項目を制約し、`T`{.Agda} の定義域についての二つの条件は、どの鍵に項目があるかを述べる。

- `total`{.Agda} `C`{.Agda} のすべての鍵 `c`{.Agda} について、`T`{.Agda} にある `y`{.Agda} を用いた項目 `(c , y)`{.Agda} がある。
- `onC`{.Agda} `T`{.Agda} のすべての項目は `(c , y)`{.Agda} の形で、`c`{.Agda} は `C`{.Agda} に属する。

両者を合わせると、`T`{.Agda} の鍵はちょうど `C`{.Agda} の要素である。存在量化子は `T`{.Agda} で有界であり、一つの鍵が複数の値をもつことは依然としてありうる。
<!--/-->

```agda
  total onC : Formula S m
  total = ∀̇∈ (var C) (∃̇∈ (var (sh 1 T)) (sndEx i0 i1 ⊤̇))
  onC = ∀̇∈ (var T) (bothEx i0 (var i1 ∈̇ var (sh 4 C)))
```

<!--en-->
**Definition** (`ten`{.Agda}) The ten clauses are collected by one finite conjunction. In `bigAnd 9 clause`{.Agda}, the number 9 is the largest index, so the conjunction runs over all ten values of `Fin 10`{.Agda}.
<!--zh-->
**定义** (`ten`{.Agda}) 十条子句由一个有限合取收集。在 `bigAnd 9 clause`{.Agda} 中，数 9 是最大的下标，所以这个合取遍历 `Fin 10`{.Agda} 的全部十个值。
<!--ja-->
**定義** (`ten`{.Agda}) 十個の節は一つの有限連言で集められる。`bigAnd 9 clause`{.Agda} では、数 9 が最大の添字なので、この連言は `Fin 10`{.Agda} のすべての十個の値にわたる。
<!--/-->

```agda
  ten : Formula S m
  ten = bigAnd 9 clause
```

</div>
</details>

<!--en-->
**Definition** (`tableAt`{.Agda}) The table formula conjoins the two domain conditions with the ten clauses: every key of `C`{.Agda} has an entry, every entry has its key in `C`{.Agda}, and every entry obeys the clause of its constructor. These are conditions on the table alone. The key set, the tower and the tags are parameters, and the formula uses them as given. The definition is opaque, so satisfying the formula at a concrete environment does not evaluate its body; only the readings below unfold it.
<!--zh-->
**定义** (`tableAt`{.Agda}) 表公式把两个定义域条件与十条子句合取起来：`C`{.Agda} 的每个键都有条目，每个条目的键都在 `C`{.Agda} 中，每个条目都服从其构造子的子句。这些只是关于表本身的条件。键的集合、塔与标签是参数，公式把它们当作已给的东西来用。该定义是不透明的，所以在具体环境中满足这条公式时不会求值其主体；只有下面的读法展开它。
<!--ja-->
**定義** (`tableAt`{.Agda}) 表の論理式は、二つの定義域の条件と十個の節を連言で結ぶ。すなわち、`C`{.Agda} のすべての鍵に項目があり、すべての項目の鍵は `C`{.Agda} にあり、すべての項目はその構成子の節に従う。これらは表だけについての条件である。鍵の集合、塔、タグは引数であり、論理式はそれらを与えられたものとして用いる。この定義は不透明なので、具体的な環境で論理式を充足するときに本体は評価されない。それを展開するのは以下の読み方だけである。
<!--/-->

```agda
opaque
  tableAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
  tableAt T w C E N = Clause.total T w C E N ∧̇ (Clause.onC T w C E N ∧̇ Clause.ten T w C E N)
```

<!--en-->
The readings below unfold the opaque definition of `tableAt`{.Agda}. They pass between a satisfaction of the table formula in an environment `γ`{.Agda} and the satisfactions of its three parts in `γ`{.Agda}: the totality `Clause.total`{.Agda}, the condition `Clause.onC`{.Agda} and the ten clauses `Clause.ten`{.Agda}. Here `_⊨̃_`{.Agda} is the satisfaction relation of the constructible universe, imported from `L.Constructible`{.Agda}.
<!--zh-->
下面的读法展开 `tableAt`{.Agda} 的不透明定义。它们在环境 `γ`{.Agda} 中表公式的满足与它的三部分在 `γ`{.Agda} 中的满足之间来回：全定义性 `Clause.total`{.Agda}、条件 `Clause.onC`{.Agda} 与十条子句 `Clause.ten`{.Agda}。这里的 `_⊨̃_`{.Agda} 是可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。
<!--ja-->
以下の読み方は `tableAt`{.Agda} の不透明な定義を展開する。それらは、環境 `γ`{.Agda} での表の論理式の充足と、`γ`{.Agda} でのその三つの部分の充足の間を行き来する。三つの部分とは、全域性 `Clause.total`{.Agda}、条件 `Clause.onC`{.Agda}、十個の節 `Clause.ten`{.Agda} である。ここで `_⊨̃_`{.Agda} は構成可能宇宙の充足関係で、`L.Constructible`{.Agda} から取り込む。
<!--/-->

```agda
opaque
  unfolding tableAt
```

<!--en-->
**Theorem** (`tableAt-out`{.Agda}) A satisfaction of `tableAt T w C E N`{.Agda} in an environment `γ`{.Agda} gives the satisfactions of its three parts in `γ`{.Agda}.
<!--zh-->
**定理** (`tableAt-out`{.Agda}) 环境 `γ`{.Agda} 中 `tableAt T w C E N`{.Agda} 的满足给出它的三部分在 `γ`{.Agda} 中的满足。
<!--ja-->
**定理** (`tableAt-out`{.Agda}) 環境 `γ`{.Agda} での `tableAt T w C E N`{.Agda} の充足は、`γ`{.Agda} でのその三つの部分の充足を与える。
<!--/-->

```agda
  tableAt-out : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
              → ⟨ γ ⊨̃ tableAt T w C E N ⟩♯
              → ⟨ γ ⊨̃ Clause.total T w C E N ⟩♯
              × (⟨ γ ⊨̃ Clause.onC T w C E N ⟩♯ × ⟨ γ ⊨̃ Clause.ten T w C E N ⟩♯)
```

<!--en-->
**Proof** Satisfaction of a conjunction is the product of the satisfactions of its conjuncts, so the hypothesis already is the triple.
<!--zh-->
**证明** 合取的满足就是各合取项的满足之积，所以假设本身就是这个三元组。
<!--ja-->
**証明** 連言の充足は各連言項の充足の積なので、仮定がそのままこの三つ組である。
<!--/-->

```agda
  tableAt-out T w C E N γ h = h
```

<!--en-->
**Theorem** (`tableAt-in`{.Agda}) Conversely, satisfactions of the three parts in `γ`{.Agda} give a satisfaction of `tableAt T w C E N`{.Agda} in `γ`{.Agda}.
<!--zh-->
**定理** (`tableAt-in`{.Agda}) 反过来，三部分在 `γ`{.Agda} 中的满足给出 `γ`{.Agda} 中 `tableAt T w C E N`{.Agda} 的满足。
<!--ja-->
**定理** (`tableAt-in`{.Agda}) 逆に、`γ`{.Agda} での三つの部分の充足は、`γ`{.Agda} での `tableAt T w C E N`{.Agda} の充足を与える。
<!--/-->

```agda
  tableAt-in : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
             → ⟨ γ ⊨̃ Clause.total T w C E N ⟩♯
             → ⟨ γ ⊨̃ Clause.onC T w C E N ⟩♯
             → ⟨ γ ⊨̃ Clause.ten T w C E N ⟩♯
             → ⟨ γ ⊨̃ tableAt T w C E N ⟩♯
```

<!--en-->
**Proof** The triple of the three satisfactions is the satisfaction of the conjunction.
<!--zh-->
**证明** 三个满足组成的三元组就是合取的满足。
<!--ja-->
**証明** 三つの充足の三つ組が、そのまま連言の充足である。
<!--/-->

```agda
  tableAt-in T w C E N γ ht ho hc = ht , (ho , hc)
```

<!--en-->
**Theorem** (`Δ₀-tableAt`{.Agda}) The table formula is bounded: every quantifier in it ranges over a member of `T`{.Agda}, `C`{.Agda}, `E`{.Agda}, an entry or a container. **Proof** The checker `checkΔ₀`{.Agda} walks through the syntax and succeeds exactly when no unbounded quantifier occurs. Here its Boolean answer computes to `true`{.Agda}, so the trivial evidence `tt`{.Agda} is accepted, because the quantifiers of `extB`{.Agda}, of the lookups, of `tmIs`{.Agda} and of the relations, including those inside `prAtL`{.Agda}, are all bounded.
<!--zh-->
**定理** (`Δ₀-tableAt`{.Agda}) 表公式是有界的：其中每个量词都取遍 `T`{.Agda}、`C`{.Agda}、`E`{.Agda} 的某个元素、某个条目或某个容器。**证明** 检查器 `checkΔ₀`{.Agda} 遍历句法，恰在没有无界量词出现时成功。这里它的布尔值答案计算为 `true`{.Agda}，所以平凡的证据 `tt`{.Agda} 被接受，因为 `extB`{.Agda}、各个查找、`tmIs`{.Agda} 与各条关系的量词，包括 `prAtL`{.Agda} 内部的量词，都是有界的。
<!--ja-->
**定理** (`Δ₀-tableAt`{.Agda}) 表の論理式は有界である。その中のすべての量化子は、`T`{.Agda}、`C`{.Agda}、`E`{.Agda} の要素、項目、容器のどれかを走る。**証明** 検査器 `checkΔ₀`{.Agda} は構文をたどり、非有界量化子が現れないときにちょうど成功する。ここではその真偽値の答えが `true`{.Agda} に計算されるので、自明な証拠 `tt`{.Agda} が受理される。`extB`{.Agda}、各参照、`tmIs`{.Agda}、各関係の量化子は、`prAtL`{.Agda} の内部のものも含めて、すべて有界だからである。
<!--/-->

```agda
  Δ₀-tableAt : ∀ {m} (T w C E : Fin m) (N : Fin 10 → Fin m) → Δ₀ (tableAt T w C E N)
  Δ₀-tableAt T w C E N = checkΔ₀ (tableAt T w C E N) tt
```


<!--en-->
## Recap

The table formula `tableAt`{.Agda} conjoins the conditions `total`{.Agda} and `onC`{.Agda} on the domain of `T`{.Agda} with the ten clauses collected by `ten`{.Agda}. Each clause quantifies over the tower, the keys, the tagged codes and the table entries, and demands the relation of its constructor. These relations are built from the extensional description `extB`{.Agda}, the lookups `subAt`{.Agda} and `subSucAt`{.Agda} for subformulas, and `tmIs`{.Agda} for terms. The theorem `Δ₀-tableAt`{.Agda} shows that the whole description is bounded. The formula is opaque, and `tableAt-out`{.Agda} and `tableAt-in`{.Agda} read its satisfaction as the satisfactions of its three parts.
<!--zh-->
## 小结

表公式 `tableAt`{.Agda} 把关于 `T`{.Agda} 的定义域的条件 `total`{.Agda} 与 `onC`{.Agda}，同由 `ten`{.Agda} 收集的十条子句合取起来。每条子句对塔、键、带标签的码和表的条目量化，并要求其构造子的关系。这些关系由外延描述 `extB`{.Agda}、对子公式的查找 `subAt`{.Agda} 与 `subSucAt`{.Agda}，以及对词项的 `tmIs`{.Agda} 搭成。定理 `Δ₀-tableAt`{.Agda} 说明整个描述是有界的。这条公式是不透明的，`tableAt-out`{.Agda} 与 `tableAt-in`{.Agda} 把它的满足读作三部分的满足。
<!--ja-->
## まとめ

表の論理式 `tableAt`{.Agda} は、`T`{.Agda} の定義域についての条件 `total`{.Agda} と `onC`{.Agda} を、`ten`{.Agda} が集める十個の節と連言で結ぶ。各節は塔、鍵、タグ付きの符号、表の項目について量化し、その構成子の関係を要求する。これらの関係は、外延的記述 `extB`{.Agda}、部分論理式のための参照 `subAt`{.Agda} と `subSucAt`{.Agda}、項のための `tmIs`{.Agda} から組み立てられる。定理 `Δ₀-tableAt`{.Agda} は、記述全体が有界であることを示す。この論理式は不透明であり、`tableAt-out`{.Agda} と `tableAt-in`{.Agda} がその充足を三つの部分の充足として読む。
<!--/-->
