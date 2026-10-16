```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Syntax as sets
<!--zh-->
# 作为集合的语法
<!--ja-->
# 集合としての構文
<!--/-->

```agda
open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure )
```

<!--en-->
Fix a [structure]{.term-ref #structure} `𝒮 : ZFStructure (ℓ-suc ℓ) Ω`{.Agda}, with carrier `S`{.Agda} and relations valued in a type `Ω`{.Agda}, and two operations on its carrier. The first, `pr`{.Agda}, combines two elements into one. Its injectivity `pr-inj`{.Agda} turns a path `pr a b ≡ pr c d`{.Agda} into the two paths `a ≡ c`{.Agda} and `b ≡ d`{.Agda}. The second, `encℕ`{.Agda}, sends each natural number to an element of the carrier, its [numeral]{.term-ref #numeral}. Its injectivity `encℕ-inj`{.Agda} says that distinct numbers have distinct [numerals]{.term-ref #numeral}. These paths compare elements of the carrier by Agda's equality, not by the structure's own equality relation. Nothing else about `𝒮`{.Agda} is used: its relations and truth values play no part. Hence `Ω`{.Agda} is arbitrary, and the same coding serves the [stable reading]{.term-ref #stable-reading} and the strong form alike.
<!--zh-->
固定一个[结构]{.term-ref #structure} `𝒮 : ZFStructure (ℓ-suc ℓ) Ω`{.Agda}，它的载体是 `S`{.Agda}，关系取值于类型 `Ω`{.Agda}；再固定载体上的两个操作。第一个操作 `pr`{.Agda} 把两个元素合成一个元素。它的单射性 `pr-inj`{.Agda} 把路径 `pr a b ≡ pr c d`{.Agda} 变为两条路径 `a ≡ c`{.Agda} 与 `b ≡ d`{.Agda}。第二个操作 `encℕ`{.Agda} 把每个自然数送到载体中的一个元素，即该数的[数码]{.term-ref #numeral}。它的单射性 `encℕ-inj`{.Agda} 说不同的数有不同的[数码]{.term-ref #numeral}。这些路径用 Agda 的相等比较载体元素，而不是用结构自身的相等关系。`𝒮`{.Agda} 的其他部分一概不用，它的关系与真值都不参与编码。因此 `Ω`{.Agda} 可以任取，同一套编码对[稳定读法]{.term-ref #stable-reading}和强形式同样适用。
<!--ja-->
[構造]{.term-ref #structure} `𝒮 : ZFStructure (ℓ-suc ℓ) Ω`{.Agda} を固定する。その台は `S`{.Agda} で、関係は型 `Ω`{.Agda} に値をとる。さらに台の上の二つの操作を固定する。一つ目の `pr`{.Agda} は二つの元を一つの元にまとめる。その単射性 `pr-inj`{.Agda} は、パス `pr a b ≡ pr c d`{.Agda} を二つのパス `a ≡ c`{.Agda} と `b ≡ d`{.Agda} に変える。二つ目の `encℕ`{.Agda} は各自然数を台の元、すなわちその[数項]{.term-ref #numeral}に送る。その単射性 `encℕ-inj`{.Agda} は、異なる数の[数項]{.term-ref #numeral}が異なることを述べる。これらのパスは台の元を Agda の等しさで比べるのであり、構造自身の等号関係で比べるのではない。`𝒮`{.Agda} のそれ以外の部分は使わず、関係も真理値も符号化に関わらない。したがって `Ω`{.Agda} は任意でよく、同じ符号化が[安定な読み方]{.term-ref #stable-reading}にも強い形にも同じように使える。
<!--/-->

```agda
module FOL.Coding {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
  (pr       : ZFStructure.S 𝒮 → ZFStructure.S 𝒮 → ZFStructure.S 𝒮)
  (pr-inj   : ∀ {a b c d} → pr a b ≡ pr c d → (a ≡ c) × (b ≡ d))
  (encℕ     : ℕ → ZFStructure.S 𝒮)
  (encℕ-inj : ∀ {j k} → encℕ j ≡ encℕ k → j ≡ k)
  where
```

```agda
open import FOL.Syntax
  using ( Term; con; var; Formula
        ; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
```

<!--en-->
A [model]{.term-ref #model} quantifies only over the elements of its carrier, whereas terms and formulas are elements of the Agda types `Term`{.Agda} and `Formula`{.Agda}. To speak about a formula inside a structure, we represent it by an element of the carrier, called its **code**. How much must a code remember? At least enough that distinct formulas receive distinct codes. Otherwise a statement about a code could not be read back as a statement about one formula.

We code the terms and formulas whose constant names are the carrier elements themselves, `Term S n`{.Agda} and `Formula S n`{.Agda}. Each of them is built by a constructor from its immediate parts. Its code records two things. The first is the [numeral]{.term-ref #numeral} of the constructor's number, called the **[tag]{.term-intro #tag}**. The second combines the codes of the immediate parts into one element, called the **[payload]{.term-intro #payload}**. A constant has no parts, but its name is already an element of the carrier and serves as its own payload.

We first form tagged pairs and take them apart, then code terms and formulas, and finally prove that a formula is determined by its code.

Whether two tags differ is a question about natural numbers. Zero is not a successor: `znots`{.Agda} turns a path `0 ≡ suc k`{.Agda} into an element of `⊥₀`{.Agda}, and `snotz`{.Agda} does the same for `suc k ≡ 0`{.Agda}. A variable position is coded through its number, and `inj-toℕ`{.Agda} says that distinct positions in `Fin n`{.Agda} have distinct numbers `toℕ i`{.Agda}.
<!--zh-->
[模型]{.term-ref #model}只能对其载体中的元素量化，而词项与公式是 Agda 类型 `Term`{.Agda} 与 `Formula`{.Agda} 的元素。要在结构内部谈论公式，就要用载体中的一个元素代表它，这个元素称为公式的**码**。码需要保留多少信息？至少要让不同的公式得到不同的码，否则关于码的陈述就无法读回为关于某一条公式的陈述。

这里编码的是常元名恰为载体元素的词项与公式，即 `Term S n`{.Agda} 与 `Formula S n`{.Agda}。它们都由某个构造子作用于直接组成部分而得。码记录两样东西。一是构造子编号的[数码]{.term-ref #numeral}，称为**[标签]{.term-intro #tag}**。二是各直接组成部分的码，合成一个元素，称为**[载荷]{.term-intro #payload}**。常元没有组成部分，但它的名字本身已是载体元素，可以直接充当载荷。

我们先构造带标签的对并把它拆开，再为词项和公式编码，最后证明码决定公式。

两个标签是否不同，是关于自然数的问题。零不是后继：`znots`{.Agda} 把路径 `0 ≡ suc k`{.Agda} 变为 `⊥₀`{.Agda} 的元素，`snotz`{.Agda} 对 `suc k ≡ 0`{.Agda} 做同样的事。变元位置通过其编号编码，而 `inj-toℕ`{.Agda} 说 `Fin n`{.Agda} 中不同的位置有不同的编号 `toℕ i`{.Agda}。
<!--ja-->
[モデル]{.term-ref #model}が量化できるのは台の元だけであるが、項と論理式は Agda の型 `Term`{.Agda} と `Formula`{.Agda} の元である。構造の内部で論理式について述べるには、論理式を台の元で表す必要がある。この元を論理式の**符号**と呼ぶ。符号はどれだけの情報を保てばよいだろうか。少なくとも、異なる論理式には異なる符号を与えなければならない。そうでなければ、符号についての主張を一つの論理式についての主張として読み戻せない。

ここで符号化するのは、定数名が台の元そのものである項と論理式、すなわち `Term S n`{.Agda} と `Formula S n`{.Agda} である。どちらも構成子を直下の部分に適用して作られる。符号は二つのものを記録する。一つは構成子の番号の[数項]{.term-ref #numeral}で、これを**[タグ]{.term-intro #tag}**と呼ぶ。もう一つは直下の部分の符号を一つの元にまとめたもので、**[ペイロード]{.term-intro #payload}**と呼ぶ。定数には部分がないが、その名前はすでに台の元なので、それ自身をペイロードにできる。

まずタグ付き対を作って分解し、次に項と論理式を符号化し、最後に論理式が符号から定まることを証明する。

二つのタグが異なるかどうかは、自然数についての問題である。零はどの数の後者でもない。`znots`{.Agda} はパス `0 ≡ suc k`{.Agda} を `⊥₀`{.Agda} の元に変え、`snotz`{.Agda} は `suc k ≡ 0`{.Agda} について同じことをする。変数位置はその番号を通して符号化され、`inj-toℕ`{.Agda} は `Fin n`{.Agda} の異なる位置が異なる番号 `toℕ i`{.Agda} をもつことを述べる。
<!--/-->

```agda
open import Cubical.Data.Nat using ( znots; snotz )
open import Cubical.Data.FinData using ( inj-toℕ )
```

<!--en-->
## Tagged pairs

A tagged pair is formed by one operation and taken apart by one lemma, and a corollary handles two tagged pairs whose tags differ. Every code is an element of the carrier `S`{.Agda} of `𝒮`{.Agda}.
<!--zh-->
## 带标签的对

带标签的对由一个操作构成，由一条引理拆开；另有一条推论处理标签不同的两个带标签的对。每个码都是 `𝒮`{.Agda} 的载体 `S`{.Agda} 中的元素。
<!--ja-->
## タグ付き対

タグ付き対は一つの操作で作られ、一つの補題で分解される。さらに一つの系が、タグの異なる二つのタグ付き対を扱う。符号はすべて `𝒮`{.Agda} の台 `S`{.Agda} の元である。
<!--/-->

```agda
open ZFStructure 𝒮 using ( S )
```

<!--en-->
We write `mkTag k x`{.Agda} for `pr (encℕ k) x`{.Agda}. It is the tagged pair whose tag is the [numeral]{.term-ref #numeral} of the tag number `k`{.Agda} and whose payload is the element `x`{.Agda} of `S`{.Agda}.

**Lemma** (`mkTag-inj`{.Agda}) For tag numbers `j`{.Agda} and `k`{.Agda} and elements `x`{.Agda} and `y`{.Agda} of `S`{.Agda}, a path `mkTag j x ≡ mkTag k y`{.Agda} gives `j ≡ k`{.Agda} and `x ≡ y`{.Agda}. `pr-inj`{.Agda} splits the path into one between the tags and one between the payloads, and `encℕ-inj`{.Agda} turns the first into `j ≡ k`{.Agda}.
<!--zh-->
我们把 `pr (encℕ k) x`{.Agda} 记作 `mkTag k x`{.Agda}。它是带标签的对，其标签是标签编号 `k`{.Agda} 的[数码]{.term-ref #numeral}，载荷是 `S`{.Agda} 的元素 `x`{.Agda}。

**引理** (`mkTag-inj`{.Agda}) 给定标签编号 `j`{.Agda}、`k`{.Agda} 和 `S`{.Agda} 的元素 `x`{.Agda}、`y`{.Agda}，路径 `mkTag j x ≡ mkTag k y`{.Agda} 给出 `j ≡ k`{.Agda} 与 `x ≡ y`{.Agda}。`pr-inj`{.Agda} 把这条路径拆成标签之间与载荷之间的两条路径，`encℕ-inj`{.Agda} 再把前一条变为 `j ≡ k`{.Agda}。
<!--ja-->
`pr (encℕ k) x`{.Agda} を `mkTag k x`{.Agda} と書く。これはタグ付き対であり、そのタグはタグの番号 `k`{.Agda} の[数項]{.term-ref #numeral}、ペイロードは `S`{.Agda} の元 `x`{.Agda} である。

**補題** (`mkTag-inj`{.Agda}) タグの番号 `j`{.Agda}、`k`{.Agda} と `S`{.Agda} の元 `x`{.Agda}、`y`{.Agda} に対し、パス `mkTag j x ≡ mkTag k y`{.Agda} から `j ≡ k`{.Agda} と `x ≡ y`{.Agda} が得られる。`pr-inj`{.Agda} がこのパスをタグの間のパスとペイロードの間のパスに分け、`encℕ-inj`{.Agda} が一つ目を `j ≡ k`{.Agda} に変える。
<!--/-->

```agda
mkTag : ℕ → S → S
mkTag k x = pr (encℕ k) x

mkTag-inj : ∀ {j k x y} → mkTag j x ≡ mkTag k y → (j ≡ k) × (x ≡ y)
mkTag-inj p = encℕ-inj (pr-inj p .fst) , pr-inj p .snd
```

<!--en-->
**Corollary** (`clash`{.Agda}) Let `ne : j ≡ k → ⊥₀`{.Agda} refute the equality of two tag numbers. Then a path `p : mkTag j x ≡ mkTag k y`{.Agda} yields an element of any type `A`{.Agda} at level `ℓ-suc ℓ`{.Agda}, the level of terms over `S`{.Agda}. Indeed `mkTag-inj p .fst`{.Agda} is a path `j ≡ k`{.Agda}, `ne`{.Agda} turns it into an element of `⊥₀`{.Agda}, and `⊥₀-rec`{.Agda} eliminates that element into `A`{.Agda}.
<!--zh-->
**推论** (`clash`{.Agda}) 设 `ne : j ≡ k → ⊥₀`{.Agda} 反驳两个标签编号相等。那么路径 `p : mkTag j x ≡ mkTag k y`{.Agda} 能给出等级 `ℓ-suc ℓ`{.Agda} 上任意类型 `A`{.Agda} 的元素，这正是 `S`{.Agda} 上的词项所在的等级。事实上，`mkTag-inj p .fst`{.Agda} 是一条路径 `j ≡ k`{.Agda}，`ne`{.Agda} 把它变为 `⊥₀`{.Agda} 的元素，`⊥₀-rec`{.Agda} 再消去这个元素，得到 `A`{.Agda} 的元素。
<!--ja-->
**系** (`clash`{.Agda}) `ne : j ≡ k → ⊥₀`{.Agda} が二つのタグの番号の等しさを反証しているとする。このときパス `p : mkTag j x ≡ mkTag k y`{.Agda} から、レベル `ℓ-suc ℓ`{.Agda} の任意の型 `A`{.Agda} の元が得られる。これは `S`{.Agda} 上の項が属するレベルである。実際、`mkTag-inj p .fst`{.Agda} はパス `j ≡ k`{.Agda} であり、`ne`{.Agda} がそれを `⊥₀`{.Agda} の元に変え、`⊥₀-rec`{.Agda} がその元を消去して `A`{.Agda} の元を与える。
<!--/-->

```agda
clash : ∀ {j k x y} {A : Type (ℓ-suc ℓ)} → (j ≡ k → ⊥₀) → mkTag j x ≡ mkTag k y → A
clash ne p = ⊥₀-rec (ne (mkTag-inj p .fst))
```

<!--en-->
## Coding terms

A term of `Term S n`{.Agda} is a constant `con x`{.Agda}, whose name `x`{.Agda} is already an element of `S`{.Agda}, or a variable `var i`{.Agda} with a position `i : Fin n`{.Agda}. The constant needs no further coding, and the position is coded by the [numeral]{.term-ref #numeral} of its number.

**Definition** (`⌜_⌝ᵗ`{.Agda}) For a context `n`{.Agda}, define the code `⌜ t ⌝ᵗ : S`{.Agda} of a term `t : Term S n`{.Agda} by its two constructors. The term `con x`{.Agda} has tag number `0`{.Agda} and payload `x`{.Agda}, and `var i`{.Agda} has tag number `1`{.Agda} and payload `encℕ (toℕ i)`{.Agda}.
<!--zh-->
## 词项的编码

`Term S n`{.Agda} 中的词项要么是常元 `con x`{.Agda}，其名字 `x`{.Agda} 本身已是 `S`{.Agda} 的元素；要么是变元 `var i`{.Agda}，带有位置 `i : Fin n`{.Agda}。常元无须再编码，位置则用其编号的[数码]{.term-ref #numeral}编码。

**定义** (`⌜_⌝ᵗ`{.Agda}) 给定语境 `n`{.Agda}，按两个构造子定义词项 `t : Term S n`{.Agda} 的码 `⌜ t ⌝ᵗ : S`{.Agda}。词项 `con x`{.Agda} 的标签编号为 `0`{.Agda}、载荷为 `x`{.Agda}；`var i`{.Agda} 的标签编号为 `1`{.Agda}、载荷为 `encℕ (toℕ i)`{.Agda}。
<!--ja-->
## 項の符号化

`Term S n`{.Agda} の項は、名前 `x`{.Agda} がすでに `S`{.Agda} の元である定数 `con x`{.Agda} か、位置 `i : Fin n`{.Agda} をもつ変数 `var i`{.Agda} である。定数はこれ以上符号化する必要がなく、位置はその番号の[数項]{.term-ref #numeral}で符号化する。

**定義** (`⌜_⌝ᵗ`{.Agda}) 文脈 `n`{.Agda} に対し、項 `t : Term S n`{.Agda} の符号 `⌜ t ⌝ᵗ : S`{.Agda} を二つの構成子によって定める。項 `con x`{.Agda} はタグの番号 `0`{.Agda} とペイロード `x`{.Agda} を、`var i`{.Agda} はタグの番号 `1`{.Agda} とペイロード `encℕ (toℕ i)`{.Agda} をもつ。
<!--/-->

```agda
⌜_⌝ᵗ : ∀ {n} → Term S n → S
⌜ con x ⌝ᵗ = mkTag 0 x
⌜ var i ⌝ᵗ = mkTag 1 (encℕ (toℕ i))
```

<!--en-->
**Lemma** (`⌜⌝ᵗ-inj`{.Agda}) For a context `n`{.Agda}, two terms `t`{.Agda} and `u`{.Agda} of `Term S n`{.Agda} with `⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda} are equal.

**Proof** Let a path `p : ⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda} be given, and split on both terms, giving four cases. If they are constants `con x`{.Agda} and `con y`{.Agda}, the payload component `mkTag-inj p .snd`{.Agda} is a path `x ≡ y`{.Agda}, and `cong con`{.Agda} turns it into the goal `con x ≡ con y`{.Agda}. If one is a constant and the other a variable, the tag numbers `0`{.Agda} and `1`{.Agda} would be equal. `znots`{.Agda} or `snotz`{.Agda} refutes this, and `clash`{.Agda} closes the goal. If they are variables `var i`{.Agda} and `var j`{.Agda}, the payloads give `encℕ (toℕ i) ≡ encℕ (toℕ j)`{.Agda}. Then `encℕ-inj`{.Agda} reduces it to `toℕ i ≡ toℕ j`{.Agda}, `inj-toℕ`{.Agda} to `i ≡ j`{.Agda}, and `cong var`{.Agda} gives `var i ≡ var j`{.Agda}. Thus the code determines the term in every case.
<!--zh-->
**引理** (`⌜⌝ᵗ-inj`{.Agda}) 给定语境 `n`{.Agda}，若 `Term S n`{.Agda} 中的词项 `t`{.Agda} 与 `u`{.Agda} 满足 `⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda}，则二者相等。

**证明** 给定路径 `p : ⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda}，对两个词项分情形，共四种情形。若二者是常元 `con x`{.Agda} 与 `con y`{.Agda}，载荷分量 `mkTag-inj p .snd`{.Agda} 就是路径 `x ≡ y`{.Agda}，`cong con`{.Agda} 把它变为目标 `con x ≡ con y`{.Agda}。若一个是常元、另一个是变元，标签编号 `0`{.Agda} 与 `1`{.Agda} 就会相等；`znots`{.Agda} 或 `snotz`{.Agda} 反驳这一点，`clash`{.Agda} 随即完成目标。若二者是变元 `var i`{.Agda} 与 `var j`{.Agda}，载荷给出 `encℕ (toℕ i) ≡ encℕ (toℕ j)`{.Agda}；`encℕ-inj`{.Agda} 把它化为 `toℕ i ≡ toℕ j`{.Agda}，`inj-toℕ`{.Agda} 再化为 `i ≡ j`{.Agda}，`cong var`{.Agda} 给出 `var i ≡ var j`{.Agda}。因此，在每种情形下码都决定词项。
<!--ja-->
**補題** (`⌜⌝ᵗ-inj`{.Agda}) 文脈 `n`{.Agda} に対し、`Term S n`{.Agda} の項 `t`{.Agda} と `u`{.Agda} が `⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda} を満たせば、両者は等しい。

**証明** パス `p : ⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ`{.Agda} が与えられたとし、二つの項について場合分けする。場合は四つある。両者が定数 `con x`{.Agda} と `con y`{.Agda} ならば、ペイロードの成分 `mkTag-inj p .snd`{.Agda} がパス `x ≡ y`{.Agda} であり、`cong con`{.Agda} がこれをゴール `con x ≡ con y`{.Agda} に変える。一方が定数で他方が変数ならば、タグの番号 `0`{.Agda} と `1`{.Agda} が等しくなってしまう。`znots`{.Agda} または `snotz`{.Agda} がこれを反証し、`clash`{.Agda} がゴールを閉じる。両者が変数 `var i`{.Agda} と `var j`{.Agda} ならば、ペイロードから `encℕ (toℕ i) ≡ encℕ (toℕ j)`{.Agda} が得られる。`encℕ-inj`{.Agda} がこれを `toℕ i ≡ toℕ j`{.Agda} に、`inj-toℕ`{.Agda} がさらに `i ≡ j`{.Agda} に変え、`cong var`{.Agda} が `var i ≡ var j`{.Agda} を与える。したがって、どの場合も符号から項が定まる。
<!--/-->

```agda
⌜⌝ᵗ-inj : ∀ {n} (t u : Term S n) → ⌜ t ⌝ᵗ ≡ ⌜ u ⌝ᵗ → t ≡ u
⌜⌝ᵗ-inj (con x) (con y) p = cong con (mkTag-inj p .snd)
⌜⌝ᵗ-inj (con x) (var j) p = clash znots p
⌜⌝ᵗ-inj (var i) (con y) p = clash snotz p
⌜⌝ᵗ-inj (var i) (var j) p = cong var (inj-toℕ (encℕ-inj (mkTag-inj p .snd)))
```

<!--en-->
## Coding formulas

A formula has at most two immediate parts: two terms, two subformulas, one subformula, or a term and a subformula. Its payload is the code of its single part, or the combination by `pr`{.Agda} of the codes of its two parts. The table lists the tag number and payload of each constructor.

| formula | tag number | payload |
|---|---|---|
| `t ∈̇ u`{.Agda} | `0`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `t ≐ u`{.Agda} | `1`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `φ ∧̇ ψ`{.Agda} | `2`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ∨̇ ψ`{.Agda} | `3`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ⇒̇ ψ`{.Agda} | `4`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `⊥̇`{.Agda} | `5`{.Agda} | `encℕ 0`{.Agda} |
| `∃̇ φ`{.Agda} | `6`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇ φ`{.Agda} | `7`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇∈ t φ`{.Agda} | `8`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
| `∃̇∈ t φ`{.Agda} | `9`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
: The tag number and payload of each formula constructor

**Definition** (`⌜_⌝`{.Agda}) For a context `n`{.Agda}, define the code `⌜ φ ⌝ : S`{.Agda} of a formula `φ : Formula S n`{.Agda} by recursion on `φ`{.Agda}, following the table. The atomic formulas have tag numbers `0`{.Agda} and `1`{.Agda}, and their payload combines the codes of their two terms.
<!--zh-->
## 公式的编码

公式至多有两个直接组成部分：两个词项、两条子公式、一条子公式，或一个词项加一条子公式。公式的载荷是其唯一组成部分的码，或是用 `pr`{.Agda} 合成的两个组成部分的码。下表列出每个构造子的标签编号与载荷。

| 公式 | 标签编号 | 载荷 |
|---|---|---|
| `t ∈̇ u`{.Agda} | `0`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `t ≐ u`{.Agda} | `1`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `φ ∧̇ ψ`{.Agda} | `2`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ∨̇ ψ`{.Agda} | `3`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ⇒̇ ψ`{.Agda} | `4`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `⊥̇`{.Agda} | `5`{.Agda} | `encℕ 0`{.Agda} |
| `∃̇ φ`{.Agda} | `6`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇ φ`{.Agda} | `7`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇∈ t φ`{.Agda} | `8`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
| `∃̇∈ t φ`{.Agda} | `9`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
: 每个公式构造子的标签编号与载荷

**定义** (`⌜_⌝`{.Agda}) 给定语境 `n`{.Agda}，按上表对 `φ`{.Agda} 递归，定义公式 `φ : Formula S n`{.Agda} 的码 `⌜ φ ⌝ : S`{.Agda}。原子公式的标签编号为 `0`{.Agda} 与 `1`{.Agda}，载荷由两个词项的码合成。
<!--ja-->
## 論理式の符号化

論理式の直下の部分は高々二つで、二つの項、二つの部分論理式、一つの部分論理式、または項と部分論理式である。ペイロードは、ただ一つの部分の符号か、二つの部分の符号を `pr`{.Agda} でまとめたものである。各構成子のタグの番号とペイロードを表に示す。

| 論理式 | タグの番号 | ペイロード |
|---|---|---|
| `t ∈̇ u`{.Agda} | `0`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `t ≐ u`{.Agda} | `1`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ`{.Agda} |
| `φ ∧̇ ψ`{.Agda} | `2`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ∨̇ ψ`{.Agda} | `3`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `φ ⇒̇ ψ`{.Agda} | `4`{.Agda} | `pr ⌜ φ ⌝ ⌜ ψ ⌝`{.Agda} |
| `⊥̇`{.Agda} | `5`{.Agda} | `encℕ 0`{.Agda} |
| `∃̇ φ`{.Agda} | `6`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇ φ`{.Agda} | `7`{.Agda} | `⌜ φ ⌝`{.Agda} |
| `∀̇∈ t φ`{.Agda} | `8`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
| `∃̇∈ t φ`{.Agda} | `9`{.Agda} | `pr ⌜ t ⌝ᵗ ⌜ φ ⌝`{.Agda} |
: 論理式の各構成子のタグの番号とペイロード

**定義** (`⌜_⌝`{.Agda}) 文脈 `n`{.Agda} に対し、論理式 `φ : Formula S n`{.Agda} の符号 `⌜ φ ⌝ : S`{.Agda} を、表に従って `φ`{.Agda} に関する再帰で定める。原子論理式のタグの番号は `0`{.Agda} と `1`{.Agda} で、ペイロードは二つの項の符号をまとめたものである。
<!--/-->

```agda
⌜_⌝ : ∀ {n} → Formula S n → S
⌜ t ∈̇ u ⌝   = mkTag 0  (pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ)
⌜ t ≐ u ⌝   = mkTag 1  (pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ)
```

<!--en-->
The connectives have tag numbers `2`{.Agda} to `4`{.Agda}, and their payloads contain the codes of their subformulas. The recursion of `⌜_⌝`{.Agda} thus enters the payload, so a code contains the codes of all parts of its formula, nested. Falsity has no parts, and its tag alone identifies it. Its payload `encℕ 0`{.Agda} is a placeholder that keeps every code in the form of a tagged pair.
<!--zh-->
联结词的标签编号为 `2`{.Agda} 到 `4`{.Agda}，载荷含有子公式的码。于是 `⌜_⌝`{.Agda} 的递归进入载荷，一个码层层嵌套着其公式所有部分的码。「假」没有组成部分，仅凭标签就能识别。它的载荷 `encℕ 0`{.Agda} 只是占位，使每个码都保持带标签的对的形式。
<!--ja-->
結合子のタグの番号は `2`{.Agda} から `4`{.Agda} で、そのペイロードは部分論理式の符号を含む。こうして `⌜_⌝`{.Agda} の再帰はペイロードの中に入り、符号には論理式のすべての部分の符号が入れ子になって含まれる。偽には部分がなく、タグだけで識別できる。そのペイロード `encℕ 0`{.Agda} は、すべての符号をタグ付き対の形に保つための仮の値である。
<!--/-->

```agda
⌜ φ ∧̇ ψ ⌝   = mkTag 2  (pr ⌜ φ ⌝ ⌜ ψ ⌝)
⌜ φ ∨̇ ψ ⌝   = mkTag 3  (pr ⌜ φ ⌝ ⌜ ψ ⌝)
⌜ φ ⇒̇ ψ ⌝   = mkTag 4  (pr ⌜ φ ⌝ ⌜ ψ ⌝)
⌜ ⊥̇ ⌝       = mkTag 5 (encℕ 0)
```

<!--en-->
The quantifiers have tag numbers `6`{.Agda} to `9`{.Agda}. An unbounded quantifier has one part, so its payload is the code of its body alone. A bounded quantifier also has its bounding term, coded in context `n`{.Agda}, while its body lies in `Formula S (suc n)`{.Agda}. The recursion therefore changes the context, which is why `⌜_⌝`{.Agda} is defined for all contexts at once.
<!--zh-->
量词的标签编号为 `6`{.Agda} 到 `9`{.Agda}。无界量词只有一个组成部分，所以载荷就是公式体的码。有界量词还有界定词项，它在语境 `n`{.Agda} 中编码，而公式体属于 `Formula S (suc n)`{.Agda}。因此递归会改变语境，这正是 `⌜_⌝`{.Agda} 要对所有语境同时定义的原因。
<!--ja-->
量化子のタグの番号は `6`{.Agda} から `9`{.Agda} である。無界量化子は部分を一つしかもたないので、ペイロードは本体の符号そのものである。有界量化子は範囲を限る項ももち、その項は文脈 `n`{.Agda} で符号化されるが、本体は `Formula S (suc n)`{.Agda} に属する。このように再帰は文脈を変えるので、`⌜_⌝`{.Agda} はすべての文脈に対して一度に定義される。
<!--/-->

```agda
⌜ ∃̇ φ ⌝     = mkTag 6 ⌜ φ ⌝
⌜ ∀̇ φ ⌝     = mkTag 7 ⌜ φ ⌝
⌜ ∀̇∈ t φ ⌝  = mkTag 8 (pr ⌜ t ⌝ᵗ ⌜ φ ⌝)
⌜ ∃̇∈ t φ ⌝  = mkTag 9 (pr ⌜ t ⌝ᵗ ⌜ φ ⌝)
```

<!--en-->
## Codes determine formulas

Do equal codes come only from equal formulas? Splitting on both formulas would give a hundred cases. In ninety of them the outermost constructors differ, and each would need its own refutation of an equality between two distinct numbers. We instead recurse on one formula and read the other through its code. We first compute the tag number and payload of a formula, then describe the formulas that carry each tag, and finally prove the theorem.

**Construction** (`tagOf`{.Agda} `payOf`{.Agda}) For a context `n`{.Agda} and a formula `φ : Formula S n`{.Agda}, define the tag number and the payload of `φ`{.Agda}.

- `tagOf`{.Agda} returns the tag number of `φ`{.Agda}, the number that the corresponding clause of `⌜_⌝`{.Agda} passes to `mkTag`{.Agda}.
- `payOf`{.Agda} returns the payload of `φ`{.Agda}, the element that the same clause passes as the second argument.
<!--zh-->
## 码决定公式

相等的码是否只来自相等的公式？若对两条公式同时分情形，会有一百种情形。其中九十种的最外层构造子不同，每一种都需要单独反驳两个不同的数相等。我们改为只对一条公式递归，另一条则通过它的码来读。我们先求出公式的标签编号与载荷，再描述带有各个标签的公式，最后证明定理。

**构造** (`tagOf`{.Agda} `payOf`{.Agda}) 给定语境 `n`{.Agda} 和公式 `φ : Formula S n`{.Agda}，定义 `φ`{.Agda} 的标签编号与载荷。

- `tagOf`{.Agda} 返回 `φ`{.Agda} 的标签编号，即 `⌜_⌝`{.Agda} 的相应子句传给 `mkTag`{.Agda} 的数。
- `payOf`{.Agda} 返回 `φ`{.Agda} 的载荷，即同一子句作为第二个参数传给 `mkTag`{.Agda} 的元素。
<!--ja-->
## 符号は論理式を定める

等しい符号は等しい論理式からしか生じないだろうか。二つの論理式の両方で場合分けすると、場合は百通りになる。そのうち九十通りでは最も外側の構成子が異なり、それぞれ異なる二つの数の等しさを個別に反証しなければならない。そこで一方の論理式だけについて再帰し、もう一方はその符号を通して読む。まず論理式のタグの番号とペイロードを求め、次に各タグをもつ論理式の形を記述し、最後に定理を証明する。

**構成** (`tagOf`{.Agda} `payOf`{.Agda}) 文脈 `n`{.Agda} と論理式 `φ : Formula S n`{.Agda} に対し、`φ`{.Agda} のタグの番号とペイロードを定める。

- `tagOf`{.Agda} は `φ`{.Agda} のタグの番号、すなわち `⌜_⌝`{.Agda} の対応する節が `mkTag`{.Agda} に渡す数を返す。
- `payOf`{.Agda} は `φ`{.Agda} のペイロード、すなわち同じ節が二つ目の引数として `mkTag`{.Agda} に渡す元を返す。
<!--/-->

```agda
tagOf : ∀ {n} → Formula S n → ℕ
tagOf (t ∈̇ u)  = 0
tagOf (t ≐ u)  = 1
tagOf (a ∧̇ b)  = 2
tagOf (a ∨̇ b)  = 3
```

<!--en-->
Each clause of `tagOf`{.Agda} copies a number from the table, so the numbering by `tagOf`{.Agda} agrees with the numbering by `⌜_⌝`{.Agda}. No two constructors share a number, so the number identifies the constructor.
<!--zh-->
`tagOf`{.Agda} 的每条子句都照抄表中的一个数，所以 `tagOf`{.Agda} 的编号与 `⌜_⌝`{.Agda} 的编号一致。不同的构造子编号不同，因此编号确定构造子。
<!--ja-->
`tagOf`{.Agda} の各節は表の数をそのまま書き写すので、`tagOf`{.Agda} の番号付けは `⌜_⌝`{.Agda} の番号付けと一致する。異なる構成子は異なる番号をもつので、番号から構成子が定まる。
<!--/-->

```agda
tagOf (a ⇒̇ b)  = 4
tagOf ⊥̇        = 5
tagOf (∃̇ a)    = 6
tagOf (∀̇ a)    = 7
tagOf (∀̇∈ t a) = 8
```

<!--en-->
The bounded existential receives `9`{.Agda}. Neither function takes a code apart: both compute from the formula itself the two components that `⌜_⌝`{.Agda} combines. The clauses of `payOf`{.Agda} likewise copy the payloads from the table, starting with the atomic formulas and conjunction.
<!--zh-->
有界存在量词得到 `9`{.Agda}。这两个函数都不拆解码，而是从公式本身算出 `⌜_⌝`{.Agda} 所合成的两个分量。`payOf`{.Agda} 的子句同样照抄表中的载荷，先是原子公式与合取。
<!--ja-->
有界存在量化子には `9`{.Agda} が割り当てられる。どちらの関数も符号を分解するのではなく、`⌜_⌝`{.Agda} が組み合わせる二つの成分を論理式そのものから計算する。`payOf`{.Agda} の節も同様に表のペイロードを書き写し、まず原子論理式と論理積を扱う。
<!--/-->

```agda
tagOf (∃̇∈ t a) = 9

payOf : ∀ {n} → Formula S n → S
payOf (t ∈̇ u)  = pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ
payOf (t ≐ u)  = pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ
payOf (a ∧̇ b)  = pr ⌜ a ⌝ ⌜ b ⌝
```

<!--en-->
For falsity, `payOf`{.Agda} must return the same placeholder `encℕ 0`{.Agda} as `⌜_⌝`{.Agda}; with any other element, the equation proved next would fail. The unbounded quantifiers return the code of their body.
<!--zh-->
对「假」，`payOf`{.Agda} 必须返回与 `⌜_⌝`{.Agda} 相同的占位元素 `encℕ 0`{.Agda}；换成别的元素，下面要证明的等式就不成立。无界量词返回公式体的码。
<!--ja-->
偽に対して `payOf`{.Agda} は `⌜_⌝`{.Agda} と同じ仮の値 `encℕ 0`{.Agda} を返さなければならない。別の元にすると、次に証明する等式が成り立たなくなる。無界量化子は本体の符号を返す。
<!--/-->

```agda
payOf (a ∨̇ b)  = pr ⌜ a ⌝ ⌜ b ⌝
payOf (a ⇒̇ b)  = pr ⌜ a ⌝ ⌜ b ⌝
payOf ⊥̇        = encℕ 0
payOf (∃̇ a)    = ⌜ a ⌝
payOf (∀̇ a)    = ⌜ a ⌝
```

<!--en-->
The bounded quantifiers complete `payOf`{.Agda}: each pairs the code of its bound with the code of its body.
<!--zh-->
有界量词补完 `payOf`{.Agda}：每个都把界限的码与公式体的码配成对。
<!--ja-->
有界量化子で `payOf`{.Agda} が完成する。どちらも限界の符号と本体の符号を対にする。
<!--/-->

```agda
payOf (∀̇∈ t a) = pr ⌜ t ⌝ᵗ ⌜ a ⌝
payOf (∃̇∈ t a) = pr ⌜ t ⌝ᵗ ⌜ a ⌝
```

<!--en-->
For a formula built by a known constructor, the code computes to a tagged pair. For a formula `φ`{.Agda} that has not been split, `⌜ φ ⌝`{.Agda} does not compute. Can we still see its tag and payload?

**Lemma** (`shape`{.Agda}) Every formula `φ`{.Agda} satisfies `⌜ φ ⌝ ≡ mkTag (tagOf φ) (payOf φ)`{.Agda}.
<!--zh-->
对构造子已知的公式，它的码会算出一个带标签的对。对尚未分情形的公式 `φ`{.Agda}，`⌜ φ ⌝`{.Agda} 不会计算。那么还能看出它的标签与载荷吗？

**引理** (`shape`{.Agda}) 每条公式 `φ`{.Agda} 都满足 `⌜ φ ⌝ ≡ mkTag (tagOf φ) (payOf φ)`{.Agda}。
<!--ja-->
構成子が分かっている論理式に対しては、その符号はタグ付き対に計算される。場合分けしていない論理式 `φ`{.Agda} に対しては、`⌜ φ ⌝`{.Agda} の計算は進まない。それでもタグとペイロードを見て取れるだろうか。

**補題** (`shape`{.Agda}) すべての論理式 `φ`{.Agda} は `⌜ φ ⌝ ≡ mkTag (tagOf φ) (payOf φ)`{.Agda} を満たす。
<!--/-->

```agda
shape : ∀ {n} (φ : Formula S n) → ⌜ φ ⌝ ≡ mkTag (tagOf φ) (payOf φ)
```

<!--en-->
**Proof** Split on `φ`{.Agda}. In each case both sides compute to the same tagged pair, so the path is `refl`{.Agda}. For `t ∈̇ u`{.Agda}, for instance, both sides are `mkTag 0 (pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ)`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 分情形。每种情形下两边都算出同一个带标签的对，所以路径是 `refl`{.Agda}。例如对 `t ∈̇ u`{.Agda}，两边都是 `mkTag 0 (pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ)`{.Agda}。
<!--ja-->
**証明** `φ`{.Agda} について場合分けする。どの場合も両辺が同じタグ付き対に計算されるので、パスは `refl`{.Agda} である。たとえば `t ∈̇ u`{.Agda} では、両辺とも `mkTag 0 (pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ)`{.Agda} である。
<!--/-->

```agda
shape (t ∈̇ u)  = refl
shape (t ≐ u)  = refl
shape (a ∧̇ b)  = refl
shape (a ∨̇ b)  = refl
shape (a ⇒̇ b)  = refl
```

<!--en-->
For `⊥̇`{.Agda} both sides are `mkTag 5 (encℕ 0)`{.Agda}; here the placeholder of `payOf`{.Agda} matters. The quantifier cases hold by definition as well.
<!--zh-->
对 `⊥̇`{.Agda}，两边都是 `mkTag 5 (encℕ 0)`{.Agda}；`payOf`{.Agda} 的占位元素在这里起作用。各量词情形同样按定义成立。
<!--ja-->
`⊥̇`{.Agda} では両辺とも `mkTag 5 (encℕ 0)`{.Agda} であり、ここで `payOf`{.Agda} の仮の値が効いてくる。量化子の場合も同じく定義から成り立つ。
<!--/-->

```agda
shape ⊥̇        = refl
shape (∃̇ a)    = refl
shape (∀̇ a)    = refl
shape (∀̇∈ t a) = refl
shape (∃̇∈ t a) = refl
```

<!--en-->
Thus `shape`{.Agda} exposes the tagged pair inside every code. Composed with `shape`{.Agda}, a path between two codes becomes a path between tagged pairs, which `mkTag-inj`{.Agda} splits without a case split on either formula.

A path between the tag numbers does not by itself present `ψ`{.Agda} with the constructor of `φ`{.Agda}. For that, we describe for each tag the formulas that carry it.

**Definition** (`Match`{.Agda}) For a number `k`{.Agda} and a formula `φ : Formula S n`{.Agda}, the type `Match k φ`{.Agda} consists of parts suited to the constructor with tag number `k`{.Agda}, together with a path from `φ`{.Agda} to that constructor applied to them. For tag number `0`{.Agda} the parts are two terms `t`{.Agda} and `u`{.Agda}, and the path is `φ ≡ (t ∈̇ u)`{.Agda}.
<!--zh-->
因此 `shape`{.Agda} 揭示了每个码内部的带标签的对。与 `shape`{.Agda} 复合后，两个码之间的路径就成为两个带标签的对之间的路径，`mkTag-inj`{.Agda} 无须对任何一条公式分情形就能把它拆开。

但标签编号之间的路径本身并不能以 `φ`{.Agda} 的构造子呈现 `ψ`{.Agda}。为此，我们对每个标签描述带有该标签的公式。

**定义** (`Match`{.Agda}) 给定数 `k`{.Agda} 和公式 `φ : Formula S n`{.Agda}，类型 `Match k φ`{.Agda} 由适合标签编号为 `k`{.Agda} 的构造子的各个组成部分，以及从 `φ`{.Agda} 到该构造子作用于这些部分所得结果的一条路径组成。对标签编号 `0`{.Agda}，组成部分是两个词项 `t`{.Agda} 与 `u`{.Agda}，路径是 `φ ≡ (t ∈̇ u)`{.Agda}。
<!--ja-->
こうして `shape`{.Agda} は、どの符号の中にもタグ付き対があることを示す。`shape`{.Agda} と合成すると、二つの符号の間のパスは二つのタグ付き対の間のパスになり、`mkTag-inj`{.Agda} はどちらの論理式も場合分けせずにそれを分解できる。

しかしタグの番号の間のパスだけでは、`ψ`{.Agda} を `φ`{.Agda} の構成子で表すことはできない。そのために、各タグについて、そのタグをもつ論理式の形を記述する。

**定義** (`Match`{.Agda}) 数 `k`{.Agda} と論理式 `φ : Formula S n`{.Agda} に対し、型 `Match k φ`{.Agda} は、タグの番号 `k`{.Agda} の構成子に合う部分と、`φ`{.Agda} からそれらの部分に構成子を適用したものへのパスからなる。タグの番号 `0`{.Agda} では、部分は二つの項 `t`{.Agda} と `u`{.Agda} で、パスは `φ ≡ (t ∈̇ u)`{.Agda} である。
<!--/-->

```agda
Match : ∀ {n} → ℕ → Formula S n → Type (ℓ-suc ℓ)
Match {n} 0  φ = Σ[ t ∶ Term S n ] (Σ[ u ∶ Term S n ] (φ ≡ (t ∈̇ u)))
```

<!--en-->
Tag numbers `1`{.Agda} to `4`{.Agda} follow the same pattern for equality and the three connectives, whose parts are two formulas of the same context. Falsity has no parts, so `Match 5 φ`{.Agda} is just the path `φ ≡ ⊥̇`{.Agda}, with no dependent pair at all.
<!--zh-->
标签编号 `1`{.Agda} 到 `4`{.Agda} 对相等与三个联结词重复同一模式；联结词的组成部分是同一语境中的两条公式。「假」没有组成部分，所以 `Match 5 φ`{.Agda} 就是路径 `φ ≡ ⊥̇`{.Agda}，其中没有任何依值对。
<!--ja-->
タグの番号 `1`{.Agda} から `4`{.Agda} では、等号と三つの結合子について同じ形が繰り返される。結合子の部分は同じ文脈の二つの論理式である。偽には部分がないので、`Match 5 φ`{.Agda} はパス `φ ≡ ⊥̇`{.Agda} そのものであり、依存対をまったく含まない。
<!--/-->

```agda
Match {n} 1  φ = Σ[ t ∶ Term S n ] (Σ[ u ∶ Term S n ] (φ ≡ (t ≐ u)))
Match {n} 2  φ = Σ[ a ∶ Formula S n ] (Σ[ b ∶ Formula S n ] (φ ≡ (a ∧̇ b)))
Match {n} 3  φ = Σ[ a ∶ Formula S n ] (Σ[ b ∶ Formula S n ] (φ ≡ (a ∨̇ b)))
Match {n} 4  φ = Σ[ a ∶ Formula S n ] (Σ[ b ∶ Formula S n ] (φ ≡ (a ⇒̇ b)))
Match     5 φ = φ ≡ ⊥̇
```

<!--en-->
For the quantifiers the body lies in `Formula S (suc n)`{.Agda}. Tag numbers `6`{.Agda} and `7`{.Agda} have the body as their one part, and tag numbers `8`{.Agda} and `9`{.Agda} add the bounding term in `Term S n`{.Agda}. No formula has any other tag, so for every other number `k`{.Agda}, `Match k φ`{.Agda} is the empty type `⊥*`{.Agda} at the level of formulas.
<!--zh-->
对量词，公式体属于 `Formula S (suc n)`{.Agda}。标签编号 `6`{.Agda} 与 `7`{.Agda} 的唯一组成部分是公式体，标签编号 `8`{.Agda} 与 `9`{.Agda} 还有 `Term S n`{.Agda} 中的界定词项。没有公式带其他标签，所以对其余的数 `k`{.Agda}，`Match k φ`{.Agda} 是公式所在等级上的空类型 `⊥*`{.Agda}。
<!--ja-->
量化子では本体が `Formula S (suc n)`{.Agda} に属する。タグの番号 `6`{.Agda} と `7`{.Agda} では本体が唯一の部分であり、タグの番号 `8`{.Agda} と `9`{.Agda} では `Term S n`{.Agda} の範囲を限る項が加わる。それ以外のタグをもつ論理式はないので、それ以外の数 `k`{.Agda} に対して `Match k φ`{.Agda} は論理式のレベルの空型 `⊥*`{.Agda} である。
<!--/-->

```agda
Match {n} 6 φ = Σ[ a ∶ Formula S (suc n) ] (φ ≡ (∃̇ a))
Match {n} 7 φ = Σ[ a ∶ Formula S (suc n) ] (φ ≡ (∀̇ a))
Match {n} 8 φ = Σ[ t ∶ Term S n ] (Σ[ a ∶ Formula S (suc n) ] (φ ≡ ∀̇∈ t a))
Match {n} 9 φ = Σ[ t ∶ Term S n ] (Σ[ a ∶ Formula S (suc n) ] (φ ≡ ∃̇∈ t a))
Match     _  _ = ⊥*
```

<!--en-->
**Lemma** (`matches`{.Agda}) Every formula matches its own tag: `matches φ`{.Agda} is an element of `Match (tagOf φ) φ`{.Agda}.

**Proof** Split on `φ`{.Agda}. The parts are those of `φ`{.Agda} itself, and the path is `refl`{.Agda}, since the constructor applied to the parts of `φ`{.Agda} is `φ`{.Agda} by definition. For `t ∈̇ u`{.Agda} the element is `t , (u , refl)`{.Agda}.
<!--zh-->
**引理** (`matches`{.Agda}) 每条公式都与自身的标签匹配：`matches φ`{.Agda} 是 `Match (tagOf φ) φ`{.Agda} 的元素。

**证明** 对 `φ`{.Agda} 分情形。组成部分取 `φ`{.Agda} 自己的部分，路径取 `refl`{.Agda}，因为构造子作用于 `φ`{.Agda} 的部分按定义就是 `φ`{.Agda}。例如对 `t ∈̇ u`{.Agda}，所给元素是 `t , (u , refl)`{.Agda}。
<!--ja-->
**補題** (`matches`{.Agda}) すべての論理式は自分のタグに適合する。すなわち `matches φ`{.Agda} は `Match (tagOf φ) φ`{.Agda} の元である。

**証明** `φ`{.Agda} について場合分けする。部分には `φ`{.Agda} 自身の部分を取り、パスは `refl`{.Agda} とする。`φ`{.Agda} の部分に構成子を適用したものは、定義により `φ`{.Agda} そのものだからである。たとえば `t ∈̇ u`{.Agda} に対する元は `t , (u , refl)`{.Agda} である。
<!--/-->

```agda
matches : ∀ {n} (φ : Formula S n) → Match (tagOf φ) φ
matches (t ∈̇ u)  = t , (u , refl)
matches (t ≐ u)  = t , (u , refl)
matches (a ∧̇ b)  = a , (b , refl)
matches (a ∨̇ b)  = a , (b , refl)
```

<!--en-->
Falsity contributes only `refl`{.Agda}, and an unbounded quantifier its body with `refl`{.Agda}.
<!--zh-->
「假」只给出 `refl`{.Agda}；无界量词给出公式体与 `refl`{.Agda}。
<!--ja-->
偽は `refl`{.Agda} だけを与え、無界量化子は本体と `refl`{.Agda} を与える。
<!--/-->

```agda
matches (a ⇒̇ b)  = a , (b , refl)
matches ⊥̇        = refl
matches (∃̇ a)    = a , refl
matches (∀̇ a)    = a , refl
```

<!--en-->
A bounded quantifier contributes its term and its body with `refl`{.Agda}.
<!--zh-->
有界量词给出界定词项、公式体与 `refl`{.Agda}。
<!--ja-->
有界量化子は範囲を限る項と本体と `refl`{.Agda} を与える。
<!--/-->

```agda
matches (∀̇∈ t a) = t , (a , refl)
matches (∃̇∈ t a) = t , (a , refl)
```

<!--en-->
Every formula now matches its own tag. If the tags of `φ`{.Agda} and `ψ`{.Agda} were known to be equal, the match of `ψ`{.Agda} at its own tag would become a match at the tag of `φ`{.Agda}. It would then present `ψ`{.Agda} with the constructor of `φ`{.Agda}.

**Theorem** (`⌜⌝-inj`{.Agda}) For a context `n`{.Agda}, two formulas `φ`{.Agda} and `ψ`{.Agda} of `Formula S n`{.Agda} with `⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda} are equal.
<!--zh-->
至此每条公式都与自身的标签匹配。如果已知 `φ`{.Agda} 与 `ψ`{.Agda} 的标签相等，`ψ`{.Agda} 在自身标签上的匹配就能变为在 `φ`{.Agda} 的标签上的匹配，从而以 `φ`{.Agda} 的构造子呈现 `ψ`{.Agda}。

**定理** (`⌜⌝-inj`{.Agda}) 给定语境 `n`{.Agda}，若 `Formula S n`{.Agda} 中的公式 `φ`{.Agda} 与 `ψ`{.Agda} 满足 `⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda}，则二者相等。
<!--ja-->
これですべての論理式が自分のタグに適合する。`φ`{.Agda} と `ψ`{.Agda} のタグが等しいと分かっていれば、`ψ`{.Agda} の自分のタグでの適合は `φ`{.Agda} のタグでの適合に変わる。そうなれば、`ψ`{.Agda} を `φ`{.Agda} の構成子で表せる。

**定理** (`⌜⌝-inj`{.Agda}) 文脈 `n`{.Agda} に対し、`Formula S n`{.Agda} の論理式 `φ`{.Agda} と `ψ`{.Agda} が `⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda} を満たせば、両者は等しい。
<!--/-->

```agda
⌜⌝-inj : ∀ {n} (φ ψ : Formula S n) → ⌜ φ ⌝ ≡ ⌜ ψ ⌝ → φ ≡ ψ

private
  go : ∀ {n} (φ ψ : Formula S n) → Match (tagOf φ) ψ → payOf φ ≡ payOf ψ → φ ≡ ψ
```

<!--en-->
**Proof** We first prove an auxiliary statement `go`{.Agda} by recursion on `φ`{.Agda}. Given a match of `ψ`{.Agda} in `Match (tagOf φ) ψ`{.Agda} and a path `p : payOf φ ≡ payOf ψ`{.Agda}, it returns `φ ≡ ψ`{.Agda}. The match presents `ψ`{.Agda} with the constructor of `φ`{.Agda}, so `ψ`{.Agda} is never split. For subformulas, `go`{.Agda} calls the theorem itself, which calls `go`{.Agda} again on a smaller formula. Only the theorem is exported; `go`{.Agda} stays private.

Let `φ`{.Agda} be `t ∈̇ u`{.Agda}, and let the match be `t' , (u' , q)`{.Agda} with `q : ψ ≡ (t' ∈̇ u')`{.Agda}. The goal is `t ∈̇ u ≡ ψ`{.Agda}. The path `p ∙ cong payOf q`{.Agda} joins the payload of `φ`{.Agda} to that of `t' ∈̇ u'`{.Agda}, so it is a path `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ ≡ pr ⌜ t' ⌝ᵗ ⌜ u' ⌝ᵗ`{.Agda}. `pr-inj`{.Agda} splits it into paths between the term codes, and `⌜⌝ᵗ-inj`{.Agda} turns them into `t ≡ t'`{.Agda} and `u ≡ u'`{.Agda}. Then `cong₂ _∈̇_`{.Agda} gives `t ∈̇ u ≡ t' ∈̇ u'`{.Agda}, and composing with `sym q`{.Agda} reaches `ψ`{.Agda}.
<!--zh-->
**证明** 先对 `φ`{.Agda} 递归，证明辅助结论 `go`{.Agda}：给定 `ψ`{.Agda} 在 `Match (tagOf φ) ψ`{.Agda} 中的匹配和路径 `p : payOf φ ≡ payOf ψ`{.Agda}，它返回 `φ ≡ ψ`{.Agda}。匹配以 `φ`{.Agda} 的构造子呈现 `ψ`{.Agda}，所以从不需要对 `ψ`{.Agda} 分情形。对子公式，`go`{.Agda} 调用定理本身，而定理又对更小的公式调用 `go`{.Agda}。导出的只有定理，`go`{.Agda} 保持私有。

设 `φ`{.Agda} 为 `t ∈̇ u`{.Agda}，匹配为 `t' , (u' , q)`{.Agda}，其中 `q : ψ ≡ (t' ∈̇ u')`{.Agda}。目标是 `t ∈̇ u ≡ ψ`{.Agda}。路径 `p ∙ cong payOf q`{.Agda} 连接 `φ`{.Agda} 的载荷与 `t' ∈̇ u'`{.Agda} 的载荷，所以它是路径 `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ ≡ pr ⌜ t' ⌝ᵗ ⌜ u' ⌝ᵗ`{.Agda}。`pr-inj`{.Agda} 把它拆成词项码之间的路径，`⌜⌝ᵗ-inj`{.Agda} 再把它们变为 `t ≡ t'`{.Agda} 与 `u ≡ u'`{.Agda}。于是 `cong₂ _∈̇_`{.Agda} 给出 `t ∈̇ u ≡ t' ∈̇ u'`{.Agda}，再与 `sym q`{.Agda} 复合即到达 `ψ`{.Agda}。
<!--ja-->
**証明** まず `φ`{.Agda} に関する再帰で補助的な主張 `go`{.Agda} を証明する。`Match (tagOf φ) ψ`{.Agda} における `ψ`{.Agda} の適合とパス `p : payOf φ ≡ payOf ψ`{.Agda} が与えられると、`go`{.Agda} は `φ ≡ ψ`{.Agda} を返す。適合が `ψ`{.Agda} を `φ`{.Agda} の構成子で表すので、`ψ`{.Agda} について場合分けする必要はない。部分論理式に対して `go`{.Agda} は定理そのものを呼び、定理はより小さな論理式に対して再び `go`{.Agda} を呼ぶ。外に出すのは定理だけで、`go`{.Agda} は非公開にしておく。

`φ`{.Agda} を `t ∈̇ u`{.Agda} とし、適合を `t' , (u' , q)`{.Agda}、ただし `q : ψ ≡ (t' ∈̇ u')`{.Agda} とする。ゴールは `t ∈̇ u ≡ ψ`{.Agda} である。パス `p ∙ cong payOf q`{.Agda} は `φ`{.Agda} のペイロードと `t' ∈̇ u'`{.Agda} のペイロードを結ぶので、パス `pr ⌜ t ⌝ᵗ ⌜ u ⌝ᵗ ≡ pr ⌜ t' ⌝ᵗ ⌜ u' ⌝ᵗ`{.Agda} である。`pr-inj`{.Agda} がこれを項の符号の間のパスに分け、`⌜⌝ᵗ-inj`{.Agda} がそれらを `t ≡ t'`{.Agda} と `u ≡ u'`{.Agda} に変える。そこで `cong₂ _∈̇_`{.Agda} が `t ∈̇ u ≡ t' ∈̇ u'`{.Agda} を与え、`sym q`{.Agda} と合成すると `ψ`{.Agda} に届く。
<!--/-->

```agda
  go (t ∈̇ u) ψ (t' , (u' , q)) p =
    cong₂ _∈̇_ (⌜⌝ᵗ-inj t t' (pr-inj (p ∙ cong payOf q) .fst))
              (⌜⌝ᵗ-inj u u' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
```

<!--en-->
The equality case is the same with `_≐_`{.Agda}. Both atomic cases use the lemma for terms, `⌜⌝ᵗ-inj`{.Agda}, and make no recursive call.
<!--zh-->
相等的情形相同，只是换成 `_≐_`{.Agda}。两种原子情形都用词项的引理 `⌜⌝ᵗ-inj`{.Agda}，不作递归调用。
<!--ja-->
等号の場合は `_≐_`{.Agda} に替えて同じである。二つの原子の場合はどちらも項の補題 `⌜⌝ᵗ-inj`{.Agda} を使い、再帰呼び出しをしない。
<!--/-->

```agda
  go (t ≐ u) ψ (t' , (u' , q)) p =
    cong₂ _≐_ (⌜⌝ᵗ-inj t t' (pr-inj (p ∙ cong payOf q) .fst))
              (⌜⌝ᵗ-inj u u' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
```

<!--en-->
For a conjunction `a ∧̇ b`{.Agda} the match is `a' , (b' , q)`{.Agda} with `q : ψ ≡ (a' ∧̇ b')`{.Agda}. The argument is the same, except that the payload paths compare codes of subformulas. The theorem itself turns them into `a ≡ a'`{.Agda} and `b ≡ b'`{.Agda}, through calls on `a`{.Agda} and `b`{.Agda}, which are parts of `φ`{.Agda}.
<!--zh-->
对合取 `a ∧̇ b`{.Agda}，匹配为 `a' , (b' , q)`{.Agda}，其中 `q : ψ ≡ (a' ∧̇ b')`{.Agda}。论证相同，只是载荷路径比较的是子公式的码。定理本身把它们变为 `a ≡ a'`{.Agda} 与 `b ≡ b'`{.Agda}，所作的调用针对 `φ`{.Agda} 的部分 `a`{.Agda} 与 `b`{.Agda}。
<!--ja-->
論理積 `a ∧̇ b`{.Agda} では、適合は `a' , (b' , q)`{.Agda}、ただし `q : ψ ≡ (a' ∧̇ b')`{.Agda} である。議論は同じだが、ペイロードのパスが部分論理式の符号を比べる。それらを `a ≡ a'`{.Agda} と `b ≡ b'`{.Agda} に変えるのは定理そのものであり、その呼び出しは `φ`{.Agda} の部分 `a`{.Agda} と `b`{.Agda} に対するものである。
<!--/-->

```agda
  go (a ∧̇ b) ψ (a' , (b' , q)) p =
    cong₂ _∧̇_ (⌜⌝-inj a a' (pr-inj (p ∙ cong payOf q) .fst))
              (⌜⌝-inj b b' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
```

<!--en-->
Disjunction repeats this argument with `_∨̇_`{.Agda}.
<!--zh-->
析取以 `_∨̇_`{.Agda} 重复这一论证。
<!--ja-->
論理和は `_∨̇_`{.Agda} でこの議論を繰り返す。
<!--/-->

```agda
  go (a ∨̇ b) ψ (a' , (b' , q)) p =
    cong₂ _∨̇_ (⌜⌝-inj a a' (pr-inj (p ∙ cong payOf q) .fst))
              (⌜⌝-inj b b' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
```

<!--en-->
Implication repeats it with `_⇒̇_`{.Agda}. For falsity the match is a path `q : ψ ≡ ⊥̇`{.Agda} alone, so `sym q`{.Agda} is already the goal, and the payload path `p`{.Agda} is not used.
<!--zh-->
蕴涵以 `_⇒̇_`{.Agda} 重复这一论证。对「假」，匹配只是一条路径 `q : ψ ≡ ⊥̇`{.Agda}，所以 `sym q`{.Agda} 已是目标，载荷路径 `p`{.Agda} 用不到。
<!--ja-->
含意は `_⇒̇_`{.Agda} でこの議論を繰り返す。偽では適合はパス `q : ψ ≡ ⊥̇`{.Agda} だけなので、`sym q`{.Agda} がすでにゴールであり、ペイロードのパス `p`{.Agda} は使わない。
<!--/-->

```agda
  go (a ⇒̇ b) ψ (a' , (b' , q)) p =
    cong₂ _⇒̇_ (⌜⌝-inj a a' (pr-inj (p ∙ cong payOf q) .fst))
              (⌜⌝-inj b b' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
  go ⊥̇ ψ q p = sym q
```

<!--en-->
An unbounded quantifier has a single part, so the payload path is directly `⌜ a ⌝ ≡ ⌜ a' ⌝`{.Agda} and needs no `pr-inj`{.Agda}. The recursive call compares bodies in context `suc n`{.Agda}. A bounded quantifier `∀̇∈ t a`{.Agda} has both kinds of part: after `pr-inj`{.Agda}, the term component goes to `⌜⌝ᵗ-inj`{.Agda} and the body component to the theorem.
<!--zh-->
无界量词只有一个组成部分，所以载荷路径直接就是 `⌜ a ⌝ ≡ ⌜ a' ⌝`{.Agda}，无须 `pr-inj`{.Agda}。递归调用在语境 `suc n`{.Agda} 中比较公式体。有界量词 `∀̇∈ t a`{.Agda} 兼有两类组成部分：经 `pr-inj`{.Agda} 拆分后，词项分量交给 `⌜⌝ᵗ-inj`{.Agda}，公式体分量交给定理本身。
<!--ja-->
無界量化子は部分を一つしかもたないので、ペイロードのパスは直接 `⌜ a ⌝ ≡ ⌜ a' ⌝`{.Agda} であり、`pr-inj`{.Agda} は要らない。再帰呼び出しは文脈 `suc n`{.Agda} で本体どうしを比べる。有界量化子 `∀̇∈ t a`{.Agda} は二種類の部分を併せもつ。`pr-inj`{.Agda} で分けた後、項の成分は `⌜⌝ᵗ-inj`{.Agda} に、本体の成分は定理そのものに渡す。
<!--/-->

```agda
  go (∃̇ a) ψ (a' , q) p = cong ∃̇_ (⌜⌝-inj a a' (p ∙ cong payOf q)) ∙ sym q
  go (∀̇ a) ψ (a' , q) p = cong ∀̇_ (⌜⌝-inj a a' (p ∙ cong payOf q)) ∙ sym q
  go (∀̇∈ t a) ψ (t' , (a' , q)) p =
    cong₂ ∀̇∈ (⌜⌝ᵗ-inj t t' (pr-inj (p ∙ cong payOf q) .fst))
             (⌜⌝-inj a a' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q
```

<!--en-->
The bounded existential repeats this with `∃̇∈`{.Agda}, which completes `go`{.Agda}. It remains to prove the theorem from `go`{.Agda}. Let a path `e : ⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda} be given. Composing it with `shape`{.Agda} on both sides and applying `mkTag-inj`{.Agda} gives a pair `tp`{.Agda} of paths `tagOf φ ≡ tagOf ψ`{.Agda} and `payOf φ ≡ payOf ψ`{.Agda}. The second is the payload argument of `go`{.Agda}. For the match, `matches ψ`{.Agda} lies at the tag of `ψ`{.Agda}, and `subst`{.Agda} along `sym (tp .fst)`{.Agda} moves it to the tag of `φ`{.Agda}.
<!--zh-->
有界存在量词以 `∃̇∈`{.Agda} 重复这一论证，`go`{.Agda} 至此完成。接下来要由 `go`{.Agda} 证明定理。给定路径 `e : ⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda}，在两侧与 `shape`{.Agda} 复合，再应用 `mkTag-inj`{.Agda}，得到由路径 `tagOf φ ≡ tagOf ψ`{.Agda} 与 `payOf φ ≡ payOf ψ`{.Agda} 组成的对 `tp`{.Agda}。后一条路径就是 `go`{.Agda} 的载荷参数。至于匹配，`matches ψ`{.Agda} 位于 `ψ`{.Agda} 的标签处，`subst`{.Agda} 沿 `sym (tp .fst)`{.Agda} 把它搬到 `φ`{.Agda} 的标签处。
<!--ja-->
有界存在量化子は `∃̇∈`{.Agda} でこれを繰り返し、これで `go`{.Agda} が完成する。残るのは `go`{.Agda} から定理を導くことである。パス `e : ⌜ φ ⌝ ≡ ⌜ ψ ⌝`{.Agda} が与えられたとする。その両側に `shape`{.Agda} を合成して `mkTag-inj`{.Agda} を適用すると、パス `tagOf φ ≡ tagOf ψ`{.Agda} と `payOf φ ≡ payOf ψ`{.Agda} の組 `tp`{.Agda} が得られる。二つ目のパスが `go`{.Agda} のペイロードの引数になる。適合については、`matches ψ`{.Agda} は `ψ`{.Agda} のタグのところにあり、`subst`{.Agda} が `sym (tp .fst)`{.Agda} に沿ってそれを `φ`{.Agda} のタグへ移す。
<!--/-->

```agda
  go (∃̇∈ t a) ψ (t' , (a' , q)) p =
    cong₂ ∃̇∈ (⌜⌝ᵗ-inj t t' (pr-inj (p ∙ cong payOf q) .fst))
             (⌜⌝-inj a a' (pr-inj (p ∙ cong payOf q) .snd)) ∙ sym q

⌜⌝-inj φ ψ e = go φ ψ
  (subst (λ k → Match k ψ) (sym (tp .fst)) (matches ψ)) (tp .snd)
```

<!--en-->
The pair `tp`{.Agda} is computed from `e`{.Agda} in a `where`{.Agda} clause. The composite `sym (shape φ) ∙ e ∙ shape ψ`{.Agda} is a path between the two tagged pairs, and `mkTag-inj`{.Agda} splits it.
<!--zh-->
`tp`{.Agda} 在 `where`{.Agda} 子句中由 `e`{.Agda} 算出。复合路径 `sym (shape φ) ∙ e ∙ shape ψ`{.Agda} 连接两个带标签的对，`mkTag-inj`{.Agda} 把它拆开。
<!--ja-->
組 `tp`{.Agda} は `where`{.Agda} 節で `e`{.Agda} から計算する。合成 `sym (shape φ) ∙ e ∙ shape ψ`{.Agda} は二つのタグ付き対の間のパスであり、`mkTag-inj`{.Agda} がそれを分解する。
<!--/-->

```agda
  where
  tp = mkTag-inj (sym (shape φ) ∙ e ∙ shape ψ)
```

<!--en-->
In the figure, write $k_\varphi$ and $k_\psi$ for `tagOf φ`{.Agda} and `tagOf ψ`{.Agda}, $M$ for the family `λ k → Match k ψ`{.Agda}, and $r$ for the path `sym (tp .fst)`{.Agda}. The match `matches ψ`{.Agda} lies over $k_\psi$. The function $\operatorname{subst}\,M\,r$ moves it to the match $m$ over $k_\varphi$, the argument that `go φ ψ`{.Agda} expects.
<!--zh-->
图中的 $k_\varphi$ 与 $k_\psi$ 表示 `tagOf φ`{.Agda} 与 `tagOf ψ`{.Agda}，$M$ 表示类型族 `λ k → Match k ψ`{.Agda}，$r$ 表示路径 `sym (tp .fst)`{.Agda}。匹配 `matches ψ`{.Agda} 位于 $k_\psi$ 之上。函数 $\operatorname{subst}\,M\,r$ 把它搬到 $k_\varphi$ 之上的匹配 $m$，这正是 `go φ ψ`{.Agda} 所需的参数。
<!--ja-->
図中の $k_\varphi$ と $k_\psi$ は `tagOf φ`{.Agda} と `tagOf ψ`{.Agda} を、$M$ は型族 `λ k → Match k ψ`{.Agda} を、$r$ はパス `sym (tp .fst)`{.Agda} を表す。適合 `matches ψ`{.Agda} は $k_\psi$ の上にある。関数 $\operatorname{subst}\,M\,r$ がそれを $k_\varphi$ の上の適合 $m$ に移す。これが `go φ ψ`{.Agda} の求める引数である。
<!--/-->

<figure class="book-diagram type-comparison structural-figure" id="fig-match-transport" aria-describedby="fig-match-transport-caption">
<div class="diagram-panel type-comparison-panel">

$$M = \lambda k.\ \mathsf{Match}\ k\ \psi, \qquad r : k_\psi \equiv k_\varphi$$

<div class="transport-scene">
<div class="diagram-space transport-fiber">

$$\mathsf{matches}\ \psi : M(k_\psi)$$

</div>
<div class="transport-edge">

$$\xmapsto{\;\operatorname{subst}\,M\,r\;}$$

</div>
<div class="diagram-space transport-fiber">

$$m : M(k_\varphi)$$

</div>
<div class="transport-family" aria-hidden="true"></div>
<div></div>
<div class="transport-family" aria-hidden="true"></div>
<div class="diagram-space transport-base">

$$k_\psi : \mathbb{N}$$

</div>
<div class="path-connection">
<svg viewBox="0 0 120 54" aria-hidden="true" focusable="false">
<path class="diagram-path" d="M8 35 H112"/>
<circle class="diagram-point" cx="8" cy="35" r="3.5"/>
<circle class="diagram-point" cx="112" cy="35" r="3.5"/>
</svg>
<span class="path-connection-label">$r$</span>
</div>
<div class="diagram-space transport-base">

$$k_\varphi : \mathbb{N}$$

</div>
</div>

$$m := \operatorname{subst}\,M\,r\,(\mathsf{matches}\ \psi)$$

</div>
<figcaption id="fig-match-transport-caption">
<!--en-->
The path between the tag numbers moves the match of `ψ`{.Agda} at its own tag to the tag of `φ`{.Agda}; no two constructors are compared
<!--zh-->
标签编号之间的路径把 `ψ`{.Agda} 在自身标签上的匹配搬到 `φ`{.Agda} 的标签上；其间没有比较任何两个构造子
<!--ja-->
タグの番号の間のパスが、`ψ`{.Agda} の自分のタグでの適合を `φ`{.Agda} のタグへ移す。二つの構成子を比べることはない
<!--/-->
</figcaption>
</figure>

<!--en-->
Thus `⌜⌝-inj`{.Agda} never compares two different constructors. The proof does not ask whether the tags of `φ`{.Agda} and `ψ`{.Agda} differ: whatever they are, the path between them moves the match of `ψ`{.Agda} to the tag of `φ`{.Agda}.
<!--zh-->
因此，`⌜⌝-inj`{.Agda} 从不比较两个不同的构造子。证明也从不追问 `φ`{.Agda} 与 `ψ`{.Agda} 的标签是否不同：无论它们是什么，标签之间的路径都会把 `ψ`{.Agda} 的匹配搬到 `φ`{.Agda} 的标签上。
<!--ja-->
したがって `⌜⌝-inj`{.Agda} は異なる二つの構成子を一度も比べない。証明は `φ`{.Agda} と `ψ`{.Agda} のタグが異なるかどうかも問わない。タグが何であれ、その間のパスが `ψ`{.Agda} の適合を `φ`{.Agda} のタグへ移す。
<!--/-->

<!--en-->
## Recap

Terms and formulas whose constant names are carrier elements now have codes in the carrier `S`{.Agda}. The codes are built from an injective pairing `pr`{.Agda} and an injective [numeral]{.term-ref #numeral} map `encℕ`{.Agda}, which no structure has yet been shown to supply. A code is a tagged pair `mkTag k x`{.Agda}, which `mkTag-inj`{.Agda} takes apart, and a constant is its own payload. `⌜⌝ᵗ-inj`{.Agda} shows that distinct terms have distinct codes. For formulas, `tagOf`{.Agda} and `payOf`{.Agda} compute the two components, `shape`{.Agda} exposes them in every code, and `Match`{.Agda} with `matches`{.Agda} describes the formulas of each tag. Thus `⌜⌝-inj`{.Agda} answers the opening question: formulas of the same arity with equal codes are equal.
<!--zh-->
## 小结

常元名为载体元素的词项与公式如今都在载体 `S`{.Agda} 中有了码。这些码由单射的配对 `pr`{.Agda} 与单射的[数码]{.term-ref #numeral}映射 `encℕ`{.Agda} 构成；目前还没有证明哪个结构提供这两个操作。码是带标签的对 `mkTag k x`{.Agda}，`mkTag-inj`{.Agda} 把它拆开，而常元以自身为载荷。`⌜⌝ᵗ-inj`{.Agda} 表明不同的词项有不同的码。对公式，`tagOf`{.Agda} 与 `payOf`{.Agda} 算出码的两个分量，`shape`{.Agda} 在每个码中揭示它们，`Match`{.Agda} 与 `matches`{.Agda} 描述带有各个标签的公式。因此 `⌜⌝-inj`{.Agda} 回答了开头的问题：元数相同的公式若码相等，则公式相等。
<!--ja-->
## まとめ

定数名が台の元である項と論理式は、台 `S`{.Agda} の中に符号をもつようになった。符号は単射な対の操作 `pr`{.Agda} と単射な[数項]{.term-ref #numeral}の写像 `encℕ`{.Agda} から作られる。どの構造がこの二つの操作を与えるかは、まだ示していない。符号はタグ付き対 `mkTag k x`{.Agda} であり、`mkTag-inj`{.Agda} がそれを分解する。定数はそれ自身がペイロードである。`⌜⌝ᵗ-inj`{.Agda} は異なる項が異なる符号をもつことを示す。論理式については、`tagOf`{.Agda} と `payOf`{.Agda} が二つの成分を計算し、`shape`{.Agda} がどの符号の中にもそれらを示し、`Match`{.Agda} と `matches`{.Agda} が各タグをもつ論理式を記述する。こうして `⌜⌝-inj`{.Agda} が冒頭の問いに答える。アリティが同じ論理式は、符号が等しければ等しい。
<!--/-->
