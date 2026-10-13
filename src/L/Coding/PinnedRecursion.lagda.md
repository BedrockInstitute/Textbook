```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recursion pinned to a subcode-closed index set
<!--zh-->
# 固定在对子码封闭的索引集上的递归
<!--ja-->
# 部分符号で閉じた添字集合に固定された再帰
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
A satisfaction table is described, not constructed: the formula `tableAt`{.Agda} lists what a set of key-value pairs must satisfy. Two questions follow. Does the description determine the table, so that every set meeting it records the recursively defined set `Sat`{.Agda} at each of its keys? And does a table built by the recursion meet the description? This chapter proves, over an index set closed under subcodes, that a table satisfying the specification records at each of its keys the recursively defined satisfaction set (`pinned`{.Agda}), so the recursion is pinned to that index set. Conversely, it derives the clauses of the specification from the canonical data for the carrier, the tags and the environment tower (`SatHoldsC`{.Agda}), and checks that the table and the slot of a formula supply that data. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
满足关系表由一条公式 `tableAt`{.Agda} 描述，而不是被构造出来：这条公式列出由键与取值构成的对所组成的集合必须满足的条件。由此产生两个问题。这一描述是否确定了这张表，即满足它的每个集合是否在每个键处记录的都是递归定义的集合 `Sat`{.Agda}？反过来，由递归构造出的表是否满足该描述？本章先在对子码封闭的索引集上证明：满足表规格的表在它的每个键处记录的正是递归定义的满足关系集 (`pinned`{.Agda})，于是递归被固定在这个索引集上。反过来，本章由载体、标签与环境塔的典范数据推出该规格的各条子句 (`SatHoldsC`{.Agda})，并验证一个公式的表与槽位提供了这些数据。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
充足関係表は構成されるのではなく、論理式 `tableAt`{.Agda} によって記述される。この論理式は、鍵と値の対からなる集合が満たすべき条件を並べたものである。そこで二つの問いが生じる。この記述は表を定めるか、すなわちそれを満たす任意の集合は、各鍵に再帰的に定義された集合 `Sat`{.Agda} を記録するか。また、再帰によって作った表はこの記述を満たすか。本章はまず、部分符号について閉じた添字集合の上で、表の仕様を満たす表が各鍵に記録するのは再帰的に定義された充足関係の集合であることを証明する (`pinned`{.Agda})。こうして再帰はその添字集合に固定される。逆に、台、タグ、環境の塔についての正準なデータから、その仕様の各節を導き (`SatHoldsC`{.Agda})、論理式の表とスロットがそのデータを与えることを確かめる。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.PinnedRecursion {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇∈; ∀̇∈; ∃̇_; ∀̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫ )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; _⊨̃_ )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ω♯r using ( module LCode; prʟ-fst; codeBridge )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( consAtL; sh; i0; i1; i2; i3; i4; i7; i8; nn )
open import L.Coding.Closure {ℓ} Ω♯r using
  ( closedAt; closedAt-out; binShapeAt; unShapeAt; bothSameAt; oneSuccAt; succSndAt
  ; binSameClosed-out; unSuccClosed-out; binSuccClosed-out )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( sglʟ; cupʟ; tree; tree-inv )
open import L.Coding.CodeSet {ℓ} ds Ω♯r using ( AllCodes; AllCodes-out; keyS; codeS )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} ds Ω♯r using ( asConst )
open import L.Coding.SatisfactionTable {ℓ} ds Ω♯r using
  ( keyʟ; slot; satTable; entry-out; inSlot; ent-slot ) renaming ( total to slotTotal )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; fstS; sndS; bigAnd-in; bigAnd-out )
open import L.Coding.EnvironmentTower {ℓ} ds Ω♯r using ( towerAt; module TowerRead )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ω♯r using ( module Alphabet )
open import L.Coding.SatisfactionClauses {ℓ} Ω♯r using ( tmIs; tableAt; tableAt-out; tableAt-in; module Clause; module Rel )
open import L.Coding.SatisfactionClauseSemantics {ℓ} ds Ω♯r using
  ( extB-out; extB-in; ExtFact; ext-unique; module Frame; module RelRead; module Bridge )
```

<!--en-->
## The setting

The specification of a satisfaction table is a formula of the first-order language, and its truth is judged in the constructible universe `𝒮̃ʟ`{.Agda}. Write `S`{.Agda} for its carrier. An element of `S`{.Agda} is a set of the cumulative hierarchy together with a certificate that it is constructible, and most statements below compare only the first projections, because equality of the represented sets is the mathematical content. Membership `x ∈ᵗ X`{.Agda} is a truth value of the sheaf logic, read as the type of its proofs.
<!--zh-->
## 设定

满足关系表的规格是一阶语言的一条公式，它的真在可构造宇宙 `𝒮̃ʟ`{.Agda} 中判定。以 `S`{.Agda} 表示它的载体。`S`{.Agda} 的元素由累积层级的一个集合及其可构造性证书组成；下文多数陈述只比较第一投影，因为数学内容正是被表示集合的相等。成员关系 `x ∈ᵗ X`{.Agda} 是[层]{.term-ref #sheaf}逻辑的一个真值，读作其证明的类型。
<!--ja-->
## 設定

充足関係表の仕様は一階言語の論理式であり、その真は構成可能宇宙 `𝒮̃ʟ`{.Agda} で判定される。その台を `S`{.Agda} と書く。`S`{.Agda} の要素は、累積階層の集合と、それが構成可能であることの証明書からなる。以下の主張の多くは第一射影だけを比較する。数学的内容は、表される集合の等しさだからである。所属 `x ∈ᵗ X`{.Agda} は層の論理の真理値であり、その証明の型として読まれる。
<!--/-->


```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Satisfaction in `L` is the relation `_⊨̃_`{.Agda} that `L.Constructible`{.Agda} obtains from the absoluteness machinery at the class of constructible sets and shares with every later chapter. Thus `⟨ γ ⊨̃ φ ⟩♯`{.Agda} is the type of proofs that the environment `γ`{.Agda} satisfies the formula `φ`{.Agda} in `L`.
<!--zh-->
`L` 中的满足关系是 `L.Constructible`{.Agda} 在可构造集合类上由绝对性设施得到、并为后续各章共用的关系 `_⊨̃_`{.Agda}。于是 `⟨ γ ⊨̃ φ ⟩♯`{.Agda} 是环境 `γ`{.Agda} 在 `L` 中满足公式 `φ`{.Agda} 的证明的类型。
<!--ja-->
`L` での充足関係は、`L.Constructible`{.Agda} が構成可能集合のクラスで絶対性の仕組みから作り、後の章と共有する関係 `_⊨̃_`{.Agda} である。したがって `⟨ γ ⊨̃ φ ⟩♯`{.Agda} は、環境 `γ`{.Agda} が `L` で論理式 `φ`{.Agda} を充足することの証明の型である。
<!--/-->

<!--en-->
## Two routes to a key

A key records the arity and the code of a formula as the pair of a numeral with a code. For a formula over the members of a carrier `A`{.Agda} there are two ways to form it. The first, `keyS`{.Agda}, pairs the numeral with the code taken in the cumulative hierarchy. The second, `keyʟ`{.Agda}, relabels the constants of the formula as elements of `S`{.Agda} by `asConst`{.Agda}, codes the result inside `L`, and pairs it with the internal numeral. Sets of codes such as `AllCodes`{.Agda} are described with the first, while the satisfaction table is indexed by the second, so the two must be shown to agree before a table can be compared with a set of codes.
<!--zh-->
## 通向键的两条路线

键把公式的元数与码记录为数码与码的有序对。对于以载体 `A`{.Agda} 的元素为常元的公式，有两种方式构造它。第一种是 `keyS`{.Agda}，它把数码与在累积层级中取得的码配成对。第二种是 `keyʟ`{.Agda}，它用 `asConst`{.Agda} 把公式的常元改名为 `S`{.Agda} 的元素，在 `L` 内部对结果编码，再与内部数码配成对。像 `AllCodes`{.Agda} 这样的码集用第一种描述，而满足关系表以第二种为索引，所以必须先证明两者一致，才能把表与码集相比较。
<!--ja-->
## 鍵への二つの経路

鍵は、論理式のアリティと符号を、数項と符号の順序対として記録する。台 `A`{.Agda} の要素を定数とする論理式に対して、それを作る方法は二つある。一つ目の `keyS`{.Agda} は、累積階層で取った符号を数項と対にする。二つ目の `keyʟ`{.Agda} は、`asConst`{.Agda} で論理式の定数を `S`{.Agda} の要素に付け替え、その結果を `L` の内部で符号化し、内部の数項と対にする。`AllCodes`{.Agda} のような符号の集合は一つ目で記述され、充足関係表は二つ目で添字づけられる。そのため、表を符号の集合と比べる前に、両者が一致することを示さなければならない。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`keyBridge`{.Agda}) For a formula `ψ`{.Agda} of arity `n`{.Agda} over the members of `A`{.Agda}, the underlying sets of `keyS A ψ`{.Agda} and of `keyʟ (mapFo (asConst A) ψ)`{.Agda} are equal. The statement compares first projections, since the certificate of constructibility is a proposition and carries no further content.
<!--zh-->
**引理** (`keyBridge`{.Agda}) 对以 `A`{.Agda} 的元素为常元、元数为 `n`{.Agda} 的公式 `ψ`{.Agda}，`keyS A ψ`{.Agda} 与 `keyʟ (mapFo (asConst A) ψ)`{.Agda} 的[底层]{.gloss}集合相等。陈述只比较第一投影，因为可构造性证书是命题，不带更多内容。
<!--ja-->
**補題** (`keyBridge`{.Agda}) アリティ `n`{.Agda} で `A`{.Agda} の要素を定数とする論理式 `ψ`{.Agda} に対し、`keyS A ψ`{.Agda} と `keyʟ (mapFo (asConst A) ψ)`{.Agda} の基礎となる集合は等しい。主張は第一射影だけを比べる。構成可能性の証明書は命題であり、それ以上の内容をもたないからである。
<!--/-->


```agda
  keyBridge : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            → (keyS A ψ) .fst ≡ (keyʟ (mapFo (asConst A) ψ)) .fst
```

<!--en-->
**Proof** The path is a composite of three steps, one for each ingredient of the key. First the codes. Relabelling the constants along `asConst A`{.Agda} and then forgetting the certificates is the same as relabelling directly, which is `mapFo-comp`{.Agda}, and `codeBridge`{.Agda} says that the underlying set of the internal code of a formula over `S`{.Agda} is the code, in the hierarchy, of the same formula with its certificates forgotten. Applying `cong (pr (# n))`{.Agda} pairs this equality of codes with the numeral.
<!--zh-->
**证明** 路径由三步复合而成，对应键的三个组成部分。先看码。沿 `asConst A`{.Agda} 改名之后再忘去证书，等于直接改名，这就是 `mapFo-comp`{.Agda}；而 `codeBridge`{.Agda} 说，`S`{.Agda} 上公式的内部码的[底层]{.gloss}集合，就是把证书忘去之后的同一公式在累积层级中的码。再用 `cong (pr (# n))`{.Agda} 把这个码的等式与数码配成对。
<!--ja-->
**証明** パスは、鍵の三つの成分に対応する三つの段階の合成である。まず符号を見る。`asConst A`{.Agda} に沿って付け替えてから証明書を忘れることは、直接付け替えることに等しい。これが `mapFo-comp`{.Agda} である。また `codeBridge`{.Agda} は、`S`{.Agda} 上の論理式の内部の符号の基礎となる集合が、同じ論理式から証明書を忘れたものの累積階層での符号であることを述べる。そして `cong (pr (# n))`{.Agda} が、この符号の等式を数項と対にする。
<!--/-->


```agda
  keyBridge {n} ψ =
      cong (pr (# n))
        ( cong (λ χ → VCode.⌜ χ ⌝) (sym (mapFo-comp (asConst A) (λ p → p .fst) ψ))
        ∙ sym (codeBridge (mapFo (asConst A) ψ)) )
```

<!--en-->
Second, the numeral: `numeralL-fst`{.Agda} identifies the underlying set of the internal numeral `numeralL n`{.Agda} with `# n`{.Agda}, and `cong`{.Agda} carries this through the pairing. Third, `prʟ-fst`{.Agda} says that the underlying set of the internal pair is the pair of the underlying sets, which turns the right-hand side into `keyʟ (mapFo (asConst A) ψ)`{.Agda}.
<!--zh-->
其次是数码：`numeralL-fst`{.Agda} 把内部数码 `numeralL n`{.Agda} 的[底层]{.gloss}集合与 `# n`{.Agda} 等同，`cong`{.Agda} 把这一点带过配对。最后，`prʟ-fst`{.Agda} 说内部有序对的[底层]{.gloss}集合就是[底层]{.gloss}集合的有序对，从而右端成为 `keyʟ (mapFo (asConst A) ψ)`{.Agda}。
<!--ja-->
次に数項である。`numeralL-fst`{.Agda} は内部の数項 `numeralL n`{.Agda} の基礎となる集合を `# n`{.Agda} と同一視し、`cong`{.Agda} がこれを対の中に持ち込む。最後に `prʟ-fst`{.Agda} は、内部の順序対の基礎となる集合が基礎となる集合の順序対であることを述べ、右辺が `keyʟ (mapFo (asConst A) ψ)`{.Agda} になる。
<!--/-->


```agda
    ∙ cong (λ w → pr w ((LCode.⌜ mapFo (asConst A) ψ ⌝) .fst))
        (sym (numeralL-fst n))
    ∙ sym (prʟ-fst (numeralL n) LCode.⌜ mapFo (asConst A) ψ ⌝)
```
</div>
</details>

<!--en-->
## Reading a code back

A table entry names a formula only through its key, so the proofs below must pass from a code to the shape of the formula that it codes. The shape is carried by the tag. A code is the pair of a numeral `# k`{.Agda} with a payload, the tag `k`{.Agda}, between 0 and 9, says which of the ten constructors of the formula grammar built it, and the payload holds the codes of the immediate components. This section records the table of tags and payloads once, and proves the two ways in which it is used: reading the shape of a formula that is already given, and decoding a member of the set of all codes. Both are stated for a fixed carrier `W`{.Agda}, whose members supply the constants.
<!--zh-->
## 读回码的形状

条目只通过键来指称公式，所以下文的证明必须从码回到它所编码公式的形状。形状由标签携带：码是数码 `# k`{.Agda} 与载荷的有序对，标签 `k`{.Agda} (取 0 到 9) 说明它由公式文法的十个构造子中的哪一个构成，载荷则装着直接成分的码。本节把标签与载荷的对照表一次写定，并证明它的两种用法：读出一条已经给定的公式的形状，以及解码全体码之集的成员。两者都针对固定的载体 `W`{.Agda} 陈述，`W`{.Agda} 的元素提供常元。
<!--ja-->
## 符号を読み戻す

表の項目は鍵を通してのみ論理式を指すので、以下の証明は符号から、それが符号化する論理式の形へ戻らなければならない。形はタグが担う。符号は数項 `# k`{.Agda} とペイロードの順序対であり、0 から 9 までのタグ `k`{.Agda} は論理式の文法の十個の構成子のどれが作ったかを示し、ペイロードは直接の成分の符号を収める。本節はタグとペイロードの対応を一度で書き下し、その二つの使い方を証明する。すでに与えられた論理式の形を読むこと、そしてすべての符号の集合の要素を復号することである。どちらも固定した台 `W`{.Agda} について述べられ、`W`{.Agda} の要素が定数を供給する。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Match (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `Alphabet`{.Agda} for `W`{.Agda} brings in the alphabet `Ab`{.Agda} of indices of the members of `W`{.Agda}, together with the code `ct`{.Agda} of a term and the code `cd`{.Agda} of a formula over it.
<!--zh-->
对 `W`{.Agda} 打开 `Alphabet`{.Agda}，就引入 `W`{.Agda} 的元素的下标所组成的字母表 `Ab`{.Agda}，以及其上词项的码 `ct`{.Agda} 与公式的码 `cd`{.Agda}。
<!--ja-->
`W`{.Agda} について `Alphabet`{.Agda} を開くと、`W`{.Agda} の要素の添字からなるアルファベット `Ab`{.Agda} と、その上の項の符号 `ct`{.Agda}、論理式の符号 `cd`{.Agda} が使えるようになる。
<!--/-->


```agda
  open Alphabet W
```

<!--en-->
**Definition** (`MatchN`{.Agda}) For a tag `k`{.Agda}, a formula `ψ`{.Agda} and a set `r`{.Agda}, the type `MatchN k ψ r`{.Agda} says that `ψ`{.Agda} is built by the constructor with tag `k`{.Agda} from components whose codes make up the payload `r`{.Agda}. Tags 0 and 1 are the atoms `t ∈̇ u`{.Agda} and `t ≐ u`{.Agda}, and their payload is the pair of the codes of the two terms. Tags 2 and 3 are conjunction and disjunction, and their payload is the pair of the codes of the two subformulas.
<!--zh-->
**定义** (`MatchN`{.Agda}) 对标签 `k`{.Agda}、公式 `ψ`{.Agda} 与集合 `r`{.Agda}，类型 `MatchN k ψ r`{.Agda} 说 `ψ`{.Agda} 由标签为 `k`{.Agda} 的构造子构成，其成分的码合成载荷 `r`{.Agda}。标签 0 与 1 是原子公式 `t ∈̇ u`{.Agda} 与 `t ≐ u`{.Agda}，它们的载荷是两个词项的码的有序对。标签 2 与 3 是合取与析取，它们的载荷是两个子公式的码的有序对。
<!--ja-->
**定義** (`MatchN`{.Agda}) タグ `k`{.Agda}、論理式 `ψ`{.Agda}、集合 `r`{.Agda} に対し、型 `MatchN k ψ r`{.Agda} は、`ψ`{.Agda} がタグ `k`{.Agda} の構成子によって作られ、その成分の符号がペイロード `r`{.Agda} をなすことを述べる。タグ 0 と 1 は原子論理式 `t ∈̇ u`{.Agda} と `t ≐ u`{.Agda} であり、ペイロードは二つの項の符号の順序対である。タグ 2 と 3 は連言と選言であり、ペイロードは二つの部分式の符号の順序対である。
<!--/-->


```agda
  MatchN : ∀ {n} → ℕ → Formula Ab n → V♯ → Type (ℓ-suc ℓ)
  MatchN {n} 0 ψ r = Σ[ t ∶ Term Ab n ] Σ[ u ∶ Term Ab n ] ((ψ ≡ t ∈̇ u) × (r ≡ pr (ct t) (ct u)))
  MatchN {n} 1 ψ r = Σ[ t ∶ Term Ab n ] Σ[ u ∶ Term Ab n ] ((ψ ≡ t ≐ u) × (r ≡ pr (ct t) (ct u)))
  MatchN {n} 2 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ∧̇ b) × (r ≡ pr (cd a) (cd b)))
  MatchN {n} 3 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ∨̇ b) × (r ≡ pr (cd a) (cd b)))
```

<!--en-->
Implication has tag 4 and the same payload shape as the other binary connectives. Falsity has tag 5 and no components, so its payload is the numeral `# 0`{.Agda}. The unbounded quantifiers have tags 6 and 7, with the code of the body, a formula of the successor arity, as payload. Tag 8 is the bounded universal quantifier `∀̇∈ t a`{.Agda}, whose payload is the pair of the code of the term `t`{.Agda} and the code of the body `a`{.Agda}.
<!--zh-->
蕴含的标签是 4，载荷的形状与其他二元联结词相同。假的标签是 5，没有成分，所以它的载荷是数码 `# 0`{.Agda}。无界量词的标签是 6 与 7，载荷是主体的码，而主体是后继元数的公式。标签 8 是有界全称量词 `∀̇∈ t a`{.Agda}，载荷是词项 `t`{.Agda} 的码与主体 `a`{.Agda} 的码的有序对。
<!--ja-->
含意はタグ 4 をもち、ペイロードの形は他の二項結合子と同じである。偽はタグ 5 をもち、成分がないので、ペイロードは数項 `# 0`{.Agda} である。非有界量化子はタグ 6 と 7 をもち、ペイロードは本体の符号であり、本体は後続アリティの論理式である。タグ 8 は有界全称量化子 `∀̇∈ t a`{.Agda} であり、ペイロードは項 `t`{.Agda} の符号と本体 `a`{.Agda} の符号の順序対である。
<!--/-->


```agda
  MatchN {n} 4 ψ r = Σ[ a ∶ Formula Ab n ] Σ[ b ∶ Formula Ab n ] ((ψ ≡ a ⇒̇ b) × (r ≡ pr (cd a) (cd b)))
  MatchN 5 ψ r = (ψ ≡ ⊥̇) × (r ≡ # 0)
  MatchN {n} 6 ψ r = Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∃̇ a) × (r ≡ cd a))
  MatchN {n} 7 ψ r = Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∀̇ a) × (r ≡ cd a))
  MatchN {n} 8 ψ r = Σ[ t ∶ Term Ab n ] Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∀̇∈ t a) × (r ≡ pr (ct t) (cd a)))
```

<!--en-->
Tag 9 is the bounded existential quantifier `∃̇∈ t a`{.Agda}, with the same payload shape. The last equation makes the family empty at every tag from 10 on, so `MatchN`{.Agda} describes exactly the ten constructor shapes, although it is defined on all natural numbers. This generality is what allows a match to be transported along an equality of tags.
<!--zh-->
标签 9 是有界存在量词 `∃̇∈ t a`{.Agda}，载荷形状相同。最后一个等式使这个族在每个不小于 10 的标签处都是空的，所以 `MatchN`{.Agda} 恰好描述十种构造子形状，尽管它定义在全体自然数上。这种一般性使匹配可以沿标签的等式传输。
<!--ja-->
タグ 9 は有界存在量化子 `∃̇∈ t a`{.Agda} であり、ペイロードの形は同じである。最後の等式により、この族は 10 以上のすべてのタグで空になるので、`MatchN`{.Agda} はすべての自然数上で定義されているにもかかわらず、正確に十個の構成子の形を記述する。この一般性のおかげで、一致をタグの等式に沿って輸送できる。
<!--/-->


```agda
  MatchN {n} 9 ψ r = Σ[ t ∶ Term Ab n ] Σ[ a ∶ Formula Ab (suc n) ] ((ψ ≡ ∃̇∈ t a) × (r ≡ pr (ct t) (cd a)))
  MatchN (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc _)))))))))) ψ r = ⊥*
```

<!--en-->
**Lemma** (`at`{.Agda}) Equal pairs of tag and payload have the same matches: a match at tag `j`{.Agda} and payload `r`{.Agda} is a match at tag `k`{.Agda} and payload `r'`{.Agda} whenever `pr (# j) r ≡ pr (# k) r'`{.Agda}. Injectivity of the pair `pr`{.Agda} splits this equality into an equality of numerals and an equality of payloads, injectivity of numerals `#-inj′`{.Agda} turns the first into an equality of tags, and `subst2`{.Agda} transports the match along both. The lemma is private to the module.
<!--zh-->
**引理** (`at`{.Agda}) 标签与载荷的有序对相等，则匹配相同：只要 `pr (# j) r ≡ pr (# k) r'`{.Agda}，标签 `j`{.Agda}、载荷 `r`{.Agda} 处的匹配就是标签 `k`{.Agda}、载荷 `r'`{.Agda} 处的匹配。有序对 `pr`{.Agda} 的单射性把这个等式拆成数码的等式与载荷的等式，数码的单射性 `#-inj′`{.Agda} 把前者变成标签的等式，`subst2`{.Agda} 再沿两者传输匹配。该引理在模块内是私有的。
<!--ja-->
**補題** (`at`{.Agda}) タグとペイロードの順序対が等しければ一致も同じである。`pr (# j) r ≡ pr (# k) r'`{.Agda} であれば、タグ `j`{.Agda}、ペイロード `r`{.Agda} での一致は、タグ `k`{.Agda}、ペイロード `r'`{.Agda} での一致である。順序対 `pr`{.Agda} の単射性がこの等式を数項の等式とペイロードの等式に分け、数項の単射性 `#-inj′`{.Agda} が数項の等式をタグの等式に変え、`subst2`{.Agda} が両方に沿って一致を輸送する。この補題はモジュール内で非公開である。
<!--/-->


```agda
  private
    at : ∀ {n} (ψ : Formula Ab n) (j k : ℕ) (r : V♯)
       → MatchN j ψ r → (r' : V♯) → pr (# j) r ≡ pr (# k) r' → MatchN k ψ r'
    at ψ j k r mj r' e =
      subst2 (λ i x → MatchN i ψ x) (#-inj′ (pr-inj e .fst)) (pr-inj e .snd) mj
```

<!--en-->
**Lemma** (`matchAt`{.Agda}) Let `ψ`{.Agda} be a formula and suppose that its code is the pair of a numeral `# k`{.Agda} and a set `r`{.Agda}. Then `MatchN k ψ r`{.Agda}. The lemma does not decode an arbitrary set. The formula is given, case analysis on it exposes its own tag and components, and `at`{.Agda} moves the match from this canonical tag to the tag `k`{.Agda} named by the hypothesis. **Proof** For the atoms and for conjunction and disjunction the canonical tags are 0, 1, 2 and 3, and the components are the terms or subformulas themselves, so the match is two `refl`{.Agda} proofs.
<!--zh-->
**引理** (`matchAt`{.Agda}) 设 `ψ`{.Agda} 是公式，并设它的码是数码 `# k`{.Agda} 与集合 `r`{.Agda} 的有序对。那么 `MatchN k ψ r`{.Agda}。该引理并不解码任意集合：公式是给定的，对它作情形分析就露出它自己的标签与成分，再由 `at`{.Agda} 把匹配从这个典范标签移到假设所指定的标签 `k`{.Agda}。**证明** 对原子公式、合取与析取，典范标签是 0、1、2、3，成分就是词项或子公式本身，所以匹配由两个 `refl`{.Agda} 给出。
<!--ja-->
**補題** (`matchAt`{.Agda}) `ψ`{.Agda} を論理式とし、その符号が数項 `# k`{.Agda} と集合 `r`{.Agda} の順序対であるとする。このとき `MatchN k ψ r`{.Agda} が成り立つ。この補題は任意の集合を復号するものではない。論理式は与えられており、それについての場合分けがそれ自身のタグと成分を露わにし、`at`{.Agda} が一致をこの正準なタグから仮定で指定されたタグ `k`{.Agda} へ移す。**証明** 原子論理式、連言、選言では、正準なタグは 0、1、2、3 であり、成分は項や部分式そのものなので、一致は二つの `refl`{.Agda} で与えられる。
<!--/-->


```agda
  matchAt : ∀ {n} (ψ : Formula Ab n) (k : ℕ) (r : V♯) → cd ψ ≡ pr (# k) r → MatchN k ψ r
  matchAt (t ∈̇ u) k r e = at (t ∈̇ u) 0 k _ (t , u , (refl , refl)) r e
  matchAt (t ≐ u) k r e = at (t ≐ u) 1 k _ (t , u , (refl , refl)) r e
  matchAt (a ∧̇ b) k r e = at (a ∧̇ b) 2 k _ (a , b , (refl , refl)) r e
  matchAt (a ∨̇ b) k r e = at (a ∨̇ b) 3 k _ (a , b , (refl , refl)) r e
```

<!--en-->
The remaining constructors are treated in the same way. Implication has canonical tag 4 and two subformulas. Falsity has tag 5, and its payload `# 0`{.Agda} is the numeral itself. The unbounded quantifiers have tags 6 and 7 and the body as sole component, and the bounded universal quantifier has tag 8, with the term and the body.
<!--zh-->
其余构造子同样处理。蕴含的典范标签是 4，有两个子公式。假的标签是 5，它的载荷 `# 0`{.Agda} 就是数码本身。无界量词的标签是 6 与 7，唯一的成分是主体；有界全称量词的标签是 8，成分是词项与主体。
<!--ja-->
残りの構成子も同様に扱う。含意の正準なタグは 4 で、二つの部分式をもつ。偽のタグは 5 で、そのペイロード `# 0`{.Agda} は数項そのものである。非有界量化子のタグは 6 と 7 で、唯一の成分は本体である。有界全称量化子のタグは 8 で、成分は項と本体である。
<!--/-->


```agda
  matchAt (a ⇒̇ b) k r e = at (a ⇒̇ b) 4 k _ (a , b , (refl , refl)) r e
  matchAt ⊥̇ k r e = at ⊥̇ 5 k _ (refl , refl) r e
  matchAt (∃̇ a) k r e = at (∃̇ a) 6 k _ (a , (refl , refl)) r e
  matchAt (∀̇ a) k r e = at (∀̇ a) 7 k _ (a , (refl , refl)) r e
  matchAt (∀̇∈ t a) k r e = at (∀̇∈ t a) 8 k _ (t , a , (refl , refl)) r e
```

<!--en-->
The bounded existential quantifier has canonical tag 9, with the term and the body as components, and completes the case analysis.
<!--zh-->
有界存在量词的典范标签是 9，成分是词项与主体，这完成了情形分析。
<!--ja-->
有界存在量化子の正準なタグは 9 で、成分は項と本体であり、これで場合分けが完結する。
<!--/-->


```agda
  matchAt (∃̇∈ t a) k r e = at (∃̇∈ t a) 9 k _ (t , a , (refl , refl)) r e
```

<!--en-->
**Lemma** (`decodeAll`{.Agda}) Now let `c`{.Agda} be a member of the set `AllCodes W`{.Agda} of all codes, presented as the pair of a numeral `# n`{.Agda} and a set `z`{.Agda}. Then, under a sheaf existential, `z`{.Agda} is the code of a formula of arity `n`{.Agda}. The conclusion is a sheaf existential because membership in `AllCodes W`{.Agda} provides the formula only in that form.
<!--zh-->
**引理** (`decodeAll`{.Agda}) 设 `c`{.Agda} 是全体码之集 `AllCodes W`{.Agda} 的成员，并被表示为数码 `# n`{.Agda} 与集合 `z`{.Agda} 的有序对。那么在层化存在量化之下，`z`{.Agda} 是某条元数为 `n`{.Agda} 的公式的码。结论取层化存在量化的形式，因为 `AllCodes W`{.Agda} 中的成员关系只以这种形式提供公式。
<!--ja-->
**補題** (`decodeAll`{.Agda}) `c`{.Agda} を、すべての符号の集合 `AllCodes W`{.Agda} の要素とし、数項 `# n`{.Agda} と集合 `z`{.Agda} の順序対として表示されているとする。このとき、層化存在量化の下で、`z`{.Agda} はアリティ `n`{.Agda} のある論理式の符号である。結論が層化存在量化の形をとるのは、`AllCodes W`{.Agda} への所属が論理式をその形でしか与えないからである。
<!--/-->


```agda
  decodeAll : (c : S) → c .fst ∈ᵗ (AllCodes W) .fst → (n : ℕ) (z : V♯) → c .fst ≡ pr (# n) z
            → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Membership in `AllCodes W`{.Agda} gives, by `AllCodes-out`{.Agda}, an arity `n₁`{.Agda}, a formula `ψ₁`{.Agda} of that arity and an equality `e₁`{.Agda} of `c`{.Agda} with the key of `ψ₁`{.Agda}. Comparing `e₁`{.Agda} with the hypothesis `e`{.Agda} and using `pr-inj`{.Agda} gives equal numerals, hence `n₁ ≡ n`{.Agda} by `#-inj′`{.Agda}, and equal payloads, `cd ψ₁ ≡ z`{.Agda}. The formula `ψ₁`{.Agda} is then transported to arity `n`{.Agda}, and `cd-subst`{.Agda} says that this transport does not change its code.
<!--zh-->
**证明** 由 `AllCodes-out`{.Agda}，`AllCodes W`{.Agda} 中的成员关系给出元数 `n₁`{.Agda}、该元数的公式 `ψ₁`{.Agda}，以及 `c`{.Agda} 与 `ψ₁`{.Agda} 的键之间的等式 `e₁`{.Agda}。把 `e₁`{.Agda} 与假设 `e`{.Agda} 比较，并用 `pr-inj`{.Agda}，得到数码相等，因而由 `#-inj′`{.Agda} 得 `n₁ ≡ n`{.Agda}；又得到载荷相等，即 `cd ψ₁ ≡ z`{.Agda}。随后把 `ψ₁`{.Agda} 传输到元数 `n`{.Agda}，而 `cd-subst`{.Agda} 说这一传输不改变它的码。
<!--ja-->
**証明** `AllCodes-out`{.Agda} により、`AllCodes W`{.Agda} への所属からアリティ `n₁`{.Agda}、そのアリティの論理式 `ψ₁`{.Agda}、そして `c`{.Agda} と `ψ₁`{.Agda} の鍵の等式 `e₁`{.Agda} が得られる。`e₁`{.Agda} を仮定 `e`{.Agda} と比べて `pr-inj`{.Agda} を用いると、数項が等しいので `#-inj′`{.Agda} により `n₁ ≡ n`{.Agda} が、ペイロードが等しいので `cd ψ₁ ≡ z`{.Agda} が得られる。続いて `ψ₁`{.Agda} をアリティ `n`{.Agda} へ輸送し、`cd-subst`{.Agda} がこの輸送で符号が変わらないことを述べる。
<!--/-->


```agda
  decodeAll c c∈ n z e = map♯
    (λ { (n₁ , ψ₁ , e₁) →
      let pq = pr-inj (sym e₁ ∙ e)
          nq = #-inj′ (pq .fst)
      in subst (Formula Ab) nq ψ₁ , (sym (pq .snd) ∙ sym (cd-subst nq ψ₁)) })
```

<!--en-->
The function above is applied under the sheaf existential supplied by `AllCodes-out W c c∈`{.Agda} by means of `map♯`{.Agda}.
<!--zh-->
上面的函数由 `map♯`{.Agda} 施加在 `AllCodes-out W c c∈`{.Agda} 所给的层化存在量化之下。
<!--ja-->
上の関数は、`map♯`{.Agda} によって、`AllCodes-out W c c∈`{.Agda} が与える層化存在量化の内側に適用される。
<!--/-->


```agda
    (AllCodes-out W c c∈)
```
</div>
</details>

<!--en-->
## Pinning the table

A table that satisfies the specification need not record satisfaction sets. A clause constrains the value `y`{.Agda} at a key only through the entries at the keys of the immediate subformulas, and if some subformula has no entry the clause says nothing about `y`{.Agda}. Two hypotheses close this gap. The first is closure of the index set under subcodes, stated by `closedAt`{.Agda}: whenever a key belongs to the index set, so do the keys of its immediate subformulas. The second is the totality that the specification itself demands: every key of the index set has an entry. The value at a key is then determined by induction on the formula. The subformulas have entries, which by the induction hypothesis are their satisfaction sets, and the clause says that the value has the same extension over the environment set as the satisfaction set of the formula itself. Extensionality identifies the two.

The module `SatSoundC`{.Agda} carries out this argument. An environment `γ`{.Agda} holds all the data at named positions: `T`{.Agda} is the candidate table, `w`{.Agda} the carrier `W`{.Agda}, `C`{.Agda} the index set of keys, `E`{.Agda} the environment tower and `N`{.Agda} the numerals of the ten tags. The hypotheses are that `w`{.Agda} holds `W`{.Agda}, that the tag positions hold the numerals 0 to 9 (`Tags`{.Agda}), that `E`{.Agda} is the canonical tower (`towerAt`{.Agda}), that `C`{.Agda} is closed (`closedAt`{.Agda}), and that `T`{.Agda} satisfies the specification (`tableAt`{.Agda}).
<!--zh-->
## 固定表的取值

满足规格的表不一定记录满足关系集。一条子句只通过直接子公式的键处的条目来约束键处的取值 `y`{.Agda}，如果某个子公式没有条目，子句对 `y`{.Agda} 就什么也没有说。有两个假设弥补这一缺口。其一是索引集对子码封闭，由 `closedAt`{.Agda} 陈述：只要一个键属于索引集，它的直接子公式的键也属于索引集。其二是规格本身要求的全定义性：索引集中的每个键都有条目。于是键处的取值可以对公式归纳而定：子公式有条目，由归纳假设这些条目就是子公式的满足关系集，而子句说取值与公式本身的满足关系集在环境集上有相同的外延，外延性便把两者等同起来。

模块 `SatSoundC`{.Agda} 完成这一论证。一个环境 `γ`{.Agda} 在命名的位置上保存全部数据：`T`{.Agda} 是候选表，`w`{.Agda} 是载体 `W`{.Agda}，`C`{.Agda} 是键的索引集，`E`{.Agda} 是环境塔，`N`{.Agda} 是十个标签的数码。假设是：`w`{.Agda} 处保存 `W`{.Agda}，标签位置保存数码 0 到 9 (`Tags`{.Agda})，`E`{.Agda} 是典范的塔 (`towerAt`{.Agda})，`C`{.Agda} 封闭 (`closedAt`{.Agda})，且 `T`{.Agda} 满足规格 (`tableAt`{.Agda})。
<!--ja-->
## 表を固定する

仕様を満たす表が、充足関係の集合を記録するとは限らない。一つの節は、鍵での値 `y`{.Agda} を、直接の部分式の鍵での項目を通してしか制約しない。ある部分式に項目がなければ、その節は `y`{.Agda} について何も述べない。この隙間を二つの仮定が埋める。一つ目は、添字集合が部分符号について閉じていることで、`closedAt`{.Agda} が述べる。すなわち、鍵が添字集合に属するなら、その直接の部分式の鍵も属する。二つ目は、仕様自身が要求する全域性、すなわち添字集合の各鍵に項目があることである。すると鍵での値は、論理式についての帰納法で定まる。部分式には項目があり、帰納法の仮定によりそれらは部分式の充足関係の集合である。節は、値が論理式自身の充足関係の集合と環境の集合の上で同じ外延をもつことを述べ、外延性が両者を同一視する。

モジュール `SatSoundC`{.Agda} がこの議論を実行する。環境 `γ`{.Agda} が、名前の付いた位置にすべてのデータを保持する。`T`{.Agda} は候補の表、`w`{.Agda} は台 `W`{.Agda}、`C`{.Agda} は鍵の添字集合、`E`{.Agda} は環境の塔、`N`{.Agda} は十個のタグの数項である。仮定は次のとおりである。`w`{.Agda} が `W`{.Agda} を保持すること、タグの位置が数項 0 から 9 を保持すること (`Tags`{.Agda})、`E`{.Agda} が正準な塔であること (`towerAt`{.Agda})、`C`{.Agda} が閉じていること (`closedAt`{.Agda})、`T`{.Agda} が仕様を満たすこと (`tableAt`{.Agda}) である。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatSoundC {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
  (hE : ⟨ γ ⊨̃ towerAt E w (N f0) ⟩♯) (hcl : ⟨ γ ⊨̃ closedAt C ⟩♯)
  (hT : ⟨ γ ⊨̃ tableAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
```

<!--en-->
From the preceding chapter we use `Bridge`{.Agda}. For a formula `ψ`{.Agda} over the members of `W`{.Agda}, `SatW ψ`{.Agda} is its satisfaction set as an element of `S`{.Agda}, and for each constructor a bridge lemma shows that this set has the extension that the corresponding clause demands. A set `y`{.Agda} has the extension given by a condition `P`{.Agda} over a set `F`{.Agda} when its members are exactly the members of `F`{.Agda} that satisfy `P`{.Agda}; this is `ExtFact y F P`{.Agda}. Two sets with the same extension over the same `F`{.Agda} are equal, by `ext-unique`{.Agda}, which rests on extensionality of `L`. The values at the three positions that matter are named `Tv`{.Agda} for the table, `Cv`{.Agda} for the index set and `Ev`{.Agda} for the tower.
<!--zh-->
我们使用上一章的 `Bridge`{.Agda}。对以 `W`{.Agda} 的元素为常元的公式 `ψ`{.Agda}，`SatW ψ`{.Agda} 是它的满足关系集，作为 `S`{.Agda} 的元素；对每个构造子，都有一条桥接引理说明这个集合具有相应子句所要求的外延。集合 `y`{.Agda} 在集合 `F`{.Agda} 上具有由条件 `P`{.Agda} 给出的外延，是指 `y`{.Agda} 的成员恰是 `F`{.Agda} 中满足 `P`{.Agda} 的成员，这就是 `ExtFact y F P`{.Agda}。在同一个 `F`{.Agda} 上具有相同外延的两个集合相等，这是 `ext-unique`{.Agda}，它依赖 `L` 的外延性。三个要紧的位置上的值分别命名为：表 `Tv`{.Agda}，索引集 `Cv`{.Agda}，塔 `Ev`{.Agda}。
<!--ja-->
前章の `Bridge`{.Agda} を使う。`W`{.Agda} の要素を定数とする論理式 `ψ`{.Agda} に対して、`SatW ψ`{.Agda} はその充足関係の集合を `S`{.Agda} の要素として表したものである。各構成子には、この集合が対応する節の要求する外延をもつことを示す橋渡し補題がある。集合 `y`{.Agda} が集合 `F`{.Agda} の上で条件 `P`{.Agda} の与える外延をもつとは、`y`{.Agda} の要素がちょうど `F`{.Agda} の要素のうち `P`{.Agda} を満たすものであることをいい、これが `ExtFact y F P`{.Agda} である。同じ `F`{.Agda} の上で同じ外延をもつ二つの集合は等しい。これが `ext-unique`{.Agda} であり、`L` の外延性に基づく。重要な三つの位置の値には、表 `Tv`{.Agda}、添字集合 `Cv`{.Agda}、塔 `Ev`{.Agda} と名前を付ける。
<!--/-->


```agda
  open Bridge W
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
```

<!--en-->
The quantifiers in the clauses are bounded by `W`{.Agda}, so its underlying set is named as well.
<!--zh-->
子句中的量词以 `W`{.Agda} 为界，所以也给它的[底层]{.gloss}集合命名。
<!--ja-->
節の中の量化子は `W`{.Agda} で有界なので、その基礎となる集合にも名前を付ける。
<!--/-->


```agda
    Wv = W .fst
```

<!--en-->
Four submodules package the machinery of the earlier chapters at these positions. `TR`{.Agda} reads the tower: from `hE`{.Agda}, it knows which pairs the tower contains. `Fr`{.Agda} is the frame of the specification, which turns the bounded quantifiers of the totality condition and of the clauses into statements about elements of `S`{.Agda}. `Cl`{.Agda} names the formulas of the specification, and `R`{.Agda} the relations `R.relN`{.Agda} that the ten clauses impose on an entry.
<!--zh-->
四个子模块把前面各章的工具放到这些位置上。`TR`{.Agda} 读取塔：由 `hE`{.Agda}，它知道塔包含哪些对。`Fr`{.Agda} 是规格的框架，它把全定义性条件与各条子句中的有界量词变成关于 `S`{.Agda} 的元素的陈述。`Cl`{.Agda} 命名规格中的各条公式，`R`{.Agda} 则命名十条子句对条目所施加的关系 `R.relN`{.Agda}。
<!--ja-->
四つの部分モジュールが、前の各章の道具をこれらの位置に据える。`TR`{.Agda} は塔を読む。`hE`{.Agda} から、塔がどの対を含むかが分かる。`Fr`{.Agda} は仕様のフレームであり、全域性の条件と各節の有界量化子を `S`{.Agda} の要素についての主張に変える。`Cl`{.Agda} は仕様の各論理式に名前を与え、`R`{.Agda} は十個の節が項目に課す関係 `R.relN`{.Agda} に名前を与える。
<!--/-->


```agda
    module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
    module Fr = Frame T w C E N γ tg
    module Cl = Clause T w C E N
    module R = Rel T w N
```

<!--en-->
The specification is a conjunction of three parts: totality (every key of the index set has an entry), the condition `onC`{.Agda} (every entry has its key in the index set), and the ten clauses. The reading `tableAt-out`{.Agda} gives the three parts. Only the first and the third are used here, under the names `hTot`{.Agda} and `hTen`{.Agda}. Pinning the values does not need the second.
<!--zh-->
规格是三部分的合取：全定义性 (索引集的每个键都有条目)、条件 `onC`{.Agda} (每个条目的键都在索引集中)，以及十条子句。读法 `tableAt-out`{.Agda} 给出这三部分。这里只用到第一与第三部分，分别记为 `hTot`{.Agda} 与 `hTen`{.Agda}。固定取值不需要第二部分。
<!--ja-->
仕様は三つの部分の連言である。全域性 (添字集合の各鍵に項目がある)、条件 `onC`{.Agda} (各項目の鍵が添字集合にある)、そして十個の節である。読み方 `tableAt-out`{.Agda} がこの三つの部分を与える。ここで使うのは一つ目と三つ目で、それぞれ `hTot`{.Agda}、`hTen`{.Agda} と名付ける。値を固定するのに二つ目は要らない。
<!--/-->


```agda
    hTot = tableAt-out T w C E N γ hT .fst
    hTen = tableAt-out T w C E N γ hT .snd .snd
```

<!--en-->
The ten clauses form a finite conjunction, which `bigAnd-out`{.Agda} unpacks into one hypothesis per tag: `cl k`{.Agda} says that the clause of tag `k`{.Agda} holds.
<!--zh-->
十条子句构成一个有穷合取，`bigAnd-out`{.Agda} 把它拆成每个标签一条假设：`cl k`{.Agda} 说标签 `k`{.Agda} 的子句成立。
<!--ja-->
十個の節は有限の連言をなし、`bigAnd-out`{.Agda} がそれをタグごとの仮定に分ける。`cl k`{.Agda} は、タグ `k`{.Agda} の節が成り立つことを述べる。
<!--/-->


```agda
    cl : (k : Fin 10) → ⟨ γ ⊨̃ Cl.clause k ⟩♯
    cl = bigAnd-out γ 9 Cl.clause hTen
```

<!--en-->
Every case of the induction starts the same way. Given a formula `ψ`{.Agda} whose code is the pair of a tag numeral and a payload, with its key in the index set, and an entry `y`{.Agda} of the table at that key, one extracts the instance of the clause of that tag at this entry. The submodule `Case`{.Agda} does this once, and its output is the relation `rel`{.Agda} between the entry and the rest of the table.
<!--zh-->
归纳的每个情形都以同样的方式开始。给定一条公式 `ψ`{.Agda}，它的码是标签数码与载荷的有序对，它的键在索引集中，并给定表在该键处的条目 `y`{.Agda}，就可以取出该标签的子句在这个条目上的实例。子模块 `Case`{.Agda} 把这件事做一次，它的输出是条目与表的其余部分之间的关系 `rel`{.Agda}。
<!--ja-->
帰納法のどの場合も同じように始まる。論理式 `ψ`{.Agda} の符号がタグの数項とペイロードの順序対であり、その鍵が添字集合にあり、その鍵での表の項目 `y`{.Agda} が与えられたとき、そのタグの節をこの項目で具体化したものを取り出す。部分モジュール `Case`{.Agda} はこれを一度だけ行い、その出力は項目と表の残りの部分との間の関係 `rel`{.Agda} である。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
    module Case {n : ℕ} (ψ : Formula Ab n) (k : Fin 10) (rS : S)
      (ep : cd ψ ≡ pr (# (toℕ k)) (rS .fst)) (c∈ : (keyS W ψ) .fst ∈ᵗ Cv)
      (y : S) (mem : pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The clause first quantifies over the entries of the tower. For the arity `n`{.Agda} of `ψ`{.Agda}, the relevant entry is the pair of the numeral `# n`{.Agda} and the set `envSet W n`{.Agda} of environments of that length, which the tower contains by `TR.entry-in`{.Agda}.
<!--zh-->
子句首先对塔的条目量化。对 `ψ`{.Agda} 的元数 `n`{.Agda}，相关的条目是数码 `# n`{.Agda} 与该长度的环境之集 `envSet W n`{.Agda} 的有序对，塔由 `TR.entry-in`{.Agda} 包含它。
<!--ja-->
節はまず塔の項目について量化する。`ψ`{.Agda} のアリティ `n`{.Agda} に対して関係する項目は、数項 `# n`{.Agda} とその長さの環境の集合 `envSet W n`{.Agda} の対であり、塔は `TR.entry-in`{.Agda} によってそれを含む。
<!--/-->


```agda
      τ∈ : pr (# n) ((envSet W n) .fst) ∈ᵗ Ev
      τ∈ = TR.entry-in n
```

<!--en-->
The code of `ψ`{.Agda} carries the numeral of the tag, whereas the clause refers to the tag through the position `N k`{.Agda}. The hypothesis `tg k`{.Agda} identifies the two, which gives `ep'`{.Agda}. Together with the entry, this instantiates the clause in the environment `δ12`{.Agda}, which extends `γ`{.Agda} by the twelve elements over which the clause quantifies: the tower entry and its components, the key, its tag and payload, the table entry and its value, with a container for each pair through which the bounded quantifiers reach its components. The relation of tag `k`{.Agda} is to hold there.
<!--zh-->
`ψ`{.Agda} 的码带着标签的数码，而子句经由位置 `N k`{.Agda} 指称标签。假设 `tg k`{.Agda} 把两者等同，得到 `ep'`{.Agda}。连同条目一起，这就在环境 `δ12`{.Agda} 中实例化了子句；`δ12`{.Agda} 在 `γ`{.Agda} 之上添加子句所量化的十二个元素：塔的条目及其分量、键、它的标签与载荷、条目及其取值，每个有序对都配有一个容器，有界量词经由它到达该对的分量。标签 `k`{.Agda} 的关系应在其中成立。
<!--ja-->
`ψ`{.Agda} の符号はタグの数項を含むが、節は位置 `N k`{.Agda} を通してタグを指す。仮定 `tg k`{.Agda} が両者を同一視し、`ep'`{.Agda} が得られる。項目と合わせて、これが環境 `δ12`{.Agda} で節を具体化する。`δ12`{.Agda} は、`γ`{.Agda} に節が量化する十二個の要素を加えたものである。塔の項目とその成分、鍵、そのタグとペイロード、表の項目とその値であり、各順序対には、有界量化子がその成分に到達するための容器が付く。タグ `k`{.Agda} の関係がそこで成り立つはずである。
<!--/-->


```agda
      ep' : (codeS W ψ) .fst ≡ pr ((lookup (N k) γ) .fst) (rS .fst)
      ep' = ep ∙ cong (λ a → pr a (rS .fst)) (sym (tg k))
      δ12 : Vec S (12 + m)
      δ12 = Fr.At.δ12 (nn n) (envSet W n) (keyS W ψ) (codeS W ψ) rS y τ∈ refl k ep' mem
      rel : ⟨ δ12 ⊨̃ R.relN (toℕ k) ⟩♯
```

<!--en-->
The clause `cl k`{.Agda}, applied to these elements by `Fr.clause-out`{.Agda}, gives `rel`{.Agda}. The module `RR`{.Agda} then reads the relation: for each form of relation it turns the truth of `rel`{.Agda} into a statement about the value `y`{.Agda}, to be used case by case.
<!--zh-->
由 `Fr.clause-out`{.Agda} 把子句 `cl k`{.Agda} 作用于这些元素，得到 `rel`{.Agda}。模块 `RR`{.Agda} 随后读取这个关系：对每种形式的关系，它把 `rel`{.Agda} 的真转化为关于取值 `y`{.Agda} 的陈述，这将在各情形中使用。
<!--ja-->
`Fr.clause-out`{.Agda} が節 `cl k`{.Agda} をこれらの要素に適用して `rel`{.Agda} を得る。続いてモジュール `RR`{.Agda} がその関係を読む。関係の各形式について、`rel`{.Agda} の真を値 `y`{.Agda} についての主張に変え、それを場合ごとに使う。
<!--/-->


```agda
      rel = Fr.clause-out k (cl k) (nn n) (envSet W n) (keyS W ψ) (codeS W ψ) rS y τ∈ c∈ refl ep mem
      module RR = RelRead T w N δ12
```
</div>
</details>

<!--en-->
**Lemma** (`sub`{.Agda}) If the key of a formula `a`{.Agda} belongs to the index set, then, under a sheaf existential, the table has an entry at that key. This is the totality half of the specification, unpacked by `Fr.total-out`{.Agda}. The entry is not chosen: it exists only as a sheaf existential, which suffices below because the goal is an equality of sets.
<!--zh-->
**引理** (`sub`{.Agda}) 若公式 `a`{.Agda} 的键属于索引集，则在层化存在量化之下，表在该键处有条目。这是规格的全定义性一半，由 `Fr.total-out`{.Agda} 拆开。条目并未被选定，它只以层化存在量化的形式存在；下面这已经足够，因为目标是集合之间的等式。
<!--ja-->
**補題** (`sub`{.Agda}) 論理式 `a`{.Agda} の鍵が添字集合に属するなら、層化存在量化の下で、表はその鍵に項目をもつ。これは仕様の全域性の半分であり、`Fr.total-out`{.Agda} が展開する。項目は選ばれたものではなく、層化存在量化の形でのみ存在する。目標は集合の間の等式なので、以下ではそれで足りる。
<!--/-->


```agda
    sub : ∀ {n} (a : Formula Ab n) → (keyS W a) .fst ∈ᵗ Cv
        → ∥ Σ[ y₁ ∶ S ] pr ((keyS W a) .fst) (y₁ .fst) ∈ᵗ Tv ∥♯[ ℓ ]
    sub a a∈ = Fr.total-out hTot (keyS W a) a∈
```

<!--en-->
**Definition** (`Pinned`{.Agda}) A formula `ψ`{.Agda} is pinned when, if its key belongs to the index set, every entry of the table at that key has the satisfaction set `SatW ψ`{.Agda} as value. The comparison is between the underlying sets of the hierarchy. The theorem `pinned`{.Agda} below says that every formula is pinned.
<!--zh-->
**定义** (`Pinned`{.Agda}) 公式 `ψ`{.Agda} 被固定，是指：只要它的键属于索引集，表在该键处的每个条目的取值就是满足关系集 `SatW ψ`{.Agda}。比较发生在累积层级的[底层]{.gloss}集合之间。下面的定理 `pinned`{.Agda} 说每条公式都被固定。
<!--ja-->
**定義** (`Pinned`{.Agda}) 論理式 `ψ`{.Agda} が固定されているとは、その鍵が添字集合に属するなら、その鍵での表のどの項目の値も充足関係の集合 `SatW ψ`{.Agda} であることをいう。比較は累積階層の基礎となる集合の間で行う。下の定理 `pinned`{.Agda} は、すべての論理式が固定されていることを述べる。
<!--/-->


```agda
  Pinned : ∀ {n} (ψ : Formula Ab n) → Type (ℓ-suc ℓ)
  Pinned ψ = (keyS W ψ) .fst ∈ᵗ Cv
           → (y : S) → pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
```

<!--en-->
The induction is a recursion on the formula with ten cases, which fall into four patterns: the binary connectives, the unbounded quantifiers, the bounded quantifiers and the atoms. Falsity has no components and is treated directly in `pinned`{.Agda}. Each of the four patterns is proved once as a private lemma, parameterized by the connective, the tag and the semantic bridge, and the cases of `pinned`{.Agda} instantiate them.
<!--zh-->
归纳是对公式作十种情形的递归，它们分成四种模式：二元联结词、无界量词、有界量词与原子公式。假没有成分，在 `pinned`{.Agda} 中直接处理。这四种模式各自作为一条私有引理证明一次，以联结词、标签和语义桥接为参数，`pinned`{.Agda} 的各个情形再把它们实例化。
<!--ja-->
帰納法は論理式に関する十の場合を持つ再帰であり、それらは四つの型に分かれる。二項結合子、非有界量化子、有界量化子、原子論理式である。偽は成分をもたず、`pinned`{.Agda} の中で直接扱う。四つの型はそれぞれ、結合子、タグ、意味論的な橋渡しをパラメータとする非公開の補題として一度だけ証明され、`pinned`{.Agda} の各場合がそれらを具体化する。
<!--/-->


```agda
  private
```

<!--en-->
The payload of a code is needed as an element of `S`{.Agda}, not only as a set of the hierarchy. The code of `ψ`{.Agda} is a constructible pair, and `sndS`{.Agda} returns its second component together with a certificate of constructibility.
<!--zh-->
码的载荷需要作为 `S`{.Agda} 的元素，而不仅是[层级]{.term-ref #hierarchy}的集合。`ψ`{.Agda} 的码是可构造的有序对，`sndS`{.Agda} 返回它的第二分量及其可构造性证书。
<!--ja-->
符号のペイロードは、累積階層の集合としてだけでなく、`S`{.Agda} の要素として必要になる。`ψ`{.Agda} の符号は構成可能な順序対であり、`sndS`{.Agda} はその第二成分を構成可能性の証明書とともに返す。
<!--/-->


```agda
    payS : ∀ {n} (ψ : Formula Ab n) (k : ℕ) (r : V♯) → cd ψ ≡ pr (# k) r → S
    payS ψ k r e = sndS (codeS W ψ) (# k) r e
```

<!--en-->
**Lemma** (`binCase`{.Agda}) The first pattern is a binary connective: conjunction, disjunction or implication. The lemma takes the connective `op`{.Agda} on formulas over `S`{.Agda}, which the clause uses, the corresponding connective `opA`{.Agda} on formulas over the alphabet, a tag `k`{.Agda} and two formulas `a`{.Agda} and `b`{.Agda}. The equation `code`{.Agda} says that the code of `opA a b`{.Agda} is the pair of the tag numeral and the pair of the two subcodes, and `relIs`{.Agda} says that the relation of tag `k`{.Agda} is `R.binRel op`{.Agda}, the shape that the three binary connectives share.
<!--zh-->
**引理** (`binCase`{.Agda}) 第一种模式是二元联结词：合取、析取或蕴含。引理取子句所用的、`S`{.Agda} 上公式的联结词 `op`{.Agda}，字母表上公式的对应联结词 `opA`{.Agda}，一个标签 `k`{.Agda}，以及两条公式 `a`{.Agda} 与 `b`{.Agda}。等式 `code`{.Agda} 说 `opA a b`{.Agda} 的码是标签数码与两个子码之对所成的对，`relIs`{.Agda} 说标签 `k`{.Agda} 的关系是 `R.binRel op`{.Agda}，即三个二元联结词共用的形状。
<!--ja-->
**補題** (`binCase`{.Agda}) 一つ目の型は二項結合子、すなわち連言、選言、含意である。補題は、節が使う `S`{.Agda} 上の論理式の結合子 `op`{.Agda}、アルファベット上の論理式の対応する結合子 `opA`{.Agda}、タグ `k`{.Agda}、二つの論理式 `a`{.Agda} と `b`{.Agda} を取る。等式 `code`{.Agda} は、`opA a b`{.Agda} の符号がタグの数項と二つの部分符号の対との対であることを述べ、`relIs`{.Agda} は、タグ `k`{.Agda} の関係が三つの二項結合子に共通の形 `R.binRel op`{.Agda} であることを述べる。
<!--/-->


```agda
    binCase : ∀ {n} (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
              (opA : Formula Ab n → Formula Ab n → Formula Ab n) (k : Fin 10)
              (a b : Formula Ab n) (code : cd (opA a b) ≡ pr (# (toℕ k)) (pr (cd a) (cd b)))
              (relIs : R.relN (toℕ k) ≡ R.binRel op)
              (bridge : ∀ {j} (env : Vec S j) (y₁ y₂ : Fin j)
```

<!--en-->
The semantic input is `bridge`{.Agda}. If two positions `y₁`{.Agda} and `y₂`{.Agda} of an environment hold the satisfaction sets of `a`{.Agda} and `b`{.Agda}, then `SatW (opA a b)`{.Agda} has, over the environments of length `n`{.Agda}, the extension "in the first set `op`{.Agda} in the second set", where `op`{.Agda} reads as conjunction, disjunction or implication. In the preceding chapter these are `andBridge`{.Agda}, `orBridge`{.Agda} and `impBridge`{.Agda}. The closure hypothesis `cl2`{.Agda} gives the keys of `a`{.Agda} and `b`{.Agda} from the key of `opA a b`{.Agda}.
<!--zh-->
语义输入是 `bridge`{.Agda}：若环境的两个位置 `y₁`{.Agda} 与 `y₂`{.Agda} 分别保存 `a`{.Agda} 与 `b`{.Agda} 的满足关系集，则 `SatW (opA a b)`{.Agda} 在长度为 `n`{.Agda} 的环境上的外延是「属于第一个集合 `op`{.Agda} 属于第二个集合」，其中 `op`{.Agda} 依次读作合取、析取与蕴含。在上一章中它们就是 `andBridge`{.Agda}、`orBridge`{.Agda} 与 `impBridge`{.Agda}。封闭性假设 `cl2`{.Agda} 由 `opA a b`{.Agda} 的键给出 `a`{.Agda} 与 `b`{.Agda} 的键。
<!--ja-->
意味論的な入力は `bridge`{.Agda} である。環境の二つの位置 `y₁`{.Agda} と `y₂`{.Agda} が `a`{.Agda} と `b`{.Agda} の充足関係の集合を保持するなら、`SatW (opA a b)`{.Agda} の、長さ `n`{.Agda} の環境の上での外延は「第一の集合に属する `op`{.Agda} 第二の集合に属する」であり、`op`{.Agda} は順に連言、選言、含意と読む。前章ではこれらが `andBridge`{.Agda}、`orBridge`{.Agda}、`impBridge`{.Agda} である。閉性の仮定 `cl2`{.Agda} は、`opA a b`{.Agda} の鍵から `a`{.Agda} と `b`{.Agda} の鍵を与える。
<!--/-->


```agda
                      → (lookup y₁ env) .fst ≡ (SatW a) .fst → (lookup y₂ env) .fst ≡ (SatW b) .fst
                      → ExtFact ((SatW (opA a b)) .fst) ((envSet W n) .fst)
                          (λ z → ⟨ (z ∷ env) ⊨̃ op (var i0 ∈̇ var (suc y₁)) (var i0 ∈̇ var (suc y₂)) ⟩♯))
            → (cl2 : (keyS W (opA a b)) .fst ∈ᵗ Cv
                   → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv)
```

<!--en-->
Given the induction hypotheses that `a`{.Agda} and `b`{.Agda} are pinned, the conclusion is that `opA a b`{.Agda} is pinned. **Proof** Let the key of `opA a b`{.Agda} lie in the index set, and let `y`{.Agda} be an entry at this key. The totality lemma `sub`{.Agda} gives entries `y₁`{.Agda} and `y₂`{.Agda} at the keys of `a`{.Agda} and `b`{.Agda}, numbered in the order of the two subformulas, while the entry `y`{.Agda} of the formula itself has no subscript. The relation of tag `k`{.Agda} then gives a statement about `y`{.Agda}. All three are sheaf existentials. The goal is a path between two sets of the hierarchy, and `recPath`{.Agda} eliminates a sheaf existential into such a goal, so the three can be opened in turn.
<!--zh-->
由 `a`{.Agda} 与 `b`{.Agda} 被固定这一归纳假设，要证明 `opA a b`{.Agda} 被固定。**证明** 设 `opA a b`{.Agda} 的键属于索引集，`y`{.Agda} 是该键处的一个条目。全定义性引理 `sub`{.Agda} 给出 `a`{.Agda} 与 `b`{.Agda} 的键处的条目 `y₁`{.Agda} 与 `y₂`{.Agda}，下标按两个子公式的次序编号，公式本身的条目 `y`{.Agda} 不带下标。标签 `k`{.Agda} 的关系便给出关于 `y`{.Agda} 的一条陈述。这三者都是层化存在量化。目标是累积层级的两个集合之间的路径，而 `recPath`{.Agda} 正能把层化存在量化消去到这样的目标，所以可以依次打开这三者。
<!--ja-->
`a`{.Agda} と `b`{.Agda} が固定されているという帰納法の仮定から、`opA a b`{.Agda} が固定されていることを示す。**証明** `opA a b`{.Agda} の鍵が添字集合に属するとし、`y`{.Agda} をその鍵での項目とする。全域性の補題 `sub`{.Agda} が `a`{.Agda} と `b`{.Agda} の鍵での項目 `y₁`{.Agda} と `y₂`{.Agda} を与える。添字は二つの部分式の順に付けた番号であり、論理式自身の項目 `y`{.Agda} には添字を付けない。タグ `k`{.Agda} の関係が `y`{.Agda} についての主張を与える。この三つはいずれも層化存在量化である。目標は累積階層の二つの集合の間のパスであり、`recPath`{.Agda} はまさにそのような目標へ層化存在量化を消去できるので、三つを順に開ける。
<!--/-->


```agda
            → Pinned a → Pinned b → Pinned (opA a b)
    binCase {n} op opA k a b code relIs bridge cl2 ia ib c∈ y mem =
      recPath _ _ (λ { (y₁ , mem₁) → recPath _ _ (λ { (y₂ , mem₂) →
        recPath _ _
          (λ { (s , s₁ , e₁ , s₂ , e₂ , ext) →
```

<!--en-->
Innermost, the relation provides the extension `ext`{.Agda} of the value `y`{.Agda} over the environment set, in the environment `env`{.Agda}, which extends `K.δ12`{.Agda} by the eleven elements over which the relation `R.binRel op`{.Agda} quantifies. Write `P`{.Agda} for the condition it states. By the induction hypotheses `ia`{.Agda} and `ib`{.Agda}, the entries `y₁`{.Agda} and `y₂`{.Agda}, at the positions `i4`{.Agda} and `i0`{.Agda} of `env`{.Agda}, are the satisfaction sets of `a`{.Agda} and `b`{.Agda}, so `bridge`{.Agda} gives the same extension for `SatW (opA a b)`{.Agda}. Two sets with the same extension over `envSet W n`{.Agda} are equal by `ext-unique`{.Agda}, and this is the goal.
<!--zh-->
最内层，关系给出取值 `y`{.Agda} 在环境集上的外延 `ext`{.Agda}，所在的环境是 `env`{.Agda}，它在 `K.δ12`{.Agda} 之上添加关系 `R.binRel op`{.Agda} 所量化的十一个元素。把它所陈述的条件记为 `P`{.Agda}。由归纳假设 `ia`{.Agda} 与 `ib`{.Agda}，位于 `env`{.Agda} 的位置 `i4`{.Agda} 与 `i0`{.Agda} 的条目 `y₁`{.Agda} 与 `y₂`{.Agda} 就是 `a`{.Agda} 与 `b`{.Agda} 的满足关系集，因此 `bridge`{.Agda} 为 `SatW (opA a b)`{.Agda} 给出相同的外延。在 `envSet W n`{.Agda} 上具有相同外延的两个集合由 `ext-unique`{.Agda} 相等，这就是目标。
<!--ja-->
最も内側では、関係が、値 `y`{.Agda} の環境の集合の上での外延 `ext`{.Agda} を与える。それは環境 `env`{.Agda} での主張であり、`env`{.Agda} は `K.δ12`{.Agda} に、関係 `R.binRel op`{.Agda} が量化する十一個の要素を加えたものである。その主張する条件を `P`{.Agda} と書く。帰納法の仮定 `ia`{.Agda} と `ib`{.Agda} により、`env`{.Agda} の位置 `i4`{.Agda} と `i0`{.Agda} にある項目 `y₁`{.Agda} と `y₂`{.Agda} は `a`{.Agda} と `b`{.Agda} の充足関係の集合なので、`bridge`{.Agda} は `SatW (opA a b)`{.Agda} に同じ外延を与える。`envSet W n`{.Agda} の上で同じ外延をもつ二つの集合は `ext-unique`{.Agda} により等しく、これが目標である。
<!--/-->


```agda
            let env = y₂ ∷ keyS W b ∷ s₂ ∷ e₂ ∷ y₁ ∷ keyS W a ∷ s₁ ∷ e₁ ∷ codeS W b ∷ codeS W a ∷ s ∷ K.δ12
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨̃ R.binBody op ⟩♯
            in ext-unique y (SatW (opA a b)) (envSet W n) P ext
                 (bridge env i4 i0 (ia (cl2 c∈ .fst) y₁ mem₁) (ib (cl2 c∈ .snd) y₂ mem₂)) })
```

<!--en-->
The extension is read off by `K.RR.bin-out`{.Agda} from `K.rel`{.Agda}, transported along `relIs`{.Agda} to the shape `R.binRel op`{.Agda}, at the child entries `y₁`{.Agda} and `y₂`{.Agda}. The equations it asks about the keys and the codes hold by `refl`{.Agda}. The two child entries themselves are those that `sub a`{.Agda} and `sub b`{.Agda} produce from the closure statements `cl2 c∈`{.Agda}.
<!--zh-->
取出外延的是 `K.RR.bin-out`{.Agda}：它在子条目 `y₁`{.Agda} 与 `y₂`{.Agda} 处，读取沿 `relIs`{.Agda} 传输到形状 `R.binRel op`{.Agda} 的 `K.rel`{.Agda}。它所要求的关于键与码的等式由 `refl`{.Agda} 给出。两个子条目本身，则由 `sub a`{.Agda} 与 `sub b`{.Agda} 从封闭性陈述 `cl2 c∈`{.Agda} 产生。
<!--ja-->
外延を取り出すのは `K.RR.bin-out`{.Agda} である。それは、子の項目 `y₁`{.Agda} と `y₂`{.Agda} において、`relIs`{.Agda} に沿って形 `R.binRel op`{.Agda} に輸送した `K.rel`{.Agda} を読む。鍵と符号について要求される等式は `refl`{.Agda} で与えられる。二つの子の項目そのものは、`sub a`{.Agda} と `sub b`{.Agda} が閉性の主張 `cl2 c∈`{.Agda} から作るものである。
<!--/-->


```agda
          (K.RR.bin-out op (subst (λ φ → ⟨ K.δ12 ⊨̃ φ ⟩♯) relIs K.rel)
             (codeS W a) (codeS W b) (keyS W a) y₁ (keyS W b) y₂ refl mem₁ refl mem₂ refl) })
        (sub b (cl2 c∈ .snd)) })
        (sub a (cl2 c∈ .fst))
      where
```

<!--en-->
The module `K`{.Agda} is the instance of `Case`{.Agda} for the formula `opA a b`{.Agda}, with its payload read from the code by `payS`{.Agda}.
<!--zh-->
模块 `K`{.Agda} 是 `Case`{.Agda} 对公式 `opA a b`{.Agda} 的实例，它的载荷由 `payS`{.Agda} 从码中读出。
<!--ja-->
モジュール `K`{.Agda} は、論理式 `opA a b`{.Agda} についての `Case`{.Agda} の具体例であり、そのペイロードは `payS`{.Agda} によって符号から読み出される。
<!--/-->


```agda
      module K = Case (opA a b) k (payS (opA a b) (toℕ k) (pr (cd a) (cd b)) code) code c∈ y mem
```

<!--en-->
**Lemma** (`quCase`{.Agda}) The second pattern is an unbounded quantifier, existential or universal. Inside the clause such a quantifier is expressed by a bounded quantifier `q`{.Agda} of the object language over the carrier `W`{.Agda}, which takes a term, so `q`{.Agda} is `∃̇∈`{.Agda} or `∀̇∈`{.Agda}. The lemma takes `q`{.Agda}, the corresponding constructor `qA`{.Agda} on formulas over the alphabet, a tag `k`{.Agda} and a body `a`{.Agda} of the successor arity. The equation `code`{.Agda} says that the code of `qA a`{.Agda} is the pair of the tag numeral with the code of `a`{.Agda}, and `relIs`{.Agda} that the relation of tag `k`{.Agda} is `R.quRel q`{.Agda}.
<!--zh-->
**引理** (`quCase`{.Agda}) 第二种模式是无界量词，存在或全称。在子句里，这样的量词用对象语言中范围为载体 `W`{.Agda} 的有界量词 `q`{.Agda} 来表达，它接受一个词项，所以 `q`{.Agda} 是 `∃̇∈`{.Agda} 或 `∀̇∈`{.Agda}。引理取 `q`{.Agda}、字母表上公式的对应构造子 `qA`{.Agda}、一个标签 `k`{.Agda}，以及后继元数的主体 `a`{.Agda}。等式 `code`{.Agda} 说 `qA a`{.Agda} 的码是标签数码与 `a`{.Agda} 的码的有序对，`relIs`{.Agda} 说标签 `k`{.Agda} 的关系是 `R.quRel q`{.Agda}。
<!--ja-->
**補題** (`quCase`{.Agda}) 二つ目の型は非有界量化子、すなわち存在量化子と全称量化子である。節の中では、このような量化子は、台 `W`{.Agda} 上の対象言語の有界量化子 `q`{.Agda} によって表される。これは項を取るので、`q`{.Agda} は `∃̇∈`{.Agda} または `∀̇∈`{.Agda} である。補題は、`q`{.Agda}、アルファベット上の論理式の対応する構成子 `qA`{.Agda}、タグ `k`{.Agda}、後続アリティの本体 `a`{.Agda} を取る。等式 `code`{.Agda} は、`qA a`{.Agda} の符号がタグの数項と `a`{.Agda} の符号の順序対であることを述べ、`relIs`{.Agda} は、タグ `k`{.Agda} の関係が `R.quRel q`{.Agda} であることを述べる。
<!--/-->


```agda
    quCase : ∀ {n} (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
             (qA : Formula Ab (suc n) → Formula Ab n) (k : Fin 10)
             (a : Formula Ab (suc n)) (code : cd (qA a) ≡ pr (# (toℕ k)) (cd a))
             (relIs : R.relN (toℕ k) ≡ R.quRel q)
             (bridge : ∀ {j} (env : Vec S j) (wi y₁i : Fin j)
```

<!--en-->
The bridge says that if position `wi`{.Agda} holds `W`{.Agda} and position `y₁i`{.Agda} holds the satisfaction set of the body `a`{.Agda}, then `SatW (qA a)`{.Agda} is, over the environments of length `n`{.Agda}, the set of those `z`{.Agda} for which `q`{.Agda}, ranging over `W`{.Agda}, finds an `x`{.Agda} such that `z`{.Agda} extended by `x`{.Agda}, as stated by `consAtL`{.Agda}, lies in the set at `y₁i`{.Agda}. Closure now concerns the body alone: `cl1`{.Agda} gives the key of `a`{.Agda} from the key of `qA a`{.Agda}. The conclusion is that `qA a`{.Agda} is pinned if `a`{.Agda} is.
<!--zh-->
桥接说：若位置 `wi`{.Agda} 保存 `W`{.Agda}，位置 `y₁i`{.Agda} 保存主体 `a`{.Agda} 的满足关系集，则 `SatW (qA a)`{.Agda} 在长度为 `n`{.Agda} 的环境上，是这样的 `z`{.Agda} 之集：范围为 `W`{.Agda} 的 `q`{.Agda} 找到某个 `x`{.Agda}，使得 `z`{.Agda} 以 `x`{.Agda} 延拓所得的环境 (由 `consAtL`{.Agda} 陈述) 属于 `y₁i`{.Agda} 处的集合。封闭性现在只涉及主体：`cl1`{.Agda} 由 `qA a`{.Agda} 的键给出 `a`{.Agda} 的键。结论是：若 `a`{.Agda} 被固定，则 `qA a`{.Agda} 被固定。
<!--ja-->
橋渡しは次のことを述べる。位置 `wi`{.Agda} が `W`{.Agda} を保持し、位置 `y₁i`{.Agda} が本体 `a`{.Agda} の充足関係の集合を保持するなら、`SatW (qA a)`{.Agda} は、長さ `n`{.Agda} の環境の上で、`W`{.Agda} を動く `q`{.Agda} が、`z`{.Agda} を `x`{.Agda} で延長した環境 (`consAtL`{.Agda} が述べる) が `y₁i`{.Agda} の集合に属するような `x`{.Agda} を見つける、という `z`{.Agda} の集合である。閉性が今度は本体だけに関わる。`cl1`{.Agda} が `qA a`{.Agda} の鍵から `a`{.Agda} の鍵を与える。結論は、`a`{.Agda} が固定されていれば `qA a`{.Agda} も固定されているということである。
<!--/-->


```agda
                     → (lookup wi env) .fst ≡ Wv → (lookup y₁i env) .fst ≡ (SatW a) .fst
                     → ExtFact ((SatW (qA a)) .fst) ((envSet W n) .fst)
                         (λ z → ⟨ (z ∷ env) ⊨̃ q (var (suc wi)) (∃̇∈ (var (suc (suc y₁i))) (consAtL i0 i1 i2)) ⟩♯))
           → (cl1 : (keyS W (qA a)) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv)
           → Pinned a → Pinned (qA a)
```

<!--en-->
**Proof** There is a single subformula, the body. The entry `y₁`{.Agda} at its key comes from `sub`{.Agda} and `cl1`{.Agda}, and `K.RR.qu-out`{.Agda} reads the relation `R.quRel q`{.Agda} at this entry. The result is again a sheaf existential, of the containers `s`{.Agda} and `s'`{.Agda}, an element `e'`{.Agda} and the extension `ext`{.Agda} of `y`{.Agda}, in the environment `env`{.Agda} whose first element is the numeral `nn (suc n)`{.Agda} of the successor arity.
<!--zh-->
**证明** 只有一个子公式，即主体。它的键处的条目 `y₁`{.Agda} 来自 `sub`{.Agda} 与 `cl1`{.Agda}，`K.RR.qu-out`{.Agda} 在这个条目处读取关系 `R.quRel q`{.Agda}。结果又是一个层化存在量化，包含容器 `s`{.Agda} 与 `s'`{.Agda}、元素 `e'`{.Agda}，以及 `y`{.Agda} 在环境 `env`{.Agda} 中的外延 `ext`{.Agda}；`env`{.Agda} 的第一个元素是后继元数的数码 `nn (suc n)`{.Agda}。
<!--ja-->
**証明** 部分式は本体ただ一つである。その鍵での項目 `y₁`{.Agda} は `sub`{.Agda} と `cl1`{.Agda} から得られ、`K.RR.qu-out`{.Agda} がこの項目で関係 `R.quRel q`{.Agda} を読む。結果はやはり層化存在量化であり、容器 `s`{.Agda} と `s'`{.Agda}、要素 `e'`{.Agda}、そして環境 `env`{.Agda} での `y`{.Agda} の外延 `ext`{.Agda} からなる。`env`{.Agda} の最初の要素は後者アリティの数項 `nn (suc n)`{.Agda} である。
<!--/-->


```agda
    quCase {n} q qA k a code relIs bridge cl1 ia c∈ y mem =
      recPath _ _ (λ { (y₁ , mem₁) →
        recPath _ _
          (λ { (s , s' , e' , ext) →
            let env = nn (suc n) ∷ s' ∷ y₁ ∷ keyS W a ∷ s ∷ e' ∷ K.δ12
```

<!--en-->
With the condition `P`{.Agda} given by the body of the relation, `ext-unique`{.Agda} identifies `y`{.Agda} with `SatW (qA a)`{.Agda} as soon as `bridge`{.Agda} supplies the same extension. The position `sh 18 w`{.Agda}, the position `w`{.Agda} moved past the 18 elements added to `γ`{.Agda}, holds `W`{.Agda} by `qw`{.Agda}, and position `i2`{.Agda} holds `y₁`{.Agda}, which is the satisfaction set of `a`{.Agda} by the induction hypothesis. The extension itself comes from `K.RR.qu-out`{.Agda} applied to the relation transported along `relIs`{.Agda}, and the entry for the body from `sub a`{.Agda}.
<!--zh-->
条件 `P`{.Agda} 由关系的主体给出，只要 `bridge`{.Agda} 提供相同的外延，`ext-unique`{.Agda} 就把 `y`{.Agda} 与 `SatW (qA a)`{.Agda} 等同起来。位置 `sh 18 w`{.Agda}，即移过添加到 `γ`{.Agda} 的 18 个元素之后的位置 `w`{.Agda}，由 `qw`{.Agda} 保存 `W`{.Agda}；位置 `i2`{.Agda} 保存 `y₁`{.Agda}，由归纳假设它就是 `a`{.Agda} 的满足关系集。外延本身来自对沿 `relIs`{.Agda} 传输的关系应用 `K.RR.qu-out`{.Agda}，主体的条目则来自 `sub a`{.Agda}。
<!--ja-->
条件 `P`{.Agda} が関係の本体で与えられるとき、`bridge`{.Agda} が同じ外延を与えれば、`ext-unique`{.Agda} が `y`{.Agda} と `SatW (qA a)`{.Agda} を同一視する。位置 `sh 18 w`{.Agda}、すなわち `γ`{.Agda} に加えられた 18 個の要素の分だけ移した位置 `w`{.Agda} は `qw`{.Agda} により `W`{.Agda} を保持し、位置 `i2`{.Agda} は `y₁`{.Agda} を保持する。帰納法の仮定により、これは `a`{.Agda} の充足関係の集合である。外延そのものは、`relIs`{.Agda} に沿って輸送した関係に `K.RR.qu-out`{.Agda} を適用して得られ、本体の項目は `sub a`{.Agda} から得られる。
<!--/-->


```agda
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨̃ R.quBody q ⟩♯
            in ext-unique y (SatW (qA a)) (envSet W n) P ext (bridge env (sh 18 w) i2 qw (ia (cl1 c∈) y₁ mem₁)) })
          (K.RR.qu-out q (subst (λ φ → ⟨ K.δ12 ⊨̃ φ ⟩♯) relIs K.rel) (keyS W a) y₁ (nn (suc n)) mem₁ refl refl) })
        (sub a (cl1 c∈))
```

<!--en-->
The module `K`{.Agda} is again the instance of `Case`{.Agda}, here for `qA a`{.Agda}.
<!--zh-->
模块 `K`{.Agda} 同样是 `Case`{.Agda} 的实例，这里针对 `qA a`{.Agda}。
<!--ja-->
モジュール `K`{.Agda} もやはり `Case`{.Agda} の具体例であり、ここでは `qA a`{.Agda} についてのものである。
<!--/-->


```agda
      where
      module K = Case (qA a) k (payS (qA a) (toℕ k) (cd a) code) code c∈ y mem
```

<!--en-->
**Lemma** (`bqCase`{.Agda}) The third pattern is a bounded quantifier `∀̇∈ t a`{.Agda} or `∃̇∈ t a`{.Agda}. The clause expresses it with a quantifier `q`{.Agda} over `W`{.Agda} and a connective `op`{.Agda}: implication for the universal quantifier and conjunction for the existential one. The lemma takes the constructor `qA`{.Agda} on formulas over the alphabet, a tag `k`{.Agda}, a term `t`{.Agda} and a body `a`{.Agda} of the successor arity. The equation `code`{.Agda} says that the code of `qA t a`{.Agda} is the pair of the tag numeral with the pair of the code of `t`{.Agda} and the code of `a`{.Agda}, and `relIs`{.Agda} that the relation of tag `k`{.Agda} is `R.bqRel q op`{.Agda}.
<!--zh-->
**引理** (`bqCase`{.Agda}) 第三种模式是有界量词 `∀̇∈ t a`{.Agda} 或 `∃̇∈ t a`{.Agda}。子句用范围为 `W`{.Agda} 的量词 `q`{.Agda} 与联结词 `op`{.Agda} 来表达它：全称量词用蕴含，存在量词用合取。引理取字母表上公式的构造子 `qA`{.Agda}、一个标签 `k`{.Agda}、一个词项 `t`{.Agda}，以及后继元数的主体 `a`{.Agda}。等式 `code`{.Agda} 说 `qA t a`{.Agda} 的码是标签数码与 `t`{.Agda} 的码和 `a`{.Agda} 的码之对所成的对，`relIs`{.Agda} 说标签 `k`{.Agda} 的关系是 `R.bqRel q op`{.Agda}。
<!--ja-->
**補題** (`bqCase`{.Agda}) 三つ目の型は有界量化子 `∀̇∈ t a`{.Agda} と `∃̇∈ t a`{.Agda} である。節はこれを、`W`{.Agda} 上の量化子 `q`{.Agda} と結合子 `op`{.Agda} で表す。全称量化子には含意、存在量化子には連言を用いる。補題は、アルファベット上の論理式の構成子 `qA`{.Agda}、タグ `k`{.Agda}、項 `t`{.Agda}、後続アリティの本体 `a`{.Agda} を取る。等式 `code`{.Agda} は、`qA t a`{.Agda} の符号がタグの数項と、`t`{.Agda} の符号と `a`{.Agda} の符号の対との対であることを述べ、`relIs`{.Agda} は、タグ `k`{.Agda} の関係が `R.bqRel q op`{.Agda} であることを述べる。
<!--/-->


```agda
    bqCase : ∀ {n} (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
             (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
             (qA : Term Ab n → Formula Ab (suc n) → Formula Ab n) (k : Fin 10)
             (t : Term Ab n) (a : Formula Ab (suc n)) (code : cd (qA t a) ≡ pr (# (toℕ k)) (pr (ct t) (cd a)))
             (relIs : R.relN (toℕ k) ≡ R.bqRel q op)
```

<!--en-->
The clause cannot refer to the term `t`{.Agda} directly. It receives the code of `t`{.Agda} and evaluates it with the formula `tmIs`{.Agda}, which uses the numerals 0 and 1 to tell the code of a constant from the code of a variable. The formula `body`{.Agda}, parameterized by the positions `wi`{.Agda} of `W`{.Agda}, `ti`{.Agda} of the term code, `y₁i`{.Agda} of the satisfaction set of the body, and `N0i`{.Agda}, `N1i`{.Agda} of the two numerals, is the inner formula of the clause, and `bodyIs`{.Agda} unfolds it. The quantifier `q`{.Agda} finds the value of the term by `tmIs`{.Agda}, the connective `op`{.Agda} passes to a second `q`{.Agda} over the members `x`{.Agda} of that value, and for each such `x`{.Agda} the environment extended by `x`{.Agda} lies in the set at `y₁i`{.Agda}.
<!--zh-->
子句不能直接指称词项 `t`{.Agda}。它接收 `t`{.Agda} 的码，并用公式 `tmIs`{.Agda} 求值；`tmIs`{.Agda} 用数码 0 与 1 区分常元的码与变元的码。公式 `body`{.Agda} 以 `W`{.Agda} 的位置 `wi`{.Agda}、词项码的位置 `ti`{.Agda}、主体的满足关系集的位置 `y₁i`{.Agda}，以及两个数码的位置 `N0i`{.Agda} 与 `N1i`{.Agda} 为参数，是子句的内层公式，`bodyIs`{.Agda} 把它展开。量词 `q`{.Agda} 借 `tmIs`{.Agda} 找到词项的值，联结词 `op`{.Agda} 过渡到对该值的成员 `x`{.Agda} 所作的第二个 `q`{.Agda}，而对每个这样的 `x`{.Agda}，以 `x`{.Agda} 延拓的环境属于 `y₁i`{.Agda} 处的集合。
<!--ja-->
節は項 `t`{.Agda} を直接指すことができない。節は `t`{.Agda} の符号を受け取り、論理式 `tmIs`{.Agda} で評価する。`tmIs`{.Agda} は数項 0 と 1 を使って、定数の符号と変数の符号を区別する。論理式 `body`{.Agda} は、`W`{.Agda} の位置 `wi`{.Agda}、項の符号の位置 `ti`{.Agda}、本体の充足関係の集合の位置 `y₁i`{.Agda}、二つの数項の位置 `N0i`{.Agda} と `N1i`{.Agda} をパラメータとし、節の内側の論理式であり、`bodyIs`{.Agda} がそれを展開する。量化子 `q`{.Agda} が `tmIs`{.Agda} によって項の値を見つけ、結合子 `op`{.Agda} がその値の要素 `x`{.Agda} についての二つ目の `q`{.Agda} へ進み、そのような各 `x`{.Agda} に対して、`x`{.Agda} で延長した環境が `y₁i`{.Agda} の集合に属する。
<!--/-->


```agda
             (body : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Fin j → Formula S (1 + j))
             (bodyIs : ∀ {j} (wi ti y₁i N0i N1i : Fin j)
                     → body wi ti y₁i N0i N1i
                     ≡ q (var (suc wi)) (op (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)))
                         (q (var (suc (suc wi))) (op (var i0 ∈̇ var i1) (∃̇∈ (var (suc (suc (suc y₁i)))) (consAtL i0 i1 i3))))))
```

<!--en-->
The bridge for this pattern assumes that the five positions hold what their names promise: `W`{.Agda}, the code `ct t`{.Agda}, the satisfaction set of `a`{.Agda}, and the numerals 0 and 1. It concludes that `SatW (qA t a)`{.Agda} has, over the environments of length `n`{.Agda}, the extension given by `body`{.Agda}. As for the unbounded quantifiers, closure concerns the body alone, through `cl1`{.Agda}. The term `t`{.Agda} is evaluated inside the clause, so its code need not belong to the index set.
<!--zh-->
这种模式的桥接假设五个位置保存的正是其名称所承诺的东西：`W`{.Agda}、码 `ct t`{.Agda}、`a`{.Agda} 的满足关系集，以及数码 0 与 1。它的结论是：`SatW (qA t a)`{.Agda} 在长度为 `n`{.Agda} 的环境上具有由 `body`{.Agda} 给出的外延。与无界量词一样，封闭性只涉及主体，通过 `cl1`{.Agda}。词项 `t`{.Agda} 在子句内部求值，所以它的码不必属于索引集。
<!--ja-->
この型の橋渡しは、五つの位置がその名前の約束するものを保持すると仮定する。すなわち `W`{.Agda}、符号 `ct t`{.Agda}、`a`{.Agda} の充足関係の集合、そして数項 0 と 1 である。結論は、`SatW (qA t a)`{.Agda} が、長さ `n`{.Agda} の環境の上で `body`{.Agda} の与える外延をもつことである。非有界量化子と同様に、閉性は `cl1`{.Agda} を通して本体だけに関わる。項 `t`{.Agda} は節の内部で評価されるので、その符号が添字集合に属する必要はない。
<!--/-->


```agda
             (bridge : ∀ {j} (env : Vec S j) (wi ti y₁i N0i N1i : Fin j)
                     → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup y₁i env) .fst ≡ (SatW a) .fst
                     → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                     → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ body wi ti y₁i N0i N1i ⟩♯))
           → (cl1 : (keyS W (qA t a)) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv)
```

<!--en-->
The conclusion is that `qA t a`{.Agda} is pinned if `a`{.Agda} is. **Proof** As before, the only subformula is the body. The entry `y₁`{.Agda} at its key comes from `sub`{.Agda} and `cl1`{.Agda}, and `K.RR.bq-out`{.Agda} yields, under a further sheaf existential, the containers `s`{.Agda}, `s₁`{.Agda} and `s'`{.Agda}, an element `e'`{.Agda} and the extension `ext`{.Agda} of `y`{.Agda}.
<!--zh-->
结论是：若 `a`{.Agda} 被固定，则 `qA t a`{.Agda} 被固定。**证明** 与前面一样，唯一的子公式是主体。它的键处的条目 `y₁`{.Agda} 来自 `sub`{.Agda} 与 `cl1`{.Agda}，`K.RR.bq-out`{.Agda} 则在又一个层化存在量化之下给出容器 `s`{.Agda}、`s₁`{.Agda}、`s'`{.Agda}，元素 `e'`{.Agda}，以及 `y`{.Agda} 的外延 `ext`{.Agda}。
<!--ja-->
結論は、`a`{.Agda} が固定されていれば `qA t a`{.Agda} も固定されているということである。**証明** 先ほどと同じく、部分式は本体だけである。その鍵での項目 `y₁`{.Agda} は `sub`{.Agda} と `cl1`{.Agda} から得られ、`K.RR.bq-out`{.Agda} は、もう一つの層化存在量化の下で、容器 `s`{.Agda}、`s₁`{.Agda}、`s'`{.Agda}、要素 `e'`{.Agda}、`y`{.Agda} の外延 `ext`{.Agda} を与える。
<!--/-->


```agda
           → Pinned a → Pinned (qA t a)
    bqCase {n} q op qA k t a code relIs body bodyIs bridge cl1 ia c∈ y mem =
      recPath _ _ (λ { (y₁ , mem₁) →
        recPath _ _
          (λ { (s , s₁ , s' , e' , ext) →
```

<!--en-->
The environment `env`{.Agda} now also contains the payload components `tS`{.Agda}, the code of `t`{.Agda} as an element of `S`{.Agda}, and `codeS W a`{.Agda}. The condition `P`{.Agda} is the body `R.bqBody q op`{.Agda} of the relation, whereas `bridge`{.Agda} speaks of `body`{.Agda} at the five positions. The equation `bodyIs`{.Agda} identifies the two, and `subst`{.Agda} transports the extension of `SatW (qA t a)`{.Agda} supplied by `bridge`{.Agda} along it.
<!--zh-->
环境 `env`{.Agda} 现在还包含载荷的分量 `tS`{.Agda}，即作为 `S`{.Agda} 的元素的 `t`{.Agda} 的码，以及 `codeS W a`{.Agda}。条件 `P`{.Agda} 是关系的主体 `R.bqBody q op`{.Agda}，而 `bridge`{.Agda} 谈论的是五个位置上的 `body`{.Agda}。等式 `bodyIs`{.Agda} 把两者等同起来，`subst`{.Agda} 再沿它传输 `bridge`{.Agda} 所给出的 `SatW (qA t a)`{.Agda} 的外延。
<!--ja-->
環境 `env`{.Agda} には今度はペイロードの成分も含まれる。`S`{.Agda} の要素としての `t`{.Agda} の符号 `tS`{.Agda} と `codeS W a`{.Agda} である。条件 `P`{.Agda} は関係の本体 `R.bqBody q op`{.Agda} であるが、`bridge`{.Agda} は五つの位置での `body`{.Agda} について述べる。等式 `bodyIs`{.Agda} が両者を同一視し、`subst`{.Agda} がそれに沿って、`bridge`{.Agda} が与える `SatW (qA t a)`{.Agda} の外延を輸送する。
<!--/-->


```agda
            let env = nn (suc n) ∷ s' ∷ y₁ ∷ keyS W a ∷ s₁ ∷ e' ∷ codeS W a ∷ tS ∷ s ∷ K.δ12
                P : S → Type (ℓ-suc ℓ)
                P z = ⟨ (z ∷ env) ⊨̃ R.bqBody q op ⟩♯
            in ext-unique y (SatW (qA t a)) (envSet W n) P ext
                 (subst (λ φ → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ φ ⟩♯))
```

<!--en-->
The five positions are as follows. The position `sh 21 w`{.Agda} holds `W`{.Agda} by `qw`{.Agda}. The position `i7`{.Agda} holds the code of `t`{.Agda} by `refl`{.Agda}, because `tS`{.Agda} is defined as the first component of the payload. The position `i2`{.Agda} holds `y₁`{.Agda}, the satisfaction set of `a`{.Agda} by the induction hypothesis. The two numeral positions hold 0 and 1 by the tag hypothesis `tg`{.Agda}. The extension is read from the relation by `K.RR.bq-out`{.Agda}, and the entry for the body comes from `sub a`{.Agda}.
<!--zh-->
五个位置如下。位置 `sh 21 w`{.Agda} 由 `qw`{.Agda} 保存 `W`{.Agda}。位置 `i7`{.Agda} 由 `refl`{.Agda} 保存 `t`{.Agda} 的码，因为 `tS`{.Agda} 被定义为载荷的第一分量。位置 `i2`{.Agda} 保存 `y₁`{.Agda}，由归纳假设它是 `a`{.Agda} 的满足关系集。两个数码位置由标签假设 `tg`{.Agda} 保存 0 与 1。外延由 `K.RR.bq-out`{.Agda} 从关系中读出，主体的条目来自 `sub a`{.Agda}。
<!--ja-->
五つの位置は次のとおりである。位置 `sh 21 w`{.Agda} は `qw`{.Agda} により `W`{.Agda} を保持する。位置 `i7`{.Agda} は `refl`{.Agda} により `t`{.Agda} の符号を保持する。`tS`{.Agda} がペイロードの第一成分として定義されているからである。位置 `i2`{.Agda} は `y₁`{.Agda} を保持し、帰納法の仮定によりこれは `a`{.Agda} の充足関係の集合である。二つの数項の位置は、タグの仮定 `tg`{.Agda} により 0 と 1 を保持する。外延は `K.RR.bq-out`{.Agda} が関係から読み出し、本体の項目は `sub a`{.Agda} から得られる。
<!--/-->


```agda
                    (bodyIs (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)))
                    (bridge env (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)) qw refl (ia (cl1 c∈) y₁ mem₁) (tg f0) (tg f1))) })
          (K.RR.bq-out q op (subst (λ φ → ⟨ K.δ12 ⊨̃ φ ⟩♯) relIs K.rel) tS (codeS W a) (keyS W a) y₁ (nn (suc n)) refl mem₁ refl refl) })
        (sub a (cl1 c∈))
      where
```

<!--en-->
The payload of the code of `qA t a`{.Agda} is the pair of the code of `t`{.Agda} and the code of `a`{.Agda}. The element `rS`{.Agda} is this payload in `S`{.Agda}, and `tS`{.Agda}, obtained by `fstS`{.Agda}, is its first component, the code of the term together with its certificate. The module `K`{.Agda} is the instance of `Case`{.Agda} for `qA t a`{.Agda}.
<!--zh-->
`qA t a`{.Agda} 的码的载荷是 `t`{.Agda} 的码与 `a`{.Agda} 的码的有序对。元素 `rS`{.Agda} 是这个载荷在 `S`{.Agda} 中的版本，由 `fstS`{.Agda} 得到的 `tS`{.Agda} 是它的第一分量，即词项的码连同它的证书。模块 `K`{.Agda} 是 `Case`{.Agda} 对 `qA t a`{.Agda} 的实例。
<!--ja-->
`qA t a`{.Agda} の符号のペイロードは、`t`{.Agda} の符号と `a`{.Agda} の符号の順序対である。要素 `rS`{.Agda} はこのペイロードを `S`{.Agda} の中で表したものであり、`fstS`{.Agda} で得られる `tS`{.Agda} はその第一成分、すなわち項の符号とその証明書である。モジュール `K`{.Agda} は `qA t a`{.Agda} についての `Case`{.Agda} の具体例である。
<!--/-->


```agda
      rS : S
      rS = payS (qA t a) (toℕ k) (pr (ct t) (cd a)) code
      tS : S
      tS = fstS rS (ct t) (cd a) refl
      module K = Case (qA t a) k rS code c∈ y mem
```

<!--en-->
**Lemma** (`atomCase`{.Agda}) The last pattern consists of the atoms `t ∈̇ u`{.Agda} and `t ≐ u`{.Agda}. An atom has no subformula, so neither an induction hypothesis nor closure is involved, and the clause alone determines the value. The lemma takes the atom constructor `opA`{.Agda}, a tag `k`{.Agda} and two terms `t`{.Agda} and `u`{.Agda}. The equation `code`{.Agda} says that the code of `opA t u`{.Agda} is the pair of the tag numeral with the pair of the two term codes. The clause evaluates both terms and tests an atomic formula `rel`{.Agda} on their values, and `relIs`{.Agda} identifies the resulting relation with the relation of tag `k`{.Agda}.
<!--zh-->
**引理** (`atomCase`{.Agda}) 最后一种模式是原子公式 `t ∈̇ u`{.Agda} 与 `t ≐ u`{.Agda}。原子公式没有子公式，所以既不涉及归纳假设，也不涉及封闭性，子句本身就确定取值。引理取原子公式的构造子 `opA`{.Agda}、一个标签 `k`{.Agda} 和两个词项 `t`{.Agda}、`u`{.Agda}。等式 `code`{.Agda} 说 `opA t u`{.Agda} 的码是标签数码与两个词项码之对所成的对。子句对两个词项求值，并在它们的值上检验原子公式 `rel`{.Agda}，`relIs`{.Agda} 把由此得到的关系与标签 `k`{.Agda} 的关系等同起来。
<!--ja-->
**補題** (`atomCase`{.Agda}) 最後の型は原子論理式 `t ∈̇ u`{.Agda} と `t ≐ u`{.Agda} である。原子論理式は部分式をもたないので、帰納法の仮定も閉性も関わらず、節だけで値が定まる。補題は、原子論理式の構成子 `opA`{.Agda}、タグ `k`{.Agda}、二つの項 `t`{.Agda} と `u`{.Agda} を取る。等式 `code`{.Agda} は、`opA t u`{.Agda} の符号がタグの数項と二つの項の符号の対との対であることを述べる。節は二つの項を評価し、それらの値について原子論理式 `rel`{.Agda} を検査する。`relIs`{.Agda} は、こうして得られる関係をタグ `k`{.Agda} の関係と同一視する。
<!--/-->


```agda
    atomCase : ∀ {n} (opA : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j) (k : Fin 10)
               (t u : Term Ab n) (code : cd (opA t u) ≡ pr (# (toℕ k)) (pr (ct t) (ct u)))
               (rel : Formula S (18 + m))
               (relIs : R.relN (toℕ k) ≡ R.atomRel rel)
               (bridge : ∀ (env : Vec S (15 + m)) (wi ti ui N0i N1i : Fin (15 + m))
```

<!--en-->
The bridge assumes that, in an environment of length `15 + m`{.Agda}, the positions of `W`{.Agda}, of the two term codes and of the numerals 0 and 1 hold their values; this is the length of the environment in which the clause evaluates its terms. It concludes that `SatW (opA t u)`{.Agda} has the extension given by the body `atomEx`{.Agda} for `rel`{.Agda}. The conclusion of the lemma is that `opA t u`{.Agda} is pinned.
<!--zh-->
桥接假设在长度为 `15 + m`{.Agda} 的环境中，`W`{.Agda}、两个词项码以及数码 0 与 1 的位置保存着各自的值；这是子句对词项求值时所用环境的长度。它的结论是：`SatW (opA t u)`{.Agda} 具有由 `rel`{.Agda} 对应的主体 `atomEx`{.Agda} 给出的外延。引理的结论是 `opA t u`{.Agda} 被固定。
<!--ja-->
橋渡しは、長さ `15 + m`{.Agda} の環境で、`W`{.Agda}、二つの項の符号、数項 0 と 1 の位置がそれぞれの値を保持すると仮定する。これは、節が項を評価するときの環境の長さである。結論は、`SatW (opA t u)`{.Agda} が `rel`{.Agda} に対応する本体 `atomEx`{.Agda} の与える外延をもつことである。補題の結論は、`opA t u`{.Agda} が固定されているということである。
<!--/-->


```agda
                       → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup ui env) .fst ≡ ct u
                       → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                       → ExtFact ((SatW (opA t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ atomEx wi ti ui N0i N1i rel ⟩♯))
             → Pinned (opA t u)
    atomCase {n} opA k t u code rel relIs bridge c∈ y mem =
```

<!--en-->
**Proof** There are no children, so one sheaf existential remains: `K.RR.atom-out`{.Agda} provides the container `s`{.Agda} and the extension `ext`{.Agda} of `y`{.Agda} in the environment `env`{.Agda}, which extends `K.δ12`{.Agda} by the container and the two term codes `tS`{.Agda} and `uS`{.Agda}. The condition `P`{.Agda} is the body of the atomic relation.
<!--zh-->
**证明** 没有子条目，所以只剩一个层化存在量化：`K.RR.atom-out`{.Agda} 给出容器 `s`{.Agda} 与 `y`{.Agda} 在环境 `env`{.Agda} 中的外延 `ext`{.Agda}，`env`{.Agda} 在 `K.δ12`{.Agda} 之上添加容器与两个词项码 `tS`{.Agda}、`uS`{.Agda}。条件 `P`{.Agda} 是原子关系的主体。
<!--ja-->
**証明** 子の項目はないので、層化存在量化が一つだけ残る。`K.RR.atom-out`{.Agda} が容器 `s`{.Agda} と、環境 `env`{.Agda} での `y`{.Agda} の外延 `ext`{.Agda} を与える。`env`{.Agda} は `K.δ12`{.Agda} に、容器と二つの項の符号 `tS`{.Agda} と `uS`{.Agda} を加えたものである。条件 `P`{.Agda} は原子の関係の本体である。
<!--/-->


```agda
      recPath _ _
        (λ { (s , ext) →
          let env = uS ∷ tS ∷ s ∷ K.δ12
              P : S → Type (ℓ-suc ℓ)
              P z = ⟨ (z ∷ env) ⊨̃ R.atomBody rel ⟩♯
```

<!--en-->
Again `ext-unique`{.Agda} concludes, once `bridge`{.Agda} supplies the same extension for `SatW (opA t u)`{.Agda}. The positions hold what the bridge asks for: `W`{.Agda} at `sh 15 w`{.Agda} by `qw`{.Agda}, the codes of `t`{.Agda} and `u`{.Agda} at `i1`{.Agda} and `i0`{.Agda} by `refl`{.Agda}, and the numerals by `tg`{.Agda}. The extension is read from the relation by `K.RR.atom-out`{.Agda}.
<!--zh-->
同样由 `ext-unique`{.Agda} 收尾，只要 `bridge`{.Agda} 为 `SatW (opA t u)`{.Agda} 提供相同的外延。各位置保存桥接所要求的东西：`sh 15 w`{.Agda} 处由 `qw`{.Agda} 保存 `W`{.Agda}，`i1`{.Agda} 与 `i0`{.Agda} 处由 `refl`{.Agda} 保存 `t`{.Agda} 与 `u`{.Agda} 的码，数码则由 `tg`{.Agda} 保证。外延由 `K.RR.atom-out`{.Agda} 从关系中读出。
<!--ja-->
ここでも `ext-unique`{.Agda} が締めくくる。そのために `bridge`{.Agda} が `SatW (opA t u)`{.Agda} に同じ外延を与える。各位置は橋渡しの求めるものを保持する。`sh 15 w`{.Agda} では `qw`{.Agda} により `W`{.Agda} を、`i1`{.Agda} と `i0`{.Agda} では `refl`{.Agda} により `t`{.Agda} と `u`{.Agda} の符号を、数項は `tg`{.Agda} により保持する。外延は `K.RR.atom-out`{.Agda} が関係から読み出す。
<!--/-->


```agda
          in ext-unique y (SatW (opA t u)) (envSet W n) P ext
               (bridge env (sh 15 w) i1 i0 (sh 15 (N f0)) (sh 15 (N f1)) qw refl refl (tg f0) (tg f1)) })
        (K.RR.atom-out rel (subst (λ φ → ⟨ K.δ12 ⊨̃ φ ⟩♯) relIs K.rel) tS uS refl)
      where
      rS : S
```

<!--en-->
The payload of the code of an atom is the pair of the two term codes. The elements `rS`{.Agda}, `tS`{.Agda} and `uS`{.Agda} are the payload and its two components in `S`{.Agda}, and `K`{.Agda} is the instance of `Case`{.Agda} for `opA t u`{.Agda}.
<!--zh-->
原子公式的码的载荷是两个词项码的有序对。元素 `rS`{.Agda}、`tS`{.Agda}、`uS`{.Agda} 是这个载荷及其两个分量在 `S`{.Agda} 中的版本，`K`{.Agda} 是 `Case`{.Agda} 对 `opA t u`{.Agda} 的实例。
<!--ja-->
原子論理式の符号のペイロードは、二つの項の符号の対である。要素 `rS`{.Agda}、`tS`{.Agda}、`uS`{.Agda} はそのペイロードと二つの成分を `S`{.Agda} の中で表したものであり、`K`{.Agda} は `opA t u`{.Agda} についての `Case`{.Agda} の具体例である。
<!--/-->


```agda
      rS = payS (opA t u) (toℕ k) (pr (ct t) (ct u)) code
      tS uS : S
      tS = fstS rS (ct t) (ct u) refl
      uS = sndS rS (ct t) (ct u) refl
      module K = Case (opA t u) k rS code c∈ y mem
```

<!--en-->
**Lemma** (`memAgree`{.Agda}) For the membership atom the relation `rel`{.Agda} of `atomCase`{.Agda} is `var i1 ∈̇ var i0`{.Agda}. In an environment `x ∷ v ∷ z ∷ env`{.Agda}, its truth is by the definition of satisfaction the membership of `v .fst`{.Agda} in `x .fst`{.Agda}, so the two implications that the bridge asks for are identities.
<!--zh-->
**引理** (`memAgree`{.Agda}) 对成员关系原子公式，`atomCase`{.Agda} 的关系 `rel`{.Agda} 是 `var i1 ∈̇ var i0`{.Agda}。在环境 `x ∷ v ∷ z ∷ env`{.Agda} 中，由满足关系的定义，它的真就是 `v .fst`{.Agda} 属于 `x .fst`{.Agda}，所以桥接所要求的两个蕴含都是恒等。
<!--ja-->
**補題** (`memAgree`{.Agda}) 所属の原子論理式では、`atomCase`{.Agda} の関係 `rel`{.Agda} は `var i1 ∈̇ var i0`{.Agda} である。環境 `x ∷ v ∷ z ∷ env`{.Agda} では、その真は充足関係の定義により `v .fst`{.Agda} が `x .fst`{.Agda} に属することであり、橋渡しが求める二つの含意は恒等写像である。
<!--/-->


```agda
    memAgree : ∀ {j} (env : Vec S j) (z v x : S)
             → (⟨ (x ∷ v ∷ z ∷ env) ⊨̃ var i1 ∈̇ var i0 ⟩♯ → v .fst ∈ᵗ x .fst) × (v .fst ∈ᵗ x .fst → ⟨ (x ∷ v ∷ z ∷ env) ⊨̃ var i1 ∈̇ var i0 ⟩♯)
    memAgree env z v x = (λ h → h) , (λ h → h)
```

<!--en-->
**Lemma** (`eqAgree`{.Agda}) For the equality atom the same holds with the relation `var i1 ≐ var i0`{.Agda} and the equality of `v .fst`{.Agda} and `x .fst`{.Agda}.
<!--zh-->
**引理** (`eqAgree`{.Agda}) 对相等原子公式，同样的事实对关系 `var i1 ≐ var i0`{.Agda} 以及 `v .fst`{.Agda} 与 `x .fst`{.Agda} 的相等成立。
<!--ja-->
**補題** (`eqAgree`{.Agda}) 等号の原子論理式でも、関係 `var i1 ≐ var i0`{.Agda} と `v .fst`{.Agda} と `x .fst`{.Agda} の等式について同じことが成り立つ。
<!--/-->


```agda
    eqAgree : ∀ {j} (env : Vec S j) (z v x : S)
            → (⟨ (x ∷ v ∷ z ∷ env) ⊨̃ var i1 ≐ var i0 ⟩♯ → v .fst ≡ x .fst) × ((v .fst ≡ x .fst) → ⟨ (x ∷ v ∷ z ∷ env) ⊨̃ var i1 ≐ var i0 ⟩♯)
    eqAgree env z v x = (λ h → h) , (λ h → h)
```

<!--en-->
The closure hypothesis `hcl`{.Agda} is a conjunction of seven conditions, one for each constructor that has subformulas, and `closedAt-out`{.Agda} reads it as that conjunction. Four short lemmas unpack the shapes that occur.

**Lemma** (`clSame`{.Agda}) Three of the conditions, for the tags 2, 3 and 4, are instances of `binShapeAt C k (bothSameAt C)`{.Agda}. If a formula `ψ`{.Agda} has code equal to the pair of `# k`{.Agda} with the pair of the codes of `a`{.Agda} and `b`{.Agda} and its key is in the index set, then so are the keys of `a`{.Agda} and `b`{.Agda}, both of the same arity. The lemma applies `binSameClosed-out`{.Agda} to the key of `ψ`{.Agda}.
<!--zh-->
封闭性假设 `hcl`{.Agda} 是七个条件的合取，每个有子公式的构造子对应一个，`closedAt-out`{.Agda} 把它读作这个合取。四条短引理拆开出现的形状。

**引理** (`clSame`{.Agda}) 标签 2、3、4 的三个条件是 `binShapeAt C k (bothSameAt C)`{.Agda} 的实例。若公式 `ψ`{.Agda} 的码等于 `# k`{.Agda} 与 `a`{.Agda}、`b`{.Agda} 的码之对所成的对，且它的键在索引集中，则 `a`{.Agda} 与 `b`{.Agda} 的键也在索引集中，二者元数相同。引理把 `binSameClosed-out`{.Agda} 应用于 `ψ`{.Agda} 的键。
<!--ja-->
閉性の仮定 `hcl`{.Agda} は七つの条件の連言であり、部分式をもつ各構成子に一つずつ対応する。`closedAt-out`{.Agda} がそれをこの連言として読む。四つの短い補題が、現れる形を展開する。

**補題** (`clSame`{.Agda}) タグ 2、3、4 の三つの条件は `binShapeAt C k (bothSameAt C)`{.Agda} の具体例である。論理式 `ψ`{.Agda} の符号が `# k`{.Agda} と `a`{.Agda}、`b`{.Agda} の符号の対との対に等しく、その鍵が添字集合にあるなら、`a`{.Agda} と `b`{.Agda} の鍵も添字集合にあり、両者のアリティは等しい。補題は `binSameClosed-out`{.Agda} を `ψ`{.Agda} の鍵に適用する。
<!--/-->


```agda
    clSame : (n k : ℕ) → ⟨ γ ⊨̃ binShapeAt C k (bothSameAt C) ⟩♯
           → (ψ a b : Formula Ab n) → cd ψ ≡ pr (# k) (pr (cd a) (cd b))
           → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv
    clSame n k h ψ a b e c∈ =
      binSameClosed-out C k γ h (keyS W ψ) (nn n) (codeS W a) (codeS W b) c∈ (cong (pr (# n)) e)
```

<!--en-->
**Lemma** (`clBin`{.Agda}) This is `clSame`{.Agda} with the arguments in the order in which `binCase`{.Agda} uses them: the two components first, the shape condition next and the compound formula last. Applied to a condition of `hcl`{.Agda} and to the code equation `refl`{.Agda}, it gives the hypothesis `cl2`{.Agda} of `binCase`{.Agda}.
<!--zh-->
**引理** (`clBin`{.Agda}) 这就是 `clSame`{.Agda}，只是参数顺序改为 `binCase`{.Agda} 使用它们的顺序：先是两个分量，再是形状条件，最后是复合公式。把它作用于 `hcl`{.Agda} 的一个条件与码等式 `refl`{.Agda}，就得到 `binCase`{.Agda} 的假设 `cl2`{.Agda}。
<!--ja-->
**補題** (`clBin`{.Agda}) これは `clSame`{.Agda} の引数を `binCase`{.Agda} が使う順に並べ替えたものである。先に二つの成分、次に形の条件、最後に複合論理式を取る。これを `hcl`{.Agda} の条件と符号の等式 `refl`{.Agda} に適用すると、`binCase`{.Agda} の仮定 `cl2`{.Agda} が得られる。
<!--/-->


```agda
    clBin : (n k : ℕ) (a b : Formula Ab n)
          → ⟨ γ ⊨̃ binShapeAt C k (bothSameAt C) ⟩♯
          → (ψ : Formula Ab n) → cd ψ ≡ pr (# k) (pr (cd a) (cd b))
          → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv × (keyS W b) .fst ∈ᵗ Cv
    clBin n k a b h ψ e = clSame n k h ψ a b e
```

<!--en-->
**Lemma** (`clQu`{.Agda}) For an unbounded quantifier the condition is an instance of `unShapeAt C k (oneSuccAt C)`{.Agda}. If the code of `ψ`{.Agda} is the pair of `# k`{.Agda} with the code of a body `a`{.Agda} and the key of `ψ`{.Agda} is in the index set, then the key of `a`{.Agda}, at the successor arity, is in it too. This is `unSuccClosed-out`{.Agda}.
<!--zh-->
**引理** (`clQu`{.Agda}) 对无界量词，条件是 `unShapeAt C k (oneSuccAt C)`{.Agda} 的实例。若 `ψ`{.Agda} 的码是 `# k`{.Agda} 与主体 `a`{.Agda} 的码的有序对，且 `ψ`{.Agda} 的键在索引集中，则后继元数处 `a`{.Agda} 的键也在其中。这就是 `unSuccClosed-out`{.Agda}。
<!--ja-->
**補題** (`clQu`{.Agda}) 非有界量化子では、条件は `unShapeAt C k (oneSuccAt C)`{.Agda} の具体例である。`ψ`{.Agda} の符号が `# k`{.Agda} と本体 `a`{.Agda} の符号の順序対であり、`ψ`{.Agda} の鍵が添字集合にあるなら、後続アリティでの `a`{.Agda} の鍵もそこにある。これが `unSuccClosed-out`{.Agda} である。
<!--/-->


```agda
    clQu : (n k : ℕ) (a : Formula Ab (suc n)) (ψ : Formula Ab n)
         → ⟨ γ ⊨̃ unShapeAt C k (oneSuccAt C) ⟩♯ → cd ψ ≡ pr (# k) (cd a)
         → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv
    clQu n k a ψ h e c∈ =
      unSuccClosed-out C k γ h (keyS W ψ) (nn n) (codeS W a) c∈ (cong (pr (# n)) e)
```

<!--en-->
**Lemma** (`clBq`{.Agda}) For a bounded quantifier the code carries the code of the term in front of the code of the body, and the condition is an instance of `binShapeAt C k (succSndAt C)`{.Agda}, which asks for the key of the second component only. This is `binSuccClosed-out`{.Agda}. It also needs the term code as an element of `S`{.Agda}, which the `where` block below extracts from the payload.
<!--zh-->
**引理** (`clBq`{.Agda}) 对有界量词，码里词项的码在主体的码之前，条件是 `binShapeAt C k (succSndAt C)`{.Agda} 的实例，它只要求第二分量的键。这就是 `binSuccClosed-out`{.Agda}。它还需要作为 `S`{.Agda} 的元素的词项码，下面的 `where` 块从载荷中取出它。
<!--ja-->
**補題** (`clBq`{.Agda}) 有界量化子では、符号は項の符号を本体の符号の前に置き、条件は `binShapeAt C k (succSndAt C)`{.Agda} の具体例で、第二成分の鍵だけを要求する。これが `binSuccClosed-out`{.Agda} である。これは `S`{.Agda} の要素としての項の符号も必要とし、下の `where` ブロックがそれをペイロードから取り出す。
<!--/-->


```agda
    clBq : (n k : ℕ) (t : Term Ab n) (a : Formula Ab (suc n)) (ψ : Formula Ab n)
         → ⟨ γ ⊨̃ binShapeAt C k (succSndAt C) ⟩♯ → cd ψ ≡ pr (# k) (pr (ct t) (cd a))
         → (keyS W ψ) .fst ∈ᵗ Cv → (keyS W a) .fst ∈ᵗ Cv
    clBq n k t a ψ h e c∈ =
      binSuccClosed-out C k γ h (keyS W ψ) (nn n) tS (codeS W a) c∈ (cong (pr (# n)) e)
```

<!--en-->
The payload `pS`{.Agda} of the code of `ψ`{.Agda}, and its first component `tS`{.Agda}, the term code, are obtained from the code equation `e`{.Agda}.
<!--zh-->
`ψ`{.Agda} 的码的载荷 `pS`{.Agda}，以及它的第一分量 `tS`{.Agda}，即词项码，都由码等式 `e`{.Agda} 得到。
<!--ja-->
`ψ`{.Agda} の符号のペイロード `pS`{.Agda} と、その第一成分 `tS`{.Agda}、すなわち項の符号は、符号の等式 `e`{.Agda} から得られる。
<!--/-->


```agda
      where
      pS : S
      pS = sndS (codeS W ψ) (# k) (pr (ct t) (cd a)) e
      tS : S
      tS = fstS pS (ct t) (cd a) refl
```

<!--en-->
**Theorem** (`pinned`{.Agda}) Every formula over the members of `W`{.Agda} is pinned. **Proof** By recursion on the formula. The membership atom, with tag 0, is an instance of `atomCase`{.Agda} with the relation `var i1 ∈̇ var i0`{.Agda}, which is the relation of tag `f0`{.Agda} by `refl`{.Agda}. The bridge is `AtomBridge.atomBridge`{.Agda} of the preceding chapter, taken with membership as the relation `R`{.Agda} between the values of the terms. The lemma `memAgree`{.Agda} shows that the clause body agrees with it, and the last two conditions, which say that the meaning of the atom is that relation of its term values, hold by the identity.
<!--zh-->
**定理** (`pinned`{.Agda}) 以 `W`{.Agda} 的元素为常元的每条公式都被固定。**证明** 对公式作递归。成员关系原子公式的标签是 0，它是 `atomCase`{.Agda} 以关系 `var i1 ∈̇ var i0`{.Agda} 得到的实例，这个关系由 `refl`{.Agda} 就是标签 `f0`{.Agda} 的关系。桥接是上一章的 `AtomBridge.atomBridge`{.Agda}，取成员关系作为词项的值之间的关系 `R`{.Agda}。引理 `memAgree`{.Agda} 说明子句的主体与它一致，最后两个条件说原子公式的含义就是其词项的值之间的那个关系，它们由恒等给出。
<!--ja-->
**定理** (`pinned`{.Agda}) `W`{.Agda} の要素を定数とするすべての論理式は固定されている。**証明** 論理式についての再帰による。所属の原子論理式はタグ 0 をもち、関係 `var i1 ∈̇ var i0`{.Agda} を与えた `atomCase`{.Agda} の具体例である。この関係は `refl`{.Agda} によりタグ `f0`{.Agda} の関係である。橋渡しは前章の `AtomBridge.atomBridge`{.Agda} であり、項の値の間の関係 `R`{.Agda} として所属を取る。補題 `memAgree`{.Agda} が、節の本体がそれと一致することを示し、最後の二つの条件、すなわち原子論理式の意味がその項の値の間のその関係であることは、恒等写像で与えられる。
<!--/-->


```agda
  pinned : ∀ {n} (ψ : Formula Ab n) → Pinned ψ
  pinned (t ∈̇ u) = atomCase _∈̇_ f0 t u refl (var i1 ∈̇ var i0) refl
    (λ env wi ti ui N0i N1i qw' qt qu q0 q1 →
      AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _∈̇_ (λ v x → v ∈ᵗ x)
        (var i1 ∈̇ var i0) (memAgree env) (λ ρ h → h) (λ ρ h → h))
```

<!--en-->
Equality is the same, with tag 1, `eqAgree`{.Agda} and the relation `v .fst ≡ x .fst`{.Agda}. For conjunction, tag 2, `binCase`{.Agda} is applied to `_∧̇_`{.Agda} at both levels, with the bridge `andBridge`{.Agda}, the first component `closedAt-out C γ hcl .fst`{.Agda} of the closure hypothesis and the induction hypotheses `pinned a`{.Agda} and `pinned b`{.Agda}. The code equation and the relation equation hold by `refl`{.Agda}.
<!--zh-->
相等原子公式同理，标签是 1，用 `eqAgree`{.Agda} 与关系 `v .fst ≡ x .fst`{.Agda}。合取的标签是 2，`binCase`{.Agda} 在两个层面上都取 `_∧̇_`{.Agda}，并取桥接 `andBridge`{.Agda}、封闭性假设的第一个分量 `closedAt-out C γ hcl .fst`{.Agda}，以及归纳假设 `pinned a`{.Agda} 与 `pinned b`{.Agda}。码等式与关系等式由 `refl`{.Agda} 给出。
<!--ja-->
等号の原子論理式も同様で、タグは 1 であり、`eqAgree`{.Agda} と関係 `v .fst ≡ x .fst`{.Agda} を用いる。連言はタグ 2 で、`binCase`{.Agda} を両方の水準で `_∧̇_`{.Agda} に適用し、橋渡し `andBridge`{.Agda}、閉性の仮定の第一成分 `closedAt-out C γ hcl .fst`{.Agda}、帰納法の仮定 `pinned a`{.Agda} と `pinned b`{.Agda} を与える。符号の等式と関係の等式は `refl`{.Agda} で与えられる。
<!--/-->


```agda
  pinned (t ≐ u) = atomCase _≐_ f1 t u refl (var i1 ≐ var i0) refl
    (λ env wi ti ui N0i N1i qw' qt qu q0 q1 →
      AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _≐_ (λ v x → v ≡ x)
        (var i1 ≐ var i0) (eqAgree env) (λ ρ h → h) (λ ρ h → h))
  pinned {n} (a ∧̇ b) = binCase _∧̇_ _∧̇_ f2 a b refl refl (andBridge a b) (clBin n 2 a b (closedAt-out C γ hcl .fst) (a ∧̇ b) refl) (pinned a) (pinned b)
```

<!--en-->
Disjunction and implication are the same with tags 3 and 4, the bridges `orBridge`{.Agda} and `impBridge`{.Agda}, and the next components of `hcl`{.Agda}. Falsity has no components, so the relation read from the table is already an extensional statement about `y`{.Agda}. The lemma `extB-out`{.Agda} unfolds it, `botBridge`{.Agda} supplies the same extension for `SatW ⊥̇`{.Agda}, and `ext-unique`{.Agda} concludes. Here `K`{.Agda} is the instance of `Case`{.Agda} for `⊥̇`{.Agda} at tag 5, whose payload is the numeral `nn 0`{.Agda}.
<!--zh-->
析取与蕴含同理，标签是 3 与 4，桥接是 `orBridge`{.Agda} 与 `impBridge`{.Agda}，并取 `hcl`{.Agda} 的后续分量。假没有成分，所以从表中读出的关系本身就是关于 `y`{.Agda} 的外延陈述。引理 `extB-out`{.Agda} 把它展开，`botBridge`{.Agda} 为 `SatW ⊥̇`{.Agda} 提供相同的外延，`ext-unique`{.Agda} 收尾。这里的 `K`{.Agda} 是 `Case`{.Agda} 在标签 5 处对 `⊥̇`{.Agda} 的实例，它的载荷是数码 `nn 0`{.Agda}。
<!--ja-->
選言と含意も同様で、タグは 3 と 4、橋渡しは `orBridge`{.Agda} と `impBridge`{.Agda}、閉性の仮定 `hcl`{.Agda} は次の成分を用いる。偽は成分をもたないので、表から読み出した関係はそれ自体が `y`{.Agda} についての外延の主張である。補題 `extB-out`{.Agda} がそれを展開し、`botBridge`{.Agda} が `SatW ⊥̇`{.Agda} に同じ外延を与え、`ext-unique`{.Agda} が締めくくる。ここで `K`{.Agda} は、タグ 5 での `⊥̇`{.Agda} についての `Case`{.Agda} の具体例であり、そのペイロードは数項 `nn 0`{.Agda} である。
<!--/-->


```agda
  pinned {n} (a ∨̇ b) = binCase _∨̇_ _∨̇_ f3 a b refl refl (orBridge a b) (clBin n 3 a b (closedAt-out C γ hcl .snd .fst) (a ∨̇ b) refl) (pinned a) (pinned b)
  pinned {n} (a ⇒̇ b) = binCase _⇒̇_ _⇒̇_ f4 a b refl refl (impBridge a b) (clBin n 4 a b (closedAt-out C γ hcl .snd .snd .fst) (a ⇒̇ b) refl) (pinned a) (pinned b)
  pinned {n} ⊥̇ c∈ y mem = ext-unique y (SatW ⊥̇) (envSet W n) (λ z → ⟨ (z ∷ K.δ12) ⊨̃ ⊥̇ ⟩♯) (extB-out i0 i8 ⊥̇ K.δ12 K.rel) (botBridge n K.δ12)
    where
    module K = Case ⊥̇ f5 (nn 0) refl c∈ y mem
```

<!--en-->
The unbounded existential and universal quantifiers, tags 6 and 7, are instances of `quCase`{.Agda} with `∃̇∈`{.Agda} and `∀̇∈`{.Agda} as the quantifier of the clause, the bridges `exBridge`{.Agda} and `allBridge`{.Agda}, and `clQu`{.Agda} applied to the fourth and fifth components of `hcl`{.Agda}. The bounded universal quantifier, tag 8, is an instance of `bqCase`{.Agda} with the clause quantifier `∀̇∈`{.Agda} and the connective `_⇒̇_`{.Agda}. Its `body`{.Agda} is `bqAll`{.Agda}, so `bodyIs`{.Agda} holds by `refl`{.Agda}, and the bridge is `BqBridge.allInBridge`{.Agda} of the semantics chapter.
<!--zh-->
无界存在量词与全称量词的标签是 6 与 7，它们是 `quCase`{.Agda} 的实例，子句量词分别取 `∃̇∈`{.Agda} 与 `∀̇∈`{.Agda}，桥接是 `exBridge`{.Agda} 与 `allBridge`{.Agda}，并把 `clQu`{.Agda} 作用于 `hcl`{.Agda} 的第四与第五个分量。有界全称量词的标签是 8，它是 `bqCase`{.Agda} 的实例，子句量词取 `∀̇∈`{.Agda}，联结词取 `_⇒̇_`{.Agda}。它的 `body`{.Agda} 是 `bqAll`{.Agda}，所以 `bodyIs`{.Agda} 由 `refl`{.Agda} 成立，桥接是语义一章的 `BqBridge.allInBridge`{.Agda}。
<!--ja-->
非有界の存在量化子と全称量化子はタグ 6 と 7 で、節の量化子として `∃̇∈`{.Agda} と `∀̇∈`{.Agda} を取った `quCase`{.Agda} の具体例であり、橋渡しは `exBridge`{.Agda} と `allBridge`{.Agda}、閉性の仮定 `hcl`{.Agda} の第四成分と第五成分に `clQu`{.Agda} を適用する。有界全称量化子はタグ 8 で、節の量化子 `∀̇∈`{.Agda} と結合子 `_⇒̇_`{.Agda} を取った `bqCase`{.Agda} の具体例である。その `body`{.Agda} は `bqAll`{.Agda} なので `bodyIs`{.Agda} は `refl`{.Agda} で成り立ち、橋渡しは意味論の章の `BqBridge.allInBridge`{.Agda} である。
<!--/-->


```agda
  pinned {n} (∃̇ a) = quCase ∃̇∈ ∃̇_ f6 a refl refl (exBridge a) (clQu n 6 a (∃̇ a) (closedAt-out C γ hcl .snd .snd .snd .fst) refl) (pinned a)
  pinned {n} (∀̇ a) = quCase ∀̇∈ ∀̇_ f7 a refl refl (allBridge a) (clQu n 7 a (∀̇ a) (closedAt-out C γ hcl .snd .snd .snd .snd .fst) refl) (pinned a)
  pinned {n} (∀̇∈ t a) = bqCase ∀̇∈ _⇒̇_ ∀̇∈ f8 t a refl refl bqAll (λ _ _ _ _ _ → refl)
    (λ env wi ti y₁i N0i N1i qw' qt qa q0 q1 → BqBridge.allInBridge t a env wi ti y₁i N0i N1i qw' qt qa q0 q1)
    (clBq n 8 t a (∀̇∈ t a) (closedAt-out C γ hcl .snd .snd .snd .snd .snd .fst) refl) (pinned a)
```

<!--en-->
The bounded existential quantifier, tag 9, is the same with the connective `_∧̇_`{.Agda}, `bqEx`{.Agda}, `BqBridge.exInBridge`{.Agda} and the last component of `hcl`{.Agda}. Every case of the induction is thus an instance of one of the four patterns or of the direct argument for falsity.
<!--zh-->
有界存在量词的标签是 9，同理，取联结词 `_∧̇_`{.Agda}、`bqEx`{.Agda}、`BqBridge.exInBridge`{.Agda} 与 `hcl`{.Agda} 的最后一个分量。于是归纳的每个情形都是四种模式之一的实例，或是对假的直接论证。
<!--ja-->
有界存在量化子はタグ 9 で、結合子 `_∧̇_`{.Agda}、`bqEx`{.Agda}、`BqBridge.exInBridge`{.Agda}、`hcl`{.Agda} の最後の成分を用いて同様に扱う。こうして帰納法のどの場合も、四つの型のいずれかの具体例か、偽についての直接の議論である。
<!--/-->


```agda
  pinned {n} (∃̇∈ t a) = bqCase ∃̇∈ _∧̇_ ∃̇∈ f9 t a refl refl bqEx (λ _ _ _ _ _ → refl)
    (λ env wi ti y₁i N0i N1i qw' qt qa q0 q1 → BqBridge.exInBridge t a env wi ti y₁i N0i N1i qw' qt qa q0 q1)
    (clBq n 9 t a (∃̇∈ t a) (closedAt-out C γ hcl .snd .snd .snd .snd .snd .snd) refl) (pinned a)
```
</div>
</details>

<!--en-->
## Rebuilding the clauses from canonical data

The converse direction needs no closure. Suppose that four canonical facts are known about a table and an index set:
- `val≡`{.Agda}: a table entry whose key is the key of a formula `ψ`{.Agda} over the members of `W`{.Agda} has the satisfaction set `SatW ψ`{.Agda} as its value;
- `decode`{.Agda}: if a member `c`{.Agda} of the index set is the pair of a numeral `# n`{.Agda} and a set `z`{.Agda}, then, under a sheaf existential, `z`{.Agda} is the code of a formula of arity `n`{.Agda};
- `tot`{.Agda}: under a sheaf existential, every member of the index set has an entry;
- `onc`{.Agda}: every entry is the pair of a member of the index set and a value.

The first fact makes every value in sight a satisfaction set, the second and third supply the formulas and the entries that a clause needs, and the fourth confines the entries of the table to the index set. The two non-clause parts of the specification are then the last two facts in the language of formulas, and each clause follows from the semantic bridges of the preceding chapter. This is the module `SatHoldsC`{.Agda}.
<!--zh-->
## 由典范数据重建子句

反方向不需要封闭性。设关于一张表与一个索引集，下列四条典范事实已知：
- `val≡`{.Agda}：键是以 `W`{.Agda} 的元素为常元的公式 `ψ`{.Agda} 的键的条目，其取值是满足关系集 `SatW ψ`{.Agda}；
- `decode`{.Agda}：若索引集的成员 `c`{.Agda} 是数码 `# n`{.Agda} 与集合 `z`{.Agda} 的有序对，则在层化存在量化之下，`z`{.Agda} 是某条元数为 `n`{.Agda} 的公式的码；
- `tot`{.Agda}：在层化存在量化之下，索引集的每个成员都有条目；
- `onc`{.Agda}：每个条目都是索引集的某个成员与某个取值的有序对。

第一条事实使眼前的每个取值都是满足关系集，第二、三条供给子句所需的公式与条目，第四条把条目限制在索引集之内。规格中非子句的两部分，便是后两条事实用公式的语言写出的样子，而每条子句都由上一章的语义桥接推出。这就是模块 `SatHoldsC`{.Agda}。
<!--ja-->
## 正準なデータから節を組み立てる

逆向きの議論には閉性が要らない。表と添字集合について、次の四つの正準な事実が知られているとする。
- `val≡`{.Agda}：鍵が `W`{.Agda} の要素を定数とする論理式 `ψ`{.Agda} の鍵である表の項目は、その値として充足関係の集合 `SatW ψ`{.Agda} をもつ。
- `decode`{.Agda}：添字集合の要素 `c`{.Agda} が数項 `# n`{.Agda} と集合 `z`{.Agda} の順序対であるなら、層化存在量化の下で、`z`{.Agda} はアリティ `n`{.Agda} のある論理式の符号である。
- `tot`{.Agda}：層化存在量化の下で、添字集合のどの要素にも項目がある。
- `onc`{.Agda}：どの項目も、添字集合の要素と値の順序対である。

一つ目の事実は、目の前のすべての値を充足関係の集合にする。二つ目と三つ目は、節が必要とする論理式と項目を供給し、四つ目は表の項目を添字集合の内側に限る。仕様の節でない二つの部分は、後ろの二つの事実を論理式の言葉で書いたものであり、各節は前章の意味論的な橋渡しから従う。これがモジュール `SatHoldsC`{.Agda} である。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  open Bridge W
  open Match W
```

<!--en-->
The module `SatHoldsC`{.Agda} takes the same positions `T`{.Agda}, `w`{.Agda}, `C`{.Agda}, `E`{.Agda}, `N`{.Agda} and the same hypotheses on the carrier, the tags and the tower as `SatSoundC`{.Agda}. In place of closure and of the specification it takes the four facts above, and it concludes that the specification `tableAt`{.Agda} holds.
<!--zh-->
模块 `SatHoldsC`{.Agda} 取与 `SatSoundC`{.Agda} 相同的位置 `T`{.Agda}、`w`{.Agda}、`C`{.Agda}、`E`{.Agda}、`N`{.Agda}，以及关于载体、标签与塔的相同假设。它以上面四条事实代替封闭性与规格，结论是规格 `tableAt`{.Agda} 成立。
<!--ja-->
モジュール `SatHoldsC`{.Agda} は、`SatSoundC`{.Agda} と同じ位置 `T`{.Agda}、`w`{.Agda}、`C`{.Agda}、`E`{.Agda}、`N`{.Agda} と、台、タグ、塔についての同じ仮定を取る。閉性と仕様の代わりに上の四つの事実を取り、仕様 `tableAt`{.Agda} が成り立つことを結論する。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module SatHoldsC {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
    (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
    (hE : ⟨ γ ⊨̃ towerAt E w (N f0) ⟩♯)
    (val≡ : ∀ {n} (ψ : Formula Ab n) (c y : S) → c .fst ≡ (keyS W ψ) .fst
          → pr (c .fst) (y .fst) ∈ᵗ (lookup T γ) .fst → y .fst ≡ (SatW ψ) .fst)
    (decode : (c : S) → c .fst ∈ᵗ (lookup C γ) .fst → (n : ℕ) (z : V♯)
            → c .fst ≡ pr (# n) z → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ])
    (tot : (c : S) → c .fst ∈ᵗ (lookup C γ) .fst
         → ∥ Σ[ y ∶ S ] pr (c .fst) (y .fst) ∈ᵗ (lookup T γ) .fst ∥♯[ ℓ ])
    (onc : (e : S) → e .fst ∈ᵗ (lookup T γ) .fst
         → ∥ Σ[ c ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (c .fst) (y .fst)) × c .fst ∈ᵗ (lookup C γ) .fst) ∥♯[ ℓ ])
    where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Tv = (lookup T γ) .fst
      Cv = (lookup C γ) .fst
```

<!--en-->
The remaining names are as in `SatSoundC`{.Agda}: the values of the tower and of `W`{.Agda}, and the modules `Fr`{.Agda}, `Cl`{.Agda} and `R`{.Agda} for the frame, the clauses and the relations.
<!--zh-->
其余名称与 `SatSoundC`{.Agda} 中相同：塔和 `W`{.Agda} 的取值，以及表示框架、子句与关系的模块 `Fr`{.Agda}、`Cl`{.Agda} 和 `R`{.Agda}。
<!--ja-->
残りの名前は `SatSoundC`{.Agda} と同じである。塔と `W`{.Agda} の値、そしてフレーム、節、関係を表すモジュール `Fr`{.Agda}、`Cl`{.Agda}、`R`{.Agda} である。
<!--/-->


```agda
      Ev = (lookup E γ) .fst
      Wv = W .fst
      module Fr = Frame T w C E N γ tg
      module Cl = Clause T w C E N
      module R = Rel T w N
```

<!--en-->
**Definition** (`Arity`{.Agda}) For two sets `ar`{.Agda} and `F`{.Agda}, the type `Arity ar F`{.Agda} says that, under a sheaf existential, there is a natural number `n`{.Agda} such that `ar`{.Agda} is the numeral `# n`{.Agda} and `F`{.Agda} is the set `envSet W n`{.Agda} of environments of length `n`{.Agda}. These are the entries of the environment tower.
<!--zh-->
**定义** (`Arity`{.Agda}) 对两个集合 `ar`{.Agda} 与 `F`{.Agda}，类型 `Arity ar F`{.Agda} 说，在层化存在量化之下，存在自然数 `n`{.Agda}，使 `ar`{.Agda} 是数码 `# n`{.Agda}，`F`{.Agda} 是长度为 `n`{.Agda} 的环境之集 `envSet W n`{.Agda}。这正是环境塔的条目。
<!--ja-->
**定義** (`Arity`{.Agda}) 二つの集合 `ar`{.Agda} と `F`{.Agda} に対し、型 `Arity ar F`{.Agda} は、層化存在量化の下で、自然数 `n`{.Agda} が存在し、`ar`{.Agda} が数項 `# n`{.Agda}、`F`{.Agda} が長さ `n`{.Agda} の環境の集合 `envSet W n`{.Agda} であることを述べる。これが環境の塔の項目である。
<!--/-->


```agda
      Arity : (ar F : S) → Type (ℓ-suc ℓ)
      Arity ar F = ∥ Σ[ n ∶ ℕ ] ((ar .fst ≡ # n) × (F .fst ≡ (envSet W n) .fst)) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`arity`{.Agda}) Every entry of the tower has this form: if `τ`{.Agda} belongs to the tower and is the pair of `ar`{.Agda} and `F`{.Agda}, then `Arity ar F`{.Agda}. The module `TR`{.Agda} reads the tower, as in `SatSoundC`{.Agda}.
<!--zh-->
**引理** (`arity`{.Agda}) 塔的每个条目都具有这种形式：若 `τ`{.Agda} 属于塔，且是 `ar`{.Agda} 与 `F`{.Agda} 的有序对，则 `Arity ar F`{.Agda}。模块 `TR`{.Agda} 读取塔，与 `SatSoundC`{.Agda} 中相同。
<!--ja-->
**補題** (`arity`{.Agda}) 塔のどの項目もこの形をもつ。`τ`{.Agda} が塔に属し、`ar`{.Agda} と `F`{.Agda} の順序対であるなら、`Arity ar F`{.Agda} が成り立つ。モジュール `TR`{.Agda} は、`SatSoundC`{.Agda} と同じく塔を読む。
<!--/-->


```agda
      arity : (τ ar F : S) → τ .fst ∈ᵗ Ev → τ .fst ≡ pr (ar .fst) (F .fst) → Arity ar F
      module TR = TowerRead E w (N f0) γ W qw (tg f0) hE
```

<!--en-->
**Proof** The membership of `τ`{.Agda} in the tower is transported along the equation `eτ`{.Agda} to the pair of `ar`{.Agda} and `F`{.Agda}, and `TR.entry-out`{.Agda} reads it.
<!--zh-->
**证明** 沿等式 `eτ`{.Agda} 把 `τ`{.Agda} 属于塔这一事实传输到 `ar`{.Agda} 与 `F`{.Agda} 的有序对上，再由 `TR.entry-out`{.Agda} 读取它。
<!--ja-->
**証明** `τ`{.Agda} が塔に属することを、等式 `eτ`{.Agda} に沿って `ar`{.Agda} と `F`{.Agda} の順序対へ輸送し、`TR.entry-out`{.Agda} がそれを読む。
<!--/-->


```agda
      arity τ ar F τ∈ eτ = TR.entry-out ar F (subst (λ u → u ∈ᵗ Ev) eτ τ∈)
```

<!--en-->
**Lemma** (`total`{.Agda}) The totality part of the specification holds. It is the fact `tot`{.Agda}, repackaged as a statement about elements of `S`{.Agda} by `Fr.total-in`{.Agda}.
<!--zh-->
**引理** (`total`{.Agda}) 规格的全定义性部分成立。它是事实 `tot`{.Agda}，由 `Fr.total-in`{.Agda} 重新包装成关于 `S`{.Agda} 的元素的陈述。
<!--ja-->
**補題** (`total`{.Agda}) 仕様の全域性の部分が成り立つ。これは事実 `tot`{.Agda} を、`Fr.total-in`{.Agda} によって `S`{.Agda} の要素についての主張に包み直したものである。
<!--/-->


```agda
      total : ⟨ γ ⊨̃ Cl.total ⟩♯
      total = Fr.total-in tot
```

<!--en-->
**Lemma** (`onC`{.Agda}) The condition that every entry has its key in the index set holds. It is the fact `onc`{.Agda}, repackaged by `Fr.onC-in`{.Agda}.
<!--zh-->
**引理** (`onC`{.Agda}) 每个条目的键都在索引集中这一条件成立。它是事实 `onc`{.Agda}，由 `Fr.onC-in`{.Agda} 重新包装。
<!--ja-->
**補題** (`onC`{.Agda}) 各項目の鍵が添字集合にあるという条件が成り立つ。これは事実 `onc`{.Agda} を `Fr.onC-in`{.Agda} で包み直したものである。
<!--/-->


```agda
      onC : ⟨ γ ⊨̃ Cl.onC ⟩♯
      onC = Fr.onC-in onc
```

<!--en-->
**Definition** (`Args`{.Agda}) For a tag `k`{.Agda}, the clause quantifies over twelve elements of `S`{.Agda} and makes seven hypotheses about them, and the record `Args k`{.Agda} collects them. The elements are the tower entry `τ`{.Agda} with its components `ar`{.Agda} and `F`{.Agda}, the key `c`{.Agda} with its payload `p`{.Agda} and the part `r`{.Agda} of the payload after the tag, the table entry `e`{.Agda} with its value `y`{.Agda}, and four containers `sτ`{.Agda}, `sc`{.Agda}, `sp`{.Agda} and `se`{.Agda}, through which the quantifiers reach the components of the four pairs. Each container is named after the pair it opens: `sτ`{.Agda} for the tower entry `τ`{.Agda}, `sc`{.Agda} for the key `c`{.Agda}, `sp`{.Agda} for the code `p`{.Agda} and `se`{.Agda} for the table entry `e`{.Agda}; subscripts such as `s₁`{.Agda} stay reserved for the entries of subformulas. The first two hypotheses say that `τ`{.Agda} is in the tower and is the pair of `ar`{.Agda} and `F`{.Agda}.
<!--zh-->
**定义** (`Args`{.Agda}) 对标签 `k`{.Agda}，子句对 `S`{.Agda} 的十二个元素量化，并对它们作七条假设，记录 `Args k`{.Agda} 把它们收集起来。这些元素是：塔的条目 `τ`{.Agda} 及其分量 `ar`{.Agda}、`F`{.Agda}；键 `c`{.Agda} 及其载荷 `p`{.Agda}，以及载荷中标签之后的部分 `r`{.Agda}；条目 `e`{.Agda} 及其取值 `y`{.Agda}；还有四个容器 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda}、`se`{.Agda}，量词经由它们到达四个有序对的分量。每个容器以它所拆开的有序对命名：`sτ`{.Agda} 对应塔的条目 `τ`{.Agda}，`sc`{.Agda} 对应键 `c`{.Agda}，`sp`{.Agda} 对应码 `p`{.Agda}，`se`{.Agda} 对应表的条目 `e`{.Agda}；`s₁`{.Agda} 这样的下标留给子公式的条目。前两条假设说 `τ`{.Agda} 在塔中，且是 `ar`{.Agda} 与 `F`{.Agda} 的有序对。
<!--ja-->
**定義** (`Args`{.Agda}) タグ `k`{.Agda} に対し、節は `S`{.Agda} の十二個の要素について量化し、それらについて七つの仮定を置く。レコード `Args k`{.Agda} はそれらを集める。要素は、塔の項目 `τ`{.Agda} とその成分 `ar`{.Agda}、`F`{.Agda}、鍵 `c`{.Agda} とそのペイロード `p`{.Agda}、およびペイロードのうちタグの後の部分 `r`{.Agda}、表の項目 `e`{.Agda} とその値 `y`{.Agda}、そして四つの容器 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda}、`se`{.Agda} である。量化子は容器を通して四つの順序対の成分に到達する。各容器は、それが開く順序対にちなんで名付ける。`sτ`{.Agda} は塔の項目 `τ`{.Agda}、`sc`{.Agda} は鍵 `c`{.Agda}、`sp`{.Agda} は符号 `p`{.Agda}、`se`{.Agda} は表の項目 `e`{.Agda} に対応し、`s₁`{.Agda} のような添字は部分式の項目のために残しておく。最初の二つの仮定は、`τ`{.Agda} が塔にあり、`ar`{.Agda} と `F`{.Agda} の順序対であることを述べる。
<!--/-->


```agda
      record Args (k : Fin 10) : Type (ℓ-suc ℓ) where
        field
          τ ar F sτ c p sc r sp e y se : S
          τ∈ : τ .fst ∈ᵗ Ev
          eτ : τ .fst ≡ pr (ar .fst) (F .fst)
```

<!--en-->
The other hypotheses say that the key `c`{.Agda} belongs to the index set and is the pair of `ar`{.Agda} and `p`{.Agda}, that `p`{.Agda} is the pair of the tag numeral `# (toℕ k)`{.Agda} and `r`{.Agda}, and that `e`{.Agda} belongs to the table and is the pair of `c`{.Agda} and `y`{.Agda}.
<!--zh-->
其余假设说：键 `c`{.Agda} 属于索引集，且是 `ar`{.Agda} 与 `p`{.Agda} 的有序对；`p`{.Agda} 是标签数码 `# (toℕ k)`{.Agda} 与 `r`{.Agda} 的有序对；`e`{.Agda} 属于表，且是 `c`{.Agda} 与 `y`{.Agda} 的有序对。
<!--ja-->
他の仮定は次のことを述べる。鍵 `c`{.Agda} は添字集合に属し、`ar`{.Agda} と `p`{.Agda} の順序対である。`p`{.Agda} はタグの数項 `# (toℕ k)`{.Agda} と `r`{.Agda} の順序対である。`e`{.Agda} は表に属し、`c`{.Agda} と `y`{.Agda} の順序対である。
<!--/-->


```agda
          c∈ : c .fst ∈ᵗ Cv
          ec : c .fst ≡ pr (ar .fst) (p .fst)
          ep : p .fst ≡ pr (# (toℕ k)) (r .fst)
          e∈ : e .fst ∈ᵗ Tv
          ee : e .fst ≡ pr (c .fst) (y .fst)
```

<!--en-->
Fix a tag `k`{.Agda} and an instance `A`{.Agda} of these data. The submodule `Fill`{.Agda} proves that the relation of tag `k`{.Agda} holds in the extended environment. Opening `Args`{.Agda} makes the twelve elements and the hypotheses available by name.
<!--zh-->
固定标签 `k`{.Agda} 与这些数据的一个实例 `A`{.Agda}。子模块 `Fill`{.Agda} 证明标签 `k`{.Agda} 的关系在扩张后的环境中成立。打开 `Args`{.Agda} 后，这十二个元素与各条假设都可以按名称使用。
<!--ja-->
タグ `k`{.Agda} とこれらのデータの具体例 `A`{.Agda} を固定する。部分モジュール `Fill`{.Agda} は、タグ `k`{.Agda} の関係が拡張された環境で成り立つことを証明する。`Args`{.Agda} を開くと、十二個の要素と各仮定が名前で使えるようになる。
<!--/-->


```agda
      module Fill (k : Fin 10) (A : Args k) where
        open Args A
```

<!--en-->
The extended environment `frame`{.Agda} lists the twelve elements in front of `γ`{.Agda}, the most recently quantified one first.
<!--zh-->
扩张后的环境 `frame`{.Agda} 把十二个元素列在 `γ`{.Agda} 之前，最后被量化的排在最前。
<!--ja-->
拡張された環境 `frame`{.Agda} は、十二個の要素を `γ`{.Agda} の前に並べ、最後に量化されたものを先頭に置く。
<!--/-->


```agda
        frame : Vec S (12 + m)
        frame = y ∷ se ∷ e ∷ r ∷ sp ∷ p ∷ sc ∷ c ∷ F ∷ ar ∷ sτ ∷ τ ∷ γ
```

<!--en-->
The module `RR`{.Agda} reads and writes the relations of the ten tags in this frame. Its `-in` lemmas, such as `RR.bin-in`{.Agda}, are the converses of the `-out` lemmas used in the first half.
<!--zh-->
模块 `RR`{.Agda} 在这个框架中读取和写出十个标签的关系。它的 `-in` 引理，例如 `RR.bin-in`{.Agda}，是前半部分所用 `-out` 引理的逆。
<!--ja-->
モジュール `RR`{.Agda} は、このフレームで十個のタグの関係を読み書きする。その `-in` 補題、たとえば `RR.bin-in`{.Agda} は、前半で使った `-out` 補題の逆である。
<!--/-->


```agda
        module RR = RelRead T w N frame
```

<!--en-->
The goal is that the relation of tag `k`{.Agda} holds in `frame`{.Agda}. It is stated first as a truth value `GoalΩ`{.Agda} of the sheaf logic, an element of `Ω♯⁺ ℓ`{.Agda}, and then as the type `Goal`{.Agda} of its proofs. Being a truth value of the sheaf logic is what lets a sheaf existential be eliminated into the goal.
<!--zh-->
目标是标签 `k`{.Agda} 的关系在 `frame`{.Agda} 中成立。它先被陈述为[层]{.term-ref #sheaf}逻辑的真值 `GoalΩ`{.Agda}，即 `Ω♯⁺ ℓ`{.Agda} 的元素，再被陈述为其证明的类型 `Goal`{.Agda}。正因为它是[层]{.term-ref #sheaf}逻辑的真值，层化存在量化才能被消去到这个目标上。
<!--ja-->
目標は、タグ `k`{.Agda} の関係が `frame`{.Agda} で成り立つことである。これはまず層の論理の真理値 `GoalΩ`{.Agda}、すなわち `Ω♯⁺ ℓ`{.Agda} の要素として述べられ、次にその証明の型 `Goal`{.Agda} として述べられる。層の論理の真理値であるからこそ、層化存在量化をこの目標へ消去できる。
<!--/-->


```agda
        GoalΩ : Ω♯⁺ ℓ
        GoalΩ = frame ⊨̃ R.relN (toℕ k)

        Goal : Type (ℓ-suc ℓ)
        Goal = ⟨ GoalΩ ⟩♯
```

<!--en-->
**Lemma** (`transfer`{.Agda}) Every case ends in the same step. A bridge lemma gives the extension of the satisfaction set `SatW ψ`{.Agda} over the environment set `envSet W n`{.Agda}, whereas the relation in `frame`{.Agda} asks for the extension of the table value `y`{.Agda} over `F`{.Agda}. The lemma transfers the first to the second: if `ar`{.Agda} is `# n`{.Agda}, `F`{.Agda} is `envSet W n`{.Agda} and `p`{.Agda} is the code of the formula `ψ`{.Agda} of arity `n`{.Agda}, then for any environment `env`{.Agda} and condition `φ`{.Agda}, the extension of `SatW ψ`{.Agda} given by `φ`{.Agda} yields `RR.Ext env φ`{.Agda}, the statement that `y`{.Agda} has that extension.
<!--zh-->
**引理** (`transfer`{.Agda}) 每个情形都以同一步结束。桥接引理给出满足关系集 `SatW ψ`{.Agda} 在环境集 `envSet W n`{.Agda} 上的外延，而 `frame`{.Agda} 中的关系要求的是表的取值 `y`{.Agda} 在 `F`{.Agda} 上的外延。该引理把前者转移到后者：若 `ar`{.Agda} 是 `# n`{.Agda}，`F`{.Agda} 是 `envSet W n`{.Agda}，`p`{.Agda} 是元数为 `n`{.Agda} 的公式 `ψ`{.Agda} 的码，则对任意环境 `env`{.Agda} 与条件 `φ`{.Agda}，`SatW ψ`{.Agda} 由 `φ`{.Agda} 给出的外延推出 `RR.Ext env φ`{.Agda}，即 `y`{.Agda} 具有该外延这一陈述。
<!--ja-->
**補題** (`transfer`{.Agda}) どの場合も同じ段階で終わる。橋渡し補題は、充足関係の集合 `SatW ψ`{.Agda} の環境の集合 `envSet W n`{.Agda} の上での外延を与えるが、`frame`{.Agda} の関係が求めるのは、表の値 `y`{.Agda} の `F`{.Agda} の上での外延である。補題は `SatW ψ`{.Agda} の外延を `y`{.Agda} の外延へ移す。`ar`{.Agda} が `# n`{.Agda}、`F`{.Agda} が `envSet W n`{.Agda}、`p`{.Agda} がアリティ `n`{.Agda} の論理式 `ψ`{.Agda} の符号であるなら、任意の環境 `env`{.Agda} と条件 `φ`{.Agda} について、`φ`{.Agda} が与える `SatW ψ`{.Agda} の外延から `RR.Ext env φ`{.Agda}、すなわち `y`{.Agda} がその外延をもつという主張が得られる。
<!--/-->


```agda
        transfer : (n : ℕ) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
                 → p .fst ≡ cd ψ → {j : ℕ} (env : Vec S j) (φ : Formula S (1 + j))
                 → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ φ ⟩♯)
                 → RR.Ext env φ
        transfer n ψ qa qF qp env φ ext =
```

<!--en-->
**Proof** The key `c`{.Agda} is the pair of `ar`{.Agda} and `p`{.Agda}, that is, of `# n`{.Agda} and the code of `ψ`{.Agda}, so it is the key of `ψ`{.Agda}. The fact `val≡`{.Agda} applied to the entry `e`{.Agda} then gives that `y`{.Agda} is `SatW ψ`{.Agda}. Together with `qF`{.Agda}, which identifies `F`{.Agda} with `envSet W n`{.Agda}, `subst2`{.Agda} replaces the satisfaction set and the environment set in the given extension by `y`{.Agda} and `F`{.Agda}.
<!--zh-->
**证明** 键 `c`{.Agda} 是 `ar`{.Agda} 与 `p`{.Agda} 的有序对，也就是 `# n`{.Agda} 与 `ψ`{.Agda} 的码的有序对，所以它就是 `ψ`{.Agda} 的键。把事实 `val≡`{.Agda} 用于条目 `e`{.Agda}，就得到 `y`{.Agda} 是 `SatW ψ`{.Agda}。再配合把 `F`{.Agda} 与 `envSet W n`{.Agda} 等同起来的 `qF`{.Agda}，`subst2`{.Agda} 把给定外延中的满足关系集与环境集分别换成 `y`{.Agda} 与 `F`{.Agda}。
<!--ja-->
**証明** 鍵 `c`{.Agda} は `ar`{.Agda} と `p`{.Agda} の順序対、すなわち `# n`{.Agda} と `ψ`{.Agda} の符号の順序対なので、`ψ`{.Agda} の鍵である。事実 `val≡`{.Agda} を項目 `e`{.Agda} に適用すると、`y`{.Agda} が `SatW ψ`{.Agda} であることが分かる。`F`{.Agda} を `envSet W n`{.Agda} と同一視する `qF`{.Agda} と合わせて、`subst2`{.Agda} が、与えられた外延の中の充足関係の集合と環境の集合をそれぞれ `y`{.Agda} と `F`{.Agda} に置き換える。
<!--/-->


```agda
          subst2 (λ Y F' → ExtFact Y F' (λ z → ⟨ (z ∷ env) ⊨̃ φ ⟩♯))
            (sym (val≡ ψ c y (ec ∙ cong₂ pr qa qp) (subst (λ u → u ∈ᵗ Tv) ee e∈))) (sym qF) ext
```

<!--en-->
**Lemma** (`subVal`{.Agda}) The entries at the keys of subformulas are handled by the same fact. If `e₁`{.Agda} is a table entry, the pair of a key `c₁`{.Agda} and a value `y₁`{.Agda}, and `c₁`{.Agda} is the pair of `ar`{.Agda} and the code of a formula `a`{.Agda} of arity `n`{.Agda}, then `y₁`{.Agda} is `SatW a`{.Agda}. This is `val≡`{.Agda} at the key of `a`{.Agda}, after rewriting the arity by `qa`{.Agda}.
<!--zh-->
**引理** (`subVal`{.Agda}) 子公式的键处的条目由同一条事实处理。若 `e₁`{.Agda} 是条目，即键 `c₁`{.Agda} 与取值 `y₁`{.Agda} 的有序对，且 `c₁`{.Agda} 是 `ar`{.Agda} 与元数为 `n`{.Agda} 的公式 `a`{.Agda} 的码的有序对，则 `y₁`{.Agda} 是 `SatW a`{.Agda}。这就是 `a`{.Agda} 的键处的 `val≡`{.Agda}，只需先用 `qa`{.Agda} 改写元数。
<!--ja-->
**補題** (`subVal`{.Agda}) 部分式の鍵での項目も同じ事実で扱う。`e₁`{.Agda} が表の項目、すなわち鍵 `c₁`{.Agda} と値 `y₁`{.Agda} の順序対であり、`c₁`{.Agda} が `ar`{.Agda} とアリティ `n`{.Agda} の論理式 `a`{.Agda} の符号の順序対であるなら、`y₁`{.Agda} は `SatW a`{.Agda} である。これは `a`{.Agda} の鍵での `val≡`{.Agda} であり、先に `qa`{.Agda} でアリティを書き換える。
<!--/-->


```agda
        subVal : (n : ℕ) (a : Formula Ab n) (c₁ y₁ e₁ : S) → ar .fst ≡ # n
               → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (y₁ .fst) → c₁ .fst ≡ pr (ar .fst) (cd a)
               → y₁ .fst ≡ (SatW a) .fst
        subVal n a c₁ y₁ e₁ qa e₁∈ ee₁ e₁' =
          val≡ a c₁ y₁ (e₁' ∙ cong (λ v → pr v (cd a)) qa) (subst (λ u → u ∈ᵗ Tv) ee₁ e₁∈)
```

<!--en-->
**Lemma** (`subValS`{.Agda}) For a body of the successor arity the key of the child entry is the pair of an arity `ar₊`{.Agda} and the code of the body, and `ar₊`{.Agda} equals the successor of `ar`{.Agda}, as the hypothesis `es`{.Agda} records. The same argument, with the arity rewritten by `es`{.Agda} and `qa`{.Agda}, shows that the child value `y₁`{.Agda} is `SatW a`{.Agda}.
<!--zh-->
**引理** (`subValS`{.Agda}) 对后继元数的主体，子条目的键是元数 `ar₊`{.Agda} 与主体的码的有序对，而 `ar₊`{.Agda} 等于 `ar`{.Agda} 的后继，这由假设 `es`{.Agda} 记录。同样的论证，用 `es`{.Agda} 与 `qa`{.Agda} 改写元数，就说明子条目的取值 `y₁`{.Agda} 是 `SatW a`{.Agda}。
<!--ja-->
**補題** (`subValS`{.Agda}) 後続アリティの本体では、子の項目の鍵はアリティ `ar₊`{.Agda} と本体の符号の順序対であり、`ar₊`{.Agda} は仮定 `es`{.Agda} が記録するとおり `ar`{.Agda} の後者に等しい。同じ議論を、`es`{.Agda} と `qa`{.Agda} でアリティを書き換えて行えば、子の値 `y₁`{.Agda} が `SatW a`{.Agda} であることが分かる。
<!--/-->


```agda
        subValS : (n : ℕ) (a : Formula Ab (suc n)) (c₁ y₁ e₁ ar₊ : S) → ar .fst ≡ # n
                → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (y₁ .fst) → c₁ .fst ≡ pr (ar₊ .fst) (cd a) → ar₊ .fst ≡ sucV (ar .fst)
                → y₁ .fst ≡ (SatW a) .fst
        subValS n a c₁ y₁ e₁ ar₊ qa e₁∈ ee₁ e₁' es =
          val≡ a c₁ y₁ (e₁' ∙ cong (λ v → pr v (cd a)) (es ∙ cong sucV qa)) (subst (λ u → u ∈ᵗ Tv) ee₁ e₁∈)
```

<!--en-->
**Definition** (`Data`{.Agda}) This is the information that a case needs. It consists of the arity `n`{.Agda} with the facts that `ar`{.Agda} is `# n`{.Agda} and `F`{.Agda} is `envSet W n`{.Agda}, a formula `ψ`{.Agda} over the alphabet whose code is `p`{.Agda}, and a match `MatchN (toℕ k) ψ (r .fst)`{.Agda} that exhibits the constructor and the components of `ψ`{.Agda}.
<!--zh-->
**定义** (`Data`{.Agda}) 这是一个情形所需的信息。它由元数 `n`{.Agda}、`ar`{.Agda} 是 `# n`{.Agda} 且 `F`{.Agda} 是 `envSet W n`{.Agda} 这两条事实、一条码为 `p`{.Agda} 的字母表上的公式 `ψ`{.Agda}，以及展示 `ψ`{.Agda} 的构造子与成分的匹配 `MatchN (toℕ k) ψ (r .fst)`{.Agda} 组成。
<!--ja-->
**定義** (`Data`{.Agda}) これは一つの場合が必要とする情報である。アリティ `n`{.Agda}、`ar`{.Agda} が `# n`{.Agda} で `F`{.Agda} が `envSet W n`{.Agda} であるという二つの事実、符号が `p`{.Agda} であるアルファベット上の論理式 `ψ`{.Agda}、そして `ψ`{.Agda} の構成子と成分を示す一致 `MatchN (toℕ k) ψ (r .fst)`{.Agda} からなる。
<!--/-->


```agda
        Data : Type (ℓ-suc ℓ)
        Data = Σ[ n ∶ ℕ ] ((ar .fst ≡ # n) × ((F .fst ≡ (envSet W n) .fst)
                 × (Σ[ ψ ∶ Formula Ab n ] ((p .fst ≡ cd ψ) × MatchN (toℕ k) ψ (r .fst)))))
```

<!--en-->
**Lemma** (`data'`{.Agda}) The data exist, under a sheaf existential. The lemma `arity`{.Agda} gives `n`{.Agda} for the tower entry `τ`{.Agda}. Then `decode`{.Agda}, applied to the key `c`{.Agda}, which is the pair of `# n`{.Agda} and `p`{.Agda}, gives a formula `ψ`{.Agda} with `p`{.Agda} equal to its code. Finally `matchAt`{.Agda} reads the shape of `ψ`{.Agda} at the tag `k`{.Agda} from the equation of `p`{.Agda} with the pair of `# (toℕ k)`{.Agda} and `r`{.Agda}. The two sheaf existentials are combined by `bind♯`{.Agda} and `map♯`{.Agda}.
<!--zh-->
**引理** (`data'`{.Agda}) 数据在层化存在量化之下存在。引理 `arity`{.Agda} 为塔的条目 `τ`{.Agda} 给出 `n`{.Agda}。随后 `decode`{.Agda} 作用于键 `c`{.Agda}，即 `# n`{.Agda} 与 `p`{.Agda} 的有序对，给出一条码为 `p`{.Agda} 的公式 `ψ`{.Agda}。最后 `matchAt`{.Agda} 根据 `p`{.Agda} 与 `# (toℕ k)`{.Agda} 和 `r`{.Agda} 的有序对相等，在标签 `k`{.Agda} 处读出 `ψ`{.Agda} 的形状。两个层化存在量化由 `bind♯`{.Agda} 与 `map♯`{.Agda} 组合起来。
<!--ja-->
**補題** (`data'`{.Agda}) データは層化存在量化の下で存在する。補題 `arity`{.Agda} が塔の項目 `τ`{.Agda} に対して `n`{.Agda} を与える。次に `decode`{.Agda} を、`# n`{.Agda} と `p`{.Agda} の順序対である鍵 `c`{.Agda} に適用すると、符号が `p`{.Agda} である論理式 `ψ`{.Agda} が得られる。最後に `matchAt`{.Agda} が、`p`{.Agda} が `# (toℕ k)`{.Agda} と `r`{.Agda} の順序対に等しいことから、タグ `k`{.Agda} での `ψ`{.Agda} の形を読む。二つの層化存在量化は `bind♯`{.Agda} と `map♯`{.Agda} で組み合わされる。
<!--/-->


```agda
        data' : ∥ Data ∥♯[ ℓ ]
        data' = bind♯ (arity τ ar F τ∈ eτ)
          (λ { (n , (qa , qF)) → map♯
            (λ { (ψ , qp) → n , (qa , qF , ψ , (qp , matchAt ψ (toℕ k) (r .fst) (sym qp ∙ ep))) })
            (decode c c∈ n (p .fst) (ec ∙ cong (λ v → pr v (p .fst)) qa)) })
```

<!--en-->
The relation of each tag is established by one submodule of `Fill`{.Agda}, matching the patterns of the first half. The first, `BinFill`{.Agda}, treats the binary connectives. It is parameterized by the connective `op`{.Agda} on formulas over `S`{.Agda}, its counterpart `opA`{.Agda} over the alphabet, and the bridge for them, which gives the extension of `SatW (opA a b)`{.Agda} for two positions `y₁`{.Agda} and `y₂`{.Agda} that hold the satisfaction sets of `a`{.Agda} and `b`{.Agda}.
<!--zh-->
每个标签的关系由 `Fill`{.Agda} 的一个子模块建立，与前半部分的模式相对应。第一个是 `BinFill`{.Agda}，处理二元联结词。它以 `S`{.Agda} 上公式的联结词 `op`{.Agda}、字母表上公式的对应联结词 `opA`{.Agda}，以及它们的桥接为参数；对保存 `a`{.Agda} 与 `b`{.Agda} 的满足关系集的两个位置 `y₁`{.Agda} 与 `y₂`{.Agda}，桥接给出 `SatW (opA a b)`{.Agda} 的外延。
<!--ja-->
各タグの関係は `Fill`{.Agda} の一つの部分モジュールで確立され、前半の型に対応する。一つ目の `BinFill`{.Agda} は二項結合子を扱う。パラメータは、`S`{.Agda} 上の論理式の結合子 `op`{.Agda}、アルファベット上のその対応物 `opA`{.Agda}、そしてそれらの橋渡しである。橋渡しは、`a`{.Agda} と `b`{.Agda} の充足関係の集合を保持する二つの位置 `y₁`{.Agda} と `y₂`{.Agda} について、`SatW (opA a b)`{.Agda} の外延を与える。
<!--/-->


```agda
        module BinFill (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
          (opA : ∀ {j} → Formula Ab j → Formula Ab j → Formula Ab j)
          (bridge : ∀ {n} (a b : Formula Ab n) {j : ℕ} (env : Vec S j) (y₁ y₂ : Fin j)
                  → (lookup y₁ env) .fst ≡ (SatW a) .fst → (lookup y₂ env) .fst ≡ (SatW b) .fst
                  → ExtFact ((SatW (opA a b)) .fst) ((envSet W n) .fst)
```

<!--en-->
Unlike in `binCase`{.Agda}, the bridge is quantified over all formulas `a`{.Agda} and `b`{.Agda}, because the formula is found only afterwards, by decoding, and cannot be fixed in advance.
<!--zh-->
与 `binCase`{.Agda} 不同，这里的桥接对所有公式 `a`{.Agda} 与 `b`{.Agda} 全称量化，因为公式只能在事后通过解码找到，无法预先固定。
<!--ja-->
`binCase`{.Agda} と違って、ここでは橋渡しがすべての論理式 `a`{.Agda} と `b`{.Agda} について量化される。論理式は後から復号によって見つかるもので、あらかじめ固定できないからである。
<!--/-->


```agda
                      (λ z → ⟨ (z ∷ env) ⊨̃ op (var i0 ∈̇ var (suc y₁)) (var i0 ∈̇ var (suc y₂)) ⟩♯)) where
```

<!--en-->
**Lemma** (`go`{.Agda}) Let `ψ`{.Agda} be `opA a b`{.Agda}, let `qa`{.Agda}, `qF`{.Agda} and `qp`{.Agda} be the facts about `ar`{.Agda}, `F`{.Agda} and `p`{.Agda}, and let `qr`{.Agda} say that the payload `r`{.Agda} is the pair of the codes of `a`{.Agda} and `b`{.Agda}. Then the relation `R.binRel op`{.Agda} holds in `frame`{.Agda}. **Proof** The lemma `RR.bin-in`{.Agda} reduces the goal to arbitrary components `a'`{.Agda} and `b'`{.Agda} of the payload and arbitrary child entries `e₁`{.Agda} and `e₂`{.Agda} at the keys built from them. Injectivity of pairing, `pr-inj`{.Agda}, identifies these components with the codes of `a`{.Agda} and `b`{.Agda}, and `subVal`{.Agda} makes the value `y₁`{.Agda} of the first child entry the satisfaction set of `a`{.Agda}.
<!--zh-->
**引理** (`go`{.Agda}) 设 `ψ`{.Agda} 是 `opA a b`{.Agda}，设 `qa`{.Agda}、`qF`{.Agda}、`qp`{.Agda} 是关于 `ar`{.Agda}、`F`{.Agda}、`p`{.Agda} 的事实，并设 `qr`{.Agda} 说载荷 `r`{.Agda} 是 `a`{.Agda} 与 `b`{.Agda} 的码的有序对。那么关系 `R.binRel op`{.Agda} 在 `frame`{.Agda} 中成立。**证明** 引理 `RR.bin-in`{.Agda} 把目标化归为：对载荷的任意分量 `a'`{.Agda}、`b'`{.Agda}，以及由它们构成的键处的任意子条目 `e₁`{.Agda}、`e₂`{.Agda}。有序对的单射性 `pr-inj`{.Agda} 把这些分量与 `a`{.Agda}、`b`{.Agda} 的码等同，`subVal`{.Agda} 则使第一个子条目的取值 `y₁`{.Agda} 成为 `a`{.Agda} 的满足关系集。
<!--ja-->
**補題** (`go`{.Agda}) `ψ`{.Agda} を `opA a b`{.Agda} とし、`qa`{.Agda}、`qF`{.Agda}、`qp`{.Agda} を `ar`{.Agda}、`F`{.Agda}、`p`{.Agda} についての事実とし、`qr`{.Agda} はペイロード `r`{.Agda} が `a`{.Agda} と `b`{.Agda} の符号の順序対であることを述べるとする。このとき関係 `R.binRel op`{.Agda} は `frame`{.Agda} で成り立つ。**証明** 補題 `RR.bin-in`{.Agda} が、目標を、ペイロードの任意の成分 `a'`{.Agda} と `b'`{.Agda}、およびそれらから作られる鍵での任意の子の項目 `e₁`{.Agda} と `e₂`{.Agda} についての主張に帰着させる。順序対の単射性 `pr-inj`{.Agda} がこれらの成分を `a`{.Agda} と `b`{.Agda} の符号と同一視し、`subVal`{.Agda} が一つ目の子の項目の値 `y₁`{.Agda} を `a`{.Agda} の充足関係の集合にする。
<!--/-->


```agda
          go : (n : ℕ) (a b ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ opA a b → r .fst ≡ pr (cd a) (cd b) → ⟨ frame ⊨̃ R.binRel op ⟩♯
          go n a b ψ qa qF qp qψ qr = RR.bin-in op (λ a' b' s' c₁ y₁ s₁ e₁ c₂ y₂ s₂ e₂ er e₁∈ ee₁ e₁' e₂∈ ee₂ e₂' →
            let pq = pr-inj (sym er ∙ qr)
                y₁≡ = subVal n a c₁ y₁ e₁ qa e₁∈ ee₁ (e₁' ∙ cong (pr (ar .fst)) (pq .fst))
```

<!--en-->
The same holds for the second child, which gives `y₂≡`{.Agda}. The environment `env`{.Agda} of the extension statement lists the eleven new elements in front of `frame`{.Agda}. The lemma `transfer`{.Agda} turns the extension of `SatW (opA a b)`{.Agda} that `bridge`{.Agda} gives, with `y₁`{.Agda} and `y₂`{.Agda} at the positions `i4`{.Agda} and `i0`{.Agda}, into the statement about `y`{.Agda} that `RR.bin-in`{.Agda} requires. The equation `qψ`{.Agda} identifies `ψ`{.Agda} with `opA a b`{.Agda}.
<!--zh-->
第二个子条目同理，得到 `y₂≡`{.Agda}。外延陈述所在的环境 `env`{.Agda} 把十一个新元素列在 `frame`{.Agda} 之前。引理 `transfer`{.Agda} 把 `bridge`{.Agda} 所给出的 `SatW (opA a b)`{.Agda} 的外延 (其中 `y₁`{.Agda} 与 `y₂`{.Agda} 位于位置 `i4`{.Agda} 与 `i0`{.Agda}) 转为 `RR.bin-in`{.Agda} 所要求的关于 `y`{.Agda} 的陈述。等式 `qψ`{.Agda} 把 `ψ`{.Agda} 与 `opA a b`{.Agda} 等同起来。
<!--ja-->
二つ目の子についても同様で、`y₂≡`{.Agda} が得られる。外延の主張の環境 `env`{.Agda} は、十一個の新しい要素を `frame`{.Agda} の前に並べたものである。補題 `transfer`{.Agda} は、`bridge`{.Agda} が与える `SatW (opA a b)`{.Agda} の外延 (`y₁`{.Agda} と `y₂`{.Agda} は位置 `i4`{.Agda} と `i0`{.Agda} にある) を、`RR.bin-in`{.Agda} が要求する `y`{.Agda} についての主張に変える。等式 `qψ`{.Agda} が `ψ`{.Agda} を `opA a b`{.Agda} と同一視する。
<!--/-->


```agda
                y₂≡ = subVal n b c₂ y₂ e₂ qa e₂∈ ee₂ (e₂' ∙ cong (pr (ar .fst)) (pq .snd))
                env = y₂ ∷ c₂ ∷ s₂ ∷ e₂ ∷ y₁ ∷ c₁ ∷ s₁ ∷ e₁ ∷ b' ∷ a' ∷ s' ∷ frame
            in transfer n (opA a b) qa qF (qp ∙ cong cd qψ) env (R.binBody op)
                 (bridge a b env i4 i0 y₁≡ y₂≡))
```

<!--en-->
The submodule `QuFill`{.Agda} treats the unbounded quantifiers in the same way. Its parameters are the clause quantifier `q`{.Agda}, the constructor `qA`{.Agda} on formulas over the alphabet and the bridge for them, as in `quCase`{.Agda}.
<!--zh-->
子模块 `QuFill`{.Agda} 以同样的方式处理无界量词。它的参数与 `quCase`{.Agda} 中一样：子句量词 `q`{.Agda}、字母表上公式的构造子 `qA`{.Agda}，以及它们的桥接。
<!--ja-->
部分モジュール `QuFill`{.Agda} は非有界量化子を同じように扱う。パラメータは `quCase`{.Agda} と同じく、節の量化子 `q`{.Agda}、アルファベット上の論理式の構成子 `qA`{.Agda}、そしてそれらの橋渡しである。
<!--/-->


```agda
        module QuFill (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
          (qA : ∀ {j} → Formula Ab (suc j) → Formula Ab j)
          (bridge : ∀ {n} (a : Formula Ab (suc n)) {j : ℕ} (env : Vec S j) (wi y₁i : Fin j)
                  → (lookup wi env) .fst ≡ Wv → (lookup y₁i env) .fst ≡ (SatW a) .fst
                  → ExtFact ((SatW (qA a)) .fst) ((envSet W n) .fst)
```

<!--en-->
The bridge again quantifies over all bodies `a`{.Agda}, and takes the position `wi`{.Agda} of `W`{.Agda} and the position `y₁i`{.Agda} of the satisfaction set of the body.
<!--zh-->
桥接同样对所有主体 `a`{.Agda} 全称量化，并取 `W`{.Agda} 的位置 `wi`{.Agda} 与主体的满足关系集的位置 `y₁i`{.Agda}。
<!--ja-->
橋渡しはここでもすべての本体 `a`{.Agda} について量化され、`W`{.Agda} の位置 `wi`{.Agda} と本体の充足関係の集合の位置 `y₁i`{.Agda} を取る。
<!--/-->


```agda
                      (λ z → ⟨ (z ∷ env) ⊨̃ q (var (suc wi)) (∃̇∈ (var (suc (suc y₁i))) (consAtL i0 i1 i2)) ⟩♯)) where
```

<!--en-->
**Lemma** (`go`{.Agda}) Let `ψ`{.Agda} be `qA a`{.Agda} for a body `a`{.Agda} of the successor arity, with the payload `r`{.Agda} the code of `a`{.Agda}. Then the relation `R.quRel q`{.Agda} holds in `frame`{.Agda}. **Proof** The lemma `RR.qu-in`{.Agda} reduces the goal to an arbitrary child entry `e'`{.Agda} at a key `c₁`{.Agda}, the pair of an arity `ar₊`{.Agda} and the payload. The facts `qr`{.Agda} and `es`{.Agda}, that the payload is the code of `a`{.Agda} and that `ar₊`{.Agda} is the successor of `ar`{.Agda}, let `subValS`{.Agda} identify the value `y₁`{.Agda} with the satisfaction set of `a`{.Agda}.
<!--zh-->
**引理** (`go`{.Agda}) 设 `ψ`{.Agda} 是后继元数的主体 `a`{.Agda} 的 `qA a`{.Agda}，其载荷 `r`{.Agda} 是 `a`{.Agda} 的码。那么关系 `R.quRel q`{.Agda} 在 `frame`{.Agda} 中成立。**证明** 引理 `RR.qu-in`{.Agda} 把目标化归为：对键 `c₁`{.Agda} (元数 `ar₊`{.Agda} 与载荷的有序对) 处的任意子条目 `e'`{.Agda}。事实 `qr`{.Agda} 与 `es`{.Agda} 说载荷是 `a`{.Agda} 的码、`ar₊`{.Agda} 是 `ar`{.Agda} 的后继，于是 `subValS`{.Agda} 把取值 `y₁`{.Agda} 与 `a`{.Agda} 的满足关系集等同起来。
<!--ja-->
**補題** (`go`{.Agda}) `ψ`{.Agda} を、後続アリティの本体 `a`{.Agda} についての `qA a`{.Agda} とし、ペイロード `r`{.Agda} は `a`{.Agda} の符号であるとする。このとき関係 `R.quRel q`{.Agda} は `frame`{.Agda} で成り立つ。**証明** 補題 `RR.qu-in`{.Agda} が、目標を、鍵 `c₁`{.Agda} (アリティ `ar₊`{.Agda} とペイロードの順序対) での任意の子の項目 `e'`{.Agda} についての主張に帰着させる。事実 `qr`{.Agda} と `es`{.Agda}、すなわちペイロードが `a`{.Agda} の符号であることと `ar₊`{.Agda} が `ar`{.Agda} の後者であることから、`subValS`{.Agda} が値 `y₁`{.Agda} を `a`{.Agda} の充足関係の集合と同一視する。
<!--/-->


```agda
          go : (n : ℕ) (a : Formula Ab (suc n)) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ qA a → r .fst ≡ cd a → ⟨ frame ⊨̃ R.quRel q ⟩♯
          go n a ψ qa qF qp qψ qr = RR.qu-in q (λ c₁ y₁ ar₊ s' s'' e' e'∈ ee₁ e₁' es →
            let y₁≡ = subValS n a c₁ y₁ e' ar₊ qa e'∈ ee₁ (e₁' ∙ cong (pr (ar₊ .fst)) qr) es
                env = ar₊ ∷ s'' ∷ y₁ ∷ c₁ ∷ s' ∷ e' ∷ frame
```

<!--en-->
Then `transfer`{.Agda} converts the extension of `SatW (qA a)`{.Agda} that `bridge`{.Agda} gives, with `W`{.Agda} at the position `sh 18 w`{.Agda} and the child value `y₁`{.Agda} at `i2`{.Agda}, into the statement that `RR.qu-in`{.Agda} asks for.
<!--zh-->
随后 `transfer`{.Agda} 把 `bridge`{.Agda} 所给出的 `SatW (qA a)`{.Agda} 的外延 (其中 `W`{.Agda} 在位置 `sh 18 w`{.Agda}，子条目的取值 `y₁`{.Agda} 在 `i2`{.Agda}) 转为 `RR.qu-in`{.Agda} 所要求的陈述。
<!--ja-->
続いて `transfer`{.Agda} が、`bridge`{.Agda} が与える `SatW (qA a)`{.Agda} の外延 (`W`{.Agda} は位置 `sh 18 w`{.Agda}、子の値 `y₁`{.Agda} は `i2`{.Agda} にある) を、`RR.qu-in`{.Agda} が求める主張に変える。
<!--/-->


```agda
            in transfer n (qA a) qa qF (qp ∙ cong cd qψ) env (R.quBody q)
                 (bridge a env (sh 18 w) i2 qw y₁≡))
```

<!--en-->
The submodule `BqFill`{.Agda} treats the bounded quantifiers, with the parameters of `bqCase`{.Agda}: the clause quantifier `q`{.Agda} and connective `op`{.Agda}, the constructor `qA`{.Agda}, the inner formula `body`{.Agda} of the clause and the equation `bodyIs`{.Agda} that unfolds it.
<!--zh-->
子模块 `BqFill`{.Agda} 处理有界量词，参数与 `bqCase`{.Agda} 相同：子句量词 `q`{.Agda} 与联结词 `op`{.Agda}、构造子 `qA`{.Agda}、子句的内层公式 `body`{.Agda}，以及把它展开的等式 `bodyIs`{.Agda}。
<!--ja-->
部分モジュール `BqFill`{.Agda} は有界量化子を扱い、パラメータは `bqCase`{.Agda} と同じである。節の量化子 `q`{.Agda} と結合子 `op`{.Agda}、構成子 `qA`{.Agda}、節の内側の論理式 `body`{.Agda}、それを展開する等式 `bodyIs`{.Agda} である。
<!--/-->


```agda
        module BqFill (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
          (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
          (qA : ∀ {j} → Term Ab j → Formula Ab (suc j) → Formula Ab j)
          (body : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Fin j → Formula S (1 + j))
          (bodyIs : ∀ {j} (wi ti y₁i N0i N1i : Fin j)
```

<!--en-->
The equation `bodyIs`{.Agda} unfolds `body`{.Agda} as in `bqCase`{.Agda}. The bridge is quantified over all terms `t`{.Agda} and bodies `a`{.Agda} of the right arities, and takes the positions of `W`{.Agda}, of the code of `t`{.Agda} and of the satisfaction set of `a`{.Agda}.
<!--zh-->
等式 `bodyIs`{.Agda} 的展开方式与 `bqCase`{.Agda} 中相同。桥接对所有适当元数的词项 `t`{.Agda} 与主体 `a`{.Agda} 全称量化，并取 `W`{.Agda}、`t`{.Agda} 的码和 `a`{.Agda} 的满足关系集的位置。
<!--ja-->
等式 `bodyIs`{.Agda} は `body`{.Agda} を `bqCase`{.Agda} と同じように展開する。橋渡しは、適切なアリティのすべての項 `t`{.Agda} と本体 `a`{.Agda} について量化され、`W`{.Agda}、`t`{.Agda} の符号、`a`{.Agda} の充足関係の集合の位置を取る。
<!--/-->


```agda
                  → body wi ti y₁i N0i N1i
                  ≡ q (var (suc wi)) (op (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)))
                      (q (var (suc (suc wi))) (op (var i0 ∈̇ var i1) (∃̇∈ (var (suc (suc (suc y₁i)))) (consAtL i0 i1 i3))))))
          (bridge : ∀ {n} (t : Term Ab n) (a : Formula Ab (suc n)) {j : ℕ} (env : Vec S j) (wi ti y₁i N0i N1i : Fin j)
                  → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup y₁i env) .fst ≡ (SatW a) .fst
```

<!--en-->
It also takes the positions of the numerals 0 and 1, and concludes with the extension given by `body`{.Agda}.
<!--zh-->
它还取数码 0 与 1 的位置，结论是由 `body`{.Agda} 给出的外延。
<!--ja-->
さらに数項 0 と 1 の位置を取り、`body`{.Agda} が与える外延を結論とする。
<!--/-->


```agda
                  → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                  → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ body wi ti y₁i N0i N1i ⟩♯)) where
```

<!--en-->
**Lemma** (`go`{.Agda}) Let `ψ`{.Agda} be `qA t a`{.Agda} and let the payload `r`{.Agda} be the pair of the codes of `t`{.Agda} and `a`{.Agda}. Then the relation `R.bqRel q op`{.Agda} holds in `frame`{.Agda}. **Proof** The lemma `RR.bq-in`{.Agda} reduces the goal to arbitrary components `t'`{.Agda} and `a'`{.Agda} of the payload and an arbitrary child entry `e'`{.Agda}. Injectivity of pairing gives `pq`{.Agda}, which identifies `t'`{.Agda} and `a'`{.Agda} with the codes of `t`{.Agda} and `a`{.Agda}, and `subValS`{.Agda} makes the value `y₁`{.Agda} of the child entry the satisfaction set of `a`{.Agda}.
<!--zh-->
**引理** (`go`{.Agda}) 设 `ψ`{.Agda} 是 `qA t a`{.Agda}，设载荷 `r`{.Agda} 是 `t`{.Agda} 与 `a`{.Agda} 的码的有序对。那么关系 `R.bqRel q op`{.Agda} 在 `frame`{.Agda} 中成立。**证明** 引理 `RR.bq-in`{.Agda} 把目标化归为：对载荷的任意分量 `t'`{.Agda}、`a'`{.Agda} 和任意子条目 `e'`{.Agda}。有序对的单射性给出 `pq`{.Agda}，它把 `t'`{.Agda} 与 `a'`{.Agda} 同 `t`{.Agda}、`a`{.Agda} 的码等同，`subValS`{.Agda} 则使子条目的取值 `y₁`{.Agda} 成为 `a`{.Agda} 的满足关系集。
<!--ja-->
**補題** (`go`{.Agda}) `ψ`{.Agda} を `qA t a`{.Agda} とし、ペイロード `r`{.Agda} は `t`{.Agda} と `a`{.Agda} の符号の順序対であるとする。このとき関係 `R.bqRel q op`{.Agda} は `frame`{.Agda} で成り立つ。**証明** 補題 `RR.bq-in`{.Agda} が、目標を、ペイロードの任意の成分 `t'`{.Agda} と `a'`{.Agda}、および任意の子の項目 `e'`{.Agda} についての主張に帰着させる。順序対の単射性が `pq`{.Agda} を与え、これが `t'`{.Agda} と `a'`{.Agda} を `t`{.Agda} と `a`{.Agda} の符号と同一視する。`subValS`{.Agda} が子の項目の値 `y₁`{.Agda} を `a`{.Agda} の充足関係の集合にする。
<!--/-->


```agda
          go : (n : ℕ) (t : Term Ab n) (a : Formula Ab (suc n)) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ qA t a → r .fst ≡ pr (ct t) (cd a) → ⟨ frame ⊨̃ R.bqRel q op ⟩♯
          go n t a ψ qa qF qp qψ qr = RR.bq-in q op (λ t' a' s' c₁ y₁ ar₊ s₁ s'' e' er e'∈ ee₁ e₁' es →
            let pq = pr-inj (sym er ∙ qr)
                y₁≡ = subValS n a c₁ y₁ e' ar₊ qa e'∈ ee₁ (e₁' ∙ cong (pr (ar₊ .fst)) (pq .snd)) es
```

<!--en-->
As in `bqCase`{.Agda}, the extension supplied by `bridge`{.Agda} is about `body`{.Agda}, while the relation speaks of `R.bqBody q op`{.Agda}. The equation `bodyIs`{.Agda} identifies the two, and `transfer`{.Agda} converts the extension. The five positions hold `W`{.Agda} by `qw`{.Agda}, the code of `t`{.Agda} by the first component of `pq`{.Agda}, the satisfaction set of `a`{.Agda} by `y₁≡`{.Agda}, and the numerals by `tg`{.Agda}.
<!--zh-->
与 `bqCase`{.Agda} 中一样，`bridge`{.Agda} 所给出的外延谈论的是 `body`{.Agda}，而关系谈论的是 `R.bqBody q op`{.Agda}。等式 `bodyIs`{.Agda} 把两者等同起来，`transfer`{.Agda} 再转换外延。五个位置分别由 `qw`{.Agda} 保存 `W`{.Agda}，由 `pq`{.Agda} 的第一分量保存 `t`{.Agda} 的码，由 `y₁≡`{.Agda} 保存 `a`{.Agda} 的满足关系集，由 `tg`{.Agda} 保存数码。
<!--ja-->
`bqCase`{.Agda} と同じく、`bridge`{.Agda} が与える外延は `body`{.Agda} についてのものであり、関係は `R.bqBody q op`{.Agda} について述べる。等式 `bodyIs`{.Agda} が両者を同一視し、`transfer`{.Agda} が外延を変換する。五つの位置は、`qw`{.Agda} により `W`{.Agda} を、`pq`{.Agda} の第一成分により `t`{.Agda} の符号を、`y₁≡`{.Agda} により `a`{.Agda} の充足関係の集合を、`tg`{.Agda} により数項を保持する。
<!--/-->


```agda
                env = ar₊ ∷ s'' ∷ y₁ ∷ c₁ ∷ s₁ ∷ e' ∷ a' ∷ t' ∷ s' ∷ frame
            in transfer n (qA t a) qa qF (qp ∙ cong cd qψ) env (R.bqBody q op)
                   (subst (λ φ → ExtFact ((SatW (qA t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ φ ⟩♯))
                     (bodyIs (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)))
                     (bridge t a env (sh 21 w) i7 i2 (sh 21 (N f0)) (sh 21 (N f1)) qw (pq .fst) y₁≡ (tg f0) (tg f1))))
```

<!--en-->
The submodule `AtomFill`{.Agda} treats the atoms, with the atom constructor `opA`{.Agda}, the atomic condition `rel`{.Agda} on the values of the two terms and the bridge, as in `atomCase`{.Agda}.
<!--zh-->
子模块 `AtomFill`{.Agda} 处理原子公式，参数与 `atomCase`{.Agda} 中相同：原子公式的构造子 `opA`{.Agda}、对两个词项的值的原子条件 `rel`{.Agda}，以及桥接。
<!--ja-->
部分モジュール `AtomFill`{.Agda} は原子論理式を扱い、`atomCase`{.Agda} と同じく、原子論理式の構成子 `opA`{.Agda}、二つの項の値についての原子の条件 `rel`{.Agda}、そして橋渡しを取る。
<!--/-->


```agda
        module AtomFill (opA : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j) (rel : Formula S (18 + m))
          (bridge : ∀ {n} (t u : Term Ab n) (env : Vec S (15 + m)) (wi ti ui N0i N1i : Fin (15 + m))
                  → (lookup wi env) .fst ≡ Wv → (lookup ti env) .fst ≡ ct t → (lookup ui env) .fst ≡ ct u
                  → (lookup N0i env) .fst ≡ # 0 → (lookup N1i env) .fst ≡ # 1
                  → ExtFact ((SatW (opA t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨̃ atomEx wi ti ui N0i N1i rel ⟩♯)) where
```

<!--en-->
**Lemma** (`go`{.Agda}) Let `ψ`{.Agda} be `opA t u`{.Agda} and let the payload `r`{.Agda} be the pair of the codes of `t`{.Agda} and `u`{.Agda}. Then the relation `R.atomRel rel`{.Agda} holds in `frame`{.Agda}. **Proof** There are no child entries. The lemma `RR.atom-in`{.Agda} reduces the goal to arbitrary components `t'`{.Agda} and `u'`{.Agda} of the payload, and injectivity of pairing identifies them with the codes of `t`{.Agda} and `u`{.Agda}, as `pq`{.Agda} records.
<!--zh-->
**引理** (`go`{.Agda}) 设 `ψ`{.Agda} 是 `opA t u`{.Agda}，设载荷 `r`{.Agda} 是 `t`{.Agda} 与 `u`{.Agda} 的码的有序对。那么关系 `R.atomRel rel`{.Agda} 在 `frame`{.Agda} 中成立。**证明** 没有子条目。引理 `RR.atom-in`{.Agda} 把目标化归为载荷的任意分量 `t'`{.Agda} 与 `u'`{.Agda}，有序对的单射性把它们同 `t`{.Agda}、`u`{.Agda} 的码等同，这记录在 `pq`{.Agda} 中。
<!--ja-->
**補題** (`go`{.Agda}) `ψ`{.Agda} を `opA t u`{.Agda} とし、ペイロード `r`{.Agda} は `t`{.Agda} と `u`{.Agda} の符号の順序対であるとする。このとき関係 `R.atomRel rel`{.Agda} は `frame`{.Agda} で成り立つ。**証明** 子の項目はない。補題 `RR.atom-in`{.Agda} が目標をペイロードの任意の成分 `t'`{.Agda} と `u'`{.Agda} についての主張に帰着させ、順序対の単射性がそれらを `t`{.Agda} と `u`{.Agda} の符号と同一視する。これは `pq`{.Agda} に記録される。
<!--/-->


```agda
          go : (n : ℕ) (t u : Term Ab n) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
             → p .fst ≡ cd ψ → ψ ≡ opA t u → r .fst ≡ pr (ct t) (ct u) → ⟨ frame ⊨̃ R.atomRel rel ⟩♯
          go n t u ψ qa qF qp qψ qr = RR.atom-in rel (λ t' u' s' er →
            let pq = pr-inj (sym er ∙ qr)
                env = u' ∷ t' ∷ s' ∷ frame
```

<!--en-->
The bridge, at the positions of `W`{.Agda}, of the two term codes and of the numerals, gives the extension of `SatW (opA t u)`{.Agda}, and `transfer`{.Agda} carries it to the value `y`{.Agda}.
<!--zh-->
桥接在 `W`{.Agda}、两个词项码与数码的位置上给出 `SatW (opA t u)`{.Agda} 的外延，`transfer`{.Agda} 把它带到取值 `y`{.Agda} 上。
<!--ja-->
橋渡しは、`W`{.Agda}、二つの項の符号、数項の位置で `SatW (opA t u)`{.Agda} の外延を与え、`transfer`{.Agda} がそれを値 `y`{.Agda} へ運ぶ。
<!--/-->


```agda
            in transfer n (opA t u) qa qF (qp ∙ cong cd qψ) env (R.atomBody rel)
                   (bridge t u env (sh 15 w) i1 i0 (sh 15 (N f0)) (sh 15 (N f1)) qw (pq .fst) (pq .snd) (tg f0) (tg f1)))
```

<!--en-->
**Lemma** (`botGo`{.Agda}) Falsity has no components and needs no submodule. If `ψ`{.Agda} is `⊥̇`{.Agda}, the relation `R.botRel`{.Agda} is itself an extension statement. The bridge `botBridge`{.Agda} gives the extension of `SatW ⊥̇`{.Agda}, `transfer`{.Agda} moves it to `y`{.Agda}, and `extB-in`{.Agda} packs it into the relation.
<!--zh-->
**引理** (`botGo`{.Agda}) 假没有成分，不需要子模块。若 `ψ`{.Agda} 是 `⊥̇`{.Agda}，关系 `R.botRel`{.Agda} 本身就是一条外延陈述。桥接 `botBridge`{.Agda} 给出 `SatW ⊥̇`{.Agda} 的外延，`transfer`{.Agda} 把它移到 `y`{.Agda}，`extB-in`{.Agda} 再把它装进关系。
<!--ja-->
**補題** (`botGo`{.Agda}) 偽は成分をもたず、部分モジュールを必要としない。`ψ`{.Agda} が `⊥̇`{.Agda} であるなら、関係 `R.botRel`{.Agda} はそれ自体が外延の主張である。橋渡し `botBridge`{.Agda} が `SatW ⊥̇`{.Agda} の外延を与え、`transfer`{.Agda} がそれを `y`{.Agda} へ移し、`extB-in`{.Agda} がそれを関係に詰める。
<!--/-->


```agda
        botGo : (n : ℕ) (ψ : Formula Ab n) → ar .fst ≡ # n → F .fst ≡ (envSet W n) .fst
              → p .fst ≡ cd ψ → ψ ≡ ⊥̇ → ⟨ frame ⊨̃ R.botRel ⟩♯
        botGo n ψ qa qF qp qψ = extB-in i0 i8 ⊥̇ frame
          (transfer n ⊥̇ qa qF (qp ∙ cong cd qψ) frame ⊥̇ (botBridge n frame))
```

<!--en-->
**Lemma** (`fill`{.Agda}) With the data of a case at hand, the relation of the tag follows. **Proof** By cases on the tag `k`{.Agda} and on the match. For the membership atom, tag `f0`{.Agda}, `Fill.AtomFill.go`{.Agda} is applied to the atom `var i1 ∈̇ var i0`{.Agda} and to the bridge `AtomBridge.atomBridge`{.Agda} with membership as the relation between the values of the terms, exactly as in `pinned`{.Agda}.
<!--zh-->
**引理** (`fill`{.Agda}) 有了一个情形的数据，标签的关系便成立。**证明** 对标签 `k`{.Agda} 和匹配作情形分析。对成员关系原子公式，即标签 `f0`{.Agda}，把 `Fill.AtomFill.go`{.Agda} 用于原子条件 `var i1 ∈̇ var i0`{.Agda}，并取桥接 `AtomBridge.atomBridge`{.Agda}，以成员关系作为词项的值之间的关系，与 `pinned`{.Agda} 中完全一样。
<!--ja-->
**補題** (`fill`{.Agda}) 一つの場合のデータが手元にあれば、そのタグの関係が従う。**証明** タグ `k`{.Agda} と一致についての場合分けによる。所属の原子論理式、すなわちタグ `f0`{.Agda} では、`Fill.AtomFill.go`{.Agda} を原子の条件 `var i1 ∈̇ var i0`{.Agda} と橋渡し `AtomBridge.atomBridge`{.Agda} に適用する。項の値の間の関係として所属を取る点は、`pinned`{.Agda} とまったく同じである。
<!--/-->


```agda
      fill : (k : Fin 10) (A : Args k) → Fill.Data k A → Fill.Goal k A
      fill f0 A (n , (qa , qF , ψ , (qp , (t , u , (qψ , qr))))) =
        Fill.AtomFill.go f0 A _∈̇_ (var i1 ∈̇ var i0)
          (λ t u env wi ti ui N0i N1i qw' qt qu q0 q1 →
            AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _∈̇_ (λ v x → v ∈ᵗ x)
```

<!--en-->
The pair of identities in the fourth line plays the part that `memAgree`{.Agda} plays in the first half. The equality atom, tag `f1`{.Agda}, is the same with `_≐_`{.Agda}.
<!--zh-->
第四行中的一对恒等函数起的作用，就是前半部分中 `memAgree`{.Agda} 的作用。相等原子公式，即标签 `f1`{.Agda}，同理，只需换成 `_≐_`{.Agda}。
<!--ja-->
四行目の恒等写像の対は、前半で `memAgree`{.Agda} が果たす役割を担う。等号の原子論理式、すなわちタグ `f1`{.Agda} も、`_≐_`{.Agda} に替えるだけで同様である。
<!--/-->


```agda
              (var i1 ∈̇ var i0) (λ z v x → (λ h → h) , (λ h → h)) (λ ρ h → h) (λ ρ h → h))
          n t u ψ qa qF qp qψ qr
      fill f1 A (n , (qa , qF , ψ , (qp , (t , u , (qψ , qr))))) =
        Fill.AtomFill.go f1 A _≐_ (var i1 ≐ var i0)
          (λ t u env wi ti ui N0i N1i qw' qt qu q0 q1 →
```

<!--en-->
For equality, `eqAgree`{.Agda} plays the corresponding part, and the relation between the values is the equality of sets. Conjunction and disjunction, tags `f2`{.Agda} and `f3`{.Agda}, use `BinFill`{.Agda} with `andBridge`{.Agda} and `orBridge`{.Agda}.
<!--zh-->
对相等，对应的作用由 `eqAgree`{.Agda} 承担，值之间的关系是集合的相等。合取与析取，即标签 `f2`{.Agda} 与 `f3`{.Agda}，使用 `BinFill`{.Agda}，桥接是 `andBridge`{.Agda} 与 `orBridge`{.Agda}。
<!--ja-->
等号では、対応する役割を `eqAgree`{.Agda} が担い、値の間の関係は集合の等式である。連言と選言、すなわちタグ `f2`{.Agda} と `f3`{.Agda} は、`BinFill`{.Agda} を `andBridge`{.Agda} と `orBridge`{.Agda} とともに用いる。
<!--/-->


```agda
            AtomBridge.atomBridge t u env wi ti ui N0i N1i qw' qt qu q0 q1 _≐_ (λ v x → v ≡ x)
              (var i1 ≐ var i0) (λ z v x → (λ h → h) , (λ h → h)) (λ ρ h → h) (λ ρ h → h))
          n t u ψ qa qF qp qψ qr
      fill f2 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f2 A _∧̇_ _∧̇_ andBridge n a b ψ qa qF qp qψ qr
      fill f3 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f3 A _∨̇_ _∨̇_ orBridge n a b ψ qa qF qp qψ qr
```

<!--en-->
Implication, tag `f4`{.Agda}, is the same with `impBridge`{.Agda}. Falsity, tag `f5`{.Agda}, is `botGo`{.Agda}. The unbounded quantifiers, tags `f6`{.Agda} and `f7`{.Agda}, use `QuFill`{.Agda} with `exBridge`{.Agda} and `allBridge`{.Agda}. The bounded quantifiers follow.
<!--zh-->
蕴含，即标签 `f4`{.Agda}，同理，桥接是 `impBridge`{.Agda}。假，即标签 `f5`{.Agda}，是 `botGo`{.Agda}。无界量词，即标签 `f6`{.Agda} 与 `f7`{.Agda}，使用 `QuFill`{.Agda}，桥接是 `exBridge`{.Agda} 与 `allBridge`{.Agda}。有界量词随后处理。
<!--ja-->
含意、すなわちタグ `f4`{.Agda} は、橋渡し `impBridge`{.Agda} で同様である。偽、すなわちタグ `f5`{.Agda} は `botGo`{.Agda} である。非有界量化子、すなわちタグ `f6`{.Agda} と `f7`{.Agda} は、`QuFill`{.Agda} を `exBridge`{.Agda} と `allBridge`{.Agda} とともに用いる。有界量化子が続く。
<!--/-->


```agda
      fill f4 A (n , (qa , qF , ψ , (qp , (a , b , (qψ , qr))))) = Fill.BinFill.go f4 A _⇒̇_ _⇒̇_ impBridge n a b ψ qa qF qp qψ qr
      fill f5 A (n , (qa , qF , ψ , (qp , (qψ , qr)))) = Fill.botGo f5 A n ψ qa qF qp qψ
      fill f6 A (n , (qa , qF , ψ , (qp , (a , (qψ , qr))))) = Fill.QuFill.go f6 A ∃̇∈ ∃̇_ exBridge n a ψ qa qF qp qψ qr
      fill f7 A (n , (qa , qF , ψ , (qp , (a , (qψ , qr))))) = Fill.QuFill.go f7 A ∀̇∈ ∀̇_ allBridge n a ψ qa qF qp qψ qr
      fill f8 A (n , (qa , qF , ψ , (qp , (t , a , (qψ , qr))))) =
```

<!--en-->
The bounded universal quantifier, tag `f8`{.Agda}, uses `BqFill`{.Agda} with `∀̇∈`{.Agda}, the connective `_⇒̇_`{.Agda}, `bqAll`{.Agda}, the trivial equation `bodyIs`{.Agda} and the bridge `BqBridge.allInBridge`{.Agda}. The bounded existential quantifier, tag `f9`{.Agda}, is the same with `_∧̇_`{.Agda} and `bqEx`{.Agda}.
<!--zh-->
有界全称量词，即标签 `f8`{.Agda}，使用 `BqFill`{.Agda}，取 `∀̇∈`{.Agda}、联结词 `_⇒̇_`{.Agda}、`bqAll`{.Agda}、平凡的等式 `bodyIs`{.Agda} 和桥接 `BqBridge.allInBridge`{.Agda}。有界存在量词，即标签 `f9`{.Agda}，同理，换成 `_∧̇_`{.Agda} 与 `bqEx`{.Agda}。
<!--ja-->
有界全称量化子、すなわちタグ `f8`{.Agda} は、`BqFill`{.Agda} を `∀̇∈`{.Agda}、結合子 `_⇒̇_`{.Agda}、`bqAll`{.Agda}、自明な等式 `bodyIs`{.Agda}、橋渡し `BqBridge.allInBridge`{.Agda} とともに用いる。有界存在量化子、すなわちタグ `f9`{.Agda} も、`_∧̇_`{.Agda} と `bqEx`{.Agda} に替えて同様である。
<!--/-->


```agda
        Fill.BqFill.go f8 A ∀̇∈ _⇒̇_ ∀̇∈ bqAll (λ _ _ _ _ _ → refl)
          (λ t a env wi ti y₁i N0i N1i qw' qt qa' q0 q1 → BqBridge.allInBridge t a env wi ti y₁i N0i N1i qw' qt qa' q0 q1)
          n t a ψ qa qF qp qψ qr
      fill f9 A (n , (qa , qF , ψ , (qp , (t , a , (qψ , qr))))) =
        Fill.BqFill.go f9 A ∃̇∈ _∧̇_ ∃̇∈ bqEx (λ _ _ _ _ _ → refl)
```

<!--en-->
The bridge for the bounded existential quantifier is `BqBridge.exInBridge`{.Agda}, and the last line passes the data of the case: the arity, the term, the body and the equations about the codes.
<!--zh-->
有界存在量词的桥接是 `BqBridge.exInBridge`{.Agda}，最后一行传入这个情形的数据：元数、词项、主体，以及关于码的各条等式。
<!--ja-->
有界存在量化子の橋渡しは `BqBridge.exInBridge`{.Agda} であり、最後の行がこの場合のデータ、すなわちアリティ、項、本体、符号についての各等式を渡す。
<!--/-->


```agda
          (λ t a env wi ti y₁i N0i N1i qw' qt qa' q0 q1 → BqBridge.exInBridge t a env wi ti y₁i N0i N1i qw' qt qa' q0 q1)
          n t a ψ qa qF qp qψ qr
```

<!--en-->
**Lemma** (`clause`{.Agda}) Every clause of the specification holds. **Proof** The lemma `Fr.clause-in`{.Agda} reduces the clause of tag `k`{.Agda} to the statement for arbitrary elements and hypotheses. These are exactly the fields of `Args k`{.Agda}, so they are packaged into the record `A`{.Agda}.
<!--zh-->
**引理** (`clause`{.Agda}) 规格的每条子句都成立。**证明** 引理 `Fr.clause-in`{.Agda} 把标签 `k`{.Agda} 的子句化归为对任意元素与假设的陈述。它们恰是 `Args k`{.Agda} 的各个字段，所以被打包进记录 `A`{.Agda}。
<!--ja-->
**補題** (`clause`{.Agda}) 仕様のどの節も成り立つ。**証明** 補題 `Fr.clause-in`{.Agda} が、タグ `k`{.Agda} の節を、任意の要素と仮定についての主張に帰着させる。それらはちょうど `Args k`{.Agda} のフィールドなので、レコード `A`{.Agda} に詰める。
<!--/-->


```agda
      clause : (k : Fin 10) → ⟨ γ ⊨̃ Cl.clause k ⟩♯
      clause k = Fr.clause-in k (λ τ ar F sτ c p sc r sp e y se τ∈ eτ c∈ ec ep e∈ ee →
        let A : Args k
            A = record { τ = τ ; ar = ar ; F = F ; sτ = sτ ; c = c ; p = p ; sc = sc ; r = r ; sp = sp ; e = e ; y = y ; se = se
                       ; τ∈ = τ∈ ; eτ = eτ ; c∈ = c∈ ; ec = ec ; ep = ep ; e∈ = e∈ ; ee = ee }
```

<!--en-->
The goal `Fill.GoalΩ k A`{.Agda} is a truth value of the sheaf logic, so `recΩ`{.Agda} eliminates the sheaf existential `Fill.data' k A`{.Agda}: it is enough to prove the goal from the data, which `fill k A`{.Agda} does.
<!--zh-->
目标 `Fill.GoalΩ k A`{.Agda} 是[层]{.term-ref #sheaf}逻辑的真值，所以 `recΩ`{.Agda} 可以消去层化存在量化 `Fill.data' k A`{.Agda}：只需由数据证明目标，这正是 `fill k A`{.Agda} 所做的。
<!--ja-->
目標 `Fill.GoalΩ k A`{.Agda} は層の論理の真理値なので、`recΩ`{.Agda} が層化存在量化 `Fill.data' k A`{.Agda} を消去する。データから目標を証明すれば足り、それを `fill k A`{.Agda} が行う。
<!--/-->


```agda
        in recΩ (Fill.GoalΩ k A) (fill k A) (Fill.data' k A))
```

<!--en-->
**Lemma** (`ten`{.Agda}) The finite conjunction of the ten clauses holds. It is `bigAnd-in`{.Agda} applied to `clause`{.Agda}.
<!--zh-->
**引理** (`ten`{.Agda}) 十条子句的有穷合取成立。它是 `bigAnd-in`{.Agda} 作用于 `clause`{.Agda}。
<!--ja-->
**補題** (`ten`{.Agda}) 十個の節の有限の連言が成り立つ。これは `clause`{.Agda} に `bigAnd-in`{.Agda} を適用したものである。
<!--/-->


```agda
      ten : ⟨ γ ⊨̃ Cl.ten ⟩♯
      ten = bigAnd-in γ 9 Cl.clause clause
```

<!--en-->
**Theorem** (`holds`{.Agda}) The table satisfies the specification. Its three parts are `total`{.Agda}, `onC`{.Agda} and `ten`{.Agda}, combined by `tableAt-in`{.Agda}.
<!--zh-->
**定理** (`holds`{.Agda}) 表满足规格。它的三部分是 `total`{.Agda}、`onC`{.Agda} 与 `ten`{.Agda}，由 `tableAt-in`{.Agda} 合成。
<!--ja-->
**定理** (`holds`{.Agda}) 表は仕様を満たす。その三つの部分は `total`{.Agda}、`onC`{.Agda}、`ten`{.Agda} であり、`tableAt-in`{.Agda} で合わせる。
<!--/-->


```agda
    holds : ⟨ γ ⊨̃ tableAt T w C E N ⟩♯
    holds = tableAt-in T w C E N γ total onC ten
```
</div>
</details>

</div>
</details>

<!--en-->
## The table and the slot of a formula

The four facts needed by `SatHoldsC`{.Agda} can be verified for the table that the recursion itself produces. For a formula `ψ0`{.Agda}, the table `satTable W (toS ψ0)`{.Agda} collects, over the subformulas of `ψ0`{.Agda}, the pairs of the key of a subformula with its satisfaction set, and the slot `slot W (toS ψ0)`{.Agda} collects the keys. This section shows that this table and this slot, placed at `T`{.Agda} and `C`{.Agda}, supply the four facts, and so satisfy the specification. The one new ingredient is that every member of the slot is the key of a formula over the alphabet of `W`{.Agda}: the slot is built from formulas over `S`{.Agda}, and the statement must be carried back.
<!--zh-->
## 公式的表与槽位

`SatHoldsC`{.Agda} 所需的四条事实，可以对递归本身产生的表加以验证。对公式 `ψ0`{.Agda}，表 `satTable W (toS ψ0)`{.Agda} 在 `ψ0`{.Agda} 的子公式上收集子公式的键与它的满足关系集所成的对，槽位 `slot W (toS ψ0)`{.Agda} 则收集这些键。本节证明，把这张表和这个槽位放在 `T`{.Agda} 与 `C`{.Agda} 处，就提供这四条事实，从而满足规格。唯一新的成分是：槽位的每个成员都是 `W`{.Agda} 的字母表上某条公式的键。槽位由 `S`{.Agda} 上的公式构造，这一陈述必须被带回来。
<!--ja-->
## 論理式の表とスロット

`SatHoldsC`{.Agda} が必要とする四つの事実は、再帰自身が作る表について確かめることができる。論理式 `ψ0`{.Agda} に対し、表 `satTable W (toS ψ0)`{.Agda} は `ψ0`{.Agda} の部分式の上で、部分式の鍵とその充足関係の集合の対を集め、スロット `slot W (toS ψ0)`{.Agda} はその鍵を集める。本節は、この表とこのスロットを `T`{.Agda} と `C`{.Agda} に置けば四つの事実が供給され、したがって仕様を満たすことを示す。新しい要素は一つだけで、スロットのどの要素も `W`{.Agda} のアルファベット上のある論理式の鍵であるということである。スロットは `S`{.Agda} 上の論理式から作られているので、この主張を引き戻さなければならない。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Alphabet W
  open Bridge W
```

<!--en-->
**Lemma** (`slotAb`{.Agda}) If `x`{.Agda} belongs to the slot of the relabelled formula `toS ψ`{.Agda}, then, under a sheaf existential, `x`{.Agda} is the key `keyS W χ`{.Agda} of some formula `χ`{.Agda} over the alphabet, of some arity `n₁`{.Agda}. **Proof** The function after `map♯`{.Agda} turns the key `keyʟ (toS χ)`{.Agda} that the slot provides into the key `keyS W χ`{.Agda}, using `keyBridge`{.Agda}. It is applied to the existence of such a `χ`{.Agda}, which comes from the structure of the slot as a tree of keys.
<!--zh-->
**引理** (`slotAb`{.Agda}) 若 `x`{.Agda} 属于改名后的公式 `toS ψ`{.Agda} 的槽位，则在层化存在量化之下，`x`{.Agda} 是字母表上某条某元数 `n₁`{.Agda} 的公式 `χ`{.Agda} 的键 `keyS W χ`{.Agda}。**证明** `map♯`{.Agda} 之后的函数用 `keyBridge`{.Agda}，把槽位所提供的键 `keyʟ (toS χ)`{.Agda} 变成键 `keyS W χ`{.Agda}。它所作用的，是这样的 `χ`{.Agda} 的存在，而这来自槽位作为键之树的结构。
<!--ja-->
**補題** (`slotAb`{.Agda}) `x`{.Agda} が付け替えた論理式 `toS ψ`{.Agda} のスロットに属するなら、層化存在量化の下で、`x`{.Agda} はアルファベット上のあるアリティ `n₁`{.Agda} のある論理式 `χ`{.Agda} の鍵 `keyS W χ`{.Agda} である。**証明** `map♯`{.Agda} の後の関数は、スロットが与える鍵 `keyʟ (toS χ)`{.Agda} を、`keyBridge`{.Agda} を用いて鍵 `keyS W χ`{.Agda} に変える。それが適用されるのは、そのような `χ`{.Agda} の存在であり、これはスロットが鍵の木であるという構造から得られる。
<!--/-->


```agda
  slotAb : ∀ {n} (ψ : Formula Ab n) (x : V♯)
         → x ∈ᵗ (slot W (toS ψ)) .fst
         → ∥ Σ[ n₁ ∶ ℕ ] Σ[ χ ∶ Formula Ab n₁ ] (x ≡ (keyS W χ) .fst) ∥♯[ ℓ ]
  slotAb ψ x h = map♯
    (λ { (n₁ , χ , e , _) → n₁ , χ , (e ∙ sym (keyBridge W χ)) })
```

<!--en-->
The existence comes from the inversion theorem `tree-inv`{.Agda} for trees, applied to the function `key`{.Agda} defined below, which sends `χ`{.Agda} to `keyʟ (toS χ)`{.Agda}. The theorem needs `x`{.Agda} to be a member of the tree of `key`{.Agda} over `ψ`{.Agda} itself, whereas the hypothesis `h`{.Agda} concerns the slot of `toS ψ`{.Agda}, so `h`{.Agda} is transported along the equation `mapped ψ`{.Agda} that follows.
<!--zh-->
这一存在性来自树的反演定理 `tree-inv`{.Agda}，它作用于下面定义的函数 `key`{.Agda}，该函数把 `χ`{.Agda} 送到 `keyʟ (toS χ)`{.Agda}。定理要求 `x`{.Agda} 是 `key`{.Agda} 在 `ψ`{.Agda} 本身上的树的成员，而假设 `h`{.Agda} 谈论的是 `toS ψ`{.Agda} 的槽位，所以 `h`{.Agda} 沿随后的等式 `mapped ψ`{.Agda} 被传输。
<!--ja-->
この存在は、木についての反転定理 `tree-inv`{.Agda} から得られる。これを、下で定義する関数 `key`{.Agda}、すなわち `χ`{.Agda} を `keyʟ (toS χ)`{.Agda} に送る関数に適用する。定理は `x`{.Agda} が `ψ`{.Agda} 自身の上の `key`{.Agda} の木の要素であることを要求するが、仮定 `h`{.Agda} は `toS ψ`{.Agda} のスロットについてのものなので、`h`{.Agda} を次の等式 `mapped ψ`{.Agda} に沿って輸送する。
<!--/-->


```agda
    (tree-inv key key ψ x (subst (λ u → x ∈ᵗ u .fst) (mapped ψ) h))
    where
    key : ∀ {n} → Formula Ab n → S
    key χ = keyʟ (toS χ)
```

<!--en-->
**Lemma** (`mapped`{.Agda}) The slot of a relabelled formula is the tree, built over the alphabet, of the function `key`{.Agda}. **Proof** By recursion on `χ`{.Agda}. The slot of a formula over `S`{.Agda} and the tree of `key`{.Agda} over its source have the same recursive shape: the singleton of the key of the formula itself, joined with the trees of the immediate subformulas. For the atoms and for falsity this is the singleton on both sides, so `refl`{.Agda} suffices. For conjunction, `cong`{.Agda} and `cong₂`{.Agda} combine the induction hypotheses for the two operands under the union.
<!--zh-->
**引理** (`mapped`{.Agda}) 改名后的公式的槽位，就是函数 `key`{.Agda} 在字母表上构造的树。**证明** 对 `χ`{.Agda} 作递归。`S`{.Agda} 上公式的槽位与 `key`{.Agda} 在其来源上的树具有相同的递归形状：公式自身的键的单元素集，并上各直接子公式的树。对原子公式和假，两边都是单元素集，所以 `refl`{.Agda} 足够。对合取，`cong`{.Agda} 与 `cong₂`{.Agda} 把两个运算对象的归纳假设组合到并集之下。
<!--ja-->
**補題** (`mapped`{.Agda}) 付け替えた論理式のスロットは、関数 `key`{.Agda} をアルファベット上で作った木である。**証明** `χ`{.Agda} についての再帰による。`S`{.Agda} 上の論理式のスロットと、その元の論理式の上の `key`{.Agda} の木は、同じ再帰的な形をもつ。論理式自身の鍵の一元集合と、直接の部分式の木との和集合である。原子論理式と偽では両辺とも一元集合なので `refl`{.Agda} で足りる。連言では、`cong`{.Agda} と `cong₂`{.Agda} が二つのオペランドについての帰納法の仮定を和集合の下で組み合わせる。
<!--/-->


```agda
    mapped : ∀ {n} (χ : Formula Ab n) → slot W (toS χ) ≡ tree key χ
    mapped (t ∈̇ u) = refl
    mapped (t ≐ u) = refl
    mapped ⊥̇ = refl
    mapped χ@(a ∧̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
```

<!--en-->
Disjunction and implication are the same. For the two unbounded quantifiers and the bounded universal quantifier only the body contributes a subtree, so a single `cong`{.Agda} applies to the induction hypothesis for the body. The term of a bounded quantifier does not appear in the tree.
<!--zh-->
析取与蕴含同理。对两个无界量词和有界全称量词，只有主体贡献一棵子树，所以一次 `cong`{.Agda} 就把归纳假设用于主体。有界量词的词项不出现在树中。
<!--ja-->
選言と含意も同様である。二つの非有界量化子と有界全称量化子では、本体だけが部分木を与えるので、本体についての帰納法の仮定に `cong`{.Agda} を一度適用すれば足りる。有界量化子の項は木に現れない。
<!--/-->


```agda
    mapped χ@(a ∨̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
    mapped χ@(a ⇒̇ b) = cong (cupʟ (sglʟ (key χ))) (cong₂ cupʟ (mapped a) (mapped b))
    mapped χ@(∃̇ a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
    mapped χ@(∀̇ a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
    mapped χ@(∀̇∈ t a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
```

<!--en-->
The bounded existential quantifier completes the recursion in the same way.
<!--zh-->
有界存在量词以同样的方式完成递归。
<!--ja-->
有界存在量化子が同じ方法で再帰を完結させる。
<!--/-->


```agda
    mapped χ@(∃̇∈ t a) = cong (cupʟ (sglʟ (key χ))) (mapped a)
```

<!--en-->
The module `SlotHolds`{.Agda} places the table and the slot of a formula `ψ0`{.Agda} at the positions `T`{.Agda} and `C`{.Agda}: the hypotheses `qT`{.Agda} and `qC`{.Agda} say that these positions hold `satTable W (toS ψ0)`{.Agda} and `slot W (toS ψ0)`{.Agda}. As before, `w`{.Agda} holds `W`{.Agda}, the tag positions hold the numerals and `E`{.Agda} is the canonical tower. The four facts of `SatHoldsC`{.Agda} are proved one after the other.
<!--zh-->
模块 `SlotHolds`{.Agda} 把公式 `ψ0`{.Agda} 的表和槽位放在位置 `T`{.Agda} 与 `C`{.Agda}：假设 `qT`{.Agda} 与 `qC`{.Agda} 说这两个位置保存 `satTable W (toS ψ0)`{.Agda} 与 `slot W (toS ψ0)`{.Agda}。与前面一样，`w`{.Agda} 保存 `W`{.Agda}，标签位置保存数码，`E`{.Agda} 是典范的塔。`SatHoldsC`{.Agda} 的四条事实依次得到证明。
<!--ja-->
モジュール `SlotHolds`{.Agda} は、論理式 `ψ0`{.Agda} の表とスロットを位置 `T`{.Agda} と `C`{.Agda} に置く。仮定 `qT`{.Agda} と `qC`{.Agda} は、これらの位置が `satTable W (toS ψ0)`{.Agda} と `slot W (toS ψ0)`{.Agda} を保持することを述べる。先と同じく、`w`{.Agda} は `W`{.Agda} を、タグの位置は数項を保持し、`E`{.Agda} は正準な塔である。`SatHoldsC`{.Agda} の四つの事実が順に証明される。
<!--/-->


<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module SlotHolds {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
    (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N)
    (hE : ⟨ γ ⊨̃ towerAt E w (N f0) ⟩♯) {n0 : ℕ} (ψ0 : Formula Ab n0)
    (qT : (lookup T γ) .fst ≡ (satTable W (toS ψ0)) .fst)
    (qC : (lookup C γ) .fst ≡ (slot W (toS ψ0)) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Tv = (lookup T γ) .fst
      Cv = (lookup C γ) .fst
```

<!--en-->
**Lemma** (`val≡`{.Agda}) This is the first fact. A table entry whose key is the key of a formula `ψ`{.Agda} over the alphabet has the satisfaction set of `ψ`{.Agda} as its value. By `keyBridge`{.Agda}, that key is also the key `keyʟ (toS ψ)`{.Agda} of the relabelled formula, and by `qT`{.Agda} the entry belongs to the table `satTable W (toS ψ0)`{.Agda}. The lemma `entry-out`{.Agda}, which says that a key determines the value recorded beside it in this table, finishes.
<!--zh-->
**引理** (`val≡`{.Agda}) 这是第一条事实。键是字母表上公式 `ψ`{.Agda} 的键的条目，其取值就是 `ψ`{.Agda} 的满足关系集。由 `keyBridge`{.Agda}，该键也是改名后的公式的键 `keyʟ (toS ψ)`{.Agda}，由 `qT`{.Agda} 该条目属于表 `satTable W (toS ψ0)`{.Agda}。引理 `entry-out`{.Agda} 说在这张表中键决定记在它旁边的取值，由它收尾。
<!--ja-->
**補題** (`val≡`{.Agda}) これが一つ目の事実である。鍵がアルファベット上の論理式 `ψ`{.Agda} の鍵である表の項目は、その値として `ψ`{.Agda} の充足関係の集合をもつ。`keyBridge`{.Agda} により、その鍵は付け替えた論理式の鍵 `keyʟ (toS ψ)`{.Agda} でもあり、`qT`{.Agda} により、その項目は表 `satTable W (toS ψ0)`{.Agda} に属する。この表では鍵がその横に記録された値を定める、と述べる補題 `entry-out`{.Agda} が締めくくる。
<!--/-->


```agda
      val≡ : ∀ {n} (ψ : Formula Ab n) (c y : S) → c .fst ≡ (keyS W ψ) .fst
           → pr (c .fst) (y .fst) ∈ᵗ Tv → y .fst ≡ (SatW ψ) .fst
      val≡ ψ c y qc h = entry-out W (toS ψ0) (toS ψ) (y .fst)
        (subst2 (λ u v → pr u (y .fst) ∈ᵗ v) (qc ∙ keyBridge W ψ) qT h)
```

<!--en-->
**Lemma** (`decode`{.Agda}) This is the second fact, and it follows the proof of `decodeAll`{.Agda} with the slot in place of the set of all codes. **Proof** A member `c`{.Agda} of the index set belongs to the slot by `qC`{.Agda}, so `slotAb`{.Agda} writes it, under a sheaf existential, as the key of a formula `ψ₁`{.Agda} of some arity `n₁`{.Agda}. Comparing this with the hypothesis that `c`{.Agda} is the pair of `# n`{.Agda} and `z`{.Agda}, `pr-inj`{.Agda} gives equal numerals and equal payloads.
<!--zh-->
**引理** (`decode`{.Agda}) 这是第二条事实，证明沿用 `decodeAll`{.Agda}，只是以槽位代替全体码之集。**证明** 索引集的成员 `c`{.Agda} 由 `qC`{.Agda} 属于槽位，所以 `slotAb`{.Agda} 在层化存在量化之下把它写成某个元数 `n₁`{.Agda} 的公式 `ψ₁`{.Agda} 的键。把这与 `c`{.Agda} 是 `# n`{.Agda} 与 `z`{.Agda} 的有序对这一假设相比较，`pr-inj`{.Agda} 给出数码相等与载荷相等。
<!--ja-->
**補題** (`decode`{.Agda}) これが二つ目の事実であり、証明は `decodeAll`{.Agda} と同じで、すべての符号の集合の代わりにスロットを用いる。**証明** 添字集合の要素 `c`{.Agda} は `qC`{.Agda} によりスロットに属するので、`slotAb`{.Agda} が層化存在量化の下で、それをあるアリティ `n₁`{.Agda} の論理式 `ψ₁`{.Agda} の鍵として表す。これを、`c`{.Agda} が `# n`{.Agda} と `z`{.Agda} の順序対であるという仮定と比べると、`pr-inj`{.Agda} が数項の等しさとペイロードの等しさを与える。
<!--/-->


```agda
      decode : (c : S) → c .fst ∈ᵗ Cv → (n : ℕ) (z : V♯)
             → c .fst ≡ pr (# n) z → ∥ Σ[ ψ ∶ Formula Ab n ] (z ≡ cd ψ) ∥♯[ ℓ ]
      decode c c∈ n z e = map♯
        (λ { (n₁ , ψ₁ , e₁) →
          let pq = pr-inj (sym e₁ ∙ e)
```

<!--en-->
The numerals give `n₁ ≡ n`{.Agda} by `#-inj′`{.Agda}, the formula is transported to arity `n`{.Agda}, and `cd-subst`{.Agda} shows that its code is still `z`{.Agda}. The sheaf existential is `slotAb ψ0`{.Agda} applied to `c`{.Agda}, which belongs to the slot of `ψ0`{.Agda} by `qC`{.Agda}.
<!--zh-->
数码给出 `n₁ ≡ n`{.Agda} (由 `#-inj′`{.Agda})，公式被传输到元数 `n`{.Agda}，而 `cd-subst`{.Agda} 说明它的码仍是 `z`{.Agda}。层化存在量化是 `slotAb ψ0`{.Agda} 作用于 `c`{.Agda}，而 `c`{.Agda} 由 `qC`{.Agda} 属于 `ψ0`{.Agda} 的槽位。
<!--ja-->
数項から `#-inj′`{.Agda} により `n₁ ≡ n`{.Agda} が得られ、論理式はアリティ `n`{.Agda} へ輸送され、`cd-subst`{.Agda} がその符号が依然として `z`{.Agda} であることを示す。層化存在量化は、`slotAb ψ0`{.Agda} を `c`{.Agda} に適用したものであり、`c`{.Agda} は `qC`{.Agda} により `ψ0`{.Agda} のスロットに属する。
<!--/-->


```agda
              nq = #-inj′ (pq .fst)
          in subst (Formula Ab) nq ψ₁ , (sym (pq .snd) ∙ sym (cd-subst nq ψ₁)) })
        (slotAb ψ0 (c .fst) (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

<!--en-->
**Lemma** (`tot`{.Agda}) This is the third fact. A member `c`{.Agda} of the index set belongs to the slot, and `slotTotal`{.Agda}, the totality of the table over its slot, gives under a sheaf existential an entry `y`{.Agda} in `satTable W (toS ψ0)`{.Agda}. By `qT`{.Agda}, this entry belongs to the table at the position `T`{.Agda}.
<!--zh-->
**引理** (`tot`{.Agda}) 这是第三条事实。索引集的成员 `c`{.Agda} 属于槽位，而 `slotTotal`{.Agda}，即表在其槽位上的全定义性，在层化存在量化之下给出 `satTable W (toS ψ0)`{.Agda} 中的一个条目 `y`{.Agda}。由 `qT`{.Agda}，这个条目属于位置 `T`{.Agda} 处的表。
<!--ja-->
**補題** (`tot`{.Agda}) これが三つ目の事実である。添字集合の要素 `c`{.Agda} はスロットに属し、`slotTotal`{.Agda}、すなわち表がそのスロット上で全域的であること、が層化存在量化の下で `satTable W (toS ψ0)`{.Agda} の項目 `y`{.Agda} を与える。`qT`{.Agda} により、この項目は位置 `T`{.Agda} の表に属する。
<!--/-->


```agda
      tot : (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ y ∶ S ] pr (c .fst) (y .fst) ∈ᵗ Tv ∥♯[ ℓ ]
      tot c c∈ = map♯
        (λ { (y , h) → y , subst (λ u → pr (c .fst) (y .fst) ∈ᵗ u) (sym qT) h })
        (slotTotal W (toS ψ0) (c .fst) (subst (λ u → c .fst ∈ᵗ u) qC c∈))
```

<!--en-->
**Lemma** (`onc`{.Agda}) This is the fourth fact. By `ent-slot`{.Agda}, an entry `e`{.Agda} of the table is the entry of some formula `χ`{.Agda} over `S`{.Agda}, that is, the pair of the key of `χ`{.Agda} and the satisfaction set `Sat W χ`{.Agda}. **Proof** From the equation `eχ`{.Agda} and `prʟ-fst`{.Agda}, `e`{.Agda} is the pair of the underlying sets of `keyʟ χ`{.Agda} and `Sat W χ`{.Agda}.
<!--zh-->
**引理** (`onc`{.Agda}) 这是第四条事实。由 `ent-slot`{.Agda}，表的条目 `e`{.Agda} 是 `S`{.Agda} 上某条公式 `χ`{.Agda} 的条目，也就是 `χ`{.Agda} 的键与满足关系集 `Sat W χ`{.Agda} 的有序对。**证明** 由等式 `eχ`{.Agda} 与 `prʟ-fst`{.Agda}，`e`{.Agda} 是 `keyʟ χ`{.Agda} 与 `Sat W χ`{.Agda} 的[底层]{.gloss}集合的有序对。
<!--ja-->
**補題** (`onc`{.Agda}) これが四つ目の事実である。`ent-slot`{.Agda} により、表の項目 `e`{.Agda} は `S`{.Agda} 上のある論理式 `χ`{.Agda} の項目、すなわち `χ`{.Agda} の鍵と充足関係の集合 `Sat W χ`{.Agda} の順序対である。**証明** 等式 `eχ`{.Agda} と `prʟ-fst`{.Agda} から、`e`{.Agda} は `keyʟ χ`{.Agda} と `Sat W χ`{.Agda} の基礎となる集合の順序対である。
<!--/-->


```agda
      onc : (e : S) → e .fst ∈ᵗ Tv
          → ∥ Σ[ c ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (c .fst) (y .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
      onc e e∈ = map♯
        (λ { (n₁ , χ , (eχ , _)) →
          let ee = eχ ∙ prʟ-fst (keyʟ χ) (Sat W χ)
```

<!--en-->
It remains to see that the key belongs to the index set. The entry belongs to `satTable W (toS ψ0)`{.Agda} by `qT`{.Agda}, so `inSlot`{.Agda}, which says that the first component of an entry of the table lies in the slot, puts `keyʟ χ`{.Agda} in the slot, and `qC`{.Agda} moves this to the position `C`{.Agda}. The formula `χ`{.Agda} itself comes from `ent-slot`{.Agda}, applied to the entry under a sheaf existential.
<!--zh-->
余下要看到键属于索引集。该条目由 `qT`{.Agda} 属于 `satTable W (toS ψ0)`{.Agda}，所以 `inSlot`{.Agda}，即条目的第一分量落在槽位中这一事实，把 `keyʟ χ`{.Agda} 放进槽位，`qC`{.Agda} 再把这一点移到位置 `C`{.Agda}。公式 `χ`{.Agda} 本身来自 `ent-slot`{.Agda} 在层化存在量化之下对该条目的应用。
<!--ja-->
残るのは、鍵が添字集合に属することである。項目は `qT`{.Agda} により `satTable W (toS ψ0)`{.Agda} に属するので、表の項目の第一成分がスロットに入ることを述べる `inSlot`{.Agda} が `keyʟ χ`{.Agda} をスロットに入れ、`qC`{.Agda} がこれを位置 `C`{.Agda} へ移す。論理式 `χ`{.Agda} 自身は、層化存在量化の下で項目に `ent-slot`{.Agda} を適用して得られる。
<!--/-->


```agda
          in keyʟ χ , Sat W χ , (ee , subst (λ u → (keyʟ χ) .fst ∈ᵗ u) (sym qC)
               (inSlot W (toS ψ0) ((keyʟ χ) .fst) ((Sat W χ) .fst)
                 (subst2 (λ u v → u ∈ᵗ v) ee qT e∈))) })
        (ent-slot W (toS ψ0) (e .fst) (subst (λ u → e .fst ∈ᵗ u) qT e∈))
```

<!--en-->
With the four facts in hand, `SatHoldsC`{.Agda} applies.
<!--zh-->
有了这四条事实，就可以应用 `SatHoldsC`{.Agda}。
<!--ja-->
四つの事実が揃ったので、`SatHoldsC`{.Agda} が適用できる。
<!--/-->


```agda
      module SH = SatHoldsC W T w C E N γ qw tg hE val≡ decode tot onc
```

<!--en-->
**Theorem** (`holds`{.Agda}) The table of a formula and its slot, placed at `T`{.Agda} and `C`{.Agda} in an environment with the canonical carrier, tags and tower, satisfy the specification `tableAt`{.Agda}.
<!--zh-->
**定理** (`holds`{.Agda}) 在载体、标签与塔都典范的环境中，把公式的表和它的槽位放在 `T`{.Agda} 与 `C`{.Agda} 处，它们满足规格 `tableAt`{.Agda}。
<!--ja-->
**定理** (`holds`{.Agda}) 台、タグ、塔が正準な環境で、論理式の表とそのスロットを `T`{.Agda} と `C`{.Agda} に置くと、それらは仕様 `tableAt`{.Agda} を満たす。
<!--/-->


```agda
    holds : ⟨ γ ⊨̃ tableAt T w C E N ⟩♯
    holds = SH.holds
```
</div>
</details>

</div>
</details>

<!--en-->
## Recap

The specification `tableAt`{.Agda} lists what a table must satisfy, and this chapter proved that it pins the table down and is met by the tables of the recursion. Reading a code back gives its tag and components (`MatchN`{.Agda}, `matchAt`{.Agda}, `decodeAll`{.Agda}), and `keyBridge`{.Agda} identifies the two keys of a formula. In `SatSoundC`{.Agda}, the clause of a tag is instantiated at an entry, the entries of the subformulas exist (`sub`{.Agda}) and are pinned by the induction hypotheses, and the bridges of the preceding chapter give the entry and `Sat`{.Agda} the same extension, so that `ext-unique`{.Agda} identifies them: this is the theorem `pinned`{.Agda}, valid over any index set closed under subcodes. Conversely, in `SatHoldsC`{.Agda}, the facts `val≡`{.Agda}, `decode`{.Agda}, `tot`{.Agda} and `onc`{.Agda} give the clauses case by case (`fill`{.Agda}), and the table and the slot of a formula supply these facts (`SlotHolds`{.Agda}), which yields `holds`{.Agda}. The next chapter uses the specification to write one binary formula that relates a key and a set when some table with these properties records the set at the key.
<!--zh-->
## 小结

规格 `tableAt`{.Agda} 列出一张表必须满足的条件，本章证明了它既把表固定下来，又被递归所产生的表满足。读回码给出它的标签与成分 (`MatchN`{.Agda}、`matchAt`{.Agda}、`decodeAll`{.Agda})，`keyBridge`{.Agda} 把一条公式的两个键等同起来。在 `SatSoundC`{.Agda} 中，标签的子句在某个条目上被实例化，子公式的条目存在 (`sub`{.Agda}) 并由归纳假设被固定，上一章的桥接又使条目与 `Sat`{.Agda} 具有相同的外延，于是 `ext-unique`{.Agda} 把它们等同起来：这就是定理 `pinned`{.Agda}，对任何对子码封闭的索引集都成立。反过来，在 `SatHoldsC`{.Agda} 中，事实 `val≡`{.Agda}、`decode`{.Agda}、`tot`{.Agda} 与 `onc`{.Agda} 逐情形给出各条子句 (`fill`{.Agda})，而一个公式的表和槽位提供这些事实 (`SlotHolds`{.Agda})，由此得到 `holds`{.Agda}。下一章用这一规格写出一条二元公式，当某张具有这些性质的表在键处记录某个集合时，它就把这个键与这个集合联系起来。
<!--ja-->
## まとめ

仕様 `tableAt`{.Agda} は表が満たすべき条件を並べたものであり、本章は、それが表を固定し、かつ再帰が作る表によって満たされることを証明した。符号を読み戻すとそのタグと成分が得られ (`MatchN`{.Agda}、`matchAt`{.Agda}、`decodeAll`{.Agda})、`keyBridge`{.Agda} が論理式の二つの鍵を同一視する。`SatSoundC`{.Agda} では、タグの節がある項目で具体化され、部分式の項目が存在し (`sub`{.Agda})、帰納法の仮定によって固定され、前章の橋渡しが項目と `Sat`{.Agda} に同じ外延を与えるので、`ext-unique`{.Agda} がそれらを同一視する。これが定理 `pinned`{.Agda} であり、部分符号について閉じたどの添字集合でも成り立つ。逆に `SatHoldsC`{.Agda} では、事実 `val≡`{.Agda}、`decode`{.Agda}、`tot`{.Agda}、`onc`{.Agda} が場合ごとに各節を与え (`fill`{.Agda})、論理式の表とスロットがこれらの事実を供給し (`SlotHolds`{.Agda})、そこから `holds`{.Agda} が得られる。次章は、この仕様を用いて、この性質をもつある表が鍵に集合を記録しているとき、その鍵とその集合を関係づける二項論理式を書く。
<!--/-->
