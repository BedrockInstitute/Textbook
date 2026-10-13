```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Constructible codes and subformula trees
<!--zh-->
# 可构造编码与子公式树
<!--ja-->
# 構成可能なコードと部分式の木
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves by induction on syntax that the codes of terms and formulas (`codeTmL`{.Agda}, `codeL`{.Agda}) and the graphs of finite environments (`envL`{.Agda}) belong to the constructible universe. It then gathers data over all subformulas of a formula into a constructible tree, the subformula [closure]{.term-intro #closure}, and characterizes its members as the keys of subformulas. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章对语法作归纳，证明项与公式的码 (`codeTmL`{.Agda}、`codeL`{.Agda}) 以及有穷环境的图 (`envL`{.Agda}) 都属于可构造宇宙。随后把一条公式的所有子公式上的数据汇集成一棵可构造的树，即子公式[闭包]{.term-intro #closure}，并把它的成员刻画为各子公式的键。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は構文に関する帰納法で、項と論理式の符号 (`codeTmL`{.Agda}、`codeL`{.Agda}) および有限環境のグラフ (`envL`{.Agda}) が構成可能宇宙に属することを証明する。続いて、論理式のすべての部分式にわたるデータを構成可能な木、すなわち部分式の[閉包]{.term-intro #closure}にまとめ、その要素を各部分式の鍵として特徴づける。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.CodeConstructibility {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf  using ( ∥_∥♯[_]; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r
  using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; ⋃_; ⋃→; ⋃←; #_; sucV; pair-singleton )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; module VCode )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; Lset )
open import L.Coding.Model {ℓ} Ω♯r using ( prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ω♯r using ( numL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( pairʟ; pairʟ-fst; unionʟ; unionʟ-fst )
open import L.Coding.Environment {ℓ} Ω♯r using ( env )
open import L.Axioms.Basic {ℓ} Ω♯r using ( finSet; module FinOf )
```

<!--en-->
## Pairs, tags and unions

A code is a tagged pair of numerals built with the Kuratowski pair `pr`{.Agda}, and the subformula closure is a union of singletons. Both come from the pairing and union operations of the constructible universe. This section shows that pairing and tagging preserve constructibility, and defines the binary union of two sets of the hierarchy.
<!--zh-->
## 配对、标签与并

码是用 Kuratowski 对 `pr`{.Agda} 构造的、由数码组成的带标签对，子公式闭包则是若干单元素集的并。两者都来自可构造宇宙中的配对运算和并运算。本节证明配对与加标签保持可构造性，并定义[层级]{.term-ref #hierarchy}中两个集合的二元并。
<!--ja-->
## 対、タグ、和集合

符号は、Kuratowski 対 `pr`{.Agda} で作った、数項からなるタグ付きの対であり、部分式の閉包は一元集合の和集合である。どちらも構成可能宇宙の対と和集合の操作から得られる。本節では、対とタグ付けが構成可能性を保つことを示し、階層の二つの集合の二項和集合を定義する。
<!--/-->

<!--en-->
The type `S`{.Agda} is the carrier of the constructible universe: a set of the hierarchy together with a proof that it is constructible. The type `x ∈ᵗ y`{.Agda} is the type of proofs that `x`{.Agda} belongs to `y`{.Agda} in the hierarchy.
<!--zh-->
类型 `S`{.Agda} 是可构造宇宙的载体：[层级]{.term-ref #hierarchy}中的一个集合，连同它可构造的证明。类型 `x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy}中 `x`{.Agda} 属于 `y`{.Agda} 的证明的类型。
<!--ja-->
型 `S`{.Agda} は構成可能宇宙の台であり、階層の集合とその構成可能性の証明の組である。型 `x ∈ᵗ y`{.Agda} は、階層で `x`{.Agda} が `y`{.Agda} に属することの証明の型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Definition** (`_∪_`{.Agda}) The union of two sets `A`{.Agda} and `B`{.Agda} of the hierarchy is the union `⋃ ⁅ A , B ⁆`{.Agda} of their unordered pair.
<!--zh-->
**定义** (`_∪_`{.Agda}) [层级]{.term-ref #hierarchy}中两个集合 `A`{.Agda} 与 `B`{.Agda} 的并，是它们的无序对的并 `⋃ ⁅ A , B ⁆`{.Agda}。
<!--ja-->
**定義** (`_∪_`{.Agda}) 階層の二つの集合 `A`{.Agda} と `B`{.Agda} の和集合は、それらの非順序対の和集合 `⋃ ⁅ A , B ⁆`{.Agda} である。
<!--/-->

```agda
infixr 6 _∪_
_∪_ : V♯ → V♯ → V♯
A ∪ B = ⋃ ⁅ A , B ⁆
```

<!--en-->
**Lemma** (`prL`{.Agda}) If `a`{.Agda} and `b`{.Agda} are constructible, so is `pr a b`{.Agda}.

**Proof** The model has its own pairing `prʟ`{.Agda} on elements of `S`{.Agda}, and `prʟ-fst`{.Agda} says that the underlying set of the pair is `pr a b`{.Agda}. Transporting the constructibility of the model's pair along this equation gives the claim.
<!--zh-->
**引理** (`prL`{.Agda}) 若 `a`{.Agda} 与 `b`{.Agda} 可构造，则 `pr a b`{.Agda} 可构造。

**证明** 模型在 `S`{.Agda} 的元素上有自己的配对 `prʟ`{.Agda}，`prʟ-fst`{.Agda} 说这个对的[底层]{.gloss}集合是 `pr a b`{.Agda}。把模型中这个对的可构造性沿此等式传输，即得结论。
<!--ja-->
**補題** (`prL`{.Agda}) `a`{.Agda} と `b`{.Agda} が構成可能なら、`pr a b`{.Agda} も構成可能である。

**証明** モデルは `S`{.Agda} の要素に対する自前の対 `prʟ`{.Agda} をもち、`prʟ-fst`{.Agda} はその対の基礎の集合が `pr a b`{.Agda} であることを述べる。モデルの対の構成可能性をこの等式に沿って輸送すればよい。
<!--/-->

```agda
prL : {a b : V♯} → ⟨ isL a ⟩ → ⟨ isL b ⟩ → ⟨ isL (pr a b) ⟩
prL {a} {b} pa pb =
  subst (λ w → ⟨ isL w ⟩) (prʟ-fst (a , pa) (b , pb))
    (prʟ (a , pa) (b , pb) .snd)
```

<!--en-->
**Lemma** (`tagL`{.Agda}) Tagging a constructible set `x`{.Agda} with a numeral `k`{.Agda} gives a constructible set. A tag is a pair whose first component is a numeral, so the claim is `prL`{.Agda} applied to the constructible numeral `numL k`{.Agda}.
<!--zh-->
**引理** (`tagL`{.Agda}) 用数码 `k`{.Agda} 给可构造集合 `x`{.Agda} 加标签，得到可构造集合。标签是第一分量为数码的对，所以结论就是把 `prL`{.Agda} 作用于可构造的数码 `numL k`{.Agda}。
<!--ja-->
**補題** (`tagL`{.Agda}) 構成可能な集合 `x`{.Agda} に数項 `k`{.Agda} でタグを付けると、構成可能な集合が得られる。タグは第一成分が数項の対であるから、主張は構成可能な数項 `numL k`{.Agda} への `prL`{.Agda} の適用である。
<!--/-->

```agda
tagL : (k : ℕ) {x : V♯} → ⟨ isL x ⟩ → ⟨ isL (VCode.mkTag k x) ⟩
tagL k px = prL (numL k) px
```

<!--en-->
## Codes of terms and formulas

Terms and formulas are coded by tagged pairs, with constants replaced by the sets they denote. Fix a type `K`{.Agda} of constants and an interpretation `f`{.Agda} of each constant as a constructible set, the proof being `h`{.Agda}. The code of a term or formula `φ`{.Agda} with constants interpreted by `f`{.Agda} is `VCode.⌜ mapFo f φ ⌝`{.Agda}, and the claim is that every such code is constructible.
<!--zh-->
## 项与公式的码

项与公式由带标签对编码，其中常元被替换为它们所指的集合。固定常元的类型 `K`{.Agda}，以及把每个常元解释为可构造集合的 `f`{.Agda}，证明为 `h`{.Agda}。项或公式 `φ`{.Agda} 在常元按 `f`{.Agda} 解释之后的码是 `VCode.⌜ mapFo f φ ⌝`{.Agda}，我们要证明每个这样的码都是可构造的。
<!--ja-->
## 項と論理式の符号

項と論理式はタグ付きの対で符号化され、定数はそれが表す集合に置き換えられる。定数の型 `K`{.Agda} と、各定数を構成可能な集合として解釈する `f`{.Agda} を固定し、その証明を `h`{.Agda} とする。項または論理式 `φ`{.Agda} の、定数を `f`{.Agda} で解釈した後の符号は `VCode.⌜ mapFo f φ ⌝`{.Agda} であり、そのような符号がすべて構成可能であることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`codeTmL`{.Agda}) The code of every term is constructible.

**Proof** By induction on the term. The code of a constant `c`{.Agda} is the tag 0 on the set `f c`{.Agda}, which is constructible by `h`{.Agda}. The code of a variable is the tag 1 on the numeral of its index, and numerals are constructible.
<!--zh-->
**引理** (`codeTmL`{.Agda}) 每个项的码都是可构造的。

**证明** 对项归纳。常元 `c`{.Agda} 的码是集合 `f c`{.Agda} 上的标签 0，由 `h`{.Agda} 知它可构造。变元的码是其下标的数码上的标签 1，而数码是可构造的。
<!--ja-->
**補題** (`codeTmL`{.Agda}) すべての項の符号は構成可能である。

**証明** 項に関する帰納法による。定数 `c`{.Agda} の符号は集合 `f c`{.Agda} へのタグ 0 であり、`h`{.Agda} によって構成可能である。変数の符号は添字の数項へのタグ 1 であり、数項は構成可能である。
<!--/-->

```agda
  codeTmL : ∀ {n} (t : Term K n) → ⟨ isL VCode.⌜ mapTm f t ⌝ᵗ ⟩
  codeTmL (con c) = tagL 0 (h c)
  codeTmL (var i) = tagL 1 (numL _)
```

<!--en-->
**Lemma** (`codeL`{.Agda}) The code of every formula is constructible.

**Proof** By induction on the formula. The atoms are tagged pairs of two term codes, with tags 0 for membership and 1 for equality, so `prL`{.Agda} and `codeTmL`{.Agda} apply.
<!--zh-->
**引理** (`codeL`{.Agda}) 每个公式的码都是可构造的。

**证明** 对公式归纳。原子公式是两个项的码的带标签对，成员关系用标签 0，等式用标签 1，所以 `prL`{.Agda} 与 `codeTmL`{.Agda} 适用。
<!--ja-->
**補題** (`codeL`{.Agda}) すべての論理式の符号は構成可能である。

**証明** 論理式に関する帰納法による。原子論理式は二つの項の符号のタグ付きの対で、所属にはタグ 0、等式にはタグ 1 を用いるから、`prL`{.Agda} と `codeTmL`{.Agda} が適用できる。
<!--/-->

```agda
  codeL : ∀ {n} (φ : Formula K n) → ⟨ isL VCode.⌜ mapFo f φ ⌝ ⟩
  codeL (t ∈̇ u)  = tagL 0  (prL (codeTmL t) (codeTmL u))
  codeL (t ≐ u)  = tagL 1  (prL (codeTmL t) (codeTmL u))
```

<!--en-->
The three binary connectives are tagged pairs of the two subformula codes, with tags 2, 3 and 4, and the induction hypothesis supplies both components.
<!--zh-->
三个二元联结词是两个子公式的码的带标签对，标签依次为 2、3、4，归纳假设给出两个分量。
<!--ja-->
三つの二項結合子は二つの部分式の符号のタグ付きの対で、タグは 2、3、4 であり、帰納法の仮定が両方の成分を与える。
<!--/-->

```agda
  codeL (φ ∧̇ ψ)  = tagL 2  (prL (codeL φ) (codeL ψ))
  codeL (φ ∨̇ ψ)  = tagL 3  (prL (codeL φ) (codeL ψ))
  codeL (φ ⇒̇ ψ)  = tagL 4  (prL (codeL φ) (codeL ψ))
```

<!--en-->
Falsity is the tag 5 on the numeral 0, and the two quantifiers are the tags 6 and 7 on the code of the body.
<!--zh-->
假是数码 0 上的标签 5，两个量词是量词体的码上的标签 6 与 7。
<!--ja-->
矛盾は数項 0 へのタグ 5 であり、二つの量化子は本体の符号へのタグ 6 と 7 である。
<!--/-->

```agda
  codeL ⊥̇        = tagL 5 (numL 0)
  codeL (∃̇ φ)    = tagL 6 (codeL φ)
  codeL (∀̇ φ)    = tagL 7 (codeL φ)
```

<!--en-->
The two bounded quantifiers, with tags 8 and 9, pair the code of the bounding term with the code of the body.
<!--zh-->
两个有界量词用标签 8 与 9，把界项的码与量词体的码配成对。
<!--ja-->
二つの有界量化子はタグ 8 と 9 を用い、上界の項の符号と本体の符号を対にする。
<!--/-->

```agda
  codeL (∀̇∈ t φ) = tagL 8 (prL (codeTmL t) (codeL φ))
  codeL (∃̇∈ t φ) = tagL 9 (prL (codeTmL t) (codeL φ))
```

</div>
</details>

<!--en-->
## Graphs of environments

An environment `g : Fin n → V♯`{.Agda} is coded by its graph `env g`{.Agda}, the set of pairs `pr (# (toℕ i)) (g i)`{.Agda}, one for each position `i`{.Agda}. The graph is a finite set of pairs, and it is constructible as soon as all its pairs lie in one stage of the constructible hierarchy.

**Fact** (`envIsFinSet`{.Agda}) The graph of `g`{.Agda} is the finite set `finSet n`{.Agda} of its pairs. Both sides are the set presented by the index type `Fin n`{.Agda}, lifted to the universe of the hierarchy, so the equation holds by `refl`{.Agda}.
<!--zh-->
## 环境的图

环境 `g : Fin n → V♯`{.Agda} 由它的图 `env g`{.Agda} 编码，这个图是有序对 `pr (# (toℕ i)) (g i)`{.Agda} 的集合，每个位置 `i`{.Agda} 对应一个。图是由有序对组成的有穷集，只要它的所有有序对都落在可构造层级的同一[层]{.term-ref #stage}中，它就是可构造的。

**事实** (`envIsFinSet`{.Agda}) `g`{.Agda} 的图就是由它的有序对组成的有穷集 `finSet n`{.Agda}。两边都是由下标类型 `Fin n`{.Agda} 提升到[层级]{.term-ref #hierarchy}所在宇宙之后所呈现的集合，所以该等式由 `refl`{.Agda} 成立。
<!--ja-->
## 環境のグラフ

環境 `g : Fin n → V♯`{.Agda} は、そのグラフ `env g`{.Agda} で符号化される。グラフは、各位置 `i`{.Agda} に対する対 `pr (# (toℕ i)) (g i)`{.Agda} の集合である。グラフは対の有限集合であり、そのすべての対が構成可能階層の一つの段階に属すれば、構成可能である。

**事実** (`envIsFinSet`{.Agda}) `g`{.Agda} のグラフは、その対からなる有限集合 `finSet n`{.Agda} である。両辺とも、添字の型 `Fin n`{.Agda} を階層の宇宙へ持ち上げたものが提示する集合なので、等式は `refl`{.Agda} で成り立つ。
<!--/-->

```agda
envIsFinSet : ∀ {n} (g : Fin n → V♯)
            → env g ≡ finSet n (λ i → pr (# (toℕ i)) (g i))
envIsFinSet g = refl
```

<!--en-->
**Lemma** (`envL`{.Agda}) Let `σ`{.Agda} be an ordinal and suppose every pair `pr (# (toℕ i)) (g i)`{.Agda} belongs to the stage `Lset σ`{.Agda}. Then the graph `env g`{.Agda} is constructible.
<!--zh-->
**引理** (`envL`{.Agda}) 设 `σ`{.Agda} 为序数，并设每个有序对 `pr (# (toℕ i)) (g i)`{.Agda} 都属于[层]{.term-ref #stage} `Lset σ`{.Agda}。那么图 `env g`{.Agda} 是可构造的。
<!--ja-->
**補題** (`envL`{.Agda}) `σ`{.Agda} を順序数とし、すべての対 `pr (# (toℕ i)) (g i)`{.Agda} が段階 `Lset σ`{.Agda} に属するとする。このときグラフ `env g`{.Agda} は構成可能である。
<!--/-->

```agda
envL : (σ : V♯) (oσ : IsOrd σ) {n : ℕ} (g : Fin n → V♯)
     → ((i : Fin n) → pr (# (toℕ i)) (g i) ∈ᵗ Lset σ)
     → ⟨ isL (env g) ⟩
```

<!--en-->
**Proof** By `envIsFinSet`{.Agda} the graph is a finite set of members of `Lset σ`{.Agda}, and `FinOf.finSetL`{.Agda} shows that such a set is constructible. We transport this along the equation.
<!--zh-->
**证明** 由 `envIsFinSet`{.Agda}，图是 `Lset σ`{.Agda} 中元素组成的有穷集，而 `FinOf.finSetL`{.Agda} 说明这样的集合是可构造的。我们沿该等式传输这一结论。
<!--ja-->
**証明** `envIsFinSet`{.Agda} により、グラフは `Lset σ`{.Agda} の要素からなる有限集合であり、`FinOf.finSetL`{.Agda} はそのような集合が構成可能であることを示す。これを等式に沿って輸送する。
<!--/-->

```agda
envL σ oσ {n} g h =
  subst (λ w → ⟨ isL w ⟩) (sym (envIsFinSet g))
    (FinOf.finSetL σ oσ n (λ i → pr (# (toℕ i)) (g i)) h)
```

<!--en-->
## Singletons and unions in the model

The tree of subformulas below is assembled from singletons and binary unions. Each is first described on sets of the hierarchy by lemmas that read a member back, and then on elements of `S`{.Agda}, where the operation is the model's own pairing and union and its underlying set is identified with the hierarchy's. An element built by the model is constructible by construction, so no separate induction is needed.
<!--zh-->
## 模型中的单元素集与并

下面的子公式树由单元素集和二元并装配而成。每种运算先在[层级]{.term-ref #hierarchy}的集合上，用把元素读回来的引理加以描述；再在 `S`{.Agda} 的元素上描述，那里的运算是模型自己的配对与并，其[底层]{.gloss}集合与[层级]{.term-ref #hierarchy}中的相等。由模型构造出的元素按构造就是可构造的，所以不需要另行归纳。
<!--ja-->
## モデルにおける一元集合と和集合

以下の部分式の木は、一元集合と二項和集合から組み立てられる。各操作は、まず階層の集合について、要素を読み戻す補題で記述し、次に `S`{.Agda} の要素について記述する。そこでの操作はモデル自前の対と和集合であり、その基礎の集合は階層のものと同一視される。モデルが作った要素は構成上構成可能なので、別の帰納法は要らない。
<!--/-->

<!--en-->
**Construction** (`sgl-out`{.Agda} `sgl-in`{.Agda})

- `sgl-out`{.Agda} A member `x`{.Agda} of the singleton `⁅ a ⁆s`{.Agda} equals `a`{.Agda}.
- `sgl-in`{.Agda} Conversely, anything equal to `a`{.Agda} is a member of `⁅ a ⁆s`{.Agda}.
<!--zh-->
**构造** (`sgl-out`{.Agda} `sgl-in`{.Agda})

- `sgl-out`{.Agda} 单元素集 `⁅ a ⁆s`{.Agda} 的元素 `x`{.Agda} 等于 `a`{.Agda}。
- `sgl-in`{.Agda} 反过来，任何等于 `a`{.Agda} 的对象都是 `⁅ a ⁆s`{.Agda} 的元素。
<!--ja-->
**構成** (`sgl-out`{.Agda} `sgl-in`{.Agda})

- `sgl-out`{.Agda} 一元集合 `⁅ a ⁆s`{.Agda} の要素 `x`{.Agda} は `a`{.Agda} に等しい。
- `sgl-in`{.Agda} 逆に、`a`{.Agda} に等しいものは `⁅ a ⁆s`{.Agda} の要素である。
<!--/-->

```agda
sgl-out : (a x : V♯) → x ∈ᵗ ⁅ a ⁆s → x ≡ a
sgl-out a x h = singl→ h

sgl-in : (a x : V♯) → x ≡ a → x ∈ᵗ ⁅ a ⁆s
sgl-in a x e = singl← e
```

<!--en-->
**Lemma** (`cup-out`{.Agda}) A member of `A ∪ B`{.Agda} belongs to `A`{.Agda} or to `B`{.Agda}, as a sheaf existential.

**Proof** A member `x`{.Agda} of the union belongs to some member of the pair `⁅ A , B ⁆`{.Agda}, and `bind♯`{.Agda} opens this witness. That member of the pair is `A`{.Agda} or `B`{.Agda} by `pair→`{.Agda}, and `map♯`{.Agda} transports the membership of `x`{.Agda} along the corresponding equation.
<!--zh-->
**引理** (`cup-out`{.Agda}) `A ∪ B`{.Agda} 的元素属于 `A`{.Agda} 或属于 `B`{.Agda}，以层化存在量化的形式给出。

**证明** 并的元素 `x`{.Agda} 属于对 `⁅ A , B ⁆`{.Agda} 的某个元素，`bind♯`{.Agda} 打开这个见证。由 `pair→`{.Agda}，对的这个元素是 `A`{.Agda} 或 `B`{.Agda}，`map♯`{.Agda} 再把 `x`{.Agda} 的成员关系沿相应的等式传输。
<!--ja-->
**補題** (`cup-out`{.Agda}) `A ∪ B`{.Agda} の要素は `A`{.Agda} または `B`{.Agda} に属する。これは層化存在量化として与えられる。

**証明** 和集合の要素 `x`{.Agda} は対 `⁅ A , B ⁆`{.Agda} のある要素に属し、`bind♯`{.Agda} がこの証人を開く。`pair→`{.Agda} により、対のその要素は `A`{.Agda} か `B`{.Agda} であり、`map♯`{.Agda} が `x`{.Agda} の所属を対応する等式に沿って輸送する。
<!--/-->

```agda
cup-out : (A B x : V♯) → x ∈ᵗ (A ∪ B) → ∥ (x ∈ᵗ A) ⊎ (x ∈ᵗ B) ∥♯[ ℓ ]
cup-out A B x h = bind♯ (⋃→ h) (λ t →
  map♯ (⊎-rec (λ e → inl (subst (x ∈ᵗ_) e (t .snd .snd)))
              (λ e → inr (subst (x ∈ᵗ_) e (t .snd .snd))))
       (pair→ (t .snd .fst)))
```

<!--en-->
**Construction** (`cup-inl`{.Agda} `cup-inr`{.Agda})

- `cup-inl`{.Agda} Each member of `A`{.Agda} is a member of `A ∪ B`{.Agda}, because `A`{.Agda} is a member of the pair `⁅ A , B ⁆`{.Agda}.
- `cup-inr`{.Agda} The same holds for `B`{.Agda}.
<!--zh-->
**构造** (`cup-inl`{.Agda} `cup-inr`{.Agda})

- `cup-inl`{.Agda} `A`{.Agda} 的每个元素都是 `A ∪ B`{.Agda} 的元素，因为 `A`{.Agda} 是对 `⁅ A , B ⁆`{.Agda} 的元素。
- `cup-inr`{.Agda} 对 `B`{.Agda} 同样成立。
<!--ja-->
**構成** (`cup-inl`{.Agda} `cup-inr`{.Agda})

- `cup-inl`{.Agda} `A`{.Agda} の各要素は `A ∪ B`{.Agda} の要素である。`A`{.Agda} が対 `⁅ A , B ⁆`{.Agda} の要素だからである。
- `cup-inr`{.Agda} `B`{.Agda} についても同様である。
<!--/-->

```agda
cup-inl : (A B x : V♯) → x ∈ᵗ A → x ∈ᵗ (A ∪ B)
cup-inl A B x h = ⋃← ∣ A , (pair← ∣ inl refl ∣♯ , h) ∣♯

cup-inr : (A B x : V♯) → x ∈ᵗ B → x ∈ᵗ (A ∪ B)
cup-inr A B x h = ⋃← ∣ B , (pair← ∣ inr refl ∣♯ , h) ∣♯
```

<!--en-->
**Construction** (`sglʟ`{.Agda} `sglʟ-fst`{.Agda})

- `sglʟ`{.Agda} The singleton of `a`{.Agda} in the model is the model's pair of `a`{.Agda} with itself.
- `sglʟ-fst`{.Agda} Its underlying set is the singleton `⁅ a .fst ⁆s`{.Agda}, because the unordered pair of equal sets collapses by `pair-singleton`{.Agda}.
<!--zh-->
**构造** (`sglʟ`{.Agda} `sglʟ-fst`{.Agda})

- `sglʟ`{.Agda} `a`{.Agda} 在模型中的单元素集，是模型中 `a`{.Agda} 与自身的无序对。
- `sglʟ-fst`{.Agda} 它的[底层]{.gloss}集合是单元素集 `⁅ a .fst ⁆s`{.Agda}，因为两个相等集合的无序对由 `pair-singleton`{.Agda} 塌缩为单元素集。
<!--ja-->
**構成** (`sglʟ`{.Agda} `sglʟ-fst`{.Agda})

- `sglʟ`{.Agda} モデルにおける `a`{.Agda} の一元集合は、モデルの対による `a`{.Agda} とそれ自身の対である。
- `sglʟ-fst`{.Agda} その基礎の集合は一元集合 `⁅ a .fst ⁆s`{.Agda} である。等しい集合の非順序対は `pair-singleton`{.Agda} によって潰れるからである。
<!--/-->

```agda
sglʟ : S → S
sglʟ a = pairʟ a a

sglʟ-fst : (a : S) → (sglʟ a) .fst ≡ ⁅ a .fst ⁆s
sglʟ-fst a = pairʟ-fst a a ∙ pair-singleton (a .fst)
```

<!--en-->
**Construction** (`cupʟ`{.Agda} `cupʟ-fst`{.Agda})

- `cupʟ`{.Agda} The union of `a`{.Agda} and `b`{.Agda} in the model is the model's union of their pair.
- `cupʟ-fst`{.Agda} Its underlying set is `a .fst ∪ b .fst`{.Agda}, by the corresponding equations for the model's union and pair.
<!--zh-->
**构造** (`cupʟ`{.Agda} `cupʟ-fst`{.Agda})

- `cupʟ`{.Agda} `a`{.Agda} 与 `b`{.Agda} 在模型中的并，是模型中它们的对的并。
- `cupʟ-fst`{.Agda} 它的[底层]{.gloss}集合是 `a .fst ∪ b .fst`{.Agda}，由模型的并与对各自的相应等式得出。
<!--ja-->
**構成** (`cupʟ`{.Agda} `cupʟ-fst`{.Agda})

- `cupʟ`{.Agda} モデルにおける `a`{.Agda} と `b`{.Agda} の和集合は、モデルでそれらの対の和集合をとったものである。
- `cupʟ-fst`{.Agda} その基礎の集合は `a .fst ∪ b .fst`{.Agda} である。モデルの和集合と対についての対応する等式から従う。
<!--/-->

```agda
cupʟ : S → S → S
cupʟ a b = unionʟ (pairʟ a b)

cupʟ-fst : (a b : S) → (cupʟ a b) .fst ≡ (a .fst ∪ b .fst)
cupʟ-fst a b = unionʟ-fst (pairʟ a b) ∙ cong (⋃_) (pairʟ-fst a b)
```

<!--en-->
**Construction** (`sglʟ-in`{.Agda} `sglʟ-out`{.Agda}) Membership in the model's singleton is reduced to the hierarchy by `sglʟ-fst`{.Agda}.

- `sglʟ-in`{.Agda} Anything equal to `a .fst`{.Agda} is a member of `sglʟ a`{.Agda}.
- `sglʟ-out`{.Agda} Every member of `sglʟ a`{.Agda} equals `a .fst`{.Agda}.
<!--zh-->
**构造** (`sglʟ-in`{.Agda} `sglʟ-out`{.Agda}) 模型中单元素集的成员关系，由 `sglʟ-fst`{.Agda} 归约到[层级]{.term-ref #hierarchy}中。

- `sglʟ-in`{.Agda} 任何等于 `a .fst`{.Agda} 的对象都是 `sglʟ a`{.Agda} 的元素。
- `sglʟ-out`{.Agda} `sglʟ a`{.Agda} 的每个元素都等于 `a .fst`{.Agda}。
<!--ja-->
**構成** (`sglʟ-in`{.Agda} `sglʟ-out`{.Agda}) モデルの一元集合への所属は、`sglʟ-fst`{.Agda} によって階層の所属に還元される。

- `sglʟ-in`{.Agda} `a .fst`{.Agda} に等しいものは `sglʟ a`{.Agda} の要素である。
- `sglʟ-out`{.Agda} `sglʟ a`{.Agda} のすべての要素は `a .fst`{.Agda} に等しい。
<!--/-->

```agda
sglʟ-in : (a : S) (x : V♯) → x ≡ a .fst → x ∈ᵗ (sglʟ a) .fst
sglʟ-in a x e = subst (x ∈ᵗ_) (sym (sglʟ-fst a)) (sgl-in (a .fst) x e)

sglʟ-out : (a : S) (x : V♯) → x ∈ᵗ (sglʟ a) .fst → x ≡ a .fst
sglʟ-out a x h = sgl-out (a .fst) x (subst (x ∈ᵗ_) (sglʟ-fst a) h)
```

<!--en-->
**Lemma** (`cupʟ-inl`{.Agda}) Each member of `a .fst`{.Agda} is a member of `cupʟ a b`{.Agda}. This is `cup-inl`{.Agda} transported along `cupʟ-fst`{.Agda}.
<!--zh-->
**引理** (`cupʟ-inl`{.Agda}) `a .fst`{.Agda} 的每个元素都是 `cupʟ a b`{.Agda} 的元素。这是沿 `cupʟ-fst`{.Agda} 传输的 `cup-inl`{.Agda}。
<!--ja-->
**補題** (`cupʟ-inl`{.Agda}) `a .fst`{.Agda} の各要素は `cupʟ a b`{.Agda} の要素である。これは `cup-inl`{.Agda} を `cupʟ-fst`{.Agda} に沿って輸送したものである。
<!--/-->

```agda
cupʟ-inl : (a b : S) (x : V♯) → x ∈ᵗ a .fst → x ∈ᵗ (cupʟ a b) .fst
cupʟ-inl a b x h = subst (x ∈ᵗ_) (sym (cupʟ-fst a b))
  (cup-inl (a .fst) (b .fst) x h)
```

<!--en-->
**Lemma** (`cupʟ-inr`{.Agda}) Likewise, each member of `b .fst`{.Agda} is a member of `cupʟ a b`{.Agda}, by `cup-inr`{.Agda}.
<!--zh-->
**引理** (`cupʟ-inr`{.Agda}) 同样，`b .fst`{.Agda} 的每个元素都是 `cupʟ a b`{.Agda} 的元素，由 `cup-inr`{.Agda} 得到。
<!--ja-->
**補題** (`cupʟ-inr`{.Agda}) 同様に、`b .fst`{.Agda} の各要素は `cupʟ a b`{.Agda} の要素である。これは `cup-inr`{.Agda} による。
<!--/-->

```agda
cupʟ-inr : (a b : S) (x : V♯) → x ∈ᵗ b .fst → x ∈ᵗ (cupʟ a b) .fst
cupʟ-inr a b x h = subst (x ∈ᵗ_) (sym (cupʟ-fst a b))
  (cup-inr (a .fst) (b .fst) x h)
```

<!--en-->
**Lemma** (`cupʟ-out`{.Agda}) A member of `cupʟ a b`{.Agda} belongs to `a .fst`{.Agda} or to `b .fst`{.Agda}, as a sheaf existential. This is `cup-out`{.Agda} transported along `cupʟ-fst`{.Agda}.
<!--zh-->
**引理** (`cupʟ-out`{.Agda}) `cupʟ a b`{.Agda} 的元素属于 `a .fst`{.Agda} 或属于 `b .fst`{.Agda}，以层化存在量化的形式给出。这是沿 `cupʟ-fst`{.Agda} 传输的 `cup-out`{.Agda}。
<!--ja-->
**補題** (`cupʟ-out`{.Agda}) `cupʟ a b`{.Agda} の要素は `a .fst`{.Agda} または `b .fst`{.Agda} に属する。これは層化存在量化として与えられ、`cup-out`{.Agda} を `cupʟ-fst`{.Agda} に沿って輸送したものである。
<!--/-->

```agda
cupʟ-out : (a b : S) (x : V♯) → x ∈ᵗ (cupʟ a b) .fst
         → ∥ (x ∈ᵗ a .fst) ⊎ (x ∈ᵗ b .fst) ∥♯[ ℓ ]
cupʟ-out a b x h = cup-out (a .fst) (b .fst) x
  (subst (x ∈ᵗ_) (cupʟ-fst a b) h)
```

<!--en-->
## Trees of subformulas

The subformula closure collects one datum for each subformula of a formula. The recursion that collects them does not depend on what the datum is, so we state it once, for an arbitrary assignment `f`{.Agda} of an element of `S`{.Agda} to each formula, whatever its arity. The assignment has to accept formulas of every arity, because the body of a quantifier has one more variable than the quantifier itself. The type of constants is arbitrary here, at any universe level.
<!--zh-->
## 子公式的树

子公式闭包为一条公式的每个子公式收集一份数据。收集的递归并不依赖数据是什么，所以我们对任意的指派 `f`{.Agda} 一次陈述它：`f`{.Agda} 给每条公式，不论元数多少，指派 `S`{.Agda} 的一个元素。指派必须接受每个元数的公式，因为量词体比量词本身多一个变元。常元的类型在这里是任意的，可位于任何宇宙等级。
<!--ja-->
## 部分式の木

部分式の閉包は、論理式の各部分式についてデータを一つずつ集める。集める再帰はデータが何であるかに依らないので、各論理式にアリティに関わらず `S`{.Agda} の要素を割り当てる任意の割り当て `f`{.Agda} について、一度だけ述べる。量化子の本体は量化子自身より変数が一つ多いので、割り当てはあらゆるアリティの論理式を受け付けなければならない。定数の型はここでは任意で、どの宇宙レベルにあってもよい。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓ' : Level} {K : Type ℓ'} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`tree`{.Agda}) The tree `tree f φ`{.Agda} of a formula `φ`{.Agda} is the union of the singleton of `f φ`{.Agda} with the trees of the immediate subformulas. For an atomic formula and for falsity there is no subformula, and the tree is the singleton `sglʟ (f φ)`{.Agda}.
<!--zh-->
**定义** (`tree`{.Agda}) 公式 `φ`{.Agda} 的树 `tree f φ`{.Agda}，是 `f φ`{.Agda} 的单元素集与各直接子公式的树的并。对原子公式和假，没有子公式，树就是单元素集 `sglʟ (f φ)`{.Agda}。
<!--ja-->
**定義** (`tree`{.Agda}) 論理式 `φ`{.Agda} の木 `tree f φ`{.Agda} は、`f φ`{.Agda} の一元集合と直接の部分式の木との和集合である。原子論理式と矛盾には部分式がなく、木は一元集合 `sglʟ (f φ)`{.Agda} である。
<!--/-->

```agda
  tree : (∀ {m} → Formula K m → S) → ∀ {n} → Formula K n → S
  tree f φ@(t ∈̇ u)  = sglʟ (f φ)
  tree f φ@(t ≐ u)  = sglʟ (f φ)
  tree f φ@⊥̇        = sglʟ (f φ)
```

<!--en-->
For a binary connective the tree is the singleton of `f φ`{.Agda} joined with the union of the trees of the two operands.
<!--zh-->
对二元联结词，树是 `f φ`{.Agda} 的单元素集，并上两个运算对象的树的并。
<!--ja-->
二項結合子の場合、木は `f φ`{.Agda} の一元集合に、二つのオペランドの木の和集合を加えたものである。
<!--/-->

```agda
  tree f φ@(a ∧̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
  tree f φ@(a ∨̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
  tree f φ@(a ⇒̇ b)  = cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))
```

<!--en-->
For a quantifier or a bounded quantifier the tree is the singleton of `f φ`{.Agda} joined with the tree of the body.
<!--zh-->
对量词和有界量词，树是 `f φ`{.Agda} 的单元素集，并上量词体的树。
<!--ja-->
量化子と有界量化子の場合、木は `f φ`{.Agda} の一元集合に、本体の木を加えたものである。
<!--/-->

```agda
  tree f φ@(∃̇ a)    = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∀̇ a)    = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∀̇∈ t a) = cupʟ (sglʟ (f φ)) (tree f a)
  tree f φ@(∃̇∈ t a) = cupʟ (sglʟ (f φ)) (tree f a)
```

<!--en-->
A member of `tree f φ`{.Agda} should be one of the collected data. The predicate `Of`{.Agda} says this, and it uses two assignments `f`{.Agda} and `g`{.Agda}: the members come from `f`{.Agda}, while the subformulas are tracked by `g`{.Agda}.

**Definition** (`Of`{.Agda}) The statement `Of f g φ x`{.Agda} says that `x`{.Agda} is `f χ`{.Agda} for some formula `χ`{.Agda}, of some arity `m`{.Agda}, whose `g`{.Agda}-tree lies inside the `g`{.Agda}-tree of `φ`{.Agda}. The formula is given by a sheaf existential.
<!--zh-->
`tree f φ`{.Agda} 的元素应当是被收集的数据之一。谓词 `Of`{.Agda} 说的就是这一点，它用到两个指派 `f`{.Agda} 与 `g`{.Agda}：元素来自 `f`{.Agda}，子公式则由 `g`{.Agda} 来追踪。

**定义** (`Of`{.Agda}) 命题 `Of f g φ x`{.Agda} 说，`x`{.Agda} 是某条公式 `χ`{.Agda} (某个元数 `m`{.Agda} 的) 的 `f χ`{.Agda}，并且 `χ`{.Agda} 的 `g`{.Agda}-树落在 `φ`{.Agda} 的 `g`{.Agda}-树之内。这条公式由层化存在量化给出。
<!--ja-->
`tree f φ`{.Agda} の要素は、集められたデータのどれかでなければならない。述語 `Of`{.Agda} がそれを述べる。これは二つの割り当て `f`{.Agda} と `g`{.Agda} を用いる。要素は `f`{.Agda} から来て、部分式は `g`{.Agda} で追跡する。

**定義** (`Of`{.Agda}) `Of f g φ x`{.Agda} は、`x`{.Agda} が、あるアリティ `m`{.Agda} のある論理式 `χ`{.Agda} についての `f χ`{.Agda} であり、`χ`{.Agda} の `g`{.Agda}-木が `φ`{.Agda} の `g`{.Agda}-木に含まれることを述べる。論理式は層化存在量化で与えられる。
<!--/-->

```agda
  Of : (f g : ∀ {m} → Formula K m → S) {n : ℕ} → Formula K n → V♯
     → Type (ℓ-max (ℓ-suc ℓ) ℓ')
```

<!--en-->
The definition quantifies over the arity `m`{.Agda} and the formula `χ`{.Agda}, and requires two facts about them: the set `x`{.Agda} is the underlying set of `f χ`{.Agda}, and every member of the `g`{.Agda}-tree of `χ`{.Agda} is a member of the `g`{.Agda}-tree of `φ`{.Agda}.
<!--zh-->
这个定义对元数 `m`{.Agda} 与公式 `χ`{.Agda} 量化，并要求关于它们的两个事实：集合 `x`{.Agda} 是 `f χ`{.Agda} 的[底层]{.gloss}集合，且 `χ`{.Agda} 的 `g`{.Agda}-树的每个元素都是 `φ`{.Agda} 的 `g`{.Agda}-树的元素。
<!--ja-->
この定義はアリティ `m`{.Agda} と論理式 `χ`{.Agda} について量化し、それらについての二つの事実を要求する。集合 `x`{.Agda} が `f χ`{.Agda} の基礎の集合であること、および `χ`{.Agda} の `g`{.Agda}-木のすべての要素が `φ`{.Agda} の `g`{.Agda}-木の要素であることである。
<!--/-->

```agda
  Of f g φ x = ∥ (Σ[ m ∶ ℕ ] Σ[ χ ∶ Formula K m ]
                   ((x ≡ (f χ) .fst)
                    × ((z : V♯) → z ∈ᵗ (tree g χ) .fst
                       → z ∈ᵗ (tree g φ) .fst))) ∥♯[ ℓ ]
```

<!--en-->
We prove that every member of `tree f φ`{.Agda} satisfies `Of`{.Agda}, by induction on `φ`{.Agda}. The private module fixes the two assignments `f`{.Agda} and `g`{.Agda} and collects the steps of the induction. The first step treats the member that is the datum of `φ`{.Agda} itself.
<!--zh-->
我们对 `φ`{.Agda} 归纳，证明 `tree f φ`{.Agda} 的每个元素都满足 `Of`{.Agda}。私有模块固定两个指派 `f`{.Agda} 与 `g`{.Agda}，并汇集归纳的各个步骤。第一步处理恰是 `φ`{.Agda} 自己的数据的那个元素。
<!--ja-->
`tree f φ`{.Agda} のすべての要素が `Of`{.Agda} を満たすことを、`φ`{.Agda} に関する帰納法で証明する。非公開モジュールは二つの割り当て `f`{.Agda} と `g`{.Agda} を固定し、帰納法の各段階を集める。最初の段階は、`φ`{.Agda} 自身のデータにあたる要素を扱う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  private module _ (f g : ∀ {m} → Formula K m → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`one`{.Agda}) A member of the singleton `sglʟ (f φ)`{.Agda} satisfies `Of f g φ`{.Agda}. The witness is `φ`{.Agda} itself, with the trivial inclusion of its `g`{.Agda}-tree in itself.
<!--zh-->
**引理** (`one`{.Agda}) 单元素集 `sglʟ (f φ)`{.Agda} 的元素满足 `Of f g φ`{.Agda}。见证就是 `φ`{.Agda} 本身，其 `g`{.Agda}-树包含于自身是平凡的。
<!--ja-->
**補題** (`one`{.Agda}) 一元集合 `sglʟ (f φ)`{.Agda} の要素は `Of f g φ`{.Agda} を満たす。証人は `φ`{.Agda} 自身であり、その `g`{.Agda}-木が自分自身に含まれることは自明である。
<!--/-->

```agda
    one : ∀ {n} (φ : Formula K n) (x : V♯)
        → x ∈ᵗ (sglʟ (f φ)) .fst → Of f g φ x
    one {n} φ x h = ∣ n , φ , sglʟ-out (f φ) x h , (λ _ hz → hz) ∣♯
```

<!--en-->
**Lemma** (`wider`{.Agda}) Suppose the `g`{.Agda}-tree of `χ`{.Agda} lies inside that of `φ`{.Agda}. Then `Of f g χ x`{.Agda} implies `Of f g φ x`{.Agda}.
<!--zh-->
**引理** (`wider`{.Agda}) 设 `χ`{.Agda} 的 `g`{.Agda}-树落在 `φ`{.Agda} 的 `g`{.Agda}-树之内。那么 `Of f g χ x`{.Agda} 蕴涵 `Of f g φ x`{.Agda}。
<!--ja-->
**補題** (`wider`{.Agda}) `χ`{.Agda} の `g`{.Agda}-木が `φ`{.Agda} の `g`{.Agda}-木に含まれるとする。このとき `Of f g χ x`{.Agda} から `Of f g φ x`{.Agda} が従う。
<!--/-->

```agda
    wider : ∀ {n m} (φ : Formula K n) (χ : Formula K m) {x : V♯}
          → ((z : V♯) → z ∈ᵗ (tree g χ) .fst → z ∈ᵗ (tree g φ) .fst)
          → Of f g χ x → Of f g φ x
```

<!--en-->
**Proof** Under the sheaf existential we keep the witness and compose the inclusion it carries with the given one.
<!--zh-->
**证明** 在层化存在量化之下，我们保留见证，并把它所带的包含关系与给定的包含关系复合。
<!--ja-->
**証明** 層化存在量化の下で証人を保ち、それが担う包含関係を与えられた包含関係と合成する。
<!--/-->

```agda
    wider _ _ s = map♯
      (λ t → t .fst , t .snd .fst , t .snd .snd .fst
           , (λ z hz → s z (t .snd .snd .snd z hz)))
```

<!--en-->
**Lemma** (`un`{.Agda}) This is the step for a formula `φ`{.Agda} with one immediate subformula `a`{.Agda}. Suppose the `g`{.Agda}-set formed from `φ`{.Agda} and `a`{.Agda} lies inside the `g`{.Agda}-tree of `φ`{.Agda} (`into`{.Agda}), and suppose every member of `tree f a`{.Agda} satisfies `Of f g a`{.Agda} (`ra`{.Agda}). Then every member of the union of `sglʟ (f φ)`{.Agda} and `tree f a`{.Agda} satisfies `Of f g φ`{.Agda}.
<!--zh-->
**引理** (`un`{.Agda}) 这是带一个直接子公式 `a`{.Agda} 的公式 `φ`{.Agda} 的步骤。设由 `φ`{.Agda} 与 `a`{.Agda} 构成的 `g`{.Agda}-集合落在 `φ`{.Agda} 的 `g`{.Agda}-树之内 (`into`{.Agda})，又设 `tree f a`{.Agda} 的每个元素都满足 `Of f g a`{.Agda} (`ra`{.Agda})。那么 `sglʟ (f φ)`{.Agda} 与 `tree f a`{.Agda} 之并的每个元素都满足 `Of f g φ`{.Agda}。
<!--ja-->
**補題** (`un`{.Agda}) これは直接の部分式 `a`{.Agda} を一つもつ論理式 `φ`{.Agda} の段階である。`φ`{.Agda} と `a`{.Agda} から作る `g`{.Agda}-集合が `φ`{.Agda} の `g`{.Agda}-木に含まれ (`into`{.Agda})、かつ `tree f a`{.Agda} のすべての要素が `Of f g a`{.Agda} を満たす (`ra`{.Agda}) とする。このとき `sglʟ (f φ)`{.Agda} と `tree f a`{.Agda} の和集合のすべての要素は `Of f g φ`{.Agda} を満たす。
<!--/-->

```agda
    un : ∀ {n m} (φ : Formula K n) (a : Formula K m)
       → ((z : V♯) → z ∈ᵗ (cupʟ (sglʟ (g φ)) (tree g a)) .fst
          → z ∈ᵗ (tree g φ) .fst)
       → ((x : V♯) → x ∈ᵗ (tree f a) .fst → Of f g a x)
       → (x : V♯) → x ∈ᵗ (cupʟ (sglʟ (f φ)) (tree f a)) .fst → Of f g φ x
```

<!--en-->
**Proof** By `cupʟ-out`{.Agda} a member `x`{.Agda} of the union lies in the singleton or in `tree f a`{.Agda}. In the first case `one`{.Agda} applies. In the second, `ra`{.Agda} gives `Of f g a x`{.Agda}, and `wider`{.Agda} moves it to `φ`{.Agda}: the `g`{.Agda}-tree of `a`{.Agda} lies inside the union by `cupʟ-inr`{.Agda}, and the union lies inside the `g`{.Agda}-tree of `φ`{.Agda} by `into`{.Agda}.
<!--zh-->
**证明** 由 `cupʟ-out`{.Agda}，并的元素 `x`{.Agda} 属于单元素集或属于 `tree f a`{.Agda}。前一情形用 `one`{.Agda}。后一情形，`ra`{.Agda} 给出 `Of f g a x`{.Agda}，再由 `wider`{.Agda} 把它移到 `φ`{.Agda}：`a`{.Agda} 的 `g`{.Agda}-树由 `cupʟ-inr`{.Agda} 落在并之内，而并由 `into`{.Agda} 落在 `φ`{.Agda} 的 `g`{.Agda}-树之内。
<!--ja-->
**証明** `cupʟ-out`{.Agda} により、和集合の要素 `x`{.Agda} は一元集合か `tree f a`{.Agda} に属する。一元集合に属する場合は `one`{.Agda} が適用できる。`tree f a`{.Agda} に属する場合は `ra`{.Agda} が `Of f g a x`{.Agda} を与え、`wider`{.Agda} がそれを `φ`{.Agda} へ移す。`a`{.Agda} の `g`{.Agda}-木は `cupʟ-inr`{.Agda} により和集合に含まれ、和集合は `into`{.Agda} により `φ`{.Agda} の `g`{.Agda}-木に含まれる。
<!--/-->

```agda
    un φ a into ra x h = bind♯ (cupʟ-out (sglʟ (f φ)) (tree f a) x h)
      (⊎-rec (λ e → one φ x e)
         (λ e → wider φ a
             (λ z hz → into z (cupʟ-inr (sglʟ (g φ)) (tree g a) z hz))
             (ra x e)))
```

<!--en-->
**Lemma** (`bin`{.Agda}) This is the step for a formula `φ`{.Agda} with two immediate subformulas `a`{.Agda} and `b`{.Agda}. It has the hypotheses of `un`{.Agda} for both operands: the `g`{.Agda}-set formed from `φ`{.Agda}, `a`{.Agda} and `b`{.Agda} lies inside the `g`{.Agda}-tree of `φ`{.Agda}, and the members of `tree f a`{.Agda} and of `tree f b`{.Agda} satisfy `Of`{.Agda} for `a`{.Agda} and for `b`{.Agda}. The conclusion concerns the members of the union of `sglʟ (f φ)`{.Agda} with the union of the two trees.
<!--zh-->
**引理** (`bin`{.Agda}) 这是带两个直接子公式 `a`{.Agda} 与 `b`{.Agda} 的公式 `φ`{.Agda} 的步骤。它对两个运算对象都有 `un`{.Agda} 的假设：由 `φ`{.Agda}、`a`{.Agda} 与 `b`{.Agda} 构成的 `g`{.Agda}-集合落在 `φ`{.Agda} 的 `g`{.Agda}-树之内，且 `tree f a`{.Agda} 与 `tree f b`{.Agda} 的元素分别对 `a`{.Agda} 与 `b`{.Agda} 满足 `Of`{.Agda}。结论涉及 `sglʟ (f φ)`{.Agda} 与两棵树之并的并的元素。
<!--ja-->
**補題** (`bin`{.Agda}) これは直接の部分式 `a`{.Agda} と `b`{.Agda} を二つもつ論理式 `φ`{.Agda} の段階である。二つのオペランドの両方について `un`{.Agda} の仮定をもつ。`φ`{.Agda}、`a`{.Agda}、`b`{.Agda} から作る `g`{.Agda}-集合が `φ`{.Agda} の `g`{.Agda}-木に含まれ、`tree f a`{.Agda} と `tree f b`{.Agda} の要素がそれぞれ `a`{.Agda} と `b`{.Agda} について `Of`{.Agda} を満たす。結論は、`sglʟ (f φ)`{.Agda} と二つの木の和集合との和集合の要素についてである。
<!--/-->

```agda
    bin : ∀ {n m} (φ : Formula K n) (a b : Formula K m)
        → ((z : V♯)
           → z ∈ᵗ (cupʟ (sglʟ (g φ)) (cupʟ (tree g a) (tree g b))) .fst
           → z ∈ᵗ (tree g φ) .fst)
```

<!--en-->
The next two hypotheses are the inversions for the operands: every member of `tree f a`{.Agda} satisfies `Of`{.Agda} for `a`{.Agda}, and every member of `tree f b`{.Agda} satisfies it for `b`{.Agda}.
<!--zh-->
接下来的两个假设是对运算对象的反演：`tree f a`{.Agda} 的每个元素对 `a`{.Agda} 满足 `Of`{.Agda}，`tree f b`{.Agda} 的每个元素对 `b`{.Agda} 满足它。
<!--ja-->
次の二つの仮定はオペランドについての反転である。`tree f a`{.Agda} のすべての要素は `a`{.Agda} について `Of`{.Agda} を満たし、`tree f b`{.Agda} のすべての要素は `b`{.Agda} についてそれを満たす。
<!--/-->

```agda
        → ((x : V♯) → x ∈ᵗ (tree f a) .fst → Of f g a x)
        → ((x : V♯) → x ∈ᵗ (tree f b) .fst → Of f g b x)
```

<!--en-->
The conclusion is the inversion for `φ`{.Agda} itself, for the members of the `f`{.Agda}-set formed from `φ`{.Agda}, `a`{.Agda} and `b`{.Agda}.
<!--zh-->
结论是对 `φ`{.Agda} 本身的反演，涉及由 `φ`{.Agda}、`a`{.Agda} 与 `b`{.Agda} 构成的 `f`{.Agda}-集合的元素。
<!--ja-->
結論は `φ`{.Agda} 自身についての反転であり、`φ`{.Agda}、`a`{.Agda}、`b`{.Agda} から作る `f`{.Agda}-集合の要素にかかわる。
<!--/-->

```agda
        → (x : V♯)
        → x ∈ᵗ (cupʟ (sglʟ (f φ)) (cupʟ (tree f a) (tree f b))) .fst
        → Of f g φ x
```

<!--en-->
**Proof** The argument is that of `un`{.Agda} with one more case. The outer `cupʟ-out`{.Agda} sends a member to the singleton, handled by `one`{.Agda}, or to the union of the two trees, and a second `cupʟ-out`{.Agda} places it in `tree f a`{.Agda} or in `tree f b`{.Agda}.
<!--zh-->
**证明** 论证是 `un`{.Agda} 多出一种情形。外层的 `cupʟ-out`{.Agda} 把元素分到单元素集，由 `one`{.Agda} 处理，或分到两棵树之并，再由第二个 `cupʟ-out`{.Agda} 把它放进 `tree f a`{.Agda} 或 `tree f b`{.Agda}。
<!--ja-->
**証明** 議論は `un`{.Agda} にもう一つ場合を加えたものである。外側の `cupʟ-out`{.Agda} は要素を一元集合か二つの木の和集合に振り分ける。一元集合は `one`{.Agda} が扱い、和集合の要素は二つ目の `cupʟ-out`{.Agda} により `tree f a`{.Agda} か `tree f b`{.Agda} に置かれる。
<!--/-->

```agda
    bin φ a b into ra rb x h = bind♯ (cupʟ-out (sglʟ (f φ)) (cupʟ (tree f a) (tree f b)) x h)
      (⊎-rec (λ e → one φ x e)
         (λ e → bind♯ (cupʟ-out (tree f a) (tree f b) x e)
```

<!--en-->
For a member of `tree f a`{.Agda}, `ra`{.Agda} gives the inversion for the operand `a`{.Agda}. Then `wider`{.Agda} moves it to `φ`{.Agda}, with the inclusion `cupʟ-inl`{.Agda} into the inner union followed by `cupʟ-inr`{.Agda} into the outer one.
<!--zh-->
对 `tree f a`{.Agda} 的元素，`ra`{.Agda} 给出对运算对象 `a`{.Agda} 的反演。再由 `wider`{.Agda} 把它移到 `φ`{.Agda}：先用 `cupʟ-inl`{.Agda} 进入内层的并，再用 `cupʟ-inr`{.Agda} 进入外层的并。
<!--ja-->
`tree f a`{.Agda} の要素については、`ra`{.Agda} がオペランド `a`{.Agda} についての反転を与える。次に `wider`{.Agda} がそれを `φ`{.Agda} へ移す。内側の和集合への包含 `cupʟ-inl`{.Agda}、続いて外側の和集合への `cupʟ-inr`{.Agda} を用いる。
<!--/-->

```agda
             (⊎-rec (λ ea → wider φ a (λ z hz → into z
                    (cupʟ-inr (sglʟ (g φ)) (cupʟ (tree g a) (tree g b)) z
                      (cupʟ-inl (tree g a) (tree g b) z hz)))
                    (ra x ea))
```

<!--en-->
The case of `tree f b`{.Agda} is symmetric, with `rb`{.Agda} and the inclusion `cupʟ-inr`{.Agda} into the inner union.
<!--zh-->
`tree f b`{.Agda} 的情形是对称的，用 `rb`{.Agda} 以及进入内层并的包含 `cupʟ-inr`{.Agda}。
<!--ja-->
`tree f b`{.Agda} の場合は対称的で、`rb`{.Agda} と内側の和集合への包含 `cupʟ-inr`{.Agda} を用いる。
<!--/-->

```agda
                (λ eb → wider φ b (λ z hz → into z
                    (cupʟ-inr (sglʟ (g φ)) (cupʟ (tree g a) (tree g b)) z
                      (cupʟ-inr (tree g a) (tree g b) z hz)))
                    (rb x eb)))))
```

</div>
</details>

<!--en-->
The forward direction is the membership of the data themselves. The module `Parts`{.Agda} fixes one assignment `f`{.Agda} and proves that each datum lies in the tree of its own formula, and that the members of a subtree lie in the tree of the whole.
<!--zh-->
正向则是数据本身的成员关系。模块 `Parts`{.Agda} 固定一个指派 `f`{.Agda}，证明每份数据都在它自己公式的树中，并且子树的元素都在整棵树中。
<!--ja-->
順方向は、データ自身の所属である。モジュール `Parts`{.Agda} は一つの割り当て `f`{.Agda} を固定し、各データがそれ自身の論理式の木に属すること、および部分木の要素が全体の木に属することを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Parts (f : ∀ {m} → Formula K m → S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`self`{.Agda}) The datum `f φ`{.Agda} belongs to the tree of `φ`{.Agda}. For an atomic formula or falsity the tree is the singleton, and `sglʟ-in`{.Agda} applies.
<!--zh-->
**引理** (`self`{.Agda}) 数据 `f φ`{.Agda} 属于 `φ`{.Agda} 的树。对原子公式和假，树是单元素集，`sglʟ-in`{.Agda} 适用。
<!--ja-->
**補題** (`self`{.Agda}) データ `f φ`{.Agda} は `φ`{.Agda} の木に属する。原子論理式と矛盾では木が一元集合なので、`sglʟ-in`{.Agda} が適用できる。
<!--/-->

```agda
    self : ∀ {n} (φ : Formula K n) → (f φ) .fst ∈ᵗ (tree f φ) .fst
    self φ@(t ∈̇ u)  = sglʟ-in (f φ) _ refl
    self φ@(t ≐ u)  = sglʟ-in (f φ) _ refl
    self φ@⊥̇        = sglʟ-in (f φ) _ refl
```

<!--en-->
In every other case the singleton of `f φ`{.Agda} is the left part of the union, so `cupʟ-inl`{.Agda} adds one step. This is the case of the binary connectives.
<!--zh-->
在其余各情形，`f φ`{.Agda} 的单元素集是并的左部分，因此 `cupʟ-inl`{.Agda} 多加一步。这里是二元联结词的情形。
<!--ja-->
それ以外の場合、`f φ`{.Agda} の一元集合は和集合の左の部分なので、`cupʟ-inl`{.Agda} が一段加わる。ここは二項結合子の場合である。
<!--/-->

```agda
    self φ@(a ∧̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(a ∨̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(a ⇒̇ b)  = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
```

<!--en-->
The quantifiers and the bounded quantifiers have the same proof.
<!--zh-->
量词和有界量词的证明相同。
<!--ja-->
量化子と有界量化子の証明も同じである。
<!--/-->

```agda
    self φ@(∃̇ a)    = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∀̇ a)    = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∀̇∈ t a) = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
    self φ@(∃̇∈ t a) = cupʟ-inl _ _ _ (sglʟ-in (f φ) _ refl)
```

<!--en-->
**Lemma** (`left`{.Agda}) For formulas `χ`{.Agda}, `a`{.Agda} and `b`{.Agda}, each member of `tree f a`{.Agda} lies in the union of the singleton of `f χ`{.Agda} with the union of the trees of `a`{.Agda} and `b`{.Agda}. This union is the tree of `χ`{.Agda} when `χ`{.Agda} is a binary connective with operands `a`{.Agda} and `b`{.Agda}, and the member sits in the left part of the inner union.
<!--zh-->
**引理** (`left`{.Agda}) 对公式 `χ`{.Agda}、`a`{.Agda} 与 `b`{.Agda}，`tree f a`{.Agda} 的每个元素都在 `f χ`{.Agda} 的单元素集与 `a`{.Agda}、`b`{.Agda} 两棵树之并所作的并中。当 `χ`{.Agda} 是以 `a`{.Agda} 与 `b`{.Agda} 为运算对象的二元联结词时，这个并就是 `χ`{.Agda} 的树，而这个元素位于内层并的左部分。
<!--ja-->
**補題** (`left`{.Agda}) 論理式 `χ`{.Agda}、`a`{.Agda}、`b`{.Agda} について、`tree f a`{.Agda} の各要素は、`f χ`{.Agda} の一元集合と `a`{.Agda}、`b`{.Agda} の二つの木の和集合との和集合に属する。この和集合は、`χ`{.Agda} が `a`{.Agda} と `b`{.Agda} をオペランドとする二項結合子であるとき `χ`{.Agda} の木であり、要素は内側の和集合の左の部分にある。
<!--/-->

```agda
    left : ∀ {n m} (χ : Formula K n) (a b : Formula K m) (z : V♯)
         → z ∈ᵗ (tree f a) .fst
         → z ∈ᵗ (cupʟ (sglʟ (f χ)) (cupʟ (tree f a) (tree f b))) .fst
    left χ a b z h = cupʟ-inr (sglʟ (f χ)) (cupʟ (tree f a) (tree f b)) z
                       (cupʟ-inl (tree f a) (tree f b) z h)
```

<!--en-->
**Lemma** (`right`{.Agda}) In the same way each member of `tree f b`{.Agda} lies in that union, in the right part of the inner union.
<!--zh-->
**引理** (`right`{.Agda}) 同样，`tree f b`{.Agda} 的每个元素都在这个并中，位于内层并的右部分。
<!--ja-->
**補題** (`right`{.Agda}) 同様に、`tree f b`{.Agda} の各要素はこの和集合に属し、内側の和集合の右の部分にある。
<!--/-->

```agda
    right : ∀ {n m} (χ : Formula K n) (a b : Formula K m) (z : V♯)
          → z ∈ᵗ (tree f b) .fst
          → z ∈ᵗ (cupʟ (sglʟ (f χ)) (cupʟ (tree f a) (tree f b))) .fst
    right χ a b z h = cupʟ-inr (sglʟ (f χ)) (cupʟ (tree f a) (tree f b)) z
                        (cupʟ-inr (tree f a) (tree f b) z h)
```

<!--en-->
**Lemma** (`only`{.Agda}) For formulas `χ`{.Agda} and `a`{.Agda}, each member of `tree f a`{.Agda} lies in the union of the singleton of `f χ`{.Agda} with `tree f a`{.Agda}, in its right part. This union is the tree of `χ`{.Agda} when `a`{.Agda} is the only immediate subformula of `χ`{.Agda}.
<!--zh-->
**引理** (`only`{.Agda}) 对公式 `χ`{.Agda} 与 `a`{.Agda}，`tree f a`{.Agda} 的每个元素都在 `f χ`{.Agda} 的单元素集与 `tree f a`{.Agda} 的并中，位于它的右部分。当 `a`{.Agda} 是 `χ`{.Agda} 唯一的直接子公式时，这个并就是 `χ`{.Agda} 的树。
<!--ja-->
**補題** (`only`{.Agda}) 論理式 `χ`{.Agda} と `a`{.Agda} について、`tree f a`{.Agda} の各要素は、`f χ`{.Agda} の一元集合と `tree f a`{.Agda} との和集合の右の部分に属する。この和集合は、`a`{.Agda} が `χ`{.Agda} の唯一の直接の部分式であるとき `χ`{.Agda} の木である。
<!--/-->

```agda
    only : ∀ {n m} (χ : Formula K n) (a : Formula K m) (z : V♯)
         → z ∈ᵗ (tree f a) .fst
         → z ∈ᵗ (cupʟ (sglʟ (f χ)) (tree f a)) .fst
    only χ a z h = cupʟ-inr (sglʟ (f χ)) (tree f a) z h
```

</div>
</details>

<!--en-->
**Theorem** (`tree-inv`{.Agda}) For any two assignments `f`{.Agda} and `g`{.Agda}, every member `x`{.Agda} of the tree `tree f φ`{.Agda} satisfies `Of f g φ x`{.Agda}.
<!--zh-->
**定理** (`tree-inv`{.Agda}) 对任意两个指派 `f`{.Agda} 与 `g`{.Agda}，树 `tree f φ`{.Agda} 的每个元素 `x`{.Agda} 都满足 `Of f g φ x`{.Agda}。
<!--ja-->
**定理** (`tree-inv`{.Agda}) 任意の二つの割り当て `f`{.Agda} と `g`{.Agda} について、木 `tree f φ`{.Agda} のすべての要素 `x`{.Agda} は `Of f g φ x`{.Agda} を満たす。
<!--/-->

```agda
  tree-inv : (f g : ∀ {m} → Formula K m → S)
           → ∀ {n} (φ : Formula K n) (x : V♯)
           → x ∈ᵗ (tree f φ) .fst → Of f g φ x
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. For an atomic formula and for falsity the tree is the singleton, and `one`{.Agda} is the whole proof.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。对原子公式和假，树是单元素集，`one`{.Agda} 就是整个证明。
<!--ja-->
**証明** `φ`{.Agda} に関する帰納法による。原子論理式と矛盾では木が一元集合であり、`one`{.Agda} が証明のすべてである。
<!--/-->

```agda
  tree-inv f g φ@(t ∈̇ u) = one f g φ
  tree-inv f g φ@(t ≐ u) = one f g φ
  tree-inv f g φ@⊥̇       = one f g φ
```

<!--en-->
For conjunction and disjunction the tree of `φ`{.Agda} is literally the union that `bin`{.Agda} expects, so the inclusion `into`{.Agda} is the identity, and the induction hypotheses on the two operands supply `ra`{.Agda} and `rb`{.Agda}.
<!--zh-->
对合取和析取，`φ`{.Agda} 的树恰好就是 `bin`{.Agda} 所要的并，所以包含关系 `into`{.Agda} 是恒等，两个运算对象上的归纳假设给出 `ra`{.Agda} 与 `rb`{.Agda}。
<!--ja-->
連言と選言では、`φ`{.Agda} の木はそのまま `bin`{.Agda} が要求する和集合なので、包含関係 `into`{.Agda} は恒等であり、二つのオペランドについての帰納法の仮定が `ra`{.Agda} と `rb`{.Agda} を与える。
<!--/-->

```agda
  tree-inv f g φ@(a ∧̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
  tree-inv f g φ@(a ∨̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
```

<!--en-->
Implication is the same.
<!--zh-->
蕴涵同理。
<!--ja-->
含意も同じである。
<!--/-->

```agda
  tree-inv f g φ@(a ⇒̇ b) = bin f g φ a b (λ _ hz → hz)
                             (tree-inv f g a) (tree-inv f g b)
```

<!--en-->
For the quantifiers and the bounded quantifiers the tree of `φ`{.Agda} is the union that `un`{.Agda} expects, and the induction hypothesis on the body supplies `ra`{.Agda}.
<!--zh-->
对量词和有界量词，`φ`{.Agda} 的树就是 `un`{.Agda} 所要的并，量词体上的归纳假设给出 `ra`{.Agda}。
<!--ja-->
量化子と有界量化子では、`φ`{.Agda} の木は `un`{.Agda} が要求する和集合であり、本体についての帰納法の仮定が `ra`{.Agda} を与える。
<!--/-->

```agda
  tree-inv f g φ@(∃̇ a)    = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∀̇ a)    = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∀̇∈ t a) = un f g φ a (λ _ hz → hz) (tree-inv f g a)
  tree-inv f g φ@(∃̇∈ t a) = un f g φ a (λ _ hz → hz) (tree-inv f g a)
```

</div>
</details>

<!--en-->
## The subformula closure

We now take the datum at a formula to be its key. Fix a type `K`{.Agda} of constants and an interpretation `f`{.Agda} of the constants as constructible sets, the proof being `h`{.Agda}. The key of a formula `φ`{.Agda} of arity `n`{.Agda} is the numeral of `n`{.Agda} paired with the code of `φ`{.Agda}. The arity belongs to the key because a code alone does not determine it, and the body of a quantifier is keyed at the next arity.
<!--zh-->
## 子公式闭包

现在取公式处的数据为它的键。固定常元的类型 `K`{.Agda}，以及把常元解释为可构造集合的 `f`{.Agda}，证明为 `h`{.Agda}。元数为 `n`{.Agda} 的公式 `φ`{.Agda} 的键，是 `n`{.Agda} 的数码与 `φ`{.Agda} 的码所成的对。键中含有元数，是因为仅凭码并不能确定元数；量词体的键则取下一个元数。
<!--ja-->
## 部分式の閉包

ここでは、論理式でのデータをその鍵とする。定数の型 `K`{.Agda} と、定数を構成可能な集合として解釈する `f`{.Agda} を固定し、その証明を `h`{.Agda} とする。アリティ `n`{.Agda} の論理式 `φ`{.Agda} の鍵は、`n`{.Agda} の数項と `φ`{.Agda} の符号の対である。符号だけではアリティが定まらないので、アリティは鍵に含まれる。量化子の本体の鍵は次のアリティをとる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`key`{.Agda}) The key `key φ`{.Agda} of a formula `φ`{.Agda} of arity `n`{.Agda} is the pair `pr (# n) VCode.⌜ mapFo f φ ⌝`{.Agda}.
<!--zh-->
**定义** (`key`{.Agda}) 元数为 `n`{.Agda} 的公式 `φ`{.Agda} 的键 `key φ`{.Agda} 是对 `pr (# n) VCode.⌜ mapFo f φ ⌝`{.Agda}。
<!--ja-->
**定義** (`key`{.Agda}) アリティ `n`{.Agda} の論理式 `φ`{.Agda} の鍵 `key φ`{.Agda} は、対 `pr (# n) VCode.⌜ mapFo f φ ⌝`{.Agda} である。
<!--/-->

```agda
  key : ∀ {n} → Formula K n → V♯
  key {n} φ = pr (# n) VCode.⌜ mapFo f φ ⌝
```

<!--en-->
**Lemma** (`keyL`{.Agda}) Every key is constructible, by `prL`{.Agda} applied to the numeral of the arity and to `codeL`{.Agda}.
<!--zh-->
**引理** (`keyL`{.Agda}) 每个键都是可构造的，由 `prL`{.Agda} 作用于元数的数码和 `codeL`{.Agda} 得到。
<!--ja-->
**補題** (`keyL`{.Agda}) すべての鍵は構成可能である。アリティの数項と `codeL`{.Agda} に `prL`{.Agda} を適用すればよい。
<!--/-->

```agda
  keyL : ∀ {n} (φ : Formula K n) → ⟨ isL (key φ) ⟩
  keyL φ = prL (numL _) (codeL f h φ)
```

<!--en-->
Pairing the key with its proof of constructibility gives an assignment of an element of `S`{.Agda} to every formula, which is what `tree`{.Agda} takes.
<!--zh-->
把键与它可构造的证明配成对，就得到对每条公式指派 `S`{.Agda} 的一个元素的指派，这正是 `tree`{.Agda} 所需要的。
<!--ja-->
鍵とその構成可能性の証明を組にすると、各論理式に `S`{.Agda} の要素を割り当てる割り当てが得られ、これが `tree`{.Agda} の引数である。
<!--/-->

```agda
  private
    keyS : ∀ {m} → Formula K m → S
    keyS φ = key φ , keyL φ
```

<!--en-->
**Definition** (`closure`{.Agda}) The closure `closure φ`{.Agda} of a formula is the underlying set of the tree of `φ`{.Agda} for the assignment of keys. It contains the key of `φ`{.Agda} and the keys of all its subformulas.
<!--zh-->
**定义** (`closure`{.Agda}) 公式的闭包 `closure φ`{.Agda} 是以键为指派时 `φ`{.Agda} 的树的[底层]{.gloss}集合。它包含 `φ`{.Agda} 的键以及它所有子公式的键。
<!--ja-->
**定義** (`closure`{.Agda}) 論理式の閉包 `closure φ`{.Agda} は、鍵を割り当てとしたときの `φ`{.Agda} の木の基礎の集合である。これは `φ`{.Agda} の鍵とそのすべての部分式の鍵を含む。
<!--/-->

```agda
  closure : ∀ {n} → Formula K n → V♯
  closure φ = (tree keyS φ) .fst
```

<!--en-->
**Lemma** (`closureL`{.Agda}) The closure is constructible. The tree is an element of `S`{.Agda}, so its second component is the proof, and nothing is proved again.
<!--zh-->
**引理** (`closureL`{.Agda}) 闭包是可构造的。树是 `S`{.Agda} 的元素，它的第二分量就是这个证明，无需再证一遍。
<!--ja-->
**補題** (`closureL`{.Agda}) 閉包は構成可能である。木は `S`{.Agda} の要素なので、その第二成分が証明であり、改めて証明することはない。
<!--/-->

```agda
  closureL : ∀ {n} (φ : Formula K n) → ⟨ isL (closure φ) ⟩
  closureL φ = (tree keyS φ) .snd
```

<!--en-->
For the keys the inversion of the tree has a simple form: `Inv φ x`{.Agda} says that `x`{.Agda} is the key of some formula whose closure lies inside the closure of `φ`{.Agda}.

**Definition** (`Inv`{.Agda}) The statement `Inv φ x`{.Agda} is `Of`{.Agda} for the assignment of keys, used for both `f`{.Agda} and `g`{.Agda}.
<!--zh-->
对于键，树的反演有简单的形式：`Inv φ x`{.Agda} 说 `x`{.Agda} 是某条公式的键，该公式的闭包落在 `φ`{.Agda} 的闭包之内。

**定义** (`Inv`{.Agda}) 命题 `Inv φ x`{.Agda} 是以键的指派同时作 `f`{.Agda} 与 `g`{.Agda} 的 `Of`{.Agda}。
<!--ja-->
鍵については、木の反転は単純な形になる。`Inv φ x`{.Agda} は、`x`{.Agda} がある論理式の鍵であり、その論理式の閉包が `φ`{.Agda} の閉包に含まれることを述べる。

**定義** (`Inv`{.Agda}) `Inv φ x`{.Agda} は、鍵の割り当てを `f`{.Agda} と `g`{.Agda} の両方に用いた `Of`{.Agda} である。
<!--/-->

```agda
  Inv : ∀ {n} → Formula K n → V♯ → Type (ℓ-suc ℓ)
  Inv φ x = Of keyS keyS φ x
```

<!--en-->
**Theorem** (`closure-inv`{.Agda}) Every member of the closure of `φ`{.Agda} satisfies `Inv φ`{.Agda}: it is the key of a formula whose own closure lies inside the closure of `φ`{.Agda}. This is `tree-inv`{.Agda} for the assignment of keys.
<!--zh-->
**定理** (`closure-inv`{.Agda}) `φ`{.Agda} 的闭包的每个元素都满足 `Inv φ`{.Agda}：它是某条公式的键，该公式自己的闭包落在 `φ`{.Agda} 的闭包之内。这是键的指派下的 `tree-inv`{.Agda}。
<!--ja-->
**定理** (`closure-inv`{.Agda}) `φ`{.Agda} の閉包のすべての要素は `Inv φ`{.Agda} を満たす。すなわち、それは、自身の閉包が `φ`{.Agda} の閉包に含まれる論理式の鍵である。これは鍵の割り当てについての `tree-inv`{.Agda} である。
<!--/-->

```agda
  closure-inv : ∀ {n} (φ : Formula K n) (x : V♯)
              → x ∈ᵗ closure φ → Inv φ x
  closure-inv φ x hx = tree-inv keyS keyS φ x hx
```

<!--en-->
**Lemma** (`key∈closure`{.Agda}) The key of `φ`{.Agda} belongs to the closure of `φ`{.Agda}. This is `Parts.self`{.Agda} for the assignment of keys.
<!--zh-->
**引理** (`key∈closure`{.Agda}) `φ`{.Agda} 的键属于 `φ`{.Agda} 的闭包。这是键的指派下的 `Parts.self`{.Agda}。
<!--ja-->
**補題** (`key∈closure`{.Agda}) `φ`{.Agda} の鍵は `φ`{.Agda} の閉包に属する。これは鍵の割り当てについての `Parts.self`{.Agda} である。
<!--/-->

```agda
  key∈closure : ∀ {n} (φ : Formula K n) → key φ ∈ᵗ closure φ
  key∈closure φ = Parts.self keyS φ
```

<!--en-->
## What a key demands of a set

A set of keys is closed under subformulas when it contains, with each key, the keys of the immediate subformulas that the constructor of that key requires. We need to know exactly what a key demands. Take a key of the form `pr ar (pr (# k) p)`{.Agda}, with arity `ar`{.Agda}, tag `k`{.Agda} and payload `p`{.Agda}, and fix a set `C`{.Agda}. The tag `k`{.Agda} determines which keys `C`{.Agda} must also contain, and the type `Concl k ar p`{.Agda} below states it. The theorem `byTag`{.Agda} proves that `C`{.Agda} meets this demand whenever the key is that of a formula whose closure lies inside `C`{.Agda}.
<!--zh-->
## 键对集合的要求

键集对子公式封闭，是指它在含有每个键的同时，也含有该键的构造子所要求的直接子公式的键。我们需要确切知道一个键提出了什么要求。取形如 `pr ar (pr (# k) p)`{.Agda} 的键，其元数为 `ar`{.Agda}，标签为 `k`{.Agda}，载荷为 `p`{.Agda}，并固定集合 `C`{.Agda}。标签 `k`{.Agda} 决定 `C`{.Agda} 还必须含有哪些键，下面的类型 `Concl k ar p`{.Agda} 把它写出来。只要键是一条闭包落在 `C`{.Agda} 之内的公式的键，定理 `byTag`{.Agda} 就证明 `C`{.Agda} 满足这一要求。
<!--ja-->
## 鍵が集合に課す要求

鍵の集合が部分式について閉じているとは、各鍵とともに、その鍵の構成子が要求する直接の部分式の鍵も含むことである。鍵が何を要求するかを正確に知る必要がある。アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `p`{.Agda} をもつ `pr ar (pr (# k) p)`{.Agda} の形の鍵を取り、集合 `C`{.Agda} を固定する。タグ `k`{.Agda} が、`C`{.Agda} がさらに含まなければならない鍵を決め、下の型 `Concl k ar p`{.Agda} がそれを述べる。鍵が、閉包が `C`{.Agda} に含まれる論理式の鍵であるとき、定理 `byTag`{.Agda} は `C`{.Agda} がこの要求を満たすことを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (C : V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`BothSame`{.Agda} `SecondSucc`{.Agda}) These are the two shapes of demand a payload `p`{.Agda} can make.

- `BothSame`{.Agda} Whenever `p`{.Agda} is a pair `pr u v`{.Agda}, both keys `pr ar u`{.Agda} and `pr ar v`{.Agda} lie in `C`{.Agda}.
- `SecondSucc`{.Agda} Whenever `p`{.Agda} is a pair `pr u v`{.Agda}, the key `pr (sucV ar) v`{.Agda} lies in `C`{.Agda}.
<!--zh-->
**构造** (`BothSame`{.Agda} `SecondSucc`{.Agda}) 载荷 `p`{.Agda} 可以提出的要求有两种形状。

- `BothSame`{.Agda} 只要 `p`{.Agda} 是对 `pr u v`{.Agda}，两个键 `pr ar u`{.Agda} 与 `pr ar v`{.Agda} 都在 `C`{.Agda} 中。
- `SecondSucc`{.Agda} 只要 `p`{.Agda} 是对 `pr u v`{.Agda}，键 `pr (sucV ar) v`{.Agda} 就在 `C`{.Agda} 中。
<!--ja-->
**構成** (`BothSame`{.Agda} `SecondSucc`{.Agda}) ペイロード `p`{.Agda} が課しうる要求には二つの形がある。

- `BothSame`{.Agda} `p`{.Agda} が対 `pr u v`{.Agda} であるときはいつでも、二つの鍵 `pr ar u`{.Agda} と `pr ar v`{.Agda} がともに `C`{.Agda} に属する。
- `SecondSucc`{.Agda} `p`{.Agda} が対 `pr u v`{.Agda} であるときはいつでも、鍵 `pr (sucV ar) v`{.Agda} が `C`{.Agda} に属する。
<!--/-->

```agda
    BothSame : V♯ → V♯ → Type (ℓ-suc ℓ)
    BothSame ar p = (u v : V♯) → p ≡ pr u v
                  → pr ar u ∈ᵗ C × pr ar v ∈ᵗ C

    SecondSucc : V♯ → V♯ → Type (ℓ-suc ℓ)
    SecondSucc ar p = (u v : V♯) → p ≡ pr u v → pr (sucV ar) v ∈ᵗ C
```

<!--en-->
**Definition** (`Concl`{.Agda}) The demand `Concl k ar p`{.Agda} is defined by the tag. The binary connectives, with tags 2, 3 and 4, demand `BothSame`{.Agda}.
<!--zh-->
**定义** (`Concl`{.Agda}) 要求 `Concl k ar p`{.Agda} 由标签定义。二元联结词，即标签 2、3、4，要求 `BothSame`{.Agda}。
<!--ja-->
**定義** (`Concl`{.Agda}) 要求 `Concl k ar p`{.Agda} はタグによって定義される。二項結合子、すなわちタグ 2、3、4 は `BothSame`{.Agda} を要求する。
<!--/-->

```agda
    Concl : ℕ → V♯ → V♯ → Type (ℓ-suc ℓ)
    Concl 2  ar p = BothSame ar p
    Concl 3  ar p = BothSame ar p
    Concl 4  ar p = BothSame ar p
```

<!--en-->
The quantifiers, with tags 6 and 7, demand the key `pr (sucV ar) p`{.Agda} of the body. The bounded quantifiers, with tags 8 and 9, demand `SecondSucc`{.Agda}. Every other tag demands nothing, and among the tags of formulas these are the atomic formulas and falsity.
<!--zh-->
量词，即标签 6 与 7，要求量词体的键 `pr (sucV ar) p`{.Agda}。有界量词，即标签 8 与 9，要求 `SecondSucc`{.Agda}。其余的标签不提出任何要求；在公式的标签中，它们是原子公式与假。
<!--ja-->
量化子、すなわちタグ 6 と 7 は、本体の鍵 `pr (sucV ar) p`{.Agda} を要求する。有界量化子、すなわちタグ 8 と 9 は `SecondSucc`{.Agda} を要求する。それ以外のタグは何も要求せず、論理式のタグの中ではそれらは原子論理式と矛盾である。
<!--/-->

```agda
    Concl 6 ar p = pr (sucV ar) p ∈ᵗ C
    Concl 7 ar p = pr (sucV ar) p ∈ᵗ C
    Concl 8 ar p = SecondSucc ar p
    Concl 9 ar p = SecondSucc ar p
    Concl _  _  _ = ⊤*
```

<!--en-->
The proof of `byTag`{.Agda} uses a few helpers, kept in a private block. A formula `φ`{.Agda} is below `C`{.Agda} when its closure lies inside `C`{.Agda}.
<!--zh-->
`byTag`{.Agda} 的证明用到几个辅助引理，放在私有块中。公式 `φ`{.Agda} 在 `C`{.Agda} 之下，是指它的闭包落在 `C`{.Agda} 之内。
<!--ja-->
`byTag`{.Agda} の証明は、非公開ブロックに置いた補助補題をいくつか用いる。論理式 `φ`{.Agda} が `C`{.Agda} の下にあるとは、その閉包が `C`{.Agda} に含まれることである。
<!--/-->

```agda
    private
      Below : ∀ {n} → Formula K n → Type (ℓ-suc ℓ)
      Below φ = (z : V♯) → z ∈ᵗ closure φ → z ∈ᵗ C
```

<!--en-->
**Lemma** (`inC`{.Agda}) If the key of a subformula `a`{.Agda} lies in the closure of `φ`{.Agda}, and `φ`{.Agda} is below `C`{.Agda}, then every set `w`{.Agda} equal to that key lies in `C`{.Agda}. The equation lets the demand be stated for any representative of the key.
<!--zh-->
**引理** (`inC`{.Agda}) 若子公式 `a`{.Agda} 的键在 `φ`{.Agda} 的闭包中，且 `φ`{.Agda} 在 `C`{.Agda} 之下，则每个等于该键的集合 `w`{.Agda} 都在 `C`{.Agda} 中。这个等式使要求可以针对键的任何代表来陈述。
<!--ja-->
**補題** (`inC`{.Agda}) 部分式 `a`{.Agda} の鍵が `φ`{.Agda} の閉包に属し、`φ`{.Agda} が `C`{.Agda} の下にあるなら、その鍵に等しい任意の集合 `w`{.Agda} は `C`{.Agda} に属する。この等式により、要求を鍵の任意の代表について述べられる。
<!--/-->

```agda
      inC : ∀ {n m} (φ : Formula K n) (a : Formula K m)
          → Below φ → key a ∈ᵗ closure φ → {w : V♯} → key a ≡ w → w ∈ᵗ C
      inC φ a below mem q = subst (_∈ᵗ C) q (below (key a) mem)
```

<!--en-->
**Lemma** (`atTag`{.Agda}) Suppose the key `pr (# m) (VCode.mkTag j q)`{.Agda} of a formula with tag `j`{.Agda} and payload `q`{.Agda} equals the key `pr ar (pr (# k) p)`{.Agda}. Then `j`{.Agda} equals `k`{.Agda}, `# m`{.Agda} equals `ar`{.Agda}, and `q`{.Agda} equals `p`{.Agda}.
<!--zh-->
**引理** (`atTag`{.Agda}) 设标签为 `j`{.Agda}、载荷为 `q`{.Agda} 的公式的键 `pr (# m) (VCode.mkTag j q)`{.Agda} 等于键 `pr ar (pr (# k) p)`{.Agda}。那么 `j`{.Agda} 等于 `k`{.Agda}，`# m`{.Agda} 等于 `ar`{.Agda}，`q`{.Agda} 等于 `p`{.Agda}。
<!--ja-->
**補題** (`atTag`{.Agda}) タグ `j`{.Agda}、ペイロード `q`{.Agda} をもつ論理式の鍵 `pr (# m) (VCode.mkTag j q)`{.Agda} が鍵 `pr ar (pr (# k) p)`{.Agda} に等しいとする。このとき `j`{.Agda} は `k`{.Agda} に、`# m`{.Agda} は `ar`{.Agda} に、`q`{.Agda} は `p`{.Agda} に等しい。
<!--/-->

```agda
      atTag : ∀ {m k : ℕ} {ar p : V♯} (j : ℕ) (q : V♯)
            → pr (# m) (VCode.mkTag j q) ≡ pr ar (pr (# k) p)
            → (j ≡ k) × ((# m ≡ ar) × (q ≡ p))
```

<!--en-->
**Proof** The injectivity `pr-inj`{.Agda} of the pair separates the arity from the tagged payload, and the injectivity `VCode.mkTag-inj`{.Agda} of tagging separates the tag from the payload.
<!--zh-->
**证明** 对的单射性 `pr-inj`{.Agda} 把元数与带标签的载荷分开，加标签的单射性 `VCode.mkTag-inj`{.Agda} 再把标签与载荷分开。
<!--ja-->
**証明** 対の単射性 `pr-inj`{.Agda} がアリティとタグ付きペイロードを分け、タグ付けの単射性 `VCode.mkTag-inj`{.Agda} がタグとペイロードを分ける。
<!--/-->

```agda
      atTag j q e = VCode.mkTag-inj (pr-inj e .snd) .fst
                  , (pr-inj e .fst , VCode.mkTag-inj (pr-inj e .snd) .snd)
```

<!--en-->
**Lemma** (`bothOf`{.Agda}) Let `a`{.Agda} and `b`{.Agda} be the operands of `φ'`{.Agda}, of arity `m'`{.Agda}, with `φ'`{.Agda} below `C`{.Agda}, and suppose both operand keys lie in the closure of `φ'`{.Agda}. If the arity is `ar`{.Agda} and the payload is `p`{.Agda}, the pair of the two operand codes, then `BothSame ar p`{.Agda} holds.
<!--zh-->
**引理** (`bothOf`{.Agda}) 设 `a`{.Agda} 与 `b`{.Agda} 是 `φ'`{.Agda} 的运算对象，元数为 `m'`{.Agda}，`φ'`{.Agda} 在 `C`{.Agda} 之下，并设两个运算对象的键都在 `φ'`{.Agda} 的闭包中。若元数是 `ar`{.Agda}，载荷 `p`{.Agda} 是两个运算对象的码之对，则 `BothSame ar p`{.Agda} 成立。
<!--ja-->
**補題** (`bothOf`{.Agda}) `a`{.Agda} と `b`{.Agda} を `φ'`{.Agda} のオペランドでアリティ `m'`{.Agda} のものとし、`φ'`{.Agda} は `C`{.Agda} の下にあり、両方のオペランドの鍵が `φ'`{.Agda} の閉包に属するとする。アリティが `ar`{.Agda} で、ペイロード `p`{.Agda} が二つのオペランドの符号の対であれば、`BothSame ar p`{.Agda} が成り立つ。
<!--/-->

```agda
      bothOf : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
             → Below φ' → key a ∈ᵗ closure φ' → key b ∈ᵗ closure φ'
             → (ar p : V♯) → # m' ≡ ar
             → pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝ ≡ p
             → BothSame ar p
```

<!--en-->
**Proof** For `p ≡ pr u v`{.Agda} the injectivity of the pair gives the codes of `a`{.Agda} and `b`{.Agda} as `u`{.Agda} and `v`{.Agda}. So `pr ar u`{.Agda} and `pr ar v`{.Agda} equal the keys of `a`{.Agda} and `b`{.Agda}, and `inC`{.Agda} puts them in `C`{.Agda}.
<!--zh-->
**证明** 对 `p ≡ pr u v`{.Agda}，对的单射性给出 `a`{.Agda} 与 `b`{.Agda} 的码就是 `u`{.Agda} 与 `v`{.Agda}。于是 `pr ar u`{.Agda} 与 `pr ar v`{.Agda} 等于 `a`{.Agda} 与 `b`{.Agda} 的键，`inC`{.Agda} 把它们放进 `C`{.Agda}。
<!--ja-->
**証明** `p ≡ pr u v`{.Agda} とすると、対の単射性により `a`{.Agda} と `b`{.Agda} の符号が `u`{.Agda} と `v`{.Agda} である。したがって `pr ar u`{.Agda} と `pr ar v`{.Agda} は `a`{.Agda} と `b`{.Agda} の鍵に等しく、`inC`{.Agda} がそれらを `C`{.Agda} に入れる。
<!--/-->

```agda
      bothOf φ' a b below ma mb ar p qa qp u v qu =
          inC φ' a below ma (cong₂ pr qa (pr-inj (qp ∙ qu) .fst))
        , inC φ' b below mb (cong₂ pr qa (pr-inj (qp ∙ qu) .snd))
```

<!--en-->
**Lemma** (`upOf`{.Agda}) Let `a`{.Agda} be the body of `φ'`{.Agda}, which has one more variable than `φ'`{.Agda}, with `φ'`{.Agda} below `C`{.Agda}, and suppose the key of `a`{.Agda} lies in the closure of `φ'`{.Agda}. If the arity of `φ'`{.Agda} is `ar`{.Agda} and the payload `p`{.Agda} is the code of the body, then the key `pr (sucV ar) p`{.Agda} lies in `C`{.Agda}.
<!--zh-->
**引理** (`upOf`{.Agda}) 设 `a`{.Agda} 是 `φ'`{.Agda} 的量词体，比 `φ'`{.Agda} 多一个变元，`φ'`{.Agda} 在 `C`{.Agda} 之下，并设 `a`{.Agda} 的键在 `φ'`{.Agda} 的闭包中。若 `φ'`{.Agda} 的元数是 `ar`{.Agda}，载荷 `p`{.Agda} 是量词体的码，则键 `pr (sucV ar) p`{.Agda} 在 `C`{.Agda} 中。
<!--ja-->
**補題** (`upOf`{.Agda}) `a`{.Agda} を `φ'`{.Agda} の本体とする。本体は `φ'`{.Agda} より変数が一つ多い。`φ'`{.Agda} は `C`{.Agda} の下にあり、`a`{.Agda} の鍵が `φ'`{.Agda} の閉包に属するとする。`φ'`{.Agda} のアリティが `ar`{.Agda} で、ペイロード `p`{.Agda} が本体の符号であれば、鍵 `pr (sucV ar) p`{.Agda} は `C`{.Agda} に属する。
<!--/-->

```agda
      upOf : ∀ {n m'} (φ' : Formula K n) (a : Formula K (suc m'))
           → Below φ' → key a ∈ᵗ closure φ'
           → (ar p : V♯) → # m' ≡ ar → VCode.⌜ mapFo f a ⌝ ≡ p
           → pr (sucV ar) p ∈ᵗ C
```

<!--en-->
**Proof** The arity of the body is the successor of the arity of `φ'`{.Agda}, so the key of `a`{.Agda} is `pr (sucV ar) p`{.Agda} after rewriting by the two equations, and `inC`{.Agda} applies.
<!--zh-->
**证明** 量词体的元数是 `φ'`{.Agda} 的元数的后继，所以按两个等式改写后，`a`{.Agda} 的键就是 `pr (sucV ar) p`{.Agda}，`inC`{.Agda} 适用。
<!--ja-->
**証明** 本体のアリティは `φ'`{.Agda} のアリティの後者なので、二つの等式で書き換えると `a`{.Agda} の鍵は `pr (sucV ar) p`{.Agda} になり、`inC`{.Agda} が適用できる。
<!--/-->

```agda
      upOf φ' a below ma ar p qa qp =
        inC φ' a below ma (cong₂ pr (cong sucV qa) qp)
```

<!--en-->
**Lemma** (`sndUpOf`{.Agda}) The bounded quantifiers are as in `upOf`{.Agda}, except that the payload `p`{.Agda} is the pair of the code of the bounding term `t`{.Agda} and the code of the body `a`{.Agda}. Then `SecondSucc ar p`{.Agda} holds.
<!--zh-->
**引理** (`sndUpOf`{.Agda}) 有界量词与 `upOf`{.Agda} 相同，只是载荷 `p`{.Agda} 是界项 `t`{.Agda} 的码与量词体 `a`{.Agda} 的码之对。那么 `SecondSucc ar p`{.Agda} 成立。
<!--ja-->
**補題** (`sndUpOf`{.Agda}) 有界量化子は `upOf`{.Agda} と同じだが、ペイロード `p`{.Agda} が上界の項 `t`{.Agda} の符号と本体 `a`{.Agda} の符号の対である。このとき `SecondSucc ar p`{.Agda} が成り立つ。
<!--/-->

```agda
      sndUpOf : ∀ {n m'} (φ' : Formula K n) (t : Term K m')
                (a : Formula K (suc m'))
              → Below φ' → key a ∈ᵗ closure φ'
```

<!--en-->
The remaining hypotheses describe the key of the quantified formula: its arity `ar`{.Agda} is the numeral of `m'`{.Agda}, and its payload `p`{.Agda} pairs the code of `t`{.Agda} with the code of `a`{.Agda}.
<!--zh-->
其余的假设描述量化公式的键：它的元数 `ar`{.Agda} 是 `m'`{.Agda} 的数码，它的载荷 `p`{.Agda} 把 `t`{.Agda} 的码与 `a`{.Agda} 的码配成对。
<!--ja-->
残りの仮定は量化された論理式の鍵を記述する。そのアリティ `ar`{.Agda} は `m'`{.Agda} の数項であり、ペイロード `p`{.Agda} は `t`{.Agda} の符号と `a`{.Agda} の符号を対にする。
<!--/-->

```agda
              → (ar p : V♯) → # m' ≡ ar
              → pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝ ≡ p
              → SecondSucc ar p
```

<!--en-->
**Proof** If `p ≡ pr u v`{.Agda}, the injectivity of the pair identifies the second component `v`{.Agda} with the code of the body. The key `pr (sucV ar) v`{.Agda} is then the key of `a`{.Agda}, and `inC`{.Agda} applies.
<!--zh-->
**证明** 若 `p ≡ pr u v`{.Agda}，对的单射性把第二分量 `v`{.Agda} 等同于量词体的码。于是键 `pr (sucV ar) v`{.Agda} 就是 `a`{.Agda} 的键，`inC`{.Agda} 适用。
<!--ja-->
**証明** `p ≡ pr u v`{.Agda} とすると、対の単射性により第二成分 `v`{.Agda} が本体の符号と同一視される。すると鍵 `pr (sucV ar) v`{.Agda} は `a`{.Agda} の鍵であり、`inC`{.Agda} が適用できる。
<!--/-->

```agda
      sndUpOf φ' t a below ma ar p qa qp u v qu =
        inC φ' a below ma (cong₂ pr (cong sucV qa) (pr-inj (qp ∙ qu) .snd))
```

<!--en-->
The three remaining helpers say that the operand keys lie in the closure of the whole formula, which is `Parts`{.Agda} for the assignment of keys, with the key of each operand belonging to its own closure by `key∈closure`{.Agda}. The first covers the left operand.
<!--zh-->
其余三个辅助引理说明运算对象的键在整条公式的闭包中，这是键的指派下的 `Parts`{.Agda}，而每个运算对象的键由 `key∈closure`{.Agda} 属于它自己的闭包。第一个处理左运算对象。
<!--ja-->
残る三つの補助補題は、各オペランドの鍵が全体の論理式の閉包に属することを述べる。これは鍵の割り当てについての `Parts`{.Agda} であり、各オペランドの鍵は `key∈closure`{.Agda} によって自身の閉包に属する。最初は左のオペランドを扱う。
<!--/-->

```agda
      left : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
           → key a ∈ᵗ (cupʟ (sglʟ (keyS φ'))
                              (cupʟ (tree keyS a) (tree keyS b))) .fst
      left φ' a b = Parts.left keyS φ' a b (key a) (key∈closure a)
```

<!--en-->
The second covers the right operand of a binary formula.
<!--zh-->
第二个处理二元公式的右运算对象。
<!--ja-->
二つ目は二項の論理式の右のオペランドを扱う。
<!--/-->

```agda
      right : ∀ {n m'} (φ' : Formula K n) (a b : Formula K m')
            → key b ∈ᵗ (cupʟ (sglʟ (keyS φ'))
                               (cupʟ (tree keyS a) (tree keyS b))) .fst
      right φ' a b = Parts.right keyS φ' a b (key b) (key∈closure b)
```

<!--en-->
The third covers the body of a formula with a single immediate subformula.
<!--zh-->
第三个处理只有一个直接子公式的公式的量词体。
<!--ja-->
三つ目は、直接の部分式を一つだけもつ論理式の本体を扱う。
<!--/-->

```agda
      only : ∀ {n m'} (φ' : Formula K n) (a : Formula K m')
           → key a ∈ᵗ (cupʟ (sglʟ (keyS φ')) (tree keyS a)) .fst
      only φ' a = Parts.only keyS φ' a (key a) (key∈closure a)
```

<!--en-->
**Theorem** (`byTag`{.Agda}) Let `φ`{.Agda} be a formula below `C`{.Agda}. If its key has the form `pr ar (pr (# k) p)`{.Agda}, then `C`{.Agda} meets the demand `Concl k ar p`{.Agda}.
<!--zh-->
**定理** (`byTag`{.Agda}) 设公式 `φ`{.Agda} 在 `C`{.Agda} 之下。若它的键形如 `pr ar (pr (# k) p)`{.Agda}，则 `C`{.Agda} 满足要求 `Concl k ar p`{.Agda}。
<!--ja-->
**定理** (`byTag`{.Agda}) 論理式 `φ`{.Agda} が `C`{.Agda} の下にあるとする。その鍵が `pr ar (pr (# k) p)`{.Agda} の形なら、`C`{.Agda} は要求 `Concl k ar p`{.Agda} を満たす。
<!--/-->

```agda
    byTag : ∀ {m} (φ : Formula K m) (k : ℕ) (ar p : V♯)
          → Below φ → key φ ≡ pr ar (pr (# k) p) → Concl k ar p
```

<!--en-->
**Proof** By cases on the constructor of `φ`{.Agda}. The constructor fixes its own tag, and `atTag`{.Agda} identifies it with `k`{.Agda}, so `Concl`{.Agda} can be rewritten along the equation `j ≡ k`{.Agda}, after which `Concl j ar p`{.Agda} reduces for the known tag `j`{.Agda}. For a membership and an equality atom nothing is demanded, and the proof is the trivial element of the unit type.
<!--zh-->
**证明** 对 `φ`{.Agda} 的构造子分情形。构造子自己确定了标签，`atTag`{.Agda} 把它与 `k`{.Agda} 等同，于是 `Concl`{.Agda} 可以沿等式 `j ≡ k`{.Agda} 改写，之后 `Concl j ar p`{.Agda} 对已知的标签 `j`{.Agda} 归约。成员关系原子公式和等式原子公式不提出要求，证明是单位类型的平凡元素。
<!--ja-->
**証明** `φ`{.Agda} の構成子に関する場合分けによる。構成子はそれ自身のタグを定め、`atTag`{.Agda} がそれを `k`{.Agda} と同一視するので、`Concl`{.Agda} を等式 `j ≡ k`{.Agda} に沿って書き換えられ、既知のタグ `j`{.Agda} について `Concl j ar p`{.Agda} が簡約される。所属と等式の原子論理式は何も要求せず、証明は単位型の自明な要素である。
<!--/-->

```agda
    byTag (t ∈̇ u) k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 0 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ) eq .fst) tt*
    byTag (t ≐ u) k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 1 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapTm f u ⌝ᵗ) eq .fst) tt*
```

<!--en-->
Falsity has the tag 5 and also demands nothing.
<!--zh-->
假的标签为 5，同样不提出要求。
<!--ja-->
矛盾のタグは 5 で、これも何も要求しない。
<!--/-->

```agda
    byTag ⊥̇ k ar p below eq = subst (λ j → Concl j ar p)
      (atTag 5 (# 0) eq .fst) tt*
```

<!--en-->
For conjunction, with tag 2, the payload is the pair of the two operand codes. The helpers `left`{.Agda} and `right`{.Agda} put the operand keys in the closure of `φ`{.Agda}, and `bothOf`{.Agda} gives `BothSame`{.Agda}.
<!--zh-->
对合取，标签为 2，载荷是两个运算对象的码之对。辅助引理 `left`{.Agda} 与 `right`{.Agda} 把运算对象的键放进 `φ`{.Agda} 的闭包，`bothOf`{.Agda} 给出 `BothSame`{.Agda}。
<!--ja-->
連言ではタグが 2 で、ペイロードは二つのオペランドの符号の対である。補助補題 `left`{.Agda} と `right`{.Agda} がオペランドの鍵を `φ`{.Agda} の閉包に入れ、`bothOf`{.Agda} が `BothSame`{.Agda} を与える。
<!--/-->

```agda
    byTag φ@(a ∧̇ b) k ar p below eq =
      let r = atTag 2 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
```

<!--en-->
Disjunction is the same with the tag 3.
<!--zh-->
析取同理，标签为 3。
<!--ja-->
選言も同じで、タグは 3 である。
<!--/-->

```agda
    byTag φ@(a ∨̇ b) k ar p below eq =
      let r = atTag 3 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
```

<!--en-->
Implication is the same with the tag 4.
<!--zh-->
蕴涵同理，标签为 4。
<!--ja-->
含意も同じで、タグは 4 である。
<!--/-->

```agda
    byTag φ@(a ⇒̇ b) k ar p below eq =
      let r = atTag 4 (pr VCode.⌜ mapFo f a ⌝ VCode.⌜ mapFo f b ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (bothOf φ a b below (left φ a b) (right φ a b) ar p
          (r .snd .fst) (r .snd .snd))
```

<!--en-->
For the existential quantifier, with tag 6, the payload is the code of the body. The helper `only`{.Agda} puts the key of the body in the closure of `φ`{.Agda}, and `upOf`{.Agda} gives the demand `pr (sucV ar) p`{.Agda}.
<!--zh-->
对存在量词，标签为 6，载荷是量词体的码。辅助引理 `only`{.Agda} 把量词体的键放进 `φ`{.Agda} 的闭包，`upOf`{.Agda} 给出要求 `pr (sucV ar) p`{.Agda}。
<!--ja-->
存在量化子ではタグが 6 で、ペイロードは本体の符号である。補助補題 `only`{.Agda} が本体の鍵を `φ`{.Agda} の閉包に入れ、`upOf`{.Agda} が要求 `pr (sucV ar) p`{.Agda} を与える。
<!--/-->

```agda
    byTag φ@(∃̇ a) k ar p below eq =
      let r = atTag 6 VCode.⌜ mapFo f a ⌝ eq in
      subst (λ j → Concl j ar p) (r .fst)
        (upOf φ a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
```

<!--en-->
The universal quantifier is the same with the tag 7.
<!--zh-->
全称量词同理，标签为 7。
<!--ja-->
全称量化子も同じで、タグは 7 である。
<!--/-->

```agda
    byTag φ@(∀̇ a) k ar p below eq =
      let r = atTag 7 VCode.⌜ mapFo f a ⌝ eq in
      subst (λ j → Concl j ar p) (r .fst)
        (upOf φ a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
```

<!--en-->
For the bounded universal quantifier, with tag 8, the payload pairs the code of the bounding term with the code of the body. The helper `only`{.Agda} gives the key of the body, and `sndUpOf`{.Agda} gives `SecondSucc`{.Agda}.
<!--zh-->
对有界全称量词，标签为 8，载荷把界项的码与量词体的码配成对。辅助引理 `only`{.Agda} 给出量词体的键，`sndUpOf`{.Agda} 给出 `SecondSucc`{.Agda}。
<!--ja-->
有界全称量化子ではタグが 8 で、ペイロードは上界の項の符号と本体の符号の対である。補助補題 `only`{.Agda} が本体の鍵を与え、`sndUpOf`{.Agda} が `SecondSucc`{.Agda} を与える。
<!--/-->

```agda
    byTag φ@(∀̇∈ t a) k ar p below eq =
      let r = atTag 8 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (sndUpOf φ t a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
```

<!--en-->
The bounded existential quantifier is the same with the tag 9.
<!--zh-->
有界存在量词同理，标签为 9。
<!--ja-->
有界存在量化子も同じで、タグは 9 である。
<!--/-->

```agda
    byTag φ@(∃̇∈ t a) k ar p below eq =
      let r = atTag 9 (pr VCode.⌜ mapTm f t ⌝ᵗ VCode.⌜ mapFo f a ⌝) eq in
      subst (λ j → Concl j ar p) (r .fst)
        (sndUpOf φ t a below (only φ a) ar p (r .snd .fst) (r .snd .snd))
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The lemmas `codeTmL`{.Agda} and `codeL`{.Agda} put the code of every term and formula in the constructible universe, and `envL`{.Agda} does the same for the graph of an environment whose pairs lie in one stage. The recursion `tree`{.Agda} gathers data over the subformulas of a formula into a constructible set, `tree-inv`{.Agda} describes its members as the data of formulas whose trees lie inside it, and `Parts`{.Agda} gives the forward memberships. For the keys this is the closure `closure`{.Agda}, constructible by `closureL`{.Agda}, and `byTag`{.Agda} shows that a set containing the closure of a formula meets the demand that the tag of the formula's key makes. Thus each member of a closure is the key of a subformula whose closure lies inside it, and the keys of the immediate subformulas lie where the tag of a key requires them.
<!--zh-->
## 小结

引理 `codeTmL`{.Agda} 与 `codeL`{.Agda} 把每个项和公式的码放进可构造宇宙，`envL`{.Agda} 对有序对都落在同一[层]{.term-ref #stage}中的环境的图做同样的事。递归 `tree`{.Agda} 把一条公式的所有子公式上的数据汇集成一个可构造集合，`tree-inv`{.Agda} 把它的元素刻画为那些树落在其中的公式的数据，`Parts`{.Agda} 给出正向的成员关系。对于键，这就是闭包 `closure`{.Agda}，它由 `closureL`{.Agda} 可构造；`byTag`{.Agda} 说明包含某条公式的闭包的集合满足该公式的键的标签提出的要求。因此，闭包的每个元素都是某个子公式的键，且该子公式的闭包落在其中，而直接子公式的键都落在键的标签所要求的地方。
<!--ja-->
## まとめ

補題 `codeTmL`{.Agda} と `codeL`{.Agda} はすべての項と論理式の符号を構成可能宇宙に置き、`envL`{.Agda} は対が一つの段階に属する環境のグラフについて同じことを行う。再帰 `tree`{.Agda} は論理式のすべての部分式にわたるデータを構成可能な集合に集め、`tree-inv`{.Agda} はその要素を、木がそれに含まれる論理式のデータとして特徴づけ、`Parts`{.Agda} は順方向の所属を与える。鍵については、これが閉包 `closure`{.Agda} であり、`closureL`{.Agda} によって構成可能である。`byTag`{.Agda} は、論理式の閉包を含む集合が、その論理式の鍵のタグが課す要求を満たすことを示す。したがって、閉包のすべての要素は、閉包がそれに含まれる部分式の鍵であり、直接の部分式の鍵は鍵のタグが要求する場所にある。
<!--/-->
