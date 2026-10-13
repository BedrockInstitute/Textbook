```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recognizing well-formed constructor keys
<!--zh-->
# 良构构造子键的识别
<!--ja-->
# 整形式な構成子鍵の認識
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter defines `shapedAt`{.Agda}, a bounded formula saying that every member of a set is a well-formed key, an arity paired with one of the ten constructor tags and the data that the tag calls for. It proves in both directions that satisfying `shapedAt`{.Agda} is equivalent to an explicit description of each member, recovers and constructs term codes, combines shapedness with closedness so that each member peels into its immediate parts, and shows that the subformula closure of a formula is well shaped. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章定义 `shapedAt`{.Agda}，这是一条有界公式，说一个集合的每个成员都是良构的键，即元数与十种构造子标签之一以及该标签所需数据配成的对。本章对两个方向证明：满足 `shapedAt`{.Agda} 等价于对每个成员的显式刻画；本章还恢复并构造项的码，把良构性与封闭性结合起来，使每个成员可以剥离出它的直接部分，并证明一条公式的子公式闭包是良构的。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は有界な論理式 `shapedAt`{.Agda} を定義する。これは、集合のすべての要素が整形式の鍵、すなわちアリティと十個の構成子のタグの一つ、およびそのタグが求めるデータとの対であることを述べる。`shapedAt`{.Agda} を満たすことが各要素の明示的な記述と同値であることを両方向に証明し、項の符号を復元し構成し、整形式性と閉性を結びつけて各要素をその直接の部分に剥がせるようにし、論理式の部分式の閉包が整形式であることを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.CodeShape {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊤̇; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; #mono; module VCode )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; _⊨̃_ )
open import L.Coding.Expressions {ℓ} Ω♯r using ( tagAtL; tagAtL-adequate; arityTagAtL; arityTagAtL-adequate; arityTagPairAtL; arityTagPairAtL-adequate; nn )
open import L.Coding.Closure {ℓ} Ω♯r
  using ( closedAt; closedAt-out; binShapeAt; unShapeAt; bothSameAt; oneSuccAt; succSndAt; binSameClosed-out; unSuccClosed-out; binSuccClosed-out )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( key; codeL; codeTmL; closure-inv )
open import L.Coding.SubformulaClosure {ℓ} Ω♯r using ( clo )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL; numeralL-fst )
open import V.Ordinal {ℓ} Ω♯r using ( ∈#-elim )
```

<!--en-->
## Keys and their ten shapes

A formula is coded as a tagged pair, and its key pairs its arity with its code. A key therefore has the form `pr N (pr (# k) p)`{.Agda}. Here `N`{.Agda} is the numeral of the arity, `# k`{.Agda} is the numeral of the tag `k`{.Agda} that names the outermost constructor, and `p`{.Agda} is a payload holding the codes of the immediate parts. The ten tags and their payloads are as follows.

| Tag | Constructor | Payload |
| --- | --- | --- |
| 0 | `_∈̇_`{.Agda} | two term codes |
| 1 | `_≐_`{.Agda} | two term codes |
| 2 | `_∧̇_`{.Agda} | two formula codes |
| 3 | `_∨̇_`{.Agda} | two formula codes |
| 4 | `_⇒̇_`{.Agda} | two formula codes |
| 5 | `⊥̇`{.Agda} | the numeral zero |
| 6 | `∃̇_`{.Agda} | one formula code |
| 7 | `∀̇_`{.Agda} | one formula code |
| 8 | `∀̇∈`{.Agda} | a term code and a formula code |
| 9 | `∃̇∈`{.Agda} | a term code and a formula code |
: The ten constructor tags and what each payload holds

A recursion over codes runs on a set of keys, and it constrains nothing unless the set has two properties. The closure predicate `closedAt`{.Agda} asks that the keys of the immediate subformulas lie in the set. The predicate defined here asks that every member be a key of one of the ten shapes whose term parts really are term codes. It leaves the formula parts to closedness, since those are the only parts a recursion descends into. Both predicates are read in `L`, with membership in the hierarchy written `_∈ᵗ_`{.Agda}.
<!--zh-->
## 键及其十种形状

公式被编码为带标签的对，它的键把元数与码配成对。因此键具有形式 `pr N (pr (# k) p)`{.Agda}。其中 `N`{.Agda} 是元数的数码，`# k`{.Agda} 是标签 `k`{.Agda} 的数码，标签命名最外层的构造子，`p`{.Agda} 是载荷，载荷中放着直接各部分的码。十个标签及其载荷如下。

| 标签 | 构造子 | 载荷 |
| --- | --- | --- |
| 0 | `_∈̇_`{.Agda} | 两个词项码 |
| 1 | `_≐_`{.Agda} | 两个词项码 |
| 2 | `_∧̇_`{.Agda} | 两个公式码 |
| 3 | `_∨̇_`{.Agda} | 两个公式码 |
| 4 | `_⇒̇_`{.Agda} | 两个公式码 |
| 5 | `⊥̇`{.Agda} | 数码零 |
| 6 | `∃̇_`{.Agda} | 一个公式码 |
| 7 | `∀̇_`{.Agda} | 一个公式码 |
| 8 | `∀̇∈`{.Agda} | 一个词项码和一个公式码 |
| 9 | `∃̇∈`{.Agda} | 一个词项码和一个公式码 |
: 十个构造子标签及各自载荷中放的东西

对码的递归在一个键的集合上进行，除非这个集合有两条性质，否则递归什么也约束不了。封闭性谓词 `closedAt`{.Agda} 要求直接子公式的键都在集合中。这里定义的谓词要求每个成员都是十种形状之一的键，并且其中的词项部分确实是词项码。公式部分则留给封闭性，因为递归只会下降到那些部分。两个谓词都在 `L` 中解读，[层级]{.term-ref #hierarchy}中的成员关系写作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 鍵とその十種類の形

論理式はタグ付きの対として符号化され、その鍵はアリティと符号の対である。したがって鍵は `pr N (pr (# k) p)`{.Agda} の形をしている。ここで `N`{.Agda} はアリティの数項、`# k`{.Agda} は最も外側の構成子を名指すタグ `k`{.Agda} の数項、`p`{.Agda} は直接の部分の符号を収めたペイロードである。十個のタグとそのペイロードは次のとおりである。

| タグ | 構成子 | ペイロード |
| --- | --- | --- |
| 0 | `_∈̇_`{.Agda} | 二つの項の符号 |
| 1 | `_≐_`{.Agda} | 二つの項の符号 |
| 2 | `_∧̇_`{.Agda} | 二つの論理式の符号 |
| 3 | `_∨̇_`{.Agda} | 二つの論理式の符号 |
| 4 | `_⇒̇_`{.Agda} | 二つの論理式の符号 |
| 5 | `⊥̇`{.Agda} | 数項の零 |
| 6 | `∃̇_`{.Agda} | 一つの論理式の符号 |
| 7 | `∀̇_`{.Agda} | 一つの論理式の符号 |
| 8 | `∀̇∈`{.Agda} | 一つの項の符号と一つの論理式の符号 |
| 9 | `∃̇∈`{.Agda} | 一つの項の符号と一つの論理式の符号 |
: 十個の構成子のタグと、それぞれのペイロードが収めるもの

符号についての再帰は鍵の集合の上で行われ、その集合が二つの性質をもたなければ何も拘束しない。閉性の述語 `closedAt`{.Agda} は、直接の部分論理式の鍵が集合に属することを求める。ここで定義する述語は、すべての要素が十種類の形のどれかの鍵であり、その項の部分が確かに項の符号であることを求める。論理式の部分は閉性に任せる。再帰が下降するのはそれらの部分だけだからである。どちらの述語も `L` の中で読み、階層の帰属関係を `_∈ᵗ_`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The elements of `L` form the carrier `S`{.Agda} with membership `_∈ˢ_`{.Agda}, and the satisfaction `_⊨̃_`{.Agda} evaluates a formula at an environment of such elements. The sum map and the conversion between natural numbers and positions in `Fin n`{.Agda} come from the Cubical library. They serve the term codes below, where a numeral is read back as an index.
<!--zh-->
`L` 的元素构成载体 `S`{.Agda}，其成员关系为 `_∈ˢ_`{.Agda}，而满足关系 `_⊨̃_`{.Agda} 在由这类元素组成的环境中对公式求值。和的映射，以及自然数与 `Fin n`{.Agda} 中位置之间的转换，取自 Cubical 库。它们服务于下面的词项码，在那里数码被读回为下标。
<!--ja-->
`L` の要素は台 `S`{.Agda} をなし、帰属関係 `_∈ˢ_`{.Agda} をもつ。充足関係 `_⊨̃_`{.Agda} は、そのような要素の環境で論理式を評価する。直和の写像と、自然数と `Fin n`{.Agda} の位置の間の変換は、Cubical ライブラリに由来する。これらは次の項の符号で使われ、そこでは数項が添字として読み戻される。
<!--/-->

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
open import Cubical.Data.FinData.Properties using ( fromℕ'; toFromId'; toℕ<n )

open ZFStructure 𝒮̃ʟ using ( S; _∈ˢ_ )
```

<!--en-->
## The two payload frames

Ten tags, but only two payload frames matter for the quantifier structure. A payload with two components gives a key `pr N (pr (# k) (pr a b))`{.Agda}, and a payload with one component gives a key `pr N (pr (# k) a)`{.Agda}. Which frame a tag uses is fixed by its constructor, and the rest of what the tag demands of its payload is a relation that the frame carries as a parameter. As in the closedness predicate, we write each frame once, with the relation left open, and obtain the ten shapes by instantiation. Both frames live in an environment of `n`{.Agda} positions, which the module below fixes.
<!--zh-->
## 两种载荷框架

标签有十个，但就量词结构而言只有两种载荷框架有区别。含两个分量的载荷给出键 `pr N (pr (# k) (pr a b))`{.Agda}，含一个分量的载荷给出键 `pr N (pr (# k) a)`{.Agda}。一个标签用哪种框架由其构造子决定，标签对载荷的其余要求，则是框架作为参数携带的一个关系。与封闭性谓词一样，我们把每种框架只写一次，让关系保持开放，再经实例化得到十种形状。两种框架都在含 `n`{.Agda} 个位置的环境中，下面的模块固定这个环境。
<!--ja-->
## 二つのペイロードの枠

タグは十個あるが、量化子の構造として区別があるのはペイロードの二つの枠だけである。成分が二つのペイロードは鍵 `pr N (pr (# k) (pr a b))`{.Agda} を与え、成分が一つのペイロードは鍵 `pr N (pr (# k) a)`{.Agda} を与える。どちらの枠を使うかは構成子で決まり、タグがペイロードに課す残りの条件は、枠がパラメータとして運ぶ関係である。閉性の述語と同じく、各枠を関係を開いたまま一度だけ書き、十種類の形を実体化によって得る。どちらの枠も `n`{.Agda} 個の位置をもつ環境の中にあり、次のモジュールがそれを固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`binForm`{.Agda}) The binary frame `binForm k rel`{.Agda} is a formula in the environment `c ∷ γ`{.Agda}, with `c`{.Agda} the key. It says that there exist `N`{.Agda}, `a`{.Agda} and `b`{.Agda}, bound in this order so that `b`{.Agda} is innermost, such that the key is `pr N (pr (# k) (pr a b))`{.Agda} and the relation `rel`{.Agda} holds in the environment `b ∷ a ∷ N ∷ c ∷ γ`{.Agda}. The shape test is the reader `arityTagPairAtL`{.Agda}, applied at the positions of `c`{.Agda}, `N`{.Agda}, `a`{.Agda} and `b`{.Agda}.
<!--zh-->
**构造** (`binForm`{.Agda}) 二元框架 `binForm k rel`{.Agda} 是环境 `c ∷ γ`{.Agda} 中的公式，其中 `c`{.Agda} 是键。它说：存在 `N`{.Agda}、`a`{.Agda} 和 `b`{.Agda}，按这个顺序约束，使 `b`{.Agda} 在最内层，并且键是 `pr N (pr (# k) (pr a b))`{.Agda}，关系 `rel`{.Agda} 在环境 `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} 中成立。形状检验用读式 `arityTagPairAtL`{.Agda}，作用于 `c`{.Agda}、`N`{.Agda}、`a`{.Agda} 和 `b`{.Agda} 的位置。
<!--ja-->
**構成** (`binForm`{.Agda}) 二項の枠 `binForm k rel`{.Agda} は環境 `c ∷ γ`{.Agda} での論理式で、`c`{.Agda} は鍵である。それは、`N`{.Agda}、`a`{.Agda}、`b`{.Agda} をこの順に、`b`{.Agda} が最も内側になるよう束縛したとき、鍵が `pr N (pr (# k) (pr a b))`{.Agda} であり、関係 `rel`{.Agda} が環境 `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} で成り立つようなものが存在する、と述べる。形の検査には読解式 `arityTagPairAtL`{.Agda} を、`c`{.Agda}、`N`{.Agda}、`a`{.Agda}、`b`{.Agda} の位置に適用して用いる。
<!--/-->

```agda
  binForm : ℕ → Formula S (4 + n) → Formula S (suc n)
  binForm k rel = ∃̇ (∃̇ (∃̇ (arityTagPairAtL
    (suc (suc (suc zero))) (suc (suc zero)) k (suc zero) zero ∧̇ rel)))
```

<!--en-->
**Construction** (`unForm`{.Agda}) The unary frame `unForm k rel`{.Agda} is the same demand for a payload with a single component. It binds one position fewer, `N`{.Agda} and then `a`{.Agda}, so the relation lives in the environment `a ∷ N ∷ c ∷ γ`{.Agda}, and the shape test is `arityTagAtL`{.Agda}.
<!--zh-->
**构造** (`unForm`{.Agda}) 一元框架 `unForm k rel`{.Agda} 是对含单个分量的载荷提出的同样要求。它少约束一个位置，先约束 `N`{.Agda}，再约束 `a`{.Agda}，所以关系处于环境 `a ∷ N ∷ c ∷ γ`{.Agda} 中，形状检验是 `arityTagAtL`{.Agda}。
<!--ja-->
**構成** (`unForm`{.Agda}) 一項の枠 `unForm k rel`{.Agda} は、成分が一つのペイロードに対する同じ要求である。束縛する位置は一つ少なく、`N`{.Agda} の次に `a`{.Agda} を束縛するので、関係は環境 `a ∷ N ∷ c ∷ γ`{.Agda} にあり、形の検査は `arityTagAtL`{.Agda} である。
<!--/-->

```agda
  unForm : ℕ → Formula S (3 + n) → Formula S (suc n)
  unForm k rel = ∃̇ (∃̇ (arityTagAtL (suc (suc zero)) (suc zero) k zero ∧̇ rel))
```

</div>
</details>

<!--en-->
## Term codes

Four of the ten shapes carry a term code in their payload, and one predicate says what that means. A term is a constant or a variable, and neither has a part, so the predicate is not recursive. A term code `t`{.Agda} of arity `N`{.Agda} over a carrier `A`{.Agda}, all three given as positions of the environment, is one of two kinds. A constant has the code `pr (# 0) y`{.Agda} with `y`{.Agda} a member of the carrier at `A`{.Agda}. A variable has the code `pr (# 1) z`{.Agda} with `z`{.Agda} a member of the numeral at `N`{.Agda}, that is, an index below the arity. The two bounds do different work: the first makes the code one over the chosen alphabet of constants, the second makes it one of the stated arity.

**Definition** (`isTmAt`{.Agda}) The formula `isTmAt t N A`{.Agda} says that the entry at `t`{.Agda} is a constant code with its constant in `A`{.Agda}, or a variable code with its index below `N`{.Agda}. The tag test is the reader `tagAtL`{.Agda}.
<!--zh-->
## 词项码

十种形状中有四种的载荷里带着词项码，一个谓词说明这是什么意思。词项是常元或变元，二者都没有部分，所以这个谓词不是递归的。设词项码 `t`{.Agda}、元数 `N`{.Agda} 和载体 `A`{.Agda} 都由环境的位置给出，则 `t`{.Agda} 是两类之一。常元的码是 `pr (# 0) y`{.Agda}，其中 `y`{.Agda} 是位置 `A`{.Agda} 处载体的成员。变元的码是 `pr (# 1) z`{.Agda}，其中 `z`{.Agda} 是位置 `N`{.Agda} 处数码的成员，也就是低于元数的下标。两条界起的作用不同：第一条使这个码成为所选常元字母表上的码，第二条使它具有所述的元数。

**定义** (`isTmAt`{.Agda}) 公式 `isTmAt t N A`{.Agda} 说：位置 `t`{.Agda} 处的项是常元的码且其常元在 `A`{.Agda} 中，或是变元的码且其下标低于 `N`{.Agda}。标签检验用读式 `tagAtL`{.Agda}。
<!--ja-->
## 項の符号

十種類の形のうち四つはペイロードに項の符号を含み、一つの述語がその意味を述べる。項は定数か変数であり、どちらも部分をもたないので、この述語は再帰的ではない。項の符号 `t`{.Agda}、アリティ `N`{.Agda}、台 `A`{.Agda} がいずれも環境の位置で与えられるとき、`t`{.Agda} は二種類のどちらかである。定数の符号は `pr (# 0) y`{.Agda} で、`y`{.Agda} は位置 `A`{.Agda} の台の成員である。変数の符号は `pr (# 1) z`{.Agda} で、`z`{.Agda} は位置 `N`{.Agda} の数項の成員、すなわちアリティより小さい添字である。二つの上界は働きが異なる。第一は符号を選ばれた定数のアルファベット上のものにし、第二はそれを述べられたアリティのものにする。

**定義** (`isTmAt`{.Agda}) 論理式 `isTmAt t N A`{.Agda} は、位置 `t`{.Agda} の要素が、その定数が `A`{.Agda} にある定数の符号であるか、その添字が `N`{.Agda} より小さい変数の符号であることを述べる。タグの検査は読解式 `tagAtL`{.Agda} である。
<!--/-->

```agda
isTmAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
isTmAt t N A = ∃̇ (tagAtL (suc t) 0 zero ∧̇ (var zero ∈̇ var (suc A)))
            ∨̇ ∃̇ (tagAtL (suc t) 1 zero ∧̇ (var zero ∈̇ var (suc N)))
```

<!--en-->
## The ten shapes as one formula

Each tag now takes a frame and a relation. The relations say what closedness does not. An atom has two term codes as parts, and a bounded quantifier has a term code as its first part. Falsity `⊥̇`{.Agda} carries the dummy payload zero. The binary connectives and the unbounded quantifiers need nothing beyond their frame, because their parts are formula codes and the formulas are left to closedness. The module below fixes the position count `n`{.Agda} again.
<!--zh-->
## 十种形状合成一个公式

现在每个标签取一个框架和一个关系。这些关系说明封闭性没有说明的东西。原子的两个部分是词项码，有界量词的第一部分是词项码。`⊥̇`{.Agda} 带着虚设的载荷零。二元联结词与无界量词在框架之外别无要求，因为它们的部分是公式码，而公式留给封闭性。下面的模块再次固定位置数 `n`{.Agda}。
<!--ja-->
## 十種類の形を一つの論理式に

各タグは枠と関係を一つずつ取る。関係は、閉性が述べないことを述べる。原子の二つの部分は項の符号であり、有界量化子の第一の部分は項の符号である。`⊥̇`{.Agda} はダミーのペイロードとして零をもつ。二項の結合子と有界でない量化子は、枠のほかには何も要らない。それらの部分は論理式の符号であり、論理式は閉性に任せるからである。次のモジュールは位置の個数 `n`{.Agda} をもう一度固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`bothTm`{.Agda} `fstTm`{.Agda}) Both relations live in the binary environment `b ∷ a ∷ N ∷ c ∷ γ`{.Agda}, where `N`{.Agda} is the arity entry. The carrier position `A`{.Agda} is shifted past the four bound entries.

- `bothTm`{.Agda} says that `a`{.Agda} and `b`{.Agda} are both term codes of arity `N`{.Agda} over the carrier.
- `fstTm`{.Agda} says that `a`{.Agda} is a term code, with `b`{.Agda} unconstrained.
<!--zh-->
**构造** (`bothTm`{.Agda} `fstTm`{.Agda}) 两个关系都处于二元环境 `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} 中，其中 `N`{.Agda} 是元数项。载体的位置 `A`{.Agda} 要移过四个被约束的项。

- `bothTm`{.Agda} 说 `a`{.Agda} 与 `b`{.Agda} 都是元数为 `N`{.Agda}、载体上的词项码。
- `fstTm`{.Agda} 说 `a`{.Agda} 是词项码，而 `b`{.Agda} 不受约束。
<!--ja-->
**構成** (`bothTm`{.Agda} `fstTm`{.Agda}) 二つの関係はどちらも二項の環境 `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} にあり、`N`{.Agda} はアリティの項目である。台の位置 `A`{.Agda} は四つの束縛された項目の分だけずらされる。

- `bothTm`{.Agda} は、`a`{.Agda} と `b`{.Agda} がどちらもアリティ `N`{.Agda}、台上の項の符号であることを述べる。
- `fstTm`{.Agda} は、`a`{.Agda} が項の符号であることを述べ、`b`{.Agda} には条件を課さない。
<!--/-->

```agda
  bothTm fstTm : Fin n → Formula S (4 + n)
  bothTm A = isTmAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))
          ∧̇ isTmAt zero (suc (suc zero)) (suc (suc (suc (suc A))))
  fstTm  A = isTmAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc A))))
```

<!--en-->
**Construction** (`noneB`{.Agda}) The relation that imposes nothing on a two-component payload is the true formula `⊤̇`{.Agda}.
<!--zh-->
**构造** (`noneB`{.Agda}) 对含两个分量的载荷不加任何要求的关系，是真公式 `⊤̇`{.Agda}。
<!--ja-->
**構成** (`noneB`{.Agda}) 成分が二つのペイロードに何も課さない関係は、真の論理式 `⊤̇`{.Agda} である。
<!--/-->

```agda
  noneB : Formula S (4 + n)
  noneB = ⊤̇ {n = 4 + n}
```

<!--en-->
**Construction** (`zeroPay`{.Agda} `noneU`{.Agda}) For a one-component payload the environment is `a ∷ N ∷ c ∷ γ`{.Agda}.

- `zeroPay`{.Agda} says that the payload `a`{.Agda} equals the constant `numeralL 0`{.Agda}, as the code of `⊥̇`{.Agda} requires.
- `noneU`{.Agda} imposes nothing.
<!--zh-->
**构造** (`zeroPay`{.Agda} `noneU`{.Agda}) 对含一个分量的载荷，环境是 `a ∷ N ∷ c ∷ γ`{.Agda}。

- `zeroPay`{.Agda} 说载荷 `a`{.Agda} 等于常元 `numeralL 0`{.Agda}，这正是 `⊥̇`{.Agda} 的码所要求的。
- `noneU`{.Agda} 不加任何要求。
<!--ja-->
**構成** (`zeroPay`{.Agda} `noneU`{.Agda}) 成分が一つのペイロードでは、環境は `a ∷ N ∷ c ∷ γ`{.Agda} である。

- `zeroPay`{.Agda} は、ペイロード `a`{.Agda} が定数 `numeralL 0`{.Agda} に等しいことを述べる。`⊥̇`{.Agda} の符号がこれを要求する。
- `noneU`{.Agda} は何も課さない。
<!--/-->

```agda
  zeroPay noneU : Formula S (3 + n)
  zeroPay = var zero ≐ con (numeralL 0)
  noneU   = ⊤̇ {n = 3 + n}
```

<!--en-->
**Construction** (`shapes`{.Agda}) The formula `shapes A`{.Agda} in the environment `c ∷ γ`{.Agda} says that the key `c`{.Agda} has one of the ten shapes of the table above, with terms over the carrier at `A`{.Agda}. It is a disjunction of ten frames nested to the right, one for each tag. The signature comes first.
<!--zh-->
**构造** (`shapes`{.Agda}) 环境 `c ∷ γ`{.Agda} 中的公式 `shapes A`{.Agda} 说：键 `c`{.Agda} 具有上表十种形状之一，其词项取自位置 `A`{.Agda} 处的载体。它是十个框架向右嵌套的析取，每个标签一个。先给出签名。
<!--ja-->
**構成** (`shapes`{.Agda}) 環境 `c ∷ γ`{.Agda} での論理式 `shapes A`{.Agda} は、鍵 `c`{.Agda} が上の表の十種類の形のどれかをもち、その項が位置 `A`{.Agda} の台の上にあることを述べる。これはタグごとに一つ、十個の枠の選言を右に入れ子にしたものである。まず型を示す。
<!--/-->

```agda
  shapes : Fin n → Formula S (suc n)
```

<!--en-->
Tags 0 and 1 use the binary frame with `bothTm`{.Agda}. Tags 2, 3 and 4 use it with `noneB`{.Agda}. Tag 5 uses the unary frame with `zeroPay`{.Agda}, and tags 6 and 7 use it with `noneU`{.Agda}. Tags 8 and 9 use the binary frame with `fstTm`{.Agda}.
<!--zh-->
标签 0 与 1 用二元框架配 `bothTm`{.Agda}。标签 2、3、4 用它配 `noneB`{.Agda}。标签 5 用一元框架配 `zeroPay`{.Agda}，标签 6 与 7 用它配 `noneU`{.Agda}。标签 8 与 9 用二元框架配 `fstTm`{.Agda}。
<!--ja-->
タグ 0 と 1 は二項の枠に `bothTm`{.Agda} を合わせる。タグ 2、3、4 は同じ枠に `noneB`{.Agda} を合わせる。タグ 5 は一項の枠に `zeroPay`{.Agda} を合わせ、タグ 6 と 7 はそれに `noneU`{.Agda} を合わせる。タグ 8 と 9 は二項の枠に `fstTm`{.Agda} を合わせる。
<!--/-->

```agda
  shapes A = binForm 0 (bothTm A) ∨̇ (binForm 1 (bothTm A)
           ∨̇ (binForm 2 noneB ∨̇ (binForm 3 noneB ∨̇ (binForm 4 noneB
           ∨̇ (unForm 5 zeroPay ∨̇ (unForm 6 noneU ∨̇ (unForm 7 noneU
           ∨̇ (binForm 8 (fstTm A) ∨̇ binForm 9 (fstTm A)))))))))
```

<!--en-->
**Definition** (`shapedAt`{.Agda}) A set at position `C`{.Agda} is well shaped over the carrier at `A`{.Agda} when every member of it satisfies `shapes A`{.Agda}. Being shaped is relative to two positions, the set and the carrier from which its terms take their constants.
<!--zh-->
**定义** (`shapedAt`{.Agda}) 位置 `C`{.Agda} 处的集合在位置 `A`{.Agda} 处的载体上是良构的，当且仅当它的每个成员都满足 `shapes A`{.Agda}。良构性相对于两个位置：集合，以及它的词项从中取常元的载体。
<!--ja-->
**定義** (`shapedAt`{.Agda}) 位置 `C`{.Agda} の集合が位置 `A`{.Agda} の台の上で整形式であるとは、その各要素が `shapes A`{.Agda} を満たすことをいう。整形式性は二つの位置、すなわち集合と、その項が定数を取る台に関して相対的である。
<!--/-->

```agda
  shapedAt : Fin n → Fin n → Formula S n
  shapedAt C A = ∀̇∈ (var C) (shapes A)
```

</div>
</details>

<!--en-->
## Reading a shaped member

A satisfied `shapedAt`{.Agda} is a statement about nested formulas. What the consumers want is the data. For a key `c`{.Agda} we collect the data of each frame in a witness type. A binary witness gives the arity `N`{.Agda}, the two parts `a`{.Agda} and `b`{.Agda}, the equation `c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst)))`{.Agda} for the underlying sets, and the relation at `b ∷ a ∷ N ∷ c ∷ γ`{.Agda}.

**Definition** (`BinWit`{.Agda}) The type `BinWit k rel γ c`{.Agda} is the type of such data for the tag `k`{.Agda} and the relation `rel`{.Agda}.
<!--zh-->
## 读取良构的成员

满足的 `shapedAt`{.Agda} 是关于嵌套公式的陈述，使用者想要的却是数据。对键 `c`{.Agda}，我们把每个框架的数据收集在一个见证类型中。二元见证给出元数 `N`{.Agda}、两个部分 `a`{.Agda} 与 `b`{.Agda}、[底层]{.gloss}集合的等式 `c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst)))`{.Agda}，以及关系在 `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} 处的成立。

**定义** (`BinWit`{.Agda}) 类型 `BinWit k rel γ c`{.Agda} 是对标签 `k`{.Agda} 和关系 `rel`{.Agda} 的这类数据所成的类型。
<!--ja-->
## 整形式の要素を読む

充足された `shapedAt`{.Agda} は入れ子の論理式についての主張である。利用者が欲しいのはデータである。鍵 `c`{.Agda} について、各枠のデータを一つの証人の型にまとめる。二項の証人は、アリティ `N`{.Agda}、二つの部分 `a`{.Agda} と `b`{.Agda}、基礎となる集合の等式 `c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst)))`{.Agda}、そして `b ∷ a ∷ N ∷ c ∷ γ`{.Agda} での関係の成立を与える。

**定義** (`BinWit`{.Agda}) 型 `BinWit k rel γ c`{.Agda} は、タグ `k`{.Agda} と関係 `rel`{.Agda} に対するそのようなデータの型である。
<!--/-->

```agda
BinWit : ∀ {n} → ℕ → Formula S (4 + n) → Vec S n → S → Type (ℓ-suc ℓ)
BinWit k rel γ c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
  ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
   × ⟨ (b ∷ a ∷ N ∷ c ∷ γ) ⊨̃ rel ⟩♯)))
```

<!--en-->
**Definition** (`UnWit`{.Agda}) The unary witness is the same with one part: the arity `N`{.Agda}, the part `a`{.Agda}, the equation `c .fst ≡ pr (N .fst) (pr (# k) (a .fst))`{.Agda} and the relation at `a ∷ N ∷ c ∷ γ`{.Agda}.
<!--zh-->
**定义** (`UnWit`{.Agda}) 一元见证同样，只是少一个部分：元数 `N`{.Agda}、部分 `a`{.Agda}、等式 `c .fst ≡ pr (N .fst) (pr (# k) (a .fst))`{.Agda}，以及关系在 `a ∷ N ∷ c ∷ γ`{.Agda} 处的成立。
<!--ja-->
**定義** (`UnWit`{.Agda}) 一項の証人は部分が一つの同様のものである。アリティ `N`{.Agda}、部分 `a`{.Agda}、等式 `c .fst ≡ pr (N .fst) (pr (# k) (a .fst))`{.Agda}、そして `a ∷ N ∷ c ∷ γ`{.Agda} での関係である。
<!--/-->

```agda
UnWit : ∀ {n} → ℕ → Formula S (3 + n) → Vec S n → S → Type (ℓ-suc ℓ)
UnWit k rel γ c = Σ[ N ∶ S ] (Σ[ a ∶ S ]
  ((c .fst ≡ pr (N .fst) (pr (# k) (a .fst))) × ⟨ (a ∷ N ∷ c ∷ γ) ⊨̃ rel ⟩♯))
```

<!--en-->
**Lemma** (`binForm-out`{.Agda}) If the binary frame is satisfied at `c ∷ γ`{.Agda}, a binary witness merely exists.
<!--zh-->
**引理** (`binForm-out`{.Agda}) 若二元框架在 `c ∷ γ`{.Agda} 处被满足，则二元见证仅仅存在。
<!--ja-->
**補題** (`binForm-out`{.Agda}) 二項の枠が `c ∷ γ`{.Agda} で充足されるなら、二項の証人が単に存在する。
<!--/-->

```agda
binForm-out : ∀ {n} (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n) (c : S)
            → ⟨ (c ∷ γ) ⊨̃ binForm k rel ⟩♯ → ∥ BinWit k rel γ c ∥♯[ ℓ ]
```

<!--en-->
**Proof** The frame is three nested sheaf existentials, for `N`{.Agda}, `a`{.Agda} and `b`{.Agda}. The function `bind♯`{.Agda} opens the first two and `map♯`{.Agda} the last, so that the result stays under the sheaf existential.
<!--zh-->
**证明** 框架是三重嵌套的层化存在量化，依次针对 `N`{.Agda}、`a`{.Agda} 和 `b`{.Agda}。函数 `bind♯`{.Agda} 打开前两重，`map♯`{.Agda} 打开最后一重，使结果仍在层化存在量化之下。
<!--ja-->
**証明** 枠は `N`{.Agda}、`a`{.Agda}、`b`{.Agda} についての三重の入れ子の層化存在量化である。関数 `bind♯`{.Agda} が最初の二つを、`map♯`{.Agda} が最後の一つを開くので、結果は層化存在量化の下にとどまる。
<!--/-->

```agda
binForm-out k rel γ c h = bind♯ h (λ hN → bind♯ (hN .snd) (λ ha → map♯
    (λ hb → hN .fst , (ha .fst , (hb .fst , (subst ⟨_⟩♯
```

<!--en-->
The shape test is turned into the equation of underlying sets by `arityTagPairAtL-adequate`{.Agda}, read in the environment of the three witnesses, and the relation is passed on unchanged.
<!--zh-->
形状检验由 `arityTagPairAtL-adequate`{.Agda} 在三个见证构成的环境中读出，化为[底层]{.gloss}集合的等式，关系则原样传下。
<!--ja-->
形の検査は、三つの証人からなる環境で読んだ `arityTagPairAtL-adequate`{.Agda} によって基礎となる集合の等式に直され、関係はそのまま渡される。
<!--/-->

```agda
       (arityTagPairAtL-adequate (suc (suc (suc zero))) (suc (suc zero)) k
          (suc zero) zero (hb .fst ∷ ha .fst ∷ hN .fst ∷ c ∷ γ)) (hb .snd .fst)
       , hb .snd .snd))))
    (ha .snd)))
```

<!--en-->
**Lemma** (`unForm-out`{.Agda}) The same holds for the unary frame, with two nested sheaf existentials and `arityTagAtL-adequate`{.Agda}.
<!--zh-->
**引理** (`unForm-out`{.Agda}) 一元框架同样成立，打开双重嵌套的层化存在量化，并用 `arityTagAtL-adequate`{.Agda}。
<!--ja-->
**補題** (`unForm-out`{.Agda}) 一項の枠についても同じことが成り立つ。二重の入れ子の層化存在量化を開き、`arityTagAtL-adequate`{.Agda} を用いる。
<!--/-->

```agda
unForm-out : ∀ {n} (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n) (c : S)
           → ⟨ (c ∷ γ) ⊨̃ unForm k rel ⟩♯ → ∥ UnWit k rel γ c ∥♯[ ℓ ]
```

<!--en-->
**Proof** The frame is a sheaf existential for `N`{.Agda}, then one for `a`{.Agda}. We open the first with `bind♯`{.Agda} and the second with `map♯`{.Agda}, rewriting the shape test into an equation.
<!--zh-->
**证明** 框架先是关于 `N`{.Agda} 的层化存在量化，再是关于 `a`{.Agda} 的。我们用 `bind♯`{.Agda} 打开第一重，用 `map♯`{.Agda} 打开第二重，并把形状检验改写为等式。
<!--ja-->
**証明** 枠は `N`{.Agda} についての層化存在量化と、その次の `a`{.Agda} についてのものである。最初を `bind♯`{.Agda} で、次を `map♯`{.Agda} で開き、形の検査を等式に書き直す。
<!--/-->

```agda
unForm-out k rel γ c h = bind♯ h (λ hN → map♯
  (λ ha → hN .fst , (ha .fst , (subst ⟨_⟩♯
     (arityTagAtL-adequate (suc (suc zero)) (suc zero) k zero
        (ha .fst ∷ hN .fst ∷ c ∷ γ)) (ha .snd .fst) , ha .snd .snd)))
  (hN .snd))
```

<!--en-->
The ten witness types are combined by the same right-nested pattern as the ten frames, with the tags in the same order. A witness for a key is one of them.

**Definition** (`ShapeWit`{.Agda}) The type `ShapeWit A γ c`{.Agda} is the sum of the ten witness types, each with the relation of its tag.
<!--zh-->
十个见证类型按与十个框架相同的向右嵌套方式组合，标签顺序也相同。键的见证就是其中之一。

**定义** (`ShapeWit`{.Agda}) 类型 `ShapeWit A γ c`{.Agda} 是十个见证类型的和，每个都带有它的标签所对应的关系。
<!--ja-->
十個の証人の型は、十個の枠と同じ右に入れ子のパターンで、タグの順序も同じにして組み合わされる。鍵の証人はそのどれかである。

**定義** (`ShapeWit`{.Agda}) 型 `ShapeWit A γ c`{.Agda} は十個の証人の型の直和であり、それぞれがそのタグの関係をもつ。
<!--/-->

```agda
ShapeWit : ∀ {n} → Fin n → Vec S n → S → Type (ℓ-suc ℓ)
```

<!--en-->
The binary tags use `BinWit`{.Agda} and the unary tags use `UnWit`{.Agda}, with the same relations as in `shapes`{.Agda}.
<!--zh-->
二元标签用 `BinWit`{.Agda}，一元标签用 `UnWit`{.Agda}，关系与 `shapes`{.Agda} 中相同。
<!--ja-->
二項のタグは `BinWit`{.Agda} を、一項のタグは `UnWit`{.Agda} を使い、関係は `shapes`{.Agda} と同じである。
<!--/-->

```agda
ShapeWit A γ c =
    BinWit 0 (bothTm A) γ c ⊎ (BinWit 1 (bothTm A) γ c
  ⊎ (BinWit 2 noneB γ c ⊎ (BinWit 3 noneB γ c ⊎ (BinWit 4 noneB γ c
  ⊎ (UnWit 5 zeroPay γ c ⊎ (UnWit 6 noneU γ c ⊎ (UnWit 7 noneU γ c
  ⊎ (BinWit 8 (fstTm A) γ c ⊎ BinWit 9 (fstTm A) γ c))))))))
```

<!--en-->
Reading the ten-way disjunction takes two helper maps on semantic types. Both are private. The map `sum-out`{.Agda} sends a sheaf existential of a sum to a sheaf existential of a sum of the images, given a reader for each summand. It never recovers a formula from its meaning, because the caller supplies the readers.
<!--zh-->
读取十路析取需要语义类型上的两个辅助映射，二者都是私有的。映射 `sum-out`{.Agda} 在给出每个加项的读式时，把和的层化存在量化送到像之和的层化存在量化。它从不从意义反推出公式，因为读式由调用者提供。
<!--ja-->
十路の選言を読むには、意味の型の上の二つの補助写像が要る。どちらも非公開である。写像 `sum-out`{.Agda} は、各項に読解式が与えられたとき、直和の層化存在量化を像の直和の層化存在量化に送る。読解式は呼び出し側が与えるので、意味から論理式を復元することはない。
<!--/-->

```agda
private
  sum-out : {A B C D : Type (ℓ-suc ℓ)}
          → (A → ∥ C ∥♯[ ℓ ]) → (B → ∥ D ∥♯[ ℓ ]) → ∥ A ⊎ B ∥♯[ ℓ ] → ∥ C ⊎ D ∥♯[ ℓ ]
  sum-out f g t = bind♯ t
    (⊎-rec (λ x → map♯ inl (f x)) (λ y → map♯ inr (g y)))
```

<!--en-->
The map `sum-in`{.Agda} goes the other way and needs no sheaf existential in its hypotheses: functions on the two summands act on the sum, and the result is introduced under `∣_∣♯`{.Agda}.
<!--zh-->
映射 `sum-in`{.Agda} 反方向进行，其假设中不需要层化存在量化：两个加项上的函数作用在和上，结果在 `∣_∣♯`{.Agda} 之下引入。
<!--ja-->
写像 `sum-in`{.Agda} は逆向きで、仮定に層化存在量化を要しない。二つの項の上の関数が直和に作用し、結果は `∣_∣♯`{.Agda} の下で導入される。
<!--/-->

```agda
  sum-in : {A B C D : Type (ℓ-suc ℓ)}
         → (A → C) → (B → D) → A ⊎ B → ∥ C ⊎ D ∥♯[ ℓ ]
  sum-in f g x = ∣ sumMap f g x ∣♯
```

<!--en-->
**Theorem** (`shaped-out`{.Agda}) If `shapedAt C A`{.Agda} is satisfied at `γ`{.Agda} and `c`{.Agda} is a member of the set at `C`{.Agda}, then a shape witness for `c`{.Agda} merely exists.
<!--zh-->
**定理** (`shaped-out`{.Agda}) 若 `shapedAt C A`{.Agda} 在 `γ`{.Agda} 处被满足，且 `c`{.Agda} 是位置 `C`{.Agda} 处集合的成员，则 `c`{.Agda} 的形状见证仅仅存在。
<!--ja-->
**定理** (`shaped-out`{.Agda}) `shapedAt C A`{.Agda} が `γ`{.Agda} で充足され、`c`{.Agda} が位置 `C`{.Agda} の集合の要素であるなら、`c`{.Agda} の形の証人が単に存在する。
<!--/-->

```agda
shaped-out : ∀ {n} (C A : Fin n) (γ : Vec S n) → ⟨ γ ⊨̃ shapedAt C A ⟩♯
           → (c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ]
```

<!--en-->
**Proof** Apply the hypothesis to `c`{.Agda} and its membership to get the satisfaction of `shapes A`{.Agda} at `c ∷ γ`{.Agda}. The reader `read`{.Agda} then converts it to a witness.
<!--zh-->
**证明** 把假设作用于 `c`{.Agda} 及其成员关系，得到 `shapes A`{.Agda} 在 `c ∷ γ`{.Agda} 处的满足关系。读式 `read`{.Agda} 再把它转换为见证。
<!--ja-->
**証明** 仮定を `c`{.Agda} とその所属に適用して、`shapes A`{.Agda} の `c ∷ γ`{.Agda} での充足関係を得る。読解式 `read`{.Agda} がそれを証人に変換する。
<!--/-->

```agda
shaped-out C A γ h c c∈ = read (h c c∈)
  where
```

<!--en-->
The reader is the ten-fold nesting of `sum-out`{.Agda}, with the frame reader of each tag: `binForm-out`{.Agda} for the binary tags and `unForm-out`{.Agda} for the unary ones. The atomic tags 0 and 1 carry two terms, so their relation is `bothTm A`{.Agda}.
<!--zh-->
读式是 `sum-out`{.Agda} 的十重嵌套，每个标签配上它的框架读式：二元标签用 `binForm-out`{.Agda}，一元标签用 `unForm-out`{.Agda}。原子标签 0 与 1 带有两个词项，所以它们的关系是 `bothTm A`{.Agda}。
<!--ja-->
読解式は `sum-out`{.Agda} の十重の入れ子であり、各タグに枠の読解式、すなわち二項のタグには `binForm-out`{.Agda}、一項のタグには `unForm-out`{.Agda} を合わせる。原子のタグ 0 と 1 は二つの項をもつので、その関係は `bothTm A`{.Agda} である。
<!--/-->

```agda
  read : ⟨ (c ∷ γ) ⊨̃ shapes A ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ]
  read =
    sum-out (binForm-out 0 (bothTm A) γ c)
    (sum-out (binForm-out 1 (bothTm A) γ c)
```

<!--en-->
The propositional tags come next. The binary connectives 2 to 4 carry two subformulas, on which the shape test imposes nothing, so their relation is `noneB`{.Agda}. Falsity, tag 5, is unary, and `zeroPay`{.Agda} fixes its payload to the numeral zero.
<!--zh-->
接下来是命题的标签。二元联结词 2 至 4 带有两个子公式，形状检验对它们不加任何要求，所以关系是 `noneB`{.Agda}。假，即标签 5，是一元的，`zeroPay`{.Agda} 把它的载荷固定为数码零。
<!--ja-->
次は命題のタグである。二項結合子 2 から 4 は二つの部分式をもち、形の検査はそれらに何も課さないので、関係は `noneB`{.Agda} である。偽、すなわちタグ 5 は一項で、`zeroPay`{.Agda} がそのペイロードを数項の零に固定する。
<!--/-->

```agda
    (sum-out (binForm-out 2 noneB γ c)
    (sum-out (binForm-out 3 noneB γ c)
    (sum-out (binForm-out 4 noneB γ c)
    (sum-out (unForm-out 5 zeroPay γ c)
```

<!--en-->
The four quantifier tags close the nesting. The unbounded quantifiers 6 and 7 carry one subformula without condition, `noneU`{.Agda}, and the bounded quantifiers 8 and 9 carry a term and a subformula, of which `fstTm A`{.Agda} checks the term. Only the last position has no `sum-out`{.Agda}, since the last disjunct is not a sum.
<!--zh-->
四个量词标签结束这个嵌套。无界量词 6 与 7 带有一个不加条件的子公式，关系为 `noneU`{.Agda}；有界量词 8 与 9 带有一个词项和一个子公式，`fstTm A`{.Agda} 检验其中的词项。只有最后一个位置没有 `sum-out`{.Agda}，因为最后一个析取项不是和。
<!--ja-->
四つの量化子のタグが入れ子を閉じる。無界量化子 6 と 7 は条件のない一つの部分式をもち、関係は `noneU`{.Agda} である。有界量化子 8 と 9 は項と部分式をもち、`fstTm A`{.Agda} がその項を検査する。最後の位置だけは `sum-out`{.Agda} がない。最後の選言項は直和ではないからである。
<!--/-->

```agda
    (sum-out (unForm-out 6 noneU γ c)
    (sum-out (unForm-out 7 noneU γ c)
    (sum-out (binForm-out 8 (fstTm A) γ c)
    (binForm-out 9 (fstTm A) γ c)))))))))
```

<!--en-->
## Building a shaped set

A predicate written to be consumed proves nothing until something satisfies it. Whoever supplies a set to a consumer owes the hypothesis `shapedAt`{.Agda}, and owing it means building: the witnesses have to be produced and a disjunct chosen, where the elimination only took them apart. The frame introductions are discharged once, with the tag, the relation and the environment still variables. Discharged at a named tag instead, each would be ten unfoldings of a formula three quantifiers deep.

**Lemma** (`binForm-in`{.Agda}) A binary witness gives the satisfaction of the binary frame.
<!--zh-->
## 构造良构的集合

为被使用而写的谓词，在有东西满足它之前什么也证明不了。向使用者提供集合的人要负责假设 `shapedAt`{.Agda}，而负责它就意味着构造：必须给出见证并选定一个析取项，而消去时只需把它们拆开。框架的引入只作一次，此时标签、关系和环境仍是变量。如果在具体的标签处完成，则每个都要展开十次一个三重量词深的公式。

**引理** (`binForm-in`{.Agda}) 二元见证给出二元框架的满足关系。
<!--ja-->
## 整形式の集合を作る

消費されるために書かれた述語は、何かがそれを満たすまで何も証明しない。集合を利用者に渡す側は仮定 `shapedAt`{.Agda} を負い、それを負うことは作ることを意味する。除去が見つけたものを分解するだけだったのに対し、ここでは証人を作り、選言項を選ばなければならない。枠の導入は、タグ、関係、環境がまだ変数のまま一度だけ済ませる。具体的なタグで済ませるなら、それぞれが量化子三重の深さの論理式を十回展開することになる。

**補題** (`binForm-in`{.Agda}) 二項の証人から二項の枠の充足関係が得られる。
<!--/-->

```agda
binForm-in : ∀ {n} (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n) (c : S)
           → BinWit k rel γ c → ⟨ (c ∷ γ) ⊨̃ binForm k rel ⟩♯
```

<!--en-->
**Proof** Introduce the three sheaf existentials with `∣_∣♯`{.Agda} at the witness components `N`{.Agda}, `a`{.Agda} and `b`{.Agda}. The shape test is obtained by transporting the equation `e`{.Agda} along the inverse of `arityTagPairAtL-adequate`{.Agda}, and the relation is `hr`{.Agda}.
<!--zh-->
**证明** 在见证的分量 `N`{.Agda}、`a`{.Agda} 和 `b`{.Agda} 处，用 `∣_∣♯`{.Agda} 引入三重层化存在量化。形状检验由等式 `e`{.Agda} 沿 `arityTagPairAtL-adequate`{.Agda} 的逆传输得到，关系就是 `hr`{.Agda}。
<!--ja-->
**証明** 証人の成分 `N`{.Agda}、`a`{.Agda}、`b`{.Agda} で、`∣_∣♯`{.Agda} により三つの層化存在量化を導入する。形の検査は、等式 `e`{.Agda} を `arityTagPairAtL-adequate`{.Agda} の逆に沿って輸送して得られ、関係は `hr`{.Agda} である。
<!--/-->

```agda
binForm-in k rel γ c (N , (a , (b , (e , hr)))) =
  ∣ N , ∣ a , ∣ b , (subst ⟨_⟩♯ (sym (arityTagPairAtL-adequate
     (suc (suc (suc zero))) (suc (suc zero)) k (suc zero) zero
     (b ∷ a ∷ N ∷ c ∷ γ))) e , hr) ∣♯ ∣♯ ∣♯
```

<!--en-->
**Lemma** (`unForm-in`{.Agda}) Likewise a unary witness gives the satisfaction of the unary frame, with two sheaf existentials and `arityTagAtL-adequate`{.Agda}.
<!--zh-->
**引理** (`unForm-in`{.Agda}) 同样，一元见证给出一元框架的满足关系，用双重层化存在量化和 `arityTagAtL-adequate`{.Agda}。
<!--ja-->
**補題** (`unForm-in`{.Agda}) 同様に、一項の証人から一項の枠の充足関係が得られる。二つの層化存在量化と `arityTagAtL-adequate`{.Agda} を用いる。
<!--/-->

```agda
unForm-in : ∀ {n} (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n) (c : S)
          → UnWit k rel γ c → ⟨ (c ∷ γ) ⊨̃ unForm k rel ⟩♯
unForm-in k rel γ c (N , (a , (e , hr))) =
  ∣ N , ∣ a , (subst ⟨_⟩♯ (sym (arityTagAtL-adequate
     (suc (suc zero)) (suc zero) k zero (a ∷ N ∷ c ∷ γ))) e , hr) ∣♯ ∣♯
```

<!--en-->
**Theorem** (`shaped-in`{.Agda}) If a shape witness merely exists for every member `c`{.Agda} of the set at `C`{.Agda}, then `shapedAt C A`{.Agda} is satisfied at `γ`{.Agda}.
<!--zh-->
**定理** (`shaped-in`{.Agda}) 若位置 `C`{.Agda} 处集合的每个成员 `c`{.Agda} 的形状见证都仅仅存在，则 `shapedAt C A`{.Agda} 在 `γ`{.Agda} 处被满足。
<!--ja-->
**定理** (`shaped-in`{.Agda}) 位置 `C`{.Agda} の集合の各要素 `c`{.Agda} について形の証人が単に存在するなら、`shapedAt C A`{.Agda} は `γ`{.Agda} で充足される。
<!--/-->

```agda
shaped-in : ∀ {n} (C A : Fin n) (γ : Vec S n)
          → ((c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ ShapeWit A γ c ∥♯[ ℓ ])
          → ⟨ γ ⊨̃ shapedAt C A ⟩♯
```

<!--en-->
**Proof** Let `c`{.Agda} and its membership be given. The goal `shapes A`{.Agda} at `c ∷ γ`{.Agda} is a null proposition, so `recΩ`{.Agda} eliminates the sheaf existential `g c c∈`{.Agda} into it, leaving a plain witness to be converted by `fill`{.Agda}.
<!--zh-->
**证明** 给定 `c`{.Agda} 及其成员关系。目标 `shapes A`{.Agda} 在 `c ∷ γ`{.Agda} 处是零化命题，所以 `recΩ`{.Agda} 把层化存在量化 `g c c∈`{.Agda} 消去到它之中，剩下由 `fill`{.Agda} 转换的普通见证。
<!--ja-->
**証明** `c`{.Agda} とその所属が与えられたとする。目標である `c ∷ γ`{.Agda} での `shapes A`{.Agda} は零化命題なので、`recΩ`{.Agda} が層化存在量化 `g c c∈`{.Agda} をその中へ除去し、`fill`{.Agda} が変換する通常の証人が残る。
<!--/-->

```agda
shaped-in C A γ g c c∈ = recΩ ((c ∷ γ) ⊨̃ shapes A) fill (g c c∈)
  where
```

<!--en-->
The map `fill`{.Agda} chooses the disjunct from the injection that the witness lies in. It is the ten-fold nesting of `sum-in`{.Agda} with the frame introductions, in the order of the tags, and the atomic tags again use `bothTm A`{.Agda}.
<!--zh-->
映射 `fill`{.Agda} 按见证所在的内射选出析取项。它是 `sum-in`{.Agda} 的十重嵌套，配上各框架的引入，次序与标签相同，原子标签同样用 `bothTm A`{.Agda}。
<!--ja-->
写像 `fill`{.Agda} は、証人が属する入射から選言項を選ぶ。これは `sum-in`{.Agda} の十重の入れ子に各枠の導入を合わせたもので、順序はタグの順であり、原子のタグはやはり `bothTm A`{.Agda} を使う。
<!--/-->

```agda
  fill : ShapeWit A γ c → ⟨ (c ∷ γ) ⊨̃ shapes A ⟩♯
  fill =
    sum-in (binForm-in 0 (bothTm A) γ c)
    (sum-in (binForm-in 1 (bothTm A) γ c)
```

<!--en-->
For the propositional tags the introductions use the same relations as `read`{.Agda}: `noneB`{.Agda} for the binary connectives and `zeroPay`{.Agda} for falsity.
<!--zh-->
对命题标签，引入所用的关系与 `read`{.Agda} 相同：二元联结词用 `noneB`{.Agda}，假用 `zeroPay`{.Agda}。
<!--ja-->
命題のタグについて、導入は `read`{.Agda} と同じ関係を使う。二項結合子には `noneB`{.Agda}、偽には `zeroPay`{.Agda} である。
<!--/-->

```agda
    (sum-in (binForm-in 2 noneB γ c)
    (sum-in (binForm-in 3 noneB γ c)
    (sum-in (binForm-in 4 noneB γ c)
    (sum-in (unForm-in 5 zeroPay γ c)
```

<!--en-->
For the quantifier tags they use `noneU`{.Agda} and `fstTm A`{.Agda}. As in `read`{.Agda}, the last disjunct is introduced without `sum-in`{.Agda}.
<!--zh-->
对量词标签则用 `noneU`{.Agda} 与 `fstTm A`{.Agda}。与 `read`{.Agda} 一样，最后一个析取项不经 `sum-in`{.Agda} 引入。
<!--ja-->
量化子のタグについては `noneU`{.Agda} と `fstTm A`{.Agda} を使う。`read`{.Agda} と同じく、最後の選言項は `sum-in`{.Agda} なしで導入される。
<!--/-->

```agda
    (sum-in (unForm-in 6 noneU γ c)
    (sum-in (unForm-in 7 noneU γ c)
    (sum-in (binForm-in 8 (fstTm A) γ c)
    (binForm-in 9 (fstTm A) γ c)))))))))
```

<!--en-->
## Terms, recovered

The first decode needs no induction. A term code is the code of a constant or of a variable, and neither has a part, so decoding it never descends into a subcode. The question is what the term is produced over. The alphabet is a type `K`{.Agda} of constants with a map `f`{.Agda} into the hierarchy, and a term over `K`{.Agda} has the code `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda}. A decoded term must therefore come with this equation, which is what the type `TmWit`{.Agda} records.

The constant case needs one fact that the shape predicate cannot supply: every member of the carrier is the image of a constant. That is a hypothesis about the pair of the alphabet and the carrier, not about the code, and it is the type `Onto`{.Agda}. The module below fixes the alphabet.
<!--zh-->
## 恢复词项

第一个解码不需要归纳。词项码是常元的码或变元的码，二者都没有部分，所以解码从不下降到子码。问题是词项在什么之上产生。字母表是带有到[层级]{.term-ref #hierarchy}的映射 `f`{.Agda} 的常元类型 `K`{.Agda}，而 `K`{.Agda} 上的词项 `t`{.Agda} 的码是 `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda}。因此解码得到的词项必须附带这个等式，这正是类型 `TmWit`{.Agda} 所记录的。

常元的情形需要形状谓词无法提供的一个事实：载体的每个成员都是某个常元的像。这是关于字母表与载体这一对的假设，而不是关于码的假设，它就是类型 `Onto`{.Agda}。下面的模块固定字母表。
<!--ja-->
## 項を復元する

最初の復号は帰納法を要しない。項の符号は定数の符号か変数の符号であり、どちらも部分をもたないので、復号が部分符号へ下降することはない。問題は、項が何の上で作られるかである。アルファベットは階層への写像 `f`{.Agda} をもつ定数の型 `K`{.Agda} であり、`K`{.Agda} 上の項 `t`{.Agda} の符号は `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda} である。したがって復号された項はこの等式を伴わなければならず、それを記録するのが型 `TmWit`{.Agda} である。

定数の場合には、形の述語が与えられない一つの事実が要る。台のすべての成員が、ある定数の像であるということである。これは符号についての仮定ではなく、アルファベットと台の組についての仮定であり、型 `Onto`{.Agda} がそれである。次のモジュールがアルファベットを固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`TmWit`{.Agda}) The type `TmWit n x`{.Agda} consists of a term `t`{.Agda} of arity `n`{.Agda} over `K`{.Agda} whose code is the set `x`{.Agda}.
<!--zh-->
**定义** (`TmWit`{.Agda}) 类型 `TmWit n x`{.Agda} 由元数为 `n`{.Agda}、取自 `K`{.Agda} 的词项 `t`{.Agda} 构成，且它的码就是集合 `x`{.Agda}。
<!--ja-->
**定義** (`TmWit`{.Agda}) 型 `TmWit n x`{.Agda} は、アリティ `n`{.Agda} で `K`{.Agda} 上の項 `t`{.Agda} であって、その符号が集合 `x`{.Agda} であるものからなる。
<!--/-->

```agda
  TmWit : ℕ → V♯ → Type (ℓ-suc ℓ)
  TmWit n x = Σ[ t ∶ Term K n ] (VCode.⌜ mapTm f t ⌝ᵗ ≡ x)
```

<!--en-->
**Definition** (`Onto`{.Agda}) The hypothesis `Onto A γ`{.Agda} says that every member `y`{.Agda} of the carrier at `A`{.Agda} is merely the image `f c`{.Agda} of some constant `c`{.Agda}. The existence is a sheaf existential, so no constant is chosen.
<!--zh-->
**定义** (`Onto`{.Agda}) 假设 `Onto A γ`{.Agda} 说：位置 `A`{.Agda} 处载体的每个成员 `y`{.Agda}，都仅仅是某个常元 `c`{.Agda} 的像 `f c`{.Agda}。这里的存在是层化存在量化，所以并不选出某个常元。
<!--ja-->
**定義** (`Onto`{.Agda}) 仮定 `Onto A γ`{.Agda} は、位置 `A`{.Agda} の台の各成員 `y`{.Agda} が、ある定数 `c`{.Agda} の像 `f c`{.Agda} として単に得られることを述べる。この存在は層化存在量化なので、定数は選ばれない。
<!--/-->

```agda
  Onto : ∀ {m} → Fin m → Vec S m → Type (ℓ-suc ℓ)
  Onto A γ = (y : V♯) → y ∈ᵗ (lookup A γ) .fst → ∥ Σ[ c ∶ K ] (f c ≡ y) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`tmCon`{.Agda}) If the constant disjunct of `isTmAt t N A`{.Agda} holds, a term witness merely exists. Its constant comes from `Onto`{.Agda}.
<!--zh-->
**引理** (`tmCon`{.Agda}) 若 `isTmAt t N A`{.Agda} 的常元析取项成立，则词项见证仅仅存在。它的常元来自 `Onto`{.Agda}。
<!--ja-->
**補題** (`tmCon`{.Agda}) `isTmAt t N A`{.Agda} の定数の選言項が成り立つなら、項の証人が単に存在する。その定数は `Onto`{.Agda} から来る。
<!--/-->

```agda
  tmCon : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ) → Onto A γ
        → ⟨ γ ⊨̃ ∃̇ (tagAtL (suc t) 0 zero ∧̇ (var zero ∈̇ var (suc A))) ⟩♯
        → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis is a sheaf existential of a set `y`{.Agda} with the tag test and the membership `y∈`{.Agda}, and `bind♯`{.Agda} opens it. The helper `go`{.Agda} does the rest.
<!--zh-->
**证明** 假设是关于集合 `y`{.Agda} 的层化存在量化，带着标签检验与成员关系 `y∈`{.Agda}，由 `bind♯`{.Agda} 打开它。其余由辅助函数 `go`{.Agda} 完成。
<!--ja-->
**証明** 仮定は集合 `y`{.Agda} についての層化存在量化で、タグの検査と所属 `y∈`{.Agda} を伴い、`bind♯`{.Agda} がそれを開く。残りは補助関数 `go`{.Agda} が行う。
<!--/-->

```agda
  tmCon t N A γ n onto h = bind♯ h go
    where
```

<!--en-->
The helper `go`{.Agda} takes the opened data: a set `y`{.Agda} that satisfies the tag test at the entry `t`{.Agda}, and is a member of the carrier.
<!--zh-->
辅助函数 `go`{.Agda} 接收打开后的数据：一个集合 `y`{.Agda}，它在 `t`{.Agda} 处的项上满足标签检验，并且是载体的成员。
<!--ja-->
補助関数 `go`{.Agda} は開かれたデータを受け取る。位置 `t`{.Agda} の要素についてタグの検査を満たし、かつ台の成員である集合 `y`{.Agda} である。
<!--/-->

```agda
    go : Σ[ y ∶ S ] (⟨ (y ∷ γ) ⊨̃ tagAtL (suc t) 0 zero ⟩♯ × (y .fst ∈ᵗ (lookup A γ) .fst))
       → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
Applying `onto`{.Agda} to `y`{.Agda} and its membership yields, under the sheaf existential, a constant `c`{.Agda} with `f c ≡ y`{.Agda}. The term is `con c`{.Agda}. Its code is `VCode.mkTag 0`{.Agda} of `f c`{.Agda}, hence of `y`{.Agda} by the equation `qc`{.Agda}, and the tag test, read by `tagAtL-adequate`{.Agda}, identifies that with the entry at `t`{.Agda}.
<!--zh-->
把 `onto`{.Agda} 作用于 `y`{.Agda} 及其成员关系，在层化存在量化之下得到常元 `c`{.Agda}，使 `f c ≡ y`{.Agda}。词项取 `con c`{.Agda}。它的码是 `f c`{.Agda} 的 `VCode.mkTag 0`{.Agda}，由等式 `qc`{.Agda} 也就是 `y`{.Agda} 的，而标签检验经 `tagAtL-adequate`{.Agda} 读出，把它与位置 `t`{.Agda} 处的项等同。
<!--ja-->
`onto`{.Agda} を `y`{.Agda} とその所属に適用すると、層化存在量化の下で `f c ≡ y`{.Agda} をみたす定数 `c`{.Agda} が得られる。項は `con c`{.Agda} である。その符号は `f c`{.Agda} の `VCode.mkTag 0`{.Agda}、したがって等式 `qc`{.Agda} により `y`{.Agda} のものであり、`tagAtL-adequate`{.Agda} で読んだタグの検査が、それを位置 `t`{.Agda} の要素と同一視する。
<!--/-->

```agda
    go (y , (hy , y∈)) = map♯
      (λ { (c , qc) → con c
         , ( cong (VCode.mkTag 0) qc ∙ sym
             (subst ⟨_⟩♯ (tagAtL-adequate (suc t) 0 zero (y ∷ γ)) hy) ) })
      (onto (y .fst) y∈)
```

<!--en-->
**Lemma** (`tmVar`{.Agda}) If the variable disjunct holds and the entry at `N`{.Agda} is the numeral `# n`{.Agda}, a term witness merely exists. The variable index comes from the numeral rather than from `Onto`{.Agda}.
<!--zh-->
**引理** (`tmVar`{.Agda}) 若变元析取项成立，且位置 `N`{.Agda} 处的项是数码 `# n`{.Agda}，则词项见证仅仅存在。变元的下标来自数码，而不是来自 `Onto`{.Agda}。
<!--ja-->
**補題** (`tmVar`{.Agda}) 変数の選言項が成り立ち、位置 `N`{.Agda} の要素が数項 `# n`{.Agda} であるなら、項の証人が単に存在する。変数の添字は `Onto`{.Agda} ではなく数項から来る。
<!--/-->

```agda
  tmVar : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
        → (lookup N γ) .fst ≡ # n
        → ⟨ γ ⊨̃ ∃̇ (tagAtL (suc t) 1 zero ∧̇ (var zero ∈̇ var (suc N))) ⟩♯
        → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** As before, `bind♯`{.Agda} opens the existential and the helper `go`{.Agda} takes the data.
<!--zh-->
**证明** 同前，`bind♯`{.Agda} 打开存在量化，辅助函数 `go`{.Agda} 接收数据。
<!--ja-->
**証明** 前と同様に、`bind♯`{.Agda} が存在量化を開き、補助関数 `go`{.Agda} がデータを受け取る。
<!--/-->

```agda
  tmVar t N A γ n qN h = bind♯ h go
    where
```

<!--en-->
The helper `go`{.Agda} takes the opened data: a set `z`{.Agda} that satisfies the tag test at the entry `t`{.Agda}, and is a member of the entry at `N`{.Agda}.
<!--zh-->
辅助函数 `go`{.Agda} 接收打开后的数据：一个集合 `z`{.Agda}，它在 `t`{.Agda} 处的项上满足标签检验，并且是位置 `N`{.Agda} 处的项的成员。
<!--ja-->
補助関数 `go`{.Agda} は開かれたデータを受け取る。位置 `t`{.Agda} の要素についてタグの検査を満たし、かつ位置 `N`{.Agda} の要素の成員である集合 `z`{.Agda} である。
<!--/-->

```agda
    go : Σ[ z ∶ S ] (⟨ (z ∷ γ) ⊨̃ tagAtL (suc t) 1 zero ⟩♯ × (z .fst ∈ᵗ (lookup N γ) .fst))
       → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
The set `z`{.Agda} is a member of the numeral `# n`{.Agda}, by the hypothesis `qN`{.Agda}. The lemma `∈#-elim`{.Agda} says that a member of `# n`{.Agda} is merely `# j`{.Agda} for some `j`{.Agda} below `n`{.Agda}. The term is the variable at the position `fromℕ' n j j<n`{.Agda}.
<!--zh-->
由假设 `qN`{.Agda}，集合 `z`{.Agda} 是数码 `# n`{.Agda} 的成员。引理 `∈#-elim`{.Agda} 说：`# n`{.Agda} 的成员仅仅是某个低于 `n`{.Agda} 的 `j`{.Agda} 的 `# j`{.Agda}。词项取位置 `fromℕ' n j j<n`{.Agda} 处的变元。
<!--ja-->
仮定 `qN`{.Agda} により、集合 `z`{.Agda} は数項 `# n`{.Agda} の成員である。補題 `∈#-elim`{.Agda} は、`# n`{.Agda} の成員が `n`{.Agda} より小さいある `j`{.Agda} について単に `# j`{.Agda} であることを述べる。項は位置 `fromℕ' n j j<n`{.Agda} の変数である。
<!--/-->

```agda
    go (z , (hz , z∈)) = map♯
      (λ { (j , (j<n , ez)) →
        var (fromℕ' n j j<n)
```

<!--en-->
The code of this variable is `VCode.mkTag 1`{.Agda} of the numeral of its index. By `toFromId'`{.Agda} that index reads back as `j`{.Agda}, and `ez`{.Agda} identifies `# j`{.Agda} with `z`{.Agda}. The tag test `hz`{.Agda}, read through `tagAtL-adequate`{.Agda}, then identifies the code with the entry at `t`{.Agda}. The opened data come from `∈#-elim`{.Agda}.
<!--zh-->
这个变元的码是其下标的数码的 `VCode.mkTag 1`{.Agda}。由 `toFromId'`{.Agda}，该下标读回为 `j`{.Agda}，而 `ez`{.Agda} 把 `# j`{.Agda} 等同于 `z`{.Agda}。标签检验 `hz`{.Agda} 经 `tagAtL-adequate`{.Agda} 读出，再把这个码与位置 `t`{.Agda} 处的项等同。打开的数据来自 `∈#-elim`{.Agda}。
<!--ja-->
この変数の符号は、その添字の数項の `VCode.mkTag 1`{.Agda} である。`toFromId'`{.Agda} によりその添字は `j`{.Agda} と読み戻され、`ez`{.Agda} が `# j`{.Agda} を `z`{.Agda} と同一視する。タグの検査 `hz`{.Agda} を `tagAtL-adequate`{.Agda} を通して読むと、この符号は位置 `t`{.Agda} の要素と同一視される。開いたデータは `∈#-elim`{.Agda} から来る。
<!--/-->

```agda
        , ( cong (VCode.mkTag 1) (cong #_ (toFromId' n j j<n) ∙ sym ez)
          ∙ sym (subst ⟨_⟩♯ (tagAtL-adequate (suc t) 1 zero (z ∷ γ)) hz) ) })
      (∈#-elim n (z .fst) (subst (λ w → z .fst ∈ᵗ w) qN z∈))
```

<!--en-->
**Theorem** (`isTmAt-decode`{.Agda}) If `isTmAt t N A`{.Agda} is satisfied, the entry at `N`{.Agda} is the numeral `# n`{.Agda}, and `Onto A γ`{.Agda} holds, then the entry at `t`{.Agda} is merely the code of a term of arity `n`{.Agda}.
<!--zh-->
**定理** (`isTmAt-decode`{.Agda}) 若 `isTmAt t N A`{.Agda} 被满足，位置 `N`{.Agda} 处的项是数码 `# n`{.Agda}，且 `Onto A γ`{.Agda} 成立，则位置 `t`{.Agda} 处的项仅仅是元数为 `n`{.Agda} 的词项的码。
<!--ja-->
**定理** (`isTmAt-decode`{.Agda}) `isTmAt t N A`{.Agda} が充足され、位置 `N`{.Agda} の要素が数項 `# n`{.Agda} であり、`Onto A γ`{.Agda} が成り立つなら、位置 `t`{.Agda} の要素は単にアリティ `n`{.Agda} の項の符号である。
<!--/-->

```agda
  isTmAt-decode : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
                → (lookup N γ) .fst ≡ # n → Onto A γ
                → ⟨ γ ⊨̃ isTmAt t N A ⟩♯ → ∥ TmWit n ((lookup t γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Split the disjunction under `bind♯`{.Agda}, and apply `tmCon`{.Agda} to the constant disjunct and `tmVar`{.Agda} to the variable disjunct.
<!--zh-->
**证明** 在 `bind♯`{.Agda} 之下拆开析取，对常元析取项应用 `tmCon`{.Agda}，对变元析取项应用 `tmVar`{.Agda}。
<!--ja-->
**証明** `bind♯`{.Agda} の下で選言を分け、定数の選言項に `tmCon`{.Agda} を、変数の選言項に `tmVar`{.Agda} を適用する。
<!--/-->

```agda
  isTmAt-decode t N A γ n qN onto h = bind♯ h
    (⊎-rec (λ h₀ → tmCon t N A γ n onto h₀)
           (λ h₁ → tmVar t N A γ n qN h₁))
```

</div>
</details>

<!--en-->
## Terms, encoded

The two clauses read backwards are the only place in this half where something has to be computed rather than repackaged. A term witness gives back the satisfaction of `isTmAt`{.Agda}, and each clause now needs its own bound. A constant is its own payload, so the tag equation costs nothing. What it needs is that the constant lies in the carrier, a hypothesis `into`{.Agda} that only the caller can discharge. A variable puts its index inside the arity numeral: the decode read an index out of a numeral, and here a smaller numeral is shown to belong to a larger one by `#mono`{.Agda}.

Elements of the model are constructible sets, so we also need each constant's image to be constructible. This is the hypothesis `h`{.Agda} of the module.
<!--zh-->
## 编码词项

反向读取的两个子句，是这一半中唯一必须计算而不只是重新打包的地方。词项见证给回 `isTmAt`{.Agda} 的满足关系，而每个子句现在需要自己的界。常元就是它自己的载荷，所以标签等式不费分文。它所需要的是常元属于载体，这是只有调用者才能满足的假设 `into`{.Agda}。变元把它的下标放进元数的数码里：解码是从数码中读出下标，而这里则由 `#mono`{.Agda} 说明较小的数码属于较大的数码。

模型的元素是可构造集合，所以我们还需要每个常元的像是可构造的。这是模块的假设 `h`{.Agda}。
<!--ja-->
## 項を符号化する

二つの節を逆向きに読むことは、この半分で唯一、組み直すだけでなく計算しなければならない箇所である。項の証人から `isTmAt`{.Agda} の充足関係が戻り、各節はいまや自分の上界を必要とする。定数は自分自身がペイロードなので、タグの等式は何も要らない。必要なのは定数が台に属することで、これは呼び出し側だけが満たせる仮定 `into`{.Agda} である。変数は添字をアリティの数項の内側に置く。復号は数項から添字を読み出したが、ここでは `#mono`{.Agda} により、より小さい数項がより大きい数項に属することを示す。

モデルの要素は構成可能集合なので、各定数の像が構成可能であることも要る。これがモジュールの仮定 `h`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Theorem** (`isTmAt-in`{.Agda}) Suppose the entry at `N`{.Agda} is the numeral `# n`{.Agda}, every constant has its image in the carrier at `A`{.Agda}, and the entry at `t`{.Agda} is the code of a term of arity `n`{.Agda}. Then `isTmAt t N A`{.Agda} is satisfied.
<!--zh-->
**定理** (`isTmAt-in`{.Agda}) 设位置 `N`{.Agda} 处的项是数码 `# n`{.Agda}，每个常元的像都在位置 `A`{.Agda} 处的载体中，且位置 `t`{.Agda} 处的项是元数为 `n`{.Agda} 的词项的码。则 `isTmAt t N A`{.Agda} 被满足。
<!--ja-->
**定理** (`isTmAt-in`{.Agda}) 位置 `N`{.Agda} の要素が数項 `# n`{.Agda} であり、すべての定数の像が位置 `A`{.Agda} の台にあり、位置 `t`{.Agda} の要素がアリティ `n`{.Agda} の項の符号であるとする。このとき `isTmAt t N A`{.Agda} は充足される。
<!--/-->

```agda
  isTmAt-in : ∀ {m} (t N A : Fin m) (γ : Vec S m) (n : ℕ)
            → (lookup N γ) .fst ≡ # n
            → ((c : K) → f c ∈ᵗ (lookup A γ) .fst)
            → TmWit f n ((lookup t γ) .fst) → ⟨ γ ⊨̃ isTmAt t N A ⟩♯
```

<!--en-->
**Proof** Split on the term of the witness. For a constant `con c`{.Agda}, choose the left disjunct and the element `y`{.Agda} below, which is the image `f c`{.Agda} with its constructibility `h c`{.Agda}. The tag test is the equation `e`{.Agda} transported along the inverse of `tagAtL-adequate`{.Agda}, and the membership is `into c`{.Agda}.
<!--zh-->
**证明** 对见证中的词项分情形。对常元 `con c`{.Agda}，选左析取项和下面的元素 `y`{.Agda}，它是像 `f c`{.Agda} 配上可构造性 `h c`{.Agda}。标签检验是等式 `e`{.Agda} 沿 `tagAtL-adequate`{.Agda} 的逆传输，成员关系是 `into c`{.Agda}。
<!--ja-->
**証明** 証人の項について場合分けする。定数 `con c`{.Agda} では、左の選言項と、下で定める要素 `y`{.Agda} を選ぶ。`y`{.Agda} は像 `f c`{.Agda} とその構成可能性 `h c`{.Agda} の組である。タグの検査は等式 `e`{.Agda} を `tagAtL-adequate`{.Agda} の逆に沿って輸送したもので、所属は `into c`{.Agda} である。
<!--/-->

```agda
  isTmAt-in t N A γ n qN into (con c , e) = ∣ inl ∣ y
    , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc t) 0 zero (y ∷ γ))) (sym e)
      , into c ) ∣♯ ∣♯
    where
```

<!--en-->
The element `y`{.Agda} is the image of the constant with the certificate that it is constructible.
<!--zh-->
元素 `y`{.Agda} 是常元的像，连同它可构造的证书。
<!--ja-->
要素 `y`{.Agda} は定数の像と、それが構成可能であることの証明書の組である。
<!--/-->

```agda
    y : S
    y = f c , h c
```

<!--en-->
For a variable `var i`{.Agda}, choose the right disjunct and the element `z`{.Agda} below, the model numeral of the index. The tag test is again the equation `e`{.Agda}, rewritten along `numeralL-fst`{.Agda}.
<!--zh-->
对变元 `var i`{.Agda}，选右析取项和下面的元素 `z`{.Agda}，它是下标在模型中的数码。标签检验仍是等式 `e`{.Agda}，沿 `numeralL-fst`{.Agda} 改写。
<!--ja-->
変数 `var i`{.Agda} では、右の選言項と、下で定める要素 `z`{.Agda}、すなわち添字のモデルでの数項を選ぶ。タグの検査はやはり等式 `e`{.Agda} で、`numeralL-fst`{.Agda} に沿って書き直す。
<!--/-->

```agda
  isTmAt-in t N A γ n qN into (var i , e) = ∣ inr ∣ z
    , ( subst ⟨_⟩♯ (sym (tagAtL-adequate (suc t) 1 zero (z ∷ γ)))
          (sym e ∙ cong (VCode.mkTag 1) (sym (numeralL-fst (toℕ i))))
```

<!--en-->
For the membership, `#mono`{.Agda} gives `toℕ i`{.Agda} below `n`{.Agda} by `toℕ<n`{.Agda}, and the hypothesis `qN`{.Agda} turns the numeral `# n`{.Agda} into the entry at `N`{.Agda}.
<!--zh-->
对于成员关系，`#mono`{.Agda} 借助 `toℕ<n`{.Agda} 给出 `toℕ i`{.Agda} 低于 `n`{.Agda}，而假设 `qN`{.Agda} 把数码 `# n`{.Agda} 换成位置 `N`{.Agda} 处的项。
<!--ja-->
所属については、`#mono`{.Agda} が `toℕ<n`{.Agda} によって `toℕ i`{.Agda} が `n`{.Agda} より小さいことを与え、仮定 `qN`{.Agda} が数項 `# n`{.Agda} を位置 `N`{.Agda} の要素に置き換える。
<!--/-->

```agda
      , subst (λ w → z .fst ∈ᵗ w) (sym qN)
          (subst (λ w → w ∈ᵗ (# n)) (sym (numeralL-fst (toℕ i)))
            (#mono (toℕ i) n (toℕ<n i))) ) ∣♯ ∣♯
    where
```

<!--en-->
The element `z`{.Agda} is the model numeral of the index `toℕ i`{.Agda}.
<!--zh-->
元素 `z`{.Agda} 是下标 `toℕ i`{.Agda} 的模型数码。
<!--ja-->
要素 `z`{.Agda} は添字 `toℕ i`{.Agda} のモデルでの数項である。
<!--/-->

```agda
    z : S
    z = numeralL (toℕ i)
```

</div>
</details>

<!--en-->
## One layer off

The two halves now meet. Shapedness says which of the ten shapes a member has and hands back its parts. Closedness says that the keys of the formula parts are members as well, at the arity the tag calls for. Neither half gives a step of a recursion alone, and together they give exactly one. The equation that shapedness produces is the one that closedness consumes, because both were written against the same reading of an arity-tagged pair.

The module `Peel`{.Agda} takes a set at position `C`{.Agda}, a carrier at `A`{.Agda}, an environment `γ`{.Agda}, and the two hypotheses `hcl`{.Agda}, that `C`{.Agda} is closed, and `hsh`{.Agda}, that it is shaped. The name `D`{.Agda} is the underlying set of `C`{.Agda}.
<!--zh-->
## 剥掉一重

两半现在会合。良构性说明成员具有十种形状中的哪一种，并交回它的各部分。封闭性说明公式部分的键也是成员，且处于标签所要求的元数。单靠哪一半都不能给出递归的一步，合起来却恰好给出一步。良构性产生的等式就是封闭性所消耗的那个，因为两者都是对着同一种对带元数的标签对的读法写出的。

模块 `Peel`{.Agda} 取位置 `C`{.Agda} 处的集合、位置 `A`{.Agda} 处的载体、环境 `γ`{.Agda}，以及两个假设：`hcl`{.Agda}，即 `C`{.Agda} 是封闭的；`hsh`{.Agda}，即它是良构的。名字 `D`{.Agda} 是 `C`{.Agda} 的[底层]{.gloss}集合。
<!--ja-->
## 一段だけ剥がす

二つの半分がここで出会う。整形式性は、要素が十種類の形のどれをもつかを述べ、その部分を返す。閉性は、論理式の部分の鍵もタグが求めるアリティで要素になることを述べる。どちらの半分も単独では再帰の一歩を与えないが、合わせるとちょうど一歩を与える。整形式性が生む等式は閉性が消費するものそのものである。両者とも、アリティ付きタグの対の同じ読み方に対して書かれたからである。

モジュール `Peel`{.Agda} は、位置 `C`{.Agda} の集合、位置 `A`{.Agda} の台、環境 `γ`{.Agda}、および二つの仮定を取る。`hcl`{.Agda} は `C`{.Agda} が閉じていること、`hsh`{.Agda} はそれが整形式であることである。名前 `D`{.Agda} は `C`{.Agda} の基礎となる集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Peel {m : ℕ} (C A : Fin m) (γ : Vec S m)
            (hcl : ⟨ γ ⊨̃ closedAt C ⟩♯) (hsh : ⟨ γ ⊨̃ shapedAt C A ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    D : V♯
    D = (lookup C γ) .fst
```

<!--en-->
**Construction** (`BinSame`{.Agda} `BinSucc`{.Agda}) These are the peeled forms of the two-part shapes whose parts are formulas or contain one.

- `BinSame`{.Agda} is for the binary connectives. It adds to the key equation that the keys `pr N a`{.Agda} and `pr N b`{.Agda} of both parts, at the same arity, are in `D`{.Agda}.
- `BinSucc`{.Agda} is for the bounded quantifiers. It adds that `a`{.Agda} is a term code, by `isTmAt`{.Agda}, and that the key `pr (sucV N) b`{.Agda} of the body, at the successor arity, is in `D`{.Agda}.
<!--zh-->
**构造** (`BinSame`{.Agda} `BinSucc`{.Agda}) 这是含两个部分、且部分为公式或含有公式的形状的剥离形式。

- `BinSame`{.Agda} 用于二元联结词。它在键的等式之外，还增加：两个部分在同一元数下的键 `pr N a`{.Agda} 与 `pr N b`{.Agda} 都在 `D`{.Agda} 中。
- `BinSucc`{.Agda} 用于有界量词。它还增加：`a`{.Agda} 是词项码，即 `isTmAt`{.Agda}；并且公式体在后继元数下的键 `pr (sucV N) b`{.Agda} 在 `D`{.Agda} 中。
<!--ja-->
**構成** (`BinSame`{.Agda} `BinSucc`{.Agda}) 部分が二つあり、それが論理式であるか論理式を含む形の、剥がした後の形である。

- `BinSame`{.Agda} は二項の結合子のためのものである。鍵の等式に加えて、同じアリティでの両方の部分の鍵 `pr N a`{.Agda} と `pr N b`{.Agda} が `D`{.Agda} にあることを述べる。
- `BinSucc`{.Agda} は有界量化子のためのものである。さらに、`a`{.Agda} が `isTmAt`{.Agda} の意味で項の符号であること、および本体の後者のアリティでの鍵 `pr (sucV N) b`{.Agda} が `D`{.Agda} にあることを述べる。
<!--/-->

```agda
  BinSame BinSucc : ℕ → S → Type (ℓ-suc ℓ)
  BinSame k c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
     × (pr (N .fst) (a .fst) ∈ᵗ D × pr (N .fst) (b .fst) ∈ᵗ D))))
```

<!--en-->
The `BinSucc`{.Agda} case is the second clause of the pair: the term part comes from `isTmAt`{.Agda} at the environment `a ∷ N ∷ c ∷ γ`{.Agda}, with the carrier position shifted by three.
<!--zh-->
`BinSucc`{.Agda} 的情形是这一对中的第二个子句：词项部分来自环境 `a ∷ N ∷ c ∷ γ`{.Agda} 中的 `isTmAt`{.Agda}，载体的位置移过三项。
<!--ja-->
`BinSucc`{.Agda} の場合は対の第二の節である。項の部分は環境 `a ∷ N ∷ c ∷ γ`{.Agda} での `isTmAt`{.Agda} から来て、台の位置は三つずらされる。
<!--/-->

```agda
  BinSucc k c = Σ[ N ∶ S ] (Σ[ a ∶ S ] (Σ[ b ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (pr (a .fst) (b .fst))))
     × (⟨ (a ∷ N ∷ c ∷ γ) ⊨̃ isTmAt zero (suc zero) (suc (suc (suc A))) ⟩♯
        × (pr (sucV (N .fst)) (b .fst) ∈ᵗ D)))))
```

<!--en-->
**Construction** (`UnSucc`{.Agda}) The one-part shape that the unbounded quantifiers demand says that the key `pr (sucV N) a`{.Agda} of the part, at the successor arity, is in `D`{.Agda}.
<!--zh-->
**构造** (`UnSucc`{.Agda}) 无界量词所要求的含一个部分的形状说：该部分在后继元数下的键 `pr (sucV N) a`{.Agda} 在 `D`{.Agda} 中。
<!--ja-->
**構成** (`UnSucc`{.Agda}) 有界でない量化子が要求する、部分が一つの形は、後者のアリティでの部分の鍵 `pr (sucV N) a`{.Agda} が `D`{.Agda} にあることを述べる。
<!--/-->

```agda
  UnSucc : ℕ → S → Type (ℓ-suc ℓ)
  UnSucc k c = Σ[ N ∶ S ] (Σ[ a ∶ S ]
    ((c .fst ≡ pr (N .fst) (pr (# k) (a .fst))) × (pr (sucV (N .fst)) (a .fst) ∈ᵗ D)))
```

<!--en-->
**Definition** (`PeelWit`{.Agda}) The type `PeelWit c`{.Agda} is the ten-way sum of peeled witnesses. The atoms and falsity keep their shape witnesses `BinWit`{.Agda} and `UnWit`{.Agda}, since they have no formula part. The binary connectives use `BinSame`{.Agda}, the unbounded quantifiers use `UnSucc`{.Agda}, and the bounded quantifiers use `BinSucc`{.Agda}.
<!--zh-->
**定义** (`PeelWit`{.Agda}) 类型 `PeelWit c`{.Agda} 是剥离后见证的十路和。原子与 `⊥̇`{.Agda} 没有公式部分，所以保留形状见证 `BinWit`{.Agda} 与 `UnWit`{.Agda}。二元联结词用 `BinSame`{.Agda}，无界量词用 `UnSucc`{.Agda}，有界量词用 `BinSucc`{.Agda}。
<!--ja-->
**定義** (`PeelWit`{.Agda}) 型 `PeelWit c`{.Agda} は、剥がした後の証人の十路の直和である。原子と `⊥̇`{.Agda} は論理式の部分をもたないので、形の証人 `BinWit`{.Agda} と `UnWit`{.Agda} を保つ。二項の結合子は `BinSame`{.Agda} を、有界でない量化子は `UnSucc`{.Agda} を、有界量化子は `BinSucc`{.Agda} を使う。
<!--/-->

```agda
  PeelWit : S → Type (ℓ-suc ℓ)
```

<!--en-->
The tags are listed in order, as in `ShapeWit`{.Agda}.
<!--zh-->
标签依次列出，与 `ShapeWit`{.Agda} 中相同。
<!--ja-->
タグは `ShapeWit`{.Agda} と同じ順に並べる。
<!--/-->

```agda
  PeelWit c =
      BinWit 0 (bothTm A) γ c ⊎ (BinWit 1 (bothTm A) γ c
    ⊎ (BinSame 2 c ⊎ (BinSame 3 c ⊎ (BinSame 4 c
    ⊎ (UnWit 5 zeroPay γ c ⊎ (UnSucc 6 c ⊎ (UnSucc 7 c
    ⊎ (BinSucc 8 c ⊎ BinSucc 9 c))))))))
```

<!--en-->
**Theorem** (`peel`{.Agda}) For every member `c`{.Agda} of the set at `C`{.Agda}, a peeled witness merely exists. The proof reads the shape witness by `shaped-out`{.Agda} and enriches it with the closure data.
<!--zh-->
**定理** (`peel`{.Agda}) 对位置 `C`{.Agda} 处集合的每个成员 `c`{.Agda}，剥离后的见证仅仅存在。证明用 `shaped-out`{.Agda} 读出形状见证，再用封闭性的数据加以充实。
<!--ja-->
**定理** (`peel`{.Agda}) 位置 `C`{.Agda} の集合の各要素 `c`{.Agda} について、剥がした後の証人が単に存在する。証明は `shaped-out`{.Agda} で形の証人を読み、閉性のデータで補う。
<!--/-->

```agda
  peel : (c : S) → ⟨ c ∈ˢ lookup C γ ⟩♯ → ∥ PeelWit c ∥♯[ ℓ ]
  peel c c∈ = map♯ fill (shaped-out C A γ hsh c c∈)
    where
```

<!--en-->
The hypothesis `hcl`{.Agda} is a conjunction of seven demands, one for each constructor that has a formula part: the tags 2, 3, 4, 6, 7, 8 and 9. Read by `closedAt-out`{.Agda}, its projections feed the three adapters below, which turn a shape witness into a peeled one. The first handles the binary connectives. Closure supplies the memberships of both subkeys, by `binSameClosed-out`{.Agda}, from the key equation `e`{.Agda} and the membership `c∈`{.Agda}.
<!--zh-->
假设 `hcl`{.Agda} 是七条要求的合取，每个带有公式部分的构造子一条：标签 2、3、4、6、7、8 和 9。经 `closedAt-out`{.Agda} 读出后，它的各个投影供给下面三个适配器，把形状见证转为剥离后的见证。第一个处理二元联结词。封闭性借 `binSameClosed-out`{.Agda}，从键的等式 `e`{.Agda} 与成员关系 `c∈`{.Agda} 提供两个子键的成员关系。
<!--ja-->
仮定 `hcl`{.Agda} は七つの要求の連言であり、論理式の部分をもつ構成子ごとに一つある。タグ 2、3、4、6、7、8、9 である。`closedAt-out`{.Agda} で読み出すと、その射影が次の三つのアダプタに渡され、それらは形の証人を剥がした後の証人に変える。最初は二項の結合子を扱う。閉性が、鍵の等式 `e`{.Agda} と所属 `c∈`{.Agda} から、`binSameClosed-out`{.Agda} によって二つの部分鍵の所属を与える。
<!--/-->

```agda
    bs : (k : ℕ) → ⟨ γ ⊨̃ binShapeAt C k (bothSameAt C) ⟩♯ → BinWit k noneB γ c
       → BinSame k c
    bs k h (N , (a , (b , (e , _)))) =
      N , (a , (b , (e , binSameClosed-out C k γ h c N a b c∈ e)))
```

<!--en-->
The second adapter handles the unbounded quantifiers, with the successor-arity subkey supplied by `unSuccClosed-out`{.Agda}.
<!--zh-->
第二个适配器处理无界量词，后继元数下的子键由 `unSuccClosed-out`{.Agda} 提供。
<!--ja-->
第二のアダプタは有界でない量化子を扱い、後者のアリティでの部分鍵は `unSuccClosed-out`{.Agda} が与える。
<!--/-->

```agda
    uz : (k : ℕ) → ⟨ γ ⊨̃ unShapeAt C k (oneSuccAt C) ⟩♯ → UnWit k noneU γ c
       → UnSucc k c
    uz k h (N , (a , (e , _))) =
      N , (a , (e , unSuccClosed-out C k γ h c N a c∈ e))
```

<!--en-->
The third adapter handles the bounded quantifiers. It keeps the relation `hr`{.Agda} that `a`{.Agda} is a term code, and adds the membership of the body's subkey from `binSuccClosed-out`{.Agda}.
<!--zh-->
第三个适配器处理有界量词。它保留 `a`{.Agda} 是词项码的关系 `hr`{.Agda}，并加上由 `binSuccClosed-out`{.Agda} 得到的公式体子键的成员关系。
<!--ja-->
第三のアダプタは有界量化子を扱う。`a`{.Agda} が項の符号であるという関係 `hr`{.Agda} を保ち、`binSuccClosed-out`{.Agda} による本体の部分鍵の所属を加える。
<!--/-->

```agda
    bz : (k : ℕ) → ⟨ γ ⊨̃ binShapeAt C k (succSndAt C) ⟩♯ → BinWit k (fstTm A) γ c
       → BinSucc k c
    bz k h (N , (a , (b , (e , hr)))) =
      N , (a , (b , (e , (hr , binSuccClosed-out C k γ h c N a b c∈ e))))
```

<!--en-->
The map `fill`{.Agda} applies the right adapter at each tag, by the same ten-fold nesting. It uses `sumMap id`{.Agda} for the tags that keep their witness, and the projection of `closedAt-out C γ hcl`{.Agda} that belongs to the tag for the others. The atomic tags have no formula part, so their witnesses are kept.
<!--zh-->
映射 `fill`{.Agda} 以同样的十重嵌套，在每个标签处应用合适的适配器。对保持见证的标签用 `sumMap id`{.Agda}，对其他标签用 `closedAt-out C γ hcl`{.Agda} 中属于该标签的投影。原子标签没有公式部分，所以它们的见证保持不变。
<!--ja-->
写像 `fill`{.Agda} は、同じ十重の入れ子で各タグに適切なアダプタを適用する。証人を保つタグには `sumMap id`{.Agda} を、ほかのタグにはそのタグに属する `closedAt-out C γ hcl`{.Agda} の射影を用いる。原子のタグには論理式の部分がないので、その証人は保たれる。
<!--/-->

```agda
    fill : ShapeWit A γ c → PeelWit c
    fill =
      sumMap id
      (sumMap id
```

<!--en-->
The binary connectives use the adapter `bs`{.Agda} with the first three projections of the closure hypothesis. Falsity also has no formula part and keeps its witness.
<!--zh-->
二元联结词用适配器 `bs`{.Agda}，配上封闭性假设的前三个投影。假同样没有公式部分，保持它的见证。
<!--ja-->
二項結合子は、閉性の仮定の最初の三つの射影とともにアダプタ `bs`{.Agda} を使う。偽にも論理式の部分はなく、その証人を保つ。
<!--/-->

```agda
      (sumMap (bs 2 (closedAt-out C γ hcl .fst))
      (sumMap (bs 3 (closedAt-out C γ hcl .snd .fst))
      (sumMap (bs 4 (closedAt-out C γ hcl .snd .snd .fst))
      (sumMap id
```

<!--en-->
The quantifiers use `uz`{.Agda} for the unbounded ones and `bz`{.Agda} for the bounded ones, with the remaining four projections. The last projection has no final `.fst`{.Agda}, because it is the last component of the conjunction.
<!--zh-->
量词中，无界的用 `uz`{.Agda}，有界的用 `bz`{.Agda}，配上其余四个投影。最后一个投影末尾没有 `.fst`{.Agda}，因为它是合取的最后一个分量。
<!--ja-->
量化子は、無界のものに `uz`{.Agda}、有界のものに `bz`{.Agda} を、残りの四つの射影とともに使う。最後の射影の末尾に `.fst`{.Agda} がないのは、それが連言の最後の成分だからである。
<!--/-->

```agda
      (sumMap (uz 6 (closedAt-out C γ hcl .snd .snd .snd .fst))
      (sumMap (uz 7 (closedAt-out C γ hcl .snd .snd .snd .snd .fst))
      (sumMap (bz 8 (closedAt-out C γ hcl .snd .snd .snd .snd .snd .fst))
      (bz 9 (closedAt-out C γ hcl .snd .snd .snd .snd .snd .snd))))))))))
```

</div>
</details>

<!--en-->
## The closure is shaped

The predicate is for recursions over codes, and such a recursion is handed an index set that must be closed, or its clauses constrain nothing, and shaped, or they admit junk. Closedness of the subformula closure was established in the chapter on closures. This is the other half, and it is the shorter one, because shapedness asks nothing about what a member drags in with it. We show that the subformula closure `clo f h φ`{.Agda} of a formula `φ`{.Agda} is shaped over any carrier containing the constants.

The module below fixes the alphabet, its map `f`{.Agda}, and the constructibility `h`{.Agda} of every constant.
<!--zh-->
## 闭包是良构的

这个谓词是为对码的递归而设的，这样的递归被交给一个下标集，下标集必须封闭，否则子句什么也约束不了；还必须良构，否则子句会放进杂项。子公式闭包的封闭性已在关于闭包的章节中建立。这是另一半，也是较短的一半，因为良构性对成员带进来的东西没有要求。我们证明：公式 `φ`{.Agda} 的子公式闭包 `clo f h φ`{.Agda}，在任何包含这些常元的载体上都是良构的。

下面的模块固定字母表、它的映射 `f`{.Agda}，以及每个常元的可构造性 `h`{.Agda}。
<!--ja-->
## 閉包は整形式である

この述語は符号についての再帰のためにあり、そのような再帰は添字の集合を渡される。その集合は閉じていなければ節が何も拘束せず、整形式でなければ節が余計なものを許す。部分論理式の閉包の閉性は、閉包についての章で示された。これはもう一方の半分で、短いほうである。整形式性は、要素が引き連れてくるものについては何も求めないからである。論理式 `φ`{.Agda} の部分論理式の閉包 `clo f h φ`{.Agda} が、定数を含む任意の台の上で整形式であることを示す。

次のモジュールは、アルファベット、その写像 `f`{.Agda}、そしてすべての定数の構成可能性 `h`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {K : Type ℓ} (f : K → V♯) (h : (k : K) → ⟨ isL (f k) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Four private helpers turn syntax into elements of `S`{.Agda}. The function `cd`{.Agda} sends a formula to its code paired with the proof `codeL`{.Agda} that the code is constructible.
<!--zh-->
四个私有辅助函数把语法变成 `S`{.Agda} 的元素。函数 `cd`{.Agda} 把公式送到它的码，配上码是可构造的证明 `codeL`{.Agda}。
<!--ja-->
四つの非公開の補助関数が、構文を `S`{.Agda} の要素にする。関数 `cd`{.Agda} は論理式を、その符号と、符号が構成可能であることの証明 `codeL`{.Agda} の組に送る。
<!--/-->

```agda
  private
    cd : ∀ {n} → Formula K n → S
    cd φ = VCode.⌜ mapFo f φ ⌝ , codeL f h φ
```

<!--en-->
The function `ct`{.Agda} does the same for terms, with `codeTmL`{.Agda}.
<!--zh-->
函数 `ct`{.Agda} 对词项做同样的事，用 `codeTmL`{.Agda}。
<!--ja-->
関数 `ct`{.Agda} は項について同じことを行い、`codeTmL`{.Agda} を用いる。
<!--/-->

```agda
    ct : ∀ {n} → Term K n → S
    ct t = VCode.⌜ mapTm f t ⌝ᵗ , codeTmL f h t
```

<!--en-->
The function `tw`{.Agda} gives the term witness of `ct t`{.Agda}: the term itself, with the equation by reflexivity, because the code of a term over the alphabet is already defined as `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda}.
<!--zh-->
函数 `tw`{.Agda} 给出 `ct t`{.Agda} 的词项见证：词项本身，等式由自反性给出，因为字母表上词项的码本来就定义为 `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda}。
<!--ja-->
関数 `tw`{.Agda} は `ct t`{.Agda} の項の証人を与える。項そのものと、反射律による等式である。アルファベット上の項の符号は、もともと `VCode.⌜ mapTm f t ⌝ᵗ`{.Agda} として定義されているからである。
<!--/-->

```agda
    tw : ∀ {n} (t : Term K n) → TmWit f n ((ct t) .fst)
    tw t = t , refl
```

<!--en-->
**Theorem** (`closureShaped`{.Agda}) Let `φ`{.Agda} be a formula, and let every constant of the alphabet lie in the carrier at `A`{.Agda}. Then, in the environment extended by the closure `clo f h φ`{.Agda}, the closure at position zero is shaped over the carrier at position `suc A`{.Agda}.
<!--zh-->
**定理** (`closureShaped`{.Agda}) 设 `φ`{.Agda} 是公式，且字母表中的每个常元都在位置 `A`{.Agda} 处的载体中。则在以闭包 `clo f h φ`{.Agda} 扩张的环境中，位置零处的闭包在位置 `suc A`{.Agda} 处的载体上是良构的。
<!--ja-->
**定理** (`closureShaped`{.Agda}) `φ`{.Agda} を論理式とし、アルファベットのすべての定数が位置 `A`{.Agda} の台にあるとする。このとき、閉包 `clo f h φ`{.Agda} で拡張した環境で、位置ゼロの閉包は位置 `suc A`{.Agda} の台の上で整形式である。
<!--/-->

```agda
  closureShaped : ∀ {n m} (φ : Formula K n) (A : Fin m) (γ : Vec S m)
                → ((k : K) → f k ∈ᵗ (lookup A γ) .fst)
                → ⟨ (clo f h φ ∷ γ) ⊨̃ shapedAt zero (suc A) ⟩♯
```

<!--en-->
**Proof** We apply `shaped-in`{.Agda}, so it suffices to give a shape witness for each member `c`{.Agda} of the closure. By `closure-inv`{.Agda} such a member is merely the key of a subformula `ψ`{.Agda}, with an equation `q`{.Agda}, and the helper `go`{.Agda} builds the witness from the constructor of `ψ`{.Agda}. The result is a sheaf existential, so `map♯`{.Agda} suffices.
<!--zh-->
**证明** 应用 `shaped-in`{.Agda}，所以只需对闭包的每个成员 `c`{.Agda} 给出形状见证。由 `closure-inv`{.Agda}，这样的成员仅仅是某个子公式 `ψ`{.Agda} 的键，带着等式 `q`{.Agda}，辅助函数 `go`{.Agda} 依据 `ψ`{.Agda} 的构造子构造见证。结果是层化存在量化，所以 `map♯`{.Agda} 就够了。
<!--ja-->
**証明** `shaped-in`{.Agda} を適用するので、閉包の各要素 `c`{.Agda} に形の証人を与えれば十分である。`closure-inv`{.Agda} により、そのような要素は等式 `q`{.Agda} とともに、ある部分論理式 `ψ`{.Agda} の鍵に単になっており、補助関数 `go`{.Agda} が `ψ`{.Agda} の構成子から証人を作る。結果は層化存在量化なので、`map♯`{.Agda} で足りる。
<!--/-->

```agda
  closureShaped φ A γ into = shaped-in zero (suc A) (clo f h φ ∷ γ)
    (λ c c∈ → map♯ (λ { (_ , ψ , q , _) → go ψ c q })
      (closure-inv f h φ (c .fst) c∈))
    where
```

<!--en-->
The analysis is on the constructor of `ψ`{.Agda} alone. The tag is computed from the constructor, not matched against, and the key of a named constructor already computes to the arity-tagged pair that the witness type asks for. So the equation in each witness is `q`{.Agda} itself.

What a tuple cannot compute is the term witness. A payload that holds a term code must be certified as one, and the certificate is `isTmAt-in`{.Agda} applied to the term that the constructor carries, with `tw`{.Agda} as the witness and the hypothesis `into`{.Agda} as the bound. The first helper states that the first part of a pair of terms is certified at the environment `b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda}.
<!--zh-->
分析只针对 `ψ`{.Agda} 的构造子。标签由构造子算出，而不是拿来匹配；具名构造子的键本来就算成见证类型所要求的带元数的标签对。所以每个见证中的等式就是 `q`{.Agda} 本身。

元组算不出来的是词项见证。载荷中的词项码必须被证明确是词项码，证书就是把 `isTmAt-in`{.Agda} 作用于构造子所带的词项，以 `tw`{.Agda} 为见证，以假设 `into`{.Agda} 为界。第一个辅助函数陈述：词项对的第一个部分在环境 `b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda} 中得到证明。
<!--ja-->
分析は `ψ`{.Agda} の構成子だけについて行う。タグは構成子から計算され、照合されるものではない。名前の付いた構成子の鍵は、証人の型が求めるアリティ付きタグの対にすでに計算される。したがって各証人の等式は `q`{.Agda} そのものである。

組が計算できないのは項の証人である。項の符号を収めるペイロードは、それが項の符号であると証明されなければならず、その証明書は、構成子が運ぶ項に `isTmAt-in`{.Agda} を適用したものである。証人は `tw`{.Agda}、上界は仮定 `into`{.Agda} である。最初の補助関数は、項の対の第一の部分が、環境 `b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda} で証明されることを述べる。
<!--/-->

```agda
    tm1 : ∀ {k} (t : Term K k) (b c : S)
        → ⟨ (b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ)
            ⊨̃ isTmAt (suc zero) (suc (suc zero))
                (suc (suc (suc (suc (suc A))))) ⟩♯
```

<!--en-->
The certificate applies `isTmAt-in`{.Agda} with the term witness `tw t`{.Agda}, the numeral entry `refl`{.Agda}, and the hypothesis `into`{.Agda} as the bound.
<!--zh-->
证书应用 `isTmAt-in`{.Agda}，以词项见证 `tw t`{.Agda}、数码项的 `refl`{.Agda} 和假设 `into`{.Agda} 为界。
<!--ja-->
証明書は `isTmAt-in`{.Agda} を適用し、項の証人 `tw t`{.Agda}、数項の要素についての `refl`{.Agda}、上界としての仮定 `into`{.Agda} を渡す。
<!--/-->

```agda
    tm1 {k} t b c = isTmAt-in f h (suc zero) (suc (suc zero))
      (suc (suc (suc (suc (suc A)))))
      (b ∷ ct t ∷ nn k ∷ c ∷ clo f h φ ∷ γ) k refl into (tw t)
```

<!--en-->
The second helper states the same for the second part of a pair of terms, at the environment `ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda}.
<!--zh-->
第二个辅助函数对词项对的第二个部分陈述同样的事，环境为 `ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda}。
<!--ja-->
第二の補助関数は、項の対の第二の部分について、環境 `ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ`{.Agda} で同じことを述べる。
<!--/-->

```agda
    tm0 : ∀ {k} (u : Term K k) (a c : S)
        → ⟨ (ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ)
            ⊨̃ isTmAt zero (suc (suc zero))
                (suc (suc (suc (suc (suc A))))) ⟩♯
```

<!--en-->
The certificate is the same application of `isTmAt-in`{.Agda}, now with `tw u`{.Agda}.
<!--zh-->
证书是同样的 `isTmAt-in`{.Agda} 应用，此时用 `tw u`{.Agda}。
<!--ja-->
証明書は同じ `isTmAt-in`{.Agda} の適用であり、今度は `tw u`{.Agda} を用いる。
<!--/-->

```agda
    tm0 {k} u a c = isTmAt-in f h zero (suc (suc zero))
      (suc (suc (suc (suc (suc A)))))
      (ct u ∷ a ∷ nn k ∷ c ∷ clo f h φ ∷ γ) k refl into (tw u)
```

<!--en-->
**Lemma** (`go`{.Agda}) For a subformula `ψ`{.Agda} and a set `c`{.Agda} equal to its key, the shape witness of `c`{.Agda} is found by splitting on the constructor of `ψ`{.Agda}. In each case the nesting of `inl`{.Agda} and `inr`{.Agda} selects the summand of the tag. The arity is `nn k`{.Agda}, and the parts are the codes `ct`{.Agda} or `cd`{.Agda} of the parts of `ψ`{.Agda}.
<!--zh-->
**引理** (`go`{.Agda}) 对子公式 `ψ`{.Agda} 和等于其键的集合 `c`{.Agda}，对 `ψ`{.Agda} 的构造子分情形，就找到 `c`{.Agda} 的形状见证。每种情形中，`inl`{.Agda} 与 `inr`{.Agda} 的嵌套选出该标签的加项。元数是 `nn k`{.Agda}，各部分是 `ψ`{.Agda} 各部分的码 `ct`{.Agda} 或 `cd`{.Agda}。
<!--ja-->
**補題** (`go`{.Agda}) 部分論理式 `ψ`{.Agda} と、その鍵に等しい集合 `c`{.Agda} について、`c`{.Agda} の形の証人は `ψ`{.Agda} の構成子で場合分けして見つかる。各場合で、`inl`{.Agda} と `inr`{.Agda} の入れ子がタグの項を選ぶ。アリティは `nn k`{.Agda} で、各部分は `ψ`{.Agda} の部分の符号 `ct`{.Agda} または `cd`{.Agda} である。
<!--/-->

```agda
    go : ∀ {k} (ψ : Formula K k) (c : S) → c .fst ≡ key f h ψ
       → ShapeWit (suc A) (clo f h φ ∷ γ) c
```

<!--en-->
**Proof** For the membership atom, the tag is 0 and both parts are terms, so the witness is in the first summand, with `tm1`{.Agda} for the first part and `tm0`{.Agda} for the second.
<!--zh-->
**证明** 对成员关系原子，标签是 0，两个部分都是词项，所以见证在第一个加项中，第一个部分用 `tm1`{.Agda}，第二个部分用 `tm0`{.Agda}。
<!--ja-->
**証明** 所属の原子ではタグは 0 で、二つの部分はどちらも項なので、証人は最初の項にあり、第一の部分に `tm1`{.Agda}、第二の部分に `tm0`{.Agda} を使う。
<!--/-->

```agda
    go {k} (t ∈̇ u) c q =
      inl (nn k , (ct t , (ct u , (q , (tm1 t (ct u) c , tm0 u (ct t) c)))))
```

<!--en-->
Equality is the same at tag 1, in the second summand.
<!--zh-->
等式原子同样，标签为 1，在第二个加项中。
<!--ja-->
等号の原子も同様で、タグは 1、第二の項にある。
<!--/-->

```agda
    go {k} (t ≐ u) c q =
      inr (inl
        (nn k , (ct t , (ct u , (q , (tm1 t (ct u) c , tm0 u (ct t) c))))))
```

<!--en-->
The binary connectives, at tags 2, 3 and 4, have formula codes as parts and no relation to check. The relation is the trivial one, whose proof is the identity `λ z → z`{.Agda}.
<!--zh-->
二元联结词的标签是 2、3、4，部分是公式码，无须检验关系。关系是平凡的那个，其证明是恒等函数 `λ z → z`{.Agda}。
<!--ja-->
二項の結合子はタグが 2、3、4 で、部分は論理式の符号であり、検査すべき関係はない。関係は自明なもので、その証明は恒等関数 `λ z → z`{.Agda} である。
<!--/-->

```agda
    go {k} (a ∧̇ b) c q = inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z)))))))
    go {k} (a ∨̇ b) c q =
      inr (inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z))))))))
    go {k} (a ⇒̇ b) c q =
      inr (inr (inr (inr (inl (nn k , (cd a , (cd b , (q , (λ z → z)))))))))
```

<!--en-->
Falsity, at tag 5, has the numeral zero as its payload. The witness is `nn 0`{.Agda} with the equation `numeralL-fst 0`{.Agda}, reversed, to show that its underlying set is the numeral.
<!--zh-->
`⊥̇`{.Agda} 的标签是 5，载荷是数码零。见证是 `nn 0`{.Agda} 配上反转后的等式 `numeralL-fst 0`{.Agda}，以表明它的[底层]{.gloss}集合就是那个数码。
<!--ja-->
`⊥̇`{.Agda} はタグ 5 で、ペイロードは数項の零である。証人は `nn 0`{.Agda} と、反転した等式 `numeralL-fst 0`{.Agda} であり、この等式はその基礎となる集合がその数項であることを示す。
<!--/-->

```agda
    go {k} ⊥̇ c q =
      inr (inr (inr (inr (inr (inl (nn k , (nn 0 , (q , sym (numeralL-fst 0)))))))))
```

<!--en-->
The unbounded quantifiers, at tags 6 and 7, have one formula code as payload and again no relation to check.
<!--zh-->
无界量词的标签是 6 与 7，载荷是一个公式码，同样无须检验关系。
<!--ja-->
有界でない量化子はタグが 6 と 7 で、ペイロードは一つの論理式の符号であり、やはり検査すべき関係はない。
<!--/-->

```agda
    go {k} (∃̇ a) c q =
      inr (inr (inr (inr (inr (inr (inl (nn k , (cd a , (q , (λ z → z))))))))))
    go {k} (∀̇ a) c q =
      inr (inr (inr (inr (inr (inr (inr (inl (nn k , (cd a , (q , (λ z → z)))))))))))
```

<!--en-->
The bounded quantifiers have a term code as first part and a formula code as second. At tag 8, the term part is certified by `tm1`{.Agda}.
<!--zh-->
有界量词的第一部分是词项码，第二部分是公式码。在标签 8 处，词项部分由 `tm1`{.Agda} 证明。
<!--ja-->
有界量化子は第一の部分が項の符号、第二の部分が論理式の符号である。タグ 8 では、項の部分を `tm1`{.Agda} で証明する。
<!--/-->

```agda
    go {k} (∀̇∈ t a) c q =
      inr (inr (inr (inr (inr (inr (inr (inr (inl
        (nn k , (ct t , (cd a , (q , tm1 t (cd a) c))))))))))))
```

<!--en-->
At tag 9, the last summand, the same certificate completes the case.
<!--zh-->
在标签 9 处，即最后一个加项，同样的证书完成这一情形。
<!--ja-->
最後の項であるタグ 9 でも、同じ証明書でこの場合が完成する。
<!--/-->

```agda
    go {k} (∃̇∈ t a) c q =
      inr (inr (inr (inr (inr (inr (inr (inr (inr
        (nn k , (ct t , (cd a , (q , tm1 t (cd a) c))))))))))))
```

</div>
</details>

<!--en-->
## Recap

The predicate `shapedAt`{.Agda} says that every member of a set is a key of one of the ten constructor shapes, with its term parts certified by `isTmAt`{.Agda}. It is read by `shaped-out`{.Agda} into a shape witness and built by `shaped-in`{.Agda} from one. Term codes are recovered by `isTmAt-decode`{.Agda}, using the surjectivity `Onto`{.Agda}, and built by `isTmAt-in`{.Agda}. The module `Peel`{.Agda} joins shapedness with closedness, so that `peel`{.Agda} hands back each member's parts together with the membership of its subkeys. Finally `closureShaped`{.Agda} shows that the subformula closure of a formula is shaped. Thus a recursion over codes may take the closure as its index set and read each member one constructor at a time.
<!--zh-->
## 回顾

谓词 `shapedAt`{.Agda} 说集合的每个成员都是十种构造子形状之一的键，其词项部分由 `isTmAt`{.Agda} 证明。`shaped-out`{.Agda} 把它读成形状见证，`shaped-in`{.Agda} 由形状见证构造它。词项码由 `isTmAt-decode`{.Agda} 借助满射性 `Onto`{.Agda} 恢复，由 `isTmAt-in`{.Agda} 构造。模块 `Peel`{.Agda} 把良构性与封闭性结合，于是 `peel`{.Agda} 交回每个成员的各部分及其子键的成员关系。最后，`closureShaped`{.Agda} 表明公式的子公式闭包是良构的。因此，对码的递归可以取闭包为下标集，一次一个构造子地读取每个成员。
<!--ja-->
## まとめ

述語 `shapedAt`{.Agda} は、集合の各要素が十種類の構成子の形のどれかの鍵であり、その項の部分が `isTmAt`{.Agda} で証明されていることを述べる。それは `shaped-out`{.Agda} によって形の証人として読まれ、`shaped-in`{.Agda} によって形の証人から作られる。項の符号は、全射性 `Onto`{.Agda} を用いて `isTmAt-decode`{.Agda} が復元し、`isTmAt-in`{.Agda} が作る。モジュール `Peel`{.Agda} は整形式性と閉性を結びつけ、`peel`{.Agda} が各要素の部分と、その部分鍵の所属をまとめて返す。最後に `closureShaped`{.Agda} が、論理式の部分論理式の閉包が整形式であることを示す。こうして、符号についての再帰は閉包を添字の集合に取り、各要素を一つずつ構成子ごとに読める。
<!--/-->
