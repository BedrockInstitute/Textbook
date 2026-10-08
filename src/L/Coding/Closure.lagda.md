```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Subcode-closed domains
<!--zh-->
# 对子码封闭的定义域
<!--ja-->
# 部分符号に閉じた定義域
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter defines `closedAt`{.Agda}, a formula stating that a set of keys contains, for each of its keys, the keys of the immediate subformulas that the constructor demands. It proves in both directions that satisfying `closedAt`{.Agda} is equivalent to the corresponding closure data about the set, which is the property that pins down the values of a satisfaction table where the clauses alone do not. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章定义 `closedAt`{.Agda}，这是一条公式，说一个键集中每个键所属构造子所要求的直接子公式的键也在其中。本章对两个方向证明：满足 `closedAt`{.Agda} 等价于集合上相应的封闭性数据；在仅靠各条子句无法确定满足关系表的取值时，正是这一性质把取值确定下来。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は論理式 `closedAt`{.Agda} を定義する。これは、鍵の集合に含まれる各鍵について、その構成子が要求する直接の部分式の鍵もその集合に含まれることを述べる。`closedAt`{.Agda} を満たすことが、集合についての対応する閉包データと同値であることを両方向に証明する。節だけでは充足関係表の値が定まらないとき、値を定めるのはこの性質である。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Closure {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; ∣_∣♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; _∧̇_; _⇒̇_; ∀̇_; ∀̇∈; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #_; sucV )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appAt; appAt-adequate )
open import L.Coding.Expressions {ℓ} Ω♯⁺r
  using ( arityTagAtL; arityTagAtL-adequate; arityTagPairAtL; arityTagPairAtL-adequate; sucAtL; sucAtL-adequate; sh; sh3; sh4 )
```

<!--en-->
## Keys and the closure demand

A satisfaction table records, beside each key, the set of environments that satisfy the coded formula, and a key is an arity paired with a code. For a compound formula, a clause relates the entry at its key to the entries at the keys of its immediate subformulas. Such a clause constrains the table only where the keys it consults carry entries. A table whose domain is a single compound key, with an arbitrary value stored there, therefore satisfies every compound clause, because the subformula keys carry no entries. What pins the value down is a property of the domain: for each of its keys, it must contain the keys that the constructor of that key demands.

A code is a tag `# k`{.Agda} paired with a payload, and a key pairs an arity `ar`{.Agda} with the code, so a key has the form `pr ar (pr (# k) p)`{.Agda}. The atoms (tags 0 and 1) and falsity (tag 5) have no subformula and demand nothing. The binary connectives (tags 2, 3 and 4) have two subformulas at the same arity, so they demand the keys `pr ar a`{.Agda} and `pr ar b`{.Agda}. The unbounded quantifiers (tags 6 and 7) bind a variable, so their subformula `a`{.Agda} lives at the successor arity, and they demand `pr (sucV ar) a`{.Agda}. For the bounded quantifiers (tags 8 and 9), the first payload component is a term and only the second component `b`{.Agda} is a subformula, again at the successor arity, so they demand `pr (sucV ar) b`{.Agda}. Seven constructors thus carry an obligation, and `closedAt`{.Agda} states all seven in one formula.

The formula is read in the constructible universe. The relation `x ∈ᵗ y`{.Agda} is membership in the hierarchy `𝒮ᵥ`{.Agda}, the elements of the carrier `S`{.Agda} are sets that come with a certificate of constructibility, and `_⊨_`{.Agda} is satisfaction in the restriction of `𝒮ᵥ`{.Agda} to the class `isL`{.Agda}, which is transitive by `isL-trans`{.Agda}. An environment is a vector of elements of `S`{.Agda}.
<!--zh-->
## 键与封闭性要求

满足关系表在每个键旁边记录满足所编码公式的环境之集，而键是一个元数与一个码配成的对。对于复合公式，一条子句把它的键处的条目与直接子公式的键处的条目联系起来。这样的子句只在它所查阅的键确有条目之处才起约束作用。因此，若表的定义域只有一个复合键，并在其中记下任意的取值，则每条复合子句都被满足，因为子公式的键处没有条目。真正确定取值的是定义域自身的一条性质：对其中每个键，定义域必须含有该键的构造子所要求的那些键。

码是标签 `# k`{.Agda} 与载荷配成的对，键则把元数 `ar`{.Agda} 与码配对，所以键的形状是 `pr ar (pr (# k) p)`{.Agda}。原子公式 (标签 0 和 1) 与假 (标签 5) 没有子公式，不提出任何要求。二元联结词 (标签 2、3、4) 有两个同元数的子公式，所以要求键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda}。无界量词 (标签 6 和 7) 约束一个变元，所以它的子公式 `a`{.Agda} 位于后继元数，要求键 `pr (sucV ar) a`{.Agda}。有界量词 (标签 8 和 9) 的载荷第一分量是词项，只有第二分量 `b`{.Agda} 是子公式，同样位于后继元数，因此要求键 `pr (sucV ar) b`{.Agda}。于是共有七个构造子带有要求，`closedAt`{.Agda} 用一条公式一次说出这七项。

这条公式在可构造宇宙中读出。`x ∈ᵗ y`{.Agda} 是[层级]{.term-ref #hierarchy} `𝒮ᵥ`{.Agda} 的成员关系，载体 `S`{.Agda} 的元素是带有可构造性证书的集合，而 `_⊨_`{.Agda} 是 `𝒮ᵥ`{.Agda} 限制在类 `isL`{.Agda} 上所得结构的满足关系，该类的传递性由 `isL-trans`{.Agda} 给出。环境是 `S`{.Agda} 的元素组成的向量。
<!--ja-->
## 鍵と閉包の要求

充足関係表は、各鍵の横に、符号化された論理式を充足する環境の集合を記録する。鍵は、アリティと符号を対にしたものである。複合的な論理式については、節がその鍵での項目を直接の部分式の鍵での項目と結びつける。このような節は、参照する鍵に実際に項目があるところでだけ表を制約する。したがって、定義域が一つの複合的な鍵だけからなり、そこに任意の値が記録された表は、すべての複合的な節を満たす。部分式の鍵には項目がないからである。値を定めるのは定義域そのものの性質、すなわち、各鍵について、その鍵の構成子が要求する鍵を定義域が含むことである。

符号はタグ `# k`{.Agda} とペイロードの対であり、鍵はアリティ `ar`{.Agda} と符号を対にしたものなので、鍵は `pr ar (pr (# k) p)`{.Agda} の形をもつ。原子論理式 (タグ 0 と 1) と偽 (タグ 5) は部分式をもたず、何も要求しない。二項結合子 (タグ 2、3、4) は同じアリティの二つの部分式をもつので、鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} を要求する。非有界の量化子 (タグ 6 と 7) は変数を束縛するので、その部分式 `a`{.Agda} は後者のアリティにあり、`pr (sucV ar) a`{.Agda} を要求する。有界量化子 (タグ 8 と 9) では、ペイロードの第一成分が項であり、部分式は第二成分 `b`{.Agda} だけで、やはり後者のアリティにあるので、`pr (sucV ar) b`{.Agda} を要求する。こうして七つの構成子が要求をもち、`closedAt`{.Agda} はその七つを一つの論理式で述べる。

この論理式は構成可能宇宙で読まれる。`x ∈ᵗ y`{.Agda} は階層 `𝒮ᵥ`{.Agda} の帰属関係であり、台 `S`{.Agda} の要素は構成可能性の証明書を伴う集合であり、`_⊨_`{.Agda} は `𝒮ᵥ`{.Agda} をクラス `isL`{.Agda} に制限した構造での充足関係である。このクラスの推移性は `isL-trans`{.Agda} が与える。環境は `S`{.Agda} の要素のベクトルである。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ using ( S )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## Frames for the two payload shapes

The demand "for every key of a given shape in the set, certain keys are in the set too" has the same quantifier structure for every constructor. Only the shape of the key and the demanded relation change. The shape depends on the number of payload components: two for the binary connectives and the bounded quantifiers, one for the unbounded quantifiers. We therefore write the quantifier structure twice, as frames that take the relation as a parameter, and obtain the seven clauses by instantiation.

Both frames quantify inside an environment of `n`{.Agda} positions, which the module below fixes, and extend it by the values they bind. The extended environment is addressed by de Bruijn indices counted from the innermost binder.
<!--zh-->
## 两种载荷形状的框架

要求「集合中每个给定形状的键，都伴随着某些也在集合中的键」，对每个构造子都有同样的量化结构，变化的只是键的形状和所要求的关系。形状取决于载荷分量的个数：二元联结词和有界量词有两个，无界量词有一个。因此我们把这个量化结构写两遍，作为以关系为参数的框架，七条子句则由实例化得到。

两个框架都在含 `n`{.Agda} 个位置的环境中量化，这个 `n`{.Agda} 由下面的模块固定，并用它们所约束的值来扩张环境。扩张后的环境用 de Bruijn 索引寻址，索引从最内层的约束子开始数。
<!--ja-->
## 二つのペイロードの形のためのフレーム

「集合に属する与えられた形の各鍵に対して、ある鍵もまた集合に属する」という要求は、どの構成子についても同じ量化の構造をもつ。変わるのは鍵の形と要求される関係だけである。形はペイロードの成分の個数で決まる。二項結合子と有界量化子では二つ、非有界の量化子では一つである。そこで、この量化の構造を、関係を引数にとるフレームとして二度書き、七つの節を具体化によって得る。

どちらのフレームも `n`{.Agda} 個の位置をもつ環境の中で量化する。この `n`{.Agda} は次のモジュールが固定する。フレームは自分が束縛する値で環境を拡張し、拡張された環境は最も内側の束縛子から数える de Bruijn 添字で指される。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
In the binary frame the extended environment is `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda}: the key `c`{.Agda}, its arity `ar`{.Agda} and its two payload components `a`{.Agda} and `b`{.Agda}, with `b`{.Agda} innermost, followed by the ambient environment `γ`{.Agda}. The extended environment has `4 + n`{.Agda} entries. We name its four positions once, in a private block, so that the frame and its readers refer to each slot by what it holds.
<!--zh-->
在二元框架中，扩张后的环境是 `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda}：键 `c`{.Agda}、它的元数 `ar`{.Agda}、两个载荷分量 `a`{.Agda} 与 `b`{.Agda}，其中 `b`{.Agda} 最靠内，后面是外围环境 `γ`{.Agda}。扩张后的环境有 `4 + n`{.Agda} 项。我们在一个私有块中把它的四个位置各命名一次，使框架及其读取引理按各位置所存之物来指称它们。
<!--ja-->
二項のフレームでは、拡張された環境は `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda} である。鍵 `c`{.Agda}、そのアリティ `ar`{.Agda}、二つのペイロードの成分 `a`{.Agda} と `b`{.Agda} が並び、`b`{.Agda} が最も内側にあり、その後に外側の環境 `γ`{.Agda} が続く。拡張された環境は `4 + n`{.Agda} 個の項目をもつ。この四つの位置を private ブロックの中で一度だけ名づけ、フレームとその読み取りの補題が各スロットをそこに入っているものによって指すようにする。
<!--/-->

```agda
  private
    c4 n4 a4 b4 : Fin (4 + n)
```

<!--en-->
Counted from the innermost binder, `b4`{.Agda} is `zero`{.Agda}, `a4`{.Agda} is `suc zero`{.Agda}, the arity slot `n4`{.Agda} is the position two and the key slot `c4`{.Agda} is the position three.
<!--zh-->
从最内层的约束子数起，`b4`{.Agda} 是 `zero`{.Agda}，`a4`{.Agda} 是 `suc zero`{.Agda}，元数的位置 `n4`{.Agda} 是第二位，键的位置 `c4`{.Agda} 是第三位。
<!--ja-->
最も内側の束縛子から数えると、`b4`{.Agda} は `zero`{.Agda}、`a4`{.Agda} は `suc zero`{.Agda}、アリティの位置 `n4`{.Agda} は二番目、鍵の位置 `c4`{.Agda} は三番目である。
<!--/-->

```agda
    c4 = suc (suc (suc zero))
    n4 = suc (suc zero)
    a4 = suc zero
    b4 = zero
```

<!--en-->
The unary frame binds one slot fewer, so its extended environment is `a ∷ ar ∷ c ∷ γ`{.Agda} with `3 + n`{.Agda} entries. Its payload `a3`{.Agda} is `zero`{.Agda}, the arity `n3`{.Agda} is `suc zero`{.Agda} and the key `c3`{.Agda} is the position two.
<!--zh-->
一元框架少约束一个位置，所以它扩张后的环境是 `a ∷ ar ∷ c ∷ γ`{.Agda}，有 `3 + n`{.Agda} 项。它的载荷 `a3`{.Agda} 是 `zero`{.Agda}，元数 `n3`{.Agda} 是 `suc zero`{.Agda}，键 `c3`{.Agda} 是第二位。
<!--ja-->
一項のフレームは束縛するスロットが一つ少ないので、拡張された環境は `a ∷ ar ∷ c ∷ γ`{.Agda} で、`3 + n`{.Agda} 個の項目をもつ。そのペイロード `a3`{.Agda} は `zero`{.Agda}、アリティ `n3`{.Agda} は `suc zero`{.Agda}、鍵 `c3`{.Agda} は二番目の位置である。
<!--/-->

```agda
    c3 n3 a3 : Fin (3 + n)
    c3 = suc (suc zero)
    n3 = suc zero
    a3 = zero
```

<!--en-->
**Definition** (`binShapeAt`{.Agda}) The binary frame `binShapeAt C k rel`{.Agda} is the closure demand with its relation left open. For every key `c`{.Agda} in the set at `C`{.Agda} and all `ar`{.Agda}, `a`{.Agda} and `b`{.Agda}, if `c`{.Agda} has arity `ar`{.Agda}, tag `k`{.Agda} and payload components `a`{.Agda} and `b`{.Agda}, then `rel`{.Agda} holds in the extended environment. The shape test is the reader `arityTagPairAtL`{.Agda}.
<!--zh-->
**定义** (`binShapeAt`{.Agda}) 二元框架 `binShapeAt C k rel`{.Agda} 是留着关系未定的封闭性要求。对 `C`{.Agda} 处集合中的每个键 `c`{.Agda} 以及所有的 `ar`{.Agda}、`a`{.Agda}、`b`{.Agda}，若 `c`{.Agda} 的元数是 `ar`{.Agda}、标签是 `k`{.Agda}、载荷分量是 `a`{.Agda} 与 `b`{.Agda}，则 `rel`{.Agda} 在扩张后的环境中成立。形状的检验由读式 `arityTagPairAtL`{.Agda} 完成。
<!--ja-->
**定義** (`binShapeAt`{.Agda}) 二項のフレーム `binShapeAt C k rel`{.Agda} は、関係を未定のまま残した閉包の要求である。`C`{.Agda} にある集合の各鍵 `c`{.Agda} と、すべての `ar`{.Agda}、`a`{.Agda}、`b`{.Agda} について、`c`{.Agda} のアリティが `ar`{.Agda}、タグが `k`{.Agda}、ペイロードの成分が `a`{.Agda} と `b`{.Agda} であるなら、`rel`{.Agda} が拡張された環境で成り立つ。形の検査は読解式 `arityTagPairAtL`{.Agda} が行う。
<!--/-->

```agda
  binShapeAt : Fin n → ℕ → Formula S (4 + n) → Formula S n
```

<!--en-->
The outer quantifier is bounded by the set at `C`{.Agda}, so only keys of the set are inspected. The three unbounded quantifiers then bind `ar`{.Agda}, `a`{.Agda} and `b`{.Agda} in this order, which makes `b`{.Agda} innermost as the slot names above expect. The relation `rel`{.Agda} is a parameter, and each clause supplies its own.
<!--zh-->
最外层的量词以 `C`{.Agda} 处的集合为界，所以只检查集合中的键。三个无界量词随后依次约束 `ar`{.Agda}、`a`{.Agda}、`b`{.Agda}，使 `b`{.Agda} 最靠内，与上面的位置命名一致。关系 `rel`{.Agda} 是参数，每条子句各自给出自己的关系。
<!--ja-->
最も外側の量化子は `C`{.Agda} の集合で有界であり、したがって集合の鍵だけが調べられる。続く三つの非有界量化子が `ar`{.Agda}、`a`{.Agda}、`b`{.Agda} をこの順に束縛するので、上のスロット名が想定するとおり `b`{.Agda} が最も内側になる。関係 `rel`{.Agda} は引数であり、各節が自分の関係を与える。
<!--/-->

```agda
  binShapeAt C k rel =
    ∀̇∈ (var C) (∀̇ (∀̇ (∀̇ ( arityTagPairAtL c4 n4 k a4 b4 ⇒̇ rel))))
```

<!--en-->
**Definition** (`unShapeAt`{.Agda}) The unary frame `unShapeAt C k rel`{.Agda} is the same demand for a payload with one component. It uses the reader `arityTagAtL`{.Agda} in place of the pair reader.
<!--zh-->
**定义** (`unShapeAt`{.Agda}) 一元框架 `unShapeAt C k rel`{.Agda} 是对只有一个分量的载荷提出的同一要求。它用读式 `arityTagAtL`{.Agda} 代替成对的读式。
<!--ja-->
**定義** (`unShapeAt`{.Agda}) 一項のフレーム `unShapeAt C k rel`{.Agda} は、成分が一つのペイロードに対する同じ要求である。対の読解式の代わりに読解式 `arityTagAtL`{.Agda} を用いる。
<!--/-->

```agda
  unShapeAt : Fin n → ℕ → Formula S (3 + n) → Formula S n
```

<!--en-->
Here the quantifier bounded by the set at `C`{.Agda} is followed by two unbounded quantifiers, for `ar`{.Agda} and `a`{.Agda}, so the extended environment has three entries.
<!--zh-->
这里以 `C`{.Agda} 处集合为界的量词后面跟着两个无界量词，分别约束 `ar`{.Agda} 与 `a`{.Agda}，所以扩张后的环境有三项。
<!--ja-->
ここでは `C`{.Agda} の集合で有界な量化子の後に、`ar`{.Agda} と `a`{.Agda} のための二つの非有界量化子が続くので、拡張された環境は三つの項目をもつ。
<!--/-->

```agda
  unShapeAt C k rel =
    ∀̇∈ (var C) (∀̇ (∀̇ ( arityTagAtL c3 n3 k a3 ⇒̇ rel)))
```

<!--en-->
## Reading a frame

A satisfied frame is a function, and the first two lemmas apply it to a concrete key. The shape test is a satisfaction in the model, whereas a consumer holds an equation between underlying sets, so the adequacy of the shape reader converts one into the other.

**Lemma** (`binShape-out`{.Agda}) Suppose that the environment `γ`{.Agda} satisfies the binary frame `binShapeAt C k rel`{.Agda}, for an arbitrary relation `rel`{.Agda}, and let `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} and `b`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
## 读取框架

被满足的框架是一个函数，前两条引理把它作用到一个具体的键上。形状的检验是模型中的满足关系，而使用者手中握有的是[底层]{.gloss}集合之间的等式，所以由形状读式的充分性把一个换成另一个。

**引理** (`binShape-out`{.Agda}) 设环境 `γ`{.Agda} 满足二元框架 `binShapeAt C k rel`{.Agda}，其中 `rel`{.Agda} 是任意关系，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
## フレームを読む

充足されたフレームは関数であり、最初の二つの補題はそれを具体的な鍵に適用する。形の検査はモデルでの充足であるのに対し、利用者の手にあるのは基礎となる集合の間の等式なので、形の読解式の妥当性が一方を他方に変換する。

**補題** (`binShape-out`{.Agda}) 環境 `γ`{.Agda} が二項のフレーム `binShapeAt C k rel`{.Agda} を任意の関係 `rel`{.Agda} について充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  binShape-out : (C : Fin n) (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k rel ⟩♯
    → (c ar a b : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and its underlying set is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, then the relation `rel`{.Agda} holds in the extended environment `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda}.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且它的[底层]{.gloss}集合是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键，则关系 `rel`{.Agda} 在扩张后的环境 `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda} 中成立。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、その基礎となる集合がアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵であるなら、関係 `rel`{.Agda} は拡張された環境 `b ∷ a ∷ ar ∷ c ∷ γ`{.Agda} で成り立つ。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → ⟨ (b ∷ a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯
```

<!--en-->
**Proof** Apply the satisfied frame `h`{.Agda} to `c`{.Agda}, its membership `c∈`{.Agda} and the components `ar`{.Agda}, `a`{.Agda}, `b`{.Agda}. What remains is the premise of the implication, that the shape reader holds in the extended environment. It is obtained by transporting the equation `shape`{.Agda} backwards along `arityTagPairAtL-adequate`{.Agda}, which identifies satisfaction of the shape reader with an equation between underlying sets.
<!--zh-->
**证明** 把被满足的框架 `h`{.Agda} 作用于 `c`{.Agda}、它的成员关系 `c∈`{.Agda} 以及分量 `ar`{.Agda}、`a`{.Agda}、`b`{.Agda}。剩下的是蕴含的前提，即形状读式在扩张后的环境中成立。把等式 `shape`{.Agda} 沿 `arityTagPairAtL-adequate`{.Agda} 反向传输就得到它，该充分性定理把形状读式的满足关系等同于[底层]{.gloss}集合之间的等式。
<!--ja-->
**証明** 充足されたフレーム `h`{.Agda} を `c`{.Agda}、その帰属 `c∈`{.Agda}、成分 `ar`{.Agda}、`a`{.Agda}、`b`{.Agda} に適用する。残るのは含意の前提、すなわち形の読解式が拡張された環境で成り立つことである。これは等式 `shape`{.Agda} を `arityTagPairAtL-adequate`{.Agda} に沿って逆向きに輸送して得られる。この妥当性定理は、形の読解式の充足を基礎となる集合の間の等式と同一視する。
<!--/-->

```agda
  binShape-out C k rel γ h c ar a b c∈ shape =
    h c c∈ ar a b
      (subst ⟨_⟩♯ (sym (arityTagPairAtL-adequate c4 n4 k a4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)))
        shape)
```

<!--en-->
**Lemma** (`unShape-out`{.Agda}) The unary frame is read in the same way. Suppose that `γ`{.Agda} satisfies `unShapeAt C k rel`{.Agda}, and let `c`{.Agda}, `ar`{.Agda} and `a`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
**引理** (`unShape-out`{.Agda}) 一元框架以同样的方式读取。设 `γ`{.Agda} 满足 `unShapeAt C k rel`{.Agda}，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**補題** (`unShape-out`{.Agda}) 一項のフレームも同じように読む。`γ`{.Agda} が `unShapeAt C k rel`{.Agda} を充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  unShape-out : (C : Fin n) (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k rel ⟩♯
    → (c ar a : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, then `rel`{.Agda} holds in the extended environment `a ∷ ar ∷ c ∷ γ`{.Agda}.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键，则 `rel`{.Agda} 在扩张后的环境 `a ∷ ar ∷ c ∷ γ`{.Agda} 中成立。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵であるなら、`rel`{.Agda} は拡張された環境 `a ∷ ar ∷ c ∷ γ`{.Agda} で成り立つ。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → ⟨ (a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯
```

<!--en-->
**Proof** The argument is the one for `binShape-out`{.Agda}, with `arityTagAtL-adequate`{.Agda} converting the equation `shape`{.Agda} into the satisfaction of the unary shape reader.
<!--zh-->
**证明** 论证与 `binShape-out`{.Agda} 相同，由 `arityTagAtL-adequate`{.Agda} 把等式 `shape`{.Agda} 转换成一元形状读式的满足关系。
<!--ja-->
**証明** 議論は `binShape-out`{.Agda} と同じで、`arityTagAtL-adequate`{.Agda} が等式 `shape`{.Agda} を一項の形の読解式の充足に変換する。
<!--/-->

```agda
  unShape-out C k rel γ h c ar a c∈ shape =
    h c c∈ ar a
      (subst ⟨_⟩♯ (sym (arityTagAtL-adequate c3 n3 k a3 (a ∷ ar ∷ c ∷ γ))) shape)
```

<!--en-->
## The relations a frame can demand

A frame leaves open the relation that must hold in its extended environment. The seven clauses need three relations, and a fourth completes the family. Each relation is a formula in the extended environment of its frame. The set at `C`{.Agda} sits at the position `sh4 C`{.Agda} in the binary case and `sh3 C`{.Agda} in the unary case, which shift it past the bound slots, and `appAt f x y`{.Agda} says that the pair of the values at `x`{.Agda} and `y`{.Agda} belongs to the set at `f`{.Agda}.

**Construction** (`bothSameAt`{.Agda} `oneSameAt`{.Agda})

- `bothSameAt`{.Agda} demands both subformula keys at the arity `n4`{.Agda} of the key, with the payloads `a4`{.Agda} and `b4`{.Agda}.
- `oneSameAt`{.Agda} demands the one subformula key at the arity `n3`{.Agda}, with the payload `a3`{.Agda}. No constructor has a single subformula at the same arity, so none of the seven clauses uses it.
<!--zh-->
## 框架可以要求的关系

框架留着扩张后的环境中必须成立的关系未定。七条子句需要三种关系，第四种使这一族完整。每种关系都是其框架扩张后的环境中的一条公式。`C`{.Agda} 处的集合在二元情形位于位置 `sh4 C`{.Agda}，在一元情形位于 `sh3 C`{.Agda}，这两个位移把它移到被约束的位置之外；`appAt f x y`{.Agda} 说 `x`{.Agda} 与 `y`{.Agda} 处的值所成的对属于 `f`{.Agda} 处的集合。

**构造** (`bothSameAt`{.Agda} `oneSameAt`{.Agda})

- `bothSameAt`{.Agda} 要求两个子公式的键都在，它们的元数是键的元数 `n4`{.Agda}，载荷分别是 `a4`{.Agda} 与 `b4`{.Agda}。
- `oneSameAt`{.Agda} 要求那个子公式的键在，它的元数是 `n3`{.Agda}，载荷是 `a3`{.Agda}。没有任何构造子在同一元数上恰有一个子公式，所以七条子句都不用它。
<!--ja-->
## フレームが要求できる関係

フレームは、拡張された環境で成り立つべき関係を未定のまま残す。七つの節には三つの関係が必要で、四つ目がその族を完成させる。各関係は、そのフレームの拡張された環境における論理式である。`C`{.Agda} の集合は、二項の場合は位置 `sh4 C`{.Agda}、一項の場合は `sh3 C`{.Agda} にあり、これらのずらしが集合を束縛されたスロットの外へ移す。`appAt f x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の値の対が `f`{.Agda} の集合に属することを述べる。

**構成** (`bothSameAt`{.Agda} `oneSameAt`{.Agda})

- `bothSameAt`{.Agda} は、二つの部分式の鍵がともにあることを要求する。そのアリティは鍵のアリティ `n4`{.Agda} であり、ペイロードはそれぞれ `a4`{.Agda} と `b4`{.Agda} である。
- `oneSameAt`{.Agda} は、一つの部分式の鍵があることを要求する。そのアリティは `n3`{.Agda}、ペイロードは `a3`{.Agda} である。同じアリティに部分式をちょうど一つもつ構成子はないので、七つの節はどれもこれを使わない。
<!--/-->

```agda
  bothSameAt : Fin n → Formula S (4 + n)
  bothSameAt C = appAt (sh4 C) n4 a4 ∧̇ appAt (sh4 C) n4 b4

  oneSameAt : Fin n → Formula S (3 + n)
  oneSameAt C = appAt (sh3 C) n3 a3
```

<!--en-->
The other two relations raise the arity. The successor is supplied by an existential quantifier over the model: the new bound variable at position `zero`{.Agda} is the successor of the arity, by `sucAtL`{.Agda}, and its pair with the payload belongs to the set.

**Construction** (`oneSuccAt`{.Agda} `succSndAt`{.Agda})

- `oneSuccAt`{.Agda} demands the key of the successor arity with the payload `a3`{.Agda}, for the unbounded quantifiers.
- `succSndAt`{.Agda} demands the key of the successor arity with the payload `b4`{.Agda}, the second component, for the bounded quantifiers, whose first component is a term.
<!--zh-->
另外两种关系抬高元数。后继由模型上的存在量词给出：位置 `zero`{.Agda} 处的新约束变元是元数的后继 (由 `sucAtL`{.Agda} 保证)，并且它与载荷所成的对属于该集合。

**构造** (`oneSuccAt`{.Agda} `succSndAt`{.Agda})

- `oneSuccAt`{.Agda} 用于无界量词，要求后继元数下载荷为 `a3`{.Agda} 的键在集合中。
- `succSndAt`{.Agda} 用于有界量词，要求后继元数下载荷为 `b4`{.Agda}，即第二分量的键在集合中，因为有界量词的第一分量是词项。
<!--ja-->
残る二つの関係はアリティを上げる。後者はモデル上の存在量化子で与えられる。位置 `zero`{.Agda} にある新しい束縛変数は、`sucAtL`{.Agda} によりアリティの後者であり、それとペイロードの対は集合に属する。

**構成** (`oneSuccAt`{.Agda} `succSndAt`{.Agda})

- `oneSuccAt`{.Agda} は非有界量化子のためのもので、後者のアリティでペイロードが `a3`{.Agda} の鍵が集合にあることを要求する。
- `succSndAt`{.Agda} は有界量化子のためのもので、後者のアリティでペイロードが `b4`{.Agda}、すなわち第二成分の鍵が集合にあることを要求する。有界量化子の第一成分は項だからである。
<!--/-->

```agda
  oneSuccAt : Fin n → Formula S (3 + n)
  oneSuccAt C = ∃̇ (sucAtL (suc n3) zero ∧̇ appAt (suc (sh3 C)) zero (suc a3))

  succSndAt : Fin n → Formula S (4 + n)
  succSndAt C = ∃̇ (sucAtL (suc n4) zero ∧̇ appAt (suc (sh4 C)) zero (suc b4))
```

<!--en-->
## Reading the clauses

A consumer reads a satisfied clause as plain membership data. Each of the four readers below applies a frame elimination to a concrete key and then converts the satisfaction of the relation into a membership in the set, by the adequacy of `appAt`{.Agda}. The two readers for the successor arity must also eliminate the existential quantifier.

**Lemma** (`binSameClosed-out`{.Agda}) Suppose that `γ`{.Agda} satisfies the clause `binShapeAt C k (bothSameAt C)`{.Agda}, and let `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} and `b`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
## 读取子句

使用者把被满足的子句读成朴素的成员关系数据。下面四个读取引理，每一个都对一个具体的键用一次框架的消去，再由 `appAt`{.Agda} 的充分性把关系的满足转换成属于集合的成员关系。两个后继元数的读取引理还必须消去存在量词。

**引理** (`binSameClosed-out`{.Agda}) 设 `γ`{.Agda} 满足子句 `binShapeAt C k (bothSameAt C)`{.Agda}，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
## 節を読む

利用者は、充足された節を素朴な帰属関係のデータとして読む。以下の四つの読み取りの補題は、それぞれ具体的な鍵にフレームの除去を一度適用し、`appAt`{.Agda} の妥当性によって関係の充足を集合への帰属に変換する。後者のアリティの二つの補題は、存在量化子の除去もしなければならない。

**補題** (`binSameClosed-out`{.Agda}) `γ`{.Agda} が節 `binShapeAt C k (bothSameAt C)`{.Agda} を充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  binSameClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
    → (c ar a b : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, then both subformula keys `pr ar a`{.Agda} and `pr ar b`{.Agda} belong to the set at `C`{.Agda}, as underlying sets.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键，则两个子公式的键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda}，作为[底层]{.gloss}集合，都属于 `C`{.Agda} 处的集合。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵であるなら、二つの部分式の鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} は、基礎となる集合として、どちらも `C`{.Agda} の集合に属する。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
    × pr (ar .fst) (b .fst) ∈ᵗ (lookup C γ) .fst
```

<!--en-->
**Proof** The frame elimination `binShape-out`{.Agda} gives the relation `bothSameAt C`{.Agda} in the extended environment `δ`{.Agda}. Call this proof `r`{.Agda}. It is a pair, and `appAt-adequate`{.Agda} converts each component into the membership of the pair of the arity with the payload.
<!--zh-->
**证明** 框架的消去 `binShape-out`{.Agda} 给出关系 `bothSameAt C`{.Agda} 在扩张后的环境 `δ`{.Agda} 中成立。把这个证明记作 `r`{.Agda}。它是一个对，`appAt-adequate`{.Agda} 把它的两个分量各自转换成元数与载荷所成之对的成员关系。
<!--ja-->
**証明** フレームの除去 `binShape-out`{.Agda} は、関係 `bothSameAt C`{.Agda} が拡張された環境 `δ`{.Agda} で成り立つことを与える。この証明を `r`{.Agda} と呼ぶ。これは対であり、`appAt-adequate`{.Agda} がその各成分を、アリティとペイロードの対の帰属関係に変換する。
<!--/-->

```agda
  binSameClosed-out C k γ h c ar a b c∈ shape =
      subst ⟨_⟩♯ (appAt-adequate (sh4 C) n4 a4 δ) (r .fst)
    , subst ⟨_⟩♯ (appAt-adequate (sh4 C) n4 b4 δ) (r .snd)
    where
```

<!--en-->
Here `δ`{.Agda} is the extended environment of the frame, and `r`{.Agda} is the frame elimination at the relation `bothSameAt C`{.Agda}.
<!--zh-->
这里 `δ`{.Agda} 是框架扩张后的环境，`r`{.Agda} 是关系 `bothSameAt C`{.Agda} 处的框架消去。
<!--ja-->
ここで `δ`{.Agda} はフレームの拡張された環境であり、`r`{.Agda} は関係 `bothSameAt C`{.Agda} でのフレームの除去である。
<!--/-->

```agda
    δ : Vec S (4 + n)
    δ = b ∷ a ∷ ar ∷ c ∷ γ
    r = binShape-out C k (bothSameAt C) γ h c ar a b c∈ shape
```

<!--en-->
**Lemma** (`unSameClosed-out`{.Agda}) The unary frame at the relation `oneSameAt`{.Agda} is read in the same way, with one subformula key. Suppose that `γ`{.Agda} satisfies `unShapeAt C k (oneSameAt C)`{.Agda}, and let `c`{.Agda}, `ar`{.Agda} and `a`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
**引理** (`unSameClosed-out`{.Agda}) 一元框架在关系 `oneSameAt`{.Agda} 处以同样的方式读取，只是只有一个子公式的键。设 `γ`{.Agda} 满足 `unShapeAt C k (oneSameAt C)`{.Agda}，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**補題** (`unSameClosed-out`{.Agda}) 関係 `oneSameAt`{.Agda} での一項のフレームも同じように読む。部分式の鍵は一つである。`γ`{.Agda} が `unShapeAt C k (oneSameAt C)`{.Agda} を充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  unSameClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k (oneSameAt C) ⟩♯
    → (c ar a : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, then the subformula key `pr ar a`{.Agda} belongs to the set at `C`{.Agda}.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键，则子公式的键 `pr ar a`{.Agda} 属于 `C`{.Agda} 处的集合。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵であるなら、部分式の鍵 `pr ar a`{.Agda} は `C`{.Agda} の集合に属する。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
```

<!--en-->
**Proof** The relation `oneSameAt C`{.Agda} is a single application, so `appAt-adequate`{.Agda} converts the result of `unShape-out`{.Agda} directly into the required membership.
<!--zh-->
**证明** 关系 `oneSameAt C`{.Agda} 只是一个作用，所以 `appAt-adequate`{.Agda} 直接把 `unShape-out`{.Agda} 的结果转换成所需的成员关系。
<!--ja-->
**証明** 関係 `oneSameAt C`{.Agda} は一つの適用だけなので、`appAt-adequate`{.Agda} が `unShape-out`{.Agda} の結果をそのまま求める帰属関係に変換する。
<!--/-->

```agda
  unSameClosed-out C k γ h c ar a c∈ shape =
    subst ⟨_⟩♯ (appAt-adequate (sh3 C) n3 a3 (a ∷ ar ∷ c ∷ γ))
      (unShape-out C k (oneSameAt C) γ h c ar a c∈ shape)
```

<!--en-->
**Lemma** (`unSuccClosed-out`{.Agda}) For the unbounded quantifiers, the required key has the successor arity. Suppose that `γ`{.Agda} satisfies `unShapeAt C k (oneSuccAt C)`{.Agda}, and let `c`{.Agda}, `ar`{.Agda} and `a`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
**引理** (`unSuccClosed-out`{.Agda}) 对无界量词，所要求的键带有后继元数。设 `γ`{.Agda} 满足 `unShapeAt C k (oneSuccAt C)`{.Agda}，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**補題** (`unSuccClosed-out`{.Agda}) 非有界量化子では、求める鍵は後者のアリティをもつ。`γ`{.Agda} が `unShapeAt C k (oneSuccAt C)`{.Agda} を充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  unSuccClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯
    → (c ar a : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, then the key `pr (sucV ar) a`{.Agda}, which has the successor of the arity `ar`{.Agda}, belongs to the set at `C`{.Agda}.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键，则带有 `ar`{.Agda} 的后继元数的键 `pr (sucV ar) a`{.Agda} 属于 `C`{.Agda} 处的集合。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵であるなら、`ar`{.Agda} の後者をアリティとする鍵 `pr (sucV ar) a`{.Agda} は `C`{.Agda} の集合に属する。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
    → pr (sucV (ar .fst)) (a .fst) ∈ᵗ (lookup C γ) .fst
```

<!--en-->
**Proof** The frame elimination `unShape-out`{.Agda} gives the relation `oneSuccAt C`{.Agda}, a sheaf existential: there is an element `t`{.Agda} that is the successor of the arity and whose pair with `a`{.Agda} belongs to the set. The goal `target`{.Agda} is a membership, a null proposition, so `recΩ`{.Agda} eliminates the existential without choosing a witness.
<!--zh-->
**证明** 框架的消去 `unShape-out`{.Agda} 给出关系 `oneSuccAt C`{.Agda}，它是一个层化存在量化：存在元素 `t`{.Agda}，它是元数的后继，并且它与 `a`{.Agda} 所成之对属于该集合。目标 `target`{.Agda} 是一个成员关系，即零化命题，所以 `recΩ`{.Agda} 可以消去这个存在量化而无须选出见证。
<!--ja-->
**証明** フレームの除去 `unShape-out`{.Agda} は関係 `oneSuccAt C`{.Agda} を与える。これは層化存在量化であり、アリティの後者であって、`a`{.Agda} との対が集合に属するような要素 `t`{.Agda} が存在する。ゴール `target`{.Agda} は帰属関係、すなわち零化命題なので、`recΩ`{.Agda} は証拠を選ばずにこの存在量化を除去できる。
<!--/-->

```agda
  unSuccClosed-out C k γ h c ar a c∈ shape =
    recΩ target
```

<!--en-->
For a witness `t`{.Agda}, its first certificate says, by `sucAtL-adequate`{.Agda}, that the underlying set of `t`{.Agda} is `sucV (ar .fst)`{.Agda}. Its second certificate, converted by `appAt-adequate`{.Agda}, places the pair of that underlying set with `a`{.Agda} in the set at `C`{.Agda}. Transporting the second along the first gives the goal.
<!--zh-->
对一个见证 `t`{.Agda}，它的第一个证书由 `sucAtL-adequate`{.Agda} 说明 `t`{.Agda} 的[底层]{.gloss}集合是 `sucV (ar .fst)`{.Agda}。它的第二个证书经 `appAt-adequate`{.Agda} 转换后，把该[底层]{.gloss}集合与 `a`{.Agda} 所成之对放进 `C`{.Agda} 处的集合。沿第一个证书传输第二个，就得到目标。
<!--ja-->
証拠 `t`{.Agda} について、その第一の証明書は `sucAtL-adequate`{.Agda} により、`t`{.Agda} の基礎となる集合が `sucV (ar .fst)`{.Agda} であることを述べる。第二の証明書は `appAt-adequate`{.Agda} で変換されて、その基礎となる集合と `a`{.Agda} の対を `C`{.Agda} の集合に入れる。第二を第一に沿って輸送するとゴールが得られる。
<!--/-->

```agda
      (λ t →
        subst (λ w → pr w (a .fst) ∈ᵗ (lookup C γ) .fst)
          (subst ⟨_⟩♯ (sucAtL-adequate (suc n3) zero (t .fst ∷ δ)) (t .snd .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (sh3 C)) zero (suc a3) (t .fst ∷ δ)) (t .snd .snd)))
```

<!--en-->
The existential comes from the frame elimination at the same key.
<!--zh-->
这个存在量化来自在同一个键上作框架消去。
<!--ja-->
この存在量化は、同じ鍵でのフレームの除去から来る。
<!--/-->

```agda
      (unShape-out C k (oneSuccAt C) γ h c ar a c∈ shape)
    where
```

<!--en-->
The extended environment `δ`{.Agda} is that of the unary frame. The goal `target`{.Agda} is a truth value in `Ω♯⁺ ℓ`{.Agda}, as `recΩ`{.Agda} requires.
<!--zh-->
扩张后的环境 `δ`{.Agda} 是一元框架的环境。目标 `target`{.Agda} 是 `Ω♯⁺ ℓ`{.Agda} 中的真值，这正是 `recΩ`{.Agda} 所要求的。
<!--ja-->
拡張された環境 `δ`{.Agda} は一項のフレームの環境である。ゴール `target`{.Agda} は `Ω♯⁺ ℓ`{.Agda} の真理値であり、`recΩ`{.Agda} が要求するとおりである。
<!--/-->

```agda
    δ : Vec S (3 + n)
    δ = a ∷ ar ∷ c ∷ γ
    target : Ω♯⁺ ℓ
    target = pr (sucV (ar .fst)) (a .fst) ∈ (lookup C γ) .fst
```

<!--en-->
**Lemma** (`binSuccClosed-out`{.Agda}) For the bounded quantifiers, only the second payload component is a subformula, and its key has the successor arity. Suppose that `γ`{.Agda} satisfies `binShapeAt C k (succSndAt C)`{.Agda}, and let `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} and `b`{.Agda} be elements of `S`{.Agda}.
<!--zh-->
**引理** (`binSuccClosed-out`{.Agda}) 对有界量词，只有载荷的第二分量是子公式，它的键带有后继元数。设 `γ`{.Agda} 满足 `binShapeAt C k (succSndAt C)`{.Agda}，并设 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} 是 `S`{.Agda} 的元素。
<!--ja-->
**補題** (`binSuccClosed-out`{.Agda}) 有界量化子では、部分式はペイロードの第二成分だけで、その鍵は後者のアリティをもつ。`γ`{.Agda} が `binShapeAt C k (succSndAt C)`{.Agda} を充足するとし、`c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} を `S`{.Agda} の要素とする。
<!--/-->

```agda
  binSuccClosed-out : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯
    → (c ar a b : S)
```

<!--en-->
If `c`{.Agda} belongs to the set at `C`{.Agda} and is the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, then the key `pr (sucV ar) b`{.Agda} belongs to the set at `C`{.Agda}.
<!--zh-->
若 `c`{.Agda} 属于 `C`{.Agda} 处的集合，且是元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键，则键 `pr (sucV ar) b`{.Agda} 属于 `C`{.Agda} 处的集合。
<!--ja-->
`c`{.Agda} が `C`{.Agda} の集合に属し、アリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵であるなら、鍵 `pr (sucV ar) b`{.Agda} は `C`{.Agda} の集合に属する。
<!--/-->

```agda
    → c .fst ∈ᵗ (lookup C γ) .fst
    → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
    → pr (sucV (ar .fst)) (b .fst) ∈ᵗ (lookup C γ) .fst
```

<!--en-->
**Proof** The proof is the binary counterpart of the previous one. The frame elimination gives the existential of `succSndAt C`{.Agda}, and since the goal is a membership, `recΩ`{.Agda} eliminates it.
<!--zh-->
**证明** 证明是上一条的二元对应。框架的消去给出 `succSndAt C`{.Agda} 的存在量化，目标是成员关系，所以 `recΩ`{.Agda} 可以消去它。
<!--ja-->
**証明** 証明は前の補題の二項版である。フレームの除去が `succSndAt C`{.Agda} の存在量化を与え、ゴールは帰属関係なので、`recΩ`{.Agda} がそれを除去する。
<!--/-->

```agda
  binSuccClosed-out C k γ h c ar a b c∈ shape =
    recΩ target
```

<!--en-->
For a witness `t`{.Agda}, `sucAtL-adequate`{.Agda} identifies its underlying set with `sucV (ar .fst)`{.Agda}, and `appAt-adequate`{.Agda} turns the second certificate into the membership of the pair of that set with `b`{.Agda}. The first transports the second to the goal.
<!--zh-->
对一个见证 `t`{.Agda}，`sucAtL-adequate`{.Agda} 把它的[底层]{.gloss}集合等同于 `sucV (ar .fst)`{.Agda}，`appAt-adequate`{.Agda} 则把第二个证书变成该集合与 `b`{.Agda} 所成之对的成员关系。用前者把后者传输到目标。
<!--ja-->
証拠 `t`{.Agda} について、`sucAtL-adequate`{.Agda} はその基礎となる集合を `sucV (ar .fst)`{.Agda} と同一視し、`appAt-adequate`{.Agda} は第二の証明書を、その集合と `b`{.Agda} の対の帰属関係に変える。前者が後者をゴールへ輸送する。
<!--/-->

```agda
      (λ t →
        subst (λ w → pr w (b .fst) ∈ᵗ (lookup C γ) .fst)
          (subst ⟨_⟩♯ (sucAtL-adequate (suc n4) zero (t .fst ∷ δ)) (t .snd .fst))
          (subst ⟨_⟩♯ (appAt-adequate (suc (sh4 C)) zero (suc b4) (t .fst ∷ δ)) (t .snd .snd)))
```

<!--en-->
The existential is produced by the frame elimination at the same key.
<!--zh-->
这个存在量化由在同一个键上的框架消去产生。
<!--ja-->
この存在量化は、同じ鍵でのフレームの除去が生み出す。
<!--/-->

```agda
      (binShape-out C k (succSndAt C) γ h c ar a b c∈ shape)
    where
```

<!--en-->
The extended environment `δ`{.Agda} is that of the binary frame, and `target`{.Agda} is again the membership as a truth value.
<!--zh-->
扩张后的环境 `δ`{.Agda} 是二元框架的环境，`target`{.Agda} 同样是作为真值的成员关系。
<!--ja-->
拡張された環境 `δ`{.Agda} は二項のフレームの環境であり、`target`{.Agda} は今回も真理値としての帰属関係である。
<!--/-->

```agda
    δ : Vec S (4 + n)
    δ = b ∷ a ∷ ar ∷ c ∷ γ
    target : Ω♯⁺ ℓ
    target = pr (sucV (ar .fst)) (b .fst) ∈ (lookup C γ) .fst
```

<!--en-->
## The closure formula

Each of the seven clauses pairs a tag with a frame and a relation. They are formulas at the ambient arity, since each frame is applied with its own shifted indices.

**Construction** (`andClosedAt`{.Agda} `orClosedAt`{.Agda} `impClosedAt`{.Agda} `existClosedAt`{.Agda} `forallClosedAt`{.Agda} `allInClosedAt`{.Agda} `exInClosedAt`{.Agda})

- `andClosedAt`{.Agda} is the clause for conjunction, with the tag 2.
- `orClosedAt`{.Agda} is the clause for disjunction, with the tag 3.
- `impClosedAt`{.Agda} is the clause for implication, with the tag 4.
- `existClosedAt`{.Agda} is the clause for the unbounded existential quantifier, with the tag 6.
- `forallClosedAt`{.Agda} is the clause for the unbounded universal quantifier, with the tag 7.
- `allInClosedAt`{.Agda} is the clause for the bounded universal quantifier, with the tag 8.
- `exInClosedAt`{.Agda} is the clause for the bounded existential quantifier, with the tag 9.
<!--zh-->
## 封闭性公式

七条子句各自把一个标签配上一个框架和一种关系。它们是处于外围元数的公式，因为每个框架都带着自己位移后的索引被应用。

**构造** (`andClosedAt`{.Agda} `orClosedAt`{.Agda} `impClosedAt`{.Agda} `existClosedAt`{.Agda} `forallClosedAt`{.Agda} `allInClosedAt`{.Agda} `exInClosedAt`{.Agda})

- `andClosedAt`{.Agda} 是合取的子句，标签是 2。
- `orClosedAt`{.Agda} 是析取的子句，标签是 3。
- `impClosedAt`{.Agda} 是蕴含的子句，标签是 4。
- `existClosedAt`{.Agda} 是无界存在量词的子句，标签是 6。
- `forallClosedAt`{.Agda} 是无界全称量词的子句，标签是 7。
- `allInClosedAt`{.Agda} 是有界全称量词的子句，标签是 8。
- `exInClosedAt`{.Agda} 是有界存在量词的子句，标签是 9。
<!--ja-->
## 閉包の論理式

七つの節は、それぞれタグにフレームと関係を組み合わせたものである。各フレームは自分でずらした添字とともに適用されるので、これらは外側のアリティでの論理式である。

**構成** (`andClosedAt`{.Agda} `orClosedAt`{.Agda} `impClosedAt`{.Agda} `existClosedAt`{.Agda} `forallClosedAt`{.Agda} `allInClosedAt`{.Agda} `exInClosedAt`{.Agda})

- `andClosedAt`{.Agda} は連言の節であり、タグは 2 である。
- `orClosedAt`{.Agda} は選言の節であり、タグは 3 である。
- `impClosedAt`{.Agda} は含意の節であり、タグは 4 である。
- `existClosedAt`{.Agda} は非有界の存在量化子の節であり、タグは 6 である。
- `forallClosedAt`{.Agda} は非有界の全称量化子の節であり、タグは 7 である。
- `allInClosedAt`{.Agda} は有界な全称量化子の節であり、タグは 8 である。
- `exInClosedAt`{.Agda} は有界な存在量化子の節であり、タグは 9 である。
<!--/-->

```agda
  andClosedAt orClosedAt impClosedAt : Fin n → Formula S n
  existClosedAt forallClosedAt allInClosedAt exInClosedAt : Fin n → Formula S n
```

<!--en-->
The binary connectives use the binary frame with the relation `bothSameAt`{.Agda}.
<!--zh-->
二元联结词使用二元框架与关系 `bothSameAt`{.Agda}。
<!--ja-->
二項結合子は、二項のフレームと関係 `bothSameAt`{.Agda} を用いる。
<!--/-->

```agda
  andClosedAt    C = binShapeAt C 2 (bothSameAt C)
  orClosedAt     C = binShapeAt C 3 (bothSameAt C)
  impClosedAt    C = binShapeAt C 4 (bothSameAt C)
```

<!--en-->
The unbounded quantifiers use the unary frame with `oneSuccAt`{.Agda}, and the bounded quantifiers use the binary frame with `succSndAt`{.Agda}.
<!--zh-->
无界量词使用一元框架与 `oneSuccAt`{.Agda}，有界量词使用二元框架与 `succSndAt`{.Agda}。
<!--ja-->
非有界量化子は一項のフレームと `oneSuccAt`{.Agda} を用い、有界量化子は二項のフレームと `succSndAt`{.Agda} を用いる。
<!--/-->

```agda
  existClosedAt  C = unShapeAt  C 6 (oneSuccAt C)
  forallClosedAt C = unShapeAt  C 7 (oneSuccAt C)
  allInClosedAt  C = binShapeAt C 8 (succSndAt C)
  exInClosedAt   C = binShapeAt C 9 (succSndAt C)
```

<!--en-->
**Definition** (`closedAt`{.Agda}) The formula `closedAt C`{.Agda} conjoins the seven clauses. A set at `C`{.Agda} is closed under subcodes when it holds.
<!--zh-->
**定义** (`closedAt`{.Agda}) 公式 `closedAt C`{.Agda} 是七条子句的合取。当它成立时，`C`{.Agda} 处的集合对子码封闭。
<!--ja-->
**定義** (`closedAt`{.Agda}) 論理式 `closedAt C`{.Agda} は七つの節の連言である。それが成り立つとき、`C`{.Agda} の集合は部分符号について閉じている。
<!--/-->

```agda
  closedAt : Fin n → Formula S n
  closedAt C =
    andClosedAt C ∧̇ (orClosedAt C ∧̇ (impClosedAt C ∧̇ (existClosedAt C
      ∧̇ (forallClosedAt C ∧̇ (allInClosedAt C ∧̇ exInClosedAt C)))))
```

<!--en-->
## Building the clauses from closure data

The converse direction starts from closure data about the set and produces the satisfaction of a clause. Satisfaction of a universal quantifier bounded by the set is a function on its members, and satisfaction of an implication is a function on a proof of the premise. A function that supplies the data for every key of the right shape is therefore already the satisfaction of the frame.

**Lemma** (`binShape-in`{.Agda}) Let `g`{.Agda} be a function that takes four elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda}, `b`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
## 由封闭性数据构造子句

反向的方向从关于集合的封闭性数据出发，产生子句的满足关系。以集合为界的全称量词的满足关系是定义在其成员上的函数，蕴含的满足关系是定义在前提的证明上的函数。因此，对每个正确形状的键都给出数据的函数，本身就是框架的满足关系。

**引理** (`binShape-in`{.Agda}) 设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的四个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
## 閉包のデータから節を作る

逆の方向は、集合についての閉包のデータから出発して節の充足を作る。集合で有界な全称量化子の充足はその成員上の関数であり、含意の充足は前提の証明上の関数である。したがって、正しい形の各鍵にデータを与える関数は、それ自体がフレームの充足である。

**補題** (`binShape-in`{.Agda}) `g`{.Agda} を、`S`{.Agda} の四つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  binShape-in : (C : Fin n) (k : ℕ) (rel : Formula S (4 + n)) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, to the relation `rel`{.Agda} in the extended environment. Then `γ`{.Agda} satisfies the frame `binShapeAt C k rel`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键的等式，映到扩张后的环境中的关系 `rel`{.Agda}。那么 `γ`{.Agda} 满足框架 `binShapeAt C k rel`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵として表す等式から、拡張された環境での関係 `rel`{.Agda} への関数とする。このとき `γ`{.Agda} はフレーム `binShapeAt C k rel`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → ⟨ (b ∷ a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯)
    → ⟨ γ ⊨ binShapeAt C k rel ⟩♯
```

<!--en-->
**Proof** Apply `g`{.Agda} to the key and its data. The only conversion is on the shape: the frame supplies a satisfaction of `arityTagPairAtL`{.Agda}, and `arityTagPairAtL-adequate`{.Agda} turns it into the equation that `g`{.Agda} expects.
<!--zh-->
**证明** 把 `g`{.Agda} 作用于键及其数据。唯一需要的转换在形状上：框架提供的是 `arityTagPairAtL`{.Agda} 的满足关系，`arityTagPairAtL-adequate`{.Agda} 把它变成 `g`{.Agda} 所期待的等式。
<!--ja-->
**証明** `g`{.Agda} を鍵とそのデータに適用する。必要な変換は形についてだけである。フレームが与えるのは `arityTagPairAtL`{.Agda} の充足であり、`arityTagPairAtL-adequate`{.Agda} がそれを `g`{.Agda} の期待する等式に変える。
<!--/-->

```agda
  binShape-in C k rel γ g c c∈ ar a b sh =
    g c ar a b c∈
      (subst ⟨_⟩♯ (arityTagPairAtL-adequate c4 n4 k a4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)) sh)
```

<!--en-->
**Lemma** (`unShape-in`{.Agda}) The unary frame is built in the same way. Let `g`{.Agda} be a function that takes three elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
**引理** (`unShape-in`{.Agda}) 一元框架以同样的方式构造。设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的三个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
**補題** (`unShape-in`{.Agda}) 一項のフレームも同じように作る。`g`{.Agda} を、`S`{.Agda} の三つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  unShape-in : (C : Fin n) (k : ℕ) (rel : Formula S (3 + n)) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, to the relation `rel`{.Agda} in the extended environment. Then `γ`{.Agda} satisfies `unShapeAt C k rel`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键的等式，映到扩张后的环境中的关系 `rel`{.Agda}。那么 `γ`{.Agda} 满足 `unShapeAt C k rel`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵として表す等式から、拡張された環境での関係 `rel`{.Agda} への関数とする。このとき `γ`{.Agda} は `unShapeAt C k rel`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → ⟨ (a ∷ ar ∷ c ∷ γ) ⊨ rel ⟩♯)
    → ⟨ γ ⊨ unShapeAt C k rel ⟩♯
```

<!--en-->
**Proof** As for `binShape-in`{.Agda}, with `arityTagAtL-adequate`{.Agda} converting the shape.
<!--zh-->
**证明** 与 `binShape-in`{.Agda} 相同，由 `arityTagAtL-adequate`{.Agda} 转换形状。
<!--ja-->
**証明** `binShape-in`{.Agda} と同様で、`arityTagAtL-adequate`{.Agda} が形を変換する。
<!--/-->

```agda
  unShape-in C k rel γ g c c∈ ar a sh =
    g c ar a c∈
      (subst ⟨_⟩♯ (arityTagAtL-adequate c3 n3 k a3 (a ∷ ar ∷ c ∷ γ)) sh)
```

<!--en-->
**Lemma** (`binSameClosed-in`{.Agda}) Closure data for a binary connective gives the satisfaction of its clause. Let `g`{.Agda} be a function that takes four elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda}, `b`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
**引理** (`binSameClosed-in`{.Agda}) 二元联结词的封闭性数据给出它的子句的满足关系。设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的四个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
**補題** (`binSameClosed-in`{.Agda}) 二項結合子についての閉包のデータは、その節の充足を与える。`g`{.Agda} を、`S`{.Agda} の四つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  binSameClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, to the memberships of the two subformula keys `pr ar a`{.Agda} and `pr ar b`{.Agda}. Then `γ`{.Agda} satisfies `binShapeAt C k (bothSameAt C)`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键的等式，映到两个子公式的键 `pr ar a`{.Agda} 与 `pr ar b`{.Agda} 的成员关系。那么 `γ`{.Agda} 满足 `binShapeAt C k (bothSameAt C)`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵として表す等式から、二つの部分式の鍵 `pr ar a`{.Agda} と `pr ar b`{.Agda} の帰属関係への関数とする。このとき `γ`{.Agda} は `binShapeAt C k (bothSameAt C)`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst
       × pr (ar .fst) (b .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ binShapeAt C k (bothSameAt C) ⟩♯
```

<!--en-->
**Proof** Instantiate the frame introduction `binShape-in`{.Agda} at the relation `bothSameAt C`{.Agda}. It remains to produce the satisfaction of the two applications in the extended environment, one for each subformula key.
<!--zh-->
**证明** 在关系 `bothSameAt C`{.Agda} 处实例化框架的引入 `binShape-in`{.Agda}。剩下的是在扩张后的环境中，对每个子公式的键各产生一个作用的满足关系。
<!--ja-->
**証明** フレームの導入 `binShape-in`{.Agda} を関係 `bothSameAt C`{.Agda} で具体化する。残るのは、拡張された環境で、各部分式の鍵に対する適用の充足を一つずつ作ることである。
<!--/-->

```agda
  binSameClosed-in C k γ g = binShape-in C k (bothSameAt C) γ
    (λ c ar a b c∈ sh →
```

<!--en-->
The first component takes the membership of `pr ar a`{.Agda} that `g`{.Agda} returns and turns it into the satisfaction of the first application by `appAt-adequate`{.Agda}, read from membership to satisfaction.
<!--zh-->
第一个分量取 `g`{.Agda} 返回的 `pr ar a`{.Agda} 的成员关系，由 `appAt-adequate`{.Agda} 从成员关系读向满足关系，得到第一个作用的满足关系。
<!--ja-->
第一成分は、`g`{.Agda} が返す `pr ar a`{.Agda} の帰属関係を取り、`appAt-adequate`{.Agda} を帰属から充足への向きに使って第一の適用の充足にする。
<!--/-->

```agda
        subst ⟨_⟩♯ (sym (appAt-adequate (sh4 C) n4 a4 (b ∷ a ∷ ar ∷ c ∷ γ)))
          (g c ar a b c∈ sh .fst)
```

<!--en-->
The second component does the same for `pr ar b`{.Agda}.
<!--zh-->
第二个分量对 `pr ar b`{.Agda} 做同样的事。
<!--ja-->
第二成分は `pr ar b`{.Agda} について同じことを行う。
<!--/-->

```agda
      , subst ⟨_⟩♯ (sym (appAt-adequate (sh4 C) n4 b4 (b ∷ a ∷ ar ∷ c ∷ γ)))
          (g c ar a b c∈ sh .snd))
```

<!--en-->
**Lemma** (`unSameClosed-in`{.Agda}) The same holds for the unary frame at the relation `oneSameAt`{.Agda}. Let `g`{.Agda} be a function that takes three elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
**引理** (`unSameClosed-in`{.Agda}) 对关系 `oneSameAt`{.Agda} 处的一元框架同样成立。设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的三个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
**補題** (`unSameClosed-in`{.Agda}) 関係 `oneSameAt`{.Agda} での一項のフレームについても同じことが成り立つ。`g`{.Agda} を、`S`{.Agda} の三つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  unSameClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, to the membership of the subformula key `pr ar a`{.Agda}. Then `γ`{.Agda} satisfies `unShapeAt C k (oneSameAt C)`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键的等式，映到子公式的键 `pr ar a`{.Agda} 的成员关系。那么 `γ`{.Agda} 满足 `unShapeAt C k (oneSameAt C)`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵として表す等式から、部分式の鍵 `pr ar a`{.Agda} の帰属関係への関数とする。このとき `γ`{.Agda} は `unShapeAt C k (oneSameAt C)`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → pr (ar .fst) (a .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ unShapeAt C k (oneSameAt C) ⟩♯
```

<!--en-->
**Proof** The frame introduction `unShape-in`{.Agda} at `oneSameAt C`{.Agda} leaves one application, and `appAt-adequate`{.Agda} turns the membership returned by `g`{.Agda} into its satisfaction.
<!--zh-->
**证明** 在 `oneSameAt C`{.Agda} 处的框架引入 `unShape-in`{.Agda} 只剩一个作用，`appAt-adequate`{.Agda} 把 `g`{.Agda} 返回的成员关系变成它的满足关系。
<!--ja-->
**証明** `oneSameAt C`{.Agda} でのフレームの導入 `unShape-in`{.Agda} は適用を一つだけ残し、`appAt-adequate`{.Agda} が `g`{.Agda} の返す帰属関係をその充足に変える。
<!--/-->

```agda
  unSameClosed-in C k γ g = unShape-in C k (oneSameAt C) γ
    (λ c ar a c∈ sh →
      subst ⟨_⟩♯ (sym (appAt-adequate (sh3 C) n3 a3 (a ∷ ar ∷ c ∷ γ)))
        (g c ar a c∈ sh))
```

<!--en-->
**Lemma** (`unSuccClosed-in`{.Agda}) For the unbounded quantifiers, the data concern the successor arity. Let `g`{.Agda} be a function that takes three elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
**引理** (`unSuccClosed-in`{.Agda}) 对无界量词，数据涉及后继元数。设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的三个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
**補題** (`unSuccClosed-in`{.Agda}) 非有界量化子では、データは後者のアリティに関わる。`g`{.Agda} を、`S`{.Agda} の三つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  unSuccClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, to the membership of the key `pr (sucV ar) a`{.Agda}. Then `γ`{.Agda} satisfies `unShapeAt C k (oneSuccAt C)`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 的键的等式，映到键 `pr (sucV ar) a`{.Agda} 的成员关系。那么 `γ`{.Agda} 满足 `unShapeAt C k (oneSuccAt C)`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda} の鍵として表す等式から、鍵 `pr (sucV ar) a`{.Agda} の帰属関係への関数とする。このとき `γ`{.Agda} は `unShapeAt C k (oneSuccAt C)`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (a .fst))
       → pr (sucV (ar .fst)) (a .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ unShapeAt C k (oneSuccAt C) ⟩♯
```

<!--en-->
**Proof** The relation `oneSuccAt C`{.Agda} asks for a successor of the arity only in the sense of the sheaf existential, so a concrete witness suffices. Taking the frame introduction `unShape-in`{.Agda} at `oneSuccAt C`{.Agda}, we choose the witness `sucʟ ar`{.Agda}, the successor of `ar`{.Agda} in the model, and inject it into the existential by `∣_∣♯`{.Agda}. Injecting needs no hypothesis on the goal.
<!--zh-->
**证明** 关系 `oneSuccAt C`{.Agda} 只在层化存在量化的意义下要求元数的后继，所以一个具体的见证就够了。取 `oneSuccAt C`{.Agda} 处的框架引入 `unShape-in`{.Agda}，我们选定见证 `sucʟ ar`{.Agda}，即模型中 `ar`{.Agda} 的后继，并用 `∣_∣♯`{.Agda} 把它放进存在量化。放入不需要对目标作任何假设。
<!--ja-->
**証明** 関係 `oneSuccAt C`{.Agda} がアリティの後者を要求するのは層化存在量化の意味でだけなので、具体的な証拠で足りる。`oneSuccAt C`{.Agda} でのフレームの導入 `unShape-in`{.Agda} を取り、証拠としてモデルでの `ar`{.Agda} の後者 `sucʟ ar`{.Agda} を選び、`∣_∣♯`{.Agda} で存在量化に入れる。入れるだけなら、ゴールに仮定は要らない。
<!--/-->

```agda
  unSuccClosed-in C k γ g = unShape-in C k (oneSuccAt C) γ
    (λ c ar a c∈ sh → ∣ sucʟ ar
```

<!--en-->
The first certificate says that this witness is the successor of the arity. It follows from `sucʟ-fst`{.Agda}, which identifies the underlying set of `sucʟ ar`{.Agda} with `sucV (ar .fst)`{.Agda}, through `sucAtL-adequate`{.Agda}.
<!--zh-->
第一个证书说这个见证是元数的后继。它由 `sucʟ-fst`{.Agda} 经 `sucAtL-adequate`{.Agda} 得到，`sucʟ-fst`{.Agda} 把 `sucʟ ar`{.Agda} 的[底层]{.gloss}集合等同于 `sucV (ar .fst)`{.Agda}。
<!--ja-->
第一の証明書は、この証拠がアリティの後者であることを述べる。これは `sucʟ-fst`{.Agda} から `sucAtL-adequate`{.Agda} を通して得られる。`sucʟ-fst`{.Agda} は `sucʟ ar`{.Agda} の基礎となる集合を `sucV (ar .fst)`{.Agda} と同一視する。
<!--/-->

```agda
      , ( subst ⟨_⟩♯ (sym (sucAtL-adequate (suc n3) zero
            (sucʟ ar ∷ a ∷ ar ∷ c ∷ γ))) (sucʟ-fst ar)
```

<!--en-->
The second certificate is the application. The membership of the key `pr (sucV ar) a`{.Agda} that `g`{.Agda} returns is rewritten along `sucʟ-fst`{.Agda} into a membership of the pair of the witness with `a`{.Agda}, and `appAt-adequate`{.Agda} turns it into the satisfaction of the application.
<!--zh-->
第二个证书是作用。`g`{.Agda} 返回的键 `pr (sucV ar) a`{.Agda} 的成员关系，沿 `sucʟ-fst`{.Agda} 改写成见证与 `a`{.Agda} 所成之对的成员关系，`appAt-adequate`{.Agda} 再把它变成作用的满足关系。
<!--ja-->
第二の証明書は適用である。`g`{.Agda} が返す鍵 `pr (sucV ar) a`{.Agda} の帰属関係を `sucʟ-fst`{.Agda} に沿って、証拠と `a`{.Agda} の対の帰属関係に書き換え、`appAt-adequate`{.Agda} がそれを適用の充足に変える。
<!--/-->

```agda
        , subst ⟨_⟩♯ (sym (appAt-adequate (suc (sh3 C)) zero (suc a3)
            (sucʟ ar ∷ a ∷ ar ∷ c ∷ γ)))
            (subst (λ w → pr w (a .fst) ∈ᵗ (lookup C γ) .fst)
              (sym (sucʟ-fst ar)) (g c ar a c∈ sh)) ) ∣♯)
```

<!--en-->
**Lemma** (`binSuccClosed-in`{.Agda}) For the bounded quantifiers, the data concern the second component at the successor arity. Let `g`{.Agda} be a function that takes four elements `c`{.Agda}, `ar`{.Agda}, `a`{.Agda}, `b`{.Agda} of `S`{.Agda}, the membership of `c`{.Agda} in the set at `C`{.Agda}
<!--zh-->
**引理** (`binSuccClosed-in`{.Agda}) 对有界量词，数据涉及后继元数下的第二分量。设 `g`{.Agda} 是这样的函数：它接受 `S`{.Agda} 的四个元素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda}，`c`{.Agda} 属于 `C`{.Agda} 处集合的成员关系
<!--ja-->
**補題** (`binSuccClosed-in`{.Agda}) 有界量化子では、データは後者のアリティでの第二成分に関わる。`g`{.Agda} を、`S`{.Agda} の四つの要素 `c`{.Agda}、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} と、`c`{.Agda} が `C`{.Agda} の集合に属するという帰属関係
<!--/-->

```agda
  binSuccClosed-in : (C : Fin n) (k : ℕ) (γ : Vec S n)
    → ((c ar a b : S)
       → c .fst ∈ᵗ (lookup C γ) .fst
```

<!--en-->
and the equation presenting `c`{.Agda} as the key of arity `ar`{.Agda}, tag `k`{.Agda} and payload `a`{.Agda}, `b`{.Agda}, to the membership of the key `pr (sucV ar) b`{.Agda}. Then `γ`{.Agda} satisfies `binShapeAt C k (succSndAt C)`{.Agda}.
<!--zh-->
以及把 `c`{.Agda} 呈现为元数 `ar`{.Agda}、标签 `k`{.Agda}、载荷 `a`{.Agda} 与 `b`{.Agda} 的键的等式，映到键 `pr (sucV ar) b`{.Agda} 的成员关系。那么 `γ`{.Agda} 满足 `binShapeAt C k (succSndAt C)`{.Agda}。
<!--ja-->
および `c`{.Agda} をアリティ `ar`{.Agda}、タグ `k`{.Agda}、ペイロード `a`{.Agda}、`b`{.Agda} の鍵として表す等式から、鍵 `pr (sucV ar) b`{.Agda} の帰属関係への関数とする。このとき `γ`{.Agda} は `binShapeAt C k (succSndAt C)`{.Agda} を充足する。
<!--/-->

```agda
       → c .fst ≡ pr (ar .fst) (pr (# k) (pr (a .fst) (b .fst)))
       → pr (sucV (ar .fst)) (b .fst) ∈ᵗ (lookup C γ) .fst)
    → ⟨ γ ⊨ binShapeAt C k (succSndAt C) ⟩♯
```

<!--en-->
**Proof** The construction is the previous one at the binary frame, with the relation `succSndAt C`{.Agda}. The witness is again `sucʟ ar`{.Agda}, injected into the existential by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 构造与上一条相同，只是用在二元框架上，关系取 `succSndAt C`{.Agda}。见证仍是 `sucʟ ar`{.Agda}，用 `∣_∣♯`{.Agda} 放进存在量化。
<!--ja-->
**証明** 構成は前の補題と同じで、二項のフレームで関係を `succSndAt C`{.Agda} とする。証拠は今回も `sucʟ ar`{.Agda} で、`∣_∣♯`{.Agda} で存在量化に入れる。
<!--/-->

```agda
  binSuccClosed-in C k γ g = binShape-in C k (succSndAt C) γ
    (λ c ar a b c∈ sh → ∣ sucʟ ar
```

<!--en-->
The first certificate shows that the witness is the successor of the arity, by `sucʟ-fst`{.Agda} and `sucAtL-adequate`{.Agda}, now in the environment of the binary frame.
<!--zh-->
第一个证书说明见证是元数的后继，由 `sucʟ-fst`{.Agda} 与 `sucAtL-adequate`{.Agda} 得到，这次是在二元框架的环境中。
<!--ja-->
第一の証明書は、証拠がアリティの後者であることを `sucʟ-fst`{.Agda} と `sucAtL-adequate`{.Agda} によって示す。今回は二項のフレームの環境の中である。
<!--/-->

```agda
      , ( subst ⟨_⟩♯ (sym (sucAtL-adequate (suc n4) zero
            (sucʟ ar ∷ b ∷ a ∷ ar ∷ c ∷ γ))) (sucʟ-fst ar)
```

<!--en-->
The second certificate is the application to the second component `b`{.Agda}. The membership of `pr (sucV ar) b`{.Agda} returned by `g`{.Agda} is rewritten along `sucʟ-fst`{.Agda} and converted by `appAt-adequate`{.Agda}.
<!--zh-->
第二个证书是对第二分量 `b`{.Agda} 的作用。`g`{.Agda} 返回的 `pr (sucV ar) b`{.Agda} 的成员关系沿 `sucʟ-fst`{.Agda} 改写，再由 `appAt-adequate`{.Agda} 转换。
<!--ja-->
第二の証明書は第二成分 `b`{.Agda} への適用である。`g`{.Agda} が返す `pr (sucV ar) b`{.Agda} の帰属関係を `sucʟ-fst`{.Agda} に沿って書き換え、`appAt-adequate`{.Agda} で変換する。
<!--/-->

```agda
        , subst ⟨_⟩♯ (sym (appAt-adequate (suc (sh4 C)) zero (suc b4)
            (sucʟ ar ∷ b ∷ a ∷ ar ∷ c ∷ γ)))
            (subst (λ w → pr w (b .fst) ∈ᵗ (lookup C γ) .fst)
              (sym (sucʟ-fst ar)) (g c ar a b c∈ sh)) ) ∣♯)
```

</div>
</details>

<!--en-->
## Recap

The formula `closedAt`{.Agda} states that a set of keys contains, for every key of a compound formula, the keys of the subformulas that its constructor demands. The frames `binShapeAt`{.Agda} and `unShapeAt`{.Agda} fix the quantifier structure for the two payload shapes, and the relations `bothSameAt`{.Agda}, `oneSuccAt`{.Agda} and `succSndAt`{.Agda} supply the seven demands. For each clause there are two directions. The readers `binSameClosed-out`{.Agda}, `unSuccClosed-out`{.Agda} and `binSuccClosed-out`{.Agda} turn satisfaction into memberships of the demanded keys, and the introductions `binSameClosed-in`{.Agda}, `unSuccClosed-in`{.Agda} and `binSuccClosed-in`{.Agda} build satisfaction from such memberships, with the sheaf existential of the successor witnessed by `sucʟ ar`{.Agda}. Thus satisfying `closedAt`{.Agda} is equivalent to closure of the set under the keys of immediate subformulas, which is the property that a domain of keys needs in order to determine the entries of a satisfaction table.
<!--zh-->
## 小结

公式 `closedAt`{.Agda} 说：一个键集对复合公式的每个键，都含有其构造子所要求的子公式的键。框架 `binShapeAt`{.Agda} 与 `unShapeAt`{.Agda} 为两种载荷形状固定了量化结构，关系 `bothSameAt`{.Agda}、`oneSuccAt`{.Agda} 与 `succSndAt`{.Agda} 给出七项要求。每条子句都有两个方向。读取引理 `binSameClosed-out`{.Agda}、`unSuccClosed-out`{.Agda} 与 `binSuccClosed-out`{.Agda} 把满足关系变成所要求的键的成员关系，引入引理 `binSameClosed-in`{.Agda}、`unSuccClosed-in`{.Agda} 与 `binSuccClosed-in`{.Agda} 则由这样的成员关系构造满足关系，其中后继的层化存在量化由 `sucʟ ar`{.Agda} 作见证。因此满足 `closedAt`{.Agda} 等价于集合对直接子公式的键封闭，这正是键的定义域为确定满足关系表的条目所需要的性质。
<!--ja-->
## まとめ

論理式 `closedAt`{.Agda} は、鍵の集合が、複合的な論理式の各鍵について、その構成子が要求する部分式の鍵を含むことを述べる。フレーム `binShapeAt`{.Agda} と `unShapeAt`{.Agda} が二つのペイロードの形の量化の構造を固定し、関係 `bothSameAt`{.Agda}、`oneSuccAt`{.Agda}、`succSndAt`{.Agda} が七つの要求を与える。各節には二つの方向がある。読み取りの補題 `binSameClosed-out`{.Agda}、`unSuccClosed-out`{.Agda}、`binSuccClosed-out`{.Agda} は、充足を要求された鍵の帰属関係に変える。導入の補題 `binSameClosed-in`{.Agda}、`unSuccClosed-in`{.Agda}、`binSuccClosed-in`{.Agda} は、そのような帰属関係から充足を作り、後者の層化存在量化の証拠は `sucʟ ar`{.Agda} である。したがって `closedAt`{.Agda} を満たすことは、集合が直接の部分式の鍵について閉じていることと同値であり、これは鍵の定義域が充足関係表の項目を定めるために必要とする性質である。
<!--/-->
