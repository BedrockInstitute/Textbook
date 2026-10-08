```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Formula expressions for coded recursion
<!--zh-->
# 码化递归所用的公式表达式
<!--ja-->
# 符号化再帰のための論理式表現
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter builds inside the constructible universe the formulas that a coded satisfaction recursion needs: readers for tagged pairs (`tagAtL`{.Agda}, `tagPairAtL`{.Agda}) and for two-layer arity keys, the description `extAt`{.Agda} of a set by extension, and the formulas `envSetAt`{.Agda}, `sucAtL`{.Agda} and `consAtL`{.Agda} for environment sets, successors and environment extension. The readers, `sucAtL`{.Agda} and `consAtL`{.Agda} come with adequacy theorems identifying their satisfaction in the model with an equation between ambient sets. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部构造码化满足关系递归所需的公式：带标签之对的读式 (`tagAtL`{.Agda}、`tagPairAtL`{.Agda}) 与双重元数键的读式，按外延描述集合的 `extAt`{.Agda}，以及分别对应环境集、后继与环境扩张的 `envSetAt`{.Agda}、`sucAtL`{.Agda} 和 `consAtL`{.Agda}。读式、`sucAtL`{.Agda} 和 `consAtL`{.Agda} 都附有充分性定理，把它们在模型中的满足关系等同于外围集合之间的等式。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙の内部で、符号化された充足関係の再帰が必要とする論理式を構成する。タグ付きの対の読解式 (`tagAtL`{.Agda}、`tagPairAtL`{.Agda}) と二重のアリティ鍵の読解式、集合を外延で記述する `extAt`{.Agda}、そして環境の集合、後者、環境の拡張にそれぞれ対応する `envSetAt`{.Agda}、`sucAtL`{.Agda}、`consAtL`{.Agda} である。読解式、`sucAtL`{.Agda}、`consAtL`{.Agda} は、モデルでの充足関係を周囲の集合の間の等式と同一視する妥当性定理を伴う。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Expressions {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; Formula; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇_; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #_; sucV )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans )
open import FOL.Manipulation.ConstantBounding using ( BoundedFo )
open import L.Absoluteness {ℓ} Ω♯⁺r using ( InL; liftFo; transferFo )
open import L.Coding.Environment {ℓ} Ω♯⁺r
  using ( sucAt; Δ₀-sucAt; sucAt-adequate; consAt; Δ₀-consAt; consAt-adequate
        ; env; cons; shiftPairAt; sgl0At; pair0At; tag0At )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( numeralL; numeralL-fst )
open import L.Coding.Model {ℓ} Ω♯⁺r
  using ( PairIs; lookup-fst; prʟ; prʟ-fst; prAtL; prAtL-adequate; envOverAt
        ; Container; container )
```

<!--en-->
## Recognizing compound values inside the model

A coded satisfaction recursion has to ask, inside the constructible universe, whether a set has the form of a key or of a code, that is, of a pair of an arity with a tagged payload. The quantifiers of a formula over `S`{.Agda} range over elements of the model. A formula that recognizes a Kuratowski pair `q = pr u v`{.Agda} therefore needs witnesses that are themselves elements of the model: a constructible set `s`{.Agda} with `s`{.Agda} in `q`{.Agda} and `u`{.Agda}, `v`{.Agda} in `s`{.Agda}. This chapter builds the reader of such compound values once, for a small language of expressions made of slots, constructible literals, numerals and pairs, and proves it adequate in both directions. The other formulas of the chapter are specializations of it or short companions: tags, keys, the description of a set by its members, successors and the extension of an environment.

The formulas speak of membership in the hierarchy, whose underlying type is written `x ∈ᵗ y`{.Agda}.
<!--zh-->
## 在模型内部识别复合值

码化的满足关系递归必须在可构造宇宙内部询问：一个集合是否具有键或码的形状，也就是元数与带标签载荷所成之对的形状。`S`{.Agda} 上公式的量词取遍模型的元素，所以要用公式识别 Kuratowski 有序对 `q = pr u v`{.Agda}，就需要本身也是模型元素的见证：一个可构造集合 `s`{.Agda}，使 `s`{.Agda} 属于 `q`{.Agda}，且 `u`{.Agda}、`v`{.Agda} 属于 `s`{.Agda}。本章对由槽位、可构造字面量、数码和对组成的一个小型表达式语言，一次性构造这类复合值的读式，并证明它在两个方向上都是充分的。本章其余的公式是它的特化，或是与它相伴的小公式：标签、键、按成员刻画集合、后继，以及环境的扩张。

这些公式谈论[层级]{.term-ref #hierarchy}中的成员关系，其底层类型记作 `x ∈ᵗ y`{.Agda}。
<!--ja-->
## モデルの内部で複合的な値を認識する

符号化された充足関係の再帰は、構成可能宇宙の内部で、ある集合が鍵や符号の形、すなわちアリティとタグ付きのペイロードの対の形をしているかどうかを問わなければならない。`S`{.Agda} 上の論理式の量化子はモデルの要素を走る。したがって Kuratowski 順序対 `q = pr u v`{.Agda} を論理式で認識するには、それ自体がモデルの要素である証拠が要る。`s`{.Agda} が `q`{.Agda} に属し、`u`{.Agda} と `v`{.Agda} が `s`{.Agda} に属するような構成可能集合 `s`{.Agda} である。本章は、スロット、構成可能なリテラル、数項、対からなる小さな式の言語に対して、このような複合的な値の読解式を一度だけ作り、それが両方向に妥当であることを証明する。本章のほかの論理式は、その特殊化か、それに添える小さな式である。タグ、鍵、成員による集合の記述、後者、環境の拡張がそれにあたる。

論理式が語るのは階層の帰属関係であり、その基礎型を `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Formulas are read over the carrier `S`{.Agda} of the constructible universe, whose elements are sets with a certificate of constructibility. The module `AbsL`{.Agda} instantiates the absoluteness machinery at the hierarchy `𝒮ᵥ`{.Agda}, the class `isL`{.Agda} and its transitivity `isL-trans`{.Agda}. It provides the satisfaction relation `_⊨_`{.Agda} of the restricted structure and the interpretation `⟦ t ⟧ γ`{.Agda} of a term `t`{.Agda} in an environment `γ`{.Agda} of elements of `S`{.Agda}.
<!--zh-->
公式在可构造宇宙的载体 `S`{.Agda} 上读出，其元素是带有可构造性证书的集合。模块 `AbsL`{.Agda} 把绝对性的一般设施实例化在[层级]{.term-ref #hierarchy} `𝒮ᵥ`{.Agda}、类 `isL`{.Agda} 及其传递性 `isL-trans`{.Agda} 上。它提供限制结构的满足关系 `_⊨_`{.Agda}，以及项 `t`{.Agda} 在 `S`{.Agda} 的元素所成环境 `γ`{.Agda} 中的解释 `⟦ t ⟧ γ`{.Agda}。
<!--ja-->
論理式は、構成可能宇宙の台 `S`{.Agda} の上で読まれる。その要素は構成可能性の証明書を伴う集合である。モジュール `AbsL`{.Agda} は、絶対性の一般的な仕組みを階層 `𝒮ᵥ`{.Agda}、クラス `isL`{.Agda} とその推移性 `isL-trans`{.Agda} で具体化する。これは制限された構造の充足関係 `_⊨_`{.Agda} と、`S`{.Agda} の要素からなる環境 `γ`{.Agda} での項 `t`{.Agda} の解釈 `⟦ t ⟧ γ`{.Agda} を与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

<!--en-->
## Positions and shifts

A formula with `n`{.Agda} free variables refers to them by positions in `Fin n`{.Agda}, counted from the innermost binder. A reader that binds fresh variables moves every outer position inward. The names `i0`{.Agda}, `i1`{.Agda}, and so on abbreviate the successive positions, and the shifts `sh2`{.Agda}, `sh3`{.Agda}, and so on move a position past that many fresh binders. With these names the formulas below show the position of each value in the extended environment.

The position `i0`{.Agda} is the innermost one and exists in every nonempty environment, and `i1`{.Agda} needs two entries.
<!--zh-->
## 位置与位移

带 `n`{.Agda} 个自由变元的公式用 `Fin n`{.Agda} 中的位置指称它们，位置从最内层的约束子开始数。约束新变元的读式会把外层的每个位置向内推移。名字 `i0`{.Agda}、`i1`{.Agda} 等缩写相继的位置，位移 `sh2`{.Agda}、`sh3`{.Agda} 等则把一个位置移过相应个数的新约束子。借助这些名字，下面的公式可以显示每个值在扩张后的环境中所处的位置。

位置 `i0`{.Agda} 最靠内，在每个非空环境中都存在，而 `i1`{.Agda} 需要两项。
<!--ja-->
## 位置とずらし

自由変数が `n`{.Agda} 個の論理式は、それらを `Fin n`{.Agda} の位置で指す。位置は最も内側の束縛子から数える。新しい変数を束縛する読解式は、外側のすべての位置を内側へずらす。名前 `i0`{.Agda}、`i1`{.Agda} などは続く位置の略記であり、`sh2`{.Agda}、`sh3`{.Agda} などのずらしは、位置をその個数の新しい束縛子の分だけ移す。これらの名前により、以下の論理式は各値が拡張された環境のどの位置にあるかを示す。

位置 `i0`{.Agda} は最も内側にあり、空でないすべての環境に存在する。`i1`{.Agda} には二つの項目が要る。
<!--/-->

```agda
i0 : ∀ {k} → Fin (suc k)
i0 = zero
i1 : ∀ {k} → Fin (suc (suc k))
i1 = suc i0
```

<!--en-->
The position `i2`{.Agda} needs an environment with three entries, and `i3`{.Agda} needs four.
<!--zh-->
位置 `i2`{.Agda} 需要含三项的环境，`i3`{.Agda} 需要四项。
<!--ja-->
位置 `i2`{.Agda} には三つの項目をもつ環境が要り、`i3`{.Agda} には四つが要る。
<!--/-->

```agda
i2 : ∀ {k} → Fin (suc (suc (suc k)))
i2 = suc i1
i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
i3 = suc i2
```

<!--en-->
Likewise `i4`{.Agda} needs five entries and `i5`{.Agda} needs six.
<!--zh-->
同样，`i4`{.Agda} 需要五项，`i5`{.Agda} 需要六项。
<!--ja-->
同様に、`i4`{.Agda} には五つ、`i5`{.Agda} には六つの項目が要る。
<!--/-->

```agda
i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
i4 = suc i3
i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
i5 = suc i4
```

<!--en-->
The positions `i6`{.Agda} and `i7`{.Agda} need seven and eight entries.
<!--zh-->
位置 `i6`{.Agda} 与 `i7`{.Agda} 需要七项与八项。
<!--ja-->
位置 `i6`{.Agda} と `i7`{.Agda} には、それぞれ七つと八つの項目が要る。
<!--/-->

```agda
i6 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc k)))))))
i6 = suc i5
i7 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc k))))))))
i7 = suc i6
```

<!--en-->
The shifts go the other way. If `i`{.Agda} is a position in an environment with `n`{.Agda} entries, then `sh2 i`{.Agda} is the same entry in the environment with two more entries in front, and `sh3 i`{.Agda} is the same entry after three.
<!--zh-->
位移则朝相反的方向。若 `i`{.Agda} 是含 `n`{.Agda} 项的环境中的位置，则 `sh2 i`{.Agda} 是前面多了两项的环境中的同一项，`sh3 i`{.Agda} 则是多了三项之后的同一项。
<!--ja-->
ずらしは逆の向きに働く。`i`{.Agda} が `n`{.Agda} 個の項目をもつ環境の位置であるとき、`sh2 i`{.Agda} は前に二項目増えた環境での同じ項目を指し、`sh3 i`{.Agda} は三項目増えた後の同じ項目を指す。
<!--/-->

```agda
sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
sh2 i = suc (suc i)
sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
sh3 i = suc (suc (suc i))
```

<!--en-->
The shifts by four and five are needed when a reader binds that many fresh variables.
<!--zh-->
读式约束四个或五个新变元时，要用到位移四和位移五。
<!--ja-->
読解式が四つまたは五つの新しい変数を束縛するときには、四つと五つのずらしを使う。
<!--/-->

```agda
sh4 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
sh4 i = suc (suc (suc (suc i)))
sh5 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc n)))))
sh5 i = suc (suc (suc (suc (suc i))))
```

<!--en-->
The shift by six completes the fixed family.
<!--zh-->
位移六补全这一族固定的位移。
<!--ja-->
六つのずらしで、固定された族がそろう。
<!--/-->

```agda
sh6 : ∀ {n} → Fin n → Fin (suc (suc (suc (suc (suc (suc n))))))
sh6 i = suc (suc (suc (suc (suc (suc i)))))
```

<!--en-->
The general shift `sh k`{.Agda} is defined by recursion on the number `k`{.Agda} of fresh binders and adds one `suc`{.Agda} for each of them.
<!--zh-->
一般的位移 `sh k`{.Agda} 对新约束子的个数 `k`{.Agda} 作递归定义，每个新约束子加一个 `suc`{.Agda}。
<!--ja-->
一般のずらし `sh k`{.Agda} は、新しい束縛子の個数 `k`{.Agda} に関する再帰で定義され、束縛子ごとに `suc`{.Agda} を一つ加える。
<!--/-->

```agda
sh : ∀ {m} (k : ℕ) → Fin m → Fin (k + m)
sh 0 i = i
sh (suc k) i = suc (sh k i)
```

<!--en-->
The positions beyond the eighth are typed with the sums `9 + j`{.Agda}, `10 + j`{.Agda} and so on, which keeps their types short.
<!--zh-->
第八个之后的位置，其类型用和 `9 + j`{.Agda}、`10 + j`{.Agda} 等来写，使类型保持简短。
<!--ja-->
八番目より先の位置は、和 `9 + j`{.Agda}、`10 + j`{.Agda} などで型付けされ、型が短く保たれる。
<!--/-->

```agda
i8 : ∀ {j} → Fin (9 + j)
i8 = suc i7
i9 : ∀ {j} → Fin (10 + j)
i9 = suc i8
```

<!--en-->
The last two positions in the list are `i10`{.Agda} and `i11`{.Agda}.
<!--zh-->
这一列的最后两个位置是 `i10`{.Agda} 与 `i11`{.Agda}。
<!--ja-->
この列の最後の二つの位置は `i10`{.Agda} と `i11`{.Agda} である。
<!--/-->

```agda
i10 : ∀ {j} → Fin (11 + j)
i10 = suc i9
i11 : ∀ {j} → Fin (12 + j)
i11 = suc i10
```

<!--en-->
## A reader for pair expressions

A formula that recognizes a compound value needs one bounded witness for each layer of pairing. We describe the compound values by a small language of expressions and give the language three readings. In the hierarchy, `value`{.Agda} computes the set that an expression denotes. Inside the model, `element`{.Agda} computes an element of `S`{.Agda}. And `read`{.Agda} turns an expression into a formula saying that a given entry has this value. The adequacy theorem identifies the satisfaction of that formula with an equation between sets. The module `PairExpression`{.Agda} collects the language and its readers.
<!--zh-->
## 对表达式的读式

识别复合值的公式，对每一重配对都需要一个有界的见证。我们用一个小型表达式语言描述复合值，并赋予这门语言三种读法。在[层级]{.term-ref #hierarchy}中，`value`{.Agda} 计算表达式所表示的集合。在模型内部，`element`{.Agda} 计算 `S`{.Agda} 的一个元素。而 `read`{.Agda} 把表达式变成一条公式，说给定的元素具有这个值。充分性定理把这条公式的满足关系等同于集合之间的一个等式。模块 `PairExpression`{.Agda} 收集了这门语言及其读式。
<!--ja-->
## 対の式のための読解式

複合的な値を認識する論理式は、対の段ごとに一つの有界な証拠を必要とする。複合的な値を小さな式の言語で記述し、この言語に三通りの読み方を与える。階層では、`value`{.Agda} が式の表す集合を計算する。モデルの内部では、`element`{.Agda} が `S`{.Agda} の要素を計算する。そして `read`{.Agda} は、式を、与えられた要素がこの値をもつと述べる論理式に変える。妥当性定理は、この論理式の充足を集合の間の等式と同一視する。モジュール `PairExpression`{.Agda} は、この言語とその読解式をまとめる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PairExpression where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Expr`{.Agda}) The expressions with `n`{.Agda} slots form an inductive type with four constructors. A `slot`{.Agda} is an entry of an environment, like a variable. A `literal`{.Agda} is an element of the model with its certificate, like a constant. A `numeral`{.Agda} `k`{.Agda} is the von Neumann natural `k`{.Agda}. The constructor `pair`{.Agda} forms the Kuratowski pair of two expressions. The number `n`{.Agda} fixes how many slots are available, and a slot may go unused. The type lives at level `ℓ-suc ℓ`{.Agda}, since literals are elements of `S`{.Agda}.
<!--zh-->
**定义** (`Expr`{.Agda}) 含 `n`{.Agda} 个槽位的表达式构成一个有四个构造子的归纳类型。`slot`{.Agda} 是环境中的一项，类似变元；`literal`{.Agda} 是带证书的模型元素，类似常元；`numeral`{.Agda} `k`{.Agda} 是冯·诺伊曼自然数 `k`{.Agda}；构造子 `pair`{.Agda} 形成两个表达式的 Kuratowski 有序对。数 `n`{.Agda} 固定可用的槽位数，某个槽位可以不被使用。这个类型位于等级 `ℓ-suc ℓ`{.Agda}，因为字面量是 `S`{.Agda} 的元素。
<!--ja-->
**定義** (`Expr`{.Agda}) `n`{.Agda} 個のスロットをもつ式は、四つの構成子をもつ帰納型をなす。`slot`{.Agda} は環境の項目であり、変数に当たる。`literal`{.Agda} は証明書を伴うモデルの要素であり、定数に当たる。`numeral`{.Agda} `k`{.Agda} はフォン・ノイマンの自然数 `k`{.Agda} である。構成子 `pair`{.Agda} は二つの式の Kuratowski 順序対を作る。`n`{.Agda} は使えるスロットの個数を定め、使われないスロットがあってもよい。この型はレベル `ℓ-suc ℓ`{.Agda} にあり、リテラルが `S`{.Agda} の要素だからである。
<!--/-->

```agda
  data Expr (n : ℕ) : Type (ℓ-suc ℓ) where
    slot : Fin n → Expr n
    literal : S → Expr n
    numeral : ℕ → Expr n
    pair : Expr n → Expr n → Expr n
```

<!--en-->
**Construction** (`value`{.Agda}) The ambient reading assigns to an expression, and to an assignment of sets to its slots, the set it denotes. A slot is looked up, a literal loses its certificate by `fst`{.Agda}, a numeral becomes `# k`{.Agda}, and a pair becomes the Kuratowski pair `pr`{.Agda} of the two denoted sets.
<!--zh-->
**构造** (`value`{.Agda}) 外围读法给表达式以及它的槽位上的集合赋值，得出它所表示的集合。槽位被查值，字面量用 `fst`{.Agda} 去掉证书，数码成为 `# k`{.Agda}，对则成为两个所表示集合的 Kuratowski 有序对 `pr`{.Agda}。
<!--ja-->
**構成** (`value`{.Agda}) 外側の読み方は、式とそのスロットへの集合の割り当てに対して、式の表す集合を与える。スロットは参照され、リテラルは `fst`{.Agda} で証明書を失い、数項は `# k`{.Agda} になり、対は表された二つの集合の Kuratowski 順序対 `pr`{.Agda} になる。
<!--/-->

```agda
  value : ∀ {n} → Expr n → (Fin n → V♯) → V♯
  value (slot i) γ = γ i
  value (literal a) γ = a .fst
  value (numeral k) γ = # k
  value (pair a b) γ = pr (value a γ) (value b γ)
```

<!--en-->
**Construction** (`element`{.Agda}) The internal reading stays inside the model. From an assignment of elements of `S`{.Agda} it computes an element of `S`{.Agda}: literals are already elements, numerals use the internal numerals `numeralL`{.Agda}, and pairs use the pairing `prʟ`{.Agda} of the model. The two readings are parallel clause by clause, so to compare them one only compares corresponding cases.
<!--zh-->
**构造** (`element`{.Agda}) 内部读法留在模型之内。由 `S`{.Agda} 的元素所成的赋值，它计算出 `S`{.Agda} 的一个元素：字面量本来就是元素，数码用内部数码 `numeralL`{.Agda}，对则用模型自己的配对 `prʟ`{.Agda}。两种读法逐条子句平行，所以要比较它们，只需比较相应的情形。
<!--ja-->
**構成** (`element`{.Agda}) 内側の読み方はモデルの中にとどまる。`S`{.Agda} の要素の割り当てから `S`{.Agda} の要素を計算する。リテラルはもともと要素であり、数項は内部の数項 `numeralL`{.Agda} を用い、対はモデル自身の対 `prʟ`{.Agda} を用いる。二つの読み方は節ごとに平行なので、比較するには対応する場合どうしを比べればよい。
<!--/-->

```agda
  element : ∀ {n} → Expr n → (Fin n → S) → S
  element (slot i) γ = γ i
  element (literal a) γ = a
  element (numeral k) γ = numeralL k
  element (pair a b) γ = prʟ (element a γ) (element b γ)
```

<!--en-->
**Lemma** (`element-fst`{.Agda}) Projecting the internal element gives the ambient value at the projected assignment.
<!--zh-->
**引理** (`element-fst`{.Agda}) 对内部元素取投影，得到投影后赋值处的外围值。
<!--ja-->
**補題** (`element-fst`{.Agda}) 内部の要素を射影すると、射影された割り当てでの外側の値が得られる。
<!--/-->

```agda
  element-fst : ∀ {n} (e : Expr n) (γ : Fin n → S)
              → (element e γ) .fst ≡ value e (λ i → (γ i) .fst)
```

<!--en-->
**Proof** By induction on the expression. For slots and literals the two sides agree by computation. For a numeral, the compatibility `numeralL-fst`{.Agda} of the internal and ambient numerals gives the path.
<!--zh-->
**证明** 对表达式归纳。对槽位和字面量，两边按计算一致。对数码，内部数码与外围数码的相容性 `numeralL-fst`{.Agda} 给出路径。
<!--ja-->
**証明** 式についての帰納法による。スロットとリテラルでは、両辺は計算によって一致する。数項では、内部の数項と外側の数項の整合性 `numeralL-fst`{.Agda} がパスを与える。
<!--/-->

```agda
  element-fst (slot i) γ = refl
  element-fst (literal a) γ = refl
  element-fst (numeral k) γ = numeralL-fst k
```

<!--en-->
For a pair, `prʟ-fst`{.Agda} says that the internal pairing projects to the ambient pairing, and `cong₂ pr`{.Agda} combines this with the two inductive paths.
<!--zh-->
对于对，`prʟ-fst`{.Agda} 说内部配对投影为外围配对，`cong₂ pr`{.Agda} 再把它与两条归纳路径合起来。
<!--ja-->
対の場合は、`prʟ-fst`{.Agda} が内部の対の射影が外側の対であることを述べ、`cong₂ pr`{.Agda} がこれを二つの帰納のパスと合わせる。
<!--/-->

```agda
  element-fst (pair a b) γ = prʟ-fst (element a γ) (element b γ)
    ∙ cong₂ pr (element-fst a γ) (element-fst b γ)
```

<!--en-->
**Construction** (`lift3`{.Agda}) The reader of a pair binds three fresh variables. The map `ρ`{.Agda} sends each slot of an expression to a position in the environment, and `lift3 ρ`{.Agda} sends it to the position three places inward, so each slot still refers to the same entry.
<!--zh-->
**构造** (`lift3`{.Agda}) 对的读式约束三个新变元。映射 `ρ`{.Agda} 把表达式的每个槽位送到环境中的一个位置，`lift3 ρ`{.Agda} 把它送到向内三格的位置，所以每个槽位仍然指向同一项。
<!--ja-->
**構成** (`lift3`{.Agda}) 対の読解式は三つの新しい変数を束縛する。写像 `ρ`{.Agda} は式の各スロットを環境の位置に送り、`lift3 ρ`{.Agda} はそれを内側へ三つずらした位置に送る。したがって各スロットは同じ項目を指し続ける。
<!--/-->

```agda
  lift3 : ∀ {n m} → (Fin n → Fin m) → Fin n → Fin (3 + m)
  lift3 ρ i = suc (suc (suc (ρ i)))
```

<!--en-->
**Construction** (`read`{.Agda}) The formula `read e ρ q`{.Agda} says that the entry at position `q`{.Agda} has the value of the expression `e`{.Agda}, where `ρ`{.Agda} gives each slot its position. A slot demands equality with the entry at its position, a literal equality with the constant it names, and a numeral equality with the constant of its internal numeral.
<!--zh-->
**构造** (`read`{.Agda}) 公式 `read e ρ q`{.Agda} 说位置 `q`{.Agda} 处的元素具有表达式 `e`{.Agda} 的值，其中 `ρ`{.Agda} 给出每个槽位的位置。槽位要求与其位置处的元素相等，字面量要求与它所指的常元相等，数码要求与其内部数码的常元相等。
<!--ja-->
**構成** (`read`{.Agda}) 論理式 `read e ρ q`{.Agda} は、位置 `q`{.Agda} の要素が式 `e`{.Agda} の値をもつことを述べる。ここで `ρ`{.Agda} は各スロットの位置を与える。スロットはその位置の要素との等しさを、リテラルはそれが指す定数との等しさを、数項はその内部の数項の定数との等しさを要求する。
<!--/-->

```agda
  read : ∀ {n m} → Expr n → (Fin n → Fin m) → Fin m → Formula S m
  read (slot i) ρ q = var q ≐ var (ρ i)
  read (literal a) ρ q = var q ≐ con a
  read (numeral k) ρ q = var q ≐ con (numeralL k)
```

<!--en-->
A pair carries the mathematical content. Three bounded existential quantifiers bind a set `s`{.Agda} in the entry at `q`{.Agda} and then elements `u`{.Agda} and `v`{.Agda} of `s`{.Agda}. The formula `prAtL`{.Agda} says that the entry at `q`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, and the components are read recursively, `a`{.Agda} at `u`{.Agda} and `b`{.Agda} at `v`{.Agda}, at the shifted slots. Thus a compound value is recognized through an intermediate constructible set that holds both components.
<!--zh-->
对的情形承载数学内容。三个有界存在量词先约束 `q`{.Agda} 处元素中的一个集合 `s`{.Agda}，再约束 `s`{.Agda} 的元素 `u`{.Agda} 与 `v`{.Agda}。公式 `prAtL`{.Agda} 说 `q`{.Agda} 处的元素是 `u`{.Agda} 与 `v`{.Agda} 的对，两个分量则在位移后的槽位处递归地读出：`a`{.Agda} 在 `u`{.Agda} 处，`b`{.Agda} 在 `v`{.Agda} 处。于是复合值通过一个容纳两个分量的中间可构造集合被识别。
<!--ja-->
対の場合が数学的な内容を担う。三つの有界存在量化子が、`q`{.Agda} の要素に属する集合 `s`{.Agda} と、`s`{.Agda} の要素 `u`{.Agda}、`v`{.Agda} を束縛する。論理式 `prAtL`{.Agda} は、`q`{.Agda} の要素が `u`{.Agda} と `v`{.Agda} の対であることを述べ、成分はずらされたスロットで再帰的に読まれる。`a`{.Agda} は `u`{.Agda} で、`b`{.Agda} は `v`{.Agda} で読まれる。こうして複合的な値は、二つの成分を収める中間の構成可能集合を通して認識される。
<!--/-->

```agda
  read (pair a b) ρ q = ∃̇∈ (var q) (∃̇∈ (var zero) (∃̇∈ (var (suc zero))
    (prAtL (suc (suc (suc q))) (suc zero) zero
      ∧̇ (read a (lift3 ρ) (suc zero) ∧̇ read b (lift3 ρ) zero))))
```

<!--en-->
**Lemma** (`out`{.Agda}) If the entry at `q`{.Agda} satisfies `read e ρ q`{.Agda}, then its underlying set is the value of `e`{.Agda} at the projected environment. This is the direction that a soundness argument consumes.
<!--zh-->
**引理** (`out`{.Agda}) 若 `q`{.Agda} 处的元素满足 `read e ρ q`{.Agda}，则它的[底层]{.gloss}集合是 `e`{.Agda} 在投影后环境中的值。这是可靠性论证所用的方向。
<!--ja-->
**補題** (`out`{.Agda}) `q`{.Agda} の要素が `read e ρ q`{.Agda} を充足するなら、その基礎となる集合は、射影された環境での `e`{.Agda} の値である。これは健全性の議論が使う向きである。
<!--/-->

```agda
  out : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
       → ⟨ γ ⊨ read e ρ q ⟩♯ → (lookup q γ) .fst ≡ value e (λ i → (lookup (ρ i) γ) .fst)
```

<!--en-->
**Proof** By induction on the expression. For a slot and a literal the hypothesis is already the equation, and for a numeral it is composed with `numeralL-fst`{.Agda}.
<!--zh-->
**证明** 对表达式归纳。对槽位和字面量，假设本身就是所要的等式；对数码，把它与 `numeralL-fst`{.Agda} 复合。
<!--ja-->
**証明** 式についての帰納法による。スロットとリテラルでは、仮定がそのまま求める等式であり、数項では `numeralL-fst`{.Agda} と合成する。
<!--/-->

```agda
  out (slot i) ρ q γ h = h
  out (literal a) ρ q γ h = h
  out (numeral k) ρ q γ h = h ∙ numeralL-fst k
```

<!--en-->
For a pair, the hypothesis is a sheaf existential with three layers. The goal is an equation of sets, which is a null proposition, so `recΩ`{.Agda} eliminates the layers one at a time without choosing a witness.
<!--zh-->
对于对，假设是三重的层化存在量化。目标是集合之间的等式，它是零化命题，所以 `recΩ`{.Agda} 可以逐重消去而无须选出见证。
<!--ja-->
対の場合、仮定は三重の層化存在量化である。ゴールは集合の間の等式で、零化命題なので、`recΩ`{.Agda} は証拠を選ばずに一重ずつ除去できる。
<!--/-->

```agda
  out (pair a b) ρ q γ h = recΩ
    (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
```

<!--en-->
The first elimination receives the witness `t₁`{.Agda}, the set `s`{.Agda}, and continues with the next layer.
<!--zh-->
第一次消去得到见证 `t₁`{.Agda}，即集合 `s`{.Agda}，并继续处理下一重。
<!--ja-->
最初の除去は証拠 `t₁`{.Agda}、すなわち集合 `s`{.Agda} を受け取り、次の段に進む。
<!--/-->

```agda
    (λ t₁ → recΩ
      (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
```

<!--en-->
The second yields `t₂`{.Agda}, the element `u`{.Agda}.
<!--zh-->
第二次得到 `t₂`{.Agda}，即元素 `u`{.Agda}。
<!--ja-->
二番目は `t₂`{.Agda}、すなわち要素 `u`{.Agda} を与える。
<!--/-->

```agda
      (λ t₂ → recΩ
        (PairIs ((lookup q γ) .fst) (value (pair a b) (λ i → (lookup (ρ i) γ) .fst)))
```

<!--en-->
The third yields `t₃`{.Agda}, the element `v`{.Agda}. In the environment extended by the three witnesses, the adequacy of `prAtL`{.Agda} turns the pairing assertion into the equation that the entry at `q`{.Agda} is `pr u v`{.Agda}.
<!--zh-->
第三次得到 `t₃`{.Agda}，即元素 `v`{.Agda}。在被三个见证扩张后的环境中，`prAtL`{.Agda} 的充分性把配对断言变成「`q`{.Agda} 处的元素是 `pr u v`{.Agda}」这一等式。
<!--ja-->
三番目は `t₃`{.Agda}、すなわち要素 `v`{.Agda} を与える。三つの証拠で拡張された環境で、`prAtL`{.Agda} の妥当性が対の主張を、`q`{.Agda} の要素が `pr u v`{.Agda} であるという等式に変える。
<!--/-->

```agda
        (λ t₃ →
          subst ⟨_⟩♯ (prAtL-adequate (suc (suc (suc q))) (suc zero) zero
                        (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)) (t₃ .snd .snd .fst)
```

<!--en-->
The recursive hypotheses give the projections of `u`{.Agda} and `v`{.Agda} as the values of `a`{.Agda} and `b`{.Agda}, and `cong₂ pr`{.Agda} rewrites the pair accordingly. The result is the value of the pair expression.
<!--zh-->
归纳假设把 `u`{.Agda} 与 `v`{.Agda} 的投影给为 `a`{.Agda} 与 `b`{.Agda} 的值，`cong₂ pr`{.Agda} 据此改写这个对。结果就是对表达式的值。
<!--ja-->
帰納法の仮定が `u`{.Agda} と `v`{.Agda} の射影を `a`{.Agda} と `b`{.Agda} の値として与え、`cong₂ pr`{.Agda} がそれに従って対を書き換える。結果は対の式の値である。
<!--/-->

```agda
          ∙ cong₂ pr (out a (lift3 ρ) (suc zero) (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)
                        (t₃ .snd .snd .snd .fst))
                     (out b (lift3 ρ) zero (t₃ .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ)
                        (t₃ .snd .snd .snd .snd)))
```

<!--en-->
The remaining arguments close the three eliminations: the proofs `t₂ .snd .snd`{.Agda} and `t₁ .snd .snd`{.Agda} of the inner layers, and the hypothesis `h`{.Agda} itself.
<!--zh-->
其余的参数把三次消去合上：内层的证明 `t₂ .snd .snd`{.Agda} 与 `t₁ .snd .snd`{.Agda}，以及假设 `h`{.Agda} 本身。
<!--ja-->
残りの引数が三つの除去を閉じる。内側の段の証明 `t₂ .snd .snd`{.Agda} と `t₁ .snd .snd`{.Agda}、そして仮定 `h`{.Agda} 自身である。
<!--/-->

```agda
        (t₂ .snd .snd))
      (t₁ .snd .snd))
    h
```

<!--en-->
**Lemma** (`into`{.Agda}) Conversely, if the entry at `q`{.Agda} has the underlying set that `e`{.Agda} denotes, then it satisfies `read e ρ q`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) 反过来，若 `q`{.Agda} 处的元素的[底层]{.gloss}集合就是 `e`{.Agda} 所表示的集合，则它满足 `read e ρ q`{.Agda}。
<!--ja-->
**補題** (`into`{.Agda}) 逆に、`q`{.Agda} の要素の基礎となる集合が `e`{.Agda} の表す集合であるなら、それは `read e ρ q`{.Agda} を充足する。
<!--/-->

```agda
  into : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
        → (lookup q γ) .fst ≡ value e (λ i → (lookup (ρ i) γ) .fst) → ⟨ γ ⊨ read e ρ q ⟩♯
```

<!--en-->
**Proof** By induction on the expression. Slots and literals are immediate, and for a numeral the equation is composed with the symmetry of `numeralL-fst`{.Agda}.
<!--zh-->
**证明** 对表达式归纳。槽位和字面量是直接的；对数码，把等式与 `numeralL-fst`{.Agda} 的对称复合。
<!--ja-->
**証明** 式についての帰納法による。スロットとリテラルは直ちに従い、数項では等式を `numeralL-fst`{.Agda} の対称と合成する。
<!--/-->

```agda
  into (slot i) ρ q γ h = h
  into (literal a) ρ q γ h = h
  into (numeral k) ρ q γ h = h ∙ sym (numeralL-fst k)
```

<!--en-->
For a pair, all three layers of the existential must be supplied, and nothing is extracted from a hypothesis, since the witnesses are constructed outright. The set `s`{.Agda} comes from `container`{.Agda}, and the elements `u`{.Agda} and `v`{.Agda} are the internal elements of the two components.
<!--zh-->
对于对，存在量化的三重都必须给出，而且不从任何假设中取出东西，因为见证是直接构造的。集合 `s`{.Agda} 来自 `container`{.Agda}，元素 `u`{.Agda} 与 `v`{.Agda} 是两个分量的内部元素。
<!--ja-->
対の場合、存在量化の三つの段をすべて与えなければならず、証拠は直接構成されるので、仮定から何かを取り出すことはない。集合 `s`{.Agda} は `container`{.Agda} から来て、要素 `u`{.Agda} と `v`{.Agda} は二つの成分の内部の要素である。
<!--/-->

```agda
  into {n} {m} (pair a b) ρ q γ h = ∣ s , c .snd .fst , ∣ u , c .snd .snd .fst ,
    ∣ v , c .snd .snd .snd ,
```

<!--en-->
In the environment `δ`{.Agda} extended by the three witnesses, the pairing assertion follows from the equation `e`{.Agda} by `prAtL-adequate`{.Agda}, read from equation to satisfaction. The two components follow from the recursive calls, fed with the projection laws `element-fst`{.Agda}.
<!--zh-->
在被三个见证扩张后的环境 `δ`{.Agda} 中，配对断言由等式 `e`{.Agda} 经 `prAtL-adequate`{.Agda} 得到，方向是从等式到满足关系。两个分量由递归调用得到，喂给它们的是投影律 `element-fst`{.Agda}。
<!--ja-->
三つの証拠で拡張された環境 `δ`{.Agda} で、対の主張は等式 `e`{.Agda} から `prAtL-adequate`{.Agda} を等式から充足への向きに使って得られる。二つの成分は再帰呼び出しから得られ、そこへ射影の法則 `element-fst`{.Agda} を渡す。
<!--/-->

```agda
      subst ⟨_⟩♯ (sym (prAtL-adequate (suc (suc (suc q))) (suc zero) zero δ)) e
      , into a (lift3 ρ) (suc zero) δ (element-fst a η)
      , into b (lift3 ρ) zero δ (element-fst b η) ∣♯ ∣♯ ∣♯
```

<!--en-->
The local definitions fix the data. The environment `η`{.Agda} collects the entries at the positions that the slots refer to.
<!--zh-->
局部定义固定所用的数据。环境 `η`{.Agda} 收集槽位所指向的位置处的元素。
<!--ja-->
局所的な定義が使うデータを定める。環境 `η`{.Agda} は、スロットが指す位置の要素を集める。
<!--/-->

```agda
    where
    η : Fin n → S
    η i = lookup (ρ i) γ
```

<!--en-->
The elements `u`{.Agda} and `v`{.Agda} are the internal readings of the two components under `η`{.Agda}.
<!--zh-->
元素 `u`{.Agda} 与 `v`{.Agda} 是两个分量在 `η`{.Agda} 之下的内部读法。
<!--ja-->
要素 `u`{.Agda} と `v`{.Agda} は、`η`{.Agda} の下での二つの成分の内部の読み方である。
<!--/-->

```agda
    u v : S
    u = element a η
    v = element b η
```

<!--en-->
The equation `e`{.Agda} says that the entry at `q`{.Agda} is the Kuratowski pair of the underlying sets of `u`{.Agda} and `v`{.Agda}. It combines the hypothesis `h`{.Agda} with the symmetry of the projection laws.
<!--zh-->
等式 `e`{.Agda} 说 `q`{.Agda} 处的元素是 `u`{.Agda} 与 `v`{.Agda} 的[底层]{.gloss}集合的 Kuratowski 有序对。它把假设 `h`{.Agda} 与投影律的对称合起来。
<!--ja-->
等式 `e`{.Agda} は、`q`{.Agda} の要素が `u`{.Agda} と `v`{.Agda} の基礎となる集合の Kuratowski 順序対であることを述べる。これは仮定 `h`{.Agda} と射影の法則の対称を合わせたものである。
<!--/-->

```agda
    e : (lookup q γ) .fst ≡ pr (u .fst) (v .fst)
    e = h ∙ sym (cong₂ pr (element-fst a η) (element-fst b η))
```

<!--en-->
Because the entry at `q`{.Agda} is a pair, `container`{.Agda} produces a record `c`{.Agda} that holds a constructible set together with the memberships we need. Its construction uses the transitivity of the constructible class.
<!--zh-->
因为 `q`{.Agda} 处的元素是一个对，`container`{.Agda} 产生一个记录 `c`{.Agda}，它容纳一个可构造集合以及我们需要的成员关系。它的构造用到可构造类的传递性。
<!--ja-->
`q`{.Agda} の要素は対なので、`container`{.Agda} はレコード `c`{.Agda} を作る。これは一つの構成可能集合と、必要な帰属関係をまとめて収める。その構成には構成可能クラスの推移性が使われる。
<!--/-->

```agda
    c : Container (lookup q γ) u v
    c = container (lookup q γ) u v e
```

<!--en-->
The set `s`{.Agda} is the first component of `c`{.Agda}, and `δ`{.Agda} is the extended environment `v ∷ u ∷ s ∷ γ`{.Agda}. Its layout is the whole bookkeeping of the construction.

| Position | Entry | Role |
| --- | --- | --- |
| `zero`{.Agda} | `v`{.Agda} | internal element of the second component |
| `suc zero`{.Agda} | `u`{.Agda} | internal element of the first component |
| `suc (suc zero)`{.Agda} | `s`{.Agda} | the intermediate set, a member of the entry at `q`{.Agda} |
| `suc (suc (suc i))`{.Agda} | `γ i`{.Agda} | the original environment, shifted by three |
: Three new positions in front of the original environment
<!--zh-->
集合 `s`{.Agda} 是 `c`{.Agda} 的第一个分量，`δ`{.Agda} 是扩张后的环境 `v ∷ u ∷ s ∷ γ`{.Agda}。这个布局就是整个构造的全部记账。

| 位置 | 元素 | 作用 |
| --- | --- | --- |
| `zero`{.Agda} | `v`{.Agda} | 第二个分量的内部元素 |
| `suc zero`{.Agda} | `u`{.Agda} | 第一个分量的内部元素 |
| `suc (suc zero)`{.Agda} | `s`{.Agda} | 中间集合，是 `q`{.Agda} 处元素的成员 |
| `suc (suc (suc i))`{.Agda} | `γ i`{.Agda} | 原来的环境，位移三格 |
: 原环境之前的三个新位置
<!--ja-->
集合 `s`{.Agda} は `c`{.Agda} の第一成分であり、`δ`{.Agda} は拡張された環境 `v ∷ u ∷ s ∷ γ`{.Agda} である。この配置が構成の記帳のすべてである。

| 位置 | 要素 | 役割 |
| --- | --- | --- |
| `zero`{.Agda} | `v`{.Agda} | 第二成分の内部の要素 |
| `suc zero`{.Agda} | `u`{.Agda} | 第一成分の内部の要素 |
| `suc (suc zero)`{.Agda} | `s`{.Agda} | 中間の集合で、`q`{.Agda} の要素の成員 |
| `suc (suc (suc i))`{.Agda} | `γ i`{.Agda} | 元の環境を三つずらしたもの |
: 元の環境の前に置かれた三つの新しい位置
<!--/-->

```agda
    s : S
    s = c .fst
    δ : Vec S (suc (suc (suc m)))
    δ = v ∷ u ∷ s ∷ γ
```

<!--en-->
**Theorem** (`adequate`{.Agda}) The two directions assemble into an identification of truth values. Satisfaction of `read e ρ q`{.Agda} equals the proposition that the entry at `q`{.Agda} is the value of `e`{.Agda}, packaged as `PairIs`{.Agda}. The proof sends the two implications `out`{.Agda} and `into`{.Agda} to a path by `Ω♯⁺≡`{.Agda}.
<!--zh-->
**定理** (`adequate`{.Agda}) 两个方向合成为真值之间的一个等同。`read e ρ q`{.Agda} 的满足关系等于命题「`q`{.Agda} 处的元素是 `e`{.Agda} 的值」，后者封装为 `PairIs`{.Agda}。证明用 `Ω♯⁺≡`{.Agda} 把两个蕴含 `out`{.Agda} 与 `into`{.Agda} 变成一条路径。
<!--ja-->
**定理** (`adequate`{.Agda}) 二つの向きは、真理値の間の同一視にまとまる。`read e ρ q`{.Agda} の充足は、`q`{.Agda} の要素が `e`{.Agda} の値であるという命題に等しく、後者は `PairIs`{.Agda} として包まれる。証明は、二つの含意 `out`{.Agda} と `into`{.Agda} を `Ω♯⁺≡`{.Agda} でパスに変える。
<!--/-->

```agda
  adequate : ∀ {n m} (e : Expr n) (ρ : Fin n → Fin m) (q : Fin m) (γ : Vec S m)
            → (γ ⊨ read e ρ q) ≡ PairIs ((lookup q γ) .fst) (value e (λ i → (lookup (ρ i) γ) .fst))
  adequate e ρ q γ = Ω♯⁺≡ (out e ρ q γ) (into e ρ q γ)
```

<!--en-->
**Construction** (`member`{.Agda}) As a first application, the formula `member e C`{.Agda} says that the value of `e`{.Agda} belongs to the interpretation of the term `C`{.Agda}. It quantifies over a member of that interpretation and reads `e`{.Agda} at it.
<!--zh-->
**构造** (`member`{.Agda}) 作为第一个应用，公式 `member e C`{.Agda} 说 `e`{.Agda} 的值属于项 `C`{.Agda} 的解释。它对这个解释的成员作量化，并在该成员处读出 `e`{.Agda}。
<!--ja-->
**構成** (`member`{.Agda}) 最初の応用として、論理式 `member e C`{.Agda} は、`e`{.Agda} の値が項 `C`{.Agda} の解釈に属することを述べる。この解釈の成員を量化し、その成員で `e`{.Agda} を読む。
<!--/-->

```agda
  member : ∀ {n} → Expr n → Term S n → Formula S n
  member e C = ∃̇∈ C (read e suc zero)
```

<!--en-->
**Lemma** (`member-out`{.Agda}) If `member e C`{.Agda} is satisfied, then the value of `e`{.Agda} belongs to the interpretation of `C`{.Agda}. The proof eliminates the existential with `recΩ`{.Agda}, since the goal is a membership and hence a null proposition. The witness `t`{.Agda} comes with its membership and with a proof of the reader. By `out`{.Agda}, the reader gives an equation for the underlying set of `t`{.Agda}, and transport along it moves the membership to the value.
<!--zh-->
**引理** (`member-out`{.Agda}) 若 `member e C`{.Agda} 被满足，则 `e`{.Agda} 的值属于 `C`{.Agda} 的解释。证明用 `recΩ`{.Agda} 消去存在量化，因为目标是成员关系，因而是零化命题。见证 `t`{.Agda} 带着它的成员关系和读式的证明。由 `out`{.Agda}，读式给出关于 `t`{.Agda} 的[底层]{.gloss}集合的等式，沿它传输就把成员关系移到这个值上。
<!--ja-->
**補題** (`member-out`{.Agda}) `member e C`{.Agda} が充足されるなら、`e`{.Agda} の値は `C`{.Agda} の解釈に属する。証明は `recΩ`{.Agda} で存在量化を除去する。ゴールは帰属関係なので零化命題だからである。証拠 `t`{.Agda} はその帰属関係と読解式の証明を伴う。`out`{.Agda} により読解式は `t`{.Agda} の基礎となる集合についての等式を与え、それに沿って輸送すると帰属関係が値へ移る。
<!--/-->

```agda
  member-out : ∀ {n} (e : Expr n) (C : Term S n) (γ : Vec S n)
              → ⟨ γ ⊨ member e C ⟩♯ → value e (λ i → (lookup i γ) .fst) ∈ᵗ (⟦ C ⟧ γ) .fst
  member-out e C γ = recΩ (value e (λ i → (lookup i γ) .fst) ∈ (⟦ C ⟧ γ) .fst)
    (λ t → subst (_∈ᵗ (⟦ C ⟧ γ) .fst) (out e suc zero (t .fst ∷ γ) (t .snd .snd)) (t .snd .fst))
```

<!--en-->
**Lemma** (`member-in`{.Agda}) Conversely, if the value of `e`{.Agda} belongs to the interpretation of `C`{.Agda}, then `member e C`{.Agda} is satisfied. The witness is the value itself, made an element of the model, and `into`{.Agda} with `refl`{.Agda} supplies the reader.
<!--zh-->
**引理** (`member-in`{.Agda}) 反过来，若 `e`{.Agda} 的值属于 `C`{.Agda} 的解释，则 `member e C`{.Agda} 被满足。见证就是这个值本身，把它做成模型的元素，读式由取 `refl`{.Agda} 的 `into`{.Agda} 给出。
<!--ja-->
**補題** (`member-in`{.Agda}) 逆に、`e`{.Agda} の値が `C`{.Agda} の解釈に属するなら、`member e C`{.Agda} は充足される。証拠は値そのものをモデルの要素にしたものであり、読解式は `refl`{.Agda} を取った `into`{.Agda} が与える。
<!--/-->

```agda
  member-in : ∀ {n} (e : Expr n) (C : Term S n) (γ : Vec S n)
             → value e (λ i → (lookup i γ) .fst) ∈ᵗ (⟦ C ⟧ γ) .fst → ⟨ γ ⊨ member e C ⟩♯
  member-in e C γ h = ∣ x , h , into e suc zero (x ∷ γ) refl ∣♯
    where
```

<!--en-->
The value becomes an element of the model because it belongs to the interpretation of `C`{.Agda}, which is constructible, and `isL-trans`{.Agda} gives it a certificate. This step builds data. It is different from the elimination in `member-out`{.Agda}, which only uses that the goal is a null proposition.
<!--zh-->
这个值之所以成为模型的元素，是因为它属于 `C`{.Agda} 的解释，而后者是可构造的，`isL-trans`{.Agda} 给了它证书。这一步构造的是数据，不同于 `member-out`{.Agda} 中的消去，后者只用到目标是零化命题。
<!--ja-->
値がモデルの要素になるのは、それが `C`{.Agda} の解釈に属し、後者が構成可能だからであり、`isL-trans`{.Agda} が証明書を与える。この段はデータを構成する。目標が零化命題であることだけを使う `member-out`{.Agda} の除去とは異なる。
<!--/-->

```agda
    x : S
    x = value e (λ i → (lookup i γ) .fst) , isL-trans h ((⟦ C ⟧ γ) .snd)
```

</div>
</details>

<!--en-->
## Tags and keys

A code is a numeral tag paired with a payload. The readers of this section are the expression reader at suitable expressions, with the identity map `id`{.Agda} as assignment of positions, so that each slot is the position of the same name.

**Construction** (`tagAtL`{.Agda}) The formula `tagAtL s k x`{.Agda} says that the entry at `s`{.Agda} is the pair of the numeral `k`{.Agda} with the entry at `x`{.Agda}.
<!--zh-->
## 标签与键

码是数码标签与载荷配成的对。本节的读式都是表达式读式在合适的表达式处的取值，位置的指派取恒等映射 `id`{.Agda}，使每个槽位就是同名的位置。

**构造** (`tagAtL`{.Agda}) 公式 `tagAtL s k x`{.Agda} 说 `s`{.Agda} 处的元素是数码 `k`{.Agda} 与 `x`{.Agda} 处元素所成的对。
<!--ja-->
## タグと鍵

符号は、数項のタグとペイロードの対である。この節の読解式は、適切な式での式の読解式であり、位置の割り当ては恒等写像 `id`{.Agda} で、各スロットは同名の位置になる。

**構成** (`tagAtL`{.Agda}) 論理式 `tagAtL s k x`{.Agda} は、`s`{.Agda} の要素が数項 `k`{.Agda} と `x`{.Agda} の要素の対であることを述べる。
<!--/-->

```agda
tagAtL : ∀ {n} → Fin n → ℕ → Fin n → Formula S n
tagAtL s k x = PairExpression.read
  (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot x)) id s
```

<!--en-->
**Theorem** (`tagAtL-adequate`{.Agda}) Satisfaction of `tagAtL s k x`{.Agda} equals the proposition that the underlying set of the entry at `s`{.Agda} is `pr (# k)`{.Agda} of the underlying set of the entry at `x`{.Agda}.
<!--zh-->
**定理** (`tagAtL-adequate`{.Agda}) `tagAtL s k x`{.Agda} 的满足关系，等于命题「`s`{.Agda} 处元素的[底层]{.gloss}集合是 `# k`{.Agda} 与 `x`{.Agda} 处元素的[底层]{.gloss}集合的 `pr`{.Agda}」。
<!--ja-->
**定理** (`tagAtL-adequate`{.Agda}) `tagAtL s k x`{.Agda} の充足は、`s`{.Agda} の要素の基礎となる集合が、`# k`{.Agda} と `x`{.Agda} の要素の基礎となる集合の `pr`{.Agda} であるという命題に等しい。
<!--/-->

```agda
tagAtL-adequate : ∀ {n} (s : Fin n) (k : ℕ) (x : Fin n) (γ : Vec S n)
  → (γ ⊨ tagAtL s k x)
  ≡ PairIs ((lookup s γ) .fst) (pr (# k) ((lookup x γ) .fst))
```

<!--en-->
**Proof** It is the adequacy theorem `PairExpression.adequate`{.Agda} at this expression.
<!--zh-->
**证明** 这就是充分性定理 `PairExpression.adequate`{.Agda} 在这个表达式处的实例。
<!--ja-->
**証明** これは妥当性定理 `PairExpression.adequate`{.Agda} をこの式で具体化したものである。
<!--/-->

```agda
tagAtL-adequate s k x γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot x)) id s γ
```

<!--en-->
**Construction** (`tagPairAtL`{.Agda}) For a payload that is itself a pair, the formula `tagPairAtL s k a b`{.Agda} reads the numeral `k`{.Agda} paired with the pair of the entries at `a`{.Agda} and `b`{.Agda}, a tag over two components.
<!--zh-->
**构造** (`tagPairAtL`{.Agda}) 当载荷本身是一个对时，公式 `tagPairAtL s k a b`{.Agda} 读出数码 `k`{.Agda} 与 `a`{.Agda}、`b`{.Agda} 处元素所成之对的配对，即两个分量之上的标签。
<!--ja-->
**構成** (`tagPairAtL`{.Agda}) ペイロードがそれ自身対であるとき、論理式 `tagPairAtL s k a b`{.Agda} は、数項 `k`{.Agda} と、`a`{.Agda}、`b`{.Agda} の要素の対との対を読む。二つの成分の上のタグである。
<!--/-->

```agda
tagPairAtL : ∀ {n} → Fin n → ℕ → Fin n → Fin n → Formula S n
tagPairAtL s k a b = PairExpression.read
  (PairExpression.pair (PairExpression.numeral k)
    (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b))) id s
```

<!--en-->
## Sets by extension

Many clauses must say which members a set has rather than recognize a pair. The formula `extAt y φ`{.Agda} says that the set at `y`{.Agda} has exactly the members that satisfy the condition `φ`{.Agda}: it is the conjunction of two universally quantified implications, one from membership to `φ`{.Agda} and one back. It describes a candidate set and says nothing about whether such a set exists.
<!--zh-->
## 按外延描述集合

许多子句需要说明一个集合有哪些成员，而不是识别一个对。公式 `extAt y φ`{.Agda} 说 `y`{.Agda} 处的集合恰好以满足条件 `φ`{.Agda} 的元素为成员：它是两个全称量化的蕴含的合取，一个从成员关系到 `φ`{.Agda}，一个反向。它描述一个候选集合，而对这样的集合是否存在不置一词。
<!--ja-->
## 外延による集合

多くの節は、対を認識するのではなく、集合がどのような成員をもつかを述べなければならない。論理式 `extAt y φ`{.Agda} は、`y`{.Agda} の集合が条件 `φ`{.Agda} を満たす要素をちょうど成員とすることを述べる。これは二つの全称量化された含意の連言であり、一方は帰属関係から `φ`{.Agda} へ、他方はその逆である。これは候補の集合を記述するだけで、そのような集合が存在するかどうかについては何も述べない。
<!--/-->

```agda
extAt : ∀ {n} → Fin n → Formula S (suc n) → Formula S n
extAt y φ = ∀̇ ((var zero ∈̇ var (suc y)) ⇒̇ φ)
         ∧̇ ∀̇ (φ ⇒̇ (var zero ∈̇ var (suc y)))
```

<!--en-->
The evidence for `extAt`{.Agda} is a pair, so its readers and its introduction are the projections and the pairing. They are stated for a fixed position `y`{.Agda}, condition `φ`{.Agda} and environment `γ`{.Agda}.
<!--zh-->
`extAt`{.Agda} 的证据是一个对，所以它的读取引理与引入引理就是投影与配对。它们是对固定的位置 `y`{.Agda}、条件 `φ`{.Agda} 和环境 `γ`{.Agda} 陈述的。
<!--ja-->
`extAt`{.Agda} の証拠は対なので、その読み取りと導入は射影と対の形成である。これらは、固定された位置 `y`{.Agda}、条件 `φ`{.Agda}、環境 `γ`{.Agda} について述べられる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (y : Fin n) (φ : Formula S (suc n)) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`extAt-out`{.Agda}) If `extAt y φ`{.Agda} is satisfied, then every element `z`{.Agda} whose underlying set belongs to the set at `y`{.Agda} satisfies `φ`{.Agda} in the extended environment. The proof is the first projection.
<!--zh-->
**引理** (`extAt-out`{.Agda}) 若 `extAt y φ`{.Agda} 被满足，则[底层]{.gloss}集合属于 `y`{.Agda} 处集合的每个元素 `z`{.Agda}，在扩张后的环境中满足 `φ`{.Agda}。证明是第一投影。
<!--ja-->
**補題** (`extAt-out`{.Agda}) `extAt y φ`{.Agda} が充足されるなら、基礎となる集合が `y`{.Agda} の集合に属する各要素 `z`{.Agda} は、拡張された環境で `φ`{.Agda} を充足する。証明は第一射影である。
<!--/-->

```agda
  extAt-out : ⟨ γ ⊨ extAt y φ ⟩♯ → (z : S)
            → z .fst ∈ᵗ (lookup y γ) .fst → ⟨ (z ∷ γ) ⊨ φ ⟩♯
  extAt-out h = h .fst
```

<!--en-->
**Lemma** (`extAt-in`{.Agda}) Conversely, every element `z`{.Agda} that satisfies `φ`{.Agda} in the extended environment has its underlying set in the set at `y`{.Agda}. The proof is the second projection.
<!--zh-->
**引理** (`extAt-in`{.Agda}) 反过来，在扩张后的环境中满足 `φ`{.Agda} 的每个元素 `z`{.Agda}，其[底层]{.gloss}集合属于 `y`{.Agda} 处的集合。证明是第二投影。
<!--ja-->
**補題** (`extAt-in`{.Agda}) 逆に、拡張された環境で `φ`{.Agda} を充足する各要素 `z`{.Agda} の基礎となる集合は、`y`{.Agda} の集合に属する。証明は第二射影である。
<!--/-->

```agda
  extAt-in : ⟨ γ ⊨ extAt y φ ⟩♯ → (z : S)
           → ⟨ (z ∷ γ) ⊨ φ ⟩♯ → z .fst ∈ᵗ (lookup y γ) .fst
  extAt-in h = h .snd
```

<!--en-->
**Lemma** (`extAt-in-both`{.Agda}) Two such functions together satisfy `extAt y φ`{.Agda}. The proof is the pair of the two functions. Any work with quantifiers inside `φ`{.Agda} is done where `φ`{.Agda} is proved, not here.
<!--zh-->
**引理** (`extAt-in-both`{.Agda}) 两个这样的函数合起来满足 `extAt y φ`{.Agda}。证明是这两个函数所成的对。`φ`{.Agda} 内部量词的工作，在证明 `φ`{.Agda} 的地方完成，而不在这里。
<!--ja-->
**補題** (`extAt-in-both`{.Agda}) 二つのこのような関数を合わせると `extAt y φ`{.Agda} が充足される。証明は二つの関数の対である。`φ`{.Agda} の内部の量化子についての作業は、`φ`{.Agda} を証明する場所で行われ、ここでは行われない。
<!--/-->

```agda
  extAt-in-both : ((z : S) → z .fst ∈ᵗ (lookup y γ) .fst → ⟨ (z ∷ γ) ⊨ φ ⟩♯)
                → ((z : S) → ⟨ (z ∷ γ) ⊨ φ ⟩♯ → z .fst ∈ᵗ (lookup y γ) .fst)
                → ⟨ γ ⊨ extAt y φ ⟩♯
  extAt-in-both f g = f , g
```

</div>
</details>

<!--en-->
## Keys in two layers

A key is an arity paired with a code, and the code is a tag paired with a payload. Recognizing a key therefore takes two layers of pairing, and the expression reader handles any nesting. The arity is kept as a slot instead of being fixed as a numeral, because the clauses must speak about the arity itself.

**Construction** (`arityTagPairAtL`{.Agda}) The formula `arityTagPairAtL c ar k a b`{.Agda} says that the entry at `c`{.Agda} is the pair of the entry at `ar`{.Agda} with the pair of the numeral `k`{.Agda} and the pair of the entries at `a`{.Agda} and `b`{.Agda}. This is the shape of a key whose payload has two components.
<!--zh-->
## 双重配对的键

键是元数与码配成的对，而码是标签与载荷配成的对。因此识别键需要双重配对，而表达式读式可以处理任意的嵌套。元数保持为一个槽位，而不固定为某个数码，因为子句必须谈论元数本身。

**构造** (`arityTagPairAtL`{.Agda}) 公式 `arityTagPairAtL c ar k a b`{.Agda} 说 `c`{.Agda} 处的元素是 `ar`{.Agda} 处元素与下述对所成的对：数码 `k`{.Agda} 与 `a`{.Agda}、`b`{.Agda} 处元素所成之对的配对。这是载荷有两个分量的键的形状。
<!--ja-->
## 二重の鍵

鍵はアリティと符号の対であり、符号はタグとペイロードの対である。したがって鍵の認識には二重の対が要り、式の読解式は任意の入れ子を扱える。アリティは数項に固定せずスロットとして保つ。節がアリティそのものについて語らなければならないからである。

**構成** (`arityTagPairAtL`{.Agda}) 論理式 `arityTagPairAtL c ar k a b`{.Agda} は、`c`{.Agda} の要素が、`ar`{.Agda} の要素と、数項 `k`{.Agda} と `a`{.Agda}、`b`{.Agda} の要素の対との対、との対であることを述べる。これはペイロードが二つの成分をもつ鍵の形である。
<!--/-->

```agda
arityTagPairAtL : ∀ {n} → Fin n → Fin n → ℕ → Fin n → Fin n → Formula S n
arityTagPairAtL c ar k a b = PairExpression.read
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k)
      (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b)))) id c
```

<!--en-->
**Theorem** (`arityTagPairAtL-adequate`{.Agda}) Satisfaction of `arityTagPairAtL c ar k a b`{.Agda} equals the proposition that the underlying set at `c`{.Agda} is the nested Kuratowski pair built from the underlying sets at `ar`{.Agda}, `a`{.Agda} and `b`{.Agda} and the numeral `# k`{.Agda}.
<!--zh-->
**定理** (`arityTagPairAtL-adequate`{.Agda}) `arityTagPairAtL c ar k a b`{.Agda} 的满足关系，等于命题「`c`{.Agda} 处的[底层]{.gloss}集合是由 `ar`{.Agda}、`a`{.Agda}、`b`{.Agda} 处的[底层]{.gloss}集合与数码 `# k`{.Agda} 搭成的嵌套 Kuratowski 有序对」。
<!--ja-->
**定理** (`arityTagPairAtL-adequate`{.Agda}) `arityTagPairAtL c ar k a b`{.Agda} の充足は、`c`{.Agda} の基礎となる集合が、`ar`{.Agda}、`a`{.Agda}、`b`{.Agda} の基礎となる集合と数項 `# k`{.Agda} から組み立てた入れ子の Kuratowski 順序対であるという命題に等しい。
<!--/-->

```agda
arityTagPairAtL-adequate : ∀ {n} (c ar : Fin n) (k : ℕ) (a b : Fin n) (γ : Vec S n)
  → (γ ⊨ arityTagPairAtL c ar k a b)
  ≡ PairIs ((lookup c γ) .fst)
      (pr ((lookup ar γ) .fst)
        (pr (# k) (pr ((lookup a γ) .fst) ((lookup b γ) .fst))))
```

<!--en-->
**Proof** It is `PairExpression.adequate`{.Agda} at the same expression and position. The bounded witnesses and the eliminations of the existentials were handled once, in the theorem for the expression reader.
<!--zh-->
**证明** 这是 `PairExpression.adequate`{.Agda} 在同一表达式和位置处的实例。有界的见证以及存在量化的消去，已经在表达式读式的定理中一次性处理完毕。
<!--ja-->
**証明** これは `PairExpression.adequate`{.Agda} を同じ式と位置で具体化したものである。有界な証拠と存在量化の除去は、式の読解式の定理の中で一度だけ処理されている。
<!--/-->

```agda
arityTagPairAtL-adequate c ar k a b γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k)
      (PairExpression.pair (PairExpression.slot a) (PairExpression.slot b)))) id c γ
```

<!--en-->
**Construction** (`arityTagAtL`{.Agda}) For a payload with a single component, the formula `arityTagAtL c ar k a`{.Agda} replaces the inner pair by the entry at `a`{.Agda}: the entry at `c`{.Agda} is the pair of the entry at `ar`{.Agda} with the pair of the numeral `k`{.Agda} and the entry at `a`{.Agda}.
<!--zh-->
**构造** (`arityTagAtL`{.Agda}) 对只有一个分量的载荷，公式 `arityTagAtL c ar k a`{.Agda} 把内层的对换成 `a`{.Agda} 处的元素：`c`{.Agda} 处的元素是 `ar`{.Agda} 处元素与下述对所成的对，即数码 `k`{.Agda} 与 `a`{.Agda} 处元素的配对。
<!--ja-->
**構成** (`arityTagAtL`{.Agda}) ペイロードの成分が一つの場合、論理式 `arityTagAtL c ar k a`{.Agda} は内側の対を `a`{.Agda} の要素に置き換える。`c`{.Agda} の要素は、`ar`{.Agda} の要素と、数項 `k`{.Agda} と `a`{.Agda} の要素の対との対である。
<!--/-->

```agda
arityTagAtL : ∀ {n} → Fin n → Fin n → ℕ → Fin n → Formula S n
arityTagAtL c ar k a = PairExpression.read
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot a))) id c
```

<!--en-->
**Theorem** (`arityTagAtL-adequate`{.Agda}) Satisfaction of `arityTagAtL c ar k a`{.Agda} equals the proposition that the underlying set at `c`{.Agda} is `pr`{.Agda} of the one at `ar`{.Agda} with `pr (# k)`{.Agda} of the one at `a`{.Agda}.
<!--zh-->
**定理** (`arityTagAtL-adequate`{.Agda}) `arityTagAtL c ar k a`{.Agda} 的满足关系，等于命题「`c`{.Agda} 处的[底层]{.gloss}集合是 `ar`{.Agda} 处[底层]{.gloss}集合与 `a`{.Agda} 处[底层]{.gloss}集合的 `pr (# k)`{.Agda} 所成的 `pr`{.Agda}」。
<!--ja-->
**定理** (`arityTagAtL-adequate`{.Agda}) `arityTagAtL c ar k a`{.Agda} の充足は、`c`{.Agda} の基礎となる集合が、`ar`{.Agda} の基礎となる集合と、`a`{.Agda} の基礎となる集合の `pr (# k)`{.Agda} との `pr`{.Agda} であるという命題に等しい。
<!--/-->

```agda
arityTagAtL-adequate : ∀ {n} (c ar : Fin n) (k : ℕ) (a : Fin n) (γ : Vec S n)
  → (γ ⊨ arityTagAtL c ar k a)
  ≡ PairIs ((lookup c γ) .fst)
      (pr ((lookup ar γ) .fst) (pr (# k) ((lookup a γ) .fst)))
```

<!--en-->
**Proof** It is again `PairExpression.adequate`{.Agda} at the same expression and position.
<!--zh-->
**证明** 这又是 `PairExpression.adequate`{.Agda} 在同一表达式和位置处的实例。
<!--ja-->
**証明** これも `PairExpression.adequate`{.Agda} を同じ式と位置で具体化したものである。
<!--/-->

```agda
arityTagAtL-adequate c ar k a γ = PairExpression.adequate
  (PairExpression.pair (PairExpression.slot ar)
    (PairExpression.pair (PairExpression.numeral k) (PairExpression.slot a))) id c γ
```

<!--en-->
## Environment sets

The predicate `envOverAt`{.Agda} classifies a candidate graph as an environment over a given domain with values in a given range.

**Construction** (`envSetAt`{.Agda}) Combining the predicate with `extAt`{.Agda}, the formula `envSetAt E ar B`{.Agda} says that the set at `E`{.Agda} has exactly the candidate environments over the domain at `ar`{.Agda} with values in the set at `B`{.Agda}. Inside `extAt`{.Agda} the candidate sits at position `zero`{.Agda}, which is why the domain and the range appear as `suc ar`{.Agda} and `suc B`{.Agda}. The formula describes the set of environments and does not construct it.
<!--zh-->
## 环境集

谓词 `envOverAt`{.Agda} 把候选图归类为给定定义域上、取值于给定值域的环境。

**构造** (`envSetAt`{.Agda}) 把这个谓词与 `extAt`{.Agda} 结合，公式 `envSetAt E ar B`{.Agda} 说 `E`{.Agda} 处的集合恰好以 `ar`{.Agda} 处定义域上、取值于 `B`{.Agda} 处集合的候选环境为成员。在 `extAt`{.Agda} 之内，候选位于位置 `zero`{.Agda}，所以定义域和值域写成 `suc ar`{.Agda} 与 `suc B`{.Agda}。这条公式描述环境之集，而并不构造它。
<!--ja-->
## 環境の集合

述語 `envOverAt`{.Agda} は、候補のグラフを、与えられた定義域上で与えられた値域に値をとる環境として分類する。

**構成** (`envSetAt`{.Agda}) この述語を `extAt`{.Agda} と組み合わせると、論理式 `envSetAt E ar B`{.Agda} は、`E`{.Agda} の集合が、`ar`{.Agda} の定義域上で `B`{.Agda} の集合に値をとる候補の環境をちょうど成員とすることを述べる。`extAt`{.Agda} の内側では候補が位置 `zero`{.Agda} にあるので、定義域と値域は `suc ar`{.Agda} と `suc B`{.Agda} として現れる。この論理式は環境の集合を記述するだけで、構成はしない。
<!--/-->

```agda
envSetAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
envSetAt E ar B = extAt E (envOverAt zero (suc ar) (suc B))
```

<!--en-->
## The successor

An arity is a set, and the clauses must say that one arity is the successor of another. On the side of the hierarchy, `sucAt i j`{.Agda} says that the set at `j`{.Agda} is the successor of the set at `i`{.Agda}. It is a Δ₀ formula and names no constant. We transport it to the model by `liftFo`{.Agda}; the certificate of constructibility for its constants is the trivial one, written `_`{.Agda}.

**Construction** (`sucAtL`{.Agda}) The formula `sucAtL i j`{.Agda} is the lift of `sucAt i j`{.Agda} to the model.
<!--zh-->
## 后继

元数是集合，子句必须说一个元数是另一个的后继。在[层级]{.term-ref #hierarchy}一侧，`sucAt i j`{.Agda} 说 `j`{.Agda} 处的集合是 `i`{.Agda} 处集合的后继。它是 Δ₀ 公式，不含常元。我们用 `liftFo`{.Agda} 把它搬到模型中；它的常元的可构造性证书是平凡的，写作 `_`{.Agda}。

**构造** (`sucAtL`{.Agda}) 公式 `sucAtL i j`{.Agda} 是 `sucAt i j`{.Agda} 提升到模型中的结果。
<!--ja-->
## 後者

アリティは集合であり、節は、あるアリティが別のアリティの後者であると述べなければならない。階層の側では、`sucAt i j`{.Agda} は、`j`{.Agda} の集合が `i`{.Agda} の集合の後者であることを述べる。これは Δ₀ の論理式で、定数を含まない。これを `liftFo`{.Agda} でモデルに移す。その定数の構成可能性の証明書は自明なもので、`_`{.Agda} と書かれる。

**構成** (`sucAtL`{.Agda}) 論理式 `sucAtL i j`{.Agda} は、`sucAt i j`{.Agda} をモデルに持ち上げたものである。
<!--/-->

```agda
sucAtL : ∀ {n} → Fin n → Fin n → Formula S n
sucAtL i j = liftFo (sucAt i j) _
```

<!--en-->
**Theorem** (`sucAtL-adequate`{.Agda}) Satisfaction of `sucAtL i j`{.Agda} equals the proposition that the underlying set at `j`{.Agda} is `sucV`{.Agda} of the underlying set at `i`{.Agda}.
<!--zh-->
**定理** (`sucAtL-adequate`{.Agda}) `sucAtL i j`{.Agda} 的满足关系，等于命题「`j`{.Agda} 处的[底层]{.gloss}集合是 `i`{.Agda} 处[底层]{.gloss}集合的 `sucV`{.Agda}」。
<!--ja-->
**定理** (`sucAtL-adequate`{.Agda}) `sucAtL i j`{.Agda} の充足は、`j`{.Agda} の基礎となる集合が `i`{.Agda} の基礎となる集合の `sucV`{.Agda} であるという命題に等しい。
<!--/-->

```agda
sucAtL-adequate : ∀ {n} (i j : Fin n) (γ : Vec S n)
  → (γ ⊨ sucAtL i j) ≡ PairIs ((lookup j γ) .fst) (sucV ((lookup i γ) .fst))
```

<!--en-->
**Proof** Three paths compose. The transfer theorem `transferFo`{.Agda} equates satisfaction in the model with satisfaction of `sucAt i j`{.Agda} at the projected environment, using `Δ₀-sucAt`{.Agda}. The adequacy theorem `sucAt-adequate`{.Agda} of the hierarchy rewrites that satisfaction as the equation between the interpreted values. Finally `lookup-fst`{.Agda} moves the two lookups of the projected environment to projections of lookups in `γ`{.Agda}, and `cong₂ PairIs`{.Agda} reassembles the equation.
<!--zh-->
**证明** 三条路径复合。转移定理 `transferFo`{.Agda} 借助 `Δ₀-sucAt`{.Agda}，把模型中的满足关系等同于 `sucAt i j`{.Agda} 在投影后环境中的满足关系。[层级]{.term-ref #hierarchy}一侧的充分性定理 `sucAt-adequate`{.Agda} 把这个满足关系改写为所解释的值之间的等式。最后 `lookup-fst`{.Agda} 把投影后环境的两次查值移成 `γ`{.Agda} 中查值的投影，`cong₂ PairIs`{.Agda} 再重新装配这个等式。
<!--ja-->
**証明** 三つのパスを合成する。転送定理 `transferFo`{.Agda} は、`Δ₀-sucAt`{.Agda} を使って、モデルでの充足を、射影された環境での `sucAt i j`{.Agda} の充足と等しくする。階層側の妥当性定理 `sucAt-adequate`{.Agda} が、その充足を解釈された値の間の等式として書き換える。最後に `lookup-fst`{.Agda} が射影された環境の二つの参照を `γ`{.Agda} での参照の射影に移し、`cong₂ PairIs`{.Agda} が等式を組み立て直す。
<!--/-->

```agda
sucAtL-adequate i j γ =
    transferFo (sucAt i j) _ (Δ₀-sucAt i j) γ
  ∙ sucAt-adequate i j (map (λ p → p .fst) γ)
  ∙ cong₂ PairIs (lookup-fst j γ) (cong sucV (lookup-fst i γ))
```

<!--en-->
## Extending an environment

A quantifier extends the environment by a new head value. On the side of the hierarchy, `consAt e' m e`{.Agda} says that the graph at `e'`{.Agda} is the graph of `cons m g`{.Agda} when the graph at `e`{.Agda} is that of `g`{.Agda}: it has the entry for index zero with the value at `m`{.Agda}, every entry of the old graph reappears with its index shifted, and every entry of the new graph is one of these. Lifting this formula to the model by `liftFo`{.Agda} needs a certificate `BoundedFo InL`{.Agda}, which records for every occurrence of a constant that it is constructible. The formula names no constant, so the certificates are trivial at the leaves, but they must follow the shape of the formula.

**Lemma** (`numL`{.Agda}) The ambient numeral `# k`{.Agda} is constructible. The proof transports the certificate of the internal numeral `numeralL k`{.Agda} along `numeralL-fst`{.Agda}.
<!--zh-->
## 扩张环境

量词用一个新的首位取值来扩张环境。在[层级]{.term-ref #hierarchy}一侧，`consAt e' m e`{.Agda} 说：当 `e`{.Agda} 处的图是 `g`{.Agda} 的图时，`e'`{.Agda} 处的图是 `cons m g`{.Agda} 的图。它含有下标零处取值为 `m`{.Agda} 处元素的条目，旧图的每个条目都带着移位后的下标重新出现，而新图的每个条目都是这两类之一。用 `liftFo`{.Agda} 把这条公式提升到模型中，需要证书 `BoundedFo InL`{.Agda}，它逐次出现地记录每个常元都是可构造的。这条公式不含常元，所以证书在叶子处是平凡的，但它们必须沿着公式的形状。

**引理** (`numL`{.Agda}) 外围数码 `# k`{.Agda} 是可构造的。证明把内部数码 `numeralL k`{.Agda} 的证书沿 `numeralL-fst`{.Agda} 传输。
<!--ja-->
## 環境の拡張

量化子は環境を新しい先頭の値で拡張する。階層の側では、`consAt e' m e`{.Agda} は、`e`{.Agda} のグラフが `g`{.Agda} のグラフであるとき、`e'`{.Agda} のグラフが `cons m g`{.Agda} のグラフであることを述べる。添字零の項目で値が `m`{.Agda} の要素であるものをもち、古いグラフの各項目が添字をずらして再び現れ、新しいグラフの各項目はこのいずれかである。この論理式を `liftFo`{.Agda} でモデルに持ち上げるには証明書 `BoundedFo InL`{.Agda} が要り、これは定数の出現ごとにそれが構成可能であることを記録する。この論理式は定数を含まないので、証明書は葉では自明であるが、論理式の形に従わなければならない。

**補題** (`numL`{.Agda}) 外側の数項 `# k`{.Agda} は構成可能である。証明では、内部の数項 `numeralL k`{.Agda} の証明書を `numeralL-fst`{.Agda} に沿って輸送する。
<!--/-->

```agda
numL : (k : ℕ) → InL (# k)
numL k = subst (λ w → ⟨ isL w ⟩) (numeralL-fst k) (numeralL k .snd)
```

<!--en-->
**Construction** (`bddSgl0`{.Agda} `bddPair0`{.Agda} `bddTag0`{.Agda} `bddShift`{.Agda} `bddCons`{.Agda})

- `bddSgl0`{.Agda} is the certificate for `sgl0At`{.Agda}, which says that a set is the singleton of the empty set.
- `bddPair0`{.Agda} is the certificate for `pair0At`{.Agda}, which says that a set is the pair of the empty set with another set.
- `bddTag0`{.Agda} is the certificate for `tag0At`{.Agda}, which says that a set is the pair of the empty set with another set in the Kuratowski sense.
- `bddShift`{.Agda} is the certificate for `shiftPairAt`{.Agda}, which says that one entry is the shift of another.
- `bddCons`{.Agda} is the certificate for `consAt`{.Agda}, assembled from the others.
<!--zh-->
**构造** (`bddSgl0`{.Agda} `bddPair0`{.Agda} `bddTag0`{.Agda} `bddShift`{.Agda} `bddCons`{.Agda})

- `bddSgl0`{.Agda} 是 `sgl0At`{.Agda} 的证书，后者说一个集合是空集的单元素集。
- `bddPair0`{.Agda} 是 `pair0At`{.Agda} 的证书，后者说一个集合是空集与另一个集合的无序对。
- `bddTag0`{.Agda} 是 `tag0At`{.Agda} 的证书，后者说一个集合是空集与另一个集合的 Kuratowski 有序对。
- `bddShift`{.Agda} 是 `shiftPairAt`{.Agda} 的证书，后者说一个条目是另一个条目的移位。
- `bddCons`{.Agda} 是 `consAt`{.Agda} 的证书，由其余几个装配而成。
<!--ja-->
**構成** (`bddSgl0`{.Agda} `bddPair0`{.Agda} `bddTag0`{.Agda} `bddShift`{.Agda} `bddCons`{.Agda})

- `bddSgl0`{.Agda} は `sgl0At`{.Agda} の証明書であり、`sgl0At`{.Agda} は集合が空集合の一元集合であることを述べる。
- `bddPair0`{.Agda} は `pair0At`{.Agda} の証明書であり、`pair0At`{.Agda} は集合が空集合と別の集合の非順序対であることを述べる。
- `bddTag0`{.Agda} は `tag0At`{.Agda} の証明書であり、`tag0At`{.Agda} は集合が空集合と別の集合の Kuratowski 順序対であることを述べる。
- `bddShift`{.Agda} は `shiftPairAt`{.Agda} の証明書であり、`shiftPairAt`{.Agda} はある項目が別の項目のずらしであることを述べる。
- `bddCons`{.Agda} は `consAt`{.Agda} の証明書であり、ほかのものから組み立てられる。
<!--/-->

```agda
private
  bddSgl0 : ∀ {n} (k : Fin n) → BoundedFo InL (sgl0At k)
  bddSgl0 k = (_ , (_ , _)) , (_ , (_ , _))
```

<!--en-->
The certificate for `pair0At`{.Agda} has the same form, with one more bounded conjunct.
<!--zh-->
`pair0At`{.Agda} 的证书形式相同，只是多一个有界的合取项。
<!--ja-->
`pair0At`{.Agda} の証明書も同じ形で、有界な連言項が一つ多い。
<!--/-->

```agda
  bddPair0 : ∀ {n} (k j : Fin n) → BoundedFo InL (pair0At k j)
  bddPair0 k j = (_ , (_ , _)) , ((_ , _) , (_ , ((_ , _) , (_ , _))))
```

<!--en-->
The formula `tag0At`{.Agda} combines `sgl0At`{.Agda} and `pair0At`{.Agda} in the pattern of `prAt`{.Agda}: a member that is the singleton, a member that is the pair, and no other member. Its certificate pairs the certificates of its conjuncts.
<!--zh-->
公式 `tag0At`{.Agda} 按 `prAt`{.Agda} 的模式把 `sgl0At`{.Agda} 与 `pair0At`{.Agda} 合在一起：一个是单元素集的成员，一个是无序对的成员，没有别的成员。它的证书把各合取项的证书配成对。
<!--ja-->
論理式 `tag0At`{.Agda} は `prAt`{.Agda} の型に従って `sgl0At`{.Agda} と `pair0At`{.Agda} を組み合わせる。一元集合である成員、非順序対である成員があり、ほかの成員はない。その証明書は各連言項の証明書を対にする。
<!--/-->

```agda
  bddTag0 : ∀ {n} (s x : Fin n) → BoundedFo InL (tag0At s x)
  bddTag0 {n} s x =
```

<!--en-->
The three components are the certificate of the first member, then those of the second member and of the bounded universal conjunct, each at the environment depth that its quantifiers create.
<!--zh-->
三个分量依次是第一个成员的证书、第二个成员的证书，以及有界全称合取项的证书，每个都取其量词所造成的环境深度。
<!--ja-->
三つの成分は、第一の成員の証明書、第二の成員の証明書、有界な全称の連言項の証明書であり、それぞれ量化子が作る環境の深さで取られる。
<!--/-->

```agda
      (_ , bddSgl0 {suc n} zero)
    , ( (_ , bddPair0 {suc n} zero (suc x))
      , (_ , (bddSgl0 {suc n} zero , bddPair0 {suc n} zero (suc x))) )
```

<!--en-->
The formula `shiftPairAt`{.Agda} also has a trivial certificate, written `_`{.Agda}.
<!--zh-->
公式 `shiftPairAt`{.Agda} 的证书同样是平凡的，写作 `_`{.Agda}。
<!--ja-->
論理式 `shiftPairAt`{.Agda} の証明書も自明なもので、`_`{.Agda} と書かれる。
<!--/-->

```agda
  bddShift : ∀ {n} (p' p : Fin n) → BoundedFo InL (shiftPairAt p' p)
  bddShift p' p = _
```

<!--en-->
The certificate `bddCons`{.Agda} follows the three conjuncts of `consAt`{.Agda} in order. The first conjunct is the entry for index zero, certified by `bddTag0`{.Agda} one binder deeper.
<!--zh-->
证书 `bddCons`{.Agda} 依次对应 `consAt`{.Agda} 的三个合取项。第一个合取项是下标零处的条目，由深一重约束子下的 `bddTag0`{.Agda} 证明。
<!--ja-->
証明書 `bddCons`{.Agda} は `consAt`{.Agda} の三つの連言項に順に従う。第一の連言項は添字零の項目であり、束縛子一つ分深い所での `bddTag0`{.Agda} が証明する。
<!--/-->

```agda
  bddCons : ∀ {n} (e' m e : Fin n) → BoundedFo InL (consAt e' m e)
  bddCons {n} e' m e =
      (_ , bddTag0 {suc n} zero (suc m))
```

<!--en-->
The second conjunct says that every old entry has its shift in the new graph, and it is certified by `bddShift`{.Agda} two binders deep.
<!--zh-->
第二个合取项说旧图的每个条目都有其移位出现在新图中，它由深两重约束子下的 `bddShift`{.Agda} 证明。
<!--ja-->
第二の連言項は、古い各項目のずらしが新しいグラフにあることを述べ、束縛子二つ分深い所での `bddShift`{.Agda} が証明する。
<!--/-->

```agda
    , ( (_ , (_ , bddShift {suc (suc n)} zero (suc zero)))
```

<!--en-->
The third conjunct says that every new entry is the entry for index zero or the shift of an old entry, and it uses both certificates.
<!--zh-->
第三个合取项说新图的每个条目要么是下标零处的条目，要么是某个旧条目的移位，它同时用到两种证书。
<!--ja-->
第三の連言項は、新しい各項目が添字零の項目か古い項目のずらしであることを述べ、両方の証明書を使う。
<!--/-->

```agda
      , (_ , ( bddTag0 {suc n} zero (suc m)
             , (_ , bddShift {suc (suc n)} (suc zero) zero) )) )
```

<!--en-->
**Construction** (`consAtL`{.Agda}) The formula `consAtL e' m e`{.Agda} is the lift of `consAt e' m e`{.Agda} to the model, with `bddCons`{.Agda} as the certificate.
<!--zh-->
**构造** (`consAtL`{.Agda}) 公式 `consAtL e' m e`{.Agda} 是 `consAt e' m e`{.Agda} 提升到模型中的结果，以 `bddCons`{.Agda} 为证书。
<!--ja-->
**構成** (`consAtL`{.Agda}) 論理式 `consAtL e' m e`{.Agda} は、`consAt e' m e`{.Agda} を証明書 `bddCons`{.Agda} でモデルに持ち上げたものである。
<!--/-->

```agda
consAtL : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
consAtL e' m e = liftFo (consAt e' m e) (bddCons e' m e)
```

<!--en-->
**Theorem** (`consAtL-adequate`{.Agda}) Suppose that the underlying set at `e`{.Agda} is the graph `env g`{.Agda} of a family `g : Fin k → V♯`{.Agda}. Then satisfaction of `consAtL e' m e`{.Agda} equals the proposition that the underlying set at `e'`{.Agda} is the graph of `cons m' g`{.Agda}, where `m'`{.Agda} is the underlying set at `m`{.Agda}. The formula classifies a candidate against an environment that is already coded, and it does not construct one.
<!--zh-->
**定理** (`consAtL-adequate`{.Agda}) 设 `e`{.Agda} 处的[底层]{.gloss}集合是族 `g : Fin k → V♯`{.Agda} 的图 `env g`{.Agda}。那么 `consAtL e' m e`{.Agda} 的满足关系，等于命题「`e'`{.Agda} 处的[底层]{.gloss}集合是 `cons m' g`{.Agda} 的图，其中 `m'`{.Agda} 是 `m`{.Agda} 处的[底层]{.gloss}集合」。这条公式针对一个已经编码的环境对候选作分类，而不构造环境。
<!--ja-->
**定理** (`consAtL-adequate`{.Agda}) `e`{.Agda} の基礎となる集合が、族 `g : Fin k → V♯`{.Agda} のグラフ `env g`{.Agda} であるとする。このとき `consAtL e' m e`{.Agda} の充足は、`e'`{.Agda} の基礎となる集合が `cons m' g`{.Agda} のグラフであるという命題に等しい。ここで `m'`{.Agda} は `m`{.Agda} の基礎となる集合である。この論理式は、すでに符号化された環境に対して候補を分類するだけで、環境を構成しない。
<!--/-->

```agda
consAtL-adequate : ∀ {n} (e' m e : Fin n) (γ : Vec S n)
  {k : ℕ} (g : Fin k → V♯)
  → (lookup e γ) .fst ≡ env g
  → (γ ⊨ consAtL e' m e)
  ≡ PairIs ((lookup e' γ) .fst) (env (cons ((lookup m γ) .fst) g))
```

<!--en-->
**Proof** The first two paths bring the statement to the hierarchy. The transfer theorem `transferFo`{.Agda} equates satisfaction in the model with satisfaction of `consAt e' m e`{.Agda} at the projected environment, using the certificate `bddCons`{.Agda} and the Δ₀ property. The adequacy theorem `consAt-adequate`{.Agda} of the hierarchy then identifies that satisfaction with the extension of the graph. It needs the hypothesis in projected form, which `lookup-fst e γ`{.Agda} and `hE`{.Agda} provide.
<!--zh-->
**证明** 前两条路径把陈述带到[层级]{.term-ref #hierarchy}一侧。转移定理 `transferFo`{.Agda} 借助证书 `bddCons`{.Agda} 和 Δ₀ 性质，把模型中的满足关系等同于 `consAt e' m e`{.Agda} 在投影后环境中的满足关系。[层级]{.term-ref #hierarchy}一侧的充分性定理 `consAt-adequate`{.Agda} 再把这个满足关系等同于图的扩张。它需要投影形式的假设，由 `lookup-fst e γ`{.Agda} 与 `hE`{.Agda} 提供。
<!--ja-->
**証明** 最初の二つのパスが主張を階層の側へ運ぶ。転送定理 `transferFo`{.Agda} は、証明書 `bddCons`{.Agda} と Δ₀ の性質を使って、モデルでの充足を、射影された環境での `consAt e' m e`{.Agda} の充足と等しくする。続いて階層側の妥当性定理 `consAt-adequate`{.Agda} が、その充足をグラフの拡張と同一視する。これは射影された形の仮定を必要とし、`lookup-fst e γ`{.Agda} と `hE`{.Agda} がそれを与える。
<!--/-->

```agda
consAtL-adequate e' m e γ g hE =
    transferFo (consAt e' m e) (bddCons e' m e) (Δ₀-consAt e' m e) γ
  ∙ consAt-adequate e' m e (map (λ p → p .fst) γ) g
      (lookup-fst e γ ∙ hE)
```

<!--en-->
The last path moves the two remaining lookups to projections of lookups in `γ`{.Agda}, using `lookup-fst`{.Agda} for the entry at `e'`{.Agda} and `cong`{.Agda} under `λ w → env (cons w g)`{.Agda} for the entry at `m`{.Agda}. The chain ends at the stated identification.
<!--zh-->
最后一条路径把剩下的两次查值移成 `γ`{.Agda} 中查值的投影：对 `e'`{.Agda} 处的元素用 `lookup-fst`{.Agda}，对 `m`{.Agda} 处的元素在 `λ w → env (cons w g)`{.Agda} 之下用 `cong`{.Agda}。这条链恰好终于所陈述的等同。
<!--ja-->
最後のパスは、残る二つの参照を `γ`{.Agda} での参照の射影に移す。`e'`{.Agda} の要素には `lookup-fst`{.Agda} を、`m`{.Agda} の要素には `λ w → env (cons w g)`{.Agda} の下で `cong`{.Agda} を使う。連鎖は述べられた同一視で終わる。
<!--/-->

```agda
  ∙ cong₂ PairIs (lookup-fst e' γ)
      (cong (λ w → env (cons w g)) (lookup-fst m γ))
```

<!--en-->
## Recap

The reader `read`{.Agda} of the expression language recognizes a compound value inside the model through a constructible intermediate set, and `adequate`{.Agda} identifies its satisfaction with an equation between sets, in the directions `out`{.Agda} and `into`{.Agda}. Its application `member`{.Agda} places the value of an expression in the interpretation of a term. The tag and key readers `tagAtL`{.Agda}, `tagPairAtL`{.Agda}, `arityTagPairAtL`{.Agda} and `arityTagAtL`{.Agda} are specializations of it, and `tagAtL-adequate`{.Agda}, `arityTagPairAtL-adequate`{.Agda} and `arityTagAtL-adequate`{.Agda} read off their meaning. The formula `extAt`{.Agda} describes a set by its members, with the readers `extAt-out`{.Agda} and `extAt-in`{.Agda} and the introduction `extAt-in-both`{.Agda}, and `envSetAt`{.Agda} uses it to describe the set of environments. Finally `sucAtL`{.Agda} and `consAtL`{.Agda} lift the successor and the extension of an environment from the hierarchy to the model, with adequacy theorems obtained from the transfer theorem. Thus every compound value that a coded satisfaction recursion has to recognize can be described by a formula in the model, together with an equation between ambient sets that says what the formula means.
<!--zh-->
## 小结

表达式语言的读式 `read`{.Agda} 通过一个可构造的中间集合在模型内部识别复合值，`adequate`{.Agda} 把它的满足关系等同于集合之间的等式，方向由 `out`{.Agda} 与 `into`{.Agda} 给出。它的应用 `member`{.Agda} 把表达式的值放进项的解释之中。标签与键的读式 `tagAtL`{.Agda}、`tagPairAtL`{.Agda}、`arityTagPairAtL`{.Agda} 与 `arityTagAtL`{.Agda} 是它的特化，`tagAtL-adequate`{.Agda}、`arityTagPairAtL-adequate`{.Agda} 与 `arityTagAtL-adequate`{.Agda} 读出它们的含义。公式 `extAt`{.Agda} 按成员描述集合，配有读取引理 `extAt-out`{.Agda}、`extAt-in`{.Agda} 与引入引理 `extAt-in-both`{.Agda}，`envSetAt`{.Agda} 用它描述环境之集。最后，`sucAtL`{.Agda} 与 `consAtL`{.Agda} 把后继和环境扩张从[层级]{.term-ref #hierarchy}提升到模型，它们的充分性定理由转移定理得到。因此，码化满足关系递归要识别的每个复合值，都可以用模型中的一条公式来描述，并配有一个说明这条公式含义的外围集合之间的等式。
<!--ja-->
## まとめ

式の言語の読解式 `read`{.Agda} は、構成可能な中間の集合を通して、モデルの内部で複合的な値を認識する。`adequate`{.Agda} はその充足を集合の間の等式と同一視し、その向きは `out`{.Agda} と `into`{.Agda} で与えられる。応用 `member`{.Agda} は、式の値を項の解釈に入れる。タグと鍵の読解式 `tagAtL`{.Agda}、`tagPairAtL`{.Agda}、`arityTagPairAtL`{.Agda}、`arityTagAtL`{.Agda} はその特殊化であり、`tagAtL-adequate`{.Agda}、`arityTagPairAtL-adequate`{.Agda}、`arityTagAtL-adequate`{.Agda} がそれらの意味を読み取る。論理式 `extAt`{.Agda} は成員によって集合を記述し、読み取りの補題 `extAt-out`{.Agda}、`extAt-in`{.Agda} と導入の補題 `extAt-in-both`{.Agda} をもつ。`envSetAt`{.Agda} はそれを用いて環境の集合を記述する。最後に `sucAtL`{.Agda} と `consAtL`{.Agda} は、後者と環境の拡張を階層からモデルへ持ち上げ、その妥当性定理は転送定理から得られる。したがって、符号化された充足関係の再帰が認識しなければならない複合的な値はどれも、モデルの論理式で記述でき、その意味を述べる周囲の集合の間の等式が対になる。
<!--/-->
