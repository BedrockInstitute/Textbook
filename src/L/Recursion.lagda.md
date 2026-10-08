```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Internalizing recursive definitions in L
<!--zh-->
# L 中递归定义的内部化
<!--ja-->
# L における再帰的定義の内部化
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing; Ω♯⁺Resizing )
```

<!--en-->
This chapter internalizes recursive definitions in the constructible universe. A `Recursion`{.Agda} is a domain together with a formula that has exactly one value at each point of the domain; replacement collects the values into the set `table`{.Agda}, from which the value function `val`{.Agda} is read off, with `val-uniq`{.Agda}. The chapter also covers a definition given by a function of the metatheory (`Definition`{.Agda}) and a family indexed by a small type (`smallDom`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中把递归定义内部化。`Recursion`{.Agda} 由一个论域和一个公式组成，该公式在论域的每一点上恰有一个值；替换把这些值收集成集合 `table`{.Agda}，由它读出取值函数 `val`{.Agda}，并有 `val-uniq`{.Agda}。本章还处理由元理论中的函数给出的定义 (`Definition`{.Agda}) 和以小类型为索引的族 (`smallDom`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において再帰的定義を内部化する。`Recursion`{.Agda} は論域と、論域の各点でちょうど一つの値をもつ論理式の組であり、置換によってそれらの値が集合 `table`{.Agda} に集められ、そこから値の関数 `val`{.Agda} が読み取られ、`val-uniq`{.Agda} が成り立つ。メタ理論の関数で与えられる定義 (`Definition`{.Agda}) と、小さい型で添字づけられた族 (`smallDom`{.Agda}) も扱う。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Recursion {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; sepSheaf; module Connectives )
open import Base.InternalClassical using ( extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset-mono; isSheafL )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( boundingOrd )
open import L.Stage {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS )
open import L.Axioms.Full {ℓ} Ω♯⁺r using ( hasReplacementL )
```

<!--en-->
## The constructible structure

A recursion lives inside `L`, so its formulas, its domain and its values are all read in the structure `𝒮ʟ`{.Agda}. Opening it names the carrier `S`{.Agda} of constructible sets and the membership `_∈ˢ_`{.Agda}, whose truth values are null propositions; `⟨_⟩♯`{.Agda} takes the underlying type of such a truth value. Membership in the ambient hierarchy `V♯`{.Agda}, which orders stages, is written `_∈ᵗ_`{.Agda}. The module `Connectives`{.Agda} supplies the logical operations on null propositions, among them the conjunction `_∧̃_`{.Agda} and the sheaf existential `∃̃[_]`{.Agda}.
<!--zh-->
## 可构造结构

递归在 `L` 之内，所以它的公式、论域与取值都在结构 `𝒮ʟ`{.Agda} 中解读。打开该结构就得到可构造集合的载体 `S`{.Agda} 与成员关系 `_∈ˢ_`{.Agda}，其真值是零化命题；`⟨_⟩♯`{.Agda} 取这样的真值的底层类型。外围[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中的成员关系用来比较[层]{.term-ref #stage}，写作 `_∈ᵗ_`{.Agda}。模块 `Connectives`{.Agda} 提供零化命题上的逻辑运算，其中有合取 `_∧̃_`{.Agda} 和层化存在量化 `∃̃[_]`{.Agda}。
<!--ja-->
## 構成可能構造

再帰は `L` の内部にあるので、その論理式、論域、値はすべて構造 `𝒮ʟ`{.Agda} で読む。この構造を開くと、構成可能集合の台 `S`{.Agda} と、真理値が零化命題である帰属関係 `_∈ˢ_`{.Agda} が得られる。`⟨_⟩♯`{.Agda} はそのような真理値の基礎型をとる。段階を比べる周囲の階層 `V♯`{.Agda} の帰属関係は `_∈ᵗ_`{.Agda} と書く。モジュール `Connectives`{.Agda} は零化命題の上の論理演算を与え、その中に連言 `_∧̃_`{.Agda} と層化存在量化 `∃̃[_]`{.Agda} がある。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
A [class]{.term-ref #class} of `L` is a function `S → Ω♯⁺ ℓ`{.Agda}. The module `ModelL`{.Agda} provides `SetOf`{.Agda}: for a class `Q`{.Agda}, an element of `SetOf Q`{.Agda} is a constructible set together with the equality of its membership truth values with `Q`{.Agda}, that is, a set whose members are exactly the elements of the class. Replacement will return its values in this form.
<!--zh-->
`L` 的[类]{.term-ref #class}是函数 `S → Ω♯⁺ ℓ`{.Agda}。模块 `ModelL`{.Agda} 提供 `SetOf`{.Agda}：对类 `Q`{.Agda}，`SetOf Q`{.Agda} 的元素是一个可构造集合，连同它的成员关系真值与 `Q`{.Agda} 相等的证明，也就是成员恰为该类元素的集合。替换将以这种形式返回取值。
<!--ja-->
`L` の[クラス]{.term-ref #class}は関数 `S → Ω♯⁺ ℓ`{.Agda} である。モジュール `ModelL`{.Agda} は `SetOf`{.Agda} を与える。クラス `Q`{.Agda} に対して `SetOf Q`{.Agda} の要素は、構成可能集合と、その帰属の真理値が `Q`{.Agda} に等しいことの証明の組であり、要素がちょうどそのクラスの元である集合にほかならない。置換は値をこの形で返す。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
```

<!--en-->
Formulas of the first-order syntax are evaluated in `L` by the module `AbsL`{.Agda}. Its satisfaction `_⊨_`{.Agda} sends an [environment]{.term-ref #variable-environment} `γ`{.Agda} and a formula `φ`{.Agda} whose constants lie in `L` to a null proposition. The environment `y ∷ x ∷ []`{.Agda} assigns `y`{.Agda} to the first variable and `x`{.Agda} to the second, so a formula with two free variables reads its value first and its index second.
<!--zh-->
一阶语法的公式由模块 `AbsL`{.Agda} 在 `L` 中求值。它的满足关系 `_⊨_`{.Agda} 把[环境]{.term-ref #variable-environment} `γ`{.Agda} 和常元取自 `L` 的公式 `φ`{.Agda} 送到一个零化命题。环境 `y ∷ x ∷ []`{.Agda} 把 `y`{.Agda} 指派给第一个变元，把 `x`{.Agda} 指派给第二个，所以带两个自由变元的公式先读取值，再读取索引。
<!--ja-->
一階構文の論理式は、モジュール `AbsL`{.Agda} によって `L` の中で評価される。その充足関係 `_⊨_`{.Agda} は、[環境]{.term-ref #variable-environment} `γ`{.Agda} と、定数が `L` にある論理式 `φ`{.Agda} を零化命題に送る。環境 `y ∷ x ∷ []`{.Agda} は `y`{.Agda} を第一の変数に、`x`{.Agda} を第二の変数に割り当てるので、自由変数を二つもつ論理式は、値を先に、添字を後に読む。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## What a recursion supplies

A recursive definition is given from outside as a rule that produces a value at each point of a domain. To collect its values into a set of `L`, the rule has to be written inside `L`, and a recursion records exactly that. The domain `dom`{.Agda} is a constructible set of indices. The graph `graph`{.Agda} is a formula with two free variables, the value first and the index second. Its constants may be arbitrary elements of `L`, so a recursion that reads an earlier table names that table in its graph.

The third field, functionality, asks for exactly one value at every index of the domain. For `x`{.Agda} in `dom`{.Agda}, the type of values `y`{.Agda} paired with a proof that the graph holds at `y ∷ x ∷ []`{.Agda} must be [contractible]{.term-ref #contractible}: its centre is the value, and the contraction says that any other value satisfying the graph is equal to it.
<!--zh-->
## 递归须提供什么

递归定义是从外部以一条规则给出的，它在论域的每一点产生一个值。要把这些值收集成 `L` 中的集合，规则必须在 `L` 之内写出，而递归记录的正是这件事。论域 `dom`{.Agda} 是由索引组成的可构造集合。图 `graph`{.Agda} 是带两个自由变元的公式，先值后索引。它的常元可以是 `L` 的任意元素，所以读取先前一张表的递归，会在图中指名那张表。

第三个字段是函数性，要求在论域的每个索引上恰有一个值。对 `dom`{.Agda} 中的 `x`{.Agda}，由值 `y`{.Agda} 与「图在 `y ∷ x ∷ []`{.Agda} 处成立」的证明配成的类型必须是[可缩]{.term-ref #contractible}的：中心给出取值，收缩则说明任何其他满足图的值都与它相等。
<!--ja-->
## 再帰が与えるもの

再帰的定義は外側から、論域の各点で値を生む規則として与えられる。その値を `L` の集合に集めるには、規則を `L` の内部で書かなければならず、再帰はまさにそれを記録する。論域 `dom`{.Agda} は添字からなる構成可能集合である。グラフ `graph`{.Agda} は自由変数を二つもつ論理式で、値を先に、添字を後に読む。その定数は `L` の任意の要素でよいので、先に作った表を読む再帰は、グラフの中でその表を名指す。

第三のフィールドである関数性は、論域の各添字でちょうど一つの値があることを求める。`dom`{.Agda} の `x`{.Agda} について、値 `y`{.Agda} と「グラフが `y ∷ x ∷ []`{.Agda} で成り立つ」ことの証明との対の型は[可縮]{.term-ref #contractible}でなければならない。その中心が値を与え、収縮が、グラフを満たす他の値はそれに等しいことを述べる。
<!--/-->

```agda
record Recursion : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom   : S
    graph : Formula S 2
    funct : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)
```

<!--en-->
## A domain for a small family

Indices often come from a small type `X : Type ℓ` rather than from a set. A family `f : X → S` indexed by such a type is not yet a set of `L`, so a recursion over it first needs a constructible set that contains every `f x`{.Agda}. The lemma below finds one. It gives a common container, not the image of `f`, and it does not decide whether functionality holds on all of it.

**Lemma** (`smallDom`{.Agda}) For every small type `X`{.Agda} and every family `f : X → S`{.Agda}, there is a constructible set `d`{.Agda} such that `f x`{.Agda} belongs to `d`{.Agda} for every `x`{.Agda}.
<!--zh-->
## 小族的论域

索引常常来自小类型 `X : Type ℓ`，而不是来自某个集合。由这样的类型索引的族 `f : X → S` 还不是 `L` 中的集合，所以对它做递归，首先需要一个包含每个 `f x`{.Agda} 的可构造集合。下面的引理给出这样的集合。它给出的是一个公共容器，而不是 `f` 的像，也不判定函数性是否在它的全部元素上成立。

**引理** (`smallDom`{.Agda}) 对每个小类型 `X`{.Agda} 和每个族 `f : X → S`{.Agda}，存在可构造集合 `d`{.Agda}，使每个 `f x`{.Agda} 都属于 `d`{.Agda}。
<!--ja-->
## 小さな族の論域

添字はしばしば集合ではなく、小さな型 `X : Type ℓ` から来る。そのような型で添字づけられた族 `f : X → S` はまだ `L` の集合ではないので、それについての再帰には、まずすべての `f x`{.Agda} を含む構成可能集合が必要になる。次の補題がそのような集合を見つける。これは共通の容器を与えるだけで、`f` の像ではなく、その全体で関数性が成り立つかどうかも決めない。

**補題** (`smallDom`{.Agda}) すべての小さな型 `X`{.Agda} とすべての族 `f : X → S`{.Agda} に対して、すべての `f x`{.Agda} が属する構成可能集合 `d`{.Agda} が存在する。
<!--/-->

```agda
smallDom : (X : Type ℓ) (f : X → S) → Σ[ d ∶ S ] ((x : X) → ⟨ f x ∈ˢ d ⟩♯)
```

<!--en-->
**Proof** Each constructible set appears at some stage, and the stages of the members of a small family lie below one ordinal. The stage at that ordinal, packaged as a constructible set by `LsetS`{.Agda}, is the container `d`{.Agda}. We name the ordinal `β`{.Agda}, its certificate `oβ`{.Agda} and the memberships `mem`{.Agda} below.
<!--zh-->
**证明** 每个可构造集合都出现在某一[层]{.term-ref #stage}，而小族各成员所在的[层]{.term-ref #stage}都低于同一个序数。该序数处的[层]{.term-ref #stage}经 `LsetS`{.Agda} 包装成可构造集合，就是容器 `d`{.Agda}。下面依次命名这个序数 `β`{.Agda}、它的证书 `oβ`{.Agda} 和各成员关系 `mem`{.Agda}。
<!--ja-->
**証明** 各構成可能集合はある段階に現れ、小さな族の成員の段階は一つの順序数の下にある。その順序数における段階を `LsetS`{.Agda} で構成可能集合として包んだものが、容器 `d`{.Agda} である。以下で、その順序数 `β`{.Agda}、その証明書 `oβ`{.Agda}、各所属 `mem`{.Agda} を順に名付ける。
<!--/-->

```agda
smallDom X f = LsetS β oβ , mem
  where
```

<!--en-->
For each `x`{.Agda}, the function `stage`{.Agda} gives the index of the least stage containing `f x`{.Agda}, an ordinal by `stage-ord`{.Agda}. The bounding principle `boundingOrd`{.Agda} then bounds this small family of ordinals by a single `β`{.Agda}, and returns with it a certificate that `β`{.Agda} is an ordinal.
<!--zh-->
对每个 `x`{.Agda}，函数 `stage`{.Agda} 给出包含 `f x`{.Agda} 的最小[层]{.term-ref #stage}的索引，由 `stage-ord`{.Agda} 它是序数。上界原理 `boundingOrd`{.Agda} 再用单个 `β`{.Agda} 界住这族小的序数，同时给出 `β`{.Agda} 是序数的证书。
<!--ja-->
各 `x`{.Agda} について、関数 `stage`{.Agda} は `f x`{.Agda} を含む最小の段階の添字を与え、`stage-ord`{.Agda} によりそれは順序数である。上界の原理 `boundingOrd`{.Agda} は、この小さな順序数の族を一つの `β`{.Agda} で抑え、`β`{.Agda} が順序数であることの証明書も一緒に返す。
<!--/-->

```agda
  b : Σ[ β ∶ V♯ ] (IsOrd β × ((x : X) → stage ((f x) .fst) (f x .snd) ∈ᵗ β))
  b = boundingOrd X (λ x → stage ((f x) .fst) (f x .snd))
        (λ x → stage-ord ((f x) .fst) (f x .snd))
```

<!--en-->
The two components of `b`{.Agda} that we use are its bound and its certificate.
<!--zh-->
我们用到 `b`{.Agda} 的两个分量：界与证书。
<!--ja-->
`b`{.Agda} のうち使うのは、上界とその証明書の二つの成分である。
<!--/-->

```agda
  β : V♯
  β = b .fst
  oβ : IsOrd β
  oβ = b .snd .fst
```

<!--en-->
Membership follows in two steps. The set `f x`{.Agda} belongs to the stage at its own stage index by `stage-mem`{.Agda}. That index is below `β`{.Agda}, and stages grow along membership of indices, so `Lset-mono`{.Agda} carries the membership up to the stage at `β`{.Agda}.
<!--zh-->
成员关系分两步得到。由 `stage-mem`{.Agda}，集合 `f x`{.Agda} 属于其自身层索引处的[层]{.term-ref #stage}。该索引低于 `β`{.Agda}，而[层]{.term-ref #stage}沿索引的成员关系递增，所以 `Lset-mono`{.Agda} 把这一成员关系提升到 `β`{.Agda} 处的[层]{.term-ref #stage}。
<!--ja-->
所属は二段階で従う。`stage-mem`{.Agda} により、集合 `f x`{.Agda} は自身の段階の添字における段階に属する。その添字は `β`{.Agda} の下にあり、段階は添字の所属に沿って増大するので、`Lset-mono`{.Agda} がその所属を `β`{.Agda} における段階まで引き上げる。
<!--/-->

```agda
  mem : (x : X) → ⟨ f x ∈ˢ LsetS β oβ ⟩♯
  mem x = Lset-mono {α = β} {β = stage ((f x) .fst) (f x .snd)} (b .snd .snd x)
            (stage-mem ((f x) .fst) (f x .snd))
```

<!--en-->
## The value range

Replacement turns a recursion into the set of its values. For a recursion `R`{.Agda}, a set `y`{.Agda} belongs to the class `Image`{.Agda} when some index `x`{.Agda} in the domain has the graph relating `x`{.Agda} to `y`{.Agda}. The existence is a sheaf existential, so it records only that `y`{.Agda} occurs as a value. The set realizing this class is `table`{.Agda}. It is the range of values, not a set of pairs of an index and a value, so equal values at different indices occur once. The module below fixes `R`{.Agda}.
<!--zh-->
## 值域

替换把递归变成其取值的集合。对递归 `R`{.Agda}，当论域中某个索引 `x`{.Agda} 使图把 `x`{.Agda} 与 `y`{.Agda} 联系起来时，集合 `y`{.Agda} 属于类 `Image`{.Agda}。这里的存在是层化存在量化，所以只记录 `y`{.Agda} 作为取值出现。实现这个类的集合是 `table`{.Agda}。它是取值的值域，而不是索引与取值之对的集合，所以不同索引上相同的取值只出现一次。下面的模块固定 `R`{.Agda}。
<!--ja-->
## 値域

置換は再帰をその値の集合に変える。再帰 `R`{.Agda} について、論域のある添字 `x`{.Agda} でグラフが `x`{.Agda} と `y`{.Agda} を関係づけるとき、集合 `y`{.Agda} はクラス `Image`{.Agda} に属する。この存在は層化存在量化なので、`y`{.Agda} が値として現れることだけを記録する。このクラスを実現する集合が `table`{.Agda} である。これは値域であって、添字と値の対の集合ではないので、異なる添字での同じ値は一度だけ現れる。次のモジュールは `R`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Of (R : Recursion) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening the record `Recursion`{.Agda} publicly makes its fields `dom`{.Agda}, `graph`{.Agda} and `funct`{.Agda} available to every user of the module.
<!--zh-->
公开地打开记录 `Recursion`{.Agda}，模块的每个使用者就都能使用它的字段 `dom`{.Agda}、`graph`{.Agda} 和 `funct`{.Agda}。
<!--ja-->
レコード `Recursion`{.Agda} を公開で開くと、モジュールのすべての利用者がそのフィールド `dom`{.Agda}、`graph`{.Agda}、`funct`{.Agda} を使えるようになる。
<!--/-->

```agda
  open Recursion R public
```

<!--en-->
The class `Image`{.Agda} is private, since users need only the set that realizes it. A set `y`{.Agda} satisfies it when there is an `x`{.Agda} that is a member of the domain and for which the graph holds at the environment `y ∷ x ∷ []`{.Agda}. The two conditions are joined by `_∧̃_`{.Agda} and quantified by `∃̃[_]`{.Agda}, so the result is again a null proposition.
<!--zh-->
类 `Image`{.Agda} 是私有的，因为使用者只需要实现它的集合。集合 `y`{.Agda} 满足它，当且仅当存在 `x`{.Agda}，它是论域的成员，并且图在环境 `y ∷ x ∷ []`{.Agda} 处成立。这两个条件由 `_∧̃_`{.Agda} 连接，由 `∃̃[_]`{.Agda} 量化，所以结果仍是零化命题。
<!--ja-->
クラス `Image`{.Agda} は非公開である。利用者に必要なのはそれを実現する集合だけだからである。集合 `y`{.Agda} がこれを満たすのは、論域の成員である `x`{.Agda} が存在し、グラフが環境 `y ∷ x ∷ []`{.Agda} で成り立つときである。二つの条件は `_∧̃_`{.Agda} で結ばれ、`∃̃[_]`{.Agda} で量化されるので、結果はやはり零化命題である。
<!--/-->

```agda
  private
    Image : S → Ω♯⁺ ℓ
    Image y = ∃̃[ x ∶ S ] (x ∈ˢ dom) ∧̃ ((y ∷ x ∷ []) ⊨ graph)
```

<!--en-->
Replacement, `hasReplacementL`{.Agda}, applies to the domain, the graph and functionality, and returns that exactly one set realizes `Image`{.Agda}. We take the centre of that contractible type.
<!--zh-->
替换 `hasReplacementL`{.Agda} 作用于论域、图和函数性，并返回恰有一个集合实现 `Image`{.Agda}。我们取这个可缩类型的中心。
<!--ja-->
置換 `hasReplacementL`{.Agda} は論域、グラフ、関数性に作用して、`Image`{.Agda} を実現する集合がちょうど一つあることを返す。その可縮な型の中心をとる。
<!--/-->

```agda
    r : SetOf Image
    r = hasReplacementL dom graph funct .fst
```

<!--en-->
**Construction** (`table`{.Agda}) The set `table`{.Agda} is the first component of `r`{.Agda}.
<!--zh-->
**构造** (`table`{.Agda}) 集合 `table`{.Agda} 是 `r`{.Agda} 的第一分量。
<!--ja-->
**構成** (`table`{.Agda}) 集合 `table`{.Agda} は `r`{.Agda} の第一成分である。
<!--/-->

```agda
  table : S
  table = r .fst
```

<!--en-->
**Lemma** (`table-mem`{.Agda}) The membership truth value of `y`{.Agda} in `table`{.Agda} equals `Image y`{.Agda}. This is the second component of `r`{.Agda}, the specification of the realized class.
<!--zh-->
**引理** (`table-mem`{.Agda}) `y`{.Agda} 属于 `table`{.Agda} 的真值等于 `Image y`{.Agda}。这是 `r`{.Agda} 的第二分量，即所实现的类的规格。
<!--ja-->
**補題** (`table-mem`{.Agda}) `y`{.Agda} が `table`{.Agda} に属するという真理値は `Image y`{.Agda} に等しい。これは `r`{.Agda} の第二成分、すなわち実現されるクラスの仕様である。
<!--/-->

```agda
  table-mem : (y : S) → (y ∈ˢ table) ≡ Image y
  table-mem = r .snd
```

<!--en-->
**Lemma** (`table-in`{.Agda}) If `x`{.Agda} is in the domain and the graph holds at `y ∷ x ∷ []`{.Agda}, then `y`{.Agda} belongs to `table`{.Agda}. The sheaf existential is introduced by `∣_∣♯`{.Agda} from the index and the two facts, and we transport along the inverse of `table-mem`{.Agda}.
<!--zh-->
**引理** (`table-in`{.Agda}) 若 `x`{.Agda} 在论域中，且图在 `y ∷ x ∷ []`{.Agda} 处成立，则 `y`{.Agda} 属于 `table`{.Agda}。由索引和这两个事实，用 `∣_∣♯`{.Agda} 引入层化存在量化，再沿 `table-mem`{.Agda} 的逆传输。
<!--ja-->
**補題** (`table-in`{.Agda}) `x`{.Agda} が論域にあり、グラフが `y ∷ x ∷ []`{.Agda} で成り立つなら、`y`{.Agda} は `table`{.Agda} に属する。添字と二つの事実から `∣_∣♯`{.Agda} で層化存在量化を導入し、`table-mem`{.Agda} の逆に沿って輸送する。
<!--/-->

```agda
  table-in : (x y : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → ⟨ y ∈ˢ table ⟩♯
  table-in x y x∈ h = subst ⟨_⟩♯ (sym (table-mem y)) ∣ x , (x∈ , h) ∣♯
```

<!--en-->
**Lemma** (`table-out`{.Agda}) Conversely, a member of `table`{.Agda} satisfies `Image`{.Agda}, by transport along `table-mem`{.Agda}. The conclusion is still a sheaf existential: it does not name an index.
<!--zh-->
**引理** (`table-out`{.Agda}) 反过来，`table`{.Agda} 的成员满足 `Image`{.Agda}，这由沿 `table-mem`{.Agda} 的传输得到。结论仍是层化存在量化：它不指名某个索引。
<!--ja-->
**補題** (`table-out`{.Agda}) 逆に、`table`{.Agda} の成員は `Image`{.Agda} を満たす。これは `table-mem`{.Agda} に沿う輸送による。結論は依然として層化存在量化であり、特定の添字を名指さない。
<!--/-->

```agda
  table-out : (y : S) → ⟨ y ∈ˢ table ⟩♯ → ⟨ Image y ⟩♯
  table-out y h = subst ⟨_⟩♯ (table-mem y) h
```

<!--en-->
**Construction** (`val`{.Agda}) The value of the recursion at an index `x`{.Agda} of the domain is the first component of the centre given by `funct`{.Agda}. It depends on the proof `x∈`{.Agda} that `x`{.Agda} lies in the domain.
<!--zh-->
**构造** (`val`{.Agda}) 递归在论域的索引 `x`{.Agda} 处的值，是 `funct`{.Agda} 所给中心的第一分量。它依赖于「`x`{.Agda} 在论域中」的证明 `x∈`{.Agda}。
<!--ja-->
**構成** (`val`{.Agda}) 論域の添字 `x`{.Agda} における再帰の値は、`funct`{.Agda} が与える中心の第一成分である。それは `x`{.Agda} が論域にあることの証明 `x∈`{.Agda} に依存する。
<!--/-->

```agda
  val : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → S
  val x x∈ = funct x x∈ .fst .fst
```

<!--en-->
**Lemma** (`val-uniq`{.Agda}) Any `y`{.Agda} for which the graph holds at `y ∷ x ∷ []`{.Agda} equals `val x x∈`{.Agda}. The contraction of `funct x x∈`{.Agda} identifies the pair `(y , h)`{.Agda} with the centre, and the first component of that path is the claim.
<!--zh-->
**引理** (`val-uniq`{.Agda}) 任何使图在 `y ∷ x ∷ []`{.Agda} 处成立的 `y`{.Agda} 都等于 `val x x∈`{.Agda}。`funct x x∈`{.Agda} 的收缩把序对 `(y , h)`{.Agda} 与中心等同，该路径的第一分量就是所求。
<!--ja-->
**補題** (`val-uniq`{.Agda}) グラフが `y ∷ x ∷ []`{.Agda} で成り立つ任意の `y`{.Agda} は `val x x∈`{.Agda} に等しい。`funct x x∈`{.Agda} の収縮が対 `(y , h)`{.Agda} を中心と同一視し、そのパスの第一成分が主張である。
<!--/-->

```agda
  val-uniq : (x : S) (x∈ : ⟨ x ∈ˢ dom ⟩♯) (y : S)
           → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → val x x∈ ≡ y
  val-uniq x x∈ y h = cong (λ p → p .fst) (funct x x∈ .snd (y , h))
```

</div>
</details>

<!--en-->
## From unique existence to functionality

Many constructions establish only that a unique value of the graph exists in the sense of the sheaf existential: some `y`{.Agda} satisfies the graph, every value satisfying it equals `y`{.Agda}, and this is known under `∥_∥♯[_]`{.Agda}. A recursion asks for more, a contractible type whose centre is a value. The passage is possible because `L` is a sheaf, and in a sheaf a unique element of a sheaf existential can be extracted, by `extract`{.Agda}.

**Lemma** (`mereFunct`{.Agda}) For a formula `graph`{.Agda} with two free variables and a set `x`{.Agda}, if a unique value of the graph at `x`{.Agda} exists under the sheaf existential, then the type of values satisfying the graph at `x`{.Agda} is contractible.
<!--zh-->
## 从唯一存在到函数性

许多构造只证明了图的唯一取值在层化存在量化的意义下存在：某个 `y`{.Agda} 满足图，每个满足图的值都等于 `y`{.Agda}，而这是在 `∥_∥♯[_]`{.Agda} 之下知道的。递归要求更多，即以某个值为中心的可缩类型。这一过渡之所以可能，是因为 `L` 是[层]{.term-ref #sheaf}，而在[层]{.term-ref #sheaf}中，层化存在量化里的唯一元素可以由 `extract`{.Agda} 取出。

**引理** (`mereFunct`{.Agda}) 对带两个自由变元的公式 `graph`{.Agda} 和集合 `x`{.Agda}，若图在 `x`{.Agda} 处的唯一取值在层化存在量化之下存在，则在 `x`{.Agda} 处满足图的值所成的类型是可缩的。
<!--ja-->
## 一意存在から関数性へ

多くの構成は、グラフの一意な値が層化存在量化の意味で存在することしか示さない。ある `y`{.Agda} がグラフを満たし、グラフを満たすどの値も `y`{.Agda} に等しく、それが `∥_∥♯[_]`{.Agda} の下で知られているにすぎない。再帰はそれ以上、すなわち中心が値である可縮な型を求める。この移行が可能なのは `L` が層だからであり、層では層化存在量化の中の一意な元を `extract`{.Agda} で取り出せる。

**補題** (`mereFunct`{.Agda}) 自由変数を二つもつ論理式 `graph`{.Agda} と集合 `x`{.Agda} について、`x`{.Agda} でのグラフの一意な値が層化存在量化の下で存在するなら、`x`{.Agda} でグラフを満たす値の型は可縮である。
<!--/-->

```agda
mereFunct : (graph : Formula S 2) (x : S)
          → ∥ Σ[ y ∶ S ] (⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
                        × ((y' : S) → ⟨ (y' ∷ x ∷ []) ⊨ graph ⟩♯ → y' ≡ y)) ∥♯[ ℓ ]
          → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)
```

<!--en-->
**Proof** Let `t`{.Agda} be the hypothesis. We extract from it a value `u`{.Agda} (defined below) together with its two properties. The centre is `u`{.Agda} paired with the proof that the graph holds. For the contraction, take another pair `v`{.Agda}. Uniqueness of `u`{.Agda}, applied to the first component of `v`{.Agda}, gives a path between the first components. Because the graph proof is a proposition, `Σ≡Prop`{.Agda} upgrades it to a path between the pairs, after reversing it so that it starts at the centre.
<!--zh-->
**证明** 设 `t`{.Agda} 为假设。我们从中取出一个值 `u`{.Agda} (下面定义) 及其两条性质。中心是 `u`{.Agda} 配上图成立的证明。对收缩，取另一个序对 `v`{.Agda}。把 `u`{.Agda} 的唯一性作用于 `v`{.Agda} 的第一分量，得到两个第一分量之间的路径。因为图的证明是命题，`Σ≡Prop`{.Agda} 把它提升为两个序对之间的路径，只需先把它反转，使其从中心出发。
<!--ja-->
**証明** `t`{.Agda} を仮定とする。そこから値 `u`{.Agda} (下で定義する) とその二つの性質を取り出す。中心は `u`{.Agda} と、グラフが成り立つことの証明との対である。収縮については、別の対 `v`{.Agda} をとる。`u`{.Agda} の一意性を `v`{.Agda} の第一成分に適用すると、第一成分の間のパスが得られる。グラフの証明は命題なので、`Σ≡Prop`{.Agda} がこれを対の間のパスに持ち上げる。その際、パスは中心から始まるように反転しておく。
<!--/-->

```agda
mereFunct graph x t = (u .fst , u .snd .fst)
  , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ graph) .fst .snd) (sym (u .snd .snd (v .fst) (v .snd)))
  where
```

<!--en-->
Write `Sat y`{.Agda} for the underlying proposition of the statement that the graph holds at `y ∷ x ∷ []`{.Agda}.
<!--zh-->
记 `Sat y`{.Agda} 为「图在 `y ∷ x ∷ []`{.Agda} 处成立」这一陈述的[底层]{.gloss}命题。
<!--ja-->
`Sat y`{.Agda} を、グラフが `y ∷ x ∷ []`{.Agda} で成り立つという主張の基礎の命題とする。
<!--/-->

```agda
  Sat : S → hProp (ℓ-suc ℓ)
  Sat y = ((y ∷ x ∷ []) ⊨ graph) .fst
```

<!--en-->
The uniqueness clause `Uniq y`{.Agda} says that every value satisfying the graph equals `y`{.Agda}. It is a proposition because `S`{.Agda} is an h-set.
<!--zh-->
唯一性条款 `Uniq y`{.Agda} 说每个满足图的值都等于 `y`{.Agda}。它是命题，因为 `S`{.Agda} 是 h-集合。
<!--ja-->
一意性の条項 `Uniq y`{.Agda} は、グラフを満たすどの値も `y`{.Agda} に等しいことを述べる。`S`{.Agda} が h-集合なので、これは命題である。
<!--/-->

```agda
  Uniq : S → hProp (ℓ-suc ℓ)
  Uniq y = ((y' : S) → ⟨ Sat y' ⟩ → y' ≡ y) , isPropΠ λ _ → isPropΠ λ _ → isSetS _ _
```

<!--en-->
The family to which `extract`{.Agda} applies is the conjunction `φ y`{.Agda} of the two: `y`{.Agda} satisfies the graph and is the only value that does.
<!--zh-->
`extract`{.Agda} 所作用的族是两者的合取 `φ y`{.Agda}：`y`{.Agda} 满足图，并且是唯一满足图的值。
<!--ja-->
`extract`{.Agda} を適用する族は、二つの連言 `φ y`{.Agda} である。すなわち `y`{.Agda} はグラフを満たし、かつそれを満たす唯一の値である。
<!--/-->

```agda
  φ : S → hProp (ℓ-suc ℓ)
  φ y = Sat y ∧ Uniq y
```

<!--en-->
Extraction needs every `φ y`{.Agda} to be a null proposition. The first conjunct is null, being a truth value of `L`, so `null∧`{.Agda} reduces the claim to the second. Let `P`{.Agda} be irrefutable and let `f`{.Agda} supply the uniqueness clause under the assumption `P`{.Agda}. For values `y'`{.Agda} and `s`{.Agda}, the equation `y' ≡ y`{.Agda} holds under `P`{.Agda}, and `sepSheaf`{.Agda} for the sheaf `L` concludes that it holds outright.
<!--zh-->
取出要求每个 `φ y`{.Agda} 都是零化命题。第一个合取项是 `L` 的真值，因而是零化命题，所以 `null∧`{.Agda} 把目标化为第二项。设 `P`{.Agda} 不可反驳，并设 `f`{.Agda} 在假设 `P`{.Agda} 下给出唯一性条款。对 `y'`{.Agda} 和 `s`{.Agda}，等式 `y' ≡ y`{.Agda} 在 `P`{.Agda} 之下成立，而对[层]{.term-ref #sheaf} `L` 用 `sepSheaf`{.Agda}，便得它无条件成立。
<!--ja-->
取り出しには、各 `φ y`{.Agda} が零化命題であることが必要である。第一の連言項は `L` の真理値なので零化命題であり、`null∧`{.Agda} が主張を第二項に帰着させる。`P`{.Agda} を反論不能とし、`f`{.Agda} が仮定 `P`{.Agda} の下で一意性の条項を与えるとする。`y'`{.Agda} と `s`{.Agda} について、等式 `y' ≡ y`{.Agda} は `P`{.Agda} の下で成り立ち、層 `L` についての `sepSheaf`{.Agda} がそれが無条件に成り立つと結論する。
<!--/-->

```agda
  nφ : (y : S) → isNull ℓ (φ y)
  nφ y = null∧ ℓ (Sat y) (Uniq y) (((y ∷ x ∷ []) ⊨ graph) .snd)
    λ P d f y' s → sepSheaf isSheafL P d y' y λ p → f p y' s
```

<!--en-->
Two values satisfying `φ`{.Agda} are equal: the first is unique by its own clause, and the second satisfies the graph.
<!--zh-->
满足 `φ`{.Agda} 的两个值相等：第一个由它自己的条款是唯一的，而第二个满足图。
<!--ja-->
`φ`{.Agda} を満たす二つの値は等しい。第一のものはその条項により一意であり、第二のものはグラフを満たす。
<!--/-->

```agda
  unique : (y y' : S) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y'
  unique y y' h h' = sym (h .snd y' (h' .fst))
```

<!--en-->
Finally `extract`{.Agda}, applied to the sheaf `L`, the family `φ`{.Agda}, its nullity `nφ`{.Agda}, the uniqueness `unique`{.Agda} and the hypothesis `t`{.Agda}, yields the value `u`{.Agda} with `φ`{.Agda} holding at it.
<!--zh-->
最后，把 `extract`{.Agda} 作用于[层]{.term-ref #sheaf} `L`、族 `φ`{.Agda}、零化性 `nφ`{.Agda}、唯一性 `unique`{.Agda} 和假设 `t`{.Agda}，得到值 `u`{.Agda}，并且 `φ`{.Agda} 在它处成立。
<!--ja-->
最後に、層 `L`、族 `φ`{.Agda}、その零化性 `nφ`{.Agda}、一意性 `unique`{.Agda}、仮定 `t`{.Agda} に `extract`{.Agda} を適用すると、`φ`{.Agda} が成り立つ値 `u`{.Agda} が得られる。
<!--/-->

```agda
  u : Σ[ y ∶ S ] ⟨ φ y ⟩
  u = extract isSheafL φ nφ unique t
```

<!--en-->
## Starting from a function of the metatheory

Often the values are already given by a function `fn : S → S`{.Agda} of the metatheory, with a graph formula describing it. The record `Definition`{.Agda} packages such data. Its first fields are the domain, the function and the graph.
<!--zh-->
## 从元理论中的函数出发

取值常常已经由元理论中的函数 `fn : S → S`{.Agda} 给出，并有一个描述它的图公式。记录 `Definition`{.Agda} 把这样的数据打包起来。它的前几个字段是论域、函数和图。
<!--ja-->
## メタ理論の関数から出発する

値がすでにメタ理論の関数 `fn : S → S`{.Agda} で与えられ、それを記述するグラフの論理式があることはよくある。レコード `Definition`{.Agda} はそのようなデータをまとめる。最初のフィールドは論域、関数、グラフである。
<!--/-->

```agda
record Definition : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom     : S
    fn      : S → S
    graph   : Formula S 2
```

<!--en-->
That the formula describes the function takes two implications. The field `defines`{.Agda} says that at each index of the domain the graph holds of the function's own value. The field `only`{.Agda} says that nothing else satisfies it: any value the graph admits at an index equals the function's value there.
<!--zh-->
公式描述函数，需要两个蕴涵。字段 `defines`{.Agda} 说在论域的每个索引上，图对函数自己的值成立。字段 `only`{.Agda} 说没有别的值满足图：图在某个索引上容许的任何值，都等于函数在该处的值。
<!--ja-->
論理式が関数を記述するというのは、二つの含意からなる。フィールド `defines`{.Agda} は、論域の各添字でグラフが関数自身の値について成り立つことを述べる。フィールド `only`{.Agda} は、ほかに何も満たさないこと、すなわちグラフがある添字で許す値はその点での関数の値に等しいことを述べる。
<!--/-->

```agda
    defines : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (fn x ∷ x ∷ []) ⊨ graph ⟩♯
    only    : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → (y : S)
            → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x
```

<!--en-->
**Construction** (`asRecursion`{.Agda}) A definition determines a recursion with the same domain and graph. Functionality is derived rather than assumed.
<!--zh-->
**构造** (`asRecursion`{.Agda}) 定义决定一个论域和图都相同的递归。函数性是推出的，而不是假设的。
<!--ja-->
**構成** (`asRecursion`{.Agda}) 定義は、同じ論域とグラフをもつ再帰を定める。関数性は仮定されるのではなく導かれる。
<!--/-->

```agda
asRecursion : Definition → Recursion
```

<!--en-->
The domain and the graph are inherited unchanged. Here `D.dom`{.Agda} and `D.graph`{.Agda} are fields of the definition `D`{.Agda}.
<!--zh-->
论域和图原样继承。这里 `D.dom`{.Agda} 与 `D.graph`{.Agda} 是定义 `D`{.Agda} 的字段。
<!--ja-->
論域とグラフはそのまま引き継がれる。ここで `D.dom`{.Agda} と `D.graph`{.Agda} は定義 `D`{.Agda} のフィールドである。
<!--/-->

```agda
asRecursion D = record
  { dom   = D.dom
  ; graph = D.graph
```

<!--en-->
The centre of the contractible type at an index `x`{.Agda} of the domain is the function's value `D.fn x`{.Agda} with the proof `D.defines x x∈`{.Agda}. For the contraction, `D.only`{.Agda} shows that the first component of any competing pair equals `D.fn x`{.Agda}. The graph proof is a proposition, so `Σ≡Prop`{.Agda} gives the path between the pairs, again reversed to start at the centre.
<!--zh-->
论域索引 `x`{.Agda} 处可缩类型的中心，是函数的值 `D.fn x`{.Agda} 配上证明 `D.defines x x∈`{.Agda}。对收缩，`D.only`{.Agda} 表明任何竞争序对的第一分量都等于 `D.fn x`{.Agda}。图的证明是命题，所以 `Σ≡Prop`{.Agda} 给出序对之间的路径，同样要反转为从中心出发。
<!--ja-->
論域の添字 `x`{.Agda} における可縮な型の中心は、関数の値 `D.fn x`{.Agda} と証明 `D.defines x x∈`{.Agda} の対である。収縮については、`D.only`{.Agda} が、競合する対の第一成分が `D.fn x`{.Agda} に等しいことを示す。グラフの証明は命題なので、`Σ≡Prop`{.Agda} が対の間のパスを与える。これも中心から始まるように反転する。
<!--/-->

```agda
  ; funct = λ x x∈ → (D.fn x , D.defines x x∈)
          , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ D.graph) .fst .snd)
                         (sym (D.only x x∈ (v .fst) (v .snd))) }
```

<!--en-->
The qualifier `D`{.Agda} in `D.dom`{.Agda} and its companions names the module of the fields of the definition, opened here.
<!--zh-->
`D.dom`{.Agda} 等记号中的限定词 `D`{.Agda}，命名这里打开的、由定义的字段组成的模块。
<!--ja-->
`D.dom`{.Agda} などの記法の修飾子 `D`{.Agda} は、ここで開く、定義のフィールドからなるモジュールを名付ける。
<!--/-->

```agda
  where module D = Definition D
```

<!--en-->
## The image of a definable function

Applying the value range to the recursion of a definition gives the set of all values of the function over its domain. The function stays a description in the metatheory. What replacement adds is that the range, as a whole, is a constructible set. The module below fixes a definition `D`{.Agda}, exposes its fields, and names the range `table`{.Agda}. The membership lemmas of `Of`{.Agda} are not re-exported; they remain those of the underlying recursion.
<!--zh-->
## 可定义函数的像

把值域构造作用于定义所对应的递归，就得到函数在其论域上的全部取值所成的集合。函数仍是元理论中的描述。替换所增加的是：这个值域作为整体是可构造集合。下面的模块固定一个定义 `D`{.Agda}，暴露它的字段，并把值域命名为 `table`{.Agda}。`Of`{.Agda} 中关于成员关系的引理没有在此重新导出；它们仍是[底层]{.gloss}递归的引理。
<!--ja-->
## 定義可能な関数の像

値域の構成を定義に対応する再帰に適用すると、関数が論域の上でとるすべての値の集合が得られる。関数はメタ理論での記述のままである。置換が加えるのは、この値域が全体として構成可能集合であるということである。次のモジュールは定義 `D`{.Agda} を固定し、そのフィールドを公開して、値域を `table`{.Agda} と名付ける。`Of`{.Agda} の所属に関する補題はここでは再公開せず、基礎の再帰のものがそのまま残る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Image (D : Definition) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The fields are exported publicly, and the module `R`{.Agda}, private, is the value range module `Of`{.Agda} applied to the recursion `asRecursion D`{.Agda}.
<!--zh-->
字段公开导出；私有的模块 `R`{.Agda} 是把值域模块 `Of`{.Agda} 作用于递归 `asRecursion D`{.Agda} 所得。
<!--ja-->
フィールドは公開で再公開され、非公開のモジュール `R`{.Agda} は、値域のモジュール `Of`{.Agda} を再帰 `asRecursion D`{.Agda} に適用したものである。
<!--/-->

```agda
  open Definition D public
  private module R = Of (asRecursion D)
```

<!--en-->
**Construction** (`table`{.Agda}) The range of the definition is the range of its recursion.
<!--zh-->
**构造** (`table`{.Agda}) 定义的值域就是其递归的值域。
<!--ja-->
**構成** (`table`{.Agda}) 定義の値域は、その再帰の値域である。
<!--/-->

```agda
  table : S
  table = R.table
```

</div>
</details>

<!--en-->
## Recap

A `Recursion`{.Agda} is a domain and a graph formula that has exactly one value at each index of the domain, stated as contractibility. Replacement collects the values into the set `table`{.Agda}, and `table-in`{.Agda}, `table-out`{.Agda}, `val`{.Agda} and `val-uniq`{.Agda} relate it to the graph. Functionality can be obtained from a sheaf existential of a unique value by `mereFunct`{.Agda}, and from a function of the metatheory with its two adequacy implications by `asRecursion`{.Agda}. Thus a recursive definition, once written as a graph formula over a domain in `L`, yields the set of its values in `L`.
<!--zh-->
## 回顾

`Recursion`{.Agda} 是一个论域加上一个在论域每个索引上恰有一个值的图公式，这以可缩性陈述。替换把取值收集成集合 `table`{.Agda}，而 `table-in`{.Agda}、`table-out`{.Agda}、`val`{.Agda} 与 `val-uniq`{.Agda} 把它与图联系起来。函数性可以由唯一取值的层化存在量化经 `mereFunct`{.Agda} 得到，也可以由元理论中的函数及其两个充分性蕴涵经 `asRecursion`{.Agda} 得到。因此，一个递归定义一旦写成 `L` 中某个论域上的图公式，就在 `L` 中产生其取值的集合。
<!--ja-->
## まとめ

`Recursion`{.Agda} は論域と、論域の各添字でちょうど一つの値をもつグラフの論理式の組であり、それは可縮性として述べられる。置換は値を集合 `table`{.Agda} に集め、`table-in`{.Agda}、`table-out`{.Agda}、`val`{.Agda}、`val-uniq`{.Agda} がそれをグラフに結びつける。関数性は、一意な値の層化存在量化から `mereFunct`{.Agda} によって、またメタ理論の関数とその二つの妥当性の含意から `asRecursion`{.Agda} によって得られる。こうして、再帰的定義は、`L` の論域の上のグラフの論理式として書かれれば、`L` の中でその値の集合を生む。
<!--/-->
