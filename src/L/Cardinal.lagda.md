```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Cardinals and coded injections inside L
<!--zh-->
# L 内部的基数与编码单射
<!--ja-->
# L の内部における基数と符号化された単射
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter defines cardinals inside the constructible universe through injections. An internal injection `InjL`{.Agda} is witnessed by a constructible graph (`InjCode`{.Agda}); a set is a cardinal, `IsCardinalL`{.Agda}, when it injects into none of its own members, and `SuccCardL`{.Agda} relates a cardinal to the least cardinal above it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章借助单射在可构造宇宙内部定义基数。内部单射 `InjL`{.Agda} 由一个可构造的图作见证 (`InjCode`{.Agda})；一个集合是基数 `IsCardinalL`{.Agda}，当且仅当它不单射到自己的任何成员中；`SuccCardL`{.Agda} 把一个基数与其上方最小的基数联系起来。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は単射を通じて構成可能宇宙の内部で基数を定義する。内部の単射 `InjL`{.Agda} は構成可能なグラフを証拠とし (`InjCode`{.Agda})、集合が基数 `IsCardinalL`{.Agda} であるとは、自分自身のどの成員への単射ももたないことである。`SuccCardL`{.Agda} は基数と、その上にある最小の基数を結びつける。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Cardinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( sucV; self∈sucV )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; suc-ord )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL; isL-trans; Lset→isL; _⊨̃_ )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Ordinal.SquareLaw {ℓ} Ω♯r using ( ordSWO )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
open import L.Coding.Model {ℓ} Ω♯r using ( svAt; domAt )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt )
```

<!--en-->
## Constructible sets and two kinds of injection

Cardinality inside `L` needs two comparisons. A function between the small types that present two sets compares them from outside, and it is concrete data. A statement made inside `L` has to be witnessed by a graph that is itself constructible, since only such graphs are visible to the formulas of the model. This chapter defines both notions and keeps their strength visible: functions and graph codes carry data, while the internal comparison that defines cardinals retains only a sheaf existential.

Two settings are in view. The cumulative hierarchy `V♯`{.Agda} supplies raw sets, and the constructible universe supplies the sets that belong to `L`. Opening the structure `𝒮̃ʟ`{.Agda} gives its carrier `S`{.Agda}. An element `a : S`{.Agda} has an underlying set `a .fst`{.Agda} of the hierarchy together with a certificate that it is constructible. Membership between underlying sets has the underlying type `x .fst ∈ᵗ a .fst`{.Agda}, while a quantifier over `S`{.Agda} ranges only over constructible sets.
<!--zh-->
## 可构造集合与两种单射

在 `L` 内部谈基数需要两种比较。呈现两个集合的小类型之间的函数，从外部比较这两个集合，它是具体的数据。而在 `L` 内部作出的陈述，必须由一个本身可构造的图来见证，因为只有这样的图才能被模型的公式看到。本章定义这两个概念，并让它们的强度保持可见：函数与图的编码携带数据，而定义基数的内部比较只保留一个层化存在量化。

这里有两个场景。累积层级 `V♯`{.Agda} 提供裸的集合，可构造宇宙提供属于 `L` 的集合。打开结构 `𝒮̃ʟ`{.Agda} 就得到它的载体 `S`{.Agda}。元素 `a : S`{.Agda} 有[层级]{.term-ref #hierarchy}的[底层]{.gloss}集合 `a .fst`{.Agda}，并带有它可构造的证书。[底层]{.gloss}集合之间的成员关系有底层类型 `x .fst ∈ᵗ a .fst`{.Agda}，而对 `S`{.Agda} 的量词只取遍可构造集合。
<!--ja-->
## 構成可能集合と二種類の単射

`L` の内部で基数を語るには、二つの比較が要る。二つの集合を提示する小さな型の間の関数は、外側から二つの集合を比べるもので、具体的なデータである。`L` の内部で述べる主張は、それ自身が構成可能なグラフによって証拠づけられなければならない。モデルの論理式が見えるのは、そのようなグラフだけだからである。本章は両方の概念を定義し、その強さが見えるようにしておく。関数とグラフの符号はデータを運ぶが、基数を定義する内部の比較が保つのは層化存在量化だけである。

二つの場面を考える。累積階層 `V♯`{.Agda} は裸の集合を供給し、構成可能宇宙は `L` に属する集合を供給する。構造 `𝒮̃ʟ`{.Agda} を開くと、その台 `S`{.Agda} が使える。要素 `a : S`{.Agda} は、階層の基礎となる集合 `a .fst`{.Agda} と、それが構成可能であることの証明書をもつ。基礎となる集合の間の帰属は基礎型 `x .fst ∈ᵗ a .fst`{.Agda} をもち、`S`{.Agda} に対する量化子は構成可能集合だけを走る。
<!--/-->

```agda
open ZFStructure 𝒮̃ʟ using ( S )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The constructible structure also has an internal subset relation. For `a`{.Agda} and `b`{.Agda} in `S`{.Agda}, the truth value `a ⊆ˢ b`{.Agda} says that every `x : S`{.Agda} that belongs to `a`{.Agda} also belongs to `b`{.Agda}. Its quantifier ranges over the constructible carrier, and transitivity of `L` gives it the expected reading for underlying sets. For ordinals it is the non-strict order. This is why the minimality clause of a successor cardinal concludes by containment, while strict comparison is expressed by membership.
<!--zh-->
可构造结构还有一个内部的子集关系。对 `S`{.Agda} 中的 `a`{.Agda} 与 `b`{.Agda}，真值 `a ⊆ˢ b`{.Agda} 说：属于 `a`{.Agda} 的每个 `x : S`{.Agda} 也属于 `b`{.Agda}。它的量词取遍可构造的载体，而 `L` 的传递性使它对[底层]{.gloss}集合有预期的读法。对序数而言，它就是非严格序。所以后继基数的极小性条款以包含收尾，而严格的比较用成员关系表达。
<!--ja-->
構成可能構造には内部の部分集合関係もある。`S`{.Agda} の `a`{.Agda} と `b`{.Agda} について、真理値 `a ⊆ˢ b`{.Agda} は、`a`{.Agda} に属する各 `x : S`{.Agda} が `b`{.Agda} にも属することを述べる。その量化子は構成可能な台を走り、`L` の推移性によって、基礎となる集合について期待どおりの読みが得られる。順序数については非狭義の順序である。後続基数の極小性の条項が包含で結ばれ、狭義の比較が帰属で表されるのはこのためである。
<!--/-->

```agda
module ModelL = FOL.ZFModel 𝒮̃ʟ sheafTruth
open ModelL using ( _⊆ˢ_ )
```

<!--en-->
The satisfaction symbol `_⊨̃_`{.Agda} is fixed to the interpretation in the constructible structure. It is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}. In a judgment `γ ⊨̃ φ`{.Agda}, the environment `γ`{.Agda} lists elements of `S`{.Agda}, so the unbounded quantifiers of `φ`{.Agda} range over constructible sets. This is the semantic content of the first three conditions of `InjCode`{.Agda} below: they are statements of the object language that hold inside `L`, even though they are proved in the ambient type theory.
<!--zh-->
满足关系符号 `_⊨̃_`{.Agda} 固定为可构造结构中的解释。它是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。在判断 `γ ⊨̃ φ`{.Agda} 中，环境 `γ`{.Agda} 列出 `S`{.Agda} 的元素，所以 `φ`{.Agda} 的无界量词取遍可构造集合。这就是下面 `InjCode`{.Agda} 前三个条件的语义内容：它们是在 `L` 内部成立的对象语言陈述，尽管证明是在外围的类型论中进行的。
<!--ja-->
充足の記号 `_⊨̃_`{.Agda} は、構成可能構造での解釈に固定される。これは各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。判断 `γ ⊨̃ φ`{.Agda} では、環境 `γ`{.Agda} が `S`{.Agda} の要素を並べるので、`φ`{.Agda} の非有界の量化子は構成可能集合を走る。これが以下の `InjCode`{.Agda} の最初の三つの条件の意味内容である。これらは `L` の内部で成り立つ対象言語の主張であり、その証明は外側の型理論で行われる。
<!--/-->

<!--en-->
We first define an injection between types. An element of `X ↪ Y`{.Agda} is a function `f : X → Y`{.Agda} together with a proof that `f x ≡ f y`{.Agda} implies `x ≡ y`{.Agda}. The function is concrete data and can be projected from the pair. Neither surjectivity nor an inverse is included, and no set, certificate of constructibility, satisfaction judgment or sheaf existential occurs. The typical endpoints are the canonical presentations of two sets, which are types at level `ℓ`{.Agda}.

**Definition** (`_↪_`{.Agda}) The type `X ↪ Y`{.Agda} collects the functions from `X`{.Agda} to `Y`{.Agda} that are injective.
<!--zh-->
我们先定义类型之间的单射。`X ↪ Y`{.Agda} 的元素是一个函数 `f : X → Y`{.Agda}，连同「由 `f x ≡ f y`{.Agda} 得 `x ≡ y`{.Agda}」的证明。函数是具体的数据，可以从序对中投影出来。这里既不含满射性也不含逆，不出现集合、可构造性的证书、满足关系的判断或层化存在量化。典型的端点是两个集合的典范呈现，它们是等级 `ℓ`{.Agda} 的类型。

**定义** (`_↪_`{.Agda}) 类型 `X ↪ Y`{.Agda} 收集从 `X`{.Agda} 到 `Y`{.Agda} 的单射函数。
<!--ja-->
まず型の間の単射を定義する。`X ↪ Y`{.Agda} の要素は、関数 `f : X → Y`{.Agda} と、`f x ≡ f y`{.Agda} から `x ≡ y`{.Agda} が従うことの証明との対である。関数は具体的なデータであり、対から射影して取り出せる。全射性も逆も含まれず、集合、構成可能性の証明書、充足の判断、層化存在量化は現れない。典型的な端点は二つの集合の正準な提示であり、それらはレベル `ℓ`{.Agda} の型である。

**定義** (`_↪_`{.Agda}) 型 `X ↪ Y`{.Agda} は、`X`{.Agda} から `Y`{.Agda} への単射な関数を集める。
<!--/-->

```agda
_↪_ : Type ℓ → Type ℓ → Type ℓ
X ↪ Y = Σ[ f ∶ (X → Y) ] ((x y : X) → f x ≡ f y → x ≡ y)
```

<!--en-->
## A bounded search space for ordinals

A search for a least ordinal with a given property has to run over a set that can be indexed at level `ℓ`{.Agda}. For an ordinal `α`{.Agda}, the set `sucV (α .fst)`{.Agda}, the set-theoretic successor of its underlying set, contains every member of `α`{.Agda} and also `α`{.Agda} itself. Its canonical presentation `⟪ sucV (α .fst) ⟫`{.Agda} is therefore a small type of indices that names every smaller ordinal together with `α`{.Agda}. The module below fixes a constructible set `α`{.Agda} whose underlying set is an ordinal, and builds this search space together with its order.
<!--zh-->
## 序数的有界搜索空间

搜索具有给定性质的最小序数，必须在一个可以用等级 `ℓ`{.Agda} 的类型作指标的集合上进行。对序数 `α`{.Agda}，集合 `sucV (α .fst)`{.Agda}，即其[底层]{.gloss}集合的集合论后继，含有 `α`{.Agda} 的每个成员，也含有 `α`{.Agda} 自身。因此它的典范呈现 `⟪ sucV (α .fst) ⟫`{.Agda} 是一个小的指标类型，命名了每个更小的序数以及 `α`{.Agda}。下面的模块固定一个可构造集合 `α`{.Agda}，其[底层]{.gloss}集合是序数，并构造这个搜索空间及其上的序。
<!--ja-->
## 順序数の有界な探索空間

与えられた性質をもつ最小の順序数を探すには、レベル `ℓ`{.Agda} の型で添字づけられる集合の上で探索しなければならない。順序数 `α`{.Agda} について、集合 `sucV (α .fst)`{.Agda}、すなわち基礎となる集合の集合論的な後者は、`α`{.Agda} のすべての要素と `α`{.Agda} 自身を含む。したがってその正準な提示 `⟪ sucV (α .fst) ⟫`{.Agda} は、より小さいすべての順序数と `α`{.Agda} を名指す小さな添字の型である。次のモジュールは、基礎となる集合が順序数である構成可能集合 `α`{.Agda} を固定し、この探索空間とその順序を構成する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastCardInjL (α : S) (oα : IsOrd (α .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`hSucα`{.Agda}) The set `sucV (α .fst)`{.Agda} is constructible. From `oα`{.Agda}, two applications of `suc-ord`{.Agda} show that `sucV (sucV (α .fst))`{.Agda} is an ordinal. The theorem `ord∈Lset-suc`{.Agda} places `sucV (α .fst)`{.Agda} in the [stage]{.term-ref #stage} indexed by that ordinal, and `Lset→isL`{.Agda} turns membership in a stage with an ordinal index into constructibility. The proof thus names one [stage]{.term-ref #stage} that contains the successor. It does not rely on a general closure of constructibility under `sucV`{.Agda}.
<!--zh-->
**引理** (`hSucα`{.Agda}) 集合 `sucV (α .fst)`{.Agda} 是可构造的。由 `oα`{.Agda}，两次应用 `suc-ord`{.Agda} 说明 `sucV (sucV (α .fst))`{.Agda} 是序数。定理 `ord∈Lset-suc`{.Agda} 把 `sucV (α .fst)`{.Agda} 放进以该序数为索引的[层]{.term-ref #stage}中，而 `Lset→isL`{.Agda} 把「属于序数索引的某一[层]{.term-ref #stage}」变成可构造性。所以证明指出了一个含有该后继的[层]{.term-ref #stage}，并不依赖可构造性对 `sucV`{.Agda} 封闭这一般性质。
<!--ja-->
**補題** (`hSucα`{.Agda}) 集合 `sucV (α .fst)`{.Agda} は構成可能である。`oα`{.Agda} から、`suc-ord`{.Agda} を二度適用して `sucV (sucV (α .fst))`{.Agda} が順序数であることが分かる。定理 `ord∈Lset-suc`{.Agda} は `sucV (α .fst)`{.Agda} をその順序数で添字づけられた[段階]{.term-ref #stage}に置き、`Lset→isL`{.Agda} は、順序数の添字をもつ段階への帰属を構成可能性に変える。こうして証明は、後者を含む一つの段階を名指すのであり、構成可能性が `sucV`{.Agda} について閉じているという一般的な性質には頼らない。
<!--/-->

```agda
  hSucα : ⟨ isL (sucV (α .fst)) ⟩
  hSucα = Lset→isL (sucV (sucV (α .fst))) (suc-ord (suc-ord oα)) (sucV (α .fst))
            (ord∈Lset-suc (sucV (α .fst)) (suc-ord oα))
```

<!--en-->
**Construction** (`up`{.Agda}) Every index `m`{.Agda} of the presentation names a member of `sucV (α .fst)`{.Agda}. Since that set is constructible and `L` is transitive, the named member is constructible too. The map `up`{.Agda} keeps the set named by `m`{.Agda} and adds this certificate, which gives an element of `S`{.Agda}. It is defined only on this presentation and does not make arbitrary sets constructible.
<!--zh-->
**构造** (`up`{.Agda}) 呈现的每个指标 `m`{.Agda} 命名 `sucV (α .fst)`{.Agda} 的一个成员。该集合可构造，且 `L` 是传递的，所以被命名的成员也是可构造的。映射 `up`{.Agda} 保留 `m`{.Agda} 所命名的集合，并添上这份证书，得到 `S`{.Agda} 的元素。它只在这个呈现上定义，并不使任意集合成为可构造的。
<!--ja-->
**構成** (`up`{.Agda}) 提示の各添字 `m`{.Agda} は `sucV (α .fst)`{.Agda} の要素を名指す。この集合は構成可能であり、`L` は推移的なので、名指された要素も構成可能である。写像 `up`{.Agda} は `m`{.Agda} が名指す集合を保ち、この証明書を加えて `S`{.Agda} の要素を作る。この提示の上でだけ定義され、任意の集合を構成可能にするわけではない。
<!--/-->

```agda
  up : ⟪ sucV (α .fst) ⟫ → S
  up m = ⟪ sucV (α .fst) ⟫↪ m , isL-trans (member (sucV (α .fst)) m) hSucα
```

<!--en-->
**Construction** (`w`{.Agda}) Ordinal membership orders the indices. Applying `ordSWO`{.Agda} to the ordinal `sucV (α .fst)`{.Agda} gives a strict well-order `w`{.Agda} on `⟪ sucV (α .fst) ⟫`{.Agda}. Its comparison follows membership between the named sets, its trichotomy is a sheaf existential, and its well-foundedness is sheafified accessibility. The value is declared `opaque`{.Agda}, so later proofs see the order only through its laws and the lemma below, not through the way it was built.
<!--zh-->
**构造** (`w`{.Agda}) 序数的成员关系给指标定序。把 `ordSWO`{.Agda} 应用于序数 `sucV (α .fst)`{.Agda}，得到 `⟪ sucV (α .fst) ⟫`{.Agda} 上的严格良序 `w`{.Agda}。它的比较沿所命名集合之间的成员关系，三分律是层化存在量化，良基性是层化可及性。这个值声明为 `opaque`{.Agda}，所以之后的证明只通过它的定律和下面的引理来看这个序，而不通过它的构造方式。
<!--ja-->
**構成** (`w`{.Agda}) 順序数の帰属が添字を整列する。順序数 `sucV (α .fst)`{.Agda} に `ordSWO`{.Agda} を適用すると、`⟪ sucV (α .fst) ⟫`{.Agda} の上の狭義整列順序 `w`{.Agda} が得られる。その比較は名指された集合の間の帰属に従い、三分律は層化存在量化であり、整礎性は層化された到達可能性である。この値は `opaque`{.Agda} と宣言されるので、以後の証明はこの順序を、作られ方ではなくその法則と次の補題を通してだけ見る。
<!--/-->

```agda
  opaque
    w : SWO♯ (⟪ sucV (α .fst) ⟫)
    w = ordSWO (sucV (α .fst)) (suc-ord oα)
```

<!--en-->
**Lemma** (`w-lt`{.Agda}) For indices `m`{.Agda} and `n`{.Agda}, the type saying that `m`{.Agda} precedes `n`{.Agda} in `w`{.Agda} equals the type saying that the set named by `m`{.Agda} belongs to the set named by `n`{.Agda}. This is an equality of types, not of sets. It lets a proof move evidence in either direction between a comparison of indices and ordinal membership, without unfolding the construction of the order.
<!--zh-->
**引理** (`w-lt`{.Agda}) 对指标 `m`{.Agda} 与 `n`{.Agda}，「在 `w`{.Agda} 中 `m`{.Agda} 先于 `n`{.Agda}」这个类型，等于「`m`{.Agda} 所命名的集合属于 `n`{.Agda} 所命名的集合」这个类型。这是类型之间的等式，而不是集合之间的等式。它使证明可以在指标的比较与序数的成员关系之间朝任一方向移动证据，而无需展开序的构造。
<!--ja-->
**補題** (`w-lt`{.Agda}) 添字 `m`{.Agda} と `n`{.Agda} について、`w`{.Agda} で `m`{.Agda} が `n`{.Agda} に先行するという型は、`m`{.Agda} が名指す集合が `n`{.Agda} が名指す集合に属するという型に等しい。これは型の等式であり、集合の等式ではない。これにより証明は、順序の構成を展開することなく、添字の比較と順序数の帰属の間で、どちらの向きにも証拠を移せる。
<!--/-->

```agda
  opaque
    unfolding w
    w-lt : (m n : ⟪ sucV (α .fst) ⟫)
         → let module W = SWO♯ w in (m W.<∙ n) ≡ (⟪ sucV (α .fst) ⟫↪ m ∈ᵗ ⟪ sucV (α .fst) ⟫↪ n)
```

<!--en-->
**Proof** The block unfolds `w`{.Agda}, so the two types agree by `refl`{.Agda}.
<!--zh-->
**证明** 这个块展开了 `w`{.Agda}，所以两个类型由 `refl`{.Agda} 相等。
<!--ja-->
**証明** このブロックは `w`{.Agda} を展開するので、二つの型は `refl`{.Agda} によって等しい。
<!--/-->

```agda
    w-lt m n = refl
```

<!--en-->
The search space has a distinguished index naming `α`{.Agda}. The lemma `self∈sucV`{.Agda} gives the membership of `α .fst`{.Agda} in its successor, and `∈-asFiber`{.Agda} turns that membership into an actual index together with an equation describing what it names.

**Construction** (`self`{.Agda} `self-eq`{.Agda})

- `self`{.Agda} is the index. It is an index, not the ordinal.
- `self-eq`{.Agda} says that the image of `self`{.Agda} under the presentation embedding is `α .fst`{.Agda}. The equation is between underlying sets. No equality of elements of `S`{.Agda} is claimed, since that would also have to identify their certificates of constructibility.
<!--zh-->
搜索空间有一个命名 `α`{.Agda} 的特殊指标。引理 `self∈sucV`{.Agda} 给出 `α .fst`{.Agda} 属于它的后继，`∈-asFiber`{.Agda} 把这个成员关系变成一个实际的指标，并附带一个等式描述它所命名的东西。

**构造** (`self`{.Agda} `self-eq`{.Agda})

- `self`{.Agda} 是这个指标。它是指标，而不是序数。
- `self-eq`{.Agda} 说 `self`{.Agda} 在呈现嵌入下的像是 `α .fst`{.Agda}。该等式是[底层]{.gloss}集合之间的等式。这里没有断言 `S`{.Agda} 的元素相等，因为那还要求等同它们可构造性的证书。
<!--ja-->
探索空間には、`α`{.Agda} を名指す特別な添字がある。補題 `self∈sucV`{.Agda} は `α .fst`{.Agda} がその後者に属することを与え、`∈-asFiber`{.Agda} はその帰属を、それが名指すものを述べる等式とともに、実際の添字に変える。

**構成** (`self`{.Agda} `self-eq`{.Agda})

- `self`{.Agda} はその添字である。それは添字であって、順序数ではない。
- `self-eq`{.Agda} は、`self`{.Agda} の提示の埋め込みによる像が `α .fst`{.Agda} であることを述べる。等式は基礎となる集合の間のものである。`S`{.Agda} の要素の等式は主張しない。それには構成可能性の証明書の同一視も要るからである。
<!--/-->

```agda
  self : ⟪ sucV (α .fst) ⟫
  self = ∈-asFiber (self∈sucV (α .fst)) .fst

  self-eq : ⟪ sucV (α .fst) ⟫↪ self ≡ α .fst
  self-eq = ∈-asFiber (self∈sucV (α .fst)) .snd
```

</div>
</details>

<!--en-->
## Internal injections and successor cardinals

A constructible set `F`{.Agda} codes an injection from `a`{.Agda} to `b`{.Agda} through four conditions. Three of them are satisfaction judgments inside `L`, and in all three the environment lists `F`{.Agda} first and `a`{.Agda} second, so the graph sits at position zero and the domain at position one.

- The graph is single-valued, by `svAt`{.Agda}: one input cannot have two unequal outputs.
- The domain is exactly `a`{.Agda}, by `domAt`{.Agda}: the first coordinate of every pair-shaped entry belongs to `a`{.Agda}, and every member of `a`{.Agda} has an output.

**Definition** (`InjCode`{.Agda}) The type `InjCode F a b`{.Agda} is a conjunction of four conditions. It retains the particular code `F`{.Agda}, so it carries data. The first two conditions are the judgments above.
<!--zh-->
## 内部单射与后继基数

可构造集合 `F`{.Agda} 通过四个条件编码一个从 `a`{.Agda} 到 `b`{.Agda} 的单射。其中三个是 `L` 内部的满足关系判断，在这三个判断中，环境都先列出 `F`{.Agda}，再列出 `a`{.Agda}，所以图在位置零，定义域在位置一。

- 图是单值的，由 `svAt`{.Agda} 表达：一个输入不能有两个不相等的输出。
- 定义域恰好是 `a`{.Agda}，由 `domAt`{.Agda} 表达：每个形如对的项的第一坐标都属于 `a`{.Agda}，而 `a`{.Agda} 的每个成员都有输出。

**定义** (`InjCode`{.Agda}) 类型 `InjCode F a b`{.Agda} 是四个条件的合取。它保留了具体的编码 `F`{.Agda}，所以携带数据。前两个条件就是上面的判断。
<!--ja-->
## 内部の単射と後続基数

構成可能集合 `F`{.Agda} は、四つの条件によって `a`{.Agda} から `b`{.Agda} への単射を符号化する。そのうち三つは `L` の内部での充足の判断であり、三つとも環境は `F`{.Agda} を先に、`a`{.Agda} を後に並べるので、グラフは位置零、定義域は位置一にある。

- グラフは `svAt`{.Agda} により一価である。一つの入力が二つの異なる出力をもつことはない。
- 定義域はちょうど `a`{.Agda} であり、`domAt`{.Agda} で表される。対の形をした各項目の第一座標は `a`{.Agda} に属し、`a`{.Agda} の各要素は出力をもつ。

**定義** (`InjCode`{.Agda}) 型 `InjCode F a b`{.Agda} は四つの条件の連言である。具体的な符号 `F`{.Agda} を保つので、データを運ぶ。最初の二つの条件は上の判断である。
<!--/-->

```agda
InjCode : S → S → S → Type (ℓ-suc ℓ)
InjCode F a b =
    ⟨ (F ∷ a ∷ []) ⊨̃ svAt zero ⟩♯
  × ⟨ (F ∷ a ∷ []) ⊨̃ domAt zero (suc zero) ⟩♯
```

<!--en-->
The third condition is injectivity, by `injAt`{.Agda}: two entries with the same output have equal inputs. The fourth is stated directly in the ambient type theory. For any `x`{.Agda} and `y`{.Agda} in `S`{.Agda}, if the pair of their underlying sets belongs to the graph, then the underlying set of `y`{.Agda} belongs to `b`{.Agda}. Thus `b`{.Agda} bounds the values, and the condition does not say that every member of `b`{.Agda} is attained. Nor does `InjCode`{.Agda} assert that every member of `F`{.Agda} is an ordered pair. The conditions inspect only pair-shaped members, so other members of `F`{.Agda} do not affect the function that the code gives.
<!--zh-->
第三个条件是单射性，由 `injAt`{.Agda} 表达：输出相同的两项，输入也相等。第四个条件直接在外围的类型论中陈述。对 `S`{.Agda} 中任意的 `x`{.Agda} 与 `y`{.Agda}，若它们的[底层]{.gloss}集合所成的对属于该图，则 `y`{.Agda} 的[底层]{.gloss}集合属于 `b`{.Agda}。因此 `b`{.Agda} 是取值的界，这个条件并不说 `b`{.Agda} 的每个成员都被取到。`InjCode`{.Agda} 也不断言 `F`{.Agda} 的每个成员都是有序对。这些条件只检查形如对的成员，所以 `F`{.Agda} 的其他成员不影响编码所给出的函数。
<!--ja-->
第三の条件は `injAt`{.Agda} による単射性であり、出力が同じ二つの項目は入力も等しい。第四の条件は外側の型理論で直接述べられる。`S`{.Agda} の任意の `x`{.Agda} と `y`{.Agda} について、それらの基礎となる集合の対がグラフに属するなら、`y`{.Agda} の基礎となる集合は `b`{.Agda} に属する。したがって `b`{.Agda} は値の上界であり、この条件は `b`{.Agda} のすべての要素が値として取られることを述べない。また `InjCode`{.Agda} は、`F`{.Agda} のすべての要素が順序対であるとも主張しない。条件は対の形をした要素だけを調べるので、`F`{.Agda} の他の要素は、符号が与える関数に影響しない。
<!--/-->

```agda
  × ⟨ (F ∷ a ∷ []) ⊨̃ injAt zero ⟩♯
  × ((x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → y .fst ∈ᵗ b .fst)
```

<!--en-->
**Definition** (`InjL`{.Agda}) The type `InjL a b`{.Agda} forgets which graph supplies the four conditions. It is the sheaf existential of a pair of a set `F`{.Agda} and a proof of `InjCode F a b`{.Agda}. It states that a coded injection from `a`{.Agda} to `b`{.Agda} exists inside `L`, and no particular graph or function can be projected from it. It can be opened locally when the goal is a null proposition, and a construction that composes or transforms injections works with the graph inside such a branch and places the resulting graph back under the sheaf existential. The direction is part of the statement: `InjL a b`{.Agda} says nothing about `InjL b a`{.Agda}.
<!--zh-->
**定义** (`InjL`{.Agda}) 类型 `InjL a b`{.Agda} 忘掉是哪个图提供这四个条件。它是由集合 `F`{.Agda} 与 `InjCode F a b`{.Agda} 的证明构成的序对的层化存在量化。它陈述 `L` 内部存在一个从 `a`{.Agda} 到 `b`{.Agda} 的编码单射，却不能从中投影出任何具体的图或函数。当目标是零化命题时，可以局部地打开它；复合或变换单射的构造在这样的分支内部使用图，再把得到的图放回层化存在量化之下。方向是陈述的一部分：`InjL a b`{.Agda} 对 `InjL b a`{.Agda} 什么也没说。
<!--ja-->
**定義** (`InjL`{.Agda}) 型 `InjL a b`{.Agda} は、どのグラフが四つの条件を供給するかを忘れる。それは集合 `F`{.Agda} と `InjCode F a b`{.Agda} の証明との対の層化存在量化である。これは `L` の内部に `a`{.Agda} から `b`{.Agda} への符号化された単射が存在することを述べるが、そこから特定のグラフや関数を射影することはできない。ゴールが零化命題のときには局所的に開くことができ、単射を合成したり変換したりする構成は、そのような分岐の内部でグラフを扱い、得られたグラフを層化存在量化の下に戻す。向きは主張の一部であり、`InjL a b`{.Agda} は `InjL b a`{.Agda} について何も述べない。
<!--/-->

```agda
InjL : S → S → Type (ℓ-suc ℓ)
InjL a b = ∥ Σ[ F ∶ S ] InjCode F a b ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`IsCardinalL`{.Agda}) A cardinal is an initial ordinal, an ordinal that admits no injection into a smaller one. For an ordinal `κ`{.Agda}, every member `δ`{.Agda} is a smaller ordinal, and `IsCardinalL κ`{.Agda} refutes `InjL κ δ`{.Agda} for each such `δ`{.Agda}. It does not refute `InjL δ κ`{.Agda}. These are internal statements about coded injections, not instances of the type `_↪_`{.Agda}, and the latter cannot in general be extracted from the former. The definition makes sense for any constructible set and does not contain a proof that `κ`{.Agda} is an ordinal, so later uses supply `IsOrd (κ .fst)`{.Agda} separately. The target of the refutation is the empty type, which is a null proposition, so the sheaf existential in `InjL κ δ`{.Agda} can always be eliminated.
<!--zh-->
**定义** (`IsCardinalL`{.Agda}) 基数是初始序数，即不能单射到更小序数中的序数。对序数 `κ`{.Agda}，它的每个成员 `δ`{.Agda} 都是更小的序数，而 `IsCardinalL κ`{.Agda} 对每个这样的 `δ`{.Agda} 反驳 `InjL κ δ`{.Agda}。它并不反驳 `InjL δ κ`{.Agda}。这些是关于编码单射的内部陈述，不是类型 `_↪_`{.Agda} 的实例，后者一般不能从前者提取出来。这个定义对任意可构造集合都有意义，其中不含「`κ`{.Agda} 是序数」的证明，所以之后的使用需要另外提供 `IsOrd (κ .fst)`{.Agda}。反驳的目标是空类型，它是零化命题，所以 `InjL κ δ`{.Agda} 中的层化存在量化总可以消去。
<!--ja-->
**定義** (`IsCardinalL`{.Agda}) 基数は始順序数、すなわちより小さい順序数への単射をもたない順序数である。順序数 `κ`{.Agda} について、その各要素 `δ`{.Agda} はより小さい順序数であり、`IsCardinalL κ`{.Agda} はそのような `δ`{.Agda} のそれぞれについて `InjL κ δ`{.Agda} を反駁する。`InjL δ κ`{.Agda} は反駁しない。これらは符号化された単射についての内部の主張であり、型 `_↪_`{.Agda} の実例ではない。そのような実例をこれらの主張から取り出すことは一般にはできない。この定義は任意の構成可能集合に対して意味をもち、`κ`{.Agda} が順序数であることの証明を含まないので、以後の使用では `IsOrd (κ .fst)`{.Agda} を別に供給する。反駁の対象は空型であり、それは零化命題なので、`InjL κ δ`{.Agda} の層化存在量化は常に除去できる。
<!--/-->

```agda
IsCardinalL : S → Type (ℓ-suc ℓ)
IsCardinalL κ = (δ : S) → δ .fst ∈ᵗ κ .fst → (InjL κ δ → ⊥₀)
```

<!--en-->
**Definition** (`SuccCardL`{.Agda}) The arguments of `SuccCardL δ κ`{.Agda} are ordered so that `δ`{.Agda} is the proposed successor cardinal and `κ`{.Agda} is the set below it. The first three clauses say that the underlying set of `δ`{.Agda} is an ordinal, that `δ`{.Agda} is a cardinal, and that `κ`{.Agda} belongs to `δ`{.Agda}, so that `δ`{.Agda} lies strictly above `κ`{.Agda}. They do not require `κ`{.Agda} itself to be an ordinal or a cardinal.
<!--zh-->
**定义** (`SuccCardL`{.Agda}) `SuccCardL δ κ`{.Agda} 的参数次序是：`δ`{.Agda} 是被提议的后继基数，`κ`{.Agda} 是它下面的集合。前三个条款说：`δ`{.Agda} 的[底层]{.gloss}集合是序数，`δ`{.Agda} 是基数，`κ`{.Agda} 属于 `δ`{.Agda}，从而 `δ`{.Agda} 严格高于 `κ`{.Agda}。它们并不要求 `κ`{.Agda} 本身是序数或基数。
<!--ja-->
**定義** (`SuccCardL`{.Agda}) `SuccCardL δ κ`{.Agda} の引数は、`δ`{.Agda} が提案される後続基数で、`κ`{.Agda} がその下にある集合となるように並べる。最初の三つの条項は、`δ`{.Agda} の基礎となる集合が順序数であること、`δ`{.Agda} が基数であること、`κ`{.Agda} が `δ`{.Agda} に属することを述べ、したがって `δ`{.Agda} は `κ`{.Agda} より真に上にある。これらは `κ`{.Agda} 自身が順序数や基数であることは要求しない。
<!--/-->

```agda
SuccCardL : S → S → Type (ℓ-suc ℓ)
SuccCardL δ κ =
    IsOrd (δ .fst)
  × IsCardinalL δ
  × (κ .fst ∈ᵗ δ .fst)
```

<!--en-->
The last clause is minimality among the internal cardinals above `κ`{.Agda}. For any `c : S`{.Agda} whose underlying set is an ordinal, which satisfies `IsCardinalL c`{.Agda} and contains `κ`{.Agda}, it returns the internal inclusion `δ ⊆ˢ c`{.Agda}. Since `δ`{.Agda} is an ordinal, inclusion is the non-strict order, so `δ`{.Agda} lies at or below every such `c`{.Agda}. Inclusion rather than membership is essential, because the conclusion must hold when `c`{.Agda} is `δ`{.Agda} itself. The quantifier over `S`{.Agda} and the relation `_⊆ˢ_`{.Agda} both belong to the constructible carrier, so this is minimality among the candidates visible in `L`.

The predicate `SuccCardL δ κ`{.Agda} is a property of the fixed pair. It neither proves that a suitable `δ`{.Agda} exists nor chooses one. The set-theoretic successor `sucV`{.Agda} does not occur: a successor cardinal is not the set κ ∪ {κ}.
<!--zh-->
最后一个条款是在 `κ`{.Agda} 之上的内部基数中的极小性。对任意 `c : S`{.Agda}，若其[底层]{.gloss}集合是序数，满足 `IsCardinalL c`{.Agda} 且包含 `κ`{.Agda}，它就返回内部的包含 `δ ⊆ˢ c`{.Agda}。由于 `δ`{.Agda} 是序数，包含就是非严格序，所以 `δ`{.Agda} 位于每个这样的 `c`{.Agda} 之下或与之相等。这里必须用包含而不是成员关系，因为当 `c`{.Agda} 就是 `δ`{.Agda} 自身时结论也必须成立。对 `S`{.Agda} 的量词和关系 `_⊆ˢ_`{.Agda} 都属于可构造的载体，所以这是在 `L` 中可见的候选者里的极小性。

谓词 `SuccCardL δ κ`{.Agda} 是固定的一对对象的性质。它既不证明合适的 `δ`{.Agda} 存在，也不选取一个。集合论后继 `sucV`{.Agda} 并不出现：后继基数不是集合 κ ∪ {κ}。
<!--ja-->
最後の条項は、`κ`{.Agda} より上にある内部の基数の中での極小性である。基礎となる集合が順序数で、`IsCardinalL c`{.Agda} を満たし、`κ`{.Agda} を含む任意の `c : S`{.Agda} について、内部の包含 `δ ⊆ˢ c`{.Agda} を返す。`δ`{.Agda} は順序数なので包含は非狭義の順序であり、`δ`{.Agda} はそのような `c`{.Agda} のどれよりも下にあるか、それに等しい。帰属ではなく包含が本質的なのは、`c`{.Agda} が `δ`{.Agda} 自身のときにも結論が成り立たなければならないからである。`S`{.Agda} に対する量化子と関係 `_⊆ˢ_`{.Agda} はともに構成可能な台に属するので、これは `L` の中で見える候補の中での極小性である。

述語 `SuccCardL δ κ`{.Agda} は、固定された対の性質である。適切な `δ`{.Agda} が存在することを証明するものでも、一つを選ぶものでもない。集合論的な後者 `sucV`{.Agda} は現れない。後続基数は集合 κ ∪ {κ} ではない。
<!--/-->

```agda
  × ((c : S) → IsOrd (c .fst) → IsCardinalL c → κ .fst ∈ᵗ c .fst → ⟨ δ ⊆ˢ c ⟩♯)
```

<!--en-->
## Recap

The chapter compares sets in two ways. The type `X ↪ Y`{.Agda} compares small types by concrete injective functions. Inside `L`, the code `InjCode`{.Agda} of a constructible graph carries three satisfaction judgments, `svAt`{.Agda}, `domAt`{.Agda} and `injAt`{.Agda}, and a range bound, and `InjL`{.Agda} keeps only the sheaf existential of such a code. A cardinal `IsCardinalL`{.Agda} is a set that admits no coded injection into any of its members, and `SuccCardL`{.Agda} singles out the least cardinal above a given set by inclusion. The module `LeastCardInjL`{.Agda} provides the bounded search space for ordinals, the canonical presentation of the successor of `α`{.Agda}, with the elements `up`{.Agda}, the order `w`{.Agda} and its description `w-lt`{.Agda}, and the index `self`{.Agda}. Thus both the notion of cardinal and the room to search for it are in place inside `L`.
<!--zh-->
## 小结

本章用两种方式比较集合。类型 `X ↪ Y`{.Agda} 用具体的单射函数比较小类型。在 `L` 内部，可构造图的编码 `InjCode`{.Agda} 携带三个满足关系判断 `svAt`{.Agda}、`domAt`{.Agda}、`injAt`{.Agda} 以及一个值域的界，而 `InjL`{.Agda} 只保留这种编码的层化存在量化。基数 `IsCardinalL`{.Agda} 是不能编码单射到自己任何成员中的集合，`SuccCardL`{.Agda} 用包含挑出给定集合之上最小的基数。模块 `LeastCardInjL`{.Agda} 提供序数的有界搜索空间，即 `α`{.Agda} 的后继的典范呈现，连同元素 `up`{.Agda}、序 `w`{.Agda} 及其描述 `w-lt`{.Agda} 和指标 `self`{.Agda}。因此基数的概念，以及搜索它的空间，都已在 `L` 内部就位。
<!--ja-->
## まとめ

本章は集合を二通りに比べる。型 `X ↪ Y`{.Agda} は、具体的な単射関数によって小さな型を比べる。`L` の内部では、構成可能グラフの符号 `InjCode`{.Agda} が三つの充足の判断 `svAt`{.Agda}、`domAt`{.Agda}、`injAt`{.Agda} と値域の上界を運び、`InjL`{.Agda} はそのような符号の層化存在量化だけを保つ。基数 `IsCardinalL`{.Agda} は、自分のどの要素への符号化された単射ももたない集合であり、`SuccCardL`{.Agda} は包含によって、与えられた集合の上にある最小の基数を取り出す。モジュール `LeastCardInjL`{.Agda} は順序数の有界な探索空間、すなわち `α`{.Agda} の後者の正準な提示を、要素 `up`{.Agda}、順序 `w`{.Agda} とその記述 `w-lt`{.Agda}、添字 `self`{.Agda} とともに与える。こうして基数の概念と、それを探す余地の両方が `L` の内部に備わった。
<!--/-->
