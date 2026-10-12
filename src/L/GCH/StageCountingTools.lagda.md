```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The counting tools for infinite constructible stages
<!--zh-->
# 计数无穷可构造层的工具
<!--ja-->
# 無限な構成可能段階を数える道具
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter supplies two tools for counting infinite constructible stages: a coded injection of the limit stage `Lω`{.Agda} into the natural numbers of the constructible universe (`limit-stage-counted`{.Agda}), and a way to lift a coded injection to the sets of finite sequences over its domain and codomain (`seq-map`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.

No definition below mentions either parameter; they are passed on to the imported chapters whose constructions consume them. Null resizing reaches the chapters on environment sets, on the comparison of names and the internal stage orders, on recursion, on composition and definable injections, on finite sequences and on order types, because they apply separation and replacement to formulas that quantify over the whole constructible universe. Ω♯-resizing reaches these chapters too, and also the chapters on the presentations of sets, on the constructible universe, on ordinals and on coding.

The first half lifts a coded injection from `A` to `B` to finite sequences. A finite sequence is the graph of an environment, the lifted graph applies the injection entry by entry, and the uniqueness of that graph turns the lifting into a definable map whose injectivity we prove entry by entry. The second half shows that every collapse value of the stage order of `Lω`{.Agda} lies in `ω`{.Agda}. The proof rules out an injection of `ω`{.Agda} into a finite stage, and the collapse then injects `Lω`{.Agda} into `ω`{.Agda}.
<!--zh-->
本章为计数无穷可构造[层]{.term-ref #stage}提供两件工具：把极限层 `Lω`{.Agda} 编码单射到可构造宇宙的自然数 (`limit-stage-counted`{.Agda})，以及把一个编码单射提升到其定义域与值域上的有限序列之集 (`seq-map`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。

下面的定义都不直接提到这两个参数；它们被传给所导入的、其构造要用到它们的各章。零化命题降级传给关于环境集、名称比较与内部层序、递归、单射的复合与可定义单射、有限序列以及序型的各章，因为这些章对量化整个可构造宇宙的公式使用分离与替换。Ω♯ 降级也传给这些章，此外还传给关于集合的呈现、可构造宇宙、序数与编码的各章。

前半部分把从 `A` 到 `B` 的编码单射提升到有限序列。有限序列是环境的图，提升后的图逐项施加该单射；这张图的唯一性使提升成为可定义映射，其单射性则逐项证明。后半部分证明 `Lω`{.Agda} 的层序的每个塌缩值都属于 `ω`{.Agda}。证明排除 `ω`{.Agda} 到有限层的单射，随后由塌缩得到从 `Lω`{.Agda} 到 `ω`{.Agda} 的单射。
<!--ja-->
本章は、無限な構成可能段階を数えるための二つの道具を与える。極限段階 `Lω`{.Agda} から構成可能宇宙の自然数への符号化された単射 (`limit-stage-counted`{.Agda}) と、符号化された単射をその定義域と値域の上の有限列の集合へ持ち上げる方法 (`seq-map`{.Agda}) である。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。

以下の定義はどれもこの二つの引数に直接は触れない。引数は、それを必要とする構成をもつ、導入した各章へ渡される。零化命題リサイズは、環境集合、名前の比較と内部の段階順序、再帰、単射の合成と定義可能な単射、有限列、順序型を扱う各章に渡される。これらの章は、構成可能宇宙全体に対して量化する論理式に分出と置換を適用するからである。Ω♯ リサイズはこれらの章にも渡され、さらに集合の提示、構成可能宇宙、順序数、符号化を扱う各章にも渡される。

前半では、`A` から `B` への符号化された単射を有限列へ持ち上げる。有限列は環境のグラフであり、持ち上げたグラフは単射を成分ごとに適用したものである。このグラフの一意性により持ち上げは定義可能な写像となり、その単射性は成分ごとに示す。後半では、`Lω`{.Agda} の段階順序のすべての崩壊値が `ω`{.Agda} に属することを示す。証明は `ω`{.Agda} から有限段階への単射を排除し、崩壊によって `Lω`{.Agda} から `ω`{.Agda} への単射が得られる。
<!--/-->

```agda
module L.GCH.StageCountingTools {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; isNull; null∧; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ; absurd♯ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _≐_; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; extract⟪⟫ )
open import V.Constructions {ℓ} Ω♯r using ( ω; sucV; #_; ∈sucV-inl; self∈sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset→isL; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( ∈#-elim; mem-ord; ω-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( suc∈or≡; isL-ord )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prʟ; prʟ-fst; svAt; svAt-in; svAt-out; domAt; domAt-in; domAt-out; Holds
        ; domAt-intro; appAt; appAt-adequate; envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ω♯r using ( nn; i0; i1; i2; i5; i6 )
open import L.Coding.Injection {ℓ} Ω♯r
  using ( injAt; injAt-in; injAt-out; module Small )
open import L.Coding.Environment {ℓ} Ω♯r using ( env; lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} (NullResizing→Description nr) Ω♯r
  using ( Ix; envS; envSet-in; envSet-out; envOver; module Recover )
open import L.Choice.NameComparison {ℓ} (NullResizing→Description nr) Ω♯r using ( domAt-numeral; domAt-fill )
open import L.Choice.StageOrders {ℓ} Ω♯r
  using ( carry; orderData; orderData-step; famStep-rel; orderAt; relOf; birth-mem; module Family )
  renaming ( Mem to MemOf )
open import L.Choice.OrderTable {ℓ} (NullResizing→Description nr) Ω♯r using ( Related; IsRel; ixRel-rep; ixRel-fill; related-elim )
open import L.Choice.InternalWellOrder {ℓ} (NullResizing→Description nr) Ω♯r using ( relL; relL-spec )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; lt; eq; gt ) renaming ( Tri to TriW )
open import L.Recursion {ℓ} (NullResizing→Description nr) Ω♯r using ( Recursion; module Of; mereFunct )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL )
open import L.InjectionComposition {ℓ} (NullResizing→Description nr) Ω♯r
  using ( inclusion-coded; injl-trans; appC; appC-adequate; ω-limit
        ; numeral-into-ω; numeral-into-ω-inj )
open import L.DefinableInjection {ℓ} (NullResizing→Description nr) Ω♯r using ( DefinableMap; module Inj )
open import L.GCH.FiniteSequenceCoding {ℓ} nr Ω♯r using ( seqL; seqL-in; seqL-out )
open import L.Ordinal.SquareLaw {ℓ} Ω♯r using ( module FiniteBase )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r
  using ( Tally; StageOrder; stageOrder; finiteStage )  -- lint-agda: keep (StageOrder used as the projection qualifier)
open import L.GCH.OrderType {ℓ} nr Ω♯r using ( module Code )
```

<!--en-->
## The constructible universe as a structure

All of the work takes place in the constructible universe, read through the hierarchy `V♯`{.Agda}. An element of the carrier `S`{.Agda} is a set of the hierarchy together with a proof that it is constructible, so a quantifier over `S`{.Agda} ranges over constructible sets only. Membership of underlying sets is a type: `x ∈ᵗ y`{.Agda} is the type of proofs that `x`{.Agda} belongs to `y`{.Agda}.
<!--zh-->
## 作为结构的可构造宇宙

全部工作都在可构造宇宙中进行，并经由[层级]{.term-ref #hierarchy} `V♯`{.Agda} 来读。载体 `S`{.Agda} 的元素是[层级]{.term-ref #hierarchy}的一个集合连同它可构造的证明，所以对 `S`{.Agda} 的量词只取遍可构造集合。底层集合之间的成员关系是一个类型：`x ∈ᵗ y`{.Agda} 是 `x`{.Agda} 属于 `y`{.Agda} 的证明所成的类型。
<!--ja-->
## 構造としての構成可能宇宙

作業はすべて構成可能宇宙の中で行い、階層 `V♯`{.Agda} を通して読む。台 `S`{.Agda} の要素は階層の集合とそれが構成可能であることの証明の組なので、`S`{.Agda} に対する量化子は構成可能集合だけを走る。基礎となる集合の間の帰属は型である。`x ∈ᵗ y`{.Agda} は、`x`{.Agda} が `y`{.Agda} に属することの証明の型である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Two further notations serve the formulas below. The conjunction `_∧̃_`{.Agda} joins two truth values into one, and it is a null proposition when both are.
<!--zh-->
下文的公式还要用到两个记号。合取 `_∧̃_`{.Agda} 把两个真值合成一个；当两者都是零化命题时，它也是零化命题。
<!--ja-->
以下の論理式には、さらに二つの記法を使う。連言 `_∧̃_`{.Agda} は二つの真理値を一つにまとめ、両者が零化命題ならそれも零化命題である。
<!--/-->

```agda
open Connectives {ℓ} using ( _∧̃_ )
```

<!--en-->
The second notation is satisfaction inside `L`: for constructible sets `γ`{.Agda} placed in an environment and a formula `φ`{.Agda}, the truth value `γ ⊨ φ`{.Agda} says that `γ`{.Agda} satisfies `φ`{.Agda} when quantifiers range over constructible sets, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is the type of its proofs. Satisfaction of a formula is the way the chapter speaks about graphs from inside the model. It is the shared relation of the constructible universe, imported from `L.Constructible`{.Agda}.
<!--zh-->
第二个记号是 `L` 内部的满足关系：对放入环境的可构造集合 `γ`{.Agda} 与公式 `φ`{.Agda}，真值 `γ ⊨ φ`{.Agda} 说，当量词取遍可构造集合时 `γ`{.Agda} 满足 `φ`{.Agda}，而 `⟨ γ ⊨ φ ⟩♯`{.Agda} 是它的证明所成的类型。通过公式的满足关系，本章得以从模型内部谈论图。它是各章共用的可构造宇宙的满足关系，从 `L.Constructible`{.Agda} 导入。
<!--ja-->
二つ目の記法は `L` の内部での充足関係である。環境に置いた構成可能集合 `γ`{.Agda} と論理式 `φ`{.Agda} について、真理値 `γ ⊨ φ`{.Agda} は、量化子が構成可能集合を走るときに `γ`{.Agda} が `φ`{.Agda} を満たすことを述べ、`⟨ γ ⊨ φ ⟩♯`{.Agda} はその証明の型である。論理式の充足を通して、本章はモデルの内部からグラフを語る。これは各章が共有する構成可能宇宙の充足関係であり、`L.Constructible`{.Agda} から取り込む。
<!--/-->

<!--en-->
## Finite indices and elimination of sheaf existentials

Environments are indexed by the inductive family `Fin n`{.Agda}, whose elements have an underlying number `toℕ`{.Agda}; this number determines the element, which is the content of `inj-toℕ`{.Agda}. The finite combinatorics of stages, on the other hand, uses the other usual representation of a finite index set: a number together with a proof that it lies below the bound. Both representations occur below, and a few lemmas on propositionality of nested dependent functions serve the proofs that follow.
<!--zh-->
## 有限指标与层化存在量化的消去

环境以归纳族 `Fin n`{.Agda} 为指标，其元素有底层的数 `toℕ`{.Agda}；这个数决定该元素，这就是 `inj-toℕ`{.Agda} 的内容。另一方面，层的有限组合学使用有限指标集的另一种常见表示：一个数连同它小于界的证明。下文两种表示都会出现，此外还要用到关于嵌套依值函数的命题性的少量引理。
<!--ja-->
## 有限の添字と層化存在量化の除去

環境は帰納族 `Fin n`{.Agda} を添字にとり、その要素は基礎となる数 `toℕ`{.Agda} をもつ。この数が要素を決めることが `inj-toℕ`{.Agda} の内容である。一方、段階の有限の組合せ論は、有限の添字集合のもう一つの通常の表示、すなわち数とそれが上界より小さいことの証明の組を使う。以下では両方の表示が現れ、入れ子になった依存関数の命題性に関する補題も少し使う。
<!--/-->

```agda
open import Cubical.Foundations.HLevels using ( isPropΠ3 )
open import Cubical.Data.FinData using ( inj-toℕ )
import Cubical.Data.Fin.Base as FB
open import Cubical.Data.Nat.Order using ( _<_ )
```

<!--en-->
The conversion from a bound proof to an index is `fromℕ'`{.Agda}, the number of an index is below its bound by `toℕ<n`{.Agda}, and `toFromId'`{.Agda} says that the two conversions are inverse in the one direction needed. The last line opens the finite part of the square law: the embedding `fromFin`{.Agda} of the bounded numbers into the numeral `# n`{.Agda} and its injectivity, the pigeonhole principle `no-inj-Fin`{.Agda}, and the choice principle `finChoice`{.Agda} for finitely many sheaf existentials.
<!--zh-->
从界的证明得到指标的转换是 `fromℕ'`{.Agda}；指标的数小于它的界，这是 `toℕ<n`{.Agda}；`toFromId'`{.Agda} 说这两个转换在所需的一个方向上互逆。最后一行打开平方律的有限部分：把有界的数嵌入数码 `# n`{.Agda} 的 `fromFin`{.Agda} 及其单射性、鸽笼原理 `no-inj-Fin`{.Agda}，以及对有限个层化存在量化的选取原理 `finChoice`{.Agda}。
<!--ja-->
上界の証明から添字への変換が `fromℕ'`{.Agda} であり、添字の数が上界より小さいことが `toℕ<n`{.Agda} である。`toFromId'`{.Agda} は、この二つの変換が必要な一方向で互いに逆であることを述べる。最後の行は平方律の有限の部分を開く。有界な数を数項 `# n`{.Agda} へ埋め込む `fromFin`{.Agda} とその単射性、鳩の巣原理 `no-inj-Fin`{.Agda}、有限個の層化存在量化に対する選択原理 `finChoice`{.Agda} である。
<!--/-->

```agda
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
open FiniteBase using ( fromFin; fromFin-inj; no-inj-Fin; finChoice )
```

<!--en-->
A sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda} keeps the witness of `X`{.Agda} only up to gluing along irrefutable propositions, so it can be eliminated only into a null proposition. An equation between two sets of the hierarchy is such a proposition. The function `recPath`{.Agda} of the hierarchy chapter packages this case: to prove `x ≡ y`{.Agda} from a sheaf existential `∥ X ∥♯[ ℓ ]`{.Agda}, it suffices to prove it from an arbitrary element of `X`{.Agda}.

The numerals `# k`{.Agda} of the constructible universe, packaged with their proofs of constructibility, serve as the positions of environments inside the model. For a natural number `k`{.Agda}, the element of `S`{.Agda} with underlying set `# k`{.Agda} is `nn k`{.Agda}, from the chapter on formula expressions.
<!--zh-->
层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} 只在沿不可反驳命题粘合的意义下保留 `X`{.Agda} 的见证，所以只能消去到零化命题中。[层级]{.term-ref #hierarchy}的两个集合之间的等式就是这样的命题。[层级]{.term-ref #hierarchy}那一章的函数 `recPath`{.Agda} 打包了这种情形：要从层化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} 证明 `x ≡ y`{.Agda}，只需从 `X`{.Agda} 的任意元素证明它。

可构造宇宙的数码 `# k`{.Agda} 连同它们可构造的证明，充当模型内部环境的位置。对自然数 `k`{.Agda}，底层集合为 `# k`{.Agda} 的 `S`{.Agda} 的元素是公式表达式那一章的 `nn k`{.Agda}。
<!--ja-->
層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} は、反論不能な命題に沿った貼り合わせを除いて `X`{.Agda} の証人を保たないので、零化命題へしか除去できない。階層の二つの集合の間の等式はそのような命題である。階層の章の関数 `recPath`{.Agda} はこの場合をまとめる。層化存在量化 `∥ X ∥♯[ ℓ ]`{.Agda} から `x ≡ y`{.Agda} を証明するには、`X`{.Agda} の任意の要素から証明すれば十分である。

構成可能宇宙の数項 `# k`{.Agda} は、構成可能性の証明を添えて、モデルの内部での環境の位置の役を果たす。自然数 `k`{.Agda} に対して、基礎となる集合が `# k`{.Agda} である `S`{.Agda} の要素は、論理式表現の章の `nn k`{.Agda} である。
<!--/-->

<!--en-->
## Environments are rigid

An environment `h : Fin n → V♯`{.Agda} is coded as a set, the graph `env h`{.Agda} of the pairs of the numeral of a position with its value, and a lookup in this graph is exact: the pair of the position `i`{.Agda} with `y`{.Agda} belongs to `env h`{.Agda} exactly when `y`{.Agda} is `h i`{.Agda}, which is the statement `lookup-spec`{.Agda}. Two consequences are needed when we compare the images of two sequences. The set determines the length of the sequence, and it determines each of its entries.
<!--zh-->
## 环境的刚性

环境 `h : Fin n → V♯`{.Agda} 被编码为一个集合，即位置的数码与其取值的有序对所构成的图 `env h`{.Agda}；在这张图中查值是精确的：位置 `i`{.Agda} 与 `y`{.Agda} 的有序对属于 `env h`{.Agda}，恰当 `y`{.Agda} 是 `h i`{.Agda}，这就是 `lookup-spec`{.Agda}。比较两个序列的像时，需要两个推论：集合决定序列的长度，也决定它的每一项。
<!--ja-->
## 環境の剛性

環境 `h : Fin n → V♯`{.Agda} は集合として符号化される。位置の数項とその値の順序対からなるグラフ `env h`{.Agda} である。このグラフでの参照は正確で、位置 `i`{.Agda} と `y`{.Agda} の順序対が `env h`{.Agda} に属するのは、`y`{.Agda} が `h i`{.Agda} のときに限る。これが `lookup-spec`{.Agda} である。二つの列の像を比べるときには、二つの帰結が要る。集合は列の長さを決め、またその各成分を決める。
<!--/-->

<!--en-->
**Lemma** (`env-len`{.Agda}) If one set `E`{.Agda} is the graph of an environment `h`{.Agda} of length `n`{.Agda} and also the graph of an environment `h'`{.Agda} of length `n'`{.Agda}, all of whose entries are constructible, then `n`{.Agda} equals `n'`{.Agda}.
<!--zh-->
**引理** (`env-len`{.Agda}) 若同一个集合 `E`{.Agda} 既是长度为 `n`{.Agda} 的环境 `h`{.Agda} 的图，又是长度为 `n'`{.Agda} 的环境 `h'`{.Agda} 的图，且两者的每一项都可构造，则 `n`{.Agda} 等于 `n'`{.Agda}。
<!--ja-->
**補題** (`env-len`{.Agda}) 一つの集合 `E`{.Agda} が、長さ `n`{.Agda} の環境 `h`{.Agda} のグラフであり、同時に長さ `n'`{.Agda} の環境 `h'`{.Agda} のグラフでもあり、どちらの成分もすべて構成可能なら、`n`{.Agda} は `n'`{.Agda} に等しい。
<!--/-->

```agda
env-len : (E : S) {n n' : ℕ} (h : Fin n → V♯) (h' : Fin n' → V♯)
        → ((i : Fin n) → ⟨ isL (h i) ⟩) → ((i : Fin n') → ⟨ isL (h' i) ⟩)
        → E .fst ≡ env h → E .fst ≡ env h' → n ≡ n'
```

<!--en-->
**Proof** Put the numeral `nn n`{.Agda} and the set `E`{.Agda} into an environment. Since `E`{.Agda} is the graph of `h`{.Agda}, whose domain is the numeral of its length, `domAt-fill`{.Agda} shows that `nn n`{.Agda} is the domain of `E`{.Agda}. Reading the same formula with `E`{.Agda} as the graph of `h'`{.Agda}, `domAt-numeral`{.Agda} identifies the domain with the numeral `# n'`{.Agda}. The two numerals are equal, and the injectivity `#-inj′`{.Agda} of numerals gives `n ≡ n'`{.Agda}.
<!--zh-->
**证明** 把数码 `nn n`{.Agda} 与集合 `E`{.Agda} 放进一个环境。由于 `E`{.Agda} 是 `h`{.Agda} 的图，而 `h`{.Agda} 的定义域是其长度的数码，所以 `domAt-fill`{.Agda} 表明 `nn n`{.Agda} 是 `E`{.Agda} 的定义域。把同一公式中的 `E`{.Agda} 读作 `h'`{.Agda} 的图，`domAt-numeral`{.Agda} 把该定义域等同于数码 `# n'`{.Agda}。两个数码相等，再由数码的单射性 `#-inj′`{.Agda} 得 `n ≡ n'`{.Agda}。
<!--ja-->
**証明** 数項 `nn n`{.Agda} と集合 `E`{.Agda} を環境に置く。`E`{.Agda} は `h`{.Agda} のグラフであり、`h`{.Agda} の定義域はその長さの数項なので、`domAt-fill`{.Agda} により `nn n`{.Agda} が `E`{.Agda} の定義域であることが従う。同じ論理式で `E`{.Agda} を `h'`{.Agda} のグラフとして読むと、`domAt-numeral`{.Agda} がその定義域を数項 `# n'`{.Agda} と同一視する。二つの数項は等しく、数項の単射性 `#-inj′`{.Agda} から `n ≡ n'`{.Agda} が得られる。
<!--/-->

```agda
env-len E {n} {n'} h h' cg cg' q q' =
  #-inj′ (domAt-numeral (suc zero) zero (nn n ∷ E ∷ []) n' h' cg' q'
            (domAt-fill (suc zero) zero (nn n ∷ E ∷ []) n h cg q refl))
```

<!--en-->
**Lemma** (`env-pt`{.Agda}) If two environments `h`{.Agda} and `h'`{.Agda} of the same length have equal graphs, then they agree at every position.
<!--zh-->
**引理** (`env-pt`{.Agda}) 若两个长度相同的环境 `h`{.Agda} 与 `h'`{.Agda} 的图相等，则它们在每个位置上取值相同。
<!--ja-->
**補題** (`env-pt`{.Agda}) 同じ長さの二つの環境 `h`{.Agda} と `h'`{.Agda} のグラフが等しければ、二つは各位置で一致する。
<!--/-->

```agda
env-pt : {n : ℕ} (h h' : Fin n → V♯) → env h ≡ env h' → (i : Fin n) → h i ≡ h' i
```

<!--en-->
**Proof** The pair of the position `i`{.Agda} with `h i`{.Agda} belongs to `env h`{.Agda}, because lookup is exact. It therefore belongs to `env h'`{.Agda}, by the equality of the graphs `q`{.Agda}. Reading the lookup in `h'`{.Agda} with `lookup-spec`{.Agda} turns this membership into the equation `h i ≡ h' i`{.Agda}.
<!--zh-->
**证明** 位置 `i`{.Agda} 与 `h i`{.Agda} 的有序对属于 `env h`{.Agda}，因为查值是精确的。由图的相等 `q`{.Agda}，它也属于 `env h'`{.Agda}。再对 `h'`{.Agda} 用 `lookup-spec`{.Agda} 读这条成员关系，便得到等式 `h i ≡ h' i`{.Agda}。
<!--ja-->
**証明** 位置 `i`{.Agda} と `h i`{.Agda} の順序対は、参照が正確なので `env h`{.Agda} に属する。グラフの等式 `q`{.Agda} により、それは `env h'`{.Agda} にも属する。`h'`{.Agda} での参照を `lookup-spec`{.Agda} で読むと、この帰属は等式 `h i ≡ h' i`{.Agda} になる。
<!--/-->

```agda
env-pt h h' q i = subst ⟨_⟩♯ (lookup-spec h' i (h i))
  (subst (λ w → pr (# (toℕ i)) (h i) ∈ᵗ w) q
    (subst ⟨_⟩♯ (sym (lookup-spec h i (h i))) refl))
```

<!--en-->
## Lifting a coded injection to finite sequences

A coded injection from `A`{.Agda} to `B`{.Agda} consists of a constructible graph `E`{.Agda} with four properties: it is single-valued, its domain is exactly `A`{.Agda}, it is injective, and its values lie in `B`{.Agda}. The set `seqL A`{.Agda} collects all finite sequences over `A`{.Agda}, that is, the graphs of environments of every length with values in `A`{.Agda}. We want a coded injection from `seqL A`{.Agda} to `seqL B`{.Agda} that applies `E`{.Agda} entry by entry.

The construction has three stages. First we describe the entrywise image by a formula `fo`{.Agda}, with the adequacy lemmas that connect the formula to a statement about sequences. Then we show that every sequence has exactly one image satisfying the formula, which makes the lifting a definable map by recursion. Finally we compare two images and recover the equality of their sources, which gives injectivity. All three stages happen in the module `SeqMap`{.Agda}, whose parameters are the sets and the four properties of the injection.
<!--zh-->
## 把编码单射提升到有限序列

从 `A`{.Agda} 到 `B`{.Agda} 的编码单射由一个可构造图 `E`{.Agda} 及其四条性质组成：它是单值的，其定义域恰为 `A`{.Agda}，它是单射，其取值落在 `B`{.Agda} 中。集合 `seqL A`{.Agda} 汇集 `A`{.Agda} 上的所有有限序列，即各种长度、取值于 `A`{.Agda} 的环境的图。我们要得到从 `seqL A`{.Agda} 到 `seqL B`{.Agda} 的编码单射，它逐项施加 `E`{.Agda}。

构造分为三个阶段。首先用公式 `fo`{.Agda} 描述逐项的像，并给出把公式与关于序列的陈述联系起来的充分性引理。然后证明每个序列恰有一个满足公式的像，由此递归使这一提升成为可定义映射。最后比较两个像，恢复它们的来源的相等，这给出单射性。三个阶段都在模块 `SeqMap`{.Agda} 中进行，它的参数是各集合以及单射的四条性质。
<!--ja-->
## 符号化された単射を有限列へ持ち上げる

`A`{.Agda} から `B`{.Agda} への符号化された単射は、構成可能なグラフ `E`{.Agda} とその四つの性質からなる。一価であること、定義域がちょうど `A`{.Agda} であること、単射であること、値が `B`{.Agda} に属することである。集合 `seqL A`{.Agda} は `A`{.Agda} 上のすべての有限列、すなわち `A`{.Agda} に値をとるあらゆる長さの環境のグラフを集めたものである。`seqL A`{.Agda} から `seqL B`{.Agda} への符号化された単射で、`E`{.Agda} を成分ごとに適用するものを得たい。

構成は三つの段階からなる。まず成分ごとの像を論理式 `fo`{.Agda} で記述し、論理式を列についての主張に結び付ける妥当性補題を与える。次に、各列にこの論理式を満たす像がちょうど一つあることを示し、再帰によって持ち上げを定義可能な写像にする。最後に二つの像を比べ、その元の等しさを復元して単射性を得る。三つの段階はすべてモジュール `SeqMap`{.Agda} の中で進み、その引数は集合と単射の四つの性質である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SeqMap (A B E : S)
              (sv : ⟨ (E ∷ A ∷ []) ⊨ svAt zero ⟩♯)
              (dm : ⟨ (E ∷ A ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
              (ij : ⟨ (E ∷ A ∷ []) ⊨ injAt zero ⟩♯)
              (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ E .fst
                   → y .fst ∈ᵗ B .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The extraction machinery of the coding chapter reads the graph `E`{.Agda} as a function between the small types that present `A`{.Agda} and `B`{.Agda}. From it we use the function `small`{.Agda}, its injectivity `small-inj`{.Agda}, the two auxiliary data `at`{.Agda} and `fib`{.Agda}, and the submodule `E`{.Agda} that extracts values from the graph. The function `at`{.Agda} sends an index of `A`{.Agda} to a domain entry of the graph, and `fib`{.Agda} gives, for the value, an index of `B`{.Agda} that names it.
<!--zh-->
编码一章中的提取机制把图 `E`{.Agda} 读作呈现 `A`{.Agda} 与 `B`{.Agda} 的小类型之间的函数。我们用到它的函数 `small`{.Agda}、单射性 `small-inj`{.Agda}、两个辅助数据 `at`{.Agda} 与 `fib`{.Agda}，以及从图中提取取值的子模块 `E`{.Agda}。函数 `at`{.Agda} 把 `A`{.Agda} 的指标送到图的定义域条目，而 `fib`{.Agda} 为取值给出命名它的 `B`{.Agda} 的指标。
<!--ja-->
符号化の章の抽出の仕組みは、グラフ `E`{.Agda} を、`A`{.Agda} と `B`{.Agda} を提示する小さな型の間の関数として読む。その関数 `small`{.Agda}、単射性 `small-inj`{.Agda}、二つの補助データ `at`{.Agda} と `fib`{.Agda}、およびグラフから値を取り出す部分モジュール `E`{.Agda} を使う。関数 `at`{.Agda} は `A`{.Agda} の添字をグラフの定義域の項目へ送り、`fib`{.Agda} は値に対して、それを名指す `B`{.Agda} の添字を与える。
<!--/-->

```agda
  module Sm = Small E A B sv dm ij ran using ( at; fib; small; small-inj; module E )
```

<!--en-->
**Definition** (`f`{.Agda}) The entrywise function `f`{.Agda} sends an index of the presentation of `A`{.Agda} to an index of the presentation of `B`{.Agda}; it is the extracted function `small`{.Agda}. The definition is sealed together with its two laws, so that later arguments use `f`{.Agda} only through its graph and its injectivity.
<!--zh-->
**定义** (`f`{.Agda}) 逐项函数 `f`{.Agda} 把 `A`{.Agda} 的呈现的指标送到 `B`{.Agda} 的呈现的指标；它就是提取出的函数 `small`{.Agda}。该定义与它的两条定律一起封装，使后文只通过图和单射性来使用 `f`{.Agda}。
<!--ja-->
**定義** (`f`{.Agda}) 成分ごとの関数 `f`{.Agda} は、`A`{.Agda} の提示の添字を `B`{.Agda} の提示の添字へ送る。これは抽出された関数 `small`{.Agda} である。定義は二つの法則とともに封じられ、後の議論は `f`{.Agda} をそのグラフと単射性を通してだけ使う。
<!--/-->

```agda
  opaque
    f : ⟪ A .fst ⟫ → ⟪ B .fst ⟫
    f = Sm.small
```

<!--en-->
**Lemma** (`f-graph`{.Agda}) The graph `E`{.Agda} contains the ordered pair of every index `m`{.Agda} of `A`{.Agda}, read as a set, with the set named by `f m`{.Agda}. The extraction gives the edge to the extracted value, and `fib`{.Agda} identifies that value with the set named by `f m`{.Agda}.
<!--zh-->
**引理** (`f-graph`{.Agda}) 图 `E`{.Agda} 含有 `A`{.Agda} 的每个指标 `m`{.Agda} (读作集合) 与 `f m`{.Agda} 所命名的集合的有序对。提取给出通向所提取的取值的边，而 `fib`{.Agda} 把该取值等同于 `f m`{.Agda} 所命名的集合。
<!--ja-->
**補題** (`f-graph`{.Agda}) グラフ `E`{.Agda} は、`A`{.Agda} の各添字 `m`{.Agda} を集合として読んだものと、`f m`{.Agda} が名指す集合との順序対を含む。抽出が、取り出した値への辺を与え、`fib`{.Agda} がその値を `f m`{.Agda} が名指す集合と同一視する。
<!--/-->

```agda
    f-graph : (m : ⟪ A .fst ⟫)
            → pr (⟪ A .fst ⟫↪ m) (⟪ B .fst ⟫↪ (f m)) ∈ᵗ E .fst
```

<!--en-->
**Proof** Transport the edge `Sm.E.toFun-graph`{.Agda} from the extracted value to the set named by `f m`{.Agda}, along the equation that `fib`{.Agda} supplies.
<!--zh-->
**证明** 沿 `fib`{.Agda} 提供的等式，把边 `Sm.E.toFun-graph`{.Agda} 从提取出的取值搬运到 `f m`{.Agda} 所命名的集合。
<!--ja-->
**証明** `fib`{.Agda} が与える等式に沿って、辺 `Sm.E.toFun-graph`{.Agda} を、取り出した値から `f m`{.Agda} が名指す集合へ運ぶ。
<!--/-->

```agda
    f-graph m = subst (λ w → pr (⟪ A .fst ⟫↪ m) w ∈ᵗ E .fst)
      (sym (Sm.fib m .snd)) (Sm.E.toFun-graph (Sm.at m))
```

<!--en-->
**Lemma** (`f-inj`{.Agda}) The function `f`{.Agda} is injective. This is the injectivity `small-inj`{.Agda} of the extraction, which in turn comes from the injectivity clause `ij`{.Agda} of the coded injection.
<!--zh-->
**引理** (`f-inj`{.Agda}) 函数 `f`{.Agda} 是单射。这就是提取的单射性 `small-inj`{.Agda}，它又来自编码单射的单射性条款 `ij`{.Agda}。
<!--ja-->
**補題** (`f-inj`{.Agda}) 関数 `f`{.Agda} は単射である。これは抽出の単射性 `small-inj`{.Agda} であり、それは符号化された単射の単射性の条項 `ij`{.Agda} に由来する。
<!--/-->

```agda
    f-inj : (m n : ⟪ A .fst ⟫) → f m ≡ f n → m ≡ n
    f-inj = Sm.small-inj
```

<!--en-->
**Construction** (`vA`{.Agda} `vB`{.Agda})

- `vA`{.Agda} sends a sequence `g`{.Agda} of indices of `A`{.Agda} of length `n`{.Agda} to the environment of the sets of the hierarchy named by the indices `g i`{.Agda}.
- `vB`{.Agda} does the same for a sequence `h`{.Agda} of indices of `B`{.Agda}.
<!--zh-->
**构造** (`vA`{.Agda} `vB`{.Agda})

- `vA`{.Agda} 把长度为 `n`{.Agda} 的 `A`{.Agda} 的指标序列 `g`{.Agda} 送到由指标 `g i`{.Agda} 所命名的[层级]{.term-ref #hierarchy}的集合所成的环境。
- `vB`{.Agda} 对 `B`{.Agda} 的指标序列 `h`{.Agda} 做同样的事。
<!--ja-->
**構成** (`vA`{.Agda} `vB`{.Agda})

- `vA`{.Agda} は、長さ `n`{.Agda} の `A`{.Agda} の添字の列 `g`{.Agda} を、添字 `g i`{.Agda} が名指す階層の集合の環境に送る。
- `vB`{.Agda} は、`B`{.Agda} の添字の列 `h`{.Agda} について同じことを行う。
<!--/-->

```agda
  vA : {n : ℕ} → Ix A n → Fin n → V♯
  vA g i = ⟪ A .fst ⟫↪ (g i)

  vB : {n : ℕ} → Ix B n → Fin n → V♯
  vB h i = ⟪ B .fst ⟫↪ (h i)
```

<!--en-->
**Definition** (`fg`{.Agda}) Applying `f`{.Agda} to every entry of a sequence of indices `g`{.Agda} gives a sequence `fg g`{.Agda} of indices of `B`{.Agda} of the same length. Its environment `vB (fg g)`{.Agda} is the entrywise image of `vA g`{.Agda}.
<!--zh-->
**定义** (`fg`{.Agda}) 对指标序列 `g`{.Agda} 的每一项施加 `f`{.Agda}，得到长度相同的 `B`{.Agda} 的指标序列 `fg g`{.Agda}。它的环境 `vB (fg g)`{.Agda} 就是 `vA g`{.Agda} 的逐项的像。
<!--ja-->
**定義** (`fg`{.Agda}) 添字の列 `g`{.Agda} の各成分に `f`{.Agda} を適用すると、同じ長さの `B`{.Agda} の添字の列 `fg g`{.Agda} が得られる。その環境 `vB (fg g)`{.Agda} は `vA g`{.Agda} の成分ごとの像である。
<!--/-->

```agda
  fg : {n : ℕ} → Ix A n → Ix B n
  fg g i = f (g i)
```

<!--en-->
**Construction** (`isLA`{.Agda} `isLB`{.Agda}) Every entry of these environments is constructible, because it is a member of the constructible set `A`{.Agda} or `B`{.Agda}, and members of constructible sets are constructible. The proof combines the membership `member`{.Agda} of the named set with the certificate of the ambient set by `isL-trans`{.Agda}.

- `isLA`{.Agda} certifies the entry `vA g i`{.Agda}.
- `isLB`{.Agda} certifies the entry `vB h i`{.Agda}.
<!--zh-->
**构造** (`isLA`{.Agda} `isLB`{.Agda}) 这些环境的每一项都可构造，因为它是可构造集合 `A`{.Agda} 或 `B`{.Agda} 的元素，而可构造集合的元素是可构造的。证明用 `isL-trans`{.Agda} 把所命名集合的成员关系 `member`{.Agda} 与外围集合的证书结合起来。

- `isLA`{.Agda} 证明项 `vA g i`{.Agda} 可构造。
- `isLB`{.Agda} 证明项 `vB h i`{.Agda} 可构造。
<!--ja-->
**構成** (`isLA`{.Agda} `isLB`{.Agda}) これらの環境のどの成分も構成可能である。構成可能集合 `A`{.Agda} または `B`{.Agda} の要素であり、構成可能集合の要素は構成可能だからである。証明は、名指された集合の帰属 `member`{.Agda} と周囲の集合の証明書を `isL-trans`{.Agda} で結ぶ。

- `isLA`{.Agda} は成分 `vA g i`{.Agda} が構成可能であることを保証する。
- `isLB`{.Agda} は成分 `vB h i`{.Agda} が構成可能であることを保証する。
<!--/-->

```agda
  isLA : {n : ℕ} (g : Ix A n) (i : Fin n) → ⟨ isL (vA g i) ⟩
  isLA g i = isL-trans {x = A .fst} {y = vA g i} (member (A .fst) (g i)) (A .snd)

  isLB : {n : ℕ} (h : Ix B n) (i : Fin n) → ⟨ isL (vB h i) ⟩
  isLB h i = isL-trans {x = B .fst} {y = vB h i} (member (B .fst) (h i)) (B .snd)
```

<!--en-->
What does it mean, inside the model, that a set `y`{.Agda} is the entrywise image of a sequence `s`{.Agda}? At each position `i`{.Agda} there are entries `u`{.Agda} of `s`{.Agda} and `v`{.Agda} of `y`{.Agda}, and `E`{.Agda} sends `u`{.Agda} to `v`{.Agda}. The type `Ent y s i`{.Agda} records exactly this, as a sheaf existential, so that no choice of `u`{.Agda} or `v`{.Agda} is exposed.
<!--zh-->
在模型内部，说集合 `y`{.Agda} 是序列 `s`{.Agda} 的逐项的像，是什么意思？在每个位置 `i`{.Agda}，都有 `s`{.Agda} 的项 `u`{.Agda} 与 `y`{.Agda} 的项 `v`{.Agda}，并且 `E`{.Agda} 把 `u`{.Agda} 送到 `v`{.Agda}。类型 `Ent y s i`{.Agda} 恰好记录这一点，并以层化存在量化的形式出现，所以不暴露对 `u`{.Agda} 或 `v`{.Agda} 的任何选取。
<!--ja-->
モデルの内部で、集合 `y`{.Agda} が列 `s`{.Agda} の成分ごとの像であるとは、どういうことか。各位置 `i`{.Agda} に `s`{.Agda} の成分 `u`{.Agda} と `y`{.Agda} の成分 `v`{.Agda} があり、`E`{.Agda} が `u`{.Agda} を `v`{.Agda} に送る。型 `Ent y s i`{.Agda} はまさにこれを層化存在量化として記録するので、`u`{.Agda} や `v`{.Agda} の選択は現れない。
<!--/-->

<!--en-->
**Definition** (`Ent`{.Agda}) For sets `y`{.Agda} and `s`{.Agda} and a position `i`{.Agda}, `Ent y s i`{.Agda} says that merely there are constructible sets `u`{.Agda} and `v`{.Agda} such that the pair of `i`{.Agda} with `u`{.Agda} belongs to `s`{.Agda}, the pair of `i`{.Agda} with `v`{.Agda} belongs to `y`{.Agda}, and the pair of `u`{.Agda} with `v`{.Agda} belongs to the graph `E`{.Agda}.
<!--zh-->
**定义** (`Ent`{.Agda}) 对集合 `y`{.Agda}、`s`{.Agda} 与位置 `i`{.Agda}，`Ent y s i`{.Agda} 说，仅仅存在可构造集合 `u`{.Agda} 与 `v`{.Agda}，使得 `i`{.Agda} 与 `u`{.Agda} 的有序对属于 `s`{.Agda}，`i`{.Agda} 与 `v`{.Agda} 的有序对属于 `y`{.Agda}，并且 `u`{.Agda} 与 `v`{.Agda} 的有序对属于图 `E`{.Agda}。
<!--ja-->
**定義** (`Ent`{.Agda}) 集合 `y`{.Agda}、`s`{.Agda} と位置 `i`{.Agda} に対して、`Ent y s i`{.Agda} は、構成可能集合 `u`{.Agda} と `v`{.Agda} が単に存在し、`i`{.Agda} と `u`{.Agda} の順序対が `s`{.Agda} に、`i`{.Agda} と `v`{.Agda} の順序対が `y`{.Agda} に、`u`{.Agda} と `v`{.Agda} の順序対がグラフ `E`{.Agda} に属することを述べる。
<!--/-->

```agda
  Ent : (y s i : S) → Type (ℓ-suc ℓ)
  Ent y s i = ∥ Σ[ u ∶ S ] Σ[ v ∶ S ]
      ( pr (i .fst) (u .fst) ∈ᵗ s .fst
      × pr (i .fst) (v .fst) ∈ᵗ y .fst
      × pr (u .fst) (v .fst) ∈ᵗ E .fst ) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`Wit`{.Agda}) The type `Wit y s`{.Agda} is the reading, outside the model, of the statement that `y`{.Agda} is the entrywise image of `s`{.Agda}. Merely there is a set `n`{.Agda} such that `n`{.Agda} is the domain of the graph `s`{.Agda}, the set `y`{.Agda} is an environment over `B`{.Agda} with the same domain `n`{.Agda}, and every `i`{.Agda} in `n`{.Agda} satisfies `Ent y s i`{.Agda}. So `y`{.Agda} has the length of `s`{.Agda}, and its entries are the `E`{.Agda}-images of the entries of `s`{.Agda}. The first two clauses are the formulas `domAt`{.Agda} and `envOverAt`{.Agda} of the coding chapter, evaluated in the environment whose positions are listed in the code.
<!--zh-->
**定义** (`Wit`{.Agda}) 类型 `Wit y s`{.Agda} 是在模型之外对「`y`{.Agda} 是 `s`{.Agda} 的逐项的像」这一陈述的读法。仅仅存在集合 `n`{.Agda}，使得 `n`{.Agda} 是图 `s`{.Agda} 的定义域，集合 `y`{.Agda} 是以同一个 `n`{.Agda} 为定义域、取值于 `B`{.Agda} 的环境，并且 `n`{.Agda} 中的每个 `i`{.Agda} 都满足 `Ent y s i`{.Agda}。于是 `y`{.Agda} 的长度与 `s`{.Agda} 相同，其各项是 `s`{.Agda} 各项的 `E`{.Agda} 像。前两条条款是编码一章的公式 `domAt`{.Agda} 与 `envOverAt`{.Agda}，在代码中列出位置的环境里求值。
<!--ja-->
**定義** (`Wit`{.Agda}) 型 `Wit y s`{.Agda} は、「`y`{.Agda} は `s`{.Agda} の成分ごとの像である」という主張を、モデルの外側から読んだものである。集合 `n`{.Agda} が単に存在し、`n`{.Agda} はグラフ `s`{.Agda} の定義域であり、集合 `y`{.Agda} は同じ定義域 `n`{.Agda} をもち `B`{.Agda} に値をとる環境であり、`n`{.Agda} のすべての `i`{.Agda} が `Ent y s i`{.Agda} を満たす。したがって `y`{.Agda} は `s`{.Agda} と同じ長さをもち、その成分は `s`{.Agda} の成分の `E`{.Agda} による像である。最初の二つの条項は符号化の章の論理式 `domAt`{.Agda} と `envOverAt`{.Agda} であり、コードに位置を並べた環境で評価する。
<!--/-->

```agda
  Wit : (y s : S) → Type (ℓ-suc ℓ)
  Wit y s = ∥ Σ[ n ∶ S ]
      ( ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
      × ⟨ (B ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
      × ((i : S) → i .fst ∈ᵗ n .fst → Ent y s i) ) ∥♯[ ℓ ]
```

<!--en-->
To use `Wit`{.Agda} in a recursion we need a formula `fo`{.Agda} with two free variables, the image `y`{.Agda} and the sequence `s`{.Agda}, whose satisfaction is equivalent to `Wit y s`{.Agda}. The next declarations form an `opaque` block, so that after it the formula is used only through the two lemmas `fo-out`{.Agda} and `fo-in`{.Agda} that state this equivalence.

**Definition** (`entFo`{.Agda}) The entry formula has five variables, the position `i`{.Agda}, the target `b`{.Agda}, the domain `n`{.Agda}, the image `y`{.Agda} and the sequence `s`{.Agda}. It binds two existential quantifiers `u`{.Agda} and `v`{.Agda} and conjoins three applications: `appAt`{.Agda} of the graph `s`{.Agda} to `i`{.Agda} and `u`{.Agda}, `appAt`{.Agda} of the graph `y`{.Agda} to `i`{.Agda} and `v`{.Agda}, and `appC`{.Agda} of the constant graph `E`{.Agda} to `u`{.Agda} and `v`{.Agda}. This is `Ent`{.Agda} written as a formula.
<!--zh-->
要在递归中使用 `Wit`{.Agda}，我们需要一个带两个自由变元的公式 `fo`{.Agda}，变元是像 `y`{.Agda} 与序列 `s`{.Agda}，并且它的满足关系等价于 `Wit y s`{.Agda}。接下来的声明构成一个 `opaque` 块，因此在此之后，这个公式只通过陈述该等价的两条引理 `fo-out`{.Agda} 与 `fo-in`{.Agda} 来使用。

**定义** (`entFo`{.Agda}) 条目公式有五个变元：位置 `i`{.Agda}、目标 `b`{.Agda}、定义域 `n`{.Agda}、像 `y`{.Agda} 与序列 `s`{.Agda}。它约束两个存在量词 `u`{.Agda} 与 `v`{.Agda}，并合取三个应用：图 `s`{.Agda} 对 `i`{.Agda} 与 `u`{.Agda} 的 `appAt`{.Agda}，图 `y`{.Agda} 对 `i`{.Agda} 与 `v`{.Agda} 的 `appAt`{.Agda}，以及常元图 `E`{.Agda} 对 `u`{.Agda} 与 `v`{.Agda} 的 `appC`{.Agda}。这就是写成公式的 `Ent`{.Agda}。
<!--ja-->
`Wit`{.Agda} を再帰の中で使うには、像 `y`{.Agda} と列 `s`{.Agda} を自由変数にもち、その充足が `Wit y s`{.Agda} と同値になる論理式 `fo`{.Agda} が要る。次の宣言は `opaque` ブロックをなし、その後はこの論理式を、この同値を述べる二つの補題 `fo-out`{.Agda} と `fo-in`{.Agda} を通してだけ使う。

**定義** (`entFo`{.Agda}) 項目の論理式は五つの変数、すなわち位置 `i`{.Agda}、目標 `b`{.Agda}、定義域 `n`{.Agda}、像 `y`{.Agda}、列 `s`{.Agda} をもつ。二つの存在量化子 `u`{.Agda} と `v`{.Agda} を束縛し、三つの適用を連言でつなぐ。グラフ `s`{.Agda} の `i`{.Agda} と `u`{.Agda} への `appAt`{.Agda}、グラフ `y`{.Agda} の `i`{.Agda} と `v`{.Agda} への `appAt`{.Agda}、定数のグラフ `E`{.Agda} の `u`{.Agda} と `v`{.Agda} への `appC`{.Agda} である。これは論理式として書いた `Ent`{.Agda} である。
<!--/-->

```agda
  opaque
    private
      entFo : Formula S 5
      entFo = ∃̇ (∃̇ ( appAt i6 i2 i1 ∧̇ appAt i5 i2 i0 ∧̇ appC E i1 i0 ))
```

<!--en-->
**Definition** (`fo`{.Agda}) The graph formula first binds the domain `n`{.Agda} and requires it to be the domain of `s`{.Agda}. It then binds a variable `b`{.Agda}, required to equal the constant `B`{.Agda}, because `envOverAt`{.Agda} takes its target from a position of the environment and not from a constant. Finally it states that `y`{.Agda} is an environment over `b`{.Agda} with domain `n`{.Agda}, and that `entFo`{.Agda} holds at every position `i`{.Agda} in `n`{.Agda}, by the bounded quantifier `∀̇∈`{.Agda}.
<!--zh-->
**定义** (`fo`{.Agda}) 图公式首先约束定义域 `n`{.Agda}，并要求它是 `s`{.Agda} 的定义域。接着约束变元 `b`{.Agda}，要求它等于常元 `B`{.Agda}，因为 `envOverAt`{.Agda} 的目标取自环境的某个位置，而不是取自常元。最后断言：`y`{.Agda} 是以 `n`{.Agda} 为定义域、取值于 `b`{.Agda} 的环境，并且借助有界量词 `∀̇∈`{.Agda}，`entFo`{.Agda} 在 `n`{.Agda} 中的每个位置 `i`{.Agda} 成立。
<!--ja-->
**定義** (`fo`{.Agda}) グラフの論理式は、まず定義域 `n`{.Agda} を束縛し、それが `s`{.Agda} の定義域であることを要求する。次に変数 `b`{.Agda} を束縛して定数 `B`{.Agda} に等しいことを要求する。`envOverAt`{.Agda} は目標を定数からではなく環境の位置から取るためである。最後に、`y`{.Agda} が定義域 `n`{.Agda} をもち `b`{.Agda} に値をとる環境であること、および有界量化子 `∀̇∈`{.Agda} により `n`{.Agda} のすべての位置 `i`{.Agda} で `entFo`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
    fo : Formula S 2
    fo = ∃̇ ( domAt i2 i0
           ∧̇ ∃̇ ( (var i0 ≐ con B)
                ∧̇ envOverAt i2 i1 i0
                ∧̇ ∀̇∈ (var i1) entFo ) )
```

<!--en-->
**Lemma** (`entOut`{.Agda}) If the entry formula holds at `i`{.Agda}, then `Ent y s i`{.Agda} holds. The target variable `b`{.Agda} plays no role in the formula, so the lemma is stated for any `b`{.Agda}.
<!--zh-->
**引理** (`entOut`{.Agda}) 若条目公式在 `i`{.Agda} 处成立，则 `Ent y s i`{.Agda} 成立。目标变元 `b`{.Agda} 在公式中不起作用，所以这条引理对任意 `b`{.Agda} 陈述。
<!--ja-->
**補題** (`entOut`{.Agda}) 項目の論理式が `i`{.Agda} で成り立てば、`Ent y s i`{.Agda} が成り立つ。目標の変数 `b`{.Agda} は論理式の中で働かないので、補題は任意の `b`{.Agda} について述べる。
<!--/-->

```agda
    private
      entOut : (y s n b i : S) → ⟨ (i ∷ b ∷ n ∷ y ∷ s ∷ []) ⊨ entFo ⟩♯ → Ent y s i
```

<!--en-->
**Proof** The hypothesis is two nested sheaf existentials, and the goal `Ent y s i`{.Agda} is again a sheaf existential. The function `bind♯`{.Agda} therefore opens them one after the other, with no nullness condition to check, and leaves the witnesses `u`{.Agda} and `v`{.Agda} together with the three conjuncts. We name by `γ`{.Agda} the environment extended by `v`{.Agda} and `u`{.Agda}, in which the conjuncts are evaluated.
<!--zh-->
**证明** 假设是两层嵌套的层化存在量化，而目标 `Ent y s i`{.Agda} 同样是层化存在量化。因此 `bind♯`{.Agda} 可以先后打开它们，无需检查零化条件，得到见证 `u`{.Agda} 与 `v`{.Agda} 以及三个合取项。我们用 `γ`{.Agda} 记以 `v`{.Agda} 与 `u`{.Agda} 扩张后的环境，各合取项在其中求值。
<!--ja-->
**証明** 仮定は入れ子の二つの層化存在量化であり、ゴール `Ent y s i`{.Agda} もまた層化存在量化である。そこで `bind♯`{.Agda} が、零化条件を確かめることなく二つを順に開き、証人 `u`{.Agda} と `v`{.Agda} および三つの連言成分を残す。`v`{.Agda} と `u`{.Agda} で拡張した環境を `γ`{.Agda} と名付け、連言成分はその中で評価する。
<!--/-->

```agda
      entOut y s n b i h = bind♯ h (λ { (u , hv) →
        bind♯ hv (λ { (v , (h1 , (h2 , h3))) →
          let γ = v ∷ u ∷ i ∷ b ∷ n ∷ y ∷ s ∷ [] in
          ∣ u , v
```

<!--en-->
The adequacy theorems `appAt-adequate`{.Agda} and `appC-adequate`{.Agda} identify the satisfaction of an application formula with the membership of the corresponding pair in the graph. Transporting the three conjuncts along them gives the three memberships, and packaging them with `u`{.Agda} and `v`{.Agda} is exactly `Ent y s i`{.Agda}.
<!--zh-->
应用公式的充分性定理 `appAt-adequate`{.Agda} 与 `appC-adequate`{.Agda}，把应用公式的满足关系等同于相应有序对属于图。沿它们搬运三个合取项，就得到三条成员关系，把它们与 `u`{.Agda}、`v`{.Agda} 打包起来，恰好就是 `Ent y s i`{.Agda}。
<!--ja-->
適用の論理式についての妥当性定理 `appAt-adequate`{.Agda} と `appC-adequate`{.Agda} は、適用の論理式の充足を、対応する順序対のグラフへの帰属と同一視する。三つの連言成分をそれに沿って運ぶと三つの帰属が得られ、それらを `u`{.Agda}、`v`{.Agda} とまとめたものがちょうど `Ent y s i`{.Agda} である。
<!--/-->

```agda
          , ( subst ⟨_⟩♯ (appAt-adequate i6 i2 i1 γ) h1
            , subst ⟨_⟩♯ (appAt-adequate i5 i2 i0 γ) h2
            , subst ⟨_⟩♯ (appC-adequate E i1 i0 γ) h3 ) ∣♯ }) })
```

<!--en-->
**Lemma** (`entIn`{.Agda}) Conversely, `Ent y s i`{.Agda} gives the entry formula at the target `B`{.Agda}.
<!--zh-->
**引理** (`entIn`{.Agda}) 反过来，`Ent y s i`{.Agda} 给出目标 `B`{.Agda} 处的条目公式。
<!--ja-->
**補題** (`entIn`{.Agda}) 逆に、`Ent y s i`{.Agda} から目標 `B`{.Agda} での項目の論理式が従う。
<!--/-->

```agda
      entIn : (y s n i : S) → Ent y s i → ⟨ (i ∷ B ∷ n ∷ y ∷ s ∷ []) ⊨ entFo ⟩♯
```

<!--en-->
**Proof** The function `map♯`{.Agda} opens the sheaf existential of `Ent y s i`{.Agda} into the sheaf existential of the formula, and the same extended environment `γ`{.Agda} is formed from the witnesses.
<!--zh-->
**证明** 函数 `map♯`{.Agda} 把 `Ent y s i`{.Agda} 的层化存在量化打开到公式的层化存在量化中，并由见证形成同一个扩张环境 `γ`{.Agda}。
<!--ja-->
**証明** 関数 `map♯`{.Agda} は、`Ent y s i`{.Agda} の層化存在量化を論理式の層化存在量化へ開き、証人から同じ拡張した環境 `γ`{.Agda} をつくる。
<!--/-->

```agda
      entIn y s n i = map♯ (λ { (u , v , (h1 , h2 , h3)) →
        let γ = v ∷ u ∷ i ∷ B ∷ n ∷ y ∷ s ∷ [] in
```

<!--en-->
The outer existential is witnessed by `u`{.Agda}, and the inner one by `v`{.Agda}. The three memberships are turned back into satisfaction of the application formulas by the adequacy theorems, read in the opposite direction.
<!--zh-->
外层存在量化的见证是 `u`{.Agda}，内层的是 `v`{.Agda}。三条成员关系由充分性定理反向读出，变回应用公式的满足关系。
<!--ja-->
外側の存在量化の証人は `u`{.Agda}、内側の証人は `v`{.Agda} である。三つの帰属は、妥当性定理を逆向きに読むことで、適用の論理式の充足に戻される。
<!--/-->

```agda
        u , ∣ v , ( subst ⟨_⟩♯ (sym (appAt-adequate i6 i2 i1 γ)) h1
                  , subst ⟨_⟩♯ (sym (appAt-adequate i5 i2 i0 γ)) h2
                  , subst ⟨_⟩♯ (sym (appC-adequate E i1 i0 γ)) h3 ) ∣♯ })
```

<!--en-->
**Lemma** (`bodyOut`{.Agda}) Suppose that `n`{.Agda} is the domain of `s`{.Agda} and that the auxiliary set `b`{.Agda} has the same underlying set as `B`{.Agda}. Suppose also that `y`{.Agda} is an environment over `b`{.Agda} with domain `n`{.Agda} and that `entFo`{.Agda} holds at every position of `n`{.Agda}. Then `Wit y s`{.Agda} holds.
<!--zh-->
**引理** (`bodyOut`{.Agda}) 设 `n`{.Agda} 是 `s`{.Agda} 的定义域，且辅助集合 `b`{.Agda} 与 `B`{.Agda} 有相同的底层集合。又设 `y`{.Agda} 是以 `n`{.Agda} 为定义域、取值于 `b`{.Agda} 的环境，并且 `entFo`{.Agda} 在 `n`{.Agda} 的每个位置成立。则 `Wit y s`{.Agda} 成立。
<!--ja-->
**補題** (`bodyOut`{.Agda}) `n`{.Agda} が `s`{.Agda} の定義域であり、補助の集合 `b`{.Agda} の基礎となる集合が `B`{.Agda} のものと等しいとする。さらに `y`{.Agda} が定義域 `n`{.Agda} をもち `b`{.Agda} に値をとる環境であり、`entFo`{.Agda} が `n`{.Agda} のすべての位置で成り立つとする。このとき `Wit y s`{.Agda} が成り立つ。
<!--/-->

```agda
      bodyOut : (y s n b : S)
              → ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
              → b .fst ≡ B .fst
```

<!--en-->
The remaining two hypotheses are the environment condition over `b`{.Agda} and the bounded universal clause, and the conclusion is the type `Wit y s`{.Agda}.
<!--zh-->
其余两个假设是关于 `b`{.Agda} 的环境条件和有界全称条款，结论是类型 `Wit y s`{.Agda}。
<!--ja-->
残る二つの仮定は、`b`{.Agda} 上の環境の条件と有界全称の条項であり、結論は型 `Wit y s`{.Agda} である。
<!--/-->

```agda
              → ⟨ (b ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
              → ⟨ (b ∷ n ∷ y ∷ s ∷ []) ⊨ ∀̇∈ (var i1) entFo ⟩♯
              → Wit y s
```

<!--en-->
**Proof** The domain `n`{.Agda} and its condition `hd`{.Agda} are kept as they are. The environment condition is moved from `b`{.Agda} to `B`{.Agda} by `envOverAt-transport`{.Agda}, using the equation `eb`{.Agda} between the two underlying sets and reflexivity for the other two positions. Each position of the bounded clause is converted by `entOut`{.Agda}. The three components are then packaged under the sheaf existential.
<!--zh-->
**证明** 定义域 `n`{.Agda} 及其条件 `hd`{.Agda} 保持不变。环境条件由 `envOverAt-transport`{.Agda} 从 `b`{.Agda} 搬到 `B`{.Agda}，用到两个底层集合之间的等式 `eb`{.Agda}，另两个位置则用自反性。有界条款的每个位置由 `entOut`{.Agda} 转换。随后把三个分量装入层化存在量化。
<!--ja-->
**証明** 定義域 `n`{.Agda} とその条件 `hd`{.Agda} はそのまま用いる。環境の条件は `envOverAt-transport`{.Agda} によって `b`{.Agda} から `B`{.Agda} へ移す。そのとき二つの基礎となる集合の間の等式 `eb`{.Agda} を使い、他の二つの位置には反射律を使う。有界の条項の各位置は `entOut`{.Agda} で変換する。三つの成分を層化存在量化の下にまとめる。
<!--/-->

```agda
      bodyOut y s n b hd eb he hS =
        ∣ n , ( hd
              , envOverAt-transport (b ∷ n ∷ y ∷ s ∷ []) (B ∷ n ∷ y ∷ s ∷ [])
                  i2 i1 i0 i2 i1 i0 refl refl eb he
              , λ i i∈n → entOut y s n b i (hS i i∈n) ) ∣♯
```

<!--en-->
**Lemma** (`fo-out`{.Agda}) If `y`{.Agda} and `s`{.Agda} satisfy the graph formula `fo`{.Agda}, then `Wit y s`{.Agda} holds.
<!--zh-->
**引理** (`fo-out`{.Agda}) 若 `y`{.Agda} 与 `s`{.Agda} 满足图公式 `fo`{.Agda}，则 `Wit y s`{.Agda} 成立。
<!--ja-->
**補題** (`fo-out`{.Agda}) `y`{.Agda} と `s`{.Agda} がグラフの論理式 `fo`{.Agda} を満たすなら、`Wit y s`{.Agda} が成り立つ。
<!--/-->

```agda
    fo-out : (y s : S) → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯ → Wit y s
```

<!--en-->
**Proof** The hypothesis is again a nested sheaf existential. We open the witness `n`{.Agda} with its two clauses, then the witness `b`{.Agda} with its three clauses, and hand the data to `bodyOut`{.Agda}. The goal `Wit y s`{.Agda} is a sheaf existential, so `bind♯`{.Agda} suffices.
<!--zh-->
**证明** 假设同样是嵌套的层化存在量化。先打开见证 `n`{.Agda} 及其两个条款，再打开见证 `b`{.Agda} 及其三个条款，把这些数据交给 `bodyOut`{.Agda}。目标 `Wit y s`{.Agda} 是层化存在量化，所以 `bind♯`{.Agda} 就够了。
<!--ja-->
**証明** 仮定はやはり入れ子の層化存在量化である。証人 `n`{.Agda} とその二つの条項、次に証人 `b`{.Agda} とその三つの条項を開き、そのデータを `bodyOut`{.Agda} に渡す。ゴール `Wit y s`{.Agda} は層化存在量化なので、`bind♯`{.Agda} で足りる。
<!--/-->

```agda
    fo-out y s h = bind♯ h (λ { (n , (hd , hb)) →
      bind♯ hb (λ { (b , (eb , (he , hS))) → bodyOut y s n b hd eb he hS }) })
```

<!--en-->
**Lemma** (`fo-in`{.Agda}) Conversely, `Wit y s`{.Agda} gives the satisfaction of the graph formula `fo`{.Agda}.
<!--zh-->
**引理** (`fo-in`{.Agda}) 反过来，`Wit y s`{.Agda} 给出图公式 `fo`{.Agda} 的满足关系。
<!--ja-->
**補題** (`fo-in`{.Agda}) 逆に、`Wit y s`{.Agda} からグラフの論理式 `fo`{.Agda} の充足が従う。
<!--/-->

```agda
    fo-in : (y s : S) → Wit y s → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯
```

<!--en-->
**Proof** The satisfaction of `fo`{.Agda} is a truth value of the same level, so `recΩ`{.Agda} opens the witness of `Wit y s`{.Agda}. The witness `n`{.Agda} is kept. For the inner existential we offer the constant `B`{.Agda} itself, whose equation to the variable `b`{.Agda} is reflexivity, and `entIn`{.Agda} converts every position of the bounded clause.
<!--zh-->
**证明** `fo`{.Agda} 的满足关系是同一等级的真值，所以 `recΩ`{.Agda} 打开 `Wit y s`{.Agda} 的见证。见证 `n`{.Agda} 保持不变。对内层存在量化，我们给出常元 `B`{.Agda} 本身，它与变元 `b`{.Agda} 的等式就是自反性，而 `entIn`{.Agda} 转换有界条款的每个位置。
<!--ja-->
**証明** `fo`{.Agda} の充足は同じレベルの真理値なので、`recΩ`{.Agda} が `Wit y s`{.Agda} の証人を開く。証人 `n`{.Agda} はそのまま使う。内側の存在量化には定数 `B`{.Agda} そのものを与える。変数 `b`{.Agda} との等式は反射律であり、有界の条項の各位置は `entIn`{.Agda} で変換する。
<!--/-->

```agda
    fo-in y s = recΩ ((y ∷ s ∷ []) ⊨ fo)
      (λ { (n , (hd , he , hS)) →
        ∣ n , ( hd , ∣ B , ( refl , he , λ i i∈n → entIn y s n i (hS i i∈n) ) ∣♯ ) ∣♯ })
```

<!--en-->
The lemmas `fo-out`{.Agda} and `fo-in`{.Agda} say that the formula `fo`{.Agda} is adequate for `Wit`{.Agda}. A recursion needs more: every sequence of the domain must have exactly one image satisfying the formula. Every member of `seqL A`{.Agda} is, merely, the graph of an environment `g`{.Agda} of some length `N`{.Agda} over `A`{.Agda}, so we fix such a length, such an environment and a set `s`{.Agda} equal to its graph. In the module `AtSeq`{.Agda} we build the image of `s`{.Agda} and show that it is the only set satisfying `Wit`{.Agda}.
<!--zh-->
引理 `fo-out`{.Agda} 与 `fo-in`{.Agda} 说明公式 `fo`{.Agda} 对 `Wit`{.Agda} 是充分的。递归还要求更多：定义域中的每个序列都恰有一个满足该公式的像。`seqL A`{.Agda} 的每个元素仅仅是某个长度 `N`{.Agda} 的、取值于 `A`{.Agda} 的环境 `g`{.Agda} 的图，所以我们固定这样的长度、这样的环境，以及与其图相等的集合 `s`{.Agda}。在模块 `AtSeq`{.Agda} 中，我们构造 `s`{.Agda} 的像，并证明它是唯一满足 `Wit`{.Agda} 的集合。
<!--ja-->
補題 `fo-out`{.Agda} と `fo-in`{.Agda} は、論理式 `fo`{.Agda} が `Wit`{.Agda} に対して妥当であることを述べる。再帰にはそれ以上が要る。定義域のすべての列に、この論理式を満たす像がちょうど一つなければならない。`seqL A`{.Agda} のどの要素も、単に、ある長さ `N`{.Agda} の `A`{.Agda} に値をとる環境 `g`{.Agda} のグラフであるので、そのような長さと環境、およびそのグラフに等しい集合 `s`{.Agda} を固定する。モジュール `AtSeq`{.Agda} で `s`{.Agda} の像を構成し、それが `Wit`{.Agda} を満たすただ一つの集合であることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtSeq (N : ℕ) (g : Ix A N) (s : S) (e : s .fst ≡ (envS A g) .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`y₀`{.Agda}) The candidate image is the graph of the entrywise image `fg g`{.Agda}, packaged as an element of `S`{.Agda}.
<!--zh-->
**定义** (`y₀`{.Agda}) 候选的像是逐项的像 `fg g`{.Agda} 的图，打包为 `S`{.Agda} 的元素。
<!--ja-->
**定義** (`y₀`{.Agda}) 像の候補は、成分ごとの像 `fg g`{.Agda} のグラフを `S`{.Agda} の要素として包んだものである。
<!--/-->

```agda
    y₀ : S
    y₀ = envS B (fg g)
```

<!--en-->
**Lemma** (`at`{.Agda}) In the graph of any environment `h`{.Agda}, every position `j`{.Agda} carries its own value: the pair of the numeral of `j`{.Agda} with `h j`{.Agda} belongs to `env h`{.Agda}. This is the exactness `lookup-spec`{.Agda} of lookup, read at the value itself, where the right-hand side is reflexivity.
<!--zh-->
**引理** (`at`{.Agda}) 在任意环境 `h`{.Agda} 的图中，每个位置 `j`{.Agda} 都带着它自己的取值：`j`{.Agda} 的数码与 `h j`{.Agda} 的有序对属于 `env h`{.Agda}。这是查值的精确性 `lookup-spec`{.Agda} 在该取值处的读法，其右端是自反性。
<!--ja-->
**補題** (`at`{.Agda}) 任意の環境 `h`{.Agda} のグラフでは、各位置 `j`{.Agda} が自分自身の値を運ぶ。`j`{.Agda} の数項と `h j`{.Agda} の順序対は `env h`{.Agda} に属する。これは参照の正確性 `lookup-spec`{.Agda} を値そのものについて読んだもので、右辺は反射律である。
<!--/-->

```agda
    private
      at : {k : ℕ} (h : Fin k → V♯) (j : Fin k)
         → pr (# (toℕ j)) (h j) ∈ᵗ env h
      at h j = subst ⟨_⟩♯ (sym (lookup-spec h j (h j))) refl
```

<!--en-->
**Lemma** (`wit`{.Agda}) The candidate is an image of `s`{.Agda}: it satisfies `Wit y₀ s`{.Agda}.
<!--zh-->
**引理** (`wit`{.Agda}) 候选是 `s`{.Agda} 的像：它满足 `Wit y₀ s`{.Agda}。
<!--ja-->
**補題** (`wit`{.Agda}) 候補は `s`{.Agda} の像である。すなわち `Wit y₀ s`{.Agda} を満たす。
<!--/-->

```agda
    wit : Wit y₀ s
```

<!--en-->
**Proof** The common domain is the numeral `nn N`{.Agda}. The three components of the witness are the local facts `hd`{.Agda}, `he`{.Agda} and `step`{.Agda}, proved below.
<!--zh-->
**证明** 公共定义域是数码 `nn N`{.Agda}。见证的三个分量是下面证明的局部事实 `hd`{.Agda}、`he`{.Agda} 与 `step`{.Agda}。
<!--ja-->
**証明** 共通の定義域は数項 `nn N`{.Agda} である。証人の三つの成分は、以下で証明する局所的な事実 `hd`{.Agda}、`he`{.Agda}、`step`{.Agda} である。
<!--/-->

```agda
    wit = ∣ nn N , ( hd , he , step ) ∣♯
      where
```

<!--en-->
The numeral `nn N`{.Agda} is the domain of `s`{.Agda}. By `domAt-fill`{.Agda} it suffices that `s`{.Agda} is the graph of the environment `vA g`{.Agda}, which has `N`{.Agda} entries, and this is the hypothesis `e`{.Agda}.
<!--zh-->
数码 `nn N`{.Agda} 是 `s`{.Agda} 的定义域。由 `domAt-fill`{.Agda}，只需 `s`{.Agda} 是有 `N`{.Agda} 项的环境 `vA g`{.Agda} 的图，而这正是假设 `e`{.Agda}。
<!--ja-->
数項 `nn N`{.Agda} は `s`{.Agda} の定義域である。`domAt-fill`{.Agda} により、`s`{.Agda} が `N`{.Agda} 個の成分をもつ環境 `vA g`{.Agda} のグラフであれば十分で、これが仮定 `e`{.Agda} である。
<!--/-->

```agda
      hd : ⟨ (nn N ∷ y₀ ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯
      hd = domAt-fill i2 i0 (nn N ∷ y₀ ∷ s ∷ []) N (vA g) (isLA g) e refl
```

<!--en-->
The set `y₀`{.Agda} is an environment over `B`{.Agda} of length `N`{.Agda}. The fact `envOver B (fg g)`{.Agda} is stated in the short environment of `B`{.Agda}, `nn N`{.Agda} and `y₀`{.Agda}, without `s`{.Agda}. The transport lemma `envOverAt-transport`{.Agda} moves it to the longer environment that also contains `s`{.Agda}, because the three positions it reads hold the same entries in both.
<!--zh-->
集合 `y₀`{.Agda} 是长度为 `N`{.Agda}、取值于 `B`{.Agda} 的环境。事实 `envOver B (fg g)`{.Agda} 是在由 `B`{.Agda}、`nn N`{.Agda} 与 `y₀`{.Agda} 组成、不含 `s`{.Agda} 的短环境里陈述的。搬运引理 `envOverAt-transport`{.Agda} 把它搬到还含 `s`{.Agda} 的较长环境，因为它所读取的三个位置在两个环境里是相同的项。
<!--ja-->
集合 `y₀`{.Agda} は `B`{.Agda} に値をとる長さ `N`{.Agda} の環境である。事実 `envOver B (fg g)`{.Agda} は、`B`{.Agda}、`nn N`{.Agda}、`y₀`{.Agda} からなり `s`{.Agda} を含まない短い環境で述べられている。移送補題 `envOverAt-transport`{.Agda} がそれを `s`{.Agda} も含む長い環境へ移す。読み取る三つの位置が、どちらの環境でも同じ成分を持つからである。
<!--/-->

```agda
      he : ⟨ (B ∷ nn N ∷ y₀ ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯
      he = envOverAt-transport (B ∷ nn N ∷ y₀ ∷ []) (B ∷ nn N ∷ y₀ ∷ s ∷ [])
             i2 i1 i0 i2 i1 i0 refl refl refl (envOver B (fg g))
```

<!--en-->
Every position `i`{.Agda} in the numeral `# N`{.Agda} satisfies `Ent y₀ s i`{.Agda}. Membership of `i`{.Agda} in `# N`{.Agda} gives, as a sheaf existential, a number `k < N`{.Agda} with `i ≡ # k`{.Agda}; this is `∈#-elim`{.Agda}. The goal `Ent`{.Agda} is a sheaf existential too, so `map♯`{.Agda} reduces the claim to one such `k`{.Agda}, the case `atIndex`{.Agda}.
<!--zh-->
数码 `# N`{.Agda} 中的每个位置 `i`{.Agda} 都满足 `Ent y₀ s i`{.Agda}。`i`{.Agda} 属于 `# N`{.Agda}，在层化存在量化的意义下给出一个 `k < N`{.Agda} 使 `i ≡ # k`{.Agda}，这就是 `∈#-elim`{.Agda}。目标 `Ent`{.Agda} 也是层化存在量化，所以 `map♯`{.Agda} 把断言化归为一个这样的 `k`{.Agda}，即情形 `atIndex`{.Agda}。
<!--ja-->
数項 `# N`{.Agda} のどの位置 `i`{.Agda} も `Ent y₀ s i`{.Agda} を満たす。`i`{.Agda} が `# N`{.Agda} に属することから、層化存在量化の意味で `i ≡ # k`{.Agda} となる `k < N`{.Agda} が得られる。これが `∈#-elim`{.Agda} である。ゴール `Ent`{.Agda} も層化存在量化なので、`map♯`{.Agda} が主張をそのような一つの `k`{.Agda} の場合 `atIndex`{.Agda} に帰着させる。
<!--/-->

```agda
      step : (i : S) → i .fst ∈ᵗ # N → Ent y₀ s i
      step i i∈N = map♯ atIndex (∈#-elim N (i .fst) i∈N)
        where
```

<!--en-->
For a number `k < N`{.Agda} with `i ≡ # k`{.Agda} the case has to produce the content of `Ent`{.Agda}: two constructible sets and the three memberships.
<!--zh-->
对满足 `i ≡ # k`{.Agda} 的数 `k < N`{.Agda}，这一情形必须给出 `Ent`{.Agda} 的内容：两个可构造集合与三条成员关系。
<!--ja-->
`i ≡ # k`{.Agda} をみたす数 `k < N`{.Agda} について、この場合は `Ent`{.Agda} の中身、すなわち二つの構成可能集合と三つの帰属を与えなければならない。
<!--/-->

```agda
        atIndex : Σ[ k ∶ ℕ ] ((k < N) × (i .fst ≡ # k))
                → Σ[ u ∶ S ] Σ[ v ∶ S ]
                    ( pr (i .fst) (u .fst) ∈ᵗ s .fst
                    × pr (i .fst) (v .fst) ∈ᵗ y₀ .fst
                    × pr (u .fst) (v .fst) ∈ᵗ E .fst )
```

<!--en-->
Write `j`{.Agda} for the position of `k`{.Agda}. The two sets are the entries `vA g j`{.Agda} of the source and `vB (fg g) j`{.Agda} of the image, made constructible by `isLA`{.Agda} and `isLB`{.Agda}.
<!--zh-->
记 `j`{.Agda} 为 `k`{.Agda} 所对应的位置。两个集合是源的项 `vA g j`{.Agda} 与像的项 `vB (fg g) j`{.Agda}，其可构造性由 `isLA`{.Agda} 与 `isLB`{.Agda} 给出。
<!--ja-->
`k`{.Agda} に対応する位置を `j`{.Agda} と書く。二つの集合は、元の成分 `vA g j`{.Agda} と像の成分 `vB (fg g) j`{.Agda} であり、構成可能性は `isLA`{.Agda} と `isLB`{.Agda} が与える。
<!--/-->

```agda
        atIndex (k , p , ei) =
            (vA g j , isLA g j) , (vB (fg g) j , isLB (fg g) j)
```

<!--en-->
The first membership is the lookup `at (vA g) j`{.Agda} in the graph of `vA g`{.Agda}, moved along the equation `qi`{.Agda} for the position and the equation `e`{.Agda} that identifies `s`{.Agda} with that graph. The second is `at (vB (fg g)) j`{.Agda} in the graph `y₀`{.Agda}, moved along `qi`{.Agda}. The third is the graph property `f-graph (g j)`{.Agda} of the injection.
<!--zh-->
第一条成员关系是图 `vA g`{.Agda} 中的查值 `at (vA g) j`{.Agda}，沿位置的等式 `qi`{.Agda} 与把 `s`{.Agda} 等同于该图的等式 `e`{.Agda} 搬运。第二条是图 `y₀`{.Agda} 中的 `at (vB (fg g)) j`{.Agda}，沿 `qi`{.Agda} 搬运。第三条是单射的图性质 `f-graph (g j)`{.Agda}。
<!--ja-->
最初の帰属は、`vA g`{.Agda} のグラフでの参照 `at (vA g) j`{.Agda} を、位置についての等式 `qi`{.Agda} と、`s`{.Agda} をそのグラフと同一視する等式 `e`{.Agda} に沿って運んだものである。二つ目は、グラフ `y₀`{.Agda} での `at (vB (fg g)) j`{.Agda} を `qi`{.Agda} に沿って運んだものである。三つ目は単射のグラフの性質 `f-graph (g j)`{.Agda} である。
<!--/-->

```agda
          , ( subst2 (λ a w → pr a (vA g j) ∈ᵗ w) (sym qi) (sym e) (at (vA g) j)
            , subst (λ a → pr a (vB (fg g) j) ∈ᵗ y₀ .fst) (sym qi) (at (vB (fg g)) j)
            , f-graph (g j) )
```

<!--en-->
The position `j`{.Agda} is the element of `Fin N`{.Agda} built from the number `k`{.Agda} and its bound `p`{.Agda} by `fromℕ'`{.Agda}.
<!--zh-->
位置 `j`{.Agda} 是由数 `k`{.Agda} 及其界 `p`{.Agda} 经 `fromℕ'`{.Agda} 构造的 `Fin N`{.Agda} 的元素。
<!--ja-->
位置 `j`{.Agda} は、数 `k`{.Agda} とその上界 `p`{.Agda} から `fromℕ'`{.Agda} で作った `Fin N`{.Agda} の要素である。
<!--/-->

```agda
          where
          j : Fin N
          j = fromℕ' N k p
```

<!--en-->
The equation `qi`{.Agda} says that `i`{.Agda} is the numeral of the number of `j`{.Agda}. It composes the given equation `i ≡ # k`{.Agda} with the round trip `toFromId'`{.Agda}, which returns `k`{.Agda} from `j`{.Agda}.
<!--zh-->
等式 `qi`{.Agda} 说 `i`{.Agda} 是 `j`{.Agda} 的数的数码。它把给定的等式 `i ≡ # k`{.Agda} 与往返律 `toFromId'`{.Agda} 复合，后者从 `j`{.Agda} 返回 `k`{.Agda}。
<!--ja-->
等式 `qi`{.Agda} は、`i`{.Agda} が `j`{.Agda} の数の数項であることを述べる。与えられた等式 `i ≡ # k`{.Agda} と、`j`{.Agda} から `k`{.Agda} を返す往復則 `toFromId'`{.Agda} を合成したものである。
<!--/-->

```agda
          qi : i .fst ≡ # (toℕ j)
          qi = ei ∙ cong #_ (sym (toFromId' N k p))
```

<!--en-->
**Lemma** (`only`{.Agda}) Every set satisfying `Wit`{.Agda} for `s`{.Agda} equals the candidate: if `Wit y s`{.Agda}, then `y`{.Agda} and `y₀`{.Agda} have the same underlying set.
<!--zh-->
**引理** (`only`{.Agda}) 每个对 `s`{.Agda} 满足 `Wit`{.Agda} 的集合都等于候选：若 `Wit y s`{.Agda}，则 `y`{.Agda} 与 `y₀`{.Agda} 有相同的底层集合。
<!--ja-->
**補題** (`only`{.Agda}) `s`{.Agda} について `Wit`{.Agda} を満たす集合はすべて候補に等しい。`Wit y s`{.Agda} なら、`y`{.Agda} と `y₀`{.Agda} の基礎となる集合は等しい。
<!--/-->

```agda
    only : (y : S) → Wit y s → y .fst ≡ y₀ .fst
```

<!--en-->
**Proof** The goal is an equation in the hierarchy, a null proposition, so `recPath`{.Agda} opens the sheaf existential of `Wit y s`{.Agda} and passes the opened data to the equation `final`{.Agda}.
<!--zh-->
**证明** 目标是[层级]{.term-ref #hierarchy}中的等式，即零化命题，所以 `recPath`{.Agda} 打开 `Wit y s`{.Agda} 的层化存在量化，并把打开得到的数据交给等式 `final`{.Agda}。
<!--ja-->
**証明** ゴールは階層の等式、すなわち零化命題なので、`recPath`{.Agda} が `Wit y s`{.Agda} の層化存在量化を開き、開いたデータを等式 `final`{.Agda} に渡す。
<!--/-->

```agda
    only y = recPath _ _ (λ { (n , (hd , he , hS)) → Only.final n hd he hS })
      where
```

<!--en-->
The opened data are collected in a local module `Only`{.Agda}: the domain `n`{.Agda}, its condition `hd`{.Agda}, the environment condition `he`{.Agda} and the bounded clause `hS`{.Agda}.
<!--zh-->
打开得到的数据收在局部模块 `Only`{.Agda} 中：定义域 `n`{.Agda}、它的条件 `hd`{.Agda}、环境条件 `he`{.Agda} 与有界条款 `hS`{.Agda}。
<!--ja-->
開いたデータは局所モジュール `Only`{.Agda} にまとめる。定義域 `n`{.Agda}、その条件 `hd`{.Agda}、環境の条件 `he`{.Agda}、有界の条項 `hS`{.Agda} である。
<!--/-->

```agda
      module Only (n : S)
                  (hd : ⟨ (n ∷ y ∷ s ∷ []) ⊨ domAt i2 i0 ⟩♯)
                  (he : ⟨ (B ∷ n ∷ y ∷ s ∷ []) ⊨ envOverAt i2 i1 i0 ⟩♯)
                  (hS : (i : S) → i .fst ∈ᵗ n .fst → Ent y s i) where
```

<!--en-->
First, the unknown domain `n`{.Agda} is the numeral `# N`{.Agda}. This is `domAt-numeral`{.Agda} applied to the condition `hd`{.Agda}, since `s`{.Agda} is the graph of an environment with `N`{.Agda} entries.
<!--zh-->
首先，未知的定义域 `n`{.Agda} 是数码 `# N`{.Agda}。这是把 `domAt-numeral`{.Agda} 用于条件 `hd`{.Agda}，因为 `s`{.Agda} 是有 `N`{.Agda} 项的环境的图。
<!--ja-->
まず、未知の定義域 `n`{.Agda} は数項 `# N`{.Agda} である。これは条件 `hd`{.Agda} に `domAt-numeral`{.Agda} を適用したものである。`s`{.Agda} が `N`{.Agda} 個の成分をもつ環境のグラフだからである。
<!--/-->

```agda
        qn : n .fst ≡ # N
        qn = domAt-numeral i2 i0 (n ∷ y ∷ s ∷ []) N (vA g) (isLA g) e hd
```

<!--en-->
Second, the environment condition `he`{.Agda} and the length `N`{.Agda} recover an environment `gR`{.Agda} of indices of `B`{.Agda}, by the module `Recover`{.Agda} of the environment sets. The recovery eliminates truncated data, so `gR`{.Agda} is sealed together with its characteristic equation.
<!--zh-->
其次，环境条件 `he`{.Agda} 与长度 `N`{.Agda} 通过环境集一章的模块 `Recover`{.Agda}，恢复出 `B`{.Agda} 的指标环境 `gR`{.Agda}。恢复过程要消去被截断的数据，所以 `gR`{.Agda} 与它的特征等式一起封装。
<!--ja-->
次に、環境の条件 `he`{.Agda} と長さ `N`{.Agda} から、環境集合の章のモジュール `Recover`{.Agda} によって、`B`{.Agda} の添字の環境 `gR`{.Agda} を復元する。復元は切り詰められたデータを除去するので、`gR`{.Agda} はその特徴づけの等式とともに封じる。
<!--/-->

```agda
        opaque
          gR : Ix B N
          gR = Recover.g B N (B ∷ n ∷ y ∷ s ∷ []) i2 i1 i0 qn refl he
```

<!--en-->
The recovery also proves that `y`{.Agda} is the graph of `gR`{.Agda}. This replaces the arbitrary presentation of `y`{.Agda} by one of known length, so that the comparison with `y₀`{.Agda} can be done position by position.
<!--zh-->
恢复过程还证明 `y`{.Agda} 是 `gR`{.Agda} 的图。这样就把 `y`{.Agda} 的任意呈现换成长度已知的呈现，从而与 `y₀`{.Agda} 的比较可以逐位置进行。
<!--ja-->
復元は、`y`{.Agda} が `gR`{.Agda} のグラフであることも示す。これにより `y`{.Agda} の任意の提示が長さの分かった提示に置き換わり、`y₀`{.Agda} との比較を位置ごとに行える。
<!--/-->

```agda
          gR-eq : y .fst ≡ (envS B gR) .fst
          gR-eq = Recover.recovers B N (B ∷ n ∷ y ∷ s ∷ []) i2 i1 i0 qn refl he
```

<!--en-->
Third, the recovered environment agrees with `fg g`{.Agda} at each position `j`{.Agda}. The numeral of `j`{.Agda} belongs to `n`{.Agda}, so the bounded clause `hS`{.Agda} gives `Ent`{.Agda} at that position, and `recPath`{.Agda} opens it into the lemma `read`{.Agda}. The injectivity `↪-inj`{.Agda} of the presentation of `B`{.Agda} then turns the equality of the named sets into the equality of the indices.
<!--zh-->
第三，恢复出的环境在每个位置 `j`{.Agda} 与 `fg g`{.Agda} 一致。`j`{.Agda} 的数码属于 `n`{.Agda}，所以有界条款 `hS`{.Agda} 在该位置给出 `Ent`{.Agda}，`recPath`{.Agda} 把它打开到引理 `read`{.Agda}。再由 `B`{.Agda} 的呈现的单射性 `↪-inj`{.Agda}，把所命名集合的相等变成指标的相等。
<!--ja-->
三つ目に、復元した環境は各位置 `j`{.Agda} で `fg g`{.Agda} と一致する。`j`{.Agda} の数項は `n`{.Agda} に属すので、有界の条項 `hS`{.Agda} がその位置で `Ent`{.Agda} を与え、`recPath`{.Agda} がそれを補題 `read`{.Agda} へ開く。そして `B`{.Agda} の提示の単射性 `↪-inj`{.Agda} が、名指された集合の等式を添字の等式に変える。
<!--/-->

```agda
        pt : (j : Fin N) → gR j ≡ fg g j
        pt j = ↪-inj {v = B .fst} (recPath _ _ read (hS (nn (toℕ j)) j∈n))
          where
```

<!--en-->
The numeral of `j`{.Agda} belongs to `n`{.Agda} because it is below `N`{.Agda}: the number of `j`{.Agda} is below the bound by `toℕ<n`{.Agda}, the numerals increase by `#mono`{.Agda}, and `n`{.Agda} is `# N`{.Agda} by `qn`{.Agda}.
<!--zh-->
`j`{.Agda} 的数码属于 `n`{.Agda}，因为它小于 `N`{.Agda}：`j`{.Agda} 的数由 `toℕ<n`{.Agda} 小于界，数码由 `#mono`{.Agda} 保持次序，而由 `qn`{.Agda}，`n`{.Agda} 就是 `# N`{.Agda}。
<!--ja-->
`j`{.Agda} の数項が `n`{.Agda} に属すのは、それが `N`{.Agda} より小さいからである。`j`{.Agda} の数は `toℕ<n`{.Agda} により上界より小さく、数項は `#mono`{.Agda} により順序を保ち、`qn`{.Agda} により `n`{.Agda} は `# N`{.Agda} である。
<!--/-->

```agda
          j∈n : # (toℕ j) ∈ᵗ n .fst
          j∈n = subst (λ w → # (toℕ j) ∈ᵗ w) (sym qn) (#mono (toℕ j) N (toℕ<n j))
```

<!--en-->
The lemma `read`{.Agda} states what `Ent`{.Agda} provides at `j`{.Agda}: two constructible sets `u`{.Agda} and `v`{.Agda}, with the pair of the numeral of `j`{.Agda} and `u`{.Agda} in `s`{.Agda}, the pair of the numeral of `j`{.Agda} and `v`{.Agda} in `y`{.Agda}, and the pair of `u`{.Agda} and `v`{.Agda} in `E`{.Agda}. Its conclusion is that the entry of `gR`{.Agda} and the entry of `fg g`{.Agda} at `j`{.Agda} are equal.
<!--zh-->
引理 `read`{.Agda} 陈述 `Ent`{.Agda} 在 `j`{.Agda} 处所提供的东西：两个可构造集合 `u`{.Agda} 与 `v`{.Agda}，`j`{.Agda} 的数码与 `u`{.Agda} 的有序对在 `s`{.Agda} 中，`j`{.Agda} 的数码与 `v`{.Agda} 的有序对在 `y`{.Agda} 中，`u`{.Agda} 与 `v`{.Agda} 的有序对在 `E`{.Agda} 中。它的结论是 `gR`{.Agda} 与 `fg g`{.Agda} 在 `j`{.Agda} 处的项相等。
<!--ja-->
補題 `read`{.Agda} は、`Ent`{.Agda} が `j`{.Agda} で与えるものを述べる。二つの構成可能集合 `u`{.Agda} と `v`{.Agda} があり、`j`{.Agda} の数項と `u`{.Agda} の順序対が `s`{.Agda} に、`j`{.Agda} の数項と `v`{.Agda} の順序対が `y`{.Agda} に、`u`{.Agda} と `v`{.Agda} の順序対が `E`{.Agda} に属する。結論は、`gR`{.Agda} と `fg g`{.Agda} の `j`{.Agda} での成分が等しいことである。
<!--/-->

```agda
          read : Σ[ u ∶ S ] Σ[ v ∶ S ]
                   ( pr (# (toℕ j)) (u .fst) ∈ᵗ s .fst
                   × pr (# (toℕ j)) (v .fst) ∈ᵗ y .fst
                   × pr (u .fst) (v .fst) ∈ᵗ E .fst )
               → vB gR j ≡ vB (fg g) j
```

<!--en-->
The two entries are both equal to `v`{.Agda}, by the equations `qv`{.Agda} and `qv'`{.Agda} proved next, so the equality is `sym qv ∙ qv'`{.Agda}.
<!--zh-->
这两项都等于 `v`{.Agda}，依据接下来证明的等式 `qv`{.Agda} 与 `qv'`{.Agda}，所以所求等式是 `sym qv ∙ qv'`{.Agda}。
<!--ja-->
二つの成分はどちらも `v`{.Agda} に等しい。次に示す等式 `qv`{.Agda} と `qv'`{.Agda} によるので、求める等式は `sym qv ∙ qv'`{.Agda} である。
<!--/-->

```agda
          read (u , v , (hu , hv , hE)) = sym qv ∙ qv'
            where
```

<!--en-->
The set `u`{.Agda} is the entry of the source at `j`{.Agda}. The pair of the numeral of `j`{.Agda} and `u`{.Agda} lies in `s`{.Agda}, hence in the graph of `vA g`{.Agda}, and exactness of lookup identifies `u`{.Agda} with `vA g j`{.Agda}.
<!--zh-->
集合 `u`{.Agda} 是源在 `j`{.Agda} 处的项。`j`{.Agda} 的数码与 `u`{.Agda} 的有序对属于 `s`{.Agda}，因而属于 `vA g`{.Agda} 的图，查值的精确性把 `u`{.Agda} 等同于 `vA g j`{.Agda}。
<!--ja-->
集合 `u`{.Agda} は、元の `j`{.Agda} での成分である。`j`{.Agda} の数項と `u`{.Agda} の順序対は `s`{.Agda} に、したがって `vA g`{.Agda} のグラフに属し、参照の正確性が `u`{.Agda} を `vA g j`{.Agda} と同一視する。
<!--/-->

```agda
            qu : u .fst ≡ vA g j
            qu = subst ⟨_⟩♯ (lookup-spec (vA g) j (u .fst))
                   (subst (λ w → pr (# (toℕ j)) (u .fst) ∈ᵗ w) e hu)
```

<!--en-->
The set `v`{.Agda} is the entry of `y`{.Agda} at `j`{.Agda}. Since `y`{.Agda} is the graph of `gR`{.Agda}, lookup in that graph identifies `v`{.Agda} with `vB gR j`{.Agda}.
<!--zh-->
集合 `v`{.Agda} 是 `y`{.Agda} 在 `j`{.Agda} 处的项。由于 `y`{.Agda} 是 `gR`{.Agda} 的图，在该图中查值，把 `v`{.Agda} 等同于 `vB gR j`{.Agda}。
<!--ja-->
集合 `v`{.Agda} は `y`{.Agda} の `j`{.Agda} での成分である。`y`{.Agda} は `gR`{.Agda} のグラフなので、そのグラフでの参照が `v`{.Agda} を `vB gR j`{.Agda} と同一視する。
<!--/-->

```agda
            qv : v .fst ≡ vB gR j
            qv = subst ⟨_⟩♯ (lookup-spec (vB gR) j (v .fst))
                   (subst (λ w → pr (# (toℕ j)) (v .fst) ∈ᵗ w) gR-eq hv)
```

<!--en-->
The set `v`{.Agda} is also the entry `vB (fg g) j`{.Agda} of the candidate. The graph `E`{.Agda} contains the edge from `u`{.Agda} to `v`{.Agda}, and, since `u`{.Agda} is `vA g j`{.Agda} by `qu`{.Agda}, also the edge from `u`{.Agda} to `vB (fg g) j`{.Agda} given by `f-graph`{.Agda}. Single-valuedness of `E`{.Agda}, in the form `svAt-out`{.Agda}, makes the two targets equal.
<!--zh-->
集合 `v`{.Agda} 也是候选的项 `vB (fg g) j`{.Agda}。图 `E`{.Agda} 含有从 `u`{.Agda} 到 `v`{.Agda} 的边；由于 `qu`{.Agda} 说 `u`{.Agda} 就是 `vA g j`{.Agda}，它还含有 `f-graph`{.Agda} 给出的从 `u`{.Agda} 到 `vB (fg g) j`{.Agda} 的边。`E`{.Agda} 的单值性，即 `svAt-out`{.Agda} 的形式，使两个终点相等。
<!--ja-->
集合 `v`{.Agda} は候補の成分 `vB (fg g) j`{.Agda} でもある。グラフ `E`{.Agda} は `u`{.Agda} から `v`{.Agda} への辺を含み、`qu`{.Agda} により `u`{.Agda} は `vA g j`{.Agda} なので、`f-graph`{.Agda} が与える `u`{.Agda} から `vB (fg g) j`{.Agda} への辺も含む。`E`{.Agda} の一価性は `svAt-out`{.Agda} の形で、二つの終点を等しくする。
<!--/-->

```agda
            qv' : v .fst ≡ vB (fg g) j
            qv' = svAt-out zero (E ∷ A ∷ []) sv u v (vB (fg g) j , isLB (fg g) j) hE
                    (subst (λ w → pr w (vB (fg g) j) ∈ᵗ E .fst) (sym qu) (f-graph (g j)))
```

<!--en-->
Finally, the pointwise equation `pt`{.Agda} gives the equality of the two index functions by function extensionality. Applying the graph construction `envS B`{.Agda} along it and composing with the equation that `y`{.Agda} is the graph of `gR`{.Agda} gives `y`{.Agda} equal to `y₀`{.Agda}.
<!--zh-->
最后，逐点等式 `pt`{.Agda} 经函数外延性给出两个指标函数的相等。沿它应用图的构造 `envS B`{.Agda}，再与「`y`{.Agda} 是 `gR`{.Agda} 的图」的等式复合，得到 `y`{.Agda} 等于 `y₀`{.Agda}。
<!--ja-->
最後に、各点の等式 `pt`{.Agda} から、関数外延性により二つの添字関数の等式が得られる。それに沿ってグラフの構成 `envS B`{.Agda} を適用し、`y`{.Agda} が `gR`{.Agda} のグラフであるという等式と合成すると、`y`{.Agda} が `y₀`{.Agda} に等しいことが従う。
<!--/-->

```agda
        final : y .fst ≡ y₀ .fst
        final = gR-eq ∙ λ i → (envS B (funExt pt i)) .fst
```

</div>
</details>

<!--en-->
With the module `AtSeq`{.Agda} in place, we define the lifting on all members of `seqL A`{.Agda}. A member is known to be a graph of some environment only merely, so we first fix the type of such knowledge. A set `s`{.Agda} is a member when its underlying set belongs to `seqL A`{.Agda}.
<!--zh-->
有了模块 `AtSeq`{.Agda}，我们在 `seqL A`{.Agda} 的所有元素上定义这一提升。一个元素是某个环境的图，这一点仅仅被知道，所以我们先固定这种知识的类型。当集合 `s`{.Agda} 的底层集合属于 `seqL A`{.Agda} 时，它是成员。
<!--ja-->
モジュール `AtSeq`{.Agda} が整ったので、`seqL A`{.Agda} のすべての要素の上に持ち上げを定義する。要素がある環境のグラフであることは単に知られているだけなので、まずそのような知識の型を定める。集合 `s`{.Agda} の基礎となる集合が `seqL A`{.Agda} に属すとき、`s`{.Agda} は要素である。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem s = s .fst ∈ᵗ (seqL A) .fst
```

<!--en-->
**Definition** (`Rep`{.Agda}) A representation of `s`{.Agda} is a length `n`{.Agda}, an environment `g`{.Agda} of indices of `A`{.Agda} of that length, and the equation identifying `s`{.Agda} with the graph of `g`{.Agda}. It is kept under a sheaf existential, so no particular representation is chosen. This is the hypothesis that the module `AtSeq`{.Agda} takes.
<!--zh-->
**定义** (`Rep`{.Agda}) `s`{.Agda} 的表示是：一个长度 `n`{.Agda}、一个该长度的 `A`{.Agda} 的指标环境 `g`{.Agda}，以及把 `s`{.Agda} 等同于 `g`{.Agda} 的图的等式。它保存在层化存在量化之下，所以不选定任何特定的表示。这是模块 `AtSeq`{.Agda} 所取的假设。
<!--ja-->
**定義** (`Rep`{.Agda}) `s`{.Agda} の表現とは、長さ `n`{.Agda}、その長さの `A`{.Agda} の添字の環境 `g`{.Agda}、および `s`{.Agda} を `g`{.Agda} のグラフと同一視する等式である。これは層化存在量化の下に保たれるので、特定の表現は選ばれない。これがモジュール `AtSeq`{.Agda} の取る仮定である。
<!--/-->

```agda
  Rep : S → Type (ℓ-suc ℓ)
  Rep s = ∥ Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s .fst ≡ (envS A g) .fst) ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`rep`{.Agda}) Every member of `seqL A`{.Agda} has a representation.
<!--zh-->
**引理** (`rep`{.Agda}) `seqL A`{.Agda} 的每个元素都有表示。
<!--ja-->
**補題** (`rep`{.Agda}) `seqL A`{.Agda} のどの要素も表現をもつ。
<!--/-->

```agda
  rep : (s : S) → Mem s → Rep s
```

<!--en-->
**Proof** The reading `seqL-out`{.Agda} of membership in `seqL A`{.Agda} gives, as a sheaf existential, a length `n`{.Agda} and membership of `s`{.Agda} in the set of environments of that length. For this `n`{.Agda}, the reading `envSet-out`{.Agda} gives, again as a sheaf existential, the environment `g`{.Agda} and the equation. The functions `bind♯`{.Agda} and `map♯`{.Agda} combine the two stages inside the sheaf existential.
<!--zh-->
**证明** 对属于 `seqL A`{.Agda} 的成员关系，读法 `seqL-out`{.Agda} 在层化存在量化的意义下给出长度 `n`{.Agda}，以及 `s`{.Agda} 属于该长度的环境之集。对这个 `n`{.Agda}，读法 `envSet-out`{.Agda} 同样在层化存在量化的意义下给出环境 `g`{.Agda} 与等式。函数 `bind♯`{.Agda} 与 `map♯`{.Agda} 在层化存在量化内部把这两个阶段结合起来。
<!--ja-->
**証明** `seqL A`{.Agda} への帰属の読み `seqL-out`{.Agda} は、層化存在量化の意味で、長さ `n`{.Agda} と、`s`{.Agda} がその長さの環境の集合に属することを与える。この `n`{.Agda} に対して、読み `envSet-out`{.Agda} が、やはり層化存在量化の意味で、環境 `g`{.Agda} と等式を与える。関数 `bind♯`{.Agda} と `map♯`{.Agda} が、この二つの段階を層化存在量化の内部で結ぶ。
<!--/-->

```agda
  rep s m = bind♯ (seqL-out A s m) (λ t →
    map♯ (λ { (g , e) → t .fst , g , e }) (envSet-out A (t .fst) s (t .snd)))
```

<!--en-->
**Construction** (`R`{.Agda}) The recursion that defines the lifting has the domain `seqL A`{.Agda} and the graph `fo`{.Agda}. The record also requires functionality: at every member of the domain, the type of values satisfying the graph is contractible.
<!--zh-->
**构造** (`R`{.Agda}) 定义这一提升的递归以 `seqL A`{.Agda} 为定义域，以 `fo`{.Agda} 为图。这个记录还要求函数性：在定义域的每个元素处，满足图的值所成的类型是可缩的。
<!--ja-->
**構成** (`R`{.Agda}) 持ち上げを定義する再帰は、定義域 `seqL A`{.Agda} とグラフ `fo`{.Agda} をもつ。レコードは関数性も要求する。定義域のすべての要素で、グラフを満たす値の型は可縮でなければならない。
<!--/-->

```agda
  R : Recursion
  R = record
    { dom   = seqL A
    ; graph = fo
```

<!--en-->
We prove functionality by `mereFunct`{.Agda}: it suffices to exhibit a unique value as a sheaf existential, which is exactly the shape we have. By `rep`{.Agda} we obtain a representation `(n , g , e)`{.Agda}, and the value is the candidate image `AtSeq.y₀`{.Agda}.
<!--zh-->
我们用 `mereFunct`{.Agda} 证明函数性：只需以层化存在量化的形式给出唯一的取值，这正是我们手头的形状。由 `rep`{.Agda} 得到表示 `(n , g , e)`{.Agda}，取值就是候选的像 `AtSeq.y₀`{.Agda}。
<!--ja-->
関数性は `mereFunct`{.Agda} で示す。一意な値を層化存在量化として示せば十分で、これはまさに手元にある形である。`rep`{.Agda} から表現 `(n , g , e)`{.Agda} が得られ、値は像の候補 `AtSeq.y₀`{.Agda} である。
<!--/-->

```agda
    ; funct = λ s m → mereFunct fo s (map♯ (λ { (n , g , e) →
        AtSeq.y₀ n g s e
```

<!--en-->
The candidate satisfies the graph: `fo-in`{.Agda} applies to the witness `AtSeq.wit`{.Agda}.
<!--zh-->
候选满足该图：`fo-in`{.Agda} 作用于见证 `AtSeq.wit`{.Agda}。
<!--ja-->
候補はグラフを満たす。`fo-in`{.Agda} を証人 `AtSeq.wit`{.Agda} に適用すればよい。
<!--/-->

```agda
        , ( fo-in (AtSeq.y₀ n g s e) s (AtSeq.wit n g s e)
```

<!--en-->
Any other value `y'`{.Agda} satisfying the graph satisfies `Wit`{.Agda} by `fo-out`{.Agda}, hence has the underlying set of the candidate by `AtSeq.only`{.Agda}. The constructibility certificate is a proposition, so `Σ≡Prop`{.Agda} lifts this equality of underlying sets to an equality in `S`{.Agda}. The last line supplies the representation of `s`{.Agda}.
<!--zh-->
任何其他满足该图的取值 `y'`{.Agda}，由 `fo-out`{.Agda} 满足 `Wit`{.Agda}，因而由 `AtSeq.only`{.Agda} 与候选有相同的底层集合。可构造性的证书是命题，所以 `Σ≡Prop`{.Agda} 把这个底层集合的相等提升为 `S`{.Agda} 中的相等。最后一行提供 `s`{.Agda} 的表示。
<!--ja-->
グラフを満たす他の値 `y'`{.Agda} は、`fo-out`{.Agda} により `Wit`{.Agda} を満たし、したがって `AtSeq.only`{.Agda} により候補と同じ基礎となる集合をもつ。構成可能性の証明書は命題なので、`Σ≡Prop`{.Agda} が基礎となる集合のこの等式を `S`{.Agda} での等式に持ち上げる。最後の行が `s`{.Agda} の表現を与える。
<!--/-->

```agda
          , λ y' h → Σ≡Prop (λ v → (isL v) .snd) (AtSeq.only n g s e y' (fo-out y' s h)) ) })
        (rep s m)) }
```

<!--en-->
The recursion `R`{.Agda} provides its table of values, and from it the value function `val`{.Agda}, with the functionality `funct`{.Agda} and the uniqueness `val-uniq`{.Agda} of values.
<!--zh-->
递归 `R`{.Agda} 提供取值表，并由它给出取值函数 `val`{.Agda}，以及函数性 `funct`{.Agda} 与取值的唯一性 `val-uniq`{.Agda}。
<!--ja-->
再帰 `R`{.Agda} は値の表を与え、そこから値の関数 `val`{.Agda} と、関数性 `funct`{.Agda}、値の一意性 `val-uniq`{.Agda} が得られる。
<!--/-->

```agda
  module T = Of R using ( funct; val; val-uniq )
```

<!--en-->
**Definition** (`fn`{.Agda}) The lifting sends a member `s`{.Agda} of `seqL A`{.Agda} to the unique value `val s m`{.Agda} of the graph at `s`{.Agda}. Although its construction starts from a merely existing representation, uniqueness makes the value independent of the representation.
<!--zh-->
**定义** (`fn`{.Agda}) 提升把 `seqL A`{.Agda} 的元素 `s`{.Agda} 送到图在 `s`{.Agda} 处的唯一取值 `val s m`{.Agda}。它的构造虽然从仅仅存在的表示出发，唯一性却使取值与表示无关。
<!--ja-->
**定義** (`fn`{.Agda}) 持ち上げは、`seqL A`{.Agda} の要素 `s`{.Agda} を、`s`{.Agda} でのグラフの一意な値 `val s m`{.Agda} に送る。構成は単に存在する表現から始まるが、一意性により値は表現によらない。
<!--/-->

```agda
  fn : (s : S) → Mem s → S
  fn = T.val
```

<!--en-->
**Lemma** (`fn-code`{.Agda}) If `s`{.Agda} is presented by a length `n`{.Agda}, an environment `g`{.Agda} and an equation `e`{.Agda}, then `fn s m`{.Agda} is the candidate image `AtSeq.y₀ n g s e`{.Agda}.
<!--zh-->
**引理** (`fn-code`{.Agda}) 若 `s`{.Agda} 由长度 `n`{.Agda}、环境 `g`{.Agda} 与等式 `e`{.Agda} 呈现，则 `fn s m`{.Agda} 就是候选的像 `AtSeq.y₀ n g s e`{.Agda}。
<!--ja-->
**補題** (`fn-code`{.Agda}) `s`{.Agda} が長さ `n`{.Agda}、環境 `g`{.Agda}、等式 `e`{.Agda} で提示されているなら、`fn s m`{.Agda} は像の候補 `AtSeq.y₀ n g s e`{.Agda} である。
<!--/-->

```agda
  fn-code : (s : S) (m : Mem s) (n : ℕ) (g : Ix A n) (e : s .fst ≡ (envS A g) .fst)
          → fn s m ≡ AtSeq.y₀ n g s e
```

<!--en-->
**Proof** The candidate satisfies the graph by `fo-in`{.Agda} and `AtSeq.wit`{.Agda}, and the uniqueness `val-uniq`{.Agda} of values identifies it with `fn s m`{.Agda}. This equation lets later proofs work with any available representation of `s`{.Agda}.
<!--zh-->
**证明** 候选由 `fo-in`{.Agda} 与 `AtSeq.wit`{.Agda} 满足该图，取值的唯一性 `val-uniq`{.Agda} 把它与 `fn s m`{.Agda} 等同。有了这个等式，后文的证明可以使用 `s`{.Agda} 的任何现成的表示。
<!--ja-->
**証明** 候補は `fo-in`{.Agda} と `AtSeq.wit`{.Agda} によりグラフを満たし、値の一意性 `val-uniq`{.Agda} がそれを `fn s m`{.Agda} と同一視する。この等式により、以降の証明は `s`{.Agda} の利用できる任意の表現で議論できる。
<!--/-->

```agda
  fn-code s m n g e =
    T.val-uniq s m (AtSeq.y₀ n g s e) (fo-in (AtSeq.y₀ n g s e) s (AtSeq.wit n g s e))
```

<!--en-->
**Lemma** (`into`{.Agda}) The value `fn s m`{.Agda} is again a finite sequence, now over `B`{.Agda}: its underlying set belongs to `seqL B`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) 取值 `fn s m`{.Agda} 仍是有限序列，只是取值于 `B`{.Agda}：它的底层集合属于 `seqL B`{.Agda}。
<!--ja-->
**補題** (`into`{.Agda}) 値 `fn s m`{.Agda} は再び有限列、今度は `B`{.Agda} 上のものであり、その基礎となる集合は `seqL B`{.Agda} に属する。
<!--/-->

```agda
  into : (s : S) (m : Mem s) → (fn s m) .fst ∈ᵗ (seqL B) .fst
```

<!--en-->
**Proof** The goal is a truth value of the same level as the sheaf existential in `rep s m`{.Agda}, so `recΩ`{.Agda} opens the representation. By `fn-code`{.Agda} the value is the graph of the entrywise image `fg g`{.Agda}, and the sequence `envS B (fg g)`{.Agda} belongs to `seqL B`{.Agda} by `seqL-in`{.Agda} and `envSet-in`{.Agda}.
<!--zh-->
**证明** 目标是与 `rep s m`{.Agda} 中的层化存在量化同一等级的真值，所以 `recΩ`{.Agda} 打开该表示。由 `fn-code`{.Agda}，取值是逐项的像 `fg g`{.Agda} 的图，而序列 `envS B (fg g)`{.Agda} 由 `seqL-in`{.Agda} 与 `envSet-in`{.Agda} 属于 `seqL B`{.Agda}。
<!--ja-->
**証明** ゴールは `rep s m`{.Agda} の層化存在量化と同じレベルの真理値なので、`recΩ`{.Agda} がその表現を開く。`fn-code`{.Agda} により値は成分ごとの像 `fg g`{.Agda} のグラフであり、列 `envS B (fg g)`{.Agda} は `seqL-in`{.Agda} と `envSet-in`{.Agda} により `seqL B`{.Agda} に属する。
<!--/-->

```agda
  into s m = recΩ ((fn s m) .fst ∈ (seqL B) .fst)
    (λ { (n , g , e) → subst (λ w → w .fst ∈ᵗ (seqL B) .fst) (sym (fn-code s m n g e))
           (seqL-in B n (envS B (fg g)) (envSet-in B (fg g))) })
    (rep s m)
```

<!--en-->
**Construction** (`D`{.Agda}) The function, its codomain statement and the graph form a definable map from `seqL A`{.Agda} to `seqL B`{.Agda}. The record names the domain, the codomain, the function `fn`{.Agda}, the proof `into`{.Agda} that values land in the codomain, and the graph formula `fo`{.Agda}.
<!--zh-->
**构造** (`D`{.Agda}) 函数、关于值域的陈述与图一起，构成从 `seqL A`{.Agda} 到 `seqL B`{.Agda} 的可定义映射。该记录给出定义域、值域、函数 `fn`{.Agda}、取值落在值域中的证明 `into`{.Agda}，以及图公式 `fo`{.Agda}。
<!--ja-->
**構成** (`D`{.Agda}) 関数、終域についての主張、グラフが合わさって、`seqL A`{.Agda} から `seqL B`{.Agda} への定義可能な写像になる。レコードは定義域、終域、関数 `fn`{.Agda}、値が終域に入ることの証明 `into`{.Agda}、グラフの論理式 `fo`{.Agda} を与える。
<!--/-->

```agda
  D : DefinableMap
  D = record
    { dom = seqL A ; cod = seqL B ; fn = fn ; into = into ; graph = fo
```

<!--en-->
The two remaining fields connect the function to the formula. The field `defines`{.Agda} says that the chosen value satisfies the graph, which is the center of the contractible type given by `funct`{.Agda}. The field `only`{.Agda} says that every value satisfying the graph is the chosen one, which is the uniqueness `val-uniq`{.Agda} read backwards.
<!--zh-->
其余两个字段把函数与公式联系起来。字段 `defines`{.Agda} 说所选取值满足图，这是 `funct`{.Agda} 给出的可缩类型的中心。字段 `only`{.Agda} 说每个满足图的值就是所选的值，这是反向读出的唯一性 `val-uniq`{.Agda}。
<!--ja-->
残る二つのフィールドが、関数と論理式を結ぶ。フィールド `defines`{.Agda} は、選ばれた値がグラフを満たすことを述べ、これは `funct`{.Agda} が与える可縮な型の中心である。フィールド `only`{.Agda} は、グラフを満たすどの値も選ばれた値であることを述べ、これは逆向きに読んだ一意性 `val-uniq`{.Agda} である。
<!--/-->

```agda
    ; defines = λ s m → T.funct s m .fst .snd
    ; only    = λ s m y h → sym (T.val-uniq s m y h) }
```

<!--en-->
It remains to show that distinct sequences have distinct images. We compare canonical presentations first: if the images of two sequences `g`{.Agda} and `g'`{.Agda} are equal as sets, then the sequences are equal as sets.

**Lemma** (`same`{.Agda}) Let `g`{.Agda} and `g'`{.Agda} be environments of indices of `A`{.Agda} of lengths `n`{.Agda} and `n'`{.Agda}. If the graphs of `fg g`{.Agda} and `fg g'`{.Agda} are equal, then so are the graphs of `g`{.Agda} and `g'`{.Agda}.
<!--zh-->
接下来要证明不同的序列有不同的像。我们先比较典范呈现：若两个序列 `g`{.Agda} 与 `g'`{.Agda} 的像作为集合相等，则这两个序列作为集合相等。

**引理** (`same`{.Agda}) 设 `g`{.Agda} 与 `g'`{.Agda} 是 `A`{.Agda} 的指标环境，长度分别为 `n`{.Agda} 与 `n'`{.Agda}。若 `fg g`{.Agda} 与 `fg g'`{.Agda} 的图相等，则 `g`{.Agda} 与 `g'`{.Agda} 的图也相等。
<!--ja-->
残るのは、異なる列が異なる像をもつことの証明である。まず標準的な提示を比べる。二つの列 `g`{.Agda} と `g'`{.Agda} の像が集合として等しいなら、その二つの列も集合として等しい。

**補題** (`same`{.Agda}) `g`{.Agda} と `g'`{.Agda} を、長さがそれぞれ `n`{.Agda} と `n'`{.Agda} の `A`{.Agda} の添字の環境とする。`fg g`{.Agda} と `fg g'`{.Agda} のグラフが等しければ、`g`{.Agda} と `g'`{.Agda} のグラフも等しい。
<!--/-->

```agda
  private
    same : (n : ℕ) (g : Ix A n) (n' : ℕ) (g' : Ix A n')
         → (envS B (fg g)) .fst ≡ (envS B (fg g')) .fst
         → (envS A g) .fst ≡ (envS A g') .fst
```

<!--en-->
**Proof** The lengths need not agree in advance, so the first step is to align them. Equal graphs of environments of the lengths `n`{.Agda} and `n'`{.Agda} have equal lengths by `env-len`{.Agda}, and substitution along this equation reduces the claim to environments of a common length `n`{.Agda}, expressed by the family `P`{.Agda} below.
<!--zh-->
**证明** 两个长度事先并不一定相同，所以第一步是对齐它们。长度为 `n`{.Agda} 与 `n'`{.Agda} 的环境若图相等，则由 `env-len`{.Agda} 长度相等，沿此等式代入后，断言化归为公共长度 `n`{.Agda} 的环境，由下面的族 `P`{.Agda} 表达。
<!--ja-->
**証明** 二つの長さが前もって一致しているとは限らないので、最初の段階は長さをそろえることである。長さ `n`{.Agda} と `n'`{.Agda} の環境のグラフが等しければ、`env-len`{.Agda} により長さは等しい。この等式に沿って代入すると、主張は共通の長さ `n`{.Agda} の環境に帰着し、それを以下の族 `P`{.Agda} が表す。
<!--/-->

```agda
    same n g n' g' q =
      subst P (env-len (envS B (fg g)) (vB (fg g)) (vB (fg g')) (isLB (fg g)) (isLB (fg g')) refl q)
        base g' q
      where
```

<!--en-->
The family `P k`{.Agda} states the claim for environments `h`{.Agda} of length `k`{.Agda}, with the first environment `g`{.Agda} fixed: if the images of `g`{.Agda} and `h`{.Agda} have equal graphs, so do `g`{.Agda} and `h`{.Agda}.
<!--zh-->
族 `P k`{.Agda} 对长度为 `k`{.Agda} 的环境 `h`{.Agda} 陈述该断言，并固定第一个环境 `g`{.Agda}：若 `g`{.Agda} 与 `h`{.Agda} 的像的图相等，则 `g`{.Agda} 与 `h`{.Agda} 的图也相等。
<!--ja-->
族 `P k`{.Agda} は、長さ `k`{.Agda} の環境 `h`{.Agda} について主張を述べ、最初の環境 `g`{.Agda} は固定する。`g`{.Agda} と `h`{.Agda} の像のグラフが等しければ、`g`{.Agda} と `h`{.Agda} のグラフも等しい。
<!--/-->

```agda
      P : ℕ → Type (ℓ-suc ℓ)
      P k = (h : Ix A k) → (envS B (fg g)) .fst ≡ (envS B (fg h)) .fst
          → (envS A g) .fst ≡ (envS A h) .fst
```

<!--en-->
At the common length the argument is pointwise. By `env-pt`{.Agda}, equal graphs have equal entries at every position `j`{.Agda}; the injectivity `↪-inj`{.Agda} of the presentation of `B`{.Agda} turns this into the equality of the indices `f (g j)`{.Agda} and `f (h j)`{.Agda}, and `f-inj`{.Agda} recovers `g j ≡ h j`{.Agda}. Function extensionality then identifies the two environments, hence their graphs.
<!--zh-->
在公共长度上，论证是逐点的。由 `env-pt`{.Agda}，图相等的环境在每个位置 `j`{.Agda} 取值相同；`B`{.Agda} 的呈现的单射性 `↪-inj`{.Agda} 把它变成指标 `f (g j)`{.Agda} 与 `f (h j)`{.Agda} 的相等，再由 `f-inj`{.Agda} 恢复 `g j ≡ h j`{.Agda}。函数外延性随后等同这两个环境，从而等同它们的图。
<!--ja-->
共通の長さでは、議論は各点ごとになる。`env-pt`{.Agda} により、グラフの等しい環境は各位置 `j`{.Agda} で同じ値をもつ。`B`{.Agda} の提示の単射性 `↪-inj`{.Agda} がこれを添字 `f (g j)`{.Agda} と `f (h j)`{.Agda} の等式に変え、`f-inj`{.Agda} が `g j ≡ h j`{.Agda} を復元する。関数外延性により二つの環境が同一視され、したがってそのグラフも同一視される。
<!--/-->

```agda
      base : P n
      base h q' = λ i → (envS A (funExt (λ j →
        f-inj (g j) (h j) (↪-inj {v = B .fst} (env-pt (vB (fg g)) (vB (fg h)) q' j))) i)) .fst
```

<!--en-->
**Lemma** (`inj`{.Agda}) If the values of the lifting at two members `s`{.Agda} and `s'`{.Agda} of `seqL A`{.Agda} have the same underlying set, then `s`{.Agda} and `s'`{.Agda} have the same underlying set.
<!--zh-->
**引理** (`inj`{.Agda}) 若提升在 `seqL A`{.Agda} 的两个元素 `s`{.Agda} 与 `s'`{.Agda} 处的取值有相同的底层集合，则 `s`{.Agda} 与 `s'`{.Agda} 有相同的底层集合。
<!--ja-->
**補題** (`inj`{.Agda}) 持ち上げの `seqL A`{.Agda} の二つの要素 `s`{.Agda} と `s'`{.Agda} での値の基礎となる集合が等しければ、`s`{.Agda} と `s'`{.Agda} の基礎となる集合も等しい。
<!--/-->

```agda
  inj : (s : S) (m : Mem s) (s' : S) (m' : Mem s')
      → (fn s m) .fst ≡ (fn s' m') .fst → s .fst ≡ s' .fst
```

<!--en-->
**Proof** The representations of `s`{.Agda} and `s'`{.Agda} exist only merely. The goal is an equation of the hierarchy, a null proposition, so `recPath`{.Agda} opens both representations in turn and passes them to the helper `go`{.Agda}.
<!--zh-->
**证明** `s`{.Agda} 与 `s'`{.Agda} 的表示仅仅存在。目标是[层级]{.term-ref #hierarchy}中的等式，即零化命题，所以 `recPath`{.Agda} 依次打开两个表示，并交给辅助函数 `go`{.Agda}。
<!--ja-->
**証明** `s`{.Agda} と `s'`{.Agda} の表現は単に存在するだけである。ゴールは階層の等式、すなわち零化命題なので、`recPath`{.Agda} が二つの表現を順に開き、補助関数 `go`{.Agda} に渡す。
<!--/-->

```agda
  inj s m s' m' q = recPath _ _ (λ t → recPath _ _ (λ t' → go t t') (rep s' m')) (rep s m)
    where
```

<!--en-->
The helper `go`{.Agda} receives one representation of each of `s`{.Agda} and `s'`{.Agda}, and proves the equation between their underlying sets.
<!--zh-->
辅助函数 `go`{.Agda} 接收 `s`{.Agda} 与 `s'`{.Agda} 各一个表示，并证明它们底层集合之间的等式。
<!--ja-->
補助関数 `go`{.Agda} は、`s`{.Agda} と `s'`{.Agda} それぞれの表現を一つずつ受け取り、基礎となる集合の間の等式を証明する。
<!--/-->

```agda
    go : (t : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s .fst ≡ (envS A g) .fst))
         (t' : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix A n ] (s' .fst ≡ (envS A g) .fst))
       → s .fst ≡ s' .fst
```

<!--en-->
The equation chains three steps. The presentation `e`{.Agda} identifies `s`{.Agda} with the graph of `g`{.Agda}. Lemma `same`{.Agda} identifies that graph with the graph of `g'`{.Agda}, once we know the images agree.
<!--zh-->
这个等式由三步串联而成。呈现 `e`{.Agda} 把 `s`{.Agda} 等同于 `g`{.Agda} 的图。一旦知道两个像一致，引理 `same`{.Agda} 就把该图等同于 `g'`{.Agda} 的图。
<!--ja-->
この等式は三つの段階をつなぐ。提示 `e`{.Agda} が `s`{.Agda} を `g`{.Agda} のグラフと同一視する。二つの像が一致するとわかれば、補題 `same`{.Agda} がそのグラフを `g'`{.Agda} のグラフと同一視する。
<!--/-->

```agda
    go (n , g , e) (n' , g' , e') =
        e
      ∙ same n g n' g'
```

<!--en-->
The agreement of the images is the hypothesis `q`{.Agda}, with the two values replaced by their canonical forms through `fn-code`{.Agda} on each side. The last step is the presentation `e'`{.Agda} of `s'`{.Agda}, reversed.
<!--zh-->
两个像的一致就是假设 `q`{.Agda}，其中两侧的取值分别通过 `fn-code`{.Agda} 换成它们的典范形式。最后一步是 `s'`{.Agda} 的呈现 `e'`{.Agda} 的反向。
<!--ja-->
二つの像が一致することが仮定 `q`{.Agda} であり、その両側の値を `fn-code`{.Agda} で標準形に置き換える。最後の段階は、`s'`{.Agda} の提示 `e'`{.Agda} の逆である。
<!--/-->

```agda
          (sym (cong (λ p → p .fst) (fn-code s m n g e)) ∙ q ∙ cong (λ p → p .fst) (fn-code s' m' n' g' e'))
      ∙ sym e'
```

<!--en-->
**Definition** (`injL`{.Agda}) The definable map `D`{.Agda} together with its injectivity `inj`{.Agda} is a coded injection from `seqL A`{.Agda} to `seqL B`{.Agda}. The conclusion keeps only the mere existence of a suitable code.
<!--zh-->
**定义** (`injL`{.Agda}) 可定义映射 `D`{.Agda} 连同它的单射性 `inj`{.Agda}，是从 `seqL A`{.Agda} 到 `seqL B`{.Agda} 的编码单射。结论只保留合适编码的仅仅存在。
<!--ja-->
**定義** (`injL`{.Agda}) 定義可能な写像 `D`{.Agda} とその単射性 `inj`{.Agda} は、`seqL A`{.Agda} から `seqL B`{.Agda} への符号化された単射になる。結論が保つのは、適切な符号の単なる存在だけである。
<!--/-->

```agda
  injL : InjL (seqL A) (seqL B)
  injL = Inj.injL D inj
```

</div>
</details>

<!--en-->
**Theorem** (`seq-map`{.Agda}) A coded injection `E`{.Agda} from `A`{.Agda} to `B`{.Agda} lifts to a coded injection from the finite sequences over `A`{.Agda} to the finite sequences over `B`{.Agda}. The four components of `InjCode E A B`{.Agda} are exactly the arguments of `SeqMap`{.Agda}, and its conclusion `injL`{.Agda} is the result. The statement concerns finite sequences of arbitrary length, not infinite sequences.
<!--zh-->
**定理** (`seq-map`{.Agda}) 从 `A`{.Agda} 到 `B`{.Agda} 的编码单射 `E`{.Agda} 提升为从 `A`{.Agda} 上的有限序列到 `B`{.Agda} 上的有限序列的编码单射。`InjCode E A B`{.Agda} 的四个分量恰是 `SeqMap`{.Agda} 的参数，其结论 `injL`{.Agda} 就是结果。这条陈述涉及任意长度的有限序列，而不是无穷序列。
<!--ja-->
**定理** (`seq-map`{.Agda}) `A`{.Agda} から `B`{.Agda} への符号化された単射 `E`{.Agda} は、`A`{.Agda} 上の有限列から `B`{.Agda} 上の有限列への符号化された単射に持ち上がる。`InjCode E A B`{.Agda} の四つの成分はちょうど `SeqMap`{.Agda} の引数であり、その結論 `injL`{.Agda} が結果である。主張が扱うのは任意の長さの有限列であり、無限列ではない。
<!--/-->

```agda
seq-map : (A B E : S) → InjCode E A B → InjL (seqL A) (seqL B)
seq-map A B E (sv , dm , ij , ran) = SeqMap.injL A B E sv dm ij ran
```

<!--en-->
## Pinning a variable to a constant

A formula with a free variable speaks about every value of that variable. To speak about one given set `c`{.Agda}, we pin the first variable to `c`{.Agda}: the pinned formula binds a variable, requires it to equal the constant `c`{.Agda}, and then states the original formula.

**Definition** (`pinAt`{.Agda}) For a set `c`{.Agda} and a formula `φ`{.Agda} with one more variable than the context, `pinAt c φ`{.Agda} is the existential quantification of the variable that equals `c`{.Agda} and satisfies `φ`{.Agda}.
<!--zh-->
## 把变元固定为常元

带自由变元的公式谈论该变元的每个取值。要谈论某个给定的集合 `c`{.Agda}，我们把第一个变元固定为 `c`{.Agda}：固定后的公式约束一个变元，要求它等于常元 `c`{.Agda}，然后陈述原来的公式。

**定义** (`pinAt`{.Agda}) 对集合 `c`{.Agda} 和比语境多一个变元的公式 `φ`{.Agda}，`pinAt c φ`{.Agda} 是对「等于 `c`{.Agda} 且满足 `φ`{.Agda} 的变元」的存在量化。
<!--ja-->
## 変数を定数に固定する

自由変数をもつ論理式は、その変数のすべての値について語る。与えられた一つの集合 `c`{.Agda} について語るには、最初の変数を `c`{.Agda} に固定する。固定した論理式は変数を一つ束縛し、それが定数 `c`{.Agda} に等しいことを要求し、そのうえで元の論理式を述べる。

**定義** (`pinAt`{.Agda}) 集合 `c`{.Agda} と、文脈より変数が一つ多い論理式 `φ`{.Agda} に対して、`pinAt c φ`{.Agda} は、`c`{.Agda} に等しく `φ`{.Agda} を満たす変数についての存在量化である。
<!--/-->

```agda
pinAt : ∀ {n} → S → Formula S (suc n) → Formula S n
pinAt c φ = ∃̇ ((var zero ≐ con c) ∧̇ φ)
```

<!--en-->
**Lemma** (`pin-in`{.Agda}) If `φ`{.Agda} holds in the environment extended by `c`{.Agda}, then the pinned formula holds in the original environment.
<!--zh-->
**引理** (`pin-in`{.Agda}) 若 `φ`{.Agda} 在以 `c`{.Agda} 扩张的环境中成立，则固定后的公式在原环境中成立。
<!--ja-->
**補題** (`pin-in`{.Agda}) `φ`{.Agda} が `c`{.Agda} で拡張した環境で成り立てば、固定した論理式は元の環境で成り立つ。
<!--/-->

```agda
pin-in : ∀ {n} (c : S) (φ : Formula S (suc n)) (γ : Vec S n)
       → ⟨ (c ∷ γ) ⊨ φ ⟩♯ → ⟨ γ ⊨ pinAt c φ ⟩♯
```

<!--en-->
**Proof** The witness of the existential is `c`{.Agda} itself, the equation to the constant is reflexivity, and the hypothesis supplies the second component.
<!--zh-->
**证明** 存在量化的见证是 `c`{.Agda} 本身，与常元的等式是自反性，第二分量由假设提供。
<!--ja-->
**証明** 存在量化の証人は `c`{.Agda} 自身であり、定数との等式は反射律で、第二成分は仮定が与える。
<!--/-->

```agda
pin-in c φ γ h = ∣ c , (refl , h) ∣♯
```

<!--en-->
**Lemma** (`pin-out`{.Agda}) Conversely, if the pinned formula holds in an environment, then `φ`{.Agda} holds in the environment extended by `c`{.Agda}.
<!--zh-->
**引理** (`pin-out`{.Agda}) 反过来，若固定后的公式在某环境中成立，则 `φ`{.Agda} 在以 `c`{.Agda} 扩张的环境中成立。
<!--ja-->
**補題** (`pin-out`{.Agda}) 逆に、固定した論理式がある環境で成り立てば、`φ`{.Agda} は `c`{.Agda} で拡張した環境で成り立つ。
<!--/-->

```agda
pin-out : ∀ {n} (c : S) (φ : Formula S (suc n)) (γ : Vec S n)
        → ⟨ γ ⊨ pinAt c φ ⟩♯ → ⟨ (c ∷ γ) ⊨ φ ⟩♯
```

<!--en-->
**Proof** The hypothesis is an existential, and the goal is a truth value, so `recΩ`{.Agda} opens it into a set `z`{.Agda}, an equation `ez`{.Agda} between the underlying sets of `z`{.Agda} and `c`{.Agda}, and a proof `h`{.Agda} of `φ`{.Agda} at `z`{.Agda}. The constructibility certificate is a proposition, so `Σ≡Prop`{.Agda} lifts `ez`{.Agda} to an equation `z ≡ c`{.Agda} in `S`{.Agda}, and transport along it moves `h`{.Agda} to `c`{.Agda}.
<!--zh-->
**证明** 假设是存在量化，目标是真值，所以 `recΩ`{.Agda} 把它打开为集合 `z`{.Agda}、`z`{.Agda} 与 `c`{.Agda} 的底层集合之间的等式 `ez`{.Agda}，以及 `φ`{.Agda} 在 `z`{.Agda} 处的证明 `h`{.Agda}。可构造性证书是命题，所以 `Σ≡Prop`{.Agda} 把 `ez`{.Agda} 提升为 `S`{.Agda} 中的等式 `z ≡ c`{.Agda}，沿它搬运，把 `h`{.Agda} 移到 `c`{.Agda} 处。
<!--ja-->
**証明** 仮定は存在量化で、ゴールは真理値なので、`recΩ`{.Agda} がそれを集合 `z`{.Agda}、`z`{.Agda} と `c`{.Agda} の基礎となる集合の間の等式 `ez`{.Agda}、`z`{.Agda} での `φ`{.Agda} の証明 `h`{.Agda} に開く。構成可能性の証明書は命題なので、`Σ≡Prop`{.Agda} が `ez`{.Agda} を `S`{.Agda} での等式 `z ≡ c`{.Agda} に持ち上げ、それに沿って運ぶことで `h`{.Agda} を `c`{.Agda} へ移す。
<!--/-->

```agda
pin-out c φ γ = recΩ ((c ∷ γ) ⊨ φ)
  (λ { (z , (ez , h)) → subst (λ v → ⟨ (v ∷ γ) ⊨ φ ⟩♯) (Σ≡Prop (λ v → (isL v) .snd) ez) h })
```

<!--en-->
## A formula for coded injections into a fixed target

An `InjCode F a b`{.Agda} consists of four clauses, three of them satisfactions of formulas about the graph `F`{.Agda} and its domain `a`{.Agda}, and the last a bounded statement about its values. We first record two facts about the type, and then write the same four clauses as one formula with the target `b`{.Agda} as a constant.

**Lemma** (`isPropInjCode`{.Agda}) The type `InjCode F a b`{.Agda} is a proposition.
<!--zh-->
## 到固定目标的编码单射的公式

`InjCode F a b`{.Agda} 由四条条款组成：其中三条是关于图 `F`{.Agda} 及其定义域 `a`{.Agda} 的公式的满足关系，最后一条是关于它的取值的有界陈述。我们先记下这个类型的两条事实，然后把同样的四条条款写成一个公式，其中目标 `b`{.Agda} 是常元。

**引理** (`isPropInjCode`{.Agda}) 类型 `InjCode F a b`{.Agda} 是命题。
<!--ja-->
## 固定した終域への符号化された単射の論理式

`InjCode F a b`{.Agda} は四つの条項からなる。そのうち三つはグラフ `F`{.Agda} とその定義域 `a`{.Agda} についての論理式の充足であり、最後の一つは値についての有界な主張である。まずこの型についての二つの事実を記し、そのうえで同じ四つの条項を、終域 `b`{.Agda} を定数とする一つの論理式として書く。

**補題** (`isPropInjCode`{.Agda}) 型 `InjCode F a b`{.Agda} は命題である。
<!--/-->

```agda
isPropInjCode : (F a b : S) → isProp (InjCode F a b)
```

<!--en-->
**Proof** The type is a nested product of four propositions. The first three clauses are satisfactions of formulas, which are proofs of truth values and hence propositions. The fourth is a dependent function whose values are membership propositions, so `isPropΠ3`{.Agda} applies. The combinator `isProp×`{.Agda} assembles the product.
<!--zh-->
**证明** 这个类型是四个命题的嵌套积。前三条条款是公式的满足关系，即真值的证明，因而是命题。第四条是取值为成员关系命题的依值函数，所以可用 `isPropΠ3`{.Agda}。组合子 `isProp×`{.Agda} 把积装配起来。
<!--ja-->
**証明** この型は四つの命題の入れ子の積である。最初の三つの条項は論理式の充足、すなわち真理値の証明なので命題である。四つ目は値が帰属の命題である依存関数なので、`isPropΠ3`{.Agda} が使える。結合子 `isProp×`{.Agda} が積を組み立てる。
<!--/-->

```agda
isPropInjCode F a b =
  isProp× (((F ∷ a ∷ []) ⊨ svAt zero) .fst .snd)
    (isProp× (((F ∷ a ∷ []) ⊨ domAt zero (suc zero)) .fst .snd)
      (isProp× (((F ∷ a ∷ []) ⊨ injAt zero) .fst .snd)
        (isPropΠ3 (λ _ y _ → (y .fst ∈ b .fst) .fst .snd))))
```

<!--en-->
**Lemma** (`injcode-resp`{.Agda}) An injection code depends on the graph and on the domain only through their underlying sets: if `F`{.Agda} and `F'`{.Agda} have equal underlying sets, and so do `a`{.Agda} and `a'`{.Agda}, then a code from `F`{.Agda} and `a`{.Agda} to `b`{.Agda} is a code from `F'`{.Agda} and `a'`{.Agda} to `b`{.Agda}.
<!--zh-->
**引理** (`injcode-resp`{.Agda}) 单射编码对图和定义域的依赖仅通过它们的底层集合：若 `F`{.Agda} 与 `F'`{.Agda} 有相等的底层集合，`a`{.Agda} 与 `a'`{.Agda} 也是如此，则从 `F`{.Agda}、`a`{.Agda} 到 `b`{.Agda} 的编码就是从 `F'`{.Agda}、`a'`{.Agda} 到 `b`{.Agda} 的编码。
<!--ja-->
**補題** (`injcode-resp`{.Agda}) 単射の符号は、グラフと定義域にそれらの基礎となる集合を通してだけ依存する。`F`{.Agda} と `F'`{.Agda} の基礎となる集合が等しく、`a`{.Agda} と `a'`{.Agda} のそれも等しければ、`F`{.Agda} と `a`{.Agda} から `b`{.Agda} への符号は `F'`{.Agda} と `a'`{.Agda} から `b`{.Agda} への符号である。
<!--/-->

```agda
injcode-resp : (F F' a a' b : S) → F .fst ≡ F' .fst → a .fst ≡ a' .fst
             → InjCode F a b → InjCode F' a' b
```

<!--en-->
**Proof** Constructibility certificates form propositions, so `Σ≡Prop`{.Agda} lifts both equations of underlying sets to equations in `S`{.Agda}. Transport in two variables along them moves the code, and the target `b`{.Agda} stays fixed.
<!--zh-->
**证明** 可构造性证书构成命题，所以 `Σ≡Prop`{.Agda} 把两个底层集合的等式提升为 `S`{.Agda} 中的等式。沿它们作双变量搬运，就搬动了编码，目标 `b`{.Agda} 保持不变。
<!--ja-->
**証明** 構成可能性の証明書は命題をなすので、`Σ≡Prop`{.Agda} が基礎となる集合の二つの等式を `S`{.Agda} での等式に持ち上げる。それらに沿って二変数で運ぶと符号が移り、終域 `b`{.Agda} は固定されたままである。
<!--/-->

```agda
injcode-resp F F' a a' b qF qa = subst2 {x = F} {y = F'} {z = a} {w = a'}
  (λ E A → InjCode E A b)
  (Σ≡Prop (λ v → (isL v) .snd) qF) (Σ≡Prop (λ v → (isL v) .snd) qa)
```

<!--en-->
**Definition** (`injFo`{.Agda}) The formula `injFo b f B`{.Agda} takes the target `b`{.Agda} as a constant and two positions of the environment: `f`{.Agda} for the graph and `B`{.Agda} for the domain.
<!--zh-->
**定义** (`injFo`{.Agda}) 公式 `injFo b f B`{.Agda} 把目标 `b`{.Agda} 取作常元，并取环境的两个位置：`f`{.Agda} 放图，`B`{.Agda} 放定义域。
<!--ja-->
**定義** (`injFo`{.Agda}) 論理式 `injFo b f B`{.Agda} は、終域 `b`{.Agda} を定数として取り、環境の二つの位置、すなわちグラフのための `f`{.Agda} と定義域のための `B`{.Agda} を取る。
<!--/-->

```agda
injFo : ∀ {n} → S → Fin n → Fin n → Formula S n
```

<!--en-->
It conjoins single-valuedness of the graph, the statement that its domain is the set at `B`{.Agda}, and injectivity. A bounded universal clause adds that whenever the graph relates an argument to a value, the value belongs to the constant `b`{.Agda}. The last clause gives containment of the values in `b`{.Agda}, not surjectivity onto `b`{.Agda}.
<!--zh-->
它合取图的单值性、「其定义域是位于 `B`{.Agda} 的集合」这一陈述，以及单射性。一条有界全称条款再补充：只要图把某个自变元与某个取值联系起来，该取值就属于常元 `b`{.Agda}。最后这条条款给出取值包含于 `b`{.Agda}，而不是满射到 `b`{.Agda}。
<!--ja-->
これは、グラフの一価性、定義域が `B`{.Agda} にある集合であるという主張、単射性を連言でつなぐ。さらに有界全称の条項が、グラフが引数と値を結ぶときはいつでも、その値が定数 `b`{.Agda} に属することを加える。この最後の条項が与えるのは値が `b`{.Agda} に含まれることであり、`b`{.Agda} への全射ではない。
<!--/-->

```agda
injFo b f B = svAt f ∧̇ domAt f B ∧̇ injAt f
            ∧̇ ∀̇ (∀̇ (appAt (suc (suc f)) i1 i0 ⇒̇ (var i0 ∈̇ con b)))
```

<!--en-->
To relate the formula to `InjCode`{.Agda}, we fix the target `b`{.Agda}, the two positions `f`{.Agda} and `B`{.Agda}, and an environment `γ`{.Agda}, in the module `InjFo`{.Agda}. The sets found in the two positions are named `F`{.Agda} and `A`{.Agda}.
<!--zh-->
为了把这个公式与 `InjCode`{.Agda} 联系起来，我们在模块 `InjFo`{.Agda} 中固定目标 `b`{.Agda}、两个位置 `f`{.Agda} 与 `B`{.Agda} 以及环境 `γ`{.Agda}。位于这两个位置的集合记作 `F`{.Agda} 与 `A`{.Agda}。
<!--ja-->
この論理式を `InjCode`{.Agda} に結び付けるため、モジュール `InjFo`{.Agda} で終域 `b`{.Agda}、二つの位置 `f`{.Agda} と `B`{.Agda}、環境 `γ`{.Agda} を固定する。二つの位置にある集合を `F`{.Agda} と `A`{.Agda} と名付ける。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module InjFo {n : ℕ} (b : S) (f B : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The clauses of `injFo`{.Agda} are evaluated at the positions `f`{.Agda} and `B`{.Agda} of the long environment `γ`{.Agda}. The clauses of `InjCode`{.Agda} are evaluated at the positions zero and one of the short environment `F ∷ A ∷ []`{.Agda}. The local names fix the two sets.
<!--zh-->
`injFo`{.Agda} 的各条款在长环境 `γ`{.Agda} 的位置 `f`{.Agda} 与 `B`{.Agda} 处求值。`InjCode`{.Agda} 的各条款则在短环境 `F ∷ A ∷ []`{.Agda} 的位置零与位置一处求值。局部的名字固定这两个集合。
<!--ja-->
`injFo`{.Agda} の各条項は、長い環境 `γ`{.Agda} の位置 `f`{.Agda} と `B`{.Agda} で評価される。`InjCode`{.Agda} の各条項は、短い環境 `F ∷ A ∷ []`{.Agda} の位置 0 と 1 で評価される。局所的な名前が二つの集合を固定する。
<!--/-->

```agda
  private
    F A : S
    F = lookup f γ
    A = lookup B γ
```

<!--en-->
**Lemma** (`read`{.Agda}) If the injection formula holds, then `F`{.Agda} is a coded injection from `A`{.Agda} to `b`{.Agda}.
<!--zh-->
**引理** (`read`{.Agda}) 若单射公式成立，则 `F`{.Agda} 是从 `A`{.Agda} 到 `b`{.Agda} 的编码单射。
<!--ja-->
**補題** (`read`{.Agda}) 単射の論理式が成り立つなら、`F`{.Agda} は `A`{.Agda} から `b`{.Agda} への符号化された単射である。
<!--/-->

```agda
  read : ⟨ γ ⊨ injFo b f B ⟩♯ → InjCode F A b
```

<!--en-->
**Proof** Each of the first three clauses is read in the long environment by an extraction lemma, ending in `out`, and rebuilt in the short environment by the matching construction lemma, ending in `in`. For single-valuedness these are `svAt-out`{.Agda} and `svAt-in`{.Agda}.
<!--zh-->
**证明** 前三条条款中的每一条，先在长环境里由以 `out` 结尾的提取引理读出，再在短环境里由对应的、以 `in` 结尾的构造引理重建。对单值性，它们是 `svAt-out`{.Agda} 与 `svAt-in`{.Agda}。
<!--ja-->
**証明** 最初の三つの条項はそれぞれ、長い環境で `out` で終わる取り出しの補題によって読まれ、短い環境で対応する `in` で終わる構成の補題によって組み直される。一価性については `svAt-out`{.Agda} と `svAt-in`{.Agda} である。
<!--/-->

```agda
  read (sv , dm , ij , ran) =
      svAt-in zero (F ∷ A ∷ []) (λ x y y' p q → svAt-out f γ sv x y y' p q)
```

<!--en-->
The domain clause needs a biconditional for each `x`{.Agda}, which `domAt-intro`{.Agda} packages. Having a value is a sheaf existential and membership in `A`{.Agda} is a truth value, so `recΩ`{.Agda} opens the witness, and `domAt-out`{.Agda} gives membership. Conversely `domAt-in`{.Agda} gives the value from membership.
<!--zh-->
定义域条款对每个 `x`{.Agda} 需要一个双向蕴含，由 `domAt-intro`{.Agda} 打包。「有取值」是层化存在量化，属于 `A`{.Agda} 是真值，所以 `recΩ`{.Agda} 打开见证，`domAt-out`{.Agda} 给出成员关系。反过来，`domAt-in`{.Agda} 由成员关系给出取值。
<!--ja-->
定義域の条項は各 `x`{.Agda} について双条件を要し、それを `domAt-intro`{.Agda} がまとめる。値をもつことは層化存在量化で、`A`{.Agda} への帰属は真理値なので、`recΩ`{.Agda} が証人を開き、`domAt-out`{.Agda} が帰属を与える。逆に `domAt-in`{.Agda} は帰属から値を与える。
<!--/-->

```agda
    , domAt-intro zero (suc zero) (F ∷ A ∷ []) (λ x →
          (λ h → recΩ (x .fst ∈ A .fst)
                   (λ { (y , p) → domAt-out f B γ dm x y p }) h)
        , (λ hx → domAt-in f B γ dm x hx))
```

<!--en-->
Injectivity is transferred like single-valuedness, by `injAt-out`{.Agda} and `injAt-in`{.Agda}. The range clause uses the adequacy theorem of application to turn membership of the pair in the graph into the application atom that the formula asserts, and the last conjunct of the formula then gives membership of the value in `b`{.Agda}.
<!--zh-->
单射性像单值性一样，由 `injAt-out`{.Agda} 与 `injAt-in`{.Agda} 转移。值域条款用应用的充分性定理，把有序对属于图这一成员关系变成公式所断言的应用原子，随后公式的最后一个合取项给出取值属于 `b`{.Agda}。
<!--ja-->
単射性は一価性と同様に `injAt-out`{.Agda} と `injAt-in`{.Agda} で移す。値域の条項は、適用の妥当性定理を使って、順序対がグラフに属することを、論理式が主張する適用の原子に変え、論理式の最後の連言成分が値の `b`{.Agda} への帰属を与える。
<!--/-->

```agda
    , injAt-in zero (F ∷ A ∷ []) (λ y x x' p q → injAt-out f γ ij y x x' p q)
    , λ x y p → ran x y (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) i1 i0 (y ∷ x ∷ γ))) p)
```

<!--en-->
**Lemma** (`fill`{.Agda}) Conversely, a coded injection from `A`{.Agda} to `b`{.Agda} given by `F`{.Agda} satisfies the injection formula.
<!--zh-->
**引理** (`fill`{.Agda}) 反过来，由 `F`{.Agda} 给出的、从 `A`{.Agda} 到 `b`{.Agda} 的编码单射满足单射公式。
<!--ja-->
**補題** (`fill`{.Agda}) 逆に、`F`{.Agda} が与える `A`{.Agda} から `b`{.Agda} への符号化された単射は、単射の論理式を満たす。
<!--/-->

```agda
  fill : InjCode F A b → ⟨ γ ⊨ injFo b f B ⟩♯
```

<!--en-->
**Proof** The construction runs in the opposite direction. Single-valuedness is read in the short environment and rebuilt in the long one.
<!--zh-->
**证明** 构造沿相反的方向进行。单值性在短环境里读出，再在长环境里重建。
<!--ja-->
**証明** 構成は逆の向きに進む。一価性は短い環境で読み、長い環境で組み直す。
<!--/-->

```agda
  fill (sv , dm , ij , ran) =
      svAt-in f γ (λ x y y' p q → svAt-out zero (F ∷ A ∷ []) sv x y y' p q)
```

<!--en-->
The domain clause again packages a biconditional by `domAt-intro`{.Agda}, with `recΩ`{.Agda} and `domAt-out`{.Agda} for the direction from a value to membership, and `domAt-in`{.Agda} for the converse.
<!--zh-->
定义域条款同样用 `domAt-intro`{.Agda} 打包一个双向蕴含：从取值到成员关系的方向用 `recΩ`{.Agda} 与 `domAt-out`{.Agda}，反方向用 `domAt-in`{.Agda}。
<!--ja-->
定義域の条項も、`domAt-intro`{.Agda} で双条件をまとめる。値から帰属への向きには `recΩ`{.Agda} と `domAt-out`{.Agda} を使い、逆向きには `domAt-in`{.Agda} を使う。
<!--/-->

```agda
    , domAt-intro f B γ (λ x →
          (λ h → recΩ (x .fst ∈ A .fst)
                   (λ { (y , p) → domAt-out zero (suc zero) (F ∷ A ∷ []) dm x y p }) h)
        , (λ hx → domAt-in zero (suc zero) (F ∷ A ∷ []) dm x hx))
```

<!--en-->
Injectivity is rebuilt by `injAt-in`{.Agda} in the long environment. The range hypothesis supplies membership of the value in `b`{.Agda}, after the application atom of the formula is converted back into the membership of the pair by the adequacy theorem.
<!--zh-->
单射性在长环境里由 `injAt-in`{.Agda} 重建。值域假设提供取值属于 `b`{.Agda}，前提是公式的应用原子已由充分性定理变回有序对的成员关系。
<!--ja-->
単射性は長い環境で `injAt-in`{.Agda} によって組み直す。値域の仮定は値の `b`{.Agda} への帰属を与える。そのとき、論理式の適用の原子は妥当性定理によって順序対の帰属に戻される。
<!--/-->

```agda
    , injAt-in f γ (λ y x x' p q → injAt-out zero (F ∷ A ∷ []) ij y x x' p q)
    , λ x y p → ran x y (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) i1 i0 (y ∷ x ∷ γ)) p)
```

</div>
</details>

<!--en-->
## Reducing the count to the limit stage

The base case of counting is the limit stage. The stage `Lset ω`{.Agda}, with its proof that `ω`{.Agda} is an ordinal, is an element of the carrier `S`{.Agda}, and the internal `ω`{.Agda} is the element `ωʟ`{.Agda}. Counting the limit stage means a coded injection from the first to the second.

**Definition** (`Lω`{.Agda}) The [limit stage]{.term-ref #limit-stage} `Lω`{.Agda} is the stage at `ω`{.Agda} packaged with its certificate of constructibility.
<!--zh-->
## 把计数归约到极限层

计数的基本情形是极限层。层 `Lset ω`{.Agda} 连同 `ω`{.Agda} 是序数的证明，是载体 `S`{.Agda} 的元素，而内部的 `ω`{.Agda} 是元素 `ωʟ`{.Agda}。计数极限层，就是给出从前者到后者的编码单射。

**定义** (`Lω`{.Agda}) [极限层]{.term-ref #limit-stage} `Lω`{.Agda} 是 `ω`{.Agda} 处的层，连同它可构造的证书。
<!--ja-->
## 数え上げを極限段階に帰着する

数え上げの基底の場合は極限段階である。段階 `Lset ω`{.Agda} は、`ω`{.Agda} が順序数であることの証明とともに、台 `S`{.Agda} の要素であり、内部の `ω`{.Agda} は要素 `ωʟ`{.Agda} である。極限段階を数えるとは、段階 `Lset ω`{.Agda} から `ωʟ`{.Agda} への符号化された単射を与えることである。

**定義** (`Lω`{.Agda}) [極限段階]{.term-ref #limit-stage} `Lω`{.Agda} は、`ω`{.Agda} での段階を構成可能性の証明書とともに包んだものである。
<!--/-->

```agda
Lω : S
Lω = LsetS ω ω-ord
```

<!--en-->
**Definition** (`LimitStageCounted`{.Agda}) The goal of the second half is the type of coded injections from `Lω`{.Agda} to `ωʟ`{.Agda}.
<!--zh-->
**定义** (`LimitStageCounted`{.Agda}) 后半部分的目标是从 `Lω`{.Agda} 到 `ωʟ`{.Agda} 的编码单射所成的类型。
<!--ja-->
**定義** (`LimitStageCounted`{.Agda}) 後半の目標は、`Lω`{.Agda} から `ωʟ`{.Agda} への符号化された単射の型である。
<!--/-->

```agda
LimitStageCounted : Type (ℓ-suc ℓ)
LimitStageCounted = InjL Lω ωʟ
```

<!--en-->
**Lemma** (`move`{.Agda}) A coded injection can be transported along equalities of the underlying sets of its source and target: if `a`{.Agda} and `a'`{.Agda} have the same underlying set, and so do `b`{.Agda} and `b'`{.Agda}, then `InjL a b`{.Agda} gives `InjL a' b'`{.Agda}.
<!--zh-->
**引理** (`move`{.Agda}) 编码单射可以沿其源与目标的底层集合的等式搬运：若 `a`{.Agda} 与 `a'`{.Agda} 有相同的底层集合，`b`{.Agda} 与 `b'`{.Agda} 也是如此，则 `InjL a b`{.Agda} 给出 `InjL a' b'`{.Agda}。
<!--ja-->
**補題** (`move`{.Agda}) 符号化された単射は、始域と終域の基礎となる集合の等式に沿って運べる。`a`{.Agda} と `a'`{.Agda} の基礎となる集合が等しく、`b`{.Agda} と `b'`{.Agda} のそれも等しければ、`InjL a b`{.Agda} から `InjL a' b'`{.Agda} が従う。
<!--/-->

```agda
move : (a a' b b' : S) → a .fst ≡ a' .fst → b .fst ≡ b' .fst → InjL a b → InjL a' b'
```

<!--en-->
**Proof** The equation for the source gives an inclusion of `a'`{.Agda} into `a`{.Agda}, and the equation for the target gives an inclusion of `b`{.Agda} into `b'`{.Agda}. Inclusions are coded injections by `inclusion-coded`{.Agda}, and `injl-trans`{.Agda} composes the three injections.
<!--zh-->
**证明** 源的等式给出 `a'`{.Agda} 到 `a`{.Agda} 的包含，目标的等式给出 `b`{.Agda} 到 `b'`{.Agda} 的包含。包含是编码单射，这由 `inclusion-coded`{.Agda} 给出，`injl-trans`{.Agda} 把这三个单射复合起来。
<!--ja-->
**証明** 始域についての等式は `a'`{.Agda} から `a`{.Agda} への包含を与え、終域についての等式は `b`{.Agda} から `b'`{.Agda} への包含を与える。包含は `inclusion-coded`{.Agda} により符号化された単射であり、`injl-trans`{.Agda} が三つの単射を合成する。
<!--/-->

```agda
move a a' b b' qa qb h =
  injl-trans a' a b' (inclusion-coded a' a (λ z hz → subst (λ w → z ∈ᵗ w) (sym qa) hz))
    (injl-trans a b b' h (inclusion-coded b b' (λ z hz → subst (λ w → z ∈ᵗ w) qb hz)))
```

<!--en-->
## No injection of ω into a finite stage

The second half rests on one finite fact: the set `ω`{.Agda} does not inject into a finite stage. Suppose `f`{.Agda} were an injection from the presentation of `ω`{.Agda} into the presentation of the stage of a numeral. The stage has a tally, a finite list of sets that contains all its members. The first `suc size`{.Agda} numerals of `ω`{.Agda} are sent by `f`{.Agda} to members of the stage, and each of those members has a position in the tally. Collecting these positions gives a map from `suc size`{.Agda} elements to `size`{.Agda} elements, and it is injective because `f`{.Agda} is. This contradicts the pigeonhole principle.

The covering of the stage by its tally is a sheaf existential, so a position cannot be chosen for each value. The principle `finChoice`{.Agda} supplies a function that chooses all of them at once, again under a sheaf existential, and the contradiction `⊥₀`{.Agda} is a null proposition that can be derived under it. The argument is carried out for a fixed numeral `n`{.Agda} in the module `FinNo`{.Agda}.
<!--zh-->
## `ω` 不能单射到有限层

后半部分建立在一个有限事实上：集合 `ω`{.Agda} 不能单射到有限层。设 `f`{.Agda} 是从 `ω`{.Agda} 的呈现到某个数码的层的呈现的单射。该层有一份清单，即包含其全部元素的有限集合列表。`ω`{.Agda} 的前 `suc size`{.Agda} 个数码被 `f`{.Agda} 送到该层的元素，其中每个元素在清单里都有一个位置。把这些位置收集起来，得到从 `suc size`{.Agda} 个元素到 `size`{.Agda} 个元素的映射，而由于 `f`{.Agda} 是单射，这个映射也是单射。这与鸽笼原理矛盾。

清单对该层的覆盖是层化存在量化，所以不能为每个取值选定一个位置。原理 `finChoice`{.Agda} 提供一个一次选定全部位置的函数，它同样处于层化存在量化之下，而矛盾 `⊥₀`{.Agda} 是零化命题，可以在其下推出。论证对固定的数码 `n`{.Agda} 在模块 `FinNo`{.Agda} 中进行。
<!--ja-->
## `ω` は有限段階に単射できない

後半は一つの有限の事実に基づく。集合 `ω`{.Agda} は有限段階に単射できない。`f`{.Agda} が `ω`{.Agda} の提示から、ある数項の段階の提示への単射だとする。この段階には一覧、すなわちその全要素を含む集合の有限な列がある。`ω`{.Agda} の最初の `suc size`{.Agda} 個の数項は `f`{.Agda} によって段階の要素に送られ、各要素は一覧の中に位置をもつ。これらの位置を集めると、`suc size`{.Agda} 個の要素から `size`{.Agda} 個の要素への写像が得られ、`f`{.Agda} が単射なのでこの写像も単射である。これは鳩の巣原理に反する。

一覧による段階の被覆は層化存在量化なので、値ごとに位置を選ぶことはできない。原理 `finChoice`{.Agda} が、すべてを一度に選ぶ関数を、やはり層化存在量化の下で与え、矛盾 `⊥₀`{.Agda} は零化命題なので、その下で導ける。議論は固定した数項 `n`{.Agda} について、モジュール `FinNo`{.Agda} の中で行う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module FinNo (n : ℕ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`t`{.Agda}) The finite stage `finiteStage n`{.Agda} is the stage of the numeral `# n`{.Agda}. Its stage order carries a tally `t`{.Agda} of this stage.
<!--zh-->
**定义** (`t`{.Agda}) 有限层 `finiteStage n`{.Agda} 是数码 `# n`{.Agda} 的层。它的层序携带该层的一份清单 `t`{.Agda}。
<!--ja-->
**定義** (`t`{.Agda}) 有限段階 `finiteStage n`{.Agda} は数項 `# n`{.Agda} の段階である。その段階順序は、この段階の一覧 `t`{.Agda} をもつ。
<!--/-->

```agda
  t : Tally (finiteStage n)
  t = StageOrder.tally (stageOrder n)
```

<!--en-->
The tally has a length `size`{.Agda}, a listing `item`{.Agda} of a set for each position, and the covering `onto`{.Agda}: every member of the stage equals some listed item, as a sheaf existential. We open these three fields.
<!--zh-->
清单有长度 `size`{.Agda}、给每个位置列出一个集合的 `item`{.Agda}，以及覆盖性 `onto`{.Agda}：该层的每个元素都在层化存在量化的意义下等于某个所列条目。我们打开这三个字段。
<!--ja-->
一覧は長さ `size`{.Agda}、各位置に集合を挙げる `item`{.Agda}、被覆 `onto`{.Agda} をもつ。被覆とは、段階のどの要素も、層化存在量化の意味で、挙げた項目のどれかに等しいことである。この三つのフィールドを開く。
<!--/-->

```agda
  open Tally t using ( size; item; onto )
```

<!--en-->
**Definition** (`N`{.Agda}) We use `suc size`{.Agda} elements of `ω`{.Agda}, one more than there are listed items, so that the pigeonhole principle applies.
<!--zh-->
**定义** (`N`{.Agda}) 我们使用 `ω`{.Agda} 的 `suc size`{.Agda} 个元素，比所列条目多一个，使得鸽笼原理适用。
<!--ja-->
**定義** (`N`{.Agda}) 挙げた項目より一つ多い `suc size`{.Agda} 個の `ω`{.Agda} の要素を使い、鳩の巣原理が適用できるようにする。
<!--/-->

```agda
  N : ℕ
  N = suc size
```

<!--en-->
**Definition** (`hOf`{.Agda}) For a function `f`{.Agda} from the presentation of `ω`{.Agda} to the presentation of the stage, `hOf f`{.Agda} is its restriction to the bounded numbers below `N`{.Agda}. A bounded number `i`{.Agda} becomes an index of the numeral `# N`{.Agda} by `fromFin`{.Agda}, then an index of `ω`{.Agda} by `numeral-into-ω`{.Agda}, and `f`{.Agda} is applied.
<!--zh-->
**定义** (`hOf`{.Agda}) 对从 `ω`{.Agda} 的呈现到该层的呈现的函数 `f`{.Agda}，`hOf f`{.Agda} 是它在小于 `N`{.Agda} 的有界数上的限制。有界数 `i`{.Agda} 先由 `fromFin`{.Agda} 成为数码 `# N`{.Agda} 的指标，再由 `numeral-into-ω`{.Agda} 成为 `ω`{.Agda} 的指标，然后施加 `f`{.Agda}。
<!--ja-->
**定義** (`hOf`{.Agda}) `ω`{.Agda} の提示から段階の提示への関数 `f`{.Agda} に対して、`hOf f`{.Agda} は `N`{.Agda} より小さい有界な数への制限である。有界な数 `i`{.Agda} は `fromFin`{.Agda} で数項 `# N`{.Agda} の添字になり、`numeral-into-ω`{.Agda} で `ω`{.Agda} の添字になり、そこに `f`{.Agda} を適用する。
<!--/-->

```agda
  hOf : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) → FB.Fin N → ⟪ Lset (# n) ⟫
  hOf f i = f (numeral-into-ω N (fromFin N i))
```

<!--en-->
**Definition** (`Named`{.Agda}) For `k < N`{.Agda}, a name of the `k`-th value is a position `j`{.Agda} of the tally whose listed item is the set named by `hOf f (k , p)`{.Agda}.
<!--zh-->
**定义** (`Named`{.Agda}) 对 `k < N`{.Agda}，第 `k` 个取值的名字是清单的一个位置 `j`{.Agda}，其所列条目就是 `hOf f (k , p)`{.Agda} 所命名的集合。
<!--ja-->
**定義** (`Named`{.Agda}) `k < N`{.Agda} について、第 `k` 番目の値の名前とは、挙げた項目が `hOf f (k , p)`{.Agda} の名指す集合である一覧の位置 `j`{.Agda} のことである。
<!--/-->

```agda
  Named : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) → (k : ℕ) → k < N → Type (ℓ-suc ℓ)
  Named f k p = Σ[ j ∶ Fin size ] (item j ≡ ⟪ Lset (# n) ⟫↪ (hOf f (k , p)))
```

<!--en-->
**Lemma** (`named♯`{.Agda}) Every value has a name, as a sheaf existential. The value is a member of the stage, by `member`{.Agda}, and the covering `onto`{.Agda} of the tally gives a listed item equal to it.
<!--zh-->
**引理** (`named♯`{.Agda}) 每个取值在层化存在量化的意义下都有名字。取值是该层的元素，由 `member`{.Agda} 给出，清单的覆盖性 `onto`{.Agda} 给出与它相等的所列条目。
<!--ja-->
**補題** (`named♯`{.Agda}) どの値も、層化存在量化の意味で、名前をもつ。値は `member`{.Agda} により段階の要素であり、一覧の被覆 `onto`{.Agda} が、それに等しい挙げた項目を与える。
<!--/-->

```agda
  named♯ : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫) (k : ℕ) (p : k < N) → ∥ Named f k p ∥♯[ ℓ ]
  named♯ f k p = onto (⟪ Lset (# n) ⟫↪ (hOf f (k , p))) (member (Lset (# n)) (hOf f (k , p)))
```

<!--en-->
**Construction** (`squeeze`{.Agda}) Given a name for each of the first `N`{.Agda} values, the map `squeeze`{.Agda} sends a bounded number below `N`{.Agda} to the number of its chosen position, a bounded number below `size`{.Agda}.
<!--zh-->
**构造** (`squeeze`{.Agda}) 给定前 `N`{.Agda} 个取值各自的名字，映射 `squeeze`{.Agda} 把小于 `N`{.Agda} 的有界数送到它所选位置的数，即小于 `size`{.Agda} 的有界数。
<!--ja-->
**構成** (`squeeze`{.Agda}) 最初の `N`{.Agda} 個の値それぞれに名前が与えられたとき、写像 `squeeze`{.Agda} は `N`{.Agda} より小さい有界な数を、選ばれた位置の数、すなわち `size`{.Agda} より小さい有界な数に送る。
<!--/-->

```agda
  squeeze : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
          → ((k : ℕ) (p : k < N) → Named f k p) → FB.Fin N → FB.Fin size
  squeeze f c i = toℕ (c (i .fst) (i .snd) .fst) , toℕ<n (c (i .fst) (i .snd) .fst)
```

<!--en-->
**Lemma** (`squeeze-inj`{.Agda}) If `f`{.Agda} is injective, then `squeeze`{.Agda} is injective for any choice of names.
<!--zh-->
**引理** (`squeeze-inj`{.Agda}) 若 `f`{.Agda} 是单射，则对任何取名的选择，`squeeze`{.Agda} 都是单射。
<!--ja-->
**補題** (`squeeze-inj`{.Agda}) `f`{.Agda} が単射なら、名前の選び方によらず `squeeze`{.Agda} は単射である。
<!--/-->

```agda
  squeeze-inj : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
              → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y)
              → (c : (k : ℕ) (p : k < N) → Named f k p) (x y : FB.Fin N)
              → squeeze f c x ≡ squeeze f c y → x ≡ y
```

<!--en-->
**Proof** Let two bounded numbers `x`{.Agda} and `y`{.Agda} have the same image under `squeeze`{.Agda}. We chain the injectivity of the successive maps: the injectivity of the presentation of the stage, the injectivity of `f`{.Agda}, then `numeral-into-ω-inj`{.Agda} and `fromFin-inj`{.Agda}, which end with `x ≡ y`{.Agda}. The only remaining input is the equation `hxy`{.Agda} between the two sets named by the values.
<!--zh-->
**证明** 设两个有界数 `x`{.Agda} 与 `y`{.Agda} 在 `squeeze`{.Agda} 下有相同的像。我们依次使用各映射的单射性：该层的呈现的单射性、`f`{.Agda} 的单射性，然后是 `numeral-into-ω-inj`{.Agda} 与 `fromFin-inj`{.Agda}，最终得到 `x ≡ y`{.Agda}。剩下需要的只有两个取值所命名的集合之间的等式 `hxy`{.Agda}。
<!--ja-->
**証明** 二つの有界な数 `x`{.Agda} と `y`{.Agda} が `squeeze`{.Agda} で同じ像をもつとする。続く写像の単射性を順にたどる。段階の提示の単射性、`f`{.Agda} の単射性、そして `numeral-into-ω-inj`{.Agda} と `fromFin-inj`{.Agda} を経て `x ≡ y`{.Agda} に至る。残る入力は、二つの値が名指す集合の間の等式 `hxy`{.Agda} だけである。
<!--/-->

```agda
  squeeze-inj f finj c x y e = fromFin-inj N x y (numeral-into-ω-inj N _ _ (finj _ _ (↪-inj {v = Lset (# n)} hxy)))
    where
```

<!--en-->
First, equal images under `squeeze`{.Agda} have equal first components, and `inj-toℕ`{.Agda} turns the equality of their numbers into the equality `jeq`{.Agda} of the two chosen positions.
<!--zh-->
首先，`squeeze`{.Agda} 下相等的像有相等的第一分量，`inj-toℕ`{.Agda} 把它们的数的相等变成所选两个位置的相等 `jeq`{.Agda}。
<!--ja-->
まず、`squeeze`{.Agda} で等しい像は等しい第一成分をもち、`inj-toℕ`{.Agda} が二つの数の等式を、選ばれた二つの位置の等式 `jeq`{.Agda} に変える。
<!--/-->

```agda
    jeq : c (x .fst) (x .snd) .fst ≡ c (y .fst) (y .snd) .fst
    jeq = inj-toℕ (cong (λ p → p .fst) e)
```

<!--en-->
Second, the two chosen positions list the sets named by the two values, so those two sets are equal: the first name is reversed, the listing `item`{.Agda} is applied to `jeq`{.Agda}, and the second name follows.
<!--zh-->
其次，所选两个位置列出的是这两个取值所命名的集合，所以这两个集合相等：先反转第一个名字，再对 `jeq`{.Agda} 施加列表 `item`{.Agda}，最后接上第二个名字。
<!--ja-->
次に、選ばれた二つの位置は二つの値が名指す集合を挙げているので、その二つの集合は等しい。最初の名前を反転し、挙げる関数 `item`{.Agda} を `jeq`{.Agda} に適用し、二番目の名前をつなぐ。
<!--/-->

```agda
    hxy : ⟪ Lset (# n) ⟫↪ (hOf f x) ≡ ⟪ Lset (# n) ⟫↪ (hOf f y)
    hxy = sym (c (x .fst) (x .snd) .snd) ∙ cong item jeq ∙ c (y .fst) (y .snd) .snd
```

<!--en-->
**Lemma** (`noinj`{.Agda}) No function `f`{.Agda} from the presentation of `ω`{.Agda} to the presentation of the stage is injective.
<!--zh-->
**引理** (`noinj`{.Agda}) 从 `ω`{.Agda} 的呈现到该层的呈现的函数 `f`{.Agda} 都不是单射。
<!--ja-->
**補題** (`noinj`{.Agda}) `ω`{.Agda} の提示から段階の提示への関数 `f`{.Agda} は、どれも単射でない。
<!--/-->

```agda
  noinj : (f : ⟪ ω ⟫ → ⟪ Lset (# n) ⟫)
        → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
```

<!--en-->
**Proof** The principle `finChoice`{.Agda} turns the names `named♯ f`{.Agda} of the first `N`{.Agda} values into merely one choice `c`{.Agda} of names. Whatever `c`{.Agda} is, `squeeze f c`{.Agda} is an injection from `suc size`{.Agda} elements to `size`{.Agda} elements, which `no-inj-Fin`{.Agda} refutes. The function `absurd♯`{.Agda} applies this refutation under the sheaf existential.
<!--zh-->
**证明** 原理 `finChoice`{.Agda} 把前 `N`{.Agda} 个取值的名字 `named♯ f`{.Agda} 变成名字的一个仅仅存在的选取 `c`{.Agda}。无论 `c`{.Agda} 是什么，`squeeze f c`{.Agda} 都是从 `suc size`{.Agda} 个元素到 `size`{.Agda} 个元素的单射，而 `no-inj-Fin`{.Agda} 反驳了这一点。函数 `absurd♯`{.Agda} 在层化存在量化之下应用这个反驳。
<!--ja-->
**証明** 原理 `finChoice`{.Agda} は、最初の `N`{.Agda} 個の値の名前 `named♯ f`{.Agda} を、名前の単なる選択 `c`{.Agda} の存在にまとめる。`c`{.Agda} が何であっても、`squeeze f c`{.Agda} は `suc size`{.Agda} 個の要素から `size`{.Agda} 個の要素への単射であり、`no-inj-Fin`{.Agda} がこれを反駁する。関数 `absurd♯`{.Agda} が、この反駁を層化存在量化の下で適用する。
<!--/-->

```agda
  noinj f finj = absurd♯ (λ c → no-inj-Fin size (squeeze f c) (squeeze-inj f finj c))
    (finChoice N (Named f) (named♯ f))
```

</div>
</details>

<!--en-->
The statement for an arbitrary member of `ω`{.Agda} is a proposition about all functions, and we name it so that the next lemmas can talk about it.

**Definition** (`NoInto`{.Agda}) For a set `w`{.Agda}, the type `NoInto w`{.Agda} says that no injective function goes from the presentation of `ω`{.Agda} to the presentation of the stage `Lset w`{.Agda}.
<!--zh-->
关于 `ω`{.Agda} 的任意元素的陈述，是关于所有函数的命题，我们给它命名，以便下面的引理谈论它。

**定义** (`NoInto`{.Agda}) 对集合 `w`{.Agda}，类型 `NoInto w`{.Agda} 说：没有从 `ω`{.Agda} 的呈现到层 `Lset w`{.Agda} 的呈现的单射函数。
<!--ja-->
`ω`{.Agda} の任意の要素についての主張は、すべての関数についての命題であり、次の補題がそれを語れるように名前を付ける。

**定義** (`NoInto`{.Agda}) 集合 `w`{.Agda} に対して、型 `NoInto w`{.Agda} は、`ω`{.Agda} の提示から段階 `Lset w`{.Agda} の提示への単射な関数が存在しないことを述べる。
<!--/-->

```agda
private
  NoInto : V♯ → Type ℓ
  NoInto w = (f : ⟪ ω ⟫ → ⟪ Lset w ⟫)
           → ((x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y) → ⊥₀
```

<!--en-->
**Definition** (`NoIntoₚ`{.Agda}) The statement `NoInto w`{.Agda} is a proposition, since it is a dependent function into the empty type, and `NoIntoₚ w`{.Agda} packages it as such.
<!--zh-->
**定义** (`NoIntoₚ`{.Agda}) 陈述 `NoInto w`{.Agda} 是命题，因为它是指向空类型的依值函数，`NoIntoₚ w`{.Agda} 把它打包为命题。
<!--ja-->
**定義** (`NoIntoₚ`{.Agda}) 主張 `NoInto w`{.Agda} は空型への依存関数なので命題であり、`NoIntoₚ w`{.Agda} はそれを命題として包む。
<!--/-->

```agda
  NoIntoₚ : (w : V♯) → hProp ℓ
  NoIntoₚ w = NoInto w , isPropΠ λ _ → isPropΠ λ _ → isProp⊥
```

<!--en-->
**Lemma** (`nullNoInto`{.Agda}) The proposition `NoInto w`{.Agda} is null. From an irrefutable proposition that implies `NoInto w`{.Agda}, the empty type is reached by applying the implication to a function and its injectivity proof, and the empty type is a null proposition.
<!--zh-->
**引理** (`nullNoInto`{.Agda}) 命题 `NoInto w`{.Agda} 是零化命题。对一个蕴含 `NoInto w`{.Agda} 的不可反驳命题，把这个蕴含作用于一个函数及其单射性证明，便到达空类型，而空类型是零化命题。
<!--ja-->
**補題** (`nullNoInto`{.Agda}) 命題 `NoInto w`{.Agda} は零化命題である。`NoInto w`{.Agda} を含意する反論不能な命題から、その含意を関数とその単射性の証明に適用して空型に達し、空型は零化命題である。
<!--/-->

```agda
  nullNoInto : (w : V♯) → isNull ℓ (NoIntoₚ w)
  nullNoInto w P d h f finj = d (λ p → h p f finj)
```

<!--en-->
**Lemma** (`no-inj-fin`{.Agda}) For every member `g`{.Agda} of `ω`{.Agda}, no injective function goes from the presentation of `ω`{.Agda} to the presentation of the stage `Lset g`{.Agda}.
<!--zh-->
**引理** (`no-inj-fin`{.Agda}) 对 `ω`{.Agda} 的每个元素 `g`{.Agda}，没有从 `ω`{.Agda} 的呈现到层 `Lset g`{.Agda} 的呈现的单射函数。
<!--ja-->
**補題** (`no-inj-fin`{.Agda}) `ω`{.Agda} のどの要素 `g`{.Agda} についても、`ω`{.Agda} の提示から段階 `Lset g`{.Agda} の提示への単射な関数は存在しない。
<!--/-->

```agda
  no-inj-fin : (g : V♯) → g ∈ᵗ ω → NoInto g
```

<!--en-->
**Proof** A member of `ω`{.Agda} is merely a numeral, by `FiniteBase.ω-mem→numeral`{.Agda}. The claim is null, so `rec♯`{.Agda} opens the sheaf existential into a number `k`{.Agda} and an equation `e`{.Agda} from `g`{.Agda} to `# k`{.Agda}. Transport along `e`{.Agda} reduces the claim to the numeral case, which is `FinNo.noinj k`{.Agda}.
<!--zh-->
**证明** 由 `FiniteBase.ω-mem→numeral`{.Agda}，`ω`{.Agda} 的元素仅仅是一个数码。该断言是零化的，所以 `rec♯`{.Agda} 把层化存在量化打开为数 `k`{.Agda} 与从 `g`{.Agda} 到 `# k`{.Agda} 的等式 `e`{.Agda}。沿 `e`{.Agda} 搬运，断言化归为数码的情形，这就是 `FinNo.noinj k`{.Agda}。
<!--ja-->
**証明** `FiniteBase.ω-mem→numeral`{.Agda} により、`ω`{.Agda} の要素は単に数項である。主張は零化命題なので、`rec♯`{.Agda} が層化存在量化を、数 `k`{.Agda} と `g`{.Agda} から `# k`{.Agda} への等式 `e`{.Agda} に開く。`e`{.Agda} に沿って運ぶと、主張は数項の場合に帰着し、それが `FinNo.noinj k`{.Agda} である。
<!--/-->

```agda
  no-inj-fin g g∈ω = rec♯ (NoIntoₚ g) (nullNoInto g)
    (λ { (k , e) → subst NoInto (sym e) (FinNo.noinj k) })
    (FiniteBase.ω-mem→numeral g g∈ω)
```

<!--en-->
## The stage order of Lω

The members of `Lset ω`{.Agda} carry a canonical well-order, which compares their birth stages first and the local orders at a common birth stage second. It is a relation of the metatheory on the type of members, so a formula of the model cannot speak about it. We therefore represent the order inside `L` by a set of ordered pairs, and then collapse it onto ordinals: the values of the collapse are the sets whose finiteness we must show.

**Lemma** (`hω`{.Agda}) The set `ω`{.Agda} is constructible, because every ordinal is.
<!--zh-->
## `Lω` 的层序

`Lset ω`{.Agda} 的元素带有典范良序：它先比较诞生层，再在同一诞生层上比较局部的序。这是元理论中关于元素类型的关系，所以模型的公式无法谈论它。因此我们在 `L` 内部用一个有序对的集合来表示这个序，然后把它塌缩到序数上：塌缩的取值就是我们必须证明其有限的集合。

**引理** (`hω`{.Agda}) 集合 `ω`{.Agda} 是可构造的，因为每个序数都是可构造的。
<!--ja-->
## `Lω` の段階順序

`Lset ω`{.Agda} の要素には標準的な整列順序があり、これはまず誕生段階を比べ、次に共通の誕生段階での局所的な順序を比べる。これは要素の型の上のメタ理論の関係なので、モデルの論理式はそれについて語れない。そこで順序を `L` の内部で順序対の集合として表し、それを順序数へ崩壊させる。崩壊の値が、有限であることを示すべき集合である。

**補題** (`hω`{.Agda}) 集合 `ω`{.Agda} は構成可能である。すべての順序数が構成可能だからである。
<!--/-->

```agda
hω : ⟨ isL ω ⟩
hω = isL-ord ω ω-ord
```

<!--en-->
**Definition** (`Rω`{.Agda}) The set `Rω`{.Agda} is the constructible set `relL ω hω ω-ord`{.Agda}, whose members are the ordered pairs of related members of `Lset ω`{.Agda}.
<!--zh-->
**定义** (`Rω`{.Agda}) 集合 `Rω`{.Agda} 是可构造集合 `relL ω hω ω-ord`{.Agda}，它的元素是 `Lset ω`{.Agda} 中相关元素的有序对。
<!--ja-->
**定義** (`Rω`{.Agda}) 集合 `Rω`{.Agda} は構成可能集合 `relL ω hω ω-ord`{.Agda} であり、その要素は `Lset ω`{.Agda} の関係づけられた要素の順序対である。
<!--/-->

```agda
Rω : S
Rω = relL ω hω ω-ord
```

<!--en-->
**Lemma** (`specω`{.Agda}) The set `Rω`{.Agda} realizes the order of the stage: its members are exactly the ordered pairs of members of `Lset ω`{.Agda} that the order relates.
<!--zh-->
**引理** (`specω`{.Agda}) 集合 `Rω`{.Agda} 实现该层的序：它的元素恰是该序所关联的 `Lset ω`{.Agda} 的元素的有序对。
<!--ja-->
**補題** (`specω`{.Agda}) 集合 `Rω`{.Agda} は段階の順序を実現する。その要素は、順序が関係づける `Lset ω`{.Agda} の要素の順序対にちょうど一致する。
<!--/-->

```agda
specω : IsRel ω Rω
specω = relL-spec ω hω ω-ord
```

<!--en-->
**Lemma** (`Rsub`{.Agda}) The order-type construction needs the endpoint condition: whenever `Rω`{.Agda} relates `y`{.Agda} to `x`{.Agda}, both belong to `Lset ω`{.Agda}.
<!--zh-->
**引理** (`Rsub`{.Agda}) 序型的构造需要端点条件：只要 `Rω`{.Agda} 把 `y`{.Agda} 关联到 `x`{.Agda}，两者就都属于 `Lset ω`{.Agda}。
<!--ja-->
**補題** (`Rsub`{.Agda}) 順序型の構成は端点の条件を必要とする。`Rω`{.Agda} が `y`{.Agda} を `x`{.Agda} に関係づけるなら、両者は `Lset ω`{.Agda} に属する。
<!--/-->

```agda
Rsub : (y x : S) → Holds Rω y x
     → (y .fst ∈ᵗ Lset ω) × (x .fst ∈ᵗ Lset ω)
```

<!--en-->
**Proof** The relatedness of the pair `y`{.Agda} and `x`{.Agda} unfolds, by `related-elim`{.Agda}, into two members of `Lset ω`{.Agda} whose ordered pair is that pair. The goal is the conjunction of two memberships, a null proposition, so the unfolding applies.
<!--zh-->
**证明** 有序对 `y`{.Agda}、`x`{.Agda} 的相关性，由 `related-elim`{.Agda} 展开为 `Lset ω`{.Agda} 的两个元素，它们的有序对就是该有序对。目标是两个成员关系的合取，是零化命题，所以可以展开。
<!--ja-->
**証明** 対 `y`{.Agda}、`x`{.Agda} が関係づけられていることは、`related-elim`{.Agda} により、順序対がその対である `Lset ω`{.Agda} の二つの要素に展開される。ゴールは二つの帰属の連言であり、零化命題なので、この展開が使える。
<!--/-->

```agda
Rsub y x h = related-elim ω (pr (y .fst) (x .fst))
  ((y .fst ∈ Lset ω) ∧̃ (x .fst ∈ Lset ω))
```

<!--en-->
In the unfolded case, the injectivity `pr-inj`{.Agda} of ordered pairs identifies the endpoints `y`{.Agda} and `x`{.Agda} with the underlying sets of the two members. Their memberships in `Lset ω`{.Agda} are transported along these equations.
<!--zh-->
在展开后的情形里，有序对的单射性 `pr-inj`{.Agda} 把端点 `y`{.Agda} 与 `x`{.Agda} 等同于两个元素的底层集合。它们属于 `Lset ω`{.Agda} 的成员关系沿这些等式搬运。
<!--ja-->
展開した場合には、順序対の単射性 `pr-inj`{.Agda} が、端点 `y`{.Agda} と `x`{.Agda} を二つの要素の基礎となる集合と同一視する。それらが `Lset ω`{.Agda} に属することは、この等式に沿って運ばれる。
<!--/-->

```agda
  (λ o a b q _ → subst (λ w → w ∈ᵗ Lset ω) (sym (pr-inj q .fst)) (a .snd)
               , subst (λ w → w ∈ᵗ Lset ω) (sym (pr-inj q .snd)) (b .snd))
```

<!--en-->
It remains to show that the pair is related. This is the claim `rel`{.Agda}, which uses the representation of `Rω`{.Agda} given by `specω`{.Agda}.
<!--zh-->
还需要证明这个有序对是相关的。这就是断言 `rel`{.Agda}，它用到 `specω`{.Agda} 给出的 `Rω`{.Agda} 的表示。
<!--ja-->
残るのは、この対が関係づけられていることの証明である。これが主張 `rel`{.Agda} で、`specω`{.Agda} が与える `Rω`{.Agda} の表現を使う。
<!--/-->

```agda
  rel
  where
```

<!--en-->
The pair belongs to `Rω`{.Agda} by hypothesis, once the plain ordered pair of the underlying sets is identified with the internal pair of the constructible sets by `prʟ-fst`{.Agda}. The specification of `Rω`{.Agda} applied to that internal pair then gives the relatedness.
<!--zh-->
由假设，这个有序对属于 `Rω`{.Agda}，只需先用 `prʟ-fst`{.Agda} 把底层集合的普通有序对等同于可构造集合的内部有序对。再把 `Rω`{.Agda} 的规格作用于该内部有序对，便得到相关性。
<!--ja-->
この対は仮定により `Rω`{.Agda} に属する。そのために、基礎となる集合の通常の順序対を、構成可能集合の内部の順序対と `prʟ-fst`{.Agda} で同一視する。次に `Rω`{.Agda} の仕様をその内部の順序対に適用すると、関係づけられていることが従う。
<!--/-->

```agda
  rel : ⟨ Related ω (pr (y .fst) (x .fst)) ⟩♯
  rel = subst (λ w → ⟨ Related ω w ⟩♯) (prʟ-fst y x)
    (specω (prʟ y x) .fst
      (subst (λ w → w ∈ᵗ Rω .fst) (sym (prʟ-fst y x)) h))
```

<!--en-->
The order-type construction is instantiated at `Lω`{.Agda}, `Rω`{.Agda} and the endpoint condition `Rsub`{.Agda}. We use its small type of indices `Dom`{.Agda}, the relation `≺`{.Agda} on indices, which holds when the pair of the named members belongs to `Rω`{.Agda}, the translations `≺-in`{.Agda} and `≺-out`{.Agda} between `≺`{.Agda} and membership in `Rω`{.Agda}, its propositionality `isProp≺`{.Agda} and nullness `null≺`{.Agda}, and the module `Conjuncts`{.Agda} that carries out the collapse.
<!--zh-->
序型的构造在 `Lω`{.Agda}、`Rω`{.Agda} 与端点条件 `Rsub`{.Agda} 处实例化。我们用到它的小指标类型 `Dom`{.Agda}；指标上的关系 `≺`{.Agda}，当所命名元素的有序对属于 `Rω`{.Agda} 时成立；`≺`{.Agda} 与属于 `Rω`{.Agda} 之间的转换 `≺-in`{.Agda} 与 `≺-out`{.Agda}；它的命题性 `isProp≺`{.Agda} 与零化性 `null≺`{.Agda}；以及执行塌缩的模块 `Conjuncts`{.Agda}。
<!--ja-->
順序型の構成を `Lω`{.Agda}、`Rω`{.Agda}、端点の条件 `Rsub`{.Agda} で具体化する。使うのは、添字の小さな型 `Dom`{.Agda}、名指された要素の順序対が `Rω`{.Agda} に属するときに成り立つ添字上の関係 `≺`{.Agda}、`≺`{.Agda} と `Rω`{.Agda} への帰属の間の変換 `≺-in`{.Agda} と `≺-out`{.Agda}、その命題性 `isProp≺`{.Agda} と零化性 `null≺`{.Agda}、そして崩壊を実行するモジュール `Conjuncts`{.Agda} である。
<!--/-->

```agda
module OT = Code Lω Rω Rsub using ( module Conjuncts; Dom; _≺_; isProp≺; ≺-in; ≺-out; null≺ )
```

<!--en-->
**Definition** (`Wω`{.Agda}) The canonical well-order of the stage, a relation of the metatheory on the members of `Lset ω`{.Agda}, is carried to the small type of indices of `Lset ω`{.Agda}. The result is a strict well-order `SWO♯`{.Agda}, a relation with trichotomy, transitivity and well-foundedness stated for sheaves.
<!--zh-->
**定义** (`Wω`{.Agda}) 该层的典范良序是元理论中关于 `Lset ω`{.Agda} 的元素的关系，把它搬到 `Lset ω`{.Agda} 的小指标类型上。结果是严格良序 `SWO♯`{.Agda}，这是一个关系，其三分律、传递性与良基性都针对[层]{.term-ref #sheaf}陈述。
<!--ja-->
**定義** (`Wω`{.Agda}) 段階の標準的な整列順序は、`Lset ω`{.Agda} の要素の上のメタ理論の関係であり、それを `Lset ω`{.Agda} の添字の小さな型へ運ぶ。結果は狭義整列順序 `SWO♯`{.Agda} であり、三分律、推移性、整礎性が層について述べられた関係である。
<!--/-->

```agda
Wω : SWO♯ ⟪ Lset ω ⟫
Wω = carry (Lset ω) (orderAt ω ω-ord)
```

<!--en-->
We write `a <ω b`{.Agda} for the comparison of this well-order on indices.
<!--zh-->
我们用 `a <ω b`{.Agda} 记这个良序对指标的比较。
<!--ja-->
この整列順序による添字の比較を `a <ω b`{.Agda} と書く。
<!--/-->

```agda
open SWO♯ Wω using () renaming ( _<∙_ to _<ω_ )
```

<!--en-->
**Lemma** (`≺→<`{.Agda}) The internal relation `≺`{.Agda} implies the comparison `<ω`{.Agda}. By `≺-out`{.Agda}, `a ≺ b`{.Agda} gives the membership of the pair in `Rω`{.Agda}, and `ixRel-rep`{.Agda} reads that membership as the comparison of the host order.
<!--zh-->
**引理** (`≺→<`{.Agda}) 内部关系 `≺`{.Agda} 蕴含比较 `<ω`{.Agda}。由 `≺-out`{.Agda}，`a ≺ b`{.Agda} 给出有序对属于 `Rω`{.Agda}，而 `ixRel-rep`{.Agda} 把这个成员关系读作宿主序的比较。
<!--ja-->
**補題** (`≺→<`{.Agda}) 内部の関係 `≺`{.Agda} は比較 `<ω`{.Agda} を含意する。`≺-out`{.Agda} により `a ≺ b`{.Agda} は順序対の `Rω`{.Agda} への帰属を与え、`ixRel-rep`{.Agda} がその帰属をホストの順序の比較として読む。
<!--/-->

```agda
≺→< : (a b : OT.Dom) → a OT.≺ b → a <ω b
≺→< a b k = ixRel-rep ω ω-ord Rω specω a b (OT.≺-out a b k)
```

<!--en-->
**Lemma** (`<→≺`{.Agda}) Conversely, a comparison `a <ω b`{.Agda} implies the internal relation. The function `ixRel-fill`{.Agda} gives the membership of the pair in `Rω`{.Agda}, and `≺-in`{.Agda} turns it into `a ≺ b`{.Agda}.
<!--zh-->
**引理** (`<→≺`{.Agda}) 反过来，比较 `a <ω b`{.Agda} 蕴含内部关系。`ixRel-fill`{.Agda} 给出有序对属于 `Rω`{.Agda}，`≺-in`{.Agda} 把它变成 `a ≺ b`{.Agda}。
<!--ja-->
**補題** (`<→≺`{.Agda}) 逆に、比較 `a <ω b`{.Agda} は内部の関係を含意する。`ixRel-fill`{.Agda} が順序対の `Rω`{.Agda} への帰属を与え、`≺-in`{.Agda} がそれを `a ≺ b`{.Agda} に変える。
<!--/-->

```agda
<→≺ : (a b : OT.Dom) → a <ω b → a OT.≺ b
<→≺ a b k = OT.≺-in a b (ixRel-fill ω ω-ord Rω specω a b k)
```

<!--en-->
The two conversions let the order laws of the host relation pass to the internal one. Well-foundedness of `≺`{.Agda} is stated through the sheafified accessibility of `≺`{.Agda} at the level `ℓ`{.Agda}, which we name `WD`{.Agda}.
<!--zh-->
这两个转换使宿主关系的序定律可以传给内部关系。`≺`{.Agda} 的良基性通过 `≺`{.Agda} 在等级 `ℓ`{.Agda} 上的[层化可及性]{.term-ref #sheafified-accessibility}来陈述，我们把它记作 `WD`{.Agda}。
<!--ja-->
この二つの変換により、ホストの関係の順序の法則を内部の関係へ渡せる。`≺`{.Agda} の整礎性は、レベル `ℓ`{.Agda} での `≺`{.Agda} の[層化された到達可能性]{.term-ref #sheafified-accessibility}によって述べられ、それを `WD`{.Agda} と名付ける。
<!--/-->

```agda
private module WD = Sheafified OT._≺_ ℓ
```

<!--en-->
`-- perf:` `wfω`{.Agda} transfers the well-founded order along `≺→<`{.Agda}, and it is sealed together with `transω`{.Agda} and `triω`{.Agda}, in the same way as the well-foundedness proof of the collapse in the cardinal square law.

**Theorem** (`wfω`{.Agda}) The relation `≺`{.Agda} is well founded in the sheafified sense. We prove, by induction along the well-founded host order `<ω`{.Agda}, that every index `n`{.Agda} has accessibility evidence for `≺`{.Agda}.
<!--zh-->
`-- perf:` `wfω`{.Agda} 沿 `≺→<`{.Agda} 传递良基的序，它与 `transω`{.Agda}、`triω`{.Agda} 一起封装，方式与基数平方律中塌缩的良基性证明相同。

**定理** (`wfω`{.Agda}) 关系 `≺`{.Agda} 在层化的意义下是良基的。我们沿良基的宿主序 `<ω`{.Agda} 归纳，证明每个指标 `n`{.Agda} 都有关于 `≺`{.Agda} 的可及性证据。
<!--ja-->
`-- perf:` `wfω`{.Agda} は整礎な順序を `≺→<`{.Agda} に沿って移すものであり、`transω`{.Agda}、`triω`{.Agda} とともに封じてある。基数の平方律における崩壊の整礎性の証明と同じ扱いである。

**定理** (`wfω`{.Agda}) 関係 `≺`{.Agda} は層化の意味で整礎である。整礎なホストの順序 `<ω`{.Agda} に沿った帰納法により、各添字 `n`{.Agda} が `≺`{.Agda} についての到達可能性の証拠をもつことを示す。
<!--/-->

```agda
opaque
  wfω : WD.WellFounded♯
```

<!--en-->
**Proof** The induction principle for sheafified accessibility along `<ω`{.Agda} applies to a family of null propositions. The family is the accessibility evidence `WD.Acc♯ n`{.Agda} for `≺`{.Agda}, and the induction step is the local function `step`{.Agda}.
<!--zh-->
**证明** 沿 `<ω`{.Agda} 的层化可及性的归纳原理适用于一族零化命题。这一族就是关于 `≺`{.Agda} 的可及性证据 `WD.Acc♯ n`{.Agda}，归纳步就是局部函数 `step`{.Agda}。
<!--ja-->
**証明** `<ω`{.Agda} に沿った層化された到達可能性の帰納原理は、零化命題の族に適用できる。この族は `≺`{.Agda} についての到達可能性の証拠 `WD.Acc♯ n`{.Agda} であり、帰納段階は局所関数 `step`{.Agda} である。
<!--/-->

```agda
  wfω = Sheafified.induction _<ω_ ℓ (SWO♯.wf∙ Wω) Z nZ step
    where
```

<!--en-->
The family is `WD.Acc♯ n`{.Agda} for the relation `≺`{.Agda}, a proposition, with values in the universe one level above `ℓ`{.Agda}.
<!--zh-->
这一族是关系 `≺`{.Agda} 的 `WD.Acc♯ n`{.Agda}，是命题，取值于比 `ℓ`{.Agda} 高一级的宇宙。
<!--ja-->
この族は関係 `≺`{.Agda} についての `WD.Acc♯ n`{.Agda} であり、命題で、`ℓ`{.Agda} より一つ上の宇宙に値をとる。
<!--/-->

```agda
    Z : OT.Dom → hProp (ℓ-suc ℓ)
    Z n = WD.Acc♯ n , WD.isPropAcc♯
```

<!--en-->
Each member of the family is a null proposition, which the sheafified accessibility proves directly as `WD.nullAcc♯`{.Agda}.
<!--zh-->
这一族的每个成员都是零化命题，层化可及性直接证明了这一点，即 `WD.nullAcc♯`{.Agda}。
<!--ja-->
この族の各成員は零化命題であり、層化された到達可能性がこれを `WD.nullAcc♯`{.Agda} として直接証明する。
<!--/-->

```agda
    nZ : (n : OT.Dom) → isNull ℓ (Z n)
    nZ n = WD.nullAcc♯ n
```

<!--en-->
The induction step builds `WD.Acc♯ n`{.Agda} by the constructor `WD.acc`{.Agda} from the evidence of the `≺`{.Agda}-predecessors. Each `≺`{.Agda}-predecessor is first converted to a `<ω`{.Agda}-predecessor by `≺→<`{.Agda}, and the induction hypothesis then applies.
<!--zh-->
归纳步用构造子 `WD.acc`{.Agda} 由 `≺`{.Agda} 的各前驱的证据构造 `WD.Acc♯ n`{.Agda}。每个 `≺`{.Agda} 前驱先由 `≺→<`{.Agda} 转换为 `<ω`{.Agda} 前驱，然后归纳假设适用。
<!--ja-->
帰納段階は、`≺`{.Agda} の各前者の証拠から構成子 `WD.acc`{.Agda} で `WD.Acc♯ n`{.Agda} を作る。各 `≺`{.Agda} の前者は、まず `≺→<`{.Agda} で `<ω`{.Agda} の前者に変換され、そのうえで帰納法の仮定が適用される。
<!--/-->

```agda
    step : (n : OT.Dom) → ((m : OT.Dom) → m <ω n → ⟨ Z m ⟩) → ⟨ Z n ⟩
    step n ih = WD.acc (λ n' k → ih n' (≺→< n' n k))
```

<!--en-->
**Lemma** (`transω`{.Agda}) The relation `≺`{.Agda} is transitive. Both hypotheses are converted to the host order by `≺→<`{.Agda}, composed there by the transitivity of the well-order, and converted back by `<→≺`{.Agda}.
<!--zh-->
**引理** (`transω`{.Agda}) 关系 `≺`{.Agda} 是传递的。两个假设由 `≺→<`{.Agda} 转换到宿主序，在那里由良序的传递性复合，再由 `<→≺`{.Agda} 转换回来。
<!--ja-->
**補題** (`transω`{.Agda}) 関係 `≺`{.Agda} は推移的である。二つの仮定を `≺→<`{.Agda} でホストの順序に変換し、そこで整列順序の推移性により合成し、`<→≺`{.Agda} で戻す。
<!--/-->

```agda
  transω : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
  transω {a} {b} {c} k k' =
    <→≺ a c (SWO♯.trans∙ Wω a b c (≺→< a b k) (≺→< b c k'))
```

<!--en-->
**Lemma** (`triω`{.Agda}) Any two indices `a`{.Agda} and `b`{.Agda} are, merely, either related by `≺`{.Agda} in one direction, equal, or related in the other direction. The trichotomy of the host order is a sheaf existential of the three cases, so `map♯`{.Agda} converts it.
<!--zh-->
**引理** (`triω`{.Agda}) 任意两个指标 `a`{.Agda} 与 `b`{.Agda} 仅仅是下列之一：`≺`{.Agda} 在一个方向上关联、相等，或在另一个方向上关联。宿主序的三分律是三种情形的层化存在量化，所以 `map♯`{.Agda} 可以转换它。
<!--ja-->
**補題** (`triω`{.Agda}) 任意の二つの添字 `a`{.Agda} と `b`{.Agda} は、`≺`{.Agda} で一方向に関係づけられるか、等しいか、他方向に関係づけられるかの、いずれかが単に成り立つ。ホストの順序の三分律は三つの場合の層化存在量化なので、`map♯`{.Agda} がそれを変換する。
<!--/-->

```agda
  triω : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
  triω a b = map♯ go (SWO♯.tri∙ Wω a b)
    where
```

<!--en-->
The helper `go`{.Agda} converts one of the three cases of the host trichotomy to the corresponding case for `≺`{.Agda}.
<!--zh-->
辅助函数 `go`{.Agda} 把宿主三分律的三种情形之一转换为 `≺`{.Agda} 的相应情形。
<!--ja-->
補助関数 `go`{.Agda} は、ホストの三分律の三つの場合の一つを、`≺`{.Agda} の対応する場合に変換する。
<!--/-->

```agda
    go : TriW (a <ω b) (a ≡ b) (b <ω a)
       → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
```

<!--en-->
The three cases are the less-than, the equality and the greater-than outcomes of the host trichotomy. Each is converted by `<→≺`{.Agda}, with the arguments swapped in the third case.
<!--zh-->
这三种情形是宿主三分律的小于、相等与大于。每一种由 `<→≺`{.Agda} 转换，第三种情形交换两个自变元。
<!--ja-->
三つの場合は、ホストの三分律の「より小さい」「等しい」「より大きい」である。それぞれ `<→≺`{.Agda} で変換し、三つ目の場合は引数を入れ替える。
<!--/-->

```agda
    go (lt h) = inl (<→≺ a b h)
    go (eq e) = inr (inl e)
    go (gt h) = inr (inr (<→≺ b a h))
```

<!--en-->
Well-foundedness and transitivity are the hypotheses of the collapse. The module `C`{.Agda} opens the collapse `col`{.Agda} of the indices onto ordinals and its basic laws: `col-ord`{.Agda} says that every value is an ordinal, and `col-out`{.Agda} says that every member of `col p`{.Agda} comes, as a sheaf existential, from a predecessor of `p`{.Agda}. It also opens the table `colTable`{.Agda} of the collapse, the set `otL`{.Agda} of its values, and the outward reading `otL-out`{.Agda} of membership in `otL`{.Agda}. Trichotomy adds injectivity: the module `I`{.Agda} gives the collapse injectivity `col-inj`{.Agda} and the coded injection `code`{.Agda} of the table.
<!--zh-->
良基性与传递性是塌缩的假设。模块 `C`{.Agda} 打开指标到序数的塌缩 `col`{.Agda} 及其基本定律：`col-ord`{.Agda} 说每个取值都是序数，`col-out`{.Agda} 说 `col p`{.Agda} 的每个元素都在层化存在量化的意义下来自 `p`{.Agda} 的某个前驱。它还打开塌缩的表 `colTable`{.Agda}、其取值之集 `otL`{.Agda}，以及属于 `otL`{.Agda} 的外向读法 `otL-out`{.Agda}。三分律带来单射性：模块 `I`{.Agda} 给出塌缩的单射性 `col-inj`{.Agda} 与该表的编码单射 `code`{.Agda}。
<!--ja-->
整礎性と推移性が崩壊の仮定である。モジュール `C`{.Agda} は、添字から順序数への崩壊 `col`{.Agda} とその基本法則を開く。`col-ord`{.Agda} はすべての値が順序数であることを述べ、`col-out`{.Agda} は `col p`{.Agda} のどの要素も、層化存在量化の意味で、`p`{.Agda} の前者に由来することを述べる。さらに崩壊の表 `colTable`{.Agda}、その値の集合 `otL`{.Agda}、`otL`{.Agda} への帰属の外向きの読み `otL-out`{.Agda} も開く。三分律が単射性を加える。モジュール `I`{.Agda} は崩壊の単射性 `col-inj`{.Agda} と、表の符号化された単射 `code`{.Agda} を与える。
<!--/-->

```agda
module C = OT.Conjuncts wfω transω using ( module Inj; col; col-ord; col-out; colTable; otL; otL-out )
module I = C.Inj triω using ( code; col-inj )
```

<!--en-->
## Predecessor segments are finite

Why is every collapse value in `ω`{.Agda}? A point `p`{.Agda} of `Lset ω`{.Agda} is born at a stage below `ω`{.Agda}. Its predecessors in the stage order were born no later, and they all belong to the stage indexed by the successor of the birth stage of `p`{.Agda}. That is a finite stage, and the collapse value of `p`{.Agda} consists of the collapse values of these predecessors. If the value contained all of `ω`{.Agda}, each element of `ω`{.Agda} would be the value of a unique predecessor, and naming the predecessors would inject `ω`{.Agda} into the finite stage. This section prepares the bound; the next one carries out the argument.

The order of `Lset ω`{.Agda} is the order of the family of local orders over the stages below `ω`{.Agda}. We name the pieces of the family that we need: the comparison `Before`{.Agda} of two members, which is lexicographic in the birth stage and the local order, its truth value `famRel`{.Agda}, and the birth stage `bornAt`{.Agda} of a member packaged as a member of `ω`{.Agda}.
<!--zh-->
## 前驱段是有限的

为什么每个塌缩值都在 `ω`{.Agda} 中？`Lset ω`{.Agda} 的点 `p`{.Agda} 诞生于 `ω`{.Agda} 之下的某一层。它在层序中的前驱诞生得不晚于它，并且都属于以 `p`{.Agda} 的诞生层的后继为指标的层。这是一个有限层，而 `p`{.Agda} 的塌缩值由这些前驱的塌缩值组成。若该值含有整个 `ω`{.Agda}，则 `ω`{.Agda} 的每个元素都是唯一一个前驱的值，给前驱命名就会把 `ω`{.Agda} 单射到这个有限层。本节为这个界做准备，下一节完成论证。

`Lset ω`{.Agda} 的序是 `ω`{.Agda} 之下各层上局部序之族的序。我们给所需要的族的各部分命名：两个元素的比较 `Before`{.Agda}，它按诞生层和局部序作字典式比较；它的真值 `famRel`{.Agda}；以及打包为 `ω`{.Agda} 的元素的元素诞生层 `bornAt`{.Agda}。
<!--ja-->
## 前者の切片は有限である

すべての崩壊値が `ω`{.Agda} に属すのはなぜか。`Lset ω`{.Agda} の点 `p`{.Agda} は `ω`{.Agda} より下のある段階で生まれる。段階順序での `p`{.Agda} の前者はそれより遅くない時期に生まれ、すべて `p`{.Agda} の誕生段階の後者で添字づけられた段階に属す。これは有限段階であり、`p`{.Agda} の崩壊値はこれらの前者の崩壊値からなる。もしその値が `ω`{.Agda} 全体を含むなら、`ω`{.Agda} の各要素はただ一つの前者の値になり、前者に名前を付けることで `ω`{.Agda} がこの有限段階に単射される。この節は上界を用意し、次の節が議論を完成させる。

`Lset ω`{.Agda} の順序は、`ω`{.Agda} より下の各段階の上の局所的な順序の族の順序である。必要な族の部品に名前を付ける。二つの要素の比較 `Before`{.Agda} (誕生段階と局所的な順序についての辞書式)、その真理値 `famRel`{.Agda}、`ω`{.Agda} の要素として包んだ要素の誕生段階 `bornAt`{.Agda} である。
<!--/-->

```agda
private module F = Family ω (λ δ _ → orderData δ) ω-ord using ( Before; famRel; bornAt )
```

<!--en-->
**Lemma** (`unfoldω`{.Agda}) At `ω`{.Agda}, the host order of the stage is the relation `famRel`{.Agda} of the family: the underlying types of the comparison are equal. The proof unfolds the order data at `ω`{.Agda}, by `orderData-step`{.Agda}, and then unfolds the step relation of the family, by `famStep-rel`{.Agda}.
<!--zh-->
**引理** (`unfoldω`{.Agda}) 在 `ω`{.Agda} 处，该层的宿主序就是族的关系 `famRel`{.Agda}：比较的底层类型相等。证明先由 `orderData-step`{.Agda} 展开 `ω`{.Agda} 处的次序数据，再由 `famStep-rel`{.Agda} 展开族的步骤关系。
<!--ja-->
**補題** (`unfoldω`{.Agda}) `ω`{.Agda} では、段階のホストの順序は族の関係 `famRel`{.Agda} である。比較の基礎型が等しい。証明は、まず `orderData-step`{.Agda} で `ω`{.Agda} での順序のデータを展開し、次に `famStep-rel`{.Agda} で族の段階の関係を展開する。
<!--/-->

```agda
private
  unfoldω : (a b : MemOf (Lset ω))
          → relOf (orderAt ω ω-ord) a b ≡ ⟨ F.famRel a b ⟩♯
```

<!--en-->
The two unfoldings are composed.
<!--zh-->
两次展开复合起来。
<!--ja-->
二つの展開を合成する。
<!--/-->

```agda
  unfoldω a b = cong (λ z → ⟨ (z ω-ord) .fst a b ⟩♯) (orderData-step ω)
    ∙ cong (λ R → ⟨ R a b ⟩♯) (famStep-rel ω (λ δ _ → orderData δ) ω-ord)
```

<!--en-->
**Definition** (`bAt`{.Agda}) The birth stage of a member is read as a set of the hierarchy.
<!--zh-->
**定义** (`bAt`{.Agda}) 元素的诞生层被读作[层级]{.term-ref #hierarchy}的集合。
<!--ja-->
**定義** (`bAt`{.Agda}) 要素の誕生段階を階層の集合として読む。
<!--/-->

```agda
  bAt : MemOf (Lset ω) → V♯
  bAt a = F.bornAt a .fst
```

<!--en-->
**Lemma** (`bAt∈ω`{.Agda}) Every birth stage belongs to `ω`{.Agda}, because it was packaged as a member of `ω`{.Agda}.
<!--zh-->
**引理** (`bAt∈ω`{.Agda}) 每个诞生层都属于 `ω`{.Agda}，因为它被打包为 `ω`{.Agda} 的元素。
<!--ja-->
**補題** (`bAt∈ω`{.Agda}) どの誕生段階も `ω`{.Agda} に属す。`ω`{.Agda} の要素として包まれているからである。
<!--/-->

```agda
  bAt∈ω : (a : MemOf (Lset ω)) → bAt a ∈ᵗ ω
  bAt∈ω a = F.bornAt a .snd
```

<!--en-->
**Lemma** (`bAt-ord`{.Agda}) Every birth stage is an ordinal, since it is a member of the ordinal `ω`{.Agda}, and members of ordinals are ordinals.
<!--zh-->
**引理** (`bAt-ord`{.Agda}) 每个诞生层都是序数，因为它是序数 `ω`{.Agda} 的元素，而序数的元素是序数。
<!--ja-->
**補題** (`bAt-ord`{.Agda}) どの誕生段階も順序数である。順序数 `ω`{.Agda} の要素であり、順序数の要素は順序数だからである。
<!--/-->

```agda
  bAt-ord : (a : MemOf (Lset ω)) → IsOrd (bAt a)
  bAt-ord a = mem-ord {A = ω} ω-ord (bAt a) (bAt∈ω a)
```

<!--en-->
**Lemma** (`self-at`{.Agda}) A member of `Lset ω`{.Agda} belongs to the stage indexed by the successor of its own birth stage. This is `birth-mem`{.Agda}, applied to the constructibility of the member that its membership in `Lset ω`{.Agda} supplies.
<!--zh-->
**引理** (`self-at`{.Agda}) `Lset ω`{.Agda} 的元素属于以它自己诞生层的后继为指标的层。这是 `birth-mem`{.Agda}，作用于该元素属于 `Lset ω`{.Agda} 所给出的可构造性。
<!--ja-->
**補題** (`self-at`{.Agda}) `Lset ω`{.Agda} の要素は、自分自身の誕生段階の後者で添字づけられた段階に属す。これは `birth-mem`{.Agda} を、`Lset ω`{.Agda} への帰属が与える要素の構成可能性に適用したものである。
<!--/-->

```agda
  self-at : (a : MemOf (Lset ω)) → a .fst ∈ᵗ Lset (sucV (bAt a))
  self-at a = birth-mem (a .fst) (Lset→isL ω ω-ord (a .fst) (a .snd))
```

<!--en-->
**Lemma** (`step-bound`{.Agda}) If a member `a`{.Agda} precedes a member `b`{.Agda} in the family order, then `a`{.Agda} belongs to the stage indexed by the successor of the birth stage of `b`{.Agda}. The family relation is a sheaf existential of `Before`{.Agda}, and the goal is a membership truth value, so `recΩ`{.Agda} opens it into the lexicographic comparison.
<!--zh-->
**引理** (`step-bound`{.Agda}) 若元素 `a`{.Agda} 在族的序中先于元素 `b`{.Agda}，则 `a`{.Agda} 属于以 `b`{.Agda} 的诞生层的后继为指标的层。族的关系是 `Before`{.Agda} 的层化存在量化，而目标是成员关系的真值，所以 `recΩ`{.Agda} 把它打开为字典式的比较。
<!--ja-->
**補題** (`step-bound`{.Agda}) 要素 `a`{.Agda} が族の順序で要素 `b`{.Agda} に先行するなら、`a`{.Agda} は `b`{.Agda} の誕生段階の後者で添字づけられた段階に属す。族の関係は `Before`{.Agda} の層化存在量化であり、ゴールは帰属の真理値なので、`recΩ`{.Agda} がそれを辞書式の比較へ開く。
<!--/-->

```agda
  step-bound : (a b : MemOf (Lset ω)) → ⟨ F.famRel a b ⟩♯
             → a .fst ∈ᵗ Lset (sucV (bAt b))
```

<!--en-->
**Proof** The helper `go`{.Agda} treats the two summands of `Before`{.Agda}.
<!--zh-->
**证明** 辅助函数 `go`{.Agda} 处理 `Before`{.Agda} 的两个加项。
<!--ja-->
**証明** 補助関数 `go`{.Agda} が `Before`{.Agda} の二つの直和成分を扱う。
<!--/-->

```agda
  step-bound a b = recΩ {X = F.Before a b} (a .fst ∈ Lset (sucV (bAt b))) go
    where
```

<!--en-->
The helper takes a comparison of the two kinds, and the claim is again a membership truth value.
<!--zh-->
这个辅助函数接收两类比较之一，断言仍是成员关系的真值。
<!--ja-->
この補助関数は二種類の比較のいずれかを受け取り、主張はやはり帰属の真理値である。
<!--/-->

```agda
    go : F.Before a b → a .fst ∈ᵗ Lset (sucV (bAt b))
```

<!--en-->
In the first summand, the birth stage of `a`{.Agda} belongs to the birth stage of `b`{.Agda}. For ordinals, `suc∈or≡`{.Agda} then gives, as a sheaf existential, that the successor of the birth stage of `a`{.Agda} either belongs to the birth stage of `b`{.Agda} or equals it. The goal is a truth value, so `recΩ`{.Agda} opens this alternative into the helper `raise`{.Agda}.
<!--zh-->
在第一个加项里，`a`{.Agda} 的诞生层属于 `b`{.Agda} 的诞生层。对序数，`suc∈or≡`{.Agda} 随后在层化存在量化的意义下给出：`a`{.Agda} 的诞生层的后继或者属于 `b`{.Agda} 的诞生层，或者与之相等。目标是真值，所以 `recΩ`{.Agda} 把这个选择打开到辅助函数 `raise`{.Agda}。
<!--ja-->
第一の直和成分では、`a`{.Agda} の誕生段階が `b`{.Agda} の誕生段階に属す。順序数については、`suc∈or≡`{.Agda} が、層化存在量化の意味で、`a`{.Agda} の誕生段階の後者が `b`{.Agda} の誕生段階に属すか、それに等しいかのいずれかであることを与える。ゴールは真理値なので、`recΩ`{.Agda} がこの選択肢を補助関数 `raise`{.Agda} へ開く。
<!--/-->

```agda
    go (inl h) = recΩ (a .fst ∈ Lset (sucV (bAt b))) raise
      (suc∈or≡ (bAt a) (bAt b) (bAt-ord a) (bAt-ord b) h)
      where
```

<!--en-->
The helper `raise`{.Agda} moves the known membership of `a`{.Agda} in the stage of its own successor birth stage up to the stage indexed by the successor of the birth stage of `b`{.Agda}.
<!--zh-->
辅助函数 `raise`{.Agda} 把已知的「`a`{.Agda} 属于其自身诞生层后继所对应的层」上移到以 `b`{.Agda} 的诞生层的后继为指标的层。
<!--ja-->
補助関数 `raise`{.Agda} は、`a`{.Agda} が自分自身の誕生段階の後者の段階に属すという既知の事実を、`b`{.Agda} の誕生段階の後者で添字づけられた段階へ引き上げる。
<!--/-->

```agda
      raise : (sucV (bAt a) ∈ᵗ bAt b) ⊎ (sucV (bAt a) ≡ bAt b)
            → a .fst ∈ᵗ Lset (sucV (bAt b))
```

<!--en-->
If the successor belongs to the birth stage of `b`{.Agda}, it belongs to the successor of that stage, so stage monotonicity `Lset-mono`{.Agda} carries `a`{.Agda} up.
<!--zh-->
若该后继属于 `b`{.Agda} 的诞生层，则它属于该层的后继，于是层的单调性 `Lset-mono`{.Agda} 把 `a`{.Agda} 上移。
<!--ja-->
その後者が `b`{.Agda} の誕生段階に属すなら、それはその段階の後者に属すので、段階の単調性 `Lset-mono`{.Agda} が `a`{.Agda} を引き上げる。
<!--/-->

```agda
      raise (inl k) = Lset-mono {α = sucV (bAt b)} {β = sucV (bAt a)}
        (∈sucV-inl {x = bAt b} {z = sucV (bAt a)} k) (self-at a)
```

<!--en-->
If the successor equals the birth stage of `b`{.Agda}, then it belongs to the successor of the birth stage of `b`{.Agda} because every set belongs to its own successor. Stage monotonicity applies again.
<!--zh-->
若该后继等于 `b`{.Agda} 的诞生层，则它属于 `b`{.Agda} 的诞生层的后继，因为每个集合都属于它自己的后继。层的单调性再次适用。
<!--ja-->
その後者が `b`{.Agda} の誕生段階に等しいなら、すべての集合は自分自身の後者に属すので、それは `b`{.Agda} の誕生段階の後者に属す。段階の単調性が再び適用される。
<!--/-->

```agda
      raise (inr e) = Lset-mono {α = sucV (bAt b)} {β = sucV (bAt a)}
        (subst (λ w → sucV (bAt a) ∈ᵗ sucV w) e (self∈sucV (sucV (bAt a))))
        (self-at a)
```

<!--en-->
In the second summand, the birth stages are equal, and the witness of the local order contains the membership of `a`{.Agda} in the successor of their common birth stage. Transport along the equation of the birth stages gives the claim.
<!--zh-->
在第二个加项里，两个诞生层相等，局部序的见证含有「`a`{.Agda} 属于它们的共同诞生层的后继」。沿诞生层的等式搬运，便得到断言。
<!--ja-->
第二の直和成分では、誕生段階が等しく、局所的な順序の証人が、共通の誕生段階の後者への `a`{.Agda} の帰属を含む。誕生段階の等式に沿って運ぶと、主張が従う。
<!--/-->

```agda
    go (inr (e , u)) =
      subst (λ w → a .fst ∈ᵗ Lset (sucV w)) (sym e) (u .fst)
```

<!--en-->
**Definition** (`atIx`{.Agda}) An index of the presentation of `Lset ω`{.Agda} is a member of `Lset ω`{.Agda}: the named set together with the proof of membership.
<!--zh-->
**定义** (`atIx`{.Agda}) `Lset ω`{.Agda} 的呈现的指标是 `Lset ω`{.Agda} 的元素：所命名的集合连同属于的证明。
<!--ja-->
**定義** (`atIx`{.Agda}) `Lset ω`{.Agda} の提示の添字は `Lset ω`{.Agda} の要素である。名指された集合と、帰属の証明の組である。
<!--/-->

```agda
  atIx : OT.Dom → MemOf (Lset ω)
  atIx m = ⟪ Lset ω ⟫↪ m , member (Lset ω) m
```

<!--en-->
**Definition** (`gOf`{.Agda}) The guard of an index `p`{.Agda} is the successor of the birth stage of the member that `p`{.Agda} names. The stage `Lset (gOf p)`{.Agda} will contain every predecessor of `p`{.Agda}.
<!--zh-->
**定义** (`gOf`{.Agda}) 指标 `p`{.Agda} 的守卫是 `p`{.Agda} 所命名的元素的诞生层的后继。层 `Lset (gOf p)`{.Agda} 将含有 `p`{.Agda} 的每个前驱。
<!--ja-->
**定義** (`gOf`{.Agda}) 添字 `p`{.Agda} の番人とは、`p`{.Agda} が名指す要素の誕生段階の後者である。段階 `Lset (gOf p)`{.Agda} が `p`{.Agda} のすべての前者を含むことになる。
<!--/-->

```agda
  gOf : OT.Dom → V♯
  gOf p = sucV (bAt (atIx p))
```

<!--en-->
**Lemma** (`gOf∈ω`{.Agda}) Every guard belongs to `ω`{.Agda}, since it is the successor of a member of `ω`{.Agda}, and `ω`{.Agda} is closed under successors by `ω-limit`{.Agda}. The stage of the guard is therefore a finite stage.
<!--zh-->
**引理** (`gOf∈ω`{.Agda}) 每个守卫都属于 `ω`{.Agda}，因为它是 `ω`{.Agda} 的元素的后继，而由 `ω-limit`{.Agda}，`ω`{.Agda} 对后继封闭。所以守卫的层是有限层。
<!--ja-->
**補題** (`gOf∈ω`{.Agda}) どの番人も `ω`{.Agda} に属す。それは `ω`{.Agda} の要素の後者であり、`ω-limit`{.Agda} により `ω`{.Agda} は後者について閉じているからである。したがって番人の段階は有限段階である。
<!--/-->

```agda
  gOf∈ω : (p : OT.Dom) → gOf p ∈ᵗ ω
  gOf∈ω p = ω-limit (bAt (atIx p)) (bAt∈ω (atIx p))
```

<!--en-->
**Lemma** (`seg-bound`{.Agda}) If `r ≺ p`{.Agda}, then the set named by `r`{.Agda} belongs to the finite stage `Lset (gOf p)`{.Agda}.
<!--zh-->
**引理** (`seg-bound`{.Agda}) 若 `r ≺ p`{.Agda}，则 `r`{.Agda} 所命名的集合属于有限层 `Lset (gOf p)`{.Agda}。
<!--ja-->
**補題** (`seg-bound`{.Agda}) `r ≺ p`{.Agda} なら、`r`{.Agda} が名指す集合は有限段階 `Lset (gOf p)`{.Agda} に属す。
<!--/-->

```agda
  seg-bound : (p r : OT.Dom) → r OT.≺ p
            → ⟪ Lset ω ⟫↪ r ∈ᵗ Lset (gOf p)
```

<!--en-->
**Proof** Convert `r ≺ p`{.Agda} to the host comparison by `≺→<`{.Agda}, move it along `unfoldω`{.Agda} to the family relation, and apply `step-bound`{.Agda} to the members named by `r`{.Agda} and `p`{.Agda}.
<!--zh-->
**证明** 由 `≺→<`{.Agda} 把 `r ≺ p`{.Agda} 转换为宿主序的比较，沿 `unfoldω`{.Agda} 搬到族的关系，再对 `r`{.Agda} 与 `p`{.Agda} 所命名的元素应用 `step-bound`{.Agda}。
<!--ja-->
**証明** `≺→<`{.Agda} で `r ≺ p`{.Agda} をホストの比較に変換し、`unfoldω`{.Agda} に沿って族の関係へ運び、`r`{.Agda} と `p`{.Agda} が名指す要素に `step-bound`{.Agda} を適用する。
<!--/-->

```agda
  seg-bound p r k =
    step-bound (atIx r) (atIx p) (transport (unfoldω (atIx r) (atIx p)) (≺→< r p k))
```

<!--en-->
**Definition** (`SegP`{.Agda}) For an index `p`{.Agda} and a set `b`{.Agda}, a predecessor segment of `p`{.Agda} at `b`{.Agda} is a predecessor `r ≺ p`{.Agda} whose collapse value is `b`{.Agda}. It is a proposition, a pair of the proposition `r ≺ p`{.Agda} and an equation in the hierarchy.
<!--zh-->
**定义** (`SegP`{.Agda}) 对指标 `p`{.Agda} 与集合 `b`{.Agda}，`p`{.Agda} 在 `b`{.Agda} 处的前驱段，是一个塌缩值为 `b`{.Agda} 的前驱 `r ≺ p`{.Agda}。它是命题，是命题 `r ≺ p`{.Agda} 与[层级]{.term-ref #hierarchy}中的一个等式所成的对。
<!--ja-->
**定義** (`SegP`{.Agda}) 添字 `p`{.Agda} と集合 `b`{.Agda} に対して、`b`{.Agda} における `p`{.Agda} の前者の切片とは、崩壊値が `b`{.Agda} である前者 `r ≺ p`{.Agda} のことである。これは命題であり、命題 `r ≺ p`{.Agda} と階層の等式の組である。
<!--/-->

```agda
  SegP : OT.Dom → V♯ → OT.Dom → hProp (ℓ-suc ℓ)
  SegP p b r = ((r OT.≺ p) × (C.col r ≡ b))
             , isProp× (OT.isProp≺ r p) (trunc (C.col r) b)
```

<!--en-->
**Lemma** (`nullSeg`{.Agda}) The proposition `SegP p b r`{.Agda} is null, as the conjunction of the null proposition `r ≺ p`{.Agda} and an equation in the hierarchy, which is null by `nullPath`{.Agda}.
<!--zh-->
**引理** (`nullSeg`{.Agda}) 命题 `SegP p b r`{.Agda} 是零化命题：它是零化命题 `r ≺ p`{.Agda} 与[层级]{.term-ref #hierarchy}中的等式的合取，后者由 `nullPath`{.Agda} 是零化命题。
<!--ja-->
**補題** (`nullSeg`{.Agda}) 命題 `SegP p b r`{.Agda} は零化命題である。零化命題 `r ≺ p`{.Agda} と、`nullPath`{.Agda} により零化命題である階層の等式との連言だからである。
<!--/-->

```agda
  nullSeg : (p : OT.Dom) (b : V♯) (r : OT.Dom) → isNull ℓ (SegP p b r)
  nullSeg p b r = null∧ ℓ ((r OT.≺ p) , OT.isProp≺ r p) ((C.col r ≡ b) , trunc (C.col r) b)
    (OT.null≺ r p) (nullPath (C.col r) b)
```

<!--en-->
**Lemma** (`uniqSeg`{.Agda}) Two predecessor segments at the same set are equal, because the collapse is injective: equal collapse values give equal indices by `col-inj`{.Agda}.
<!--zh-->
**引理** (`uniqSeg`{.Agda}) 同一集合处的两个前驱段相等，因为塌缩是单射：塌缩值相等，则由 `col-inj`{.Agda} 指标相等。
<!--ja-->
**補題** (`uniqSeg`{.Agda}) 同じ集合における二つの前者の切片は等しい。崩壊が単射だからである。崩壊値が等しければ、`col-inj`{.Agda} により添字が等しい。
<!--/-->

```agda
  uniqSeg : (p : OT.Dom) (b : V♯) (r r' : OT.Dom) → ⟨ SegP p b r ⟩ → ⟨ SegP p b r' ⟩ → r ≡ r'
  uniqSeg p b r r' (_ , e) (_ , e') = I.col-inj r r' (e ∙ sym e')
```

<!--en-->
**Lemma** (`seg`{.Agda}) Every member `b`{.Agda} of the collapse value `col p`{.Agda} comes from a predecessor segment. The reading `col-out`{.Agda} gives a predecessor only as a sheaf existential, and `extract⟪⟫`{.Agda} extracts it, because segments are null and unique. The lemma is sealed.
<!--zh-->
**引理** (`seg`{.Agda}) 塌缩值 `col p`{.Agda} 的每个元素 `b`{.Agda} 都来自某个前驱段。读法 `col-out`{.Agda} 只在层化存在量化的意义下给出前驱，而因为前驱段是零化的且唯一，`extract⟪⟫`{.Agda} 把它取出。该引理是封装的。
<!--ja-->
**補題** (`seg`{.Agda}) 崩壊値 `col p`{.Agda} のどの要素 `b`{.Agda} も、前者の切片に由来する。読み `col-out`{.Agda} は前者を層化存在量化としてしか与えないが、切片が零化的で一意なので、`extract⟪⟫`{.Agda} がそれを取り出す。この補題は封じられている。
<!--/-->

```agda
  opaque
    seg : (p : OT.Dom) (b : V♯) → b ∈ᵗ C.col p → Σ[ r ∶ OT.Dom ] ⟨ SegP p b r ⟩
    seg p b h = extract⟪⟫ (Lset ω) (SegP p b) (nullSeg p b) (uniqSeg p b) (C.col-out p b h)
```

<!--en-->
## Every collapse value is finite

We now show that every collapse value belongs to `ω`{.Agda}. The ordinal trichotomy `ord-tri`{.Agda} compares the collapse value `col p`{.Agda} with `ω`{.Agda}: either `col p`{.Agda} belongs to `ω`{.Agda}, or it equals `ω`{.Agda}, or `ω`{.Agda} belongs to it. The last two cases both give the inclusion of `ω`{.Agda} in `col p`{.Agda}, and we refute that inclusion first.

**Theorem** (`col-fin`{.Agda}) Every collapse value `col p`{.Agda} belongs to `ω`{.Agda}.
<!--zh-->
## 每个塌缩值都是有限的

现在证明每个塌缩值都属于 `ω`{.Agda}。序数的三分律 `ord-tri`{.Agda} 把塌缩值 `col p`{.Agda} 与 `ω`{.Agda} 比较：或者 `col p`{.Agda} 属于 `ω`{.Agda}，或者它等于 `ω`{.Agda}，或者 `ω`{.Agda} 属于它。后两种情形都给出 `ω`{.Agda} 包含于 `col p`{.Agda}，我们先反驳这个包含。

**定理** (`col-fin`{.Agda}) 每个塌缩值 `col p`{.Agda} 都属于 `ω`{.Agda}。
<!--ja-->
## すべての崩壊値は有限である

ここで、すべての崩壊値が `ω`{.Agda} に属すことを示す。順序数の三分律 `ord-tri`{.Agda} が崩壊値 `col p`{.Agda} を `ω`{.Agda} と比べる。`col p`{.Agda} が `ω`{.Agda} に属すか、`ω`{.Agda} に等しいか、`ω`{.Agda} が `col p`{.Agda} に属すかのいずれかである。後の二つの場合はどちらも `ω`{.Agda} が `col p`{.Agda} に含まれることを与えるので、まずその包含を反駁する。

**定理** (`col-fin`{.Agda}) すべての崩壊値 `col p`{.Agda} は `ω`{.Agda} に属す。
<!--/-->

```agda
col-fin : (p : OT.Dom) → C.col p ∈ᵗ ω
```

<!--en-->
**Proof** The goal is a membership truth value, so `recΩ`{.Agda} opens the sheaf existential of the trichotomy into the helper `go`{.Agda}, which treats the three cases. The refutation of the inclusion is the local lemma `refute`{.Agda}.
<!--zh-->
**证明** 目标是成员关系的真值，所以 `recΩ`{.Agda} 把三分律的层化存在量化打开到辅助函数 `go`{.Agda}，它处理三种情形。对包含的反驳是局部引理 `refute`{.Agda}。
<!--ja-->
**証明** ゴールは帰属の真理値なので、`recΩ`{.Agda} が三分律の層化存在量化を補助関数 `go`{.Agda} へ開き、`go`{.Agda} が三つの場合を扱う。包含の反駁は局所補題 `refute`{.Agda} である。
<!--/-->

```agda
col-fin p = recΩ (C.col p ∈ ω) go (ord-tri (C.col p) (C.col-ord p) ω ω-ord)
  where
```

<!--en-->
**Lemma** (`refute`{.Agda}) It is impossible that every element of `ω`{.Agda} belongs to `col p`{.Agda}. Assume it, with the inclusion `sub`{.Agda}. We use `no-inj-fin`{.Agda} for the guard of `p`{.Agda}, a finite stage, so it suffices to build an injective function `f`{.Agda} from the presentation of `ω`{.Agda} into the presentation of `Lset (gOf p)`{.Agda}.
<!--zh-->
**引理** (`refute`{.Agda}) 不可能 `ω`{.Agda} 的每个元素都属于 `col p`{.Agda}。假设有这个包含 `sub`{.Agda}。我们对 `p`{.Agda} 的守卫 (一个有限层) 使用 `no-inj-fin`{.Agda}，所以只需构造一个从 `ω`{.Agda} 的呈现到 `Lset (gOf p)`{.Agda} 的呈现的单射函数 `f`{.Agda}。
<!--ja-->
**補題** (`refute`{.Agda}) `ω`{.Agda} のすべての要素が `col p`{.Agda} に属すことはありえない。この包含 `sub`{.Agda} を仮定する。`p`{.Agda} の番人、つまり有限段階に `no-inj-fin`{.Agda} を使うので、`ω`{.Agda} の提示から `Lset (gOf p)`{.Agda} の提示への単射な関数 `f`{.Agda} を作れば十分である。
<!--/-->

```agda
  refute : ((z : V♯) → z ∈ᵗ ω → z ∈ᵗ C.col p) → ⊥₀
  refute sub = no-inj-fin (gOf p) (gOf∈ω p) f f-inj
    where
```

<!--en-->
For an element `x`{.Agda} of the presentation of `ω`{.Agda}, the set it names belongs to `col p`{.Agda} by `sub`{.Agda}. The lemma `seg`{.Agda} then gives a unique predecessor segment, a predecessor `s x`{.Agda} of `p`{.Agda} whose collapse value is that set.
<!--zh-->
对 `ω`{.Agda} 的呈现的元素 `x`{.Agda}，它所命名的集合由 `sub`{.Agda} 属于 `col p`{.Agda}。引理 `seg`{.Agda} 随后给出唯一的前驱段，即 `p`{.Agda} 的一个前驱 `s x`{.Agda}，其塌缩值就是这个集合。
<!--ja-->
`ω`{.Agda} の提示の要素 `x`{.Agda} について、それが名指す集合は `sub`{.Agda} により `col p`{.Agda} に属す。補題 `seg`{.Agda} が一意な前者の切片、すなわち崩壊値がその集合である `p`{.Agda} の前者 `s x`{.Agda} を与える。
<!--/-->

```agda
    s : (x : ⟪ ω ⟫) → Σ[ r ∶ OT.Dom ] ⟨ SegP p (⟪ ω ⟫↪ x) r ⟩
    s x = seg p (⟪ ω ⟫↪ x) (sub (⟪ ω ⟫↪ x) (member ω x))
```

<!--en-->
The bound `seg-bound`{.Agda} places the set named by this predecessor, not its collapse value, in `Lset (gOf p)`{.Agda}. Its fibre in the presentation of that stage, given by `∈-asFiber`{.Agda}, is an index `fb x`{.Agda} that names it.
<!--zh-->
界 `seg-bound`{.Agda} 把这个前驱所命名的集合 (而不是它的塌缩值) 放入 `Lset (gOf p)`{.Agda}。它在该层的呈现中的纤维，由 `∈-asFiber`{.Agda} 给出，是命名它的指标 `fb x`{.Agda}。
<!--ja-->
上界 `seg-bound`{.Agda} は、この前者が名指す集合を (その崩壊値ではなく) `Lset (gOf p)`{.Agda} に置く。その段階の提示でのファイバーが、`∈-asFiber`{.Agda} により与えられ、それを名指す添字 `fb x`{.Agda} である。
<!--/-->

```agda
    fb : (x : ⟪ ω ⟫)
       → Σ[ m ∶ ⟪ Lset (gOf p) ⟫ ] (⟪ Lset (gOf p) ⟫↪ m ≡ ⟪ Lset ω ⟫↪ (s x .fst))
    fb x = ∈-asFiber {v = Lset (gOf p)} (seg-bound p (s x .fst) (s x .snd .fst))
```

<!--en-->
**Definition** (`f`{.Agda}) The function `f`{.Agda} sends `x`{.Agda} to the index `fb x`{.Agda} in the presentation of `Lset (gOf p)`{.Agda}.
<!--zh-->
**定义** (`f`{.Agda}) 函数 `f`{.Agda} 把 `x`{.Agda} 送到 `Lset (gOf p)`{.Agda} 的呈现中的指标 `fb x`{.Agda}。
<!--ja-->
**定義** (`f`{.Agda}) 関数 `f`{.Agda} は `x`{.Agda} を、`Lset (gOf p)`{.Agda} の提示での添字 `fb x`{.Agda} に送る。
<!--/-->

```agda
    f : ⟪ ω ⟫ → ⟪ Lset (gOf p) ⟫
    f x = fb x .fst
```

<!--en-->
**Lemma** (`f-inj`{.Agda}) The function `f`{.Agda} is injective. If `f x`{.Agda} equals `f y`{.Agda}, then the predecessors `s x`{.Agda} and `s y`{.Agda} are equal, so the collapse values of the two predecessors, which are the sets named by `x`{.Agda} and `y`{.Agda}, are equal. The injectivity `↪-inj`{.Agda} of the presentation of `ω`{.Agda} gives `x ≡ y`{.Agda}.
<!--zh-->
**引理** (`f-inj`{.Agda}) 函数 `f`{.Agda} 是单射。若 `f x`{.Agda} 等于 `f y`{.Agda}，则前驱 `s x`{.Agda} 与 `s y`{.Agda} 相等，因而这两个前驱的塌缩值 (即 `x`{.Agda} 与 `y`{.Agda} 所命名的集合) 相等。`ω`{.Agda} 的呈现的单射性 `↪-inj`{.Agda} 给出 `x ≡ y`{.Agda}。
<!--ja-->
**補題** (`f-inj`{.Agda}) 関数 `f`{.Agda} は単射である。`f x`{.Agda} が `f y`{.Agda} に等しければ、前者 `s x`{.Agda} と `s y`{.Agda} が等しく、したがって二つの前者の崩壊値、すなわち `x`{.Agda} と `y`{.Agda} が名指す集合が等しい。`ω`{.Agda} の提示の単射性 `↪-inj`{.Agda} から `x ≡ y`{.Agda} が従う。
<!--/-->

```agda
    f-inj : (x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y
    f-inj x y e = ↪-inj {v = ω}
      (sym (s x .snd .snd) ∙ cong C.col rr ∙ s y .snd .snd)
      where
```

<!--en-->
The equality `rr`{.Agda} of the predecessors comes from the equality of the two indices of the finite stage. Both name the sets named by the predecessors, so the injectivity `↪-inj`{.Agda} of the presentation of `Lset ω`{.Agda} applies.
<!--zh-->
前驱的相等 `rr`{.Agda} 来自有限层的两个指标的相等。两个指标命名的都是前驱所命名的集合，所以 `Lset ω`{.Agda} 的呈现的单射性 `↪-inj`{.Agda} 适用。
<!--ja-->
前者の等式 `rr`{.Agda} は、有限段階の二つの添字の等式から得られる。どちらの添字も前者が名指す集合を名指すので、`Lset ω`{.Agda} の提示の単射性 `↪-inj`{.Agda} が適用できる。
<!--/-->

```agda
      rr : s x .fst ≡ s y .fst
      rr = ↪-inj {v = Lset ω}
        (sym (fb x .snd) ∙ cong ⟪ Lset (gOf p) ⟫↪ e ∙ fb y .snd)
```

<!--en-->
In the first case, the collapse value belongs to `ω`{.Agda}, and there is nothing to prove. In the second, the value equals `ω`{.Agda}, so after transport along the equation every element of `ω`{.Agda} belongs to `col p`{.Agda}, which `refute`{.Agda} excludes.
<!--zh-->
在第一种情形里，塌缩值属于 `ω`{.Agda}，无需证明。在第二种情形里，该值等于 `ω`{.Agda}，沿等式搬运后，`ω`{.Agda} 的每个元素都属于 `col p`{.Agda}，这被 `refute`{.Agda} 排除。
<!--ja-->
最初の場合は、崩壊値が `ω`{.Agda} に属すので、示すことはない。二つ目の場合は、値が `ω`{.Agda} に等しいので、等式に沿って運ぶと `ω`{.Agda} のすべての要素が `col p`{.Agda} に属し、`refute`{.Agda} がこれを排除する。
<!--/-->

```agda
  go : (C.col p ∈ᵗ ω) ⊎ ((C.col p ≡ ω) ⊎ (ω ∈ᵗ C.col p)) → C.col p ∈ᵗ ω
  go (inl k) = k
  go (inr (inl e)) =
    ⊥₀-rec (refute (λ z z∈ω → subst (λ w → z ∈ᵗ w) (sym e) z∈ω))
```

<!--en-->
In the third case, `ω`{.Agda} belongs to the collapse value. The collapse value is an ordinal, hence transitive, so every element of `ω`{.Agda} belongs to it. This is again the excluded inclusion. Consequently every collapse value is a member of `ω`{.Agda}.
<!--zh-->
在第三种情形里，`ω`{.Agda} 属于塌缩值。塌缩值是序数，因而是传递的，所以 `ω`{.Agda} 的每个元素都属于它。这又是被排除的包含。因此每个塌缩值都是 `ω`{.Agda} 的元素。
<!--ja-->
三つ目の場合は、`ω`{.Agda} が崩壊値に属す。崩壊値は順序数で推移的なので、`ω`{.Agda} のすべての要素がそれに属す。これもまた排除された包含である。したがって、すべての崩壊値は `ω`{.Agda} の要素である。
<!--/-->

```agda
  go (inr (inr ω∈c)) =
    ⊥₀-rec (refute (λ z z∈ω → C.col-ord p .fst z∈ω ω∈c))
```

<!--en-->
The order type `otL`{.Agda} is therefore contained in `ω`{.Agda}. A member `z`{.Agda} of `otL`{.Agda} is, by the outward reading `otL-out`{.Agda}, merely the collapse value of some index `b`{.Agda}, and the claim `z ∈ ω`{.Agda} is a truth value, so the sheaf existential can be opened.

**Lemma** (`otL⊆ω`{.Agda}) Every member of `otL`{.Agda} belongs to `ω`{.Agda}.
<!--zh-->
因此序型 `otL`{.Agda} 包含于 `ω`{.Agda}。由外向读法 `otL-out`{.Agda}，`otL`{.Agda} 的元素 `z`{.Agda} 仅仅是某个指标 `b`{.Agda} 的塌缩值，而断言 `z ∈ ω`{.Agda} 是真值，所以可以打开层化存在量化。

**引理** (`otL⊆ω`{.Agda}) `otL`{.Agda} 的每个元素都属于 `ω`{.Agda}。
<!--ja-->
したがって、順序型 `otL`{.Agda} は `ω`{.Agda} に含まれる。`otL`{.Agda} の要素 `z`{.Agda} は、外向きの読み `otL-out`{.Agda} により、単にある添字 `b`{.Agda} の崩壊値であり、主張 `z ∈ ω`{.Agda} は真理値なので、層化存在量化を開ける。

**補題** (`otL⊆ω`{.Agda}) `otL`{.Agda} のすべての要素は `ω`{.Agda} に属す。
<!--/-->

```agda
otL⊆ω : (z : V♯) → z ∈ᵗ C.otL .fst → z ∈ᵗ ω
```

<!--en-->
**Proof** The function `recΩ`{.Agda} opens the reading of `z`{.Agda} into an index `b`{.Agda} and an equation `e`{.Agda} from `z`{.Agda} to `col b`{.Agda}. Transport along `e`{.Agda} moves the membership `col-fin b`{.Agda} to `z`{.Agda}. This proves the inclusion `otL⊆ω`{.Agda} and nothing more.
<!--zh-->
**证明** 函数 `recΩ`{.Agda} 把 `z`{.Agda} 的读法打开为指标 `b`{.Agda} 与从 `z`{.Agda} 到 `col b`{.Agda} 的等式 `e`{.Agda}。沿 `e`{.Agda} 搬运，把成员关系 `col-fin b`{.Agda} 移到 `z`{.Agda}。这证明包含 `otL⊆ω`{.Agda}，仅此而已。
<!--ja-->
**証明** 関数 `recΩ`{.Agda} は `z`{.Agda} の読みを、添字 `b`{.Agda} と `z`{.Agda} から `col b`{.Agda} への等式 `e`{.Agda} に開く。`e`{.Agda} に沿って運ぶと、帰属 `col-fin b`{.Agda} が `z`{.Agda} へ移る。これが示すのは包含 `otL⊆ω`{.Agda} だけである。
<!--/-->

```agda
otL⊆ω z h = recΩ (z ∈ ω)
  (λ { (b , e) → subst (λ w → w ∈ᵗ ω) e (col-fin b) })
  (C.otL-out z h)
```

<!--en-->
## The base count

The collapse table is a coded injection from `Lω`{.Agda} into its image `otL`{.Agda}, by the injectivity of the collapse, and `otL`{.Agda} is included in `ω`{.Agda}. Composing the two gives the count of the limit stage.

**Theorem** (`limit-stage-counted`{.Agda}) The limit stage `Lω`{.Agda} injects into `ωʟ`{.Agda} by a coded injection.
<!--zh-->
## 基本计数

塌缩表是从 `Lω`{.Agda} 到其像 `otL`{.Agda} 的编码单射，这来自塌缩的单射性；而 `otL`{.Agda} 包含于 `ω`{.Agda}。把两者复合，就得到极限层的计数。

**定理** (`limit-stage-counted`{.Agda}) 极限层 `Lω`{.Agda} 经编码单射单射到 `ωʟ`{.Agda}。
<!--ja-->
## 基底の数え上げ

崩壊の表は崩壊の単射性により `Lω`{.Agda} からその像 `otL`{.Agda} への符号化された単射であり、`otL`{.Agda} は `ω`{.Agda} に含まれる。この二つを合成すると、極限段階の数え上げが得られる。

**定理** (`limit-stage-counted`{.Agda}) 極限段階 `Lω`{.Agda} は、符号化された単射によって `ωʟ`{.Agda} に単射される。
<!--/-->

```agda
limit-stage-counted : LimitStageCounted
```

<!--en-->
**Proof** The table `C.colTable`{.Agda} with its code `I.code`{.Agda} is a coded injection from `Lω`{.Agda} into `otL`{.Agda}, packaged under the sheaf existential. The inclusion `otL⊆ω`{.Agda} is a coded injection by `inclusion-coded`{.Agda}. The composition `injl-trans`{.Agda} joins them. The conclusion keeps only the mere existence of a code: it asserts no bijection and no equation `otL = ω`{.Agda}.
<!--zh-->
**证明** 表 `C.colTable`{.Agda} 连同它的编码 `I.code`{.Agda}，是从 `Lω`{.Agda} 到 `otL`{.Agda} 的编码单射，打包在层化存在量化之下。包含 `otL⊆ω`{.Agda} 由 `inclusion-coded`{.Agda} 是编码单射。复合 `injl-trans`{.Agda} 把两者连起来。结论只保留编码的仅仅存在：它不断言双射，也不断言等式 `otL = ω`{.Agda}。
<!--ja-->
**証明** 表 `C.colTable`{.Agda} とその符号 `I.code`{.Agda} は、`Lω`{.Agda} から `otL`{.Agda} への符号化された単射であり、層化存在量化の下に包まれている。包含 `otL⊆ω`{.Agda} は `inclusion-coded`{.Agda} により符号化された単射である。合成 `injl-trans`{.Agda} が両者をつなぐ。結論が保つのは符号の単なる存在だけで、全単射も等式 `otL = ω`{.Agda} も主張しない。
<!--/-->

```agda
limit-stage-counted =
  injl-trans Lω C.otL ωʟ ∣ C.colTable , I.code ∣♯
    (inclusion-coded C.otL ωʟ otL⊆ω)
```

<!--en-->
## Recap

The chapter began with the rigidity of environments, which determine their length (`env-len`{.Agda}) and their entries (`env-pt`{.Agda}), and lifted a coded injection to the finite sequences over its domain and codomain (`seq-map`{.Agda}). The lifting describes the entrywise image by a formula (`fo`{.Agda}), proves that the image exists and is unique (`AtSeq.wit`{.Agda}, `AtSeq.only`{.Agda}), assembles a definable map by recursion (`D`{.Agda}), and proves its injectivity (`inj`{.Agda}). It then described a coded injection into a fixed target by one formula (`injFo`{.Agda}). For the limit stage, it excluded an injection of `ω`{.Agda} into a finite stage by pigeonhole and finite choice (`no-inj-fin`{.Agda}), represented the order of `Lω`{.Agda} in `L` (`Rω`{.Agda}), showed that the collapse of the order has finite values (`col-fin`{.Agda}), and obtained the coded injection of `Lω`{.Agda} into `ω`{.Agda} (`limit-stage-counted`{.Agda}). Thus both tools hold under the two resizing instances that the imported chapters consume. The next chapter locates the Skolem hull and its collapse inside `L`.
<!--zh-->
## 小结

本章从环境的刚性开始：环境决定自己的长度 (`env-len`{.Agda}) 与各项 (`env-pt`{.Agda})；并把编码单射提升到其定义域与值域上的有限序列 (`seq-map`{.Agda})。提升用公式描述逐项的像 (`fo`{.Agda})，证明像存在且唯一 (`AtSeq.wit`{.Agda}、`AtSeq.only`{.Agda})，由递归装配出可定义映射 (`D`{.Agda})，并证明它是单射 (`inj`{.Agda})。随后用一个公式描述到固定目标的编码单射 (`injFo`{.Agda})。对于极限层，用鸽笼原理与有限选取排除 `ω`{.Agda} 到有限层的单射 (`no-inj-fin`{.Agda})，在 `L` 中表示 `Lω`{.Agda} 的序 (`Rω`{.Agda})，证明该序的塌缩的取值是有限的 (`col-fin`{.Agda})，从而得到 `Lω`{.Agda} 到 `ω`{.Agda} 的编码单射 (`limit-stage-counted`{.Agda})。因此两件工具都在所导入各章所用的两个降级实例之下成立。下一章在 `L` 中定位 Skolem 壳及其塌缩。
<!--ja-->
## まとめ

本章は環境の剛性から始め、環境がその長さ (`env-len`{.Agda}) と各成分 (`env-pt`{.Agda}) を決めることを示し、符号化された単射をその定義域と値域の上の有限列へ持ち上げた (`seq-map`{.Agda})。持ち上げは、成分ごとの像を論理式で記述し (`fo`{.Agda})、像が存在して一意であることを示し (`AtSeq.wit`{.Agda}、`AtSeq.only`{.Agda})、再帰によって定義可能な写像を組み立て (`D`{.Agda})、その単射性を示す (`inj`{.Agda})。続いて、固定した終域への符号化された単射を一つの論理式で記述した (`injFo`{.Agda})。極限段階については、鳩の巣原理と有限選択により `ω`{.Agda} から有限段階への単射を排除し (`no-inj-fin`{.Agda})、`Lω`{.Agda} の順序を `L` の内部で表し (`Rω`{.Agda})、その順序の崩壊の値が有限であることを示し (`col-fin`{.Agda})、`Lω`{.Agda} から `ω`{.Agda} への符号化された単射を得た (`limit-stage-counted`{.Agda})。こうして、二つの道具はどちらも、導入した各章が使う二つのリサイズの実例のもとで成り立つ。次の章は Skolem 包とその崩壊を `L` の内部に置く。
<!--/-->
