```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Bounded subsets appear at controlled stages
<!--zh-->
# 有界子集落在受控层
<!--ja-->
# 有界部分集合が制御された段階に現れる
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves the bounded subset theorem: for an infinite internal cardinal and a constructible set all of whose members lie in the cardinal, there is, as a sheaf existential, an ordinal whose stage contains the set and which admits a coded injection into the cardinal (`internal-bounded-subset`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing. It uses neither directly. Both are passed on to the chapters it imports, where null resizing is spent, for instance, on counting a stage (`stage-counted`{.Agda}) and a Skolem hull.
<!--zh-->
本章证明有界子集定理：对一个无穷的内部基数，以及一个其全部元素都属于该基数的可构造集合，在层化存在量化的意义下存在一个序数，其[层]{.term-ref #stage}包含该集合，且该序数有到该基数的编码单射 (`internal-bounded-subset`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。本章自身不直接使用它们，而是把两者传给所导入的各章；零化命题降级在那些章中用于计数层 (`stage-counted`{.Agda}) 与 Skolem 壳等处。
<!--ja-->
本章は有界部分集合定理を証明する。無限な内部基数と、その要素がすべてその基数に属する構成可能集合に対して、層化存在量化の意味で、その段階がこの集合を含み、かつその基数への符号化された単射をもつ順序数が存在する (`internal-bounded-subset`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。本章自身はどちらも直接には使わず、導入する各章へ渡す。それらの章では、零化命題リサイズがたとえば段階の計数 (`stage-counted`{.Agda}) や Skolem 包の計数に使われる。
<!--/-->

```agda
module L.GCH.BoundedSubset {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionalV )
open import V.Constructions {ℓ} Ω♯r using ( ω; sucV; #_; ⁅_⁆s )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans )
open import L.Ordinal {ℓ} Ω♯r using ( #∈ω )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset→∈ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( pairʟ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Cardinal {ℓ} Ω♯r using ( InjL; IsCardinalL )
open import L.GCH.Assembly {ℓ} nr Ω♯r using ( InternalBoundedSubset )
open import L.InjectionComposition {ℓ} (NullResizing→Description nr) Ω♯r using ( inclusion-coded; injl-trans )
open import L.GCH.SkolemHull {ℓ} Ω♯r
  using ( module UnionKit; module HullStage; module HullElemDown )
open import L.GCH.CardinalSquareLaw {ℓ} nr Ω♯r using ( prodL; ω⊆; pair-law )
open import L.GCH.AdequateStages {ℓ} nr Ω♯r using ( superadequate-above; Superadequate )
open import L.GCH.StageCountingTools {ℓ} nr Ω♯r using ( move )
open import L.GCH.StageInjection {ℓ} nr Ω♯r using ( stage-counted; module Site )
open import L.GCH.OmegaRecursion {ℓ} nr Ω♯r using ( pairʟ-in )
open import L.GCH.HullCounting {ℓ} nr Ω♯r
  using ( ord⊆Lset; module Union2; tag-union; module Point; module Count )
```

<!--en-->
## Bounding a subset of a cardinal

Let `κ`{.Agda} be an infinite internal cardinal of the constructible universe, and let `y`{.Agda} be a constructible set whose members all belong to `κ`{.Agda}. At which stage of the constructible hierarchy does `y`{.Agda} appear? Nothing in the hypotheses defines `y`{.Agda}, so we cannot read a stage off a defining formula. Gödel's answer is that `y`{.Agda} lies in a stage `Lset β`{.Agda} whose index `β`{.Agda} is itself counted by `κ`{.Agda}. The hypothesis on the members is stated for all ambient sets `z`{.Agda}, so it covers members that carry no proof of constructibility of their own, while `κ`{.Agda} and `y`{.Agda} are elements of `S`{.Agda}.

The proof is the hull argument of the stage estimate with a different start set. We enlarge the stage `Lset κ`{.Agda} by the single point `y`{.Agda}, take the Skolem hull of the result in a stage far above, and collapse it. The start set is transitive and has `y`{.Agda} as a member, so the collapse fixes `y`{.Agda}, and `y`{.Agda} lies in the stage `Lset β`{.Agda} onto which the hull collapses. The size is controlled by counting: `Lset κ`{.Agda} injects into `κ`{.Agda} by the stage estimate, a single point injects into `κ`{.Agda}, the square law absorbs the union back into `κ`{.Agda}, and the counting of hulls carries the bound to the hull and from there to `β`{.Agda}.

We write `S`{.Agda} for the carrier of the constructible universe and `x ∈ᵗ y`{.Agda} for the underlying type of the membership truth value of `V♯`{.Agda}.
<!--zh-->
## 为基数的子集取界

设 `κ`{.Agda} 是可构造宇宙的无穷内部基数，设 `y`{.Agda} 是一个可构造集合，其全部元素都属于 `κ`{.Agda}。`y`{.Agda} 在可构造层级的哪一[层]{.term-ref #stage}出现？假设里没有任何东西定义 `y`{.Agda}，所以我们无法从定义公式读出它所在的层。Gödel 的回答是：`y`{.Agda} 落在某一层 `Lset β`{.Agda} 中，其索引 `β`{.Agda} 本身可由 `κ`{.Agda} 计数。关于元素的假设对所有环境集合 `z`{.Agda} 陈述，因此也涵盖自身不带可构造性证明的元素，而 `κ`{.Agda} 与 `y`{.Agda} 是 `S`{.Agda} 的元素。

证明是层估计中的壳论证，只是换了起始集合。我们把层 `Lset κ`{.Agda} 添上单点 `y`{.Agda}，在远高处的层中取其结果的 Skolem 壳，再对它作塌缩。起始集合是传递的，并以 `y`{.Agda} 为元素，所以塌缩固定 `y`{.Agda}，而 `y`{.Agda} 就落在壳所塌缩到的层 `Lset β`{.Agda} 中。大小由计数控制：层估计给出 `Lset κ`{.Agda} 到 `κ`{.Agda} 的单射，单点也单射到 `κ`{.Agda}，平方律把并重新吸收到 `κ`{.Agda} 中，壳的计数再把这个界带到壳上，并由此带到 `β`{.Agda}。

我们用 `S`{.Agda} 记可构造宇宙的载体，用 `x ∈ᵗ y`{.Agda} 记 `V♯`{.Agda} 中成员关系真值的底层类型。
<!--ja-->
## 基数の部分集合を有界化する

`κ`{.Agda} を構成可能宇宙の無限な内部基数とし、`y`{.Agda} を、そのすべての要素が `κ`{.Agda} に属する構成可能集合とする。`y`{.Agda} は構成可能階層のどの[段階]{.term-ref #stage}に現れるか。仮定には `y`{.Agda} を定義するものが何もないので、定義する論理式から段階を読み取ることはできない。Gödel の答えは、`y`{.Agda} が、添字 `β`{.Agda} 自身が `κ`{.Agda} で数えられるような段階 `Lset β`{.Agda} に入る、というものである。要素についての仮定はすべての周囲の集合 `z`{.Agda} について述べられるので、自身では構成可能性の証明をもたない要素も含む。一方、`κ`{.Agda} と `y`{.Agda} は `S`{.Agda} の要素である。

証明は、段階の評価で用いた包の議論を、始集合を変えて行うものである。段階 `Lset κ`{.Agda} に一点 `y`{.Agda} を加え、その結果の Skolem 包をずっと上の段階の中で取り、崩壊させる。始集合は推移的で `y`{.Agda} を要素にもつので、崩壊は `y`{.Agda} を動かさず、`y`{.Agda} は包が崩壊して行き着く段階 `Lset β`{.Agda} に入る。大きさは計数で制御される。段階の評価が `Lset κ`{.Agda} から `κ`{.Agda} への単射を与え、一点集合も `κ`{.Agda} へ単射に入り、平方律が合併をふたたび `κ`{.Agda} に収め、包の計数がこの上界を包へ、さらに `β`{.Agda} へ運ぶ。

構成可能宇宙の台を `S`{.Agda}、`V♯`{.Agda} の所属の真理値の基礎型を `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The module `At`{.Agda} collects the hypotheses of the theorem: the cardinal `κ`{.Agda} with its ordinality `oκ`{.Agda}, its cardinality `cκ`{.Agda} and the fact `κ∉ω`{.Agda} that it is infinite, and the set `y`{.Agda} with the inclusion `y⊆κ`{.Agda}. The rest of the chapter is the proof, carried out in the body of the module.
<!--zh-->
模块 `At`{.Agda} 汇集定理的假设：基数 `κ`{.Agda} 及其序数性 `oκ`{.Agda}、基数性 `cκ`{.Agda} 与它无穷这一事实 `κ∉ω`{.Agda}，以及集合 `y`{.Agda} 和包含关系 `y⊆κ`{.Agda}。本章其余部分就是证明，在该模块的主体中进行。
<!--ja-->
モジュール `At`{.Agda} は定理の仮定を集める。基数 `κ`{.Agda} とその順序数性 `oκ`{.Agda}、基数性 `cκ`{.Agda}、無限性 `κ∉ω`{.Agda}、そして集合 `y`{.Agda} と包含 `y⊆κ`{.Agda} である。本章の残りは証明であり、このモジュールの本体で行う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (κ : S) (oκ : IsOrd (κ .fst)) (cκ : IsCardinalL κ)
          (κ∉ω : κ .fst ∈ᵗ ω → ⊥₀)
          (y : S) (y⊆κ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`num∈κ`{.Agda}) Every numeral `# k`{.Agda} belongs to `κ`{.Agda}. Since `κ`{.Agda} is an ordinal that is not in `ω`{.Agda}, the ordinal `ω`{.Agda} is included in `κ`{.Agda} (`ω⊆`{.Agda}), and the numerals belong to `ω`{.Agda} (`#∈ω`{.Agda}). These elements will serve as the tags of a union.
<!--zh-->
**引理** (`num∈κ`{.Agda}) 每个数码 `# k`{.Agda} 都属于 `κ`{.Agda}。因为 `κ`{.Agda} 是序数且不属于 `ω`{.Agda}，所以 `ω`{.Agda} 包含于 `κ`{.Agda} (`ω⊆`{.Agda})，而数码属于 `ω`{.Agda} (`#∈ω`{.Agda})。这些元素将充当并的标签。
<!--ja-->
**補題** (`num∈κ`{.Agda}) どの数項 `# k`{.Agda} も `κ`{.Agda} に属する。`κ`{.Agda} は `ω`{.Agda} に属さない順序数なので、`ω`{.Agda} は `κ`{.Agda} に含まれ (`ω⊆`{.Agda})、数項は `ω`{.Agda} に属する (`#∈ω`{.Agda})。これらの要素を、合併のタグとして使う。
<!--/-->

```agda
  num∈κ : (k : ℕ) → # k ∈ᵗ κ .fst
  num∈κ k = ω⊆ (κ .fst) oκ κ∉ω (# k) (#∈ω k)
```

<!--en-->
**Definition** (`Lκ`{.Agda}) The ordinal `κ`{.Agda} and the stage indexed by it are different sets. We package `Lset κ`{.Agda} as the constructible set `Lκ`{.Agda}. This stage is the large part of the start set, while `κ`{.Agda} remains the cardinal into which the start set is coded.
<!--zh-->
**定义** (`Lκ`{.Agda}) 序数 `κ`{.Agda} 与以它为索引的层是两个不同的集合。我们把 `Lset κ`{.Agda} 打包成可构造集合 `Lκ`{.Agda}。该层是起始集合的主要部分，而 `κ`{.Agda} 仍是起始集合所要编码单射入的基数。
<!--ja-->
**定義** (`Lκ`{.Agda}) 順序数 `κ`{.Agda} と、それを添字とする段階は別の集合である。`Lset κ`{.Agda} を構成可能集合 `Lκ`{.Agda} にまとめる。この段階は始集合の主要部分であり、`κ`{.Agda} は始集合を符号化して入れる基数であり続ける。
<!--/-->

```agda
  Lκ : S
  Lκ = LsetS (κ .fst) oκ
```

<!--en-->
To put `κ`{.Agda} and `y`{.Agda} into one stage, we first form their unordered pair `P₀`{.Agda} inside the constructible universe. A stage that contains the pair contains both entries by transitivity, so one stage serves for both objects. The block is private, since later code uses only the index of the stage and the facts proved about it.
<!--zh-->
为了把 `κ`{.Agda} 与 `y`{.Agda} 放进同一个层，我们先在可构造宇宙内部形成它们的无序对 `P₀`{.Agda}。包含该对的层由传递性包含它的两个元素，所以一个层就能同时处理这两个对象。这一块是私有的，因为后面的代码只用到该层的索引以及关于它所证明的事实。
<!--ja-->
`κ`{.Agda} と `y`{.Agda} を一つの段階に入れるため、まず構成可能宇宙の内部で両者の無順序対 `P₀`{.Agda} を作る。この対を含む段階は推移性によりその二つの要素も含むので、一つの段階で両方の対象を扱える。このブロックは非公開である。後のコードが使うのは、段階の添字とそれについて証明された事実だけだからである。
<!--/-->

```agda
  private
    P₀ : S
    P₀ = pairʟ κ y
```

<!--en-->
The function `stage`{.Agda} gives the index `α₀`{.Agda} of the least stage that contains `P₀`{.Agda}, and `stage-ord`{.Agda} says that this index is an ordinal. We need the ordinality twice: the next step asks for a superadequate index above `α₀`{.Agda}, and the transitivity of ordinals will carry `κ`{.Agda} from below `α₀`{.Agda} to the index we choose.
<!--zh-->
函数 `stage`{.Agda} 给出包含 `P₀`{.Agda} 的最小层的索引 `α₀`{.Agda}，`stage-ord`{.Agda} 说明这个索引是序数。我们两次用到序数性：下一步要在 `α₀`{.Agda} 之上取超充分的索引，而序数的传递性将把 `κ`{.Agda} 从 `α₀`{.Agda} 之下送到我们所选的索引。
<!--ja-->
関数 `stage`{.Agda} は `P₀`{.Agda} を含む最小の段階の添字 `α₀`{.Agda} を与え、`stage-ord`{.Agda} はこの添字が順序数であることを述べる。順序数性は二度使う。次の段階で `α₀`{.Agda} より上の強化された十分な添字を取るためと、順序数の推移性によって `κ`{.Agda} を `α₀`{.Agda} の下から選んだ添字へ運ぶためである。
<!--/-->

```agda
    α₀ : V♯
    α₀ = stage (P₀ .fst) (P₀ .snd)

    oα₀ : IsOrd α₀
    oα₀ = stage-ord (P₀ .fst) (P₀ .snd)
```

<!--en-->
**Lemma** (`κ∈Lα₀`{.Agda}) The cardinal `κ`{.Agda} belongs to `Lset α₀`{.Agda}. **Proof** It is a member of the pair (`pairʟ-in`{.Agda}), the pair belongs to `Lset α₀`{.Agda} (`stage-mem`{.Agda}), and stages are transitive (`Lset-trans`{.Agda}). This is membership in a stage, not yet the ordinal membership of `κ`{.Agda} in `α₀`{.Agda}.
<!--zh-->
**引理** (`κ∈Lα₀`{.Agda}) 基数 `κ`{.Agda} 属于 `Lset α₀`{.Agda}。**证明** 它是该对的元素 (`pairʟ-in`{.Agda})，该对属于 `Lset α₀`{.Agda} (`stage-mem`{.Agda})，而各层是传递的 (`Lset-trans`{.Agda})。这里得到的是层的成员关系，尚不是 `κ`{.Agda} 属于 `α₀`{.Agda} 的序数成员关系。
<!--ja-->
**補題** (`κ∈Lα₀`{.Agda}) 基数 `κ`{.Agda} は `Lset α₀`{.Agda} に属する。**証明** `κ`{.Agda} は対の要素であり (`pairʟ-in`{.Agda})、対は `Lset α₀`{.Agda} に属し (`stage-mem`{.Agda})、段階は推移的である (`Lset-trans`{.Agda})。ここで得たのは段階への所属であり、`κ`{.Agda} の `α₀`{.Agda} への順序数としての所属ではない。
<!--/-->

```agda
    κ∈Lα₀ : κ .fst ∈ᵗ Lset α₀
    κ∈Lα₀ = Lset-trans α₀ {x = P₀ .fst} {y = κ .fst}
      (pairʟ-in κ y κ (inl refl)) (stage-mem (P₀ .fst) (P₀ .snd))
```

<!--en-->
**Lemma** (`y∈Lα₀`{.Agda}) The same argument places `y`{.Agda} in `Lset α₀`{.Agda} through the other entry of the pair. Unlike `κ`{.Agda}, the set `y`{.Agda} is not known to be an ordinal, so this fact will be carried to higher stages by monotonicity and never turned into a membership in an index.
<!--zh-->
**引理** (`y∈Lα₀`{.Agda}) 同一个论证经该对的另一个元素把 `y`{.Agda} 放进 `Lset α₀`{.Agda}。与 `κ`{.Agda} 不同，并不知道 `y`{.Agda} 是序数，所以这一事实将靠单调性送到更高的层，而不会转成对某个索引的成员关系。
<!--ja-->
**補題** (`y∈Lα₀`{.Agda}) 同じ議論により、対のもう一つの要素を通して `y`{.Agda} も `Lset α₀`{.Agda} に入る。`κ`{.Agda} と違い、`y`{.Agda} が順序数であることは分かっていない。そこでこの事実は、単調性によってより高い段階へ運ばれ、添字への所属に変えられることはない。
<!--/-->

```agda
    y∈Lα₀ : y .fst ∈ᵗ Lset α₀
    y∈Lα₀ = Lset-trans α₀ {x = P₀ .fst} {y = y .fst}
      (pairʟ-in κ y y (inr refl)) (stage-mem (P₀ .fst) (P₀ .snd))
```

<!--en-->
The function `superadequate-above`{.Agda} gives a stage index above `α₀`{.Agda} with the closure properties that the hull argument needs. The tuple `sa`{.Agda} collects the index with the facts about it.
<!--zh-->
函数 `superadequate-above`{.Agda} 给出 `α₀`{.Agda} 之上的层索引，它具有壳论证所需的封闭性质。元组 `sa`{.Agda} 把这个索引与关于它的事实收在一起。
<!--ja-->
関数 `superadequate-above`{.Agda} は、`α₀`{.Agda} より上にあり、包の議論が必要とする閉性をもつ段階の添字を与える。組 `sa`{.Agda} はこの添字とそれについての事実を集める。
<!--/-->

```agda
    sa = superadequate-above α₀ oα₀
```

<!--en-->
We read off the index `lam`{.Agda} and the proof `ordλ`{.Agda} that it is an ordinal. The block is `opaque`, so later code sees only the stated facts about `lam`{.Agda} and never how it was constructed.
<!--zh-->
我们读出索引 `lam`{.Agda} 以及它是序数的证明 `ordλ`{.Agda}。这一块是 `opaque` 的，所以后面的代码只看到关于 `lam`{.Agda} 所陈述的事实，而看不到它是怎样构造的。
<!--ja-->
添字 `lam`{.Agda} と、それが順序数であるという証明 `ordλ`{.Agda} を取り出す。このブロックは `opaque` であり、後続のコードは `lam`{.Agda} について述べられた事実だけを見て、その構成法は見ない。
<!--/-->

```agda
  opaque
    lam : V♯
    lam = sa .fst

    ordλ : IsOrd lam
    ordλ = sa .snd .fst
```

<!--en-->
Two further projections are passed unchanged to the hull modules: the closure of `lam`{.Agda} under successor, `succλ`{.Agda}, and its superadequacy, `sup`{.Agda}, which says that each member of `lam`{.Agda} lies, in the sheaf-existential sense, below a smaller adequate index.
<!--zh-->
另外两个投影原样传给壳的各模块：`lam`{.Agda} 对后继的封闭 `succλ`{.Agda}，以及它的超充分性 `sup`{.Agda}；后者说，`lam`{.Agda} 的每个元素在层化存在量化的意义下，都落在某个更小的充分层索引之下。
<!--ja-->
さらに二つの射影が、そのまま包の各モジュールへ渡される。`lam`{.Agda} の後者についての閉性 `succλ`{.Agda} と、強化された十分性 `sup`{.Agda} である。強化された十分性は、`lam`{.Agda} の各要素が、層化存在量化の意味で、より小さい十分な添字の下にあることを述べる。
<!--/-->

```agda
    succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam
    succλ = sa .snd .snd .snd .fst .snd .fst

    sup : Superadequate lam
    sup = sa .snd .snd .snd .snd
```

<!--en-->
**Lemma** (`κ∈λ`{.Agda}) The cardinal `κ`{.Agda} belongs to `lam`{.Agda}. **Proof** Both `κ`{.Agda} and `α₀`{.Agda} are ordinals, so `ord∈Lset→∈`{.Agda} turns `κ ∈ Lset α₀`{.Agda} into `κ ∈ α₀`{.Agda}. Then `α₀ ∈ lam`{.Agda} and the transitivity of the ordinal `lam`{.Agda} give `κ ∈ lam`{.Agda}. This is membership in the index `lam`{.Agda}, not in the stage `Lset lam`{.Agda}.
<!--zh-->
**引理** (`κ∈λ`{.Agda}) 基数 `κ`{.Agda} 属于 `lam`{.Agda}。**证明** `κ`{.Agda} 与 `α₀`{.Agda} 都是序数，所以 `ord∈Lset→∈`{.Agda} 把 `κ ∈ Lset α₀`{.Agda} 变成 `κ ∈ α₀`{.Agda}。再由 `α₀ ∈ lam`{.Agda} 和序数 `lam`{.Agda} 的传递性得到 `κ ∈ lam`{.Agda}。这里是属于索引 `lam`{.Agda}，而不是属于层 `Lset lam`{.Agda}。
<!--ja-->
**補題** (`κ∈λ`{.Agda}) 基数 `κ`{.Agda} は `lam`{.Agda} に属する。**証明** `κ`{.Agda} と `α₀`{.Agda} はどちらも順序数なので、`ord∈Lset→∈`{.Agda} が `κ ∈ Lset α₀`{.Agda} を `κ ∈ α₀`{.Agda} に変える。次に `α₀ ∈ lam`{.Agda} と順序数 `lam`{.Agda} の推移性から `κ ∈ lam`{.Agda} が従う。これは添字 `lam`{.Agda} への所属であり、段階 `Lset lam`{.Agda} への所属ではない。
<!--/-->

```agda
    κ∈λ : κ .fst ∈ᵗ lam
    κ∈λ = ordλ .fst (ord∈Lset→∈ α₀ oα₀ (κ .fst) oκ κ∈Lα₀) (sa .snd .snd .fst)
```

<!--en-->
**Lemma** (`y∈Lλ`{.Agda}) The set `y`{.Agda} belongs to the stage `Lset lam`{.Agda}. **Proof** Since `α₀ ∈ lam`{.Agda}, the monotonicity `Lset-mono`{.Agda} of stages says that every member of `Lset α₀`{.Agda} belongs to `Lset lam`{.Agda}, and we apply it to `y ∈ Lset α₀`{.Agda}. No ordinality of `y`{.Agda} is needed.
<!--zh-->
**引理** (`y∈Lλ`{.Agda}) 集合 `y`{.Agda} 属于层 `Lset lam`{.Agda}。**证明** 由 `α₀ ∈ lam`{.Agda}，各层的单调性 `Lset-mono`{.Agda} 说明 `Lset α₀`{.Agda} 的每个元素都属于 `Lset lam`{.Agda}，我们把它用于 `y ∈ Lset α₀`{.Agda}。这里不需要 `y`{.Agda} 是序数。
<!--ja-->
**補題** (`y∈Lλ`{.Agda}) 集合 `y`{.Agda} は段階 `Lset lam`{.Agda} に属する。**証明** `α₀ ∈ lam`{.Agda} なので、段階の単調性 `Lset-mono`{.Agda} により `Lset α₀`{.Agda} のすべての要素は `Lset lam`{.Agda} に属し、これを `y ∈ Lset α₀`{.Agda} に適用する。`y`{.Agda} が順序数であることは要らない。
<!--/-->

```agda
    y∈Lλ : y .fst ∈ᵗ Lset lam
    y∈Lλ = Lset-mono {α = lam} {β = α₀} (sa .snd .snd .fst) y∈Lα₀
```

<!--en-->
**Lemma** (`y⊆Lκ`{.Agda}) Every ambient member of `y`{.Agda} lies in `Lset κ`{.Agda}. **Proof** The hypothesis `y⊆κ`{.Agda} sends a member `z`{.Agda} of `y`{.Agda} to a member of the ordinal `κ`{.Agda}, and `ord⊆Lset`{.Agda} puts every member of an ordinal into the stage with that index. This inclusion will make the start set transitive.
<!--zh-->
**引理** (`y⊆Lκ`{.Agda}) `y`{.Agda} 的每个环境元素都落在 `Lset κ`{.Agda} 中。**证明** 假设 `y⊆κ`{.Agda} 把 `y`{.Agda} 的元素 `z`{.Agda} 送到序数 `κ`{.Agda} 的元素，而 `ord⊆Lset`{.Agda} 把序数的每个元素放进以它为索引的层。这一包含关系将使起始集合成为传递集。
<!--ja-->
**補題** (`y⊆Lκ`{.Agda}) `y`{.Agda} の周囲の要素はすべて `Lset κ`{.Agda} に入る。**証明** 仮定 `y⊆κ`{.Agda} は `y`{.Agda} の要素 `z`{.Agda} を順序数 `κ`{.Agda} の要素へ送り、`ord⊆Lset`{.Agda} は順序数の各要素をその添字の段階に入れる。この包含が、始集合を推移的にする。
<!--/-->

```agda
  y⊆Lκ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ Lset (κ .fst)
  y⊆Lκ z hz = ord⊆Lset (κ .fst) oκ z (y⊆κ z hz)
```

<!--en-->
**Construction** (`UK`{.Agda} `X`{.Agda})

- `UK`{.Agda} The module `UnionKit`{.Agda} builds the start set, the union of `Lset κ`{.Agda} and the singleton of `y`{.Agda}, inside `Lset lam`{.Agda}, and proves what the hull argument needs of it. The set lies in `Lset lam`{.Agda} (`X⊆Lλ`{.Agda}) and the empty set belongs to `lam`{.Agda} (`∅∈λ`{.Agda}). The inclusion `Lα∈X`{.Agda} and the membership `x∈X`{.Agda} say that `Lset κ`{.Agda} is included in the set and that `y`{.Agda} belongs to it. By `X-mem`{.Agda} and `sgl≡`{.Agda}, a member of the set lies, in the sheaf-existential sense, in `Lset κ`{.Agda} or equals `y`{.Agda}. Finally `Xtr`{.Agda} says that the set is transitive: members of `Lset κ`{.Agda} stay in it, and members of `y`{.Agda} lie in `Lset κ`{.Agda} by `y⊆Lκ`{.Agda}. Transitivity is what lets the collapse fix `y`{.Agda}.
- `X`{.Agda} The start set itself, as an ambient set.
<!--zh-->
**构造** (`UK`{.Agda} `X`{.Agda})

- `UK`{.Agda} 模块 `UnionKit`{.Agda} 在 `Lset lam`{.Agda} 内构造起始集合，即 `Lset κ`{.Agda} 与 `y`{.Agda} 的单元素集之并，并证明壳论证对它所需要的性质。该集合位于 `Lset lam`{.Agda} 之内 (`X⊆Lλ`{.Agda})，且空集属于 `lam`{.Agda} (`∅∈λ`{.Agda})。包含 `Lα∈X`{.Agda} 与成员关系 `x∈X`{.Agda} 说明 `Lset κ`{.Agda} 包含于该集合，且 `y`{.Agda} 属于它。由 `X-mem`{.Agda} 与 `sgl≡`{.Agda}，该集合的元素在层化存在量化的意义下属于 `Lset κ`{.Agda} 或等于 `y`{.Agda}。最后 `Xtr`{.Agda} 说该集合是传递集：`Lset κ`{.Agda} 的元素仍在其中，而 `y`{.Agda} 的元素由 `y⊆Lκ`{.Agda} 属于 `Lset κ`{.Agda}。传递性正是塌缩得以固定 `y`{.Agda} 的原因。
- `X`{.Agda} 起始集合本身，作为环境集合。
<!--ja-->
**構成** (`UK`{.Agda} `X`{.Agda})

- `UK`{.Agda} モジュール `UnionKit`{.Agda} は、`Lset κ`{.Agda} と `y`{.Agda} の一元集合の合併である始集合を `Lset lam`{.Agda} の内部に作り、包の議論がそれに必要とする性質を証明する。この集合は `Lset lam`{.Agda} の内部にあり (`X⊆Lλ`{.Agda})、空集合は `lam`{.Agda} に属する (`∅∈λ`{.Agda})。包含 `Lα∈X`{.Agda} と所属 `x∈X`{.Agda} は、`Lset κ`{.Agda} がこの集合に含まれ、`y`{.Agda} がそれに属することを述べる。`X-mem`{.Agda} と `sgl≡`{.Agda} により、この集合の要素は層化存在量化の意味で `Lset κ`{.Agda} に属するか `y`{.Agda} に等しい。最後に `Xtr`{.Agda} はこの集合が推移的であることを述べる。`Lset κ`{.Agda} の要素はその中にとどまり、`y`{.Agda} の要素は `y⊆Lκ`{.Agda} により `Lset κ`{.Agda} に属する。推移性こそが、崩壊が `y`{.Agda} を動かさない理由である。
- `X`{.Agda} 始集合そのもの。周囲の集合として扱う。
<!--/-->

```agda
  module UK = UnionKit (κ .fst) lam (y .fst) oκ ordλ κ∈λ y⊆Lκ y∈Lλ κ∉ω
    using ( X; X⊆Lλ; ∅∈λ; Lα∈X; x∈X; X-mem; sgl≡; Xtr )

  X : V♯
  X = UK.X
```

<!--en-->
To count the start set we need the same union presented inside the constructible universe, with the data that count its parts. The module `Point`{.Agda} forms the singleton `Y`{.Agda} of `y`{.Agda} as a constructible set, with `Y-in`{.Agda} and `Y-out`{.Agda} for its members, and a coded injection `injL`{.Agda} of `Y`{.Agda} into `κ`{.Agda}, which sends the point to the numeral `0`{.Agda} and uses `num∈κ 0`{.Agda}. The module `Union2`{.Agda} forms the internal union of `Lκ`{.Agda} and `Y`{.Agda}, with `in₁`{.Agda}, `in₂`{.Agda} and `out`{.Agda} for its members. We call this union `Xʟ`{.Agda}.
<!--zh-->
为了计数起始集合，我们需要在可构造宇宙内部呈现同一个并，并带有计数其各部分的数据。模块 `Point`{.Agda} 把 `y`{.Agda} 的单元素集 `Y`{.Agda} 形成为可构造集合，用 `Y-in`{.Agda} 与 `Y-out`{.Agda} 刻画它的元素，并给出 `Y`{.Agda} 到 `κ`{.Agda} 的编码单射 `injL`{.Agda}，它把这个点送到数码 `0`{.Agda}，用到 `num∈κ 0`{.Agda}。模块 `Union2`{.Agda} 形成 `Lκ`{.Agda} 与 `Y`{.Agda} 的内部并，用 `in₁`{.Agda}、`in₂`{.Agda} 与 `out`{.Agda} 刻画它的元素。我们把这个并记作 `Xʟ`{.Agda}。
<!--ja-->
始集合を数えるには、同じ合併を構成可能宇宙の内部で、その各部分を数えるデータとともに提示する必要がある。モジュール `Point`{.Agda} は `y`{.Agda} の一元集合 `Y`{.Agda} を構成可能集合として作り、その要素を `Y-in`{.Agda} と `Y-out`{.Agda} で扱い、`Y`{.Agda} から `κ`{.Agda} への符号化された単射 `injL`{.Agda} を与える。この単射は一点を数項 `0`{.Agda} へ送り、`num∈κ 0`{.Agda} を使う。モジュール `Union2`{.Agda} は `Lκ`{.Agda} と `Y`{.Agda} の内部での合併を作り、その要素を `in₁`{.Agda}、`in₂`{.Agda}、`out`{.Agda} で扱う。この合併を `Xʟ`{.Agda} と呼ぶ。
<!--/-->

```agda
  module Pt = Point κ (num∈κ 0) y using ( Y; Y-out; Y-in; injL )
  module U = Union2 Lκ Pt.Y using ( D; out; in₁; in₂ )

  Xʟ : S
  Xʟ = U.D
```

<!--en-->
**Lemma** (`Xʟ-eq`{.Agda}) The internal union `Xʟ`{.Agda} has the same underlying set as `X`{.Agda}. **Proof** By extensionality of `V♯`{.Agda} (`extensionalV`{.Agda}) it suffices to compare memberships, and two truth values in [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} are equal when each implies the other (`Ω♯⁺≡`{.Agda}). So we prove the two implications `fwd`{.Agda} and `bwd`{.Agda}.
<!--zh-->
**引理** (`Xʟ-eq`{.Agda}) 内部并 `Xʟ`{.Agda} 与 `X`{.Agda} 有相同的底层集合。**证明** 由 `V♯`{.Agda} 的外延性 (`extensionalV`{.Agda})，只需比较成员关系，而 [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} 中的两个真值若互相蕴涵则相等 (`Ω♯⁺≡`{.Agda})。所以我们证明两个蕴涵 `fwd`{.Agda} 与 `bwd`{.Agda}。
<!--ja-->
**補題** (`Xʟ-eq`{.Agda}) 内部の合併 `Xʟ`{.Agda} は `X`{.Agda} と基礎となる集合が等しい。**証明** `V♯`{.Agda} の外延性 (`extensionalV`{.Agda}) により、所属を比べれば十分であり、[Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} の二つの真理値は互いに他を含意すれば等しい (`Ω♯⁺≡`{.Agda})。そこで二つの含意 `fwd`{.Agda} と `bwd`{.Agda} を示す。
<!--/-->

```agda
  Xʟ-eq : Xʟ .fst ≡ X
  Xʟ-eq = extensionalV {a = Xʟ .fst} {b = X} (λ z → Ω♯⁺≡ (fwd z) (bwd z))
    where
```

<!--en-->
For `fwd`{.Agda}, a member of the internal union is, by `out`{.Agda}, in `Lset κ`{.Agda} or in `Y`{.Agda}, in the sheaf-existential sense. The goal, membership in `X`{.Agda}, is a null proposition, so `rec♯`{.Agda} lets us use the two alternatives locally without choosing one.
<!--zh-->
对 `fwd`{.Agda}，内部并的元素由 `out`{.Agda} 在层化存在量化的意义下属于 `Lset κ`{.Agda} 或属于 `Y`{.Agda}。目标，即属于 `X`{.Agda}，是零化命题，所以 `rec♯`{.Agda} 允许我们局部使用这两种情形，而不必选定其中一种。
<!--ja-->
`fwd`{.Agda} では、内部の合併の要素は `out`{.Agda} により、層化存在量化の意味で `Lset κ`{.Agda} か `Y`{.Agda} に属する。目標である `X`{.Agda} への所属は零化命題なので、`rec♯`{.Agda} により、どちらか一方を選ぶことなく二つの場合を局所的に使える。
<!--/-->

```agda
    fwd : (z : V♯) → z ∈ᵗ Xʟ .fst → z ∈ᵗ X
    fwd z h = rec♯ ((z ∈ X) .fst) ((z ∈ X) .snd) go (U.out zS h)
      where
```

<!--en-->
The element `z`{.Agda} is constructible, being a member of the constructible set `Xʟ`{.Agda}, and this is what `out`{.Agda} asks for. The two cases are typed by `go`{.Agda}.
<!--zh-->
元素 `z`{.Agda} 是可构造的，因为它是可构造集合 `Xʟ`{.Agda} 的元素，这正是 `out`{.Agda} 所要求的。两种情形的类型由 `go`{.Agda} 给出。
<!--ja-->
要素 `z`{.Agda} は構成可能集合 `Xʟ`{.Agda} の要素なので構成可能であり、これが `out`{.Agda} の要求するものである。二つの場合の型は `go`{.Agda} が与える。
<!--/-->

```agda
      zS : S
      zS = z , isL-trans {x = Xʟ .fst} {y = z} h (Xʟ .snd)
      go : (z ∈ᵗ Lset (κ .fst)) ⊎ (z ∈ᵗ Pt.Y .fst) → z ∈ᵗ X
```

<!--en-->
A member of `Lset κ`{.Agda} belongs to `X`{.Agda} by `Lα∈X`{.Agda}. A member of `Y`{.Agda} equals `y`{.Agda} by `Y-out`{.Agda}, and `y`{.Agda} belongs to `X`{.Agda} by `x∈X`{.Agda}.
<!--zh-->
`Lset κ`{.Agda} 的元素由 `Lα∈X`{.Agda} 属于 `X`{.Agda}。`Y`{.Agda} 的元素由 `Y-out`{.Agda} 等于 `y`{.Agda}，而 `y`{.Agda} 由 `x∈X`{.Agda} 属于 `X`{.Agda}。
<!--ja-->
`Lset κ`{.Agda} の要素は `Lα∈X`{.Agda} により `X`{.Agda} に属する。`Y`{.Agda} の要素は `Y-out`{.Agda} により `y`{.Agda} に等しく、`y`{.Agda} は `x∈X`{.Agda} により `X`{.Agda} に属する。
<!--/-->

```agda
      go (inl hz) = UK.Lα∈X z hz
      go (inr hz) = subst (λ w → w ∈ᵗ X) (sym (Pt.Y-out zS hz)) UK.x∈X
```

<!--en-->
For `bwd`{.Agda}, a member of `X`{.Agda} is, by `X-mem`{.Agda}, in `Lset κ`{.Agda} or in the singleton of `y`{.Agda}, again in the sheaf-existential sense, and the goal, membership in `Xʟ`{.Agda}, is a null proposition.
<!--zh-->
对 `bwd`{.Agda}，`X`{.Agda} 的元素由 `X-mem`{.Agda} 同样在层化存在量化的意义下属于 `Lset κ`{.Agda} 或属于 `y`{.Agda} 的单元素集，而目标，即属于 `Xʟ`{.Agda}，是零化命题。
<!--ja-->
`bwd`{.Agda} では、`X`{.Agda} の要素は `X-mem`{.Agda} により、やはり層化存在量化の意味で `Lset κ`{.Agda} か `y`{.Agda} の一元集合に属し、目標である `Xʟ`{.Agda} への所属は零化命題である。
<!--/-->

```agda
    bwd : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Xʟ .fst
    bwd z h = rec♯ ((z ∈ Xʟ .fst) .fst) ((z ∈ Xʟ .fst) .snd) go (UK.X-mem z h)
      where
```

<!--en-->
A member of `Lset κ`{.Agda} enters the first part of the union through `in₁`{.Agda}; it is constructible by the transitivity of `isL`{.Agda}, because `Lκ`{.Agda} is constructible. The only member of the singleton equals `y`{.Agda} by `sgl≡`{.Agda}, and `y`{.Agda} enters the second part through `in₂`{.Agda} and `Y-in`{.Agda}.
<!--zh-->
`Lset κ`{.Agda} 的元素通过 `in₁`{.Agda} 进入并的第一部分；因为 `Lκ`{.Agda} 是可构造的，由 `isL`{.Agda} 的传递性它是可构造的。单元素集的唯一元素由 `sgl≡`{.Agda} 等于 `y`{.Agda}，而 `y`{.Agda} 通过 `in₂`{.Agda} 与 `Y-in`{.Agda} 进入第二部分。
<!--ja-->
`Lset κ`{.Agda} の要素は `in₁`{.Agda} を通して合併の第一の部分に入る。`Lκ`{.Agda} が構成可能なので、`isL`{.Agda} の推移性によりその要素は構成可能である。一元集合の唯一の要素は `sgl≡`{.Agda} により `y`{.Agda} に等しく、`y`{.Agda} は `in₂`{.Agda} と `Y-in`{.Agda} を通して第二の部分に入る。
<!--/-->

```agda
      go : (z ∈ᵗ Lset (κ .fst)) ⊎ (z ∈ᵗ ⁅ y .fst ⁆s) → z ∈ᵗ Xʟ .fst
      go (inl hz) = U.in₁ (z , isL-trans {x = Lset (κ .fst)} {y = z} hz (Lκ .snd)) hz
      go (inr hz) = subst (λ w → w ∈ᵗ Xʟ .fst) (sym (UK.sgl≡ z hz)) (U.in₂ y Pt.Y-in)
```

<!--en-->
**Lemma** (`X-isL`{.Agda}) The start set is constructible, because the internal union is, and the two have the same underlying set. We package `X`{.Agda} with this proof as the element `XS`{.Agda} of `S`{.Agda}.
<!--zh-->
**引理** (`X-isL`{.Agda}) 起始集合是可构造的，因为内部并是可构造的，而二者的底层集合相同。我们把 `X`{.Agda} 连同这个证明打包成 `S`{.Agda} 的元素 `XS`{.Agda}。
<!--ja-->
**補題** (`X-isL`{.Agda}) 始集合は構成可能である。内部の合併が構成可能であり、両者の基礎となる集合が等しいからである。`X`{.Agda} をこの証明とともに、`S`{.Agda} の要素 `XS`{.Agda} にまとめる。
<!--/-->

```agda
  X-isL : ⟨ isL X ⟩
  X-isL = subst (λ w → ⟨ isL w ⟩) Xʟ-eq (Xʟ .snd)

  XS : S
  XS = X , X-isL
```

<!--en-->
**Lemma** (`pairκ`{.Agda}) The square law for the infinite internal cardinal `κ`{.Agda}: the set `prodL κ`{.Agda} of ordered pairs of elements of `κ`{.Agda} injects into `κ`{.Agda} by a coded injection. It absorbs the product that the tagged union will produce back into `κ`{.Agda}.
<!--zh-->
**引理** (`pairκ`{.Agda}) 无穷内部基数 `κ`{.Agda} 的平方律：`κ`{.Agda} 的元素的有序对所成之集 `prodL κ`{.Agda} 通过编码单射单射到 `κ`{.Agda} 中。它把带标签的并将产生的乘积重新吸收到 `κ`{.Agda} 中。
<!--ja-->
**補題** (`pairκ`{.Agda}) 無限な内部基数 `κ`{.Agda} に対する平方律。`κ`{.Agda} の要素の順序対全体の集合 `prodL κ`{.Agda} は、符号化された単射によって `κ`{.Agda} へ単射に入る。これは、タグ付き合併が作る積をふたたび `κ`{.Agda} に収める。
<!--/-->

```agda
  pairκ : InjL (prodL κ) κ
  pairκ = pair-law κ oκ cκ κ∉ω
```

<!--en-->
**Lemma** (`base`{.Agda}) The start set injects into `κ`{.Agda}. **Proof** The stage estimate `stage-counted`{.Agda} gives a coded injection of `Lκ`{.Agda} into `κ`{.Agda}; its last argument `refl`{.Agda} says that `Lκ`{.Agda} has the underlying set `Lset κ`{.Agda}. The point `Y`{.Agda} injects by `Pt.injL`{.Agda}. The function `tag-union`{.Agda} tags the two parts with the numerals `0`{.Agda} and `1`{.Agda} and injects their union into `prodL κ`{.Agda}, and `pairκ`{.Agda} continues into `κ`{.Agda}. Finally `move`{.Agda} carries the resulting injection from `Xʟ`{.Agda} to `XS`{.Agda}, which have the same underlying set by `Xʟ-eq`{.Agda}.
<!--zh-->
**引理** (`base`{.Agda}) 起始集合单射到 `κ`{.Agda} 中。**证明** 层估计 `stage-counted`{.Agda} 给出 `Lκ`{.Agda} 到 `κ`{.Agda} 的编码单射；它的最后一个自变元 `refl`{.Agda} 说 `Lκ`{.Agda} 的底层集合是 `Lset κ`{.Agda}。点 `Y`{.Agda} 由 `Pt.injL`{.Agda} 单射。函数 `tag-union`{.Agda} 用数码 `0`{.Agda} 与 `1`{.Agda} 给两个部分加标签，把它们的并单射到 `prodL κ`{.Agda} 中，再由 `pairκ`{.Agda} 继续进入 `κ`{.Agda}。最后 `move`{.Agda} 把所得单射从 `Xʟ`{.Agda} 搬到 `XS`{.Agda}，二者的底层集合由 `Xʟ-eq`{.Agda} 相同。
<!--ja-->
**補題** (`base`{.Agda}) 始集合は `κ`{.Agda} へ単射に入る。**証明** 段階の評価 `stage-counted`{.Agda} が `Lκ`{.Agda} から `κ`{.Agda} への符号化された単射を与える。その最後の引数 `refl`{.Agda} は、`Lκ`{.Agda} の基礎となる集合が `Lset κ`{.Agda} であることを述べる。一点集合 `Y`{.Agda} は `Pt.injL`{.Agda} で単射に入る。関数 `tag-union`{.Agda} は二つの部分に数項 `0`{.Agda} と `1`{.Agda} のタグを付けて、その合併を `prodL κ`{.Agda} へ単射に入れ、`pairκ`{.Agda} が `κ`{.Agda} へ続ける。最後に `move`{.Agda} が、得られた単射を `Xʟ`{.Agda} から `XS`{.Agda} へ運ぶ。両者の基礎となる集合は `Xʟ-eq`{.Agda} により等しい。
<!--/-->

```agda
  base : InjL XS κ
  base = move Xʟ XS κ κ Xʟ-eq refl
    (injl-trans Xʟ (prodL κ) κ
      (tag-union κ (num∈κ 0) (num∈κ 1) Lκ Pt.Y (stage-counted κ Lκ oκ κ∉ω refl) Pt.injL)
      pairκ)
```

<!--en-->
Finally the elementarity `elem`{.Agda} of the hull of `X`{.Agda} in `Lset lam`{.Agda} comes from `HullElemDown`{.Agda}, and the counting of hulls turns `base`{.Agda} into `hull↪κ`{.Agda}, the coded injection of the hull into `κ`{.Agda}. It uses that `κ`{.Agda} is an infinite cardinal.
<!--zh-->
最后，`X`{.Agda} 在 `Lset lam`{.Agda} 中的壳的初等性 `elem`{.Agda} 来自 `HullElemDown`{.Agda}，而壳的计数把 `base`{.Agda} 变成 `hull↪κ`{.Agda}，即壳到 `κ`{.Agda} 的编码单射。它用到 `κ`{.Agda} 是无穷基数。
<!--ja-->
最後に、`X`{.Agda} の `Lset lam`{.Agda} における包の初等性 `elem`{.Agda} は `HullElemDown`{.Agda} から得られ、包の計数が `base`{.Agda} を、包から `κ`{.Agda} への符号化された単射 `hull↪κ`{.Agda} に変える。これは `κ`{.Agda} が無限基数であることを使う。
<!--/-->

```agda
  elem = HullElemDown.elem lam ordλ X UK.X⊆Lλ UK.∅∈λ

  hull↪κ = Count.hull↪κ lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ elem sup X-isL κ oκ cκ κ∉ω base
```

<!--en-->
Now the module `Site`{.Agda} of the stage estimate applies to `X`{.Agda}. It returns the ordinal `β`{.Agda}, its packaging `βL`{.Agda} as a constructible set, the equation `ext`{.Agda} saying that the collapse of the hull is `Lset β`{.Agda}, the stage `Lβ`{.Agda} as a constructible set, the hull `hullL`{.Agda} and the coded injection `Lβ↪M`{.Agda} of the stage into the hull.
<!--zh-->
现在把层估计中的模块 `Site`{.Agda} 用于 `X`{.Agda}。它返回序数 `β`{.Agda}，它作为可构造集合的打包 `βL`{.Agda}，说壳的塌缩就是 `Lset β`{.Agda} 的等式 `ext`{.Agda}，作为可构造集合的层 `Lβ`{.Agda}，壳 `hullL`{.Agda}，以及该层到壳中的编码单射 `Lβ↪M`{.Agda}。
<!--ja-->
ここで段階の評価のモジュール `Site`{.Agda} を `X`{.Agda} に適用する。結果は、順序数 `β`{.Agda}、それを構成可能集合にまとめた `βL`{.Agda}、包の崩壊が `Lset β`{.Agda} であるという等式 `ext`{.Agda}、構成可能集合としての段階 `Lβ`{.Agda}、包 `hullL`{.Agda}、そして段階から包への符号化された単射 `Lβ↪M`{.Agda} である。
<!--/-->

```agda
  module St = Site lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ elem sup X-isL
    using ( β; oβ; ext; Lβ; βL; hullL; Lβ↪M )
```

<!--en-->
To locate `y`{.Agda} in the collapse we need the hull `M`{.Agda} again, the inclusion `X⊆M`{.Agda} of the start set into it, and the collapse `π`{.Agda} with its image `πX`{.Agda}, the theorem `fixes`{.Agda} on fixed points and the rule `πX-intro`{.Agda} for membership in the image.
<!--zh-->
要在塌缩中定位 `y`{.Agda}，我们再次需要壳 `M`{.Agda}、起始集合到壳中的包含 `X⊆M`{.Agda}，以及塌缩 `π`{.Agda} 及其像 `πX`{.Agda}、关于不动点的定理 `fixes`{.Agda} 和关于属于该像的规则 `πX-intro`{.Agda}。
<!--ja-->
崩壊の中で `y`{.Agda} の位置を調べるために、包 `M`{.Agda}、始集合の包への包含 `X⊆M`{.Agda}、崩壊 `π`{.Agda} とその像 `πX`{.Agda}、不動点についての定理 `fixes`{.Agda}、像への所属の規則 `πX-intro`{.Agda} をふたたび必要とする。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ
    using ( πX; π; fixes; πX-intro )
```

<!--en-->
**Lemma** (`y∈M`{.Agda}) The set `y`{.Agda} belongs to the hull, because it belongs to the start set and the start set is included in the hull.
<!--zh-->
**引理** (`y∈M`{.Agda}) 集合 `y`{.Agda} 属于壳，因为它属于起始集合，而起始集合包含于壳。
<!--ja-->
**補題** (`y∈M`{.Agda}) 集合 `y`{.Agda} は包に属する。始集合に属し、始集合は包に含まれるからである。
<!--/-->

```agda
  y∈M : y .fst ∈ᵗ HS.M
  y∈M = HSH.X⊆M (y .fst) UK.x∈X
```

<!--en-->
**Lemma** (`πy`{.Agda}) The collapse fixes `y`{.Agda}. **Proof** The theorem `fixes`{.Agda} says that the collapse is the identity on any transitive subset of the hull. The start set is transitive (`Xtr`{.Agda}), is included in the hull, and has `y`{.Agda} as a member.
<!--zh-->
**引理** (`πy`{.Agda}) 塌缩固定 `y`{.Agda}。**证明** 定理 `fixes`{.Agda} 说，塌缩在壳的任何传递子集上是恒等映射。起始集合是传递的 (`Xtr`{.Agda})，包含于壳，并以 `y`{.Agda} 为元素。
<!--ja-->
**補題** (`πy`{.Agda}) 崩壊は `y`{.Agda} を動かさない。**証明** 定理 `fixes`{.Agda} は、崩壊が包の任意の推移的部分集合の上で恒等写像であることを述べる。始集合は推移的 (`Xtr`{.Agda}) で、包に含まれ、`y`{.Agda} を要素にもつ。
<!--/-->

```agda
  πy : HSC.π (y .fst) ≡ y .fst
  πy = HSC.fixes X HSH.X⊆M UK.Xtr (y .fst) UK.x∈X
```

<!--en-->
**Lemma** (`y∈Lβ`{.Agda}) The set `y`{.Agda} belongs to the stage `Lset β`{.Agda}. **Proof** Since `y`{.Agda} belongs to the hull, its image `π y`{.Agda} belongs to the image of the collapse (`πX-intro`{.Agda}), which is `Lset β`{.Agda} by `ext`{.Agda}. The previous lemma replaces `π y`{.Agda} by `y`{.Agda}. The collapse has not replaced `y`{.Agda} by another set: it has located the original `y`{.Agda} in a controlled stage.
<!--zh-->
**引理** (`y∈Lβ`{.Agda}) 集合 `y`{.Agda} 属于层 `Lset β`{.Agda}。**证明** 因为 `y`{.Agda} 属于壳，它的像 `π y`{.Agda} 属于塌缩的像 (`πX-intro`{.Agda})，由 `ext`{.Agda} 这个像就是 `Lset β`{.Agda}。上一条引理把 `π y`{.Agda} 换成 `y`{.Agda}。塌缩并没有用另一个集合替换 `y`{.Agda}，而是把原来的 `y`{.Agda} 定位在一个受控的层中。
<!--ja-->
**補題** (`y∈Lβ`{.Agda}) 集合 `y`{.Agda} は段階 `Lset β`{.Agda} に属する。**証明** `y`{.Agda} は包に属するので、その像 `π y`{.Agda} は崩壊の像に属し (`πX-intro`{.Agda})、この像は `ext`{.Agda} により `Lset β`{.Agda} である。直前の補題が `π y`{.Agda} を `y`{.Agda} に置き換える。崩壊は `y`{.Agda} を別の集合に置き換えたのではなく、元の `y`{.Agda} を制御された段階の中に位置づけたのである。
<!--/-->

```agda
  y∈Lβ : y .fst ∈ᵗ Lset St.β
  y∈Lβ = subst (λ w → w ∈ᵗ Lset St.β) πy
    (subst (λ w → HSC.π (y .fst) ∈ᵗ w) St.ext (HSC.πX-intro (y .fst) y∈M))
```

<!--en-->
**Lemma** (`β↪κ`{.Agda}) The ordinal `β`{.Agda} injects into `κ`{.Agda} by a coded injection. **Proof** Every member of `β`{.Agda} lies in `Lset β`{.Agda} by `ord⊆Lset`{.Agda}, so `inclusion-coded`{.Agda} injects `βL`{.Agda} into `Lβ`{.Agda}. Then `Lβ↪M`{.Agda} continues into the hull and `hull↪κ`{.Agda} into `κ`{.Agda}, and `injl-trans`{.Agda} composes the three coded injections.
<!--zh-->
**引理** (`β↪κ`{.Agda}) 序数 `β`{.Agda} 通过编码单射单射到 `κ`{.Agda} 中。**证明** `β`{.Agda} 的每个元素由 `ord⊆Lset`{.Agda} 属于 `Lset β`{.Agda}，所以 `inclusion-coded`{.Agda} 把 `βL`{.Agda} 单射到 `Lβ`{.Agda}。随后 `Lβ↪M`{.Agda} 进入壳，`hull↪κ`{.Agda} 进入 `κ`{.Agda}，由 `injl-trans`{.Agda} 复合这三个编码单射。
<!--ja-->
**補題** (`β↪κ`{.Agda}) 順序数 `β`{.Agda} は、符号化された単射によって `κ`{.Agda} へ単射に入る。**証明** `β`{.Agda} の各要素は `ord⊆Lset`{.Agda} により `Lset β`{.Agda} に属するので、`inclusion-coded`{.Agda} が `βL`{.Agda} を `Lβ`{.Agda} へ単射に入れる。続いて `Lβ↪M`{.Agda} で包へ、`hull↪κ`{.Agda} で `κ`{.Agda} へ進み、`injl-trans`{.Agda} が三つの符号化された単射を合成する。
<!--/-->

```agda
  β↪κ : InjL St.βL κ
  β↪κ = injl-trans St.βL St.Lβ κ
    (inclusion-coded St.βL St.Lβ (λ z hz → ord⊆Lset St.β St.oβ z hz))
    (injl-trans St.Lβ St.hullL κ St.Lβ↪M hull↪κ)
```

<!--en-->
**Lemma** (`result`{.Agda}) There is a constructible ordinal `b`{.Agda} such that `y`{.Agda} lies in the stage `Lset b`{.Agda} and `b`{.Agda} injects into `κ`{.Agda} by a coded injection. **Proof** We take `b`{.Agda} to be `βL`{.Agda}, the ordinal `β`{.Agda} packaged as a constructible set, and collect the ordinality `oβ`{.Agda}, the landing `y∈Lβ`{.Agda} and the injection `β↪κ`{.Agda}.
<!--zh-->
**引理** (`result`{.Agda}) 存在可构造序数 `b`{.Agda}，使 `y`{.Agda} 落在层 `Lset b`{.Agda} 中，并且 `b`{.Agda} 通过编码单射单射到 `κ`{.Agda} 中。**证明** 取 `b`{.Agda} 为 `βL`{.Agda}，即打包成可构造集合的序数 `β`{.Agda}，并汇集序数性 `oβ`{.Agda}、落点 `y∈Lβ`{.Agda} 与单射 `β↪κ`{.Agda}。
<!--ja-->
**補題** (`result`{.Agda}) 構成可能な順序数 `b`{.Agda} で、`y`{.Agda} が段階 `Lset b`{.Agda} に入り、`b`{.Agda} が符号化された単射によって `κ`{.Agda} へ単射に入るものが存在する。**証明** `b`{.Agda} として `βL`{.Agda}、すなわち構成可能集合にまとめた順序数 `β`{.Agda} をとり、順序数性 `oβ`{.Agda}、着地 `y∈Lβ`{.Agda}、単射 `β↪κ`{.Agda} を集める。
<!--/-->

```agda
  result : Σ[ b ∶ S ] (IsOrd (b .fst) × y .fst ∈ᵗ Lset (b .fst) × InjL b κ)
  result = St.βL , St.oβ , y∈Lβ , β↪κ
```

</div>
</details>

<!--en-->
## The bounded subset theorem

The lemma `result`{.Agda} gives an explicit ordinal, but that ordinal comes out of the choices made inside the proof: the stage index `α₀`{.Agda}, the superadequate index `lam`{.Agda} and the hull. The theorem therefore states its conclusion as a sheaf existential, which records that such an ordinal exists, with its ordinality, the landing of `y`{.Agda} in its stage and the injection, and selects neither a least stage nor a uniform choice of the ordinal as `y`{.Agda} varies.

**Theorem** (`internal-bounded-subset`{.Agda}) The estimate `InternalBoundedSubset`{.Agda} holds.
<!--zh-->
## 有界子集定理

引理 `result`{.Agda} 给出一个显式的序数，但这个序数来自证明内部所作的选取：层索引 `α₀`{.Agda}、超充分索引 `lam`{.Agda} 和壳。因此定理把结论陈述为层化存在量化，它记录这样的序数存在，连同序数性、`y`{.Agda} 在其层中的落点与单射，既不选取最小的层，也不随 `y`{.Agda} 的变化统一选取序数。

**定理** (`internal-bounded-subset`{.Agda}) 估计 `InternalBoundedSubset`{.Agda} 成立。
<!--ja-->
## 有界部分集合定理

補題 `result`{.Agda} は明示的な順序数を与えるが、その順序数は証明の内部での選択、すなわち段階の添字 `α₀`{.Agda}、強化された十分な添字 `lam`{.Agda}、包から出てくる。そこで定理は結論を層化存在量化として述べる。これは、そのような順序数が、順序数性、`y`{.Agda} のその段階への着地、単射とともに存在することを記録するだけで、最小の段階も、`y`{.Agda} が動くときの順序数の一様な選択も与えない。

**定理** (`internal-bounded-subset`{.Agda}) 評価 `InternalBoundedSubset`{.Agda} が成り立つ。
<!--/-->

```agda
internal-bounded-subset : InternalBoundedSubset
```

<!--en-->
**Proof** For given `κ`{.Agda} and `y`{.Agda}, the witness `At.result`{.Agda} is wrapped into the sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 对给定的 `κ`{.Agda} 与 `y`{.Agda}，见证 `At.result`{.Agda} 由 `∣_∣♯`{.Agda} 装入层化存在量化。
<!--ja-->
**証明** 与えられた `κ`{.Agda} と `y`{.Agda} について、証人 `At.result`{.Agda} を `∣_∣♯`{.Agda} で層化存在量化に入れる。
<!--/-->

```agda
internal-bounded-subset κ oκ cκ κ∉ω y y⊆κ =
  ∣ At.result κ oκ cκ κ∉ω y y⊆κ ∣♯
```

<!--en-->
## Recap

The chapter placed a subset `y`{.Agda} of an infinite internal cardinal `κ`{.Agda} in a stage whose index injects into `κ`{.Agda}. The start set `X`{.Agda}, the union of `Lset κ`{.Agda} and the singleton of `y`{.Agda}, is transitive and constructible; the stage estimate, the singleton, the tagged union and the square law count it by `κ`{.Agda}; the counting of hulls carries the bound to the Skolem hull; and the module `Site`{.Agda} identifies the collapse of the hull with a stage `Lset β`{.Agda} that contains `y`{.Agda}, because the collapse fixes `y`{.Agda}. The theorem `internal-bounded-subset`{.Agda} states the result as a sheaf existential.
<!--zh-->
## 小结

本章把无穷内部基数 `κ`{.Agda} 的子集 `y`{.Agda} 放进一个索引可单射到 `κ`{.Agda} 的层中。起始集合 `X`{.Agda}，即 `Lset κ`{.Agda} 与 `y`{.Agda} 的单元素集之并，是传递的、可构造的；层估计、单元素集、带标签的并与平方律用 `κ`{.Agda} 对它计数；壳的计数把这个界带到 Skolem 壳上；模块 `Site`{.Agda} 则把壳的塌缩等同于包含 `y`{.Agda} 的层 `Lset β`{.Agda}，因为塌缩固定 `y`{.Agda}。定理 `internal-bounded-subset`{.Agda} 把结果陈述为层化存在量化。
<!--ja-->
## まとめ

本章は、無限な内部基数 `κ`{.Agda} の部分集合 `y`{.Agda} を、添字が `κ`{.Agda} へ単射に入る段階の中に置いた。`Lset κ`{.Agda} と `y`{.Agda} の一元集合の合併である始集合 `X`{.Agda} は推移的かつ構成可能であり、段階の評価、一元集合、タグ付き合併、平方律がそれを `κ`{.Agda} で数え、包の計数がこの上界を Skolem 包へ運び、モジュール `Site`{.Agda} が、包の崩壊を `y`{.Agda} を含む段階 `Lset β`{.Agda} と同一視する。崩壊が `y`{.Agda} を動かさないからである。定理 `internal-bounded-subset`{.Agda} は結果を層化存在量化として述べる。
<!--/-->
