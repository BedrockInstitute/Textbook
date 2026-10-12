```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Adequate stages for the GCH argument
<!--zh-->
# GCH 论证所需的充分层
<!--ja-->
# GCH の議論に必要な十分な段階
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter defines [adequate stages]{.term-intro #adequate-stage} (`Adequate`{.Agda}): an ordinal index is adequate when it is closed under successor, contains the ordinal of natural numbers and, for each of its members, has in its stage the four witness sets used by the internal descriptions (the hierarchy graph, the codes, the satisfaction table and the tower of environments). It constructs an adequate stage above any ordinal (`adequate-above`{.Agda}) and a [superadequate stage]{.term-intro #superadequate-stage}, whose members are all locally covered by smaller adequate stages (`superadequate-above`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章定义[充分层]{.term-intro #adequate-stage} (`Adequate`{.Agda})：序数索引是充分的，当且仅当它对后继封闭、包含自然数的序数，并且对它的每个元素，其[层]{.term-ref #stage}中都含有内部描述所用的四个见证集合，即[层级]{.term-ref #hierarchy}图、码集、满足关系表与环境塔。本章在任意序数之上构造一个充分层 (`adequate-above`{.Agda})，并构造一个[超充分层]{.term-intro #superadequate-stage}，其索引的每个元素都被更小的充分层局部覆盖 (`superadequate-above`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、後者について閉じ、自然数の順序数を含み、添字の各要素について内部記述で使う四つの証人集合 (階層のグラフ、コードの集合、充足関係表、環境の塔) を自らの段階にもつ順序数の添字として、[十分な段階]{.term-intro #adequate-stage}を定義する (`Adequate`{.Agda})。さらに、任意の順序数より上の十分な段階 (`adequate-above`{.Agda}) と、その添字の各要素がより小さい十分な段階によって局所的に覆われる[強化された十分な段階]{.term-intro #superadequate-stage} (`superadequate-above`{.Agda}) を構成する。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.AdequateStages {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( ⊤̇ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ω )
open import L.Constructible {ℓ} Ω♯r using
  ( 𝒮ʟ; isL; IsOrd; isPropIsOrd; Lset; Lset-mono; Lset→isL; 𝒟ₒ-intro )
open import L.Ordinal {ℓ} Ω♯r using ( boundingOrd; bound2; setUnion-ord; mem-ord; suc-ord; ω-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Hierarchy {ℓ} (NullResizing→Description nr) Ω♯r using ( hierL )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; Lset-suc )
open import L.Coding.CodeSet {ℓ} (NullResizing→Description nr) Ω♯r using ( AllCodes )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Coding.EnvironmentTower {ℓ} (NullResizing→Description nr) Ω♯r using ( module Tower )
open import L.Coding.SatisfactionGraphSet {ℓ} (NullResizing→Description nr) Ω♯r using ( module SatGraph )
```

<!--en-->
## The four witness sets

The internal descriptions of the preceding chapters concern a stage `Lset c`{.Agda} of the constructible hierarchy, for an ordinal `c`{.Agda}. Each of them is realized by a constructible set. The table `hierL`{.Agda} records the stages below `c`{.Agda}, the set `AllCodes`{.Agda} collects the keys of the formulas over the stage, the set `SatGraph.pairs`{.Agda} is the graph of the uniform satisfaction on these keys, and the tower `Tower.tower`{.Agda} collects the environments of every finite length. A bounded formula can speak about these four sets only if it can quantify over them, and for that they must lie together in one constructible stage. This chapter produces ordinals whose stage contains the four sets of each of their members, which is what it means for a stage to be adequate.

Elements of the constructible universe are sets together with a proof of constructibility, and `S`{.Agda} is their type. Membership in the cumulative hierarchy is `x ∈ᵗ y`{.Agda}.
<!--zh-->
## 四个见证集合

前几章的内部描述所涉及的，是可构造层级中序数 `c`{.Agda} 的[层]{.term-ref #stage} `Lset c`{.Agda}。每一条描述都由一个可构造集合实现。表 `hierL`{.Agda} 记录 `c`{.Agda} 之下的各[层]{.term-ref #stage}，集合 `AllCodes`{.Agda} 汇集该[层]{.term-ref #stage}上各公式的键，集合 `SatGraph.pairs`{.Agda} 是这些键上一致满足关系的图，塔 `Tower.tower`{.Agda} 汇集每个有限长度的环境。有界公式只有能对这四个集合量化，才能谈论它们，而这要求它们同在一个可构造[层]{.term-ref #stage}之中。本章要产生这样的序数：它的[层]{.term-ref #stage}含有它每个元素的四个集合，这正是充分性所要求的。

可构造宇宙的元素是带有可构造性证明的集合，`S`{.Agda} 是它们的类型。累积层级中的成员关系记作 `x ∈ᵗ y`{.Agda}。
<!--ja-->
## 四つの証人集合

前の諸章の内部記述が扱うのは、構成可能階層の、順序数 `c`{.Agda} についての[段階]{.term-ref #stage} `Lset c`{.Agda} である。それぞれは構成可能集合で実現される。表 `hierL`{.Agda} は `c`{.Agda} より下の段階を記録し、集合 `AllCodes`{.Agda} はその段階の上の論理式の鍵を集め、集合 `SatGraph.pairs`{.Agda} はこれらの鍵での一様な充足関係のグラフであり、塔 `Tower.tower`{.Agda} はすべての有限の長さの環境を集める。有界な論理式がこの四つの集合について語れるのは、それらについて量化できるときだけであり、そのためにはそれらが一つの構成可能な段階にまとまって入っていなければならない。本章は、各要素の四つの集合をその段階に含むような順序数を作る。これが十分性の要求である。

構成可能宇宙の要素は構成可能性の証明を伴う集合であり、`S`{.Agda} はその型である。累積階層での帰属関係は `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The module `At`{.Agda} fixes an ordinal `c`{.Agda} and builds the four sets over the stage `Lset c`{.Agda}. They are produced as elements of `S`{.Agda}, so that their first components are the sets whose membership in a later stage is required.
<!--zh-->
模块 `At`{.Agda} 固定序数 `c`{.Agda}，并在[层]{.term-ref #stage} `Lset c`{.Agda} 之上构造这四个集合。它们作为 `S`{.Agda} 的元素产生，于是它们的第一分量就是需要属于某个更晚的[层]{.term-ref #stage}的那些集合。
<!--ja-->
モジュール `At`{.Agda} は順序数 `c`{.Agda} を固定し、段階 `Lset c`{.Agda} の上に四つの集合を作る。それらは `S`{.Agda} の要素として作られ、その第一成分が、後の段階への帰属が求められる集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (c : V♯) (oc : IsOrd c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`LsetS`{.Agda}) The stage with its proof of constructibility is an element `A`{.Agda} of `S`{.Agda}, the carrier over which the codes, the table and the tower are formed. The ordinal `c`{.Agda} is itself constructible: it belongs to `Lset (sucV c)`{.Agda} by `ord∈Lset-suc`{.Agda}, and `Lset→isL`{.Agda} turns this into the proof `cL`{.Agda}, which the hierarchy table takes as input.
<!--zh-->
**定义** (`LsetS`{.Agda}) [层]{.term-ref #stage}连同它可构造的证明是 `S`{.Agda} 的一个元素 `A`{.Agda}，它是形成码、表与塔的载体。序数 `c`{.Agda} 本身是可构造的：由 `ord∈Lset-suc`{.Agda} 它属于 `Lset (sucV c)`{.Agda}，`Lset→isL`{.Agda} 把这一点变成证明 `cL`{.Agda}，这是层级表所需的输入。
<!--ja-->
**定義** (`LsetS`{.Agda}) 段階と構成可能性の証明の組は `S`{.Agda} の要素 `A`{.Agda} であり、符号、表、塔を作る台である。順序数 `c`{.Agda} 自身も構成可能である。`ord∈Lset-suc`{.Agda} により `c`{.Agda} は `Lset (sucV c)`{.Agda} に属し、`Lset→isL`{.Agda} がこれを証明 `cL`{.Agda} に変える。これは階層の表が入力として取る。
<!--/-->

```agda
  A : S
  A = LsetS c oc
  cL : ⟨ isL c ⟩
  cL = Lset→isL (sucV c) (suc-ord oc) c (ord∈Lset-suc c oc)
```

<!--en-->
**Construction** (`hier`{.Agda} `codes`{.Agda})

- `hier`{.Agda} The table of the stages below `c`{.Agda}, whose members are the pairs of an index below `c`{.Agda} with the stage of that index.
- `codes`{.Agda} The set of the keys of all formulas over `A`{.Agda}, each key being the pair of an arity and the code of a formula.
<!--zh-->
**构造** (`hier`{.Agda} `codes`{.Agda})

- `hier`{.Agda} `c`{.Agda} 之下各[层]{.term-ref #stage}的表，其成员是 `c`{.Agda} 之下的索引同该索引的[层]{.term-ref #stage}所成的有序对。
- `codes`{.Agda} `A`{.Agda} 上全体公式的键之集，每个键是元数与公式的码所成的有序对。
<!--ja-->
**構成** (`hier`{.Agda} `codes`{.Agda})

- `hier`{.Agda} `c`{.Agda} より下の段階の表。その要素は、`c`{.Agda} より下の添字とその添字の段階の順序対である。
- `codes`{.Agda} `A`{.Agda} 上のすべての論理式の鍵の集合。各鍵はアリティと論理式の符号の順序対である。
<!--/-->

```agda
  hier : S
  hier = hierL c cL oc
  codes : S
  codes = AllCodes A
```

<!--en-->
**Construction** (`table`{.Agda} `tower`{.Agda})

- `table`{.Agda} The graph of the uniform satisfaction over `A`{.Agda}: the set of the pairs of a code with its satisfaction value.
- `tower`{.Agda} The environment tower over `A`{.Agda}: the pairs of each numeral with the set of environments of that length.
<!--zh-->
**构造** (`table`{.Agda} `tower`{.Agda})

- `table`{.Agda} `A`{.Agda} 上一致满足关系的图：码与它的满足关系取值所成的有序对之集。
- `tower`{.Agda} `A`{.Agda} 上的环境塔：每个数码同该长度的环境之集所成的有序对。
<!--ja-->
**構成** (`table`{.Agda} `tower`{.Agda})

- `table`{.Agda} `A`{.Agda} 上の一様な充足関係のグラフ。符号とその充足関係の値の順序対の集合である。
- `tower`{.Agda} `A`{.Agda} 上の環境の塔。各数項と、その長さの環境の集合の対である。
<!--/-->

```agda
  table : S
  table = SatGraph.pairs A
  tower : S
  tower = Tower.tower A
```

</div>
</details>

<!--en-->
## The witness condition

Fix a set `K`{.Agda}, which will be a constructible stage, and an ordinal `c`{.Agda}. The witness condition says that the four sets of `c`{.Agda} belong to `K`{.Agda}. It quantifies over a proof `oc`{.Agda} that `c`{.Agda} is an ordinal, instead of storing one, because the sets are defined only for ordinals and the condition should not depend on a preferred proof.

**Definition** (`Witnesses`{.Agda}) The first three memberships say that the hierarchy table, the set of codes and the satisfaction table belong to `K`{.Agda}.
<!--zh-->
## 见证条件

固定一个集合 `K`{.Agda}，它将是某个可构造[层]{.term-ref #stage}，再固定一个序数 `c`{.Agda}。见证条件说 `c`{.Agda} 的四个集合属于 `K`{.Agda}。它对 `c`{.Agda} 是序数的证明 `oc`{.Agda} 量化，而不是存储一个证明，因为这些集合只对序数有定义，条件不应依赖某个选定的证明。

**定义** (`Witnesses`{.Agda}) 前三个成员关系说，层级表、码集与满足关系表属于 `K`{.Agda}。
<!--ja-->
## 証人の条件

集合 `K`{.Agda} を固定する。これは構成可能な段階になる。さらに順序数 `c`{.Agda} を固定する。証人の条件は、`c`{.Agda} の四つの集合が `K`{.Agda} に属することを述べる。これらの集合は順序数に対してしか定義されず、条件が選ばれた証明に依存してはならないので、条件は `c`{.Agda} が順序数であることの証明 `oc`{.Agda} を保存せず、それについて量化する。

**定義** (`Witnesses`{.Agda}) 最初の三つの帰属は、階層の表、符号の集合、充足関係表が `K`{.Agda} に属することを述べる。
<!--/-->

```agda
Witnesses : V♯ → V♯ → Type (ℓ-suc ℓ)
Witnesses K c = (oc : IsOrd c)
  → (At.hier c oc) .fst ∈ᵗ K
  × (At.codes c oc) .fst ∈ᵗ K
  × (At.table c oc) .fst ∈ᵗ K
```

<!--en-->
The fourth membership completes the condition: the environment tower belongs to the same set `K`{.Agda}.
<!--zh-->
第四个成员关系完成这一条件：环境塔属于同一个集合 `K`{.Agda}。
<!--ja-->
四つ目の帰属が条件を完成させる。環境の塔が同じ集合 `K`{.Agda} に属する。
<!--/-->

```agda
  × (At.tower c oc) .fst ∈ᵗ K
```

<!--en-->
**Lemma** (`isPropWitnesses`{.Agda}) The witness condition is a proposition. Each membership is a proposition, and a product of propositions, and a dependent function into a product of propositions, are again propositions. **Proof** The components are combined by `isProp×`{.Agda} and `isPropΠ`{.Agda}.
<!--zh-->
**引理** (`isPropWitnesses`{.Agda}) 见证条件是命题。每个成员关系都是命题，命题的积以及取值于命题之积的依值函数仍是命题。**证明** 各分量由 `isProp×`{.Agda} 与 `isPropΠ`{.Agda} 组合。
<!--ja-->
**補題** (`isPropWitnesses`{.Agda}) 証人の条件は命題である。各帰属は命題であり、命題の積と、命題の積に値をとる依存関数は、再び命題である。**証明** 各成分は `isProp×`{.Agda} と `isPropΠ`{.Agda} で組み合わされる。
<!--/-->

```agda
isPropWitnesses : (K c : V♯) → isProp (Witnesses K c)
isPropWitnesses K c = isPropΠ λ oc →
  isProp× (((At.hier c oc) .fst ∈ K) .fst .snd)
    (isProp× (((At.codes c oc) .fst ∈ K) .fst .snd)
      (isProp× (((At.table c oc) .fst ∈ K) .fst .snd) (((At.tower c oc) .fst ∈ K) .fst .snd)))
```

<!--en-->
**Construction** (`Witnessesₚ`{.Agda}) The condition packaged with its proof of propositionhood is a proposition at the level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**构造** (`Witnessesₚ`{.Agda}) 连同它是命题的证明一起打包的条件，是等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
**構成** (`Witnessesₚ`{.Agda}) 命題であることの証明と一緒に包んだ条件は、レベル `ℓ-suc ℓ`{.Agda} の命題である。
<!--/-->

```agda
Witnessesₚ : V♯ → V♯ → hProp (ℓ-suc ℓ)
Witnessesₚ K c = Witnesses K c , isPropWitnesses K c
```

<!--en-->
**Lemma** (`nullWitnesses`{.Agda}) The packaged condition is a null proposition. This is what allows an elimination out of a sheaf existential, such as a membership in a union, straight into `Witnesses`{.Agda}. **Proof** Each of the four memberships is a null proposition, because membership in the hierarchy is null, and nullness is checked componentwise: the first component is handled here.
<!--zh-->
**引理** (`nullWitnesses`{.Agda}) 打包后的条件是零化命题。这使得从层化存在量化，例如并集中的成员关系，可以直接消去到 `Witnesses`{.Agda} 之中。**证明** 四个成员关系各是零化命题，因为层级中的成员关系是零化的，零化性逐个分量检验：第一个分量在这里处理。
<!--ja-->
**補題** (`nullWitnesses`{.Agda}) 包んだ条件は零化命題である。これにより、和集合への帰属のような層化存在量化からの除去を、直接 `Witnesses`{.Agda} へ行える。**証明** 四つの帰属はそれぞれ零化命題である。階層での帰属が零化命題だからであり、零化性は成分ごとに検査される。最初の成分はここで扱う。
<!--/-->

```agda
nullWitnesses : (K c : V♯) → isNull ℓ (Witnessesₚ K c)
nullWitnesses K c P d f oc =
    ((At.hier c oc) .fst ∈ K) .snd P d (λ p → f p oc .fst)
```

<!--en-->
The remaining three components are checked in the same way, each against its own membership proposition.
<!--zh-->
其余三个分量以同样的方式检验，各自对照自己的成员关系命题。
<!--ja-->
残りの三つの成分も同じ方法で、それぞれ自分の帰属の命題について検査される。
<!--/-->

```agda
  , ( ((At.codes c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .fst)
    , ( ((At.table c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .snd .fst)
      , ((At.tower c oc) .fst ∈ K) .snd P d (λ p → f p oc .snd .snd .snd) ))
```

<!--en-->
## Adequate stages

An ordinal index `γ`{.Agda} and its stage `Lset γ`{.Agda} are adequate when `γ`{.Agda} satisfies the following four conditions. **Definition** (`Adequate`{.Agda}) The index `γ`{.Agda} is an ordinal, it is closed under successor, that is, `sucV x`{.Agda} is a member of `γ`{.Agda} whenever `x`{.Agda} is, and it contains the ordinal `ω`{.Agda} of the natural numbers. The closure conditions concern the ordinal `γ`{.Agda}.
<!--zh-->
## 充分层

序数索引 `γ`{.Agda} 及其[层]{.term-ref #stage} `Lset γ`{.Agda} 是充分的，当且仅当 `γ`{.Agda} 满足以下四个条件。**定义** (`Adequate`{.Agda}) 索引 `γ`{.Agda} 是序数，对后继封闭，即对每个成员 `x`{.Agda}，`sucV x`{.Agda} 都是 `γ`{.Agda} 的成员，并且包含自然数的序数 `ω`{.Agda}。这些封闭条件涉及的是序数 `γ`{.Agda}。
<!--ja-->
## 十分な段階

順序数の添字 `γ`{.Agda} とその[段階]{.term-ref #stage} `Lset γ`{.Agda} が十分であるとは、`γ`{.Agda} が次の四つの条件を満たすことをいう。**定義** (`Adequate`{.Agda}) 添字 `γ`{.Agda} は順序数であり、後者について閉じていて、すなわち各要素 `x`{.Agda} について `sucV x`{.Agda} が `γ`{.Agda} の要素であり、自然数の順序数 `ω`{.Agda} を含む。これらの閉性の条件は順序数 `γ`{.Agda} に関するものである。
<!--/-->

```agda
Adequate : V♯ → Type (ℓ-suc ℓ)
Adequate γ =
    IsOrd γ
  × ((x : V♯) → x ∈ᵗ γ → sucV x ∈ᵗ γ)
  × ω ∈ᵗ γ
```

<!--en-->
The last condition is where the two levels of the construction meet. Its hypothesis `c ∈ᵗ γ`{.Agda} is a membership between ordinals, while its conclusion places the four sets of `c`{.Agda} in the distinct set `Lset γ`{.Agda}.
<!--zh-->
最后一个条件是构造的两个层次相会之处。它的假设 `c ∈ᵗ γ`{.Agda} 是序数之间的成员关系，而它的结论把 `c`{.Agda} 的四个集合放进另一个集合 `Lset γ`{.Agda} 之中。
<!--ja-->
最後の条件は、構成の二つの段が出会う場所である。その仮定 `c ∈ᵗ γ`{.Agda} は順序数の間の帰属であり、結論は `c`{.Agda} の四つの集合を、別の集合 `Lset γ`{.Agda} に置く。
<!--/-->

```agda
  × ((c : V♯) → c ∈ᵗ γ → Witnesses (Lset γ) c)
```

<!--en-->
Given a proof `ad`{.Agda} that an index is adequate, the module `Adequate`{.Agda} names its four fields: `ord`{.Agda} for ordinality, `succ`{.Agda} for the successor closure, `ω∈`{.Agda} for the membership of `ω`{.Agda}, and `wit`{.Agda} for the witness clause.
<!--zh-->
给定充分性的证明 `ad`{.Agda}，模块 `Adequate`{.Agda} 为它的四个字段命名：`ord`{.Agda} 对应序数性，`succ`{.Agda} 对应后继封闭，`ω∈`{.Agda} 对应 `ω`{.Agda} 的成员关系，`wit`{.Agda} 对应见证子句。
<!--ja-->
十分性の証明 `ad`{.Agda} が与えられたとき、モジュール `Adequate`{.Agda} はその四つのフィールドに名前を付ける。`ord`{.Agda} は順序数であること、`succ`{.Agda} は後者について閉じること、`ω∈`{.Agda} は `ω`{.Agda} の帰属、`wit`{.Agda} は証人の節に対応する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Adequate (γ : V♯) (ad : Adequate γ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  ord = ad .fst
  succ = ad .snd .fst
  ω∈ = ad .snd .snd .fst
  wit = ad .snd .snd .snd
```

</div>
</details>

<!--en-->
## Constructing an adequate stage

Being adequate constrains every member of the new index, and it cannot be obtained by a single bounding step. A step handles the obligations generated by the members of an ordinal `α`{.Agda}, but it creates a new ordinal `β`{.Agda} whose own members have obligations of their own. The construction therefore repeats the step along the natural numbers and takes the union, so that each member of the union is handled by a later entry of the chain.

To take bounds over all members of an ordinal `α`{.Agda}, we use its small presentation `⟪ α ⟫`{.Agda}. The map `ι α`{.Agda} sends each index to the set it names, and `ι∈`{.Agda} says that the named set is a member of `α`{.Agda}.
<!--zh-->
## 构造充分层

充分性约束新索引的每一个成员，单独一次取界步骤无法得到它。一步处理序数 `α`{.Agda} 的成员所产生的义务，但它造出的新序数 `β`{.Agda} 的成员又有自己的义务。因此构造沿自然数重复这一步，再取并集，使并集的每个成员都由链中某个更晚的项处理。

为了对序数 `α`{.Agda} 的全体成员取界，我们使用它的小呈现 `⟪ α ⟫`{.Agda}。映射 `ι α`{.Agda} 把每个指标送到它所命名的集合，`ι∈`{.Agda} 说所命名的集合是 `α`{.Agda} 的成员。
<!--ja-->
## 十分な段階を構成する

十分性は新しい添字のすべての要素に条件を課すものであり、一度の上界の段階では得られない。一つの段階は順序数 `α`{.Agda} の要素が生む義務を処理するが、それが作る新しい順序数 `β`{.Agda} の要素には、また独自の義務がある。そこで構成はこの段階を自然数に沿って繰り返し、和集合を取る。こうして和集合の各要素は、鎖のより後の項によって処理される。

順序数 `α`{.Agda} のすべての要素について上界を取るために、その小さな提示 `⟪ α ⟫`{.Agda} を使う。写像 `ι α`{.Agda} は各添字をそれが指す集合に送り、`ι∈`{.Agda} はその集合が `α`{.Agda} の要素であることを述べる。
<!--/-->

```agda
private
  ι : (α : V♯) → ⟪ α ⟫ → V♯
  ι α = ⟪ α ⟫↪
  ι∈ : (α : V♯) (m : ⟪ α ⟫) → ι α m ∈ᵗ α
  ι∈ α m = member α m
```

<!--en-->
Transitivity of an ordinal is packaged once. **Lemma** (`tr`{.Agda}) If `x`{.Agda} belongs to the ordinal `β`{.Agda} and `y`{.Agda} belongs to `x`{.Agda}, then `y`{.Agda} belongs to `β`{.Agda}. This is the first component of the ordinality of `β`{.Agda}, and it is used to push memberships down the tree of bounds below.
<!--zh-->
序数的传递性只打包一次。**引理** (`tr`{.Agda}) 若 `x`{.Agda} 属于序数 `β`{.Agda}，`y`{.Agda} 属于 `x`{.Agda}，则 `y`{.Agda} 属于 `β`{.Agda}。这是 `β`{.Agda} 的序数性的第一分量，下面用它沿取界之树向下推送成员关系。
<!--ja-->
順序数の推移性は一度だけまとめておく。**補題** (`tr`{.Agda}) `x`{.Agda} が順序数 `β`{.Agda} に属し、`y`{.Agda} が `x`{.Agda} に属するなら、`y`{.Agda} は `β`{.Agda} に属する。これは `β`{.Agda} が順序数であることの第一成分であり、以下では上界の木に沿って帰属を下へ押し下げるのに使う。
<!--/-->

```agda
  tr : (β : V♯) → IsOrd β → (x y : V♯) → x ∈ᵗ β → y ∈ᵗ x → y ∈ᵗ β
  tr β oβ x y x∈ y∈ = oβ .fst y∈ x∈
```

<!--en-->
### One bounding step

Let `α`{.Agda} be an ordinal. One bounding step produces an ordinal `β`{.Agda} that settles the obligations generated by the members of `α`{.Agda}. For a member `c`{.Agda} of `α`{.Agda}, the successor of `c`{.Agda} has to lie in `β`{.Agda}, and the four witness sets of `c`{.Agda} have to lie in `Lset β`{.Agda}. A witness set is a constructible set, so it has a [stage index]{.term-ref #stage-index} `stage`{.Agda}, the earliest stage that contains it, and by `Lset-mono`{.Agda} it lies in the stage of every ordinal above that index. The members of `α`{.Agda} are presented by a small type, so a family of stage indices over them has a common bound (`boundingOrd`{.Agda}). Combining the bounds of the five families that the obligations generate, and a bound of `α`{.Agda} and `ω`{.Agda}, by `bound2`{.Agda} gives `β`{.Agda}. The step does not make `β`{.Agda} adequate, because the new members of `β`{.Agda} have not been treated.
<!--zh-->
### 一次取界步骤

设 `α`{.Agda} 是序数。一次取界步骤产生一个序数 `β`{.Agda}，处理 `α`{.Agda} 的成员所产生的义务。对 `α`{.Agda} 的成员 `c`{.Agda}，`c`{.Agda} 的后继必须落在 `β`{.Agda} 中，`c`{.Agda} 的四个见证集合必须落在 `Lset β`{.Agda} 中。见证集合是可构造集合，所以它有[层索引]{.term-ref #stage-index} `stage`{.Agda}，即含有它的最早[层]{.term-ref #stage}，并且由 `Lset-mono`{.Agda}，它落在这个索引之上每个序数的[层]{.term-ref #stage}中。`α`{.Agda} 的成员由一个小类型呈现，所以其上的层索引族有共同的界 (`boundingOrd`{.Agda})。义务产生的五族界，连同 `α`{.Agda} 与 `ω`{.Agda} 的一个界，用 `bound2`{.Agda} 合并，就得到 `β`{.Agda}。这一步并不使 `β`{.Agda} 充分，因为 `β`{.Agda} 的新成员还没有处理。
<!--ja-->
### 一回の上界の段階

`α`{.Agda} を順序数とする。一回の上界の段階は、`α`{.Agda} の要素が生む義務を処理する順序数 `β`{.Agda} を作る。`α`{.Agda} の要素 `c`{.Agda} について、`c`{.Agda} の後者が `β`{.Agda} に入り、`c`{.Agda} の四つの証人集合が `Lset β`{.Agda} に入らなければならない。証人集合は構成可能集合なので、それを含む最も早い段階である[段階の添字]{.term-ref #stage-index} `stage`{.Agda} をもち、`Lset-mono`{.Agda} により、この添字より上のすべての順序数の段階に入る。`α`{.Agda} の要素は小さな型で提示されるので、その上の段階の添字の族は共通の上界をもつ (`boundingOrd`{.Agda})。義務が生む五つの族の上界と、`α`{.Agda} と `ω`{.Agda} の上界を `bound2`{.Agda} で合わせると、`β`{.Agda} が得られる。この段階は `β`{.Agda} を十分にはしない。`β`{.Agda} の新しい要素がまだ処理されていないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound1 (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Every index `m`{.Agda} of the presentation names a member `ι α m`{.Agda} of `α`{.Agda}, and this member is an ordinal, because the members of an ordinal are ordinals (`mem-ord`{.Agda}).
<!--zh-->
呈现的每个指标 `m`{.Agda} 命名 `α`{.Agda} 的一个成员 `ι α m`{.Agda}，这个成员是序数，因为序数的成员是序数 (`mem-ord`{.Agda})。
<!--ja-->
提示の各添字 `m`{.Agda} は `α`{.Agda} の要素 `ι α m`{.Agda} を指し、この要素は順序数である。順序数の要素は順序数だからである (`mem-ord`{.Agda})。
<!--/-->

```agda
  private
    oc : (m : ⟪ α ⟫) → IsOrd (ι α m)
    oc m = mem-ord {A = α} oα (ι α m) (ι∈ α m)
```

<!--en-->
Let `f`{.Agda} be one of the four constructions of the module `At`{.Agda}, a function from an ordinal `c`{.Agda} and its proof to an element of `S`{.Agda}. The stage index of its value at the member named by `m`{.Agda} is `st f m`{.Agda}, by `stage`{.Agda}.
<!--zh-->
设 `f`{.Agda} 是模块 `At`{.Agda} 的四个构造之一，即从序数 `c`{.Agda} 及其证明到 `S`{.Agda} 的元素的函数。它在 `m`{.Agda} 所命名的成员处的值的层索引，是由 `stage`{.Agda} 给出的 `st f m`{.Agda}。
<!--ja-->
`f`{.Agda} をモジュール `At`{.Agda} の四つの構成の一つ、すなわち順序数 `c`{.Agda} とその証明から `S`{.Agda} の要素への関数とする。`m`{.Agda} が指す要素での値の段階の添字は、`stage`{.Agda} による `st f m`{.Agda} である。
<!--/-->

```agda
    st : (f : (c : V♯) (o : IsOrd c) → S) → ⟪ α ⟫ → V♯
    st f m = stage ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)
```

<!--en-->
**Lemma** (`st-ord`{.Agda}) The stage index `st f m`{.Agda} is an ordinal, by `stage-ord`{.Agda}, applied to the underlying set of the value and its proof of constructibility.
<!--zh-->
**引理** (`st-ord`{.Agda}) 层索引 `st f m`{.Agda} 是序数，这由 `stage-ord`{.Agda} 得出，它作用于取值的[底层]{.gloss}集合及其可构造性证明。
<!--ja-->
**補題** (`st-ord`{.Agda}) 段階の添字 `st f m`{.Agda} は順序数である。これは、値の基礎となる集合とその構成可能性の証明に適用した `stage-ord`{.Agda} による。
<!--/-->

```agda
    st-ord : (f : (c : V♯) (o : IsOrd c) → S) (m : ⟪ α ⟫) → IsOrd (st f m)
    st-ord f m = stage-ord ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)
```

<!--en-->
Five strict common bounds are taken with `boundingOrd`{.Agda}, and the next table says what each of them, and each later bound, dominates. The first four bound the stage indices of the hierarchy table, the codes, the satisfaction table and the tower over all members of `α`{.Agda}. The fifth bounds the successors of the members, which are ordinals but not stage indices.

| Bound | Dominates |
| --- | --- |
| `b1`{.Agda}, `b2`{.Agda}, `b3`{.Agda}, `b4`{.Agda} | the stage indices of the hierarchy table, the codes, the satisfaction table and the tower |
| `b5`{.Agda} | the successors `sucV (ι α m)`{.Agda} of the members of `α`{.Agda} |
| `b6`{.Agda} | `α`{.Agda} and `ω`{.Agda} |
| `b7`{.Agda}, `b8`{.Agda} | `b1`{.Agda} and `b2`{.Agda}, and `b3`{.Agda} and `b4`{.Agda} |
| `b9`{.Agda}, `b10`{.Agda} | `b5`{.Agda} and `b6`{.Agda}, and `b7`{.Agda} and `b8`{.Agda} |
| `b11`{.Agda} | `b9`{.Agda} and `b10`{.Agda} |
: The common bounds of one bounding step
<!--zh-->
用 `boundingOrd`{.Agda} 取五个严格的共同界，下表说明它们以及后面各个界所支配的对象。前四个界分别支配 `α`{.Agda} 的全体成员处层级表、码、满足关系表与塔的层索引。第五个界支配成员的后继，它们是序数，但不是层索引。

| 界 | 支配 |
| --- | --- |
| `b1`{.Agda}、`b2`{.Agda}、`b3`{.Agda}、`b4`{.Agda} | 层级表、码、满足关系表与塔的层索引 |
| `b5`{.Agda} | `α`{.Agda} 的成员的后继 `sucV (ι α m)`{.Agda} |
| `b6`{.Agda} | `α`{.Agda} 与 `ω`{.Agda} |
| `b7`{.Agda}、`b8`{.Agda} | `b1`{.Agda} 与 `b2`{.Agda}，以及 `b3`{.Agda} 与 `b4`{.Agda} |
| `b9`{.Agda}、`b10`{.Agda} | `b5`{.Agda} 与 `b6`{.Agda}，以及 `b7`{.Agda} 与 `b8`{.Agda} |
| `b11`{.Agda} | `b9`{.Agda} 与 `b10`{.Agda} |
: 一次取界步骤中的共同界
<!--ja-->
`boundingOrd`{.Agda} で五つの狭義の共通の上界を取る。次の表は、それぞれと、後に続く各上界が支配するものを示す。最初の四つは、`α`{.Agda} のすべての要素における、階層の表、符号、充足関係表、塔の段階の添字の上界である。五つ目は要素の後者の上界であり、それらの後者は順序数だが段階の添字ではない。

| 上界 | 支配するもの |
| --- | --- |
| `b1`{.Agda}、`b2`{.Agda}、`b3`{.Agda}、`b4`{.Agda} | 階層の表、符号、充足関係表、塔の段階の添字 |
| `b5`{.Agda} | `α`{.Agda} の要素の後者 `sucV (ι α m)`{.Agda} |
| `b6`{.Agda} | `α`{.Agda} と `ω`{.Agda} |
| `b7`{.Agda}、`b8`{.Agda} | `b1`{.Agda} と `b2`{.Agda}、および `b3`{.Agda} と `b4`{.Agda} |
| `b9`{.Agda}、`b10`{.Agda} | `b5`{.Agda} と `b6`{.Agda}、および `b7`{.Agda} と `b8`{.Agda} |
| `b11`{.Agda} | `b9`{.Agda} と `b10`{.Agda} |
: 一回の上界の段階における共通の上界
<!--/-->

```agda
    b1 = boundingOrd ⟪ α ⟫ (st At.hier) (st-ord At.hier)
    b2 = boundingOrd ⟪ α ⟫ (st At.codes) (st-ord At.codes)
    b3 = boundingOrd ⟪ α ⟫ (st At.table) (st-ord At.table)
    b4 = boundingOrd ⟪ α ⟫ (st At.tower) (st-ord At.tower)
    b5 = boundingOrd ⟪ α ⟫ (λ m → sucV (ι α m)) (λ m → suc-ord (oc m))
```

<!--en-->
A sixth bound contains both `α`{.Agda} and `ω`{.Agda}. Binary bounds then combine the six: `b7`{.Agda} joins the first two witness bounds, `b8`{.Agda} the other two, `b9`{.Agda} joins the successor bound with the bound of `α`{.Agda} and `ω`{.Agda}, and `b10`{.Agda} joins `b7`{.Agda} and `b8`{.Agda}. No least bound is claimed. Each is a strict common bound, with the memberships that `bound2`{.Agda} provides.
<!--zh-->
第六个界同时含有 `α`{.Agda} 与 `ω`{.Agda}。然后用二元的界合并这六个：`b7`{.Agda} 合并前两个见证界，`b8`{.Agda} 合并另外两个，`b9`{.Agda} 把后继界同 `α`{.Agda}、`ω`{.Agda} 的界合并，`b10`{.Agda} 合并 `b7`{.Agda} 与 `b8`{.Agda}。并不断言它们是最小的界。每一个都是严格的共同界，带有 `bound2`{.Agda} 所提供的成员关系。
<!--ja-->
六つ目の上界は `α`{.Agda} と `ω`{.Agda} の両方を含む。続いて二項の上界が六つを合わせる。`b7`{.Agda} は最初の二つの証人の上界を、`b8`{.Agda} は残りの二つを合わせ、`b9`{.Agda} は後者の上界を `α`{.Agda} と `ω`{.Agda} の上界に合わせ、`b10`{.Agda} は `b7`{.Agda} と `b8`{.Agda} を合わせる。最小の上界であるとは主張しない。どれも狭義の共通の上界であり、`bound2`{.Agda} が与える帰属を伴う。
<!--/-->

```agda
    b6 = bound2 α ω oα ω-ord
    b7 = bound2 (b1 .fst) (b2 .fst) (b1 .snd .fst) (b2 .snd .fst)
    b8 = bound2 (b3 .fst) (b4 .fst) (b3 .snd .fst) (b4 .snd .fst)
    b9 = bound2 (b5 .fst) (b6 .fst) (b5 .snd .fst) (b6 .snd .fst)
    b10 = bound2 (b7 .fst) (b8 .fst) (b7 .snd .fst) (b8 .snd .fst)
```

<!--en-->
One final binary bound joins the branch that carries the successors, `α`{.Agda} and `ω`{.Agda} with the branch that carries the four stage-index bounds. Its first component dominates all the obligations at once.
<!--zh-->
最后一个二元的界合并两个分支：携带后继、`α`{.Agda} 与 `ω`{.Agda} 的分支，和携带四个层索引界的分支。它的第一分量一次性地支配所有义务。
<!--ja-->
最後の二項の上界は、後者、`α`{.Agda}、`ω`{.Agda} を担う枝と、四つの段階の添字の上界を担う枝を合わせる。その第一成分がすべての義務を一度に支配する。
<!--/-->

```agda
    b11 = bound2 (b9 .fst) (b10 .fst) (b9 .snd .fst) (b10 .snd .fst)
```

<!--en-->
**Construction** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} The new ordinal index is the first component of the final bound.
- `oβ`{.Agda} It is an ordinal, since it was built from ordinals by the binary bound.
<!--zh-->
**构造** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} 新的序数索引是最后那个界的第一分量。
- `oβ`{.Agda} 它是序数，因为它由二元的界从序数构造而来。
<!--ja-->
**構成** (`β`{.Agda} `oβ`{.Agda})

- `β`{.Agda} 新しい順序数の添字は、最後の上界の第一成分である。
- `oβ`{.Agda} それは順序数である。二項の上界によって順序数から作られたからである。
<!--/-->

```agda
  β : V♯
  β = b11 .fst
  oβ : IsOrd β
  oβ = b11 .snd .fst
```

<!--en-->
All the bounds must be shown to belong to `β`{.Agda}. The final bound provides the memberships of its two inputs `b9`{.Agda} and `b10`{.Agda} in `β`{.Agda}, and the others are obtained by descending the tree of bounds with the transitivity `tr`{.Agda}.
<!--zh-->
还必须说明所有的界都属于 `β`{.Agda}。最后的界提供它的两个输入 `b9`{.Agda} 与 `b10`{.Agda} 属于 `β`{.Agda}，其余的界则借助传递性 `tr`{.Agda} 沿取界之树向下得到。
<!--ja-->
すべての上界が `β`{.Agda} に属することを示さなければならない。最後の上界が二つの入力 `b9`{.Agda} と `b10`{.Agda} の `β`{.Agda} への帰属を与え、残りは推移性 `tr`{.Agda} で上界の木を下りて得られる。
<!--/-->

```agda
  private
    b9∈ : b9 .fst ∈ᵗ β
    b9∈ = b11 .snd .snd .fst
    b10∈ : b10 .fst ∈ᵗ β
    b10∈ = b11 .snd .snd .snd
```

<!--en-->
Below `b9`{.Agda}, the successor bound `b5`{.Agda} and the bound `b6`{.Agda} of `α`{.Agda} and `ω`{.Agda} belong to `β`{.Agda}: each belongs to `b9`{.Agda}, which belongs to `β`{.Agda}.
<!--zh-->
在 `b9`{.Agda} 之下，后继界 `b5`{.Agda} 与 `α`{.Agda}、`ω`{.Agda} 的界 `b6`{.Agda} 属于 `β`{.Agda}：它们各属于 `b9`{.Agda}，而 `b9`{.Agda} 属于 `β`{.Agda}。
<!--ja-->
`b9`{.Agda} の下では、後者の上界 `b5`{.Agda} と `α`{.Agda}、`ω`{.Agda} の上界 `b6`{.Agda} が `β`{.Agda} に属する。どちらも `b9`{.Agda} に属し、`b9`{.Agda} は `β`{.Agda} に属するからである。
<!--/-->

```agda
    b5∈ : b5 .fst ∈ᵗ β
    b5∈ = tr β oβ (b9 .fst) (b5 .fst) b9∈ (b9 .snd .snd .fst)
    b6∈ : b6 .fst ∈ᵗ β
    b6∈ = tr β oβ (b9 .fst) (b6 .fst) b9∈ (b9 .snd .snd .snd)
```

<!--en-->
Below `b10`{.Agda}, the two joins `b7`{.Agda} and `b8`{.Agda} belong to `β`{.Agda} in the same way.
<!--zh-->
在 `b10`{.Agda} 之下，两个合并 `b7`{.Agda} 与 `b8`{.Agda} 以同样的方式属于 `β`{.Agda}。
<!--ja-->
`b10`{.Agda} の下では、二つの合併 `b7`{.Agda} と `b8`{.Agda} が同じ仕方で `β`{.Agda} に属する。
<!--/-->

```agda
    b7∈ : b7 .fst ∈ᵗ β
    b7∈ = tr β oβ (b10 .fst) (b7 .fst) b10∈ (b10 .snd .snd .fst)
    b8∈ : b8 .fst ∈ᵗ β
    b8∈ = tr β oβ (b10 .fst) (b8 .fst) b10∈ (b10 .snd .snd .snd)
```

<!--en-->
Below `b7`{.Agda}, the bounds `b1`{.Agda} and `b2`{.Agda} of the hierarchy table and the codes belong to `β`{.Agda}.
<!--zh-->
在 `b7`{.Agda} 之下，层级表与码的界 `b1`{.Agda} 与 `b2`{.Agda} 属于 `β`{.Agda}。
<!--ja-->
`b7`{.Agda} の下では、階層の表と符号の上界 `b1`{.Agda} と `b2`{.Agda} が `β`{.Agda} に属する。
<!--/-->

```agda
    b1∈ : b1 .fst ∈ᵗ β
    b1∈ = tr β oβ (b7 .fst) (b1 .fst) b7∈ (b7 .snd .snd .fst)
    b2∈ : b2 .fst ∈ᵗ β
    b2∈ = tr β oβ (b7 .fst) (b2 .fst) b7∈ (b7 .snd .snd .snd)
```

<!--en-->
Below `b8`{.Agda}, the bounds `b3`{.Agda} and `b4`{.Agda} of the satisfaction table and the tower belong to `β`{.Agda}. All four stage-index bounds are now related to the new index.
<!--zh-->
在 `b8`{.Agda} 之下，满足关系表与塔的界 `b3`{.Agda} 与 `b4`{.Agda} 属于 `β`{.Agda}。四个层索引界现在都同新索引联系起来了。
<!--ja-->
`b8`{.Agda} の下では、充足関係表と塔の上界 `b3`{.Agda} と `b4`{.Agda} が `β`{.Agda} に属する。これで四つの段階の添字の上界はすべて新しい添字に結びついた。
<!--/-->

```agda
    b3∈ : b3 .fst ∈ᵗ β
    b3∈ = tr β oβ (b8 .fst) (b3 .fst) b8∈ (b8 .snd .snd .fst)
    b4∈ : b4 .fst ∈ᵗ β
    b4∈ = tr β oβ (b8 .fst) (b4 .fst) b8∈ (b8 .snd .snd .snd)
```

<!--en-->
**Lemma** (`α∈β`{.Agda}) The starting ordinal belongs to the new one. It belongs to the bound `b6`{.Agda}, which belongs to `β`{.Agda}, and the transitivity `tr`{.Agda} combines the two memberships.
<!--zh-->
**引理** (`α∈β`{.Agda}) 起始序数属于新序数。它属于界 `b6`{.Agda}，而 `b6`{.Agda} 属于 `β`{.Agda}，传递性 `tr`{.Agda} 把这两个成员关系结合起来。
<!--ja-->
**補題** (`α∈β`{.Agda}) 出発点の順序数は新しい順序数に属する。それは上界 `b6`{.Agda} に属し、`b6`{.Agda} は `β`{.Agda} に属するので、推移性 `tr`{.Agda} が二つの帰属を合わせる。
<!--/-->

```agda
  α∈β : α ∈ᵗ β
  α∈β = tr β oβ (b6 .fst) α b6∈ (b6 .snd .snd .fst)
```

<!--en-->
**Lemma** (`suc∈β`{.Agda}) If `x`{.Agda} belongs to `α`{.Agda}, then `sucV x`{.Agda} belongs to `β`{.Agda}. **Proof** The presentation names `x`{.Agda}: there is an index `m`{.Agda} with `ι α m`{.Agda} equal to `x`{.Agda}. The fifth bound contains `sucV (ι α m)`{.Agda}, and it belongs to `β`{.Agda}. Substituting along the equation gives the claim. This proves the closure only for members of `α`{.Agda}, as a single step should.
<!--zh-->
**引理** (`suc∈β`{.Agda}) 若 `x`{.Agda} 属于 `α`{.Agda}，则 `sucV x`{.Agda} 属于 `β`{.Agda}。**证明** 呈现命名了 `x`{.Agda}：存在指标 `m`{.Agda}，使 `ι α m`{.Agda} 等于 `x`{.Agda}。第五个界含有 `sucV (ι α m)`{.Agda}，而它属于 `β`{.Agda}。沿等式代入就得到结论。这只对 `α`{.Agda} 的成员证明了封闭性，一次取界步骤本来也只应如此。
<!--ja-->
**補題** (`suc∈β`{.Agda}) `x`{.Agda} が `α`{.Agda} に属するなら、`sucV x`{.Agda} は `β`{.Agda} に属する。**証明** 提示が `x`{.Agda} を指す。すなわち `ι α m`{.Agda} が `x`{.Agda} に等しい添字 `m`{.Agda} がある。五つ目の上界は `sucV (ι α m)`{.Agda} を含み、それは `β`{.Agda} に属する。等式に沿って代入すれば主張が得られる。これは `α`{.Agda} の要素についてだけ閉性を示すもので、一回の段階としてはそれでよい。
<!--/-->

```agda
  suc∈β : (x : V♯) → x ∈ᵗ α → sucV x ∈ᵗ β
  suc∈β x x∈ = subst (λ u → sucV u ∈ᵗ β) (fib .snd)
    (tr β oβ (b5 .fst) (sucV (ι α (fib .fst))) b5∈ (b5 .snd .snd (fib .fst)))
```

<!--en-->
The index is found by `∈-asFiber`{.Agda}. The result is an actual dependent pair of an index with an equation, not a sheaf existential, because the presentation is an embedding into the hierarchy.
<!--zh-->
指标由 `∈-asFiber`{.Agda} 找到。结果是由指标与等式构成的真正的依值对，而不是层化存在量化，因为呈现是到层级的嵌入。
<!--ja-->
添字は `∈-asFiber`{.Agda} で見つかる。結果は層化存在量化ではなく、添字と等式の実際の依存対である。提示が階層への埋め込みだからである。
<!--/-->

```agda
    where
    fib : Σ[ m ∶ ⟪ α ⟫ ] (ι α m ≡ x)
    fib = ∈-asFiber x∈
```

<!--en-->
We now place the witness sets themselves in the stage `Lset β`{.Agda}. Fix one of the four constructions `f`{.Agda} and a family bound `b`{.Agda} of its stage indices that belongs to `β`{.Agda}. **Lemma** (`land`{.Agda}) For each index `m`{.Agda}, the value of `f`{.Agda} at the member named by `m`{.Agda} belongs to `Lset β`{.Agda}.
<!--zh-->
现在把见证集合本身放进[层]{.term-ref #stage} `Lset β`{.Agda}。固定四个构造之一 `f`{.Agda}，以及它的层索引族的一个属于 `β`{.Agda} 的界 `b`{.Agda}。**引理** (`land`{.Agda}) 对每个指标 `m`{.Agda}，`f`{.Agda} 在 `m`{.Agda} 所命名的成员处的值属于 `Lset β`{.Agda}。
<!--ja-->
次に、証人集合そのものを段階 `Lset β`{.Agda} に置く。四つの構成の一つ `f`{.Agda} と、その段階の添字の族の、`β`{.Agda} に属する上界 `b`{.Agda} を固定する。**補題** (`land`{.Agda}) 各添字 `m`{.Agda} について、`m`{.Agda} が指す要素での `f`{.Agda} の値は `Lset β`{.Agda} に属する。
<!--/-->

```agda
  private
    land : (f : (c : V♯) (o : IsOrd c) → S)
           (b : Σ[ σ ∶ V♯ ] (IsOrd σ × ((m : ⟪ α ⟫) → st f m ∈ᵗ σ)))
         → b .fst ∈ᵗ β
         → (m : ⟪ α ⟫) → (f (ι α m) (oc m)) .fst ∈ᵗ Lset β
```

<!--en-->
**Proof** The value belongs to the stage at its stage index, by `stage-mem`{.Agda}. That stage index belongs to the bound `b`{.Agda}, and `b`{.Agda} belongs to `β`{.Agda}. The monotonicity `Lset-mono`{.Agda} is applied twice, first from `Lset (st f m)`{.Agda} to `Lset (b .fst)`{.Agda} and then from `Lset (b .fst)`{.Agda} to `Lset β`{.Agda}; both steps follow from strict membership between the indices.
<!--zh-->
**证明** 取值由 `stage-mem`{.Agda} 属于它的层索引处的[层]{.term-ref #stage}。这个层索引属于界 `b`{.Agda}，而 `b`{.Agda} 属于 `β`{.Agda}。单调性 `Lset-mono`{.Agda} 用两次，先从 `Lset (st f m)`{.Agda} 到 `Lset (b .fst)`{.Agda}，再从 `Lset (b .fst)`{.Agda} 到 `Lset β`{.Agda}；两步都由索引之间的严格成员关系得出。
<!--ja-->
**証明** 値は `stage-mem`{.Agda} により自分の段階の添字での段階に属する。その段階の添字は上界 `b`{.Agda} に属し、`b`{.Agda} は `β`{.Agda} に属する。単調性 `Lset-mono`{.Agda} を二回用いる。最初は `Lset (st f m)`{.Agda} から `Lset (b .fst)`{.Agda} へ、次に `Lset (b .fst)`{.Agda} から `Lset β`{.Agda} へであり、どちらも添字の間の狭義の帰属から従う。
<!--/-->

```agda
    land f b b∈ m =
      Lset-mono {α = β} {β = b .fst} b∈
        (Lset-mono {α = b .fst} {β = st f m} (b .snd .snd m)
          (stage-mem ((f (ι α m) (oc m)) .fst) ((f (ι α m) (oc m)) .snd)))
```

<!--en-->
**Lemma** (`witAt`{.Agda}) For the member named by `m`{.Agda}, the four sets belong to `Lset β`{.Agda}, so the witness condition holds. **Proof** The four sets are placed by `land`{.Agda}, each with its own bound. The caller may supply any proof `o`{.Agda} that the named member is an ordinal, and ordinality is a proposition (`isPropIsOrd`{.Agda}), so `o`{.Agda} is identified with the proof `oc m`{.Agda} that the construction used. We treat the hierarchy table first.
<!--zh-->
**引理** (`witAt`{.Agda}) 对 `m`{.Agda} 所命名的成员，四个集合属于 `Lset β`{.Agda}，所以见证条件成立。**证明** 四个集合由 `land`{.Agda} 安置，各用自己的界。调用者可以提供所命名成员是序数的任何证明 `o`{.Agda}，而序数性是命题 (`isPropIsOrd`{.Agda})，所以 `o`{.Agda} 被等同于构造所用的证明 `oc m`{.Agda}。先处理层级表。
<!--ja-->
**補題** (`witAt`{.Agda}) `m`{.Agda} が指す要素について、四つの集合は `Lset β`{.Agda} に属し、したがって証人の条件が成り立つ。**証明** 四つの集合は `land`{.Agda} で置かれ、それぞれ自分の上界を用いる。呼び出し側は、指された要素が順序数であることの任意の証明 `o`{.Agda} を与えてよいが、順序数であることは命題 (`isPropIsOrd`{.Agda}) なので、`o`{.Agda} は構成が用いた証明 `oc m`{.Agda} と同一視される。まず階層の表を扱う。
<!--/-->

```agda
    witAt : (m : ⟪ α ⟫) → Witnesses (Lset β) (ι α m)
    witAt m o =
        subst (λ u → (At.hier (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
          (land At.hier b1 b1∈ m)
```

<!--en-->
The set of codes and the satisfaction table are placed in the same way, with the bounds `b2`{.Agda} and `b3`{.Agda}.
<!--zh-->
码集与满足关系表以同样的方式安置，分别用界 `b2`{.Agda} 与 `b3`{.Agda}。
<!--ja-->
符号の集合と充足関係表は、上界 `b2`{.Agda} と `b3`{.Agda} を用いて同じ仕方で置かれる。
<!--/-->

```agda
      , ( subst (λ u → (At.codes (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
            (land At.codes b2 b2∈ m)
        , ( subst (λ u → (At.table (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
              (land At.table b3 b3∈ m)
```

<!--en-->
The tower is placed with the bound `b4`{.Agda}. All four components of the witness condition are now obtained, with no dependence on a particular proof of ordinality.
<!--zh-->
塔用界 `b4`{.Agda} 安置。见证条件的四个分量至此都已得到，且不依赖于序数性的某个特定证明。
<!--ja-->
塔は上界 `b4`{.Agda} を用いて置かれる。これで証人の条件の四つの成分がすべて得られ、順序数であることの特定の証明にも依存しない。
<!--/-->

```agda
          , subst (λ u → (At.tower (ι α m) u) .fst ∈ᵗ Lset β) (isPropIsOrd (ι α m) (oc m) o)
              (land At.tower b4 b4∈ m) ))
```

<!--en-->
**Lemma** (`wit`{.Agda}) Every member `c`{.Agda} of `α`{.Agda} satisfies the witness condition for `Lset β`{.Agda}. **Proof** A membership proof `c ∈ᵗ α`{.Agda} yields an index `m`{.Agda} with `ι α m`{.Agda} equal to `c`{.Agda}, again by `∈-asFiber`{.Agda}. Transporting `witAt m`{.Agda} along that equation gives the witnesses of the named member `c`{.Agda}. No sheaf existential is eliminated and no choice is made.
<!--zh-->
**引理** (`wit`{.Agda}) `α`{.Agda} 的每个成员 `c`{.Agda} 都满足对 `Lset β`{.Agda} 的见证条件。**证明** 成员关系的证明 `c ∈ᵗ α`{.Agda} 同样由 `∈-asFiber`{.Agda} 给出指标 `m`{.Agda}，使 `ι α m`{.Agda} 等于 `c`{.Agda}。沿该等式传输 `witAt m`{.Agda}，就得到所命名成员 `c`{.Agda} 的见证。这里没有消去任何层化存在量化，也没有作选取。
<!--ja-->
**補題** (`wit`{.Agda}) `α`{.Agda} の各要素 `c`{.Agda} は `Lset β`{.Agda} についての証人の条件を満たす。**証明** 帰属の証明 `c ∈ᵗ α`{.Agda} から、やはり `∈-asFiber`{.Agda} により、`ι α m`{.Agda} が `c`{.Agda} に等しい添字 `m`{.Agda} が得られる。その等式に沿って `witAt m`{.Agda} を輸送すれば、指された要素 `c`{.Agda} の証人が得られる。層化存在量化は除去されず、選択も行われない。
<!--/-->

```agda
  wit : (c : V♯) → c ∈ᵗ α → Witnesses (Lset β) c
  wit c c∈ = subst (Witnesses (Lset β)) (fib .snd) (witAt (fib .fst))
    where
    fib : Σ[ m ∶ ⟪ α ⟫ ] (ι α m ≡ c)
    fib = ∈-asFiber c∈
```

</div>
</details>

<!--en-->
### Taking the union of a chain

A chain of ordinals indexed by the natural numbers has a union, which is again an ordinal. The union construction does not assume that the chain is increasing, and the two uses below prove separately that each entry belongs to its successor. The cumulative-hierarchy union expects a small index type, so the family is indexed by the lifted natural numbers, which changes only the universe placement.
<!--zh-->
### 取链的并集

由自然数索引的序数链有并集，它仍是序数。并集的构造不假设链是递增的，下面的两次使用各自单独证明每一项属于它的后继。累积层级的并集需要小的索引类型，所以这个族由提升后的自然数索引，这只改变宇宙的位置。
<!--ja-->
### 鎖の和集合を取る

自然数で添字づけられた順序数の鎖には和集合があり、それは再び順序数である。和集合の構成は鎖が増加することを仮定せず、以下の二つの使い方では、各項がその後者に属することを別に証明する。累積階層の和集合は小さな添字の型を必要とするので、族は持ち上げた自然数で添字づけられる。これは宇宙の位置を変えるだけである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Union (ch : ℕ → V♯) (och : (n : ℕ) → IsOrd (ch n)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The family `F`{.Agda} sends the lifted number `n`{.Agda} to the entry `ch n`{.Agda}.
<!--zh-->
族 `F`{.Agda} 把提升后的数 `n`{.Agda} 送到链的项 `ch n`{.Agda}。
<!--ja-->
族 `F`{.Agda} は持ち上げた数 `n`{.Agda} を鎖の項 `ch n`{.Agda} に送る。
<!--/-->

```agda
  private
    F : Lift {ℓ-zero} {ℓ} ℕ → V♯
    F n = ch (lower n)
```

<!--en-->
The union `γ`{.Agda} of the family is the set of all members of all entries of the chain, and it is an ordinal because each entry is, by `setUnion-ord`{.Agda}. No order property of the index is used.
<!--zh-->
族的并集 `γ`{.Agda} 是链的全部项的全部成员所成的集合，它是序数，因为每一项都是序数，这由 `setUnion-ord`{.Agda} 得出。这里没有用到索引的任何序性质。
<!--ja-->
族の和集合 `γ`{.Agda} は、鎖のすべての項のすべての要素からなる集合であり、各項が順序数であるから `setUnion-ord`{.Agda} により順序数である。添字の順序の性質は何も使わない。
<!--/-->

```agda
  γ : V♯
  γ = ⋃ᶠ (Lift {ℓ-zero} {ℓ} ℕ) F
  oγ : IsOrd γ
  oγ = setUnion-ord (Lift {ℓ-zero} {ℓ} ℕ) F (λ n → och (lower n))
```

<!--en-->
**Lemma** (`into`{.Agda}) A member of an entry of the chain belongs to the union. This is the inward reading of the union, `⋃ᶠ←`{.Agda}, applied to the index `n`{.Agda}.
<!--zh-->
**引理** (`into`{.Agda}) 链的一项的成员属于并集。这是并集的向内读取 `⋃ᶠ←`{.Agda}，作用于下标 `n`{.Agda}。
<!--ja-->
**補題** (`into`{.Agda}) 鎖の項の要素は和集合に属する。これは和集合を内向きに読む `⋃ᶠ←`{.Agda} を添字 `n`{.Agda} に適用したものである。
<!--/-->

```agda
  into : (n : ℕ) (x : V♯) → x ∈ᵗ ch n → x ∈ᵗ γ
  into n x h = ⋃ᶠ← ∣ lift n , h ∣♯
```

<!--en-->
**Lemma** (`outof`{.Agda}) Conversely, a member of the union belongs, merely, to some entry of the chain. The index is exposed only under a sheaf existential, by `⋃ᶠ→`{.Agda}, so no entry is chosen. Arguments that use `outof`{.Agda} must eliminate into null propositions.
<!--zh-->
**引理** (`outof`{.Agda}) 反过来，并集的成员仅仅属于链的某一项。下标只在层化存在量化之下由 `⋃ᶠ→`{.Agda} 暴露出来，所以没有选取任何一项。使用 `outof`{.Agda} 的论证必须消去到零化命题之中。
<!--ja-->
**補題** (`outof`{.Agda}) 逆に、和集合の要素は単に鎖のある項に属する。添字は `⋃ᶠ→`{.Agda} によって層化存在量化の下でしか現れないので、どの項も選ばれない。`outof`{.Agda} を使う論証は、零化命題への除去を行わなければならない。
<!--/-->

```agda
  outof : (x : V♯) → x ∈ᵗ γ → ∥ Σ[ n ∶ ℕ ] x ∈ᵗ ch n ∥♯[ ℓ ]
  outof x h = map♯ (λ t → lower (t .fst) , t .snd) (⋃ᶠ→ h)
```

</div>
</details>

<!--en-->
### Iterating the bounding step

**Construction** (`ch`{.Agda}) Let `p`{.Agda} be an ordinal. The chain starts with a common bound of `p`{.Agda} and `ω`{.Agda}, so that the union contains both, and each later entry is obtained by one bounding step from the entry before it.
<!--zh-->
### 迭代取界步骤

**构造** (`ch`{.Agda}) 设 `p`{.Agda} 是序数。链从 `p`{.Agda} 与 `ω`{.Agda} 的一个共同界开始，使并集同时含有两者，此后的每一项都由前一项经一次取界步骤得到。
<!--ja-->
### 上界の段階を反復する

**構成** (`ch`{.Agda}) `p`{.Agda} を順序数とする。鎖は `p`{.Agda} と `ω`{.Agda} の共通の上界から始まり、和集合が両方を含むようにする。以後の各項は、その前の項に上界の段階を一回施して得られる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Above (p : V♯) (op : IsOrd p) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    base = bound2 p ω op ω-ord
  ch : ℕ → Σ[ β ∶ V♯ ] IsOrd β
  ch 0 = base .fst , base .snd .fst
  ch (suc n) = Bound1.β (ch n .fst) (ch n .snd) , Bound1.oβ (ch n .fst) (ch n .snd)
```

<!--en-->
The union of the chain is the new index `γ`{.Agda}, and it is an ordinal. We take it from the union construction applied to the entries of `ch`{.Agda}.
<!--zh-->
链的并集是新的索引 `γ`{.Agda}，它是序数。我们取自应用于 `ch`{.Agda} 各项的并集构造。
<!--ja-->
鎖の和集合が新しい添字 `γ`{.Agda} であり、それは順序数である。これは、`ch`{.Agda} の各項に適用した和集合の構成から取る。
<!--/-->

```agda
  module C = Union (λ n → ch n .fst) (λ n → ch n .snd) using (into; outof; oγ; γ)
  γ : V♯
  γ = C.γ
  oγ : IsOrd γ
  oγ = C.oγ
```

<!--en-->
Each entry belongs to the next one, by the membership `α∈β`{.Agda} of the bounding step, and so to the union. **Lemma** (`ch∈γ`{.Agda}) Every entry belongs to the union. The entry `ch n`{.Agda} belongs to `ch (suc n)`{.Agda}, and then to `γ`{.Agda} by `into`{.Agda}. This is the index comparison that the monotonicity of the stages will need.
<!--zh-->
每一项都属于下一项，这由取界步骤的成员关系 `α∈β`{.Agda} 得出，因而也属于并集。**引理** (`ch∈γ`{.Agda}) 每一项都属于并集。项 `ch n`{.Agda} 属于 `ch (suc n)`{.Agda}，再由 `into`{.Agda} 属于 `γ`{.Agda}。这是[层]{.term-ref #stage}的单调性所需的索引比较。
<!--ja-->
各項は、上界の段階の帰属 `α∈β`{.Agda} により次の項に属し、したがって和集合にも属する。**補題** (`ch∈γ`{.Agda}) すべての項は和集合に属する。項 `ch n`{.Agda} は `ch (suc n)`{.Agda} に属し、次に `into`{.Agda} により `γ`{.Agda} に属する。これは、段階の単調性が必要とする添字の比較である。
<!--/-->

```agda
  private
    up : (n : ℕ) → ch n .fst ∈ᵗ ch (suc n) .fst
    up n = Bound1.α∈β (ch n .fst) (ch n .snd)
    ch∈γ : (n : ℕ) → ch n .fst ∈ᵗ γ
    ch∈γ n = C.into (suc n) (ch n .fst) (up n)
```

<!--en-->
**Lemma** (`p∈γ`{.Agda}) The starting ordinal belongs to the union. It belongs to the base entry of the chain, which is the zeroth entry, and `into`{.Agda} carries the membership to `γ`{.Agda}.
<!--zh-->
**引理** (`p∈γ`{.Agda}) 起始序数属于并集。它属于链的基底项，即第零项，`into`{.Agda} 把这一成员关系带到 `γ`{.Agda}。
<!--ja-->
**補題** (`p∈γ`{.Agda}) 出発点の順序数は和集合に属する。それは鎖の底の項、すなわち第零項に属し、`into`{.Agda} が帰属を `γ`{.Agda} へ運ぶ。
<!--/-->

```agda
  p∈γ : p ∈ᵗ γ
  p∈γ = C.into zero p (base .snd .snd .fst)
```

<!--en-->
**Lemma** (`ω∈γ`{.Agda}) The ordinal `ω`{.Agda} belongs to the union, for the same reason: it belongs to the base entry. This is the third field of `Adequate`{.Agda}.
<!--zh-->
**引理** (`ω∈γ`{.Agda}) 序数 `ω`{.Agda} 属于并集，理由相同：它属于基底项。这是充分性的第三个字段。
<!--ja-->
**補題** (`ω∈γ`{.Agda}) 順序数 `ω`{.Agda} も同じ理由で和集合に属する。それは底の項に属する。これは十分性の三つ目のフィールドである。
<!--/-->

```agda
  ω∈γ : ω ∈ᵗ γ
  ω∈γ = C.into zero ω (base .snd .snd .snd)
```

<!--en-->
**Lemma** (`succ`{.Agda}) The union is closed under successor. **Proof** Let `x`{.Agda} belong to `γ`{.Agda}. By `outof`{.Agda}, `x`{.Agda} merely belongs to some entry `ch n`{.Agda}. In each branch the bounding step puts `sucV x`{.Agda} in `ch (suc n)`{.Agda}, by `suc∈β`{.Agda}, hence in `γ`{.Agda}. The target is a membership proposition, so `rec♯`{.Agda} eliminates the sheaf existential, and the branches are recombined without retaining `n`{.Agda}.
<!--zh-->
**引理** (`succ`{.Agda}) 并集对后继封闭。**证明** 设 `x`{.Agda} 属于 `γ`{.Agda}。由 `outof`{.Agda}，`x`{.Agda} 仅仅属于某一项 `ch n`{.Agda}。在每个分支中，取界步骤由 `suc∈β`{.Agda} 把 `sucV x`{.Agda} 放进 `ch (suc n)`{.Agda}，因而放进 `γ`{.Agda}。目标是成员关系命题，所以 `rec♯`{.Agda} 消去层化存在量化，各分支得以重新合并，而不保留 `n`{.Agda}。
<!--ja-->
**補題** (`succ`{.Agda}) 和集合は後者について閉じている。**証明** `x`{.Agda} が `γ`{.Agda} に属するとする。`outof`{.Agda} により、`x`{.Agda} は単にある項 `ch n`{.Agda} に属する。各分岐で、上界の段階が `suc∈β`{.Agda} により `sucV x`{.Agda} を `ch (suc n)`{.Agda} に入れ、したがって `γ`{.Agda} に入れる。ゴールは帰属の命題なので、`rec♯`{.Agda} が層化存在量化を除去し、分岐は `n`{.Agda} を保持せずに結び直される。
<!--/-->

```agda
  succ : (x : V♯) → x ∈ᵗ γ → sucV x ∈ᵗ γ
  succ x x∈ = rec♯ ((sucV x ∈ γ) .fst) ((sucV x ∈ γ) .snd) step (C.outof x x∈)
    where
    step : Σ[ n ∶ ℕ ] x ∈ᵗ ch n .fst → sucV x ∈ᵗ γ
    step (n , x∈n) = C.into (suc n) (sucV x) (Bound1.suc∈β (ch n .fst) (ch n .snd) x x∈n)
```

<!--en-->
**Lemma** (`wit`{.Agda}) Every member `c`{.Agda} of `γ`{.Agda} satisfies the witness condition for `Lset γ`{.Agda}. **Proof** By `outof`{.Agda}, `c`{.Agda} merely belongs to some entry `ch n`{.Agda}, and the target `Witnesses (Lset γ) c`{.Agda} is a null proposition by `nullWitnesses`{.Agda}, so `rec♯`{.Agda} applies. In the branch for `n`{.Agda} and a proof `oc`{.Agda} that `c`{.Agda} is an ordinal, the bounding step provides the four witness sets in the stage of the next entry.
<!--zh-->
**引理** (`wit`{.Agda}) `γ`{.Agda} 的每个成员 `c`{.Agda} 都满足对 `Lset γ`{.Agda} 的见证条件。**证明** 由 `outof`{.Agda}，`c`{.Agda} 仅仅属于某一项 `ch n`{.Agda}，而目标 `Witnesses (Lset γ) c`{.Agda} 由 `nullWitnesses`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 适用。在对应 `n`{.Agda} 和 `c`{.Agda} 是序数的证明 `oc`{.Agda} 的分支中，取界步骤把四个见证集合提供在下一项的[层]{.term-ref #stage}之中。
<!--ja-->
**補題** (`wit`{.Agda}) `γ`{.Agda} の各要素 `c`{.Agda} は `Lset γ`{.Agda} についての証人の条件を満たす。**証明** `outof`{.Agda} により、`c`{.Agda} は単にある項 `ch n`{.Agda} に属し、ゴール `Witnesses (Lset γ) c`{.Agda} は `nullWitnesses`{.Agda} により零化命題なので、`rec♯`{.Agda} が適用できる。`n`{.Agda} と、`c`{.Agda} が順序数であることの証明 `oc`{.Agda} についての分岐では、上界の段階が四つの証人集合を次の項の段階に与える。
<!--/-->

```agda
  wit : (c : V♯) → c ∈ᵗ γ → Witnesses (Lset γ) c
  wit c c∈ = rec♯ (Witnessesₚ (Lset γ) c) (nullWitnesses (Lset γ) c) step (C.outof c c∈)
    where
    step : Σ[ n ∶ ℕ ] c ∈ᵗ ch n .fst → Witnesses (Lset γ) c
    step (n , c∈n) oc = mono (w .fst) , ( mono (w .snd .fst) , ( mono (w .snd .snd .fst) , mono (w .snd .snd .snd) ))
```

<!--en-->
The local abbreviation `w`{.Agda} is this four-part conclusion of the bounding step. The map `mono`{.Agda} is the monotonicity of the stages along the membership of the next entry in the union. Applying it to each of the four sets moves them from `Lset (ch (suc n))`{.Agda} to `Lset γ`{.Agda}.
<!--zh-->
局部缩写 `w`{.Agda} 是取界步骤的这一四部分结论。映射 `mono`{.Agda} 是沿下一项属于并集这一成员关系的[层]{.term-ref #stage}单调性。把它分别作用于四个集合，就把它们从 `Lset (ch (suc n))`{.Agda} 移到 `Lset γ`{.Agda}。
<!--ja-->
局所的な略記 `w`{.Agda} は、上界の段階のこの四つ組の結論である。写像 `mono`{.Agda} は、次の項が和集合に属するという帰属に沿った段階の単調性である。これを四つの集合のそれぞれに適用すると、それらは `Lset (ch (suc n))`{.Agda} から `Lset γ`{.Agda} へ移る。
<!--/-->

```agda
      where
      w : _
      w = Bound1.wit (ch n .fst) (ch n .snd) c c∈n oc
      mono : {x : V♯} → x ∈ᵗ Lset (ch (suc n) .fst) → x ∈ᵗ Lset γ
      mono = Lset-mono {α = γ} {β = ch (suc n) .fst} (ch∈γ (suc n))
```

<!--en-->
**Theorem** (`adequate`{.Agda}) The union is adequate. The four fields are the ordinality `oγ`{.Agda}, the successor closure `succ`{.Agda}, the membership `ω∈γ`{.Agda} and the witness clause `wit`{.Agda}. The first three concern the index `γ`{.Agda}, and the fourth places sets in the stage `Lset γ`{.Agda}.
<!--zh-->
**定理** (`adequate`{.Agda}) 并集是充分的。四个字段是序数性 `oγ`{.Agda}、后继封闭 `succ`{.Agda}、成员关系 `ω∈γ`{.Agda} 与见证子句 `wit`{.Agda}。前三个涉及索引 `γ`{.Agda}，第四个把集合放进[层]{.term-ref #stage} `Lset γ`{.Agda} 之中。
<!--ja-->
**定理** (`adequate`{.Agda}) 和集合は十分である。四つのフィールドは、順序数であること `oγ`{.Agda}、後者についての閉性 `succ`{.Agda}、帰属 `ω∈γ`{.Agda}、証人の節 `wit`{.Agda} である。最初の三つは添字 `γ`{.Agda} に関するもので、四つ目は集合を段階 `Lset γ`{.Agda} に置く。
<!--/-->

```agda
  adequate : Adequate γ
  adequate = oγ , ( succ , ( ω∈γ , wit ))
```

</div>
</details>

<!--en-->
**Theorem** (`adequate-above`{.Agda}) For every ordinal `p`{.Agda} there is an ordinal `γ`{.Agda} with `p ∈ᵗ γ`{.Agda} that is adequate. The pair is returned as data, not under a sheaf existential, so later arguments can name `γ`{.Agda}. The construction proves neither that `γ`{.Agda} is least nor that it is a standard ordinal operation on `p`{.Agda}.
<!--zh-->
**定理** (`adequate-above`{.Agda}) 对每个序数 `p`{.Agda}，存在满足 `p ∈ᵗ γ`{.Agda} 的充分序数 `γ`{.Agda}。结果作为数据返回，而不是在层化存在量化之下，所以后面的论证可以给 `γ`{.Agda} 命名。构造既没有证明 `γ`{.Agda} 是最小的，也没有证明它是 `p`{.Agda} 上的某个标准序数运算。
<!--ja-->
**定理** (`adequate-above`{.Agda}) すべての順序数 `p`{.Agda} に対し、`p ∈ᵗ γ`{.Agda} を満たす十分な順序数 `γ`{.Agda} が存在する。組は層化存在量化の下ではなくデータとして返されるので、後の議論は `γ`{.Agda} に名前を付けられる。構成は、`γ`{.Agda} が最小であることも、`p`{.Agda} に対する標準的な順序数の演算であることも証明しない。
<!--/-->

```agda
adequate-above : (p : V♯) → IsOrd p
               → Σ[ γ ∶ V♯ ] (IsOrd γ × p ∈ᵗ γ × Adequate γ)
adequate-above p op = Above.γ p op , ( Above.oγ p op , ( Above.p∈γ p op , Above.adequate p op ))
```

<!--en-->
## Superadequate stages

Being adequate is a property of an index as a whole: its witness clause places the witness sets of all members of `γ`{.Agda} in the one stage `Lset γ`{.Agda}. A stronger property lets every single member `d`{.Agda} of an index `lam`{.Agda} be seen from inside a smaller adequate index. **Definition** (`Superadequate`{.Agda}) An index `lam`{.Agda} is superadequate when, for every member `d`{.Agda}, there merely is an adequate index `γ`{.Agda} that belongs to `lam`{.Agda} and contains `d`{.Agda}. The index `γ`{.Agda} lies strictly below `lam`{.Agda} and covers `d`{.Agda}, but the sheaf existential retains neither a chosen `γ`{.Agda} nor a least one.
<!--zh-->
## 超充分层

充分性是整个索引的性质：它的见证子句把 `γ`{.Agda} 全体成员的见证集合放进同一个[层]{.term-ref #stage} `Lset γ`{.Agda}。更强的性质要求，索引 `lam`{.Agda} 的每个成员 `d`{.Agda} 都能从某个更小的充分索引内部看到。**定义** (`Superadequate`{.Agda}) 索引 `lam`{.Agda} 是超充分的，当且仅当对每个成员 `d`{.Agda}，仅仅存在属于 `lam`{.Agda} 且含有 `d`{.Agda} 的充分索引 `γ`{.Agda}。索引 `γ`{.Agda} 严格地处在 `lam`{.Agda} 之下并覆盖 `d`{.Agda}，但层化存在量化既不保留选定的 `γ`{.Agda}，也不保留最小的 `γ`{.Agda}。
<!--ja-->
## 強化された十分な段階

十分性は添字全体の性質であり、その証人の節は `γ`{.Agda} のすべての要素の証人集合を一つの[段階]{.term-ref #stage} `Lset γ`{.Agda} に置く。より強い性質は、添字 `lam`{.Agda} の各要素 `d`{.Agda} が、より小さな十分な添字の内側から見えることを求める。**定義** (`Superadequate`{.Agda}) 添字 `lam`{.Agda} が強化されているとは、各要素 `d`{.Agda} について、`lam`{.Agda} に属して `d`{.Agda} を含む十分な添字 `γ`{.Agda} が単に存在することをいう。添字 `γ`{.Agda} は `lam`{.Agda} より真に下にあって `d`{.Agda} を覆うが、層化存在量化は、選ばれた `γ`{.Agda} も最小の `γ`{.Agda} も保持しない。
<!--/-->

```agda
Superadequate : V♯ → Type (ℓ-suc ℓ)
Superadequate lam = (d : V♯) → d ∈ᵗ lam
  → ∥ Σ[ γ ∶ V♯ ] (γ ∈ᵗ lam × d ∈ᵗ γ × Adequate γ) ∥♯[ ℓ ]
```

<!--en-->
To build such an index above an ordinal `α`{.Agda}, we iterate `adequate-above`{.Agda} along the natural numbers and take the union. This time every entry of the chain is already adequate, so the entries themselves can serve as the local adequate indices for the members of the union.
<!--zh-->
为了在序数 `α`{.Agda} 之上构造这样的索引，我们沿自然数迭代 `adequate-above`{.Agda}，再取并集。这一次，链的每一项本身已经是充分的，所以这些项可以直接充当并集成员的局部充分索引。
<!--ja-->
序数 `α`{.Agda} の上にそのような添字を作るために、`adequate-above`{.Agda} を自然数に沿って反復し、和集合を取る。今回は鎖の各項がすでに十分なので、それらの項そのものが、和集合の要素の局所的な十分な添字として使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Super (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`next`{.Agda}) From an ordinal `p`{.Agda}, the theorem `adequate-above`{.Agda} returns an explicit adequate ordinal above it. The function `next`{.Agda} keeps the proofs that the result is an ordinal and is adequate and forgets the membership, which the chain will recover separately.
<!--zh-->
**构造** (`next`{.Agda}) 对序数 `p`{.Agda}，定理 `adequate-above`{.Agda} 返回它之上的一个明确的充分序数。函数 `next`{.Agda} 保留结果的序数性与充分性，而略去成员关系，链将另外单独恢复它。
<!--ja-->
**構成** (`next`{.Agda}) 順序数 `p`{.Agda} に対し、定理 `adequate-above`{.Agda} はその上の明示的な十分な順序数を返す。関数 `next`{.Agda} は結果が順序数であることと十分であることを保ち、帰属は忘れる。それは鎖が別に回復する。
<!--/-->

```agda
  next : (p : V♯) → IsOrd p → Σ[ γ ∶ V♯ ] (IsOrd γ × Adequate γ)
  next p op = adequate-above p op .fst
    , ( adequate-above p op .snd .fst , adequate-above p op .snd .snd .snd )
```

<!--en-->
**Construction** (`ch`{.Agda}) The zeroth entry is `next`{.Agda} applied to `α`{.Agda}, and each later entry is `next`{.Agda} applied to the previous one. The theorem supplies some such next index explicitly and claims no minimality.
<!--zh-->
**构造** (`ch`{.Agda}) 第零项是 `next`{.Agda} 作用于 `α`{.Agda}，此后各项是 `next`{.Agda} 作用于前一项。定理明确地提供某个这样的下一个索引，并不声称它是最小的。
<!--ja-->
**構成** (`ch`{.Agda}) 第零項は `next`{.Agda} を `α`{.Agda} に適用したもので、以後の各項は `next`{.Agda} を前の項に適用したものである。定理はそのような次の添字を明示的に与えるだけで、最小性は主張しない。
<!--/-->

```agda
  ch : ℕ → Σ[ γ ∶ V♯ ] (IsOrd γ × Adequate γ)
  ch 0 = next α oα
  ch (suc n) = next (ch n .fst) (ch n .snd .fst)
```

<!--en-->
The union of the chain of adequate indices is built by the union construction applied to the entries of `ch`{.Agda}. Its inward and outward maps, `into`{.Agda} and `outof`{.Agda}, are used below.
<!--zh-->
充分索引之链的并集，由应用于 `ch`{.Agda} 各项的并集构造得到。它的向内与向外的映射 `into`{.Agda} 与 `outof`{.Agda} 在下面使用。
<!--ja-->
十分な添字の鎖の和集合は、`ch`{.Agda} の各項に適用した和集合の構成で作られる。その内向きと外向きの写像 `into`{.Agda} と `outof`{.Agda} を以下で使う。
<!--/-->

```agda
  module U = Union (λ n → ch n .fst) (λ n → ch n .snd .fst) using (into; outof; oγ; γ)
```

<!--en-->
**Construction** (`lam`{.Agda}) The union is the new index `lam`{.Agda}, written `λ` in the text. No limit, regularity or cardinality property beyond the following is claimed for it.
<!--zh-->
**构造** (`lam`{.Agda}) 并集是新的索引 `lam`{.Agda}，行文中记作 `λ`。除了下面所证的，并不断言它有任何极限、正则或基数性质。
<!--ja-->
**構成** (`lam`{.Agda}) 和集合が新しい添字 `lam`{.Agda} であり、本文では `λ` と書く。以下で示すもの以外の、極限や正則性や基数の性質は主張しない。
<!--/-->

```agda
  lam : V♯
  lam = U.γ
```

<!--en-->
**Lemma** (`olam`{.Agda}) The index `lam`{.Agda} is an ordinal, as the union of ordinals.
<!--zh-->
**引理** (`olam`{.Agda}) 索引 `lam`{.Agda} 是序数，因为它是序数的并集。
<!--ja-->
**補題** (`olam`{.Agda}) 添字 `lam`{.Agda} は順序数である。順序数の和集合だからである。
<!--/-->

```agda
  olam : IsOrd lam
  olam = U.oγ
```

<!--en-->
**Lemma** (`ch∈λ`{.Agda}) Every entry belongs to the union. The adequate index returned by `adequate-above`{.Agda} contains the previous entry, so `ch n`{.Agda} belongs to `ch (suc n)`{.Agda}, and then `into`{.Agda} gives the membership in `lam`{.Agda}.
<!--zh-->
**引理** (`ch∈λ`{.Agda}) 每一项都属于并集。`adequate-above`{.Agda} 返回的充分索引含有前一项，所以 `ch n`{.Agda} 属于 `ch (suc n)`{.Agda}，再由 `into`{.Agda} 得到属于 `lam`{.Agda}。
<!--ja-->
**補題** (`ch∈λ`{.Agda}) すべての項は和集合に属する。`adequate-above`{.Agda} が返す十分な添字は前の項を含むので、`ch n`{.Agda} は `ch (suc n)`{.Agda} に属し、次に `into`{.Agda} が `lam`{.Agda} への帰属を与える。
<!--/-->

```agda
  private
    up : (n : ℕ) → ch n .fst ∈ᵗ ch (suc n) .fst
    up n = adequate-above (ch n .fst) (ch n .snd .fst) .snd .snd .fst

    ch∈λ : (n : ℕ) → ch n .fst ∈ᵗ lam
    ch∈λ n = U.into (suc n) (ch n .fst) (up n)
```

<!--en-->
**Lemma** (`α∈λ`{.Agda}) The starting ordinal belongs to the union. The zeroth entry is an adequate index above `α`{.Agda}, so `α`{.Agda} belongs to it, and `into`{.Agda} carries this to `lam`{.Agda}.
<!--zh-->
**引理** (`α∈λ`{.Agda}) 起始序数属于并集。第零项是 `α`{.Agda} 之上的充分索引，所以 `α`{.Agda} 属于它，`into`{.Agda} 把这一点带到 `lam`{.Agda}。
<!--ja-->
**補題** (`α∈λ`{.Agda}) 出発点の順序数は和集合に属する。第零項は `α`{.Agda} の上の十分な添字なので、`α`{.Agda} はそれに属し、`into`{.Agda} がこれを `lam`{.Agda} へ運ぶ。
<!--/-->

```agda
  α∈λ : α ∈ᵗ lam
  α∈λ = U.into zero α (adequate-above α oα .snd .snd .fst)
```

<!--en-->
**Lemma** (`succ`{.Agda}) The union is closed under successor. **Proof** If `x`{.Agda} belongs to `lam`{.Agda}, then `x`{.Agda} merely belongs to some entry `ch n`{.Agda}. That entry is adequate, so it already contains `sucV x`{.Agda}, and `into`{.Agda} at the same index gives `sucV x`{.Agda} in `lam`{.Agda}. The goal is a membership proposition, so the sheaf existential is eliminated without retaining `n`{.Agda}.
<!--zh-->
**引理** (`succ`{.Agda}) 并集对后继封闭。**证明** 若 `x`{.Agda} 属于 `lam`{.Agda}，则 `x`{.Agda} 仅仅属于某一项 `ch n`{.Agda}。这一项是充分的，所以它已经含有 `sucV x`{.Agda}，在同一下标处用 `into`{.Agda} 就得到 `sucV x`{.Agda} 属于 `lam`{.Agda}。目标是成员关系命题，所以层化存在量化被消去，而不保留 `n`{.Agda}。
<!--ja-->
**補題** (`succ`{.Agda}) 和集合は後者について閉じている。**証明** `x`{.Agda} が `lam`{.Agda} に属するなら、`x`{.Agda} は単にある項 `ch n`{.Agda} に属する。その項は十分なので、すでに `sucV x`{.Agda} を含み、同じ添字での `into`{.Agda} が `sucV x`{.Agda} が `lam`{.Agda} に属することを与える。ゴールは帰属の命題なので、層化存在量化は `n`{.Agda} を保持せずに除去される。
<!--/-->

```agda
  succ : (x : V♯) → x ∈ᵗ lam → sucV x ∈ᵗ lam
  succ x x∈ = rec♯ ((sucV x ∈ lam) .fst) ((sucV x ∈ lam) .snd) step (U.outof x x∈)
    where
    step : Σ[ n ∶ ℕ ] x ∈ᵗ ch n .fst → sucV x ∈ᵗ lam
    step (n , x∈n) = U.into n (sucV x) (Adequate.succ (ch n .fst) (ch n .snd .snd) x x∈n)
```

<!--en-->
**Lemma** (`ω∈λ`{.Agda}) The ordinal `ω`{.Agda} belongs to the union. The zeroth entry is adequate and therefore contains `ω`{.Agda}, and `into`{.Agda} carries the membership to `lam`{.Agda}.
<!--zh-->
**引理** (`ω∈λ`{.Agda}) 序数 `ω`{.Agda} 属于并集。第零项是充分的，因而含有 `ω`{.Agda}，`into`{.Agda} 把这一成员关系带到 `lam`{.Agda}。
<!--ja-->
**補題** (`ω∈λ`{.Agda}) 順序数 `ω`{.Agda} は和集合に属する。第零項は十分なので `ω`{.Agda} を含み、`into`{.Agda} が帰属を `lam`{.Agda} へ運ぶ。
<!--/-->

```agda
  ω∈λ : ω ∈ᵗ lam
  ω∈λ = U.into zero ω (Adequate.ω∈ (ch zero .fst) (ch zero .snd .snd))
```

<!--en-->
**Lemma** (`wit`{.Agda}) Every member `c`{.Agda} of `lam`{.Agda} satisfies the witness condition for `Lset lam`{.Agda}. **Proof** The member `c`{.Agda} merely belongs to some entry `ch n`{.Agda}, and the target is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential.
<!--zh-->
**引理** (`wit`{.Agda}) `lam`{.Agda} 的每个成员 `c`{.Agda} 都满足对 `Lset lam`{.Agda} 的见证条件。**证明** 成员 `c`{.Agda} 仅仅属于某一项 `ch n`{.Agda}，而目标是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化。
<!--ja-->
**補題** (`wit`{.Agda}) `lam`{.Agda} の各要素 `c`{.Agda} は `Lset lam`{.Agda} についての証人の条件を満たす。**証明** 要素 `c`{.Agda} は単にある項 `ch n`{.Agda} に属し、ゴールは零化命題なので、`rec♯`{.Agda} が層化存在量化を除去する。
<!--/-->

```agda
  wit : (c : V♯) → c ∈ᵗ lam → Witnesses (Lset lam) c
  wit c c∈ = rec♯ (Witnessesₚ (Lset lam) c) (nullWitnesses (Lset lam) c) step (U.outof c c∈)
    where
    step : Σ[ n ∶ ℕ ] c ∈ᵗ ch n .fst → Witnesses (Lset lam) c
```

<!--en-->
In the branch for `n`{.Agda}, the fact that the entry is adequate gives the four witness sets of `c`{.Agda} in the stage `Lset (ch n)`{.Agda}, and the four-part conclusion is rebuilt component by component.
<!--zh-->
在对应 `n`{.Agda} 的分支中，该项的充分性把 `c`{.Agda} 的四个见证集合给在[层]{.term-ref #stage} `Lset (ch n)`{.Agda} 之中，四部分的结论再逐个分量重建。
<!--ja-->
`n`{.Agda} についての分岐では、その項の十分性が `c`{.Agda} の四つの証人集合を段階 `Lset (ch n)`{.Agda} に与え、四つ組の結論は成分ごとに組み立て直される。
<!--/-->

```agda
    step (n , c∈n) oc =
        mono (w .fst) , ( mono (w .snd .fst) , ( mono (w .snd .snd .fst) , mono (w .snd .snd .snd) ))
      where
```

<!--en-->
The map `mono`{.Agda} moves a set from the stage of the entry to the stage of the union, by the monotonicity of the stages along `ch n ∈ᵗ lam`{.Agda}. It is applied to the hierarchy table, the codes, the satisfaction table and the tower alike.
<!--zh-->
映射 `mono`{.Agda} 沿 `ch n ∈ᵗ lam`{.Agda}，由[层]{.term-ref #stage}的单调性，把集合从该项的[层]{.term-ref #stage}移到并集的[层]{.term-ref #stage}。它对层级表、码集、满足关系表与塔同样适用。
<!--ja-->
写像 `mono`{.Agda} は、`ch n ∈ᵗ lam`{.Agda} に沿った段階の単調性によって、集合を項の段階から和集合の段階へ移す。これは階層の表、符号、充足関係表、塔のどれにも同じように適用される。
<!--/-->

```agda
      w : _
      w = Adequate.wit (ch n .fst) (ch n .snd .snd) c c∈n oc
      mono : {x : V♯} → x ∈ᵗ Lset (ch n .fst) → x ∈ᵗ Lset lam
      mono = Lset-mono {α = lam} {β = ch n .fst} (ch∈λ n)
```

<!--en-->
**Theorem** (`adequate`{.Agda}) The union `lam`{.Agda} is adequate. It consists of the ordinality `olam`{.Agda}, the successor closure `succ`{.Agda}, the membership `ω∈λ`{.Agda} and the witness clause `wit`{.Agda}. These are closure facts about an index and its stage, not a model-theoretic assertion about `Lset lam`{.Agda}.
<!--zh-->
**定理** (`adequate`{.Agda}) 并集 `lam`{.Agda} 是充分的。它由序数性 `olam`{.Agda}、后继封闭 `succ`{.Agda}、成员关系 `ω∈λ`{.Agda} 与见证子句 `wit`{.Agda} 组成。这些是关于索引及其[层]{.term-ref #stage}的封闭性事实，而不是关于 `Lset lam`{.Agda} 的模型论断言。
<!--ja-->
**定理** (`adequate`{.Agda}) 和集合 `lam`{.Agda} は十分である。それは、順序数であること `olam`{.Agda}、後者についての閉性 `succ`{.Agda}、帰属 `ω∈λ`{.Agda}、証人の節 `wit`{.Agda} からなる。これらは添字とその段階についての閉性の事実であり、`Lset lam`{.Agda} についてのモデル論的な主張ではない。
<!--/-->

```agda
  adequate : Adequate lam
  adequate = olam , ( succ , ( ω∈λ , wit ))
```

<!--en-->
**Theorem** (`super`{.Agda}) The union is superadequate. For `d`{.Agda} in `lam`{.Agda}, the outward map gives merely an index `n`{.Agda} with `d`{.Agda} in `ch n`{.Agda}. Mapping inside the sheaf existential, we take the adequate index `ch n`{.Agda}: it belongs to `lam`{.Agda} and contains `d`{.Agda}. The result stays under the sheaf existential, so it defines no choice function from `d`{.Agda} to an adequate index.
<!--zh-->
**定理** (`super`{.Agda}) 并集是超充分的。对 `lam`{.Agda} 中的 `d`{.Agda}，向外的映射仅仅给出下标 `n`{.Agda}，使 `d`{.Agda} 属于 `ch n`{.Agda}。在层化存在量化之内作映射，我们取充分索引 `ch n`{.Agda}：它属于 `lam`{.Agda} 且含有 `d`{.Agda}。结果仍在层化存在量化之下，所以并不定义从 `d`{.Agda} 到某个充分索引的选择函数。
<!--ja-->
**定理** (`super`{.Agda}) 和集合は強化されている。`lam`{.Agda} の要素 `d`{.Agda} について、外向きの写像は `d`{.Agda} が `ch n`{.Agda} に属するような添字 `n`{.Agda} を単に与える。層化存在量化の内側で写像を行い、十分な添字 `ch n`{.Agda} を取る。それは `lam`{.Agda} に属し、`d`{.Agda} を含む。結果は層化存在量化の下に留まるので、`d`{.Agda} から十分な添字への選択関数は定義されない。
<!--/-->

```agda
  super : Superadequate lam
  super d d∈ = map♯
    (λ t → ch (t .fst) .fst , ( ch∈λ (t .fst) , ( t .snd , ch (t .fst) .snd .snd )))
    (U.outof d d∈)
```

</div>
</details>

<!--en-->
**Theorem** (`superadequate-above`{.Agda}) For every ordinal `α`{.Agda} there is an ordinal `lam`{.Agda} above it that is both adequate and superadequate. The index `lam`{.Agda} itself is returned as data, but the local adequate indices for its members remain under the sheaf existential, so no least local index and no global family of them is produced.
<!--zh-->
**定理** (`superadequate-above`{.Agda}) 对每个序数 `α`{.Agda}，在它之上存在一个既充分又超充分的序数 `lam`{.Agda}。索引 `lam`{.Agda} 本身作为数据返回，但为它的成员提供的局部充分索引仍在层化存在量化之下，所以既不产生最小的局部索引，也不产生它们的整体族。
<!--ja-->
**定理** (`superadequate-above`{.Agda}) すべての順序数 `α`{.Agda} に対し、その上に、十分かつ強化された順序数 `lam`{.Agda} が存在する。添字 `lam`{.Agda} 自体はデータとして返されるが、その要素のための局所的な十分な添字は層化存在量化の下に留まるので、最小の局所的な添字も、それらの大域的な族も作られない。
<!--/-->

```agda
superadequate-above : (α : V♯) → IsOrd α
                    → Σ[ lam ∶ V♯ ] (IsOrd lam × α ∈ᵗ lam × Adequate lam × Superadequate lam)
superadequate-above α oα =
  Super.lam α oα , ( Super.olam α oα , ( Super.α∈λ α oα , ( Super.adequate α oα , Super.super α oα )))
```

<!--en-->
## A stage belongs to its successor stage

For every set `β`{.Agda} of the hierarchy, the whole stage `Lset β`{.Agda} is an element of the next stage `Lset (sucV β)`{.Agda}, and no hypothesis that `β`{.Agda} is an ordinal is needed. This is membership of the set `Lset β`{.Agda} in the next stage, which is a different statement from the inclusion of one stage in another. **Lemma** (`Lset∈suc`{.Agda}) The equation `Lset-suc`{.Agda} says that the next stage is the definable power set `𝒟ₒ (Lset β)`{.Agda}, so the claim reduces to the definability of `Lset β`{.Agda} over itself. The true formula `⊤̇`{.Agda} defines the whole carrier, by `DefOf.defSet⊤≡A`{.Agda}, and `𝒟ₒ-intro`{.Agda} turns this into membership in `𝒟ₒ`{.Agda}.
<!--zh-->
## 一个层属于它的后继层

对层级的每个集合 `β`{.Agda}，整个[层]{.term-ref #stage} `Lset β`{.Agda} 都是下一[层]{.term-ref #stage} `Lset (sucV β)`{.Agda} 的元素，且不需要假设 `β`{.Agda} 是序数。这说的是集合 `Lset β`{.Agda} 属于下一[层]{.term-ref #stage}，它不同于一个[层]{.term-ref #stage}包含于另一个[层]{.term-ref #stage}。**引理** (`Lset∈suc`{.Agda}) 等式 `Lset-suc`{.Agda} 说下一[层]{.term-ref #stage}是可定义幂集 `𝒟ₒ (Lset β)`{.Agda}，所以问题归结为 `Lset β`{.Agda} 在自身之上的可定义性。真公式 `⊤̇`{.Agda} 定义整个载体，这是 `DefOf.defSet⊤≡A`{.Agda}，`𝒟ₒ-intro`{.Agda} 再把这一点变成属于 `𝒟ₒ`{.Agda}。
<!--ja-->
## 段階はその後者の段階に属する

階層のすべての集合 `β`{.Agda} について、段階 `Lset β`{.Agda} 全体は次の段階 `Lset (sucV β)`{.Agda} の要素であり、`β`{.Agda} が順序数であるという仮定は要らない。これは集合 `Lset β`{.Agda} が次の段階に属するという主張であり、一方の段階が他方に含まれるという主張とは別である。**補題** (`Lset∈suc`{.Agda}) 等式 `Lset-suc`{.Agda} は、次の段階が定義可能冪集合 `𝒟ₒ (Lset β)`{.Agda} であると述べるので、主張は `Lset β`{.Agda} がそれ自身の上で定義可能であることに帰着する。真の論理式 `⊤̇`{.Agda} は台全体を定義し (`DefOf.defSet⊤≡A`{.Agda})、`𝒟ₒ-intro`{.Agda} がこれを `𝒟ₒ`{.Agda} への帰属に変える。
<!--/-->

```agda
Lset∈suc : (β : V♯) → Lset β ∈ᵗ Lset (sucV β)
Lset∈suc β = subst (λ w → Lset β ∈ᵗ w) (sym (Lset-suc β))
  (𝒟ₒ-intro (Lset β) (Lset β) ∣ ⊤̇ , DefOf.defSet⊤≡A (Lset β) ∣♯)
```

<!--en-->
## Recap

An adequate index is an ordinal that is closed under successor, contains `ω`{.Agda}, and holds the four witness sets of each of its members in its own stage. One bounding step settles the obligations of the members of an ordinal, but only by creating a new ordinal with obligations of its own, so the construction iterates the step along the natural numbers and takes the union (`adequate-above`{.Agda}). Iterating `adequate-above`{.Agda} in turn gives an index whose members are each covered by a smaller adequate index (`superadequate-above`{.Agda}). In both constructions the index of the chain entry that handles a member is available only under a sheaf existential, and the arguments eliminate it into null propositions, so no choice is made. The next chapter represents the finite iterates of a definable step inside the constructible universe.
<!--zh-->
## 小结

充分索引是这样一个序数：它对后继封闭，含有 `ω`{.Agda}，并且在自己的[层]{.term-ref #stage}中容纳它每个成员的四个见证集合。一次取界步骤处理一个序数的成员的义务，却要造出带有自己义务的新序数，所以构造沿自然数迭代这一步并取并集 (`adequate-above`{.Agda})。再迭代 `adequate-above`{.Agda}，就得到这样一个索引：它的每个成员都被更小的充分索引覆盖 (`superadequate-above`{.Agda})。两个构造中，处理某个成员的链项的下标只在层化存在量化之下可用，论证把它消去到零化命题之中，所以没有作任何选取。下一章在可构造宇宙内部表示可定义步骤的各次有限迭代。
<!--ja-->
## まとめ

十分な添字とは、後者について閉じ、`ω`{.Agda} を含み、各要素の四つの証人集合を自分の段階に収める順序数である。一回の上界の段階は順序数の要素の義務を処理するが、それは独自の義務をもつ新しい順序数を作ることによってであるため、構成はこの段階を自然数に沿って反復し、和集合を取る (`adequate-above`{.Agda})。`adequate-above`{.Agda} をさらに反復すると、各要素がより小さな十分な添字で覆われる添字が得られる (`superadequate-above`{.Agda})。どちらの構成でも、要素を処理する鎖の項の添字は層化存在量化の下でしか使えず、論証はそれを零化命題へ除去するので、選択は行われない。次の章は、定義可能な操作の有限回の反復を、構成可能宇宙の内部で表す。
<!--/-->
