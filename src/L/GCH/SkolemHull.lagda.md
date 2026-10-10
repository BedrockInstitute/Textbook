```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Building and collapsing a Skolem hull
<!--zh-->
# 构造并塌缩 Skolem 壳
<!--ja-->
# Skolem 包を構成して崩壊させる
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter builds the Skolem hull of a starting set inside a constructible stage, proves that the hull is an elementary substructure of the stage, and collapses it onto a transitive set by the Mostowski collapse, a membership-preserving bijection (`CollapseIso`{.Agda}). It also records how satisfaction and bounded formulas travel across the collapse. These are the ingredients of the condensation argument for the constructible hierarchy. The hull cannot be defined by choosing a witness for every existential formula, since a formula that may or may not be satisfiable offers no decision and the metatheory has no excluded middle. The chapter replaces the choice by a well-order of the stage and by a specification of the least witness that determines it uniquely. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, null resizing, is not needed here.
<!--zh-->
本章在可构造[层]{.term-ref #stage}内对起始集合作 Skolem 壳，证明壳在该[层]{.term-ref #stage}中是初等子结构，再经 Mostowski 塌缩这一保持成员关系的双射把它塌缩到传递集上 (`CollapseIso`{.Agda})，并整理满足关系与有界公式如何跨过这次塌缩。这些是可构造层级的凝聚论证的组成部分。壳不能靠为每条存在公式选一个见证来定义：一条公式可满足与否并无判定，而元理论中没有排中律。本章用[层]{.term-ref #stage}上的良序，以及唯一确定最小见证的规格来代替这种选择。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条零化命题降级在这里用不到。
<!--ja-->
本章は、構成可能段階の中で始集合の Skolem 包を作り、包がその段階の初等部分構造であることを示し、所属を保つ全単射である Mostowski 崩壊によって推移的集合へ崩壊させる (`CollapseIso`{.Agda})。また、充足関係と有界論理式が崩壊を越えてどう移るかを整理する。これらは構成可能階層の凝縮の議論を構成する部品である。包は、存在論理式ごとに証人を一つ選ぶことでは定義できない。充足可能かどうか分からない論理式には判定がなく、メタ理論には排中律がないからである。本章は、この選択を、段階の整列順序と、最小の証人を一意に定める仕様で置き換える。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの零化命題リサイズはここでは必要ない。
<!--/-->

```agda
module L.GCH.SkolemHull {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSheaf; sepSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯
        ; bind♯; module Connectives; absurd♯; isSheafΣnull; extract )
open import Base.InternalLEM using ( hasSize; null→stableˢ; byCasesˢ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView; _↾_ )
open import FOL.Syntax using
  ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Absoluteness
import FOL.Manipulation.ConstantOccurrences
import FOL.Semantics
open import FOL.Manipulation.ConstantOccurrences using ( countFo; constantsFo )
open import FOL.Manipulation.ParameterAbstraction using ( absFo; ⊨-abs )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm; mapFo-comp; embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨; mapΔ₀; ⊨-map )
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sett; sep; trunc; 𝒮ᵥ; isSheafV♯; extensionality; ∈-small; locallySmall )
open import V.Model {ℓ} using ( Δ₀-small )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫≃; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ⁅_⁆s; singl←; sucV; ω; separateˢ; separateˢ→; separateˢ← )
open import V.Collapse {ℓ} Ω♯r using ( module Collapse; isExt; isTrans )
open import L.Axioms.Basic {ℓ} Ω♯r using ( ∅∈𝒟ₒ; Lset-suc )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isTransV; IsOrd; Lset; Lset-in; Lset-out; Lset-mono; 𝒟ₒ; Lset-trans )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; ω-ord; #∈ω; ∅-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset→∈; rank-Lset )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.Rank {ℓ} Ω♯r using ( rank-fix )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.WellOrder.Base {ℓ} using ( SWO♯; IsLeast; isPropIsLeast; isPropLeastOf; nullIsLeast; extractLeast )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( orderAt )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( _∪_; cup-out; cup-inl; cup-inr; sgl-out )
```

<!--en-->
## Satisfaction in the cumulative hierarchy

The [cumulative hierarchy]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} is a structure whose truth values are null propositions: `𝒮ᵥ`{.Agda} interprets equality and membership in `Ω♯⁺ ℓ`{.Agda}, and `sheafTruth V♯`{.Agda} supplies the connectives and quantifiers of the logic of null propositions. A formula therefore has a satisfaction in `V♯`{.Agda} with values in `Ω♯⁺ ℓ`{.Agda}, and this is the notion of truth that the hull and its collapse have to respect. Three `open` declarations fix the notation: the fields of `𝒮ᵥ`{.Agda}, including the carrier `S`{.Agda}; the underlying type `x ∈ᵗ y`{.Agda} of a membership truth value; and the connectives of null propositions.
<!--zh-->
## 累积层级中的满足关系

[累积层级]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} 是一个以零化命题为真值的结构：`𝒮ᵥ`{.Agda} 在 `Ω♯⁺ ℓ`{.Agda} 中解释相等与成员关系，`sheafTruth V♯`{.Agda} 提供零化命题逻辑的联结词与量词。因此，公式在 `V♯`{.Agda} 中有取值于 `Ω♯⁺ ℓ`{.Agda} 的满足关系，壳及其塌缩必须尊重的正是这种真。三个 `open` 声明固定了记号：`𝒮ᵥ`{.Agda} 的字段，其中包括载体 `S`{.Agda}；成员关系真值的底层类型 `x ∈ᵗ y`{.Agda}；以及零化命题的联结词。
<!--ja-->
## 累積階層での充足関係

[累積階層]{.term-ref #cumulative-hierarchy} `V♯`{.Agda} は、零化命題を真理値とする構造である。`𝒮ᵥ`{.Agda} は等号と所属を `Ω♯⁺ ℓ`{.Agda} で解釈し、`sheafTruth V♯`{.Agda} は零化命題の論理の結合子と量化子を供給する。したがって論理式は `V♯`{.Agda} で、`Ω♯⁺ ℓ`{.Agda} に値をとる充足関係をもち、包とその崩壊が尊重しなければならない真はこれである。三つの `open` 宣言が記法を定める。台 `S`{.Agda} を含む `𝒮ᵥ`{.Agda} のフィールド、所属の真理値の基礎型 `x ∈ᵗ y`{.Agda}、そして零化命題の結合子である。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
Environments are vectors, and the base library provides their `map` and `lookup`. Concatenation `_++_`{.Agda}, which comes from the Cubical library, is needed when the constants of a formula are appended to its free variables.
<!--zh-->
环境是向量，其 `map` 与 `lookup` 由基础库提供。拼接 `_++_`{.Agda} 来自 Cubical 库，当公式的常元要接在它的自由变元之后时用到它。
<!--ja-->
環境はベクトルであり、その `map` と `lookup` は基礎ライブラリが提供する。連結 `_++_`{.Agda} は Cubical ライブラリのもので、論理式の定数を自由変数の後ろに付けるときに使う。
<!--/-->

```agda
open import Cubical.Data.Vec using ( _++_ )
```

<!--en-->
Three aliases give the readings of formulas that the chapter needs. `SemV`{.Agda} is the satisfaction of `V♯`{.Agda}, kept only in its module `At`{.Agda}: `At K ι`{.Agda} interprets formulas with constant names from a type `K`{.Agda} by a map `ι : K → S`{.Agda}. `CS.S`{.Agda} is the carrier of the structure `𝒮ʟ`{.Agda} of constructible sets. `Cnt`{.Agda} supplies `erase`{.Agda}, which turns a formula over `CS.S`{.Agda} with no constant occurrence into a formula over the empty alphabet, and `erase-inv`{.Agda}, which shows that relabelling along the empty map returns the original formula.
<!--zh-->
三个别名给出本章需要的公式读法。`SemV`{.Agda} 是 `V♯`{.Agda} 的满足关系，只保留它的模块 `At`{.Agda}：`At K ι`{.Agda} 用映射 `ι : K → S`{.Agda} 解释常元名取自类型 `K`{.Agda} 的公式。`CS.S`{.Agda} 是可构造集合的结构 `𝒮ʟ`{.Agda} 的载体。`Cnt`{.Agda} 提供 `erase`{.Agda} 和 `erase-inv`{.Agda}：前者把 `CS.S`{.Agda} 上没有常元出现的公式变成空字母表上的公式，后者说明沿空映射常元改名会得回原来的公式。
<!--ja-->
三つの別名が、本章で必要な論理式の読み方を与える。`SemV`{.Agda} は `V♯`{.Agda} の充足関係で、そのモジュール `At`{.Agda} だけを残す。`At K ι`{.Agda} は、定数名が型 `K`{.Agda} に属する論理式を、写像 `ι : K → S`{.Agda} で解釈する。`CS.S`{.Agda} は構成可能集合の構造 `𝒮ʟ`{.Agda} の台である。`Cnt`{.Agda} は `erase`{.Agda} と `erase-inv`{.Agda} を供給する。前者は、`CS.S`{.Agda} 上で定数が出現しない論理式を空のアルファベット上の論理式に変え、後者は、空写像に沿って定数を改名すると元の論理式に戻ることを示す。
<!--/-->

```agda
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
module CS = ZFStructure 𝒮ʟ using ( S )
module Cnt = FOL.Manipulation.ConstantOccurrences.ZeroOccurrences CS.S using ( erase; erase-inv )
```

<!--en-->
## Closing a set under least witnesses

A Skolem hull of a structure is obtained by adding witnesses of existential formulas until none is missing. The usual definition chooses a witness for every formula and every tuple of parameters. This book has neither choice nor excluded middle in its metatheory, and the definition has to avoid both. Two facts take their place. First, the carrier is well-ordered, so a satisfiable formula has a least witness and no choice has to pick it. Second, whether a formula is satisfiable is a proposition without a decision, but the specification of its least witness, "the least witness if there is one, and a default element otherwise", is a null proposition with exactly one solution, and a unique solution in a sheaf can be extracted from a sheaf existential.

The module `TermAlgebra`{.Agda} works in this generality, with a structure `𝒮`{.Agda} in place of a stage. Its parameters are the structure; a map `toSet`{.Agda} of its carrier into `V♯`{.Agda}; a strict well-order `wo`{.Agda} of the carrier; a proof `sheafS`{.Agda} that the carrier is a sheaf; a default element `junk`{.Agda}; a type `K`{.Agda} of generators with a map `emb`{.Agda} into the carrier; a small type `J`{.Agda} equivalent to the carrier; and `small₀`{.Agda}, which says that the truth value of every parameter-free formula at every environment has a small copy.
<!--zh-->
## 在最小见证下闭合一个集合

结构的 Skolem 壳是这样得到的：不断为存在公式添加见证，直到不再缺少。通常的定义为每条公式、每组参数各选一个见证。本书的元理论既没有选择公理也没有排中律，所以定义必须绕开这两者。有两件事取而代之。其一，载体上有良序，可满足的公式便有最小见证，无需任何选择来挑出它。其二，公式是否可满足是一个没有判定的命题，但它的最小见证的规格，即「若有则取最小见证，否则取默认元素」，是一个恰有一个解的零化命题，而[层]{.term-ref #sheaf}中的唯一解可以从层化存在量化中取出。

模块 `TermAlgebra`{.Agda} 在这个一般性之下工作，以结构 `𝒮`{.Agda} 代替[层]{.term-ref #stage}。它的参数是：结构本身；把载体送入 `V♯`{.Agda} 的映射 `toSet`{.Agda}；载体上的严格良序 `wo`{.Agda}；载体是[层]{.term-ref #sheaf}的证明 `sheafS`{.Agda}；默认元素 `junk`{.Agda}；生成元的类型 `K`{.Agda} 及其到载体的映射 `emb`{.Agda}；与载体等价的小类型 `J`{.Agda}；以及 `small₀`{.Agda}，它说每个无参公式在每个环境中的真值都有小副本。
<!--ja-->
## 最小の証人による閉包

構造の Skolem 包は、存在論理式の証人を、足りないものがなくなるまで付け加えて得られる。通常の定義は、各論理式と各パラメータの組に証人を一つずつ選ぶ。本書のメタ理論には選択公理も排中律もないので、定義はこの二つを避けなければならない。代わりに二つの事実を使う。第一に、台に整列順序があるので、充足可能な論理式には最小の証人があり、それを選ぶのに選択は要らない。第二に、論理式が充足可能かどうかは判定のない命題だが、その最小の証人の仕様、すなわち「あれば最小の証人、なければ既定の要素」は解がちょうど一つの零化命題であり、[層]{.term-ref #sheaf}の一意な解は層化存在量化から取り出せる。

モジュール `TermAlgebra`{.Agda} はこの一般性で働き、段階の代わりに構造 `𝒮`{.Agda} をとる。引数は、構造そのもの、台から `V♯`{.Agda} への写像 `toSet`{.Agda}、台上の狭義整列順序 `wo`{.Agda}、台が層であることの証明 `sheafS`{.Agda}、既定の要素 `junk`{.Agda}、生成元の型 `K`{.Agda} とその台への写像 `emb`{.Agda}、台と同値な小さな型 `J`{.Agda}、そして `small₀`{.Agda} である。最後のものは、パラメータをもたない各論理式の各環境での真理値が小さな複製をもつことを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TermAlgebra (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ))
                   (toSet : ZFStructure.S 𝒮 → V♯)
                   (wo : SWO♯ (ZFStructure.S 𝒮))
                   (sheafS : isSheaf ℓ (ZFStructure.S 𝒮))
                   (junk : ZFStructure.S 𝒮)
                   {K : Type ℓ} (emb : K → ZFStructure.S 𝒮) {J : Type ℓ} (e : J ≃ ZFStructure.S 𝒮)
                   (small₀ : {n : ℕ} (φ : Formula (⊥* {ℓ}) n) (vs : Vec (ZFStructure.S 𝒮) n) → hasSize ℓ
                     ((let module A = FOL.Semantics.At 𝒮 (sheafTruth (ZFStructure.S 𝒮)) (⊥* {ℓ}) ⊥*-rec in vs A.⊨ φ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside the module, the carrier of `𝒮`{.Agda} is renamed `S𝒮`{.Agda}, so that it is not confused with the carrier `S`{.Agda} of `V♯`{.Agda}, and the satisfaction of `𝒮`{.Agda} is brought in through `sheafTruth S𝒮`{.Agda}. Its module `At0`{.Agda} reads formulas over the empty alphabet `⊥* {ℓ}`{.Agda}: such a formula has no constants, and the interpretation of the constants is the empty map `⊥*-rec`{.Agda}.
<!--zh-->
在模块内部，`𝒮`{.Agda} 的载体改名为 `S𝒮`{.Agda}，以免与 `V♯`{.Agda} 的载体 `S`{.Agda} 混淆，`𝒮`{.Agda} 的满足关系经由 `sheafTruth S𝒮`{.Agda} 引入。其中的模块 `At0`{.Agda} 读取空字母表 `⊥* {ℓ}`{.Agda} 上的公式：这样的公式没有常元，常元的解释是空映射 `⊥*-rec`{.Agda}。
<!--ja-->
モジュールの内部では、`𝒮`{.Agda} の台を `S𝒮`{.Agda} と改名して `V♯`{.Agda} の台 `S`{.Agda} と区別し、`𝒮`{.Agda} の充足関係を `sheafTruth S𝒮`{.Agda} を通して導入する。そのモジュール `At0`{.Agda} は空のアルファベット `⊥* {ℓ}`{.Agda} 上の論理式を読む。このような論理式は定数をもたず、定数の解釈は空写像 `⊥*-rec`{.Agda} である。
<!--/-->

```agda
  open ZFStructure 𝒮 using () renaming ( S to S𝒮 ; isSetS to isSetS𝒮 )
  private module Sem = FOL.Semantics 𝒮 (sheafTruth S𝒮)
  module At0 = Sem.At (⊥* {ℓ}) ⊥*-rec using ( _⊨_ )
```

<!--en-->
**Definition** (`_⊨₀_`{.Agda}) The satisfaction `vs ⊨₀ φ`{.Agda} of a parameter-free formula `φ`{.Agda} with `n` free variables, at an environment `vs`{.Agda} of `n` elements of the carrier, is a truth value in `Ω♯⁺ ℓ`{.Agda}. The formulas that ask for witnesses below are all of this kind, so the hull needs no constants other than its generators.
<!--zh-->
**定义** (`_⊨₀_`{.Agda}) 含 `n` 个自由变元的无参公式 `φ`{.Agda} 在载体中 `n` 个元素的环境 `vs`{.Agda} 处的满足关系 `vs ⊨₀ φ`{.Agda}，是 `Ω♯⁺ ℓ`{.Agda} 中的一个真值。下面要求见证的公式都属于这一类，因此壳除了生成元之外不需要别的常元。
<!--ja-->
**定義** (`_⊨₀_`{.Agda}) 自由変数を `n` 個もつパラメータなしの論理式 `φ`{.Agda} の、台の `n` 個の要素の環境 `vs`{.Agda} での充足関係 `vs ⊨₀ φ`{.Agda} は、`Ω♯⁺ ℓ`{.Agda} の真理値である。以下で証人を求める論理式はすべてこの種類なので、包には生成元以外の定数は要らない。
<!--/-->

```agda
  _⊨₀_ : {n : ℕ} → Vec S𝒮 n → Formula (⊥* {ℓ}) n → Ω♯⁺ ℓ
  _⊨₀_ = At0._⊨_
```

<!--en-->
**Definition** (`Code`{.Agda}) A code is a finite tree that names an element of the hull. It is either `base k`{.Agda}, naming the generator `emb k`{.Agda} for `k : K`{.Agda}, or `wit k ψ cs`{.Agda}, naming a witness. In the second case `ψ`{.Agda} is a parameter-free formula with `suc k`{.Agda} free variables, the first of which is the one to be witnessed, and `cs`{.Agda} is a vector of `k`{.Agda} codes for the parameters. All the data of a code are of size `ℓ`{.Agda}, so `Code`{.Agda} lives in `Type ℓ`{.Agda}, and this is what lets the hull be presented by a small family.
<!--zh-->
**定义** (`Code`{.Agda}) 码是命名壳中一个元素的有限树。它或者是 `base k`{.Agda}，对 `k : K`{.Agda} 命名生成元 `emb k`{.Agda}；或者是 `wit k ψ cs`{.Agda}，命名一个见证。在后一种情形中，`ψ`{.Agda} 是含 `suc k`{.Agda} 个自由变元的无参公式，其中第一个是要求见证的变元，`cs`{.Agda} 是 `k`{.Agda} 个参数码组成的向量。码的所有数据都是 `ℓ`{.Agda} 大小的，所以 `Code`{.Agda} 位于 `Type ℓ`{.Agda}，这使壳可以由一个小族呈现。
<!--ja-->
**定義** (`Code`{.Agda}) 符号は、包の一つの要素を指す有限の木である。それは `base k`{.Agda} で、`k : K`{.Agda} に対して生成元 `emb k`{.Agda} を指すか、`wit k ψ cs`{.Agda} で、一つの証人を指す。後者では、`ψ`{.Agda} は自由変数を `suc k`{.Agda} 個もつパラメータなしの論理式で、その最初が証人を求める変数であり、`cs`{.Agda} は `k`{.Agda} 個のパラメータの符号のベクトルである。符号のデータはすべて大きさ `ℓ`{.Agda} なので、`Code`{.Agda} は `Type ℓ`{.Agda} にあり、そのおかげで包を小さな族で提示できる。
<!--/-->

```agda
  data Code : Type ℓ where
    base : K → Code
    wit  : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec Code k → Code
```

<!--en-->
**Definition** (`Sat`{.Agda}) For a formula `ψ`{.Agda} and parameters `vs`{.Agda}, the proposition `Sat k ψ vs`{.Agda} says that some element `a`{.Agda}, placed before `vs`{.Agda} in the environment, satisfies `ψ`{.Agda}. It is a sheaf existential: a null proposition that asserts the existence of a witness without choosing one and without deciding whether one exists.
<!--zh-->
**定义** (`Sat`{.Agda}) 对公式 `ψ`{.Agda} 与参数 `vs`{.Agda}，命题 `Sat k ψ vs`{.Agda} 说：放在 `vs`{.Agda} 之前的某个元素 `a`{.Agda} 满足 `ψ`{.Agda}。它是层化存在量化，即一个零化命题，断言见证存在，但既不选出见证，也不判定它是否存在。
<!--ja-->
**定義** (`Sat`{.Agda}) 論理式 `ψ`{.Agda} とパラメータ `vs`{.Agda} に対し、命題 `Sat k ψ vs`{.Agda} は、環境で `vs`{.Agda} の前に置いたある要素 `a`{.Agda} が `ψ`{.Agda} を満たすことを述べる。これは層化存在量化であり、証人の存在を主張するが、証人を選ばず、存在するかどうかも判定しない零化命題である。
<!--/-->

```agda
  Sat : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec S𝒮 k → Type (ℓ-suc ℓ)
  Sat k ψ vs = ∥ Σ[ a ∶ S𝒮 ] ⟨ (a ∷ vs) ⊨₀ ψ ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
**Lemma** (`Sat-small`{.Agda}) The proposition `Sat k ψ vs`{.Agda} has a small copy. Satisfaction of the existential formula `∃̇ ψ`{.Agda} at `vs`{.Agda} is by definition this sheaf existential, so the hypothesis `small₀`{.Agda}, applied to `∃̇ ψ`{.Agda}, gives the copy. The copy is what allows the arguments below to go by cases on `Sat k ψ vs`{.Agda}.
<!--zh-->
**引理** (`Sat-small`{.Agda}) 命题 `Sat k ψ vs`{.Agda} 有小副本。存在公式 `∃̇ ψ`{.Agda} 在 `vs`{.Agda} 处的满足关系按定义就是这个层化存在量化，所以把假设 `small₀`{.Agda} 用于 `∃̇ ψ`{.Agda} 就得到副本。有了这个副本，下文的论证才能对 `Sat k ψ vs`{.Agda} 分情形进行。
<!--ja-->
**補題** (`Sat-small`{.Agda}) 命題 `Sat k ψ vs`{.Agda} は小さな複製をもつ。存在論理式 `∃̇ ψ`{.Agda} の `vs`{.Agda} での充足関係は定義によりこの層化存在量化なので、仮定 `small₀`{.Agda} を `∃̇ ψ`{.Agda} に適用すれば複製が得られる。この複製のおかげで、以下の議論は `Sat k ψ vs`{.Agda} についての場合分けで進められる。
<!--/-->

```agda
  Sat-small : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k)
            → hasSize ℓ (∥ Σ[ a ∶ S𝒮 ] ⟨ (a ∷ vs) ⊨₀ ψ ⟩♯ ∥♯ₚ[ ℓ ])
  Sat-small k ψ vs = small₀ (∃̇ ψ) vs
```

<!--en-->
A private block collects the auxiliary definitions. The predicate to be minimized, `Pred k ψ vs`{.Agda}, sends a candidate `a`{.Agda} to the truth value of `ψ`{.Agda} at the environment `a ∷ vs`{.Agda}.
<!--zh-->
一个私有块收集辅助定义。要取最小的谓词 `Pred k ψ vs`{.Agda} 把候选元素 `a`{.Agda} 送到 `ψ`{.Agda} 在环境 `a ∷ vs`{.Agda} 处的真值。
<!--ja-->
プライベートブロックに補助的な定義を集める。最小を取る対象の述語 `Pred k ψ vs`{.Agda} は、候補 `a`{.Agda} を、環境 `a ∷ vs`{.Agda} での `ψ`{.Agda} の真理値に送る。
<!--/-->

```agda
  private
    Pred : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec S𝒮 k → S𝒮 → Ω♯⁺ ℓ
    Pred k ψ vs a = (a ∷ vs) ⊨₀ ψ
```

<!--en-->
**Lemma** (`least`{.Agda}) If `Sat k ψ vs`{.Agda} holds, there is an element that is least for `Pred k ψ vs`{.Agda} in the well-order `wo`{.Agda}. **Proof** `leastExistsˢ`{.Agda} finds a least witness in the sheaf existential with no assumption, because the carrier has the small presentation `e`{.Agda} and the predicate has the small copies `small₀ ψ (a ∷ vs)`{.Agda}. Since the carrier is a set and a sheaf, `extractLeast`{.Agda} then turns the sheaf existential into an element.
<!--zh-->
**引理** (`least`{.Agda}) 若 `Sat k ψ vs`{.Agda} 成立，则存在一个元素，在良序 `wo`{.Agda} 中是 `Pred k ψ vs`{.Agda} 的最小元。**证明** 载体有小呈现 `e`{.Agda}，谓词有小副本 `small₀ ψ (a ∷ vs)`{.Agda}，所以 `leastExistsˢ`{.Agda} 无需任何假设便在层化存在量化中找到最小见证。载体是集合，又是[层]{.term-ref #sheaf}，于是 `extractLeast`{.Agda} 再把这个层化存在量化变成一个元素。
<!--ja-->
**補題** (`least`{.Agda}) `Sat k ψ vs`{.Agda} が成り立つなら、整列順序 `wo`{.Agda} で `Pred k ψ vs`{.Agda} の最小である要素が存在する。**証明** 台は小さな提示 `e`{.Agda} をもち、述語は小さな複製 `small₀ ψ (a ∷ vs)`{.Agda} をもつので、`leastExistsˢ`{.Agda} は仮定なしに層化存在量化の中で最小の証人を見つける。台は集合かつ[層]{.term-ref #sheaf}なので、`extractLeast`{.Agda} がその層化存在量化を要素に変える。
<!--/-->

```agda
    least : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → Sat k ψ vs → Σ[ a ∶ S𝒮 ] IsLeast wo (Pred k ψ vs) a
    least k ψ vs w = extractLeast wo isSetS𝒮 sheafS (Pred k ψ vs)
      (leastExistsˢ wo e (Pred k ψ vs) (λ a → small₀ ψ (a ∷ vs)) w)
```

<!--en-->
**Definition** (`Wants`{.Agda}) The specification of the value of a witness code. An element `y`{.Agda} satisfies `Wants k ψ vs y`{.Agda} when two implications hold: if `Sat k ψ vs`{.Agda}, then `y`{.Agda} is a least witness, and if `Sat k ψ vs`{.Agda} fails, then `y`{.Agda} is `junk`{.Agda}. The two implications do not split into cases on a decision of `Sat k ψ vs`{.Agda}; they state a proposition that makes sense whether or not the decision is available. It is a proposition at level `ℓ-suc ℓ`{.Agda}, as a product of propositions.
<!--zh-->
**定义** (`Wants`{.Agda}) 见证码的取值规格。元素 `y`{.Agda} 满足 `Wants k ψ vs y`{.Agda}，当且仅当两个蕴涵成立：若 `Sat k ψ vs`{.Agda}，则 `y`{.Agda} 是最小见证；若 `Sat k ψ vs`{.Agda} 不成立，则 `y`{.Agda} 就是 `junk`{.Agda}。这两个蕴涵并不依赖对 `Sat k ψ vs`{.Agda} 的判定来分情形；无论有没有判定，它们陈述的都是一个有意义的命题。作为若干命题的积，它是等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
**定義** (`Wants`{.Agda}) 証人の符号の値の仕様である。要素 `y`{.Agda} が `Wants k ψ vs y`{.Agda} を満たすとは、二つの含意が成り立つことである。`Sat k ψ vs`{.Agda} ならば `y`{.Agda} は最小の証人であり、`Sat k ψ vs`{.Agda} が成り立たないならば `y`{.Agda} は `junk`{.Agda} である。この二つの含意は、`Sat k ψ vs`{.Agda} の判定による場合分けではない。判定があってもなくても意味をもつ命題を述べている。これは命題の積として、レベル `ℓ-suc ℓ`{.Agda} の命題である。
<!--/-->

```agda
    Wants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → S𝒮 → hProp (ℓ-suc ℓ)
    Wants k ψ vs y = (((w : Sat k ψ vs) → IsLeast wo (Pred k ψ vs) y) × ((Sat k ψ vs → ⊥₀) → y ≡ junk))
                   , isProp× (isPropΠ λ _ → isPropIsLeast wo (Pred k ψ vs) y) (isPropΠ λ _ → isSetS𝒮 _ _)
```

<!--en-->
**Lemma** (`nullWants`{.Agda}) The specification `Wants k ψ vs y`{.Agda} is a null proposition. **Proof** Let an irrefutable proposition `P`{.Agda} be given, with a function `f`{.Agda} from `P`{.Agda} to `Wants k ψ vs y`{.Agda}. For the first component, given a proof of `Sat k ψ vs`{.Agda}, nullness of leastness (`nullIsLeast`{.Agda}) yields leastness of `y`{.Agda}. The second component is an equation `y ≡ junk`{.Agda} in a sheaf, which holds under every proof of `P`{.Agda}, so `sepSheaf`{.Agda} gives it outright.
<!--zh-->
**引理** (`nullWants`{.Agda}) 规格 `Wants k ψ vs y`{.Agda} 是零化命题。**证明** 给定不可反驳的命题 `P`{.Agda} 以及从 `P`{.Agda} 到 `Wants k ψ vs y`{.Agda} 的函数 `f`{.Agda}。对第一个分量，给定 `Sat k ψ vs`{.Agda} 的证明，由最小性是零化命题 (`nullIsLeast`{.Agda}) 得出 `y`{.Agda} 的最小性。第二个分量是[层]{.term-ref #sheaf}中的等式 `y ≡ junk`{.Agda}，它在 `P`{.Agda} 的每个证明之下都成立，所以 `sepSheaf`{.Agda} 直接给出它。
<!--ja-->
**補題** (`nullWants`{.Agda}) 仕様 `Wants k ψ vs y`{.Agda} は零化命題である。**証明** 反論不能な命題 `P`{.Agda} と、`P`{.Agda} から `Wants k ψ vs y`{.Agda} への関数 `f`{.Agda} が与えられたとする。第一成分については、`Sat k ψ vs`{.Agda} の証明が与えられたとき、最小性が零化命題である (`nullIsLeast`{.Agda}) ことから `y`{.Agda} の最小性が従う。第二成分は[層]{.term-ref #sheaf}の中の等式 `y ≡ junk`{.Agda} で、`P`{.Agda} のどの証明のもとでも成り立つので、`sepSheaf`{.Agda} がそのまま与える。
<!--/-->

```agda
    nullWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (y : S𝒮) → isNull ℓ (Wants k ψ vs y)
    nullWants k ψ vs y P d f =
        (λ w → nullIsLeast wo (Pred k ψ vs) y P d λ p → f p .fst w)
      , (λ n → sepSheaf sheafS P d y junk λ p → f p .snd n)
```

<!--en-->
**Lemma** (`uniqueWants`{.Agda}) At most one element satisfies `Wants k ψ vs`{.Agda}: two elements `y`{.Agda} and `y'`{.Agda} that satisfy it are equal. The goal `y ≡ y'`{.Agda} is a null proposition, since the carrier is a set and a sheaf, so we may go by cases on `Sat k ψ vs`{.Agda} with `byCasesˢ`{.Agda}, using its small copy `Sat-small`{.Agda}.
<!--zh-->
**引理** (`uniqueWants`{.Agda}) 至多有一个元素满足 `Wants k ψ vs`{.Agda}：满足它的两个元素 `y`{.Agda} 与 `y'`{.Agda} 相等。目标 `y ≡ y'`{.Agda} 是零化命题，因为载体是集合，又是[层]{.term-ref #sheaf}；所以可以借 `byCasesˢ`{.Agda} 及 `Sat k ψ vs`{.Agda} 的小副本 `Sat-small`{.Agda}，对 `Sat k ψ vs`{.Agda} 分情形。
<!--ja-->
**補題** (`uniqueWants`{.Agda}) `Wants k ψ vs`{.Agda} を満たす要素は高々一つである。それを満たす二つの要素 `y`{.Agda} と `y'`{.Agda} は等しい。台は集合かつ[層]{.term-ref #sheaf}なので目標 `y ≡ y'`{.Agda} は零化命題であり、`byCasesˢ`{.Agda} と `Sat k ψ vs`{.Agda} の小さな複製 `Sat-small`{.Agda} を使って `Sat k ψ vs`{.Agda} で場合分けできる。
<!--/-->

```agda
    uniqueWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (y y' : S𝒮)
                → ⟨ Wants k ψ vs y ⟩ → ⟨ Wants k ψ vs y' ⟩ → y ≡ y'
    uniqueWants k ψ vs y y' h h' =
```

<!--en-->
**Proof** The case distinction takes the small copy `Sat-small`{.Agda} and the goal `y ≡ y'`{.Agda} with its proof of being a proposition. The proof that the goal is null follows, and it is `sepSheaf`{.Agda}: the carrier is a sheaf.
<!--zh-->
**证明** 分情形需要小副本 `Sat-small`{.Agda}，以及目标 `y ≡ y'`{.Agda} 连同它是命题的证明。随后是目标为零化命题的证明，它就是 `sepSheaf`{.Agda}，因为载体是[层]{.term-ref #sheaf}。
<!--ja-->
**証明** 場合分けに必要なのは、小さな複製 `Sat-small`{.Agda} と、目標 `y ≡ y'`{.Agda} およびそれが命題であることの証明である。続いて目標が零化命題であることの証明が来るが、それは `sepSheaf`{.Agda} である。台が[層]{.term-ref #sheaf}だからである。
<!--/-->

```agda
      byCasesˢ ∥ Σ[ a ∶ S𝒮 ] ⟨ Pred k ψ vs a ⟩♯ ∥♯ₚ[ ℓ ] (Sat-small k ψ vs) ((y ≡ y') , isSetS𝒮 y y')
        (λ P d f → sepSheaf sheafS P d y y' f)
```

<!--en-->
If `Sat k ψ vs`{.Agda} holds, then `y`{.Agda} and `y'`{.Agda} are both least witnesses, and a least witness is unique (`isPropLeastOf`{.Agda}).
<!--zh-->
若 `Sat k ψ vs`{.Agda} 成立，则 `y`{.Agda} 与 `y'`{.Agda} 都是最小见证，而最小见证是唯一的 (`isPropLeastOf`{.Agda})。
<!--ja-->
`Sat k ψ vs`{.Agda} が成り立つなら、`y`{.Agda} と `y'`{.Agda} はどちらも最小の証人であり、最小の証人は一意である (`isPropLeastOf`{.Agda})。
<!--/-->

```agda
        (λ w → cong (λ u → u .fst)
                 (isPropLeastOf wo isSetS𝒮 sheafS (Pred k ψ vs) (y , h .fst w) (y' , h' .fst w)))
```

<!--en-->
If `Sat k ψ vs`{.Agda} fails, then both elements equal `junk`{.Agda}, and so they equal each other.
<!--zh-->
若 `Sat k ψ vs`{.Agda} 不成立，则两个元素都等于 `junk`{.Agda}，因此彼此相等。
<!--ja-->
`Sat k ψ vs`{.Agda} が成り立たないなら、二つの要素はどちらも `junk`{.Agda} に等しく、したがって互いに等しい。
<!--/-->

```agda
        (λ n → h .snd n ∙ sym (h' .snd n))
```

<!--en-->
**Lemma** (`existsWants`{.Agda}) A solution exists, in the sheaf existential. The goal is a sheaf existential, hence null, so we go by cases on `Sat k ψ vs`{.Agda} once more.
<!--zh-->
**引理** (`existsWants`{.Agda}) 解在层化存在量化中存在。目标是层化存在量化，因而是零化命题，所以我们再次对 `Sat k ψ vs`{.Agda} 分情形。
<!--ja-->
**補題** (`existsWants`{.Agda}) 解は層化存在量化の中で存在する。目標は層化存在量化なので零化命題であり、もう一度 `Sat k ψ vs`{.Agda} で場合分けする。
<!--/-->

```agda
    existsWants : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k)
                → ∥ Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩ ∥♯[ ℓ ]
    existsWants k ψ vs =
      byCasesˢ ∥ Σ[ a ∶ S𝒮 ] ⟨ Pred k ψ vs a ⟩♯ ∥♯ₚ[ ℓ ] (Sat-small k ψ vs) ∥ Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
```

<!--en-->
If `Sat k ψ vs`{.Agda} holds, the least witness found by `least`{.Agda} is a solution: it is least, and the second implication holds vacuously, because `Sat k ψ vs`{.Agda} is assumed.
<!--zh-->
若 `Sat k ψ vs`{.Agda} 成立，`least`{.Agda} 找到的最小见证就是一个解：它是最小的，第二个蕴涵因 `Sat k ψ vs`{.Agda} 被假设而空洞地成立。
<!--ja-->
`Sat k ψ vs`{.Agda} が成り立つなら、`least`{.Agda} が見つけた最小の証人が解である。それは最小であり、第二の含意は `Sat k ψ vs`{.Agda} を仮定しているので空虚に成り立つ。
<!--/-->

```agda
        (λ w → ∣ least k ψ vs w .fst
               , ((λ _ → least k ψ vs w .snd) , (λ n → ⊥₀-rec (n w))) ∣♯)
```

<!--en-->
If `Sat k ψ vs`{.Agda} fails, `junk`{.Agda} is a solution: the first implication holds vacuously, and the second is reflexivity.
<!--zh-->
若 `Sat k ψ vs`{.Agda} 不成立，`junk`{.Agda} 就是一个解：第一个蕴涵空洞地成立，第二个蕴涵就是自反性。
<!--ja-->
`Sat k ψ vs`{.Agda} が成り立たないなら、`junk`{.Agda} が解である。第一の含意は空虚に成り立ち、第二の含意は反射律である。
<!--/-->

```agda
        (λ n → ∣ junk , ((λ w → ⊥₀-rec (n w)) , (λ _ → refl)) ∣♯)
```

<!--en-->
**Definition** (`choose`{.Agda}) The theorem `extract`{.Agda} takes a sheaf existential of a unique solution in a sheaf, together with the nullness of the property, and returns the solution. The three ingredients are `existsWants`{.Agda}, `uniqueWants`{.Agda} and `nullWants`{.Agda}. The result `choose k ψ vs`{.Agda} is an element of the carrier with a proof of `Wants`{.Agda}. The definition is `opaque`, so later proofs see only this specification and not the way the element was extracted.
<!--zh-->
**定义** (`choose`{.Agda}) 定理 `extract`{.Agda} 接收[层]{.term-ref #sheaf}中唯一解的层化存在量化以及该性质的零化性，并返回这个解。三份材料是 `existsWants`{.Agda}、`uniqueWants`{.Agda} 与 `nullWants`{.Agda}。结果 `choose k ψ vs`{.Agda} 是载体的一个元素，附有 `Wants`{.Agda} 的证明。该定义是 `opaque` 的，所以后面的证明只能看到这条规格，看不到元素是怎样取出的。
<!--ja-->
**定義** (`choose`{.Agda}) 定理 `extract`{.Agda} は、[層]{.term-ref #sheaf}の一意な解の層化存在量化と、その性質の零化性を受け取り、解を返す。三つの材料は `existsWants`{.Agda}、`uniqueWants`{.Agda}、`nullWants`{.Agda} である。結果 `choose k ψ vs`{.Agda} は台の要素で、`Wants`{.Agda} の証明が付く。定義は `opaque` なので、以後の証明にはこの仕様だけが見え、要素がどう取り出されたかは見えない。
<!--/-->

```agda
  opaque
    choose : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → Σ[ y ∶ S𝒮 ] ⟨ Wants k ψ vs y ⟩
    choose k ψ vs = extract sheafS (Wants k ψ vs) (nullWants k ψ vs) (uniqueWants k ψ vs) (existsWants k ψ vs)
```

<!--en-->
**Construction** (`search`{.Agda} `search-least`{.Agda})

- `search`{.Agda} The least witness of a satisfiable formula, which is the element found by `least`{.Agda}.
- `search-least`{.Agda} The statement that this element is least.

Both are `opaque` too, and make the least witness available outside the private block.
<!--zh-->
**构造** (`search`{.Agda} `search-least`{.Agda})

- `search`{.Agda} 可满足公式的最小见证，即 `least`{.Agda} 找到的元素。
- `search-least`{.Agda} 这个元素是最小的。

二者也是 `opaque` 的，它们让最小见证在私有块之外可用。
<!--ja-->
**構成** (`search`{.Agda} `search-least`{.Agda})

- `search`{.Agda} 充足可能な論理式の最小の証人。`least`{.Agda} が見つけた要素である。
- `search-least`{.Agda} この要素が最小であるという主張。

どちらも `opaque` であり、最小の証人をプライベートブロックの外で使えるようにする。
<!--/-->

```agda
    search : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) → Sat k ψ vs → S𝒮
    search k ψ vs w = least k ψ vs w .fst

    search-least : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec S𝒮 k) (w : Sat k ψ vs)
                 → IsLeast wo (Pred k ψ vs) (search k ψ vs w)
    search-least k ψ vs w = least k ψ vs w .snd
```

<!--en-->
**Construction** (`vals`{.Agda} `val`{.Agda}) The codes are evaluated by recursion on their tree structure. The two functions are mutually recursive, because a witness code carries a vector of codes.

- `vals`{.Agda} A vector of codes is evaluated componentwise.
- `val`{.Agda} The value of `base m`{.Agda} is the generator `emb m`{.Agda}. The value of `wit k ψ cs`{.Agda} is the element of `choose k ψ (vals cs)`{.Agda}, that is, the element that the specification `Wants`{.Agda} determines at the values of the parameter codes.
<!--zh-->
**构造** (`vals`{.Agda} `val`{.Agda}) 码沿其树结构递归求值。由于见证码带有一个码的向量，这两个函数是互递归的。

- `vals`{.Agda} 逐分量地对码的向量求值。
- `val`{.Agda} `base m`{.Agda} 的值是生成元 `emb m`{.Agda}。`wit k ψ cs`{.Agda} 的值是 `choose k ψ (vals cs)`{.Agda} 中的元素，也就是规格 `Wants`{.Agda} 在参数码的值处所确定的元素。
<!--ja-->
**構成** (`vals`{.Agda} `val`{.Agda}) 符号は木構造に沿った再帰で評価される。証人の符号が符号のベクトルを含むので、二つの関数は相互再帰になる。

- `vals`{.Agda} 符号のベクトルを成分ごとに評価する。
- `val`{.Agda} `base m`{.Agda} の値は生成元 `emb m`{.Agda} である。`wit k ψ cs`{.Agda} の値は `choose k ψ (vals cs)`{.Agda} の要素、すなわち仕様 `Wants`{.Agda} がパラメータの符号の値で定める要素である。
<!--/-->

```agda
  mutual
    vals : {m : ℕ} → Vec Code m → Vec S𝒮 m
    vals [] = []
    vals (c ∷ cs') = val c ∷ vals cs'
```

<!--en-->
The evaluation of a single code follows the two constructors.
<!--zh-->
单个码的求值依两个构造子分情形。
<!--ja-->
一つの符号の評価は、二つの構成子に従う。
<!--/-->

```agda
    val : Code → S𝒮
    val (base m) = emb m
    val (wit k ψ cs) = choose k ψ (vals cs) .fst
```

<!--en-->
**Lemma** (`val-wit`{.Agda}) If the formula of a witness code is satisfiable at the values of its parameters, the code has the value `search`{.Agda}. **Proof** The first component of `Wants`{.Agda} says that the value of the code is a least witness, and `search-least`{.Agda} says that `search`{.Agda} is one too. Least witnesses are unique (`isPropLeastOf`{.Agda}), so the two agree.
<!--zh-->
**引理** (`val-wit`{.Agda}) 若见证码的公式在其参数的值处可满足，则该码的值是 `search`{.Agda}。**证明** `Wants`{.Agda} 的第一个分量说该码的值是最小见证，`search-least`{.Agda} 说 `search`{.Agda} 也是；最小见证唯一 (`isPropLeastOf`{.Agda})，所以二者相等。
<!--ja-->
**補題** (`val-wit`{.Agda}) 証人の符号の論理式がそのパラメータの値で充足可能なら、その符号の値は `search`{.Agda} である。**証明** `Wants`{.Agda} の第一成分は、符号の値が最小の証人であることを述べ、`search-least`{.Agda} は `search`{.Agda} もそうであることを述べる。最小の証人は一意 (`isPropLeastOf`{.Agda}) なので、二つは一致する。
<!--/-->

```agda
  val-wit : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k)
          → (w : Sat k ψ (vals cs)) → val (wit k ψ cs) ≡ search k ψ (vals cs) w
  val-wit k ψ cs w = cong (λ u → u .fst)
    (isPropLeastOf wo isSetS𝒮 sheafS (Pred k ψ (vals cs))
      (_ , choose k ψ (vals cs) .snd .fst w) (_ , search-least k ψ (vals cs) w))
```

<!--en-->
**Lemma** (`val-unsat`{.Agda}) If the formula of a witness code is not satisfiable at the values of its parameters, the code has the value `junk`{.Agda}. **Proof** This is the second component of `Wants`{.Agda}.
<!--zh-->
**引理** (`val-unsat`{.Agda}) 若见证码的公式在其参数的值处不可满足，则该码的值是 `junk`{.Agda}。**证明** 这正是 `Wants`{.Agda} 的第二个分量。
<!--ja-->
**補題** (`val-unsat`{.Agda}) 証人の符号の論理式がそのパラメータの値で充足可能でないなら、その符号の値は `junk`{.Agda} である。**証明** これは `Wants`{.Agda} の第二成分そのものである。
<!--/-->

```agda
  val-unsat : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k)
            → (Sat k ψ (vals cs) → ⊥₀) → val (wit k ψ cs) ≡ junk
  val-unsat k ψ cs n = choose k ψ (vals cs) .snd .snd n
```

<!--en-->
**Lemma** (`vals≡map`{.Agda}) Evaluating a vector of codes is the same as mapping `val`{.Agda} over it. **Proof** By induction on the vector. Later statements pass between the recursive form and the mapped form of an environment through this lemma.
<!--zh-->
**引理** (`vals≡map`{.Agda}) 对码的向量求值，等于在其上映射 `val`{.Agda}。**证明** 对向量归纳。后面的陈述借这条引理在环境的递归形式与映射形式之间转换。
<!--ja-->
**補題** (`vals≡map`{.Agda}) 符号のベクトルの評価は、それに `val`{.Agda} を写すことに等しい。**証明** ベクトルについての帰納法による。後の主張は、この補題を通じて、環境の再帰的な形と写像による形を行き来する。
<!--/-->

```agda
  vals≡map : {m : ℕ} (cs : Vec Code m) → vals cs ≡ map val cs
  vals≡map [] = refl
  vals≡map (c ∷ cs') = cong₂ _∷_ refl (vals≡map cs')
```

<!--en-->
**Definition** (`Hull`{.Agda}) The hull is the set that `V♯`{.Agda} presents by the family of the values of the codes: the index type is `Code`{.Agda}, and the index `c`{.Agda} names the set `toSet (val c)`{.Agda}. Different codes may have the same value, which a presentation allows. An element belongs to the hull exactly when, in the sheaf existential, it is the value of some code.
<!--zh-->
**定义** (`Hull`{.Agda}) 壳是 `V♯`{.Agda} 用码的取值族所呈现的集合：索引类型是 `Code`{.Agda}，索引 `c`{.Agda} 命名集合 `toSet (val c)`{.Agda}。不同的码可以有相同的值，呈现允许这一点。一个元素属于壳，当且仅当它在层化存在量化的意义下是某个码的值。
<!--ja-->
**定義** (`Hull`{.Agda}) 包は、`V♯`{.Agda} が符号の値の族で提示する集合である。添字の型は `Code`{.Agda} で、添字 `c`{.Agda} は集合 `toSet (val c)`{.Agda} を指す。異なる符号が同じ値をもってもよく、提示はそれを許す。要素が包に属するのは、層化存在量化の意味でそれがある符号の値であるとき、かつそのときに限る。
<!--/-->

```agda
  Hull : V♯
  Hull = sett Code (λ c → toSet (val c))
```

<!--en-->
**Lemma** (`inHull`{.Agda}) The value of every code belongs to the hull, witnessed by that code.
<!--zh-->
**引理** (`inHull`{.Agda}) 每个码的值都属于壳，由这个码自身作见证。
<!--ja-->
**補題** (`inHull`{.Agda}) どの符号の値も包に属し、その符号自身が証人となる。
<!--/-->

```agda
  inHull : (c : Code) → toSet (val c) ∈ᵗ Hull
  inHull c = ∣ c , refl ∣♯
```

<!--en-->
**Theorem** (`closed`{.Agda}) The hull is closed under least witnesses: if a formula `ψ`{.Agda} is satisfiable at the values of its parameter codes `cs`{.Agda}, then, in the sheaf existential, some element of the carrier that lies in the hull satisfies `ψ`{.Agda} there. **Proof** The element is the value of the witness code `wit k ψ cs`{.Agda}. It lies in the hull by `inHull`{.Agda}, and the first implication of `Wants`{.Agda}, applied to the satisfiability hypothesis, gives its satisfaction of `ψ`{.Agda}.
<!--zh-->
**定理** (`closed`{.Agda}) 壳对最小见证封闭：若公式 `ψ`{.Agda} 在其参数码 `cs`{.Agda} 的值处可满足，则在层化存在量化中，载体里有某个属于壳的元素在该处满足 `ψ`{.Agda}。**证明** 这个元素是见证码 `wit k ψ cs`{.Agda} 的值。由 `inHull`{.Agda}，它属于壳；把 `Wants`{.Agda} 的第一个蕴涵用于可满足性假设，就得到它满足 `ψ`{.Agda}。
<!--ja-->
**定理** (`closed`{.Agda}) 包は最小の証人について閉じている。論理式 `ψ`{.Agda} がパラメータの符号 `cs`{.Agda} の値で充足可能なら、層化存在量化の中で、台の要素で包に属するものが、そこで `ψ`{.Agda} を満たす。**証明** その要素は証人の符号 `wit k ψ cs`{.Agda} の値である。`inHull`{.Agda} によりそれは包に属し、`Wants`{.Agda} の第一の含意を充足可能性の仮定に適用すると、それが `ψ`{.Agda} を満たすことが得られる。
<!--/-->

```agda
  closed : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k) → Sat k ψ (vals cs)
         → ∥ Σ[ a ∶ S𝒮 ] ((toSet a ∈ᵗ Hull) × ⟨ (a ∷ vals cs) ⊨₀ ψ ⟩♯) ∥♯[ ℓ ]
  closed k ψ cs w = ∣ val (wit k ψ cs) , (inHull (wit k ψ cs) , choose k ψ (vals cs) .snd .fst w .fst) ∣♯
```

</div>
</details>


<!--en-->
## Transferring satisfaction along a map

Two arguments below need the same principle, that a map between carriers preserves satisfaction. The inclusion of the hull into a stage is such a map, and the elementarity of the hull says that it preserves satisfaction. The Mostowski collapse is another, and the invariance of satisfaction under the collapse is the same statement. The setting is also the same. A class `MA`{.Agda} of sets and a set `B`{.Agda} give two structures, the restrictions of `V♯`{.Agda} to `MA`{.Agda} and to the members of `B`{.Agda}, with carriers `SA`{.Agda} and `SB`{.Agda}. A map `g : SA → SB`{.Agda} should satisfy `(δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)`{.Agda} for every formula `φ`{.Agda} and environment `δ`{.Agda}.

The module `SatTransfer`{.Agda} proves this once, from the agreement of the atomic formulas and one witness principle. The connectives are computed pointwise in `Ω♯⁺ ℓ`{.Agda}, so they cause no work. The quantifiers do: a target formula `∃̇ φ`{.Agda} needs a witness inside the image of `g`{.Agda}, and a target formula `∀̇ φ`{.Agda} ranges over elements that need not be images. The witness principle supplies the first, and the second reduces to it by double-negation elimination, which is available because satisfaction in the target has small copies.
<!--zh-->
## 沿映射传递满足关系

下面有两处论证需要同一条原理：载体之间的映射保持满足关系。壳到层的包含是这样的映射，壳的初等性说的就是它保持满足关系。Mostowski 塌缩是另一个，满足关系在塌缩下的不变性是同一个陈述。设定也相同。一个集合的类 `MA`{.Agda} 与一个集合 `B`{.Agda} 给出两个结构，即 `V♯`{.Agda} 限制到 `MA`{.Agda} 与限制到 `B`{.Agda} 的成员上，它们的载体是 `SA`{.Agda} 与 `SB`{.Agda}。映射 `g : SA → SB`{.Agda} 应当对每条公式 `φ`{.Agda} 与每个环境 `δ`{.Agda} 满足 `(δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)`{.Agda}。

模块 `SatTransfer`{.Agda} 一次性地证明这一点，只用原子公式的一致性和一条见证原理。联结词在 `Ω♯⁺ ℓ`{.Agda} 中逐点计算，不费力气。量词则不然：目标中的公式 `∃̇ φ`{.Agda} 需要一个落在 `g`{.Agda} 的像之内的见证，而目标中的公式 `∀̇ φ`{.Agda} 的取值范围包含不一定是像的元素。前者由见证原理提供，后者借双重否定消去归结到前者；这里可以消去双重否定，因为目标中的满足关系有小副本。
<!--ja-->
## 写像に沿った充足関係の移送

以下の二つの議論は、台の間の写像が充足関係を保つという同じ原理を必要とする。包の段階への包含はそのような写像であり、包が初等的であるとは、これが充足関係を保つということである。Mostowski 崩壊も別の例で、崩壊のもとでの充足関係の不変性は同じ主張である。設定も同じである。集合のクラス `MA`{.Agda} と集合 `B`{.Agda} から、`V♯`{.Agda} を `MA`{.Agda} に制限した構造と `B`{.Agda} の要素に制限した構造の二つが得られ、その台が `SA`{.Agda} と `SB`{.Agda} である。写像 `g : SA → SB`{.Agda} は、すべての論理式 `φ`{.Agda} と環境 `δ`{.Agda} について `(δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)`{.Agda} を満たすことが望まれる。

モジュール `SatTransfer`{.Agda} は、原子論理式の一致と一つの証人の原理から、これを一度に証明する。結合子は `Ω♯⁺ ℓ`{.Agda} で各点ごとに計算されるので、手間がかからない。手間がかかるのは量化子である。目標の論理式 `∃̇ φ`{.Agda} には `g`{.Agda} の像の中にある証人が要り、目標の論理式 `∀̇ φ`{.Agda} は像とは限らない要素にわたる。前者は証人の原理が与え、後者は二重否定除去によって前者に帰着する。二重否定を除去できるのは、目標での充足関係が小さな複製をもつからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatTransfer (MA : S → hProp (ℓ-suc ℓ)) (B : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`MB`{.Agda} `SA`{.Agda})

- `MB`{.Agda} The class of members of `B`{.Agda}, with values in the propositions of level `ℓ-suc ℓ`{.Agda}.
- `SA`{.Agda} The carrier of the source: the elements of `V♯`{.Agda} that satisfy `MA`{.Agda}, each with its proof.
<!--zh-->
**构造** (`MB`{.Agda} `SA`{.Agda})

- `MB`{.Agda} `B`{.Agda} 的成员所成的类，取值于等级 `ℓ-suc ℓ`{.Agda} 的命题。
- `SA`{.Agda} 源的载体：`V♯`{.Agda} 中满足 `MA`{.Agda} 的元素，每个都附有证明。
<!--ja-->
**構成** (`MB`{.Agda} `SA`{.Agda})

- `MB`{.Agda} `B`{.Agda} の要素のなすクラス。値はレベル `ℓ-suc ℓ`{.Agda} の命題である。
- `SA`{.Agda} 源の台。`MA`{.Agda} を満たす `V♯`{.Agda} の要素に、それぞれ証明を添えたもの。
<!--/-->

```agda
  MB : S → hProp (ℓ-suc ℓ)
  MB x = (x ∈ B) .fst

  SA : Type (ℓ-suc ℓ)
  SA = Σ[ x ∶ S ] ⟨ MA x ⟩
```

<!--en-->
**Definition** (`SB`{.Agda}) The carrier of the target is the type of the members of `B`{.Agda} with their membership proofs.
<!--zh-->
**定义** (`SB`{.Agda}) 目标的载体是 `B`{.Agda} 的成员连同其成员关系证明所成的类型。
<!--ja-->
**定義** (`SB`{.Agda}) 目標の台は、`B`{.Agda} の要素にその所属の証明を添えた型である。
<!--/-->

```agda
  SB : Type (ℓ-suc ℓ)
  SB = Σ[ x ∶ S ] ⟨ MB x ⟩
```

<!--en-->
The restricted structures `𝒮ᵥ ↾ MA`{.Agda} and `𝒮ᵥ ↾ MB`{.Agda} read the membership and equality of `V♯`{.Agda} at the first components of their carrier elements. Their satisfaction relations are brought in through `sheafTruth`{.Agda}, again only as modules `At`{.Agda}.
<!--zh-->
限制结构 `𝒮ᵥ ↾ MA`{.Agda} 与 `𝒮ᵥ ↾ MB`{.Agda} 在载体元素的第一分量上读取 `V♯`{.Agda} 的成员关系与相等。它们的满足关系经由 `sheafTruth`{.Agda} 引入，同样只保留模块 `At`{.Agda}。
<!--ja-->
制限された構造 `𝒮ᵥ ↾ MA`{.Agda} と `𝒮ᵥ ↾ MB`{.Agda} は、台の要素の第一成分で `V♯`{.Agda} の所属と等号を読む。それらの充足関係は `sheafTruth`{.Agda} を通して導入され、ここでもモジュール `At`{.Agda} だけを残す。
<!--/-->

```agda
  module SemA = FOL.Semantics (𝒮ᵥ ↾ MA) (sheafTruth SA) using ( module At )
  module SemB = FOL.Semantics (𝒮ᵥ ↾ MB) (sheafTruth SB) using ( module At )
```

<!--en-->
The modules `At`{.Agda} are opened at the carriers themselves with the identity map as the interpretation of constants, so each element of a carrier serves as its own constant name. Satisfaction and term evaluation of the source are written `_⊨ᴬ_`{.Agda} and `⟦_⟧ᴬ`{.Agda}, and those of the target `_⊨ᴮ_`{.Agda} and `⟦_⟧ᴮ`{.Agda}.
<!--zh-->
模块 `At`{.Agda} 在载体本身上打开，以恒等映射作为常元的解释，所以载体的每个元素都充当它自己的常元名。源的满足关系与词项求值记作 `_⊨ᴬ_`{.Agda} 与 `⟦_⟧ᴬ`{.Agda}，目标的记作 `_⊨ᴮ_`{.Agda} 与 `⟦_⟧ᴮ`{.Agda}。
<!--ja-->
モジュール `At`{.Agda} は台そのものの上で、定数の解釈を恒等写像として開く。したがって台の各要素が、それ自身の定数名になる。源の充足関係と項の評価は `_⊨ᴬ_`{.Agda} と `⟦_⟧ᴬ`{.Agda}、目標のそれは `_⊨ᴮ_`{.Agda} と `⟦_⟧ᴮ`{.Agda} と書く。
<!--/-->

```agda
  open SemA.At SA id using () renaming ( _⊨_ to _⊨ᴬ_ ; ⟦_⟧ to ⟦_⟧ᴬ )
  open SemB.At SB id renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )
```

<!--en-->
**Definition** (`Agree`{.Agda}) A map `g`{.Agda} agrees with satisfaction when, for every formula `φ`{.Agda} over the constants of the source and every environment `δ`{.Agda} of the source, the truth value of `φ`{.Agda} at `δ`{.Agda} equals the truth value of the relabelled formula `mapFo g φ`{.Agda} at the mapped environment `map g δ`{.Agda}. The equality is an equality in `Ω♯⁺ ℓ`{.Agda}. Truth values whose underlying types are logically equivalent are equal (`Ω♯⁺≡`{.Agda}), so the equality is proved from two implications.
<!--zh-->
**定义** (`Agree`{.Agda}) 映射 `g`{.Agda} 与满足关系一致，当且仅当对源的常元上的每条公式 `φ`{.Agda} 和源的每个环境 `δ`{.Agda}，`φ`{.Agda} 在 `δ`{.Agda} 处的真值等于常元改名后的公式 `mapFo g φ`{.Agda} 在映射后的环境 `map g δ`{.Agda} 处的真值。这个等式是 `Ω♯⁺ ℓ`{.Agda} 中的等式。底层类型逻辑等价的真值相等 (`Ω♯⁺≡`{.Agda})，所以该等式由两个蕴涵证明。
<!--ja-->
**定義** (`Agree`{.Agda}) 写像 `g`{.Agda} が充足関係と一致するとは、源の定数の上の任意の論理式 `φ`{.Agda} と源の任意の環境 `δ`{.Agda} について、`φ`{.Agda} の `δ`{.Agda} での真理値が、定数を改名した論理式 `mapFo g φ`{.Agda} の写した環境 `map g δ`{.Agda} での真理値に等しいことである。この等式は `Ω♯⁺ ℓ`{.Agda} での等式である。基礎型が論理的に同値な真理値は等しい (`Ω♯⁺≡`{.Agda}) ので、この等式は二つの含意から証明される。
<!--/-->

```agda
  Agree : (SA → SB) → Type (ℓ-suc (ℓ-suc ℓ))
  Agree g = (n : ℕ) (φ : Formula SA n) (δ : Vec SA n) → (δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)
```

<!--en-->
**Definition** (`Witness`{.Agda}) The witness principle for `g`{.Agda} is the form of the Tarski–Vaught test for a map. Whenever the target satisfies the relabelled existential formula `∃̇ φ`{.Agda} at `map g δ`{.Agda}, then, in the sheaf existential, some element `q`{.Agda} of the source is such that `g q`{.Agda} satisfies the matrix `φ`{.Agda}. The witness has to come from the source, but the principle does not say that it is the preimage of any witness already given in the target.
<!--zh-->
**定义** (`Witness`{.Agda}) `g`{.Agda} 的见证原理是[塔斯基-沃特判别准则]{.term-ref #tarski-vaught-test}在映射上的形式。只要目标在 `map g δ`{.Agda} 处满足常元改名后的存在公式 `∃̇ φ`{.Agda}，那么在层化存在量化中，源里就有某个元素 `q`{.Agda}，使 `g q`{.Agda} 满足矩阵 `φ`{.Agda}。见证必须来自源，但这条原理并不说它是目标中已给出的某个见证的原像。
<!--ja-->
**定義** (`Witness`{.Agda}) `g`{.Agda} の証人の原理は、写像についての[タルスキ-ヴォート判定法]{.term-ref #tarski-vaught-test}の形である。目標が `map g δ`{.Agda} で、定数を改名した存在論理式 `∃̇ φ`{.Agda} を満たすなら、層化存在量化の中で、源のある要素 `q`{.Agda} について、`g q`{.Agda} が母式 `φ`{.Agda} を満たす。証人は源から来なければならないが、この原理は、それが目標ですでに与えられた証人の原像であるとは述べない。
<!--/-->

```agda
  Witness : (SA → SB) → Type (ℓ-suc ℓ)
  Witness g = (n : ℕ) (φ : Formula SA (suc n)) (δ : Vec SA n)
            → ⟨ map g δ ⊨ᴮ mapFo g (∃̇ φ) ⟩♯
            → ∥ Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
The module `Along`{.Agda} fixes a map `g`{.Agda} and the three hypotheses, and proves `Agree g`{.Agda}. The hypotheses `at∈`{.Agda} and `at≐`{.Agda} say that membership atoms and equality atoms agree for arbitrary terms, and `wit`{.Agda} is the witness principle.
<!--zh-->
模块 `Along`{.Agda} 固定一个映射 `g`{.Agda} 与三条假设，并证明 `Agree g`{.Agda}。假设 `at∈`{.Agda} 与 `at≐`{.Agda} 说成员关系原子与相等原子对任意词项都一致，`wit`{.Agda} 是见证原理。
<!--ja-->
モジュール `Along`{.Agda} は写像 `g`{.Agda} と三つの仮定を固定し、`Agree g`{.Agda} を証明する。仮定 `at∈`{.Agda} と `at≐`{.Agda} は、所属の原子と等号の原子が任意の項について一致することを述べ、`wit`{.Agda} は証人の原理である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Along (g : SA → SB)
    (at∈ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n) → (δ ⊨ᴬ (t ∈̇ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ∈̇ u)))
    (at≐ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n) → (δ ⊨ᴬ (t ≐ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ≐ u)))
    (wit : Witness g) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`stableB`{.Agda}) Double negation can be removed from satisfaction in the target. The truth value is a null proposition, and by `DefOf.sat-small`{.Agda} it has a small copy, so `null→stableˢ`{.Agda} applies. The induction below uses no other form of classical reasoning.
<!--zh-->
**引理** (`stableB`{.Agda}) 目标中的满足关系可以消去双重否定。这个真值是零化命题，由 `DefOf.sat-small`{.Agda} 它有小副本，所以 `null→stableˢ`{.Agda} 适用。下面的归纳不使用其他形式的经典推理。
<!--ja-->
**補題** (`stableB`{.Agda}) 目標での充足関係からは二重否定を除去できる。真理値は零化命題であり、`DefOf.sat-small`{.Agda} によって小さな複製をもつので、`null→stableˢ`{.Agda} が使える。以下の帰納法は、これ以外の古典的推論を使わない。
<!--/-->

```agda
    private
      stableB : {n : ℕ} (φ : Formula SB n) (γ : Vec SB n) → ⟨ ¬ ¬ ((γ ⊨ᴮ φ) .fst) ⟩ → ⟨ γ ⊨ᴮ φ ⟩♯
      stableB φ γ = null→stableˢ ((γ ⊨ᴮ φ) .fst) (DefOf.sat-small B id φ γ) ((γ ⊨ᴮ φ) .snd)
```

<!--en-->
The membership relations of the two restricted structures, as truth values in `Ω♯⁺ ℓ`{.Agda}, are named `_∈ᴬ_`{.Agda} and `_∈ᴮ_`{.Agda}, so that the lemmas on bounded quantifiers can mention them.
<!--zh-->
两个限制结构的成员关系作为 `Ω♯⁺ ℓ`{.Agda} 中的真值，分别命名为 `_∈ᴬ_`{.Agda} 与 `_∈ᴮ_`{.Agda}，以便关于有界量词的引理可以提到它们。
<!--ja-->
二つの制限された構造の所属関係を、`Ω♯⁺ ℓ`{.Agda} の真理値として `_∈ᴬ_`{.Agda} と `_∈ᴮ_`{.Agda} と名付ける。有界量化子についての補題がそれらに言及できるようにするためである。
<!--/-->

```agda
      _∈ᴬ_ : SA → SA → Ω♯⁺ ℓ
      _∈ᴬ_ = let module ZA = ZFStructure (𝒮ᵥ ↾ MA) in ZA._∈ˢ_

      _∈ᴮ_ : SB → SB → Ω♯⁺ ℓ
      _∈ᴮ_ = let module ZB = ZFStructure (𝒮ᵥ ↾ MB) in ZB._∈ˢ_
```

<!--en-->
**Definition** (`wk`{.Agda}) A bounded quantifier binds a new variable at the head of the environment. The bound term `t`{.Agda} must then be read in the extended context, and the weakening `wk`{.Agda} does this: it renames every variable of a term of arity `n`{.Agda} by `suc`{.Agda} and leaves the constants alone.
<!--zh-->
**定义** (`wk`{.Agda}) 有界量词在环境的头部约束一个新变元，于是约束词项 `t`{.Agda} 必须在扩张后的语境中读取，弱化 `wk`{.Agda} 完成这件事：它把元数为 `n`{.Agda} 的词项的每个变元用 `suc`{.Agda} 改名，常元保持不变。
<!--ja-->
**定義** (`wk`{.Agda}) 有界量化子は環境の先頭に新しい変数を束縛する。そこで束縛項 `t`{.Agda} は拡張した文脈で読まれなければならず、それを行うのが弱化 `wk`{.Agda} である。アリティ `n`{.Agda} の項のすべての変数を `suc`{.Agda} で改名し、定数はそのままにする。
<!--/-->

```agda
      wk : {n : ℕ} → Term SA n → Term SA (suc n)
      wk (con c) = con c
      wk (var i) = var (suc i)
```

<!--en-->
**Lemma** (`wkA`{.Agda}) In the source, the formula `var zero ∈̇ wk t`{.Agda} at the environment `x ∷ δ`{.Agda} has the same truth value as `x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda}. **Proof** Weakening only shifts variables, so both sides agree by `refl`{.Agda} on each of the two kinds of term.
<!--zh-->
**引理** (`wkA`{.Agda}) 在源中，公式 `var zero ∈̇ wk t`{.Agda} 在环境 `x ∷ δ`{.Agda} 处的真值与 `x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda} 相同。**证明** 弱化只移动变元，所以两边对两类词项都由 `refl`{.Agda} 相等。
<!--ja-->
**補題** (`wkA`{.Agda}) 源において、論理式 `var zero ∈̇ wk t`{.Agda} の環境 `x ∷ δ`{.Agda} での真理値は、`x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda} のそれに等しい。**証明** 弱化は変数をずらすだけなので、二種類の項のどちらでも両辺は `refl`{.Agda} で一致する。
<!--/-->

```agda
      wkA : {n : ℕ} (t : Term SA n) (δ : Vec SA n) (x : SA)
          → ((x ∷ δ) ⊨ᴬ (var zero ∈̇ wk t)) ≡ (x ∈ᴬ ⟦ t ⟧ᴬ δ)
      wkA (con c) δ x = refl
      wkA (var i) δ x = refl
```

<!--en-->
**Lemma** (`wkB`{.Agda}) The same holds in the target for the relabelled formula: at the environment `y ∷ γ`{.Agda}, the formula `mapFo g (var zero ∈̇ wk t)`{.Agda} has the same truth value as `y ∈ᴮ ⟦ mapTm g t ⟧ᴮ γ`{.Agda}.
<!--zh-->
**引理** (`wkB`{.Agda}) 在目标中，常元改名后的公式同样成立：在环境 `y ∷ γ`{.Agda} 处，公式 `mapFo g (var zero ∈̇ wk t)`{.Agda} 的真值与 `y ∈ᴮ ⟦ mapTm g t ⟧ᴮ γ`{.Agda} 相同。
<!--ja-->
**補題** (`wkB`{.Agda}) 目標でも、定数を改名した論理式について同じことが成り立つ。環境 `y ∷ γ`{.Agda} での論理式 `mapFo g (var zero ∈̇ wk t)`{.Agda} の真理値は、`y ∈ᴮ ⟦ mapTm g t ⟧ᴮ γ`{.Agda} のそれに等しい。
<!--/-->

```agda
      wkB : {n : ℕ} (t : Term SA n) (γ : Vec SB n) (y : SB)
          → ((y ∷ γ) ⊨ᴮ mapFo g (var zero ∈̇ wk t)) ≡ (y ∈ᴮ ⟦ mapTm g t ⟧ᴮ γ)
      wkB (con c) γ y = refl
      wkB (var i) γ y = refl
```

<!--en-->
**Lemma** (`memAg`{.Agda}) Membership against a term transfers across `g`{.Agda}: `x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda} equals `g x ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ)`{.Agda}. **Proof** The chain starts with `wkA`{.Agda} read backwards, continues with the atomic hypothesis `at∈`{.Agda} at the extended environment `x ∷ δ`{.Agda}, and ends with `wkB`{.Agda}.
<!--zh-->
**引理** (`memAg`{.Agda}) 对词项的成员关系跨过 `g`{.Agda} 传递：`x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda} 等于 `g x ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ)`{.Agda}。**证明** 链条从反向使用 `wkA`{.Agda} 开始，接着在扩张的环境 `x ∷ δ`{.Agda} 处使用原子假设 `at∈`{.Agda}，最后用 `wkB`{.Agda} 结束。
<!--ja-->
**補題** (`memAg`{.Agda}) 項に対する所属は `g`{.Agda} を越えて移る。`x ∈ᴬ ⟦ t ⟧ᴬ δ`{.Agda} は `g x ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ)`{.Agda} に等しい。**証明** 連鎖は `wkA`{.Agda} を逆向きに使うことから始まり、拡張した環境 `x ∷ δ`{.Agda} で原子の仮定 `at∈`{.Agda} を使い、`wkB`{.Agda} で終わる。
<!--/-->

```agda
      memAg : {n : ℕ} (t : Term SA n) (δ : Vec SA n) (x : SA)
            → (x ∈ᴬ ⟦ t ⟧ᴬ δ) ≡ (g x ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ))
      memAg {n} t δ x = sym (wkA t δ x) ∙ at∈ (suc n) (var zero) (wk t) (x ∷ δ) ∙ wkB t (map g δ) (g x)
```

<!--en-->
**Lemma** (`go`{.Agda}) For every formula `φ`{.Agda} and environment `δ`{.Agda}, the two truth values are equal. **Proof** By induction on `φ`{.Agda}, with one clause for each of the ten ways to build a formula. The two atomic clauses are exactly the hypotheses `at∈`{.Agda} and `at≐`{.Agda}.
<!--zh-->
**引理** (`go`{.Agda}) 对每条公式 `φ`{.Agda} 与每个环境 `δ`{.Agda}，两个真值相等。**证明** 对 `φ`{.Agda} 归纳，构造公式的十种方式各对应一个子句。两个原子子句恰是假设 `at∈`{.Agda} 与 `at≐`{.Agda}。
<!--ja-->
**補題** (`go`{.Agda}) 任意の論理式 `φ`{.Agda} と環境 `δ`{.Agda} について、二つの真理値は等しい。**証明** `φ`{.Agda} についての帰納法で、論理式の十通りの作り方のそれぞれに一つの節がある。二つの原子の節は、仮定 `at∈`{.Agda} と `at≐`{.Agda} そのものである。
<!--/-->

```agda
      go : {n : ℕ} (φ : Formula SA n) (δ : Vec SA n) → (δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)
      go {n} (t ∈̇ u) δ = at∈ n t u δ
      go {n} (t ≐ u) δ = at≐ n t u δ
```

<!--en-->
Conjunction, disjunction and implication are functions of the truth values of their components, so the induction hypotheses transport across them by `cong₂`{.Agda}. Falsity does not depend on the environment or on the constants.
<!--zh-->
合取、析取与蕴涵是其分量的真值的函数，所以归纳假设经 `cong₂`{.Agda} 穿过它们。假不依赖环境，也不依赖常元。
<!--ja-->
連言、選言、含意は成分の真理値の関数なので、帰納法の仮定は `cong₂`{.Agda} によってそれらを通り抜ける。偽は環境にも定数にも依存しない。
<!--/-->

```agda
      go (φ ∧̇ ψ) δ = cong₂ _∧̃_ (go φ δ) (go ψ δ)
      go (φ ∨̇ ψ) δ = cong₂ _∨̃_ (go φ δ) (go ψ δ)
      go (φ ⇒̇ ψ) δ = cong₂ _⇒̃_ (go φ δ) (go ψ δ)
      go ⊥̇ δ = refl
```

<!--en-->
For the existential quantifier, truth values are equal as soon as the underlying types are logically equivalent. Forward, the sheaf existential of the source is mapped to the target, and backward the witness principle supplies, from the target satisfaction of the existential, a source element whose image satisfies the matrix.
<!--zh-->
对存在量词，底层类型逻辑等价就足以使真值相等。正向把源的层化存在量化映到目标；反向则由见证原理从目标中存在公式的满足关系得出一个源元素，它的像满足矩阵。
<!--ja-->
存在量化子については、基礎型が論理的に同値であれば真理値は等しい。順方向では、源の層化存在量化が目標へ写される。逆方向では、証人の原理が、目標での存在論理式の充足から、像が母式を満たす源の要素を与える。
<!--/-->

```agda
      go {n} (∃̇ φ) δ = Ω♯⁺≡ (map♯ fore) (λ h → map♯ back (wit n φ δ h))
        where
```

<!--en-->
Forward, a source element `x`{.Agda} that satisfies the matrix at `x ∷ δ`{.Agda} is sent to its image `g x`{.Agda}, and the induction hypothesis for `φ`{.Agda} at `x ∷ δ`{.Agda} transports the satisfaction.
<!--zh-->
正向时，在 `x ∷ δ`{.Agda} 处满足矩阵的源元素 `x`{.Agda} 被送到它的像 `g x`{.Agda}，满足关系由 `φ`{.Agda} 在 `x ∷ δ`{.Agda} 处的归纳假设传递。
<!--ja-->
順方向では、`x ∷ δ`{.Agda} で母式を満たす源の要素 `x`{.Agda} をその像 `g x`{.Agda} に送り、`φ`{.Agda} の `x ∷ δ`{.Agda} での帰納法の仮定が充足関係を移す。
<!--/-->

```agda
        fore : Σ[ x ∶ SA ] ⟨ (x ∷ δ) ⊨ᴬ φ ⟩♯ → Σ[ y ∶ SB ] ⟨ (y ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯
        fore (x , p) = g x , subst ⟨_⟩♯ (go φ (x ∷ δ)) p
```

<!--en-->
Backward, the witness principle provides `q`{.Agda}, and the induction hypothesis, used in the other direction, returns the satisfaction of the matrix at `q ∷ δ`{.Agda}.
<!--zh-->
反向时，见证原理给出 `q`{.Agda}，反方向使用归纳假设，便得回矩阵在 `q ∷ δ`{.Agda} 处的满足关系。
<!--ja-->
逆方向では、証人の原理が `q`{.Agda} を与え、帰納法の仮定を逆向きに使うと、母式の `q ∷ δ`{.Agda} での充足が戻ってくる。
<!--/-->

```agda
        back : Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯ → Σ[ x ∶ SA ] ⟨ (x ∷ δ) ⊨ᴬ φ ⟩♯
        back (q , p) = q , subst ⟨_⟩♯ (sym (go φ (q ∷ δ))) p
```

<!--en-->
The universal quantifier is the first clause that needs both the witness principle and stability. Backward is the easy direction, because the target hypothesis can be applied at the image `g x`{.Agda} of any source element. Forward, the source hypothesis gives the matrix at every source element, and the target needs it at every element `y`{.Agda}, which need not be an image.
<!--zh-->
全称量词是第一个同时需要见证原理与稳定性的子句。反向是容易的方向，因为目标中的假设可以用于任意源元素的像 `g x`{.Agda}。正向时，源中的假设给出矩阵在每个源元素处成立，而目标需要它在每个元素 `y`{.Agda} 处成立，`y`{.Agda} 不必是像。
<!--ja-->
全称量化子は、証人の原理と安定性の両方を必要とする最初の節である。逆方向は易しい。目標の仮定を、源の任意の要素の像 `g x`{.Agda} に適用できるからである。順方向では、源の仮定がすべての源の要素で母式を与えるが、目標では像とは限らないすべての要素 `y`{.Agda} で母式が要る。
<!--/-->

```agda
      go {n} (∀̇ φ) δ = Ω♯⁺≡ fwd bwd
        where
        fwd : ⟨ δ ⊨ᴬ ∀̇ φ ⟩♯ → ⟨ map g δ ⊨ᴮ mapFo g (∀̇ φ) ⟩♯
```

<!--en-->
By `stableB`{.Agda} it suffices to refute the failure `ny`{.Agda} of the matrix at `y`{.Agda}. That failure makes the existential formula `∃̇ (φ ⇒̇ ⊥̇)`{.Agda} true in the target, so the witness principle returns a source element, and `absurd♯`{.Agda} reduces the goal to refuting such an element.
<!--zh-->
由 `stableB`{.Agda}，只需反驳矩阵在 `y`{.Agda} 处不成立这一假设 `ny`{.Agda}。这个不成立使存在公式 `∃̇ (φ ⇒̇ ⊥̇)`{.Agda} 在目标中为真，于是见证原理返回一个源元素，`absurd♯`{.Agda} 则把目标归结为反驳这样的元素。
<!--ja-->
`stableB`{.Agda} により、母式が `y`{.Agda} で成り立たないという仮定 `ny`{.Agda} を反駁すれば十分である。この不成立は存在論理式 `∃̇ (φ ⇒̇ ⊥̇)`{.Agda} を目標で真にするので、証人の原理が源の要素を返し、`absurd♯`{.Agda} が目標をそのような要素の反駁に帰着させる。
<!--/-->

```agda
        fwd h y = stableB (mapFo g φ) (y ∷ map g δ) λ ny → absurd♯ refute (wit n (φ ⇒̇ ⊥̇) δ (counter ny))
          where
```

<!--en-->
The failure of the matrix at `y`{.Agda} gives the satisfaction of the existential formula, with `y`{.Agda} itself as the witness.
<!--zh-->
矩阵在 `y`{.Agda} 处不成立，给出存在公式的满足关系，见证就是 `y`{.Agda} 本身。
<!--ja-->
母式が `y`{.Agda} で成り立たないことは、存在論理式の充足を与え、証人は `y`{.Agda} 自身である。
<!--/-->

```agda
          counter : (⟨ (y ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯ → ⊥₀) → ⟨ map g δ ⊨ᴮ mapFo g (∃̇ (φ ⇒̇ ⊥̇)) ⟩♯
          counter ny = ∣ y , (λ k → ⊥₀-rec (ny k)) ∣♯
```

<!--en-->
A source element `q`{.Agda} whose image fails the matrix is impossible. The source hypothesis gives the matrix at `q ∷ δ`{.Agda}, and the induction hypothesis carries it to the image, against the failure.
<!--zh-->
像不满足矩阵的源元素 `q`{.Agda} 不可能存在。源中的假设给出矩阵在 `q ∷ δ`{.Agda} 处成立，归纳假设把它带到像上，与不成立矛盾。
<!--ja-->
像が母式を満たさない源の要素 `q`{.Agda} はあり得ない。源の仮定が `q ∷ δ`{.Agda} での母式を与え、帰納法の仮定がそれを像へ運ぶので、不成立に反する。
<!--/-->

```agda
          refute : Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g (φ ⇒̇ ⊥̇) ⟩♯ → ⊥₀
          refute (q , nq) = ⊥*-rec (nq (subst ⟨_⟩♯ (go φ (q ∷ δ)) (h q)))
```

<!--en-->
Backward, the target hypothesis is applied at `g x`{.Agda} and its satisfaction is transported with the induction hypothesis.
<!--zh-->
反向时，把目标中的假设用于 `g x`{.Agda}，并用归纳假设传递它的满足关系。
<!--ja-->
逆方向では、目標の仮定を `g x`{.Agda} に適用し、その充足を帰納法の仮定で移す。
<!--/-->

```agda
        bwd : ⟨ map g δ ⊨ᴮ mapFo g (∀̇ φ) ⟩♯ → ⟨ δ ⊨ᴬ ∀̇ φ ⟩♯
        bwd h x = subst ⟨_⟩♯ (sym (go φ (x ∷ δ))) (h (g x))
```

<!--en-->
The bounded universal quantifier `∀̇∈ t φ`{.Agda} is treated the same way, with one change. The element `y`{.Agda} ranges over the members of the bound `t`{.Agda}, so the counterexample must also keep the side condition `var zero ∈̇ wk t`{.Agda}, and the existential formula to which the witness principle is applied is the conjunction of the side condition and the failure of the matrix.
<!--zh-->
有界全称量词 `∀̇∈ t φ`{.Agda} 以同样的方式处理，只有一处不同。元素 `y`{.Agda} 在界 `t`{.Agda} 的成员中取值，所以反例还必须保留旁条件 `var zero ∈̇ wk t`{.Agda}，应用见证原理的存在公式就是旁条件与矩阵不成立的合取。
<!--ja-->
有界全称量化子 `∀̇∈ t φ`{.Agda} も同じように扱うが、一点だけ異なる。要素 `y`{.Agda} は限界 `t`{.Agda} の要素にわたるので、反例は側条件 `var zero ∈̇ wk t`{.Agda} も保たなければならず、証人の原理を適用する存在論理式は、側条件と母式の不成立の連言になる。
<!--/-->

```agda
      go {n} (∀̇∈ t φ) δ = Ω♯⁺≡ fwd bwd
        where
        fwd : ⟨ δ ⊨ᴬ ∀̇∈ t φ ⟩♯ → ⟨ map g δ ⊨ᴮ mapFo g (∀̇∈ t φ) ⟩♯
```

<!--en-->
Forward, `stableB`{.Agda} reduces the goal to refuting the failure `ny`{.Agda}, and the counterexample is packaged for the witness principle as the satisfaction of the auxiliary existential formula.
<!--zh-->
正向时，`stableB`{.Agda} 把目标归结为反驳不成立 `ny`{.Agda}，反例被打包成辅助存在公式的满足关系，交给见证原理。
<!--ja-->
順方向では、`stableB`{.Agda} が目標を不成立 `ny`{.Agda} の反駁に帰着させ、反例は補助の存在論理式の充足として証人の原理に渡すために梱包される。
<!--/-->

```agda
        fwd h y my = stableB (mapFo g φ) (y ∷ map g δ) λ ny →
          absurd♯ refute (wit n ((var zero ∈̇ wk t) ∧̇ (φ ⇒̇ ⊥̇)) δ (counter ny))
          where
```

<!--en-->
The element `y`{.Agda} witnesses the auxiliary formula: its membership `my`{.Agda} in the bound is converted by `wkB`{.Agda} into the satisfaction of the side condition, and the failure of the matrix is `ny`{.Agda}.
<!--zh-->
元素 `y`{.Agda} 是辅助公式的见证：它属于界的证明 `my`{.Agda} 经 `wkB`{.Agda} 变成旁条件的满足关系，矩阵不成立就是 `ny`{.Agda}。
<!--ja-->
要素 `y`{.Agda} が補助の論理式の証人である。限界への所属 `my`{.Agda} は `wkB`{.Agda} によって側条件の充足に変わり、母式の不成立が `ny`{.Agda} である。
<!--/-->

```agda
          counter : (⟨ (y ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯ → ⊥₀)
                  → ⟨ map g δ ⊨ᴮ mapFo g (∃̇ ((var zero ∈̇ wk t) ∧̇ (φ ⇒̇ ⊥̇))) ⟩♯
          counter ny = ∣ y , (subst ⟨_⟩♯ (sym (wkB t (map g δ) y)) my , λ k → ⊥₀-rec (ny k)) ∣♯
```

<!--en-->
A source element `q`{.Agda} whose image lies in the bound and fails the matrix is impossible. The membership of `g q`{.Agda} returns to the membership of `q`{.Agda} through `wkB`{.Agda} and `memAg`{.Agda}, the source hypothesis gives the matrix at `q ∷ δ`{.Agda}, and the induction hypothesis carries it to the image.
<!--zh-->
像落在界中又不满足矩阵的源元素 `q`{.Agda} 不可能存在。`g q`{.Agda} 属于界的证明经 `wkB`{.Agda} 与 `memAg`{.Agda} 回到 `q`{.Agda} 的成员关系，源中的假设给出矩阵在 `q ∷ δ`{.Agda} 处成立，归纳假设把它带到像上。
<!--ja-->
像が限界に属し、かつ母式を満たさない源の要素 `q`{.Agda} はあり得ない。`g q`{.Agda} の所属は `wkB`{.Agda} と `memAg`{.Agda} を通って `q`{.Agda} の所属に戻り、源の仮定が `q ∷ δ`{.Agda} での母式を与え、帰納法の仮定がそれを像へ運ぶ。
<!--/-->

```agda
          refute : Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g ((var zero ∈̇ wk t) ∧̇ (φ ⇒̇ ⊥̇)) ⟩♯ → ⊥₀
          refute (q , mq , nq) = ⊥*-rec (nq (subst ⟨_⟩♯ (go φ (q ∷ δ))
            (h q (subst ⟨_⟩♯ (sym (memAg t δ q)) (subst ⟨_⟩♯ (wkB t (map g δ) (g q)) mq)))))
```

<!--en-->
Backward, the target hypothesis is applied at `g x`{.Agda} with the membership of `x`{.Agda} transported by `memAg`{.Agda}, and the matrix is transported back by the induction hypothesis.
<!--zh-->
反向时，把目标中的假设用于 `g x`{.Agda}，`x`{.Agda} 的成员关系由 `memAg`{.Agda} 传递，矩阵由归纳假设传回。
<!--ja-->
逆方向では、目標の仮定を `g x`{.Agda} に適用し、`x`{.Agda} の所属を `memAg`{.Agda} で移し、母式を帰納法の仮定で戻す。
<!--/-->

```agda
        bwd : ⟨ map g δ ⊨ᴮ mapFo g (∀̇∈ t φ) ⟩♯ → ⟨ δ ⊨ᴬ ∀̇∈ t φ ⟩♯
        bwd h x m = subst ⟨_⟩♯ (sym (go φ (x ∷ δ))) (h (g x) (subst ⟨_⟩♯ (memAg t δ x) m))
```

<!--en-->
The bounded existential quantifier `∃̇∈ t φ`{.Agda} needs no stability. Both directions map the sheaf existential, and the backward direction applies the witness principle to the conjunction of the side condition and the matrix, after converting a target pair into the satisfaction of that conjunction.
<!--zh-->
有界存在量词 `∃̇∈ t φ`{.Agda} 不需要稳定性。两个方向都是映射层化存在量化；反向把目标中的一对转成该合取的满足关系后，对旁条件与矩阵的合取应用见证原理。
<!--ja-->
有界存在量化子 `∃̇∈ t φ`{.Agda} には安定性は要らない。どちらの向きも層化存在量化を写し、逆方向では、目標の対をその連言の充足に変えてから、側条件と母式の連言に証人の原理を適用する。
<!--/-->

```agda
      go {n} (∃̇∈ t φ) δ = Ω♯⁺≡ (map♯ fore) (λ h → map♯ back (wit n ((var zero ∈̇ wk t) ∧̇ φ) δ (map♯ toConj h)))
        where
```

<!--en-->
Forward, a source pair consisting of a member `x`{.Agda} of the bound and the matrix at `x ∷ δ`{.Agda} goes to the image `g x`{.Agda}. The membership is transported by `memAg`{.Agda} and the matrix by the induction hypothesis.
<!--zh-->
正向时，由界的成员 `x`{.Agda} 与矩阵在 `x ∷ δ`{.Agda} 处的满足关系组成的源中的一对，被送到像 `g x`{.Agda}。成员关系由 `memAg`{.Agda} 传递，矩阵由归纳假设传递。
<!--ja-->
順方向では、限界の要素 `x`{.Agda} と `x ∷ δ`{.Agda} での母式の充足からなる源の対が、像 `g x`{.Agda} に送られる。所属は `memAg`{.Agda} で、母式は帰納法の仮定で移る。
<!--/-->

```agda
        fore : Σ[ x ∶ SA ] (⟨ x ∈ᴬ ⟦ t ⟧ᴬ δ ⟩♯ × ⟨ (x ∷ δ) ⊨ᴬ φ ⟩♯)
             → Σ[ y ∶ SB ] (⟨ y ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ) ⟩♯ × ⟨ (y ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯)
        fore (x , m , p) = g x , subst ⟨_⟩♯ (memAg t δ x) m , subst ⟨_⟩♯ (go φ (x ∷ δ)) p
```

<!--en-->
A target pair made of a member of the mapped bound and the matrix is the same data as the satisfaction of the conjunction `(var zero ∈̇ wk t) ∧̇ φ`{.Agda}, once the membership is converted through `wkB`{.Agda}.
<!--zh-->
目标中由映射后的界的成员与矩阵组成的一对，在成员关系经 `wkB`{.Agda} 转换之后，与合取 `(var zero ∈̇ wk t) ∧̇ φ`{.Agda} 的满足关系是同一份数据。
<!--ja-->
映された限界の要素と母式からなる目標の対は、所属を `wkB`{.Agda} で変換すれば、連言 `(var zero ∈̇ wk t) ∧̇ φ`{.Agda} の充足と同じデータである。
<!--/-->

```agda
        toConj : Σ[ y ∶ SB ] (⟨ y ∈ᴮ ⟦ mapTm g t ⟧ᴮ (map g δ) ⟩♯ × ⟨ (y ∷ map g δ) ⊨ᴮ mapFo g φ ⟩♯)
             → Σ[ y ∶ SB ] ⟨ (y ∷ map g δ) ⊨ᴮ mapFo g ((var zero ∈̇ wk t) ∧̇ φ) ⟩♯
        toConj (y , m , p) = y , subst ⟨_⟩♯ (sym (wkB t (map g δ) y)) m , p
```

<!--en-->
Backward, the witness principle gives `q`{.Agda} whose image satisfies the conjunction. The membership returns to `q`{.Agda} through `wkB`{.Agda} and `memAg`{.Agda}, and the matrix by the induction hypothesis.
<!--zh-->
反向时，见证原理给出 `q`{.Agda}，它的像满足该合取。成员关系经 `wkB`{.Agda} 与 `memAg`{.Agda} 回到 `q`{.Agda}，矩阵由归纳假设回到 `q`{.Agda}。
<!--ja-->
逆方向では、証人の原理が、像が連言を満たす `q`{.Agda} を与える。所属は `wkB`{.Agda} と `memAg`{.Agda} を通って `q`{.Agda} に戻り、母式は帰納法の仮定で戻る。
<!--/-->

```agda
        back : Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g ((var zero ∈̇ wk t) ∧̇ φ) ⟩♯
             → Σ[ x ∶ SA ] (⟨ x ∈ᴬ ⟦ t ⟧ᴬ δ ⟩♯ × ⟨ (x ∷ δ) ⊨ᴬ φ ⟩♯)
        back (q , m , p) = q , subst ⟨_⟩♯ (sym (memAg t δ q)) (subst ⟨_⟩♯ (wkB t (map g δ) (g q)) m)
                             , subst ⟨_⟩♯ (sym (go φ (q ∷ δ))) p
```

<!--en-->
**Lemma** (`agree`{.Agda}) Under the three hypotheses, the map `g`{.Agda} agrees with satisfaction. **Proof** This is `go`{.Agda}. The statement is declared `opaque`, so that its users see the agreement and not the induction.
<!--zh-->
**引理** (`agree`{.Agda}) 在这三条假设之下，映射 `g`{.Agda} 与满足关系一致。**证明** 这就是 `go`{.Agda}。该陈述是 `opaque` 的，使用者看到的是一致性，而不是归纳。
<!--ja-->
**補題** (`agree`{.Agda}) 三つの仮定のもとで、写像 `g`{.Agda} は充足関係と一致する。**証明** これは `go`{.Agda} である。この主張は `opaque` と宣言されており、使う側には帰納法ではなく一致が見える。
<!--/-->

```agda
    opaque
      agree : Agree g
      agree n φ δ = go φ δ
```

</div>
</details>

</div>
</details>


<!--en-->
## The Tarski–Vaught test and the hull in a stage

Elementarity is studied inside one stage. Fix an ordinal `α`{.Agda}. The stage `Lset α`{.Agda} is transitive, so bounded formulas mean the same in it as in `V♯`{.Agda}, and the module `Single`{.Agda} of `FOL.Absoluteness`{.Agda} packages this: it provides the carrier of the stage, its restricted structure and the absoluteness of `Δ₀`{.Agda} formulas. The carrier has a strict well-order, `orderAt α ordα`{.Agda}, and it is a sheaf. These are the data that the term algebra of the previous section asks for.

The module `AtM`{.Agda} below studies a set `M`{.Agda} contained in the stage as a substructure, and states elementarity of the inclusion together with the Tarski–Vaught test. The module `Hull`{.Agda} applies the term algebra to a starting set `X`{.Agda} and obtains such a set `M`{.Agda}.
<!--zh-->
## 塔斯基-沃特判别准则与层中的壳

初等性在一个[层]{.term-ref #stage}之内研究。固定序数 `α`{.Agda}。[层]{.term-ref #stage} `Lset α`{.Agda} 是传递的，所以有界公式在其中的含义与在 `V♯`{.Agda} 中相同；`FOL.Absoluteness`{.Agda} 的模块 `Single`{.Agda} 把这一点打包起来：它给出该[层]{.term-ref #stage}的载体、它的限制结构以及 `Δ₀`{.Agda} 公式的绝对性。这个载体上有严格良序 `orderAt α ordα`{.Agda}，并且它是[层]{.term-ref #sheaf}。这些正是上一节的项代数所要求的资料。

下面的模块 `AtM`{.Agda} 把包含在该[层]{.term-ref #stage}中的集合 `M`{.Agda} 当作子结构来研究，陈述包含映射的初等性以及[塔斯基-沃特判别准则]{.term-ref #tarski-vaught-test}。模块 `Hull`{.Agda} 把项代数用于起始集合 `X`{.Agda}，得到这样的集合 `M`{.Agda}。
<!--ja-->
## タルスキ-ヴォート判定法と段階の中の包

初等性は一つの段階の中で調べる。順序数 `α`{.Agda} を固定する。段階 `Lset α`{.Agda} は推移的なので、有界論理式の意味はそこでも `V♯`{.Agda} と同じであり、`FOL.Absoluteness`{.Agda} のモジュール `Single`{.Agda} がこれをまとめる。それは段階の台、その制限された構造、および `Δ₀`{.Agda} 論理式の絶対性を与える。台には狭義整列順序 `orderAt α ordα`{.Agda} があり、台は[層]{.term-ref #sheaf}である。これらは前の節の項代数が要求するデータである。

次のモジュール `AtM`{.Agda} は、段階に含まれる集合 `M`{.Agda} を部分構造として調べ、包含の初等性と[タルスキ-ヴォート判定法]{.term-ref #tarski-vaught-test}を述べる。モジュール `Hull`{.Agda} は、始集合 `X`{.Agda} に項代数を適用して、そのような集合 `M`{.Agda} を得る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AtStage (α : S) (ordα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`Ltr`{.Agda}) The stage is transitive. This is `Lset-trans`{.Agda}, and it is the hypothesis that the absoluteness module asks of its class.
<!--zh-->
**引理** (`Ltr`{.Agda}) [层]{.term-ref #stage}是传递的。这就是 `Lset-trans`{.Agda}，也是绝对性模块对它的类所要求的假设。
<!--ja-->
**補題** (`Ltr`{.Agda}) 段階は推移的である。これは `Lset-trans`{.Agda} であり、絶対性のモジュールがそのクラスに求める仮定である。
<!--/-->

```agda
  Ltr : isTransV (Lset α)
  Ltr = Lset-trans α
```

<!--en-->
**Definition** (`AbsL`{.Agda}) The module `Single`{.Agda} is applied to the class of the members of `Lset α`{.Agda}. It supplies the carrier `SM`{.Agda}, the restricted structure `𝒮M`{.Agda} with its satisfaction `_⊨ᵐ_`{.Agda} and term evaluation `⟦_⟧ᵐ`{.Agda}, and the absoluteness `abs₀`{.Agda}: for a `Δ₀`{.Agda} formula, satisfaction in the restricted structure equals satisfaction in `V♯`{.Agda} of the underlying sets.
<!--zh-->
**定义** (`AbsL`{.Agda}) 模块 `Single`{.Agda} 被用于 `Lset α`{.Agda} 的成员所成的类。它给出载体 `SM`{.Agda}、限制结构 `𝒮M`{.Agda} 连同它的满足关系 `_⊨ᵐ_`{.Agda} 与词项求值 `⟦_⟧ᵐ`{.Agda}，以及绝对性 `abs₀`{.Agda}：对 `Δ₀`{.Agda} 公式，限制结构中的满足关系等于底层集合在 `V♯`{.Agda} 中的满足关系。
<!--ja-->
**定義** (`AbsL`{.Agda}) モジュール `Single`{.Agda} を `Lset α`{.Agda} の要素のクラスに適用する。これは台 `SM`{.Agda}、制限された構造 `𝒮M`{.Agda} とその充足関係 `_⊨ᵐ_`{.Agda} および項の評価 `⟦_⟧ᵐ`{.Agda}、そして絶対性 `abs₀`{.Agda} を与える。`Δ₀`{.Agda} 論理式については、制限された構造での充足関係が、基礎の集合の `V♯`{.Agda} での充足関係に等しい。
<!--/-->

```agda
  module AbsL = FOL.Absoluteness.Single 𝒮ᵥ (λ x → (x ∈ Lset α) .fst) Ltr using ( SM; 𝒮M; _⊨ᵐ_; ⟦_⟧ᵐ; abs₀ )
```

<!--en-->
**Definition** (`SL`{.Agda}) The carrier of the stage is named `SL`{.Agda}. Its elements are the sets that belong to `Lset α`{.Agda}, each with its proof of membership.
<!--zh-->
**定义** (`SL`{.Agda}) [层]{.term-ref #stage}的载体记作 `SL`{.Agda}。它的元素是属于 `Lset α`{.Agda} 的集合，每个都附有成员关系的证明。
<!--ja-->
**定義** (`SL`{.Agda}) 段階の台を `SL`{.Agda} と書く。その要素は `Lset α`{.Agda} に属する集合で、それぞれ所属の証明を伴う。
<!--/-->

```agda
  SL : Type (ℓ-suc ℓ)
  SL = AbsL.SM
```

<!--en-->
**Definition** (`wL`{.Agda}) The order of the stage is the strict well-order `orderAt α ordα`{.Agda} constructed for the stage in the chapter on stage orders, defined on exactly this carrier. It is the order by which the least witnesses of the hull are chosen.
<!--zh-->
**定义** (`wL`{.Agda}) [层]{.term-ref #stage}的序是关于[层]{.term-ref #stage}之序的那一章为该[层]{.term-ref #stage}构造的严格良序 `orderAt α ordα`{.Agda}，它恰好定义在这个载体上。壳的最小见证正是依这个序选取的。
<!--ja-->
**定義** (`wL`{.Agda}) 段階の順序は、段階の順序を扱う章がこの段階に対して構成した狭義整列順序 `orderAt α ordα`{.Agda} であり、ちょうどこの台の上で定義されている。包の最小の証人は、この順序によって選ばれる。
<!--/-->

```agda
  wL : SWO♯ SL
  wL = orderAt α ordα
```

<!--en-->
**Lemma** (`sheafSL`{.Agda}) The carrier is a sheaf. It is the type of pairs of an element of `V♯`{.Agda}, which is a sheaf, and a proof of a null proposition, the membership in the stage, and `isSheafΣnull`{.Agda} says that such pairs form a sheaf.
<!--zh-->
**引理** (`sheafSL`{.Agda}) 载体是[层]{.term-ref #sheaf}。它是由 `V♯`{.Agda} 的元素 (它本身是[层]{.term-ref #sheaf}) 与一个零化命题 (属于该[层]{.term-ref #stage}的成员关系) 的证明配成的对的类型，而 `isSheafΣnull`{.Agda} 说这样的对构成[层]{.term-ref #sheaf}。
<!--ja-->
**補題** (`sheafSL`{.Agda}) 台は[層]{.term-ref #sheaf}である。台は、層である `V♯`{.Agda} の要素と、零化命題である段階への所属の証明との対の型であり、`isSheafΣnull`{.Agda} はそのような対が層をなすことを述べる。
<!--/-->

```agda
  sheafSL : isSheaf ℓ SL
  sheafSL = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset α) .fst) (λ x → (x ∈ Lset α) .snd)
```

<!--en-->
The module `AtM`{.Agda} fixes a set `M`{.Agda} and a proof `M⊆L`{.Agda} that every member of `M`{.Agda} lies in the stage. Its elements form the carrier of a substructure.
<!--zh-->
模块 `AtM`{.Agda} 固定一个集合 `M`{.Agda} 以及 `M⊆L`{.Agda}，后者证明 `M`{.Agda} 的每个成员都在该[层]{.term-ref #stage}中。`M`{.Agda} 的元素构成子结构的载体。
<!--ja-->
モジュール `AtM`{.Agda} は集合 `M`{.Agda} と、`M`{.Agda} のすべての要素が段階に属するという証明 `M⊆L`{.Agda} を固定する。`M`{.Agda} の要素が部分構造の台をなす。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtM (M : S) (M⊆L : (x : S) → x ∈ᵗ M → x ∈ᵗ Lset α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`SM`{.Agda}) The carrier of the substructure consists of the sets that belong to `M`{.Agda}, each with its proof of membership.
<!--zh-->
**定义** (`SM`{.Agda}) 子结构的载体由属于 `M`{.Agda} 的集合组成，每个都附有成员关系的证明。
<!--ja-->
**定義** (`SM`{.Agda}) 部分構造の台は `M`{.Agda} に属する集合からなり、それぞれ所属の証明を伴う。
<!--/-->

```agda
    SM : Type (ℓ-suc ℓ)
    SM = Σ[ x ∶ S ] (x ∈ᵗ M)
```

<!--en-->
The semantics of the substructure is the semantics of the structure `𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)`{.Agda}, opened at the carrier itself. Its satisfaction is written `_⊨ᵐ_`{.Agda} and its term evaluation `⟦_⟧ᵐ`{.Agda}.
<!--zh-->
子结构的语义就是结构 `𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)`{.Agda} 在载体本身上打开的语义。它的满足关系记作 `_⊨ᵐ_`{.Agda}，词项求值记作 `⟦_⟧ᵐ`{.Agda}。
<!--ja-->
部分構造の意味論は、構造 `𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)`{.Agda} を台そのものの上で開いたものである。その充足関係を `_⊨ᵐ_`{.Agda}、項の評価を `⟦_⟧ᵐ`{.Agda} と書く。
<!--/-->

```agda
    module SemM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)) (sheafTruth SM) using ( module At )
    open SemM.At SM id renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
```

<!--en-->
**Definition** (`inL`{.Agda}) The inclusion of the substructure into the stage sends a pair of a set and its membership in `M`{.Agda} to the same set with its membership in `Lset α`{.Agda}, which `M⊆L`{.Agda} supplies.
<!--zh-->
**定义** (`inL`{.Agda}) 子结构到[层]{.term-ref #stage}的包含把「集合与它属于 `M`{.Agda} 的证明」所成的对送到同一个集合连同它属于 `Lset α`{.Agda} 的证明，后者由 `M⊆L`{.Agda} 提供。
<!--ja-->
**定義** (`inL`{.Agda}) 部分構造から段階への包含は、集合とその `M`{.Agda} への所属の対を、同じ集合とその `Lset α`{.Agda} への所属の対に送る。後者は `M⊆L`{.Agda} が供給する。
<!--/-->

```agda
    inL : SM → SL
    inL c = c .fst , M⊆L (c .fst) (c .snd)
```

<!--en-->
**Definition** (`Elementary`{.Agda}) The inclusion is elementary when satisfaction is unchanged by it: for every formula `φ`{.Agda} over the constants of the substructure and every environment `δ`{.Agda}, the truth value of `φ`{.Agda} at `δ`{.Agda} in the substructure equals the truth value of `mapFo inL φ`{.Agda} at `map inL δ`{.Agda} in the stage. The statement is an equality in `Ω♯⁺ ℓ`{.Agda}, which is the form in which the transfer module consumes it.
<!--zh-->
**定义** (`Elementary`{.Agda}) 包含映射是初等的，当且仅当它不改变满足关系：对子结构常元上的每条公式 `φ`{.Agda} 与每个环境 `δ`{.Agda}，`φ`{.Agda} 在子结构中 `δ`{.Agda} 处的真值，等于 `mapFo inL φ`{.Agda} 在[层]{.term-ref #stage}中 `map inL δ`{.Agda} 处的真值。这个陈述是 `Ω♯⁺ ℓ`{.Agda} 中的等式，这正是传递模块使用它的形式。
<!--ja-->
**定義** (`Elementary`{.Agda}) 包含が初等的であるとは、それが充足関係を変えないことである。部分構造の定数の上の任意の論理式 `φ`{.Agda} と任意の環境 `δ`{.Agda} について、`φ`{.Agda} の部分構造での `δ`{.Agda} における真理値が、`mapFo inL φ`{.Agda} の段階での `map inL δ`{.Agda} における真理値に等しい。この主張は `Ω♯⁺ ℓ`{.Agda} での等式であり、移送のモジュールはこの形でそれを使う。
<!--/-->

```agda
    Elementary : Type (ℓ-suc (ℓ-suc ℓ))
    Elementary = (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → (δ ⊨ᵐ φ) ≡ (map inL δ AbsL.⊨ᵐ (mapFo inL φ))
```

<!--en-->
**Definition** (`TarskiVaught`{.Agda}) The [Tarski–Vaught test]{.term-ref #tarski-vaught-test} asks only for witnesses. If the stage satisfies an existential formula at the image of an environment of the substructure, then, in the sheaf existential, some element of the substructure, mapped into the stage, satisfies the matrix there. The condition is the witness principle of the transfer module for the map `inL`{.Agda}, and it is in this form that the hull will meet it.
<!--zh-->
**定义** (`TarskiVaught`{.Agda}) [塔斯基-沃特判别准则]{.term-ref #tarski-vaught-test}只要求见证。如果[层]{.term-ref #stage}在子结构某个环境的像处满足一条存在公式，那么在层化存在量化中，子结构里有某个元素，映到[层]{.term-ref #stage}之后在那里满足矩阵。这个条件就是传递模块对映射 `inL`{.Agda} 的见证原理，壳将以这种形式满足它。
<!--ja-->
**定義** (`TarskiVaught`{.Agda}) [タルスキ-ヴォート判定法]{.term-ref #tarski-vaught-test}が求めるのは証人だけである。段階が、部分構造の環境の像で存在論理式を満たすなら、層化存在量化の中で、部分構造のある要素が、段階へ写されたときそこで母式を満たす。この条件は、移送のモジュールの証人の原理を写像 `inL`{.Agda} について述べたものであり、包はこの形でそれを満たす。
<!--/-->

```agda
    TarskiVaught : Type (ℓ-suc ℓ)
    TarskiVaught = (n : ℕ) (φ : Formula SM (suc n)) (δ : Vec SM n)
                 → ⟨ map inL δ AbsL.⊨ᵐ (mapFo inL (∃̇ φ)) ⟩♯
                 → ∥ Σ[ q ∶ SM ] ⟨ (inL q ∷ map inL δ) AbsL.⊨ᵐ (mapFo inL φ) ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
To compare the two readings of a term, the inclusion must commute with the lookup of variables. A private block proves this by induction on the position.
<!--zh-->
要比较词项的两种读法，包含映射必须与变元的查取交换。一个私有块对位置归纳证明这一点。
<!--ja-->
項の二つの読み方を比べるには、包含が変数の参照と可換でなければならない。プライベートブロックで、位置についての帰納法によりこれを示す。
<!--/-->

```agda
    private
      lookup-inL : {n : ℕ} (i : Fin n) (δ : Vec SM n) → lookup i (map inL δ) ≡ inL (lookup i δ)
      lookup-inL zero    (c ∷ δ) = refl
      lookup-inL (suc i) (c ∷ δ) = lookup-inL i δ
```

<!--en-->
**Lemma** (`tm-agree`{.Agda}) A term of the substructure evaluates to the same set whether it is read in the substructure or, mapped by `mapTm inL`{.Agda}, in the stage. **Proof** A constant is its own value, and a variable is looked up in the environment, so the case is the lookup lemma.
<!--zh-->
**引理** (`tm-agree`{.Agda}) 子结构的词项求值得到同一个集合，无论在子结构中读取，还是经 `mapTm inL`{.Agda} 映射后在[层]{.term-ref #stage}中读取。**证明** 常元就是它自己的值，变元则在环境中查取，所以这一情形就是上面的查取引理。
<!--ja-->
**補題** (`tm-agree`{.Agda}) 部分構造の項は、部分構造で読んでも、`mapTm inL`{.Agda} で写して段階で読んでも、同じ集合に評価される。**証明** 定数はそれ自身が値であり、変数は環境から参照されるので、この場合は上の参照の補題である。
<!--/-->

```agda
      tm-agree : (n : ℕ) (t : Term SM n) (δ : Vec SM n)
               → (⟦ t ⟧ᵐ δ) .fst ≡ (AbsL.⟦ mapTm inL t ⟧ᵐ (map inL δ)) .fst
      tm-agree n (con c) δ = refl
      tm-agree n (var i) δ = sym (cong (λ p → p .fst) (lookup-inL i δ))
```

<!--en-->
The transfer module is instantiated at the class of the members of `M`{.Agda} and the set `Lset α`{.Agda}.
<!--zh-->
传递模块在 `M`{.Agda} 的成员所成的类与集合 `Lset α`{.Agda} 上实例化。
<!--ja-->
移送のモジュールを、`M`{.Agda} の要素のクラスと集合 `Lset α`{.Agda} で具体化する。
<!--/-->

```agda
    module Tr = SatTransfer (λ x → (x ∈ M) .fst) (Lset α)
```

<!--en-->
**Theorem** (`TV→elem`{.Agda}) The Tarski–Vaught test implies elementarity. **Proof** The map `inL`{.Agda} satisfies the three hypotheses of `Along`{.Agda}. The atomic formulas agree because the two readings of the terms agree (`tm-agree`{.Agda}) and the relations `_∈_`{.Agda} and `_≈ˢ_`{.Agda} are applied to equal arguments, by `cong₂`{.Agda}. The witness principle is the assumption `tv`{.Agda}.
<!--zh-->
**定理** (`TV→elem`{.Agda}) 塔斯基-沃特判别准则蕴涵初等性。**证明** 映射 `inL`{.Agda} 满足 `Along`{.Agda} 的三条假设。原子公式一致，是因为词项的两种读法一致 (`tm-agree`{.Agda})，关系 `_∈_`{.Agda} 与 `_≈ˢ_`{.Agda} 被用于相等的实参，由 `cong₂`{.Agda} 得出。见证原理就是假设 `tv`{.Agda}。
<!--ja-->
**定理** (`TV→elem`{.Agda}) タルスキ-ヴォート判定法は初等性を導く。**証明** 写像 `inL`{.Agda} は `Along`{.Agda} の三つの仮定を満たす。原子論理式が一致するのは、項の二つの読み方が一致し (`tm-agree`{.Agda})、関係 `_∈_`{.Agda} と `_≈ˢ_`{.Agda} が等しい引数に適用されるからで、`cong₂`{.Agda} による。証人の原理は仮定 `tv`{.Agda} である。
<!--/-->

```agda
    TV→elem : TarskiVaught → Elementary
    TV→elem tv = Tr.Along.agree inL
      (λ n t u δ → cong₂ _∈_ (tm-agree n t δ) (tm-agree n u δ))
      (λ n t u δ → cong₂ _≈ˢ_ (tm-agree n t δ) (tm-agree n u δ))
      tv
```

</div>
</details>

<!--en-->
The module `Hull`{.Agda} takes a starting set `X`{.Agda} contained in the stage, and a proof that `∅`{.Agda} belongs to the ordinal `α`{.Agda}. The empty set will be the default element of the term algebra.
<!--zh-->
模块 `Hull`{.Agda} 接收一个包含在该[层]{.term-ref #stage}中的起始集合 `X`{.Agda}，以及 `∅`{.Agda} 属于序数 `α`{.Agda} 的证明。空集将作为项代数的默认元素。
<!--ja-->
モジュール `Hull`{.Agda} は、段階に含まれる始集合 `X`{.Agda} と、`∅`{.Agda} が順序数 `α`{.Agda} に属するという証明を受け取る。空集合が項代数の既定の要素になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Hull (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`∅∈Lsetα`{.Agda}) The empty set belongs to the stage. It is a definable subset of every stage (`∅∈𝒟ₒ`{.Agda}), and `Lset-in`{.Agda} places the definable subsets of the stage at `∅`{.Agda} into `Lset α`{.Agda} because `∅ ∈ α`{.Agda}.
<!--zh-->
**引理** (`∅∈Lsetα`{.Agda}) 空集属于该[层]{.term-ref #stage}。它是每个[层]{.term-ref #stage}的可定义子集 (`∅∈𝒟ₒ`{.Agda})，而由于 `∅ ∈ α`{.Agda}，`Lset-in`{.Agda} 把 `∅`{.Agda} 处那一[层]{.term-ref #stage}的可定义子集放进 `Lset α`{.Agda}。
<!--ja-->
**補題** (`∅∈Lsetα`{.Agda}) 空集合は段階に属する。空集合はどの段階の定義可能部分集合でもあり (`∅∈𝒟ₒ`{.Agda})、`∅ ∈ α`{.Agda} なので、`Lset-in`{.Agda} が `∅`{.Agda} における段階の定義可能部分集合を `Lset α`{.Agda} に入れる。
<!--/-->

```agda
    ∅∈Lsetα : ∅ ∈ᵗ Lset α
    ∅∈Lsetα = Lset-in α ∅ ∅ ∅∈α (∅∈𝒟ₒ ∅)
```

<!--en-->
**Definition** (`inStg`{.Agda}) The presentation `⟪ X ⟫`{.Agda} indexes the members of the starting set. Each index names a member of `X`{.Agda}, which lies in the stage because `X⊆L`{.Agda}, so the generators of the hull are sent into the carrier of the stage.
<!--zh-->
**定义** (`inStg`{.Agda}) 呈现 `⟪ X ⟫`{.Agda} 给起始集合的成员编号。每个索引命名 `X`{.Agda} 的一个成员，由 `X⊆L`{.Agda} 它在该[层]{.term-ref #stage}中，于是壳的生成元被送入该[层]{.term-ref #stage}的载体。
<!--ja-->
**定義** (`inStg`{.Agda}) 提示 `⟪ X ⟫`{.Agda} は始集合の要素に添字を付ける。各添字は `X`{.Agda} の要素を指し、`X⊆L`{.Agda} によりそれは段階に属するので、包の生成元は段階の台に送られる。
<!--/-->

```agda
    inStg : ⟪ X ⟫ → SL
    inStg m = ⟪ X ⟫↪ m , X⊆L (⟪ X ⟫↪ m) (member X m)
```

<!--en-->
**Definition** (`T`{.Agda}) The term algebra is instantiated at the stage. The structure is the restricted structure `AbsL.𝒮M`{.Agda}, the map into `V♯`{.Agda} is the first projection, the well-order is `wL`{.Agda}, the sheaf property is `sheafSL`{.Agda}, and the default element is `∅`{.Agda}. The generators are the indices of `⟪ X ⟫`{.Agda} with the embedding `inStg`{.Agda}. The small type equivalent to the carrier is the presentation of the stage, `⟪ Lset α ⟫≃`{.Agda}, and the small copies of satisfaction come from `DefOf.sat-small`{.Agda}.
<!--zh-->
**定义** (`T`{.Agda}) 项代数在[层]{.term-ref #stage}上实例化。结构是限制结构 `AbsL.𝒮M`{.Agda}，到 `V♯`{.Agda} 的映射是第一投影，良序是 `wL`{.Agda}，[层]{.term-ref #sheaf}性质由 `sheafSL`{.Agda} 提供，默认元素是 `∅`{.Agda}。生成元是 `⟪ X ⟫`{.Agda} 的索引，嵌入是 `inStg`{.Agda}。与载体等价的小类型是该[层]{.term-ref #stage}的呈现 `⟪ Lset α ⟫≃`{.Agda}，满足关系的小副本来自 `DefOf.sat-small`{.Agda}。
<!--ja-->
**定義** (`T`{.Agda}) 項代数を段階で具体化する。構造は制限された構造 `AbsL.𝒮M`{.Agda}、`V♯`{.Agda} への写像は第一射影、整列順序は `wL`{.Agda}、層であることは `sheafSL`{.Agda}、既定の要素は `∅`{.Agda} である。生成元は `⟪ X ⟫`{.Agda} の添字で、埋め込みは `inStg`{.Agda} である。台と同値な小さな型は段階の提示 `⟪ Lset α ⟫≃`{.Agda} で、充足関係の小さな複製は `DefOf.sat-small`{.Agda} から来る。
<!--/-->

```agda
    module T = TermAlgebra AbsL.𝒮M (λ p → p .fst) wL sheafSL (∅ , ∅∈Lsetα) {K = ⟪ X ⟫} inStg ⟪ Lset α ⟫≃
      (DefOf.sat-small (Lset α) ⊥*-rec)
    open T using ( Code; base; val; Hull; inHull )
```

<!--en-->
**Lemma** (`Hull⊆L`{.Agda}) The hull lies in the stage. **Proof** A member of the hull is the value of some code, in the sheaf existential, and the value of a code is an element of the carrier of the stage, so its first component lies in `Lset α`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential.
<!--zh-->
**引理** (`Hull⊆L`{.Agda}) 壳含于该[层]{.term-ref #stage}。**证明** 壳的成员在层化存在量化中是某个码的值，而码的值是该[层]{.term-ref #stage}的载体的元素，所以它的第一分量属于 `Lset α`{.Agda}。目标是零化命题，因此 `rec♯`{.Agda} 可以消去这个层化存在量化。
<!--ja-->
**補題** (`Hull⊆L`{.Agda}) 包は段階に含まれる。**証明** 包の要素は、層化存在量化の意味である符号の値であり、符号の値は段階の台の要素なので、その第一成分は `Lset α`{.Agda} に属する。目標は零化命題なので、`rec♯`{.Agda} がその層化存在量化を除去する。
<!--/-->

```agda
    Hull⊆L : (x : S) → x ∈ᵗ Hull → x ∈ᵗ Lset α
    Hull⊆L x x∈H = rec♯ ((x ∈ Lset α) .fst) ((x ∈ Lset α) .snd)
      (λ t → subst (_∈ᵗ Lset α) (t .snd) ((val (t .fst)) .snd)) x∈H
```

<!--en-->
**Lemma** (`hull-member`{.Agda}) Membership in the hull is, by definition, the sheaf existential of a code with the given value.
<!--zh-->
**引理** (`hull-member`{.Agda}) 属于壳按定义就是存在某个取该值的码的层化存在量化。
<!--ja-->
**補題** (`hull-member`{.Agda}) 包への所属は、定義により、与えられた値をもつ符号の層化存在量化である。
<!--/-->

```agda
    hull-member : (x : S) → x ∈ᵗ Hull → ∥ Σ[ c ∶ Code ] ((val c) .fst ≡ x) ∥♯[ ℓ ]
    hull-member x x∈H = x∈H
```

<!--en-->
**Lemma** (`val-in-Hull`{.Agda}) The converse is the introduction rule of the presentation: the value of every code belongs to the hull.
<!--zh-->
**引理** (`val-in-Hull`{.Agda}) 反方向是呈现的引入规则：每个码的值都属于壳。
<!--ja-->
**補題** (`val-in-Hull`{.Agda}) 逆は提示の導入規則である。どの符号の値も包に属する。
<!--/-->

```agda
    val-in-Hull : (c : Code) → (val c) .fst ∈ᵗ Hull
    val-in-Hull c = inHull c
```

<!--en-->
A member `x`{.Agda} of the starting set belongs to the hull. The module `XInM`{.Agda} fixes `x`{.Agda} and its membership `x∈X`{.Agda}. The presentation of `X`{.Agda} returns an index `mx`{.Agda} of `x`{.Agda}, and the fiber over `x`{.Agda} identifies the generator at that index with `x`{.Agda}.
<!--zh-->
起始集合的成员 `x`{.Agda} 属于壳。模块 `XInM`{.Agda} 固定 `x`{.Agda} 及其成员关系 `x∈X`{.Agda}。`X`{.Agda} 的呈现返回 `x`{.Agda} 的一个索引 `mx`{.Agda}，而 `x`{.Agda} 上的纤维把该索引处的生成元与 `x`{.Agda} 等同起来。
<!--ja-->
始集合の要素 `x`{.Agda} は包に属する。モジュール `XInM`{.Agda} は `x`{.Agda} とその所属 `x∈X`{.Agda} を固定する。`X`{.Agda} の提示は `x`{.Agda} の添字 `mx`{.Agda} を返し、`x`{.Agda} の上のファイバーは、その添字での生成元を `x`{.Agda} と同一視する。
<!--/-->

```agda
    module XInM (x : S) (x∈X : x ∈ᵗ X) where
      mx : ⟪ X ⟫
      mx = ∈-asFiber x∈X .fst
```

<!--en-->
The fiber carries the identification of the generator with `x`{.Agda}.
<!--zh-->
纤维带有生成元与 `x`{.Agda} 的等同。
<!--ja-->
ファイバーは、生成元と `x`{.Agda} の同一視を運ぶ。
<!--/-->

```agda
      x≡val : ⟪ X ⟫↪ mx ≡ x
      x≡val = ∈-asFiber x∈X .snd
```

<!--en-->
The base code at the index `mx`{.Agda} has the generator as its value, so the membership of the generator in the hull is transported along the identification to the membership of `x`{.Agda}.
<!--zh-->
索引 `mx`{.Agda} 处的基码以该生成元为值，所以生成元属于壳的证明沿这一等同传递，便得到 `x`{.Agda} 属于壳。
<!--ja-->
添字 `mx`{.Agda} の基底符号の値はその生成元なので、生成元が包に属することを、同一視に沿って `x`{.Agda} の所属へ移す。
<!--/-->

```agda
      inM : x ∈ᵗ Hull
      inM = subst (_∈ᵗ Hull) x≡val (inHull (base mx))
```

<!--en-->
**Lemma** (`X⊆M`{.Agda}) The starting set is contained in the hull. This is `XInM.inM`{.Agda}, applied to an arbitrary member of `X`{.Agda}.
<!--zh-->
**引理** (`X⊆M`{.Agda}) 起始集合含于壳。这就是把 `XInM.inM`{.Agda} 用于 `X`{.Agda} 的任意成员。
<!--ja-->
**補題** (`X⊆M`{.Agda}) 始集合は包に含まれる。これは `XInM.inM`{.Agda} を `X`{.Agda} の任意の要素に適用したものである。
<!--/-->

```agda
    X⊆M : (x : S) → x ∈ᵗ X → x ∈ᵗ Hull
    X⊆M x x∈X = XInM.inM x x∈X
```

</div>
</details>

</div>
</details>


<!--en-->
## Invariance of satisfaction under the Mostowski collapse

The Mostowski collapse of a set `X`{.Agda} replaces `X`{.Agda} by a transitive set `πX`{.Agda} and sends each member `x`{.Agda} of `X`{.Agda} to a set `π x`{.Agda}. When two members of `X`{.Agda} with the same members inside `X`{.Agda} are equal, which the predicate `isExt`{.Agda} expresses, the map `π`{.Agda} is an [isomorphism of structures]{.term-ref #structure-isomorphism} between the membership on `X`{.Agda} and the membership on `πX`{.Agda}. It preserves and reflects membership, it is injective on `X`{.Agda}, and every member of `πX`{.Agda} is the image of a member of `X`{.Agda}. An isomorphism of structures preserves satisfaction.

The module `IsoInv`{.Agda} proves this for any map `p`{.Agda} with these properties, by the transfer module. The module `CollapseIso`{.Agda} then supplies the properties for the collapse of an extensional set.
<!--zh-->
## 满足关系在 Mostowski 塌缩下的不变性

集合 `X`{.Agda} 的 Mostowski 塌缩把 `X`{.Agda} 换成一个传递集 `πX`{.Agda}，并把 `X`{.Agda} 的每个成员 `x`{.Agda} 送到集合 `π x`{.Agda}。当 `X`{.Agda} 中在 `X`{.Agda} 内成员相同的两个成员必相等 (这由谓词 `isExt`{.Agda} 表达) 时，映射 `π`{.Agda} 是 `X`{.Agda} 上的成员关系与 `πX`{.Agda} 上的成员关系之间的[结构同构]{.term-ref #structure-isomorphism}。它保持并反映成员关系，在 `X`{.Agda} 上单射，并且 `πX`{.Agda} 的每个成员都是 `X`{.Agda} 的某个成员的像。结构同构保持满足关系。

模块 `IsoInv`{.Agda} 借助传递模块，对具有这些性质的任意映射 `p`{.Agda} 证明这一点。模块 `CollapseIso`{.Agda} 再对外延集合的塌缩提供这些性质。
<!--ja-->
## Mostowski 崩壊のもとでの充足関係の不変性

集合 `X`{.Agda} の Mostowski 崩壊は、`X`{.Agda} を推移的集合 `πX`{.Agda} に置き換え、`X`{.Agda} の各要素 `x`{.Agda} を集合 `π x`{.Agda} に送る。`X`{.Agda} の二つの要素が `X`{.Agda} の内部で同じ要素をもつなら等しいとき (これを述語 `isExt`{.Agda} が表す)、写像 `π`{.Agda} は `X`{.Agda} 上の所属と `πX`{.Agda} 上の所属の間の[構造の同型]{.term-ref #structure-isomorphism}である。それは所属を保存し反映し、`X`{.Agda} 上で単射であり、`πX`{.Agda} のどの要素も `X`{.Agda} のある要素の像である。構造の同型は充足関係を保つ。

モジュール `IsoInv`{.Agda} は、これらの性質をもつ任意の写像 `p`{.Agda} について、移送のモジュールによってこれを証明する。モジュール `CollapseIso`{.Agda} は、外延的な集合の崩壊についてこれらの性質を供給する。
<!--/-->

<!--en-->
The module `IsoInv`{.Agda} takes two sets `M`{.Agda} and `PM`{.Agda}, a map `p`{.Agda} on sets, and five hypotheses. The hypothesis `p∈`{.Agda} says that `p`{.Agda} sends the members of `M`{.Agda} to members of `PM`{.Agda}. The hypotheses `iso-fwd`{.Agda} and `iso-bwd`{.Agda} say that between members of `M`{.Agda}, `p`{.Agda} preserves and reflects membership. The hypothesis `p-inj`{.Agda} says that `p`{.Agda} is injective on `M`{.Agda}, and `surj`{.Agda} says that every member of `PM`{.Agda} is, in the sheaf existential, the image of a member of `M`{.Agda}.
<!--zh-->
模块 `IsoInv`{.Agda} 接收两个集合 `M`{.Agda} 与 `PM`{.Agda}、集合上的一个映射 `p`{.Agda}，以及五条假设。假设 `p∈`{.Agda} 说 `p`{.Agda} 把 `M`{.Agda} 的成员送到 `PM`{.Agda} 的成员。假设 `iso-fwd`{.Agda} 与 `iso-bwd`{.Agda} 说在 `M`{.Agda} 的成员之间 `p`{.Agda} 保持并反映成员关系。假设 `p-inj`{.Agda} 说 `p`{.Agda} 在 `M`{.Agda} 上单射，`surj`{.Agda} 说 `PM`{.Agda} 的每个成员在层化存在量化中是 `M`{.Agda} 的某个成员的像。
<!--ja-->
モジュール `IsoInv`{.Agda} は二つの集合 `M`{.Agda} と `PM`{.Agda}、集合上の写像 `p`{.Agda}、そして五つの仮定を受け取る。仮定 `p∈`{.Agda} は、`p`{.Agda} が `M`{.Agda} の要素を `PM`{.Agda} の要素に送ることを述べる。仮定 `iso-fwd`{.Agda} と `iso-bwd`{.Agda} は、`M`{.Agda} の要素の間で `p`{.Agda} が所属を保存し反映することを述べる。仮定 `p-inj`{.Agda} は `p`{.Agda} が `M`{.Agda} 上で単射であることを、`surj`{.Agda} は `PM`{.Agda} のどの要素も層化存在量化の意味で `M`{.Agda} の要素の像であることを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module IsoInv (M : S) (PM : S)
  (p : S → S)
  (p∈ : (x : S) → x ∈ᵗ M → p x ∈ᵗ PM)
  (iso-fwd : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → y ∈ᵗ x → p y ∈ᵗ p x)
  (iso-bwd : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → p y ∈ᵗ p x → y ∈ᵗ x)
  (p-inj : (x y : S) (x∈ : x ∈ᵗ M) (y∈ : y ∈ᵗ M) → p x ≡ p y → x ≡ y)
  (surj : (z : S) (z∈ : z ∈ᵗ PM) → ∥ Σ[ y ∶ S ] ((y ∈ᵗ M) × (p y ≡ z)) ∥♯[ ℓ ])
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`SM`{.Agda} `SPM`{.Agda})

- `SM`{.Agda} The carrier of the structure on `M`{.Agda}: the sets that belong to `M`{.Agda}, with their membership proofs.
- `SPM`{.Agda} The carrier of the structure on `PM`{.Agda}, in the same way.
<!--zh-->
**构造** (`SM`{.Agda} `SPM`{.Agda})

- `SM`{.Agda} `M`{.Agda} 上结构的载体：属于 `M`{.Agda} 的集合，附带成员关系的证明。
- `SPM`{.Agda} `PM`{.Agda} 上结构的载体，同样如此。
<!--ja-->
**構成** (`SM`{.Agda} `SPM`{.Agda})

- `SM`{.Agda} `M`{.Agda} 上の構造の台。`M`{.Agda} に属する集合に所属の証明を添えたもの。
- `SPM`{.Agda} `PM`{.Agda} 上の構造の台。同様である。
<!--/-->

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᵗ M)

  SPM : Type (ℓ-suc ℓ)
  SPM = Σ[ x ∶ S ] (x ∈ᵗ PM)
```

<!--en-->
**Definition** (`g`{.Agda}) The map `p`{.Agda} lifts to the carriers. It applies `p`{.Agda} to the underlying set and pairs the result with its membership in `PM`{.Agda}, which `p∈`{.Agda} supplies.
<!--zh-->
**定义** (`g`{.Agda}) 映射 `p`{.Agda} 提升到载体上。它对底层集合施用 `p`{.Agda}，并把结果与它属于 `PM`{.Agda} 的证明配成对，后者由 `p∈`{.Agda} 提供。
<!--ja-->
**定義** (`g`{.Agda}) 写像 `p`{.Agda} は台へ持ち上がる。基礎の集合に `p`{.Agda} を適用し、結果を `PM`{.Agda} への所属の証明と対にする。後者は `p∈`{.Agda} が供給する。
<!--/-->

```agda
  g : SM → SPM
  g m = p (m .fst) , p∈ (m .fst) (m .snd)
```

<!--en-->
The satisfaction relations of the two structures are brought in as before. For the structure on `M`{.Agda} they are written `_⊨ᵐ_`{.Agda} and `⟦_⟧ᵐ`{.Agda}, and for the structure on `PM`{.Agda} `_⊨ᵖᵐ_`{.Agda} and `⟦_⟧ᵖᵐ`{.Agda}. The two modules are opened publicly, so that users of `IsoInv`{.Agda} can state satisfaction in them.
<!--zh-->
两个结构的满足关系像前面一样引入。对 `M`{.Agda} 上的结构，它们记作 `_⊨ᵐ_`{.Agda} 与 `⟦_⟧ᵐ`{.Agda}；对 `PM`{.Agda} 上的结构，记作 `_⊨ᵖᵐ_`{.Agda} 与 `⟦_⟧ᵖᵐ`{.Agda}。这两个模块是公开打开的，使 `IsoInv`{.Agda} 的使用者可以在其中陈述满足关系。
<!--ja-->
二つの構造の充足関係は、前と同じように導入する。`M`{.Agda} 上の構造では `_⊨ᵐ_`{.Agda} と `⟦_⟧ᵐ`{.Agda}、`PM`{.Agda} 上の構造では `_⊨ᵖᵐ_`{.Agda} と `⟦_⟧ᵖᵐ`{.Agda} と書く。二つのモジュールは公開して開かれ、`IsoInv`{.Agda} を使う側がその中で充足関係を述べられるようにする。
<!--/-->

```agda
  module SemM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ M) .fst)) (sheafTruth SM) using ( module At )
  module SemPM = FOL.Semantics (𝒮ᵥ ↾ (λ x → (x ∈ PM) .fst)) (sheafTruth SPM) using ( module At )
  open module Mse = SemM.At SM id public renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
  open module Pse = SemPM.At SPM id public renaming ( _⊨_ to _⊨ᵖᵐ_ ; ⟦_⟧ to ⟦_⟧ᵖᵐ )
```

<!--en-->
**Lemma** (`surj'`{.Agda}) The surjectivity hypothesis lifts to the carriers: every element `p'`{.Agda} of `SPM`{.Agda} is, in the sheaf existential, the image under `g`{.Agda} of an element of `SM`{.Agda}. The equality of the underlying sets lifts to an equality of the pairs, because membership in `PM`{.Agda} is a proposition.
<!--zh-->
**引理** (`surj'`{.Agda}) 满射假设提升到载体上：`SPM`{.Agda} 的每个元素 `p'`{.Agda} 在层化存在量化中是 `SM`{.Agda} 的某个元素在 `g`{.Agda} 下的像。底层集合的相等提升为对的相等，因为属于 `PM`{.Agda} 是命题。
<!--ja-->
**補題** (`surj'`{.Agda}) 全射性の仮定は台に持ち上がる。`SPM`{.Agda} のどの要素 `p'`{.Agda} も、層化存在量化の意味で `SM`{.Agda} のある要素の `g`{.Agda} による像である。基礎の集合の等式は、`PM`{.Agda} への所属が命題なので、対の等式に持ち上がる。
<!--/-->

```agda
  surj' : (p' : SPM) → ∥ Σ[ q ∶ SM ] (g q ≡ p') ∥♯[ ℓ ]
  surj' (z , z∈) = map♯ (λ t → (t .fst , t .snd .fst) , Σ≡Prop (λ w → (w ∈ PM) .fst .snd) (t .snd .snd)) (surj z z∈)
```

<!--en-->
The transfer module is instantiated at the class of the members of `M`{.Agda} and the set `PM`{.Agda}.
<!--zh-->
传递模块在 `M`{.Agda} 的成员所成的类与集合 `PM`{.Agda} 上实例化。
<!--ja-->
移送のモジュールを、`M`{.Agda} の要素のクラスと集合 `PM`{.Agda} で具体化する。
<!--/-->

```agda
  module Tr = SatTransfer (λ x → (x ∈ M) .fst) PM
```

<!--en-->
The three hypotheses of `Along`{.Agda} for the map `g`{.Agda} are proved in a private block. Applying `p`{.Agda} commutes with the lookup of variables, which is shown by induction on the position.
<!--zh-->
`Along`{.Agda} 对映射 `g`{.Agda} 的三条假设在一个私有块中证明。施用 `p`{.Agda} 与变元的查取交换，这对位置归纳即得。
<!--ja-->
映す写像 `g`{.Agda} についての `Along`{.Agda} の三つの仮定は、プライベートブロックで証明する。`p`{.Agda} の適用は変数の参照と可換であり、これは位置についての帰納法で示される。
<!--/-->

```agda
  private
    lookup-g : {n : ℕ} (i : Fin n) (δ : Vec SM n) → p ((lookup i δ) .fst) ≡ (lookup i (map g δ)) .fst
    lookup-g zero    (m ∷ δ) = refl
    lookup-g (suc i) (m ∷ δ) = lookup-g i δ
```

<!--en-->
**Lemma** (`tm-agree`{.Agda}) Applying `p`{.Agda} to the value of a term at an environment of `M`{.Agda} gives the value of the mapped term at the mapped environment. **Proof** A constant is its own value, and a variable is looked up in the environment, which is the lookup lemma.
<!--zh-->
**引理** (`tm-agree`{.Agda}) 对词项在 `M`{.Agda} 的环境处的值施用 `p`{.Agda}，得到映射后的词项在映射后的环境处的值。**证明** 常元就是它自己的值，变元则在环境中查取，这就是上面的查取引理。
<!--ja-->
**補題** (`tm-agree`{.Agda}) 項の `M`{.Agda} の環境での値に `p`{.Agda} を適用すると、写した項の、写した環境での値が得られる。**証明** 定数はそれ自身が値であり、変数は環境から参照されるので、上の参照の補題である。
<!--/-->

```agda
    tm-agree : {n : ℕ} (t : Term SM n) (δ : Vec SM n) → p ((⟦ t ⟧ᵐ δ) .fst) ≡ (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst
    tm-agree (con m) δ = refl
    tm-agree (var i) δ = lookup-g i δ
```

<!--en-->
**Lemma** (`at∈`{.Agda}) Membership atoms agree. The two truth values are equal as soon as the underlying types are logically equivalent. **Proof** The membership of the values of two terms in `M`{.Agda} and the membership of their images in `PM`{.Agda} are equivalent by `iso-fwd`{.Agda} and `iso-bwd`{.Agda}, once the images are identified with the values of the mapped terms by `tm-agree`{.Agda}.
<!--zh-->
**引理** (`at∈`{.Agda}) 成员关系原子一致。底层类型逻辑等价就足以使两个真值相等。**证明** 两个词项的值在 `M`{.Agda} 中的成员关系，与它们的像在 `PM`{.Agda} 中的成员关系，由 `iso-fwd`{.Agda} 与 `iso-bwd`{.Agda} 等价，条件是先用 `tm-agree`{.Agda} 把像与映射后词项的值等同起来。
<!--ja-->
**補題** (`at∈`{.Agda}) 所属の原子は一致する。基礎型が論理的に同値であれば、二つの真理値は等しい。**証明** 二つの項の値の `M`{.Agda} での所属と、それらの像の `PM`{.Agda} での所属は、`iso-fwd`{.Agda} と `iso-bwd`{.Agda} により同値である。ただし先に `tm-agree`{.Agda} で像を写した項の値と同一視しておく。
<!--/-->

```agda
    at∈ : (n : ℕ) (t u : Term SM n) (δ : Vec SM n) → (δ ⊨ᵐ (t ∈̇ u)) ≡ (map g δ ⊨ᵖᵐ mapFo g (t ∈̇ u))
    at∈ n t u δ = Ω♯⁺≡
```

<!--en-->
Forward, the preservation of membership `iso-fwd`{.Agda} gives the membership of the images, and the two term identifications `tm-agree`{.Agda} move it to the values of the mapped terms.
<!--zh-->
正向时，成员关系的保持 `iso-fwd`{.Agda} 给出像的成员关系，两个词项的等同 `tm-agree`{.Agda} 把它移到映射后词项的值上。
<!--ja-->
順方向では、所属の保存 `iso-fwd`{.Agda} が像の所属を与え、二つの項の同一視 `tm-agree`{.Agda} がそれを写した項の値の所属に移す。
<!--/-->

```agda
      (λ h → subst (λ z → (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst ∈ᵗ z) (tm-agree u δ)
        (subst (_∈ᵗ p ((⟦ u ⟧ᵐ δ) .fst)) (tm-agree t δ)
          (iso-fwd ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .snd) ((⟦ t ⟧ᵐ δ) .snd) h)))
```

<!--en-->
Backward, the two identifications move the membership of the mapped values back to the images, and the reflection of membership `iso-bwd`{.Agda} returns the membership of the original values.
<!--zh-->
反向时，两个等同把映射后值的成员关系移回像上，成员关系的反映 `iso-bwd`{.Agda} 再给回原来的值的成员关系。
<!--ja-->
逆方向では、二つの同一視が、写した値の所属を像の所属に戻し、所属の反映 `iso-bwd`{.Agda} が元の値の所属を返す。
<!--/-->

```agda
      (λ h → iso-bwd ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .snd) ((⟦ t ⟧ᵐ δ) .snd)
        (subst (λ z → p ((⟦ t ⟧ᵐ δ) .fst) ∈ᵗ z) (sym (tm-agree u δ))
          (subst (_∈ᵗ (⟦ mapTm g u ⟧ᵖᵐ (map g δ)) .fst) (sym (tm-agree t δ)) h)))
```

<!--en-->
**Lemma** (`at≐`{.Agda}) Equality atoms agree. **Proof** Forward, applying `p`{.Agda} to an equality of values, by `cong`{.Agda}, and moving both sides to the values of the mapped terms by `tm-agree`{.Agda}, gives the equality of the mapped values. Backward, the equality of images is brought back along the same identifications, and the injectivity `p-inj`{.Agda} recovers the equality of the original values.
<!--zh-->
**引理** (`at≐`{.Agda}) 相等原子一致。**证明** 正向时，对值的等式用 `cong`{.Agda} 施用 `p`{.Agda}，再借 `tm-agree`{.Agda} 把两边移到映射后词项的值上，得到映射后值的等式。反向时，沿同样的等同把像的等式带回，单射性 `p-inj`{.Agda} 恢复原来值的等式。
<!--ja-->
**補題** (`at≐`{.Agda}) 等号の原子は一致する。**証明** 順方向では、値の等式に `cong`{.Agda} で `p`{.Agda} を適用し、`tm-agree`{.Agda} で両辺を写した項の値に移して、写した値の等式を得る。逆方向では、像の等式を同じ同一視に沿って戻し、単射性 `p-inj`{.Agda} が元の値の等式を回復する。
<!--/-->

```agda
    at≐ : (n : ℕ) (t u : Term SM n) (δ : Vec SM n) → (δ ⊨ᵐ (t ≐ u)) ≡ (map g δ ⊨ᵖᵐ mapFo g (t ≐ u))
    at≐ n t u δ = Ω♯⁺≡
```

<!--en-->
The forward direction is the application of `p`{.Agda} to the equality, transported to the mapped terms.
<!--zh-->
正向是把 `p`{.Agda} 施用于等式，再传递到映射后的词项上。
<!--ja-->
順方向は、等式への `p`{.Agda} の適用であり、それを写した項へ移す。
<!--/-->

```agda
      (λ h → subst (λ z → z ≡ (⟦ mapTm g u ⟧ᵖᵐ (map g δ)) .fst) (tm-agree t δ)
        (subst (λ z → p ((⟦ t ⟧ᵐ δ) .fst) ≡ z) (tm-agree u δ) (cong p h)))
```

<!--en-->
The backward direction first brings the equality back to the images and then uses injectivity.
<!--zh-->
反向先把等式带回像上，再使用单射性。
<!--ja-->
逆方向は、まず等式を像に戻し、それから単射性を使う。
<!--/-->

```agda
      (λ h → p-inj ((⟦ t ⟧ᵐ δ) .fst) ((⟦ u ⟧ᵐ δ) .fst) ((⟦ t ⟧ᵐ δ) .snd) ((⟦ u ⟧ᵐ δ) .snd)
        (subst (λ z → z ≡ p ((⟦ u ⟧ᵐ δ) .fst)) (sym (tm-agree t δ))
          (subst (λ z → (⟦ mapTm g t ⟧ᵖᵐ (map g δ)) .fst ≡ z) (sym (tm-agree u δ)) h)))
```

<!--en-->
**Lemma** (`wit`{.Agda}) The witness principle holds for `g`{.Agda}. **Proof** Suppose the target satisfies an existential formula at the mapped environment. Eliminating the sheaf existential gives a target element `u`{.Agda} satisfying the matrix. By `surj'`{.Agda}, `u`{.Agda} is, in the sheaf existential, the image of a source element.
<!--zh-->
**引理** (`wit`{.Agda}) `g`{.Agda} 满足见证原理。**证明** 设目标在映射后的环境处满足一条存在公式。消去层化存在量化，得到满足矩阵的目标元素 `u`{.Agda}。由 `surj'`{.Agda}，`u`{.Agda} 在层化存在量化中是某个源元素的像。
<!--ja-->
**補題** (`wit`{.Agda}) 証人の原理は `g`{.Agda} について成り立つ。**証明** 目標が写した環境で存在論理式を満たすとする。層化存在量化を除去すると、母式を満たす目標の要素 `u`{.Agda} が得られる。`surj'`{.Agda} により、`u`{.Agda} は層化存在量化の意味で源のある要素の像である。
<!--/-->

```agda
    wit : Tr.Witness g
    wit n ψ δ h = bind♯ h λ u → map♯
```

<!--en-->
That source element is the witness. The satisfaction of the matrix at `u`{.Agda} is transported along the identification of `u`{.Agda} with the image of the witness.
<!--zh-->
这个源元素就是见证。矩阵在 `u`{.Agda} 处的满足关系，沿 `u`{.Agda} 与见证的像的等同传递。
<!--ja-->
その源の要素が証人である。母式の `u`{.Agda} での充足は、`u`{.Agda} と証人の像の同一視に沿って移される。
<!--/-->

```agda
      (λ v → v .fst , subst (λ z → ⟨ (z ∷ map g δ) ⊨ᵖᵐ mapFo g ψ ⟩♯) (sym (v .snd)) (u .snd))
      (surj' (u .fst))
```

<!--en-->
**Lemma** (`agree`{.Agda}) The map `g`{.Agda} agrees with satisfaction. This is `Along.agree`{.Agda}, applied to the three hypotheses just proved.
<!--zh-->
**引理** (`agree`{.Agda}) 映射 `g`{.Agda} 与满足关系一致。这是把 `Along.agree`{.Agda} 用于刚刚证明的三条假设。
<!--ja-->
**補題** (`agree`{.Agda}) 写像 `g`{.Agda} は充足関係と一致する。これは、いま証明した三つの仮定に `Along.agree`{.Agda} を適用したものである。
<!--/-->

```agda
  agree : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → (δ ⊨ᵐ φ) ≡ (map g δ ⊨ᵖᵐ mapFo g φ)
  agree = Tr.Along.agree g at∈ at≐ wit
```

<!--en-->
**Construction** (`iso-inv`{.Agda} `iso-inv-bwd`{.Agda}) The agreement gives the two transfer maps for satisfaction.

- `iso-inv`{.Agda} Satisfaction in the structure on `M`{.Agda} carries over to satisfaction of the mapped formula at the mapped environment in the structure on `PM`{.Agda}.
- `iso-inv-bwd`{.Agda} The converse.
<!--zh-->
**构造** (`iso-inv`{.Agda} `iso-inv-bwd`{.Agda}) 一致性给出满足关系的两个传递映射。

- `iso-inv`{.Agda} `M`{.Agda} 上结构中的满足关系，传到 `PM`{.Agda} 上结构中映射后公式在映射后环境处的满足关系。
- `iso-inv-bwd`{.Agda} 反方向。
<!--ja-->
**構成** (`iso-inv`{.Agda} `iso-inv-bwd`{.Agda}) 一致から、充足関係についての二つの移送写像が得られる。

- `iso-inv`{.Agda} `M`{.Agda} 上の構造での充足は、`PM`{.Agda} 上の構造での、写した論理式の写した環境での充足に移る。
- `iso-inv-bwd`{.Agda} その逆である。
<!--/-->

```agda
  iso-inv : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → ⟨ δ ⊨ᵐ φ ⟩♯ → ⟨ map g δ ⊨ᵖᵐ mapFo g φ ⟩♯
  iso-inv n φ δ = subst ⟨_⟩♯ (agree n φ δ)

  iso-inv-bwd : (n : ℕ) (φ : Formula SM n) (δ : Vec SM n) → ⟨ map g δ ⊨ᵖᵐ mapFo g φ ⟩♯ → ⟨ δ ⊨ᵐ φ ⟩♯
  iso-inv-bwd n φ δ = subst ⟨_⟩♯ (sym (agree n φ δ))
```

</div>
</details>

<!--en-->
The module `CollapseIso`{.Agda} takes an extensional set `X`{.Agda}. The collapse of `X`{.Agda} gives it the five properties that `IsoInv`{.Agda} asks for, and the module collects them as its own definitions.
<!--zh-->
模块 `CollapseIso`{.Agda} 接收一个外延集合 `X`{.Agda}。`X`{.Agda} 的塌缩使它具有 `IsoInv`{.Agda} 所要求的五条性质，模块把它们收集成自己的定义。
<!--ja-->
モジュール `CollapseIso`{.Agda} は外延的な集合 `X`{.Agda} を受け取る。`X`{.Agda} の崩壊は、`IsoInv`{.Agda} が求める五つの性質を与え、モジュールはそれらを自身の定義として集める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module CollapseIso (X : S) (Xext : isExt X) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The collapse `Collapse X`{.Agda} provides the map `π`{.Agda}, the image `πX`{.Agda} with its introduction and member-description rules, and, for an extensional `X`{.Agda}, the isomorphism `iso`{.Agda} and the injectivity `π-inj`{.Agda}.
<!--zh-->
塌缩 `Collapse X`{.Agda} 提供映射 `π`{.Agda}、像 `πX`{.Agda} 及其引入规则与成员描述规则，并且对外延的 `X`{.Agda} 提供同构 `iso`{.Agda} 与单射性 `π-inj`{.Agda}。
<!--ja-->
崩壊 `Collapse X`{.Agda} は、写像 `π`{.Agda}、像 `πX`{.Agda} とその導入規則および要素の記述規則を与え、`X`{.Agda} が外延的なら、同型 `iso`{.Agda} と単射性 `π-inj`{.Agda} も与える。
<!--/-->

```agda
  module C = Collapse X using ( module InjExt; π; πX; πX-intro; πX-member )
  module CI = C.InjExt Xext using ( iso; π-inj )
```

<!--en-->
**Construction** (`PM`{.Agda} `p`{.Agda})

- `PM`{.Agda} The target set is the collapse image `πX`{.Agda}, whose members are the collapse values of the members of `X`{.Agda}.
- `p`{.Agda} The map is the collapse `π`{.Agda}.
<!--zh-->
**构造** (`PM`{.Agda} `p`{.Agda})

- `PM`{.Agda} 目标集合是塌缩像 `πX`{.Agda}，它的成员是 `X`{.Agda} 的成员的塌缩值。
- `p`{.Agda} 映射是塌缩 `π`{.Agda}。
<!--ja-->
**構成** (`PM`{.Agda} `p`{.Agda})

- `PM`{.Agda} 目標の集合は崩壊像 `πX`{.Agda} で、その要素は `X`{.Agda} の要素の崩壊値である。
- `p`{.Agda} 写像は崩壊 `π`{.Agda} である。
<!--/-->

```agda
  PM : S
  PM = C.πX

  p : S → S
  p = C.π
```

<!--en-->
**Lemma** (`p∈`{.Agda}) The collapse sends a member of `X`{.Agda} to a member of `πX`{.Agda}. This is the introduction rule `πX-intro`{.Agda} of the image.
<!--zh-->
**引理** (`p∈`{.Agda}) 塌缩把 `X`{.Agda} 的成员送到 `πX`{.Agda} 的成员。这就是像的引入规则 `πX-intro`{.Agda}。
<!--ja-->
**補題** (`p∈`{.Agda}) 崩壊は `X`{.Agda} の要素を `πX`{.Agda} の要素に送る。これは像の導入規則 `πX-intro`{.Agda} である。
<!--/-->

```agda
  p∈ : (x : S) → x ∈ᵗ X → p x ∈ᵗ PM
  p∈ = C.πX-intro
```

<!--en-->
**Lemma** (`iso-fwd`{.Agda}) Membership is preserved: if `y`{.Agda} is a member of `x`{.Agda} and both lie in `X`{.Agda}, then the collapse of `y`{.Agda} is a member of the collapse of `x`{.Agda}. This is the first component of the isomorphism.
<!--zh-->
**引理** (`iso-fwd`{.Agda}) 成员关系被保持：若 `y`{.Agda} 是 `x`{.Agda} 的成员且二者都在 `X`{.Agda} 中，则 `y`{.Agda} 的塌缩是 `x`{.Agda} 的塌缩的成员。这是同构的第一个分量。
<!--ja-->
**補題** (`iso-fwd`{.Agda}) 所属は保存される。`y`{.Agda} が `x`{.Agda} の要素で、どちらも `X`{.Agda} に属するなら、`y`{.Agda} の崩壊は `x`{.Agda} の崩壊の要素である。これは同型の第一成分である。
<!--/-->

```agda
  iso-fwd : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → y ∈ᵗ x → p y ∈ᵗ p x
  iso-fwd x y x∈ y∈ = CI.iso x y x∈ y∈ .fst
```

<!--en-->
**Lemma** (`iso-bwd`{.Agda}) Membership is reflected: a membership between collapse values comes from a membership in `X`{.Agda}. This is the second component of the isomorphism.
<!--zh-->
**引理** (`iso-bwd`{.Agda}) 成员关系被反映：塌缩值之间的成员关系来自 `X`{.Agda} 中的成员关系。这是同构的第二个分量。
<!--ja-->
**補題** (`iso-bwd`{.Agda}) 所属は反映される。崩壊値の間の所属は `X`{.Agda} での所属から来る。これは同型の第二成分である。
<!--/-->

```agda
  iso-bwd : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → p y ∈ᵗ p x → y ∈ᵗ x
  iso-bwd x y x∈ y∈ = CI.iso x y x∈ y∈ .snd
```

<!--en-->
**Lemma** (`p-inj`{.Agda}) The collapse is injective on `X`{.Agda}: two members with the same collapse are equal. This is where the extensionality of `X`{.Agda} is used.
<!--zh-->
**引理** (`p-inj`{.Agda}) 塌缩在 `X`{.Agda} 上单射：塌缩相同的两个成员相等。外延性正是在这里用到。
<!--ja-->
**補題** (`p-inj`{.Agda}) 崩壊は `X`{.Agda} 上で単射である。崩壊が同じ二つの要素は等しい。`X`{.Agda} の外延性が使われるのはここである。
<!--/-->

```agda
  p-inj : (x y : S) (x∈ : x ∈ᵗ X) (y∈ : y ∈ᵗ X) → p x ≡ p y → x ≡ y
  p-inj = CI.π-inj
```

<!--en-->
**Lemma** (`surj`{.Agda}) Every member of `πX`{.Agda} is, in the sheaf existential, the collapse of a member of `X`{.Agda}. This is the member-description rule `πX-member`{.Agda} of the image.
<!--zh-->
**引理** (`surj`{.Agda}) `πX`{.Agda} 的每个成员在层化存在量化中是 `X`{.Agda} 的某个成员的塌缩。这就是像的成员描述规则 `πX-member`{.Agda}。
<!--ja-->
**補題** (`surj`{.Agda}) `πX`{.Agda} のどの要素も、層化存在量化の意味で `X`{.Agda} のある要素の崩壊である。これは像の要素の記述規則 `πX-member`{.Agda} である。
<!--/-->

```agda
  surj : (z : S) (z∈ : z ∈ᵗ PM) → ∥ Σ[ y ∶ S ] ((y ∈ᵗ X) × (p y ≡ z)) ∥♯[ ℓ ]
  surj = C.πX-member
```

<!--en-->
**Theorem** (`I`{.Agda}) The satisfaction of formulas is invariant under the collapse. The module `IsoInv`{.Agda}, applied to the five properties, gives the maps `iso-inv`{.Agda} and `iso-inv-bwd`{.Agda}, together with the carriers, the lifted map `g`{.Agda} and the two satisfaction relations, which the module exports.
<!--zh-->
**定理** (`I`{.Agda}) 公式的满足关系在塌缩下不变。模块 `IsoInv`{.Agda} 用于这五条性质，给出映射 `iso-inv`{.Agda} 与 `iso-inv-bwd`{.Agda}，以及载体、提升后的映射 `g`{.Agda} 和两个满足关系，本模块把它们导出。
<!--ja-->
**定理** (`I`{.Agda}) 論理式の充足関係は崩壊のもとで不変である。モジュール `IsoInv`{.Agda} を五つの性質に適用すると、写像 `iso-inv`{.Agda} と `iso-inv-bwd`{.Agda}、さらに台、持ち上げた写像 `g`{.Agda}、二つの充足関係が得られ、このモジュールがそれらを導出する。
<!--/-->

```agda
  module I = IsoInv X PM p p∈ iso-fwd iso-bwd p-inj surj
    using ( SM; SPM; g; surj'; iso-inv; iso-inv-bwd; _⊨ᵐ_; _⊨ᵖᵐ_; ⟦_⟧ᵐ; ⟦_⟧ᵖᵐ )
```

</div>
</details>

<!--en-->
## The hull is an elementary substructure

The Tarski–Vaught test reduces the elementarity of the hull to the following. Let the stage satisfy an existential formula `∃̇ ψ`{.Agda} at the image of an environment `δ`{.Agda} of hull elements. Then, in the sheaf existential, some element of the hull satisfies `ψ`{.Agda} there. The hull is closed under least witnesses of parameter-free formulas (`closed`{.Agda}), and the formula `ψ`{.Agda} is over constants that are elements of the hull. The constants have to become parameters first. Parameter abstraction replaces each constant occurrence by a new variable, producing a parameter-free formula `absFo ψ`{.Agda} whose environment is `δ`{.Agda} followed by the list of the constants. Every element of the hull is the value of a code, so this environment is named by codes, and closure under least witnesses applies.

The module `HullElemDown`{.Agda} carries this out, for the same data as the module `Hull`{.Agda}: an ordinal `α`{.Agda}, a starting set `X`{.Agda} in the stage, and `∅ ∈ α`{.Agda}.
<!--zh-->
## 壳是初等子结构

塔斯基-沃特判别准则把壳的初等性归结为下面的陈述。设[层]{.term-ref #stage}在壳的元素的环境 `δ`{.Agda} 的像处满足存在公式 `∃̇ ψ`{.Agda}，那么在层化存在量化中，壳里有某个元素在那里满足 `ψ`{.Agda}。壳对无参公式的最小见证封闭 (`closed`{.Agda})，而公式 `ψ`{.Agda} 的常元是壳的元素，所以必须先让常元变成参数。参数抽象把每个常元的出现替换为一个新变元，得到无参公式 `absFo ψ`{.Agda}，它的环境是 `δ`{.Agda} 后接常元的列表。壳的每个元素都是某个码的值，所以这个环境可以由码命名，于是可以使用对最小见证的封闭。

模块 `HullElemDown`{.Agda} 对与模块 `Hull`{.Agda} 相同的资料完成这件事：序数 `α`{.Agda}、[层]{.term-ref #stage}中的起始集合 `X`{.Agda}，以及 `∅ ∈ α`{.Agda}。
<!--ja-->
## 包は初等部分構造である

タルスキ-ヴォート判定法は、包の初等性を次の主張に帰着させる。段階が、包の要素の環境 `δ`{.Agda} の像で存在論理式 `∃̇ ψ`{.Agda} を満たすなら、層化存在量化の中で、包のある要素がそこで `ψ`{.Agda} を満たす。包はパラメータをもたない論理式の最小の証人について閉じている (`closed`{.Agda}) が、論理式 `ψ`{.Agda} の定数は包の要素なので、まず定数をパラメータにしなければならない。パラメータ抽象は定数の各出現を新しい変数で置き換え、パラメータをもたない論理式 `absFo ψ`{.Agda} を作る。その環境は、`δ`{.Agda} に定数のリストが続くものである。包のどの要素もある符号の値なので、この環境は符号で名指しでき、最小の証人についての閉性が使える。

モジュール `HullElemDown`{.Agda} は、モジュール `Hull`{.Agda} と同じデータについてこれを行う。順序数 `α`{.Agda}、段階の中の始集合 `X`{.Agda}、そして `∅ ∈ α`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullElemDown (α : S) (ordα : IsOrd α)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The stage module `AtStage`{.Agda} and the hull module `Hull`{.Agda} are instantiated at the data.
<!--zh-->
[层]{.term-ref #stage}模块 `AtStage`{.Agda} 与壳模块 `Hull`{.Agda} 在这些资料上实例化。
<!--ja-->
段階のモジュール `AtStage`{.Agda} と包のモジュール `Hull`{.Agda} をこのデータで具体化し。
<!--/-->

```agda
  module ASt = AtStage α ordα using ( module AbsL; module AtM; module Hull; SL )
  module H = ASt.Hull X X⊆L ∅∈α using ( module T; Hull⊆L; hull-member )
```

<!--en-->
**Definition** (`M`{.Agda}) The set `M`{.Agda} is the hull of `X`{.Agda}: the set `Hull`{.Agda} of the term algebra at the stage.
<!--zh-->
**定义** (`M`{.Agda}) 集合 `M`{.Agda} 是 `X`{.Agda} 的壳，即项代数在该[层]{.term-ref #stage}上的集合 `Hull`{.Agda}。
<!--ja-->
**定義** (`M`{.Agda}) 集合 `M`{.Agda} は `X`{.Agda} の包、すなわち段階での項代数の集合 `Hull`{.Agda} である。
<!--/-->
```agda
  M : S
  M = H.T.Hull
```

<!--en-->
The substructure module `AtM`{.Agda} is instantiated at the hull, with the proof `Hull⊆L`{.Agda} that it lies in the stage. This gives the carrier `SM`{.Agda}, the inclusion `inL`{.Agda}, the notion `Elementary`{.Agda}, the test `TV→elem`{.Agda} and the satisfaction of the hull, written `_⊨_`{.Agda}.
<!--zh-->
子结构模块 `AtM`{.Agda} 在壳上实例化，所用的证明是壳含于该[层]{.term-ref #stage}的 `Hull⊆L`{.Agda}。这样就得到载体 `SM`{.Agda}、包含映射 `inL`{.Agda}、概念 `Elementary`{.Agda}、判别准则 `TV→elem`{.Agda}，以及壳的满足关系，记作 `_⊨_`{.Agda}。
<!--ja-->
部分構造のモジュール `AtM`{.Agda} を包で具体化する。包が段階に含まれることの証明 `Hull⊆L`{.Agda} を使う。これで台 `SM`{.Agda}、包含 `inL`{.Agda}、概念 `Elementary`{.Agda}、判定法 `TV→elem`{.Agda}、そして包の充足関係 `_⊨_`{.Agda} が得られる。
<!--/-->

```agda
  module A = ASt.AtM M H.Hull⊆L using ( Elementary; SM; module SemM; TV→elem; inL )
  module Mse = A.SemM.At A.SM id using ( _⊨_ )
```

<!--en-->
**Lemma** (`codeOf`{.Agda}) Every element `q`{.Agda} of the carrier of the hull is named by a code, in the sheaf existential. Membership in the hull gives a code whose value is the underlying set, and the identification of the values is promoted to an identification of the elements of the stage carrier, because membership in the stage is a proposition.
<!--zh-->
**引理** (`codeOf`{.Agda}) 壳的载体中的每个元素 `q`{.Agda} 在层化存在量化中由某个码命名。属于壳给出一个码，它的值是底层集合；由于属于该[层]{.term-ref #stage}是命题，值的等同被提升为[层]{.term-ref #stage}的载体元素的等同。
<!--ja-->
**補題** (`codeOf`{.Agda}) 包の台のどの要素 `q`{.Agda} も、層化存在量化の意味である符号で名指される。包への所属は、値が基礎の集合である符号を与え、段階への所属が命題なので、値の同一視は段階の台の要素の同一視に持ち上がる。
<!--/-->

```agda
  codeOf : (q : A.SM) → ∥ Σ[ c ∶ H.T.Code ] (H.T.val c ≡ A.inL q) ∥♯[ ℓ ]
  codeOf q = map♯ (λ t → t .fst , Σ≡Prop (λ z → (z ∈ Lset α) .fst .snd) (t .snd)) (H.hull-member (q .fst) (q .snd))
```

<!--en-->
**Lemma** (`codeEnv`{.Agda}) The coding extends from single elements to environments: every environment of the hull is, in the sheaf existential, the image under `val`{.Agda} of a vector of codes. **Proof** By recursion on the environment. The empty environment is coded by the empty vector.
<!--zh-->
**引理** (`codeEnv`{.Agda}) 编码从单个元素推广到环境：壳的每个环境在层化存在量化中是一个码的向量在 `val`{.Agda} 下的像。**证明** 对环境递归。空环境由空向量编码。
<!--ja-->
**補題** (`codeEnv`{.Agda}) 符号化は一つの要素から環境へ拡張される。包のどの環境も、層化存在量化の意味で、符号のベクトルの `val`{.Agda} による像である。**証明** 環境についての再帰による。空の環境は空のベクトルで符号化される。
<!--/-->

```agda
  codeEnv : {n : ℕ} (δ : Vec A.SM n) → ∥ Σ[ ds ∶ Vec H.T.Code n ] (map H.T.val ds ≡ map A.inL δ) ∥♯[ ℓ ]
  codeEnv [] = ∣ [] , refl ∣♯
```

<!--en-->
For an environment with a head `q`{.Agda} and a tail `δ`{.Agda}, the two sheaf existentials, for the code of `q`{.Agda} and for the codes of `δ`{.Agda}, are combined by `bind♯`{.Agda} and `map♯`{.Agda}, and the extended vector of codes has the extended environment as its image.
<!--zh-->
对头为 `q`{.Agda}、尾为 `δ`{.Agda} 的环境，`q`{.Agda} 的码与 `δ`{.Agda} 的各码这两个层化存在量化用 `bind♯`{.Agda} 与 `map♯`{.Agda} 合并，扩张后的码向量的像就是扩张后的环境。
<!--ja-->
先頭が `q`{.Agda}、残りが `δ`{.Agda} の環境については、`q`{.Agda} の符号と `δ`{.Agda} の符号という二つの層化存在量化を `bind♯`{.Agda} と `map♯`{.Agda} で合わせ、拡張した符号のベクトルの像が拡張した環境になる。
<!--/-->

```agda
  codeEnv (q ∷ δ) = bind♯ (codeOf q) λ c →
    map♯ (λ ds → c .fst ∷ ds .fst , cong₂ _∷_ (c .snd) (ds .snd)) (codeEnv δ)
```

<!--en-->
**Lemma** (`inL-++`{.Agda}) The inclusion commutes with concatenation of environments. Thus the values of the free variables and the values of the constants can be coded as a single environment.
<!--zh-->
**引理** (`inL-++`{.Agda}) 包含映射与环境的拼接交换。于是自由变元的值与常元的值可以编码成同一个环境。
<!--ja-->
**補題** (`inL-++`{.Agda}) 包含は環境の連結と可換である。したがって自由変数の値と定数の値は、一つの環境として符号化できる。
<!--/-->

```agda
  inL-++ : {n m : ℕ} (δ : Vec A.SM n) (σ : Vec A.SM m) → map A.inL (δ ++ σ) ≡ map A.inL δ ++ map A.inL σ
  inL-++ [] σ = refl
  inL-++ (q ∷ δ) σ = cong (A.inL q ∷_) (inL-++ δ σ)
```

<!--en-->
**Lemma** (`tv`{.Agda}) The hull satisfies the Tarski–Vaught test. **Proof** Let `h`{.Agda} be the satisfaction of `∃̇ ψ`{.Agda} in the stage at the included environment. The environment of the abstracted formula, named `params`{.Agda}, is `δ`{.Agda} followed by the constants of `ψ`{.Agda}. By `codeEnv`{.Agda} it is coded by some vector of codes, and the rest of the proof is carried out for these codes.
<!--zh-->
**引理** (`tv`{.Agda}) 壳满足塔斯基-沃特判别准则。**证明** 设 `h`{.Agda} 是存在公式 `∃̇ ψ`{.Agda} 在[层]{.term-ref #stage}中包含后的环境处的满足关系。抽象后公式的环境，记作 `params`{.Agda}，是 `δ`{.Agda} 后接 `ψ`{.Agda} 的常元。由 `codeEnv`{.Agda}，它由某个码的向量编码，证明的其余部分针对这些码进行。
<!--ja-->
**補題** (`tv`{.Agda}) 包はタルスキ-ヴォート判定法を満たす。**証明** `h`{.Agda} を、存在論理式 `∃̇ ψ`{.Agda} の、包含した環境での段階における充足とする。抽象した論理式の環境 `params`{.Agda} は、`δ`{.Agda} に `ψ`{.Agda} の定数が続くものである。`codeEnv`{.Agda} により、それはある符号のベクトルで符号化され、証明の残りはこれらの符号について行う。
<!--/-->

```agda
  tv : (n : ℕ) (ψ : Formula A.SM (suc n)) (δ : Vec A.SM n)
     → ⟨ map A.inL δ ASt.AbsL.⊨ᵐ (mapFo A.inL (∃̇ ψ)) ⟩♯
     → ∥ Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯ ∥♯[ ℓ ]
  tv n ψ δ h = bind♯ (codeEnv params) takeEnvironment
    where
```

<!--en-->
The abstracted formula `bodyFo`{.Agda} replaces every constant occurrence of `ψ`{.Agda} by a new variable. It has no constants, and its arity is that of `ψ`{.Agda} increased by `countFo ψ`{.Agda}, the number of occurrences.
<!--zh-->
抽象后的公式 `bodyFo`{.Agda} 把 `ψ`{.Agda} 中每个常元的出现替换为新变元。它没有常元，元数是 `ψ`{.Agda} 的元数加上出现的次数 `countFo ψ`{.Agda}。
<!--ja-->
抽象した論理式 `bodyFo`{.Agda} は、`ψ`{.Agda} の定数のすべての出現を新しい変数で置き換えたものである。定数をもたず、そのアリティは `ψ`{.Agda} のアリティに出現の個数 `countFo ψ`{.Agda} を加えたものである。
<!--/-->

```agda
    bodyFo : Formula (⊥* {ℓ}) (suc (n + countFo ψ))
    bodyFo = absFo ψ
```

<!--en-->
The environment for `bodyFo`{.Agda} is `δ`{.Agda} followed by `constantsFo ψ`{.Agda}, the constants in the order of their occurrences. One vector carries the free variables and the parameters that the search needs.
<!--zh-->
`bodyFo`{.Agda} 的环境是 `δ`{.Agda} 后接 `constantsFo ψ`{.Agda}，即按出现顺序排列的常元。一个向量同时承载自由变元和搜索所需的参数。
<!--ja-->
`bodyFo`{.Agda} の環境は、`δ`{.Agda} に `constantsFo ψ`{.Agda} (定数を出現の順に並べたもの) が続くものである。一つのベクトルが、自由変数と探索に必要なパラメータの両方を運ぶ。
<!--/-->

```agda
    params : Vec A.SM (n + countFo ψ)
    params = δ ++ constantsFo ψ
```

<!--en-->
Once these codes are given, the closure of the hull under least witnesses applies to the abstracted formula: the satisfiability hypothesis is built below, and the closure returns an element of the hull that satisfies `bodyFo`{.Agda}. Converting this into a witness for the original formula `ψ`{.Agda} is the remaining task.
<!--zh-->
有了这些码，壳对最小见证的封闭便可用于抽象后的公式：可满足性假设在下面建立，封闭返回壳中满足 `bodyFo`{.Agda} 的一个元素。把它转成原公式 `ψ`{.Agda} 的见证，是剩下的任务。
<!--ja-->
これらの符号が与えられれば、最小の証人についての包の閉性が、抽象した論理式に適用できる。充足可能性の仮定は以下で作り、閉性は `bodyFo`{.Agda} を満たす包の要素を返す。これを元の論理式 `ψ`{.Agda} の証人に変えることが、残る課題である。
<!--/-->

```agda
    takeEnvironment : Σ[ ds ∶ Vec H.T.Code (n + countFo ψ) ] (map H.T.val ds ≡ map A.inL params)
                    → ∥ Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯ ∥♯[ ℓ ]
    takeEnvironment (ds , eds) = map♯ finish (H.T.closed _ bodyFo ds witness)
      where
```

<!--en-->
The values of the codes are the coded environment: the evaluation of the vector of codes is its mapped form (`vals≡map`{.Agda}), which equals the image of the parameters by the coding equation, and the inclusion distributes over the concatenation.
<!--zh-->
码的值就是被编码的环境：码的向量的求值是它的映射形式 (`vals≡map`{.Agda})，由编码等式它等于参数的像，而包含映射对拼接分配。
<!--ja-->
符号の値は符号化された環境である。符号のベクトルの評価はその写像による形 (`vals≡map`{.Agda}) であり、符号化の等式によってパラメータの像に等しく、包含は連結に分配される。
<!--/-->

```agda
      vals-env : H.T.vals ds ≡ map A.inL δ ++ map A.inL (constantsFo ψ)
      vals-env = H.T.vals≡map ds ∙ eds ∙ inL-++ δ (constantsFo ψ)
```

<!--en-->
**Lemma** (`body-path`{.Agda}) For every element `b`{.Agda} of the stage, the abstracted formula, read at `b`{.Agda} followed by the values of the codes, is the same truth value as the original formula, read in the stage at `b`{.Agda} followed by the included environment. **Proof** The first step rewrites the environment by the identification just proved.
<!--zh-->
**引理** (`body-path`{.Agda}) 对[层]{.term-ref #stage}的每个元素 `b`{.Agda}，抽象后的公式在 `b`{.Agda} 后接码的值处的读法，与原公式在[层]{.term-ref #stage}中 `b`{.Agda} 后接包含后的环境处的读法，是同一个真值。**证明** 第一步用刚证明的等同改写环境。
<!--ja-->
**補題** (`body-path`{.Agda}) 段階の任意の要素 `b`{.Agda} について、抽象した論理式を `b`{.Agda} に符号の値が続く環境で読んだものは、元の論理式を段階で、`b`{.Agda} に包含した環境が続く環境で読んだものと同じ真理値である。**証明** 第一段階は、いま示した同一視で環境を書き換える。
<!--/-->

```agda
      body-path : (b : ASt.SL)
                → ((b ∷ H.T.vals ds) H.T.⊨₀ bodyFo) ≡ ((b ∷ map A.inL δ) ASt.AbsL.⊨ᵐ mapFo A.inL ψ)
      body-path b =
          cong (λ ε → ε H.T.⊨₀ bodyFo) (cong (b ∷_) vals-env)
```

<!--en-->
The second step is parameter abstraction `⊨-abs`{.Agda}, read backwards: the formula `absFo ψ`{.Agda} at the environment extended by the constants is the formula `ψ`{.Agda} with its constants interpreted through the inclusion.
<!--zh-->
第二步是参数抽象 `⊨-abs`{.Agda} 的反向使用：公式 `absFo ψ`{.Agda} 在以常元扩张的环境处的读法，就是公式 `ψ`{.Agda} 的常元经包含映射解释之后的读法。
<!--ja-->
第二段階はパラメータ抽象 `⊨-abs`{.Agda} を逆向きに使うものである。定数で拡張した環境での `absFo ψ`{.Agda} は、定数を包含で解釈した `ψ`{.Agda} である。
<!--/-->

```agda
        ∙ sym (⊨-abs ASt.AbsL.𝒮M A.inL ψ (b ∷ map A.inL δ))
```

<!--en-->
The third step is relabelling `⊨-map`{.Agda}, read backwards: reading `ψ`{.Agda} with constants interpreted through the inclusion is the same as reading the relabelled formula `mapFo inL ψ`{.Agda} with the identity interpretation, which is the satisfaction of the stage.
<!--zh-->
第三步是常元改名 `⊨-map`{.Agda} 的反向使用：用包含映射解释常元来读取 `ψ`{.Agda}，等于用恒等解释来读取常元改名后的公式 `mapFo inL ψ`{.Agda}，后者就是[层]{.term-ref #stage}中的满足关系。
<!--ja-->
第三段階は定数の改名 `⊨-map`{.Agda} を逆向きに使うものである。定数を包含で解釈して `ψ`{.Agda} を読むことは、改名した論理式 `mapFo inL ψ`{.Agda} を恒等の解釈で読むことと同じで、後者が段階での充足関係である。
<!--/-->

```agda
        ∙ sym (⊨-map ASt.AbsL.𝒮M A.inL id ψ (b ∷ map A.inL δ))
```

<!--en-->
**Lemma** (`witness`{.Agda}) The satisfiability hypothesis of the closure holds: the abstracted formula is satisfied by some element at the values of the codes. **Proof** The assumption `h`{.Agda} gives an element `u`{.Agda} of the stage that satisfies `ψ`{.Agda} at the included environment, and the satisfaction is transported along `body-path`{.Agda} to the abstracted formula.
<!--zh-->
**引理** (`witness`{.Agda}) 封闭所需的可满足性假设成立：抽象后的公式在码的值处被某个元素满足。**证明** 假设 `h`{.Agda} 给出[层]{.term-ref #stage}中在包含后的环境处满足 `ψ`{.Agda} 的元素 `u`{.Agda}，满足关系沿 `body-path`{.Agda} 传递到抽象后的公式。
<!--ja-->
**補題** (`witness`{.Agda}) 閉性の充足可能性の仮定が成り立つ。抽象した論理式は、符号の値のところで、ある要素に満たされる。**証明** 仮定 `h`{.Agda} は、包含した環境で `ψ`{.Agda} を満たす段階の要素 `u`{.Agda} を与え、充足は `body-path`{.Agda} に沿って抽象した論理式へ移される。
<!--/-->

```agda
      witness : H.T.Sat (n + countFo ψ) bodyFo (H.T.vals ds)
      witness = map♯ (λ u → u .fst , subst ⟨_⟩♯ (sym (body-path (u .fst))) (u .snd)) h
```

<!--en-->
The closure `closed`{.Agda} of the hull, applied to the codes and the satisfiability hypothesis, returns an element `a`{.Agda} of the stage that lies in the hull and satisfies the abstracted formula. The function `finish`{.Agda} converts it into the pair that the Tarski–Vaught test asks for.
<!--zh-->
壳的封闭 `closed`{.Agda} 用于这些码与可满足性假设，返回[层]{.term-ref #stage}中的一个元素 `a`{.Agda}，它属于壳并满足抽象后的公式。函数 `finish`{.Agda} 把它转成塔斯基-沃特判别准则所要的对。
<!--ja-->
包の閉性 `closed`{.Agda} をこれらの符号と充足可能性の仮定に適用すると、包に属し抽象した論理式を満たす段階の要素 `a`{.Agda} が返る。関数 `finish`{.Agda} は、それをタルスキ-ヴォート判定法が求める対に変換する。
<!--/-->

```agda
      finish : Σ[ a ∶ ASt.SL ] ((a .fst ∈ᵗ M) × ⟨ (a ∷ H.T.vals ds) H.T.⊨₀ bodyFo ⟩♯)
             → Σ[ q ∶ A.SM ] ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯
      finish (a , a∈H , ha) = q , sat
        where
```

<!--en-->
The element `a`{.Agda} is read back into the carrier of the hull: its underlying set is the same, and its membership in the hull is the one just produced.
<!--zh-->
元素 `a`{.Agda} 被读回壳的载体：底层集合不变，属于壳的证明就是刚才产生的那个。
<!--ja-->
要素 `a`{.Agda} は包の台に読み戻される。基礎の集合は同じで、包への所属は、いま得られたものである。
<!--/-->

```agda
        q : A.SM
        q = a .fst , a∈H
```

<!--en-->
The inclusion of this element into the stage is `a`{.Agda} itself, because the two carriers differ only in a proof of membership in a proposition.
<!--zh-->
这个元素在包含映射下的像就是 `a`{.Agda} 本身，因为两个载体只差一个命题的成员关系证明。
<!--ja-->
この要素の包含による像は `a`{.Agda} 自身である。二つの台は、命題への所属の証明が異なるだけだからである。
<!--/-->

```agda
        q≡a : A.inL q ≡ a
        q≡a = Σ≡Prop (λ z → (z ∈ Lset α) .fst .snd) refl
```

<!--en-->
The satisfaction of the abstracted formula at `a`{.Agda} is transported along `body-path`{.Agda} to the stage reading, and along the identification of the inclusion with `a`{.Agda}. This is the conclusion of the Tarski–Vaught test for the original formula and environment.
<!--zh-->
抽象后的公式在 `a`{.Agda} 处的满足关系，沿 `body-path`{.Agda} 传递到[层]{.term-ref #stage}中的读法，再沿包含映射的像与 `a`{.Agda} 的等同传递。这就是塔斯基-沃特判别准则对原公式与原环境的结论。
<!--ja-->
`a`{.Agda} での抽象した論理式の充足は、`body-path`{.Agda} に沿って段階での読み方へ移り、さらに包含による像と `a`{.Agda} の同一視に沿って移る。これが、元の論理式と環境についてのタルスキ-ヴォート判定法の結論である。
<!--/-->

```agda
        sat : ⟨ (A.inL q ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯
        sat = subst (λ b → ⟨ (b ∷ map A.inL δ) ASt.AbsL.⊨ᵐ (mapFo A.inL ψ) ⟩♯) (sym q≡a)
                (subst ⟨_⟩♯ (body-path a) ha)
```

<!--en-->
**Theorem** (`elem`{.Agda}) The inclusion of the hull into the stage is elementary. **Proof** This is the Tarski–Vaught test `TV→elem`{.Agda}, applied to the witness principle `tv`{.Agda}.
<!--zh-->
**定理** (`elem`{.Agda}) 壳到[层]{.term-ref #stage}的包含是初等的。**证明** 这是把塔斯基-沃特判别准则 `TV→elem`{.Agda} 用于见证原理 `tv`{.Agda}。
<!--ja-->
**定理** (`elem`{.Agda}) 包の段階への包含は初等的である。**証明** これは、タルスキ-ヴォート判定法 `TV→elem`{.Agda} を証人の原理 `tv`{.Agda} に適用したものである。
<!--/-->

```agda
  elem : A.Elementary
  elem = A.TV→elem tv
```

</div>
</details>


<!--en-->
## Ordinals as a bounded formula

Condensation needs the set of those members of a given set that are ordinals. To form it by separation, the property of being an ordinal has to be given by a bounded formula whose truth values have small copies. A set is an ordinal when it is transitive and all its members are transitive, and both conditions use bounded quantifiers only. This section writes the condition as a formula `isOrdAt`{.Agda} over the empty alphabet, proves that it is a `Δ₀`{.Agda} formula and that it expresses `IsOrd`{.Agda}, and records two facts about parameter-free formulas: relabelling does not change them, and erasing the constants of a formula that has none preserves the `Δ₀`{.Agda} derivation.
<!--zh-->
## 序数作为有界公式

凝聚需要给定集合中所有序数成员所成的集合。要用分离来形成它，「是序数」这一性质必须由一条有界公式给出，并且这条公式的真值有小副本。集合是序数，当且仅当它传递且它的每个成员都传递，这两个条件都只用到有界量词。本节把这个条件写成空字母表上的公式 `isOrdAt`{.Agda}，证明它是 `Δ₀`{.Agda} 公式并且表达 `IsOrd`{.Agda}，还记录关于无参公式的两个事实：常元改名不改变它们；对没有常元出现的公式，擦除常元保持 `Δ₀`{.Agda} 推导。
<!--ja-->
## 順序数を表す有界論理式

凝縮では、与えられた集合の要素のうち順序数であるものの集合が必要になる。それを分出によって作るには、順序数であるという性質が、真理値が小さな複製をもつ有界論理式で与えられなければならない。集合が順序数であるとは、推移的であり、かつそのすべての要素が推移的であることで、どちらの条件も有界量化子だけを使う。本節ではこの条件を、空のアルファベット上の論理式 `isOrdAt`{.Agda} として書き、それが `Δ₀`{.Agda} 論理式であり `IsOrd`{.Agda} を表すことを示す。あわせて、パラメータをもたない論理式についての二つの事実を記録する。定数の改名はそれらを変えないこと、そして定数が出現しない論理式から定数を消去しても `Δ₀`{.Agda} の導出が保たれることである。
<!--/-->



<!--en-->
**Definition** (`_⊨ₚ_`{.Agda}) The satisfaction in `V♯`{.Agda} of a parameter-free formula at an environment of sets. The empty alphabet is taken at level `ℓ-suc ℓ`{.Agda}, the level of the carrier of `V♯`{.Agda}, and the truth value lies in `Ω♯⁺ ℓ`{.Agda}.
<!--zh-->
**定义** (`_⊨ₚ_`{.Agda}) 无参公式在集合的环境处于 `V♯`{.Agda} 中的满足关系。空字母表取在等级 `ℓ-suc ℓ`{.Agda}，即 `V♯`{.Agda} 的载体所在的等级，真值位于 `Ω♯⁺ ℓ`{.Agda}。
<!--ja-->
**定義** (`_⊨ₚ_`{.Agda}) パラメータをもたない論理式の、集合の環境での `V♯`{.Agda} における充足関係。空のアルファベットは、`V♯`{.Agda} の台のレベルである `ℓ-suc ℓ`{.Agda} でとり、真理値は `Ω♯⁺ ℓ`{.Agda} に属する。
<!--/-->

```agda
module AtP = SemV.At (⊥* {ℓ-suc ℓ}) (λ b → ⊥*-rec b) using ( _⊨_ )

_⊨ₚ_ : {n : ℕ} → Vec S n → Formula (⊥* {ℓ-suc ℓ}) n → Ω♯⁺ ℓ
_⊨ₚ_ = AtP._⊨_
```

<!--en-->
**Lemma** (`embed-map`{.Agda}) Relabelling an embedded parameter-free formula leaves it unchanged: `mapFo f (embed φ)`{.Agda} equals `embed φ`{.Agda} for every `f`{.Agda}. **Proof** The embedding is itself a relabelling along the empty map `⊥*-rec`{.Agda}. By `mapFo-comp`{.Agda} the two relabellings compose into a relabelling along the composite, which agrees with `⊥*-rec`{.Agda} pointwise because the empty type has no elements. Function extensionality turns this into an equality.
<!--zh-->
**引理** (`embed-map`{.Agda}) 对嵌入后的无参公式作常元改名，公式保持不变：对每个 `f`{.Agda}，`mapFo f (embed φ)`{.Agda} 等于 `embed φ`{.Agda}。**证明** 嵌入本身就是沿空映射 `⊥*-rec`{.Agda} 的常元改名。由 `mapFo-comp`{.Agda}，两次改名合成为沿复合映射的改名，而复合映射与 `⊥*-rec`{.Agda} 逐点一致，因为空类型没有元素。函数外延性把这一点变成等式。
<!--ja-->
**補題** (`embed-map`{.Agda}) 埋め込んだパラメータなしの論理式の定数を改名しても、論理式は変わらない。任意の `f`{.Agda} について `mapFo f (embed φ)`{.Agda} は `embed φ`{.Agda} に等しい。**証明** 埋め込みはそれ自身、空写像 `⊥*-rec`{.Agda} に沿った定数の改名である。`mapFo-comp`{.Agda} により、二つの改名は合成写像に沿った改名にまとまり、合成写像は空の型に要素がないので `⊥*-rec`{.Agda} と各点で一致する。関数外延性がこれを等式にする。
<!--/-->

```agda
embed-map : {ℓ₁ ℓ₂ : Level} {K : Type ℓ₁} {K' : Type ℓ₂} (f : K → K')
            {n : ℕ} (φ : Formula (⊥* {ℓ-suc ℓ}) n) → mapFo f (embed φ) ≡ embed φ
embed-map f φ = mapFo-comp ⊥*-rec f φ ∙ cong (λ h → mapFo h φ) (funExt (λ b → ⊥*-rec b))
```

<!--en-->
**Definition** (`isOrdAt`{.Agda}) The formula with one free variable, the set to be tested, is the conjunction of the two conditions. The first says that every member of a member of the variable is a member of the variable.
<!--zh-->
**定义** (`isOrdAt`{.Agda}) 含一个自由变元的公式，其变元是待检验的集合，它是两个条件的合取。第一个条件说，该变元的成员的成员仍是该变元的成员。
<!--ja-->
**定義** (`isOrdAt`{.Agda}) 自由変数を一つ、すなわち検査する集合をもつ論理式は、二つの条件の連言である。第一の条件は、変数の要素の要素がまた変数の要素であることを述べる。
<!--/-->

```agda
opaque
  isOrdAt : Formula (⊥* {ℓ-suc ℓ}) 1
  isOrdAt =
    (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero)))))
```

<!--en-->
The second condition says that every member `a`{.Agda} of the variable is transitive: whenever `c`{.Agda} belongs to a member `b`{.Agda} of `a`{.Agda}, it belongs to `a`{.Agda}. The definition is `opaque`, and the lemmas that need its form unfold it explicitly.
<!--zh-->
第二个条件说，该变元的每个成员 `a`{.Agda} 都是传递的：只要 `c`{.Agda} 属于 `a`{.Agda} 的成员 `b`{.Agda}，它就属于 `a`{.Agda}。该定义是 `opaque` 的，需要用到它的形状的引理会显式地展开它。
<!--ja-->
第二の条件は、変数のどの要素 `a`{.Agda} も推移的であること、すなわち `c`{.Agda} が `a`{.Agda} の要素 `b`{.Agda} に属するなら `c`{.Agda} は `a`{.Agda} に属することを述べる。この定義は `opaque` で、その形を必要とする補題は明示的に展開する。
<!--/-->

```agda
    ∧̇ (∀̇∈ (var zero) (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))
```

<!--en-->
**Lemma** (`Δ₀-isOrdAt`{.Agda}) The formula `isOrdAt`{.Agda} is a `Δ₀`{.Agda} formula. **Proof** The derivation follows the formula: a conjunction, whose first conjunct has two bounded universal quantifiers above a membership atom, and whose second has three.
<!--zh-->
**引理** (`Δ₀-isOrdAt`{.Agda}) 公式 `isOrdAt`{.Agda} 是 `Δ₀`{.Agda} 公式。**证明** 推导沿公式的结构：一个合取，第一个合取项是两层有界全称量词加一个成员关系原子，第二个合取项是三层。
<!--ja-->
**補題** (`Δ₀-isOrdAt`{.Agda}) 論理式 `isOrdAt`{.Agda} は `Δ₀`{.Agda} 論理式である。**証明** 導出は論理式の構造に従う。連言であり、その第一の連言項は所属の原子の上に二つの有界全称量化子をもち、第二の連言項は三つをもつ。
<!--/-->

```agda
  Δ₀-isOrdAt : Δ₀ isOrdAt
  Δ₀-isOrdAt = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))
```

<!--en-->
The module `Amb`{.Agda} relates the formula to the predicate `IsOrd`{.Agda} in the ambient universe. A set is an ordinal when it is transitive and all its members are transitive, and these two fields correspond to the two conjuncts of the formula.
<!--zh-->
模块 `Amb`{.Agda} 在外围宇宙中把这条公式与谓词 `IsOrd`{.Agda} 联系起来。集合是序数，当且仅当它传递且它的每个成员都传递，这两个字段对应公式的两个合取项。
<!--ja-->
モジュール `Amb`{.Agda} は、この論理式を外側の宇宙で述語 `IsOrd`{.Agda} に結びつける。集合が順序数であるとは、推移的でそのすべての要素が推移的であることで、この二つのフィールドが論理式の二つの連言項に対応する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Amb where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`isOrdAt-out`{.Agda}) If the formula `isOrdAt`{.Agda} is satisfied at `x`{.Agda}, then `x`{.Agda} is an ordinal. The proof unfolds the opaque definition of `isOrdAt`{.Agda}.
<!--zh-->
**引理** (`isOrdAt-out`{.Agda}) 若公式 `isOrdAt`{.Agda} 在 `x`{.Agda} 处被满足，则 `x`{.Agda} 是序数。证明要展开 `isOrdAt`{.Agda} 的 opaque 定义。
<!--ja-->
**補題** (`isOrdAt-out`{.Agda}) 論理式 `isOrdAt`{.Agda} が `x`{.Agda} で満たされるなら、`x`{.Agda} は順序数である。証明では `isOrdAt`{.Agda} の opaque な定義を展開する。
<!--/-->

```agda
  opaque
    unfolding isOrdAt
    isOrdAt-out : (x : S) → ⟨ (x ∷ []) ⊨ₚ isOrdAt ⟩♯ → IsOrd x
    isOrdAt-out x h =
```

<!--en-->
**Proof** The first conjunct is the transitivity of `x`{.Agda}, and the second gives the transitivity of every member `a`{.Agda} of `x`{.Agda}. In both, the arguments are in the order of the bounded quantifiers.
<!--zh-->
**证明** 第一个合取项就是 `x`{.Agda} 的传递性，第二个合取项给出 `x`{.Agda} 的每个成员 `a`{.Agda} 的传递性。二者的实参都按有界量词的次序排列。
<!--ja-->
**証明** 第一の連言項は `x`{.Agda} の推移性であり、第二の連言項は `x`{.Agda} の各要素 `a`{.Agda} の推移性を与える。どちらでも引数は有界量化子の順に並ぶ。
<!--/-->

```agda
        ( λ {x₁} {y} y∈x₁ x₁∈x → h .fst x₁ x₁∈x y y∈x₁ )
      , ( λ a a∈x {x₁} {y} y∈x₁ x₁∈a → h .snd a a∈x x₁ x₁∈a y y∈x₁ )
```

<!--en-->
**Lemma** (`isOrdAt-in`{.Agda}) Conversely, an ordinal satisfies the formula. **Proof** Each of the two fields of `IsOrd`{.Agda} is applied to the arguments of the corresponding conjunct, with the arguments in the order of the bounded quantifiers.
<!--zh-->
**引理** (`isOrdAt-in`{.Agda}) 反过来，序数满足这条公式。**证明** `IsOrd`{.Agda} 的两个字段各自应用于对应合取项的实参，实参按有界量词的次序排列。
<!--ja-->
**補題** (`isOrdAt-in`{.Agda}) 逆に、順序数はこの論理式を満たす。**証明** `IsOrd`{.Agda} の二つのフィールドを、それぞれ対応する連言項の引数に適用する。引数は有界量化子の順に並べる。
<!--/-->

```agda
    isOrdAt-in : (x : S) → IsOrd x → ⟨ (x ∷ []) ⊨ₚ isOrdAt ⟩♯
    isOrdAt-in x o =
        ( λ a a∈x b hb → o .fst {a} {b} hb a∈x )
      , ( λ a a∈x b b∈a c hc → o .snd a a∈x {b} {c} hc b∈a )
```

</div>
</details>

<!--en-->
**Lemma** (`isOrdAt-small`{.Agda}) The truth value of `isOrdAt`{.Agda} at a set `y`{.Agda} has a small copy. **Proof** The lemma `Δ₀-small`{.Agda} gives the copy for the formula embedded into the ambient structure, read with the identity interpretation, and the derivation is `Δ₀-isOrdAt`{.Agda} relabelled by `mapΔ₀`{.Agda}. The next two steps identify this reading with `_⊨ₚ_`{.Agda}, so that the copy can be transported along the identification.
<!--zh-->
**引理** (`isOrdAt-small`{.Agda}) `isOrdAt`{.Agda} 在集合 `y`{.Agda} 处的真值有小副本。**证明** 引理 `Δ₀-small`{.Agda} 对嵌入外围结构、以恒等解释读取的公式给出副本，所用的推导是经 `mapΔ₀`{.Agda} 改名的 `Δ₀-isOrdAt`{.Agda}。接下来两步把这种读法与 `_⊨ₚ_`{.Agda} 等同起来，副本便可沿这个等同传递。
<!--ja-->
**補題** (`isOrdAt-small`{.Agda}) 集合 `y`{.Agda} での `isOrdAt`{.Agda} の真理値は小さな複製をもつ。**証明** 補題 `Δ₀-small`{.Agda} が、外側の構造に埋め込み恒等の解釈で読んだ論理式に複製を与える。導出は `mapΔ₀`{.Agda} で改名した `Δ₀-isOrdAt`{.Agda} である。続く二つの段階でこの読み方を `_⊨ₚ_`{.Agda} と同一視し、複製を同一視に沿って移せるようにする。
<!--/-->

```agda
isOrdAt-small : (y : S) → hasSize ℓ (((y ∷ []) ⊨ₚ isOrdAt) .fst)
isOrdAt-small y = subst (λ (P : Ω♯⁺ ℓ) → hasSize ℓ (P .fst)) atV
  (Δ₀-small (mapΔ₀ ⊥*-rec Δ₀-isOrdAt) (y ∷ []))
  where
```

<!--en-->
The first identification is `embed-⊨`{.Agda}, which removes the relabelling by the empty map when a parameter-free formula is embedded.
<!--zh-->
第一个等同是 `embed-⊨`{.Agda}，它在无参公式被嵌入时去掉沿空映射的常元改名。
<!--ja-->
第一の同一視は `embed-⊨`{.Agda} で、パラメータなしの論理式を埋め込んだときの、空写像による定数の改名を取り除く。
<!--/-->

```agda
  atV : (let module I = SemV.At S id in (y ∷ []) I.⊨ embed isOrdAt) ≡ ((y ∷ []) ⊨ₚ isOrdAt)
  atV = embed-⊨ 𝒮ᵥ {K = S} id isOrdAt (y ∷ [])
```

<!--en-->
The second identification replaces the interpretation of the constants. Any two maps out of the empty type are equal by function extensionality, so the identity interpretation and `⊥*-rec`{.Agda} give the same satisfaction.
<!--zh-->
第二个等同替换常元的解释。从空类型出发的任意两个映射由函数外延性相等，所以恒等解释与 `⊥*-rec`{.Agda} 给出相同的满足关系。
<!--ja-->
第二の同一視は定数の解釈を取り替える。空の型からの二つの写像は関数外延性により等しいので、恒等の解釈と `⊥*-rec`{.Agda} は同じ充足関係を与える。
<!--/-->

```agda
      ∙ cong (λ ι → let module I = SemV.At (⊥* {ℓ-suc ℓ}) ι in (y ∷ []) I.⊨ isOrdAt)
             (funExt (λ b → ⊥*-rec b))
```

<!--en-->
The formula `isOrd-at-p`{.Agda} expresses the same property of the middle one of three variables, and the other two variables occur in no condition. Its two conjuncts are the two conditions of `isOrdAt`{.Agda}, with the quantifiers bounded by the middle variable.
<!--zh-->
公式 `isOrd-at-p`{.Agda} 对三个变元中居中的那一个表达同一性质，另两个变元不出现在任何条件中。它的两个合取项就是 `isOrdAt`{.Agda} 的两个条件，量词以居中的变元为界。
<!--ja-->
論理式 `isOrd-at-p`{.Agda} は、三つの変数の真ん中のものについて同じ性質を表し、他の二つの変数はどの条件にも現れない。二つの連言項は `isOrdAt`{.Agda} の二つの条件であり、量化子は真ん中の変数で限られる。
<!--/-->

```agda
isOrd-at-p : Formula (⊥* {ℓ-suc ℓ}) 3
isOrd-at-p =
    (∀̇∈ (var (suc zero)) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc (suc zero))))))
  ∧̇ (∀̇∈ (var (suc zero)) (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))
```

<!--en-->
**Lemma** (`Δ₀-isOrd-at-p`{.Agda}) This formula is also a `Δ₀`{.Agda} formula, with the same derivation.
<!--zh-->
**引理** (`Δ₀-isOrd-at-p`{.Agda}) 这条公式也是 `Δ₀`{.Agda} 公式，推导相同。
<!--ja-->
**補題** (`Δ₀-isOrd-at-p`{.Agda}) この論理式も `Δ₀`{.Agda} 論理式であり、導出は同じである。
<!--/-->

```agda
Δ₀-isOrd-at-p : Δ₀ isOrd-at-p
Δ₀-isOrd-at-p = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))
```

<!--en-->
**Lemma** (`erase-Δ₀`{.Agda}) Erasing the constants of a formula over `CS.S`{.Agda} that has no constant occurrence preserves the `Δ₀`{.Agda} derivation. **Proof** By induction on the derivation. The atoms are `Δ₀`{.Agda} formulas whatever their terms are.
<!--zh-->
**引理** (`erase-Δ₀`{.Agda}) 对 `CS.S`{.Agda} 上没有常元出现的公式，擦除常元保持 `Δ₀`{.Agda} 推导。**证明** 对推导归纳。原子公式无论其词项如何都是 `Δ₀`{.Agda} 公式。
<!--ja-->
**補題** (`erase-Δ₀`{.Agda}) `CS.S`{.Agda} 上で定数が出現しない論理式から定数を消去しても、`Δ₀`{.Agda} の導出は保たれる。**証明** 導出についての帰納法による。原子論理式は、項が何であっても `Δ₀`{.Agda} 論理式である。
<!--/-->

```agda
erase-Δ₀ : {m : ℕ} (φ : Formula CS.S m) (p : countFo φ ≡ 0) → Δ₀ φ → Δ₀ (Cnt.erase φ p)
erase-Δ₀ (t ∈̇ u) p δ-∈ = δ-∈
erase-Δ₀ (t ≐ u) p δ-≐ = δ-≐
```

<!--en-->
The connectives recurse on their two components, since erasure acts structurally.
<!--zh-->
联结词对其两个分量递归，因为擦除是沿结构进行的。
<!--ja-->
結合子はその二つの成分について再帰する。消去が構造に沿って働くからである。
<!--/-->

```agda
erase-Δ₀ (φ ∧̇ ψ) p (δ-∧ c d) = δ-∧ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
erase-Δ₀ (φ ∨̇ ψ) p (δ-∨ c d) = δ-∨ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
erase-Δ₀ (φ ⇒̇ ψ) p (δ-⇒ c d) = δ-⇒ (erase-Δ₀ φ _ c) (erase-Δ₀ ψ _ d)
```

<!--en-->
Falsity is kept, and the bounded quantifiers recurse on their matrices.
<!--zh-->
假保持不变，有界量词对其矩阵递归。
<!--ja-->
偽はそのまま保たれ、有界量化子はその母式について再帰する。
<!--/-->

```agda
erase-Δ₀ ⊥̇ p δ-⊥ = δ-⊥
erase-Δ₀ (∀̇∈ t φ) p (δ-∀∈ c) = δ-∀∈ (erase-Δ₀ φ _ c)
erase-Δ₀ (∃̇∈ t φ) p (δ-∃∈ c) = δ-∃∈ (erase-Δ₀ φ _ c)
```

<!--en-->
The unbounded quantifiers have no `Δ₀`{.Agda} derivation, so their cases are absurd patterns.
<!--zh-->
无界量词没有 `Δ₀`{.Agda} 推导，所以它们的情形是荒谬模式。
<!--ja-->
非有界の量化子には `Δ₀`{.Agda} の導出がないので、その場合は不可能パターンである。
<!--/-->

```agda
erase-Δ₀ (∃̇ φ) p ()
erase-Δ₀ (∀̇ φ) p ()
```

<!--en-->
## Condensation of the collapsed hull

Condensation says that the Mostowski collapse of an elementary substructure of a stage is again a stage. The proof below does not use elementarity directly. It uses two properties of the collapse image `πX`{.Agda} of the hull, which the module `Condense`{.Agda} takes as hypotheses. The first is closure: if an ordinal `δ`{.Agda} belongs to `πX`{.Agda}, then so does the stage `Lset δ`{.Agda}. The second is covering: the collapse of every member of the hull belongs, in the sheaf existential, to a stage `Lset γ`{.Agda} whose ordinal index `γ`{.Agda} belongs to `πX`{.Agda}. From these, the ordinals of `πX`{.Agda} form an ordinal `β`{.Agda}, and `πX`{.Agda} equals `Lset β`{.Agda}.

The module `HullStage`{.Agda} fixes an ordinal `lam`{.Agda} closed under successor, a starting set `X`{.Agda} in the stage `Lset lam`{.Agda}, and the membership of `∅`{.Agda} in `lam`{.Agda}.
<!--zh-->
## 塌缩后壳的凝聚

凝聚说的是：[层]{.term-ref #stage}的初等子结构的 Mostowski 塌缩仍是一个[层]{.term-ref #stage}。下面的证明并不直接使用初等性。它使用壳的塌缩像 `πX`{.Agda} 的两条性质，模块 `Condense`{.Agda} 把它们取作假设。第一条是封闭性：若序数 `δ`{.Agda} 属于 `πX`{.Agda}，则[层]{.term-ref #stage} `Lset δ`{.Agda} 也属于 `πX`{.Agda}。第二条是覆盖性：壳的每个成员的塌缩，在层化存在量化中，属于某个[层]{.term-ref #stage} `Lset γ`{.Agda}，而它的序数索引 `γ`{.Agda} 属于 `πX`{.Agda}。由此，`πX`{.Agda} 中的序数构成一个序数 `β`{.Agda}，并且 `πX`{.Agda} 等于 `Lset β`{.Agda}。

模块 `HullStage`{.Agda} 固定一个对后继封闭的序数 `lam`{.Agda}、[层]{.term-ref #stage} `Lset lam`{.Agda} 中的起始集合 `X`{.Agda}，以及 `∅`{.Agda} 属于 `lam`{.Agda}。
<!--ja-->
## 崩壊した包の凝縮

凝縮とは、段階の初等部分構造の Mostowski 崩壊がふたたび段階になる、ということである。以下の証明は初等性を直接には使わない。使うのは包の崩壊像 `πX`{.Agda} の二つの性質で、モジュール `Condense`{.Agda} がそれらを仮定として取る。第一は閉性で、順序数 `δ`{.Agda} が `πX`{.Agda} に属するなら、段階 `Lset δ`{.Agda} も `πX`{.Agda} に属する。第二は被覆性で、包の各要素の崩壊は、層化存在量化の意味で、ある段階 `Lset γ`{.Agda} に属し、その順序数の添字 `γ`{.Agda} は `πX`{.Agda} に属する。これらから、`πX`{.Agda} の順序数が順序数 `β`{.Agda} をなし、`πX`{.Agda} は `Lset β`{.Agda} に等しい。

モジュール `HullStage`{.Agda} は、後者について閉じた順序数 `lam`{.Agda}、段階 `Lset lam`{.Agda} の中の始集合 `X`{.Agda}、そして `∅`{.Agda} が `lam`{.Agda} に属することを固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullStage (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam) (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The stage module and the hull module are instantiated at these data.
<!--zh-->
[层]{.term-ref #stage}模块与壳模块在这些资料上实例化。
<!--ja-->
段階のモジュールと包のモジュールをこのデータで具体化する。
<!--/-->

```agda
  module ASt = AtStage lam ordλ using ( module AbsL; module AtM; module Hull; Ltr; SL; wL )
  module H = ASt.Hull X X⊆L ∅∈λ
    using ( module T; module XInM; Hull⊆L; X⊆M; hull-member; val-in-Hull; ∅∈Lsetα; inStg )
```

<!--en-->
**Definition** (`M`{.Agda}) The set `M`{.Agda} is the hull of `X`{.Agda}.
<!--zh-->
**定义** (`M`{.Agda}) 集合 `M`{.Agda} 是 `X`{.Agda} 的壳。
<!--ja-->
**定義** (`M`{.Agda}) 集合 `M`{.Agda} は `X`{.Agda} の包である。
<!--/-->

```agda
  M : S
  M = H.T.Hull
```

<!--en-->
The Mostowski collapse of `M`{.Agda} is opened with the map `π`{.Agda}, the image `πX`{.Agda}, the introduction and member-description rules of the image, the transitivity `πX-trans`{.Agda} of the image, and `fixes`{.Agda}, which says that the collapse fixes every element of a transitive subset of the set.
<!--zh-->
`M`{.Agda} 的 Mostowski 塌缩连同映射 `π`{.Agda}、像 `πX`{.Agda}、像的引入规则与成员描述规则、像的传递性 `πX-trans`{.Agda} 一起被打开；还有 `fixes`{.Agda}，它说塌缩固定该集合的任一传递子集中的每个元素。
<!--ja-->
`M`{.Agda} の Mostowski 崩壊を、写像 `π`{.Agda}、像 `πX`{.Agda}、像の導入規則と要素の記述規則、像の推移性 `πX-trans`{.Agda}、および `fixes`{.Agda} とともに開く。`fixes`{.Agda} は、崩壊が集合の推移的な部分集合の各要素を固定することを述べる。
<!--/-->

```agda
  module C = Collapse M using ( module InjExt; π; πX; πX-intro; πX-member; πX-trans; fixes )
```

<!--en-->
The module `Condense`{.Agda} takes the two properties of the image as hypotheses: `stageIn`{.Agda}, the closure, and `cover`{.Agda}, the covering.
<!--zh-->
模块 `Condense`{.Agda} 把像的两条性质取作假设：`stageIn`{.Agda} 是封闭性，`cover`{.Agda} 是覆盖性。
<!--ja-->
モジュール `Condense`{.Agda} は像の二つの性質を仮定として取る。`stageIn`{.Agda} が閉性、`cover`{.Agda} が被覆性である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Condense
    (stageIn : (δ : S) → IsOrd δ → δ ∈ᵗ C.πX → Lset δ ∈ᵗ C.πX)
    (cover : (y : S) → y ∈ᵗ M → ∥ Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (C.π y ∈ᵗ Lset γ)) ∥♯[ ℓ ])
    where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The set of ordinals of the image is formed by separation. A private block names the separating property, the satisfaction of `isOrdAt`{.Agda} at `y`{.Agda}, and its nullness, which is part of the truth value.
<!--zh-->
像中的序数所成的集合由分离形成。一个私有块给出分离所用的性质，即 `isOrdAt`{.Agda} 在 `y`{.Agda} 处的满足关系，以及它的零化性，后者是真值的一部分。
<!--ja-->
像の順序数の集合は分出によって作る。プライベートブロックで、分出に使う性質、すなわち `isOrdAt`{.Agda} の `y`{.Agda} での充足関係と、真理値の一部であるその零化性に名前を付ける。
<!--/-->

```agda
    private
      Q : S → hProp (ℓ-suc ℓ)
      Q y = ((y ∷ []) ⊨ₚ isOrdAt) .fst
```

<!--en-->
**Lemma** (`nQ`{.Agda}) The separating property is null: it is the second component of the truth value.
<!--zh-->
**引理** (`nQ`{.Agda}) 分离所用的性质是零化命题：它就是真值的第二个分量。
<!--ja-->
**補題** (`nQ`{.Agda}) 分出に使う性質は零化命題である。それは真理値の第二成分である。
<!--/-->

```agda
      nQ : (y : S) → isNull ℓ (Q y)
      nQ y = ((y ∷ []) ⊨ₚ isOrdAt) .snd
```

<!--en-->
**Definition** (`β`{.Agda}) Separation with small copies, `separateˢ`{.Agda}, forms the set of the members of `πX`{.Agda} that satisfy `isOrdAt`{.Agda}. The copies come from `isOrdAt-small`{.Agda}. Thus `β`{.Agda} records the ordinals of the collapse image.
<!--zh-->
**定义** (`β`{.Agda}) 带小副本的分离 `separateˢ`{.Agda} 形成 `πX`{.Agda} 中满足 `isOrdAt`{.Agda} 的成员所成的集合，所需的副本来自 `isOrdAt-small`{.Agda}。于是 `β`{.Agda} 记录塌缩像中的序数。
<!--ja-->
**定義** (`β`{.Agda}) 小さな複製つきの分出 `separateˢ`{.Agda} が、`πX`{.Agda} の要素のうち `isOrdAt`{.Agda} を満たすものの集合を作る。複製は `isOrdAt-small`{.Agda} から来る。こうして `β`{.Agda} は崩壊像の順序数を記録する。
<!--/-->

```agda
    β : S
    β = separateˢ C.πX Q nQ isOrdAt-small
```

<!--en-->
**Lemma** (`β-spec`{.Agda}) Membership in `β`{.Agda} is membership in `πX`{.Agda} together with the satisfaction of `isOrdAt`{.Agda} by the member. The two directions are the elimination and the introduction of separation.
<!--zh-->
**引理** (`β-spec`{.Agda}) 属于 `β`{.Agda} 就是属于 `πX`{.Agda} 并且该成员满足 `isOrdAt`{.Agda}。两个方向分别是分离的消去与引入。
<!--ja-->
**補題** (`β-spec`{.Agda}) `β`{.Agda} への所属は、`πX`{.Agda} への所属と、その要素による `isOrdAt`{.Agda} の充足を合わせたものである。二つの向きは分出の除去と導入である。
<!--/-->

```agda
    β-spec : (y : S) → (y ∈ˢ β) ≡ ((y ∈ˢ C.πX) ∧̃ ((y ∷ []) ⊨ₚ isOrdAt))
    β-spec y = Ω♯⁺≡ (separateˢ→ C.πX Q nQ isOrdAt-small) (λ h → separateˢ← C.πX Q nQ isOrdAt-small (h .fst) (h .snd))
```

<!--en-->
**Lemma** (`β∈πX`{.Agda}) Every member of `β`{.Agda} is a member of the collapse image. This is the first component of the elimination of separation.
<!--zh-->
**引理** (`β∈πX`{.Agda}) `β`{.Agda} 的每个成员都是塌缩像的成员。这是分离消去的第一个分量。
<!--ja-->
**補題** (`β∈πX`{.Agda}) `β`{.Agda} のどの要素も崩壊像の要素である。これは分出の除去の第一成分である。
<!--/-->

```agda
    β∈πX : (δ : S) → δ ∈ᵗ β → δ ∈ᵗ C.πX
    β∈πX δ δ∈β = separateˢ→ C.πX Q nQ isOrdAt-small δ∈β .fst
```

<!--en-->
**Lemma** (`β-ord`{.Agda}) Every member of `β`{.Agda} is an ordinal. The second component of the elimination is the satisfaction of `isOrdAt`{.Agda}, which `isOrdAt-out`{.Agda} converts into `IsOrd`{.Agda}.
<!--zh-->
**引理** (`β-ord`{.Agda}) `β`{.Agda} 的每个成员都是序数。分离消去的第二个分量是 `isOrdAt`{.Agda} 的满足关系，`isOrdAt-out`{.Agda} 把它转成 `IsOrd`{.Agda}。
<!--ja-->
**補題** (`β-ord`{.Agda}) `β`{.Agda} のどの要素も順序数である。分出の除去の第二成分は `isOrdAt`{.Agda} の充足で、`isOrdAt-out`{.Agda} がそれを `IsOrd`{.Agda} に変える。
<!--/-->

```agda
    β-ord : (δ : S) → δ ∈ᵗ β → IsOrd δ
    β-ord δ δ∈β = Amb.isOrdAt-out δ (separateˢ→ C.πX Q nQ isOrdAt-small δ∈β .snd)
```

<!--en-->
**Lemma** (`ord∈β`{.Agda}) Conversely, an ordinal in the collapse image belongs to `β`{.Agda}. Both defining conditions are available, the membership in `πX`{.Agda} and, by `isOrdAt-in`{.Agda}, the satisfaction of `isOrdAt`{.Agda}, and the introduction of separation combines them.
<!--zh-->
**引理** (`ord∈β`{.Agda}) 反过来，塌缩像中的序数属于 `β`{.Agda}。两个定义条件都已具备，即属于 `πX`{.Agda}，以及由 `isOrdAt-in`{.Agda} 得到的 `isOrdAt`{.Agda} 的满足关系，分离的引入把它们合并起来。
<!--ja-->
**補題** (`ord∈β`{.Agda}) 逆に、崩壊像の中の順序数は `β`{.Agda} に属する。二つの定義条件、すなわち `πX`{.Agda} への所属と、`isOrdAt-in`{.Agda} による `isOrdAt`{.Agda} の充足が揃っており、分出の導入がそれらをまとめる。
<!--/-->

```agda
    ord∈β : (δ : S) → δ ∈ᵗ C.πX → IsOrd δ → δ ∈ᵗ β
    ord∈β δ δ∈πX oδ = separateˢ← C.πX Q nQ isOrdAt-small δ∈πX (Amb.isOrdAt-in δ oδ)
```

<!--en-->
**Lemma** (`β-isOrd`{.Agda}) The set `β`{.Agda} is an ordinal, that is, it is transitive (`β-trans`{.Agda}) and all its members are transitive (`β-mem`{.Agda}). Both fields are proved below.
<!--zh-->
**引理** (`β-isOrd`{.Agda}) 集合 `β`{.Agda} 是序数，即它传递 (`β-trans`{.Agda}) 且它的每个成员都传递 (`β-mem`{.Agda})。两个字段在下面证明。
<!--ja-->
**補題** (`β-isOrd`{.Agda}) 集合 `β`{.Agda} は順序数、すなわち推移的 (`β-trans`{.Agda}) であり、そのすべての要素が推移的 (`β-mem`{.Agda}) である。二つのフィールドは以下で証明する。
<!--/-->

```agda
    β-isOrd : IsOrd β
    β-isOrd = β-trans , β-mem
      where
```

<!--en-->
**Lemma** (`β-trans`{.Agda}) If `z`{.Agda} belongs to `x`{.Agda} and `x`{.Agda} belongs to `β`{.Agda}, then `z`{.Agda} belongs to `β`{.Agda}. **Proof** The collapse image is transitive (`πX-trans`{.Agda}), so `z`{.Agda} belongs to it. The member `x`{.Agda} of `β`{.Agda} is an ordinal, so its member `z`{.Agda} is an ordinal (`mem-ord`{.Agda}). Hence `ord∈β`{.Agda} puts `z`{.Agda} into `β`{.Agda}.
<!--zh-->
**引理** (`β-trans`{.Agda}) 若 `z`{.Agda} 属于 `x`{.Agda} 且 `x`{.Agda} 属于 `β`{.Agda}，则 `z`{.Agda} 属于 `β`{.Agda}。**证明** 塌缩像是传递的 (`πX-trans`{.Agda})，所以 `z`{.Agda} 属于它。`β`{.Agda} 的成员 `x`{.Agda} 是序数，所以它的成员 `z`{.Agda} 是序数 (`mem-ord`{.Agda})。于是 `ord∈β`{.Agda} 把 `z`{.Agda} 放入 `β`{.Agda}。
<!--ja-->
**補題** (`β-trans`{.Agda}) `z`{.Agda} が `x`{.Agda} に属し `x`{.Agda} が `β`{.Agda} に属するなら、`z`{.Agda} は `β`{.Agda} に属する。**証明** 崩壊像は推移的 (`πX-trans`{.Agda}) なので、`z`{.Agda} はそれに属する。`β`{.Agda} の要素 `x`{.Agda} は順序数なので、その要素 `z`{.Agda} は順序数である (`mem-ord`{.Agda})。したがって `ord∈β`{.Agda} が `z`{.Agda} を `β`{.Agda} に入れる。
<!--/-->

```agda
      β-trans : isTransV β
      β-trans {x = x} {y = z} z∈x x∈β =
        ord∈β z (C.πX-trans {x = x} {y = z} z∈x (β∈πX x x∈β)) (mem-ord {A = x} (β-ord x x∈β) z z∈x)
```

<!--en-->
**Lemma** (`β-mem`{.Agda}) Every member of `β`{.Agda} is transitive, because it is an ordinal. This is the first field of an ordinal, applied to `β-ord`{.Agda}.
<!--zh-->
**引理** (`β-mem`{.Agda}) `β`{.Agda} 的每个成员都传递，因为它是序数。这是序数的第一个字段应用于 `β-ord`{.Agda}。
<!--ja-->
**補題** (`β-mem`{.Agda}) `β`{.Agda} のどの要素も、順序数であるから推移的である。これは順序数の第一のフィールドを `β-ord`{.Agda} に適用したものである。
<!--/-->

```agda
      β-mem : (x : S) → x ∈ᵗ β → isTransV x
      β-mem x x∈β = β-ord x x∈β .fst
```

<!--en-->
**Lemma** (`covered`{.Agda}) Every member `x`{.Agda} of the collapse image lies, in the sheaf existential, in a stage `Lset γ`{.Agda} whose index `γ`{.Agda} is an ordinal in the image. **Proof** By the member-description rule, `x`{.Agda} is, in the sheaf existential, the collapse of a member of the hull. The covering hypothesis, applied to that member, gives `γ`{.Agda}, and the identification of `x`{.Agda} with the collapse moves the membership in `Lset γ`{.Agda} to `x`{.Agda}.
<!--zh-->
**引理** (`covered`{.Agda}) 塌缩像的每个成员 `x`{.Agda}，在层化存在量化中，属于某个[层]{.term-ref #stage} `Lset γ`{.Agda}，它的索引 `γ`{.Agda} 是像中的序数。**证明** 由成员描述规则，`x`{.Agda} 在层化存在量化中是壳的某个成员的塌缩。把覆盖性假设用于这个成员，得到 `γ`{.Agda}，再借 `x`{.Agda} 与该塌缩的等同，把属于 `Lset γ`{.Agda} 的证明移到 `x`{.Agda} 上。
<!--ja-->
**補題** (`covered`{.Agda}) 崩壊像のどの要素 `x`{.Agda} も、層化存在量化の意味で、添字 `γ`{.Agda} が像の順序数であるような段階 `Lset γ`{.Agda} に属する。**証明** 要素の記述規則により、`x`{.Agda} は層化存在量化の意味で包のある要素の崩壊である。被覆性の仮定をその要素に適用すると `γ`{.Agda} が得られ、`x`{.Agda} とその崩壊の同一視が `Lset γ`{.Agda} への所属を `x`{.Agda} に移す。
<!--/-->

```agda
    covered : (x : S) → x ∈ᵗ C.πX → ∥ Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (x ∈ᵗ Lset γ)) ∥♯[ ℓ ]
    covered x x∈πX = bind♯ (C.πX-member x x∈πX) λ t →
      map♯ (λ u → u .fst , (u .snd .fst , (u .snd .snd .fst , subst (_∈ᵗ Lset (u .fst)) (t .snd .snd) (u .snd .snd .snd))))
        (cover (t .fst) (t .snd .fst))
```

<!--en-->
**Lemma** (`β-succ`{.Agda}) Every member `δ`{.Agda} of `β`{.Agda} lies below a larger member: in the sheaf existential, there is an ordinal `γ`{.Agda} with `δ ∈ γ`{.Agda} and `γ ∈ β`{.Agda}. **Proof** The lemma `covered`{.Agda} applies to `δ`{.Agda}, which belongs to the image by `β∈πX`{.Agda}.
<!--zh-->
**引理** (`β-succ`{.Agda}) `β`{.Agda} 的每个成员 `δ`{.Agda} 都有更大的成员在其上：在层化存在量化中，存在序数 `γ`{.Agda} 使 `δ ∈ γ`{.Agda} 且 `γ ∈ β`{.Agda}。**证明** 引理 `covered`{.Agda} 可用于 `δ`{.Agda}，因为由 `β∈πX`{.Agda} 它属于像。
<!--ja-->
**補題** (`β-succ`{.Agda}) `β`{.Agda} のどの要素 `δ`{.Agda} の上にも、より大きな要素がある。層化存在量化の意味で、順序数 `γ`{.Agda} で `δ ∈ γ`{.Agda} かつ `γ ∈ β`{.Agda} となるものが存在する。**証明** 補題 `covered`{.Agda} が `δ`{.Agda} に適用できる。`β∈πX`{.Agda} により `δ`{.Agda} は像に属するからである。
<!--/-->

```agda
    β-succ : (δ : S) → δ ∈ᵗ β → ∥ Σ[ γ ∶ S ] (IsOrd γ × (δ ∈ᵗ γ) × (γ ∈ᵗ β)) ∥♯[ ℓ ]
    β-succ δ δ∈β = map♯ go (covered δ (β∈πX δ δ∈β))
      where
```

<!--en-->
The covering stage `Lset γ`{.Agda} of `δ`{.Agda} gives `δ ∈ γ`{.Agda}: both are ordinals, and an ordinal that belongs to the stage of an ordinal belongs to that ordinal (`ord∈Lset→∈`{.Agda}). Since `γ`{.Agda} is an ordinal in the image, it belongs to `β`{.Agda} by `ord∈β`{.Agda}.
<!--zh-->
`δ`{.Agda} 的覆盖[层]{.term-ref #stage} `Lset γ`{.Agda} 给出 `δ ∈ γ`{.Agda}：两者都是序数，而属于某序数的[层]{.term-ref #stage}的序数属于该序数 (`ord∈Lset→∈`{.Agda})。因为 `γ`{.Agda} 是像中的序数，由 `ord∈β`{.Agda} 它属于 `β`{.Agda}。
<!--ja-->
`δ`{.Agda} を覆う段階 `Lset γ`{.Agda} は `δ ∈ γ`{.Agda} を与える。どちらも順序数であり、順序数の段階に属する順序数はその順序数に属する (`ord∈Lset→∈`{.Agda}) からである。`γ`{.Agda} は像の順序数なので、`ord∈β`{.Agda} によって `β`{.Agda} に属する。
<!--/-->

```agda
      go : Σ[ γ ∶ S ] (IsOrd γ × (γ ∈ᵗ C.πX) × (δ ∈ᵗ Lset γ)) → Σ[ γ ∶ S ] (IsOrd γ × (δ ∈ᵗ γ) × (γ ∈ᵗ β))
      go (γ , oγ , γ∈πX , δ∈Lγ) = γ , oγ , ord∈Lset→∈ γ oγ δ (β-ord δ δ∈β) δ∈Lγ , ord∈β γ γ∈πX oγ
```

<!--en-->
**Lemma** (`πX⊆Lβ`{.Agda}) Every member of the collapse image belongs to `Lset β`{.Agda}. **Proof** By `covered`{.Agda}, the member lies in some `Lset γ`{.Agda} with `γ`{.Agda} an ordinal of the image. Then `γ`{.Agda} belongs to `β`{.Agda}, and the monotonicity of the stages (`Lset-mono`{.Agda}) moves the membership to `Lset β`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential.
<!--zh-->
**引理** (`πX⊆Lβ`{.Agda}) 塌缩像的每个成员都属于 `Lset β`{.Agda}。**证明** 由 `covered`{.Agda}，该成员属于某个 `Lset γ`{.Agda}，其中 `γ`{.Agda} 是像中的序数。于是 `γ`{.Agda} 属于 `β`{.Agda}，各[层]{.term-ref #stage}的单调性 (`Lset-mono`{.Agda}) 把成员关系移到 `Lset β`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 消去这个层化存在量化。
<!--ja-->
**補題** (`πX⊆Lβ`{.Agda}) 崩壊像のどの要素も `Lset β`{.Agda} に属する。**証明** `covered`{.Agda} により、その要素は、像の順序数 `γ`{.Agda} をもつある `Lset γ`{.Agda} に属する。すると `γ`{.Agda} は `β`{.Agda} に属し、段階の単調性 (`Lset-mono`{.Agda}) が所属を `Lset β`{.Agda} に移す。目標は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去する。
<!--/-->

```agda
    πX⊆Lβ : (x : S) → x ∈ᵗ C.πX → x ∈ᵗ Lset β
    πX⊆Lβ x x∈πX = rec♯ ((x ∈ Lset β) .fst) ((x ∈ Lset β) .snd)
      (λ u → Lset-mono {α = β} {β = u .fst} (ord∈β (u .fst) (u .snd .snd .fst) (u .snd .fst)) (u .snd .snd .snd))
      (covered x x∈πX)
```

<!--en-->
**Lemma** (`Lβ⊆πX`{.Agda}) Every member of `Lset β`{.Agda} belongs to the collapse image. **Proof** By `Lset-out`{.Agda}, a member `x`{.Agda} of `Lset β`{.Agda} is, in the sheaf existential, a definable subset at some stage `Lset δ`{.Agda} with `δ ∈ β`{.Agda}. The function `go`{.Agda} below handles one such `δ`{.Agda}.
<!--zh-->
**引理** (`Lβ⊆πX`{.Agda}) `Lset β`{.Agda} 的每个成员都属于塌缩像。**证明** 由 `Lset-out`{.Agda}，`Lset β`{.Agda} 的成员 `x`{.Agda} 在层化存在量化中，是某个 `Lset δ`{.Agda} (`δ ∈ β`{.Agda}) 处的可定义子集。下面的函数 `go`{.Agda} 处理其中的一个 `δ`{.Agda}。
<!--ja-->
**補題** (`Lβ⊆πX`{.Agda}) `Lset β`{.Agda} のどの要素も崩壊像に属する。**証明** `Lset-out`{.Agda} により、`Lset β`{.Agda} の要素 `x`{.Agda} は、層化存在量化の意味で、ある `Lset δ`{.Agda} (`δ ∈ β`{.Agda}) における定義可能部分集合である。次の関数 `go`{.Agda} がそのような `δ`{.Agda} を一つ扱う。
<!--/-->

```agda
    Lβ⊆πX : (x : S) → x ∈ᵗ Lset β → x ∈ᵗ C.πX
    Lβ⊆πX x x∈Lβ = rec♯ ((x ∈ C.πX) .fst) ((x ∈ C.πX) .snd) go (Lset-out β x x∈Lβ)
      where
```

<!--en-->
For a given `δ`{.Agda} with `x` among the definable subsets of its stage, the goal is again a null proposition, and `β-succ`{.Agda} provides an ordinal `γ`{.Agda} between `δ`{.Agda} and `β`{.Agda}.
<!--zh-->
对给定的 `δ`{.Agda}，`x` 属于其[层]{.term-ref #stage}的可定义子集，目标仍是零化命题，`β-succ`{.Agda} 提供介于 `δ`{.Agda} 与 `β`{.Agda} 之间的序数 `γ`{.Agda}。
<!--ja-->
`x` がその段階の定義可能部分集合に含まれるような `δ`{.Agda} が与えられたとき、目標はやはり零化命題であり、`β-succ`{.Agda} が `δ`{.Agda} と `β`{.Agda} の間にある順序数 `γ`{.Agda} を与える。
<!--/-->

```agda
      go : Σ[ δ ∶ S ] ((δ ∈ᵗ β) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → x ∈ᵗ C.πX
      go (δ , δ∈β , x∈𝒟ₒδ) = rec♯ ((x ∈ C.πX) .fst) ((x ∈ C.πX) .snd)
```

<!--en-->
Then `x`{.Agda} belongs to `Lset γ`{.Agda}, because `δ ∈ γ`{.Agda} (`Lset-in`{.Agda}). The stage `Lset γ`{.Agda} belongs to the image by the closure `stageIn`{.Agda}, since `γ`{.Agda} is an ordinal of the image, and the image is transitive, so `x`{.Agda} belongs to it.
<!--zh-->
于是 `x`{.Agda} 属于 `Lset γ`{.Agda}，因为 `δ ∈ γ`{.Agda} (`Lset-in`{.Agda})。`γ`{.Agda} 是像中的序数，由封闭性 `stageIn`{.Agda}，[层]{.term-ref #stage} `Lset γ`{.Agda} 属于像；像是传递的，所以 `x`{.Agda} 属于像。
<!--ja-->
このとき、`δ ∈ γ`{.Agda} により `x`{.Agda} は `Lset γ`{.Agda} に属する (`Lset-in`{.Agda})。`γ`{.Agda} は像の順序数なので、閉性 `stageIn`{.Agda} により段階 `Lset γ`{.Agda} は像に属し、像は推移的なので `x`{.Agda} は像に属する。
<!--/-->

```agda
        (λ u → C.πX-trans {x = Lset (u .fst)} {y = x}
                 (Lset-in (u .fst) δ x (u .snd .snd .fst) x∈𝒟ₒδ)
                 (stageIn (u .fst) (u .snd .fst) (β∈πX (u .fst) (u .snd .snd .snd))))
        (β-succ δ δ∈β)
```

<!--en-->
**Lemma** (`ext`{.Agda}) The collapse image equals `Lset β`{.Agda}. **Proof** The two inclusions `πX⊆Lβ`{.Agda} and `Lβ⊆πX`{.Agda} give the equality by the extensionality of `V♯`{.Agda}.
<!--zh-->
**引理** (`ext`{.Agda}) 塌缩像等于 `Lset β`{.Agda}。**证明** 两个包含 `πX⊆Lβ`{.Agda} 与 `Lβ⊆πX`{.Agda} 借 `V♯`{.Agda} 的外延性给出等式。
<!--ja-->
**補題** (`ext`{.Agda}) 崩壊像は `Lset β`{.Agda} に等しい。**証明** 二つの包含 `πX⊆Lβ`{.Agda} と `Lβ⊆πX`{.Agda} から、`V♯`{.Agda} の外延性により等式が得られる。
<!--/-->

```agda
    ext : C.πX ≡ Lset β
    ext = extensionality C.πX (Lset β) πX⊆Lβ Lβ⊆πX
```

<!--en-->
**Theorem** (`condenses`{.Agda}) The collapse image of the hull is a stage: there is an ordinal `γ`{.Agda} such that `πX`{.Agda} equals `Lset γ`{.Agda}. **Proof** The ordinal is `β`{.Agda}, by `β-isOrd`{.Agda} and `ext`{.Agda}.
<!--zh-->
**定理** (`condenses`{.Agda}) 壳的塌缩像是一个[层]{.term-ref #stage}：存在序数 `γ`{.Agda} 使 `πX`{.Agda} 等于 `Lset γ`{.Agda}。**证明** 这个序数是 `β`{.Agda}，由 `β-isOrd`{.Agda} 与 `ext`{.Agda} 得出。
<!--ja-->
**定理** (`condenses`{.Agda}) 包の崩壊像は段階である。順序数 `γ`{.Agda} で `πX`{.Agda} が `Lset γ`{.Agda} に等しいものが存在する。**証明** その順序数は `β`{.Agda} で、`β-isOrd`{.Agda} と `ext`{.Agda} による。
<!--/-->

```agda
    condenses : Σ[ γ ∶ S ] (IsOrd γ × (C.πX ≡ Lset γ))
    condenses = β , β-isOrd , ext
```

</div>
</details>

</div>
</details>


<!--en-->
## A starting set and the extensionality of the hull

The hull construction takes a starting set `X`{.Agda} contained in a stage `Lset lam`{.Agda}, and the collapse is injective only on an extensional set. This section prepares both. The first module builds a concrete starting set, the union of a stage `Lset α`{.Agda} with one further point `x`{.Agda}. It checks that this set lies in a larger stage, that the empty set belongs to the ordinal index of that stage, as the hull module asks, and that the set is transitive. The second proves that the hull of any starting set is extensional.
<!--zh-->
## 起始集合与壳的外延性

壳的构造需要一个含于[层]{.term-ref #stage} `Lset lam`{.Agda} 的起始集合 `X`{.Agda}，而塌缩只在外延集合上单射。本节为这两点做准备。第一个模块构造一个具体的起始集合，即[层]{.term-ref #stage} `Lset α`{.Agda} 与另一个点 `x`{.Agda} 的并。它验证这个集合含于更大的[层]{.term-ref #stage}，空集属于该[层]{.term-ref #stage}的序数索引 (这是壳模块的要求)，并且这个集合是传递的。第二个模块证明任意起始集合的壳都是外延的。
<!--ja-->
## 始集合と包の外延性

包の構成には、段階 `Lset lam`{.Agda} に含まれる始集合 `X`{.Agda} が必要であり、崩壊が単射になるのは外延的な集合の上だけである。本節はこの二つを準備する。最初のモジュールは具体的な始集合、すなわち段階 `Lset α`{.Agda} にもう一つの点 `x`{.Agda} を加えた和集合を作る。この集合がより大きな段階に含まれること、空集合がその段階の順序数の添字に属すること (包のモジュールの要求である)、そしてこの集合が推移的であることを確かめる。二つ目のモジュールは、任意の始集合の包が外延的であることを証明する。
<!--/-->

<!--en-->
The module `UnionKit`{.Agda} fixes ordinals `α`{.Agda} and `lam`{.Agda} with `α ∈ lam`{.Agda}, an infinite `α`{.Agda} (not a member of `ω`{.Agda}), and a set `x`{.Agda} that is contained in `Lset α`{.Agda} and belongs to `Lset lam`{.Agda}.
<!--zh-->
模块 `UnionKit`{.Agda} 固定满足 `α ∈ lam`{.Agda} 的序数 `α`{.Agda} 与 `lam`{.Agda}、无穷的 `α`{.Agda} (它不属于 `ω`{.Agda})，以及含于 `Lset α`{.Agda} 且属于 `Lset lam`{.Agda} 的集合 `x`{.Agda}。
<!--ja-->
モジュール `UnionKit`{.Agda} は、`α ∈ lam`{.Agda} をみたす順序数 `α`{.Agda} と `lam`{.Agda}、無限な `α`{.Agda} (`ω`{.Agda} に属さない)、そして `Lset α`{.Agda} に含まれ `Lset lam`{.Agda} に属する集合 `x`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module UnionKit (α lam x : S) (ordα : IsOrd α) (ordλ : IsOrd lam)
  (α∈λ : α ∈ᵗ lam) (x⊆Lα : (z : S) → z ∈ᵗ x → z ∈ᵗ Lset α)
  (x∈Lλ : x ∈ᵗ Lset lam) (α∉ω : α ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`X`{.Agda}) The starting set is the union of the stage `Lset α`{.Agda} and the singleton of `x`{.Agda}.
<!--zh-->
**定义** (`X`{.Agda}) 起始集合是[层]{.term-ref #stage} `Lset α`{.Agda} 与 `x`{.Agda} 的单元素集的并。
<!--ja-->
**定義** (`X`{.Agda}) 始集合は、段階 `Lset α`{.Agda} と `x`{.Agda} の一元集合の和集合である。
<!--/-->

```agda
  X : S
  X = Lset α ∪ ⁅ x ⁆s
```

<!--en-->
**Lemma** (`x∈X`{.Agda}) The extra point belongs to the starting set, through the right side of the union: `x`{.Agda} belongs to its own singleton.
<!--zh-->
**引理** (`x∈X`{.Agda}) 额外的点经由并的右侧属于起始集合：`x`{.Agda} 属于它自己的单元素集。
<!--ja-->
**補題** (`x∈X`{.Agda}) 追加した点は、和集合の右側を通って始集合に属する。`x`{.Agda} は自身の一元集合に属するからである。
<!--/-->

```agda
  x∈X : x ∈ᵗ X
  x∈X = cup-inr (Lset α) ⁅ x ⁆s x (singl← refl)
```

<!--en-->
**Lemma** (`Lα∈X`{.Agda}) Every member of the stage belongs to the starting set, through the left side of the union.
<!--zh-->
**引理** (`Lα∈X`{.Agda}) [层]{.term-ref #stage}的每个成员经由并的左侧属于起始集合。
<!--ja-->
**補題** (`Lα∈X`{.Agda}) 段階のどの要素も、和集合の左側を通って始集合に属する。
<!--/-->

```agda
  Lα∈X : (z : S) → z ∈ᵗ Lset α → z ∈ᵗ X
  Lα∈X = cup-inl (Lset α) ⁅ x ⁆s
```

<!--en-->
**Lemma** (`sgl≡`{.Agda}) Every member of the singleton of `x`{.Agda} equals `x`{.Agda}.
<!--zh-->
**引理** (`sgl≡`{.Agda}) `x`{.Agda} 的单元素集的每个成员都等于 `x`{.Agda}。
<!--ja-->
**補題** (`sgl≡`{.Agda}) `x`{.Agda} の一元集合のどの要素も `x`{.Agda} に等しい。
<!--/-->

```agda
  sgl≡ : (z : S) → z ∈ᵗ ⁅ x ⁆s → z ≡ x
  sgl≡ = sgl-out x
```

<!--en-->
**Lemma** (`X-mem`{.Agda}) Membership in the starting set splits into two cases: in the sheaf existential, a member belongs either to the stage `Lset α`{.Agda} or to the singleton of `x`{.Agda}.
<!--zh-->
**引理** (`X-mem`{.Agda}) 属于起始集合分为两种情形：在层化存在量化中，成员或者属于[层]{.term-ref #stage} `Lset α`{.Agda}，或者属于 `x`{.Agda} 的单元素集。
<!--ja-->
**補題** (`X-mem`{.Agda}) 始集合への所属は二つの場合に分かれる。層化存在量化の意味で、要素は段階 `Lset α`{.Agda} に属するか、`x`{.Agda} の一元集合に属する。
<!--/-->

```agda
  X-mem : (z : S) → z ∈ᵗ X → ∥ (z ∈ᵗ Lset α) ⊎ (z ∈ᵗ ⁅ x ⁆s) ∥♯[ ℓ ]
  X-mem = cup-out (Lset α) ⁅ x ⁆s
```

<!--en-->
**Lemma** (`X⊆Lλ`{.Agda}) The starting set is contained in the larger stage `Lset lam`{.Agda}. **Proof** The goal is a null proposition, so the case distinction `X-mem`{.Agda} can be eliminated by `rec♯`{.Agda}.
<!--zh-->
**引理** (`X⊆Lλ`{.Agda}) 起始集合含于更大的[层]{.term-ref #stage} `Lset lam`{.Agda}。**证明** 目标是零化命题，所以可以用 `rec♯`{.Agda} 消去分情形 `X-mem`{.Agda}。
<!--ja-->
**補題** (`X⊆Lλ`{.Agda}) 始集合はより大きな段階 `Lset lam`{.Agda} に含まれる。**証明** 目標は零化命題なので、場合分け `X-mem`{.Agda} を `rec♯`{.Agda} で除去できる。
<!--/-->

```agda
  X⊆Lλ : (z : S) → z ∈ᵗ X → z ∈ᵗ Lset lam
  X⊆Lλ z z∈X = rec♯ ((z ∈ Lset lam) .fst) ((z ∈ Lset lam) .snd)
```

<!--en-->
A member on the stage side is moved from `Lset α`{.Agda} to `Lset lam`{.Agda} by the monotonicity of the stages (`Lset-mono`{.Agda}), since `α ∈ lam`{.Agda}. A member on the singleton side equals `x`{.Agda}, which belongs to `Lset lam`{.Agda} by hypothesis.
<!--zh-->
[层]{.term-ref #stage}一侧的成员，因 `α ∈ lam`{.Agda}，由各[层]{.term-ref #stage}的单调性 (`Lset-mono`{.Agda}) 从 `Lset α`{.Agda} 移到 `Lset lam`{.Agda}。单元素集一侧的成员等于 `x`{.Agda}，而 `x`{.Agda} 按假设属于 `Lset lam`{.Agda}。
<!--ja-->
段階の側の要素は、`α ∈ lam`{.Agda} なので、段階の単調性 (`Lset-mono`{.Agda}) によって `Lset α`{.Agda} から `Lset lam`{.Agda} へ移る。一元集合の側の要素は `x`{.Agda} に等しく、`x`{.Agda} は仮定により `Lset lam`{.Agda} に属する。
<!--/-->

```agda
    (⊎-rec (λ z∈Lα → Lset-mono {α = lam} {β = α} α∈λ z∈Lα)
           (λ z∈sgl → subst (_∈ᵗ Lset lam) (sym (sgl≡ z z∈sgl)) x∈Lλ))
    (X-mem z z∈X)
```

<!--en-->
**Lemma** (`Xtr`{.Agda}) The starting set is transitive. **Proof** Let `b`{.Agda} belong to `a`{.Agda}, which belongs to the starting set. Again the goal is null, and `X-mem`{.Agda} splits the membership of `a`{.Agda}.
<!--zh-->
**引理** (`Xtr`{.Agda}) 起始集合是传递的。**证明** 设 `b`{.Agda} 属于 `a`{.Agda}，而 `a`{.Agda} 属于起始集合。目标仍是零化命题，`X-mem`{.Agda} 把 `a`{.Agda} 的成员关系分情形。
<!--ja-->
**補題** (`Xtr`{.Agda}) 始集合は推移的である。**証明** `b`{.Agda} が `a`{.Agda} に属し、`a`{.Agda} が始集合に属するとする。ここでも目標は零化命題であり、`X-mem`{.Agda} が `a`{.Agda} の所属を場合分けする。
<!--/-->

```agda
  Xtr : isTransV X
  Xtr {x = a} {y = b} b∈a a∈X = rec♯ ((b ∈ X) .fst) ((b ∈ X) .snd)
```

<!--en-->
If `a`{.Agda} belongs to the stage, then `b`{.Agda} belongs to it by the transitivity of the stage (`Lset-trans`{.Agda}). If `a`{.Agda} equals `x`{.Agda}, then `b`{.Agda} belongs to `x`{.Agda}, and `x`{.Agda} is contained in the stage by hypothesis. In both cases `b`{.Agda} belongs to the stage, hence to the starting set.
<!--zh-->
若 `a`{.Agda} 属于[层]{.term-ref #stage}，则由[层]{.term-ref #stage}的传递性 (`Lset-trans`{.Agda}) `b`{.Agda} 也属于它。若 `a`{.Agda} 等于 `x`{.Agda}，则 `b`{.Agda} 属于 `x`{.Agda}，而 `x`{.Agda} 按假设含于该[层]{.term-ref #stage}。两种情形中 `b`{.Agda} 都属于该[层]{.term-ref #stage}，因而属于起始集合。
<!--ja-->
`a`{.Agda} が段階に属するなら、段階の推移性 (`Lset-trans`{.Agda}) により `b`{.Agda} もそれに属する。`a`{.Agda} が `x`{.Agda} に等しいなら、`b`{.Agda} は `x`{.Agda} に属し、`x`{.Agda} は仮定により段階に含まれる。どちらの場合も `b`{.Agda} は段階に属し、したがって始集合に属する。
<!--/-->

```agda
    (⊎-rec (λ a∈Lα → Lα∈X b (Lset-trans α b∈a a∈Lα))
           (λ a∈sgl → Lα∈X b (x⊆Lα b (subst (b ∈ᵗ_) (sgl≡ a a∈sgl) b∈a))))
    (X-mem a a∈X)
```

<!--en-->
**Lemma** (`one∈α`{.Agda}) The number one belongs to `α`{.Agda}. **Proof** The ordinals `α`{.Agda} and `ω`{.Agda} are compared by the trichotomy of ordinals (`ord-tri`{.Agda}). The goal is null, so the sheaf existential of the comparison can be eliminated, and it remains to treat the three outcomes.
<!--zh-->
**引理** (`one∈α`{.Agda}) 数 1 属于 `α`{.Agda}。**证明** 序数 `α`{.Agda} 与 `ω`{.Agda} 借序数的三分律 (`ord-tri`{.Agda}) 比较。目标是零化命题，所以可以消去比较的层化存在量化，剩下要处理三种结果。
<!--ja-->
**補題** (`one∈α`{.Agda}) 数 1 は `α`{.Agda} に属する。**証明** 順序数 `α`{.Agda} と `ω`{.Agda} を、順序数の三分律 (`ord-tri`{.Agda}) で比べる。目標は零化命題なので、比較の層化存在量化を除去でき、三つの結果を扱えばよい。
<!--/-->

```agda
  one∈α : sucV ∅ ∈ᵗ α
  one∈α = rec♯ ((sucV ∅ ∈ α) .fst) ((sucV ∅ ∈ α) .snd)
```

<!--en-->
If `α`{.Agda} belongs to `ω`{.Agda}, this contradicts the hypothesis that `α`{.Agda} is infinite. If `α`{.Agda} equals `ω`{.Agda}, the number one belongs to `α`{.Agda} because it belongs to `ω`{.Agda}. If `ω`{.Agda} belongs to `α`{.Agda}, the number one belongs to `ω`{.Agda}, hence to `α`{.Agda}, because `α`{.Agda} is transitive.
<!--zh-->
若 `α`{.Agda} 属于 `ω`{.Agda}，这与 `α`{.Agda} 是无穷的假设矛盾。若 `α`{.Agda} 等于 `ω`{.Agda}，数 1 属于 `α`{.Agda}，因为它属于 `ω`{.Agda}。若 `ω`{.Agda} 属于 `α`{.Agda}，数 1 属于 `ω`{.Agda}，由于 `α`{.Agda} 传递，它也属于 `α`{.Agda}。
<!--ja-->
`α`{.Agda} が `ω`{.Agda} に属するなら、`α`{.Agda} が無限であるという仮定に反する。`α`{.Agda} が `ω`{.Agda} に等しいなら、数 1 は `ω`{.Agda} に属するので `α`{.Agda} に属する。`ω`{.Agda} が `α`{.Agda} に属するなら、数 1 は `ω`{.Agda} に属し、`α`{.Agda} が推移的なので `α`{.Agda} にも属する。
<!--/-->

```agda
    (⊎-rec (λ α∈ω → ⊥₀-rec (α∉ω α∈ω))
      (⊎-rec (λ α≡ω → subst (sucV ∅ ∈ᵗ_) (sym α≡ω) (#∈ω 1))
             (λ ω∈α → ordα .fst (#∈ω 1) ω∈α)))
```

<!--en-->
The comparison is the trichotomy of the two ordinals `α`{.Agda} and `ω`{.Agda}, which are ordinals by `ordα`{.Agda} and `ω-ord`{.Agda}.
<!--zh-->
比较用的是两个序数 `α`{.Agda} 与 `ω`{.Agda} 的三分律，它们分别由 `ordα`{.Agda} 与 `ω-ord`{.Agda} 知是序数。
<!--ja-->
比較に使うのは二つの順序数 `α`{.Agda} と `ω`{.Agda} の三分律で、これらは `ordα`{.Agda} と `ω-ord`{.Agda} により順序数である。
<!--/-->

```agda
    (ord-tri α ordα ω ω-ord)
```

<!--en-->
**Lemma** (`∅∈Lset1`{.Agda}) The empty set belongs to the stage at the number one. By `Lset-suc`{.Agda} this stage is the definable power set of the stage at the empty set, and the empty set is definable (`∅∈𝒟ₒ`{.Agda}).
<!--zh-->
**引理** (`∅∈Lset1`{.Agda}) 空集属于数 1 处的[层]{.term-ref #stage}。由 `Lset-suc`{.Agda}，这个[层]{.term-ref #stage}是空集处那一[层]{.term-ref #stage}的可定义幂集，而空集是可定义的 (`∅∈𝒟ₒ`{.Agda})。
<!--ja-->
**補題** (`∅∈Lset1`{.Agda}) 空集合は数 1 における段階に属する。`Lset-suc`{.Agda} により、この段階は空集合における段階の定義可能冪集合であり、空集合は定義可能である (`∅∈𝒟ₒ`{.Agda})。
<!--/-->

```agda
  ∅∈Lset1 : ∅ ∈ᵗ Lset (sucV ∅)
  ∅∈Lset1 = subst (∅ ∈ᵗ_) (sym (Lset-suc ∅)) (∅∈𝒟ₒ ∅)
```

<!--en-->
**Lemma** (`∅∈Lλ`{.Agda}) The empty set belongs to the stage `Lset lam`{.Agda}. The monotonicity of the stages moves it first from the stage at one to `Lset α`{.Agda}, since `one∈α`{.Agda}, and then to `Lset lam`{.Agda}, since `α ∈ lam`{.Agda}.
<!--zh-->
**引理** (`∅∈Lλ`{.Agda}) 空集属于[层]{.term-ref #stage} `Lset lam`{.Agda}。各[层]{.term-ref #stage}的单调性先因 `one∈α`{.Agda} 把它从数 1 处的[层]{.term-ref #stage}移到 `Lset α`{.Agda}，再因 `α ∈ lam`{.Agda} 移到 `Lset lam`{.Agda}。
<!--ja-->
**補題** (`∅∈Lλ`{.Agda}) 空集合は段階 `Lset lam`{.Agda} に属する。段階の単調性により、まず `one∈α`{.Agda} なので数 1 における段階から `Lset α`{.Agda} へ、次に `α ∈ lam`{.Agda} なので `Lset lam`{.Agda} へ移る。
<!--/-->

```agda
  ∅∈Lλ : ∅ ∈ᵗ Lset lam
  ∅∈Lλ = Lset-mono {α = lam} {β = α} α∈λ (Lset-mono {α = α} {β = sucV ∅} one∈α ∅∈Lset1)
```

<!--en-->
**Lemma** (`∅∈λ`{.Agda}) The empty set belongs to the ordinal `lam`{.Agda} itself. **Proof** A member of the stage `Lset lam`{.Agda} has its rank in `lam`{.Agda} (`rank-Lset`{.Agda}), and the rank of the empty set is the empty set (`rank-fix`{.Agda}).
<!--zh-->
**引理** (`∅∈λ`{.Agda}) 空集属于序数 `lam`{.Agda} 本身。**证明** [层]{.term-ref #stage} `Lset lam`{.Agda} 的成员的秩属于 `lam`{.Agda} (`rank-Lset`{.Agda})，而空集的秩就是空集 (`rank-fix`{.Agda})。
<!--ja-->
**補題** (`∅∈λ`{.Agda}) 空集合は順序数 `lam`{.Agda} 自身に属する。**証明** 段階 `Lset lam`{.Agda} の要素のランクは `lam`{.Agda} に属し (`rank-Lset`{.Agda})、空集合のランクは空集合である (`rank-fix`{.Agda})。
<!--/-->

```agda
  ∅∈λ : ∅ ∈ᵗ lam
  ∅∈λ = subst (_∈ᵗ lam) (rank-fix ∅ ∅-ord) (rank-Lset lam ordλ ∅ ∅∈Lλ)
```

</div>
</details>

<!--en-->
The hull of any starting set is extensional. The hull `M`{.Agda} is elementary in the stage, and the statement `isExt`{.Agda} that is needed says that two members of `M`{.Agda} with the same members among the members of `M`{.Agda} are equal. Let `x`{.Agda} and `y`{.Agda} be such members. No set can lie in the symmetric difference of `x`{.Agda} and `y`{.Agda}: such a set would belong to the stage by transitivity, so the stage would satisfy a formula saying that the symmetric difference is nonempty, and elementarity would move the witness into the hull, where it contradicts the agreement of `x`{.Agda} and `y`{.Agda} on the members of `M`{.Agda}. Since membership has small copies, the absence of a point in the symmetric difference gives both inclusions, and the extensionality of `V♯`{.Agda} gives `x ≡ y`{.Agda}. The module `HullExt`{.Agda} takes the data of the hull module.
<!--zh-->
任意起始集合的壳都是外延的。壳 `M`{.Agda} 在该[层]{.term-ref #stage}中是初等的，所需的 `isExt`{.Agda} 说：`M`{.Agda} 中在 `M`{.Agda} 的成员之间成员相同的两个成员相等。设 `x`{.Agda} 与 `y`{.Agda} 是这样的两个成员。没有集合能落入 `x`{.Agda} 与 `y`{.Agda} 的对称差：这样的集合由传递性属于该[层]{.term-ref #stage}，于是该[层]{.term-ref #stage}满足一条说对称差非空的公式，初等性把见证移入壳，在那里它与 `x`{.Agda}、`y`{.Agda} 在 `M`{.Agda} 的成员上一致这一假设矛盾。成员关系有小副本，所以对称差中没有点就给出两个包含，`V♯`{.Agda} 的外延性再给出 `x ≡ y`{.Agda}。模块 `HullExt`{.Agda} 接收壳模块的资料。
<!--ja-->
任意の始集合の包は外延的である。包 `M`{.Agda} は段階の中で初等的であり、必要なのは `isExt`{.Agda} である。それは、`M`{.Agda} の二つの要素が `M`{.Agda} の要素の間で同じ要素をもつなら等しい、ということである。そのような要素を `x`{.Agda} と `y`{.Agda} とする。`x`{.Agda} と `y`{.Agda} の対称差に入る集合はない。そのような集合は推移性により段階に属し、したがって段階は対称差が空でないと述べる論理式を満たす。初等性がその証人を包に移すと、そこでそれは `x`{.Agda} と `y`{.Agda} が `M`{.Agda} の要素の上で一致するという仮定に矛盾する。所属は小さな複製をもつので、対称差に点がないことから二つの包含が得られ、`V♯`{.Agda} の外延性が `x ≡ y`{.Agda} を与える。モジュール `HullExt`{.Agda} は包のモジュールのデータを受け取る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HullExt (α : S) (ordα : IsOrd α)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset α) (∅∈α : ∅ ∈ᵗ α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The stage module, the hull module and the substructure module are instantiated as in `HullElemDown`{.Agda}.
<!--zh-->
[层]{.term-ref #stage}模块、壳模块与子结构模块像在 `HullElemDown`{.Agda} 中那样实例化。
<!--ja-->
段階のモジュール、包のモジュール、部分構造のモジュールを、`HullElemDown`{.Agda} と同じように具体化する。
<!--/-->

```agda
  module ASt = AtStage α ordα using ( module AbsL; module AtM; module Hull; SL )
  module H = ASt.Hull X X⊆L ∅∈α using ( module T; Hull⊆L )
  module A = ASt.AtM H.T.Hull H.Hull⊆L using ( SM; inL; module SemM )
```

<!--en-->
The elementarity `elem`{.Agda} of the hull in the stage is taken from `HullElemDown`{.Agda}, and `Mse`{.Agda} is the satisfaction in the hull.
<!--zh-->
壳在[层]{.term-ref #stage}中的初等性 `elem`{.Agda} 取自 `HullElemDown`{.Agda}，`Mse`{.Agda} 是壳中的满足关系。
<!--ja-->
包の段階における初等性 `elem`{.Agda} は `HullElemDown`{.Agda} から取り、`Mse`{.Agda} は包における充足関係である。
<!--/-->

```agda
  module E = HullElemDown α ordα X X⊆L ∅∈α using ( elem )
  module Mse = A.SemM.At A.SM id using ( _⊨_ )
```

<!--en-->
**Definition** (`M`{.Agda}) The set `M`{.Agda} is the hull of `X`{.Agda}.
<!--zh-->
**定义** (`M`{.Agda}) 集合 `M`{.Agda} 是 `X`{.Agda} 的壳。
<!--ja-->
**定義** (`M`{.Agda}) 集合 `M`{.Agda} は `X`{.Agda} の包である。
<!--/-->

```agda
  M : S
  M = H.T.Hull
```

<!--en-->
**Definition** (`Different`{.Agda}) A set `z`{.Agda} lies in the symmetric difference of `x`{.Agda} and `y`{.Agda} when it belongs to one of them and not to the other. The negations are host negations, that is, functions into the empty type.
<!--zh-->
**定义** (`Different`{.Agda}) 集合 `z`{.Agda} 在 `x`{.Agda} 与 `y`{.Agda} 的对称差中，当且仅当它属于其中之一而不属于另一个。这里的否定是宿主的否定，也就是通向空类型的函数。
<!--ja-->
**定義** (`Different`{.Agda}) 集合 `z`{.Agda} が `x`{.Agda} と `y`{.Agda} の対称差にあるとは、二つの一方に属し他方に属さないことである。ここでの否定はホストの否定、すなわち空型への関数である。
<!--/-->

```agda
  Different : S → S → S → Type (ℓ-suc ℓ)
  Different x y z = ((z ∈ᵗ x) × (z ∈ᵗ y → ⊥₀)) ⊎ ((z ∈ᵗ y) × (z ∈ᵗ x → ⊥₀))
```

<!--en-->
**Definition** (`φ`{.Agda}) The symmetric difference as a formula with one free variable. For two members `x`{.Agda} and `y`{.Agda} of the hull, used as constants, it says that the variable belongs to `x`{.Agda} and not to `y`{.Agda}, or to `y`{.Agda} and not to `x`{.Agda}. The negation is the negation of the formula language.
<!--zh-->
**定义** (`φ`{.Agda}) 对称差写成含一个自由变元的公式。对作为常元使用的壳的两个成员 `x`{.Agda} 与 `y`{.Agda}，它说该变元属于 `x`{.Agda} 而不属于 `y`{.Agda}，或者属于 `y`{.Agda} 而不属于 `x`{.Agda}。这里的否定是公式语言的否定。
<!--ja-->
**定義** (`φ`{.Agda}) 対称差を、自由変数を一つもつ論理式として書く。定数として使う包の二つの要素 `x`{.Agda} と `y`{.Agda} について、それは、変数が `x`{.Agda} に属し `y`{.Agda} に属さないか、`y`{.Agda} に属し `x`{.Agda} に属さないことを述べる。否定は論理式の言語の否定である。
<!--/-->

```agda
  φ : A.SM → A.SM → Formula A.SM 1
  φ x y = ((var zero ∈̇ con x) ∧̇ (¬̇ (var zero ∈̇ con y)))
        ∨̇ ((var zero ∈̇ con y) ∧̇ (¬̇ (var zero ∈̇ con x)))
```

<!--en-->
**Lemma** (`outer`{.Agda}) If `z`{.Agda} lies in the symmetric difference of two members `u`{.Agda} and `v`{.Agda} of the hull, then the stage satisfies the existential formula `∃̇ φ`{.Agda} for these two, in the sheaf existential, with `z`{.Agda} as the witness. **Proof** The satisfaction of the formula `φ`{.Agda} is read in the stage, where the host negations have to be turned into negations of the formula language.
<!--zh-->
**引理** (`outer`{.Agda}) 若 `z`{.Agda} 在壳的两个成员 `u`{.Agda} 与 `v`{.Agda} 的对称差中，则在层化存在量化中，[层]{.term-ref #stage}对这两个成员满足存在公式 `∃̇ φ`{.Agda}，见证是 `z`{.Agda}。**证明** 公式 `φ`{.Agda} 的满足关系在[层]{.term-ref #stage}中读取，其中宿主的否定必须变成公式语言的否定。
<!--ja-->
**補題** (`outer`{.Agda}) `z`{.Agda} が包の二つの要素 `u`{.Agda} と `v`{.Agda} の対称差にあるなら、段階は、この二つについて存在論理式 `∃̇ φ`{.Agda} を層化存在量化の意味で満たし、証人は `z`{.Agda} である。**証明** 論理式 `φ`{.Agda} の充足は段階で読まれ、そこではホストの否定を論理式の言語の否定に変えなければならない。
<!--/-->

```agda
  outer : (u v : S) (u∈M : u ∈ᵗ M) (v∈M : v ∈ᵗ M) → (z : S) → Different u v z
        → ∥ Σ[ a ∶ ASt.SL ] ⟨ (a ∷ []) ASt.AbsL.⊨ᵐ (mapFo A.inL (φ (u , u∈M) (v , v∈M))) ⟩♯ ∥♯[ ℓ ]
  outer u v u∈M v∈M z d = ∣ a , ∣ objectDifferent d ∣♯ ∣♯
    where
```

<!--en-->
The negation of the formula language is an implication into falsity, whose underlying type is a function into the lifted empty type. The function `objectDifferent`{.Agda} lifts the host negations to this form, by cases on the two sides of the symmetric difference.
<!--zh-->
公式语言的否定是通向假的蕴涵，它的底层类型是通向被提升的空类型的函数。函数 `objectDifferent`{.Agda} 对对称差的两侧分情形，把宿主的否定提升成这种形式。
<!--ja-->
論理式の言語の否定は偽への含意であり、その基礎型は持ち上げた空型への関数である。関数 `objectDifferent`{.Agda} は、対称差の二つの側で場合分けして、ホストの否定をこの形に持ち上げる。
<!--/-->

```agda
    objectDifferent : Different u v z
                    → ((z ∈ᵗ u) × (z ∈ᵗ v → Lift {j = ℓ-suc ℓ} ⊥₀)) ⊎ ((z ∈ᵗ v) × (z ∈ᵗ u → Lift {j = ℓ-suc ℓ} ⊥₀))
    objectDifferent (inl (zu , nzv)) = inl (zu , λ zv → lift (nzv zv))
    objectDifferent (inr (zv , nzu)) = inr (zv , λ zu → lift (nzu zu))
```

<!--en-->
The element `z`{.Agda} belongs to the stage, by the transitivity of the stage: it belongs to one of the two members of the hull, and each of them belongs to the stage.
<!--zh-->
元素 `z`{.Agda} 由[层]{.term-ref #stage}的传递性属于该[层]{.term-ref #stage}：它属于壳的两个成员之一，而它们都属于该[层]{.term-ref #stage}。
<!--ja-->
要素 `z`{.Agda} は段階の推移性により段階に属する。それは包の二つの要素の一方に属し、それらはどちらも段階に属する。
<!--/-->

```agda
    z∈L : z ∈ᵗ Lset α
    z∈L = ⊎-rec (λ w → Lset-trans α (w .fst) (H.Hull⊆L u u∈M))
                (λ w → Lset-trans α (w .fst) (H.Hull⊆L v v∈M)) d
```

<!--en-->
Paired with this membership, `z`{.Agda} is an element of the carrier of the stage, which is the witness.
<!--zh-->
`z`{.Agda} 与这个成员关系配成对，就是该[层]{.term-ref #stage}的载体的一个元素，也就是见证。
<!--ja-->
`z`{.Agda} をこの所属と対にしたものが段階の台の要素であり、それが証人である。
<!--/-->

```agda
    a : ASt.SL
    a = z , z∈L
```

<!--en-->
**Lemma** (`refute`{.Agda}) Two members `x`{.Agda} and `y`{.Agda} of the hull that have the same members among the members of the hull cannot be unequal: the agreements `ag1`{.Agda} and `ag2`{.Agda} and the assumption that `x ≡ y`{.Agda} fails lead to a contradiction. **Proof** By the extensionality of `V♯`{.Agda}, the equality `x ≡ y`{.Agda} follows from the two inclusions over all sets, and these are proved below.
<!--zh-->
**引理** (`refute`{.Agda}) 壳的两个成员 `x`{.Agda} 与 `y`{.Agda} 若在壳的成员之间成员相同，就不可能不相等：由一致性 `ag1`{.Agda} 与 `ag2`{.Agda} 以及 `x ≡ y`{.Agda} 不成立的假设，可推出矛盾。**证明** 由 `V♯`{.Agda} 的外延性，等式 `x ≡ y`{.Agda} 由对全体集合的两个包含得出，这两个包含在下面证明。
<!--ja-->
**補題** (`refute`{.Agda}) 包の二つの要素 `x`{.Agda} と `y`{.Agda} が包の要素の間で同じ要素をもつなら、それらが等しくないことはあり得ない。一致 `ag1`{.Agda} と `ag2`{.Agda}、および `x ≡ y`{.Agda} が成り立たないという仮定から、矛盾が導かれる。**証明** `V♯`{.Agda} の外延性により、等式 `x ≡ y`{.Agda} はすべての集合にわたる二つの包含から従い、この二つは以下で証明する。
<!--/-->

```agda
  refute : (x y : S) (x∈M : x ∈ᵗ M) (y∈M : y ∈ᵗ M)
         → (ag1 : (z : S) → z ∈ᵗ M → z ∈ᵗ x → z ∈ᵗ y)
         → (ag2 : (z : S) → z ∈ᵗ M → z ∈ᵗ y → z ∈ᵗ x)
         → (x ≡ y → ⊥₀) → ⊥₀
```

<!--en-->
The extensionality of `V♯`{.Agda} is applied to the inclusions `fwd`{.Agda} and `bwd`{.Agda}, and the contradiction is obtained from the assumed difference.
<!--zh-->
`V♯`{.Agda} 的外延性被用于包含 `fwd`{.Agda} 与 `bwd`{.Agda}，矛盾则来自假设的不同。
<!--ja-->
`V♯`{.Agda} の外延性を包含 `fwd`{.Agda} と `bwd`{.Agda} に適用し、矛盾は仮定した相違から得られる。
<!--/-->

```agda
  refute x y x∈M y∈M ag1 ag2 nxy = nxy (extensionality x y fwd bwd)
    where
```

<!--en-->
The two members of the hull are read as elements of the carrier of the hull, so that they can serve as constants of the formula `φ`{.Agda}.
<!--zh-->
壳的两个成员被读作壳的载体的元素，这样它们就可以充当公式 `φ`{.Agda} 的常元。
<!--ja-->
包の二つの要素を包の台の要素として読み、公式 `φ`{.Agda} の定数として使えるようにする。
<!--/-->

```agda
    xS : A.SM
    xS = x , x∈M
    yS : A.SM
    yS = y , y∈M
```

<!--en-->
**Lemma** (`diff`{.Agda}) No element lies in the symmetric difference of `x`{.Agda} and `y`{.Agda}. **Proof** Let `z`{.Agda} be such an element. The stage satisfies the existential formula by `outer`{.Agda}, and elementarity moves this to the hull, where the satisfaction is a sheaf existential. The goal is the empty type, so `absurd♯`{.Agda} lets us refute a witness in the hull.
<!--zh-->
**引理** (`diff`{.Agda}) 没有元素属于 `x`{.Agda} 与 `y`{.Agda} 的对称差。**证明** 设 `z`{.Agda} 是这样的元素。由 `outer`{.Agda}，[层]{.term-ref #stage}满足存在公式，初等性把它移到壳中，在那里满足关系是层化存在量化。目标是空类型，所以 `absurd♯`{.Agda} 允许我们反驳壳中的一个见证。
<!--ja-->
**補題** (`diff`{.Agda}) `x`{.Agda} と `y`{.Agda} の対称差に属する要素はない。**証明** `z`{.Agda} をそのような要素とする。`outer`{.Agda} により段階は存在論理式を満たし、初等性がこれを包に移す。そこでは充足は層化存在量化である。目標は空型なので、`absurd♯`{.Agda} により包の中の証人を一つ反駁すればよい。
<!--/-->

```agda
    diff : Σ[ z ∶ S ] Different x y z → ⊥₀
    diff (z , d) = absurd♯ inside h
      where
```

<!--en-->
The satisfaction in the hull is obtained from the satisfaction in the stage by transporting along the elementarity of the hull, applied to the existential formula at the empty environment.
<!--zh-->
壳中的满足关系，是把[层]{.term-ref #stage}中的满足关系沿壳的初等性 (用于空环境处的存在公式) 传递得到的。
<!--ja-->
包での充足は、段階での充足を、空の環境での存在論理式に適用した包の初等性に沿って移して得られる。
<!--/-->

```agda
      h : ⟨ [] Mse.⊨ (∃̇ (φ xS yS)) ⟩♯
      h = subst ⟨_⟩♯ (sym (E.elem 0 (∃̇ (φ xS yS)) [])) (outer x y x∈M y∈M z d)
```

<!--en-->
Let `b`{.Agda} be a witness in the hull. Its satisfaction of the formula is a sheaf disjunction, and `absurd♯`{.Agda} again reduces the goal to refuting each of the two sides.
<!--zh-->
设 `b`{.Agda} 是壳中的见证。它对公式的满足是层化的析取，`absurd♯`{.Agda} 再次把目标归结为反驳两侧各自的情形。
<!--ja-->
`b`{.Agda} を包の中の証人とする。それが論理式を満たすことは層化された選言であり、`absurd♯`{.Agda} が再び目標を二つの側のそれぞれの反駁に帰着させる。
<!--/-->

```agda
      inside : Σ[ b ∶ A.SM ] ⟨ (b ∷ []) Mse.⊨ φ xS yS ⟩♯ → ⊥₀
      inside (b , q) = absurd♯ cases q
        where
```

<!--en-->
If `b`{.Agda} belongs to `x`{.Agda} and not to `y`{.Agda}, the agreement `ag1`{.Agda} puts `b`{.Agda} in `y`{.Agda}, a contradiction. If `b`{.Agda} belongs to `y`{.Agda} and not to `x`{.Agda}, the agreement `ag2`{.Agda} gives the contradiction in the same way.
<!--zh-->
若 `b`{.Agda} 属于 `x`{.Agda} 而不属于 `y`{.Agda}，一致性 `ag1`{.Agda} 把 `b`{.Agda} 放进 `y`{.Agda}，矛盾。若 `b`{.Agda} 属于 `y`{.Agda} 而不属于 `x`{.Agda}，一致性 `ag2`{.Agda} 以同样的方式给出矛盾。
<!--ja-->
`b`{.Agda} が `x`{.Agda} に属し `y`{.Agda} に属さないなら、一致 `ag1`{.Agda} が `b`{.Agda} を `y`{.Agda} に入れて矛盾する。`b`{.Agda} が `y`{.Agda} に属し `x`{.Agda} に属さないなら、一致 `ag2`{.Agda} が同じようにして矛盾を与える。
<!--/-->

```agda
        cases : ((b .fst ∈ᵗ x) × (b .fst ∈ᵗ y → Lift ⊥₀)) ⊎ ((b .fst ∈ᵗ y) × (b .fst ∈ᵗ x → Lift ⊥₀)) → ⊥₀
        cases (inl (bx , nby)) = lower (nby (ag1 (b .fst) (b .snd) bx))
        cases (inr (by , nbx)) = lower (nbx (ag2 (b .fst) (b .snd) by))
```

<!--en-->
**Lemma** (`fwd`{.Agda}) Every member of `x`{.Agda} is a member of `y`{.Agda}. **Proof** Membership in `y`{.Agda} is a null proposition with a small copy, so by `null→stableˢ`{.Agda} it suffices to refute the assumption that `z`{.Agda} does not belong to `y`{.Agda}, and that assumption together with `z ∈ x`{.Agda} places `z`{.Agda} in the symmetric difference, against `diff`{.Agda}.
<!--zh-->
**引理** (`fwd`{.Agda}) `x`{.Agda} 的每个成员都是 `y`{.Agda} 的成员。**证明** 属于 `y`{.Agda} 是有小副本的零化命题，所以由 `null→stableˢ`{.Agda}，只需反驳 `z`{.Agda} 不属于 `y`{.Agda} 这一假设；该假设连同 `z ∈ x`{.Agda} 使 `z`{.Agda} 落入对称差，与 `diff`{.Agda} 矛盾。
<!--ja-->
**補題** (`fwd`{.Agda}) `x`{.Agda} のどの要素も `y`{.Agda} の要素である。**証明** `y`{.Agda} への所属は小さな複製をもつ零化命題なので、`null→stableˢ`{.Agda} により、`z`{.Agda} が `y`{.Agda} に属さないという仮定を反駁すれば十分である。その仮定と `z ∈ x`{.Agda} が `z`{.Agda} を対称差に入れ、`diff`{.Agda} に反する。
<!--/-->

```agda
    fwd : (z : S) → z ∈ᵗ x → z ∈ᵗ y
    fwd z zx = null→stableˢ ((z ∈ y) .fst) (∈-small z y) ((z ∈ y) .snd) λ nzy → diff (z , inl (zx , nzy))
```

<!--en-->
**Lemma** (`bwd`{.Agda}) Every member of `y`{.Agda} is a member of `x`{.Agda}, in the same way, with the roles of `x`{.Agda} and `y`{.Agda} exchanged.
<!--zh-->
**引理** (`bwd`{.Agda}) `y`{.Agda} 的每个成员都是 `x`{.Agda} 的成员，证明相同，只是 `x`{.Agda} 与 `y`{.Agda} 的角色互换。
<!--ja-->
**補題** (`bwd`{.Agda}) `y`{.Agda} のどの要素も `x`{.Agda} の要素である。証明は同じで、`x`{.Agda} と `y`{.Agda} の役割を入れ替える。
<!--/-->

```agda
    bwd : (z : S) → z ∈ᵗ y → z ∈ᵗ x
    bwd z zy = null→stableˢ ((z ∈ x) .fst) (∈-small z x) ((z ∈ x) .snd) λ nzx → diff (z , inr (zy , nzx))
```

<!--en-->
**Theorem** (`hullExt`{.Agda}) The hull is extensional. **Proof** The goal `x ≡ y`{.Agda} is a proposition, it has a small copy (`locallySmall`{.Agda}), and it is null because `V♯`{.Agda} is a sheaf (`sep`{.Agda}). So `null→stableˢ`{.Agda} reduces it to the refutation of the assumption `x ≢ y`{.Agda}, which is `refute`{.Agda}.
<!--zh-->
**定理** (`hullExt`{.Agda}) 壳是外延的。**证明** 目标 `x ≡ y`{.Agda} 是命题，它有小副本 (`locallySmall`{.Agda})，并且因为 `V♯`{.Agda} 是[层]{.term-ref #sheaf}而是零化命题 (`sep`{.Agda})。所以 `null→stableˢ`{.Agda} 把它归结为反驳假设 `x ≢ y`{.Agda}，这就是 `refute`{.Agda}。
<!--ja-->
**定理** (`hullExt`{.Agda}) 包は外延的である。**証明** 目標 `x ≡ y`{.Agda} は命題であり、小さな複製をもち (`locallySmall`{.Agda})、`V♯`{.Agda} が[層]{.term-ref #sheaf}なので零化命題である (`sep`{.Agda})。したがって `null→stableˢ`{.Agda} がそれを仮定 `x ≢ y`{.Agda} の反駁に帰着させ、それが `refute`{.Agda} である。
<!--/-->

```agda
  hullExt : isExt M
  hullExt x y x∈M y∈M ag1 ag2 =
    null→stableˢ ((x ≡ y) , trunc x y) (locallySmall x y) (λ P d f → sep P d x y f) (refute x y x∈M y∈M ag1 ag2)
```

</div>
</details>

<!--en-->
## Bounded formulas across the collapse

Bounded formulas without parameters are the formulas that every transitive set reads correctly. This section shows that they are also unchanged when the elements of the hull in an environment are replaced by their collapse values. There are three structures to compare: the hull, the stage that contains it, and the collapse image. The collapse isomorphism relates the hull to the collapse image, and the absoluteness of bounded formulas relates each transitive set to the ambient universe. The first module packages the absoluteness for a transitive set `U`{.Agda}.
<!--zh-->
## 有界公式跨过塌缩

无参的有界公式是每个传递集都能正确读出的公式。本节说明，把环境中壳的元素换成它们的塌缩值时，这些公式也保持不变。需要比较三个结构：壳、包含它的[层]{.term-ref #stage}，以及塌缩像。塌缩同构把壳与塌缩像联系起来，有界公式的绝对性把每个传递集与外围宇宙联系起来。第一个模块对传递集 `U`{.Agda} 打包这种绝对性。
<!--ja-->
## 崩壊を越える有界論理式

パラメータをもたない有界論理式は、どの推移的集合も正しく読む論理式である。本節では、環境の中の包の要素をその崩壊値に置き換えても、それらが不変であることを示す。比べる構造は三つある。包、それを含む段階、そして崩壊像である。崩壊の同型が包と崩壊像を結び、有界論理式の絶対性が各推移的集合を外側の宇宙に結ぶ。最初のモジュールは、推移的集合 `U`{.Agda} についてこの絶対性をまとめる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Unpack (U : S) (Utr : isTrans U) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The absoluteness module `Single`{.Agda} is applied to the transitive set `U`{.Agda}. It supplies the carrier of the restricted structure, its satisfaction, and the absoluteness `abs₀`{.Agda} of `Δ₀`{.Agda} formulas.
<!--zh-->
绝对性模块 `Single`{.Agda} 被用于传递集 `U`{.Agda}。它给出限制结构的载体、它的满足关系，以及 `Δ₀`{.Agda} 公式的绝对性 `abs₀`{.Agda}。
<!--ja-->
絶対性のモジュール `Single`{.Agda} を推移的集合 `U`{.Agda} に適用する。これは制限された構造の台、その充足関係、そして `Δ₀`{.Agda} 論理式の絶対性 `abs₀`{.Agda} を与える。
<!--/-->

```agda
  module Ab = FOL.Absoluteness.Single 𝒮ᵥ (λ x → (x ∈ U) .fst) Utr using ( SM; abs₀; _⊨ᵐ_ )
```

<!--en-->
**Lemma** (`read`{.Agda}) For a parameter-free `Δ₀`{.Agda} formula `φ`{.Agda} and an environment `δ`{.Agda} of elements of `U`{.Agda}, the embedded formula read in the restricted structure has the same truth value as `φ`{.Agda} read in `V♯`{.Agda} at the underlying sets. **Proof** The chain has three steps.
<!--zh-->
**引理** (`read`{.Agda}) 对无参的 `Δ₀`{.Agda} 公式 `φ`{.Agda} 和 `U`{.Agda} 的元素的环境 `δ`{.Agda}，嵌入后的公式在限制结构中读取的真值，与 `φ`{.Agda} 在 `V♯`{.Agda} 中对底层集合读取的真值相同。**证明** 链条有三步。
<!--ja-->
**補題** (`read`{.Agda}) パラメータをもたない `Δ₀`{.Agda} 論理式 `φ`{.Agda} と `U`{.Agda} の要素の環境 `δ`{.Agda} について、埋め込んだ論理式を制限された構造で読んだ真理値は、`φ`{.Agda} を `V♯`{.Agda} で基礎の集合について読んだ真理値に等しい。**証明** 連鎖は三段階である。
<!--/-->

```agda
  read : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec Ab.SM n)
       → (δ Ab.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
  read {n} {φ} dφ δ =
```

<!--en-->
The first step is the absoluteness `abs₀`{.Agda}, applied to the embedded formula with the `Δ₀`{.Agda} derivation relabelled by `mapΔ₀`{.Agda}.
<!--zh-->
第一步是绝对性 `abs₀`{.Agda}，它用于嵌入后的公式，其 `Δ₀`{.Agda} 推导经 `mapΔ₀`{.Agda} 改名。
<!--ja-->
第一段階は絶対性 `abs₀`{.Agda} で、埋め込んだ論理式に、`mapΔ₀`{.Agda} で改名した `Δ₀`{.Agda} の導出とともに適用する。
<!--/-->

```agda
      Ab.abs₀ (mapΔ₀ ⊥*-rec dφ) δ
```

<!--en-->
The second step is `embed-⊨`{.Agda}, which removes the relabelling of the embedding.
<!--zh-->
第二步是 `embed-⊨`{.Agda}，它去掉嵌入所带的常元改名。
<!--ja-->
第二段階は `embed-⊨`{.Agda} で、埋め込みに伴う定数の改名を取り除く。
<!--/-->

```agda
    ∙ embed-⊨ 𝒮ᵥ {K = Ab.SM} (λ p → p .fst) φ (map (λ p → p .fst) δ)
```

<!--en-->
The third step replaces the interpretation of the constants, which is a map out of the empty type and so unique by function extensionality.
<!--zh-->
第三步替换常元的解释，它是从空类型出发的映射，由函数外延性是唯一的。
<!--ja-->
第三段階は定数の解釈を取り替える。それは空の型からの写像なので、関数外延性により一意である。
<!--/-->

```agda
    ∙ cong (λ ι → let module I = SemV.At (⊥* {ℓ-suc ℓ}) ι in map (λ p → p .fst) δ I.⊨ φ)
           (funExt (λ b → ⊥*-rec b))
```

</div>
</details>

<!--en-->
The module `Frame`{.Agda} collects the data for a hull inside a stage `Lset lam`{.Agda}: an ordinal `lam`{.Agda} closed under successor, a starting set `X`{.Agda} contained in the stage, and `∅ ∈ lam`{.Agda}. The hull `M`{.Agda} of `X`{.Agda}, its collapse and its extensionality are brought together here.
<!--zh-->
模块 `Frame`{.Agda} 收集[层]{.term-ref #stage} `Lset lam`{.Agda} 中壳所需的资料：对后继封闭的序数 `lam`{.Agda}、含于该[层]{.term-ref #stage}的起始集合 `X`{.Agda}，以及 `∅ ∈ lam`{.Agda}。`X`{.Agda} 的壳 `M`{.Agda}、它的塌缩与它的外延性在这里汇合。
<!--ja-->
モジュール `Frame`{.Agda} は、段階 `Lset lam`{.Agda} の中の包のためのデータを集める。後者について閉じた順序数 `lam`{.Agda}、段階に含まれる始集合 `X`{.Agda}、そして `∅ ∈ lam`{.Agda} である。`X`{.Agda} の包 `M`{.Agda}、その崩壊、その外延性がここで合わさる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Frame (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆Lλ : (z : S) → z ∈ᵗ X → z ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The hull module, the stage module and the substructure module are instantiated at the data, and `HullExt`{.Agda} provides the extensionality of the hull.
<!--zh-->
壳模块、[层]{.term-ref #stage}模块与子结构模块在这些资料上实例化，`HullExt`{.Agda} 提供壳的外延性。
<!--ja-->
包のモジュール、段階のモジュール、部分構造のモジュールをこのデータで具体化し、`HullExt`{.Agda} が包の外延性を与える。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( module ASt; module C; module Condense; module H; M )
  module ASt = HS.ASt using ( module AbsL; module AtM; Ltr; SL )
  module A = ASt.AtM HS.M HS.H.Hull⊆L using ( Elementary; SM; module SemM; inL )
  module HE = HullExt lam ordλ X X⊆Lλ ∅∈λ using ( hullExt )
```

<!--en-->
**Lemma** (`Mext`{.Agda}) The hull `M`{.Agda} is extensional, so the collapse of `M`{.Agda} is an isomorphism of structures.
<!--zh-->
**引理** (`Mext`{.Agda}) 壳 `M`{.Agda} 是外延的，所以 `M`{.Agda} 的塌缩是结构同构。
<!--ja-->
**補題** (`Mext`{.Agda}) 包 `M`{.Agda} は外延的なので、`M`{.Agda} の崩壊は構造の同型である。
<!--/-->

```agda
  Mext : isExt HS.M
  Mext = HE.hullExt
```

<!--en-->
The module `Carry`{.Agda} takes the elementarity of the hull in the stage as a hypothesis. From it, and from the collapse isomorphism, it derives how bounded formulas travel across the collapse.
<!--zh-->
模块 `Carry`{.Agda} 把壳在[层]{.term-ref #stage}中的初等性当作假设。从它以及塌缩同构出发，推出有界公式如何跨过塌缩。
<!--ja-->
モジュール `Carry`{.Agda} は、包の段階における初等性を仮定として取る。それと崩壊の同型から、有界論理式が崩壊を越えてどう移るかを導く。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Carry (elem : A.Elementary) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The collapse isomorphism of the hull is opened, and the absoluteness module is applied twice: to the stage `Lset lam`{.Agda}, which is transitive, and to the collapse image, which is transitive by `πX-trans`{.Agda}.
<!--zh-->
壳的塌缩同构被打开，绝对性模块被用了两次：一次用于传递的[层]{.term-ref #stage} `Lset lam`{.Agda}，一次用于塌缩像，它由 `πX-trans`{.Agda} 是传递的。
<!--ja-->
包の崩壊の同型を開き、絶対性のモジュールを二度適用する。一度は推移的な段階 `Lset lam`{.Agda} に、もう一度は崩壊像にである。崩壊像は `πX-trans`{.Agda} により推移的である。
<!--/-->

```agda
    module CIso = CollapseIso HS.M Mext using ( module I; iso-fwd; iso-bwd )
    module TL = Unpack (Lset lam) ASt.Ltr using ( read )
    module Tπ = Unpack HS.C.πX HS.C.πX-trans using ( module Ab; read )
```

<!--en-->
**Lemma** (`member-push`{.Agda}) Membership is preserved by the collapse: if `y`{.Agda} is a member of `x`{.Agda} and both belong to the hull, then the collapse of `y`{.Agda} is a member of the collapse of `x`{.Agda}. This is `iso-fwd`{.Agda} of the isomorphism.
<!--zh-->
**引理** (`member-push`{.Agda}) 成员关系被塌缩保持：若 `y`{.Agda} 是 `x`{.Agda} 的成员且二者都属于壳，则 `y`{.Agda} 的塌缩是 `x`{.Agda} 的塌缩的成员。这就是同构的 `iso-fwd`{.Agda}。
<!--ja-->
**補題** (`member-push`{.Agda}) 所属は崩壊によって保存される。`y`{.Agda} が `x`{.Agda} の要素で、どちらも包に属するなら、`y`{.Agda} の崩壊は `x`{.Agda} の崩壊の要素である。これは同型の `iso-fwd`{.Agda} である。
<!--/-->

```agda
    member-push : (x y : S) → x ∈ᵗ HS.M → y ∈ᵗ HS.M → y ∈ᵗ x → HS.C.π y ∈ᵗ HS.C.π x
    member-push = CIso.iso-fwd
```

<!--en-->
**Lemma** (`atL`{.Agda}) In the stage, a parameter-free `Δ₀`{.Agda} formula read in the restricted structure has the same truth value as in `V♯`{.Agda} at the underlying sets. This is `read`{.Agda} for the transitive set `Lset lam`{.Agda}.
<!--zh-->
**引理** (`atL`{.Agda}) 在[层]{.term-ref #stage}中，无参的 `Δ₀`{.Agda} 公式在限制结构中读取的真值，与它在 `V♯`{.Agda} 中对底层集合读取的真值相同。这就是对传递集 `Lset lam`{.Agda} 的 `read`{.Agda}。
<!--ja-->
**補題** (`atL`{.Agda}) 段階の中で、パラメータをもたない `Δ₀`{.Agda} 論理式を制限された構造で読んだ真理値は、基礎の集合について `V♯`{.Agda} で読んだ真理値に等しい。これは推移的集合 `Lset lam`{.Agda} についての `read`{.Agda} である。
<!--/-->

```agda
    atL : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec ASt.SL n)
        → (δ ASt.AbsL.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atL dφ δ = TL.read dφ δ
```

<!--en-->
**Lemma** (`atπ`{.Agda}) The same holds in the collapse image, which is also transitive.
<!--zh-->
**引理** (`atπ`{.Agda}) 在同样传递的塌缩像中，同样的结论成立。
<!--ja-->
**補題** (`atπ`{.Agda}) 崩壊像でも同じことが成り立つ。崩壊像もまた推移的だからである。
<!--/-->

```agda
    atπ : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec Tπ.Ab.SM n)
        → (δ Tπ.Ab.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atπ dφ δ = Tπ.read dφ δ
```

<!--en-->
**Lemma** (`atM`{.Agda}) The same holds in the hull, which need not be transitive. **Proof** The reading in the hull reaches the ambient universe through the stage, in four steps.
<!--zh-->
**引理** (`atM`{.Agda}) 在不必传递的壳中，同样的结论成立。**证明** 壳中的读法经由[层]{.term-ref #stage}到达外围宇宙，共四步。
<!--ja-->
**補題** (`atM`{.Agda}) 推移的とは限らない包でも、同じことが成り立つ。**証明** 包での読み方は、段階を経て外側の宇宙に届く。段階は四つある。
<!--/-->

```agda
    atM : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
        → (δ CIso.I.⊨ᵐ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
    atM {n} {φ} dφ δ =
```

<!--en-->
The first step is the elementarity of the hull, which moves the embedded formula into the stage.
<!--zh-->
第一步是壳的初等性，它把嵌入后的公式移入[层]{.term-ref #stage}。
<!--ja-->
第一段階は包の初等性で、埋め込んだ論理式を段階に移す。
<!--/-->

```agda
        elem n (embed φ) δ
```

<!--en-->
The second step uses `embed-map`{.Agda}: relabelling the embedded formula along the inclusion into the stage leaves the formula unchanged.
<!--zh-->
第二步用 `embed-map`{.Agda}：沿到[层]{.term-ref #stage}的包含对嵌入后的公式作常元改名，公式保持不变。
<!--ja-->
第二段階は `embed-map`{.Agda} を使う。埋め込んだ論理式を段階への包含に沿って改名しても、論理式は変わらない。
<!--/-->

```agda
      ∙ cong (λ ψ → map A.inL δ ASt.AbsL.⊨ᵐ ψ) (embed-map A.inL φ)
```

<!--en-->
The third step is `atL`{.Agda}, applied to the included environment.
<!--zh-->
第三步是 `atL`{.Agda}，用于包含后的环境。
<!--ja-->
第三段階は `atL`{.Agda} で、包含した環境に適用する。
<!--/-->

```agda
      ∙ atL dφ (map A.inL δ)
```

<!--en-->
The fourth step compares the environments. Including a hull element into the stage does not change its underlying set, so projecting the included environment gives the same vector of sets as projecting the original. This equality of vectors is `refl`{.Agda} on the empty environment and is preserved when one entry is added.
<!--zh-->
第四步比较环境。把壳的元素包含进[层]{.term-ref #stage}不改变它的底层集合，所以对包含后的环境取投影，得到的集合向量与对原环境取投影相同。向量的这一相等在空环境上是 `refl`{.Agda}，并且在添加一项时被保持。
<!--ja-->
第四段階は環境を比べる。包の要素を段階に含めても基礎の集合は変わらないので、包含した環境を射影しても、元の環境を射影したものと同じ集合のベクトルが得られる。このベクトルの等式は空の環境では `refl`{.Agda} であり、要素を一つ加えても保たれる。
<!--/-->

```agda
      ∙ cong (λ γ → γ ⊨ₚ φ) (map-inL-fst δ)
      where
      map-inL-fst : {m : ℕ} (γ : Vec A.SM m) → map (λ p → p .fst) (map A.inL γ) ≡ map (λ p → p .fst) γ
      map-inL-fst [] = refl
      map-inL-fst (q ∷ γ) = cong (q .fst ∷_) (map-inL-fst γ)
```

<!--en-->
**Lemma** (`push`{.Agda}) For a parameter-free `Δ₀`{.Agda} formula and an environment of hull elements, truth in `V♯`{.Agda} at the underlying sets implies truth at the collapse values. **Proof** The expression is read from the outside in. The last step, which is the outermost, reads the satisfaction in the collapse image as truth in `V♯`{.Agda} at the collapse values.
<!--zh-->
**引理** (`push`{.Agda}) 对无参的 `Δ₀`{.Agda} 公式和壳的元素的环境，`V♯`{.Agda} 中对底层集合成立的真蕴涵对塌缩值成立。**证明** 表达式由外向内读。最后一步位于最外层，它把塌缩像中的满足关系读作 `V♯`{.Agda} 中对塌缩值成立的真。
<!--ja-->
**補題** (`push`{.Agda}) パラメータをもたない `Δ₀`{.Agda} 論理式と包の要素の環境について、基礎の集合での `V♯`{.Agda} における真は、崩壊値での真を導く。**証明** 式は外側から内側へ読む。最後の段階が最も外側にあり、崩壊像での充足を、崩壊値についての `V♯`{.Agda} における真として読む。
<!--/-->

```agda
    push : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
         → ⟨ map (λ p → p .fst) δ ⊨ₚ φ ⟩♯ → ⟨ map (λ p → p .fst) (map CIso.I.g δ) ⊨ₚ φ ⟩♯
    push {n} {φ} dφ δ h =
```

<!--en-->
This reading is `atπ`{.Agda}, applied to the mapped environment.
<!--zh-->
这一读法是 `atπ`{.Agda}，用于映射后的环境。
<!--ja-->
この読み方は `atπ`{.Agda} で、写した環境に適用する。
<!--/-->

```agda
      subst ⟨_⟩♯ (atπ dφ (map CIso.I.g δ))
```

<!--en-->
Inside it, `embed-map`{.Agda} removes the relabelling of the embedded formula along the collapse, so that the formula read in the collapse image is the embedded formula itself.
<!--zh-->
在它里面，`embed-map`{.Agda} 去掉嵌入后公式沿塌缩所作的常元改名，于是在塌缩像中读取的公式就是嵌入后的公式本身。
<!--ja-->
その内側では、`embed-map`{.Agda} が、崩壊に沿った埋め込み論理式の定数の改名を取り除き、崩壊像で読まれる論理式が埋め込んだ論理式そのものになるようにする。
<!--/-->

```agda
        (subst (λ ψ → ⟨ map CIso.I.g δ CIso.I.⊨ᵖᵐ ψ ⟩♯) (embed-map CIso.I.g φ)
```

<!--en-->
The innermost step applies the isomorphism invariance `iso-inv`{.Agda}, which carries the satisfaction from the hull to the collapse image. The satisfaction in the hull comes from the assumption, read backwards by `atM`{.Agda}.
<!--zh-->
最内层的一步用同构不变性 `iso-inv`{.Agda}，它把满足关系从壳带到塌缩像。壳中的满足关系来自假设，由 `atM`{.Agda} 反向读出。
<!--ja-->
最も内側の段階は同型不変性 `iso-inv`{.Agda} を適用し、充足を包から崩壊像へ運ぶ。包での充足は仮定から来て、`atM`{.Agda} を逆向きに使って読む。
<!--/-->

```agda
          (CIso.I.iso-inv n (embed φ) δ (subst ⟨_⟩♯ (sym (atM dφ δ)) h)))
```

<!--en-->
**Lemma** (`pull`{.Agda}) The converse: truth at the collapse values implies truth at the underlying sets. **Proof** The steps of `push`{.Agda} are taken in reverse, and the expression is again read from the outside in. The outermost step reads the satisfaction in the hull as truth in `V♯`{.Agda} at the underlying sets, by `atM`{.Agda}.
<!--zh-->
**引理** (`pull`{.Agda}) 反过来，对塌缩值成立的真蕴涵对底层集合成立。**证明** 依相反的次序走 `push`{.Agda} 的各步，表达式同样由外向内读。最外层的一步用 `atM`{.Agda}，把壳中的满足关系读作 `V♯`{.Agda} 中对底层集合成立的真。
<!--ja-->
**補題** (`pull`{.Agda}) 逆に、崩壊値での真は基礎の集合での真を導く。**証明** `push`{.Agda} の各段階を逆の順にたどり、式はやはり外側から内側へ読む。最も外側の段階は `atM`{.Agda} により、包での充足を、基礎の集合についての `V♯`{.Agda} における真として読む。
<!--/-->

```agda
    pull : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec A.SM n)
         → ⟨ map (λ p → p .fst) (map CIso.I.g δ) ⊨ₚ φ ⟩♯ → ⟨ map (λ p → p .fst) δ ⊨ₚ φ ⟩♯
    pull {n} {φ} dφ δ h =
```

<!--en-->
This reading is `atM`{.Agda}, applied to the environment of hull elements.
<!--zh-->
这一读法是 `atM`{.Agda}，用于壳的元素的环境。
<!--ja-->
この読み方は `atM`{.Agda} で、包の要素の環境に適用する。
<!--/-->

```agda
      subst ⟨_⟩♯ (atM dφ δ)
```

<!--en-->
Inside it, the inverse direction `iso-inv-bwd`{.Agda} of the isomorphism invariance returns the satisfaction from the collapse image to the hull.
<!--zh-->
在它里面，同构不变性的反方向 `iso-inv-bwd`{.Agda} 把满足关系从塌缩像带回壳。
<!--ja-->
その内側では、同型不変性の逆向き `iso-inv-bwd`{.Agda} が、充足を崩壊像から包へ戻す。
<!--/-->

```agda
        (CIso.I.iso-inv-bwd n (embed φ) δ
```

<!--en-->
Next, `embed-map`{.Agda} is used backwards: it restores the relabelling of the embedded formula along the collapse. Finally the assumption is read in the collapse image, backwards by `atπ`{.Agda}.
<!--zh-->
接着反向使用 `embed-map`{.Agda}：它恢复嵌入后公式沿塌缩所作的常元改名。最后把假设由 `atπ`{.Agda} 反向读到塌缩像中。
<!--ja-->
次に `embed-map`{.Agda} を逆向きに使う。これは、崩壊に沿った埋め込み論理式の定数の改名を元に戻す。最後に、仮定を `atπ`{.Agda} を逆向きに使って崩壊像で読む。
<!--/-->

```agda
          (subst (λ ψ → ⟨ map CIso.I.g δ CIso.I.⊨ᵖᵐ ψ ⟩♯) (sym (embed-map CIso.I.g φ))
            (subst ⟨_⟩♯ (sym (atπ dφ (map CIso.I.g δ))) h)))
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

The hull of a starting set is the set of the values of codes, and a witness code names the least witness of an existential formula in the well-order of the stage (`closed`{.Agda}). Whether the formula is satisfiable is not decided. The specification `Wants`{.Agda} of the value has exactly one solution in a sheaf, and `choose`{.Agda} extracts it. Satisfaction transfers along a map that agrees on the atoms and has the witness principle (`Agree`{.Agda}). Applied to the inclusion of the hull into a stage, the Tarski–Vaught test gives the elementarity of the hull (`elem`{.Agda}), and applied to the Mostowski collapse it gives the invariance of satisfaction (`iso-inv`{.Agda}) of an extensional set. The hull itself is extensional (`hullExt`{.Agda}), so its collapse is an isomorphism of structures. Under closure and covering of the collapse image, the image is a stage (`condenses`{.Agda}). Finally, parameter-free bounded formulas read the same at the elements of the hull and at their collapse values (`push`{.Agda}, `pull`{.Agda}). The next chapter writes the relation that a set is the stage at an ordinal as a bounded formula, since elementarity transports formulas but not the operation `Lset`{.Agda}.
<!--zh-->
## 小结

起始集合的壳是码的取值所成的集合，见证码在[层]{.term-ref #stage}的良序中命名存在公式的最小见证 (`closed`{.Agda})。公式是否可满足并不判定。取值的规格 `Wants`{.Agda} 在[层]{.term-ref #sheaf}中恰有一个解，`choose`{.Agda} 把它取出。满足关系沿一个映射传递，只要它在原子上一致并具有见证原理 (`Agree`{.Agda})。把塔斯基-沃特判别准则用于壳到[层]{.term-ref #stage}的包含，得到壳的初等性 (`elem`{.Agda})，用于 Mostowski 塌缩，得到外延集合的满足关系不变性 (`iso-inv`{.Agda})。壳本身是外延的 (`hullExt`{.Agda})，所以它的塌缩是结构同构。在塌缩像满足封闭性与覆盖性的条件下，该像是一个[层]{.term-ref #stage} (`condenses`{.Agda})。最后，无参的有界公式在壳的元素处与在它们的塌缩值处读出相同的真 (`push`{.Agda}、`pull`{.Agda})。下一章把「某集合是给定序数处的[层]{.term-ref #stage}」这一关系写成有界公式，因为初等性搬运的是公式，而不是运算 `Lset`{.Agda}。
<!--ja-->
## まとめ

始集合の包は符号の値のなす集合であり、証人の符号は段階の整列順序での存在論理式の最小の証人を指す (`closed`{.Agda})。論理式が充足可能かどうかは判定されない。値の仕様 `Wants`{.Agda} は[層]{.term-ref #sheaf}の中でちょうど一つの解をもち、`choose`{.Agda} がそれを取り出す。充足関係は、原子で一致し証人の原理をもつ写像に沿って移る (`Agree`{.Agda})。タルスキ-ヴォート判定法を包の段階への包含に適用すると包の初等性 (`elem`{.Agda}) が得られ、Mostowski 崩壊に適用すると外延的な集合の充足関係の不変性 (`iso-inv`{.Agda}) が得られる。包自身が外延的 (`hullExt`{.Agda}) なので、その崩壊は構造の同型である。崩壊像が閉性と被覆性をもつなら、その像は段階である (`condenses`{.Agda})。最後に、パラメータをもたない有界論理式は、包の要素でも崩壊値でも同じように読める (`push`{.Agda}、`pull`{.Agda})。次の章は、ある集合が与えられた順序数における段階であるという関係を有界論理式で書く。初等性が移すのは論理式であって演算 `Lset`{.Agda} ではないからである。
<!--/-->
