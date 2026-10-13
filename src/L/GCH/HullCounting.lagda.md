```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Counting a Skolem hull from a counted start
<!--zh-->
# 从已计数的起点计数 Skolem 壳
<!--ja-->
# 数えられた始集合から Skolem 包を数える
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter proves inside the constructible universe that closing a set under definable least witnesses preserves a bound by an infinite cardinal: if the starting set injects into an infinite cardinal, so does its Skolem hull (`hull↪κ`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章在可构造宇宙内部证明：对可定义的最小见证封闭，保持以无穷基数为界这一性质，即若起始集合单射到某个无穷基数，则它的 Skolem 壳也单射到该基数 (`hull↪κ`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能宇宙の内部で、定義可能な最小の証人について閉じても無限基数による上界が保たれることを証明する。すなわち、始集合が無限基数へ単射するなら、その Skolem 包も同じ基数へ単射する (`hull↪κ`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.HullCounting {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; hProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; bind♯; module Connectives
        ; extract; stable→null )
open import Base.InternalClassical using ( byCasesˢ; hasSize )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath; ∈-small; locallySmall; recPath )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ω; sucV; #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans; isSheafL; nullPathL; L≡; _⊨_ )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; #∈ω; boundingOrd )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( Lset-cumul; ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; ∅ʟ )
open import L.Axioms.Full {ℓ} ds Ω♯r using ( hasSeparationL )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( pairʟ; unionʟ )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; appAt; appAt-adequate; svAt; svAt-out; Holds
        ; domAt; domAt-in )
open import L.Coding.Expressions {ℓ} Ω♯r using ( nn; tagAtL; tagAtL-adequate; i0; i1; i2; i3 )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r
  using ( sglʟ; sglʟ-in; sglʟ-out; cupʟ; cupʟ-inl; cupʟ-inr; cupʟ-out )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; injAt-out; module Extract )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL; IsCardinalL )
open import L.InjectionComposition {ℓ} ds Ω♯r
  using ( inclusion-coded; injl-trans; appC; appC-adequate; module Relation; isPropInjCode; stableInjCode )
open import L.DefinableInjection {ℓ} ds Ω♯r using ( DefinableMap; module Inj )
open import L.GCH.LeastWitnessMap {ℓ} ds Ω♯r using ( module Least )
open import L.GCH.CardinalSquareLaw {ℓ} ds Ω♯r using ( prodL; prodL-in; prod-inj; ω⊆; pair-law )
open import L.Stage {ℓ} Ω♯r using ( LeastOrd; leastOrd; stage; stage-ord; stage-mem; stable∃L )
open import V.Description using ( Description→StableResizing )
import V.Description
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet; envSet-in )
open import L.GCH.AdequateStages {ℓ} ds Ω♯r using ( Superadequate )
open import L.GCH.SkolemHull {ℓ} Ω♯r using ( module Frame )
open import L.GCH.ConstructibleHull {ℓ} ds Ω♯r using ( module Condense′; module Telescope )
open import L.GCH.StageCountingTools {ℓ} ds Ω♯r
  using ( injcode-resp; injFo; module InjFo; pinAt; pin-in; pin-out; seq-map; Lω
        ; limit-stage-counted )
open import L.GCH.FiniteSequenceCoding {ℓ} ds Ω♯r using ( seqL; seqL-in; seq-count )
```

<!--en-->
## Counting the hull step by step

The Skolem hull of a set `X`{.Agda} is obtained by adding to `X`{.Agda} the least witnesses of formulas whose parameters come from `X`{.Agda}, and repeating. When `X`{.Agda} is infinite, this closure should be no larger than `X`{.Agda}: there are only countably many formulas, and each takes finitely many parameters. We prove this for sets of `L` that inject into an infinite cardinal `κ`{.Agda}.

The hull is the union of the steps `hullStep n`{.Agda} of an iteration, where `hullStep (suc n)`{.Agda} arises from `hullStep n`{.Agda} by one closure step `B.Φ`{.Agda}. The proof has three parts.

- One closure step preserves the bound (`step-count`{.Agda}). Each new element is the least witness of a formula, so it is determined by the code of the formula and a finite sequence of parameters from the previous step. These data are counted by the square law and by the count of finite sequences.
- By induction, every step `hullStep n`{.Agda} injects into `κ`{.Agda} (`counted`{.Agda}).
- The injections are glued into one injection of the union. Each `counted n`{.Agda} asserts only that a code exists, as a sheaf existential, and codes cannot be chosen one step at a time. Least ordinals instead place codes for all the steps in one stage `Lset γ`{.Agda}, where the canonical well-ordering selects a least code for each `n`{.Agda}. The selected codes give an injection of the hull into the ordered pairs of a natural number and an element of `κ`{.Agda}, which the square law brings back into `κ`{.Agda} (`hull↪κ`{.Agda}).

The two assumptions enter as follows. Ω♯-resizing `Ω♯r`{.Agda} is passed on to the imported chapters that take it. The description principle `ds`{.Agda} is spent directly in two places: the separation theorem `hasSeparationL`{.Agda}, which carves the new elements out of one closure step, and the search for least ordinals in `ls`{.Agda}, where stable resizing, which it implies, supplies the small copies that the search requires.
<!--zh-->
## 逐步计数 Skolem 壳

集合 `X`{.Agda} 的 Skolem 壳，是向 `X`{.Agda} 添入以 `X`{.Agda} 的元素为参数的公式的最小见证并反复进行而得到的。当 `X`{.Agda} 无穷时，这个闭包不应比 `X`{.Agda} 更大：公式只有可数多个，每个公式只取有限多个参数。我们对 `L` 中单射到某个无穷基数 `κ`{.Agda} 的集合证明这一点。

壳是迭代各步 `hullStep n`{.Agda} 的并，其中 `hullStep (suc n)`{.Agda} 由 `hullStep n`{.Agda} 经闭包步骤 `B.Φ`{.Agda} 得到。证明分三部分。

- 闭包步骤保持这个界 (`step-count`{.Agda})。每个新元素都是某个公式的最小见证，所以由公式的码和来自上一步的有限参数序列确定。这些数据由平方律和有限序列的计数来计数。
- 由归纳，每一步 `hullStep n`{.Agda} 都单射到 `κ`{.Agda} (`counted`{.Agda})。
- 把这些单射粘合成并的一个单射。每个 `counted n`{.Agda} 只断言编码存在，是一个层化存在量化，而编码不能一步一步地选取。我们改用最小序数，把所有各步的编码放进同一个层 `Lset γ`{.Agda}，由典范良序为每个 `n`{.Agda} 选出最小的编码。选出的编码给出壳到「自然数与 `κ`{.Agda} 的元素所成有序对」的单射，再由平方律回到 `κ`{.Agda} (`hull↪κ`{.Agda})。

两条假设的使用位置如下。Ω♯ 降级 `Ω♯r`{.Agda} 传给所导入的需要它的章节。描述原理 `ds`{.Agda} 在本章直接用于两处：分离定理 `hasSeparationL`{.Agda}，它从闭包步骤中截出新元素；以及 `ls`{.Agda} 中对最小序数的搜索，在那里它所蕴涵的稳定命题降级提供搜索所需的小副本。
<!--ja-->
## Skolem 包を段階ごとに数える

集合 `X`{.Agda} の Skolem 包は、`X`{.Agda} の要素をパラメータとする論理式の最小の証人を `X`{.Agda} に加え、それを繰り返して得られる。`X`{.Agda} が無限のとき、この閉包は `X`{.Agda} より大きくならないはずである。論理式は可算個しかなく、各論理式がとるパラメータは有限個だからである。`L` の集合で、無限基数 `κ`{.Agda} へ単射するものについて、これを証明する。

包は反復の各ステップ `hullStep n`{.Agda} の和集合であり、`hullStep (suc n)`{.Agda} は `hullStep n`{.Agda} に閉包の一ステップ `B.Φ`{.Agda} を施して得られる。証明は三つの部分からなる。

- 閉包の一ステップは上界を保つ (`step-count`{.Agda})。新しい要素はどれも論理式の最小の証人なので、論理式の符号と、前のステップからとった有限個のパラメータの列で決まる。これらのデータは、平方則と有限列の数え上げで数えられる。
- 帰納法により、各ステップ `hullStep n`{.Agda} は `κ`{.Agda} へ単射する (`counted`{.Agda})。
- これらの単射を和集合の一つの単射に貼り合わせる。各 `counted n`{.Agda} は符号が存在することだけを述べる層化存在量化であり、符号をステップごとに一つずつ選ぶことはできない。そこで最小の順序数を用いて、すべてのステップの符号を一つの段階 `Lset γ`{.Agda} に収め、正準整列順序が各 `n`{.Agda} に最小の符号を選ぶ。選ばれた符号は、包から「自然数と `κ`{.Agda} の要素の順序対」への単射を与え、平方則によって `κ`{.Agda} に戻る (`hull↪κ`{.Agda})。

二つの仮定の使われ方は次のとおりである。Ω♯ リサイズ `Ω♯r`{.Agda} は、それを必要とする輸入した章に渡される。記述原理 `ds`{.Agda} は本章で直接二か所に使われる。閉包の一ステップから新しい要素を切り出す分出定理 `hasSeparationL`{.Agda} と、`ls`{.Agda} における最小の順序数の探索である。最小の順序数の探索では、記述原理が導く安定命題リサイズが探索に要る小さな複製を与える。
<!--/-->

<!--en-->
## Notation

The carrier `S`{.Agda} of the constructible structure consists of the constructible sets of the hierarchy, each paired with its proof of constructibility; `x .fst`{.Agda} is the underlying set of `x : S`{.Agda}. Membership between underlying sets is a null proposition, and `x ∈ᵗ y`{.Agda} is its type of proofs. For elements of `S` the same relation is the truth value `x ∈ˢ y`{.Agda}, and `_∧̃_`{.Agda} conjoins two such truth values. The satisfaction `γ ⊨ φ`{.Agda} evaluates the formula `φ`{.Agda} in the environment `γ`{.Agda} inside the constructible structure, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is its type of proofs.
<!--zh-->
## 记号

可构造结构的载体 `S`{.Agda} 由层级中的可构造集合组成，每个集合都配有它可构造的证明；`x .fst`{.Agda} 是 `x : S`{.Agda} 的底层集合。底层集合之间的成员关系是零化命题，`x ∈ᵗ y`{.Agda} 是它的证明类型。对 `S` 的元素，同一关系是真值 `x ∈ˢ y`{.Agda}，`_∧̃_`{.Agda} 把两个这样的真值合取。满足关系 `γ ⊨ φ`{.Agda} 在可构造结构内部，于环境 `γ`{.Agda} 中对公式 `φ`{.Agda} 求值，`⟨ γ ⊨ φ ⟩♯`{.Agda} 是它的证明类型。
<!--ja-->
## 記法

構成可能構造の台 `S`{.Agda} は、階層の構成可能集合からなり、各集合は構成可能であることの証明を伴う。`x .fst`{.Agda} は `x : S`{.Agda} の基礎となる集合である。基礎となる集合の間の帰属は零化命題であり、`x ∈ᵗ y`{.Agda} はその証明の型である。`S` の要素については、同じ関係が真理値 `x ∈ˢ y`{.Agda} であり、`_∧̃_`{.Agda} は二つの真理値の連言をとる。充足 `γ ⊨ φ`{.Agda} は、論理式 `φ`{.Agda} を環境 `γ`{.Agda} で構成可能構造の内部において評価し、`⟨ γ ⊨ φ ⟩♯`{.Agda} はその証明の型である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ public using ( S; isSetS; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
```

<!--en-->
The two tags 0 and 1 are different numerals. Telling them apart uses two facts about the natural numbers: zero is not a successor (`znots`{.Agda}) and a successor is not zero (`snotz`{.Agda}).
<!--zh-->
两个标签 0 与 1 是不同的数码。区分它们要用到自然数的两条事实：零不是后继 (`znots`{.Agda})，后继不是零 (`snotz`{.Agda})。
<!--ja-->
二つのタグ 0 と 1 は異なる数項である。両者を区別するには、自然数についての二つの事実を使う。零は後者ではなく (`znots`{.Agda})、後者は零ではない (`snotz`{.Agda})。
<!--/-->

```agda
open import Cubical.Data.Nat using ( znots; snotz )
```

<!--en-->
A constructible set `F`{.Agda} acts as a graph when its members are read as ordered pairs. For `F`{.Agda}, `x`{.Agda} and `y`{.Agda} in `S`{.Agda}, the type `Holds F x y`{.Agda} of the chapter on coding formulas over the constructible model says that the ordered pair of the underlying sets of `x`{.Agda} and `y`{.Agda} is a member of `F`{.Agda}. Every use of the application atom `appC`{.Agda} below states this relation in the object language, as the adequacy lemma `appC-adequate`{.Agda} shows.
<!--zh-->
把可构造集合 `F`{.Agda} 的成员读作有序对时，`F`{.Agda} 就充当一张图。对 `S`{.Agda} 中的 `F`{.Agda}、`x`{.Agda}、`y`{.Agda}，可构造模型上的公式符号化一章的类型 `Holds F x y`{.Agda} 说：`x`{.Agda} 与 `y`{.Agda} 的底层集合所成的有序对是 `F`{.Agda} 的成员。下面每次出现作用原子 `appC`{.Agda}，它在对象语言中表达的都是这个关系，充分性引理 `appC-adequate`{.Agda} 保证了这一点。
<!--ja-->
構成可能集合 `F`{.Agda} の要素を順序対と読むとき、`F`{.Agda} はグラフとして働く。`S`{.Agda} の `F`{.Agda}、`x`{.Agda}、`y`{.Agda} について、構成可能モデル上の論理式の符号化の章の型 `Holds F x y`{.Agda} は、`x`{.Agda} と `y`{.Agda} の基礎となる集合の順序対が `F`{.Agda} の要素であることを述べる。以下で適用原子 `appC`{.Agda} が現れるたびに、それは対象言語でこの関係を述べており、妥当性の補題 `appC-adequate`{.Agda} がそれを保証する。
<!--/-->

<!--en-->
The numeral `# k`{.Agda} as an element of `S`{.Agda} is `nn k`{.Agda}, from the chapter on formula expressions. The elements `nn 0`{.Agda} and `nn 1`{.Agda} serve as the two tags below.
<!--zh-->
以 `S`{.Agda} 的元素身份出现的数码 `# k`{.Agda} 是公式表达式那一章的 `nn k`{.Agda}。元素 `nn 0`{.Agda} 与 `nn 1`{.Agda} 充当下面的两个标签。
<!--ja-->
数項 `# k`{.Agda} を `S`{.Agda} の要素として表したものは、論理式表現の章の `nn k`{.Agda} である。要素 `nn 0`{.Agda} と `nn 1`{.Agda} が、以下の二つのタグとして働く。
<!--/-->

<!--en-->
**Lemma** (`ord⊆Lset`{.Agda}) Every member of an ordinal `α`{.Agda} belongs to the stage `Lset α`{.Agda}.

**Proof** A member `z`{.Agda} of `α`{.Agda} is an ordinal, and an ordinal belongs to the stage at its successor (`ord∈Lset-suc`{.Agda}). Cumulativity along `z ∈ᵗ α`{.Agda} (`Lset-cumul`{.Agda}) then moves `z`{.Agda} from that stage into `Lset α`{.Agda}.
<!--zh-->
**引理** (`ord⊆Lset`{.Agda}) 序数 `α`{.Agda} 的每个元素都属于层 `Lset α`{.Agda}。

**证明** `α`{.Agda} 的元素 `z`{.Agda} 是序数，而序数属于其后继处的层 (`ord∈Lset-suc`{.Agda})。再沿 `z ∈ᵗ α`{.Agda} 使用累积性 (`Lset-cumul`{.Agda})，就把 `z`{.Agda} 从那一层移入 `Lset α`{.Agda}。
<!--ja-->
**補題** (`ord⊆Lset`{.Agda}) 順序数 `α`{.Agda} の各要素は段階 `Lset α`{.Agda} に属する。

**証明** `α`{.Agda} の要素 `z`{.Agda} は順序数であり、順序数はその後者の段階に属する (`ord∈Lset-suc`{.Agda})。さらに `z ∈ᵗ α`{.Agda} に沿った累積性 (`Lset-cumul`{.Agda}) が、`z`{.Agda} をその段階から `Lset α`{.Agda} へ移す。
<!--/-->

```agda
ord⊆Lset : (α : V♯) → IsOrd α → (z : V♯) → z ∈ᵗ α → z ∈ᵗ Lset α
ord⊆Lset α oα z z∈α =
  Lset-cumul z α oz oα z∈α (ord∈Lset-suc z oz)
```

<!--en-->
The auxiliary fact `oz`{.Agda} says that `z`{.Agda} is an ordinal, because members of ordinals are ordinals (`mem-ord`{.Agda}).
<!--zh-->
辅助事实 `oz`{.Agda} 说 `z`{.Agda} 是序数，因为序数的元素是序数 (`mem-ord`{.Agda})。
<!--ja-->
補助的な事実 `oz`{.Agda} は `z`{.Agda} が順序数であることを述べる。順序数の要素は順序数だからである (`mem-ord`{.Agda})。
<!--/-->

```agda
  where
  oz : IsOrd z
  oz = mem-ord {A = α} oα z z∈α
```

<!--en-->
## Tagged unions

Suppose `E₁`{.Agda} and `E₂`{.Agda} code injections of constructible sets `D₁`{.Agda} and `D₂`{.Agda} into `κ`{.Agda}. A function on the union of `D₁`{.Agda} and `D₂`{.Agda} can use `E₁`{.Agda} on one part and `E₂`{.Agda} on the other, but the two parts may overlap, so their values could collide. Tagging the value with 0 on the first part and with 1 on the second separates them, and the result is an injection of the union into the ordered pairs of `κ`{.Agda}. We build it in three steps: the union itself, the tagged function with the formula that defines its graph, and the resulting injection `tag-union`{.Agda}.

The module `Union2`{.Agda} fixes `D₁`{.Agda} and `D₂`{.Agda} and collects what the construction needs about their union.
<!--zh-->
## 带标签的并

设 `E₁`{.Agda} 与 `E₂`{.Agda} 分别编码可构造集合 `D₁`{.Agda} 与 `D₂`{.Agda} 到 `κ`{.Agda} 的单射。`D₁`{.Agda} 与 `D₂`{.Agda} 之并上的函数可以在一部分上用 `E₁`{.Agda}，在另一部分上用 `E₂`{.Agda}，但两部分可能相交，它们的取值也就可能相撞。在第一部分的取值上标 0，在第二部分的取值上标 1，就把两者分开，结果是并到 `κ`{.Agda} 的有序对的一个单射。我们分三步构造它：并本身，带标签的函数连同定义其图的公式，以及由此得到的单射 `tag-union`{.Agda}。

模块 `Union2`{.Agda} 固定 `D₁`{.Agda} 与 `D₂`{.Agda}，收集构造所需的关于它们的并的事实。
<!--ja-->
## タグ付きの和集合

構成可能集合 `D₁`{.Agda} と `D₂`{.Agda} から `κ`{.Agda} への単射を、`E₁`{.Agda} と `E₂`{.Agda} がそれぞれ符号化するとする。`D₁`{.Agda} と `D₂`{.Agda} の和集合の上の関数は、一方の部分で `E₁`{.Agda} を、他方の部分で `E₂`{.Agda} を使えるが、二つの部分は重なるかもしれず、そのとき値が衝突しうる。第一の部分では値にタグ 0 を、第二の部分ではタグ 1 を付けると両者が分かれ、結果は和集合から `κ`{.Agda} の順序対への単射になる。構成は三つの段階で行う。和集合そのもの、タグ付きの関数とそのグラフを定める論理式、そして得られる単射 `tag-union`{.Agda} である。

モジュール `Union2`{.Agda} は `D₁`{.Agda} と `D₂`{.Agda} を固定し、構成が必要とする和集合についての事実を集める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Union2 (D₁ D₂ : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`D`{.Agda}) The domain of the combined function is the internal binary union `cupʟ D₁ D₂`{.Agda} of the two sets.
<!--zh-->
**构造** (`D`{.Agda}) 合并后的函数的定义域是两个集合的内部二元并 `cupʟ D₁ D₂`{.Agda}。
<!--ja-->
**構成** (`D`{.Agda}) 合成した関数の定義域は、二つの集合の内部の二項和集合 `cupʟ D₁ D₂`{.Agda} である。
<!--/-->

```agda
  D : S
  D = cupʟ D₁ D₂
```

<!--en-->
**Construction** (`in₁`{.Agda} `in₂`{.Agda}) A member of either set belongs to the union.

- `in₁`{.Agda} sends a member of `D₁`{.Agda} into `D`{.Agda}, by the left rule `cupʟ-inl`{.Agda}.
- `in₂`{.Agda} sends a member of `D₂`{.Agda} into `D`{.Agda}, by the right rule `cupʟ-inr`{.Agda}.
<!--zh-->
**构造** (`in₁`{.Agda} `in₂`{.Agda}) 任一集合的元素都属于并。

- `in₁`{.Agda} 由左规则 `cupʟ-inl`{.Agda}，把 `D₁`{.Agda} 的元素送入 `D`{.Agda}。
- `in₂`{.Agda} 由右规则 `cupʟ-inr`{.Agda}，把 `D₂`{.Agda} 的元素送入 `D`{.Agda}。
<!--ja-->
**構成** (`in₁`{.Agda} `in₂`{.Agda}) どちらの集合の要素も和集合に属する。

- `in₁`{.Agda} は、左の規則 `cupʟ-inl`{.Agda} により、`D₁`{.Agda} の要素を `D`{.Agda} に入れる。
- `in₂`{.Agda} は、右の規則 `cupʟ-inr`{.Agda} により、`D₂`{.Agda} の要素を `D`{.Agda} に入れる。
<!--/-->

```agda
  in₁ : (z : S) → z .fst ∈ᵗ D₁ .fst → z .fst ∈ᵗ D .fst
  in₁ z = cupʟ-inl D₁ D₂ (z .fst)

  in₂ : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ∈ᵗ D .fst
  in₂ z = cupʟ-inr D₁ D₂ (z .fst)
```

<!--en-->
**Lemma** (`out`{.Agda}) A member of the union belongs to `D₁`{.Agda} or to `D₂`{.Agda}, but only as a sheaf existential: membership in a union records that some index names the element, not which index. The disjunction is therefore truncated, `∥ ... ∥♯[ ℓ ]`{.Agda}, and it can be opened only to prove a null proposition.
<!--zh-->
**引理** (`out`{.Agda}) 并的元素属于 `D₁`{.Agda} 或属于 `D₂`{.Agda}，但只是在层化存在量化的意义下：并中的成员关系记录的是某个指标指名了这个元素，而不是哪个指标。因此这个析取被截断，成为 `∥ ... ∥♯[ ℓ ]`{.Agda}，只能被打开去证明零化命题。
<!--ja-->
**補題** (`out`{.Agda}) 和集合の要素は `D₁`{.Agda} に属するか `D₂`{.Agda} に属するかのどちらかであるが、それは層化存在量化の意味にすぎない。和集合への帰属は、ある添字が要素を名指すことを記録するが、どの添字かは記録しない。したがってこの論理和は切り詰められて `∥ ... ∥♯[ ℓ ]`{.Agda} となり、零化命題を証明するときにしか開けない。
<!--/-->

```agda
  out : (z : S) → z .fst ∈ᵗ D .fst → ∥ (z .fst ∈ᵗ D₁ .fst) ⊎ (z .fst ∈ᵗ D₂ .fst) ∥♯[ ℓ ]
  out z = cupʟ-out D₁ D₂ (z .fst)
```

</div>
</details>

<!--en-->
### The data of the tagged union

The module `TagUnion`{.Agda} fixes the data. The set `κ`{.Agda} contains the tags 0 and 1 (`0∈κ`{.Agda} and `1∈κ`{.Agda}), and `c₁`{.Agda} and `c₂`{.Agda} are codes of injections of `D₁`{.Agda} and `D₂`{.Agda} into `κ`{.Agda}, with graphs `E₁`{.Agda} and `E₂`{.Agda}. The combined function sends an element `z`{.Agda} of the union to the ordered pair of the tag 0 and the value of `E₁`{.Agda} at `z`{.Agda} if `z`{.Agda} lies in `D₁`{.Agda}, and to the ordered pair of the tag 1 and the value of `E₂`{.Agda} at `z`{.Agda} otherwise. No ordinal hypothesis on `κ`{.Agda} is needed.
<!--zh-->
### 带标签的并的数据

模块 `TagUnion`{.Agda} 固定数据。集合 `κ`{.Agda} 含有标签 0 与 1 (`0∈κ`{.Agda} 与 `1∈κ`{.Agda})，`c₁`{.Agda} 与 `c₂`{.Agda} 分别是 `D₁`{.Agda} 与 `D₂`{.Agda} 到 `κ`{.Agda} 的单射的码，其图为 `E₁`{.Agda} 与 `E₂`{.Agda}。合并后的函数把并的元素 `z`{.Agda} 送到：当 `z`{.Agda} 属于 `D₁`{.Agda} 时，标签 0 与 `E₁`{.Agda} 在 `z`{.Agda} 处的值所成的有序对；否则是标签 1 与 `E₂`{.Agda} 在 `z`{.Agda} 处的值所成的有序对。这里不需要对 `κ`{.Agda} 作任何序数假设。
<!--ja-->
### タグ付きの和集合のデータ

モジュール `TagUnion`{.Agda} はデータを固定する。集合 `κ`{.Agda} はタグ 0 と 1 を含み (`0∈κ`{.Agda} と `1∈κ`{.Agda})、`c₁`{.Agda} と `c₂`{.Agda} は `D₁`{.Agda} と `D₂`{.Agda} から `κ`{.Agda} への単射の符号であり、そのグラフが `E₁`{.Agda} と `E₂`{.Agda} である。合成した関数は、和集合の要素 `z`{.Agda} を、`z`{.Agda} が `D₁`{.Agda} に属するときはタグ 0 と `E₁`{.Agda} の `z`{.Agda} での値の順序対に、そうでないときはタグ 1 と `E₂`{.Agda} の `z`{.Agda} での値の順序対に送る。`κ`{.Agda} に順序数の仮定は要らない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TagUnion (κ : S) (0∈κ : # 0 ∈ᵗ κ .fst) (1∈κ : # 1 ∈ᵗ κ .fst)
                (D₁ D₂ E₁ E₂ : S) (c₁ : InjCode E₁ D₁ κ) (c₂ : InjCode E₂ D₂ κ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The union `D`{.Agda} of the two domains and its three facts `in₁`{.Agda}, `in₂`{.Agda} and `out`{.Agda} are available in this module.
<!--zh-->
两个定义域的并 `D`{.Agda} 及其三条事实 `in₁`{.Agda}、`in₂`{.Agda}、`out`{.Agda} 在本模块中可用。
<!--ja-->
二つの定義域の和集合 `D`{.Agda} と、その三つの事実 `in₁`{.Agda}、`in₂`{.Agda}、`out`{.Agda} が、このモジュールで使える。
<!--/-->

```agda
  open Union2 D₁ D₂ public using ( D; in₁; in₂; out )
```

<!--en-->
Each code describes a graph that is single-valued and has exactly the stated domain. From these two conditions, the first two components of `c₁`{.Agda} and `c₂`{.Agda}, `Extract`{.Agda} produces the function `toFun`{.Agda} on elements of the domain, taken from the graph by unique existence, together with `toFun-graph`{.Agda}, which says that the value is related to the input by the graph.
<!--zh-->
每个码描述一张单值且定义域恰为所述集合的图。由这两个条件，即 `c₁`{.Agda} 与 `c₂`{.Agda} 的前两个分量，`Extract`{.Agda} 得出定义域元素上的函数 `toFun`{.Agda}，它由图经唯一存在取得，并得出 `toFun-graph`{.Agda}，说明输入与值由图联系起来。
<!--ja-->
各符号は、一価で定義域がちょうど所定の集合であるグラフを記述する。この二つの条件、すなわち `c₁`{.Agda} と `c₂`{.Agda} の最初の二つの成分から、`Extract`{.Agda} は定義域の要素の上の関数 `toFun`{.Agda} を、グラフから一意存在によって取り出す。あわせて `toFun-graph`{.Agda} が、入力と値がグラフで結ばれていることを述べる。
<!--/-->

```agda
  module X₁ = Extract E₁ D₁ (c₁ .fst) ((c₁ .snd) .fst) using ( toFun; toFun-graph )
  module X₂ = Extract E₂ D₂ (c₂ .fst) ((c₂ .snd) .fst) using ( toFun; toFun-graph )
```

<!--en-->
**Definition** (`Mem`{.Agda}) The type `Mem z`{.Agda} consists of the proofs that `z`{.Agda} belongs to the union `D`{.Agda}. An argument of the combined function is an element `z`{.Agda} together with such a proof.
<!--zh-->
**定义** (`Mem`{.Agda}) 类型 `Mem z`{.Agda} 由 `z`{.Agda} 属于并 `D`{.Agda} 的证明组成。合并后函数的一个自变量，是元素 `z`{.Agda} 连同这样一个证明。
<!--ja-->
**定義** (`Mem`{.Agda}) 型 `Mem z`{.Agda} は、`z`{.Agda} が和集合 `D`{.Agda} に属することの証明からなる。合成した関数の引数は、要素 `z`{.Agda} とそのような証明の組である。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem z = z .fst ∈ᵗ D .fst
```

<!--en-->
**Lemma** (`off`{.Agda}) If `z`{.Agda} belongs to the union but not to `D₁`{.Agda}, it belongs to `D₂`{.Agda}. Membership in the union is a truncated disjunction (`out`{.Agda}), so the proof opens it with `rec♯`{.Agda}, the goal being the null proposition that `z`{.Agda} belongs to `D₂`{.Agda}.
<!--zh-->
**引理** (`off`{.Agda}) 若 `z`{.Agda} 属于并但不属于 `D₁`{.Agda}，则它属于 `D₂`{.Agda}。并中的成员关系是被截断的析取 (`out`{.Agda})，所以证明用 `rec♯`{.Agda} 把它打开，目标是 `z`{.Agda} 属于 `D₂`{.Agda} 这一零化命题。
<!--ja-->
**補題** (`off`{.Agda}) `z`{.Agda} が和集合に属するが `D₁`{.Agda} に属さないなら、`z`{.Agda} は `D₂`{.Agda} に属する。和集合への帰属は切り詰められた論理和であり (`out`{.Agda})、証明は `rec♯`{.Agda} でそれを開く。目標は、`z`{.Agda} が `D₂`{.Agda} に属するという零化命題である。
<!--/-->

```agda
  off : (z : S) → Mem z → (z .fst ∈ᵗ D₁ .fst → ⊥₀) → z .fst ∈ᵗ D₂ .fst
  off z m nmem = rec♯ ((z .fst ∈ D₂ .fst) .fst) ((z .fst ∈ D₂ .fst) .snd) go (out z m)
```

<!--en-->
The helper `go`{.Agda} treats the two sides. A left member contradicts the assumption `nmem`{.Agda}, and a right member is the goal.
<!--zh-->
辅助函数 `go`{.Agda} 处理两侧。左侧的元素与假设 `nmem`{.Agda} 矛盾，右侧的元素就是目标。
<!--ja-->
補助関数 `go`{.Agda} が二つの側を扱う。左側の要素は仮定 `nmem`{.Agda} と矛盾し、右側の要素は目標そのものである。
<!--/-->

```agda
    where
    go : (z .fst ∈ᵗ D₁ .fst) ⊎ (z .fst ∈ᵗ D₂ .fst) → z .fst ∈ᵗ D₂ .fst
    go (inl h) = ⊥₀-rec (nmem h)
    go (inr h) = h
```

<!--en-->
### The graph of the tagged function

The graph of the combined function relates an element `z`{.Agda} of the union to a value `y`{.Agda}. Each side contributes a witness, a value `v`{.Agda} of the corresponding code at `z`{.Agda} such that `y`{.Agda} is the ordered pair of the tag and `v`{.Agda}.

**Construction** (`LeftW`{.Agda} `RightW`{.Agda})

- `LeftW`{.Agda} The type `LeftW y z`{.Agda} collects the values `v`{.Agda} with `Holds E₁ z v`{.Agda} for which `y`{.Agda} is the ordered pair of the tag 0 and `v`{.Agda}.
- `RightW`{.Agda} The type `RightW y z`{.Agda} does the same for `E₂`{.Agda} and the tag 1.
<!--zh-->
### 带标签函数的图

合并后函数的图把并的元素 `z`{.Agda} 与值 `y`{.Agda} 联系起来。两侧各提供一个见证，即对应的码在 `z`{.Agda} 处的一个值 `v`{.Agda}，使得 `y`{.Agda} 是标签与 `v`{.Agda} 所成的有序对。

**构造** (`LeftW`{.Agda} `RightW`{.Agda})

- `LeftW`{.Agda} 类型 `LeftW y z`{.Agda} 收集满足 `Holds E₁ z v`{.Agda} 的值 `v`{.Agda}，并要求 `y`{.Agda} 是标签 0 与 `v`{.Agda} 所成的有序对。
- `RightW`{.Agda} 类型 `RightW y z`{.Agda} 对 `E₂`{.Agda} 与标签 1 做同样的事。
<!--ja-->
### タグ付きの関数のグラフ

合成した関数のグラフは、和集合の要素 `z`{.Agda} と値 `y`{.Agda} を結ぶ。各側は証人を一つ与える。すなわち対応する符号の `z`{.Agda} での値 `v`{.Agda} であって、`y`{.Agda} がタグと `v`{.Agda} の順序対であるものである。

**構成** (`LeftW`{.Agda} `RightW`{.Agda})

- `LeftW`{.Agda} 型 `LeftW y z`{.Agda} は、`Holds E₁ z v`{.Agda} を満たす値 `v`{.Agda} のうち、`y`{.Agda} がタグ 0 と `v`{.Agda} の順序対であるものを集める。
- `RightW`{.Agda} 型 `RightW y z`{.Agda} は `E₂`{.Agda} とタグ 1 について同じことを行う。
<!--/-->

```agda
  LeftW : (y z : S) → Type (ℓ-suc ℓ)
  LeftW y z = Σ[ v ∶ S ] (Holds E₁ z v × (y .fst ≡ pr (# 0) (v .fst)))

  RightW : (y z : S) → Type (ℓ-suc ℓ)
  RightW y z = Σ[ v ∶ S ] (Holds E₂ z v × (y .fst ≡ pr (# 1) (v .fst)))
```

<!--en-->
**Definition** (`Wit`{.Agda}) The condition for the pair `y`{.Agda} and `z`{.Agda} to lie on the graph has two cases. If `z`{.Agda} lies in `D₁`{.Agda}, a left witness exists. If it does not, a right witness exists. Each witness is enclosed in the sheaf truncation `∥ ... ∥♯[ ℓ ]`{.Agda}, because the formula below can assert only that a witness exists, not which one.
<!--zh-->
**定义** (`Wit`{.Agda}) 序对 `y`{.Agda}、`z`{.Agda} 落在图上的条件分两种情形。若 `z`{.Agda} 属于 `D₁`{.Agda}，则存在左见证；若不属于，则存在右见证。每个见证都被包在层截断 `∥ ... ∥♯[ ℓ ]`{.Agda} 中，因为下面的公式只能断言见证存在，而不能断言是哪一个。
<!--ja-->
**定義** (`Wit`{.Agda}) `y`{.Agda} と `z`{.Agda} の組がグラフに載る条件は、二つの場合に分かれる。`z`{.Agda} が `D₁`{.Agda} に属するなら左の証人が存在し、属さないなら右の証人が存在する。各証人は層の切り詰め `∥ ... ∥♯[ ℓ ]`{.Agda} に包まれる。次の論理式は、証人が存在することだけを主張でき、どの証人かは主張できないからである。
<!--/-->

```agda
  Wit : (y z : S) → Type (ℓ-suc ℓ)
  Wit y z =
      ((z .fst ∈ᵗ D₁ .fst) × ∥ LeftW y z ∥♯[ ℓ ])
    ⊎ (((z .fst ∈ᵗ D₁ .fst) → ⊥₀) × ∥ RightW y z ∥♯[ ℓ ])
```

<!--en-->
### A formula for the graph

The graph has to be a set of `L`, so the condition `Wit`{.Agda} must be written as a formula with the sets `D₁`{.Agda}, `E₁`{.Agda} and `E₂`{.Agda} as constants.

**Construction** (`fo`{.Agda}) The formula has two free variables, the value first and the argument second. Its first disjunct says that the argument belongs to `D₁`{.Agda} and that some `v`{.Agda} satisfies the application atom `appC`{.Agda} for `E₁`{.Agda} and the tag formula `tagAtL`{.Agda} for the tag 0. The second disjunct says that the argument does not belong to `D₁`{.Agda} and that the same holds for `E₂`{.Agda} and the tag 1. The definition is sealed with `opaque`{.Agda}, so the formula is used only through the two readings proved next.
<!--zh-->
### 图的公式

图必须是 `L` 中的集合，所以条件 `Wit`{.Agda} 要写成以集合 `D₁`{.Agda}、`E₁`{.Agda}、`E₂`{.Agda} 为常元的公式。

**构造** (`fo`{.Agda}) 这条公式有两个自由变元，先是值，后是自变量。它的第一个析取支说：自变量属于 `D₁`{.Agda}，并且某个 `v`{.Agda} 满足 `E₁`{.Agda} 的作用原子 `appC`{.Agda} 以及标签 0 的标签公式 `tagAtL`{.Agda}。第二个析取支说：自变量不属于 `D₁`{.Agda}，并且对 `E₂`{.Agda} 与标签 1 有同样的结论。该定义用 `opaque`{.Agda} 封装，所以这条公式只通过下面证明的两种读法被使用。
<!--ja-->
### グラフの論理式

グラフは `L` の集合でなければならないので、条件 `Wit`{.Agda} を、集合 `D₁`{.Agda}、`E₁`{.Agda}、`E₂`{.Agda} を定数とする論理式として書く必要がある。

**構成** (`fo`{.Agda}) この論理式は自由変数を二つもち、値が先、引数が後である。第一の選言肢は、引数が `D₁`{.Agda} に属し、ある `v`{.Agda} が `E₁`{.Agda} の適用原子 `appC`{.Agda} とタグ 0 のタグの論理式 `tagAtL`{.Agda} を満たすと述べる。第二の選言肢は、引数が `D₁`{.Agda} に属さず、`E₂`{.Agda} とタグ 1 について同じことが成り立つと述べる。定義は `opaque`{.Agda} で封じられ、論理式は次に証明する二つの読みを通してだけ使われる。
<!--/-->

```agda
  opaque
    fo : Formula S 2
    fo = ((var i1 ∈̇ con D₁) ∧̇ ∃̇ (appC E₁ i2 i0 ∧̇ tagAtL i1 0 i0))
       ∨̇ ((¬̇ (var i1 ∈̇ con D₁)) ∧̇ ∃̇ (appC E₂ i2 i0 ∧̇ tagAtL i1 1 i0))
```

<!--en-->
**Lemma** (`rd`{.Agda}) The satisfaction of the application and tag formulas in the environment `v ∷ y ∷ z ∷ []`{.Agda} reads back as facts about the sets: `Holds E z v`{.Agda}, and `y`{.Agda} is the ordered pair of the tag `k`{.Agda} and `v`{.Agda}.
<!--zh-->
**引理** (`rd`{.Agda}) 作用原子与标签公式在环境 `v ∷ y ∷ z ∷ []`{.Agda} 中的满足关系，读回为关于集合的事实：`Holds E z v`{.Agda}，并且 `y`{.Agda} 是标签 `k`{.Agda} 与 `v`{.Agda} 所成的有序对。
<!--ja-->
**補題** (`rd`{.Agda}) 適用原子とタグの論理式を環境 `v ∷ y ∷ z ∷ []`{.Agda} で充足することは、集合についての事実として読み戻される。すなわち `Holds E z v`{.Agda} であり、`y`{.Agda} はタグ `k`{.Agda} と `v`{.Agda} の順序対である。
<!--/-->

```agda
    private
      rd : (E : S) (k : ℕ) (y z v : S)
         → ⟨ (v ∷ y ∷ z ∷ []) ⊨ appC E i2 i0 ⟩♯ → ⟨ (v ∷ y ∷ z ∷ []) ⊨ tagAtL i1 k i0 ⟩♯
         → Holds E z v × (y .fst ≡ pr (# k) (v .fst))
```

<!--en-->
**Proof** The adequacy lemmas `appC-adequate`{.Agda} and `tagAtL-adequate`{.Agda} convert each satisfaction by transport.
<!--zh-->
**证明** 充分性引理 `appC-adequate`{.Agda} 与 `tagAtL-adequate`{.Agda} 通过传输转换每个满足关系。
<!--ja-->
**証明** 妥当性の補題 `appC-adequate`{.Agda} と `tagAtL-adequate`{.Agda} が、各充足を輸送によって変換する。
<!--/-->

```agda
      rd E k y z v ha ht =
          subst ⟨_⟩♯ (appC-adequate E i2 i0 (v ∷ y ∷ z ∷ [])) ha
        , subst ⟨_⟩♯ (tagAtL-adequate i1 k i0 (v ∷ y ∷ z ∷ [])) ht
```

<!--en-->
**Lemma** (`wr`{.Agda}) Conversely, the two facts about the sets give the satisfaction of the application and tag formulas.
<!--zh-->
**引理** (`wr`{.Agda}) 反过来，关于集合的这两条事实给出作用原子与标签公式的满足关系。
<!--ja-->
**補題** (`wr`{.Agda}) 逆に、集合についてのこの二つの事実から、適用原子とタグの論理式の充足が得られる。
<!--/-->

```agda
      wr : (E : S) (k : ℕ) (y z v : S)
         → Holds E z v → y .fst ≡ pr (# k) (v .fst)
         → ⟨ (v ∷ y ∷ z ∷ []) ⊨ appC E i2 i0 ⟩♯ × ⟨ (v ∷ y ∷ z ∷ []) ⊨ tagAtL i1 k i0 ⟩♯
```

<!--en-->
**Proof** The same adequacy lemmas are used in the opposite direction, by `sym`{.Agda}.
<!--zh-->
**证明** 同样的充分性引理反方向使用，借助 `sym`{.Agda}。
<!--ja-->
**証明** 同じ妥当性の補題を、`sym`{.Agda} によって逆向きに使う。
<!--/-->

```agda
      wr E k y z v ha ht =
          subst ⟨_⟩♯ (sym (appC-adequate E i2 i0 (v ∷ y ∷ z ∷ []))) ha
        , subst ⟨_⟩♯ (sym (tagAtL-adequate i1 k i0 (v ∷ y ∷ z ∷ []))) ht
```

<!--en-->
**Lemma** (`fo-out`{.Agda}) A satisfied `fo`{.Agda} yields `Wit y z`{.Agda}, as a sheaf existential. Satisfaction of a disjunction and of an existential quantifier is itself a sheaf existential, so `map♯`{.Agda} converts the formula's witness into a `LeftW`{.Agda} or `RightW`{.Agda} witness by `rd`{.Agda}. In the right branch, `lower`{.Agda} turns the negation inside the formula into a plain refutation of membership in `D₁`{.Agda}.
<!--zh-->
**引理** (`fo-out`{.Agda}) 被满足的 `fo`{.Agda} 给出 `Wit y z`{.Agda}，以层化存在量化的形式。析取与存在量词的满足关系本身就是层化存在量化，所以 `map♯`{.Agda} 借助 `rd`{.Agda}，把公式的见证转换成 `LeftW`{.Agda} 或 `RightW`{.Agda} 的见证。在右分支中，`lower`{.Agda} 把公式内部的否定变成对「属于 `D₁`{.Agda}」的普通否证。
<!--ja-->
**補題** (`fo-out`{.Agda}) 充足された `fo`{.Agda} は、層化存在量化として `Wit y z`{.Agda} を与える。論理和と存在量化子の充足はそれ自身が層化存在量化なので、`map♯`{.Agda} が `rd`{.Agda} によって、論理式の証人を `LeftW`{.Agda} か `RightW`{.Agda} の証人に変える。右の分岐では、`lower`{.Agda} が論理式の中の否定を、`D₁`{.Agda} への帰属の通常の否証に変える。
<!--/-->

```agda
    fo-out : (y z : S) → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯ → ∥ Wit y z ∥♯[ ℓ ]
    fo-out y z = map♯
      (λ { (inl (h , hv)) → inl (h , map♯ (λ { (v , (ha , ht)) → v , rd E₁ 0 y z v ha ht }) hv)
         ; (inr (h , hv)) → inr ((λ z∈ → lower (h z∈))
             , map♯ (λ { (v , (ha , ht)) → v , rd E₂ 1 y z v ha ht }) hv) })
```

<!--en-->
**Lemma** (`fo-in`{.Agda}) Conversely, `Wit y z`{.Agda} implies the satisfaction of `fo`{.Agda}. **Proof** In the left case, `map♯`{.Agda} rewrites the left witness by `wr`{.Agda}, and the result enters the first disjunct.
<!--zh-->
**引理** (`fo-in`{.Agda}) 反过来，`Wit y z`{.Agda} 蕴含 `fo`{.Agda} 的满足。**证明** 在左情形中，`map♯`{.Agda} 借助 `wr`{.Agda} 改写左见证，结果进入第一个析取支。
<!--ja-->
**補題** (`fo-in`{.Agda}) 逆に、`Wit y z`{.Agda} は `fo`{.Agda} の充足を含意する。**証明** 左の場合は、`map♯`{.Agda} が `wr`{.Agda} によって左の証人を書き換え、その結果が第一の選言肢に入る。
<!--/-->

```agda
    fo-in : (y z : S) → Wit y z → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯
    fo-in y z (inl (h , hv)) =
      ∣ inl (h , map♯ (λ { (v , (ha , ht)) → v , wr E₁ 0 y z v ha ht }) hv) ∣♯
```

<!--en-->
In the right case the refutation of membership in `D₁`{.Agda} is turned into the negation inside the formula by `lift`{.Agda}, and the result enters the second disjunct.
<!--zh-->
在右情形中，`lift`{.Agda} 把对「属于 `D₁`{.Agda}」的否证变成公式内部的否定，结果进入第二个析取支。
<!--ja-->
右の場合は、`lift`{.Agda} が `D₁`{.Agda} への帰属の否証を論理式の中の否定に変え、その結果が第二の選言肢に入る。
<!--/-->

```agda
    fo-in y z (inr (h , hv)) =
      ∣ inr ((λ z∈ → lift (h z∈))
           , map♯ (λ { (v , (ha , ht)) → v , wr E₂ 1 y z v ha ht }) hv) ∣♯
```

<!--en-->
### What the codes provide

The remaining conditions of the two codes are used through their set-theoretic reading, obtained from the satisfaction judgments in the codes.

**Construction** (`sv₁`{.Agda} `sv₂`{.Agda})

- `sv₁`{.Agda} says that `E₁`{.Agda} is single-valued: two values related to the same input are equal.
- `sv₂`{.Agda} says the same for `E₂`{.Agda}.
<!--zh-->
### 码所提供的内容

两个码的其余条件通过其集合论读法来使用，这些读法由码中的满足关系判断得出。

**构造** (`sv₁`{.Agda} `sv₂`{.Agda})

- `sv₁`{.Agda} 说 `E₁`{.Agda} 是单值的：与同一输入相联系的两个值相等。
- `sv₂`{.Agda} 对 `E₂`{.Agda} 说同样的话。
<!--ja-->
### 符号が与えるもの

二つの符号の残りの条件は、符号に含まれる充足の判断から得られる集合論的な読みを通して使う。

**構成** (`sv₁`{.Agda} `sv₂`{.Agda})

- `sv₁`{.Agda} は `E₁`{.Agda} が一価であることを述べる。同じ入力に結ばれた二つの値は等しい。
- `sv₂`{.Agda} は `E₂`{.Agda} について同じことを述べる。
<!--/-->

```agda
  private
    sv₁ : (x y y' : S) → Holds E₁ x y → Holds E₁ x y' → y .fst ≡ y' .fst
    sv₁ = svAt-out zero (E₁ ∷ D₁ ∷ []) (c₁ .fst)
    sv₂ : (x y y' : S) → Holds E₂ x y → Holds E₂ x y' → y .fst ≡ y' .fst
    sv₂ = svAt-out zero (E₂ ∷ D₂ ∷ []) (c₂ .fst)
```

<!--en-->
**Construction** (`ij₁`{.Agda} `ij₂`{.Agda})

- `ij₁`{.Agda} says that `E₁`{.Agda} is injective: two inputs related to the same value are equal.
- `ij₂`{.Agda} says the same for `E₂`{.Agda}.
<!--zh-->
**构造** (`ij₁`{.Agda} `ij₂`{.Agda})

- `ij₁`{.Agda} 说 `E₁`{.Agda} 是单射：与同一个值相联系的两个输入相等。
- `ij₂`{.Agda} 对 `E₂`{.Agda} 说同样的话。
<!--ja-->
**構成** (`ij₁`{.Agda} `ij₂`{.Agda})

- `ij₁`{.Agda} は `E₁`{.Agda} が単射であることを述べる。同じ値に結ばれた二つの入力は等しい。
- `ij₂`{.Agda} は `E₂`{.Agda} について同じことを述べる。
<!--/-->

```agda
    ij₁ : (y x x' : S) → Holds E₁ x y → Holds E₁ x' y → x .fst ≡ x' .fst
    ij₁ = injAt-out zero (E₁ ∷ D₁ ∷ []) (((c₁ .snd) .snd) .fst)
    ij₂ : (y x x' : S) → Holds E₂ x y → Holds E₂ x' y → x .fst ≡ x' .fst
    ij₂ = injAt-out zero (E₂ ∷ D₂ ∷ []) (((c₂ .snd) .snd) .fst)
```

<!--en-->
**Construction** (`ran₁`{.Agda} `ran₂`{.Agda})

- `ran₁`{.Agda} is the range condition of the first code: every value of `E₁`{.Agda} belongs to `κ`{.Agda}.
- `ran₂`{.Agda} is the range condition of the second code.
<!--zh-->
**构造** (`ran₁`{.Agda} `ran₂`{.Agda})

- `ran₁`{.Agda} 是第一个码的值域条件：`E₁`{.Agda} 的每个值都属于 `κ`{.Agda}。
- `ran₂`{.Agda} 是第二个码的值域条件。
<!--ja-->
**構成** (`ran₁`{.Agda} `ran₂`{.Agda})

- `ran₁`{.Agda} は第一の符号の値域の条件であり、`E₁`{.Agda} のどの値も `κ`{.Agda} に属する。
- `ran₂`{.Agda} は第二の符号の値域の条件である。
<!--/-->

```agda
    ran₁ : (x y : S) → Holds E₁ x y → y .fst ∈ᵗ κ .fst
    ran₁ = ((c₁ .snd) .snd) .snd
    ran₂ : (x y : S) → Holds E₂ x y → y .fst ∈ᵗ κ .fst
    ran₂ = ((c₂ .snd) .snd) .snd
```

<!--en-->
### Choosing the value

The combined function must assign to every `z`{.Agda} in the union a value `y`{.Agda} with `Wit y z`{.Agda}. A case split on whether `z`{.Agda} lies in `D₁`{.Agda} cannot define it outright, since that membership is not decided. The value is instead extracted from the graph. We show that at most one `y`{.Agda} satisfies the formula and that one exists as a sheaf existential, and then the sheaf property of `L` turns this unique existence into an element. The existence step may split on `z ∈ D₁`{.Agda}, because its goal is a null proposition.

Uniqueness comes first.

**Construction** (`leftStep`{.Agda} `rightStep`{.Agda})

- `leftStep`{.Agda} says that two left witnesses for the same `z`{.Agda} give equal values: by `sv₁`{.Agda}, the two values `v`{.Agda} and `v'`{.Agda} are equal, hence so are the tagged pairs.
- `rightStep`{.Agda} says the same for right witnesses, by `sv₂`{.Agda}.
<!--zh-->
### 选取取值

合并后的函数必须给并中的每个 `z`{.Agda} 指派一个值 `y`{.Agda}，使 `Wit y z`{.Agda} 成立。对 `z`{.Agda} 是否属于 `D₁`{.Agda} 作情形拆分，并不能直接定义它，因为这个成员关系没有被判定。取值改由图中提取。我们证明至多有一个 `y`{.Agda} 满足公式，并且它以层化存在量化的形式存在，然后由 `L` 的层性质把这个唯一存在变成一个元素。存在性这一步可以对 `z ∈ D₁`{.Agda} 拆分情形，因为它的目标是零化命题。

先证唯一性。

**构造** (`leftStep`{.Agda} `rightStep`{.Agda})

- `leftStep`{.Agda} 说：对同一个 `z`{.Agda} 的两个左见证给出相等的值。由 `sv₁`{.Agda}，两个值 `v`{.Agda} 与 `v'`{.Agda} 相等，因此带标签的两个有序对也相等。
- `rightStep`{.Agda} 对右见证说同样的话，依据 `sv₂`{.Agda}。
<!--ja-->
### 値を選ぶ

合成した関数は、和集合のすべての `z`{.Agda} に、`Wit y z`{.Agda} を満たす値 `y`{.Agda} を割り当てなければならない。`z`{.Agda} が `D₁`{.Agda} に属するかどうかでの場合分けは、その帰属が判定されていないので、定義をそのまま与えない。値は代わりにグラフから取り出す。論理式を満たす `y`{.Agda} が高々一つであること、および層化存在量化として存在することを示すと、`L` が層であることによってこの一意存在が要素になる。存在の段階では、目標が零化命題なので `z ∈ D₁`{.Agda} で場合分けしてよい。

まず一意性を示す。

**構成** (`leftStep`{.Agda} `rightStep`{.Agda})

- `leftStep`{.Agda} は、同じ `z`{.Agda} についての二つの左の証人が等しい値を与えることを述べる。`sv₁`{.Agda} により二つの値 `v`{.Agda} と `v'`{.Agda} は等しく、したがってタグ付きの二つの順序対も等しい。
- `rightStep`{.Agda} は右の証人について同じことを述べ、`sv₂`{.Agda} による。
<!--/-->

```agda
  private
    leftStep : (y y' z : S) → LeftW y z → LeftW y' z → y ≡ y'
    leftStep y y' z (v , hg , e) (v' , hg' , e') =
      L≡ (e ∙ cong (pr (# 0)) (sv₁ z v v' hg hg') ∙ sym e')
```

<!--en-->
The right-hand step is the mirror image, with the tag 1 and `sv₂`{.Agda}.
<!--zh-->
右侧的一步是镜像，标签换成 1，依据换成 `sv₂`{.Agda}。
<!--ja-->
右側のステップは鏡像であり、タグは 1、根拠は `sv₂`{.Agda} である。
<!--/-->

```agda
    rightStep : (y y' z : S) → RightW y z → RightW y' z → y ≡ y'
    rightStep y y' z (v , hg , e) (v' , hg' , e') =
      L≡ (e ∙ cong (pr (# 1)) (sv₂ z v v' hg hg') ∙ sym e')
```

<!--en-->
**Construction** (`left≡`{.Agda} `right≡`{.Agda}) The witnesses are only sheaf existentials, so the steps cannot be applied to them directly.

- `left≡`{.Agda} concludes `y ≡ y'`{.Agda} from two truncated left witnesses. The goal is a null proposition (`nullPathL`{.Agda}), so `rec♯`{.Agda} opens both truncations, and `leftStep`{.Agda} finishes.
- `right≡`{.Agda} is the same for right witnesses.
<!--zh-->
**构造** (`left≡`{.Agda} `right≡`{.Agda}) 见证只是层化存在量化，所以不能直接对它们使用上面两步。

- `left≡`{.Agda} 由两个被截断的左见证得出 `y ≡ y'`{.Agda}。目标是零化命题 (`nullPathL`{.Agda})，所以 `rec♯`{.Agda} 打开两个截断，再由 `leftStep`{.Agda} 完成。
- `right≡`{.Agda} 对右见证同理。
<!--ja-->
**構成** (`left≡`{.Agda} `right≡`{.Agda}) 証人は層化存在量化にすぎないので、上の二つのステップをそのまま適用することはできない。

- `left≡`{.Agda} は、切り詰められた二つの左の証人から `y ≡ y'`{.Agda} を導く。目標は零化命題 (`nullPathL`{.Agda}) なので、`rec♯`{.Agda} が二つの切り詰めを開き、`leftStep`{.Agda} が仕上げる。
- `right≡`{.Agda} は右の証人について同様である。
<!--/-->

```agda
    left≡ : (y y' z : S) → ∥ LeftW y z ∥♯[ ℓ ] → ∥ LeftW y' z ∥♯[ ℓ ] → y ≡ y'
    left≡ y y' z a a' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ s → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (leftStep y y' z s) a') a
```

<!--en-->
The right-hand lemma replaces `leftStep`{.Agda} by `rightStep`{.Agda}.
<!--zh-->
右侧的引理把 `leftStep`{.Agda} 换成 `rightStep`{.Agda}。
<!--ja-->
右側の補題は `leftStep`{.Agda} を `rightStep`{.Agda} に置き換えたものである。
<!--/-->

```agda
    right≡ : (y y' z : S) → ∥ RightW y z ∥♯[ ℓ ] → ∥ RightW y' z ∥♯[ ℓ ] → y ≡ y'
    right≡ y y' z a a' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ s → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (rightStep y y' z s) a') a
```

<!--en-->
**Definition** (`Sat`{.Agda}) The truth value `Sat z y`{.Agda} says that `y ∷ z ∷ []`{.Agda} satisfies `fo`{.Agda}. The extraction below is applied to this family of null propositions, indexed by `y`{.Agda}.
<!--zh-->
**定义** (`Sat`{.Agda}) 真值 `Sat z y`{.Agda} 说 `y ∷ z ∷ []`{.Agda} 满足 `fo`{.Agda}。下面的提取作用于这个以 `y`{.Agda} 为指标的零化命题族。
<!--ja-->
**定義** (`Sat`{.Agda}) 真理値 `Sat z y`{.Agda} は、`y ∷ z ∷ []`{.Agda} が `fo`{.Agda} を満たすことを述べる。以下の取り出しは、`y`{.Agda} で添字づけられたこの零化命題の族に適用される。
<!--/-->

```agda
    Sat : S → S → hProp (ℓ-suc ℓ)
    Sat z y = ((y ∷ z ∷ []) ⊨ fo) .fst
```

<!--en-->
**Lemma** (`uniq`{.Agda}) At most one value satisfies `fo`{.Agda} at `z`{.Agda}.

**Proof** Two satisfying values `y`{.Agda} and `y'`{.Agda} become `Wit y z`{.Agda} and `Wit y' z`{.Agda} by `fo-out`{.Agda}. The goal `y ≡ y'`{.Agda} is a null proposition, so `rec♯`{.Agda} opens both, and the helper `go`{.Agda} compares the sides.
<!--zh-->
**引理** (`uniq`{.Agda}) 在 `z`{.Agda} 处至多有一个值满足 `fo`{.Agda}。

**证明** 两个满足的值 `y`{.Agda} 与 `y'`{.Agda} 经 `fo-out`{.Agda} 变成 `Wit y z`{.Agda} 与 `Wit y' z`{.Agda}。目标 `y ≡ y'`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 打开两者，再由辅助函数 `go`{.Agda} 比较两侧。
<!--ja-->
**補題** (`uniq`{.Agda}) `z`{.Agda} で `fo`{.Agda} を満たす値は高々一つである。

**証明** 充足する二つの値 `y`{.Agda} と `y'`{.Agda} は、`fo-out`{.Agda} により `Wit y z`{.Agda} と `Wit y' z`{.Agda} になる。目標 `y ≡ y'`{.Agda} は零化命題なので、`rec♯`{.Agda} が両方を開き、補助関数 `go`{.Agda} が二つの側を比べる。
<!--/-->

```agda
    uniq : (z y y' : S) → ⟨ Sat z y ⟩ → ⟨ Sat z y' ⟩ → y ≡ y'
    uniq z y y' h h' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ w → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (go w) (fo-out y' z h'))
      (fo-out y z h)
```

<!--en-->
When both values come from the left, `left≡`{.Agda} applies.
<!--zh-->
当两个值都来自左侧时，使用 `left≡`{.Agda}。
<!--ja-->
二つの値がともに左側から来るときは、`left≡`{.Agda} を使う。
<!--/-->

```agda
      where
      go : Wit y z → Wit y' z → y ≡ y'
      go (inl (_ , a)) (inl (_ , a')) = left≡ y y' z a a'
```

<!--en-->
A left value and a right value cannot occur together, since the left one puts `z`{.Agda} in `D₁`{.Agda} and the right one refutes it. Both mixed cases are closed by this contradiction. When both values come from the right, `right≡`{.Agda} applies.
<!--zh-->
左值与右值不能同时出现，因为左值使 `z`{.Agda} 属于 `D₁`{.Agda}，而右值否定了这一点。两个混合情形都由这个矛盾排除。当两个值都来自右侧时，使用 `right≡`{.Agda}。
<!--ja-->
左の値と右の値は同時には現れない。左の値は `z`{.Agda} を `D₁`{.Agda} に入れ、右の値はそれを否定するからである。二つの混合した場合は、この矛盾で閉じる。二つの値がともに右側から来るときは、`right≡`{.Agda} を使う。
<!--/-->

```agda
      go (inl (h₁ , _)) (inr (n , _)) = ⊥₀-rec (n h₁)
      go (inr (n , _)) (inl (h₁ , _)) = ⊥₀-rec (n h₁)
      go (inr (_ , b)) (inr (_ , b')) = right≡ y y' z b b'
```

<!--en-->
**Construction** (`val₁`{.Agda} `wit₁`{.Agda}) If `z`{.Agda} belongs to `D₁`{.Agda}, the first code supplies a value.

- `val₁`{.Agda} The value `val₁ z h`{.Agda} is the ordered pair `prʟ (nn 0) (X₁.toFun (z , h))`{.Agda} of the tag and the extracted value.
- `wit₁`{.Agda} The statement `wit₁ z h`{.Agda} proves `Wit (val₁ z h) z`{.Agda}, with `X₁.toFun-graph`{.Agda} as the graph fact and `prʟ-fst`{.Agda} as the computation of the pair.
<!--zh-->
**构造** (`val₁`{.Agda} `wit₁`{.Agda}) 若 `z`{.Agda} 属于 `D₁`{.Agda}，第一个码就给出一个值。

- `val₁`{.Agda} 值 `val₁ z h`{.Agda} 是标签与所提取的值所成的有序对 `prʟ (nn 0) (X₁.toFun (z , h))`{.Agda}。
- `wit₁`{.Agda} 命题 `wit₁ z h`{.Agda} 证明 `Wit (val₁ z h) z`{.Agda}，其中 `X₁.toFun-graph`{.Agda} 提供图上的事实，`prʟ-fst`{.Agda} 提供有序对的计算。
<!--ja-->
**構成** (`val₁`{.Agda} `wit₁`{.Agda}) `z`{.Agda} が `D₁`{.Agda} に属すなら、第一の符号が値を与える。

- `val₁`{.Agda} 値 `val₁ z h`{.Agda} は、タグと取り出された値の順序対 `prʟ (nn 0) (X₁.toFun (z , h))`{.Agda} である。
- `wit₁`{.Agda} 主張 `wit₁ z h`{.Agda} は `Wit (val₁ z h) z`{.Agda} を証明する。グラフ上の事実は `X₁.toFun-graph`{.Agda} が、順序対の計算は `prʟ-fst`{.Agda} が与える。
<!--/-->

```agda
    val₁ : (z : S) → z .fst ∈ᵗ D₁ .fst → S
    val₁ z h = prʟ (nn 0) (X₁.toFun (z , h))

    wit₁ : (z : S) (h : z .fst ∈ᵗ D₁ .fst) → Wit (val₁ z h) z
    wit₁ z h = inl (h , ∣ X₁.toFun (z , h)
      , (X₁.toFun-graph (z , h) , prʟ-fst (nn 0) (X₁.toFun (z , h))) ∣♯)
```

<!--en-->
**Construction** (`val₂`{.Agda} `wit₂`{.Agda}) If `z`{.Agda} is in the union but not in `D₁`{.Agda}, then `off`{.Agda} places it in `D₂`{.Agda}, and the second code supplies the value tagged with 1.

- `val₂`{.Agda} The right-hand value, built from `X₂.toFun`{.Agda} at the element of `D₂`{.Agda} given by `off`{.Agda}.
- `wit₂`{.Agda} The right-hand analogue of `wit₁`{.Agda}.
<!--zh-->
**构造** (`val₂`{.Agda} `wit₂`{.Agda}) 若 `z`{.Agda} 在并中但不在 `D₁`{.Agda} 中，则由 `off`{.Agda} 知它属于 `D₂`{.Agda}，第二个码给出标签为 1 的值。

- `val₂`{.Agda} 右侧的值，由 `X₂.toFun`{.Agda} 在 `off`{.Agda} 给出的 `D₂`{.Agda} 的元素处构成。
- `wit₂`{.Agda} `wit₁`{.Agda} 的右侧对应。
<!--ja-->
**構成** (`val₂`{.Agda} `wit₂`{.Agda}) `z`{.Agda} が和集合に属するが `D₁`{.Agda} に属さないなら、`off`{.Agda} によって `z`{.Agda} は `D₂`{.Agda} に属し、第二の符号がタグ 1 の付いた値を与える。

- `val₂`{.Agda} 右側の値であり、`off`{.Agda} が与える `D₂`{.Agda} の要素での `X₂.toFun`{.Agda} から作られる。
- `wit₂`{.Agda} `wit₁`{.Agda} の右側の対応物である。
<!--/-->

```agda
    val₂ : (z : S) → Mem z → (z .fst ∈ᵗ D₁ .fst → ⊥₀) → S
    val₂ z m nmem = prʟ (nn 1) (X₂.toFun (z , off z m nmem))

    wit₂ : (z : S) (m : Mem z) (nmem : z .fst ∈ᵗ D₁ .fst → ⊥₀) → Wit (val₂ z m nmem) z
    wit₂ z m nmem = inr (nmem , ∣ X₂.toFun (z , off z m nmem)
      , (X₂.toFun-graph (z , off z m nmem) , prʟ-fst (nn 1) (X₂.toFun (z , off z m nmem))) ∣♯)
```

<!--en-->
**Lemma** (`exists`{.Agda}) For every `z`{.Agda} in the union, some `y`{.Agda} satisfies `fo`{.Agda}, as a sheaf existential.

**Proof** Whether `z`{.Agda} belongs to `D₁`{.Agda} is decided by `byCasesˢ`{.Agda}. The membership has a small copy with no assumption (`∈-small`{.Agda}), and the goal is a null proposition, which are the two requirements of `byCasesˢ`{.Agda}. In the first case the value is `val₁`{.Agda} and in the second it is `val₂`{.Agda}, each with the satisfaction given by `fo-in`{.Agda}.
<!--zh-->
**引理** (`exists`{.Agda}) 对并中的每个 `z`{.Agda}，某个 `y`{.Agda} 满足 `fo`{.Agda}，以层化存在量化的形式。

**证明** `z`{.Agda} 是否属于 `D₁`{.Agda}，由 `byCasesˢ`{.Agda} 判定。这个成员关系无需任何假设就有小副本 (`∈-small`{.Agda})，而目标是零化命题，这正是 `byCasesˢ`{.Agda} 的两个要求。第一种情形的值是 `val₁`{.Agda}，第二种情形的值是 `val₂`{.Agda}，满足关系都由 `fo-in`{.Agda} 给出。
<!--ja-->
**補題** (`exists`{.Agda}) 和集合のすべての `z`{.Agda} について、層化存在量化として、ある `y`{.Agda} が `fo`{.Agda} を満たす。

**証明** `z`{.Agda} が `D₁`{.Agda} に属するかどうかは `byCasesˢ`{.Agda} で判定する。この帰属は仮定なしに小さな複製をもち (`∈-small`{.Agda})、目標は零化命題であり、これが `byCasesˢ`{.Agda} の二つの要求である。第一の場合の値は `val₁`{.Agda}、第二の場合の値は `val₂`{.Agda} であり、充足はどちらも `fo-in`{.Agda} が与える。
<!--/-->

```agda
    exists : (z : S) → Mem z → ∥ Σ[ y ∶ S ] ⟨ Sat z y ⟩ ∥♯[ ℓ ]
    exists z m = byCasesˢ ((z .fst ∈ D₁ .fst) .fst) (∈-small (z .fst) (D₁ .fst)) ∥ Σ[ y ∶ S ] ⟨ Sat z y ⟩ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
      (λ h → ∣ val₁ z h , fo-in (val₁ z h) z (wit₁ z h) ∣♯)
      (λ nmem → ∣ val₂ z m nmem , fo-in (val₂ z m nmem) z (wit₂ z m nmem) ∣♯)
```

<!--en-->
**Construction** (`choose`{.Agda}) Existence and uniqueness together give the value as data. Since `L` is a sheaf (`isSheafL`{.Agda}) and `Sat z`{.Agda} is a family of null propositions with at most one member, `extract`{.Agda} turns the sheaf existential `exists z m`{.Agda} into an actual pair of a value and the proof that it satisfies `fo`{.Agda}.

`-- perf:` `choose`{.Agda} is a sealed extraction from the unique graph value, so the tagged function never unfolds in its consumers.
<!--zh-->
**构造** (`choose`{.Agda}) 存在性与唯一性合起来，把取值作为数据给出。由于 `L` 是层 (`isSheafL`{.Agda})，且 `Sat z`{.Agda} 是至多一个成员的零化命题族，`extract`{.Agda} 把层化存在量化 `exists z m`{.Agda} 变成一个实际的序对：一个值，连同它满足 `fo`{.Agda} 的证明。

`-- perf:` `choose`{.Agda} 是对唯一的图上取值的封装提取，所以带标签的函数在其使用者中永远不会被展开。
<!--ja-->
**構成** (`choose`{.Agda}) 存在と一意性を合わせると、値がデータとして得られる。`L` は層であり (`isSheafL`{.Agda})、`Sat z`{.Agda} は要素が高々一つの零化命題の族なので、`extract`{.Agda} は層化存在量化 `exists z m`{.Agda} を、値とそれが `fo`{.Agda} を満たすことの証明との実際の対に変える。

`-- perf:` `choose`{.Agda} は、一意なグラフ上の値からの封じた取り出しであり、タグ付きの関数は利用者の側で展開されることがない。
<!--/-->

```agda
  opaque
    choose : (z : S) → Mem z → Σ[ y ∶ S ] ⟨ Sat z y ⟩
    choose z m = extract isSheafL (Sat z) (λ y → ((y ∷ z ∷ []) ⊨ fo) .snd) (uniq z) (exists z m)
```

<!--en-->
**Construction** (`fn`{.Agda} `defines`{.Agda})

- `fn`{.Agda} The tagged function `fn z m`{.Agda} is the value part of `choose z m`{.Agda}.
- `defines`{.Agda} The statement `defines z m`{.Agda} is its satisfaction part, so the value `fn z m`{.Agda} satisfies the graph formula at `z`{.Agda}.
<!--zh-->
**构造** (`fn`{.Agda} `defines`{.Agda})

- `fn`{.Agda} 带标签的函数 `fn z m`{.Agda} 是 `choose z m`{.Agda} 的值部分。
- `defines`{.Agda} 命题 `defines z m`{.Agda} 是它的满足部分，所以值 `fn z m`{.Agda} 在 `z`{.Agda} 处满足图的公式。
<!--ja-->
**構成** (`fn`{.Agda} `defines`{.Agda})

- `fn`{.Agda} タグ付きの関数 `fn z m`{.Agda} は `choose z m`{.Agda} の値の部分である。
- `defines`{.Agda} 主張 `defines z m`{.Agda} は充足の部分であり、したがって値 `fn z m`{.Agda} は `z`{.Agda} でグラフの論理式を満たす。
<!--/-->

```agda
  fn : (z : S) → Mem z → S
  fn z m = choose z m .fst

  defines : (z : S) (m : Mem z) → ⟨ (fn z m ∷ z ∷ []) ⊨ fo ⟩♯
  defines z m = choose z m .snd
```

<!--en-->
**Lemma** (`only`{.Agda}) Every `y`{.Agda} that satisfies the graph formula at `z`{.Agda} equals `fn z m`{.Agda}, by uniqueness (`uniq`{.Agda}) applied to `y`{.Agda} and the defined value.
<!--zh-->
**引理** (`only`{.Agda}) 在 `z`{.Agda} 处满足图的公式的每个 `y`{.Agda} 都等于 `fn z m`{.Agda}，这是对 `y`{.Agda} 与所定义的值应用唯一性 (`uniq`{.Agda}) 的结果。
<!--ja-->
**補題** (`only`{.Agda}) `z`{.Agda} でグラフの論理式を満たすどの `y`{.Agda} も `fn z m`{.Agda} に等しい。これは `y`{.Agda} と定義された値に一意性 (`uniq`{.Agda}) を適用して得られる。
<!--/-->

```agda
  only : (z : S) (m : Mem z) (y : S) → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯ → y ≡ fn z m
  only z m y h = uniq z y (fn z m) h (defines z m)
```

<!--en-->
### The values lie in the product

The values must lie in `prodL κ`{.Agda}, the internal set of ordered pairs of elements of `κ`{.Agda}, so that the combined function can be a definable map into it.

**Construction** (`intoL`{.Agda} `intoR`{.Agda})

- `intoL`{.Agda} places the value of a left witness in `prodL κ`{.Agda}: the tag 0 belongs to `κ`{.Agda} by `0∈κ`{.Agda}, the extracted value belongs to `κ`{.Agda} by `ran₁`{.Agda}, and `prodL-in`{.Agda} forms the pair.
- `intoR`{.Agda} does the same for a right witness, with `1∈κ`{.Agda} and `ran₂`{.Agda}.
<!--zh-->
### 取值落在乘积中

取值必须落在 `prodL κ`{.Agda} 中，即 `κ`{.Agda} 的元素所成有序对的内部集合，合并后的函数才能成为到它的可定义映射。

**构造** (`intoL`{.Agda} `intoR`{.Agda})

- `intoL`{.Agda} 把左见证的值放进 `prodL κ`{.Agda}：标签 0 由 `0∈κ`{.Agda} 属于 `κ`{.Agda}，所提取的值由 `ran₁`{.Agda} 属于 `κ`{.Agda}，再由 `prodL-in`{.Agda} 组成有序对。
- `intoR`{.Agda} 对右见证做同样的事，用 `1∈κ`{.Agda} 与 `ran₂`{.Agda}。
<!--ja-->
### 値は積に入る

値は `prodL κ`{.Agda}、すなわち `κ`{.Agda} の要素の順序対の内部の集合に入らなければならない。そうして初めて、合成した関数はそこへの定義可能な写像になる。

**構成** (`intoL`{.Agda} `intoR`{.Agda})

- `intoL`{.Agda} は左の証人の値を `prodL κ`{.Agda} に入れる。タグ 0 は `0∈κ`{.Agda} により、取り出された値は `ran₁`{.Agda} により `κ`{.Agda} に属し、`prodL-in`{.Agda} が順序対を作る。
- `intoR`{.Agda} は右の証人について同じことを行い、`1∈κ`{.Agda} と `ran₂`{.Agda} を使う。
<!--/-->

```agda
  private
    intoL : (y z : S) → LeftW y z → y .fst ∈ᵗ (prodL κ) .fst
    intoL y z (v , hg , e) = subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym e)
      (prodL-in κ (nn 0) v 0∈κ (ran₁ z v hg))
```

<!--en-->
The right-hand case is the mirror image of `intoL`{.Agda}.
<!--zh-->
右侧的情形是 `intoL`{.Agda} 的镜像。
<!--ja-->
右側の場合は `intoL`{.Agda} の鏡像である。
<!--/-->

```agda
    intoR : (y z : S) → RightW y z → y .fst ∈ᵗ (prodL κ) .fst
    intoR y z (v , hg , e) = subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym e)
      (prodL-in κ (nn 1) v 1∈κ (ran₂ z v hg))
```

<!--en-->
**Lemma** (`intoW`{.Agda}) For a full witness `Wit y z`{.Agda} the value lies in the product, whichever side supplied it. The truncated witness is opened with `rec♯`{.Agda}, since membership in `prodL κ`{.Agda} is a null proposition.
<!--zh-->
**引理** (`intoW`{.Agda}) 对完整的见证 `Wit y z`{.Agda}，无论由哪一侧提供，值都落在乘积中。被截断的见证用 `rec♯`{.Agda} 打开，因为属于 `prodL κ`{.Agda} 是零化命题。
<!--ja-->
**補題** (`intoW`{.Agda}) 完全な証人 `Wit y z`{.Agda} については、どちらの側が供給しても値は積に入る。切り詰められた証人は `rec♯`{.Agda} で開く。`prodL κ`{.Agda} への帰属は零化命題だからである。
<!--/-->

```agda
    intoW : (y z : S) → Wit y z → y .fst ∈ᵗ (prodL κ) .fst
    intoW y z (inl (_ , a)) = rec♯ ((y .fst ∈ (prodL κ) .fst) .fst)
      ((y .fst ∈ (prodL κ) .fst) .snd) (intoL y z) a
    intoW y z (inr (_ , b)) = rec♯ ((y .fst ∈ (prodL κ) .fst) .fst)
      ((y .fst ∈ (prodL κ) .fst) .snd) (intoR y z) b
```

<!--en-->
**Lemma** (`into`{.Agda}) The chosen value `fn z m`{.Agda} lies in `prodL κ`{.Agda}. It satisfies the graph formula (`defines`{.Agda}), so `fo-out`{.Agda} gives a witness, and `intoW`{.Agda} finishes.
<!--zh-->
**引理** (`into`{.Agda}) 选出的值 `fn z m`{.Agda} 落在 `prodL κ`{.Agda} 中。它满足图的公式 (`defines`{.Agda})，所以 `fo-out`{.Agda} 给出一个见证，再由 `intoW`{.Agda} 完成。
<!--ja-->
**補題** (`into`{.Agda}) 選ばれた値 `fn z m`{.Agda} は `prodL κ`{.Agda} に入る。それはグラフの論理式を満たすので (`defines`{.Agda})、`fo-out`{.Agda} が証人を与え、`intoW`{.Agda} が仕上げる。
<!--/-->

```agda
  into : (z : S) (m : Mem z) → (fn z m) .fst ∈ᵗ (prodL κ) .fst
  into z m = rec♯ (((fn z m) .fst ∈ (prodL κ) .fst) .fst) (((fn z m) .fst ∈ (prodL κ) .fst) .snd)
    (intoW (fn z m) z) (fo-out (fn z m) z (defines z m))
```

<!--en-->
**Construction** (`Dmap`{.Agda}) The union, the product, the function with its range statement, the formula, and its two properties `defines`{.Agda} and `only`{.Agda} form a definable map `DefinableMap`{.Agda} from `D`{.Agda} to `prodL κ`{.Agda}. The graph of a definable map is collected as a set of `L`, so the tagged function becomes a coded injection once it is injective.
<!--zh-->
**构造** (`Dmap`{.Agda}) 并、乘积、函数及其值域陈述、公式，以及它的两条性质 `defines`{.Agda} 与 `only`{.Agda}，构成从 `D`{.Agda} 到 `prodL κ`{.Agda} 的可定义映射 `DefinableMap`{.Agda}。可定义映射的图被收集为 `L` 的集合，所以带标签的函数一旦是单射，就成为编码单射。
<!--ja-->
**構成** (`Dmap`{.Agda}) 和集合、積、値域の主張を伴う関数、論理式、およびその二つの性質 `defines`{.Agda} と `only`{.Agda} は、`D`{.Agda} から `prodL κ`{.Agda} への定義可能な写像 `DefinableMap`{.Agda} をなす。定義可能な写像のグラフは `L` の集合として集められるので、タグ付きの関数は単射でありさえすれば符号化された単射になる。
<!--/-->

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = D ; cod = prodL κ ; fn = fn ; into = into
    ; graph = fo ; defines = defines ; only = only }
```

<!--en-->
### Injectivity

Suppose two arguments have the same tagged value. The value determines its tag, and the tags 0 and 1 are different numerals, so the two arguments come from the same side. On one side, injectivity of the corresponding code gives the equality of arguments.

**Construction** (`injLL`{.Agda} `injRR`{.Agda}) Two witnesses on the same side with equal values have equal arguments.

- `injLL`{.Agda} By `pr-inj`{.Agda}, equal ordered pairs have equal second components, so the two values `v`{.Agda} and `v'`{.Agda} agree. Then `ij₁`{.Agda} gives equality of the arguments.
- `injRR`{.Agda} is the same with `ij₂`{.Agda}.
<!--zh-->
### 单射性

设两个自变量有相同的带标签的值。值决定它的标签，而标签 0 与 1 是不同的数码，所以两个自变量来自同一侧。在同一侧，对应的码的单射性给出自变量相等。

**构造** (`injLL`{.Agda} `injRR`{.Agda}) 同侧的两个见证若值相等，则自变量相等。

- `injLL`{.Agda} 由 `pr-inj`{.Agda}，相等的有序对有相等的第二分量，所以两个值 `v`{.Agda} 与 `v'`{.Agda} 一致。再由 `ij₁`{.Agda} 得到自变量相等。
- `injRR`{.Agda} 同理，用 `ij₂`{.Agda}。
<!--ja-->
### 単射性

二つの引数が同じタグ付きの値をもつとする。値はそのタグを定め、タグ 0 と 1 は異なる数項なので、二つの引数は同じ側から来る。同じ側では、対応する符号の単射性が引数の等しさを与える。

**構成** (`injLL`{.Agda} `injRR`{.Agda}) 同じ側の二つの証人の値が等しければ、引数も等しい。

- `injLL`{.Agda} `pr-inj`{.Agda} により、等しい順序対は第二成分も等しいので、二つの値 `v`{.Agda} と `v'`{.Agda} は一致する。そこで `ij₁`{.Agda} が引数の等しさを与える。
- `injRR`{.Agda} は `ij₂`{.Agda} を使って同様である。
<!--/-->

```agda
  private
    injLL : (y y' z z' : S) → y .fst ≡ y' .fst → LeftW y z → LeftW y' z' → z .fst ≡ z' .fst
    injLL y y' z z' q (v , hg , e) (v' , hg' , e') =
      ij₁ v z z' hg (subst (λ w → pr (z' .fst) w ∈ᵗ E₁ .fst) (sym (p .snd)) hg')
```

<!--en-->
The equation `p`{.Agda} pairs the equality of the tags with the equality of the values; its second part is the one used.
<!--zh-->
等式 `p`{.Agda} 把标签相等与值相等配成一对，用到的是它的第二部分。
<!--ja-->
等式 `p`{.Agda} はタグの等しさと値の等しさを対にしたものであり、使うのはその第二の部分である。
<!--/-->

```agda
      where
      p : (# 0 ≡ # 0) × (v .fst ≡ v' .fst)
      p = pr-inj (sym e ∙ q ∙ e')
```

<!--en-->
The right-hand lemma is the mirror image, using `ij₂`{.Agda}.
<!--zh-->
右侧的引理是镜像，用 `ij₂`{.Agda}。
<!--ja-->
右側の補題は鏡像であり、`ij₂`{.Agda} を使う。
<!--/-->

```agda
    injRR : (y y' z z' : S) → y .fst ≡ y' .fst → RightW y z → RightW y' z' → z .fst ≡ z' .fst
    injRR y y' z z' q (v , hg , e) (v' , hg' , e') =
      ij₂ v z z' hg (subst (λ w → pr (z' .fst) w ∈ᵗ E₂ .fst) (sym (p .snd)) hg')
```

<!--en-->
Here `p`{.Agda} plays the same role for the tag 1.
<!--zh-->
这里 `p`{.Agda} 对标签 1 起同样的作用。
<!--ja-->
ここで `p`{.Agda} は、タグ 1 について同じ役割を果たす。
<!--/-->

```agda
      where
      p : (# 1 ≡ # 1) × (v .fst ≡ v' .fst)
      p = pr-inj (sym e ∙ q ∙ e')
```

<!--en-->
**Construction** (`injLR`{.Agda} `injRL`{.Agda}) A left witness and a right witness cannot have equal values, because their tags would be equal.

- `injLR`{.Agda} By `pr-inj`{.Agda} and `#-inj`{.Agda}, equal values would make the tags 0 and 1 equal, which `znots`{.Agda} refutes, so the goal follows by `⊥₀-rec`{.Agda}.
- `injRL`{.Agda} is the same with `snotz`{.Agda}.
<!--zh-->
**构造** (`injLR`{.Agda} `injRL`{.Agda}) 左见证与右见证不可能有相等的值，因为它们的标签会相等。

- `injLR`{.Agda} 由 `pr-inj`{.Agda} 与 `#-inj`{.Agda}，值相等会推出 0 等于 1，而 `znots`{.Agda} 否证了它，所以目标由 `⊥₀-rec`{.Agda} 得到。
- `injRL`{.Agda} 同理，用 `snotz`{.Agda}。
<!--ja-->
**構成** (`injLR`{.Agda} `injRL`{.Agda}) 左の証人と右の証人は、値が等しくなることがない。タグが等しくなってしまうからである。

- `injLR`{.Agda} `pr-inj`{.Agda} と `#-inj`{.Agda} により、値が等しければ 0 と 1 が等しくなるが、`znots`{.Agda} がそれを否定するので、目標は `⊥₀-rec`{.Agda} で得られる。
- `injRL`{.Agda} は `snotz`{.Agda} を使って同様である。
<!--/-->

```agda
    injLR : (y y' z z' : S) → y .fst ≡ y' .fst → LeftW y z → RightW y' z' → z .fst ≡ z' .fst
    injLR y y' z z' q (v , hg , e) (v' , hg' , e') =
      ⊥₀-rec (znots (#-inj 0 1 (pr-inj (sym e ∙ q ∙ e') .fst)))
```

<!--en-->
The mixed case with the right witness first uses `snotz`{.Agda} in place of `znots`{.Agda}.
<!--zh-->
右见证在前的混合情形用 `snotz`{.Agda} 代替 `znots`{.Agda}。
<!--ja-->
右の証人が先に来る混合した場合は、`znots`{.Agda} の代わりに `snotz`{.Agda} を使う。
<!--/-->

```agda
    injRL : (y y' z z' : S) → y .fst ≡ y' .fst → RightW y z → LeftW y' z' → z .fst ≡ z' .fst
    injRL y y' z z' q (v , hg , e) (v' , hg' , e') =
      ⊥₀-rec (snotz (#-inj 1 0 (pr-inj (sym e ∙ q ∙ e') .fst)))
```

<!--en-->
**Lemma** (`injW`{.Agda}) Two full witnesses with equal values have equal arguments. The four combinations of sides are covered by the four lemmas above. The witnesses are sheaf existentials and the goal `z .fst ≡ z' .fst`{.Agda} is a null proposition (`nullPath`{.Agda}), so each clause opens both witnesses with `rec♯`{.Agda}. Two left witnesses use `injLL`{.Agda}.
<!--zh-->
**引理** (`injW`{.Agda}) 两个完整的见证若值相等，则自变量相等。四种两侧组合由上面的四个引理覆盖。见证是层化存在量化，而目标 `z .fst ≡ z' .fst`{.Agda} 是零化命题 (`nullPath`{.Agda})，所以每条子句都用 `rec♯`{.Agda} 打开两个见证。两个左见证用 `injLL`{.Agda}。
<!--ja-->
**補題** (`injW`{.Agda}) 値が等しい二つの完全な証人は、引数も等しい。側の四つの組合せは上の四つの補題で尽くされる。証人は層化存在量化であり、目標 `z .fst ≡ z' .fst`{.Agda} は零化命題 (`nullPath`{.Agda}) なので、各節は `rec♯`{.Agda} で二つの証人を開く。二つの左の証人には `injLL`{.Agda} を使う。
<!--/-->

```agda
    injW : (y y' z z' : S) → y .fst ≡ y' .fst → Wit y z → Wit y' z' → z .fst ≡ z' .fst
    injW y y' z z' q (inl (_ , a)) (inl (_ , a')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injLL y y' z z' q s) a') a
```

<!--en-->
A left witness against a right witness uses `injLR`{.Agda}.
<!--zh-->
左见证对右见证，用 `injLR`{.Agda}。
<!--ja-->
左の証人と右の証人の組には `injLR`{.Agda} を使う。
<!--/-->

```agda
    injW y y' z z' q (inl (_ , a)) (inr (_ , b')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injLR y y' z z' q s) b') a
```

<!--en-->
A right witness against a left witness uses `injRL`{.Agda}.
<!--zh-->
右见证对左见证，用 `injRL`{.Agda}。
<!--ja-->
右の証人と左の証人の組には `injRL`{.Agda} を使う。
<!--/-->

```agda
    injW y y' z z' q (inr (_ , b)) (inl (_ , a')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injRL y y' z z' q s) a') b
```

<!--en-->
Two right witnesses use `injRR`{.Agda}.
<!--zh-->
两个右见证用 `injRR`{.Agda}。
<!--ja-->
二つの右の証人には `injRR`{.Agda} を使う。
<!--/-->

```agda
    injW y y' z z' q (inr (_ , b)) (inr (_ , b')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injRR y y' z z' q s) b') b
```

<!--en-->
**Lemma** (`inj`{.Agda}) The tagged function is injective: if `fn z m`{.Agda} and `fn z' m'`{.Agda} have the same underlying set, then so do `z`{.Agda} and `z'`{.Agda}.
<!--zh-->
**引理** (`inj`{.Agda}) 带标签的函数是单射：若 `fn z m`{.Agda} 与 `fn z' m'`{.Agda} 有相同的底层集合，则 `z`{.Agda} 与 `z'`{.Agda} 也有相同的底层集合。
<!--ja-->
**補題** (`inj`{.Agda}) タグ付きの関数は単射である。`fn z m`{.Agda} と `fn z' m'`{.Agda} の基礎となる集合が等しければ、`z`{.Agda} と `z'`{.Agda} の基礎となる集合も等しい。
<!--/-->

```agda
  inj : (z : S) (m : Mem z) (z' : S) (m' : Mem z')
      → (fn z m) .fst ≡ (fn z' m') .fst → z .fst ≡ z' .fst
```

<!--en-->
**Proof** Both values satisfy the graph formula (`defines`{.Agda}), so `fo-out`{.Agda} gives witnesses for them, and `injW`{.Agda} concludes under the two `rec♯`{.Agda}.
<!--zh-->
**证明** 两个值都满足图的公式 (`defines`{.Agda})，所以 `fo-out`{.Agda} 给出它们的见证，在两层 `rec♯`{.Agda} 之下由 `injW`{.Agda} 完成。
<!--ja-->
**証明** 二つの値はどちらもグラフの論理式を満たすので (`defines`{.Agda})、`fo-out`{.Agda} がそれらの証人を与え、二重の `rec♯`{.Agda} の下で `injW`{.Agda} が仕上げる。
<!--/-->

```agda
  inj z m z' m' q = rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
    (λ w → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
      (injW (fn z m) (fn z' m') z z' q w) (fo-out (fn z' m') z' (defines z' m')))
    (fo-out (fn z m) z (defines z m))
```

<!--en-->
**Construction** (`injL`{.Agda}) The definable map `Dmap`{.Agda} and its injectivity `inj`{.Agda} give the coded injection of `D`{.Agda} into `prodL κ`{.Agda}, by `Inj.injL`{.Agda}. Its graph is collected by replacement as a set of `L`.
<!--zh-->
**构造** (`injL`{.Agda}) 可定义映射 `Dmap`{.Agda} 及其单射性 `inj`{.Agda}，经 `Inj.injL`{.Agda} 给出 `D`{.Agda} 到 `prodL κ`{.Agda} 的编码单射。它的图由替换公理收集为 `L` 的集合。
<!--ja-->
**構成** (`injL`{.Agda}) 定義可能な写像 `Dmap`{.Agda} とその単射性 `inj`{.Agda} から、`Inj.injL`{.Agda} によって `D`{.Agda} から `prodL κ`{.Agda} への符号化された単射が得られる。そのグラフは置換によって `L` の集合として集められる。
<!--/-->

```agda
  injL : InjL D (prodL κ)
  injL = Inj.injL Dmap inj
```

</div>
</details>

<!--en-->
**Lemma** (`tag-union`{.Agda}) If `κ`{.Agda} contains the tags 0 and 1, and `D₁`{.Agda} and `D₂`{.Agda} inject into `κ`{.Agda}, then the union of the two sets injects into `prodL κ`{.Agda}.
<!--zh-->
**引理** (`tag-union`{.Agda}) 若 `κ`{.Agda} 含有标签 0 与 1，且 `D₁`{.Agda} 与 `D₂`{.Agda} 都单射到 `κ`{.Agda}，则这两个集合的并单射到 `prodL κ`{.Agda}。
<!--ja-->
**補題** (`tag-union`{.Agda}) `κ`{.Agda} がタグ 0 と 1 を含み、`D₁`{.Agda} と `D₂`{.Agda} がともに `κ`{.Agda} へ単射するなら、二つの集合の和集合は `prodL κ`{.Agda} へ単射する。
<!--/-->

```agda
tag-union : (κ : S) → # 0 ∈ᵗ κ .fst → # 1 ∈ᵗ κ .fst
          → (D₁ D₂ : S) → InjL D₁ κ → InjL D₂ κ
          → InjL (unionʟ (pairʟ D₁ D₂)) (prodL κ)
```

<!--en-->
**Proof** The hypotheses `u`{.Agda} and `v`{.Agda} are sheaf existentials of codes, and the conclusion `InjL`{.Agda} is again a sheaf existential, a null proposition. So `rec♯`{.Agda} opens `u`{.Agda}, giving a code `c₁`{.Agda} with graph `E₁`{.Agda}.
<!--zh-->
**证明** 假设 `u`{.Agda} 与 `v`{.Agda} 是码的层化存在量化，结论 `InjL`{.Agda} 也是层化存在量化，即零化命题。所以 `rec♯`{.Agda} 打开 `u`{.Agda}，得到图为 `E₁`{.Agda} 的码 `c₁`{.Agda}。
<!--ja-->
**証明** 仮定 `u`{.Agda} と `v`{.Agda} は符号の層化存在量化であり、結論 `InjL`{.Agda} もまた層化存在量化、すなわち零化命題である。そこで `rec♯`{.Agda} が `u`{.Agda} を開き、グラフ `E₁`{.Agda} をもつ符号 `c₁`{.Agda} を与える。
<!--/-->

```agda
tag-union κ h0 h1 D₁ D₂ u v =
  rec♯ ∥ Σ[ F ∶ S ] InjCode F (unionʟ (pairʟ D₁ D₂)) (prodL κ) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ { (E₁ , c₁) →
```

<!--en-->
A second `rec♯`{.Agda} opens `v`{.Agda}, giving `c₂`{.Agda} with graph `E₂`{.Agda}, and `TagUnion.injL`{.Agda} applies to the two codes.
<!--zh-->
第二个 `rec♯`{.Agda} 打开 `v`{.Agda}，得到图为 `E₂`{.Agda} 的 `c₂`{.Agda}，再把 `TagUnion.injL`{.Agda} 用于这两个码。
<!--ja-->
二つ目の `rec♯`{.Agda} が `v`{.Agda} を開いてグラフ `E₂`{.Agda} をもつ `c₂`{.Agda} を与え、`TagUnion.injL`{.Agda} が二つの符号に適用される。
<!--/-->

```agda
      rec♯ ∥ Σ[ F ∶ S ] InjCode F (unionʟ (pairʟ D₁ D₂)) (prodL κ) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
        (λ { (E₂ , c₂) → TagUnion.injL κ h0 h1 D₁ D₂ E₁ E₂ c₁ c₂ }) v })
    u
```

<!--en-->
## Choosing a least code

Suppose every element `z`{.Agda} of a set `D`{.Agda} has a code, an element `p`{.Agda} of a set `P`{.Agda} related to `z`{.Agda} by a graph `G`{.Agda}, and suppose that a code determines the element it codes. Choosing a code for each `z`{.Agda} then injects `D`{.Agda} into `P`{.Agda}, since two elements with the same chosen code are equal. The existence of codes is only a sheaf existential, so the choice needs the canonical well-ordering of a stage that contains the codes: the least code is taken. The module `LeastPre`{.Agda} packages this argument.

Its data are an ordinal `γ`{.Agda}, the graph `G`{.Agda}, the set `D`{.Agda} of elements to be coded and the set `P`{.Agda} of codes. The hypothesis `inP`{.Agda} says that values of the graph lie in `P`{.Agda}, `P⊆L`{.Agda} that the codes lie in the stage `Lset γ`{.Agda}, and `have`{.Agda} that every element of `D`{.Agda} has a code, as a sheaf existential.
<!--zh-->
## 选取最小的码

设集合 `D`{.Agda} 的每个元素 `z`{.Agda} 都有一个码，即集合 `P`{.Agda} 中通过图 `G`{.Agda} 与 `z`{.Agda} 相联系的元素 `p`{.Agda}，并设码决定它所编码的元素。给每个 `z`{.Agda} 选一个码，就得到 `D`{.Agda} 到 `P`{.Agda} 的单射，因为选出相同码的两个元素是相等的。码的存在只是层化存在量化，所以选取需要借助含有这些码的层的典范良序：取最小的码。模块 `LeastPre`{.Agda} 把这个论证打包。

它的数据是序数 `γ`{.Agda}、图 `G`{.Agda}、待编码元素的集合 `D`{.Agda}，以及码的集合 `P`{.Agda}。假设 `inP`{.Agda} 说图的值都在 `P`{.Agda} 中，`P⊆L`{.Agda} 说码都在层 `Lset γ`{.Agda} 中，`have`{.Agda} 说 `D`{.Agda} 的每个元素都有码，以层化存在量化的形式。
<!--ja-->
## 最小の符号を選ぶ

集合 `D`{.Agda} の各要素 `z`{.Agda} が符号をもつとする。符号とは、集合 `P`{.Agda} の要素 `p`{.Agda} で、グラフ `G`{.Agda} によって `z`{.Agda} に結ばれるものである。さらに、符号はそれが符号化する要素を定めるとする。各 `z`{.Agda} に符号を一つ選ぶと、`D`{.Agda} から `P`{.Agda} への単射が得られる。選んだ符号が同じ二つの要素は等しいからである。符号の存在は層化存在量化にすぎないので、選択には符号を含む段階の正準整列順序が要る。最小の符号を取るのである。モジュール `LeastPre`{.Agda} がこの議論をまとめる。

そのデータは、順序数 `γ`{.Agda}、グラフ `G`{.Agda}、符号化される要素の集合 `D`{.Agda}、符号の集合 `P`{.Agda} である。仮定 `inP`{.Agda} はグラフの値が `P`{.Agda} に入ることを、`P⊆L`{.Agda} は符号が段階 `Lset γ`{.Agda} に入ることを、`have`{.Agda} は `D`{.Agda} のすべての要素が層化存在量化として符号をもつことを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastPre (γ : V♯) (oγ : IsOrd γ) (G D P : S)
  (inP : (p z : S) → Holds G p z → p .fst ∈ᵗ P .fst)
  (P⊆L : (p : S) → p .fst ∈ᵗ P .fst → p .fst ∈ᵗ Lset γ)
  (have : (z : S) → z .fst ∈ᵗ D .fst → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Mem`{.Agda}) The type `Mem z`{.Agda} consists of the proofs that `z`{.Agda} belongs to `D`{.Agda}.
<!--zh-->
**定义** (`Mem`{.Agda}) 类型 `Mem z`{.Agda} 由 `z`{.Agda} 属于 `D`{.Agda} 的证明组成。
<!--ja-->
**定義** (`Mem`{.Agda}) 型 `Mem z`{.Agda} は、`z`{.Agda} が `D`{.Agda} に属することの証明からなる。
<!--/-->

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem z = z .fst ∈ᵗ D .fst
```

<!--en-->
The selection of a least witness, `Least`{.Agda}, is stated for a formula with the candidate first and the input second. For a code `p`{.Agda} of `z`{.Agda}, the formula `graphFo`{.Agda} is the application atom of `G`{.Agda}: it says that `Holds G p z`{.Agda}.
<!--zh-->
最小见证的选取 `Least`{.Agda} 针对的是候选者在前、输入在后的公式。对 `z`{.Agda} 的码 `p`{.Agda}，公式 `graphFo`{.Agda} 就是 `G`{.Agda} 的作用原子，它说 `Holds G p z`{.Agda}。
<!--ja-->
最小の証人の選択 `Least`{.Agda} は、候補を先、入力を後にした論理式について述べられる。`z`{.Agda} の符号 `p`{.Agda} について、論理式 `graphFo`{.Agda} は `G`{.Agda} の適用原子であり、`Holds G p z`{.Agda} を述べる。
<!--/-->

```agda
  private
    graphFo : Formula S 2
    graphFo = appC G i0 i1
```

<!--en-->
**Lemma** (`have-γ`{.Agda}) Every element of `D`{.Agda} has a code in the stage `Lset γ`{.Agda} that satisfies `graphFo`{.Agda}, as a sheaf existential. This is the form of `have`{.Agda} that `Least`{.Agda} consumes.
<!--zh-->
**引理** (`have-γ`{.Agda}) `D`{.Agda} 的每个元素在层 `Lset γ`{.Agda} 中都有满足 `graphFo`{.Agda} 的码，以层化存在量化的形式。这就是 `Least`{.Agda} 所用的 `have`{.Agda} 的形式。
<!--ja-->
**補題** (`have-γ`{.Agda}) `D`{.Agda} の各要素は、層化存在量化として、段階 `Lset γ`{.Agda} に `graphFo`{.Agda} を満たす符号をもつ。これは `Least`{.Agda} が使う `have`{.Agda} の形である。
<!--/-->

```agda
    have-γ : (z : S) → Mem z
           → ∥ Σ[ p ∶ S ] ((p .fst ∈ᵗ Lset γ) × ⟨ (p ∷ z ∷ []) ⊨ graphFo ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
**Proof** `map♯`{.Agda} acts on the codes given by `have`{.Agda}. The hypotheses `inP`{.Agda} and `P⊆L`{.Agda} place each code in the stage, and the adequacy lemma `appC-adequate`{.Agda} turns `Holds G p z`{.Agda} into the satisfaction of `graphFo`{.Agda}.
<!--zh-->
**证明** `map♯`{.Agda} 作用于 `have`{.Agda} 给出的码。假设 `inP`{.Agda} 与 `P⊆L`{.Agda} 把每个码放进这一层，充分性引理 `appC-adequate`{.Agda} 把 `Holds G p z`{.Agda} 变成 `graphFo`{.Agda} 的满足关系。
<!--ja-->
**証明** `map♯`{.Agda} が `have`{.Agda} の与える符号に作用する。仮定 `inP`{.Agda} と `P⊆L`{.Agda} が各符号を段階に入れ、妥当性の補題 `appC-adequate`{.Agda} が `Holds G p z`{.Agda} を `graphFo`{.Agda} の充足に変える。
<!--/-->

```agda
    have-γ z m = map♯
      (λ { (p , h) → p , P⊆L p (inP p z h)
                       , subst ⟨_⟩♯ (sym (appC-adequate G i0 i1 (p ∷ z ∷ []))) h })
      (have z m)
```

<!--en-->
The module `Least`{.Agda} selects, for each element of `D`{.Agda}, the least such code in the canonical well-ordering of the stage. We keep its selection `fn`{.Agda} with the property `fn-holds`{.Agda}, the definable map `Dmap`{.Agda}, and the table `T`{.Agda} of selected pairs with its two readings `T-in`{.Agda} and `T-out`{.Agda}.
<!--zh-->
模块 `Least`{.Agda} 为 `D`{.Agda} 的每个元素，在这一层的典范良序中选出最小的这样的码。我们保留它的选取 `fn`{.Agda} 及性质 `fn-holds`{.Agda}、可定义映射 `Dmap`{.Agda}，以及由选出的有序对所成的表 `T`{.Agda} 和它的两种读法 `T-in`{.Agda} 与 `T-out`{.Agda}。
<!--ja-->
モジュール `Least`{.Agda} は、`D`{.Agda} の各要素に、段階の正準整列順序で最小のそのような符号を選ぶ。その選択 `fn`{.Agda} と性質 `fn-holds`{.Agda}、定義可能な写像 `Dmap`{.Agda}、選ばれた対の表 `T`{.Agda} とその二つの読み `T-in`{.Agda}、`T-out`{.Agda} を残す。
<!--/-->

```agda
    module Ls = Least γ oγ D graphFo have-γ using ( fn; fn-holds; Dmap; T; T-in; T-out )
```

<!--en-->
**Construction** (`fn`{.Agda} `fn-holds`{.Agda})

- `fn`{.Agda} The element `fn z m`{.Agda} is the least code of `z`{.Agda}.
- `fn-holds`{.Agda} The statement `fn-holds z m`{.Agda} says that this code is related to `z`{.Agda} by the graph, `Holds G (fn z m) z`{.Agda}. The adequacy lemma converts the satisfaction of `graphFo`{.Agda} given by `Least`{.Agda}.
<!--zh-->
**构造** (`fn`{.Agda} `fn-holds`{.Agda})

- `fn`{.Agda} 元素 `fn z m`{.Agda} 是 `z`{.Agda} 的最小码。
- `fn-holds`{.Agda} 命题 `fn-holds z m`{.Agda} 说这个码通过图与 `z`{.Agda} 相联系，即 `Holds G (fn z m) z`{.Agda}。这里用充分性引理转换 `Least`{.Agda} 给出的 `graphFo`{.Agda} 的满足关系。
<!--ja-->
**構成** (`fn`{.Agda} `fn-holds`{.Agda})

- `fn`{.Agda} 要素 `fn z m`{.Agda} は `z`{.Agda} の最小の符号である。
- `fn-holds`{.Agda} 主張 `fn-holds z m`{.Agda} は、この符号がグラフで `z`{.Agda} に結ばれること、すなわち `Holds G (fn z m) z`{.Agda} を述べる。`Least`{.Agda} が与える `graphFo`{.Agda} の充足を、妥当性の補題で変換する。
<!--/-->

```agda
  fn : (z : S) → Mem z → S
  fn = Ls.fn

  fn-holds : (z : S) (m : Mem z) → Holds G (fn z m) z
  fn-holds z m = subst ⟨_⟩♯ (appC-adequate G i0 i1 (fn z m ∷ z ∷ [])) (Ls.fn-holds z m)
```

<!--en-->
**Construction** (`Dmap`{.Agda} `T`{.Agda})

- `Dmap`{.Agda} The selection is a definable map, and `inP`{.Agda} lets us take `P`{.Agda} as its codomain.
- `T`{.Agda} The set `T`{.Agda} is the graph of this map as a set of `L`, the table of pairs of an element of `D`{.Agda} and its chosen code.
<!--zh-->
**构造** (`Dmap`{.Agda} `T`{.Agda})

- `Dmap`{.Agda} 这个选取是可定义映射，而 `inP`{.Agda} 允许我们取 `P`{.Agda} 为它的陪域。
- `T`{.Agda} 集合 `T`{.Agda} 是这个映射的图，作为 `L` 的集合，即 `D`{.Agda} 的元素与其选出的码所成有序对的表。
<!--ja-->
**構成** (`Dmap`{.Agda} `T`{.Agda})

- `Dmap`{.Agda} この選択は定義可能な写像であり、`inP`{.Agda} により `P`{.Agda} を余域にとれる。
- `T`{.Agda} 集合 `T`{.Agda} はこの写像のグラフを `L` の集合としたもの、すなわち `D`{.Agda} の要素と選ばれた符号の順序対の表である。
<!--/-->

```agda
  Dmap : DefinableMap
  Dmap = record Ls.Dmap { cod = P ; into = λ z m → inP (fn z m) z (fn-holds z m) }

  T : S
  T = Ls.T
```

<!--en-->
**Construction** (`T-in`{.Agda} `T-out`{.Agda}) The table contains exactly the pairs of an element and its chosen code.

- `T-in`{.Agda} The pair of `z`{.Agda} and `fn z m`{.Agda} belongs to `T`{.Agda}.
- `T-out`{.Agda} If a pair of `z`{.Agda} and `e`{.Agda} belongs to `T`{.Agda}, then `z`{.Agda} belongs to `D`{.Agda} and `e`{.Agda} is the chosen code.
<!--zh-->
**构造** (`T-in`{.Agda} `T-out`{.Agda}) 表恰好含有元素与其选出的码所成的有序对。

- `T-in`{.Agda} 说 `z`{.Agda} 与 `fn z m`{.Agda} 所成的有序对属于 `T`{.Agda}。
- `T-out`{.Agda} 说若 `z`{.Agda} 与 `e`{.Agda} 所成的有序对属于 `T`{.Agda}，则 `z`{.Agda} 属于 `D`{.Agda}，且 `e`{.Agda} 是选出的码。
<!--ja-->
**構成** (`T-in`{.Agda} `T-out`{.Agda}) 表は、要素と選ばれた符号の順序対をちょうど含む。

- `T-in`{.Agda} は、`z`{.Agda} と `fn z m`{.Agda} の順序対が `T`{.Agda} に属することを述べる。
- `T-out`{.Agda} は、`z`{.Agda} と `e`{.Agda} の順序対が `T`{.Agda} に属するなら、`z`{.Agda} は `D`{.Agda} に属し、`e`{.Agda} は選ばれた符号であることを述べる。
<!--/-->

```agda
  T-in : (z : S) (m : Mem z) → pr (z .fst) ((fn z m) .fst) ∈ᵗ T .fst
  T-in = Ls.T-in

  T-out : (z e : S) → pr (z .fst) (e .fst) ∈ᵗ T .fst
        → Σ[ m ∶ Mem z ] (e .fst ≡ (fn z m) .fst)
  T-out = Ls.T-out
```

<!--en-->
### The injection

When a code determines the element it codes, that is, when `G`{.Agda} is functional in the reverse direction, the selection is injective. The module `Functional`{.Agda} adds this hypothesis `funct`{.Agda} and produces the injection.
<!--zh-->
### 单射

当码决定它所编码的元素，即 `G`{.Agda} 在反方向上是函数性的时，这个选取是单射。模块 `Functional`{.Agda} 加入这条假设 `funct`{.Agda}，并给出单射。
<!--ja-->
### 単射

符号がそれが符号化する要素を定めるとき、すなわち `G`{.Agda} が逆向きに関数的であるとき、この選択は単射である。モジュール `Functional`{.Agda} はこの仮定 `funct`{.Agda} を加え、単射を与える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Functional
    (funct : (p z z' : S) → Holds G p z → Holds G p z' → z .fst ≡ z' .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`inj`{.Agda}) If the chosen codes of `z`{.Agda} and `z'`{.Agda} agree, then `z`{.Agda} and `z'`{.Agda} are equal.

**Proof** The code `fn z m`{.Agda} is related by the graph to `z`{.Agda}. Rewriting along the equality of the chosen codes turns the relation of `fn z' m'`{.Agda} to `z'`{.Agda} into a relation of `fn z m`{.Agda} to `z'`{.Agda}, and `funct`{.Agda} identifies the two elements.
<!--zh-->
**引理** (`inj`{.Agda}) 若 `z`{.Agda} 与 `z'`{.Agda} 选出的码一致，则 `z`{.Agda} 与 `z'`{.Agda} 相等。

**证明** 码 `fn z m`{.Agda} 通过图与 `z`{.Agda} 相联系。沿选出的码的等式改写，就把 `fn z' m'`{.Agda} 与 `z'`{.Agda} 的关系变成 `fn z m`{.Agda} 与 `z'`{.Agda} 的关系，再由 `funct`{.Agda} 认同两个元素。
<!--ja-->
**補題** (`inj`{.Agda}) `z`{.Agda} と `z'`{.Agda} について選ばれた符号が一致するなら、`z`{.Agda} と `z'`{.Agda} は等しい。

**証明** 符号 `fn z m`{.Agda} はグラフで `z`{.Agda} に結ばれている。選ばれた符号の等式に沿って書き換えると、`fn z' m'`{.Agda} と `z'`{.Agda} の関係が `fn z m`{.Agda} と `z'`{.Agda} の関係になり、`funct`{.Agda} が二つの要素を同一視する。
<!--/-->

```agda
    inj : (z : S) (m : Mem z) (z' : S) (m' : Mem z')
        → (fn z m) .fst ≡ (fn z' m') .fst → z .fst ≡ z' .fst
    inj z m z' m' q = funct (fn z m) z z' (fn-holds z m)
      (subst (λ w → pr w (z' .fst) ∈ᵗ G .fst) (sym q) (fn-holds z' m'))
```

<!--en-->
**Construction** (`injL`{.Agda}) The definable map `Dmap`{.Agda} with its injectivity `inj`{.Agda} gives, by `Inj.injL`{.Agda}, the coded injection of `D`{.Agda} into `P`{.Agda}.
<!--zh-->
**构造** (`injL`{.Agda}) 可定义映射 `Dmap`{.Agda} 连同它的单射性 `inj`{.Agda}，经 `Inj.injL`{.Agda} 给出 `D`{.Agda} 到 `P`{.Agda} 的编码单射。
<!--ja-->
**構成** (`injL`{.Agda}) 定義可能な写像 `Dmap`{.Agda} とその単射性 `inj`{.Agda} から、`Inj.injL`{.Agda} によって `D`{.Agda} から `P`{.Agda} への符号化された単射が得られる。
<!--/-->

```agda
    injL : InjL D P
    injL = Inj.injL Dmap inj
```

</div>
</details>

</div>
</details>

<!--en-->
## Two small tools

Two small facts are needed. A one-element set injects into any set that contains the tag 0, and being a code of an injection is a null proposition, so that codes can be extracted from sheaf existentials into it.

The module `Point`{.Agda} treats the first. For an element `a`{.Agda} it forms the singleton of `a`{.Agda} and sends its only member to the tag 0 of `κ`{.Agda}.
<!--zh-->
## 两个小工具

需要两个小事实。单元素集单射到任何含有标签 0 的集合；以及，作为单射的码这一性质是零化命题，所以可以把码从层化存在量化提取到其中。

模块 `Point`{.Agda} 处理第一个。对元素 `a`{.Agda}，它构成 `a`{.Agda} 的单元素集，并把其唯一的元素送到 `κ`{.Agda} 的标签 0。
<!--ja-->
## 二つの小さな道具

二つの小さな事実が要る。一元集合は、タグ 0 を含むどの集合へも単射する。また、単射の符号であるという性質は零化命題なので、符号を層化存在量化からその中へ取り出せる。

モジュール `Point`{.Agda} は第一のものを扱う。要素 `a`{.Agda} について、`a`{.Agda} の一元集合を作り、その唯一の要素を `κ`{.Agda} のタグ 0 に送る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Point (κ : S) (0∈κ : # 0 ∈ᵗ κ .fst) (a : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Y`{.Agda}) The set `Y`{.Agda} is the singleton `sglʟ a`{.Agda} of the constructible set `a`{.Agda}.
<!--zh-->
**构造** (`Y`{.Agda}) 集合 `Y`{.Agda} 是可构造集合 `a`{.Agda} 的单元素集 `sglʟ a`{.Agda}。
<!--ja-->
**構成** (`Y`{.Agda}) 集合 `Y`{.Agda} は、構成可能集合 `a`{.Agda} の一元集合 `sglʟ a`{.Agda} である。
<!--/-->

```agda
  Y : S
  Y = sglʟ a
```

<!--en-->
**Construction** (`Y-in`{.Agda} `Y-out`{.Agda})

- `Y-in`{.Agda} says that `a`{.Agda} belongs to `Y`{.Agda}, by the introduction rule `sglʟ-in`{.Agda}.
- `Y-out`{.Agda} says that every member of `Y`{.Agda} equals `a`{.Agda}, by the elimination rule `sglʟ-out`{.Agda}.
<!--zh-->
**构造** (`Y-in`{.Agda} `Y-out`{.Agda})

- `Y-in`{.Agda} 说 `a`{.Agda} 属于 `Y`{.Agda}，由引入规则 `sglʟ-in`{.Agda} 得到。
- `Y-out`{.Agda} 说 `Y`{.Agda} 的每个元素都等于 `a`{.Agda}，由消去规则 `sglʟ-out`{.Agda} 得到。
<!--ja-->
**構成** (`Y-in`{.Agda} `Y-out`{.Agda})

- `Y-in`{.Agda} は `a`{.Agda} が `Y`{.Agda} に属することを述べ、導入規則 `sglʟ-in`{.Agda} による。
- `Y-out`{.Agda} は `Y`{.Agda} のどの要素も `a`{.Agda} に等しいことを述べ、除去規則 `sglʟ-out`{.Agda} による。
<!--/-->

```agda
  Y-in : a .fst ∈ᵗ Y .fst
  Y-in = sglʟ-in a (a .fst) refl

  Y-out : (z : S) → z .fst ∈ᵗ Y .fst → z .fst ≡ a .fst
  Y-out z = sglʟ-out a (z .fst)
```

<!--en-->
**Construction** (`fo`{.Agda}) The graph of the constant function is the formula that says that the value is the empty set `∅ʟ`{.Agda}, which is the numeral 0. The input plays no role.
<!--zh-->
**构造** (`fo`{.Agda}) 常值函数的图，由说「值是空集 `∅ʟ`{.Agda}」的公式给出，而空集就是数码 0。输入不起作用。
<!--ja-->
**構成** (`fo`{.Agda}) 定数関数のグラフは、値が空集合 `∅ʟ`{.Agda} であると述べる論理式で与えられる。空集合は数項 0 である。入力は何の役割も果たさない。
<!--/-->

```agda
  fo : Formula S 2
  fo = var i0 ≐ con ∅ʟ
```

<!--en-->
**Construction** (`Dmap`{.Agda}) The map from `Y`{.Agda} to `κ`{.Agda} is constant with value the tag `nn 0`{.Agda}, which belongs to `κ`{.Agda} by `0∈κ`{.Agda}.
<!--zh-->
**构造** (`Dmap`{.Agda}) 从 `Y`{.Agda} 到 `κ`{.Agda} 的映射是常值映射，取值为标签 `nn 0`{.Agda}，它由 `0∈κ`{.Agda} 属于 `κ`{.Agda}。
<!--ja-->
**構成** (`Dmap`{.Agda}) `Y`{.Agda} から `κ`{.Agda} への写像は、値がタグ `nn 0`{.Agda} の定数写像であり、`nn 0`{.Agda} は `0∈κ`{.Agda} により `κ`{.Agda} に属する。
<!--/-->

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = Y ; cod = κ ; fn = λ _ _ → nn 0
```

<!--en-->
The graph formula is `fo`{.Agda}. It holds of the value by computation (`refl`{.Agda}), and any `y`{.Agda} that satisfies it has the empty set as its underlying set, so it equals the tag (`L≡`{.Agda}).
<!--zh-->
图的公式是 `fo`{.Agda}。它对取值成立是出于计算 (`refl`{.Agda})，而满足它的任何 `y`{.Agda} 的底层集合都是空集，所以 `y`{.Agda} 等于这个标签 (`L≡`{.Agda})。
<!--ja-->
グラフの論理式は `fo`{.Agda} である。それが値について成り立つのは計算による (`refl`{.Agda})。それを満たす `y`{.Agda} の基礎となる集合は空集合なので、`y`{.Agda} はこのタグに等しい (`L≡`{.Agda})。
<!--/-->

```agda
    ; into = λ _ _ → 0∈κ
    ; graph = fo
    ; defines = λ z m → refl
    ; only = λ z m y h → L≡ h }
```

<!--en-->
**Lemma** (`inj`{.Agda}) The constant map is injective, because any two members of `Y`{.Agda} equal `a`{.Agda} (`Y-out`{.Agda}).
<!--zh-->
**引理** (`inj`{.Agda}) 常值映射是单射，因为 `Y`{.Agda} 的任意两个元素都等于 `a`{.Agda} (`Y-out`{.Agda})。
<!--ja-->
**補題** (`inj`{.Agda}) 定数写像は単射である。`Y`{.Agda} のどの二つの要素も `a`{.Agda} に等しいからである (`Y-out`{.Agda})。
<!--/-->

```agda
  inj : (z : S) (m : z .fst ∈ᵗ Y .fst) (z' : S) (m' : z' .fst ∈ᵗ Y .fst)
      → (nn 0) .fst ≡ (nn 0) .fst → z .fst ≡ z' .fst
  inj z m z' m' _ = Y-out z m ∙ sym (Y-out z' m')
```

<!--en-->
**Construction** (`injL`{.Agda}) By `Inj.injL`{.Agda}, the singleton `Y`{.Agda} injects into `κ`{.Agda}.
<!--zh-->
**构造** (`injL`{.Agda}) 由 `Inj.injL`{.Agda}，单元素集 `Y`{.Agda} 单射到 `κ`{.Agda}。
<!--ja-->
**構成** (`injL`{.Agda}) `Inj.injL`{.Agda} により、一元集合 `Y`{.Agda} は `κ`{.Agda} へ単射する。
<!--/-->

```agda
  injL : InjL Y κ
  injL = Inj.injL Dmap inj
```

</div>
</details>

<!--en-->
**Lemma** (`nullInjCode`{.Agda}) The second tool concerns the type of codes. Being a code of an injection from `a`{.Agda} to `b`{.Agda} with graph `F`{.Agda} is a proposition (`isPropInjCode`{.Agda}), and it is null: a proposition is null when it follows from every function out of an irrefutable proposition, and this is what allows `rec♯`{.Agda} to eliminate a sheaf existential into `InjCode F a b`{.Agda}.

**Proof** Each of the four conditions of a code is null. The first three are satisfaction judgments, which are truth values of the structure, and the fourth is a membership.
<!--zh-->
**引理** (`nullInjCode`{.Agda}) 第二个工具关于码的类型。以 `F`{.Agda} 为图、作为 `a`{.Agda} 到 `b`{.Agda} 的单射的码，这一性质是命题 (`isPropInjCode`{.Agda})，并且是零化的：命题是零化的，当且仅当它能由任何出自不可反驳命题的函数推出，这正是 `rec♯`{.Agda} 能把层化存在量化消去到 `InjCode F a b`{.Agda} 中的原因。

**证明** 码的四个条件各自都是零化的。前三个是满足关系判断，它们是结构的真值，第四个是成员关系。
<!--ja-->
**補題** (`nullInjCode`{.Agda}) 第二の道具は符号の型に関わる。グラフ `F`{.Agda} をもつ `a`{.Agda} から `b`{.Agda} への単射の符号であるという性質は命題であり (`isPropInjCode`{.Agda})、さらに零化的である。命題が零化的であるとは、反論不能な命題からのどの関数からも導かれることをいい、これにより `rec♯`{.Agda} は層化存在量化を `InjCode F a b`{.Agda} の中へ除去できる。

**証明** 符号の四つの条件はそれぞれ零化的である。最初の三つは充足の判断で、構造の真理値であり、四つ目は帰属である。
<!--/-->

```agda
nullInjCode : (F a b : S) → isNull ℓ (InjCode F a b , isPropInjCode F a b)
nullInjCode F a b P d f =
    ((F ∷ a ∷ []) ⊨ svAt zero) .snd P d (λ p → f p .fst)
  , ((F ∷ a ∷ []) ⊨ domAt zero (suc zero)) .snd P d (λ p → f p .snd .fst)
```

<!--en-->
The third condition, injectivity of the graph, and the fourth, the range bound, are treated the same way.
<!--zh-->
第三个条件，即图的单射性，以及第四个条件，即值域的界，也同样处理。
<!--ja-->
第三の条件であるグラフの単射性と、第四の条件である値域の上界も、同様に扱われる。
<!--/-->

```agda
  , ((F ∷ a ∷ []) ⊨ injAt zero) .snd P d (λ p → f p .snd .snd .fst)
  , (λ x y h → (y .fst ∈ b .fst) .snd P d (λ p → f p .snd .snd .snd x y h))
```

<!--en-->
## Counting the hull

The module `Count`{.Agda} proves the theorem. Its data describe a start `X`{.Agda}, the stage in which its hull is formed, and the cardinal.

- The ordinal `lam`{.Agda} is closed under successor (`succλ`{.Agda}) and contains the empty set (`∅∈λ`{.Agda}). The start `X`{.Agda} is constructible (`X-isL`{.Agda}) and lies in the stage `Lset lam`{.Agda} (`X⊆L`{.Agda}).
- The hypothesis `elem`{.Agda} says that the hull of `X`{.Agda} is an elementary substructure of `Lset lam`{.Agda}, and `sup`{.Agda} that `lam`{.Agda} is a superadequate stage. The imported constructions of the hull consume these two hypotheses, and the count below does not look into them.
- The set `κ`{.Agda} is an infinite cardinal of `L`: an ordinal (`oκ`{.Agda}) that injects into none of its own members (`cκ`{.Agda}) and is not a member of `ω`{.Agda} (`κ∉ω`{.Agda}).
- The hypothesis `base`{.Agda} says that `X`{.Agda} injects into `κ`{.Agda}.

The conclusion is `hull↪κ`{.Agda}, an injection of the hull into `κ`{.Agda}.
<!--zh-->
## 计数壳

模块 `Count`{.Agda} 证明本定理。它的数据描述起始集合 `X`{.Agda}、形成它的壳的层，以及基数。

- 序数 `lam`{.Agda} 对后继封闭 (`succλ`{.Agda})，且含有空集 (`∅∈λ`{.Agda})。起始集合 `X`{.Agda} 是可构造的 (`X-isL`{.Agda})，且属于层 `Lset lam`{.Agda} (`X⊆L`{.Agda})。
- 假设 `elem`{.Agda} 说 `X`{.Agda} 的壳是 `Lset lam`{.Agda} 的初等子结构，`sup`{.Agda} 说 `lam`{.Agda} 是超充分层。壳的这些导入构造用到这两条假设，下面的计数并不深入其内。
- 集合 `κ`{.Agda} 是 `L` 的无穷基数：它是序数 (`oκ`{.Agda})，不单射到自己的任何元素中 (`cκ`{.Agda})，并且不是 `ω`{.Agda} 的元素 (`κ∉ω`{.Agda})。
- 假设 `base`{.Agda} 说 `X`{.Agda} 单射到 `κ`{.Agda}。

结论是 `hull↪κ`{.Agda}，即壳到 `κ`{.Agda} 的单射。
<!--ja-->
## 包を数える

モジュール `Count`{.Agda} がこの定理を証明する。そのデータは、始集合 `X`{.Agda}、その包を作る段階、そして基数を述べる。

- 順序数 `lam`{.Agda} は後者について閉じており (`succλ`{.Agda})、空集合を含む (`∅∈λ`{.Agda})。始集合 `X`{.Agda} は構成可能であり (`X-isL`{.Agda})、段階 `Lset lam`{.Agda} に属する (`X⊆L`{.Agda})。
- 仮定 `elem`{.Agda} は `X`{.Agda} の包が `Lset lam`{.Agda} の初等部分構造であることを、`sup`{.Agda} は `lam`{.Agda} が強化された十分な段階であることを述べる。包の構成を担う輸入された構成がこの二つの仮定を使い、以下の数え上げはその中身には立ち入らない。
- 集合 `κ`{.Agda} は `L` の無限基数である。順序数であり (`oκ`{.Agda})、自分自身のどの要素へも単射せず (`cκ`{.Agda})、`ω`{.Agda} の要素でもない (`κ∉ω`{.Agda})。
- 仮定 `base`{.Agda} は `X`{.Agda} が `κ`{.Agda} へ単射することを述べる。

結論は `hull↪κ`{.Agda}、すなわち包から `κ`{.Agda} への単射である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Count (lam : V♯) (ordλ : IsOrd lam)
  (succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : V♯) (X⊆L : (x : V♯) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩)
  (κ : S) (oκ : IsOrd (κ .fst)) (cκ : IsCardinalL κ) (κ∉ω : κ .fst ∈ᵗ ω → ⊥₀)
  (base : InjL (X , X-isL) κ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### The hull and its steps

The imported construction `Condense′`{.Agda} presents the Skolem hull of `X`{.Agda} in the stage `Lset lam`{.Agda} as a set of `L`. The set `hullL`{.Agda} is the hull, and `hullStep`{.Agda} lists the steps of the iteration whose union is `hullL`{.Agda}.
<!--zh-->
### 壳及其各步

导入的构造 `Condense′`{.Agda} 把 `X`{.Agda} 在层 `Lset lam`{.Agda} 中的 Skolem 壳表示为 `L` 的集合。集合 `hullL`{.Agda} 是壳，`hullStep`{.Agda} 列出迭代的各步，其并为 `hullL`{.Agda}。
<!--ja-->
### 包とその各ステップ

輸入された構成 `Condense′`{.Agda} は、`X`{.Agda} の段階 `Lset lam`{.Agda} における Skolem 包を `L` の集合として表す。集合 `hullL`{.Agda} が包であり、`hullStep`{.Agda} は和集合が `hullL`{.Agda} となる反復の各ステップを列挙する。
<!--/-->

```agda
  module Cn = Condense′ lam ordλ succλ X X⊆L ∅∈λ elem sup X-isL
    using ( hullStep; hullL )
```

<!--en-->
The module `Telescope.Build`{.Agda} describes one closure step. The set `B.Φ Z`{.Agda} consists of `Z`{.Agda}, the empty set, and the least witnesses of formulas with parameters from `Z`{.Agda}: `B.Body`{.Agda} lists these three possibilities for an element, and `B.Φ-out`{.Agda} reads membership in `B.Φ Z`{.Agda} as `B.Body`{.Agda}. The relation `B.LeastWitness Z e s z`{.Agda} says that `z`{.Agda} is the least witness of the formula coded by `s`{.Agda}, with parameters the entries of the finite sequence `e`{.Agda} of elements of `Z`{.Agda}. Three facts about it are used. The lemma `B.leastWitness-data`{.Agda} recovers that `s`{.Agda} lies in the stage `Lω`{.Agda} and `e`{.Agda} is a finite sequence of elements of `Z`{.Agda}. The lemma `B.leastWitness-unique`{.Agda} says that `s`{.Agda} and `e`{.Agda} determine `z`{.Agda}. The lemma `B.witFo-leastWitness`{.Agda} reads the third possibility back as a least witness. The relation is written as the formula `B.leastWitnessFo`{.Agda}, with the readings `B.leastWitness-in`{.Agda} and `B.leastWitness-out`{.Agda}.
<!--zh-->
模块 `Telescope.Build`{.Agda} 描述闭包步骤。集合 `B.Φ Z`{.Agda} 由 `Z`{.Agda}、空集，以及以 `Z`{.Agda} 中元素为参数的公式的最小见证组成：`B.Body`{.Agda} 列出元素的这三种可能，`B.Φ-out`{.Agda} 把属于 `B.Φ Z`{.Agda} 读作 `B.Body`{.Agda}。关系 `B.LeastWitness Z e s z`{.Agda} 说 `z`{.Agda} 是由 `s`{.Agda} 编码的公式的最小见证，参数是 `Z`{.Agda} 的元素所成有限序列 `e`{.Agda} 的各项。关于它用到三条事实。引理 `B.leastWitness-data`{.Agda} 还原出 `s`{.Agda} 属于层 `Lω`{.Agda}，且 `e`{.Agda} 是 `Z`{.Agda} 的元素的有限序列。引理 `B.leastWitness-unique`{.Agda} 说 `s`{.Agda} 与 `e`{.Agda} 决定 `z`{.Agda}。引理 `B.witFo-leastWitness`{.Agda} 把第三种可能读回最小见证。这个关系写成公式 `B.leastWitnessFo`{.Agda}，有读法 `B.leastWitness-in`{.Agda} 与 `B.leastWitness-out`{.Agda}。
<!--ja-->
モジュール `Telescope.Build`{.Agda} は閉包の一ステップを記述する。集合 `B.Φ Z`{.Agda} は、`Z`{.Agda}、空集合、そして `Z`{.Agda} の要素をパラメータとする論理式の最小の証人からなる。`B.Body`{.Agda} は要素についてのこの三つの可能性を並べ、`B.Φ-out`{.Agda} は `B.Φ Z`{.Agda} への帰属を `B.Body`{.Agda} として読む。関係 `B.LeastWitness Z e s z`{.Agda} は、`z`{.Agda} が `s`{.Agda} で符号化された論理式の最小の証人であり、パラメータは `Z`{.Agda} の要素の有限列 `e`{.Agda} の各項であることを述べる。これについて三つの事実を使う。補題 `B.leastWitness-data`{.Agda} は、`s`{.Agda} が段階 `Lω`{.Agda} に属し、`e`{.Agda} が `Z`{.Agda} の要素の有限列であることを取り戻す。補題 `B.leastWitness-unique`{.Agda} は、`s`{.Agda} と `e`{.Agda} が `z`{.Agda} を定めることを述べる。補題 `B.witFo-leastWitness`{.Agda} は、第三の可能性を最小の証人として読み戻す。この関係は論理式 `B.leastWitnessFo`{.Agda} として書かれ、読み `B.leastWitness-in`{.Agda} と `B.leastWitness-out`{.Agda} をもつ。
<!--/-->

```agda
  module B = Telescope.Build lam ordλ succλ X X⊆L ∅∈λ
    using ( Φ; Φ-out; LeastWitness; leastWitnessFo; leastWitness-in; leastWitness-out
          ; LeastWitnessData; leastWitness-data; leastWitness-unique; witFo-leastWitness
          ; Body; pack )
```

<!--en-->
The iteration of the step is the module `It`{.Agda}. The set `It.iter`{.Agda} consists of the pairs of a natural number `n`{.Agda} and the step `hullStep n`{.Agda}, with the membership readings `It.iter-in`{.Agda} and `It.iter-out`{.Agda}. The fact `It.iterUnion-out`{.Agda} says that an element of the union lies in some step, and `It.Num`{.Agda} with `It.ω-num`{.Agda} identifies an element of `ω`{.Agda} with a numeral.
<!--zh-->
步骤的迭代是模块 `It`{.Agda}。集合 `It.iter`{.Agda} 由自然数 `n`{.Agda} 与第 `n`{.Agda} 步 `hullStep n`{.Agda} 所成的有序对组成，其成员关系的读法是 `It.iter-in`{.Agda} 与 `It.iter-out`{.Agda}。事实 `It.iterUnion-out`{.Agda} 说并的元素属于某一步，`It.Num`{.Agda} 与 `It.ω-num`{.Agda} 把 `ω`{.Agda} 的元素认同为数码。
<!--ja-->
ステップの反復はモジュール `It`{.Agda} である。集合 `It.iter`{.Agda} は、自然数 `n`{.Agda} とステップ `hullStep n`{.Agda} の順序対からなり、帰属の読みは `It.iter-in`{.Agda} と `It.iter-out`{.Agda} である。事実 `It.iterUnion-out`{.Agda} は和集合の要素があるステップに属することを述べ、`It.Num`{.Agda} と `It.ω-num`{.Agda} は `ω`{.Agda} の要素を数項と同一視する。
<!--/-->

```agda
  module It = Telescope.HullIter.It lam ordλ succλ X X⊆L ∅∈λ X-isL B.pack
    using ( Num; iter; iter-in; iter-out; iterUnion-out; ω-num )
  open Cn using ( hullStep; hullL )
```

<!--en-->
### Numerals and pairs inside the cardinal

**Lemma** (`num∈κ`{.Agda}) Every numeral belongs to `κ`{.Agda}. The numeral `# k`{.Agda} belongs to `ω`{.Agda} (`#∈ω`{.Agda}), and an infinite ordinal contains `ω`{.Agda} (`ω⊆`{.Agda}). In particular `κ`{.Agda} contains the tags 0 and 1 that the tagged unions require.
<!--zh-->
### 基数中的数码与有序对

**引理** (`num∈κ`{.Agda}) 每个数码都属于 `κ`{.Agda}。数码 `# k`{.Agda} 属于 `ω`{.Agda} (`#∈ω`{.Agda})，而无穷序数包含 `ω`{.Agda} (`ω⊆`{.Agda})。特别地，`κ`{.Agda} 含有带标签的并所需的标签 0 与 1。
<!--ja-->
### 基数の中の数項と順序対

**補題** (`num∈κ`{.Agda}) どの数項も `κ`{.Agda} に属する。数項 `# k`{.Agda} は `ω`{.Agda} に属し (`#∈ω`{.Agda})、無限の順序数は `ω`{.Agda} を含む (`ω⊆`{.Agda})。とくに `κ`{.Agda} は、タグ付きの和集合が要求するタグ 0 と 1 を含む。
<!--/-->

```agda
  num∈κ : (k : ℕ) → # k ∈ᵗ κ .fst
  num∈κ k = ω⊆ (κ .fst) oκ κ∉ω (# k) (#∈ω k)
```

<!--en-->
**Construction** (`pairκ`{.Agda}) The square law says that the ordered pairs of elements of an infinite cardinal inject into the cardinal (`pair-law`{.Agda}). It lets us replace products of `κ`{.Agda} by `κ`{.Agda}.
<!--zh-->
**构造** (`pairκ`{.Agda}) 平方律说，无穷基数的元素所成的有序对单射到该基数 (`pair-law`{.Agda})。它让我们能用 `κ`{.Agda} 代替 `κ`{.Agda} 的乘积。
<!--ja-->
**構成** (`pairκ`{.Agda}) 平方則は、無限基数の要素の順序対がその基数へ単射することを述べる (`pair-law`{.Agda})。これにより、`κ`{.Agda} の積を `κ`{.Agda} で置き換えられる。
<!--/-->

```agda
  pairκ : InjL (prodL κ) κ
  pairκ = pair-law κ oκ cκ κ∉ω
```

<!--en-->
**Construction** (`Lω↪κ`{.Agda}) The limit stage `Lω`{.Agda} injects into the natural numbers of `L` (`limit-stage-counted`{.Agda}), which form a subset of `κ`{.Agda}. Composing (`injl-trans`{.Agda}) with the inclusion (`inclusion-coded`{.Agda}) gives an injection of `Lω`{.Agda} into `κ`{.Agda}. The codes of formulas live in `Lω`{.Agda}.
<!--zh-->
**构造** (`Lω↪κ`{.Agda}) 极限层 `Lω`{.Agda} 单射到 `L` 的自然数 (`limit-stage-counted`{.Agda})，而自然数构成 `κ`{.Agda} 的子集。与这个包含 (`inclusion-coded`{.Agda}) 复合 (`injl-trans`{.Agda})，得到 `Lω`{.Agda} 到 `κ`{.Agda} 的单射。公式的码属于 `Lω`{.Agda}。
<!--ja-->
**構成** (`Lω↪κ`{.Agda}) 極限段階 `Lω`{.Agda} は `L` の自然数へ単射し (`limit-stage-counted`{.Agda})、自然数は `κ`{.Agda} の部分集合をなす。この包含 (`inclusion-coded`{.Agda}) と合成する (`injl-trans`{.Agda}) と、`Lω`{.Agda} から `κ`{.Agda} への単射が得られる。論理式の符号は `Lω`{.Agda} に属する。
<!--/-->

```agda
  Lω↪κ : InjL Lω κ
  Lω↪κ = injl-trans Lω ωʟ κ limit-stage-counted
    (inclusion-coded ωʟ κ (λ z hz → ω⊆ (κ .fst) oκ κ∉ω z hz))
```

<!--en-->
### One closure step

Fix a set `Z`{.Agda} and a code `E`{.Agda} of an injection of `Z`{.Agda} into `κ`{.Agda}. The module `OneStep`{.Agda} shows that `B.Φ Z`{.Agda} injects into `κ`{.Agda}. An element of `B.Φ Z`{.Agda} is in `Z`{.Agda}, or is the empty set, or is a least witness. We cut `B.Φ Z`{.Agda} into pieces and count each: `Z`{.Agda} itself, the new elements, and within the new elements the possible empty set and the proper least witnesses. The pieces are carved out by separation, because membership of an element of `B.Φ Z`{.Agda} in `Z`{.Agda}, or its equality with the empty set, is not decided in advance.
<!--zh-->
### 闭包步骤

固定集合 `Z`{.Agda} 和 `Z`{.Agda} 到 `κ`{.Agda} 的单射的码 `E`{.Agda}。模块 `OneStep`{.Agda} 证明 `B.Φ Z`{.Agda} 单射到 `κ`{.Agda}。`B.Φ Z`{.Agda} 的元素或者属于 `Z`{.Agda}，或者是空集，或者是最小见证。我们把 `B.Φ Z`{.Agda} 切成几块，分别计数：`Z`{.Agda} 本身、新元素，以及新元素中可能出现的空集和真正的最小见证。这些块由分离截出，因为 `B.Φ Z`{.Agda} 的元素是否属于 `Z`{.Agda}、是否等于空集，事先并没有判定。
<!--ja-->
### 閉包の一ステップ

集合 `Z`{.Agda} と、`Z`{.Agda} から `κ`{.Agda} への単射の符号 `E`{.Agda} を固定する。モジュール `OneStep`{.Agda} は `B.Φ Z`{.Agda} が `κ`{.Agda} へ単射することを示す。`B.Φ Z`{.Agda} の要素は、`Z`{.Agda} に属するか、空集合であるか、最小の証人である。そこで `B.Φ Z`{.Agda} をいくつかの部分に切り分けて、それぞれ数える。`Z`{.Agda} 自身、新しい要素、そして新しい要素のうちの空集合かもしれないものと本当の最小の証人である。部分は分出によって切り出す。`B.Φ Z`{.Agda} の要素が `Z`{.Agda} に属するか、空集合に等しいかは、あらかじめ判定されていないからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module OneStep (Z : S) (E : S) (cE : InjCode E Z κ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`ΦZ`{.Agda}) The set `ΦZ`{.Agda} abbreviates the closure step `B.Φ Z`{.Agda}.
<!--zh-->
**定义** (`ΦZ`{.Agda}) 集合 `ΦZ`{.Agda} 是闭包步骤 `B.Φ Z`{.Agda} 的简写。
<!--ja-->
**定義** (`ΦZ`{.Agda}) 集合 `ΦZ`{.Agda} は閉包の一ステップ `B.Φ Z`{.Agda} の略記である。
<!--/-->

```agda
    ΦZ : S
    ΦZ = B.Φ Z
```

<!--en-->
### The pieces of one step

**Construction** (`D₂`{.Agda}) The new elements are the elements of `ΦZ`{.Agda} that do not belong to `Z`{.Agda}. They are carved out of `ΦZ`{.Agda} by separation, `hasSeparationL`{.Agda}. This is separation for a formula of arbitrary complexity, one of the two ways in which the description principle is spent directly in this chapter. The definition is sealed with `opaque`{.Agda}.
<!--zh-->
### 闭包步骤的各块

**构造** (`D₂`{.Agda}) 新元素是 `ΦZ`{.Agda} 中不属于 `Z`{.Agda} 的元素。它们由分离 `hasSeparationL`{.Agda} 从 `ΦZ`{.Agda} 中截出。这是对任意复杂度公式的分离，是本章直接用到描述原理的两种方式之一。该定义用 `opaque`{.Agda} 封装。
<!--ja-->
### ステップの部分

**構成** (`D₂`{.Agda}) 新しい要素とは、`ΦZ`{.Agda} の要素のうち `Z`{.Agda} に属さないものである。それらは分出 `hasSeparationL`{.Agda} によって `ΦZ`{.Agda} から切り出される。これは任意の複雑さの論理式に対する分出であり、本章で記述原理が直接使われる二つの仕方の一つである。定義は `opaque`{.Agda} で封じられる。
<!--/-->

```agda
    opaque
      D₂ : S
      D₂ = hasSeparationL ΦZ (¬̇ (var i0 ∈̇ con Z)) .fst .fst
```

<!--en-->
**Lemma** (`D₂-spec`{.Agda}) The specification of separation: an element belongs to `D₂`{.Agda} exactly when it belongs to `ΦZ`{.Agda} and satisfies the formula that it is not in `Z`{.Agda}.
<!--zh-->
**引理** (`D₂-spec`{.Agda}) 分离的规格：一个元素属于 `D₂`{.Agda}，当且仅当它属于 `ΦZ`{.Agda} 且满足「不在 `Z`{.Agda} 中」这条公式。
<!--ja-->
**補題** (`D₂-spec`{.Agda}) 分出の仕様：要素が `D₂`{.Agda} に属するのは、それが `ΦZ`{.Agda} に属し、`Z`{.Agda} に入っていないという論理式を満たすとき、かつそのときに限る。
<!--/-->

```agda
      D₂-spec : (z : S) → (z ∈ˢ D₂)
              ≡ ((z ∈ˢ ΦZ) ∧̃ ((z ∷ []) ⊨ ¬̇ (var i0 ∈̇ con Z)))
      D₂-spec z = hasSeparationL ΦZ (¬̇ (var i0 ∈̇ con Z)) .fst .snd z
```

<!--en-->
**Construction** (`D₂-in`{.Agda} `D₂-out`{.Agda}) The specification is read in both directions.

- `D₂-in`{.Agda} An element of `ΦZ`{.Agda} that does not belong to `Z`{.Agda} belongs to `D₂`{.Agda}. The refutation is lifted to the negation inside the formula.
- `D₂-out`{.Agda} An element of `D₂`{.Agda} belongs to `ΦZ`{.Agda} and does not belong to `Z`{.Agda}.
<!--zh-->
**构造** (`D₂-in`{.Agda} `D₂-out`{.Agda}) 规格的两个方向都要读出。

- `D₂-in`{.Agda} 说 `ΦZ`{.Agda} 中不属于 `Z`{.Agda} 的元素属于 `D₂`{.Agda}。否证被抬升为公式内部的否定。
- `D₂-out`{.Agda} 说 `D₂`{.Agda} 的元素属于 `ΦZ`{.Agda} 且不属于 `Z`{.Agda}。
<!--ja-->
**構成** (`D₂-in`{.Agda} `D₂-out`{.Agda}) 仕様を両方向に読む。

- `D₂-in`{.Agda} は、`ΦZ`{.Agda} の要素で `Z`{.Agda} に属さないものが `D₂`{.Agda} に属することを述べる。否証は論理式の中の否定へ持ち上げられる。
- `D₂-out`{.Agda} は、`D₂`{.Agda} の要素が `ΦZ`{.Agda} に属し、`Z`{.Agda} に属さないことを述べる。
<!--/-->

```agda
    opaque
      D₂-in : (z : S) → z .fst ∈ᵗ ΦZ .fst → (z .fst ∈ᵗ Z .fst → ⊥₀) → z .fst ∈ᵗ D₂ .fst
      D₂-in z h nmem = subst ⟨_⟩♯ (sym (D₂-spec z)) (h , λ z∈ → lift (nmem z∈))
```

<!--en-->
For `D₂-out`{.Agda}, the specification gives a pair of the membership in `ΦZ`{.Agda} and the satisfaction of the formula, and `lower`{.Agda} turns the negation inside the formula into a plain refutation.
<!--zh-->
对 `D₂-out`{.Agda}，规格给出属于 `ΦZ`{.Agda} 与公式满足关系所成的对，`lower`{.Agda} 把公式内部的否定变成普通的否证。
<!--ja-->
`D₂-out`{.Agda} では、仕様が `ΦZ`{.Agda} への帰属と論理式の充足の対を与え、`lower`{.Agda} が論理式の中の否定を通常の否証に変える。
<!--/-->

```agda
      D₂-out : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ∈ᵗ ΦZ .fst × (z .fst ∈ᵗ Z .fst → ⊥₀)
      D₂-out z h = r .fst , λ z∈ → lower (r .snd z∈)
        where
        r : z .fst ∈ᵗ ΦZ .fst × ⟨ (z ∷ []) ⊨ ¬̇ (var i0 ∈̇ con Z) ⟩♯
        r = subst ⟨_⟩♯ (D₂-spec z) h
```

<!--en-->
**Construction** (`D∅`{.Agda}) Among the new elements, `D∅`{.Agda} collects those equal to the empty set. It is again carved out by separation, so this is the second use of `hasSeparationL`{.Agda}.
<!--zh-->
**构造** (`D∅`{.Agda}) 在新元素中，`D∅`{.Agda} 收集等于空集的那些。它同样由分离截出，所以这是对 `hasSeparationL`{.Agda} 的第二次使用。
<!--ja-->
**構成** (`D∅`{.Agda}) 新しい要素のうち、空集合に等しいものを `D∅`{.Agda} が集める。これも分出で切り出されるので、`hasSeparationL`{.Agda} の二回目の使用である。
<!--/-->

```agda
    opaque
      D∅ : S
      D∅ = hasSeparationL D₂ (var i0 ≐ con ∅ʟ) .fst .fst
```

<!--en-->
**Lemma** (`D∅-spec`{.Agda}) Its specification: an element belongs to `D∅`{.Agda} exactly when it belongs to `D₂`{.Agda} and equals the empty set.
<!--zh-->
**引理** (`D∅-spec`{.Agda}) 它的规格：一个元素属于 `D∅`{.Agda}，当且仅当它属于 `D₂`{.Agda} 且等于空集。
<!--ja-->
**補題** (`D∅-spec`{.Agda}) その仕様：要素が `D∅`{.Agda} に属するのは、それが `D₂`{.Agda} に属し空集合に等しいとき、かつそのときに限る。
<!--/-->

```agda
      D∅-spec : (z : S) → (z ∈ˢ D∅)
              ≡ ((z ∈ˢ D₂) ∧̃ ((z ∷ []) ⊨ var i0 ≐ con ∅ʟ))
      D∅-spec z = hasSeparationL D₂ (var i0 ≐ con ∅ʟ) .fst .snd z
```

<!--en-->
**Construction** (`D∅-in`{.Agda} `D∅-out`{.Agda})

- `D∅-in`{.Agda} An element of `D₂`{.Agda} that equals the empty set belongs to `D∅`{.Agda}.
- `D∅-out`{.Agda} An element of `D∅`{.Agda} belongs to `D₂`{.Agda} and equals the empty set.
<!--zh-->
**构造** (`D∅-in`{.Agda} `D∅-out`{.Agda})

- `D∅-in`{.Agda} 说 `D₂`{.Agda} 中等于空集的元素属于 `D∅`{.Agda}。
- `D∅-out`{.Agda} 说 `D∅`{.Agda} 的元素属于 `D₂`{.Agda} 且等于空集。
<!--ja-->
**構成** (`D∅-in`{.Agda} `D∅-out`{.Agda})

- `D∅-in`{.Agda} は、`D₂`{.Agda} の要素で空集合に等しいものが `D∅`{.Agda} に属することを述べる。
- `D∅-out`{.Agda} は、`D∅`{.Agda} の要素が `D₂`{.Agda} に属し、空集合に等しいことを述べる。
<!--/-->

```agda
    opaque
      D∅-in : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ≡ ∅ → z .fst ∈ᵗ D∅ .fst
      D∅-in z h e = subst ⟨_⟩♯ (sym (D∅-spec z)) (h , e)
```

<!--en-->
Both readings are the specification, used by transport in the two directions.
<!--zh-->
两个读法都是规格本身，分别沿两个方向传输使用。
<!--ja-->
どちらの読みも仕様そのものであり、二つの向きの輸送として使われる。
<!--/-->

```agda
      D∅-out : (z : S) → z .fst ∈ᵗ D∅ .fst → z .fst ∈ᵗ D₂ .fst × (z .fst ≡ ∅)
      D∅-out z h = subst ⟨_⟩♯ (D∅-spec z) h
```

<!--en-->
**Construction** (`Dw`{.Agda}) The remaining new elements, those different from the empty set, form `Dw`{.Agda}. By `B.Body`{.Agda}, they are exactly the proper least witnesses. The set is carved out by a third separation.
<!--zh-->
**构造** (`Dw`{.Agda}) 其余的新元素，即不同于空集的那些，构成 `Dw`{.Agda}。按 `B.Body`{.Agda}，它们恰是真正的最小见证。该集合由第三次分离截出。
<!--ja-->
**構成** (`Dw`{.Agda}) 残りの新しい要素、すなわち空集合と異なるものが `Dw`{.Agda} をなす。`B.Body`{.Agda} によれば、それらはちょうど本当の最小の証人である。この集合は三回目の分出で切り出される。
<!--/-->

```agda
    opaque
      Dw : S
      Dw = hasSeparationL D₂ (¬̇ (var i0 ≐ con ∅ʟ)) .fst .fst
```

<!--en-->
**Lemma** (`Dw-spec`{.Agda}) Its specification: an element belongs to `Dw`{.Agda} exactly when it belongs to `D₂`{.Agda} and is not the empty set.
<!--zh-->
**引理** (`Dw-spec`{.Agda}) 它的规格：一个元素属于 `Dw`{.Agda}，当且仅当它属于 `D₂`{.Agda} 且不是空集。
<!--ja-->
**補題** (`Dw-spec`{.Agda}) その仕様：要素が `Dw`{.Agda} に属するのは、それが `D₂`{.Agda} に属し空集合でないとき、かつそのときに限る。
<!--/-->

```agda
      Dw-spec : (z : S) → (z ∈ˢ Dw)
              ≡ ((z ∈ˢ D₂) ∧̃ ((z ∷ []) ⊨ ¬̇ (var i0 ≐ con ∅ʟ)))
      Dw-spec z = hasSeparationL D₂ (¬̇ (var i0 ≐ con ∅ʟ)) .fst .snd z
```

<!--en-->
**Construction** (`Dw-in`{.Agda} `Dw-out`{.Agda})

- `Dw-in`{.Agda} An element of `D₂`{.Agda} different from the empty set belongs to `Dw`{.Agda}.
- `Dw-out`{.Agda} An element of `Dw`{.Agda} belongs to `D₂`{.Agda} and is different from the empty set.
<!--zh-->
**构造** (`Dw-in`{.Agda} `Dw-out`{.Agda})

- `Dw-in`{.Agda} 说 `D₂`{.Agda} 中不同于空集的元素属于 `Dw`{.Agda}。
- `Dw-out`{.Agda} 说 `Dw`{.Agda} 的元素属于 `D₂`{.Agda} 且不同于空集。
<!--ja-->
**構成** (`Dw-in`{.Agda} `Dw-out`{.Agda})

- `Dw-in`{.Agda} は、`D₂`{.Agda} の要素で空集合と異なるものが `Dw`{.Agda} に属することを述べる。
- `Dw-out`{.Agda} は、`Dw`{.Agda} の要素が `D₂`{.Agda} に属し、空集合と異なることを述べる。
<!--/-->

```agda
    opaque
      Dw-in : (z : S) → z .fst ∈ᵗ D₂ .fst → (z .fst ≡ ∅ → ⊥₀) → z .fst ∈ᵗ Dw .fst
      Dw-in z h ne = subst ⟨_⟩♯ (sym (Dw-spec z)) (h , λ q → lift (ne q))
```

<!--en-->
As for `D₂-out`{.Agda}, the specification gives a pair, and `lower`{.Agda} turns the negation into a plain refutation.
<!--zh-->
与 `D₂-out`{.Agda} 一样，规格给出一个对，`lower`{.Agda} 把否定变成普通的否证。
<!--ja-->
`D₂-out`{.Agda} と同様に、仕様が対を与え、`lower`{.Agda} が否定を通常の否証に変える。
<!--/-->

```agda
      Dw-out : (z : S) → z .fst ∈ᵗ Dw .fst → z .fst ∈ᵗ D₂ .fst × (z .fst ≡ ∅ → ⊥₀)
      Dw-out z h = r .fst , λ q → lower (r .snd q)
        where
        r : z .fst ∈ᵗ D₂ .fst × ⟨ (z ∷ []) ⊨ ¬̇ (var i0 ≐ con ∅ʟ) ⟩♯
        r = subst ⟨_⟩♯ (Dw-spec z) h
```

<!--en-->
### Covering the step by unions

The pieces are joined by two binary unions: `U₁.D`{.Agda} is the union of `Z`{.Agda} and `D₂`{.Agda}, and `U₃.D`{.Agda} is the union of `D∅`{.Agda} and `Dw`{.Agda}. We show that `ΦZ`{.Agda} lies in the first and `D₂`{.Agda} in the second.
<!--zh-->
### 用并覆盖闭包步骤

各块由两个二元并连接：`U₁.D`{.Agda} 是 `Z`{.Agda} 与 `D₂`{.Agda} 的并，`U₃.D`{.Agda} 是 `D∅`{.Agda} 与 `Dw`{.Agda} 的并。我们证明 `ΦZ`{.Agda} 含于第一个，`D₂`{.Agda} 含于第二个。
<!--ja-->
### 和集合による被覆

部分は二つの二項和集合で結ぶ。`U₁.D`{.Agda} は `Z`{.Agda} と `D₂`{.Agda} の和集合、`U₃.D`{.Agda} は `D∅`{.Agda} と `Dw`{.Agda} の和集合である。`ΦZ`{.Agda} が `U₁.D`{.Agda} に、`D₂`{.Agda} が `U₃.D`{.Agda} に含まれることを示す。
<!--/-->

```agda
    module U₁ = Union2 Z D₂ using ( D; in₁; in₂ )
    module U₃ = Union2 D∅ Dw using ( D; in₁; in₂ )
```

<!--en-->
**Lemma** (`ΦZ⊆`{.Agda}) Every element of `ΦZ`{.Agda} belongs to `U₁.D`{.Agda}. An element of `ΦZ`{.Agda} lies in `Z`{.Agda} or, if not, in `D₂`{.Agda} (`D₂-in`{.Agda}). The case split is made by `byCasesˢ`{.Agda}. Membership in `Z`{.Agda} has a small copy with no assumption (`∈-small`{.Agda}), and the goal is a null proposition.
<!--zh-->
**引理** (`ΦZ⊆`{.Agda}) `ΦZ`{.Agda} 的每个元素都属于 `U₁.D`{.Agda}。`ΦZ`{.Agda} 的元素或者属于 `Z`{.Agda}，或者在不属于时属于 `D₂`{.Agda} (`D₂-in`{.Agda})。情形拆分由 `byCasesˢ`{.Agda} 完成。属于 `Z`{.Agda} 无需任何假设就有小副本 (`∈-small`{.Agda})，而目标是零化命题。
<!--ja-->
**補題** (`ΦZ⊆`{.Agda}) `ΦZ`{.Agda} のどの要素も `U₁.D`{.Agda} に属する。`ΦZ`{.Agda} の要素は `Z`{.Agda} に属するか、属さなければ `D₂`{.Agda} に属する (`D₂-in`{.Agda})。場合分けは `byCasesˢ`{.Agda} で行う。`Z`{.Agda} への帰属は仮定なしに小さな複製をもち (`∈-small`{.Agda})、目標は零化命題である。
<!--/-->

```agda
    ΦZ⊆ : (z : V♯) → z ∈ᵗ ΦZ .fst → z ∈ᵗ U₁.D .fst
    ΦZ⊆ z h = byCasesˢ ((z ∈ Z .fst) .fst) (∈-small z (Z .fst)) ((z ∈ U₁.D .fst) .fst) ((z ∈ U₁.D .fst) .snd)
      (λ hz → U₁.in₁ zS hz) (λ nz → U₁.in₂ zS (D₂-in zS h nz))
```

<!--en-->
A set `z`{.Agda} of the hierarchy becomes an element `zS`{.Agda} of `S`{.Agda}, because it is constructible by transitivity of `L`.
<!--zh-->
层级的集合 `z`{.Agda} 成为 `S`{.Agda} 的元素 `zS`{.Agda}，因为由 `L` 的传递性它是可构造的。
<!--ja-->
階層の集合 `z`{.Agda} は、`L` の推移性により構成可能なので、`S`{.Agda} の要素 `zS`{.Agda} になる。
<!--/-->

```agda
      where
      zS : S
      zS = z , isL-trans {x = ΦZ .fst} {y = z} h (ΦZ .snd)
```

<!--en-->
**Lemma** (`D₂⊆`{.Agda}) Every element of `D₂`{.Agda} belongs to `U₃.D`{.Agda}. The split is on whether the element equals the empty set. The equality has a small copy, `locallySmall`{.Agda}, and again the goal is a null proposition.
<!--zh-->
**引理** (`D₂⊆`{.Agda}) `D₂`{.Agda} 的每个元素都属于 `U₃.D`{.Agda}。拆分的依据是元素是否等于空集。这个等式有小副本 `locallySmall`{.Agda}，目标同样是零化命题。
<!--ja-->
**補題** (`D₂⊆`{.Agda}) `D₂`{.Agda} のどの要素も `U₃.D`{.Agda} に属する。分ける基準は、要素が空集合に等しいかどうかである。この等式は小さな複製 `locallySmall`{.Agda} をもち、目標はここでも零化命題である。
<!--/-->

```agda
    D₂⊆ : (z : V♯) → z ∈ᵗ D₂ .fst → z ∈ᵗ U₃.D .fst
    D₂⊆ z h = byCasesˢ ((z ≡ ∅) , trunc z ∅) (locallySmall z ∅) ((z ∈ U₃.D .fst) .fst) ((z ∈ U₃.D .fst) .snd)
      (λ e → U₃.in₁ zS (D∅-in zS h e)) (λ ne → U₃.in₂ zS (Dw-in zS h ne))
```

<!--en-->
The constructible element `zS`{.Agda} is formed as before.
<!--zh-->
可构造元素 `zS`{.Agda} 的构成同前。
<!--ja-->
構成可能な要素 `zS`{.Agda} は先と同じように作る。
<!--/-->

```agda
      where
      zS : S
      zS = z , isL-trans {x = D₂ .fst} {y = z} h (D₂ .snd)
```

<!--en-->
**Lemma** (`D∅↪κ`{.Agda}) The set `D∅`{.Agda} injects into `κ`{.Agda}. Every member of `D∅`{.Agda} equals the empty set, which is the numeral 0 and belongs to `κ`{.Agda} (`num∈κ`{.Agda}), so `D∅`{.Agda} is a subset of `κ`{.Agda} and `inclusion-coded`{.Agda} applies.
<!--zh-->
**引理** (`D∅↪κ`{.Agda}) 集合 `D∅`{.Agda} 单射到 `κ`{.Agda}。`D∅`{.Agda} 的每个元素都等于空集，而空集是数码 0，属于 `κ`{.Agda} (`num∈κ`{.Agda})，所以 `D∅`{.Agda} 是 `κ`{.Agda} 的子集，`inclusion-coded`{.Agda} 适用。
<!--ja-->
**補題** (`D∅↪κ`{.Agda}) 集合 `D∅`{.Agda} は `κ`{.Agda} へ単射する。`D∅`{.Agda} のどの要素も空集合に等しく、空集合は数項 0 で `κ`{.Agda} に属する (`num∈κ`{.Agda})。したがって `D∅`{.Agda} は `κ`{.Agda} の部分集合であり、`inclusion-coded`{.Agda} が使える。
<!--/-->

```agda
    D∅↪κ : InjL D∅ κ
    D∅↪κ = inclusion-coded D∅ κ
      (λ z hz → subst (λ w → w ∈ᵗ κ .fst)
        (sym (D∅-out (z , isL-trans {x = D∅ .fst} {y = z} hz (D∅ .snd)) hz .snd)) (num∈κ 0))
```

<!--en-->
### Coding a least witness

A proper least witness `z`{.Agda} in `Dw`{.Agda} is determined by two data: the code `s`{.Agda} of a formula, an element of `Lω`{.Agda}, and a finite sequence `e`{.Agda} of parameters from `Z`{.Agda}. We code `z`{.Agda} by the ordered pair of `s`{.Agda} and `e`{.Agda}. The codes lie in the product of the union `U₂.D`{.Agda} of `Lω`{.Agda} with the set `seqL Z`{.Agda} of finite sequences over `Z`{.Agda}.

**Construction** (`PB`{.Agda}) The set of codes is `PB`{.Agda}, the set `prodL U₂.D`{.Agda} of ordered pairs of elements of `U₂.D`{.Agda}.
<!--zh-->
### 编码最小见证

`Dw`{.Agda} 中的真正的最小见证 `z`{.Agda} 由两项数据确定：公式的码 `s`{.Agda}，它是 `Lω`{.Agda} 的元素，以及来自 `Z`{.Agda} 的参数的有限序列 `e`{.Agda}。我们用 `s`{.Agda} 与 `e`{.Agda} 所成的有序对来编码 `z`{.Agda}。这些码属于乘积，即 `Lω`{.Agda} 与 `Z`{.Agda} 上有限序列之集 `seqL Z`{.Agda} 的并 `U₂.D`{.Agda} 的乘积。

**构造** (`PB`{.Agda}) 码的集合是 `PB`{.Agda}，即 `U₂.D`{.Agda} 的元素所成有序对的集合 `prodL U₂.D`{.Agda}。
<!--ja-->
### 最小の証人の符号化

`Dw`{.Agda} の本当の最小の証人 `z`{.Agda} は、二つのデータで定まる。論理式の符号 `s`{.Agda} (`Lω`{.Agda} の要素) と、`Z`{.Agda} から取ったパラメータの有限列 `e`{.Agda} である。`z`{.Agda} を `s`{.Agda} と `e`{.Agda} の順序対で符号化する。符号は積に属する。すなわち `Lω`{.Agda} と、`Z`{.Agda} の上の有限列の集合 `seqL Z`{.Agda} との和集合 `U₂.D`{.Agda} の積である。

**構成** (`PB`{.Agda}) 符号の集合は `PB`{.Agda}、すなわち `U₂.D`{.Agda} の要素の順序対の集合 `prodL U₂.D`{.Agda} である。
<!--/-->

```agda
    module U₂ = Union2 Lω (seqL Z) using ( D; in₁; in₂ )

    PB : S
    PB = prodL U₂.D
```

<!--en-->
**Construction** (`pin₅`{.Agda}) The formula `B.leastWitnessFo`{.Agda} has the set `Z`{.Agda} among its variables. To use it as a formula with `Z`{.Agda} as a constant, we pin its first variable to `Z`{.Agda} with `pinAt`{.Agda}.
<!--zh-->
**构造** (`pin₅`{.Agda}) 公式 `B.leastWitnessFo`{.Agda} 把集合 `Z`{.Agda} 作为变元之一。为了把它用作以 `Z`{.Agda} 为常元的公式，我们用 `pinAt`{.Agda} 把它的第一个变元固定为 `Z`{.Agda}。
<!--ja-->
**構成** (`pin₅`{.Agda}) 論理式 `B.leastWitnessFo`{.Agda} は集合 `Z`{.Agda} を変数の一つとして含む。これを `Z`{.Agda} を定数とする論理式として使うために、`pinAt`{.Agda} で最初の変数を `Z`{.Agda} に固定する。
<!--/-->

```agda
    opaque
      pin₅ : Formula S 5
      pin₅ = pinAt Z B.leastWitnessFo
```

<!--en-->
**Construction** (`pin₅-in`{.Agda} `pin₅-out`{.Agda}) The pinned formula expresses the least witness relation.

- `pin₅-in`{.Agda} From `LeastWitness Z e s z`{.Agda}, apply `leastWitness-in`{.Agda} and then `pin-in`{.Agda}.
- `pin₅-out`{.Agda} The converse, by `pin-out`{.Agda} and `leastWitness-out`{.Agda}.
<!--zh-->
**构造** (`pin₅-in`{.Agda} `pin₅-out`{.Agda}) 固定后的公式表达最小见证关系。

- `pin₅-in`{.Agda} 由 `LeastWitness Z e s z`{.Agda}，先用 `leastWitness-in`{.Agda}，再用 `pin-in`{.Agda}。
- `pin₅-out`{.Agda} 是反方向，用 `pin-out`{.Agda} 与 `leastWitness-out`{.Agda}。
<!--ja-->
**構成** (`pin₅-in`{.Agda} `pin₅-out`{.Agda}) 固定した論理式は最小の証人の関係を表す。

- `pin₅-in`{.Agda} は、`LeastWitness Z e s z`{.Agda} から `leastWitness-in`{.Agda} を適用し、次に `pin-in`{.Agda} を適用する。
- `pin₅-out`{.Agda} は逆向きで、`pin-out`{.Agda} と `leastWitness-out`{.Agda} による。
<!--/-->

```agda
      pin₅-in : (e s z p q : S) → B.LeastWitness Z e s z
              → ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯
      pin₅-in e s z p q h =
        pin-in Z B.leastWitnessFo (e ∷ s ∷ z ∷ p ∷ q ∷ [])
          (B.leastWitness-in Z e s z p q h)
```

<!--en-->
The converse first removes the pin by `pin-out`{.Agda}, then reads the formula by `leastWitness-out`{.Agda}.
<!--zh-->
反方向先用 `pin-out`{.Agda} 去掉固定，再用 `leastWitness-out`{.Agda} 读出公式。
<!--ja-->
逆向きは、まず `pin-out`{.Agda} で固定を外し、次に `leastWitness-out`{.Agda} で論理式を読む。
<!--/-->

```agda
      pin₅-out : (e s z p q : S) → ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯
               → B.LeastWitness Z e s z
      pin₅-out e s z p q h =
        B.leastWitness-out Z e s z p q
          (pin-out Z B.leastWitnessFo (e ∷ s ∷ z ∷ p ∷ q ∷ []) h)
```

<!--en-->
**Construction** (`GWit`{.Agda} `GW`{.Agda})

- `GWit`{.Agda} The type `GWit p z`{.Agda} of triples `s`{.Agda}, `e`{.Agda} with a proof that `p`{.Agda} is the ordered pair of `s`{.Agda} and `e`{.Agda} and a proof of `B.LeastWitness Z e s z`{.Agda}.
- `GW`{.Agda} The truth value `GW p z`{.Agda}, the truncation of `GWit p z`{.Agda} as a null proposition of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, which records only that such a triple exists.
<!--zh-->
**构造** (`GWit`{.Agda} `GW`{.Agda})

- `GWit`{.Agda} 类型 `GWit p z`{.Agda}，由三元组 `s`{.Agda}、`e`{.Agda} 连同「`p`{.Agda} 是 `s`{.Agda} 与 `e`{.Agda} 所成有序对」的证明，以及 `B.LeastWitness Z e s z`{.Agda} 的证明组成。
- `GW`{.Agda} 真值 `GW p z`{.Agda}，即 `GWit p z`{.Agda} 作为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的零化命题的截断，只记录这样的三元组存在。
<!--ja-->
**構成** (`GWit`{.Agda} `GW`{.Agda})

- `GWit`{.Agda} 型 `GWit p z`{.Agda} は、`s`{.Agda}、`e`{.Agda} の組に、`p`{.Agda} が `s`{.Agda} と `e`{.Agda} の順序対であることの証明と `B.LeastWitness Z e s z`{.Agda} の証明を添えたものの型である。
- `GW`{.Agda} 真理値 `GW p z`{.Agda} は `GWit p z`{.Agda} の切り詰めを `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題としたもので、そのような組が存在することだけを記録する。
<!--/-->

```agda
    GWit : (p z : S) → Type (ℓ-suc ℓ)
    GWit p z = Σ[ s ∶ S ] Σ[ e ∶ S ] ((p .fst ≡ pr (s .fst) (e .fst)) × B.LeastWitness Z e s z)

    GW : (p z : S) → hProp♯ ℓ (ℓ-suc ℓ)
    GW p z = ∥ GWit p z ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
**Construction** (`se₃`{.Agda}) The formula `se₃`{.Agda} has the variables `z`{.Agda}, `p`{.Agda} and a spare one. It says that for some `s`{.Agda} and `e`{.Agda}, the code `p`{.Agda} is their ordered pair, by the pair atom `prAtL`{.Agda}, and the pinned formula `pin₅`{.Agda} holds.
<!--zh-->
**构造** (`se₃`{.Agda}) 公式 `se₃`{.Agda} 的变元是 `z`{.Agda}、`p`{.Agda} 和一个备用变元。它说：对某个 `s`{.Agda} 与 `e`{.Agda}，码 `p`{.Agda} 是它们的有序对，这由对原子 `prAtL`{.Agda} 表达，并且固定后的公式 `pin₅`{.Agda} 成立。
<!--ja-->
**構成** (`se₃`{.Agda}) 論理式 `se₃`{.Agda} の変数は `z`{.Agda}、`p`{.Agda} と余分な一つである。ある `s`{.Agda} と `e`{.Agda} について、符号 `p`{.Agda} がそれらの順序対であること (対原子 `prAtL`{.Agda} による) と、固定した論理式 `pin₅`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
    opaque
      se₃ : Formula S 3
      se₃ = ∃̇ (∃̇ (prAtL i3 i1 i0 ∧̇ pin₅))
```

<!--en-->
**Lemma** (`se₃-in`{.Agda}) If `p`{.Agda} is the ordered pair of `s`{.Agda} and `e`{.Agda}, and `e`{.Agda} and `s`{.Agda} give a least witness `z`{.Agda}, then `se₃`{.Agda} is satisfied. **Proof** The two witnesses enter the existential quantifiers, the pair atom is restored by `prAtL-adequate`{.Agda}, and `pin₅-in`{.Agda} gives the rest.
<!--zh-->
**引理** (`se₃-in`{.Agda}) 若 `p`{.Agda} 是 `s`{.Agda} 与 `e`{.Agda} 的有序对，且 `e`{.Agda} 与 `s`{.Agda} 给出最小见证 `z`{.Agda}，则 `se₃`{.Agda} 被满足。**证明** 两个见证填入存在量词，对原子由 `prAtL-adequate`{.Agda} 还原，其余由 `pin₅-in`{.Agda} 给出。
<!--ja-->
**補題** (`se₃-in`{.Agda}) `p`{.Agda} が `s`{.Agda} と `e`{.Agda} の順序対であり、`e`{.Agda} と `s`{.Agda} が最小の証人 `z`{.Agda} を与えるなら、`se₃`{.Agda} は充足される。**証明** 二つの証人が存在量化子に入り、対原子は `prAtL-adequate`{.Agda} で戻され、残りは `pin₅-in`{.Agda} が与える。
<!--/-->

```agda
      se₃-in : (z p q s e : S) → p .fst ≡ pr (s .fst) (e .fst)
             → B.LeastWitness Z e s z → ⟨ (z ∷ p ∷ q ∷ []) ⊨ se₃ ⟩♯
      se₃-in z p q s e qp h =
        ∣ s , ∣ e , ( subst ⟨_⟩♯ (sym (prAtL-adequate i3 i1 i0 (e ∷ s ∷ z ∷ p ∷ q ∷ []))) qp
                    , pin₅-in e s z p q h ) ∣♯ ∣♯
```

<!--en-->
**Lemma** (`se₃-out`{.Agda}) A satisfied `se₃`{.Agda} yields `GW p z`{.Agda}. The two existential quantifiers are opened in turn by `bind♯`{.Agda}, since the goal is a null proposition: `at₁`{.Agda} handles the first quantifier and `at₂`{.Agda} the second.
<!--zh-->
**引理** (`se₃-out`{.Agda}) 被满足的 `se₃`{.Agda} 给出 `GW p z`{.Agda}。两个存在量词依次由 `bind♯`{.Agda} 打开，因为目标是零化命题：`at₁`{.Agda} 处理第一个量词，`at₂`{.Agda} 处理第二个。
<!--ja-->
**補題** (`se₃-out`{.Agda}) 充足された `se₃`{.Agda} は `GW p z`{.Agda} を与える。目標は零化命題なので、二つの存在量化子は `bind♯`{.Agda} で順に開かれる。`at₁`{.Agda} が最初の量化子を、`at₂`{.Agda} が二つ目を扱う。
<!--/-->

```agda
      se₃-out : (z p q : S) → ⟨ (z ∷ p ∷ q ∷ []) ⊨ se₃ ⟩♯ → ⟨ GW p z ⟩♯
      se₃-out z p q h = bind♯ h at₁
        where
```

<!--en-->
The statement of `at₂`{.Agda}: for a given `s`{.Agda}, a witness `e`{.Agda} with the pair atom and the pinned formula gives `GW p z`{.Agda}.
<!--zh-->
`at₂`{.Agda} 的陈述：对给定的 `s`{.Agda}，带有对原子与固定后公式的见证 `e`{.Agda} 给出 `GW p z`{.Agda}。
<!--ja-->
`at₂`{.Agda} の主張：与えられた `s`{.Agda} について、対原子と固定した論理式をもつ証人 `e`{.Agda} が `GW p z`{.Agda} を与える。
<!--/-->

```agda
        at₂ : (s : S) → Σ[ e ∶ S ] ( ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                                   × ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯ )
            → ⟨ GW p z ⟩♯
```

<!--en-->
The proof converts the pair atom by `prAtL-adequate`{.Agda} and the pinned formula by `pin₅-out`{.Agda}, and packages `s`{.Agda}, `e`{.Agda} and the two proofs.
<!--zh-->
证明用 `prAtL-adequate`{.Agda} 转换对原子，用 `pin₅-out`{.Agda} 转换固定后的公式，再把 `s`{.Agda}、`e`{.Agda} 及两个证明打包。
<!--ja-->
証明は、対原子を `prAtL-adequate`{.Agda} で、固定した論理式を `pin₅-out`{.Agda} で変換し、`s`{.Agda}、`e`{.Agda} と二つの証明をまとめる。
<!--/-->

```agda
        at₂ s (e , (qp , h')) = ∣ s , e
          , ( subst ⟨_⟩♯ (prAtL-adequate i3 i1 i0 (e ∷ s ∷ z ∷ p ∷ q ∷ [])) qp
            , pin₅-out e s z p q h' ) ∣♯
```

<!--en-->
The statement of `at₁`{.Agda} has the second quantifier under a truncation, and its proof opens that truncation with `bind♯`{.Agda} and continues with `at₂`{.Agda}.
<!--zh-->
`at₁`{.Agda} 的陈述把第二个量词放在截断之下，它的证明用 `bind♯`{.Agda} 打开这个截断，再接着用 `at₂`{.Agda}。
<!--ja-->
`at₁`{.Agda} の主張では二つ目の量化子が切り詰めの下にあり、その証明は `bind♯`{.Agda} でこの切り詰めを開き、`at₂`{.Agda} に続ける。
<!--/-->

```agda
        at₁ : Σ[ s ∶ S ] ∥ Σ[ e ∶ S ] ( ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                                      × ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯ ) ∥♯[ ℓ ]
            → ⟨ GW p z ⟩♯
        at₁ (s , h') = bind♯ h' (at₂ s)
```

<!--en-->
**Construction** (`WitnessGraph`{.Agda}) The graph of codes is carved by `Relation`{.Agda} from the product of the bound `PB`{.Agda} for codes and the set `Dw`{.Agda}. The formula is the conjunction of membership of the code in `PB`{.Agda} and `se₃`{.Agda}, and the relation is `(p ∈ˢ PB) ∧̃ GW p z`{.Agda}. Inside `Relation`{.Agda} the carving is a separation, so the description principle is spent here again, through `hasSeparationL`{.Agda}. The first hypothesis, `read`{.Agda}, turns the satisfaction of the formula into the relation by `se₃-out`{.Agda}.
<!--zh-->
**构造** (`WitnessGraph`{.Agda}) 码的图由 `Relation`{.Agda} 从码的界 `PB`{.Agda} 与集合 `Dw`{.Agda} 的乘积中截出。公式是「码属于 `PB`{.Agda}」与 `se₃`{.Agda} 的合取，关系是 `(p ∈ˢ PB) ∧̃ GW p z`{.Agda}。在 `Relation`{.Agda} 之内，这个截取是一次分离，所以描述原理在这里又通过 `hasSeparationL`{.Agda} 被用到。第一个假设 `read`{.Agda} 借助 `se₃-out`{.Agda}，把公式的满足关系变成这个关系。
<!--ja-->
**構成** (`WitnessGraph`{.Agda}) 符号のグラフは、符号の上界 `PB`{.Agda} と集合 `Dw`{.Agda} の積から `Relation`{.Agda} によって切り出される。論理式は、符号が `PB`{.Agda} に属することと `se₃`{.Agda} の連言であり、関係は `(p ∈ˢ PB) ∧̃ GW p z`{.Agda} である。`Relation`{.Agda} の内部で、この切り出しは分出なので、記述原理はここでも `hasSeparationL`{.Agda} を通じて使われる。第一の仮定 `read`{.Agda} は、`se₃-out`{.Agda} によって論理式の充足を関係に変える。
<!--/-->

```agda
    private module WitnessGraph = Relation PB Dw ((var i1 ∈̇ con PB) ∧̇ se₃)
              (λ p z → (p ∈ˢ PB) ∧̃ GW p z)
              (λ p z q h → h .fst , se₃-out z p q (h .snd))
```

<!--en-->
The second hypothesis goes back, from the relation to the formula. The truncated triple in `GW p z`{.Agda} is opened with `rec♯`{.Agda}, the goal being a satisfaction, which is null, and `se₃-in`{.Agda} supplies the formula.
<!--zh-->
第二个假设走回头路，从关系回到公式。`GW p z`{.Agda} 中被截断的三元组用 `rec♯`{.Agda} 打开，目标是一个满足关系，它是零化的，再由 `se₃-in`{.Agda} 给出公式。
<!--ja-->
第二の仮定は逆向きであり、関係から論理式へ戻る。`GW p z`{.Agda} の切り詰められた組を `rec♯`{.Agda} で開く。目標は充足であり零化的で、`se₃-in`{.Agda} が論理式を与える。
<!--/-->

```agda
              (λ p z q h → h .fst , rec♯ (((z ∷ p ∷ q ∷ []) ⊨ se₃) .fst)
                (((z ∷ p ∷ q ∷ []) ⊨ se₃) .snd)
                (λ { (s , e , qp , hw) → se₃-in z p q s e qp hw }) (h .snd))
```

<!--en-->
**Construction** (`G`{.Agda}) The set `G`{.Agda} is the relation of this module, the graph of codes. The relation `Holds G p z`{.Agda} says that `p`{.Agda} is a code of `z`{.Agda}.
<!--zh-->
**构造** (`G`{.Agda}) 集合 `G`{.Agda} 是该模块的关系，即码的图。关系 `Holds G p z`{.Agda} 说 `p`{.Agda} 是 `z`{.Agda} 的码。
<!--ja-->
**構成** (`G`{.Agda}) 集合 `G`{.Agda} はこのモジュールの関係、すなわち符号のグラフである。関係 `Holds G p z`{.Agda} は `p`{.Agda} が `z`{.Agda} の符号であることを述べる。
<!--/-->

```agda
    G : S
    G = WitnessGraph.rel
```

<!--en-->
**Lemma** (`G-in`{.Agda}) A code `p`{.Agda} in `PB`{.Agda} of an element `z`{.Agda} of `Dw`{.Agda}, given by `s`{.Agda}, `e`{.Agda} and a least witness fact, is related to `z`{.Agda} by `G`{.Agda}. This is `into`{.Agda} of the relation.
<!--zh-->
**引理** (`G-in`{.Agda}) `Dw`{.Agda} 的元素 `z`{.Agda} 在 `PB`{.Agda} 中的码 `p`{.Agda}，由 `s`{.Agda}、`e`{.Agda} 及一条最小见证的事实给出，则 `G`{.Agda} 把它与 `z`{.Agda} 联系起来。这是该关系的 `into`{.Agda}。
<!--ja-->
**補題** (`G-in`{.Agda}) `Dw`{.Agda} の要素 `z`{.Agda} の `PB`{.Agda} にある符号 `p`{.Agda} が、`s`{.Agda}、`e`{.Agda} と最小の証人についての事実で与えられるとき、`p`{.Agda} は `G`{.Agda} で `z`{.Agda} に結ばれる。これは関係の `into`{.Agda} である。
<!--/-->

```agda
    G-in : (p z : S) → p .fst ∈ᵗ PB .fst → z .fst ∈ᵗ Dw .fst
         → (s e : S) → p .fst ≡ pr (s .fst) (e .fst)
         → B.LeastWitness Z e s z → Holds G p z
    G-in p z hp hz s e qp h =
      WitnessGraph.into p z hp hz (hp , ∣ s , e , qp , h ∣♯)
```

<!--en-->
**Lemma** (`G-out`{.Agda}) Conversely, if `p`{.Agda} is related to `z`{.Agda} by `G`{.Agda}, then `p`{.Agda} belongs to `PB`{.Agda} and `GW p z`{.Agda} holds. This is `WitnessGraph.pair-out`{.Agda} of the relation.
<!--zh-->
**引理** (`G-out`{.Agda}) 反过来，若 `G`{.Agda} 把 `p`{.Agda} 与 `z`{.Agda} 联系起来，则 `p`{.Agda} 属于 `PB`{.Agda} 且 `GW p z`{.Agda} 成立。这是该关系的 `WitnessGraph.pair-out`{.Agda}。
<!--ja-->
**補題** (`G-out`{.Agda}) 逆に、`p`{.Agda} が `G`{.Agda} で `z`{.Agda} に結ばれるなら、`p`{.Agda} は `PB`{.Agda} に属し、`GW p z`{.Agda} が成り立つ。これは関係の `WitnessGraph.pair-out`{.Agda} である。
<!--/-->

```agda
    G-out : (p z : S) → Holds G p z → p .fst ∈ᵗ PB .fst × ⟨ GW p z ⟩♯
    G-out = WitnessGraph.pair-out
```

<!--en-->
### Existence and uniqueness of codes

The module `LeastPre`{.Agda} asks two things of the graph `G`{.Agda}: every element of `Dw`{.Agda} has a code, and a code codes at most one element.

**Lemma** (`have`{.Agda}) Every element `z`{.Agda} of `Dw`{.Agda} has a code, as a sheaf existential.

**Proof** By `B.Φ-out`{.Agda}, the element `z`{.Agda} satisfies `B.Body`{.Agda}, and the goal is a null proposition, so `bind♯`{.Agda} opens the three cases.
<!--zh-->
### 码的存在性与唯一性

模块 `LeastPre`{.Agda} 对图 `G`{.Agda} 提出两点要求：`Dw`{.Agda} 的每个元素都有码，且一个码至多编码一个元素。

**引理** (`have`{.Agda}) `Dw`{.Agda} 的每个元素 `z`{.Agda} 都有码，以层化存在量化的形式。

**证明** 由 `B.Φ-out`{.Agda}，元素 `z`{.Agda} 满足 `B.Body`{.Agda}，而目标是零化命题，所以 `bind♯`{.Agda} 打开这三种情形。
<!--ja-->
### 符号の存在と一意性

モジュール `LeastPre`{.Agda} はグラフ `G`{.Agda} に二つのことを求める。`Dw`{.Agda} のすべての要素が符号をもつこと、そして一つの符号が高々一つの要素を符号化することである。

**補題** (`have`{.Agda}) `Dw`{.Agda} のすべての要素 `z`{.Agda} は、層化存在量化として符号をもつ。

**証明** `B.Φ-out`{.Agda} により、要素 `z`{.Agda} は `B.Body`{.Agda} を満たす。目標は零化命題なので、`bind♯`{.Agda} が三つの場合を開く。
<!--/-->

```agda
    have : (z : S) → z .fst ∈ᵗ Dw .fst → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
    have z hz = bind♯ (B.Φ-out Z z (D₂-out z (Dw-out z hz .fst) .fst)) body
      where
```

<!--en-->
The first two cases cannot occur for an element of `Dw`{.Agda}. By `Dw-out`{.Agda} and `D₂-out`{.Agda}, such an element is not in `Z`{.Agda} and is not the empty set.
<!--zh-->
前两种情形对 `Dw`{.Agda} 的元素不会出现。由 `Dw-out`{.Agda} 与 `D₂-out`{.Agda}，这样的元素不属于 `Z`{.Agda}，也不是空集。
<!--ja-->
最初の二つの場合は `Dw`{.Agda} の要素については起こらない。`Dw-out`{.Agda} と `D₂-out`{.Agda} により、そのような要素は `Z`{.Agda} に属さず、空集合でもない。
<!--/-->

```agda
      body : B.Body Z z → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
      body (inl h) = ⊥₀-rec (D₂-out z (Dw-out z hz .fst) .snd h)
      body (inr (inl e)) = ⊥₀-rec (Dw-out z hz .snd e)
```

<!--en-->
In the third case `z`{.Agda} satisfies the formula that says it is a least witness, and `B.witFo-leastWitness`{.Agda} gives, as a sheaf existential, a pair `e`{.Agda} and `s`{.Agda} for which `z`{.Agda} is a least witness.
<!--zh-->
在第三种情形中 `z`{.Agda} 满足说它是最小见证的公式，`B.witFo-leastWitness`{.Agda} 以层化存在量化的形式给出一对 `e`{.Agda} 与 `s`{.Agda}，使 `z`{.Agda} 是它们的最小见证。
<!--ja-->
第三の場合は `z`{.Agda} が最小の証人であると述べる論理式を満たし、`B.witFo-leastWitness`{.Agda} が、層化存在量化として、`z`{.Agda} が最小の証人となる `e`{.Agda} と `s`{.Agda} の組を与える。
<!--/-->

```agda
      body (inr (inr hw)) = bind♯ (B.witFo-leastWitness z Z hw) read
        where
```

<!--en-->
The helper `read`{.Agda} receives such `e`{.Agda} and `s`{.Agda}. The lemma `B.leastWitness-data`{.Agda} turns the least witness fact into data.
<!--zh-->
辅助函数 `read`{.Agda} 接收这样的 `e`{.Agda} 与 `s`{.Agda}。引理 `B.leastWitness-data`{.Agda} 把最小见证的事实变成数据。
<!--ja-->
補助関数 `read`{.Agda} はそのような `e`{.Agda} と `s`{.Agda} を受け取る。補題 `B.leastWitness-data`{.Agda} が、最小の証人についての事実をデータに変える。
<!--/-->

```agda
        read : Σ[ e ∶ S ] Σ[ s ∶ S ] B.LeastWitness Z e s z
             → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
        read (e , s , hw') = map♯ at (B.leastWitness-data Z e s z hw')
```

<!--en-->
The data consist of a length `n`{.Agda}, a map `g`{.Agda} from `n`{.Agda} indices to `Z`{.Agda}, a proof `qe`{.Agda} that `e`{.Agda} is the environment set of `g`{.Agda}, and a proof `hs`{.Agda} that `s`{.Agda} lies in `Lω`{.Agda}. The function `at`{.Agda} builds a code from them.
<!--zh-->
数据由长度 `n`{.Agda}、从 `n`{.Agda} 个下标到 `Z`{.Agda} 的映射 `g`{.Agda}、证明 `e`{.Agda} 是 `g`{.Agda} 的环境集的 `qe`{.Agda}，以及证明 `s`{.Agda} 属于 `Lω`{.Agda} 的 `hs`{.Agda} 组成。函数 `at`{.Agda} 由它们构造出一个码。
<!--ja-->
データは、長さ `n`{.Agda}、`n`{.Agda} 個の添字から `Z`{.Agda} への写像 `g`{.Agda}、`e`{.Agda} が `g`{.Agda} の環境の集合であることの証明 `qe`{.Agda}、`s`{.Agda} が `Lω`{.Agda} に属することの証明 `hs`{.Agda} からなる。関数 `at`{.Agda} がそれらから符号を作る。
<!--/-->

```agda
          where
          at : B.LeastWitnessData Z e s → Σ[ p ∶ S ] Holds G p z
```

<!--en-->
The code is the coded pair `prʟ s e`{.Agda}. It is related to `z`{.Agda} by `G-in`{.Agda}, and its membership in `PB`{.Agda} is shown first: `prʟ-fst`{.Agda} rewrites the coded pair as the ambient pair of `s`{.Agda} and `e`{.Agda}.
<!--zh-->
码是编码有序对 `prʟ s e`{.Agda}。它由 `G-in`{.Agda} 与 `z`{.Agda} 相联系，首先要证明它属于 `PB`{.Agda}：`prʟ-fst`{.Agda} 把编码有序对改写为 `s`{.Agda} 与 `e`{.Agda} 的外围有序对。
<!--ja-->
符号は符号化された順序対 `prʟ s e`{.Agda} である。それは `G-in`{.Agda} によって `z`{.Agda} に結ばれ、まず `PB`{.Agda} への帰属を示す。`prʟ-fst`{.Agda} が符号化された対を `s`{.Agda} と `e`{.Agda} の外側の順序対に書き換える。
<!--/-->

```agda
          at (n , g , qe , hs) = prʟ s e
            , G-in (prʟ s e) z
                (subst (λ w → w ∈ᵗ PB .fst) (sym (prʟ-fst s e))
```

<!--en-->
The pair belongs to the product `PB`{.Agda} by `prodL-in`{.Agda}. The component `s`{.Agda} lies in `U₂.D`{.Agda} by `U₂.in₁`{.Agda}, since it lies in `Lω`{.Agda}. The component `e`{.Agda} lies in `U₂.D`{.Agda} by `U₂.in₂`{.Agda}, since it is a finite sequence over `Z`{.Agda}: after rewriting along `qe`{.Agda}, it is the environment set of `g`{.Agda} (`envSet-in`{.Agda}), which `seqL-in`{.Agda} places in `seqL Z`{.Agda}.
<!--zh-->
这个对由 `prodL-in`{.Agda} 属于乘积 `PB`{.Agda}。分量 `s`{.Agda} 因属于 `Lω`{.Agda}，由 `U₂.in₁`{.Agda} 属于 `U₂.D`{.Agda}。分量 `e`{.Agda} 因是 `Z`{.Agda} 上的有限序列，由 `U₂.in₂`{.Agda} 属于 `U₂.D`{.Agda}：沿 `qe`{.Agda} 改写后，它是 `g`{.Agda} 的环境集 (`envSet-in`{.Agda})，而 `seqL-in`{.Agda} 把它放进 `seqL Z`{.Agda}。
<!--ja-->
この対は `prodL-in`{.Agda} によって積 `PB`{.Agda} に属する。成分 `s`{.Agda} は `Lω`{.Agda} に属するので、`U₂.in₁`{.Agda} によって `U₂.D`{.Agda} に属する。成分 `e`{.Agda} は `Z`{.Agda} の上の有限列なので、`U₂.in₂`{.Agda} によって `U₂.D`{.Agda} に属する。`qe`{.Agda} に沿って書き換えると、それは `g`{.Agda} の環境の集合であり (`envSet-in`{.Agda})、`seqL-in`{.Agda} がそれを `seqL Z`{.Agda} に入れる。
<!--/-->

```agda
                  (prodL-in U₂.D s e (U₂.in₁ s hs)
                    (U₂.in₂ e (seqL-in Z n e
                      (subst (λ w → w ∈ᵗ (envSet Z n) .fst) (sym qe) (envSet-in Z g))))))
```

<!--en-->
The remaining arguments of `G-in`{.Agda} are the membership of `z`{.Agda} in `Dw`{.Agda}, the components `s`{.Agda} and `e`{.Agda}, the equation of the pair, and the least witness fact `hw'`{.Agda}.
<!--zh-->
`G-in`{.Agda} 的其余自变量是 `z`{.Agda} 属于 `Dw`{.Agda}、分量 `s`{.Agda} 与 `e`{.Agda}、有序对的等式，以及最小见证的事实 `hw'`{.Agda}。
<!--ja-->
`G-in`{.Agda} の残りの引数は、`z`{.Agda} が `Dw`{.Agda} に属すること、成分 `s`{.Agda} と `e`{.Agda}、対の等式、最小の証人についての事実 `hw'`{.Agda} である。
<!--/-->

```agda
                hz s e (prʟ-fst s e) hw'
```

<!--en-->
**Lemma** (`funct`{.Agda}) A code determines its element: if `p`{.Agda} is related by `G`{.Agda} to `z`{.Agda} and to `z'`{.Agda}, then `z`{.Agda} and `z'`{.Agda} have the same underlying set.

**Proof** The goal is an equation in the hierarchy, a null proposition, so `recPath`{.Agda} opens both relations through `G-out`{.Agda}.
<!--zh-->
**引理** (`funct`{.Agda}) 码决定它的元素：若 `G`{.Agda} 把 `p`{.Agda} 与 `z`{.Agda} 以及 `z'`{.Agda} 相联系，则 `z`{.Agda} 与 `z'`{.Agda} 有相同的底层集合。

**证明** 目标是[层级]{.term-ref #hierarchy}中的等式，即零化命题，所以 `recPath`{.Agda} 通过 `G-out`{.Agda} 打开两个关系。
<!--ja-->
**補題** (`funct`{.Agda}) 符号はその要素を定める。`p`{.Agda} が `G`{.Agda} で `z`{.Agda} にも `z'`{.Agda} にも結ばれるなら、`z`{.Agda} と `z'`{.Agda} の基礎となる集合は等しい。

**証明** 目標は階層の等式、すなわち零化命題なので、`recPath`{.Agda} が `G-out`{.Agda} を通して二つの関係を開く。
<!--/-->

```agda
    funct : (p z z' : S) → Holds G p z → Holds G p z' → z .fst ≡ z' .fst
    funct p z z' h h' = recPath (z .fst) (z' .fst)
```

<!--en-->
The second `recPath`{.Agda} opens the other relation, and the helper `read`{.Agda} compares the two triples.
<!--zh-->
第二个 `recPath`{.Agda} 打开另一个关系，辅助函数 `read`{.Agda} 比较两个三元组。
<!--ja-->
二つ目の `recPath`{.Agda} がもう一方の関係を開き、補助関数 `read`{.Agda} が二つの組を比べる。
<!--/-->

```agda
      (λ a → recPath (z .fst) (z' .fst)
        (read a) (G-out p z' h' .snd))
      (G-out p z h .snd)
      where
```

<!--en-->
The helper `read`{.Agda} compares two triples for the same code. Both triples consist of the formula code, the parameters, the equation of the pair and the least witness fact. Its conclusion is given by `leastWitness-unique`{.Agda}, once the two least witness facts concern the same `e`{.Agda} and `s`{.Agda}.
<!--zh-->
辅助函数 `read`{.Agda} 比较同一个码的两个三元组。每个三元组都由公式的码、参数、有序对的等式与最小见证的事实组成。只要两个最小见证的事实涉及同一对 `e`{.Agda} 与 `s`{.Agda}，结论就由 `leastWitness-unique`{.Agda} 给出。
<!--ja-->
補助関数 `read`{.Agda} は、同じ符号についての二つの組を比べる。各組は、論理式の符号、パラメータ、対の等式、最小の証人についての事実からなる。二つの最小の証人についての事実が同じ `e`{.Agda} と `s`{.Agda} に関わるようになれば、結論は `leastWitness-unique`{.Agda} が与える。
<!--/-->

```agda
      read : GWit p z → GWit p z' → z .fst ≡ z' .fst
      read (s , e , q , hw) (s₂ , e₂ , q₂ , hw₂) =
        B.leastWitness-unique Z e s z z' hw hw₂'
```

<!--en-->
The equation `ee`{.Agda} pairs the equality of the formula codes with that of the parameters: it comes from `pr-inj`{.Agda}, because the two ordered pairs both equal `p`{.Agda}.
<!--zh-->
等式 `ee`{.Agda} 把公式的码相等与参数相等配成一对：它来自 `pr-inj`{.Agda}，因为两个有序对都等于 `p`{.Agda}。
<!--ja-->
等式 `ee`{.Agda} は論理式の符号の等しさとパラメータの等しさを対にしたものである。二つの順序対がともに `p`{.Agda} に等しいので、`pr-inj`{.Agda} から得られる。
<!--/-->

```agda
        where
        ee : (s₂ .fst ≡ s .fst) × (e₂ .fst ≡ e .fst)
        ee = pr-inj (sym q₂ ∙ q)
```

<!--en-->
Transport along these two equalities, by `subst2`{.Agda}, moves the second least witness fact to the parameters `e`{.Agda} and `s`{.Agda} of the first.
<!--zh-->
由 `subst2`{.Agda} 沿这两个等式传输，把第二条最小见证的事实移到第一条的参数 `e`{.Agda} 与 `s`{.Agda} 上。
<!--ja-->
この二つの等式に沿って `subst2`{.Agda} で輸送すると、二つ目の最小の証人についての事実が、一つ目のパラメータ `e`{.Agda} と `s`{.Agda} の上に移る。
<!--/-->

```agda
        hw₂' : B.LeastWitness Z e s z'
        hw₂' = subst2 (λ e' s' → B.LeastWitness Z e' s' z')
          (L≡ {x = e₂} {y = e} (ee .snd)) (L≡ {x = s₂} {y = s} (ee .fst)) hw₂
```

<!--en-->
### The count of one step

The set `PB`{.Agda} is constructible, so it lies in a stage, and `LeastPre`{.Agda} selects the least code in the canonical well-ordering of such a stage.

**Construction** (`γG`{.Agda} `oγG`{.Agda})

- `γG`{.Agda} The stage index of `PB`{.Agda}, the earliest stage that contains it.
- `oγG`{.Agda} The statement that `γG`{.Agda} is an ordinal.
<!--zh-->
### 一步的计数

集合 `PB`{.Agda} 是可构造的，所以属于某一层，而 `LeastPre`{.Agda} 在这样一层的典范良序中选出最小的码。

**构造** (`γG`{.Agda} `oγG`{.Agda})

- `γG`{.Agda} `PB`{.Agda} 的层索引，即含有它的最早的层。
- `oγG`{.Agda} `γG`{.Agda} 是序数这一命题。
<!--ja-->
### 一ステップの数え上げ

集合 `PB`{.Agda} は構成可能なので、ある段階に属し、`LeastPre`{.Agda} はそのような段階の正準整列順序で最小の符号を選ぶ。

**構成** (`γG`{.Agda} `oγG`{.Agda})

- `γG`{.Agda} `PB`{.Agda} の段階の添字、すなわち `PB`{.Agda} を含む最初の段階である。
- `oγG`{.Agda} `γG`{.Agda} が順序数であるという主張である。
<!--/-->

```agda
    γG : V♯
    γG = stage (PB .fst) (PB .snd)

    oγG : IsOrd γG
    oγG = stage-ord (PB .fst) (PB .snd)
```

<!--en-->
**Lemma** (`PB⊆Lγ`{.Agda}) The members of `PB`{.Agda} lie in the stage `Lset γG`{.Agda}. The set `PB`{.Agda} belongs to that stage (`stage-mem`{.Agda}), and stages are transitive (`Lset-trans`{.Agda}).
<!--zh-->
**引理** (`PB⊆Lγ`{.Agda}) `PB`{.Agda} 的元素属于层 `Lset γG`{.Agda}。集合 `PB`{.Agda} 属于这一层 (`stage-mem`{.Agda})，而各层是传递的 (`Lset-trans`{.Agda})。
<!--ja-->
**補題** (`PB⊆Lγ`{.Agda}) `PB`{.Agda} の要素は段階 `Lset γG`{.Agda} に属する。集合 `PB`{.Agda} はその段階に属し (`stage-mem`{.Agda})、段階は推移的である (`Lset-trans`{.Agda})。
<!--/-->

```agda
    PB⊆Lγ : (p : S) → p .fst ∈ᵗ PB .fst → p .fst ∈ᵗ Lset γG
    PB⊆Lγ p hp = Lset-trans γG {x = PB .fst} {y = p .fst} hp (stage-mem (PB .fst) (PB .snd))
```

<!--en-->
**Construction** (`LP`{.Agda}) We apply `LeastPre`{.Agda} to the stage `γG`{.Agda}, the graph `G`{.Agda}, the set `Dw`{.Agda} of elements to be coded and the set `PB`{.Agda} of codes. Its hypotheses are `G-out`{.Agda} for the values of the graph, `PB⊆Lγ`{.Agda} for the codes in the stage, and `have`{.Agda}. Only the module `Functional`{.Agda} is kept.
<!--zh-->
**构造** (`LP`{.Agda}) 我们把 `LeastPre`{.Agda} 用于层 `γG`{.Agda}、图 `G`{.Agda}、待编码元素的集合 `Dw`{.Agda} 和码的集合 `PB`{.Agda}。它的假设是：图的值由 `G-out`{.Agda} 提供，码在层中由 `PB⊆Lγ`{.Agda} 提供，以及 `have`{.Agda}。只保留模块 `Functional`{.Agda}。
<!--ja-->
**構成** (`LP`{.Agda}) `LeastPre`{.Agda} を、段階 `γG`{.Agda}、グラフ `G`{.Agda}、符号化される要素の集合 `Dw`{.Agda}、符号の集合 `PB`{.Agda} に適用する。その仮定は、グラフの値については `G-out`{.Agda}、符号が段階に入ることについては `PB⊆Lγ`{.Agda}、そして `have`{.Agda} である。モジュール `Functional`{.Agda} だけを残す。
<!--/-->

```agda
    module LP = LeastPre γG oγG G Dw PB (λ p z h → G-out p z h .fst) PB⊆Lγ have
      using ( module Functional )
```

<!--en-->
**Lemma** (`Dw↪PB`{.Agda}) The proper least witnesses are counted by their least codes: `funct`{.Agda} is the hypothesis of `Functional`{.Agda}, which yields the coded injection of `Dw`{.Agda} into `PB`{.Agda}.
<!--zh-->
**引理** (`Dw↪PB`{.Agda}) 真正的最小见证由它们的最小码来计数：`funct`{.Agda} 是 `Functional`{.Agda} 的假设，由此得到 `Dw`{.Agda} 到 `PB`{.Agda} 的编码单射。
<!--ja-->
**補題** (`Dw↪PB`{.Agda}) 本当の最小の証人は、その最小の符号によって数えられる。`funct`{.Agda} が `Functional`{.Agda} の仮定であり、これから `Dw`{.Agda} から `PB`{.Agda} への符号化された単射が得られる。
<!--/-->

```agda
    Dw↪PB : InjL Dw PB
    Dw↪PB = LP.Functional.injL funct
```

<!--en-->
**Lemma** (`seq↪κ`{.Agda}) The finite sequences over `Z`{.Agda} inject into `κ`{.Agda}. The lemma `seq-map`{.Agda} lifts the code `E`{.Agda} of the injection of `Z`{.Agda} into `κ`{.Agda} to finite sequences, and `seq-count`{.Agda} counts the finite sequences over the infinite ordinal `κ`{.Agda}. The two are composed.
<!--zh-->
**引理** (`seq↪κ`{.Agda}) `Z`{.Agda} 上的有限序列单射到 `κ`{.Agda}。引理 `seq-map`{.Agda} 把 `Z`{.Agda} 到 `κ`{.Agda} 的单射的码 `E`{.Agda} 提升到有限序列，`seq-count`{.Agda} 计数无穷序数 `κ`{.Agda} 上的有限序列。两者复合。
<!--ja-->
**補題** (`seq↪κ`{.Agda}) `Z`{.Agda} の上の有限列は `κ`{.Agda} へ単射する。補題 `seq-map`{.Agda} は `Z`{.Agda} から `κ`{.Agda} への単射の符号 `E`{.Agda} を有限列へ持ち上げ、`seq-count`{.Agda} は無限の順序数 `κ`{.Agda} の上の有限列を数える。両者を合成する。
<!--/-->

```agda
    seq↪κ : InjL (seqL Z) κ
    seq↪κ = injl-trans (seqL Z) (seqL κ) κ (seq-map Z κ E cE) (seq-count κ oκ κ∉ω)
```

<!--en-->
**Lemma** (`PB↪κ`{.Agda}) The set of codes injects into `κ`{.Agda}. Both `Lω`{.Agda} and `seqL Z`{.Agda} inject into `κ`{.Agda}, so `tag-union`{.Agda} injects their union `U₂.D`{.Agda} into `prodL κ`{.Agda}, and `pairκ`{.Agda} brings it into `κ`{.Agda}. The lemma `prod-inj`{.Agda} takes this injection to the products, and `pairκ`{.Agda} brings `prodL κ`{.Agda} into `κ`{.Agda} once more.
<!--zh-->
**引理** (`PB↪κ`{.Agda}) 码的集合单射到 `κ`{.Agda}。`Lω`{.Agda} 与 `seqL Z`{.Agda} 都单射到 `κ`{.Agda}，所以 `tag-union`{.Agda} 把它们的并 `U₂.D`{.Agda} 单射到 `prodL κ`{.Agda}，再由 `pairκ`{.Agda} 带入 `κ`{.Agda}。引理 `prod-inj`{.Agda} 把这个单射推到乘积上，`pairκ`{.Agda} 再一次把 `prodL κ`{.Agda} 带入 `κ`{.Agda}。
<!--ja-->
**補題** (`PB↪κ`{.Agda}) 符号の集合は `κ`{.Agda} へ単射する。`Lω`{.Agda} と `seqL Z`{.Agda} はどちらも `κ`{.Agda} へ単射するので、`tag-union`{.Agda} がそれらの和集合 `U₂.D`{.Agda} を `prodL κ`{.Agda} へ単射させ、`pairκ`{.Agda} が `κ`{.Agda} に入れる。補題 `prod-inj`{.Agda} はこの単射を積へ持ち上げ、`pairκ`{.Agda} がもう一度 `prodL κ`{.Agda} を `κ`{.Agda} に入れる。
<!--/-->

```agda
    PB↪κ : InjL PB κ
    PB↪κ = injl-trans PB (prodL κ) κ
      (prod-inj U₂.D κ
        (injl-trans U₂.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) Lω (seqL Z) Lω↪κ seq↪κ) pairκ))
      pairκ
```

<!--en-->
**Lemma** (`Dw↪κ`{.Agda}) The proper least witnesses inject into `κ`{.Agda}, by composing `Dw↪PB`{.Agda} with `PB↪κ`{.Agda}.
<!--zh-->
**引理** (`Dw↪κ`{.Agda}) 真正的最小见证单射到 `κ`{.Agda}，由 `Dw↪PB`{.Agda} 与 `PB↪κ`{.Agda} 复合得到。
<!--ja-->
**補題** (`Dw↪κ`{.Agda}) 本当の最小の証人は `κ`{.Agda} へ単射する。`Dw↪PB`{.Agda} と `PB↪κ`{.Agda} の合成による。
<!--/-->

```agda
    Dw↪κ : InjL Dw κ
    Dw↪κ = injl-trans Dw PB κ Dw↪PB PB↪κ
```

<!--en-->
**Lemma** (`D₂↪κ`{.Agda}) The new elements inject into `κ`{.Agda}. The set `D₂`{.Agda} is included in the union `U₃.D`{.Agda} of `D∅`{.Agda} and `Dw`{.Agda} (`D₂⊆`{.Agda}), both pieces inject into `κ`{.Agda}, so `tag-union`{.Agda} and `pairκ`{.Agda} count the union.
<!--zh-->
**引理** (`D₂↪κ`{.Agda}) 新元素单射到 `κ`{.Agda}。集合 `D₂`{.Agda} 含于 `D∅`{.Agda} 与 `Dw`{.Agda} 的并 `U₃.D`{.Agda} (`D₂⊆`{.Agda})，两块都单射到 `κ`{.Agda}，所以 `tag-union`{.Agda} 与 `pairκ`{.Agda} 把这个并计数。
<!--ja-->
**補題** (`D₂↪κ`{.Agda}) 新しい要素は `κ`{.Agda} へ単射する。集合 `D₂`{.Agda} は `D∅`{.Agda} と `Dw`{.Agda} の和集合 `U₃.D`{.Agda} に含まれ (`D₂⊆`{.Agda})、両方の部分が `κ`{.Agda} へ単射するので、`tag-union`{.Agda} と `pairκ`{.Agda} がこの和集合を数える。
<!--/-->

```agda
    D₂↪κ : InjL D₂ κ
    D₂↪κ = injl-trans D₂ U₃.D κ (inclusion-coded D₂ U₃.D D₂⊆)
      (injl-trans U₃.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) D∅ Dw D∅↪κ Dw↪κ) pairκ)
```

<!--en-->
**Lemma** (`result`{.Agda}) The closure step injects into `κ`{.Agda}. The set `ΦZ`{.Agda} is included in the union `U₁.D`{.Agda} of `Z`{.Agda} and `D₂`{.Agda} (`ΦZ⊆`{.Agda}). The set `Z`{.Agda} injects into `κ`{.Agda} by the code `E`{.Agda}, packaged as a sheaf existential, and `D₂`{.Agda} by `D₂↪κ`{.Agda}, so `tag-union`{.Agda} and `pairκ`{.Agda} count the union.
<!--zh-->
**引理** (`result`{.Agda}) 闭包步骤单射到 `κ`{.Agda}。集合 `ΦZ`{.Agda} 含于 `Z`{.Agda} 与 `D₂`{.Agda} 的并 `U₁.D`{.Agda} (`ΦZ⊆`{.Agda})。`Z`{.Agda} 由码 `E`{.Agda} 单射到 `κ`{.Agda}，该码被包装成层化存在量化，`D₂`{.Agda} 由 `D₂↪κ`{.Agda} 单射到 `κ`{.Agda}，所以 `tag-union`{.Agda} 与 `pairκ`{.Agda} 把这个并计数。
<!--ja-->
**補題** (`result`{.Agda}) 閉包の一ステップは `κ`{.Agda} へ単射する。集合 `ΦZ`{.Agda} は `Z`{.Agda} と `D₂`{.Agda} の和集合 `U₁.D`{.Agda} に含まれる (`ΦZ⊆`{.Agda})。`Z`{.Agda} は符号 `E`{.Agda} によって `κ`{.Agda} へ単射し、この符号は層化存在量化として包まれている。`D₂`{.Agda} は `D₂↪κ`{.Agda} によって単射するので、`tag-union`{.Agda} と `pairκ`{.Agda} がこの和集合を数える。
<!--/-->

```agda
    result : InjL ΦZ κ
    result = injl-trans ΦZ U₁.D κ (inclusion-coded ΦZ U₁.D ΦZ⊆)
      (injl-trans U₁.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) Z D₂ ∣ E , cE ∣♯ D₂↪κ) pairκ)
```

</div>
</details>

<!--en-->
### Counting every step

**Lemma** (`step-count`{.Agda}) If a set `Z`{.Agda} injects into `κ`{.Agda}, then so does its closure step `B.Φ Z`{.Agda}.

**Proof** The hypothesis is a sheaf existential of codes and the conclusion is again one, a null proposition. So `rec♯`{.Agda} opens the hypothesis, and `OneStep.result`{.Agda} applies to the code that it gives.
<!--zh-->
### 计数每一步

**引理** (`step-count`{.Agda}) 若集合 `Z`{.Agda} 单射到 `κ`{.Agda}，则它的闭包步骤 `B.Φ Z`{.Agda} 也单射到 `κ`{.Agda}。

**证明** 假设是码的层化存在量化，结论也是，因而是零化命题。所以 `rec♯`{.Agda} 打开假设，再把 `OneStep.result`{.Agda} 用于它给出的码。
<!--ja-->
### 各ステップを数える

**補題** (`step-count`{.Agda}) 集合 `Z`{.Agda} が `κ`{.Agda} へ単射するなら、その閉包の一ステップ `B.Φ Z`{.Agda} も `κ`{.Agda} へ単射する。

**証明** 仮定は符号の層化存在量化であり、結論もそうなので、零化命題である。そこで `rec♯`{.Agda} が仮定を開き、得られた符号に `OneStep.result`{.Agda} を適用する。
<!--/-->

```agda
  step-count : (Z : S) → InjL Z κ → InjL (B.Φ Z) κ
  step-count Z = rec♯ ∥ Σ[ F ∶ S ] InjCode F (B.Φ Z) κ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ { (E , cE) → OneStep.result Z E cE })
```

<!--en-->
**Lemma** (`counted`{.Agda}) Every step injects into `κ`{.Agda}. By induction on `n`{.Agda}: the base case is `base`{.Agda}, and the induction step is `step-count`{.Agda}, applied to `hullStep n`{.Agda} and `counted n`{.Agda}.
<!--zh-->
**引理** (`counted`{.Agda}) 每一步都单射到 `κ`{.Agda}。对 `n`{.Agda} 归纳：基础情形是 `base`{.Agda}，归纳步是 `step-count`{.Agda}，作用于 `hullStep n`{.Agda} 与 `counted n`{.Agda}。
<!--ja-->
**補題** (`counted`{.Agda}) 各ステップは `κ`{.Agda} へ単射する。`n`{.Agda} に関する帰納法による。基底の場合は `base`{.Agda} であり、帰納段階は `hullStep n`{.Agda} と `counted n`{.Agda} に適用された `step-count`{.Agda} である。
<!--/-->

```agda
  counted : (n : ℕ) → InjL (hullStep n) κ
  counted 0    = base
  counted (suc n) = step-count (hullStep n) (counted n)
```

<!--en-->
### A common stage for the codes

By `counted`{.Agda}, each step has a code of an injection into `κ`{.Agda}, but only as a sheaf existential. To glue the injections for all `n`{.Agda} we need the codes as data, and a sheaf existential cannot be opened to produce data. We therefore locate the codes. For each `n`{.Agda} we find, as data, the least stage index at which a code for `hullStep n`{.Agda} appears, and a bounding ordinal above all these indices gives one stage `Lset γ`{.Agda} that contains a code for every step.

**Definition** (`HoldsAt`{.Agda}) For a number `n`{.Agda} and an ordinal `σ`{.Agda}, the truth value `HoldsAt n σ`{.Agda} says that the stage `Lset σ`{.Agda} contains a code of an injection of `hullStep n`{.Agda} into `κ`{.Agda}. The quantification over the codes in `S`{.Agda} makes it a null proposition of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, one level above `ℓ`{.Agda}.
<!--zh-->
### 编码的公共层

由 `counted`{.Agda}，每一步都有到 `κ`{.Agda} 的单射的码，但只是层化存在量化。要对所有 `n`{.Agda} 粘合这些单射，需要把码作为数据，而层化存在量化不能被打开去产生数据。因此我们去定位这些码。对每个 `n`{.Agda}，我们作为数据求出出现 `hullStep n`{.Agda} 的码的最小层索引，再用一个位于所有这些索引之上的上界序数，得到含有每一步的码的同一个层 `Lset γ`{.Agda}。

**定义** (`HoldsAt`{.Agda}) 对数 `n`{.Agda} 与序数 `σ`{.Agda}，真值 `HoldsAt n σ`{.Agda} 说层 `Lset σ`{.Agda} 含有 `hullStep n`{.Agda} 到 `κ`{.Agda} 的单射的码。对 `S`{.Agda} 中的码作量化，使它成为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的零化命题，比 `ℓ`{.Agda} 高一级。
<!--ja-->
### 符号のための共通の段階

`counted`{.Agda} により、各ステップは `κ`{.Agda} への単射の符号をもつが、それは層化存在量化としてにすぎない。すべての `n`{.Agda} について単射を貼り合わせるには符号をデータとして得る必要があり、層化存在量化を開いてデータを得ることはできない。そこで符号の位置を突き止める。各 `n`{.Agda} について、`hullStep n`{.Agda} の符号が現れる最小の段階の添字をデータとして求め、それらすべての添字より上にある上界順序数によって、すべてのステップの符号を含む一つの段階 `Lset γ`{.Agda} を得る。

**定義** (`HoldsAt`{.Agda}) 数 `n`{.Agda} と順序数 `σ`{.Agda} について、真理値 `HoldsAt n σ`{.Agda} は、段階 `Lset σ`{.Agda} が `hullStep n`{.Agda} から `κ`{.Agda} への単射の符号を含むことを述べる。`S`{.Agda} の符号に関する量化により、これは `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題、すなわち `ℓ`{.Agda} より一つ上のレベルの命題になる。
<!--/-->

```agda
  HoldsAt : ℕ → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
  HoldsAt n σ = ∥ Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset σ) × InjCode F (hullStep n) κ) ∥♯ₚ[ ℓ ]
              , null∥∥♯ _
```

<!--en-->
**Lemma** (`stableHoldsAt`{.Agda}) Under the description principle, `HoldsAt n σ`{.Agda} is stable. It is a sheaf existential over the constructible sets, and its body is stable: membership by the stability of membership in the hierarchy in the stable reading, and the code of an injection by `stableInjCode`{.Agda}. So `stable∃L`{.Agda} applies, with the body packaged as a truth value `Body`{.Agda} of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}, null because it is stable.
<!--zh-->
**引理** (`stableHoldsAt`{.Agda}) 在描述原理之下，`HoldsAt n σ`{.Agda} 是稳定的。它是可构造集合上的层化存在量化，而它的主体是稳定的：成员关系由累积层级中成员关系的稳定性 (来自稳定读法)，单射的编码由 `stableInjCode`{.Agda}。于是 `stable∃L`{.Agda} 适用，其中主体被打包成 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的真值 `Body`{.Agda}，它因稳定而是零化的。
<!--ja-->
**補題** (`stableHoldsAt`{.Agda}) 記述原理のもとで、`HoldsAt n σ`{.Agda} は安定である。これは構成可能集合上の層化存在量化であり、その本体は安定である。帰属は階層での帰属の安定性 (安定な読み方による) により、単射の符号は `stableInjCode`{.Agda} による。そこで本体を `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値 `Body`{.Agda} としてまとめれば (安定なので零化命題である)、`stable∃L`{.Agda} が使える。
<!--/-->

```agda
  stableHoldsAt : (n : ℕ) (σ : V♯) → ((⟨ HoldsAt n σ ⟩♯ → ⊥₀) → ⊥₀) → ⟨ HoldsAt n σ ⟩♯
  stableHoldsAt n σ = stable∃L ds Body stab
    where
    module SV = V.Description.Stable {ℓ}
```

<!--en-->
The body `In F`{.Agda} pairs the membership of the code `F`{.Agda} in the stage with the code itself, and `stab`{.Agda} proves it stable component by component.
<!--zh-->
主体 `In F`{.Agda} 把编码 `F`{.Agda} 属于该[层]{.term-ref #stage}与编码本身配成对，`stab`{.Agda} 逐分量证明它是稳定的。
<!--ja-->
本体 `In F`{.Agda} は、符号 `F`{.Agda} が段階に属することと符号そのものを対にし、`stab`{.Agda} はそれが成分ごとに安定であることを示す。
<!--/-->

```agda
    In : S → Type (ℓ-suc ℓ)
    In F = (F .fst ∈ᵗ Lset σ) × InjCode F (hullStep n) κ
    stab : (F : S) → ((In F → ⊥₀) → ⊥₀) → In F
    stab F nn = SV.stable∈ (F .fst) (Lset σ) (λ k → nn λ h → k (h .fst))
              , stableInjCode F (hullStep n) κ (λ k → nn λ h → k (h .snd))
```

<!--en-->
The truth value `Body F`{.Agda} is the body with two certificates: it is a proposition by `isProp×`{.Agda} and `isPropInjCode`{.Agda}, and it is null because it is stable (`stable→null`{.Agda}).
<!--zh-->
真值 `Body F`{.Agda} 是带有两个证书的主体：由 `isProp×`{.Agda} 与 `isPropInjCode`{.Agda} 它是命题，又因为它稳定，所以是零化的 (`stable→null`{.Agda})。
<!--ja-->
真理値 `Body F`{.Agda} は二つの証明書を伴う本体である。`isProp×`{.Agda} と `isPropInjCode`{.Agda} により命題であり、安定なので零化命題である (`stable→null`{.Agda})。
<!--/-->

```agda
    Body : S → hProp♯ ℓ (ℓ-suc ℓ)
    Body F = (In F , isProp× ((F .fst ∈ Lset σ) .fst .snd) (isPropInjCode F (hullStep n) κ))
           , stable→null ℓ (In F , isProp× ((F .fst ∈ Lset σ) .fst .snd) (isPropInjCode F (hullStep n) κ)) (stab F)
```

<!--en-->
**Construction** (`copyAt`{.Agda}) For every `n`{.Agda} and `σ`{.Agda}, the property `HoldsAt n σ`{.Agda} has a small copy: stable resizing, which the description principle implies (`Description→StableResizing`{.Agda}), applies to it because it is stable.
<!--zh-->
**构造** (`copyAt`{.Agda}) 对每个 `n`{.Agda} 与 `σ`{.Agda}，性质 `HoldsAt n σ`{.Agda} 有小副本：它是稳定的，所以描述原理所蕴涵的稳定命题降级 (`Description→StableResizing`{.Agda}) 适用于它。
<!--ja-->
**構成** (`copyAt`{.Agda}) 各 `n`{.Agda} と `σ`{.Agda} について、性質 `HoldsAt n σ`{.Agda} は小さな複製をもつ。これは安定なので、記述原理が導く安定命題リサイズ (`Description→StableResizing`{.Agda}) が適用できる。
<!--/-->

```agda
  copyAt : (n : ℕ) (σ : V♯) → hasSize ℓ (HoldsAt n σ .fst)
  copyAt n σ = Description→StableResizing ds (HoldsAt n σ .fst)
    (stable→null (ℓ-suc ℓ) (HoldsAt n σ .fst) (stableHoldsAt n σ))
```

<!--en-->
**Construction** (`ls`{.Agda}) For each `n`{.Agda}, `ls n`{.Agda} is a least ordinal `σ`{.Agda} with `HoldsAt n σ`{.Agda}, given as data. The theorem `leastOrd`{.Agda} finds a least ordinal for a property that holds somewhere, even when that is known only as a sheaf existential, because a least ordinal is unique. This is the second place where the description principle is spent directly. The search needs, for every `σ`{.Agda}, a small copy of the property, a proposition of level `ℓ`{.Agda} that is equivalent to `HoldsAt n σ`{.Agda}. The property quantifies over the elements of `S`{.Agda}, so it lives one level up and has no small copy of its own. It is stable (`stableHoldsAt`{.Agda}), so stable resizing, which the description principle implies, supplies the copy `copyAt`{.Agda}.

`-- perf:` `ls`{.Agda} is a sealed least-ordinal construction, so the stage bound `γ`{.Agda} never unfolds the search.
<!--zh-->
**构造** (`ls`{.Agda}) 对每个 `n`{.Agda}，`ls n`{.Agda} 是使 `HoldsAt n σ`{.Agda} 成立的最小序数 `σ`{.Agda}，作为数据给出。定理 `leastOrd`{.Agda} 为某处成立的性质求出最小序数，即使这一点只以层化存在量化的形式已知，因为最小序数是唯一的。这是直接用到描述原理的第二处。搜索对每个 `σ`{.Agda} 都需要该性质的小副本，即等级 `ℓ`{.Agda} 上与 `HoldsAt n σ`{.Agda} 等价的命题。这个性质对 `S`{.Agda} 的元素量化，所以位于高一级，自身没有小副本。它是稳定的 (`stableHoldsAt`{.Agda})，所以描述原理所蕴涵的稳定命题降级提供这个副本 `copyAt`{.Agda}。

`-- perf:` `ls`{.Agda} 是封装的最小序数构造，所以层界 `γ`{.Agda} 永远不会展开这个搜索。
<!--ja-->
**構成** (`ls`{.Agda}) 各 `n`{.Agda} について、`ls n`{.Agda} は `HoldsAt n σ`{.Agda} を満たす最小の順序数 `σ`{.Agda} であり、データとして与えられる。定理 `leastOrd`{.Agda} は、どこかで成り立つ性質の最小の順序数を、それが層化存在量化としてしか分かっていなくても求める。最小の順序数は一意だからである。ここが記述原理が直接使われる二つ目の仕方である。探索は各 `σ`{.Agda} について性質の小さな複製、すなわち `HoldsAt n σ`{.Agda} と同値なレベル `ℓ`{.Agda} の命題を必要とする。この性質は `S`{.Agda} の要素に関して量化するので一つ上のレベルにあり、それ自身では小さな複製をもたない。これは安定なので (`stableHoldsAt`{.Agda})、記述原理が導く安定命題リサイズがこの複製 `copyAt`{.Agda} を与える。

`-- perf:` `ls`{.Agda} は封じた最小の順序数の構成であり、段階の上界 `γ`{.Agda} が探索を展開することはない。
<!--/-->

```agda
  opaque
    ls : (n : ℕ) → LeastOrd (HoldsAt n)
    ls n = leastOrd (HoldsAt n) (copyAt n) (map♯ from (counted n))
```

<!--en-->
The helper `from`{.Agda} supplies the existence hypothesis of `leastOrd`{.Agda}: it turns a code into an ordinal at which the property holds.
<!--zh-->
辅助函数 `from`{.Agda} 提供 `leastOrd`{.Agda} 的存在性假设：它把一个码变成使该性质成立的序数。
<!--ja-->
補助関数 `from`{.Agda} は `leastOrd`{.Agda} の存在の仮定を与える。符号を、その性質が成り立つ順序数に変える。
<!--/-->

```agda
      where
      from : Σ[ F ∶ S ] InjCode F (hullStep n) κ
           → Σ[ α ∶ V♯ ] (IsOrd α × ⟨ HoldsAt n α ⟩♯)
```

<!--en-->
Given a code `F`{.Agda}, the stage index of the constructible set `F`{.Agda} is an ordinal (`stage-ord`{.Agda}) whose stage contains `F`{.Agda} (`stage-mem`{.Agda}). The property therefore holds there, with `F`{.Agda} and its code as witnesses. The helper is applied under `map♯`{.Agda} to the sheaf existential `counted n`{.Agda}.
<!--zh-->
给定码 `F`{.Agda}，可构造集合 `F`{.Agda} 的层索引是一个序数 (`stage-ord`{.Agda})，它的层含有 `F`{.Agda} (`stage-mem`{.Agda})。所以该性质在那里成立，以 `F`{.Agda} 及其码为见证。这个辅助函数在 `map♯`{.Agda} 之下作用于层化存在量化 `counted n`{.Agda}。
<!--ja-->
符号 `F`{.Agda} が与えられたとき、構成可能集合 `F`{.Agda} の段階の添字は順序数であり (`stage-ord`{.Agda})、その段階は `F`{.Agda} を含む (`stage-mem`{.Agda})。したがって性質はそこで成り立ち、`F`{.Agda} とその符号が証人となる。この補助関数は `map♯`{.Agda} の下で、層化存在量化 `counted n`{.Agda} に適用される。
<!--/-->

```agda
      from (F , code) = stage (F .fst) (F .snd) , stage-ord (F .fst) (F .snd)
        , ∣ F , stage-mem (F .fst) (F .snd) , code ∣♯
```

<!--en-->
**Construction** (`γ`{.Agda} `oγ`{.Agda} `bnd-in`{.Agda}) The least stages `ls n`{.Agda} form a family indexed by the natural numbers lifted to level `ℓ`{.Agda}. A small family of ordinals has a bounding ordinal (`boundingOrd`{.Agda}), which gives the three constructions.

- `γ`{.Agda} is an ordinal above every `ls n`{.Agda}.
- `oγ`{.Agda} says that `γ`{.Agda} is an ordinal.
- `bnd-in`{.Agda} says that `ls n`{.Agda} belongs to `γ`{.Agda} for every `n`{.Agda}.
<!--zh-->
**构造** (`γ`{.Agda} `oγ`{.Agda} `bnd-in`{.Agda}) 各个最小层 `ls n`{.Agda} 构成以提升到等级 `ℓ`{.Agda} 的自然数为指标的族。小的序数族有上界序数 (`boundingOrd`{.Agda})，由此得到这三个构造。

- `γ`{.Agda} 是位于每个 `ls n`{.Agda} 之上的序数。
- `oγ`{.Agda} 说 `γ`{.Agda} 是序数。
- `bnd-in`{.Agda} 说对每个 `n`{.Agda}，`ls n`{.Agda} 都属于 `γ`{.Agda}。
<!--ja-->
**構成** (`γ`{.Agda} `oγ`{.Agda} `bnd-in`{.Agda}) 最小の段階 `ls n`{.Agda} は、レベル `ℓ`{.Agda} に持ち上げた自然数で添字づけられた族をなす。順序数の小さな族には上界順序数があり (`boundingOrd`{.Agda})、そこから三つの構成が得られる。

- `γ`{.Agda} はすべての `ls n`{.Agda} より上にある順序数である。
- `oγ`{.Agda} は `γ`{.Agda} が順序数であることを述べる。
- `bnd-in`{.Agda} は、すべての `n`{.Agda} について `ls n`{.Agda} が `γ`{.Agda} に属することを述べる。
<!--/-->

```agda
  opaque
    γ : V♯
    γ = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst) .fst
```

<!--en-->
The proof that `γ`{.Agda} is an ordinal is the second component of the same bounding theorem.
<!--zh-->
`γ`{.Agda} 是序数的证明，是同一个上界定理的第二个分量。
<!--ja-->
`γ`{.Agda} が順序数であることの証明は、同じ上界定理の第二成分である。
<!--/-->

```agda
    oγ : IsOrd γ
    oγ = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst) .snd .fst
```

<!--en-->
The membership `ls n`{.Agda} in `γ`{.Agda} is the third component, evaluated at the lifted number.
<!--zh-->
`ls n`{.Agda} 属于 `γ`{.Agda} 是第三个分量，在提升后的数处取值。
<!--ja-->
`ls n`{.Agda} が `γ`{.Agda} に属することは第三成分であり、持ち上げた数で評価される。
<!--/-->

```agda
    bnd-in : (n : ℕ) → ls n .fst ∈ᵗ γ
    bnd-in n = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst)
                 .snd .snd (lift n)
```

<!--en-->
**Lemma** (`code-at-γ`{.Agda}) For every `n`{.Agda}, the stage `Lset γ`{.Agda} contains a code of an injection of `hullStep n`{.Agda} into `κ`{.Agda}.

**Proof** The least stage `ls n`{.Agda} satisfies `HoldsAt n`{.Agda}, so it contains a code, and `map♯`{.Agda} acts on that code. The inclusion of stages along `bnd-in n`{.Agda} (`Lset-mono`{.Agda}) moves the code from `Lset (ls n .fst)`{.Agda} to `Lset γ`{.Agda}.
<!--zh-->
**引理** (`code-at-γ`{.Agda}) 对每个 `n`{.Agda}，层 `Lset γ`{.Agda} 含有 `hullStep n`{.Agda} 到 `κ`{.Agda} 的单射的码。

**证明** 最小层 `ls n`{.Agda} 满足 `HoldsAt n`{.Agda}，所以含有一个码，`map♯`{.Agda} 作用于这个码。沿 `bnd-in n`{.Agda} 的层的包含 (`Lset-mono`{.Agda}) 把码从 `Lset (ls n .fst)`{.Agda} 移到 `Lset γ`{.Agda}。
<!--ja-->
**補題** (`code-at-γ`{.Agda}) すべての `n`{.Agda} について、段階 `Lset γ`{.Agda} は `hullStep n`{.Agda} から `κ`{.Agda} への単射の符号を含む。

**証明** 最小の段階 `ls n`{.Agda} は `HoldsAt n`{.Agda} を満たすので符号を含み、`map♯`{.Agda} がその符号に作用する。`bnd-in n`{.Agda} に沿った段階の包含 (`Lset-mono`{.Agda}) が、符号を `Lset (ls n .fst)`{.Agda} から `Lset γ`{.Agda} へ移す。
<!--/-->

```agda
  code-at-γ : (n : ℕ) → ⟨ HoldsAt n γ ⟩♯
  code-at-γ n = map♯ raise (ls n .snd .snd .fst)
    where
```

<!--en-->
The helper `raise`{.Agda} leaves the code unchanged and replaces the proof of membership in the earlier stage by a proof of membership in `Lset γ`{.Agda}.
<!--zh-->
辅助函数 `raise`{.Agda} 保持码不变，把属于较早层的证明换成属于 `Lset γ`{.Agda} 的证明。
<!--ja-->
補助関数 `raise`{.Agda} は符号を変えず、より早い段階への帰属の証明を `Lset γ`{.Agda} への帰属の証明に取り替える。
<!--/-->

```agda
    raise : Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset (ls n .fst)) × InjCode F (hullStep n) κ)
          → Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset γ) × InjCode F (hullStep n) κ)
    raise (F , h , code) = F , Lset-mono {α = γ} {β = ls n .fst} (bnd-in n) h , code
```

<!--en-->
**Construction** (`Lγ`{.Agda} `Lγ-fst`{.Agda}) The stage `Lset γ`{.Agda} is a constructible set, so it can serve as a constant in formulas and as the set of codes to choose from. The definition is sealed with `opaque`{.Agda}.

- `Lγ`{.Agda} The stage as an element of `S`{.Agda}.
- `Lγ-fst`{.Agda} Its underlying set is `Lset γ`{.Agda}.
<!--zh-->
**构造** (`Lγ`{.Agda} `Lγ-fst`{.Agda}) 层 `Lset γ`{.Agda} 是可构造集合，所以它可以充当公式中的常元，也可以充当供选取的码的集合。该定义用 `opaque`{.Agda} 封装。

- `Lγ`{.Agda} 作为 `S`{.Agda} 的元素的这一层。
- `Lγ-fst`{.Agda} 说它的底层集合是 `Lset γ`{.Agda}。
<!--ja-->
**構成** (`Lγ`{.Agda} `Lγ-fst`{.Agda}) 段階 `Lset γ`{.Agda} は構成可能集合であり、論理式の定数として、また選択の元となる符号の集合として使える。定義は `opaque`{.Agda} で封じられる。

- `Lγ`{.Agda} `S`{.Agda} の要素としての段階である。
- `Lγ-fst`{.Agda} は、その基礎となる集合が `Lset γ`{.Agda} であることを述べる。
<!--/-->

```agda
  opaque
    Lγ : S
    Lγ = LsetS γ oγ

    Lγ-fst : Lγ .fst ≡ Lset γ
    Lγ-fst = refl
```

<!--en-->
### Collecting the codes in a table

We can now choose codes uniformly. A table will list, for every `n`{.Agda}, the least code in the canonical well-ordering of `Lset γ`{.Agda} for the step number `n`{.Agda}. To say that a code belongs to the step number `n`{.Agda} inside `L`, we use the iteration as a set.

**Construction** (`Iter`{.Agda} `Iter-in`{.Agda} `Iter-out`{.Agda}) The iteration `It.iter`{.Agda} becomes a set of `L`, sealed with `opaque`{.Agda}.

- `Iter`{.Agda} The set of the pairs of a numeral and the corresponding step.
- `Iter-in`{.Agda} The pair of the numeral `# n`{.Agda} and the step `hullStep n`{.Agda} belongs to it.
- `Iter-out`{.Agda} Conversely, every member is such a pair, in the sense of a sheaf existential.
<!--zh-->
### 把码收集成表

现在可以统一地选取码。一张表将为每个 `n`{.Agda} 列出：在 `Lset γ`{.Agda} 的典范良序中，第 `n`{.Agda} 步的最小的码。为了在 `L` 内部说一个码属于第 `n`{.Agda} 步，我们把迭代当作集合使用。

**构造** (`Iter`{.Agda} `Iter-in`{.Agda} `Iter-out`{.Agda}) 迭代 `It.iter`{.Agda} 成为 `L` 的集合，用 `opaque`{.Agda} 封装。

- `Iter`{.Agda} 由数码与对应的一步所成的有序对组成的集合。
- `Iter-in`{.Agda} 说数码 `# n`{.Agda} 与第 `n`{.Agda} 步 `hullStep n`{.Agda} 所成的有序对属于它。
- `Iter-out`{.Agda} 说反过来，它的每个元素都是这样的有序对，以层化存在量化的形式。
<!--ja-->
### 符号を表にまとめる

これで符号を一様に選べる。表は、各 `n`{.Agda} について、`Lset γ`{.Agda} の正準整列順序で最小の、第 `n`{.Agda} ステップの符号を並べる。ある符号が第 `n`{.Agda} ステップに属することを `L` の内部で述べるために、反復を集合として使う。

**構成** (`Iter`{.Agda} `Iter-in`{.Agda} `Iter-out`{.Agda}) 反復 `It.iter`{.Agda} は `L` の集合となり、`opaque`{.Agda} で封じられる。

- `Iter`{.Agda} 数項と対応するステップの順序対からなる集合である。
- `Iter-in`{.Agda} は、数項 `# n`{.Agda} とステップ `hullStep n`{.Agda} の順序対がそれに属することを述べる。
- `Iter-out`{.Agda} は逆に、その要素がどれもそのような順序対であることを、層化存在量化の意味で述べる。
<!--/-->

```agda
  opaque
    Iter : S
    Iter = It.iter
```

<!--en-->
The reading `Iter-in`{.Agda} says that the pair of the numeral `# n`{.Agda} and the step `hullStep n`{.Agda} belongs to `Iter`{.Agda}.
<!--zh-->
读法 `Iter-in`{.Agda} 说数码 `# n`{.Agda} 与第 `n`{.Agda} 步 `hullStep n`{.Agda} 所成的有序对属于 `Iter`{.Agda}。
<!--ja-->
読み `Iter-in`{.Agda} は、数項 `# n`{.Agda} とステップ `hullStep n`{.Agda} の順序対が `Iter`{.Agda} に属することを述べる。
<!--/-->

```agda
    Iter-in : (n : ℕ) → pr (# n) ((hullStep n) .fst) ∈ᵗ Iter .fst
    Iter-in = It.iter-in
```

<!--en-->
The reading `Iter-out`{.Agda} is the converse, in the sense of a sheaf existential: every member of `Iter`{.Agda} is such a pair for some `n`{.Agda}.
<!--zh-->
读法 `Iter-out`{.Agda} 是其逆，以层化存在量化的形式：`Iter`{.Agda} 的每个元素对某个 `n`{.Agda} 都是这样的有序对。
<!--ja-->
読み `Iter-out`{.Agda} はその逆であり、層化存在量化の意味で、`Iter`{.Agda} のどの要素もある `n`{.Agda} についてのそのような順序対である。
<!--/-->

```agda
    Iter-out : (y : S) → y .fst ∈ᵗ Iter .fst
             → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ pr (# n) ((hullStep n) .fst)) ∥♯[ ℓ ]
    Iter-out = It.iter-out
```

<!--en-->
**Definition** (`TabWit`{.Agda}) For a code `F`{.Agda} and a number `n`{.Agda} of `S`{.Agda}, the type `TabWit F n`{.Agda} says that `F`{.Agda} lies in the stage `Lset γ`{.Agda} and that, as a sheaf existential, some `Zn`{.Agda} is related to `n`{.Agda} by `Iter`{.Agda} and `F`{.Agda} is a code of an injection of `Zn`{.Agda} into `κ`{.Agda}.
<!--zh-->
**定义** (`TabWit`{.Agda}) 对码 `F`{.Agda} 与 `S`{.Agda} 的数 `n`{.Agda}，类型 `TabWit F n`{.Agda} 说：`F`{.Agda} 属于层 `Lset γ`{.Agda}，并且以层化存在量化的形式，某个 `Zn`{.Agda} 通过 `Iter`{.Agda} 与 `n`{.Agda} 相联系，而 `F`{.Agda} 是 `Zn`{.Agda} 到 `κ`{.Agda} 的单射的码。
<!--ja-->
**定義** (`TabWit`{.Agda}) 符号 `F`{.Agda} と `S`{.Agda} の数 `n`{.Agda} について、型 `TabWit F n`{.Agda} は、`F`{.Agda} が段階 `Lset γ`{.Agda} に属し、層化存在量化として、ある `Zn`{.Agda} が `Iter`{.Agda} によって `n`{.Agda} に結ばれ、`F`{.Agda} が `Zn`{.Agda} から `κ`{.Agda} への単射の符号であることを述べる。
<!--/-->

```agda
  TabWit : (F n : S) → Type (ℓ-suc ℓ)
  TabWit F n = (F .fst ∈ᵗ Lset γ) × ∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode F Zn κ) ∥♯[ ℓ ]
```

<!--en-->
**Definition** (`TabP`{.Agda}) The same condition as a truth value of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda}: the conjunction `_∧̃_`{.Agda} of membership in `Lset γ`{.Agda} with the null sheaf existential.
<!--zh-->
**定义** (`TabP`{.Agda}) 同一条件，作为 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的真值：属于 `Lset γ`{.Agda} 与零化的层化存在量化的合取 `_∧̃_`{.Agda}。
<!--ja-->
**定義** (`TabP`{.Agda}) 同じ条件を `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値として表したもの。`Lset γ`{.Agda} への帰属と零化的な層化存在量化の連言 `_∧̃_`{.Agda} である。
<!--/-->

```agda
  TabP : (F n : S) → hProp♯ ℓ (ℓ-suc ℓ)
  TabP F n = (F .fst ∈ Lset γ)
           ∧̃ (∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode F Zn κ) ∥♯ₚ[ ℓ ] , null∥∥♯ _)
```

<!--en-->
**Construction** (`tabBody`{.Agda}) The formula says that `F`{.Agda} belongs to the constant `Lγ`{.Agda}, and that some `Zn`{.Agda} meets two conditions. The first is that `Iter`{.Agda} relates `n`{.Agda} to `Zn`{.Agda}, which the application atom `appC`{.Agda} expresses. The second is that `F`{.Agda} is a code of an injection of `Zn`{.Agda} into `κ`{.Agda}, which the formula `injFo`{.Agda} expresses.
<!--zh-->
**构造** (`tabBody`{.Agda}) 这条公式说：`F`{.Agda} 属于常元 `Lγ`{.Agda}，并且某个 `Zn`{.Agda} 满足两个条件。第一，`Iter`{.Agda} 把 `n`{.Agda} 与 `Zn`{.Agda} 相联系，这由作用原子 `appC`{.Agda} 表达。第二，`F`{.Agda} 是 `Zn`{.Agda} 到 `κ`{.Agda} 的单射的码，这由公式 `injFo`{.Agda} 表达。
<!--ja-->
**構成** (`tabBody`{.Agda}) この論理式は、`F`{.Agda} が定数 `Lγ`{.Agda} に属し、ある `Zn`{.Agda} が二つの条件を満たすことを述べる。第一に、`Iter`{.Agda} が `n`{.Agda} を `Zn`{.Agda} に結ぶ。これは適用原子 `appC`{.Agda} が表す。第二に、`F`{.Agda} が `Zn`{.Agda} から `κ`{.Agda} への単射の符号である。これは論理式 `injFo`{.Agda} が表す。
<!--/-->

```agda
  opaque
    tabBody : Formula S 3
    tabBody = (var i1 ∈̇ con Lγ) ∧̇ ∃̇ (appC Iter i1 i0 ∧̇ injFo κ i2 i0)
```

<!--en-->
**Construction** (`tab-read`{.Agda} `tab-fill`{.Agda}) The formula expresses `TabWit`{.Agda}.

- `tab-read`{.Agda} A satisfied formula gives `TabWit F n`{.Agda}. The membership is transported along `Lγ-fst`{.Agda}, and the application and injection parts are read by `appC-adequate`{.Agda} and `InjFo.read`{.Agda}.
- `tab-fill`{.Agda} The converse, which runs the same conversions in the opposite direction.
<!--zh-->
**构造** (`tab-read`{.Agda} `tab-fill`{.Agda}) 这条公式表达 `TabWit`{.Agda}。

- `tab-read`{.Agda} 说被满足的公式给出 `TabWit F n`{.Agda}。成员关系沿 `Lγ-fst`{.Agda} 传输，作用部分与单射部分分别由 `appC-adequate`{.Agda} 与 `InjFo.read`{.Agda} 读出。
- `tab-fill`{.Agda} 是其逆，沿相反方向进行同样的转换。
<!--ja-->
**構成** (`tab-read`{.Agda} `tab-fill`{.Agda}) この論理式は `TabWit`{.Agda} を表す。

- `tab-read`{.Agda} は、充足された論理式が `TabWit F n`{.Agda} を与えることを述べる。帰属は `Lγ-fst`{.Agda} に沿って輸送され、適用の部分と単射の部分は、それぞれ `appC-adequate`{.Agda} と `InjFo.read`{.Agda} で読まれる。
- `tab-fill`{.Agda} はその逆であり、同じ変換を逆向きに行う。
<!--/-->

```agda
    tab-read : (F n q : S) → ⟨ (n ∷ F ∷ q ∷ []) ⊨ tabBody ⟩♯ → TabWit F n
    tab-read F n q (hF , h) = subst (λ w → F .fst ∈ᵗ w) Lγ-fst hF
      , map♯ (λ { (Zn , hI , hc) → Zn
          , subst ⟨_⟩♯ (appC-adequate Iter i1 i0 (Zn ∷ n ∷ F ∷ q ∷ [])) hI
          , InjFo.read κ i2 i0 (Zn ∷ n ∷ F ∷ q ∷ []) hc }) h
```

<!--en-->
For `tab-fill`{.Agda}, the membership is transported back along `Lγ-fst`{.Agda}, and `InjFo.fill`{.Agda} takes the place of `InjFo.read`{.Agda}.
<!--zh-->
对 `tab-fill`{.Agda}，成员关系沿 `Lγ-fst`{.Agda} 传输回去，`InjFo.fill`{.Agda} 代替 `InjFo.read`{.Agda}。
<!--ja-->
`tab-fill`{.Agda} では、帰属が `Lγ-fst`{.Agda} に沿って輸送し戻され、`InjFo.read`{.Agda} の代わりに `InjFo.fill`{.Agda} が使われる。
<!--/-->

```agda
    tab-fill : (F n q : S) → TabWit F n → ⟨ (n ∷ F ∷ q ∷ []) ⊨ tabBody ⟩♯
    tab-fill F n q (hF , h) = subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) hF
      , map♯ (λ { (Zn , hI , hc) → Zn
          , subst ⟨_⟩♯ (sym (appC-adequate Iter i1 i0 (Zn ∷ n ∷ F ∷ q ∷ []))) hI
          , InjFo.fill κ i2 i0 (Zn ∷ n ∷ F ∷ q ∷ []) hc }) h
```

<!--en-->
**Construction** (`TableGraph`{.Agda} `Gt`{.Agda})

- `TableGraph`{.Agda} The module `Relation`{.Agda} carves a relation from the product of the stage `Lγ`{.Agda} and `ωʟ`{.Agda}, with the formula `tabBody`{.Agda} and the truth value `TabP`{.Agda}. As before, the carving is a separation, so it spends the description principle through `hasSeparationL`{.Agda}.
- `Gt`{.Agda} The relation itself. It contains the pairs of a code `F`{.Agda} in the stage and a number `n`{.Agda} for which `TabP F n`{.Agda} holds, that is, the pairs for which `F`{.Agda} codes an injection of the step number `n`{.Agda}.
<!--zh-->
**构造** (`TableGraph`{.Agda} `Gt`{.Agda})

- `TableGraph`{.Agda} 模块 `Relation`{.Agda} 以公式 `tabBody`{.Agda} 和真值 `TabP`{.Agda}，从层 `Lγ`{.Agda} 与 `ωʟ`{.Agda} 的乘积中截出一个关系。同前，这个截取是一次分离，所以通过 `hasSeparationL`{.Agda} 用到描述原理。
- `Gt`{.Agda} 关系本身。它含有这样的有序对：层中的码 `F`{.Agda} 与满足 `TabP F n`{.Agda} 的数 `n`{.Agda}，也就是 `F`{.Agda} 编码第 `n`{.Agda} 步的单射的那些对。
<!--ja-->
**構成** (`TableGraph`{.Agda} `Gt`{.Agda})

- `TableGraph`{.Agda} モジュール `Relation`{.Agda} が、論理式 `tabBody`{.Agda} と真理値 `TabP`{.Agda} によって、段階 `Lγ`{.Agda} と `ωʟ`{.Agda} の積から関係を切り出す。先と同様に、切り出しは分出なので、`hasSeparationL`{.Agda} を通じて記述原理を使う。
- `Gt`{.Agda} 関係そのものである。それは、段階の符号 `F`{.Agda} と、`TabP F n`{.Agda} を満たす数 `n`{.Agda} の対、すなわち `F`{.Agda} が第 `n`{.Agda} ステップの単射を符号化している対を含む。
<!--/-->

```agda
  private module TableGraph = Relation Lγ ωʟ tabBody TabP tab-read tab-fill

  Gt : S
  Gt = TableGraph.rel
```

<!--en-->
**Lemma** (`Gt-in`{.Agda}) A code `F`{.Agda} in the stage, which codes an injection of `Zn`{.Agda} into `κ`{.Agda} where `Iter`{.Agda} relates `n`{.Agda} to `Zn`{.Agda}, is related to `n`{.Agda} by `Gt`{.Agda}. This is `into`{.Agda} of the relation.
<!--zh-->
**引理** (`Gt-in`{.Agda}) 层中的码 `F`{.Agda}，若编码 `Zn`{.Agda} 到 `κ`{.Agda} 的单射，而 `Iter`{.Agda} 把 `n`{.Agda} 与 `Zn`{.Agda} 相联系，则 `Gt`{.Agda} 把它与 `n`{.Agda} 相联系。这是该关系的 `into`{.Agda}。
<!--ja-->
**補題** (`Gt-in`{.Agda}) 段階にある符号 `F`{.Agda} が `Zn`{.Agda} から `κ`{.Agda} への単射を符号化し、`Iter`{.Agda} が `n`{.Agda} を `Zn`{.Agda} に結ぶなら、`F`{.Agda} は `Gt`{.Agda} で `n`{.Agda} に結ばれる。これは関係の `into`{.Agda} である。
<!--/-->

```agda
  Gt-in : (F n Zn : S) → F .fst ∈ᵗ Lset γ → n .fst ∈ᵗ ωʟ .fst
        → Holds Iter n Zn → InjCode F Zn κ → Holds Gt F n
  Gt-in F n Zn hF hn hI code = TableGraph.into F n
    (subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) hF) hn (hF , ∣ Zn , hI , code ∣♯)
```

<!--en-->
**Lemma** (`Gt-out`{.Agda}) Conversely, a pair in `Gt`{.Agda} gives `TabWit F n`{.Agda}. This is `TableGraph.pair-out`{.Agda} of the relation.
<!--zh-->
**引理** (`Gt-out`{.Agda}) 反过来，`Gt`{.Agda} 中的有序对给出 `TabWit F n`{.Agda}。这是该关系的 `TableGraph.pair-out`{.Agda}。
<!--ja-->
**補題** (`Gt-out`{.Agda}) 逆に、`Gt`{.Agda} の対は `TabWit F n`{.Agda} を与える。これは関係の `TableGraph.pair-out`{.Agda} である。
<!--/-->

```agda
  Gt-out : (F n : S) → Holds Gt F n → TabWit F n
  Gt-out = TableGraph.pair-out
```

<!--en-->
**Lemma** (`have-code`{.Agda}) Every `n`{.Agda} of `ωʟ`{.Agda} has a code related to it by `Gt`{.Agda}, as a sheaf existential.

**Proof** An element of `ωʟ`{.Agda} is a numeral, in the sense of a sheaf existential (`It.ω-num`{.Agda}), and the goal is a null proposition, so `bind♯`{.Agda} opens it.
<!--zh-->
**引理** (`have-code`{.Agda}) `ωʟ`{.Agda} 的每个 `n`{.Agda}，都有被 `Gt`{.Agda} 与它相联系的码，以层化存在量化的形式。

**证明** `ωʟ`{.Agda} 的元素是数码，这在层化存在量化的意义下成立 (`It.ω-num`{.Agda})，而目标是零化命题，所以 `bind♯`{.Agda} 将它打开。
<!--ja-->
**補題** (`have-code`{.Agda}) `ωʟ`{.Agda} のすべての `n`{.Agda} は、層化存在量化として、`Gt`{.Agda} で結ばれる符号をもつ。

**証明** `ωʟ`{.Agda} の要素は数項であり、それは層化存在量化の意味で成り立つ (`It.ω-num`{.Agda})。目標は零化命題なので、`bind♯`{.Agda} がそれを開く。
<!--/-->

```agda
  have-code : (n : S) → n .fst ∈ᵗ ωʟ .fst → ∥ Σ[ F ∶ S ] Holds Gt F n ∥♯[ ℓ ]
  have-code n hn = bind♯ (It.ω-num n hn) at
    where
```

<!--en-->
For a numeral `n`{.Agda} equal to `# k`{.Agda}, the step `hullStep k`{.Agda} has a code in the stage `Lset γ`{.Agda} by `code-at-γ`{.Agda}, and `map♯`{.Agda} acts on it.
<!--zh-->
对等于 `# k`{.Agda} 的数码 `n`{.Agda}，由 `code-at-γ`{.Agda}，第 `k`{.Agda} 步 `hullStep k`{.Agda} 在层 `Lset γ`{.Agda} 中有码，`map♯`{.Agda} 作用于它。
<!--ja-->
`# k`{.Agda} に等しい数項 `n`{.Agda} について、`code-at-γ`{.Agda} により、ステップ `hullStep k`{.Agda} は段階 `Lset γ`{.Agda} に符号をもち、`map♯`{.Agda} がそれに作用する。
<!--/-->

```agda
    at : It.Num n → ∥ Σ[ F ∶ S ] Holds Gt F n ∥♯[ ℓ ]
    at (k , qk) = map♯
      (λ { (F , hF , code) → F
```

<!--en-->
The code is related to `n`{.Agda} by `Gt-in`{.Agda}. The relation of `n`{.Agda} to `hullStep k`{.Agda} in `Iter`{.Agda} comes from `Iter-in`{.Agda}, transported along the equation of `n`{.Agda} with the numeral.
<!--zh-->
码由 `Gt-in`{.Agda} 与 `n`{.Agda} 相联系。`Iter`{.Agda} 中 `n`{.Agda} 与 `hullStep k`{.Agda} 的关系来自 `Iter-in`{.Agda}，沿 `n`{.Agda} 与数码的等式传输。
<!--ja-->
符号は `Gt-in`{.Agda} によって `n`{.Agda} に結ばれる。`Iter`{.Agda} における `n`{.Agda} と `hullStep k`{.Agda} の関係は `Iter-in`{.Agda} から得られ、`n`{.Agda} と数項の等式に沿って輸送される。
<!--/-->

```agda
         , Gt-in F n (hullStep k) hF hn
             (subst (λ w → pr w ((hullStep k) .fst) ∈ᵗ Iter .fst) (cong (λ p → p .fst) qk) (Iter-in k)) code })
      (code-at-γ k)
```

<!--en-->
**Construction** (`Tb`{.Agda}) We apply `LeastPre`{.Agda} to the stage `γ`{.Agda}, the graph `Gt`{.Agda}, the set `ωʟ`{.Agda} of numbers to be coded and the stage `Lγ`{.Agda} as the set of codes. The hypotheses are that the values of `Gt`{.Agda} lie in `Lγ`{.Agda} (`Gt-out`{.Agda}), that the members of `Lγ`{.Agda} lie in `Lset γ`{.Agda}, and `have-code`{.Agda}. The module selects, for each number, the least code in the canonical well-ordering of `Lset γ`{.Agda}.
<!--zh-->
**构造** (`Tb`{.Agda}) 我们把 `LeastPre`{.Agda} 用于层 `γ`{.Agda}、图 `Gt`{.Agda}、待编码的数的集合 `ωʟ`{.Agda}，以及作为码的集合的层 `Lγ`{.Agda}。假设是：`Gt`{.Agda} 的值属于 `Lγ`{.Agda} (`Gt-out`{.Agda})，`Lγ`{.Agda} 的元素属于 `Lset γ`{.Agda}，以及 `have-code`{.Agda}。该模块为每个数，在 `Lset γ`{.Agda} 的典范良序中选出最小的码。
<!--ja-->
**構成** (`Tb`{.Agda}) `LeastPre`{.Agda} を、段階 `γ`{.Agda}、グラフ `Gt`{.Agda}、符号化される数の集合 `ωʟ`{.Agda}、符号の集合としての段階 `Lγ`{.Agda} に適用する。仮定は、`Gt`{.Agda} の値が `Lγ`{.Agda} に入ること (`Gt-out`{.Agda})、`Lγ`{.Agda} の要素が `Lset γ`{.Agda} に入ること、そして `have-code`{.Agda} である。このモジュールは各数について、`Lset γ`{.Agda} の正準整列順序で最小の符号を選ぶ。
<!--/-->

```agda
  module Tb = LeastPre γ oγ Gt ωʟ Lγ
    (λ F n h → subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) (Gt-out F n h .fst))
    (λ F hF → subst (λ w → F .fst ∈ᵗ w) Lγ-fst hF)
    have-code
    using ( T; fn; T-in; T-out; fn-holds )
```

<!--en-->
**Construction** (`Te`{.Agda} `eS`{.Agda})

- `Te`{.Agda} The table of the pairs of a number and its selected code.
- `eS`{.Agda} The element `eS n m`{.Agda} is the selected code of the step number `n`{.Agda}.
<!--zh-->
**构造** (`Te`{.Agda} `eS`{.Agda})

- `Te`{.Agda} 数与它被选出的码所成有序对的表。
- `eS`{.Agda} 元素 `eS n m`{.Agda} 是第 `n`{.Agda} 步被选出的码。
<!--ja-->
**構成** (`Te`{.Agda} `eS`{.Agda})

- `Te`{.Agda} 数とその選ばれた符号の順序対の表である。
- `eS`{.Agda} 要素 `eS n m`{.Agda} は第 `n`{.Agda} ステップについて選ばれた符号である。
<!--/-->

```agda
  Te : S
  Te = Tb.T

  eS : (n : S) → n .fst ∈ᵗ ωʟ .fst → S
  eS = Tb.fn
```

<!--en-->
**Construction** (`Te-in`{.Agda} `Te-out`{.Agda}) The table contains exactly the pairs of a number and its selected code.

- `Te-in`{.Agda} The pair of `n`{.Agda} and `eS n m`{.Agda} belongs to `Te`{.Agda}.
- `Te-out`{.Agda} A pair of `n`{.Agda} and `F`{.Agda} in `Te`{.Agda} forces `n`{.Agda} to be in `ωʟ`{.Agda} and `F`{.Agda} to be the selected code.
<!--zh-->
**构造** (`Te-in`{.Agda} `Te-out`{.Agda}) 表恰好含有数与它被选出的码所成的有序对。

- `Te-in`{.Agda} 说 `n`{.Agda} 与 `eS n m`{.Agda} 所成的有序对属于 `Te`{.Agda}。
- `Te-out`{.Agda} 说 `Te`{.Agda} 中 `n`{.Agda} 与 `F`{.Agda} 的有序对迫使 `n`{.Agda} 属于 `ωʟ`{.Agda}，且 `F`{.Agda} 是被选出的码。
<!--ja-->
**構成** (`Te-in`{.Agda} `Te-out`{.Agda}) 表は、数とその選ばれた符号の順序対をちょうど含む。

- `Te-in`{.Agda} は、`n`{.Agda} と `eS n m`{.Agda} の順序対が `Te`{.Agda} に属することを述べる。
- `Te-out`{.Agda} は、`Te`{.Agda} にある `n`{.Agda} と `F`{.Agda} の順序対が、`n`{.Agda} が `ωʟ`{.Agda} に属し、`F`{.Agda} が選ばれた符号であることを強いると述べる。
<!--/-->

```agda
  Te-in : (n : S) (m : n .fst ∈ᵗ ωʟ .fst) → pr (n .fst) ((eS n m) .fst) ∈ᵗ Te .fst
  Te-in = Tb.T-in

  Te-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Te .fst
         → Σ[ m ∶ n .fst ∈ᵗ ωʟ .fst ] (F .fst ≡ (eS n m) .fst)
  Te-out = Tb.T-out
```

<!--en-->
**Lemma** (`e-wit`{.Agda}) The selected code `eS n m`{.Agda} is a code of an injection into `κ`{.Agda} of some `Zn`{.Agda} that `Iter`{.Agda} relates to `n`{.Agda}, as a sheaf existential. This is the second component of `Gt-out`{.Agda}, applied to the property `Tb.fn-holds`{.Agda} of the selection.
<!--zh-->
**引理** (`e-wit`{.Agda}) 被选出的码 `eS n m`{.Agda}，对某个被 `Iter`{.Agda} 与 `n`{.Agda} 相联系的 `Zn`{.Agda}，是到 `κ`{.Agda} 的单射的码，以层化存在量化的形式。这是 `Gt-out`{.Agda} 的第二个分量，作用于选取的性质 `Tb.fn-holds`{.Agda}。
<!--ja-->
**補題** (`e-wit`{.Agda}) 選ばれた符号 `eS n m`{.Agda} は、層化存在量化として、`Iter`{.Agda} が `n`{.Agda} に結ぶある `Zn`{.Agda} から `κ`{.Agda} への単射の符号である。これは `Gt-out`{.Agda} の第二成分を、選択の性質 `Tb.fn-holds`{.Agda} に適用したものである。
<!--/-->

```agda
  e-wit : (n : S) (m : n .fst ∈ᵗ ωʟ .fst)
        → ∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode (eS n m) Zn κ) ∥♯[ ℓ ]
  e-wit n m = Gt-out (eS n m) n (Tb.fn-holds n m) .snd
```

<!--en-->
**Lemma** (`e-code`{.Agda}) For every natural number `k`{.Agda}, the selected code `eS (nn k) (#∈ω k)`{.Agda} is a code of an injection of the step `hullStep k`{.Agda} into `κ`{.Agda}, with no truncation left.

**Proof** The statement `InjCode F (hullStep k) κ`{.Agda} is a null proposition (`nullInjCode`{.Agda}), so `rec♯`{.Agda} opens the sheaf existential `e-wit`{.Agda}, which gives a set `Zn`{.Agda} related to `nn k`{.Agda} by `Iter`{.Agda} such that `F`{.Agda} codes an injection of `Zn`{.Agda}.
<!--zh-->
**引理** (`e-code`{.Agda}) 对每个自然数 `k`{.Agda}，被选出的码 `eS (nn k) (#∈ω k)`{.Agda} 是第 `k`{.Agda} 步 `hullStep k`{.Agda} 到 `κ`{.Agda} 的单射的码，不再带截断。

**证明** 命题 `InjCode F (hullStep k) κ`{.Agda} 是零化命题 (`nullInjCode`{.Agda})，所以 `rec♯`{.Agda} 打开层化存在量化 `e-wit`{.Agda}，得到被 `Iter`{.Agda} 与 `nn k`{.Agda} 相联系的集合 `Zn`{.Agda}，使 `F`{.Agda} 编码 `Zn`{.Agda} 的单射。
<!--ja-->
**補題** (`e-code`{.Agda}) すべての自然数 `k`{.Agda} について、選ばれた符号 `eS (nn k) (#∈ω k)`{.Agda} は、ステップ `hullStep k`{.Agda} から `κ`{.Agda} への単射の符号であり、切り詰めは残らない。

**証明** 主張 `InjCode F (hullStep k) κ`{.Agda} は零化命題なので (`nullInjCode`{.Agda})、`rec♯`{.Agda} が層化存在量化 `e-wit`{.Agda} を開く。すると `Iter`{.Agda} によって `nn k`{.Agda} に結ばれる集合 `Zn`{.Agda} が得られ、`F`{.Agda} は `Zn`{.Agda} の単射を符号化する。
<!--/-->

```agda
  e-code : (k : ℕ) → InjCode (eS (nn k) (#∈ω k)) (hullStep k) κ
  e-code k = rec♯ (InjCode F (hullStep k) κ , isPropInjCode F (hullStep k) κ)
    (nullInjCode F (hullStep k) κ) read (e-wit (nn k) (#∈ω k))
```

<!--en-->
The abbreviation `F`{.Agda} stands for the selected code.
<!--zh-->
记号 `F`{.Agda} 代表被选出的码。
<!--ja-->
記号 `F`{.Agda} は選ばれた符号を表す。
<!--/-->

```agda
    where
    F : S
    F = eS (nn k) (#∈ω k)
```

<!--en-->
The helper `read`{.Agda} receives such a set `Zn`{.Agda}. The goal is still a null proposition, so a second `rec♯`{.Agda} opens `Iter-out`{.Agda}, applied to the pair of `nn k`{.Agda} and `Zn`{.Agda}, which belongs to `Iter`{.Agda}.
<!--zh-->
辅助函数 `read`{.Agda} 接收这样的集合 `Zn`{.Agda}。目标仍是零化命题，所以第二个 `rec♯`{.Agda} 打开 `Iter-out`{.Agda}，它作用于 `nn k`{.Agda} 与 `Zn`{.Agda} 所成的、属于 `Iter`{.Agda} 的有序对。
<!--ja-->
補助関数 `read`{.Agda} はそのような集合 `Zn`{.Agda} を受け取る。目標はまだ零化命題なので、二つ目の `rec♯`{.Agda} が `Iter-out`{.Agda} を開く。これは、`Iter`{.Agda} に属する `nn k`{.Agda} と `Zn`{.Agda} の順序対に適用される。
<!--/-->

```agda
    read : Σ[ Zn ∶ S ] (Holds Iter (nn k) Zn × InjCode F Zn κ) → InjCode F (hullStep k) κ
    read (Zn , hI , code) = rec♯ (InjCode F (hullStep k) κ , isPropInjCode F (hullStep k) κ)
      (nullInjCode F (hullStep k) κ) at
      (Iter-out (prʟ (nn k) Zn) (subst (λ w → w ∈ᵗ Iter .fst) (sym (prʟ-fst (nn k) Zn)) hI))
```

<!--en-->
The pair has the form of a numeral `k'`{.Agda} and the step `hullStep k'`{.Agda}, which the helper `at`{.Agda} uses to replace `Zn`{.Agda} by `hullStep k`{.Agda}.
<!--zh-->
这个对的形式是数码 `k'`{.Agda} 与第 `k'`{.Agda} 步 `hullStep k'`{.Agda}，辅助函数 `at`{.Agda} 用它把 `Zn`{.Agda} 换成 `hullStep k`{.Agda}。
<!--ja-->
この対は、数項 `k'`{.Agda} とステップ `hullStep k'`{.Agda} の形をしており、補助関数 `at`{.Agda} はこれを使って `Zn`{.Agda} を `hullStep k`{.Agda} に取り替える。
<!--/-->

```agda
      where
      at : Σ[ k' ∶ ℕ ] ((prʟ (nn k) Zn) .fst ≡ pr (# k') ((hullStep k') .fst))
         → InjCode F (hullStep k) κ
```

<!--en-->
The lemma `injcode-resp`{.Agda} transports a code along equalities of its graph and of its domain. The graph is unchanged, and the domain equation chains the identification of `Zn`{.Agda} with `hullStep k'`{.Agda} with the equality `k' ≡ k`{.Agda}, which is `#-inj`{.Agda} applied to the first part of `ee`{.Agda}.
<!--zh-->
引理 `injcode-resp`{.Agda} 沿图的等式与定义域的等式传输码。图保持不变，定义域的等式把 `Zn`{.Agda} 与 `hullStep k'`{.Agda} 的认同同等式 `k' ≡ k`{.Agda} 串起来，后者是对 `ee`{.Agda} 的第一部分使用 `#-inj`{.Agda} 的结果。
<!--ja-->
補題 `injcode-resp`{.Agda} は、符号をそのグラフの等式と定義域の等式に沿って輸送する。グラフは変わらず、定義域の等式は、`Zn`{.Agda} と `hullStep k'`{.Agda} の同一視を等式 `k' ≡ k`{.Agda} とつなぐ。等式 `k' ≡ k`{.Agda} は `ee`{.Agda} の第一の部分に `#-inj`{.Agda} を適用して得られる。
<!--/-->

```agda
      at (k' , q) = injcode-resp F F Zn (hullStep k) κ refl
        (ee .snd ∙ cong (λ j → (hullStep j) .fst) (sym (#-inj k k' (ee .fst)))) code
```

<!--en-->
The equation `ee`{.Agda} comes from `pr-inj`{.Agda}: the pair of `nn k`{.Agda} and `Zn`{.Agda} equals the pair of `# k'`{.Agda} and `hullStep k'`{.Agda}, so the numerals and the second components agree.
<!--zh-->
等式 `ee`{.Agda} 来自 `pr-inj`{.Agda}：`nn k`{.Agda} 与 `Zn`{.Agda} 所成的对等于 `# k'`{.Agda} 与 `hullStep k'`{.Agda} 所成的对，所以数码与第二分量都一致。
<!--ja-->
等式 `ee`{.Agda} は `pr-inj`{.Agda} から得られる。`nn k`{.Agda} と `Zn`{.Agda} の対は `# k'`{.Agda} と `hullStep k'`{.Agda} の対に等しいので、数項と第二成分がそれぞれ一致する。
<!--/-->

```agda
        where
        ee : (# k ≡ # k') × (Zn .fst ≡ (hullStep k') .fst)
        ee = pr-inj (sym (prʟ-fst (nn k) Zn) ∙ q)
```

<!--en-->
### The injection of the hull

The table `Te`{.Agda} lists a code for every step. An element `z`{.Agda} of the hull lies in some step `hullStep n`{.Agda}, and we send it to the pair of `n`{.Agda} and the value at `z`{.Agda} of the selected code of that step. This is injective: the pair determines `n`{.Agda}, hence the code, and the code is injective. The pair lies in the product of `κ`{.Agda}, since `n`{.Agda} belongs to `ω`{.Agda} and so to `κ`{.Agda}, and the value belongs to `κ`{.Agda}. As before, we realize this as a graph of codes and let `LeastPre`{.Agda} select the least code for each `z`{.Agda}.

**Construction** (`FinW`{.Agda} `FinWit`{.Agda})

- `FinW`{.Agda} The type `FinW p z`{.Agda} of data `n`{.Agda}, `v`{.Agda} and `F`{.Agda} such that `p`{.Agda} is the ordered pair of `n`{.Agda} and `v`{.Agda}, the number `n`{.Agda} belongs to `ωʟ`{.Agda}, the table relates `n`{.Agda} to `F`{.Agda}, and `F`{.Agda} relates `z`{.Agda} to `v`{.Agda}.
- `FinWit`{.Agda} The truth value `FinWit p z`{.Agda} of the sheaf existential of `FinW p z`{.Agda}.
<!--zh-->
### 壳的单射

表 `Te`{.Agda} 为每一步列出一个码。壳的元素 `z`{.Agda} 属于某一步 `hullStep n`{.Agda}，我们把它送到 `n`{.Agda} 与该步被选出的码在 `z`{.Agda} 处的值所成的有序对。这是单射：有序对决定 `n`{.Agda}，进而决定码，而码是单射。这个对属于 `κ`{.Agda} 的乘积，因为 `n`{.Agda} 属于 `ω`{.Agda}，从而属于 `κ`{.Agda}，值也属于 `κ`{.Agda}。同前，我们把它实现为码的图，并让 `LeastPre`{.Agda} 为每个 `z`{.Agda} 选出最小的码。

**构造** (`FinW`{.Agda} `FinWit`{.Agda})

- `FinW`{.Agda} 数据 `n`{.Agda}、`v`{.Agda}、`F`{.Agda} 所成的类型 `FinW p z`{.Agda}，其中 `p`{.Agda} 是 `n`{.Agda} 与 `v`{.Agda} 所成的有序对，数 `n`{.Agda} 属于 `ωʟ`{.Agda}，表把 `n`{.Agda} 与 `F`{.Agda} 相联系，且 `F`{.Agda} 把 `z`{.Agda} 与 `v`{.Agda} 相联系。
- `FinWit`{.Agda} `FinW p z`{.Agda} 的层化存在量化的真值 `FinWit p z`{.Agda}。
<!--ja-->
### 包の単射

表 `Te`{.Agda} は各ステップの符号を並べる。包の要素 `z`{.Agda} はあるステップ `hullStep n`{.Agda} に属し、それを `n`{.Agda} と、そのステップの選ばれた符号の `z`{.Agda} での値との順序対に送る。これは単射である。順序対が `n`{.Agda} を定め、したがって符号を定め、符号は単射だからである。この対は `κ`{.Agda} の積に属する。`n`{.Agda} は `ω`{.Agda} に属するので `κ`{.Agda} に属し、値も `κ`{.Agda} に属するからである。先と同様に、これを符号のグラフとして実現し、各 `z`{.Agda} について `LeastPre`{.Agda} に最小の符号を選ばせる。

**構成** (`FinW`{.Agda} `FinWit`{.Agda})

- `FinW`{.Agda} データ `n`{.Agda}、`v`{.Agda}、`F`{.Agda} の型 `FinW p z`{.Agda} であり、`p`{.Agda} が `n`{.Agda} と `v`{.Agda} の順序対であり、数 `n`{.Agda} が `ωʟ`{.Agda} に属し、表が `n`{.Agda} を `F`{.Agda} に結び、`F`{.Agda} が `z`{.Agda} を `v`{.Agda} に結ぶ。
- `FinWit`{.Agda} `FinW p z`{.Agda} の層化存在量化の真理値 `FinWit p z`{.Agda} である。
<!--/-->

```agda
  FinW : (p z : S) → Type (ℓ-suc ℓ)
  FinW p z = Σ[ n ∶ S ] Σ[ v ∶ S ] Σ[ F ∶ S ]
    ((p .fst ≡ pr (n .fst) (v .fst)) × n .fst ∈ᵗ ωʟ .fst × Holds Te n F × Holds F z v)
```

<!--en-->
The truth value `FinWit p z`{.Agda} is the sheaf existential of `FinW p z`{.Agda}, a null proposition of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} that records only that such data exist.
<!--zh-->
真值 `FinWit p z`{.Agda} 是 `FinW p z`{.Agda} 的层化存在量化，是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的零化命题，只记录这样的数据存在。
<!--ja-->
真理値 `FinWit p z`{.Agda} は `FinW p z`{.Agda} の層化存在量化であり、そのようなデータが存在することだけを記録する `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の零化命題である。
<!--/-->

```agda
  FinWit : (p z : S) → hProp♯ ℓ (ℓ-suc ℓ)
  FinWit p z = ∥ FinW p z ∥♯ₚ[ ℓ ] , null∥∥♯ _
```

<!--en-->
**Construction** (`inner₆`{.Agda}) The formula is the conjunction of two application atoms: the table `Te`{.Agda} relates `n`{.Agda} to `F`{.Agda} (`appC`{.Agda}), and the graph `F`{.Agda}, now a variable, relates `z`{.Agda} to `v`{.Agda} (`appAt`{.Agda}).
<!--zh-->
**构造** (`inner₆`{.Agda}) 这条公式是两个作用原子的合取：表 `Te`{.Agda} 把 `n`{.Agda} 与 `F`{.Agda} 相联系 (`appC`{.Agda})，图 `F`{.Agda}，这里是变元，把 `z`{.Agda} 与 `v`{.Agda} 相联系 (`appAt`{.Agda})。
<!--ja-->
**構成** (`inner₆`{.Agda}) この論理式は二つの適用原子の連言である。表 `Te`{.Agda} が `n`{.Agda} を `F`{.Agda} に結び (`appC`{.Agda})、グラフ `F`{.Agda}、ここでは変数、が `z`{.Agda} を `v`{.Agda} に結ぶ (`appAt`{.Agda})。
<!--/-->

```agda
  opaque
    inner₆ : Formula S 6
    inner₆ = appC Te i2 i0 ∧̇ appAt i0 i3 i1
```

<!--en-->
**Lemma** (`inner₆-in`{.Agda}) The two facts about the sets give the satisfaction of `inner₆`{.Agda}, by the adequacy lemmas `appC-adequate`{.Agda} and `appAt-adequate`{.Agda} used in the reverse direction.
<!--zh-->
**引理** (`inner₆-in`{.Agda}) 关于集合的两条事实给出 `inner₆`{.Agda} 的满足关系，方法是反方向使用充分性引理 `appC-adequate`{.Agda} 与 `appAt-adequate`{.Agda}。
<!--ja-->
**補題** (`inner₆-in`{.Agda}) 集合についての二つの事実から `inner₆`{.Agda} の充足が得られる。妥当性の補題 `appC-adequate`{.Agda} と `appAt-adequate`{.Agda} を逆向きに使う。
<!--/-->

```agda
    inner₆-in : (F v n z p q : S) → Holds Te n F → Holds F z v
              → ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯
    inner₆-in F v n z p q ht hv =
        subst ⟨_⟩♯ (sym (appC-adequate Te i2 i0 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []))) ht
      , subst ⟨_⟩♯ (sym (appAt-adequate i0 i3 i1 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []))) hv
```

<!--en-->
**Lemma** (`inner₆-out`{.Agda}) Conversely, a satisfied `inner₆`{.Agda} gives the two facts about the sets, by the same adequacy lemmas used forwards.
<!--zh-->
**引理** (`inner₆-out`{.Agda}) 反过来，被满足的 `inner₆`{.Agda} 给出关于集合的两条事实，方法是正向使用同样的充分性引理。
<!--ja-->
**補題** (`inner₆-out`{.Agda}) 逆に、充足された `inner₆`{.Agda} から集合についての二つの事実が得られる。同じ妥当性の補題を順向きに使う。
<!--/-->

```agda
    inner₆-out : (F v n z p q : S) → ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯
               → Holds Te n F × Holds F z v
    inner₆-out F v n z p q (ht , hv) =
        subst ⟨_⟩♯ (appC-adequate Te i2 i0 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ [])) ht
      , subst ⟨_⟩♯ (appAt-adequate i0 i3 i1 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ [])) hv
```

<!--en-->
**Construction** (`nv₃`{.Agda}) The formula in the variables `z`{.Agda} and `p`{.Agda}, with a spare one, says that for some `n`{.Agda} and `v`{.Agda}, the code `p`{.Agda} is their ordered pair (`prAtL`{.Agda}), the number `n`{.Agda} belongs to `ωʟ`{.Agda}, and for some `F`{.Agda} the formula `inner₆`{.Agda} holds.
<!--zh-->
**构造** (`nv₃`{.Agda}) 以 `z`{.Agda}、`p`{.Agda} 和一个备用变元为变元的公式，说：对某个 `n`{.Agda} 与 `v`{.Agda}，码 `p`{.Agda} 是它们的有序对 (`prAtL`{.Agda})，数 `n`{.Agda} 属于 `ωʟ`{.Agda}，并且对某个 `F`{.Agda}，公式 `inner₆`{.Agda} 成立。
<!--ja-->
**構成** (`nv₃`{.Agda}) 変数 `z`{.Agda}、`p`{.Agda} と余分な一つをもつ論理式は、ある `n`{.Agda} と `v`{.Agda} について、符号 `p`{.Agda} がそれらの順序対であり (`prAtL`{.Agda})、数 `n`{.Agda} が `ωʟ`{.Agda} に属し、ある `F`{.Agda} について論理式 `inner₆`{.Agda} が成り立つことを述べる。
<!--/-->

```agda
  opaque
    nv₃ : Formula S 3
    nv₃ = ∃̇ (∃̇ (prAtL i3 i1 i0 ∧̇ ((var i1 ∈̇ con ωʟ) ∧̇ ∃̇ inner₆)))
```

<!--en-->
**Lemma** (`nv₃-in`{.Agda}) The data of `FinW`{.Agda} give the satisfaction of `nv₃`{.Agda}. The witnesses `n`{.Agda}, `v`{.Agda} and `F`{.Agda} enter the three existential quantifiers, the pair atom is restored by `prAtL-adequate`{.Agda}, and `inner₆-in`{.Agda} gives the last part.
<!--zh-->
**引理** (`nv₃-in`{.Agda}) `FinW`{.Agda} 的数据给出 `nv₃`{.Agda} 的满足关系。见证 `n`{.Agda}、`v`{.Agda}、`F`{.Agda} 填入三个存在量词，对原子由 `prAtL-adequate`{.Agda} 还原，最后一部分由 `inner₆-in`{.Agda} 给出。
<!--ja-->
**補題** (`nv₃-in`{.Agda}) `FinW`{.Agda} のデータから `nv₃`{.Agda} の充足が得られる。証人 `n`{.Agda}、`v`{.Agda}、`F`{.Agda} が三つの存在量化子に入り、対原子は `prAtL-adequate`{.Agda} で戻され、最後の部分は `inner₆-in`{.Agda} が与える。
<!--/-->

```agda
    nv₃-in : (z p q n v F : S) → p .fst ≡ pr (n .fst) (v .fst) → n .fst ∈ᵗ ωʟ .fst
           → Holds Te n F → Holds F z v → ⟨ (z ∷ p ∷ q ∷ []) ⊨ nv₃ ⟩♯
    nv₃-in z p q n v F qp hn ht hv =
      ∣ n , ∣ v , ( subst ⟨_⟩♯ (sym (prAtL-adequate i3 i1 i0 (v ∷ n ∷ z ∷ p ∷ q ∷ []))) qp
                  , ( hn , ∣ F , inner₆-in F v n z p q ht hv ∣♯ ) ) ∣♯ ∣♯
```

<!--en-->
**Lemma** (`nv₃-out`{.Agda}) Conversely, a satisfied `nv₃`{.Agda} gives `FinWit p z`{.Agda}. The three existential quantifiers are opened in turn by `bind♯`{.Agda} and `map♯`{.Agda}, since the goal is a null proposition.
<!--zh-->
**引理** (`nv₃-out`{.Agda}) 反过来，被满足的 `nv₃`{.Agda} 给出 `FinWit p z`{.Agda}。三个存在量词依次由 `bind♯`{.Agda} 与 `map♯`{.Agda} 打开，因为目标是零化命题。
<!--ja-->
**補題** (`nv₃-out`{.Agda}) 逆に、充足された `nv₃`{.Agda} は `FinWit p z`{.Agda} を与える。目標は零化命題なので、三つの存在量化子は `bind♯`{.Agda} と `map♯`{.Agda} で順に開かれる。
<!--/-->

```agda
    nv₃-out : (z p q : S) → ⟨ (z ∷ p ∷ q ∷ []) ⊨ nv₃ ⟩♯ → ⟨ FinWit p z ⟩♯
    nv₃-out z p q h = bind♯ h at₁
      where
```

<!--en-->
The type `Inner n v`{.Agda} collects what remains after the first two quantifiers: the pair atom, the membership of `n`{.Agda} in `ωʟ`{.Agda}, and, under a truncation, a table entry `F`{.Agda} with `inner₆`{.Agda}.
<!--zh-->
类型 `Inner n v`{.Agda} 汇集前两个量词之后剩下的内容：对原子、`n`{.Agda} 属于 `ωʟ`{.Agda}，以及在截断之下的、带有 `inner₆`{.Agda} 的条目 `F`{.Agda}。
<!--ja-->
型 `Inner n v`{.Agda} は、最初の二つの量化子の後に残るものを集める。対原子、`n`{.Agda} が `ωʟ`{.Agda} に属すること、そして切り詰めの下にある、`inner₆`{.Agda} を満たす表の項目 `F`{.Agda} である。
<!--/-->

```agda
      Inner : (n v : S) → Type (ℓ-suc ℓ)
      Inner n v = ⟨ (v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                × ( n .fst ∈ᵗ ωʟ .fst
                  × ∥ Σ[ F ∶ S ] ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯ ∥♯[ ℓ ] )
```

<!--en-->
The function `at₃`{.Agda} handles the innermost quantifier. It opens the truncation by `map♯`{.Agda} and assembles the triple of `n`{.Agda}, `v`{.Agda} and `F`{.Agda}, converting the pair atom by `prAtL-adequate`{.Agda} and `inner₆`{.Agda} by `inner₆-out`{.Agda}.
<!--zh-->
函数 `at₃`{.Agda} 处理最内层的量词。它用 `map♯`{.Agda} 打开截断，组装出 `n`{.Agda}、`v`{.Agda}、`F`{.Agda} 的三元组，其中对原子由 `prAtL-adequate`{.Agda} 转换，`inner₆`{.Agda} 由 `inner₆-out`{.Agda} 转换。
<!--ja-->
関数 `at₃`{.Agda} は最も内側の量化子を扱う。`map♯`{.Agda} で切り詰めを開き、`n`{.Agda}、`v`{.Agda}、`F`{.Agda} の組を組み立てる。対原子は `prAtL-adequate`{.Agda} で、`inner₆`{.Agda} は `inner₆-out`{.Agda} で変換する。
<!--/-->

```agda
      at₃ : (n v : S) → Inner n v → ⟨ FinWit p z ⟩♯
      at₃ n v (qp , (hn , h')) = map♯
        (λ { (F , hi) → n , v , F
           , ( subst ⟨_⟩♯ (prAtL-adequate i3 i1 i0 (v ∷ n ∷ z ∷ p ∷ q ∷ [])) qp
             , hn , inner₆-out F v n z p q hi ) }) h'
```

<!--en-->
The function `at₂`{.Agda} passes from `v`{.Agda} to the data under it.
<!--zh-->
函数 `at₂`{.Agda} 从 `v`{.Agda} 过渡到其下的数据。
<!--ja-->
関数 `at₂`{.Agda} は `v`{.Agda} からその下のデータへ進む。
<!--/-->

```agda
      at₂ : (n : S) → Σ[ v ∶ S ] Inner n v → ⟨ FinWit p z ⟩♯
      at₂ n (v , h') = at₃ n v h'
```

<!--en-->
The function `at₁`{.Agda} opens the truncation over `v`{.Agda} with `bind♯`{.Agda}, and the result is the conclusion.
<!--zh-->
函数 `at₁`{.Agda} 用 `bind♯`{.Agda} 打开 `v`{.Agda} 之上的截断，结果就是结论。
<!--ja-->
関数 `at₁`{.Agda} は `bind♯`{.Agda} で `v`{.Agda} の上の切り詰めを開き、その結果が結論である。
<!--/-->

```agda
      at₁ : Σ[ n ∶ S ] ∥ Σ[ v ∶ S ] Inner n v ∥♯[ ℓ ] → ⟨ FinWit p z ⟩♯
      at₁ (n , h') = bind♯ h' (at₂ n)
```

<!--en-->
**Construction** (`FinalGraph`{.Agda}) The graph of codes of the hull is carved by `Relation`{.Agda} from the product of `prodL κ`{.Agda} and the hull `hullL`{.Agda}, with the formula `nv₃`{.Agda} and the relation `FinWit`{.Agda}. Its two hypotheses are `nv₃-out`{.Agda} and a converse using `nv₃-in`{.Agda}. The carving is again a separation, through `hasSeparationL`{.Agda}. The set `Gf`{.Agda} relates a code `p`{.Agda} in `prodL κ`{.Agda} to an element `z`{.Agda} of the hull when `p`{.Agda} is the pair of `n`{.Agda} and a value `v`{.Agda} of the selected code of the step number `n`{.Agda} at `z`{.Agda}.
<!--zh-->
**构造** (`FinalGraph`{.Agda}) 壳的码的图由 `Relation`{.Agda} 从 `prodL κ`{.Agda} 与壳 `hullL`{.Agda} 的乘积中截出，所用公式是 `nv₃`{.Agda}，关系是 `FinWit`{.Agda}。它的两个假设是 `nv₃-out`{.Agda} 与用到 `nv₃-in`{.Agda} 的逆向假设。这个截取同样是一次分离，通过 `hasSeparationL`{.Agda} 进行。当 `p`{.Agda} 是 `n`{.Agda} 与第 `n`{.Agda} 步被选出的码在 `z`{.Agda} 处的值 `v`{.Agda} 所成的对时，集合 `Gf`{.Agda} 把 `prodL κ`{.Agda} 中的码 `p`{.Agda} 与壳的元素 `z`{.Agda} 相联系。
<!--ja-->
**構成** (`FinalGraph`{.Agda}) 包の符号のグラフは、`prodL κ`{.Agda} と包 `hullL`{.Agda} の積から `Relation`{.Agda} によって切り出される。論理式は `nv₃`{.Agda}、関係は `FinWit`{.Agda} である。二つの仮定は `nv₃-out`{.Agda} と、`nv₃-in`{.Agda} を使う逆向きのものである。切り出しはここでも分出であり、`hasSeparationL`{.Agda} による。集合 `Gf`{.Agda} は、`prodL κ`{.Agda} の符号 `p`{.Agda} と包の要素 `z`{.Agda} を、`p`{.Agda} が `n`{.Agda} と、第 `n`{.Agda} ステップの選ばれた符号の `z`{.Agda} での値 `v`{.Agda} の対であるときに結ぶ。
<!--/-->

```agda
  private module FinalGraph = Relation (prodL κ) hullL nv₃ FinWit
            (λ p z q → nv₃-out z p q)
            (λ p z q → rec♯ (((z ∷ p ∷ q ∷ []) ⊨ nv₃) .fst) (((z ∷ p ∷ q ∷ []) ⊨ nv₃) .snd)
              (λ { (n , v , F , qp , hn , ht , hv) → nv₃-in z p q n v F qp hn ht hv }))
```

<!--en-->
**Construction** (`Gf`{.Agda}) The set `Gf`{.Agda} is the relation of this module.
<!--zh-->
**构造** (`Gf`{.Agda}) 集合 `Gf`{.Agda} 是该模块的关系。
<!--ja-->
**構成** (`Gf`{.Agda}) 集合 `Gf`{.Agda} はこのモジュールの関係である。
<!--/-->

```agda
  Gf : S
  Gf = FinalGraph.rel
```

<!--en-->
**Lemma** (`Gf-in`{.Agda}) A code `p`{.Agda} in `prodL κ`{.Agda} of an element `z`{.Agda} of the hull, given by `n`{.Agda}, `v`{.Agda} and `F`{.Agda} with their conditions, is related to `z`{.Agda} by `Gf`{.Agda}. This is `into`{.Agda} of the relation.
<!--zh-->
**引理** (`Gf-in`{.Agda}) 壳的元素 `z`{.Agda} 在 `prodL κ`{.Agda} 中的码 `p`{.Agda}，由 `n`{.Agda}、`v`{.Agda}、`F`{.Agda} 及其条件给出，则 `Gf`{.Agda} 把它与 `z`{.Agda} 相联系。这是该关系的 `into`{.Agda}。
<!--ja-->
**補題** (`Gf-in`{.Agda}) 包の要素 `z`{.Agda} の `prodL κ`{.Agda} にある符号 `p`{.Agda} が、`n`{.Agda}、`v`{.Agda}、`F`{.Agda} とその条件で与えられるとき、`p`{.Agda} は `Gf`{.Agda} で `z`{.Agda} に結ばれる。これは関係の `into`{.Agda} である。
<!--/-->

```agda
  Gf-in : (p z n v F : S) → p .fst ∈ᵗ (prodL κ) .fst → z .fst ∈ᵗ hullL .fst
        → p .fst ≡ pr (n .fst) (v .fst) → n .fst ∈ᵗ ωʟ .fst → Holds Te n F → Holds F z v
        → Holds Gf p z
  Gf-in p z n v F hp hz qp hn ht hv = FinalGraph.into p z hp hz ∣ n , v , F , qp , hn , ht , hv ∣♯
```

<!--en-->
**Lemma** (`Gf-out`{.Agda}) Conversely, a pair in `Gf`{.Agda} gives `FinWit p z`{.Agda}. This is `FinalGraph.pair-out`{.Agda} of the relation.
<!--zh-->
**引理** (`Gf-out`{.Agda}) 反过来，`Gf`{.Agda} 中的有序对给出 `FinWit p z`{.Agda}。这是该关系的 `FinalGraph.pair-out`{.Agda}。
<!--ja-->
**補題** (`Gf-out`{.Agda}) 逆に、`Gf`{.Agda} の対は `FinWit p z`{.Agda} を与える。これは関係の `FinalGraph.pair-out`{.Agda} である。
<!--/-->

```agda
  Gf-out : (p z : S) → Holds Gf p z → ⟨ FinWit p z ⟩♯
  Gf-out = FinalGraph.pair-out
```

<!--en-->
**Lemma** (`entry-ran`{.Agda}) The value `v`{.Agda} lies in `κ`{.Agda}. The selected code `F`{.Agda} of the step number `n`{.Agda} is a code of an injection into `κ`{.Agda} (`e-wit`{.Agda}), so the range clause of the code, applied to the pair of `z`{.Agda} and `v`{.Agda}, puts `v`{.Agda} in `κ`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} opens `e-wit`{.Agda}.
<!--zh-->
**引理** (`entry-ran`{.Agda}) 值 `v`{.Agda} 属于 `κ`{.Agda}。第 `n`{.Agda} 步被选出的码 `F`{.Agda} 是到 `κ`{.Agda} 的单射的码 (`e-wit`{.Agda})，所以码的值域条件作用于 `z`{.Agda} 与 `v`{.Agda} 所成的有序对，就把 `v`{.Agda} 放进 `κ`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 打开 `e-wit`{.Agda}。
<!--ja-->
**補題** (`entry-ran`{.Agda}) 値 `v`{.Agda} は `κ`{.Agda} に属する。第 `n`{.Agda} ステップの選ばれた符号 `F`{.Agda} は `κ`{.Agda} への単射の符号であり (`e-wit`{.Agda})、符号の値域の条件を `z`{.Agda} と `v`{.Agda} の順序対に適用すると、`v`{.Agda} が `κ`{.Agda} に入る。目標は零化命題なので、`rec♯`{.Agda} が `e-wit`{.Agda} を開く。
<!--/-->

```agda
  entry-ran : (n F z v : S) → Holds Te n F → Holds F z v → v .fst ∈ᵗ κ .fst
  entry-ran n F z v ht hv = rec♯ ((v .fst ∈ κ .fst) .fst) ((v .fst ∈ κ .fst) .snd)
    (λ { (Zn , _ , code) → ((code .snd) .snd) .snd z v
          (subst (λ w → pr (z .fst) (v .fst) ∈ᵗ w) (Te-out n F ht .snd) hv) })
    (e-wit n (Te-out n F ht .fst))
```

<!--en-->
**Lemma** (`inPκ`{.Agda}) Every code related to some element by `Gf`{.Agda} lies in `prodL κ`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} opens `Gf-out`{.Agda}, which gives `n`{.Agda}, `v`{.Agda} and `F`{.Agda}.
<!--zh-->
**引理** (`inPκ`{.Agda}) 被 `Gf`{.Agda} 与某个元素相联系的每个码都属于 `prodL κ`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 打开 `Gf-out`{.Agda}，得到 `n`{.Agda}、`v`{.Agda}、`F`{.Agda}。
<!--ja-->
**補題** (`inPκ`{.Agda}) `Gf`{.Agda} によってある要素に結ばれるどの符号も `prodL κ`{.Agda} に属する。目標は零化命題なので、`rec♯`{.Agda} が `Gf-out`{.Agda} を開き、`n`{.Agda}、`v`{.Agda}、`F`{.Agda} を得る。
<!--/-->

```agda
  inPκ : (p z : S) → Holds Gf p z → p .fst ∈ᵗ (prodL κ) .fst
  inPκ p z h = rec♯ ((p .fst ∈ (prodL κ) .fst) .fst) ((p .fst ∈ (prodL κ) .fst) .snd)
    (λ { (n , v , F , (qp , hn , ht , hv)) →
```

<!--en-->
The code equals the pair of `n`{.Agda} and `v`{.Agda}. That pair lies in the product by `prodL-in`{.Agda}, because `n`{.Agda} lies in `ω`{.Agda} and so in `κ`{.Agda} (`ω⊆`{.Agda}), and `v`{.Agda} lies in `κ`{.Agda} by `entry-ran`{.Agda}. The argument of `rec♯`{.Agda} is `Gf-out p z h`{.Agda}.
<!--zh-->
码等于 `n`{.Agda} 与 `v`{.Agda} 所成的对。这个对由 `prodL-in`{.Agda} 属于乘积，因为 `n`{.Agda} 属于 `ω`{.Agda}，从而属于 `κ`{.Agda} (`ω⊆`{.Agda})，而 `v`{.Agda} 由 `entry-ran`{.Agda} 属于 `κ`{.Agda}。`rec♯`{.Agda} 的自变量是 `Gf-out p z h`{.Agda}。
<!--ja-->
符号は `n`{.Agda} と `v`{.Agda} の対に等しい。この対は `prodL-in`{.Agda} により積に属する。`n`{.Agda} は `ω`{.Agda} に属するので `κ`{.Agda} に属し (`ω⊆`{.Agda})、`v`{.Agda} は `entry-ran`{.Agda} により `κ`{.Agda} に属するからである。`rec♯`{.Agda} の引数は `Gf-out p z h`{.Agda} である。
<!--/-->

```agda
       subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym qp)
         (prodL-in κ n v (ω⊆ (κ .fst) oκ κ∉ω (n .fst) hn) (entry-ran n F z v ht hv)) })
    (Gf-out p z h)
```

<!--en-->
**Lemma** (`have-fin`{.Agda}) Every element `z`{.Agda} of the hull has a code, as a sheaf existential.

**Proof** The hull is the union of the steps, so `It.iterUnion-out`{.Agda} places `z`{.Agda} in some step `hullStep n`{.Agda}, in the sense of a sheaf existential. The goal is a null proposition, so `bind♯`{.Agda} opens it.
<!--zh-->
**引理** (`have-fin`{.Agda}) 壳的每个元素 `z`{.Agda} 都有码，以层化存在量化的形式。

**证明** 壳是各步的并，所以 `It.iterUnion-out`{.Agda} 以层化存在量化的形式把 `z`{.Agda} 放进某一步 `hullStep n`{.Agda}。目标是零化命题，所以 `bind♯`{.Agda} 将它打开。
<!--ja-->
**補題** (`have-fin`{.Agda}) 包のすべての要素 `z`{.Agda} は、層化存在量化として、符号をもつ。

**証明** 包は各ステップの和集合なので、`It.iterUnion-out`{.Agda} が層化存在量化の意味で `z`{.Agda} をあるステップ `hullStep n`{.Agda} に置く。目標は零化命題なので、`bind♯`{.Agda} がそれを開く。
<!--/-->

```agda
  have-fin : (z : S) → z .fst ∈ᵗ hullL .fst → ∥ Σ[ p ∶ S ] Holds Gf p z ∥♯[ ℓ ]
  have-fin z hz = bind♯ (It.iterUnion-out z hz) at
    where
    at : Σ[ n ∶ ℕ ] z .fst ∈ᵗ (hullStep n) .fst → ∥ Σ[ p ∶ S ] Holds Gf p z ∥♯[ ℓ ]
```

<!--en-->
The selected code `F`{.Agda} of the step number `n`{.Agda} has the domain `hullStep n`{.Agda}, by `e-code n`{.Agda}. So `domAt-in`{.Agda} gives, as a sheaf existential, a value `v`{.Agda} that `F`{.Agda} relates to `z`{.Agda}, and `map♯`{.Agda} acts on it.
<!--zh-->
第 `n`{.Agda} 步被选出的码 `F`{.Agda}，按 `e-code n`{.Agda}，其定义域是 `hullStep n`{.Agda}。所以 `domAt-in`{.Agda} 以层化存在量化的形式给出 `F`{.Agda} 与 `z`{.Agda} 相联系的值 `v`{.Agda}，`map♯`{.Agda} 作用于它。
<!--ja-->
第 `n`{.Agda} ステップの選ばれた符号 `F`{.Agda} の定義域は、`e-code n`{.Agda} により `hullStep n`{.Agda} である。したがって `domAt-in`{.Agda} が、層化存在量化として、`F`{.Agda} が `z`{.Agda} に結ぶ値 `v`{.Agda} を与え、`map♯`{.Agda} がそれに作用する。
<!--/-->

```agda
    at (n , hn) = map♯ val (domAt-in zero (suc zero) (F ∷ hullStep n ∷ []) (((e-code n) .snd) .fst) z hn)
      where
      F : S
      F = eS (nn n) (#∈ω n)
```

<!--en-->
The function `val`{.Agda} builds the code from a value `v`{.Agda}. The code is the coded pair `prʟ (nn n) v`{.Agda}, and `Gf-in`{.Agda} relates it to `z`{.Agda}.
<!--zh-->
函数 `val`{.Agda} 由值 `v`{.Agda} 构造码。码是编码有序对 `prʟ (nn n) v`{.Agda}，由 `Gf-in`{.Agda} 把它与 `z`{.Agda} 相联系。
<!--ja-->
関数 `val`{.Agda} は値 `v`{.Agda} から符号を作る。符号は符号化された順序対 `prʟ (nn n) v`{.Agda} であり、`Gf-in`{.Agda} がそれを `z`{.Agda} に結ぶ。
<!--/-->

```agda
      val : Σ[ v ∶ S ] Holds F z v → Σ[ p ∶ S ] Holds Gf p z
      val (v , hv) = prʟ (nn n) v
        , Gf-in (prʟ (nn n) v) z (nn n) v F
```

<!--en-->
The code lies in `prodL κ`{.Agda}, because the tag `nn n`{.Agda} lies in `κ`{.Agda} (`num∈κ`{.Agda}) and the value lies in `κ`{.Agda} by the range clause of `e-code n`{.Agda}. The remaining arguments of `Gf-in`{.Agda} are the membership of `z`{.Agda} in the hull, the equation of the pair, the number `n`{.Agda} in `ωʟ`{.Agda}, the table entry `Te-in`{.Agda} and the relation `hv`{.Agda}.
<!--zh-->
码属于 `prodL κ`{.Agda}，因为标签 `nn n`{.Agda} 属于 `κ`{.Agda} (`num∈κ`{.Agda})，而值由 `e-code n`{.Agda} 的值域条件属于 `κ`{.Agda}。`Gf-in`{.Agda} 的其余自变量是 `z`{.Agda} 属于壳、有序对的等式、`n`{.Agda} 属于 `ωʟ`{.Agda}、条目 `Te-in`{.Agda}，以及关系 `hv`{.Agda}。
<!--ja-->
符号は `prodL κ`{.Agda} に属する。タグ `nn n`{.Agda} は `κ`{.Agda} に属し (`num∈κ`{.Agda})、値は `e-code n`{.Agda} の値域の条件により `κ`{.Agda} に属するからである。`Gf-in`{.Agda} の残りの引数は、`z`{.Agda} が包に属すること、対の等式、`n`{.Agda} が `ωʟ`{.Agda} に属すること、表の項目 `Te-in`{.Agda}、関係 `hv`{.Agda} である。
<!--/-->

```agda
            (subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym (prʟ-fst (nn n) v))
              (prodL-in κ (nn n) v (num∈κ n) ((((e-code n) .snd) .snd) .snd z v hv)))
            hz (prʟ-fst (nn n) v) (#∈ω n) (Te-in (nn n) (#∈ω n)) hv
```

<!--en-->
**Lemma** (`funct-fin`{.Agda}) A code determines its element: if `Gf`{.Agda} relates `p`{.Agda} to `z`{.Agda} and to `z'`{.Agda}, then `z`{.Agda} and `z'`{.Agda} have the same underlying set.

**Proof** The goal is an equation in the hierarchy, a null proposition, so `recPath`{.Agda} opens both relations through `Gf-out`{.Agda}, and the helper `read`{.Agda} compares the data.
<!--zh-->
**引理** (`funct-fin`{.Agda}) 码决定它的元素：若 `Gf`{.Agda} 把 `p`{.Agda} 与 `z`{.Agda} 以及 `z'`{.Agda} 相联系，则 `z`{.Agda} 与 `z'`{.Agda} 有相同的底层集合。

**证明** 目标是[层级]{.term-ref #hierarchy}中的等式，即零化命题，所以 `recPath`{.Agda} 通过 `Gf-out`{.Agda} 打开两个关系，辅助函数 `read`{.Agda} 比较数据。
<!--ja-->
**補題** (`funct-fin`{.Agda}) 符号はその要素を定める。`Gf`{.Agda} が `p`{.Agda} を `z`{.Agda} にも `z'`{.Agda} にも結ぶなら、`z`{.Agda} と `z'`{.Agda} の基礎となる集合は等しい。

**証明** 目標は階層の等式、すなわち零化命題なので、`recPath`{.Agda} が `Gf-out`{.Agda} を通して二つの関係を開き、補助関数 `read`{.Agda} がデータを比べる。
<!--/-->

```agda
  funct-fin : (p z z' : S) → Holds Gf p z → Holds Gf p z' → z .fst ≡ z' .fst
  funct-fin p z z' h h' = recPath (z .fst) (z' .fst)
```

<!--en-->
The second `recPath`{.Agda} opens the relation of `p`{.Agda} to `z'`{.Agda}.
<!--zh-->
第二个 `recPath`{.Agda} 打开 `p`{.Agda} 与 `z'`{.Agda} 的关系。
<!--ja-->
二つ目の `recPath`{.Agda} が `p`{.Agda} と `z'`{.Agda} の関係を開く。
<!--/-->

```agda
    (λ a → recPath (z .fst) (z' .fst)
      (read a) (Gf-out p z' h'))
    (Gf-out p z h)
    where
```

<!--en-->
The helper `read`{.Agda} compares two sets of data for the same code `p`{.Agda}. Both consist of a number, a value, a table entry and the relations; the first has `n`{.Agda}, `v`{.Agda} and `F`{.Agda}, the second `n'`{.Agda}, `v'`{.Agda} and `F'`{.Agda}. The goal is again a null proposition.
<!--zh-->
辅助函数 `read`{.Agda} 比较同一个码 `p`{.Agda} 的两组数据。每组都含有一个数、一个值、一个条目和相应的关系；第一组是 `n`{.Agda}、`v`{.Agda}、`F`{.Agda}，第二组是 `n'`{.Agda}、`v'`{.Agda}、`F'`{.Agda}。目标仍是零化命题。
<!--ja-->
補助関数 `read`{.Agda} は、同じ符号 `p`{.Agda} についての二組のデータを比べる。どちらも数、値、表の項目、および関係からなり、一つ目は `n`{.Agda}、`v`{.Agda}、`F`{.Agda}、二つ目は `n'`{.Agda}、`v'`{.Agda}、`F'`{.Agda} である。目標はここでも零化命題である。
<!--/-->

```agda
    read : FinW p z → FinW p z' → z .fst ≡ z' .fst
    read (n , v , F , (qp , hn , ht , hv)) (n' , v' , F' , (qp' , hn' , ht' , hv')) =
      rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst)) (nullPath (z .fst) (z' .fst))
```

<!--en-->
By `e-wit`{.Agda}, the selected code `eS n m`{.Agda} of the number `n`{.Agda} is a code of an injection, and `rec♯`{.Agda} opens that statement. Injectivity of this code (`injAt-out`{.Agda}) concludes. The pair of `z`{.Agda} and `v`{.Agda} lies in the selected code, because `F`{.Agda} is the selected code (`Te-out`{.Agda}). The pair of `z'`{.Agda} and `v`{.Agda} lies in it too, because `v'`{.Agda} equals `v`{.Agda} and `F'`{.Agda} has the same underlying set as the selected code (`qF`{.Agda}); `subst2`{.Agda} performs this transport. Two inputs with the same output are equal.
<!--zh-->
由 `e-wit`{.Agda}，数 `n`{.Agda} 被选出的码 `eS n m`{.Agda} 是单射的码，`rec♯`{.Agda} 打开这个陈述。这个码的单射性 (`injAt-out`{.Agda}) 完成论证。`z`{.Agda} 与 `v`{.Agda} 所成的对属于被选出的码，因为 `F`{.Agda} 就是被选出的码 (`Te-out`{.Agda})。`z'`{.Agda} 与 `v`{.Agda} 所成的对也属于它，因为 `v'`{.Agda} 等于 `v`{.Agda}，且 `F'`{.Agda} 与被选出的码有相同的底层集合 (`qF`{.Agda})；这一传输由 `subst2`{.Agda} 完成。输出相同的两个输入是相等的。
<!--ja-->
`e-wit`{.Agda} により、数 `n`{.Agda} の選ばれた符号 `eS n m`{.Agda} は単射の符号であり、`rec♯`{.Agda} がその主張を開く。この符号の単射性 (`injAt-out`{.Agda}) が結論を与える。`z`{.Agda} と `v`{.Agda} の対は選ばれた符号に属する。`F`{.Agda} が選ばれた符号だからである (`Te-out`{.Agda})。`z'`{.Agda} と `v`{.Agda} の対もそれに属する。`v'`{.Agda} が `v`{.Agda} に等しく、`F'`{.Agda} が選ばれた符号と基礎となる集合を等しくするからである (`qF`{.Agda})。この輸送は `subst2`{.Agda} が行う。出力が同じ二つの入力は等しい。
<!--/-->

```agda
        (λ { (Zn , _ , code) →
           injAt-out zero (eS n m ∷ Zn ∷ []) (((code .snd) .snd) .fst) v z z'
             (subst (λ w → pr (z .fst) (v .fst) ∈ᵗ w) (Te-out n F ht .snd) hv)
             (subst2 (λ u w → pr (z' .fst) u ∈ᵗ w) (sym (ee .snd)) qF hv') })
        (e-wit n m)
```

<!--en-->
The equation `ee`{.Agda} comes from `pr-inj`{.Agda}, since both pairs equal `p`{.Agda}: the numbers agree, and so do the values. The proof `m`{.Agda} says that `n`{.Agda} belongs to `ωʟ`{.Agda}, by `Te-out`{.Agda}.
<!--zh-->
等式 `ee`{.Agda} 来自 `pr-inj`{.Agda}，因为两个对都等于 `p`{.Agda}：数一致，值也一致。证明 `m`{.Agda} 由 `Te-out`{.Agda} 说 `n`{.Agda} 属于 `ωʟ`{.Agda}。
<!--ja-->
等式 `ee`{.Agda} は `pr-inj`{.Agda} から得られる。二つの対がともに `p`{.Agda} に等しいので、数も値も一致する。証明 `m`{.Agda} は、`Te-out`{.Agda} により `n`{.Agda} が `ωʟ`{.Agda} に属することを述べる。
<!--/-->

```agda
      where
      ee : (n .fst ≡ n' .fst) × (v .fst ≡ v' .fst)
      ee = pr-inj (sym qp ∙ qp')
      m : n .fst ∈ᵗ ωʟ .fst
      m = Te-out n F ht .fst
```

<!--en-->
The second table entry `F'`{.Agda} must be identified with the selected code of `n`{.Agda}. By `Te-out`{.Agda} it is the selected code of `n'`{.Agda}, so the two elements of `ωʟ`{.Agda}, `n'`{.Agda} and `n`{.Agda}, are compared. Since membership in `ωʟ`{.Agda} is a proposition, equal underlying sets give equal pairs of an element and a proof.
<!--zh-->
第二个条目 `F'`{.Agda} 必须与 `n`{.Agda} 被选出的码认同。由 `Te-out`{.Agda}，它是 `n'`{.Agda} 被选出的码，所以要比较 `ωʟ`{.Agda} 的两个元素 `n'`{.Agda} 与 `n`{.Agda}。由于属于 `ωʟ`{.Agda} 是命题，底层集合相等就给出由元素与证明组成的对相等。
<!--ja-->
二つ目の表の項目 `F'`{.Agda} を、`n`{.Agda} の選ばれた符号と同一視しなければならない。`Te-out`{.Agda} により、それは `n'`{.Agda} の選ばれた符号なので、`ωʟ`{.Agda} の二つの要素 `n'`{.Agda} と `n`{.Agda} を比べる。`ωʟ`{.Agda} への帰属は命題なので、基礎となる集合が等しければ、要素と証明の対は等しい。
<!--/-->

```agda
      pth : let
        left : Σ[ c ∶ S ] (c .fst ∈ᵗ ωʟ .fst)
        left = n' , Te-out n' F' ht' .fst
```

<!--en-->
The path `pth`{.Agda} is built from `Σ≡Prop`{.Agda} and `L≡`{.Agda}, using the equality of `n'`{.Agda} and `n`{.Agda} given by `ee`{.Agda}.
<!--zh-->
路径 `pth`{.Agda} 由 `Σ≡Prop`{.Agda} 与 `L≡`{.Agda} 构成，所用的 `n'`{.Agda} 与 `n`{.Agda} 的等式由 `ee`{.Agda} 给出。
<!--ja-->
パス `pth`{.Agda} は `Σ≡Prop`{.Agda} と `L≡`{.Agda} から作られ、`ee`{.Agda} が与える `n'`{.Agda} と `n`{.Agda} の等式を使う。
<!--/-->

```agda
        right : Σ[ c ∶ S ] (c .fst ∈ᵗ ωʟ .fst)
        right = n , m
        in left ≡ right
      pth = Σ≡Prop (λ c → (c .fst ∈ ωʟ .fst) .fst .snd) (L≡ {x = n'} {y = n} (sym (ee .fst)))
```

<!--en-->
Applying the selection to the path `pth`{.Agda} gives `qF`{.Agda}: the second table entry has the same underlying set as the selected code of `n`{.Agda}.
<!--zh-->
把选取作用于路径 `pth`{.Agda}，得到 `qF`{.Agda}：第二个条目与 `n`{.Agda} 被选出的码有相同的底层集合。
<!--ja-->
選択をパス `pth`{.Agda} に沿って動かすと `qF`{.Agda} が得られる。二つ目の表の項目は、`n`{.Agda} の選ばれた符号と基礎となる集合が等しい。
<!--/-->

```agda
      qF : F' .fst ≡ (eS n m) .fst
      qF = Te-out n' F' ht' .snd ∙ (λ i → (eS ((pth i) .fst) ((pth i) .snd)) .fst)
```

<!--en-->
**Construction** (`γf`{.Agda} `oγf`{.Agda}) The final selection takes place in the stage of the product.

- `γf`{.Agda} The stage index of `prodL κ`{.Agda}.
- `oγf`{.Agda} The statement that `γf`{.Agda} is an ordinal.
<!--zh-->
**构造** (`γf`{.Agda} `oγf`{.Agda}) 最后的选取发生在乘积所在的层中。

- `γf`{.Agda} `prodL κ`{.Agda} 的层索引。
- `oγf`{.Agda} `γf`{.Agda} 是序数这一命题。
<!--ja-->
**構成** (`γf`{.Agda} `oγf`{.Agda}) 最後の選択は、積が属する段階で行われる。

- `γf`{.Agda} `prodL κ`{.Agda} の段階の添字である。
- `oγf`{.Agda} `γf`{.Agda} が順序数であるという主張である。
<!--/-->

```agda
  γf : V♯
  γf = stage ((prodL κ) .fst) ((prodL κ) .snd)

  oγf : IsOrd γf
  oγf = stage-ord ((prodL κ) .fst) ((prodL κ) .snd)
```

<!--en-->
**Lemma** (`prodκ⊆Lγ`{.Agda}) The members of `prodL κ`{.Agda} lie in the stage `Lset γf`{.Agda}, by `stage-mem`{.Agda} and transitivity of stages, as for `PB⊆Lγ`{.Agda}.
<!--zh-->
**引理** (`prodκ⊆Lγ`{.Agda}) `prodL κ`{.Agda} 的元素属于层 `Lset γf`{.Agda}，由 `stage-mem`{.Agda} 与层的传递性得到，同 `PB⊆Lγ`{.Agda}。
<!--ja-->
**補題** (`prodκ⊆Lγ`{.Agda}) `prodL κ`{.Agda} の要素は段階 `Lset γf`{.Agda} に属する。`stage-mem`{.Agda} と段階の推移性による。`PB⊆Lγ`{.Agda} と同様である。
<!--/-->

```agda
  prodκ⊆Lγ : (p : S) → p .fst ∈ᵗ (prodL κ) .fst → p .fst ∈ᵗ Lset γf
  prodκ⊆Lγ p hp =
    Lset-trans γf {x = (prodL κ) .fst} {y = p .fst} hp (stage-mem ((prodL κ) .fst) ((prodL κ) .snd))
```

<!--en-->
**Construction** (`LF`{.Agda}) We apply `LeastPre`{.Agda} to the stage `γf`{.Agda}, the graph `Gf`{.Agda}, the hull `hullL`{.Agda} as the set of elements and `prodL κ`{.Agda} as the set of codes, with `inPκ`{.Agda}, `prodκ⊆Lγ`{.Agda} and `have-fin`{.Agda} as hypotheses.
<!--zh-->
**构造** (`LF`{.Agda}) 我们把 `LeastPre`{.Agda} 用于层 `γf`{.Agda}、图 `Gf`{.Agda}、作为元素集合的壳 `hullL`{.Agda} 和作为码的集合的 `prodL κ`{.Agda}，假设为 `inPκ`{.Agda}、`prodκ⊆Lγ`{.Agda} 与 `have-fin`{.Agda}。
<!--ja-->
**構成** (`LF`{.Agda}) `LeastPre`{.Agda} を、段階 `γf`{.Agda}、グラフ `Gf`{.Agda}、要素の集合としての包 `hullL`{.Agda}、符号の集合としての `prodL κ`{.Agda} に適用する。仮定は `inPκ`{.Agda}、`prodκ⊆Lγ`{.Agda}、`have-fin`{.Agda} である。
<!--/-->

```agda
  module LF = LeastPre γf oγf Gf hullL (prodL κ) inPκ prodκ⊆Lγ have-fin using ( module Functional )
```

<!--en-->
**Theorem** (`hull↪κ`{.Agda}) The Skolem hull of the start `X`{.Agda} injects into the infinite cardinal `κ`{.Agda}.

**Proof** With `funct-fin`{.Agda}, the module `Functional`{.Agda} of `LF`{.Agda} gives an injection of the hull into `prodL κ`{.Agda}, and `pairκ`{.Agda} brings `prodL κ`{.Agda} into `κ`{.Agda}.
<!--zh-->
**定理** (`hull↪κ`{.Agda}) 起始集合 `X`{.Agda} 的 Skolem 壳单射到无穷基数 `κ`{.Agda}。

**证明** 借助 `funct-fin`{.Agda}，`LF`{.Agda} 的模块 `Functional`{.Agda} 给出壳到 `prodL κ`{.Agda} 的单射，再由 `pairκ`{.Agda} 把 `prodL κ`{.Agda} 带入 `κ`{.Agda}。
<!--ja-->
**定理** (`hull↪κ`{.Agda}) 始集合 `X`{.Agda} の Skolem 包は無限基数 `κ`{.Agda} へ単射する。

**証明** `funct-fin`{.Agda} とともに、`LF`{.Agda} のモジュール `Functional`{.Agda} が包から `prodL κ`{.Agda} への単射を与え、`pairκ`{.Agda} が `prodL κ`{.Agda} を `κ`{.Agda} に入れる。
<!--/-->

```agda
  hull↪κ : InjL hullL κ
  hull↪κ = injl-trans hullL (prodL κ) κ (LF.Functional.injL funct-fin) pairκ
```

</div>
</details>

