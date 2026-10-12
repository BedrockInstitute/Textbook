```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the constructible hierarchy
<!--zh-->
# 可构造层级的 Δ₀ 描述
<!--ja-->
# 構成可能階層の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter writes the relation that a set is the constructible stage at a given ordinal as a bounded formula (`stageFo`{.Agda}), using a third set as a common bound for all auxiliary witnesses, and proves it sound (`stage-sound`{.Agda}) and, inside adequate stages, complete (`stage-complete`{.Agda}). Elementarity transports formulas but not the operation `Lset`{.Agda}, so condensation needs this description. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章把「某集合是给定序数处的可构造[层]{.term-ref #stage}」这一关系写成有界公式 (`stageFo`{.Agda})，以第三个集合作为全部辅助见证的公共界，并证明该公式可靠 (`stage-sound`{.Agda})，且在充分层内完备 (`stage-complete`{.Agda})。初等性搬运的是公式，而不是运算 `Lset`{.Agda}，所以凝聚需要这一描述。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、ある集合が与えられた順序数における構成可能段階であるという関係を有界論理式で書き (`stageFo`{.Agda})、第三の集合をすべての補助的な証人に共通する上界として用い、この論理式が健全であること (`stage-sound`{.Agda}) と、十分な段階の内部では完全であること (`stage-complete`{.Agda}) を証明する。初等性が移すのは論理式であって演算 `Lset`{.Agda} ではないので、凝縮にはこの記述が必要である。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.HierarchyDescription {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ⊤̇; ⊥̇; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀; δ-∧; δ-∃∈ )
open import FOL.Manipulation.ConstantOccurrences using ( countFo )
open import FOL.Manipulation.ConstantMapping using ( embed )
open import FOL.Manipulation.Relabelling using ( embed-⊨; mapΔ₀ )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep; ∈-induction; extensionality )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ∅-empty; #_; sucV; ω )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using
  ( 𝒮ʟ; isL; IsOrd; Lset; Lset-in; Lset-out; Lset-mono; 𝒟ₒ; _⊨_; abs₀ )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; suc-ord; #∈ω )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; Lset-suc )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL-fst )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; sh; i0; i1; i2; i3; i8; nn )
open import L.Coding.NumeralBound {ℓ} Ω♯r using ( module Bound )
open import L.Coding.CodeSet {ℓ} (NullResizing→Description nr) Ω♯r using ( AllCodes )
open import L.Coding.Model {ℓ} Ω♯r using ( container )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9; down; suc-out; suc-in; sndEx; sndAll; bothAll; sndEx-out; sndAll-in; bothAll-in; fillSnd; useSnd; useBoth; sndS )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags; shN )
open import L.Coding.EnvironmentTower {ℓ} (NullResizing→Description nr) Ω♯r using ( towerAt; module Tower )
open import L.Coding.SatisfactionClauses {ℓ} Ω♯r using ( tableAt )
open import L.Hierarchy {ℓ} (NullResizing→Description nr) Ω♯r using ( hierL-spec; IsHier; hier-out; hier-in; Values; Entries )
open import L.GCH.SkolemHull {ℓ} Ω♯r using ( module Cnt; erase-Δ₀; isOrd-at-p; Δ₀-isOrd-at-p; _⊨ₚ_ )
open import L.Coding.SatisfactionGraphSet {ℓ} (NullResizing→Description nr) Ω♯r using ( module SatGraph )
open import L.GCH.SatisfactionDescription {ℓ} nr Ω♯r using ( satAt; sat-complete )
open import L.GCH.DefinablePowerSetDescription {ℓ} nr Ω♯r using ( defAt; def-sound; def-complete )
open import L.GCH.AdequateStages {ℓ} nr Ω♯r using ( Adequate; module Adequate; module At; Lset∈suc )
```

<!--en-->
## The setting

That `a`{.Agda} is the stage `Lset p`{.Agda} is a statement about the whole recursion that builds the hierarchy below `p`{.Agda}, so no formula can read it off from `a`{.Agda} alone. The preceding chapters have made this recursion visible inside `L`. The table of the stages below an ordinal, the satisfaction table, the set of keys of formulas, the tower of environments and the definable power set are all described by bounded formulas. This chapter assembles these descriptions into one bounded formula `stageFo`{.Agda} in three variables `a`{.Agda}, `p`{.Agda} and `z`{.Agda}. It is meant to say that `p`{.Agda} is an ordinal and that `a`{.Agda} is the stage at `p`{.Agda}, with every witness it needs lying in the set `z`{.Agda}. Bounding all witnesses by `z`{.Agda} is what makes the formula bounded, and hence absolute. The price is that completeness needs a large `z`{.Agda}, which an adequate stage supplies.

The formula is built in layers. First come the pieces that describe one step of the hierarchy and a table recording many steps. Each piece comes with read lemmas that translate between its satisfaction and the facts it expresses. The pieces are then combined and their free variables bounded by `z`{.Agda}. Finally the two directions are proved: soundness (`stage-sound`{.Agda}), and completeness inside adequate stages (`stage-complete`{.Agda}).

We begin with notation. Elements of the constructible universe are sets of the hierarchy together with a proof of constructibility, and `S`{.Agda} is their type. Membership is `x ∈ᵗ y`{.Agda}. Satisfaction `γ ⊨ φ`{.Agda} of a formula in an environment of constructible sets is satisfaction in the constructible universe, a transitive class of the hierarchy, so bounded formulas are absolute for it (`abs₀`{.Agda}). The module `SemV`{.Agda} gives satisfaction in the hierarchy itself.
<!--zh-->
## 设定

「`a`{.Agda} 是[层]{.term-ref #stage} `Lset p`{.Agda}」这个断言涉及构造 `p`{.Agda} 之下整个层级的递归，所以没有公式能仅从 `a`{.Agda} 把它读出来。前面几章已经让这个递归在 `L` 内部可见。序数之下各[层]{.term-ref #stage}的表、满足关系表、公式的键之集、环境塔与可定义幂集，都已由有界公式描述。本章把这些描述装配成一条含三个变元 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 的有界公式 `stageFo`{.Agda}。它要说的是：`p`{.Agda} 是序数，`a`{.Agda} 是 `p`{.Agda} 处的[层]{.term-ref #stage}，所需的每个见证都在集合 `z`{.Agda} 中。用 `z`{.Agda} 界住全部见证，公式才是有界的，从而是绝对的。代价是完备性需要较大的 `z`{.Agda}，充分层提供这样的 `z`{.Agda}。

公式分层构造。首先是描述层级的一步和记录多步的表的各个部分，每个部分都配有读引理，在它的满足关系与它所表达的事实之间互相翻译。然后把各部分组合起来，并用 `z`{.Agda} 界住其中的自由变元。最后证明两个方向：可靠性 (`stage-sound`{.Agda})，以及充分层内的完备性 (`stage-complete`{.Agda})。

先从记号开始。可构造宇宙的元素是层级中的集合连同其可构造性的证明，`S`{.Agda} 是它们的类型。成员关系记作 `x ∈ᵗ y`{.Agda}。公式在可构造集合的环境中的满足关系 `γ ⊨ φ`{.Agda} 指可构造宇宙中的满足关系，可构造宇宙是层级的传递类，所以有界公式对它是绝对的 (`abs₀`{.Agda})。模块 `SemV`{.Agda} 给出层级本身中的满足关系。
<!--ja-->
## 設定

「`a`{.Agda} が段階 `Lset p`{.Agda} である」という主張は、`p`{.Agda} より下の階層を作る再帰全体についての主張なので、`a`{.Agda} だけからそれを読み取れる論理式はない。前の諸章がこの再帰を `L` の内部で見えるようにした。順序数より下の段階の表、充足関係表、論理式の鍵の集合、環境の塔、定義可能冪集合は、いずれも有界論理式で記述されている。本章はこれらの記述を、三つの変数 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} をもつ一つの有界論理式 `stageFo`{.Agda} にまとめる。この論理式が述べようとするのは、`p`{.Agda} が順序数であり、`a`{.Agda} が `p`{.Agda} における段階であり、必要な証人がすべて集合 `z`{.Agda} に属する、ということである。証人をすべて `z`{.Agda} で抑えることが、論理式を有界にし、したがって絶対的にする。代償は、完全性に大きな `z`{.Agda} が要ることであり、十分な段階がそれを供給する。

論理式は段をなして作られる。まず、階層の一歩と、多くの歩を記録する表を記述する部品が来る。各部品には読み補題が付き、その充足関係と、それが表す事実との間を翻訳する。次に部品を組み合わせ、その自由変数を `z`{.Agda} で抑える。最後に二つの方向、すなわち健全性 (`stage-sound`{.Agda}) と、十分な段階の内部での完全性 (`stage-complete`{.Agda}) を証明する。

記法から始める。構成可能宇宙の要素は、階層の集合に構成可能性の証明を添えたものであり、`S`{.Agda} はその型である。帰属関係は `x ∈ᵗ y`{.Agda} と書く。構成可能集合の環境での論理式の充足関係 `γ ⊨ φ`{.Agda} は、構成可能宇宙での充足関係である。構成可能宇宙は階層の推移的クラスなので、有界論理式はそれに対して絶対的である (`abs₀`{.Agda})。モジュール `SemV`{.Agda} は階層そのものでの充足関係を与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
```

<!--en-->
Positions in an environment are elements of the finite types `Fin n`{.Agda}. The function `weakenFin`{.Agda} includes `Fin n`{.Agda} into `Fin (suc n)`{.Agda} and keeps the position. We use it to keep the positions of ten numerals fixed when four further variables are placed behind them.
<!--zh-->
环境中的位置是有限类型 `Fin n`{.Agda} 的元素。函数 `weakenFin`{.Agda} 把 `Fin n`{.Agda} 包含进 `Fin (suc n)`{.Agda}，并保持位置不变。当在十个数码之后再放四个变元时，我们用它保持这十个数码的位置不动。
<!--ja-->
環境の位置は、有限型 `Fin n`{.Agda} の要素である。関数 `weakenFin`{.Agda} は `Fin n`{.Agda} を `Fin (suc n)`{.Agda} に含め、位置を保つ。十個の数項の後ろにさらに四つの変数を置くとき、十個の数項の位置を動かさないために、これを用いる。
<!--/-->

```agda
open import Cubical.Data.FinData using ( weakenFin )
```

<!--en-->
## The formulas

A bounded formula cannot form the definable power set of a stage, but it can recognize it. The formula `defIn w z N body`{.Agda} does so for the set at position `w`{.Agda}. It says that the definable power set of that set is a member `d`{.Agda} of the set at `z`{.Agda}, and that `body`{.Agda} holds of `d`{.Agda}, where `body`{.Agda} may mention the four variables the formula binds. The recognition uses the descriptions of the preceding chapters. Four bounded quantifiers over `z`{.Agda} choose a satisfaction table `T`{.Agda}, a set `C`{.Agda} of keys of formulas, a tower `E`{.Agda} of environments and the candidate `d`{.Agda}. Then `satAt`{.Agda} says that `T`{.Agda}, `C`{.Agda} and `E`{.Agda} are the genuine objects over the carrier at `w`{.Agda}, and `defAt`{.Agda} says that `d`{.Agda} consists of the subsets of that carrier cut out by the table. The positions `N`{.Agda} hold the numerals of the ten constructor tags, which these descriptions need, and `sh`{.Agda} and `shN`{.Agda} move positions past the new variables.
<!--zh-->
## 公式

有界公式不能形成[层]{.term-ref #stage}的可定义幂集，却可以识别它。公式 `defIn w z N body`{.Agda} 对位置 `w`{.Agda} 处的集合做这件事。它说，该集合的可定义幂集是 `z`{.Agda} 处集合的成员 `d`{.Agda}，并且 `body`{.Agda} 对 `d`{.Agda} 成立，其中 `body`{.Agda} 可以提到该公式约束的四个变元。识别使用前几章的描述。对 `z`{.Agda} 的四个有界量词选出满足关系表 `T`{.Agda}、公式的键之集 `C`{.Agda}、环境塔 `E`{.Agda} 和候选 `d`{.Agda}。然后 `satAt`{.Agda} 说 `T`{.Agda}、`C`{.Agda}、`E`{.Agda} 是 `w`{.Agda} 处载体上的真正对象，`defAt`{.Agda} 说 `d`{.Agda} 由该载体上被这张表切出的子集构成。位置 `N`{.Agda} 保存这些描述所需的十个构造子标签的数码，`sh`{.Agda} 与 `shN`{.Agda} 把位置移到新变元之后。
<!--ja-->
## 論理式

有界論理式は段階の定義可能冪集合を作れないが、認識することはできる。論理式 `defIn w z N body`{.Agda} は、位置 `w`{.Agda} にある集合についてそれを行う。その集合の定義可能冪集合が `z`{.Agda} にある集合の要素 `d`{.Agda} であり、`body`{.Agda} が `d`{.Agda} について成り立つ、と述べる。ここで `body`{.Agda} は、この論理式が束縛する四つの変数に言及できる。認識には前の諸章の記述を用いる。`z`{.Agda} についての四つの有界量化子が、充足関係表 `T`{.Agda}、論理式の鍵の集合 `C`{.Agda}、環境の塔 `E`{.Agda}、候補 `d`{.Agda} を選ぶ。次に `satAt`{.Agda} が、`T`{.Agda}、`C`{.Agda}、`E`{.Agda} が `w`{.Agda} にある台の上の本物の対象であることを述べ、`defAt`{.Agda} が、`d`{.Agda} がその台の部分集合のうち表で切り出されたものからなることを述べる。位置 `N`{.Agda} には、これらの記述が必要とする十個の構成子のタグの数項が入り、`sh`{.Agda} と `shN`{.Agda} は位置を新しい変数の分だけずらす。
<!--/-->

```agda
defIn : ∀ {k} → Fin k → Fin k → (Fin 10 → Fin k) → Formula S (4 + k) → Formula S k
defIn w z N body =
  ∃̇∈ (var z) (∃̇∈ (var (sh 1 z)) (∃̇∈ (var (sh 2 z)) (∃̇∈ (var (sh 3 z))
    (satAt i3 (sh 4 w) i2 i1 (shN 4 N) ∧̇ (defAt i0 (sh 4 w) i3 i2 (shN 4 N) ∧̇ body)))))
```

<!--en-->
Two formulas say that a set `v`{.Agda} is a union of definable power sets recorded in a table. The first, `intoAt v b f z N`{.Agda}, says that every element `x`{.Agda} of `v`{.Agda} lies in one of them. There are an index `c`{.Agda} in `b`{.Agda} and an entry `q`{.Agda} of the table `f`{.Agda} that pairs `c`{.Agda} with a set `w`{.Agda}, which is what `sndEx`{.Agda} expresses by binding the second component of the pair. Moreover `x`{.Agda} belongs to the definable power set of `w`{.Agda}, as stated by `defIn`{.Agda}.
<!--zh-->
两条公式合起来说，集合 `v`{.Agda} 是表中所记录的若干可定义幂集的并。第一条 `intoAt v b f z N`{.Agda} 说，`v`{.Agda} 的每个元素 `x`{.Agda} 都属于其中之一。存在 `b`{.Agda} 中的索引 `c`{.Agda} 和表 `f`{.Agda} 的条目 `q`{.Agda}，它把 `c`{.Agda} 同某个集合 `w`{.Agda} 配成对，这正是 `sndEx`{.Agda} 通过约束有序对的第二分量所表达的。而且 `x`{.Agda} 属于 `w`{.Agda} 的可定义幂集，这由 `defIn`{.Agda} 陈述。
<!--ja-->
二つの論理式は、集合 `v`{.Agda} が表に記録された定義可能冪集合の和であることを述べる。第一の `intoAt v b f z N`{.Agda} は、`v`{.Agda} の各要素 `x`{.Agda} がそのどれかに属することを述べる。`b`{.Agda} の中の添字 `c`{.Agda} と、表 `f`{.Agda} の項目 `q`{.Agda} で `c`{.Agda} をある集合 `w`{.Agda} と対にするものが存在する。これは `sndEx`{.Agda} が順序対の第二成分を束縛することで表すものである。さらに `x`{.Agda} は `w`{.Agda} の定義可能冪集合に属し、これは `defIn`{.Agda} が述べる。
<!--/-->

```agda
intoAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
intoAt v b f z N =
  ∀̇∈ (var v) (∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f))
    (sndEx i0 i1 (defIn i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)))))
```

<!--en-->
The second, `overAt v b f z N`{.Agda}, is the converse inclusion. For every index `c`{.Agda} in `b`{.Agda} and every entry `q`{.Agda} of `f`{.Agda} that pairs `c`{.Agda} with `w`{.Agda}, the definable power set of `w`{.Agda} is included in `v`{.Agda}. Here `sndAll`{.Agda} quantifies universally over the components of the pair, and `sh 9 v`{.Agda} keeps the position of `v`{.Agda} past the nine variables bound on the way.
<!--zh-->
第二条 `overAt v b f z N`{.Agda} 是反方向的包含。对 `b`{.Agda} 中每个索引 `c`{.Agda} 和 `f`{.Agda} 中每个把 `c`{.Agda} 同 `w`{.Agda} 配成对的条目 `q`{.Agda}，`w`{.Agda} 的可定义幂集都包含于 `v`{.Agda}。这里 `sndAll`{.Agda} 对有序对的分量作全称量化，`sh 9 v`{.Agda} 使 `v`{.Agda} 的位置越过沿途约束的九个变元。
<!--ja-->
第二の `overAt v b f z N`{.Agda} は、逆向きの包含である。`b`{.Agda} の各添字 `c`{.Agda} と、`c`{.Agda} を `w`{.Agda} と対にする `f`{.Agda} の各項目 `q`{.Agda} について、`w`{.Agda} の定義可能冪集合は `v`{.Agda} に含まれる。ここで `sndAll`{.Agda} は順序対の成分について全称量化し、`sh 9 v`{.Agda} は `v`{.Agda} の位置を、途中で束縛される九つの変数の分だけずらす。
<!--/-->

```agda
overAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
overAt v b f z N =
  ∀̇∈ (var b) (∀̇∈ (var (sh 1 f))
    (sndAll i0 i1 (defIn i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v))))))
```

<!--en-->
Together the two formulas say that `v`{.Agda} is the union of the definable power sets of the values recorded in `f`{.Agda} at the indices below `b`{.Agda}. When the table records the stages, this is the successor step of the hierarchy: the stage at `b`{.Agda} is the union of the definable power sets of the stages below it.
<!--zh-->
两条公式合起来说，`v`{.Agda} 是 `f`{.Agda} 在 `b`{.Agda} 之下各索引处所记录的值的可定义幂集的并。当表记录的是各[层]{.term-ref #stage}时，这就是层级的后继一步：`b`{.Agda} 处的[层]{.term-ref #stage}是其下各[层]{.term-ref #stage}的可定义幂集的并。
<!--ja-->
二つの論理式は合わせて、`v`{.Agda} が、`f`{.Agda} が `b`{.Agda} より下の添字に記録した値の定義可能冪集合の和であることを述べる。表が段階を記録しているとき、これは階層の後続の一歩である。`b`{.Agda} における段階は、その下の段階の定義可能冪集合の和である。
<!--/-->

```agda
stepAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
stepAt v b f z N = intoAt v b f z N ∧̇ overAt v b f z N
```

<!--en-->
The formula `approxAt f b z N`{.Agda} says that `f`{.Agda} is a table approximating the hierarchy up to `b`{.Agda}. The first conjunct is the domain condition: every index below `b`{.Agda} has an entry in `f`{.Agda}. The second says that every entry obeys the step clause at its own index. For an entry `q`{.Agda}, `bothAll`{.Agda} binds both components of the pair, the index and the recorded value, and `stepAt`{.Agda} then says that the value is the union of the definable power sets of the values recorded in the same table below the index.
<!--zh-->
公式 `approxAt f b z N`{.Agda} 说，`f`{.Agda} 是逼近 `b`{.Agda} 之前层级的表。第一个合取项是定义域条件：`b`{.Agda} 之下的每个索引在 `f`{.Agda} 中都有条目。第二个合取项说，每个条目都服从它自己索引处的一步条款。对条目 `q`{.Agda}，`bothAll`{.Agda} 约束有序对的两个分量，即索引和所记录的值，然后 `stepAt`{.Agda} 说该值是同一张表在该索引之下所记录的值的可定义幂集的并。
<!--ja-->
論理式 `approxAt f b z N`{.Agda} は、`f`{.Agda} が `b`{.Agda} までの階層を近似する表であることを述べる。第一の連言項は定義域の条件で、`b`{.Agda} より下のすべての添字が `f`{.Agda} に項目をもつ。第二の連言項は、各項目が自分の添字での一歩の条項に従うことを述べる。項目 `q`{.Agda} について、`bothAll`{.Agda} が順序対の二つの成分、すなわち添字と記録された値を束縛し、`stepAt`{.Agda} が、その値が同じ表の添字より下に記録された値の定義可能冪集合の和であることを述べる。
<!--/-->

```agda
approxAt : ∀ {m} → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
approxAt f b z N =
    ∀̇∈ (var b) (∃̇∈ (var (sh 1 f)) (sndEx i0 i1 ⊤̇))
  ∧̇ ∀̇∈ (var f) (bothAll i0 (stepAt i0 i1 (sh 4 f) (sh 4 z) (shN 4 N)))
```

<!--en-->
The formula `hierAt a p f z N`{.Agda} conjoins the two ideas. The table `f`{.Agda} approximates the hierarchy up to `p`{.Agda}, and the set `a`{.Agda} is the next step. The read lemmas below show that it is satisfied by `a`{.Agda}, `p`{.Agda} and a table recording the stages below `p`{.Agda} exactly when `a`{.Agda} is the stage at `p`{.Agda}.
<!--zh-->
公式 `hierAt a p f z N`{.Agda} 把这两个想法合取起来：表 `f`{.Agda} 逼近 `p`{.Agda} 之前的层级，集合 `a`{.Agda} 是下一步。下面的读引理表明，当 `f`{.Agda} 是记录 `p`{.Agda} 之下各[层]{.term-ref #stage}的表时，它被 `a`{.Agda}、`p`{.Agda} 与这张表满足，当且仅当 `a`{.Agda} 是 `p`{.Agda} 处的[层]{.term-ref #stage}。
<!--ja-->
論理式 `hierAt a p f z N`{.Agda} は、この二つの考えを連言にする。表 `f`{.Agda} が `p`{.Agda} までの階層を近似し、集合 `a`{.Agda} が次の一歩である。以下の読み補題が示すのは、`p`{.Agda} より下の段階を記録する表が与えられたとき、この論理式が `a`{.Agda}、`p`{.Agda}、その表によって充足されるのは、`a`{.Agda} が `p`{.Agda} における段階であるときに限る、ということである。
<!--/-->

```agda
hierAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
hierAt a p f z N = approxAt f p z N ∧̇ stepAt a p f z N
```

<!--en-->
A formula can name a numeral only through a position. The formula `pins N`{.Agda} pins the ten positions `N`{.Agda} down to the numerals 0 to 9. The set at `N f0`{.Agda} has no elements, and each of the following positions holds the successor of the previous one (`sucAtL`{.Agda}).
<!--zh-->
公式只能通过位置来指名数码。公式 `pins N`{.Agda} 把十个位置 `N`{.Agda} 固定为数码 0 到 9：`N f0`{.Agda} 处的集合没有元素，其后每个位置保存前一个位置的后继 (`sucAtL`{.Agda})。
<!--ja-->
論理式は数項を位置を通してしか指せない。論理式 `pins N`{.Agda} は、十個の位置 `N`{.Agda} を数項 0 から 9 に固定する。`N f0`{.Agda} にある集合は要素をもたず、続く各位置は直前の位置の後者を保持する (`sucAtL`{.Agda})。
<!--/-->

```agda
pins : ∀ {m} → (Fin 10 → Fin m) → Formula S m
pins N =
    ∀̇∈ (var (N f0)) ⊥̇
  ∧̇ ( sucAtL (N f0) (N f1) ∧̇ ( sucAtL (N f1) (N f2) ∧̇ ( sucAtL (N f2) (N f3)
  ∧̇ ( sucAtL (N f3) (N f4) ∧̇ ( sucAtL (N f4) (N f5) ∧̇ ( sucAtL (N f5) (N f6)
```

<!--en-->
The chain of successor conditions ends with the last pair of positions.
<!--zh-->
后继条件的链条以最后一对位置收尾。
<!--ja-->
後者の条件の連鎖は、最後の位置の対で終わる。
<!--/-->

```agda
  ∧̇ ( sucAtL (N f6) (N f7) ∧̇ ( sucAtL (N f7) (N f8) ∧̇ sucAtL (N f8) (N f9) ))))))))
```

<!--en-->
## Read lemmas

The formulas above are useful only together with lemmas that translate between their satisfaction and the facts they express. For each building block we prove a pair of such read lemmas. The one whose name ends in `-out` extracts the facts from the satisfaction, and the one whose name ends in `-in` proves the formula satisfied from the facts. Both are proved for an arbitrary environment `γ`{.Agda}, and the positions are parameters of the submodule that collects them.

### The numerals

The first block pins down the ten tag positions. Its read lemmas translate between `pins N`{.Agda} and the statement `Tags γ N`{.Agda} that the position `N k`{.Agda} holds the numeral `# (toℕ k)`{.Agda} for each `k`{.Agda}.
<!--zh-->
## 读引理

上面的公式只有配上读引理才有用，读引理在公式的满足关系与它所表达的事实之间互相翻译。对每个基本部件，我们证明一对这样的读引理。名字以 `-out` 结尾的从满足关系中提取事实，名字以 `-in` 结尾的则由事实证明公式被满足。两者都对任意环境 `γ`{.Agda} 证明，位置是收集它们的子模块的参数。

### 数码

第一个部件固定十个标签位置。它的读引理在 `pins N`{.Agda} 与陈述 `Tags γ N`{.Agda} 之间翻译，后者说对每个 `k`{.Agda}，位置 `N k`{.Agda} 保存数码 `# (toℕ k)`{.Agda}。
<!--ja-->
## 読み補題

上の論理式が役に立つのは、その充足関係と、それが表す事実との間を翻訳する補題と一緒のときだけである。各部品について、そのような読み補題の対を証明する。名前が `-out` で終わるものは充足関係から事実を取り出し、名前が `-in` で終わるものは事実から論理式が充足されることを証明する。どちらも任意の環境 `γ`{.Agda} について証明され、位置はそれらを集めるサブモジュールの引数である。

### 数項

最初の部品は十個のタグの位置を固定する。その読み補題は、`pins N`{.Agda} と、各 `k`{.Agda} について位置 `N k`{.Agda} が数項 `# (toℕ k)`{.Agda} を保持するという主張 `Tags γ N`{.Agda} の間を翻訳する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PinsRead {m : ℕ} (N : Fin 10 → Fin m) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`pins-out`{.Agda}) If the ten positions satisfy `pins N`{.Agda}, then they hold the numerals 0 to 9.
<!--zh-->
**引理** (`pins-out`{.Agda}) 若十个位置满足 `pins N`{.Agda}，则它们保存数码 0 到 9。
<!--ja-->
**補題** (`pins-out`{.Agda}) 十個の位置が `pins N`{.Agda} を満たすなら、それらは数項 0 から 9 を保持する。
<!--/-->

```agda
  pins-out : ⟨ γ ⊨ pins N ⟩♯ → Tags γ N
```

<!--en-->
**Proof** The satisfaction of `pins N`{.Agda} is a pair. Its first component `h0`{.Agda} says that the first position is empty, and its second component `hs`{.Agda} collects the nine successor conditions. We prove the tags one by one and assemble them in `go`{.Agda}.
<!--zh-->
**证明** `pins N`{.Agda} 的满足关系是一个有序对。第一个分量 `h0`{.Agda} 说第一个位置为空，第二个分量 `hs`{.Agda} 汇集九个后继条件。我们逐个证明标签，并在 `go`{.Agda} 中把它们装配起来。
<!--ja-->
**証明** `pins N`{.Agda} の充足関係は対である。第一成分 `h0`{.Agda} は最初の位置が空であることを述べ、第二成分 `hs`{.Agda} は九つの後者の条件を集める。タグを一つずつ証明し、`go`{.Agda} で組み立てる。
<!--/-->

```agda
  pins-out (h0 , hs) = go
    where
```

<!--en-->
The set at the first position has no elements, by `h0`{.Agda}, and the empty set has none either, so they are equal by extensionality. This is the tag `# 0`{.Agda}.
<!--zh-->
由 `h0`{.Agda}，第一个位置处的集合没有元素，空集也没有，所以由外延性它们相等。这就是标签 `# 0`{.Agda}。
<!--ja-->
最初の位置にある集合は、`h0`{.Agda} により要素をもたず、空集合も要素をもたないので、外延性によりそれらは等しい。これがタグ `# 0`{.Agda} である。
<!--/-->

```agda
    q0 : (lookup (N f0) γ) .fst ≡ # 0
    q0 = extensionality ((lookup (N f0) γ) .fst) ∅
      (λ y y∈ → ⊥*-rec (h0 (down (lookup (N f0) γ) y y∈) y∈))
      (λ y y∈ → ⊥₀-rec (∅-empty y y∈))
```

<!--en-->
A successor condition moves a numeral to the next one. If the set at `i`{.Agda} is `# k`{.Agda} and `sucAtL i j`{.Agda} holds, then the set at `j`{.Agda} is `# (suc k)`{.Agda}, by the read lemma `suc-out`{.Agda} for `sucAtL`{.Agda}.
<!--zh-->
后继条件把一个数码送到下一个。若 `i`{.Agda} 处的集合是 `# k`{.Agda}，且 `sucAtL i j`{.Agda} 成立，则 `j`{.Agda} 处的集合是 `# (suc k)`{.Agda}，这由 `sucAtL`{.Agda} 的读引理 `suc-out`{.Agda} 给出。
<!--ja-->
後者の条件は、数項を次の数項へ移す。`i`{.Agda} にある集合が `# k`{.Agda} で `sucAtL i j`{.Agda} が成り立つなら、`j`{.Agda} にある集合は `# (suc k)`{.Agda} である。これは `sucAtL`{.Agda} の読み補題 `suc-out`{.Agda} による。
<!--/-->

```agda
    up : (i j : Fin m) (k : ℕ) → ⟨ γ ⊨ sucAtL i j ⟩♯ → (lookup i γ) .fst ≡ # k
       → (lookup j γ) .fst ≡ # (suc k)
    up i j k h q = suc-out i j γ h ∙ cong sucV q
```

<!--en-->
Applying `up`{.Agda} to the successor conditions, which are projected out of `hs`{.Agda}, gives the tags 1 to 5 one after the other.
<!--zh-->
把 `up`{.Agda} 作用于从 `hs`{.Agda} 中投影出的后继条件，依次得到标签 1 到 5。
<!--ja-->
`hs`{.Agda} から射影した後者の条件に `up`{.Agda} を適用すると、タグ 1 から 5 が順に得られる。
<!--/-->

```agda
    q1 = up (N f0) (N f1) 0 (hs .fst) q0
    q2 = up (N f1) (N f2) 1 (hs .snd .fst) q1
    q3 = up (N f2) (N f3) 2 (hs .snd .snd .fst) q2
    q4 = up (N f3) (N f4) 3 (hs .snd .snd .snd .fst) q3
    q5 = up (N f4) (N f5) 4 (hs .snd .snd .snd .snd .fst) q4
```

<!--en-->
The same continues for the tags 6 to 9.
<!--zh-->
标签 6 到 9 同样继续得到。
<!--ja-->
タグ 6 から 9 も同様に続く。
<!--/-->

```agda
    q6 = up (N f5) (N f6) 5 (hs .snd .snd .snd .snd .snd .fst) q5
    q7 = up (N f6) (N f7) 6 (hs .snd .snd .snd .snd .snd .snd .fst) q6
    q8 = up (N f7) (N f8) 7 (hs .snd .snd .snd .snd .snd .snd .snd .fst) q7
    q9 = up (N f8) (N f9) 8 (hs .snd .snd .snd .snd .snd .snd .snd .snd) q8
```

<!--en-->
The function `go`{.Agda} assembles the ten equations into the statement `Tags γ N`{.Agda} by matching on the ten elements of `Fin 10`{.Agda}, written with `zero`{.Agda} and `suc`{.Agda}. Each case returns the equation proved above for that position, and the first four are as follows.
<!--zh-->
函数 `go`{.Agda} 对 `Fin 10`{.Agda} 的十个元素 (用 `zero`{.Agda} 和 `suc`{.Agda} 写出) 做模式匹配，把这十个等式装配成陈述 `Tags γ N`{.Agda}。每种情形返回上面为该位置证明的等式，前四个如下。
<!--ja-->
関数 `go`{.Agda} は、`zero`{.Agda} と `suc`{.Agda} で書かれた `Fin 10`{.Agda} の十個の要素でパターンマッチを行い、十個の等式を主張 `Tags γ N`{.Agda} に組み立てる。各場合は、その位置について上で証明した等式を返し、最初の四つは次のとおりである。
<!--/-->

```agda
    go : Tags γ N
    go zero = q0
    go (suc zero) = q1
    go (suc (suc zero)) = q2
    go (suc (suc (suc zero))) = q3
```

<!--en-->
The cases for positions 4 to 8 return `q4`{.Agda} to `q8`{.Agda}.
<!--zh-->
位置 4 到 8 的情形返回 `q4`{.Agda} 到 `q8`{.Agda}。
<!--ja-->
位置 4 から 8 の場合は `q4`{.Agda} から `q8`{.Agda} を返す。
<!--/-->

```agda
    go (suc (suc (suc (suc zero)))) = q4
    go (suc (suc (suc (suc (suc zero))))) = q5
    go (suc (suc (suc (suc (suc (suc zero)))))) = q6
    go (suc (suc (suc (suc (suc (suc (suc zero))))))) = q7
    go (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = q8
```

<!--en-->
The case for position 9 returns `q9`{.Agda}.
<!--zh-->
位置 9 的情形返回 `q9`{.Agda}。
<!--ja-->
位置 9 の場合は `q9`{.Agda} を返す。
<!--/-->

```agda
    go (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = q9
```

<!--en-->
**Lemma** (`pins-in`{.Agda}) Conversely, if the positions hold the numerals, then `pins N`{.Agda} is satisfied.
<!--zh-->
**引理** (`pins-in`{.Agda}) 反过来，若这些位置保存着数码，则 `pins N`{.Agda} 被满足。
<!--ja-->
**補題** (`pins-in`{.Agda}) 逆に、位置が数項を保持するなら、`pins N`{.Agda} は充足される。
<!--/-->

```agda
  pins-in : Tags γ N → ⟨ γ ⊨ pins N ⟩♯
```

<!--en-->
**Proof** The first component is the emptiness of the first position, which holds the empty set by the tag `tg f0`{.Agda}.
<!--zh-->
**证明** 第一个分量是第一个位置为空，它保存空集，由标签 `tg f0`{.Agda} 得到。
<!--ja-->
**証明** 第一成分は最初の位置が空であることで、タグ `tg f0`{.Agda} により、その位置は空集合を保持する。
<!--/-->

```agda
  pins-in tg =
      (λ x x∈ → ⊥₀-rec (∅-empty (x .fst) (subst (λ u → x .fst ∈ᵗ u) (tg f0) x∈)))
```

<!--en-->
The remaining components are the successor conditions between consecutive positions. Each equation between numerals holds by `refl`{.Agda}, since `# (suc k)`{.Agda} is defined as the successor of `# k`{.Agda}.
<!--zh-->
其余分量是相邻位置之间的后继条件。数码之间的每个等式都由 `refl`{.Agda} 成立，因为 `# (suc k)`{.Agda} 被定义为 `# k`{.Agda} 的后继。
<!--ja-->
残りの成分は、隣り合う位置の間の後者の条件である。数項の間の各等式は `refl`{.Agda} で成り立つ。`# (suc k)`{.Agda} が `# k`{.Agda} の後者として定義されているからである。
<!--/-->

```agda
    , ( st f0 f1 refl , ( st f1 f2 refl , ( st f2 f3 refl , ( st f3 f4 refl , ( st f4 f5 refl , ( st f5 f6 refl
    , ( st f6 f7 refl , ( st f7 f8 refl , st f8 f9 refl ))))))))
```

<!--en-->
The helper `st`{.Agda} turns such an equation, together with the tags of the two positions, into the satisfaction of `sucAtL`{.Agda}, by the read lemma `suc-in`{.Agda}.
<!--zh-->
辅助函数 `st`{.Agda} 把这样的等式连同两个位置的标签，借助读引理 `suc-in`{.Agda} 变成 `sucAtL`{.Agda} 的满足关系。
<!--ja-->
補助関数 `st`{.Agda} は、そのような等式と二つの位置のタグを、読み補題 `suc-in`{.Agda} によって `sucAtL`{.Agda} の充足関係に変える。
<!--/-->

```agda
    where
    st : (j k : Fin 10) → # (toℕ k) ≡ sucV (# (toℕ j)) → ⟨ γ ⊨ sucAtL (N j) (N k) ⟩♯
    st j k e = suc-in (N j) (N k) γ (tg k ∙ e ∙ cong sucV (sym (tg j)))
```

</div>
</details>

<!--en-->
### The definable power set

The read lemmas for `defIn`{.Agda} fix the positions `w`{.Agda} and `z`{.Agda}, the tag positions `N`{.Agda}, the formula `body`{.Agda}, an environment `δ`{.Agda} and the hypothesis `tg`{.Agda} that the tag positions hold the numerals. The lemma `defIn-out`{.Agda} extracts from the satisfaction of `defIn`{.Agda} the four sets and the facts about them, and `defIn-in`{.Agda} proves `defIn`{.Agda} satisfied from sets that are the canonical ones.
<!--zh-->
### 可定义幂集

`defIn`{.Agda} 的读引理固定位置 `w`{.Agda} 与 `z`{.Agda}、标签位置 `N`{.Agda}、公式 `body`{.Agda}、环境 `δ`{.Agda}，以及标签位置保存数码的假设 `tg`{.Agda}。引理 `defIn-out`{.Agda} 从 `defIn`{.Agda} 的满足关系中提取那四个集合和关于它们的事实，`defIn-in`{.Agda} 则由取为典范对象的集合证明 `defIn`{.Agda} 被满足。
<!--ja-->
### 定義可能冪集合

`defIn`{.Agda} の読み補題は、位置 `w`{.Agda} と `z`{.Agda}、タグの位置 `N`{.Agda}、論理式 `body`{.Agda}、環境 `δ`{.Agda}、タグの位置が数項を保持するという仮定 `tg`{.Agda} を固定する。補題 `defIn-out`{.Agda} は `defIn`{.Agda} の充足関係から四つの集合とそれらについての事実を取り出し、`defIn-in`{.Agda} は正準な対象である集合から `defIn`{.Agda} が充足されることを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefInRead {k : ℕ} (w z : Fin k) (N : Fin 10 → Fin k) (body : Formula S (4 + k))
  (δ : Vec S k) (tg : Tags δ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We write `Wv`{.Agda} and `Zv`{.Agda} for the underlying sets at the positions `w`{.Agda} and `z`{.Agda}.
<!--zh-->
我们用 `Wv`{.Agda} 与 `Zv`{.Agda} 表示位置 `w`{.Agda} 与 `z`{.Agda} 处的底层集合。
<!--ja-->
位置 `w`{.Agda} と `z`{.Agda} にある基礎となる集合を `Wv`{.Agda} と `Zv`{.Agda} と書く。
<!--/-->

```agda
  private
    Wv = (lookup w δ) .fst
    Zv = (lookup z δ) .fst
```

<!--en-->
The environment `δ4 T C E d`{.Agda} adds the four variables bound by `defIn`{.Agda} in front of `δ`{.Agda}. This is the environment in which `body`{.Agda} is read.
<!--zh-->
环境 `δ4 T C E d`{.Agda} 把 `defIn`{.Agda} 约束的四个变元加在 `δ`{.Agda} 之前。`body`{.Agda} 就在这个环境中读取。
<!--ja-->
環境 `δ4 T C E d`{.Agda} は、`defIn`{.Agda} が束縛する四つの変数を `δ`{.Agda} の前に加える。`body`{.Agda} はこの環境で読まれる。
<!--/-->

```agda
  δ4 : (T C E d : S) → Vec S (4 + k)
  δ4 T C E d = d ∷ E ∷ C ∷ T ∷ δ
```

<!--en-->
**Lemma** (`defIn-out`{.Agda}) If `defIn w z N body`{.Agda} is satisfied at `δ`{.Agda}, then there merely exist sets `T`{.Agda}, `C`{.Agda}, `E`{.Agda} and `d`{.Agda} such that `d`{.Agda} is a member of the set at `z`{.Agda}, `d`{.Agda} is the definable power set `𝒟ₒ Wv`{.Agda} of the set at `w`{.Agda}, and `body`{.Agda} is satisfied at the extended environment.
<!--zh-->
**引理** (`defIn-out`{.Agda}) 若 `defIn w z N body`{.Agda} 在 `δ`{.Agda} 处被满足，则仅仅存在集合 `T`{.Agda}、`C`{.Agda}、`E`{.Agda}、`d`{.Agda}，使 `d`{.Agda} 是 `z`{.Agda} 处集合的成员，`d`{.Agda} 是 `w`{.Agda} 处集合的可定义幂集 `𝒟ₒ Wv`{.Agda}，并且 `body`{.Agda} 在扩充后的环境中被满足。
<!--ja-->
**補題** (`defIn-out`{.Agda}) `defIn w z N body`{.Agda} が `δ`{.Agda} で充足されるなら、集合 `T`{.Agda}、`C`{.Agda}、`E`{.Agda}、`d`{.Agda} で次を満たすものが単に存在する。`d`{.Agda} は `z`{.Agda} にある集合の要素であり、`d`{.Agda} は `w`{.Agda} にある集合の定義可能冪集合 `𝒟ₒ Wv`{.Agda} であり、`body`{.Agda} は拡張された環境で充足される。
<!--/-->

```agda
  defIn-out : ⟨ δ ⊨ defIn w z N body ⟩♯
            → ∥ Σ[ T ∶ S ] Σ[ C ∶ S ] Σ[ E ∶ S ] Σ[ d ∶ S ]
                (d .fst ∈ᵗ Zv × ((d .fst ≡ 𝒟ₒ Wv) × ⟨ δ4 T C E d ⊨ body ⟩♯)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The four bounded quantifiers are unwrapped one after the other, the first three with `bind♯`{.Agda} and the innermost with `map♯`{.Agda}, because the goal is again a sheaf existential. The satisfaction of `satAt`{.Agda} and `defAt`{.Agda} that remains yields the equation `d ≡ 𝒟ₒ Wv`{.Agda} by the soundness theorem `def-sound`{.Agda} of the definable power set description, which applies because the tags are correct.
<!--zh-->
**证明** 四个有界量词依次被拆开，前三个用 `bind♯`{.Agda}，最内层的用 `map♯`{.Agda}，因为目标仍是层化存在量化。剩下的 `satAt`{.Agda} 与 `defAt`{.Agda} 的满足关系，借可定义幂集描述的可靠性定理 `def-sound`{.Agda} 给出等式 `d ≡ 𝒟ₒ Wv`{.Agda}，该定理适用，因为标签是正确的。
<!--ja-->
**証明** 四つの有界量化子を順に開く。最初の三つは `bind♯`{.Agda} で、最も内側は `map♯`{.Agda} で行う。ゴールがやはり層化存在量化だからである。残った `satAt`{.Agda} と `defAt`{.Agda} の充足関係から、定義可能冪集合の記述の健全性の定理 `def-sound`{.Agda} によって等式 `d ≡ 𝒟ₒ Wv`{.Agda} が得られる。タグが正しいので、この定理が適用できる。
<!--/-->

```agda
  defIn-out h = bind♯ h (λ { (T , (T∈ , h1)) → bind♯ h1 (λ { (C , (C∈ , h2)) →
    bind♯ h2 (λ { (E , (E∈ , h3)) → map♯ (λ { (d , (d∈ , (hs , (hd , hb)))) →
      T , C , E , d , ( d∈ , ( def-sound i0 (sh 4 w) i3 i2 i1 (shN 4 N) (δ4 T C E d) (lookup w δ) refl tg hs hd
                             , hb )) })
      h3 }) }) })
```

<!--en-->
**Lemma** (`defIn-in`{.Agda}) Conversely, let `W`{.Agda} be a constructible set at the position `w`{.Agda}, and let `T`{.Agda}, `C`{.Agda}, `E`{.Agda} and `d`{.Agda} be members of the set at `z`{.Agda} that equal the canonical objects over `W`{.Agda}: the satisfaction table `SatGraph.pairs W`{.Agda}, the set of keys `AllCodes W`{.Agda}, the tower `Tower.tower W`{.Agda} and the definable power set `𝒟ₒ`{.Agda} of `W`{.Agda}. If `body`{.Agda} holds of them, then `defIn w z N body`{.Agda} is satisfied.
<!--zh-->
**引理** (`defIn-in`{.Agda}) 反过来，设 `W`{.Agda} 是位置 `w`{.Agda} 处的可构造集合，`T`{.Agda}、`C`{.Agda}、`E`{.Agda}、`d`{.Agda} 是 `z`{.Agda} 处集合的成员，且等于 `W`{.Agda} 上的典范对象：满足关系表 `SatGraph.pairs W`{.Agda}、键之集 `AllCodes W`{.Agda}、环境塔 `Tower.tower W`{.Agda} 和 `W`{.Agda} 的可定义幂集 `𝒟ₒ`{.Agda}。若 `body`{.Agda} 对它们成立，则 `defIn w z N body`{.Agda} 被满足。
<!--ja-->
**補題** (`defIn-in`{.Agda}) 逆に、`W`{.Agda} を位置 `w`{.Agda} にある構成可能集合とし、`T`{.Agda}、`C`{.Agda}、`E`{.Agda}、`d`{.Agda} を `z`{.Agda} にある集合の要素で、`W`{.Agda} の上の正準な対象に等しいものとする。すなわち、充足関係表 `SatGraph.pairs W`{.Agda}、鍵の集合 `AllCodes W`{.Agda}、塔 `Tower.tower W`{.Agda}、`W`{.Agda} の定義可能冪集合 `𝒟ₒ`{.Agda} である。`body`{.Agda} がそれらについて成り立つなら、`defIn w z N body`{.Agda} は充足される。
<!--/-->

```agda
  defIn-in : (W : S) → Wv ≡ W .fst → (T C E d : S)
           → T .fst ∈ᵗ Zv → C .fst ∈ᵗ Zv → E .fst ∈ᵗ Zv → d .fst ∈ᵗ Zv
           → T .fst ≡ (SatGraph.pairs W) .fst → C .fst ≡ (AllCodes W) .fst → E .fst ≡ (Tower.tower W) .fst
           → d .fst ≡ 𝒟ₒ (W .fst) → ⟨ δ4 T C E d ⊨ body ⟩♯ → ⟨ δ ⊨ defIn w z N body ⟩♯
```

<!--en-->
**Proof** We introduce the four existential quantifiers with `∣_∣♯`{.Agda}, using the memberships of the sets in the set at `z`{.Agda}. The last component is the completeness theorem `def-complete`{.Agda} for the definable power set, applied to the satisfaction `hs`{.Agda} of the table description, together with `body`{.Agda}.
<!--zh-->
**证明** 我们用 `∣_∣♯`{.Agda} 引入这四个存在量词，所用的是各集合属于 `z`{.Agda} 处集合的成员关系。最后一个分量是可定义幂集的完备性定理 `def-complete`{.Agda}，它作用于表描述的满足关系 `hs`{.Agda}，连同 `body`{.Agda}。
<!--ja-->
**証明** 四つの存在量化子を `∣_∣♯`{.Agda} で導入する。このとき、各集合が `z`{.Agda} にある集合に属することを用いる。最後の成分は、定義可能冪集合の完全性の定理 `def-complete`{.Agda} を表の記述の充足関係 `hs`{.Agda} に適用したものと `body`{.Agda} である。
<!--/-->

```agda
  defIn-in W qw T C E d T∈ C∈ E∈ d∈ qT qC qE qd hb =
    ∣ T , ( T∈ , ∣ C , ( C∈ , ∣ E , ( E∈ , ∣ d , ( d∈ , ( hs
      , ( def-complete i0 (sh 4 w) i3 i2 i1 (shN 4 N) (δ4 T C E d) W qw tg hs qd , hb ))) ∣♯ ) ∣♯ ) ∣♯ ) ∣♯
```

<!--en-->
The satisfaction `hs`{.Agda} of the table description comes from the completeness theorem `sat-complete`{.Agda} of the satisfaction description, at the canonical table, set of keys and tower over `W`{.Agda}.
<!--zh-->
表描述的满足关系 `hs`{.Agda} 来自满足关系描述的完备性定理 `sat-complete`{.Agda}，作用于 `W`{.Agda} 上的典范表、键之集与环境塔。
<!--ja-->
表の記述の充足関係 `hs`{.Agda} は、充足関係の記述の完全性の定理 `sat-complete`{.Agda} から得られ、`W`{.Agda} の上の正準な表、鍵の集合、塔に適用される。
<!--/-->

```agda
    where
    hs : ⟨ δ4 T C E d ⊨ satAt i3 (sh 4 w) i2 i1 (shN 4 N) ⟩♯
    hs = sat-complete i3 (sh 4 w) i2 i1 (shN 4 N) (δ4 T C E d) W qw qT qC qE tg
```

</div>
</details>

<!--en-->
### What the bound must supply

Completeness needs the witnesses that `defIn`{.Agda} quantifies over to lie in the bound. The type `Supply Zv c oc`{.Agda} says that, for the stage at an ordinal `c`{.Agda}, three of them belong to the set `Zv`{.Agda}: the satisfaction table, the set of keys and the tower of environments over the carrier `Lset c`{.Agda}.
<!--zh-->
### 界集必须提供什么

完备性需要 `defIn`{.Agda} 所量化的见证落在界集中。类型 `Supply Zv c oc`{.Agda} 说，对序数 `c`{.Agda} 处的[层]{.term-ref #stage}，其中三个属于集合 `Zv`{.Agda}：载体 `Lset c`{.Agda} 上的满足关系表、键之集和环境塔。
<!--ja-->
### 界集合が供給すべきもの

完全性には、`defIn`{.Agda} が量化する証人が界集合に入っている必要がある。型 `Supply Zv c oc`{.Agda} は、順序数 `c`{.Agda} における段階について、そのうち三つが集合 `Zv`{.Agda} に属することを述べる。台 `Lset c`{.Agda} の上の充足関係表、鍵の集合、環境の塔である。
<!--/-->

```agda
Supply : (Zv c : V♯) → IsOrd c → Type (ℓ-suc ℓ)
Supply Zv c oc =
    (SatGraph.pairs (LsetS c oc)) .fst ∈ᵗ Zv
```

<!--en-->
The fourth is the definable power set, which is the next stage `Lset (sucV c)`{.Agda}. With it the four sets that `defIn`{.Agda} asks for are in `Zv`{.Agda}.
<!--zh-->
第四个是可定义幂集，也就是下一[层]{.term-ref #stage} `Lset (sucV c)`{.Agda}。有了它，`defIn`{.Agda} 所要求的四个集合就都在 `Zv`{.Agda} 中。
<!--ja-->
四つ目は定義可能冪集合で、これは次の段階 `Lset (sucV c)`{.Agda} である。これで、`defIn`{.Agda} が求める四つの集合がすべて `Zv`{.Agda} に入る。
<!--/-->

```agda
  × ( (AllCodes (LsetS c oc)) .fst ∈ᵗ Zv
  × ( (Tower.tower (LsetS c oc)) .fst ∈ᵗ Zv
  × Lset (sucV c) ∈ᵗ Zv ))
```

<!--en-->
### One step of the hierarchy

The read lemmas for `stepAt`{.Agda} relate its satisfaction to the equation of the set at `v`{.Agda} with the stage `Lset Bv`{.Agda}, assuming that the table at `f`{.Agda} is correct below `Bv`{.Agda} (`Values`{.Agda}) and has an entry at each index (`Entries`{.Agda}). The lemma `step-out`{.Agda} derives the equation from the satisfaction. The lemma `step-in`{.Agda} derives the satisfaction from the equation, and it needs the bound to supply the witnesses of every stage below `Bv`{.Agda}.
<!--zh-->
### 层级的一步

`stepAt`{.Agda} 的读引理把它的满足关系同 `v`{.Agda} 处的集合等于[层]{.term-ref #stage} `Lset Bv`{.Agda} 的等式联系起来，前提是 `f`{.Agda} 处的表在 `Bv`{.Agda} 之下是正确的 (`Values`{.Agda})，并且每个索引处都有条目 (`Entries`{.Agda})。引理 `step-out`{.Agda} 由满足关系推出等式。引理 `step-in`{.Agda} 由等式推出满足关系，并要求界集提供 `Bv`{.Agda} 之下每个[层]{.term-ref #stage}的见证。
<!--ja-->
### 階層の一歩

`stepAt`{.Agda} の読み補題は、その充足関係を、`v`{.Agda} にある集合が段階 `Lset Bv`{.Agda} に等しいという等式に結び付ける。前提は、`f`{.Agda} にある表が `Bv`{.Agda} より下で正しく (`Values`{.Agda})、各添字に項目がある (`Entries`{.Agda}) ことである。補題 `step-out`{.Agda} は充足関係から等式を導き、補題 `step-in`{.Agda} は等式から充足関係を導く。`step-in`{.Agda} は、界集合が `Bv`{.Agda} より下のすべての段階の証人を供給することを要求する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module StepRead {m : ℕ} (v b f z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We name the underlying sets at the four positions.
<!--zh-->
我们给四个位置处的底层集合命名。
<!--ja-->
四つの位置にある基礎となる集合に名前を付ける。
<!--/-->

```agda
  private
    Vv = (lookup v γ) .fst
    Bv = (lookup b γ) .fst
    Fv = (lookup f γ) .fst
    Zv = (lookup z γ) .fst
```

<!--en-->
The formula `intoBody`{.Agda} is what `intoAt`{.Agda} places under `sndEx`{.Agda}: the definable power set of the second component of the pair contains the element `x`{.Agda}. It lives in a context with five more variables than `γ`{.Agda}.
<!--zh-->
公式 `intoBody`{.Agda} 是 `intoAt`{.Agda} 放在 `sndEx`{.Agda} 之下的部分：有序对的第二分量的可定义幂集含有元素 `x`{.Agda}。它所在的语境比 `γ`{.Agda} 多五个变元。
<!--ja-->
論理式 `intoBody`{.Agda} は、`intoAt`{.Agda} が `sndEx`{.Agda} の下に置くものである。順序対の第二成分の定義可能冪集合が要素 `x`{.Agda} を含む。これは `γ`{.Agda} より五つ多い変数をもつ文脈にある。
<!--/-->

```agda
    intoBody : Formula S (5 + m)
    intoBody = defIn i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)
```

<!--en-->
Likewise `overBody`{.Agda} is what `overAt`{.Agda} places under `sndAll`{.Agda}: every element of the definable power set of the second component belongs to the set at `v`{.Agda}. Its context has four more variables.
<!--zh-->
同样，`overBody`{.Agda} 是 `overAt`{.Agda} 放在 `sndAll`{.Agda} 之下的部分：第二分量的可定义幂集的每个元素都属于 `v`{.Agda} 处的集合。它的语境多四个变元。
<!--ja-->
同様に `overBody`{.Agda} は、`overAt`{.Agda} が `sndAll`{.Agda} の下に置くものである。第二成分の定義可能冪集合のすべての要素が、`v`{.Agda} にある集合に属する。その文脈には四つ多い変数がある。
<!--/-->

```agda
    overBody : Formula S (4 + m)
    overBody = defIn i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
```

<!--en-->
**Lemma** (`step-out`{.Agda}) If `stepAt v b f z N`{.Agda} is satisfied at `γ`{.Agda} and the table at `f`{.Agda} is correct and has entries below `Bv`{.Agda}, then the set at `v`{.Agda} is the stage `Lset Bv`{.Agda}.
<!--zh-->
**引理** (`step-out`{.Agda}) 若 `stepAt v b f z N`{.Agda} 在 `γ`{.Agda} 处被满足，且 `f`{.Agda} 处的表在 `Bv`{.Agda} 之下正确并有条目，则 `v`{.Agda} 处的集合是[层]{.term-ref #stage} `Lset Bv`{.Agda}。
<!--ja-->
**補題** (`step-out`{.Agda}) `stepAt v b f z N`{.Agda} が `γ`{.Agda} で充足され、`f`{.Agda} にある表が `Bv`{.Agda} より下で正しく項目をもつなら、`v`{.Agda} にある集合は段階 `Lset Bv`{.Agda} である。
<!--/-->

```agda
  step-out : ⟨ γ ⊨ stepAt v b f z N ⟩♯ → Values (lookup f γ) Bv → Entries (lookup f γ) Bv → Vv ≡ Lset Bv
```

<!--en-->
**Proof** By extensionality it suffices to show the two inclusions. The function `fwd`{.Agda} shows that every element of the set at `v`{.Agda} lies in the stage, and `bwd`{.Agda} shows the converse.
<!--zh-->
**证明** 由外延性，只需证明两个包含关系。函数 `fwd`{.Agda} 证明 `v`{.Agda} 处集合的每个元素都在[层]{.term-ref #stage}中，`bwd`{.Agda} 证明反方向。
<!--ja-->
**証明** 外延性により、二つの包含を示せばよい。関数 `fwd`{.Agda} は、`v`{.Agda} にある集合のすべての要素が段階に属することを示し、`bwd`{.Agda} は逆を示す。
<!--/-->

```agda
  step-out (hi , ho) vals ents = extensionality Vv (Lset Bv) fwd bwd
    where
    fwd : (x : V♯) → x ∈ᵗ Vv → x ∈ᵗ Lset Bv
```

<!--en-->
For `fwd`{.Agda}, let `x`{.Agda} be an element of the set at `v`{.Agda}. The goal is a membership proposition, so `recΩ`{.Agda} can unpack the existentials of `intoAt`{.Agda} one after the other. They give an index `c`{.Agda} below `Bv`{.Agda}, then an entry `q`{.Agda} of the table, then the components `w`{.Agda} and the container `s`{.Agda} of the pair `q`{.Agda}, and finally the four sets of `defIn`{.Agda} together with the facts about them.
<!--zh-->
对 `fwd`{.Agda}，设 `x`{.Agda} 是 `v`{.Agda} 处集合的元素。目标是成员关系命题，所以 `recΩ`{.Agda} 可以依次拆开 `intoAt`{.Agda} 的存在量词。它们依次给出 `Bv`{.Agda} 之下的索引 `c`{.Agda}、表的条目 `q`{.Agda}、有序对 `q`{.Agda} 的分量 `w`{.Agda} 与容器 `s`{.Agda}，最后是 `defIn`{.Agda} 的四个集合和关于它们的事实。
<!--ja-->
`fwd`{.Agda} では、`x`{.Agda} を `v`{.Agda} にある集合の要素とする。ゴールは帰属の命題なので、`recΩ`{.Agda} で `intoAt`{.Agda} の存在量化子を順に開ける。それらは、`Bv`{.Agda} より下の添字 `c`{.Agda}、表の項目 `q`{.Agda}、順序対 `q`{.Agda} の成分 `w`{.Agda} と容器 `s`{.Agda}、そして最後に `defIn`{.Agda} の四つの集合とそれらについての事実を与える。
<!--/-->

```agda
    fwd x x∈ = recΩ (x ∈ Lset Bv) (λ { (c , (c∈ , h1)) → recΩ (x ∈ Lset Bv)
      (λ { (q , (q∈ , h2)) → recΩ (x ∈ Lset Bv) (λ { (w , s , (eq , h3)) →
        recΩ (x ∈ Lset Bv) (λ { (T , C , E , d , (d∈ , (qd , hx))) →
```

<!--en-->
From these facts, `x`{.Agda} lies in `d`{.Agda}, and `d`{.Agda} is the definable power set of `w`{.Agda}. The table is correct, so `w`{.Agda} is the stage `Lset c`{.Agda}, and `Lset-in`{.Agda} places `x`{.Agda} in the stage `Lset Bv`{.Agda}.
<!--zh-->
由这些事实，`x`{.Agda} 属于 `d`{.Agda}，而 `d`{.Agda} 是 `w`{.Agda} 的可定义幂集。表是正确的，所以 `w`{.Agda} 是[层]{.term-ref #stage} `Lset c`{.Agda}，`Lset-in`{.Agda} 把 `x`{.Agda} 放进[层]{.term-ref #stage} `Lset Bv`{.Agda}。
<!--ja-->
これらの事実から、`x`{.Agda} は `d`{.Agda} に属し、`d`{.Agda} は `w`{.Agda} の定義可能冪集合である。表は正しいので `w`{.Agda} は段階 `Lset c`{.Agda} であり、`Lset-in`{.Agda} が `x`{.Agda} を段階 `Lset Bv`{.Agda} に置く。
<!--/-->

```agda
          Lset-in Bv (c .fst) x c∈
            (subst (λ u → x ∈ᵗ u)
              (qd ∙ cong 𝒟ₒ (vals c w c∈ (subst (λ u → u ∈ᵗ Fv) eq q∈))) hx) })
```

<!--en-->
The facts about the four sets come from the read lemma `defIn-out`{.Agda} applied to the satisfaction `h3`{.Agda}, and the pair `q`{.Agda} with its components comes from `sndEx-out`{.Agda} applied to `h2`{.Agda}.
<!--zh-->
关于四个集合的事实来自读引理 `defIn-out`{.Agda} 作用于满足关系 `h3`{.Agda}，有序对 `q`{.Agda} 及其分量来自 `sndEx-out`{.Agda} 作用于 `h2`{.Agda}。
<!--ja-->
四つの集合についての事実は、読み補題 `defIn-out`{.Agda} を充足関係 `h3`{.Agda} に適用して得られ、順序対 `q`{.Agda} とその成分は、`sndEx-out`{.Agda} を `h2`{.Agda} に適用して得られる。
<!--/-->

```agda
        (DefInRead.defIn-out i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0) (w ∷ s ∷ q ∷ c ∷ xS ∷ γ) tg h3) })
        (sndEx-out i0 i1 intoBody (q ∷ c ∷ xS ∷ γ) h2) })
```

<!--en-->
The last two lines supply the existentials that the eliminations consume: `h1`{.Agda} for the entry, and the satisfaction `hi`{.Agda} of `intoAt`{.Agda} at the element `x`{.Agda} for the index.
<!--zh-->
最后两行提供各个消去所消耗的存在量词：条目对应 `h1`{.Agda}，索引对应 `intoAt`{.Agda} 的满足关系 `hi`{.Agda} 在元素 `x`{.Agda} 处的取值。
<!--ja-->
最後の二行は、各除去が消費する存在量化子を供給する。項目には `h1`{.Agda}、添字には `intoAt`{.Agda} の充足関係 `hi`{.Agda} の要素 `x`{.Agda} での値が使われる。
<!--/-->

```agda
      h1 })
      (hi xS x∈)
```

<!--en-->
The element `xS`{.Agda} is `x`{.Agda} as an element of the carrier `S`{.Agda}. The function `down`{.Agda} produces it from the membership, since the constructible universe is transitive.
<!--zh-->
元素 `xS`{.Agda} 是作为载体 `S`{.Agda} 的元素的 `x`{.Agda}。函数 `down`{.Agda} 由成员关系产生它，因为可构造宇宙是传递的。
<!--ja-->
要素 `xS`{.Agda} は、台 `S`{.Agda} の要素としての `x`{.Agda} である。構成可能宇宙が推移的なので、関数 `down`{.Agda} が帰属からそれを作る。
<!--/-->

```agda
      where
      xS : S
      xS = down (lookup v γ) x x∈
```

<!--en-->
For `bwd`{.Agda}, let `x`{.Agda} be an element of the stage `Lset Bv`{.Agda}. By `Lset-out`{.Agda}, it belongs to the definable power set of `Lset δ`{.Agda} for some `δ`{.Agda} below `Bv`{.Agda}, and we continue with such a `δ`{.Agda} in `put`{.Agda}.
<!--zh-->
对 `bwd`{.Agda}，设 `x`{.Agda} 是[层]{.term-ref #stage} `Lset Bv`{.Agda} 的元素。由 `Lset-out`{.Agda}，它属于某个 `Bv`{.Agda} 之下的 `δ`{.Agda} 的 `Lset δ`{.Agda} 的可定义幂集，我们在 `put`{.Agda} 中用这样的 `δ`{.Agda} 继续。
<!--ja-->
`bwd`{.Agda} では、`x`{.Agda} を段階 `Lset Bv`{.Agda} の要素とする。`Lset-out`{.Agda} により、`x`{.Agda} は `Bv`{.Agda} より下のある `δ`{.Agda} について `Lset δ`{.Agda} の定義可能冪集合に属する。そのような `δ`{.Agda} を使って `put`{.Agda} で続ける。
<!--/-->

```agda
    bwd : (x : V♯) → x ∈ᵗ Lset Bv → x ∈ᵗ Vv
    bwd x x∈ = recΩ (x ∈ Vv) put (Lset-out Bv x x∈)
      where
```

<!--en-->
Given `δ`{.Agda}, the goal is again a membership, so `recΩ`{.Agda} unpacks existentials. They come from `defIn-out`{.Agda} applied to an instance of `overAt`{.Agda} at the index and the entry of `δ`{.Agda}, which is built in the `where`{.Agda} block below.
<!--zh-->
给定 `δ`{.Agda}，目标仍是成员关系，所以 `recΩ`{.Agda} 拆开存在量词。它们来自 `defIn-out`{.Agda} 作用于 `overAt`{.Agda} 在 `δ`{.Agda} 的索引与条目处的实例，该实例在下面的 `where`{.Agda} 块中构造。
<!--ja-->
`δ`{.Agda} が与えられると、ゴールはやはり帰属なので、`recΩ`{.Agda} が存在量化子を開く。それらは、`overAt`{.Agda} の `δ`{.Agda} の添字と項目における具体例に `defIn-out`{.Agda} を適用して得られ、その具体例は以下の `where`{.Agda} ブロックで作られる。
<!--/-->

```agda
      put : Σ[ δ ∶ V♯ ] (δ ∈ᵗ Bv × x ∈ᵗ 𝒟ₒ (Lset δ)) → x ∈ᵗ Vv
      put (δ , (δ∈ , xD)) = recΩ (x ∈ Vv)
```

<!--en-->
Once the four sets are unpacked, `d`{.Agda} is the definable power set of the stage `Lset δ`{.Agda}, so `x`{.Agda} belongs to `d`{.Agda}. The satisfied body says that every element of `d`{.Agda} belongs to the set at `v`{.Agda}, and `hsub`{.Agda} applies to `x`{.Agda}.
<!--zh-->
四个集合拆开之后，`d`{.Agda} 是[层]{.term-ref #stage} `Lset δ`{.Agda} 的可定义幂集，所以 `x`{.Agda} 属于 `d`{.Agda}。被满足的公式体说 `d`{.Agda} 的每个元素都属于 `v`{.Agda} 处的集合，`hsub`{.Agda} 作用于 `x`{.Agda}。
<!--ja-->
四つの集合を開くと、`d`{.Agda} は段階 `Lset δ`{.Agda} の定義可能冪集合であり、`x`{.Agda} は `d`{.Agda} に属する。充足された本体は、`d`{.Agda} のすべての要素が `v`{.Agda} にある集合に属することを述べ、`hsub`{.Agda} が `x`{.Agda} に適用される。
<!--/-->

```agda
        (λ { (T , C , E , d , (d∈ , (qd , hsub))) →
          hsub (down d x (subst (λ u → x ∈ᵗ u) (sym qd) xD)) (subst (λ u → x ∈ᵗ u) (sym qd) xD) })
```

<!--en-->
The satisfaction that is unpacked is `overAt`{.Agda} at the index `c`{.Agda} and the entry `q`{.Agda}. It comes from the hypothesis `ho`{.Agda}, the second conjunct of `stepAt`{.Agda}, and `useSnd`{.Agda} instantiates its `sndAll`{.Agda} at the pair `q`{.Agda} with second component `w`{.Agda}.
<!--zh-->
被拆开的满足关系是 `overAt`{.Agda} 在索引 `c`{.Agda} 与条目 `q`{.Agda} 处的实例。它来自假设 `ho`{.Agda}，即 `stepAt`{.Agda} 的第二个合取项，`useSnd`{.Agda} 把其中的 `sndAll`{.Agda} 在第二分量为 `w`{.Agda} 的有序对 `q`{.Agda} 处实例化。
<!--ja-->
開かれる充足関係は、添字 `c`{.Agda} と項目 `q`{.Agda} における `overAt`{.Agda} である。これは仮定 `ho`{.Agda}、すなわち `stepAt`{.Agda} の第二の連言項から得られ、`useSnd`{.Agda} がその `sndAll`{.Agda} を、第二成分が `w`{.Agda} である順序対 `q`{.Agda} で具体化する。
<!--/-->

```agda
        (DefInRead.defIn-out i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
          (w ∷ container q c w refl .fst ∷ q ∷ c ∷ γ) tg
          (useSnd i0 (q ∷ c ∷ γ) c w refl overBody i1 refl (ho c δ∈ q (ents c δ∈))))
```

<!--en-->
The index `c`{.Agda} is `δ`{.Agda} as an element of `S`{.Agda}.
<!--zh-->
索引 `c`{.Agda} 是作为 `S`{.Agda} 的元素的 `δ`{.Agda}。
<!--ja-->
添字 `c`{.Agda} は、`S`{.Agda} の要素としての `δ`{.Agda} である。
<!--/-->

```agda
        where
        c : S
        c = down (lookup b γ) δ δ∈
```

<!--en-->
The entry `q`{.Agda} is the pair of `δ`{.Agda} with `Lset δ`{.Agda} in the table, which exists because the table has an entry at every index below `Bv`{.Agda} (`ents`{.Agda}).
<!--zh-->
条目 `q`{.Agda} 是表中 `δ`{.Agda} 同 `Lset δ`{.Agda} 的有序对，它存在，因为表在 `Bv`{.Agda} 之下的每个索引处都有条目 (`ents`{.Agda})。
<!--ja-->
項目 `q`{.Agda} は、表の中の `δ`{.Agda} と `Lset δ`{.Agda} の順序対であり、表が `Bv`{.Agda} より下のすべての添字に項目をもつ (`ents`{.Agda}) ので存在する。
<!--/-->

```agda
        q : S
        q = down (lookup f γ) (pr δ (Lset δ)) (ents c δ∈)
```

<!--en-->
The second component `w`{.Agda} of the pair `q`{.Agda} is read off by `sndS`{.Agda}.
<!--zh-->
有序对 `q`{.Agda} 的第二分量 `w`{.Agda} 由 `sndS`{.Agda} 读出。
<!--ja-->
順序対 `q`{.Agda} の第二成分 `w`{.Agda} は `sndS`{.Agda} で読み取る。
<!--/-->

```agda
        w : S
        w = sndS q δ (Lset δ) refl
```

<!--en-->
**Lemma** (`step-in`{.Agda}) Conversely, suppose `Bv`{.Agda} is an ordinal, the set at `v`{.Agda} is the stage `Lset Bv`{.Agda}, the table is correct and has entries below `Bv`{.Agda}, and the bound supplies the witnesses of every stage below `Bv`{.Agda}. Then `stepAt v b f z N`{.Agda} is satisfied.
<!--zh-->
**引理** (`step-in`{.Agda}) 反过来，设 `Bv`{.Agda} 是序数，`v`{.Agda} 处的集合是[层]{.term-ref #stage} `Lset Bv`{.Agda}，表在 `Bv`{.Agda} 之下正确并有条目，且界集提供 `Bv`{.Agda} 之下每个[层]{.term-ref #stage}的见证。则 `stepAt v b f z N`{.Agda} 被满足。
<!--ja-->
**補題** (`step-in`{.Agda}) 逆に、`Bv`{.Agda} が順序数で、`v`{.Agda} にある集合が段階 `Lset Bv`{.Agda} であり、表が `Bv`{.Agda} より下で正しく項目をもち、界集合が `Bv`{.Agda} より下のすべての段階の証人を供給するとする。このとき `stepAt v b f z N`{.Agda} は充足される。
<!--/-->

```agda
  step-in : (ob : IsOrd Bv) → Vv ≡ Lset Bv → Values (lookup f γ) Bv → Entries (lookup f γ) Bv
          → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Bv → Supply Zv c oc)
          → ⟨ γ ⊨ stepAt v b f z N ⟩♯
```

<!--en-->
**Proof** The two conjuncts of `stepAt`{.Agda} are `into`{.Agda} and `over`{.Agda}.
<!--zh-->
**证明** `stepAt`{.Agda} 的两个合取项是 `into`{.Agda} 与 `over`{.Agda}。
<!--ja-->
**証明** `stepAt`{.Agda} の二つの連言項は `into`{.Agda} と `over`{.Agda} である。
<!--/-->

```agda
  step-in ob vq vals ents sup = into , over
    where
```

<!--en-->
For `into`{.Agda}, let `x`{.Agda} be an element of the set at `v`{.Agda}. That set is `Lset Bv`{.Agda}, so `Lset-out`{.Agda} gives `δ`{.Agda} below `Bv`{.Agda} with `x`{.Agda} in the definable power set of `Lset δ`{.Agda}. The goal is a satisfaction of a formula, and `recΩ`{.Agda} continues with `put`{.Agda}.
<!--zh-->
对 `into`{.Agda}，设 `x`{.Agda} 是 `v`{.Agda} 处集合的元素。该集合是 `Lset Bv`{.Agda}，所以 `Lset-out`{.Agda} 给出 `Bv`{.Agda} 之下的 `δ`{.Agda}，使 `x`{.Agda} 属于 `Lset δ`{.Agda} 的可定义幂集。目标是一条公式的满足关系，`recΩ`{.Agda} 用 `put`{.Agda} 继续。
<!--ja-->
`into`{.Agda} では、`x`{.Agda} を `v`{.Agda} にある集合の要素とする。その集合は `Lset Bv`{.Agda} なので、`Lset-out`{.Agda} が `Bv`{.Agda} より下の `δ`{.Agda} で、`x`{.Agda} が `Lset δ`{.Agda} の定義可能冪集合に属するものを与える。ゴールは論理式の充足関係であり、`recΩ`{.Agda} が `put`{.Agda} で続ける。
<!--/-->

```agda
    into : ⟨ γ ⊨ intoAt v b f z N ⟩♯
    into x x∈ = recΩ ((x ∷ γ) ⊨ ∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f)) (sndEx i0 i1 intoBody))) put
                  (Lset-out Bv (x .fst) (subst (λ u → x .fst ∈ᵗ u) vq x∈))
```

<!--en-->
The function `put`{.Agda} must exhibit the witnesses that `intoAt`{.Agda} asks for.
<!--zh-->
函数 `put`{.Agda} 必须给出 `intoAt`{.Agda} 所要求的见证。
<!--ja-->
関数 `put`{.Agda} は、`intoAt`{.Agda} が求める証人を示さなければならない。
<!--/-->

```agda
      where
      put : Σ[ δ ∶ V♯ ] (δ ∈ᵗ Bv × x .fst ∈ᵗ 𝒟ₒ (Lset δ))
          → ⟨ (x ∷ γ) ⊨ ∃̇∈ (var (sh 1 b)) (∃̇∈ (var (sh 2 f)) (sndEx i0 i1 intoBody)) ⟩♯
```

<!--en-->
The witnesses are the index `c`{.Agda}, which belongs to `Bv`{.Agda}, and the entry `q`{.Agda} of the table, which exists by `ents`{.Agda}. The function `fillSnd`{.Agda} then instantiates `sndEx`{.Agda} at the pair `q`{.Agda} with second component `w`{.Agda} and the satisfaction `hb`{.Agda} of the `defIn`{.Agda} body.
<!--zh-->
见证是属于 `Bv`{.Agda} 的索引 `c`{.Agda}，以及由 `ents`{.Agda} 存在的表的条目 `q`{.Agda}。然后函数 `fillSnd`{.Agda} 在第二分量为 `w`{.Agda} 的有序对 `q`{.Agda} 处实例化 `sndEx`{.Agda}，并提供 `defIn`{.Agda} 的公式体的满足关系 `hb`{.Agda}。
<!--ja-->
証人は、`Bv`{.Agda} に属する添字 `c`{.Agda} と、`ents`{.Agda} によって存在する表の項目 `q`{.Agda} である。続いて関数 `fillSnd`{.Agda} が、第二成分が `w`{.Agda} である順序対 `q`{.Agda} で `sndEx`{.Agda} を具体化し、`defIn`{.Agda} の本体の充足関係 `hb`{.Agda} を与える。
<!--/-->

```agda
      put (δ , (δ∈ , xD)) =
        ∣ c , ( δ∈ , ∣ q , ( ents c δ∈ , fillSnd i0 (q ∷ c ∷ x ∷ γ) c w refl intoBody hb i1 refl ) ∣♯ ) ∣♯
```

<!--en-->
The set `δ`{.Agda} is an ordinal, as a member of the ordinal `Bv`{.Agda}.
<!--zh-->
集合 `δ`{.Agda} 是序数，因为它是序数 `Bv`{.Agda} 的成员。
<!--ja-->
集合 `δ`{.Agda} は順序数である。順序数 `Bv`{.Agda} の要素だからである。
<!--/-->

```agda
        where
        oδ : IsOrd δ
        oδ = mem-ord {A = Bv} ob δ δ∈
```

<!--en-->
As before, the index and the entry are `δ`{.Agda} and the entry of the table at `δ`{.Agda}, as elements of `S`{.Agda}.
<!--zh-->
同前，索引和条目是 `δ`{.Agda} 以及表在 `δ`{.Agda} 处的条目，作为 `S`{.Agda} 的元素。
<!--ja-->
前と同様に、添字と項目は、`δ`{.Agda} と表の `δ`{.Agda} における項目であり、`S`{.Agda} の要素として扱う。
<!--/-->

```agda
        c : S
        c = down (lookup b γ) δ δ∈
        q : S
        q = down (lookup f γ) (pr δ (Lset δ)) (ents c δ∈)
```

<!--en-->
The component `w`{.Agda} is the stage `Lset δ`{.Agda} with its certificate (`LsetS`{.Agda}), and `s`{.Agda} collects the witness sets that the bound supplies for `δ`{.Agda}.
<!--zh-->
分量 `w`{.Agda} 是带证书的[层]{.term-ref #stage} `Lset δ`{.Agda} (`LsetS`{.Agda})，`s`{.Agda} 汇集界集为 `δ`{.Agda} 提供的见证集合。
<!--ja-->
成分 `w`{.Agda} は、証明書つきの段階 `Lset δ`{.Agda} (`LsetS`{.Agda}) であり、`s`{.Agda} は、界集合が `δ`{.Agda} のために供給する証人の集合を集める。
<!--/-->

```agda
        w : S
        w = LsetS δ oδ
        s = sup δ oδ δ∈
```

<!--en-->
To prove `hb`{.Agda} we apply the read lemma `defIn-in`{.Agda} at the canonical objects over `w`{.Agda}. The first arguments fix the positions and the environment, the tags `tg`{.Agda}, and the stage `w`{.Agda} with the equation `refl`{.Agda}.
<!--zh-->
为了证明 `hb`{.Agda}，我们在 `w`{.Agda} 上的典范对象处应用读引理 `defIn-in`{.Agda}。前面的参数固定位置与环境、标签 `tg`{.Agda}，以及[层]{.term-ref #stage} `w`{.Agda} 和等式 `refl`{.Agda}。
<!--ja-->
`hb`{.Agda} を証明するために、`w`{.Agda} の上の正準な対象で読み補題 `defIn-in`{.Agda} を適用する。最初の引数は、位置と環境、タグ `tg`{.Agda}、段階 `w`{.Agda} と等式 `refl`{.Agda} を固定する。
<!--/-->

```agda
        hb : ⟨ (w ∷ container q c w refl .fst ∷ q ∷ c ∷ x ∷ γ) ⊨ intoBody ⟩♯
        hb = DefInRead.defIn-in i0 (sh 5 z) (shN 5 N) (var i8 ∈̇ var i0)
               (w ∷ container q c w refl .fst ∷ q ∷ c ∷ x ∷ γ) tg w refl
```

<!--en-->
Then come the canonical satisfaction table, set of keys and tower over `w`{.Agda}, and the next stage `Lset (sucV δ)`{.Agda}, with their memberships in the bound taken from `s`{.Agda} and their equations by `refl`{.Agda}. The equation `Lset-suc`{.Agda} identifies the next stage with the definable power set, and the last argument is the membership of `x`{.Agda}, which `xD`{.Agda} provides.
<!--zh-->
然后是 `w`{.Agda} 上的典范满足关系表、键之集和环境塔，以及下一[层]{.term-ref #stage} `Lset (sucV δ)`{.Agda}，它们属于界集的成员关系取自 `s`{.Agda}，等式由 `refl`{.Agda} 给出。等式 `Lset-suc`{.Agda} 把下一[层]{.term-ref #stage}等同于可定义幂集，最后一个参数是 `x`{.Agda} 的成员关系，由 `xD`{.Agda} 提供。
<!--ja-->
続いて、`w`{.Agda} の上の正準な充足関係表、鍵の集合、塔と、次の段階 `Lset (sucV δ)`{.Agda} が来る。それらが界集合に属することは `s`{.Agda} から、等式は `refl`{.Agda} から得られる。等式 `Lset-suc`{.Agda} が次の段階を定義可能冪集合に等置し、最後の引数は `x`{.Agda} の帰属で、`xD`{.Agda} が与える。
<!--/-->

```agda
               (SatGraph.pairs w) (AllCodes w) (Tower.tower w) (LsetS (sucV δ) (suc-ord oδ))
               (s .fst) (s .snd .fst) (s .snd .snd .fst) (s .snd .snd .snd) refl refl refl (Lset-suc δ)
               (subst (λ u → x .fst ∈ᵗ u) (sym (Lset-suc δ)) xD)
```

<!--en-->
The conjunct `over`{.Agda} is the converse inclusion.
<!--zh-->
合取项 `over`{.Agda} 是反方向的包含。
<!--ja-->
連言項 `over`{.Agda} は、逆向きの包含である。
<!--/-->

```agda
    over : ⟨ γ ⊨ overAt v b f z N ⟩♯
```

<!--en-->
Given an index `c`{.Agda} below `Bv`{.Agda} and an entry `q`{.Agda}, the function `sndAll-in`{.Agda} reduces the claim to a component `w`{.Agda} of the pair `q`{.Agda}, a container `s`{.Agda} and the equation that `q`{.Agda} is the pair of `c`{.Agda} and `w`{.Agda}. The `let`{.Agda} block that follows prepares the data.
<!--zh-->
给定 `Bv`{.Agda} 之下的索引 `c`{.Agda} 和条目 `q`{.Agda}，函数 `sndAll-in`{.Agda} 把待证命题归结为有序对 `q`{.Agda} 的分量 `w`{.Agda}、容器 `s`{.Agda}，以及 `q`{.Agda} 是 `c`{.Agda} 与 `w`{.Agda} 的有序对这一等式。随后的 `let`{.Agda} 块准备所需的数据。
<!--ja-->
`Bv`{.Agda} より下の添字 `c`{.Agda} と項目 `q`{.Agda} が与えられると、関数 `sndAll-in`{.Agda} は主張を、順序対 `q`{.Agda} の成分 `w`{.Agda}、容器 `s`{.Agda}、`q`{.Agda} が `c`{.Agda} と `w`{.Agda} の順序対であるという等式に帰着させる。続く `let`{.Agda} ブロックがデータを準備する。
<!--/-->

```agda
    over c c∈ q q∈ = sndAll-in i0 i1 overBody (q ∷ c ∷ γ) (λ w s s∈ w∈ e →
```

<!--en-->
Since the table is correct, the component `w`{.Agda} is the stage `Lset c`{.Agda}, and `c`{.Agda} is an ordinal as a member of `Bv`{.Agda}.
<!--zh-->
由于表是正确的，分量 `w`{.Agda} 是[层]{.term-ref #stage} `Lset c`{.Agda}，而 `c`{.Agda} 作为 `Bv`{.Agda} 的成员是序数。
<!--ja-->
表は正しいので、成分 `w`{.Agda} は段階 `Lset c`{.Agda} であり、`c`{.Agda} は `Bv`{.Agda} の要素として順序数である。
<!--/-->

```agda
      let wq : w .fst ≡ Lset (c .fst)
          wq = vals c w c∈ (subst (λ u → u ∈ᵗ Fv) e q∈)
          oc : IsOrd (c .fst)
          oc = mem-ord {A = Bv} ob (c .fst) c∈
```

<!--en-->
The stage `Lset c`{.Agda} as an element of `S`{.Agda} is `W`{.Agda}, and `s'`{.Agda} collects the witness sets that the bound supplies for `c`{.Agda}.
<!--zh-->
作为 `S`{.Agda} 的元素的[层]{.term-ref #stage} `Lset c`{.Agda} 是 `W`{.Agda}，`s'`{.Agda} 汇集界集为 `c`{.Agda} 提供的见证集合。
<!--ja-->
`S`{.Agda} の要素としての段階 `Lset c`{.Agda} が `W`{.Agda} であり、`s'`{.Agda} は、界集合が `c`{.Agda} のために供給する証人の集合を集める。
<!--/-->

```agda
          W : S
          W = LsetS (c .fst) oc
          s' = sup (c .fst) oc c∈
```

<!--en-->
The goal is a `defIn`{.Agda} formula again, so we apply `defIn-in`{.Agda} at the canonical objects over `W`{.Agda}, starting with the positions, the environment, the tags and the equation `wq`{.Agda}.
<!--zh-->
目标又是一条 `defIn`{.Agda} 公式，所以我们在 `W`{.Agda} 上的典范对象处应用 `defIn-in`{.Agda}，先给出位置、环境、标签和等式 `wq`{.Agda}。
<!--ja-->
ゴールはまた `defIn`{.Agda} の論理式なので、`W`{.Agda} の上の正準な対象で `defIn-in`{.Agda} を適用する。まず位置、環境、タグ、等式 `wq`{.Agda} を与える。
<!--/-->

```agda
      in DefInRead.defIn-in i0 (sh 4 z) (shN 4 N) (∀̇∈ (var i0) (var i0 ∈̇ var (sh 9 v)))
           (w ∷ s ∷ q ∷ c ∷ γ) tg W wq
```

<!--en-->
The canonical table, set of keys, tower and next stage follow, with their memberships in the bound taken from `s'`{.Agda}, and `Lset-suc`{.Agda} identifies the next stage with the definable power set.
<!--zh-->
接着是典范表、键之集、环境塔和下一[层]{.term-ref #stage}，它们属于界集的成员关系取自 `s'`{.Agda}，`Lset-suc`{.Agda} 把下一[层]{.term-ref #stage}等同于可定义幂集。
<!--ja-->
続いて、正準な表、鍵の集合、塔、次の段階が来る。それらが界集合に属することは `s'`{.Agda} から得られ、`Lset-suc`{.Agda} が次の段階を定義可能冪集合に等置する。
<!--/-->

```agda
           (SatGraph.pairs W) (AllCodes W) (Tower.tower W) (LsetS (sucV (c .fst)) (suc-ord oc))
           (s' .fst) (s' .snd .fst) (s' .snd .snd .fst) (s' .snd .snd .snd) refl refl refl (Lset-suc (c .fst))
```

<!--en-->
The body asks that every element `y`{.Agda} of the definable power set of `Lset c`{.Agda} belong to the set at `v`{.Agda}. That set is `Lset Bv`{.Agda} by `vq`{.Agda}, and `Lset-in`{.Agda} gives the membership.
<!--zh-->
公式体要求 `Lset c`{.Agda} 的可定义幂集的每个元素 `y`{.Agda} 都属于 `v`{.Agda} 处的集合。由 `vq`{.Agda}，该集合是 `Lset Bv`{.Agda}，`Lset-in`{.Agda} 给出成员关系。
<!--ja-->
本体は、`Lset c`{.Agda} の定義可能冪集合のすべての要素 `y`{.Agda} が `v`{.Agda} にある集合に属することを求める。その集合は `vq`{.Agda} により `Lset Bv`{.Agda} であり、`Lset-in`{.Agda} が帰属を与える。
<!--/-->

```agda
           (λ y y∈d → subst (λ u → y .fst ∈ᵗ u) (sym vq)
             (Lset-in Bv (c .fst) (y .fst) c∈ (subst (λ u → y .fst ∈ᵗ u) (Lset-suc (c .fst)) y∈d))))
```

</div>
</details>

<!--en-->
### Approximations

The read lemmas for `approxAt`{.Agda} relate it to the correctness and completeness of the table below `Bv`{.Agda}. The lemma `approx-out`{.Agda} derives both from the satisfaction, by induction along membership. The lemma `approx-in`{.Agda} proves the satisfaction for the true hierarchy table (`IsHier`{.Agda}) when the bound supplies the witnesses.
<!--zh-->
### 逼近

`approxAt`{.Agda} 的读引理把它同表在 `Bv`{.Agda} 之下的正确性与完备性联系起来。引理 `approx-out`{.Agda} 沿成员关系归纳，由满足关系推出这两者。引理 `approx-in`{.Agda} 在界集提供见证时，为真正的层级表 (`IsHier`{.Agda}) 证明满足关系。
<!--ja-->
### 近似

`approxAt`{.Agda} の読み補題は、それを、表の `Bv`{.Agda} より下での正しさと完全性に結び付ける。補題 `approx-out`{.Agda} は、帰属に沿った帰納法によって、充足関係からその両方を導く。補題 `approx-in`{.Agda} は、界集合が証人を供給するとき、真の階層の表 (`IsHier`{.Agda}) について充足関係を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ApproxRead {m : ℕ} (f b z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We name the underlying sets at the three positions.
<!--zh-->
我们给三个位置处的底层集合命名。
<!--ja-->
三つの位置にある基礎となる集合に名前を付ける。
<!--/-->

```agda
  private
    Fv = (lookup f γ) .fst
    Bv = (lookup b γ) .fst
    Zv = (lookup z γ) .fst
```

<!--en-->
The formula `stepBody`{.Agda} is the step condition that `approxAt`{.Agda} places under `bothAll`{.Agda}, read in a context with four more variables.
<!--zh-->
公式 `stepBody`{.Agda} 是 `approxAt`{.Agda} 放在 `bothAll`{.Agda} 之下的一步条件，在多四个变元的语境中读取。
<!--ja-->
論理式 `stepBody`{.Agda} は、`approxAt`{.Agda} が `bothAll`{.Agda} の下に置く一歩の条件であり、四つ多い変数をもつ文脈で読まれる。
<!--/-->

```agda
    stepBody : Formula S (4 + m)
    stepBody = stepAt i0 i1 (sh 4 f) (sh 4 z) (shN 4 N)
```

<!--en-->
**Lemma** (`approx-out`{.Agda}) If `approxAt f b z N`{.Agda} is satisfied at `γ`{.Agda} and `Bv`{.Agda} is an ordinal, then the table at `f`{.Agda} is correct below `Bv`{.Agda} and has an entry at each index below `Bv`{.Agda}.
<!--zh-->
**引理** (`approx-out`{.Agda}) 若 `approxAt f b z N`{.Agda} 在 `γ`{.Agda} 处被满足，且 `Bv`{.Agda} 是序数，则 `f`{.Agda} 处的表在 `Bv`{.Agda} 之下正确，并且在 `Bv`{.Agda} 之下每个索引处都有条目。
<!--ja-->
**補題** (`approx-out`{.Agda}) `approxAt f b z N`{.Agda} が `γ`{.Agda} で充足され、`Bv`{.Agda} が順序数なら、`f`{.Agda} にある表は `Bv`{.Agda} より下で正しく、`Bv`{.Agda} より下の各添字に項目をもつ。
<!--/-->

```agda
  approx-out : ⟨ γ ⊨ approxAt f b z N ⟩♯ → IsOrd Bv → Values (lookup f γ) Bv × Entries (lookup f γ) Bv
```

<!--en-->
**Proof** The satisfaction is a pair of the domain condition `hd`{.Agda} and the step condition `hs`{.Agda}. We prove correctness `vals`{.Agda} and completeness `ents`{.Agda}, by induction along membership on the index.
<!--zh-->
**证明** 满足关系是定义域条件 `hd`{.Agda} 与一步条件 `hs`{.Agda} 的有序对。我们对索引沿成员关系归纳，证明正确性 `vals`{.Agda} 与完备性 `ents`{.Agda}。
<!--ja-->
**証明** 充足関係は、定義域の条件 `hd`{.Agda} と一歩の条件 `hs`{.Agda} の対である。添字についての帰属に沿った帰納法によって、正しさ `vals`{.Agda} と完全性 `ents`{.Agda} を証明する。
<!--/-->

```agda
  approx-out (hd , hs) ob = vals , ents
    where
```

<!--en-->
The induction predicate `P c`{.Agda} says that if `c`{.Agda} lies below `Bv`{.Agda}, then every entry for `c`{.Agda} in the table records the stage `Lset c`{.Agda}. It is a proposition, because equality of sets of the hierarchy is (`trunc`{.Agda}).
<!--zh-->
归纳谓词 `P c`{.Agda} 说，若 `c`{.Agda} 在 `Bv`{.Agda} 之下，则表中 `c`{.Agda} 的每个条目所记录的都是[层]{.term-ref #stage} `Lset c`{.Agda}。它是命题，因为层级中集合的相等是命题 (`trunc`{.Agda})。
<!--ja-->
帰納法の述語 `P c`{.Agda} は、`c`{.Agda} が `Bv`{.Agda} より下にあれば、表の中の `c`{.Agda} のすべての項目が段階 `Lset c`{.Agda} を記録していることを述べる。階層の集合の等しさは命題なので (`trunc`{.Agda})、これは命題である。
<!--/-->

```agda
    P : V♯ → hProp (ℓ-suc ℓ)
    P c = (c ∈ᵗ Bv → (w : S) → pr c (w .fst) ∈ᵗ Fv → w .fst ≡ Lset c)
        , isPropΠ λ _ → isPropΠ λ w → isPropΠ λ _ → trunc (w .fst) (Lset c)
```

<!--en-->
It is null, since equality of sets of the hierarchy is separated: a test proposition can be pushed through the equation (`sep`{.Agda}). This is the condition under which induction along membership applies.
<!--zh-->
它是零化命题，因为层级中集合的相等是分离的：检验命题可以穿过这个等式 (`sep`{.Agda})。这正是沿成员关系归纳适用的条件。
<!--ja-->
これは零化命題である。階層の集合の等しさが分離的であり、検査の命題を等式の中に通せるからである (`sep`{.Agda})。これが、帰属に沿った帰納法が適用できる条件である。
<!--/-->

```agda
    nP : (c : V♯) → isNull ℓ (P c)
    nP c Q d g c∈ w rec = sep Q d (w .fst) (Lset c) (λ p → g p c∈ w rec)
```

<!--en-->
The domain condition gives an entry at each index. The function `entryOf`{.Agda} extracts, merely, a set `w`{.Agda} such that the pair of the index and `w`{.Agda} belongs to the table.
<!--zh-->
定义域条件在每个索引处给出一个条目。函数 `entryOf`{.Agda} 仅仅提取出一个集合 `w`{.Agda}，使索引与 `w`{.Agda} 的有序对属于这张表。
<!--ja-->
定義域の条件は、各添字に項目を与える。関数 `entryOf`{.Agda} は、添字と `w`{.Agda} の対が表に属するような集合 `w`{.Agda} を、単に取り出す。
<!--/-->

```agda
    entryOf : (c : S) → c .fst ∈ᵗ Bv → ∥ Σ[ w ∶ S ] pr (c .fst) (w .fst) ∈ᵗ Fv ∥♯[ ℓ ]
    entryOf c c∈ = bind♯ (hd c c∈)
      (λ { (q , (q∈ , h)) → map♯ (λ { (w , s , (e , _)) → w , subst (λ u → u ∈ᵗ Fv) e q∈ })
                              (sndEx-out i0 i1 ⊤̇ (q ∷ c ∷ γ) h) })
```

<!--en-->
Let `c`{.Agda} lie below `Bv`{.Agda}, and let `rec`{.Agda} say that the table pairs `c`{.Agda} with `w`{.Agda}. The step condition `hs`{.Agda} at the entry `q`{.Agda} gives `stepAt`{.Agda} for the value `w`{.Agda} at the index `c`{.Agda}, where `useBoth`{.Agda} instantiates `bothAll`{.Agda} at the pair. The read lemma `step-out`{.Agda} then shows that `w`{.Agda} is the stage `Lset c`{.Agda}, provided the table is correct and complete below `c`{.Agda}, which the induction hypothesis supplies.
<!--zh-->
设 `c`{.Agda} 在 `Bv`{.Agda} 之下，`rec`{.Agda} 说表把 `c`{.Agda} 同 `w`{.Agda} 配成对。一步条件 `hs`{.Agda} 在条目 `q`{.Agda} 处，给出值 `w`{.Agda} 在索引 `c`{.Agda} 处的 `stepAt`{.Agda}，其中 `useBoth`{.Agda} 在该有序对处实例化 `bothAll`{.Agda}。读引理 `step-out`{.Agda} 于是证明 `w`{.Agda} 是[层]{.term-ref #stage} `Lset c`{.Agda}，前提是表在 `c`{.Agda} 之下正确且完备，这由归纳假设提供。
<!--ja-->
`c`{.Agda} を `Bv`{.Agda} より下とし、`rec`{.Agda} は表が `c`{.Agda} を `w`{.Agda} と対にすることを述べるとする。一歩の条件 `hs`{.Agda} を項目 `q`{.Agda} に適用すると、添字 `c`{.Agda} における値 `w`{.Agda} についての `stepAt`{.Agda} が得られる。ここで `useBoth`{.Agda} が対で `bothAll`{.Agda} を具体化する。読み補題 `step-out`{.Agda} は、表が `c`{.Agda} より下で正しく完全であれば、`w`{.Agda} が段階 `Lset c`{.Agda} であることを示す。その前提を帰納法の仮定が供給する。
<!--/-->

```agda
    step : (c : V♯) → ((y : V♯) → y ∈ᵗ c → ⟨ P y ⟩) → ⟨ P c ⟩
    step c IH c∈ w rec =
      StepRead.step-out i0 i1 (sh 4 f) (sh 4 z) (shN 4 N) env tg
        (useBoth i0 (q ∷ γ) cS w refl stepBody (hs q rec)) vals' ents'
      where
```

<!--en-->
The index and the entry are `c`{.Agda} and the entry of the table, as elements of `S`{.Agda}.
<!--zh-->
索引和条目是 `c`{.Agda} 与表的条目，作为 `S`{.Agda} 的元素。
<!--ja-->
添字と項目は、`c`{.Agda} と表の項目であり、`S`{.Agda} の要素として扱う。
<!--/-->

```agda
      cS : S
      cS = down (lookup b γ) c c∈
      q : S
      q = down (lookup f γ) (pr c (w .fst)) rec
```

<!--en-->
The environment of the step lists the value, the index, the container of the pair and the entry in front of `γ`{.Agda}.
<!--zh-->
这一步的环境把值、索引、有序对的容器和条目依次列在 `γ`{.Agda} 之前。
<!--ja-->
このステップの環境は、値、添字、順序対の容器、項目を `γ`{.Agda} の前に並べる。
<!--/-->

```agda
      env : Vec S (4 + m)
      env = w ∷ cS ∷ container q cS w refl .fst ∷ q ∷ γ
```

<!--en-->
Every member of `c`{.Agda} lies below `Bv`{.Agda}, since the ordinal `Bv`{.Agda} is transitive.
<!--zh-->
`c`{.Agda} 的每个成员都在 `Bv`{.Agda} 之下，因为序数 `Bv`{.Agda} 是传递的。
<!--ja-->
`c`{.Agda} のすべての要素は `Bv`{.Agda} より下にある。順序数 `Bv`{.Agda} が推移的だからである。
<!--/-->

```agda
      in' : (y : S) → y .fst ∈ᵗ c → y .fst ∈ᵗ Bv
      in' y y∈ = ob .fst {x = c} {y = y .fst} y∈ c∈
```

<!--en-->
Correctness below `c`{.Agda} is the induction hypothesis itself.
<!--zh-->
`c`{.Agda} 之下的正确性就是归纳假设本身。
<!--ja-->
`c`{.Agda} より下での正しさは、帰納法の仮定そのものである。
<!--/-->

```agda
      vals' : Values (lookup f γ) c
      vals' y w' y∈ rec' = IH (y .fst) y∈ (in' y y∈) w' rec'
```

<!--en-->
Completeness below `c`{.Agda} combines `entryOf`{.Agda}, which gives some entry at a member of `c`{.Agda}, with the induction hypothesis, which says that the entry records the stage at that member.
<!--zh-->
`c`{.Agda} 之下的完备性结合 `entryOf`{.Agda} 和归纳假设：前者在 `c`{.Agda} 的成员处给出某个条目，后者说这个条目记录的是该成员处的[层]{.term-ref #stage}。
<!--ja-->
`c`{.Agda} より下での完全性は、`c`{.Agda} の要素である添字で何らかの項目を与える `entryOf`{.Agda} と、その項目がその要素の段階を記録しているという帰納法の仮定を組み合わせる。
<!--/-->

```agda
      ents' : Entries (lookup f γ) c
      ents' y y∈ = recΩ (pr (y .fst) (Lset (y .fst)) ∈ Fv)
        (λ { (w' , rec') → subst (λ u → pr (y .fst) u ∈ᵗ Fv) (IH (y .fst) y∈ (in' y y∈) w' rec') rec' })
        (entryOf y (in' y y∈))
```

<!--en-->
Induction along membership (`∈-induction`{.Agda}) on the predicate `P`{.Agda} gives correctness below `Bv`{.Agda}.
<!--zh-->
对谓词 `P`{.Agda} 沿成员关系归纳 (`∈-induction`{.Agda})，得到 `Bv`{.Agda} 之下的正确性。
<!--ja-->
述語 `P`{.Agda} についての帰属に沿った帰納法 (`∈-induction`{.Agda}) が、`Bv`{.Agda} より下での正しさを与える。
<!--/-->

```agda
    vals : Values (lookup f γ) Bv
    vals c w c∈ rec = ∈-induction P nP step (c .fst) c∈ w rec
```

<!--en-->
Completeness below `Bv`{.Agda} follows: an entry exists at each index by `entryOf`{.Agda}, and by correctness its value is the stage.
<!--zh-->
`Bv`{.Agda} 之下的完备性随之而来：每个索引处由 `entryOf`{.Agda} 有一个条目，由正确性，它的值是[层]{.term-ref #stage}。
<!--ja-->
`Bv`{.Agda} より下での完全性が従う。各添字に `entryOf`{.Agda} により項目があり、正しさにより、その値は段階である。
<!--/-->

```agda
    ents : Entries (lookup f γ) Bv
    ents c c∈ = recΩ (pr (c .fst) (Lset (c .fst)) ∈ Fv)
      (λ { (w , rec) → subst (λ u → pr (c .fst) u ∈ᵗ Fv) (vals c w c∈ rec) rec })
      (entryOf c c∈)
```

<!--en-->
**Lemma** (`approx-in`{.Agda}) Conversely, if the table at `f`{.Agda} is the hierarchy table up to `Bv`{.Agda} (`IsHier`{.Agda}) and the bound supplies the witnesses of every stage below `Bv`{.Agda}, then `approxAt f b z N`{.Agda} is satisfied.
<!--zh-->
**引理** (`approx-in`{.Agda}) 反过来，若 `f`{.Agda} 处的表是直到 `Bv`{.Agda} 的层级表 (`IsHier`{.Agda})，且界集提供 `Bv`{.Agda} 之下每个[层]{.term-ref #stage}的见证，则 `approxAt f b z N`{.Agda} 被满足。
<!--ja-->
**補題** (`approx-in`{.Agda}) 逆に、`f`{.Agda} にある表が `Bv`{.Agda} までの階層の表 (`IsHier`{.Agda}) であり、界集合が `Bv`{.Agda} より下のすべての段階の証人を供給するなら、`approxAt f b z N`{.Agda} は充足される。
<!--/-->

```agda
  approx-in : (ob : IsOrd Bv) → IsHier Bv (lookup f γ)
            → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Bv → Supply Zv c oc)
            → ⟨ γ ⊨ approxAt f b z N ⟩♯
```

<!--en-->
**Proof** The two conjuncts are the domain condition `dom`{.Agda} and the step condition `steps`{.Agda}.
<!--zh-->
**证明** 两个合取项是定义域条件 `dom`{.Agda} 与一步条件 `steps`{.Agda}。
<!--ja-->
**証明** 二つの連言項は、定義域の条件 `dom`{.Agda} と一歩の条件 `steps`{.Agda} である。
<!--/-->

```agda
  approx-in ob sp sup = dom , steps
    where
```

<!--en-->
The hierarchy chapter provides two readers for the hierarchy table. The function `hout`{.Agda} extracts from an entry its index, which lies below `Bv`{.Agda}, and its value, which is the stage at that index. The function `hin`{.Agda} gives, for each index below `Bv`{.Agda}, the entry that pairs it with its stage.
<!--zh-->
层级那一章为层级表提供两个读取函数。函数 `hout`{.Agda} 从条目中提取其索引 (在 `Bv`{.Agda} 之下) 和它的值 (即该索引处的[层]{.term-ref #stage})。函数 `hin`{.Agda} 对 `Bv`{.Agda} 之下的每个索引给出把它同它的[层]{.term-ref #stage}配成对的条目。
<!--ja-->
階層の章は、階層の表に対して二つの読み取り関数を与える。関数 `hout`{.Agda} は、項目からその添字 (`Bv`{.Agda} より下にある) とその値 (その添字における段階) を取り出す。関数 `hin`{.Agda} は、`Bv`{.Agda} より下の各添字に対し、それをその段階と対にする項目を与える。
<!--/-->

```agda
    hout : (c w : S) → pr (c .fst) (w .fst) ∈ᵗ Fv → c .fst ∈ᵗ Bv × (w .fst ≡ Lset (c .fst))
    hout = hier-out Bv ob (lookup f γ) sp
    hin : (c : S) → c .fst ∈ᵗ Bv → pr (c .fst) (Lset (c .fst)) ∈ᵗ Fv
    hin = hier-in Bv ob (lookup f γ) sp
```

<!--en-->
The domain condition at an index `c`{.Agda} below `Bv`{.Agda} is the entry `q`{.Agda} that `hin`{.Agda} provides. The function `fillSnd`{.Agda} supplies the `sndEx`{.Agda}, with the stage as second component.
<!--zh-->
`Bv`{.Agda} 之下的索引 `c`{.Agda} 处的定义域条件，就是 `hin`{.Agda} 提供的条目 `q`{.Agda}。函数 `fillSnd`{.Agda} 提供 `sndEx`{.Agda}，第二分量是该[层]{.term-ref #stage}。
<!--ja-->
`Bv`{.Agda} より下の添字 `c`{.Agda} での定義域の条件は、`hin`{.Agda} が与える項目 `q`{.Agda} である。関数 `fillSnd`{.Agda} が `sndEx`{.Agda} を与え、第二成分はその段階である。
<!--/-->

```agda
    dom : ⟨ γ ⊨ ∀̇∈ (var b) (∃̇∈ (var (sh 1 f)) (sndEx i0 i1 ⊤̇)) ⟩♯
    dom c c∈ = ∣ q , ( hin c c∈ , fillSnd i0 (q ∷ c ∷ γ) c w refl ⊤̇ (λ z → z) i1 refl ) ∣♯
```

<!--en-->
The second component `w`{.Agda} is the stage `Lset c`{.Agda} as an element of `S`{.Agda}, and `q`{.Agda} is the entry as an element of `S`{.Agda}.
<!--zh-->
第二分量 `w`{.Agda} 是作为 `S`{.Agda} 的元素的[层]{.term-ref #stage} `Lset c`{.Agda}，`q`{.Agda} 是作为 `S`{.Agda} 的元素的条目。
<!--ja-->
第二成分 `w`{.Agda} は `S`{.Agda} の要素としての段階 `Lset c`{.Agda} であり、`q`{.Agda} は `S`{.Agda} の要素としての項目である。
<!--/-->

```agda
      where
      w : S
      w = LsetS (c .fst) (mem-ord {A = Bv} ob (c .fst) c∈)
      q : S
      q = down (lookup f γ) (pr (c .fst) (Lset (c .fst))) (hin c c∈)
```

<!--en-->
For the step condition, take an entry `q`{.Agda}. The function `bothAll-in`{.Agda} reduces the claim to the components `c`{.Agda} and `w`{.Agda} of the pair `q`{.Agda} and the container `s`{.Agda}, with the equation `e`{.Agda} that `q`{.Agda} is their pair.
<!--zh-->
对一步条件，取一个条目 `q`{.Agda}。函数 `bothAll-in`{.Agda} 把待证命题归结为有序对 `q`{.Agda} 的分量 `c`{.Agda} 与 `w`{.Agda}、容器 `s`{.Agda}，以及说 `q`{.Agda} 是它们的有序对的等式 `e`{.Agda}。
<!--ja-->
一歩の条件では、項目 `q`{.Agda} をとる。関数 `bothAll-in`{.Agda} は主張を、順序対 `q`{.Agda} の成分 `c`{.Agda} と `w`{.Agda}、容器 `s`{.Agda}、`q`{.Agda} がそれらの対であるという等式 `e`{.Agda} に帰着させる。
<!--/-->

```agda
    steps : ⟨ γ ⊨ ∀̇∈ (var f) (bothAll i0 stepBody) ⟩♯
    steps q q∈ = bothAll-in i0 stepBody (q ∷ γ) (λ c w s s∈ c∈s w∈s e →
```

<!--en-->
The equation `e`{.Agda} shows that the pair of `c`{.Agda} and `w`{.Agda} belongs to the table.
<!--zh-->
等式 `e`{.Agda} 说明 `c`{.Agda} 与 `w`{.Agda} 的有序对属于这张表。
<!--ja-->
等式 `e`{.Agda} は、`c`{.Agda} と `w`{.Agda} の対が表に属することを示す。
<!--/-->

```agda
      let rec : pr (c .fst) (w .fst) ∈ᵗ Fv
          rec = subst (λ u → u ∈ᵗ Fv) e q∈
```

<!--en-->
By `hout`{.Agda}, the index `c`{.Agda} lies below `Bv`{.Agda}, so it is an ordinal as a member of the ordinal `Bv`{.Agda}.
<!--zh-->
由 `hout`{.Agda}，索引 `c`{.Agda} 在 `Bv`{.Agda} 之下，所以它作为序数 `Bv`{.Agda} 的成员是序数。
<!--ja-->
`hout`{.Agda} により、添字 `c`{.Agda} は `Bv`{.Agda} より下にあるので、順序数 `Bv`{.Agda} の要素として順序数である。
<!--/-->

```agda
          c∈ : c .fst ∈ᵗ Bv
          c∈ = hout c w rec .fst
          oc : IsOrd (c .fst)
          oc = mem-ord {A = Bv} ob (c .fst) c∈
```

<!--en-->
The step condition at `c`{.Agda} is the read lemma `step-in`{.Agda} at the ordinal `c`{.Agda}, with the equation `w ≡ Lset c`{.Agda} that `hout`{.Agda} provides and correctness below `c`{.Agda}.
<!--zh-->
`c`{.Agda} 处的一步条件就是读引理 `step-in`{.Agda} 在序数 `c`{.Agda} 处的实例，所用的是 `hout`{.Agda} 提供的等式 `w ≡ Lset c`{.Agda} 和 `c`{.Agda} 之下的正确性。
<!--ja-->
`c`{.Agda} での一歩の条件は、順序数 `c`{.Agda} における読み補題 `step-in`{.Agda} であり、`hout`{.Agda} が与える等式 `w ≡ Lset c`{.Agda} と `c`{.Agda} より下での正しさを用いる。
<!--/-->

```agda
      in StepRead.step-in i0 i1 (sh 4 f) (sh 4 z) (shN 4 N) (w ∷ c ∷ s ∷ q ∷ γ) tg oc (hout c w rec .snd)
           (λ d w' d∈ rec' → hout d w' rec' .snd)
```

<!--en-->
The remaining hypotheses are completeness below `c`{.Agda}, from `hin`{.Agda}, and the supply of witnesses below `c`{.Agda}, which is inherited from `Bv`{.Agda} because `c`{.Agda} lies in `Bv`{.Agda} and `Bv`{.Agda} is transitive.
<!--zh-->
其余假设是 `c`{.Agda} 之下的完备性，由 `hin`{.Agda} 给出，以及 `c`{.Agda} 之下的见证供给，它继承自 `Bv`{.Agda}，因为 `c`{.Agda} 属于 `Bv`{.Agda} 且 `Bv`{.Agda} 是传递的。
<!--ja-->
残りの仮定は、`c`{.Agda} より下での完全性 (`hin`{.Agda} から) と、`c`{.Agda} より下での証人の供給である。証人の供給は、`c`{.Agda} が `Bv`{.Agda} に属し `Bv`{.Agda} が推移的なので、`Bv`{.Agda} から受け継がれる。
<!--/-->

```agda
           (λ d d∈ → hin d (ob .fst {x = c .fst} {y = d .fst} d∈ c∈))
           (λ d od d∈ → sup d od (ob .fst {x = c .fst} {y = d} d∈ c∈)))
```

</div>
</details>

<!--en-->
### The hierarchy formula

The read lemmas for `hierAt`{.Agda} combine those for `approxAt`{.Agda} and `stepAt`{.Agda}. The lemma `hier-sound`{.Agda} derives from the satisfaction that the set at `a`{.Agda} is the stage at `p`{.Agda}, and `hier-complete`{.Agda} proves the satisfaction for the true hierarchy table.
<!--zh-->
### 层级公式

`hierAt`{.Agda} 的读引理把 `approxAt`{.Agda} 与 `stepAt`{.Agda} 的读引理结合起来。引理 `hier-sound`{.Agda} 由满足关系推出 `a`{.Agda} 处的集合是 `p`{.Agda} 处的[层]{.term-ref #stage}，`hier-complete`{.Agda} 则为真正的层级表证明满足关系。
<!--ja-->
### 階層の論理式

`hierAt`{.Agda} の読み補題は、`approxAt`{.Agda} と `stepAt`{.Agda} の読み補題を組み合わせる。補題 `hier-sound`{.Agda} は充足関係から、`a`{.Agda} にある集合が `p`{.Agda} における段階であることを導き、`hier-complete`{.Agda} は真の階層の表について充足関係を証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module HierRead {m : ℕ} (a p f z : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We name the underlying sets at the three positions.
<!--zh-->
我们给三个位置处的底层集合命名。
<!--ja-->
三つの位置にある基礎となる集合に名前を付ける。
<!--/-->

```agda
  private
    Av = (lookup a γ) .fst
    Pv = (lookup p γ) .fst
    Zv = (lookup z γ) .fst
```

<!--en-->
**Lemma** (`hier-sound`{.Agda}) If `hierAt a p f z N`{.Agda} is satisfied at `γ`{.Agda} and `Pv`{.Agda} is an ordinal, then the set at `a`{.Agda} is the stage `Lset Pv`{.Agda}.
<!--zh-->
**引理** (`hier-sound`{.Agda}) 若 `hierAt a p f z N`{.Agda} 在 `γ`{.Agda} 处被满足，且 `Pv`{.Agda} 是序数，则 `a`{.Agda} 处的集合是[层]{.term-ref #stage} `Lset Pv`{.Agda}。
<!--ja-->
**補題** (`hier-sound`{.Agda}) `hierAt a p f z N`{.Agda} が `γ`{.Agda} で充足され、`Pv`{.Agda} が順序数なら、`a`{.Agda} にある集合は段階 `Lset Pv`{.Agda} である。
<!--/-->

```agda
  hier-sound : ⟨ γ ⊨ hierAt a p f z N ⟩♯ → IsOrd Pv → Av ≡ Lset Pv
```

<!--en-->
**Proof** The approximation conjunct gives correctness and completeness of the table below `Pv`{.Agda} (`approx-out`{.Agda}), and then the step conjunct gives the equation (`step-out`{.Agda}).
<!--zh-->
**证明** 逼近合取项给出表在 `Pv`{.Agda} 之下的正确性与完备性 (`approx-out`{.Agda})，然后一步合取项给出等式 (`step-out`{.Agda})。
<!--ja-->
**証明** 近似の連言項が、表の `Pv`{.Agda} より下での正しさと完全性を与え (`approx-out`{.Agda})、次に一歩の連言項が等式を与える (`step-out`{.Agda})。
<!--/-->

```agda
  hier-sound (ha , hs) op = StepRead.step-out a p f z N γ tg hs (ve .fst) (ve .snd)
    where
    ve = ApproxRead.approx-out f p z N γ tg ha op
```

<!--en-->
**Lemma** (`hier-complete`{.Agda}) Conversely, let `Pv`{.Agda} be an ordinal, let the set at `a`{.Agda} be the stage `Lset Pv`{.Agda}, let the table at `f`{.Agda} be the hierarchy table up to `Pv`{.Agda}, and let the bound supply the witnesses of every stage below `Pv`{.Agda}. Then `hierAt a p f z N`{.Agda} is satisfied.
<!--zh-->
**引理** (`hier-complete`{.Agda}) 反过来，设 `Pv`{.Agda} 是序数，`a`{.Agda} 处的集合是[层]{.term-ref #stage} `Lset Pv`{.Agda}，`f`{.Agda} 处的表是直到 `Pv`{.Agda} 的层级表，且界集提供 `Pv`{.Agda} 之下每个[层]{.term-ref #stage}的见证。则 `hierAt a p f z N`{.Agda} 被满足。
<!--ja-->
**補題** (`hier-complete`{.Agda}) 逆に、`Pv`{.Agda} を順序数とし、`a`{.Agda} にある集合が段階 `Lset Pv`{.Agda} であり、`f`{.Agda} にある表が `Pv`{.Agda} までの階層の表であり、界集合が `Pv`{.Agda} より下のすべての段階の証人を供給するとする。このとき `hierAt a p f z N`{.Agda} は充足される。
<!--/-->

```agda
  hier-complete : (op : IsOrd Pv) → Av ≡ Lset Pv → IsHier Pv (lookup f γ)
                → ((c : V♯) (oc : IsOrd c) → c ∈ᵗ Pv → Supply Zv c oc)
                → ⟨ γ ⊨ hierAt a p f z N ⟩♯
```

<!--en-->
**Proof** The first component is the approximation, by `approx-in`{.Agda}.
<!--zh-->
**证明** 第一个分量是逼近，由 `approx-in`{.Agda} 给出。
<!--ja-->
**証明** 第一成分は近似であり、`approx-in`{.Agda} から得られる。
<!--/-->

```agda
  hier-complete op aq sp sup =
      ApproxRead.approx-in f p z N γ tg op sp sup
```

<!--en-->
The second component is the step, by `step-in`{.Agda}. Its hypotheses are the equation `aq`{.Agda}, correctness of the table from `hier-out`{.Agda}, completeness from `hier-in`{.Agda}, and the supply `sup`{.Agda}.
<!--zh-->
第二个分量是一步，由 `step-in`{.Agda} 给出。它的假设是等式 `aq`{.Agda}、由 `hier-out`{.Agda} 得到的表的正确性、由 `hier-in`{.Agda} 得到的完备性，以及供给 `sup`{.Agda}。
<!--ja-->
第二成分は一歩であり、`step-in`{.Agda} から得られる。その仮定は、等式 `aq`{.Agda}、`hier-out`{.Agda} から得られる表の正しさ、`hier-in`{.Agda} から得られる完全性、供給 `sup`{.Agda} である。
<!--/-->

```agda
    , StepRead.step-in a p f z N γ tg op aq
        (λ c w c∈ rec → hier-out Pv op (lookup f γ) sp c w rec .snd)
        (hier-in Pv op (lookup f γ) sp) sup
```

</div>
</details>

<!--en-->
## The bounded formula

The formula `inner`{.Agda} puts the pieces together: the numerals are pinned, and the hierarchy formula holds of a candidate stage `a`{.Agda}, an ordinal `p`{.Agda}, a table `F`{.Agda} and a bound `z`{.Agda}. It lives in a context of fourteen variables. Positions 0 to 9 hold the ten numerals, position 10 the table, and positions 11, 12 and 13 hold `a`{.Agda}, `p`{.Agda} and `z`{.Agda}. The module `Inner`{.Agda} then closes the numerals and the table by bounded existential quantifiers over `z`{.Agda}, which leaves exactly the three variables `a`{.Agda}, `p`{.Agda} and `z`{.Agda} free. Closing them by bounded quantifiers is the step that makes the formula bounded.
<!--zh-->
## 有界公式

公式 `inner`{.Agda} 把各部件放在一起：数码被固定，层级公式对候选[层]{.term-ref #stage} `a`{.Agda}、序数 `p`{.Agda}、表 `F`{.Agda} 与界集 `z`{.Agda} 成立。它所在的语境有十四个变元。位置 0 到 9 保存十个数码，位置 10 保存表，位置 11、12、13 保存 `a`{.Agda}、`p`{.Agda}、`z`{.Agda}。然后模块 `Inner`{.Agda} 用对 `z`{.Agda} 的有界存在量词把数码和表封闭起来，恰好留下 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 三个自由变元。用有界量词封闭它们，正是使公式有界的一步。
<!--ja-->
## 有界論理式

論理式 `inner`{.Agda} は部品を組み合わせる。数項は固定され、階層の論理式が、候補の段階 `a`{.Agda}、順序数 `p`{.Agda}、表 `F`{.Agda}、界集合 `z`{.Agda} について成り立つ。これは十四個の変数をもつ文脈にある。位置 0 から 9 に十個の数項、位置 10 に表、位置 11、12、13 に `a`{.Agda}、`p`{.Agda}、`z`{.Agda} が入る。続いてモジュール `Inner`{.Agda} が、数項と表を `z`{.Agda} についての有界存在量化子で閉じ、自由変数をちょうど `a`{.Agda}、`p`{.Agda}、`z`{.Agda} の三つにする。有界量化子で閉じることが、論理式を有界にする手順である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Inner where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The function `N14`{.Agda} includes the ten numeral positions into the fourteen positions by weakening four times, which keeps positions 0 to 9.
<!--zh-->
函数 `N14`{.Agda} 通过四次弱化，把十个数码位置包含进十四个位置，位置 0 到 9 保持不变。
<!--ja-->
関数 `N14`{.Agda} は、四回の弱化によって十個の数項の位置を十四個の位置の中に含め、位置 0 から 9 を保つ。
<!--/-->

```agda
  N14 : Fin 10 → Fin 14
  N14 k = weakenFin (weakenFin (weakenFin (weakenFin k)))
```

<!--en-->
The remaining four positions are named by shifting the first position of a smaller context: `ff`{.Agda} is position 10, the table, and `aa`{.Agda}, `pp`{.Agda}, `zz`{.Agda} are positions 11 to 13.
<!--zh-->
其余四个位置通过移动较小语境的第一个位置来命名：`ff`{.Agda} 是位置 10，即表，`aa`{.Agda}、`pp`{.Agda}、`zz`{.Agda} 是位置 11 到 13。
<!--ja-->
残りの四つの位置は、より小さい文脈の最初の位置をずらして名付ける。`ff`{.Agda} は位置 10 で表、`aa`{.Agda}、`pp`{.Agda}、`zz`{.Agda} は位置 11 から 13 である。
<!--/-->

```agda
  ff aa pp zz : Fin 14
  ff = sh 10 (i0 {3})
  aa = sh 11 (i0 {2})
  pp = sh 12 (i0 {1})
  zz = sh 13 (i0 {0})
```

<!--en-->
The formula `inner`{.Agda} conjoins the pinning of the numerals with the hierarchy formula for `a`{.Agda}, `p`{.Agda}, the table and the bound. Its definition is opaque, so that proofs outside the lemmas below treat it as a black box.
<!--zh-->
公式 `inner`{.Agda} 把数码的固定与关于 `a`{.Agda}、`p`{.Agda}、表和界集的层级公式合取起来。它的定义是不透明的，所以下面这些引理之外的证明把它当作黑箱。
<!--ja-->
論理式 `inner`{.Agda} は、数項の固定と、`a`{.Agda}、`p`{.Agda}、表、界集合についての階層の論理式を連言にする。その定義は不透明であり、以下の補題の外の証明はこれをブラックボックスとして扱う。
<!--/-->

```agda
  opaque
    inner : Formula S 14
    inner = pins N14 ∧̇ hierAt aa pp ff zz N14
```

<!--en-->
The formula is bounded. Once `inner`{.Agda}, `satAt`{.Agda}, `defAt`{.Agda}, `towerAt`{.Agda} and `tableAt`{.Agda} are unfolded, the decision procedure `checkΔ₀`{.Agda} verifies this by computation.
<!--zh-->
这条公式是有界的。展开 `inner`{.Agda}、`satAt`{.Agda}、`defAt`{.Agda}、`towerAt`{.Agda} 与 `tableAt`{.Agda} 之后，判定过程 `checkΔ₀`{.Agda} 通过计算验证这一点。
<!--ja-->
この論理式は有界である。`inner`{.Agda}、`satAt`{.Agda}、`defAt`{.Agda}、`towerAt`{.Agda}、`tableAt`{.Agda} を展開すると、判定手続き `checkΔ₀`{.Agda} が計算によってこれを検証する。
<!--/-->

```agda
  opaque
    unfolding inner satAt defAt towerAt tableAt
    Δ₀-inner : Δ₀ inner
    Δ₀-inner = checkΔ₀ inner tt
```

<!--en-->
Outside this proof, the conjunction is taken apart and put together only through two lemmas that unfold `inner`{.Agda}. The lemma `inner-out`{.Agda} extracts the pinning of the numerals and the hierarchy formula from the satisfaction of `inner`{.Agda}.
<!--zh-->
在这个证明之外，合取只通过两条展开 `inner`{.Agda} 的引理拆开与合成。引理 `inner-out`{.Agda} 从 `inner`{.Agda} 的满足关系中提取数码的固定和层级公式。
<!--ja-->
この証明の外では、連言は `inner`{.Agda} を展開する二つの補題を通してのみ分解され、組み立てられる。補題 `inner-out`{.Agda} は、`inner`{.Agda} の充足関係から数項の固定と階層の論理式を取り出す。
<!--/-->

```agda
  opaque
    unfolding inner
    inner-out : (γ : Vec S 14) → ⟨ γ ⊨ inner ⟩♯ → ⟨ γ ⊨ pins N14 ⟩♯ × ⟨ γ ⊨ hierAt aa pp ff zz N14 ⟩♯
    inner-out γ h = h
```

<!--en-->
The lemma `inner-in`{.Agda} puts the two satisfactions together.
<!--zh-->
引理 `inner-in`{.Agda} 把两个满足关系合在一起。
<!--ja-->
補題 `inner-in`{.Agda} は二つの充足関係を組み合わせる。
<!--/-->

```agda
    inner-in : (γ : Vec S 14) → ⟨ γ ⊨ pins N14 ⟩♯ → ⟨ γ ⊨ hierAt aa pp ff zz N14 ⟩♯ → ⟨ γ ⊨ inner ⟩♯
    inner-in γ h1 h2 = h1 , h2
```

<!--en-->
To close the variables by bounded quantifiers over `z`{.Agda}, we need to name the position of `z`{.Agda}. In every environment of the shape considered, `z`{.Agda} is the last variable, and `lastFin`{.Agda} is the last position of a nonempty context.
<!--zh-->
为了用对 `z`{.Agda} 的有界量词封闭这些变元，需要为 `z`{.Agda} 的位置命名。在我们考虑的每个环境中，`z`{.Agda} 都是最后一个变元，而 `lastFin`{.Agda} 是非空语境的最后一个位置。
<!--ja-->
変数を `z`{.Agda} についての有界量化子で閉じるには、`z`{.Agda} の位置に名前が要る。考える形のどの環境でも `z`{.Agda} は最後の変数であり、`lastFin`{.Agda} は空でない文脈の最後の位置である。
<!--/-->

```agda
  lastFin : {n : ℕ} → Fin (suc n)
  lastFin {0} = zero
  lastFin {suc n} = suc (lastFin {n})
```

<!--en-->
The operation `wrap φ`{.Agda} binds the first variable of `φ`{.Agda} by a bounded existential quantifier over the last variable: it says that some member of `z`{.Agda} satisfies `φ`{.Agda}.
<!--zh-->
运算 `wrap φ`{.Agda} 用对最后一个变元的有界存在量词，约束 `φ`{.Agda} 的第一个变元：它说 `z`{.Agda} 的某个成员满足 `φ`{.Agda}。
<!--ja-->
演算 `wrap φ`{.Agda} は、`φ`{.Agda} の最初の変数を、最後の変数についての有界存在量化子で束縛する。`z`{.Agda} のある要素が `φ`{.Agda} を満たす、と述べる。
<!--/-->

```agda
  wrap : {n : ℕ} → Formula S (suc (suc n)) → Formula S (suc n)
  wrap {n} φ = ∃̇∈ (var (lastFin {n})) φ
```

<!--en-->
Wrapping preserves boundedness.
<!--zh-->
包装保持有界性。
<!--ja-->
包装は有界性を保つ。
<!--/-->

```agda
  δ-wrap : {n : ℕ} {φ : Formula S (suc (suc n))} → Δ₀ φ → Δ₀ (wrap {n} φ)
  δ-wrap d = δ-∃∈ d
```

<!--en-->
We wrap `inner`{.Agda} repeatedly. The formula `s13`{.Agda} binds position 0, the numeral 0, and each following formula binds the next numeral, so far up to `s9`{.Agda}.
<!--zh-->
我们反复包装 `inner`{.Agda}。公式 `s13`{.Agda} 约束位置 0，即数码 0，其后每条公式约束下一个数码，到此为止到 `s9`{.Agda}。
<!--ja-->
`inner`{.Agda} を繰り返し包装する。論理式 `s13`{.Agda} は位置 0、すなわち数項 0 を束縛し、続く各論理式は次の数項を束縛する。ここまでで `s9`{.Agda} に至る。
<!--/-->

```agda
  s13 = wrap {12} inner
  s12 = wrap {11} s13
  s11 = wrap {10} s12
  s10 = wrap {9}  s11
  s9  = wrap {8}  s10
```

<!--en-->
The wrapping continues with the numerals up to 9, which `s4`{.Agda} binds.
<!--zh-->
包装继续，直到 `s4`{.Agda} 约束数码 9。
<!--ja-->
包装は続き、`s4`{.Agda} が数項 9 を束縛するところまで進む。
<!--/-->

```agda
  s8  = wrap {7}  s9
  s7  = wrap {6}  s8
  s6  = wrap {5}  s7
  s5  = wrap {4}  s6
  s4  = wrap {3}  s5
```

<!--en-->
A last wrapping binds the table. The formula `three`{.Agda} has the three free variables `a`{.Agda}, `p`{.Agda} and `z`{.Agda}. Read from outside, it says that there are a table and the ten numerals, all in `z`{.Agda}, satisfying `inner`{.Agda}.
<!--zh-->
最后一次包装约束表。公式 `three`{.Agda} 有 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 三个自由变元。由外向内读，它说存在一张表和十个数码，全都在 `z`{.Agda} 中，并满足 `inner`{.Agda}。
<!--ja-->
最後の包装が表を束縛する。論理式 `three`{.Agda} は自由変数 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} をもつ。外側から読むと、表と十個の数項が存在し、すべて `z`{.Agda} に属し、`inner`{.Agda} を満たす、と述べる。
<!--/-->

```agda
  three : Formula S 3
  three = wrap {2} s4
```

<!--en-->
Each wrapping preserves boundedness, so `three`{.Agda} is bounded.
<!--zh-->
每次包装都保持有界性，所以 `three`{.Agda} 是有界的。
<!--ja-->
各包装は有界性を保つので、`three`{.Agda} は有界である。
<!--/-->

```agda
  Δ₀-three : Δ₀ three
  Δ₀-three =
    δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap (δ-wrap
      (δ-wrap (δ-wrap (δ-wrap (δ-wrap Δ₀-inner))))))))))
```

<!--en-->
The formula `three`{.Agda} mentions no constants, since its quantifiers bind variables only. With the same definitions unfolded as for `Δ₀-inner`{.Agda}, the count of constants is zero by computation.
<!--zh-->
公式 `three`{.Agda} 不含常元，因为它的量词只约束变元。在与 `Δ₀-inner`{.Agda} 相同的展开之下，常元的个数通过计算为零。
<!--ja-->
論理式 `three`{.Agda} は定数に言及しない。その量化子は変数しか束縛しないからである。`Δ₀-inner`{.Agda} と同じ定義を展開すると、定数の個数が零であることは計算によって分かる。
<!--/-->

```agda
  opaque
    unfolding inner satAt defAt towerAt tableAt
    count-three : countFo three ≡ 0
    count-three = refl
```

<!--en-->
Since no constant occurs, `three`{.Agda} can be erased to a formula over the empty domain of constants `⊥*`{.Agda}. Such a formula does not depend on the carrier `S`{.Agda} and can be embedded into any structure, which is what the chapters on the hull and on condensation need.
<!--zh-->
由于没有常元出现，`three`{.Agda} 可以擦除为空常元域 `⊥*`{.Agda} 上的公式。这样的公式不依赖载体 `S`{.Agda}，可以嵌入任何结构，这正是关于壳与凝聚的章节所需要的。
<!--ja-->
定数が現れないので、`three`{.Agda} は空の定数域 `⊥*`{.Agda} 上の論理式に消去できる。そのような論理式は台 `S`{.Agda} に依存せず、任意の構造に埋め込める。壳と凝縮の章が必要とするのはこれである。
<!--/-->

```agda
  erased : Formula (⊥* {ℓ-suc ℓ}) 3
  erased = Cnt.erase three count-three
```

<!--en-->
Erasing preserves boundedness.
<!--zh-->
擦除保持有界性。
<!--ja-->
消去は有界性を保つ。
<!--/-->

```agda
  Δ₀-erased : Δ₀ erased
  Δ₀-erased = erase-Δ₀ three count-three Δ₀-three
```

<!--en-->
Two tools handle the bounded quantifiers added by `wrap`{.Agda}. The eliminator `unwrap`{.Agda} takes a satisfaction of `wrap φ`{.Agda} into a null goal `P`{.Agda}: with `rec♯`{.Agda} it extracts a member `x`{.Agda} of the bound and the satisfaction of `φ`{.Agda} with `x`{.Agda} in front.
<!--zh-->
两个工具处理 `wrap`{.Agda} 添加的有界量词。消去子 `unwrap`{.Agda} 把 `wrap φ`{.Agda} 的满足关系消去到零化命题的目标 `P`{.Agda} 中：它用 `rec♯`{.Agda} 提取界集的一个成员 `x`{.Agda} 以及 `φ`{.Agda} 在 `x`{.Agda} 置于最前时的满足关系。
<!--ja-->
二つの道具が、`wrap`{.Agda} の加える有界量化子を扱う。除去子 `unwrap`{.Agda} は、`wrap φ`{.Agda} の充足関係を零化命題のゴール `P`{.Agda} へ除去する。`rec♯`{.Agda} によって、界集合の要素 `x`{.Agda} と、`x`{.Agda} を先頭に置いたときの `φ`{.Agda} の充足関係を取り出す。
<!--/-->

```agda
  unwrap : {n : ℕ} (φ : Formula S (suc (suc n))) (γ : Vec S (suc n)) {P : hProp (ℓ-suc ℓ)} → isNull ℓ P
         → ((x : S) → x .fst ∈ᵗ (lookup (lastFin {n}) γ) .fst → ⟨ (x ∷ γ) ⊨ φ ⟩♯ → ⟨ P ⟩)
         → ⟨ γ ⊨ wrap {n} φ ⟩♯ → ⟨ P ⟩
  unwrap φ γ {P} nP k h = rec♯ P nP (λ { (x , xz , hx) → k x xz hx }) h
```

<!--en-->
The introduction `wrap-in`{.Agda} gives the satisfaction of `wrap φ`{.Agda} from a member `x`{.Agda} of the bound and the satisfaction of `φ`{.Agda} with `x`{.Agda} in front.
<!--zh-->
引入规则 `wrap-in`{.Agda} 由界集的一个成员 `x`{.Agda} 以及 `φ`{.Agda} 在 `x`{.Agda} 置于最前时的满足关系，给出 `wrap φ`{.Agda} 的满足关系。
<!--ja-->
導入 `wrap-in`{.Agda} は、界集合の要素 `x`{.Agda} と、`x`{.Agda} を先頭に置いたときの `φ`{.Agda} の充足関係から、`wrap φ`{.Agda} の充足関係を与える。
<!--/-->

```agda
  wrap-in : {n : ℕ} (φ : Formula S (suc (suc n))) (γ : Vec S (suc n)) (x : S)
          → x .fst ∈ᵗ (lookup (lastFin {n}) γ) .fst → ⟨ (x ∷ γ) ⊨ φ ⟩♯ → ⟨ γ ⊨ wrap {n} φ ⟩♯
  wrap-in φ γ x m h = ∣ x , (m , h) ∣♯
```

</div>
</details>

<!--en-->
**Definition** (`stageFo`{.Agda}) The stage description is the conjunction of `isOrd-at-p`{.Agda}, which says that the middle variable is an ordinal, with the erased formula `erased`{.Agda}. It has the three free variables `a`{.Agda}, `p`{.Agda}, `z`{.Agda}.
<!--zh-->
**定义** (`stageFo`{.Agda}) [层]{.term-ref #stage}描述是 `isOrd-at-p`{.Agda} (它说中间变元是序数) 与擦除后的公式 `erased`{.Agda} 的合取。它有三个自由变元 `a`{.Agda}、`p`{.Agda}、`z`{.Agda}。
<!--ja-->
**定義** (`stageFo`{.Agda}) 段階の記述は、中央の変数が順序数であることを述べる `isOrd-at-p`{.Agda} と、消去された論理式 `erased`{.Agda} の連言である。自由変数は `a`{.Agda}、`p`{.Agda}、`z`{.Agda} の三つである。
<!--/-->

```agda
stageFo : Formula (⊥* {ℓ-suc ℓ}) 3
stageFo = isOrd-at-p ∧̇ Inner.erased
```

<!--en-->
**Fact** (`Δ₀-stageFo`{.Agda}) The stage description is bounded: both conjuncts are.
<!--zh-->
**事实** (`Δ₀-stageFo`{.Agda}) [层]{.term-ref #stage}描述是有界的：两个合取项都是有界的。
<!--ja-->
**事実** (`Δ₀-stageFo`{.Agda}) 段階の記述は有界である。二つの連言項がともに有界だからである。
<!--/-->

```agda
Δ₀-stageFo : Δ₀ stageFo
Δ₀-stageFo = δ-∧ Δ₀-isOrd-at-p Inner.Δ₀-erased
```

<!--en-->
## Reading the bounded formula

Because `stageFo`{.Agda} has no constants, it can be interpreted in the hierarchy, as `_⊨ₚ_`{.Agda} does, and after embedding in the constructible universe. Bounded formulas are absolute, so the two interpretations agree.

**Lemma** (`read`{.Agda}) For a bounded formula `φ`{.Agda} without constants, its satisfaction in the constructible universe after embedding equals its satisfaction in the hierarchy at the underlying sets.
<!--zh-->
## 读有界公式

因为 `stageFo`{.Agda} 没有常元，所以它既可以在层级中解释，如 `_⊨ₚ_`{.Agda} 所做的，也可以在嵌入之后在可构造宇宙中解释。有界公式是绝对的，所以两种解释一致。

**引理** (`read`{.Agda}) 对没有常元的有界公式 `φ`{.Agda}，它嵌入之后在可构造宇宙中的满足关系，等于它在层级中、底层集合处的满足关系。
<!--ja-->
## 有界論理式を読む

`stageFo`{.Agda} は定数をもたないので、`_⊨ₚ_`{.Agda} のように階層で解釈することも、埋め込んだ後に構成可能宇宙で解釈することもできる。有界論理式は絶対的なので、二つの解釈は一致する。

**補題** (`read`{.Agda}) 定数をもたない有界論理式 `φ`{.Agda} について、埋め込んだ後の構成可能宇宙での充足関係は、階層の基礎となる集合での充足関係に等しい。
<!--/-->

```agda
read : {n : ℕ} {φ : Formula (⊥* {ℓ-suc ℓ}) n} → Δ₀ φ → (δ : Vec S n)
     → (δ ⊨ embed φ) ≡ (map (λ p → p .fst) δ ⊨ₚ φ)
```

<!--en-->
**Proof** The equation is a chain of three steps. First, bounded formulas are absolute for the constructible universe (`abs₀`{.Agda}): satisfaction there equals satisfaction in the hierarchy of the formula with constants from `S`{.Agda}.
<!--zh-->
**证明** 这个等式是三步的链条。第一步，有界公式对可构造宇宙是绝对的 (`abs₀`{.Agda})：那里的满足关系等于带有 `S`{.Agda} 中常元的公式在层级中的满足关系。
<!--ja-->
**証明** 等式は三つのステップの連鎖である。第一に、有界論理式は構成可能宇宙に対して絶対的である (`abs₀`{.Agda})。そこでの充足関係は、`S`{.Agda} の定数をもつ論理式の階層での充足関係に等しい。
<!--/-->

```agda
read {n} {φ} dφ δ =
    abs₀ (mapΔ₀ ⊥*-rec dφ) δ
```

<!--en-->
Second, the embedded formula is interpreted at the underlying sets of the environment (`embed-⊨`{.Agda}).
<!--zh-->
第二步，嵌入后的公式在环境的底层集合处被解释 (`embed-⊨`{.Agda})。
<!--ja-->
第二に、埋め込まれた論理式は、環境の基礎となる集合で解釈される (`embed-⊨`{.Agda})。
<!--/-->

```agda
  ∙ embed-⊨ 𝒮ᵥ {K = S} (λ p → p .fst) φ (map (λ p → p .fst) δ)
```

<!--en-->
Third, the interpretation of a formula without constants does not depend on the empty family of constants, so it agrees with `_⊨ₚ_`{.Agda}.
<!--zh-->
第三步，没有常元的公式的解释不依赖于空的常元族，所以它与 `_⊨ₚ_`{.Agda} 一致。
<!--ja-->
第三に、定数をもたない論理式の解釈は空の定数の族に依存しないので、`_⊨ₚ_`{.Agda} に一致する。
<!--/-->

```agda
  ∙ cong (λ ι → let module I = SemV.At (⊥* {ℓ-suc ℓ}) ι in map (λ p → p .fst) δ I.⊨ φ)
         (funExt (λ b → ⊥*-rec b))
```

<!--en-->
The ordinal conjunct is read separately.

**Lemma** (`ord-out`{.Agda}) If `a`{.Agda}, `p`{.Agda} and `z`{.Agda} satisfy the embedded `isOrd-at-p`{.Agda}, then the underlying set of `p`{.Agda} is an ordinal.
<!--zh-->
序数合取项单独读取。

**引理** (`ord-out`{.Agda}) 若 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 满足嵌入后的 `isOrd-at-p`{.Agda}，则 `p`{.Agda} 的底层集合是序数。
<!--ja-->
順序数の連言項は別に読む。

**補題** (`ord-out`{.Agda}) `a`{.Agda}、`p`{.Agda}、`z`{.Agda} が埋め込まれた `isOrd-at-p`{.Agda} を満たすなら、`p`{.Agda} の基礎となる集合は順序数である。
<!--/-->

```agda
ord-out : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed isOrd-at-p ⟩♯ → IsOrd (p .fst)
```

<!--en-->
**Proof** The first conjunct says that `p`{.Agda} is transitive. Each bounded quantifier ranges over members of a constructible set, and `down`{.Agda} turns such a member into an element of `S`{.Agda}, which is how the hypothesis is applied.
<!--zh-->
**证明** 第一个合取项说 `p`{.Agda} 是传递的。每个有界量词的变域是某个可构造集合的成员，`down`{.Agda} 把这样的成员变成 `S`{.Agda} 的元素，假设就是这样被应用的。
<!--ja-->
**証明** 第一の連言項は `p`{.Agda} が推移的であることを述べる。各有界量化子は構成可能集合の要素を動き、`down`{.Agda} がそのような要素を `S`{.Agda} の要素に変えることで、仮定が適用される。
<!--/-->

```agda
ord-out a p z h =
    ( λ {x} {y} y∈x x∈p → h .fst (down p x x∈p) x∈p (down (down p x x∈p) y y∈x) y∈x )
```

<!--en-->
The second conjunct says that each member of `p`{.Agda} is transitive, which needs one more application of `down`{.Agda}.
<!--zh-->
第二个合取项说 `p`{.Agda} 的每个成员是传递的，这需要再用一次 `down`{.Agda}。
<!--ja-->
第二の連言項は `p`{.Agda} の各要素が推移的であることを述べ、そのためにはもう一度 `down`{.Agda} を使う。
<!--/-->

```agda
  , ( λ x x∈p {y} {u} u∈y y∈x →
        h .snd (down p x x∈p) x∈p (down (down p x x∈p) y y∈x) y∈x
          (down (down (down p x x∈p) y y∈x) u u∈y) u∈y )
```

<!--en-->
**Lemma** (`ord-in`{.Agda}) Conversely, if the underlying set of `p`{.Agda} is an ordinal, the embedded `isOrd-at-p`{.Agda} is satisfied. The two components of `IsOrd`{.Agda} are the two conjuncts.
<!--zh-->
**引理** (`ord-in`{.Agda}) 反过来，若 `p`{.Agda} 的底层集合是序数，则嵌入后的 `isOrd-at-p`{.Agda} 被满足。`IsOrd`{.Agda} 的两个分量就是这两个合取项。
<!--ja-->
**補題** (`ord-in`{.Agda}) 逆に、`p`{.Agda} の基礎となる集合が順序数なら、埋め込まれた `isOrd-at-p`{.Agda} は充足される。`IsOrd`{.Agda} の二つの成分が二つの連言項である。
<!--/-->

```agda
ord-in : (a p z : S) → IsOrd (p .fst) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed isOrd-at-p ⟩♯
ord-in a p z op =
    (λ x x∈p y y∈x → op .fst {x = x .fst} {y = y .fst} y∈x x∈p)
  , (λ x x∈p y y∈x u u∈y → op .snd (x .fst) x∈p {x = y .fst} {y = u .fst} u∈y y∈x)
```

<!--en-->
## Soundness

Soundness says that the description recognizes only genuine stages: if `a`{.Agda}, `p`{.Agda} and `z`{.Agda} satisfy `stageFo`{.Agda}, then `a`{.Agda} is the stage `Lset p`{.Agda}. The argument unwraps the eleven bounded existential quantifiers of `three`{.Agda}, reads the pinned numerals and the hierarchy formula off the remaining satisfaction, and concludes with the read lemmas. It is carried out in a private module.
<!--zh-->
## 可靠性

可靠性说，这个描述只识别真正的[层]{.term-ref #stage}：若 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 满足 `stageFo`{.Agda}，则 `a`{.Agda} 是[层]{.term-ref #stage} `Lset p`{.Agda}。论证先拆开 `three`{.Agda} 的十一个有界存在量词，再从剩下的满足关系中读出被固定的数码和层级公式，最后用读引理得出结论。它在一个私有模块中进行。
<!--ja-->
## 健全性

健全性は、この記述が本物の段階だけを認識することを述べる。`a`{.Agda}、`p`{.Agda}、`z`{.Agda} が `stageFo`{.Agda} を満たすなら、`a`{.Agda} は段階 `Lset p`{.Agda} である。議論は、`three`{.Agda} の十一個の有界存在量化子を開き、残った充足関係から固定された数項と階層の論理式を読み取り、読み補題で結論する。これは非公開のモジュールの中で行う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Sound where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Inner`{.Agda} to use its names.
<!--zh-->
我们打开 `Inner`{.Agda} 以使用其中的名字。
<!--ja-->
`Inner`{.Agda} を開いて、その名前を使う。
<!--/-->

```agda
  open Inner
```

<!--en-->
**Lemma** (`finish`{.Agda}) If `inner`{.Agda} is satisfied at a fourteen-variable environment `γ`{.Agda} and the set at `pp`{.Agda} is an ordinal, then the set at `aa`{.Agda} is the stage at it.
<!--zh-->
**引理** (`finish`{.Agda}) 若 `inner`{.Agda} 在十四变元的环境 `γ`{.Agda} 处被满足，且 `pp`{.Agda} 处的集合是序数，则 `aa`{.Agda} 处的集合是该序数处的[层]{.term-ref #stage}。
<!--ja-->
**補題** (`finish`{.Agda}) `inner`{.Agda} が十四変数の環境 `γ`{.Agda} で充足され、`pp`{.Agda} にある集合が順序数なら、`aa`{.Agda} にある集合はその順序数における段階である。
<!--/-->

```agda
  finish : (γ : Vec S 14) → ⟨ γ ⊨ inner ⟩♯ → IsOrd ((lookup pp γ) .fst)
         → (lookup aa γ) .fst ≡ Lset ((lookup pp γ) .fst)
```

<!--en-->
**Proof** The satisfaction of `inner`{.Agda} is a pair. Its second component is the hierarchy formula, so `hier-sound`{.Agda} applies, with the tags read from the first component.
<!--zh-->
**证明** `inner`{.Agda} 的满足关系是一个有序对。它的第二个分量是层级公式，所以 `hier-sound`{.Agda} 适用，标签从第一个分量读出。
<!--ja-->
**証明** `inner`{.Agda} の充足関係は対である。その第二成分は階層の論理式なので `hier-sound`{.Agda} が適用でき、タグは第一成分から読み取る。
<!--/-->

```agda
  finish γ h op = HierRead.hier-sound aa pp ff zz N14 γ tg (inner-out γ h .snd) op
    where
```

<!--en-->
The tags come from the pinning conjunct by `pins-out`{.Agda}.
<!--zh-->
标签由固定数码的合取项经 `pins-out`{.Agda} 得到。
<!--ja-->
タグは、固定の連言項から `pins-out`{.Agda} によって得られる。
<!--/-->

```agda
    tg : Tags γ N14
    tg = PinsRead.pins-out N14 γ (inner-out γ h .fst)
```

<!--en-->
**Lemma** (`sound-L`{.Agda}) For constructible sets `a`{.Agda}, `p`{.Agda} and `z`{.Agda}, the satisfaction of the embedded `stageFo`{.Agda} gives that the underlying set of `a`{.Agda} is the stage at the underlying set of `p`{.Agda}.
<!--zh-->
**引理** (`sound-L`{.Agda}) 对可构造集合 `a`{.Agda}、`p`{.Agda}、`z`{.Agda}，嵌入后的 `stageFo`{.Agda} 的满足关系给出：`a`{.Agda} 的底层集合是 `p`{.Agda} 的底层集合处的[层]{.term-ref #stage}。
<!--ja-->
**補題** (`sound-L`{.Agda}) 構成可能集合 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} について、埋め込まれた `stageFo`{.Agda} の充足関係から、`a`{.Agda} の基礎となる集合が `p`{.Agda} の基礎となる集合における段階であることが従う。
<!--/-->

```agda
  sound-L : (a p z : S) → ⟨ (a ∷ p ∷ z ∷ []) ⊨ embed stageFo ⟩♯ → a .fst ≡ Lset (p .fst)
```

<!--en-->
**Proof** The satisfaction is a pair of the ordinal part `ho`{.Agda} and the erased part `hφ`{.Agda}. By `Cnt.erase-inv`{.Agda}, the erased part is a satisfaction of `three`{.Agda}, which `go`{.Agda} consumes.
<!--zh-->
**证明** 满足关系是序数部分 `ho`{.Agda} 与擦除部分 `hφ`{.Agda} 的有序对。由 `Cnt.erase-inv`{.Agda}，擦除部分是 `three`{.Agda} 的满足关系，由 `go`{.Agda} 消去。
<!--ja-->
**証明** 充足関係は、順序数の部分 `ho`{.Agda} と消去された部分 `hφ`{.Agda} の対である。`Cnt.erase-inv`{.Agda} により、消去された部分は `three`{.Agda} の充足関係であり、`go`{.Agda} がそれを消費する。
<!--/-->

```agda
  sound-L a p z (ho , hφ) =
    go (subst (λ ψ → ⟨ (a ∷ p ∷ z ∷ []) ⊨ ψ ⟩♯) (Cnt.erase-inv three count-three) hφ)
    where
```

<!--en-->
The ordinal part gives the ordinal property of `p`{.Agda} by `ord-out`{.Agda}.
<!--zh-->
序数部分借 `ord-out`{.Agda} 给出 `p`{.Agda} 的序数性质。
<!--ja-->
順序数の部分は、`ord-out`{.Agda} によって `p`{.Agda} が順序数であることを与える。
<!--/-->

```agda
    ordp : IsOrd (p .fst)
    ordp = ord-out a p z ho
```

<!--en-->
The goal of the unwrapping is the equation, packaged as a proposition `G`{.Agda}. It is null, because equality of sets of the hierarchy is separated (`sep`{.Agda}), and this lets `rec♯`{.Agda} eliminate the bounded existentials into it.
<!--zh-->
拆解的目标是这个等式，包装成命题 `G`{.Agda}。它是零化命题，因为层级中集合的相等是分离的 (`sep`{.Agda})，这使 `rec♯`{.Agda} 能把有界存在量词消去到其中。
<!--ja-->
開く作業のゴールは等式であり、命題 `G`{.Agda} としてまとめる。階層の集合の等しさは分離的である (`sep`{.Agda}) ので `G`{.Agda} は零化命題であり、これによって `rec♯`{.Agda} が有界存在量化子をその中へ除去できる。
<!--/-->

```agda
    G : hProp (ℓ-suc ℓ)
    G = (a .fst ≡ Lset (p .fst)) , trunc (a .fst) (Lset (p .fst))

    nG : isNull ℓ G
    nG P d f = sep P d (a .fst) (Lset (p .fst)) f
```

<!--en-->
The function `go`{.Agda} unwraps the eleven bounded existentials of `three`{.Agda} in turn with `unwrap`{.Agda}. Each step extracts a member of `z`{.Agda} and the satisfaction of the next formula `s4`{.Agda}, `s5`{.Agda}, and so on, and the environment grows by that member. The first unwrapping extracts the table `F`{.Agda}, the next ones the numerals 9, 8, and so on.
<!--zh-->
函数 `go`{.Agda} 用 `unwrap`{.Agda} 依次拆开 `three`{.Agda} 的十一个有界存在量词。每一步提取 `z`{.Agda} 的一个成员和下一条公式 `s4`{.Agda}、`s5`{.Agda} 等的满足关系，环境随之增加这个成员。第一次拆解提取表 `F`{.Agda}，接着提取数码 9、8，依此类推。
<!--ja-->
関数 `go`{.Agda} は、`unwrap`{.Agda} で `three`{.Agda} の十一個の有界存在量化子を順に開く。各ステップは `z`{.Agda} の要素と次の論理式 `s4`{.Agda}、`s5`{.Agda} などの充足関係を取り出し、環境はその要素の分だけ伸びる。最初の展開は表 `F`{.Agda} を、続いて数項 9、8 などを取り出す。
<!--/-->

```agda
    go : ⟨ (a ∷ p ∷ z ∷ []) ⊨ three ⟩♯ → ⟨ G ⟩
    go =
      unwrap s4 (a ∷ p ∷ z ∷ []) {G} nG λ F mF →
      unwrap s5 (F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x9 m9 →
      unwrap s6 (x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x8 m8 →
```

<!--en-->
The unwrapping continues with the numerals 7 down to 3.
<!--zh-->
拆解继续，依次提取数码 7 到 3。
<!--ja-->
展開は続き、数項 7 から 3 までを取り出す。
<!--/-->

```agda
      unwrap s7 (x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x7 m7 →
      unwrap s8 (x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x6 m6 →
      unwrap s9 (x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x5 m5 →
      unwrap s10 (x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x4 m4 →
      unwrap s11 (x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x3 m3 →
```

<!--en-->
The last numerals 2, 1 and 0 follow, the last through `inner`{.Agda} itself. The remaining satisfaction `hm`{.Agda} of `inner`{.Agda} is handed to `finish`{.Agda} together with the ordinal property of `p`{.Agda}.
<!--zh-->
最后依次提取数码 2、1、0，最后一个是通过 `inner`{.Agda} 本身。剩下的 `inner`{.Agda} 的满足关系 `hm`{.Agda} 连同 `p`{.Agda} 的序数性质一起交给 `finish`{.Agda}。
<!--ja-->
最後に数項 2、1、0 が続き、最後のものは `inner`{.Agda} 自身を通して取り出される。残った `inner`{.Agda} の充足関係 `hm`{.Agda} は、`p`{.Agda} が順序数であることとともに `finish`{.Agda} に渡される。
<!--/-->

```agda
      unwrap s12 (x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x2 m2 →
      unwrap s13 (x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG λ x1 m1 →
      unwrap inner (x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) {G} nG
        λ x0 m0 hm →
          finish (x0 ∷ x1 ∷ x2 ∷ x3 ∷ x4 ∷ x5 ∷ x6 ∷ x7 ∷ x8 ∷ x9 ∷ F ∷ a ∷ p ∷ z ∷ []) hm ordp
```

</div>
</details>

<!--en-->
**Theorem** (`stage-sound`{.Agda}) Let `a`{.Agda}, `p`{.Agda} and `z`{.Agda} be constructible sets of the hierarchy. If they satisfy `stageFo`{.Agda} in the hierarchy, then `a`{.Agda} is the stage `Lset p`{.Agda}.
<!--zh-->
**定理** (`stage-sound`{.Agda}) 设 `a`{.Agda}、`p`{.Agda}、`z`{.Agda} 是层级中的可构造集合。若它们在层级中满足 `stageFo`{.Agda}，则 `a`{.Agda} 是[层]{.term-ref #stage} `Lset p`{.Agda}。
<!--ja-->
**定理** (`stage-sound`{.Agda}) `a`{.Agda}、`p`{.Agda}、`z`{.Agda} を階層の構成可能集合とする。それらが階層で `stageFo`{.Agda} を満たすなら、`a`{.Agda} は段階 `Lset p`{.Agda} である。
<!--/-->

```agda
stage-sound : (a p z : V♯) → ⟨ isL a ⟩ → ⟨ isL p ⟩ → ⟨ isL z ⟩
            → ⟨ (a ∷ p ∷ z ∷ []) ⊨ₚ stageFo ⟩♯ → a ≡ Lset p
```

<!--en-->
**Proof** By `read`{.Agda}, satisfaction of the bounded formula in the hierarchy is satisfaction of its embedding in the constructible universe, and `sound-L`{.Agda} concludes.
<!--zh-->
**证明** 由 `read`{.Agda}，有界公式在层级中的满足关系就是它的嵌入在可构造宇宙中的满足关系，`sound-L`{.Agda} 得出结论。
<!--ja-->
**証明** `read`{.Agda} により、有界論理式の階層での充足関係は、その埋め込みの構成可能宇宙での充足関係であり、`sound-L`{.Agda} が結論を与える。
<!--/-->

```agda
stage-sound a p z la lp lz h =
  Sound.sound-L (a , la) (p , lp) (z , lz)
    (subst ⟨_⟩♯ (sym (read Δ₀-stageFo ((a , la) ∷ (p , lp) ∷ (z , lz) ∷ []))) h)
```

<!--en-->
## Completeness

Completeness says that in an adequate stage the description is satisfied by the true stage. Fix an adequate `lam`{.Agda} and an ordinal `p`{.Agda} in it. The bound will be the stage `Lset lam`{.Agda}, which contains the witnesses of every ordinal below `lam`{.Agda} because `lam`{.Agda} is adequate. The witnesses of the description are the table `F`{.Agda} of the stages below `p`{.Agda} and the ten numerals, and we show that they lie in the bound and satisfy `inner`{.Agda}. The argument is carried out in a private module.
<!--zh-->
## 完备性

完备性说，在充分层内，真正的[层]{.term-ref #stage}满足这个描述。固定一个充分层 `lam`{.Agda} 和其中的序数 `p`{.Agda}。界集取为[层]{.term-ref #stage} `Lset lam`{.Agda}，因为 `lam`{.Agda} 是充分层，它含有 `lam`{.Agda} 之下每个序数的见证。描述的见证是 `p`{.Agda} 之下各[层]{.term-ref #stage}的表 `F`{.Agda} 与十个数码，我们证明它们落在界集中并满足 `inner`{.Agda}。论证在一个私有模块中进行。
<!--ja-->
## 完全性

完全性は、十分な段階の内部では、真の段階が記述を満たすことを述べる。十分な段階 `lam`{.Agda} とその中の順序数 `p`{.Agda} を固定する。界集合は段階 `Lset lam`{.Agda} とする。`lam`{.Agda} が十分な段階なので、これは `lam`{.Agda} より下のすべての順序数の証人を含む。記述の証人は、`p`{.Agda} より下の段階の表 `F`{.Agda} と十個の数項であり、それらが界集合に属し `inner`{.Agda} を満たすことを示す。議論は非公開のモジュールの中で行う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Complete (lam : V♯) (ad : Adequate lam) (p : V♯) (op : IsOrd p) (p∈λ : p ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We open `Inner`{.Agda}, and we name the four fields that make `lam`{.Agda} adequate: it is an ordinal (`ord`{.Agda}), closed under successor (`succ`{.Agda}), contains `ω`{.Agda} (`ω∈`{.Agda}), and puts the witness sets of each of its members into the stage `Lset lam`{.Agda} (`wit`{.Agda}).
<!--zh-->
我们打开 `Inner`{.Agda}，并为使 `lam`{.Agda} 成为充分层的四个字段命名：它是序数 (`ord`{.Agda})，对后继封闭 (`succ`{.Agda})，含有 `ω`{.Agda} (`ω∈`{.Agda})，并把它的每个成员的见证集合放进[层]{.term-ref #stage} `Lset lam`{.Agda} (`wit`{.Agda})。
<!--ja-->
`Inner`{.Agda} を開き、`lam`{.Agda} を十分な段階にする四つのフィールドに名前を付ける。`lam`{.Agda} は順序数であり (`ord`{.Agda})、後者について閉じ (`succ`{.Agda})、`ω`{.Agda} を含み (`ω∈`{.Agda})、その各要素の証人の集合を段階 `Lset lam`{.Agda} に置く (`wit`{.Agda})。
<!--/-->

```agda
  open Inner
  open Adequate lam ad using ( ord; succ; ω∈; wit )
```

<!--en-->
Members of members of `lam`{.Agda} lie in `lam`{.Agda}, because `lam`{.Agda} is an ordinal.
<!--zh-->
`lam`{.Agda} 的成员的成员属于 `lam`{.Agda}，因为 `lam`{.Agda} 是序数。
<!--ja-->
`lam`{.Agda} の要素の要素は `lam`{.Agda} に属する。`lam`{.Agda} が順序数だからである。
<!--/-->

```agda
  private
    tr : (x y : V♯) → x ∈ᵗ lam → y ∈ᵗ x → y ∈ᵗ lam
    tr x y x∈ y∈ = ord .fst {x = x} {y = y} y∈ x∈
```

<!--en-->
The empty set is a member of `ω`{.Agda}, hence of `lam`{.Agda}.
<!--zh-->
空集是 `ω`{.Agda} 的成员，因而是 `lam`{.Agda} 的成员。
<!--ja-->
空集合は `ω`{.Agda} の要素であり、したがって `lam`{.Agda} の要素である。
<!--/-->

```agda
    ∅∈λ : ∅ ∈ᵗ lam
    ∅∈λ = tr ω ∅ ω∈ (#∈ω zero)
```

<!--en-->
The module `B`{.Agda} of the numeral bound shows that every numeral lies in `lam`{.Agda} (`num∈λ`{.Agda}).
<!--zh-->
数码界的模块 `B`{.Agda} 证明每个数码都属于 `lam`{.Agda} (`num∈λ`{.Agda})。
<!--ja-->
数項の上界のモジュール `B`{.Agda} は、すべての数項が `lam`{.Agda} に属することを示す (`num∈λ`{.Agda})。
<!--/-->

```agda
    module B = Bound lam succ ∅∈λ using ( num∈λ )
```

<!--en-->
The bound is the stage `K`{.Agda}, which is `Lset lam`{.Agda}.
<!--zh-->
界集是[层]{.term-ref #stage} `K`{.Agda}，即 `Lset lam`{.Agda}。
<!--ja-->
界集合は段階 `K`{.Agda}、すなわち `Lset lam`{.Agda} である。
<!--/-->

```agda
    K : V♯
    K = Lset lam
```

<!--en-->
Because `lam`{.Agda} is closed under successor, the stage `Lset c`{.Agda} of a member `c`{.Agda} of `lam`{.Agda} belongs to `K`{.Agda}.
<!--zh-->
因为 `lam`{.Agda} 对后继封闭，`lam`{.Agda} 的成员 `c`{.Agda} 的[层]{.term-ref #stage} `Lset c`{.Agda} 属于 `K`{.Agda}。
<!--ja-->
`lam`{.Agda} は後者について閉じているので、`lam`{.Agda} の要素 `c`{.Agda} の段階 `Lset c`{.Agda} は `K`{.Agda} に属する。
<!--/-->

```agda
    Lset∈K : (c : V♯) → c ∈ᵗ lam → Lset c ∈ᵗ K
    Lset∈K c c∈ = Lset-mono {α = lam} {β = sucV c} (succ c c∈) (Lset∈suc c)
```

<!--en-->
Every numeral belongs to `K`{.Agda}. The numeral as a constructible set has the same underlying set as the numeral of the hierarchy (`numeralL-fst`{.Agda}), which lies in `lam`{.Agda}.
<!--zh-->
每个数码都属于 `K`{.Agda}。作为可构造集合的数码，与层级的数码有相同的底层集合 (`numeralL-fst`{.Agda})，而后者属于 `lam`{.Agda}。
<!--ja-->
すべての数項は `K`{.Agda} に属する。構成可能集合としての数項は、階層の数項と同じ基礎となる集合をもち (`numeralL-fst`{.Agda})、階層の数項は `lam`{.Agda} に属する。
<!--/-->

```agda
    num∈K : (k : ℕ) → # k ∈ᵗ K
    num∈K k = subst (λ u → u ∈ᵗ K) (numeralL-fst k) (B.num∈λ k)
```

<!--en-->
The witnesses are as follows. The set `aS`{.Agda} is the stage at `p`{.Agda}, `pS`{.Agda} is `p`{.Agda} with its certificate of constructibility, `zS`{.Agda} is the bound `Lset lam`{.Agda}, and `F`{.Agda} is the table of the stages below `p`{.Agda}.
<!--zh-->
见证如下。集合 `aS`{.Agda} 是 `p`{.Agda} 处的[层]{.term-ref #stage}，`pS`{.Agda} 是带可构造性证书的 `p`{.Agda}，`zS`{.Agda} 是界集 `Lset lam`{.Agda}，`F`{.Agda} 是 `p`{.Agda} 之下各[层]{.term-ref #stage}的表。
<!--ja-->
証人は次のとおりである。集合 `aS`{.Agda} は `p`{.Agda} における段階、`pS`{.Agda} は構成可能性の証明書つきの `p`{.Agda}、`zS`{.Agda} は界集合 `Lset lam`{.Agda}、`F`{.Agda} は `p`{.Agda} より下の段階の表である。
<!--/-->

```agda
  aS pS zS F : S
  aS = LsetS p op
  pS = p , At.cL p op
  zS = LsetS lam ord
  F = At.hier p op
```

<!--en-->
The environment `E`{.Agda} of `inner`{.Agda} lists the ten numerals, the table, and then `aS`{.Agda}, `pS`{.Agda} and `zS`{.Agda}.
<!--zh-->
`inner`{.Agda} 的环境 `E`{.Agda} 依次列出十个数码、表，然后是 `aS`{.Agda}、`pS`{.Agda}、`zS`{.Agda}。
<!--ja-->
`inner`{.Agda} の環境 `E`{.Agda} は、十個の数項、表、続いて `aS`{.Agda}、`pS`{.Agda}、`zS`{.Agda} を並べる。
<!--/-->

```agda
  E : Vec S 14
  E = nn 0 ∷ nn 1 ∷ nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9
    ∷ F ∷ aS ∷ pS ∷ zS ∷ []
```

<!--en-->
The ten tag positions hold the numerals by definition, so each tag is `refl`{.Agda}. The cases for positions 0 to 3 come first.
<!--zh-->
十个标签位置按定义保存数码，所以每个标签都是 `refl`{.Agda}。先是位置 0 到 3 的情形。
<!--ja-->
十個のタグの位置は定義により数項を保持するので、各タグは `refl`{.Agda} である。まず位置 0 から 3 の場合を示す。
<!--/-->

```agda
  tg : Tags E N14
  tg zero = refl
  tg (suc zero) = refl
  tg (suc (suc zero)) = refl
  tg (suc (suc (suc zero))) = refl
```

<!--en-->
The cases for positions 4 to 8.
<!--zh-->
位置 4 到 8 的情形。
<!--ja-->
位置 4 から 8 の場合。
<!--/-->

```agda
  tg (suc (suc (suc (suc zero)))) = refl
  tg (suc (suc (suc (suc (suc zero))))) = refl
  tg (suc (suc (suc (suc (suc (suc zero)))))) = refl
  tg (suc (suc (suc (suc (suc (suc (suc zero))))))) = refl
  tg (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))) = refl
```

<!--en-->
The case for position 9.
<!--zh-->
位置 9 的情形。
<!--ja-->
位置 9 の場合。
<!--/-->

```agda
  tg (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))) = refl
```

<!--en-->
The bound supplies the witnesses below `p`{.Agda}. For `c`{.Agda} below `p`{.Agda}, the adequate stage `lam`{.Agda} puts the table, the set of keys and the tower of the stage at `c`{.Agda} into `K`{.Agda}. The next stage `Lset (sucV c)`{.Agda} belongs to `K`{.Agda} by closure under successor.
<!--zh-->
界集提供 `p`{.Agda} 之下的见证。对 `p`{.Agda} 之下的 `c`{.Agda}，充分层 `lam`{.Agda} 把 `c`{.Agda} 处[层]{.term-ref #stage}的表、键之集和环境塔放进 `K`{.Agda}。下一[层]{.term-ref #stage} `Lset (sucV c)`{.Agda} 因对后继封闭而属于 `K`{.Agda}。
<!--ja-->
界集合は `p`{.Agda} より下の証人を供給する。`p`{.Agda} より下の `c`{.Agda} について、十分な段階 `lam`{.Agda} が、`c`{.Agda} における段階の表、鍵の集合、塔を `K`{.Agda} に置く。次の段階 `Lset (sucV c)`{.Agda} は、後者についての閉性により `K`{.Agda} に属する。
<!--/-->

```agda
  sup : (c : V♯) (oc : IsOrd c) → c ∈ᵗ p → Supply K c oc
  sup c oc c∈ = w .snd .snd .fst , ( w .snd .fst , ( w .snd .snd .snd , Lset∈K (sucV c) (succ c c∈λ) ))
    where
```

<!--en-->
The ordinal `c`{.Agda} lies in `lam`{.Agda}, and the adequate stage `lam`{.Agda} gives the witness sets `w`{.Agda} of `c`{.Agda}.
<!--zh-->
序数 `c`{.Agda} 属于 `lam`{.Agda}，充分层 `lam`{.Agda} 给出 `c`{.Agda} 的见证集合 `w`{.Agda}。
<!--ja-->
順序数 `c`{.Agda} は `lam`{.Agda} に属し、十分な段階 `lam`{.Agda} が `c`{.Agda} の証人の集合 `w`{.Agda} を与える。
<!--/-->

```agda
    c∈λ : c ∈ᵗ lam
    c∈λ = tr p c p∈λ c∈
    w = wit c c∈λ oc
```

<!--en-->
The numerals are pinned (`pins-in`{.Agda}, with the tags), and the hierarchy formula holds by `hier-complete`{.Agda}. Its hypotheses are the ordinal property of `p`{.Agda}, the equation `refl`{.Agda} that the set `aS`{.Agda} is the stage at `p`{.Agda}, the correctness `hierL-spec`{.Agda} of the table up to `p`{.Agda}, and the supply `sup`{.Agda}. Together they give the satisfaction `hm`{.Agda} of `inner`{.Agda} at `E`{.Agda}.
<!--zh-->
数码被固定 (`pins-in`{.Agda}，用到标签)，层级公式由 `hier-complete`{.Agda} 成立。它的假设是 `p`{.Agda} 的序数性质、说集合 `aS`{.Agda} 是 `p`{.Agda} 处[层]{.term-ref #stage}的等式 `refl`{.Agda}、表直到 `p`{.Agda} 的正确性 `hierL-spec`{.Agda}，以及供给 `sup`{.Agda}。合起来给出 `inner`{.Agda} 在 `E`{.Agda} 处的满足关系 `hm`{.Agda}。
<!--ja-->
数項は固定され (`pins-in`{.Agda}、タグを用いる)、階層の論理式は `hier-complete`{.Agda} により成り立つ。その仮定は、`p`{.Agda} が順序数であること、集合 `aS`{.Agda} が `p`{.Agda} における段階であるという等式 `refl`{.Agda}、表の `p`{.Agda} までの正しさ `hierL-spec`{.Agda}、供給 `sup`{.Agda} である。これらから `inner`{.Agda} の `E`{.Agda} での充足関係 `hm`{.Agda} が得られる。
<!--/-->

```agda
  hm : ⟨ E ⊨ inner ⟩♯
  hm = inner-in E (PinsRead.pins-in N14 E tg)
         (HierRead.hier-complete aa pp ff zz N14 E tg op refl (hierL-spec p (At.cL p op) op) sup)
```

<!--en-->
The table `F`{.Agda} belongs to the bound, as the first witness set that the adequate stage `lam`{.Agda} provides at `p`{.Agda}.
<!--zh-->
表 `F`{.Agda} 属于界集，它是充分层 `lam`{.Agda} 在 `p`{.Agda} 处提供的第一个见证集合。
<!--ja-->
表 `F`{.Agda} は界集合に属する。これは十分な段階 `lam`{.Agda} が `p`{.Agda} において与える第一の証人の集合である。
<!--/-->

```agda
  FK : F .fst ∈ᵗ K
  FK = wit p p∈λ op .fst
```

<!--en-->
The satisfaction of `three`{.Agda} is built from the outside inwards by eleven applications of `wrap-in`{.Agda}. The first supplies the table `F`{.Agda}, a member of the bound by `FK`{.Agda}, and each of the following supplies one numeral, a member of the bound by `num∈K`{.Agda}, beginning with the numeral 9 and the numeral 8.
<!--zh-->
`three`{.Agda} 的满足关系由外向内，用十一次 `wrap-in`{.Agda} 构造。第一次提供表 `F`{.Agda}，它由 `FK`{.Agda} 是界集的成员；其后每次提供一个数码，它由 `num∈K`{.Agda} 是界集的成员，先是数码 9 和数码 8。
<!--ja-->
`three`{.Agda} の充足関係は、外側から内側へ、`wrap-in`{.Agda} を十一回適用して作る。最初は表 `F`{.Agda} を供給し、これは `FK`{.Agda} により界集合の要素である。続く各回は一つの数項を供給し、それは `num∈K`{.Agda} により界集合の要素である。まず数項 9 と数項 8 である。
<!--/-->

```agda
  h3 : ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ three ⟩♯
  h3 =
    wrap-in s4 (aS ∷ pS ∷ zS ∷ []) F FK (
    wrap-in s5 (F ∷ aS ∷ pS ∷ zS ∷ []) (nn 9) (num∈K 9) (
    wrap-in s6 (nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 8) (num∈K 8) (
```

<!--en-->
The numerals 7 down to 3 follow.
<!--zh-->
接着是数码 7 到 3。
<!--ja-->
続いて数項 7 から 3 である。
<!--/-->

```agda
    wrap-in s7 (nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 7) (num∈K 7) (
    wrap-in s8 (nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 6) (num∈K 6) (
    wrap-in s9 (nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 5) (num∈K 5) (
    wrap-in s10 (nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 4) (num∈K 4) (
    wrap-in s11 (nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 3) (num∈K 3) (
```

<!--en-->
The numerals 2 and 1 follow, and the innermost application supplies the numeral 0 together with the satisfaction `hm`{.Agda} of `inner`{.Agda}.
<!--zh-->
接着是数码 2 和 1，最内层的一次提供数码 0，连同 `inner`{.Agda} 的满足关系 `hm`{.Agda}。
<!--ja-->
続いて数項 2 と 1 であり、最も内側の適用が数項 0 と `inner`{.Agda} の充足関係 `hm`{.Agda} を供給する。
<!--/-->

```agda
    wrap-in s12 (nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 2) (num∈K 2) (
    wrap-in s13 (nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 1) (num∈K 1) (
    wrap-in inner (nn 1 ∷ nn 2 ∷ nn 3 ∷ nn 4 ∷ nn 5 ∷ nn 6 ∷ nn 7 ∷ nn 8 ∷ nn 9 ∷ F ∷ aS ∷ pS ∷ zS ∷ []) (nn 0) (num∈K 0)
      hm))))))))))
```

<!--en-->
By `Cnt.erase-inv`{.Agda}, the satisfaction of `three`{.Agda} is a satisfaction of the embedded erased formula.
<!--zh-->
由 `Cnt.erase-inv`{.Agda}，`three`{.Agda} 的满足关系就是嵌入后的擦除公式的满足关系。
<!--ja-->
`Cnt.erase-inv`{.Agda} により、`three`{.Agda} の充足関係は、埋め込まれた消去後の論理式の充足関係である。
<!--/-->

```agda
  hφ : ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ embed erased ⟩♯
  hφ = subst (λ ψ → ⟨ (aS ∷ pS ∷ zS ∷ []) ⊨ ψ ⟩♯) (sym (Cnt.erase-inv three count-three)) h3
```

<!--en-->
**Lemma** (`complete`{.Agda}) The stage description holds of `Lset p`{.Agda}, `p`{.Agda} and `Lset lam`{.Agda}. **Proof** The ordinal part is `ord-in`{.Agda}, the erased part is `hφ`{.Agda}, and `read`{.Agda} turns satisfaction in the constructible universe into satisfaction in the hierarchy.
<!--zh-->
**引理** (`complete`{.Agda}) [层]{.term-ref #stage}描述对 `Lset p`{.Agda}、`p`{.Agda} 与 `Lset lam`{.Agda} 成立。**证明** 序数部分是 `ord-in`{.Agda}，擦除部分是 `hφ`{.Agda}，`read`{.Agda} 把可构造宇宙中的满足关系变成层级中的满足关系。
<!--ja-->
**補題** (`complete`{.Agda}) 段階の記述は `Lset p`{.Agda}、`p`{.Agda}、`Lset lam`{.Agda} について成り立つ。**証明** 順序数の部分は `ord-in`{.Agda}、消去された部分は `hφ`{.Agda} であり、`read`{.Agda} が構成可能宇宙での充足関係を階層での充足関係に変える。
<!--/-->

```agda
  complete : ⟨ (Lset p ∷ p ∷ Lset lam ∷ []) ⊨ₚ stageFo ⟩♯
  complete = subst ⟨_⟩♯ (read Δ₀-stageFo (aS ∷ pS ∷ zS ∷ [])) (ord-in aS pS zS op , hφ)
```

</div>
</details>

<!--en-->
**Theorem** (`stage-complete`{.Agda}) Let `γ`{.Agda} be an adequate stage and `p`{.Agda} an ordinal in `γ`{.Agda}. Then `stageFo`{.Agda} holds of `Lset p`{.Agda}, `p`{.Agda} and the bound `Lset γ`{.Agda}.
<!--zh-->
**定理** (`stage-complete`{.Agda}) 设 `γ`{.Agda} 是充分层，`p`{.Agda} 是 `γ`{.Agda} 中的序数。则 `stageFo`{.Agda} 对 `Lset p`{.Agda}、`p`{.Agda} 与界集 `Lset γ`{.Agda} 成立。
<!--ja-->
**定理** (`stage-complete`{.Agda}) `γ`{.Agda} を十分な段階とし、`p`{.Agda} を `γ`{.Agda} の順序数とする。このとき `stageFo`{.Agda} は `Lset p`{.Agda}、`p`{.Agda}、界集合 `Lset γ`{.Agda} について成り立つ。
<!--/-->

```agda
stage-complete : (γ : V♯) → Adequate γ → (p : V♯) → IsOrd p → p ∈ᵗ γ
               → ⟨ (Lset p ∷ p ∷ Lset γ ∷ []) ⊨ₚ stageFo ⟩♯
stage-complete γ ad p op p∈ = Complete.complete γ ad p op p∈
```

<!--en-->
## Recap

A bounded formula `stageFo`{.Agda} recognizes the stage relation. It says that `p`{.Agda} is an ordinal and that, for some table of the stages below `p`{.Agda} and the ten numerals, all in the bound `z`{.Agda}, the set `a`{.Agda} is the union of the definable power sets of the recorded stages. The formula is built from the descriptions of one step, of a table of steps and of the numerals, and each description has read lemmas in both directions. It is sound for constructible sets (`stage-sound`{.Agda}), and it is complete inside an adequate stage, which supplies a bound containing the witnesses of every stage below it (`stage-complete`{.Agda}). Elementarity cannot transport the operation `Lset`{.Agda}, but it can transport this formula. The next chapter uses it to carry the stage relation through the Mostowski collapse.
<!--zh-->
## 小结

有界公式 `stageFo`{.Agda} 识别[层]{.term-ref #stage}关系。它说 `p`{.Agda} 是序数，并且对 `p`{.Agda} 之下各[层]{.term-ref #stage}的某张表和十个数码 (全都在界集 `z`{.Agda} 中)，集合 `a`{.Agda} 是所记录的各[层]{.term-ref #stage}的可定义幂集的并。公式由一步、多步的表和数码的描述构成，每个描述都有两个方向的读引理。它对可构造集合是可靠的 (`stage-sound`{.Agda})，在充分层内是完备的 (`stage-complete`{.Agda})，充分层提供的界集含有其下每个[层]{.term-ref #stage}的见证。初等性不能搬运运算 `Lset`{.Agda}，却可以搬运这条公式。下一章用它把[层]{.term-ref #stage}关系沿 Mostowski 塌缩搬运过去。
<!--ja-->
## まとめ

有界論理式 `stageFo`{.Agda} は段階の関係を認識する。それは、`p`{.Agda} が順序数であり、`p`{.Agda} より下の段階のある表と十個の数項 (すべて界集合 `z`{.Agda} に属する) について、集合 `a`{.Agda} が記録された段階の定義可能冪集合の和であることを述べる。論理式は、一歩、歩の表、数項の記述から作られ、各記述には両方向の読み補題がある。この論理式は構成可能集合について健全であり (`stage-sound`{.Agda})、十分な段階の内部で完全である (`stage-complete`{.Agda})。十分な段階は、その下のすべての段階の証人を含む界集合を供給する。初等性は演算 `Lset`{.Agda} を運べないが、この論理式なら運べる。次の章はこれを用いて、段階の関係を Mostowski 崩壊を通して移す。
<!--/-->
