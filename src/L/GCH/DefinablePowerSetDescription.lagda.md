```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A Δ₀ description of the definable power set
<!--zh-->
# 可定义幂集的 Δ₀ 描述
<!--ja-->
# 定義可能冪集合の Δ₀ 記述
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter describes by a bounded formula the definable power set of a constructible stage, the collection of its subsets that are first-order definable over it with parameters from it (`𝒟ₒ`{.Agda}), and proves the description correct in both directions (`def-sound`{.Agda} and `def-complete`{.Agda}) relative to the description of the satisfaction table. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章用有界公式描述可构造[层]{.term-ref #stage}的可定义幂集，即该[层]{.term-ref #stage}中在其上以其元素为参数一阶可定义的全部子集 (`𝒟ₒ`{.Agda})，并相对于满足关系表的描述，证明该描述在两个方向上都正确 (`def-sound`{.Agda} 与 `def-complete`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、構成可能段階の定義可能冪集合、すなわちその段階の要素をパラメータとして一階定義可能な部分集合全体 (`𝒟ₒ`{.Agda}) を有界論理式で記述し、充足関係表の記述に相対して、この記述が両方向で正しいことを証明する (`def-sound`{.Agda} と `def-complete`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.GCH.DefinablePowerSetDescription {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import V.Description using ( NullResizing→Description )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-∧; δ-⇒; δ-∀∈; δ-∃∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality; recPath )
open import V.Presentation {ℓ} Ω♯r using ( ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( #_ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv; _⊨_ )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; container )
open import L.Coding.SatisfactionBridge {ℓ} (NullResizing→Description nr) Ω♯r using ( asConst; defSet-Sat )
open import L.Coding.DefinablePowerSet {ℓ} (NullResizing→Description nr) Ω♯r using ( envOne )
open import L.Coding.CodeSet {ℓ} (NullResizing→Description nr) Ω♯r using ( keyS; key∈AllCodes )
open import L.Coding.UniformSatisfaction {ℓ} (NullResizing→Description nr) Ω♯r using ( module Table; val-at )
open import L.Coding.Satisfaction {ℓ} (NullResizing→Description nr) Ω♯r using ( Sat )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sh; i0; i1; i3; i6 )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( f0; f1; down; sndEx; sndAll; sndEx-out; sndAll-in; fillSnd; useSnd; pr-out; pr-in; sndS
  ; Δ₀-prAtL; Δ₀-sndEx; Δ₀-sndAll )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ω♯r using ( module Alphabet )
open import L.GCH.SatisfactionDescription {ℓ} nr Ω♯r using ( satAt; module SatRead; module Match )
```

<!--en-->
## The setting

The definable power set `𝒟ₒ W`{.Agda} of a set `W`{.Agda} consists of the subsets of `W`{.Agda} that some first-order formula defines in the structure on `W`{.Agda}, with parameters from `W`{.Agda}. It is smaller than the full power set, and it is the operation that builds each successor stage of the constructible hierarchy from the stage before. A bounded formula cannot quantify over all formulas, but it does not have to. The preceding chapter provides a set of keys and a table that list the formulas of one variable together with their satisfaction sets, and the task is to say, using only these, that a candidate set `v`{.Agda} has as members exactly the subsets of `W`{.Agda} cut out by the satisfaction sets that the table records at keys of arity one.

The formula `defAt`{.Agda} does this with two clauses. The membership clause says that every member of `v`{.Agda} is cut out of `w`{.Agda} by the value recorded at some key of arity one. The covering clause says that, for every key of arity one, the value recorded there cuts out some member of `v`{.Agda}. Together with `satAt`{.Agda}, `defAt`{.Agda} holds exactly when the position `v`{.Agda} holds `𝒟ₒ W`{.Agda}, and the chapter proves the two directions of this statement (`def-sound`{.Agda} and `def-complete`{.Agda}).

As in the preceding chapter, the data sit at positions of an environment `γ`{.Agda}: the candidate output at `v`{.Agda}, the carrier at `w`{.Agda}, the table at `T`{.Agda}, the set of keys at `C`{.Agda}, the tower at `E`{.Agda}, and the ten tag positions `N`{.Agda} (`Tags`{.Agda}). The tag zero is the index of the only entry of an environment of one variable, and the tag one is the arity of the formulas considered. The notation `S`{.Agda}, `x ∈ᵗ y`{.Agda} and `γ ⊨ φ`{.Agda} is the same as before.
<!--zh-->
## 设定

集合 `W`{.Agda} 的可定义幂集 `𝒟ₒ W`{.Agda} 由 `W`{.Agda} 的这样一些子集组成：它们在 `W`{.Agda} 上的结构中，可由以 `W`{.Agda} 的元素为参数的某条一阶公式定义。它比完整的幂集小，而可构造层级的每个后继[层]{.term-ref #stage}，正是由前一[层]{.term-ref #stage}借这个算子构造出来的。有界公式不能对全体公式量化，但也不必这样做。前一章提供了一个键集和一张表，列出了一个变元的公式及其满足关系集，现在的任务是只用这些来说明：候选集合 `v`{.Agda} 的成员恰是由表在元数为一的键处记录的满足关系集从 `W`{.Agda} 中截出的子集。

公式 `defAt`{.Agda} 用两条子句完成这件事。成员子句说，`v`{.Agda} 的每个成员都由某个元数为一的键处记录的取值从 `w`{.Agda} 中截出。覆盖子句说，对每个元数为一的键，那里记录的取值都截出 `v`{.Agda} 的某个成员。在有 `satAt`{.Agda} 的前提下，`defAt`{.Agda} 成立当且仅当位置 `v`{.Agda} 保存 `𝒟ₒ W`{.Agda}，本章证明这一陈述的两个方向 (`def-sound`{.Agda} 与 `def-complete`{.Agda})。

和前一章一样，数据保存在环境 `γ`{.Agda} 的各位置上：候选的输出在 `v`{.Agda}，载体在 `w`{.Agda}，表在 `T`{.Agda}，键集在 `C`{.Agda}，塔在 `E`{.Agda}，另有十个标签位置 `N`{.Agda} (`Tags`{.Agda})。标签零是单变元环境唯一条目的下标，标签一是所考虑公式的元数。记号 `S`{.Agda}、`x ∈ᵗ y`{.Agda} 与 `γ ⊨ φ`{.Agda} 同前。
<!--ja-->
## 設定

集合 `W`{.Agda} の定義可能冪集合 `𝒟ₒ W`{.Agda} は、`W`{.Agda} 上の構造において、`W`{.Agda} の要素をパラメータとするある一階の論理式で定義される `W`{.Agda} の部分集合全体からなる。これは完全な冪集合より小さく、構成可能階層の各後者の[段階]{.term-ref #stage}を、一つ前の[段階]{.term-ref #stage}から作る操作である。有界な論理式はすべての論理式にわたって量化できないが、その必要もない。前の章が、一変数の論理式とその充足集合を並べた鍵の集合と表を与えているので、課題はこれだけを用いて次のことを述べることである。候補の集合 `v`{.Agda} の要素は、表がアリティ一の鍵で記録する充足集合によって `W`{.Agda} から切り出される部分集合にちょうど一致する。

論理式 `defAt`{.Agda} は二つの節でこれを行う。帰属の節は、`v`{.Agda} の各要素が、あるアリティ一の鍵で記録された値によって `w`{.Agda} から切り出されることを述べる。被覆の節は、アリティ一の各鍵について、そこで記録された値が `v`{.Agda} のある要素を切り出すことを述べる。`satAt`{.Agda} のもとで、`defAt`{.Agda} が成り立つことは位置 `v`{.Agda} が `𝒟ₒ W`{.Agda} を保持することと同値であり、本章はこの主張の二つの方向を証明する (`def-sound`{.Agda} と `def-complete`{.Agda})。

前の章と同じく、データは環境 `γ`{.Agda} の位置に置かれる。候補の出力は `v`{.Agda}、台は `w`{.Agda}、表は `T`{.Agda}、鍵の集合は `C`{.Agda}、塔は `E`{.Agda}、そして十個のタグの位置 `N`{.Agda} (`Tags`{.Agda}) である。タグ零は一変数の環境の唯一の項目の添字であり、タグ一は考える論理式のアリティである。記法 `S`{.Agda}、`x ∈ᵗ y`{.Agda}、`γ ⊨ φ`{.Agda} は前と同じである。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Cutting a set out by a satisfaction set

An environment of one variable has a single entry, which sits at index zero, and the set that represents it is `envOne`{.Agda}. The first formula recognizes this set. **Construction** (`singleOf`{.Agda}) The formula `singleOf e N0 z`{.Agda} says that the set at `e`{.Agda} has exactly one kind of member, the pair of the numeral at `N0`{.Agda} and the set at `z`{.Agda}. The universal conjunct excludes all other members, since every member of `e`{.Agda} is that pair, and the existential conjunct excludes the empty set, since some member is that pair. Pairs are recognized by `prAtL`{.Agda}.
<!--zh-->
## 用满足关系集截出集合

单变元的环境只有一个条目，位于下标零，表示它的集合是 `envOne`{.Agda}。第一条公式识别这个集合。**构造** (`singleOf`{.Agda}) 公式 `singleOf e N0 z`{.Agda} 说 `e`{.Agda} 处的集合只有一种成员，即 `N0`{.Agda} 处的数码与 `z`{.Agda} 处的集合的有序对。全称合取项排除其他一切成员，因为 `e`{.Agda} 的每个成员都是这个有序对；存在合取项排除空集，因为某个成员是这个有序对。有序对由 `prAtL`{.Agda} 识别。
<!--ja-->
## 充足集合で集合を切り出す

一変数の環境の項目は一つだけで、添字は零にあり、それを表す集合が `envOne`{.Agda} である。最初の論理式はこの集合を認識する。**構成** (`singleOf`{.Agda}) 論理式 `singleOf e N0 z`{.Agda} は、`e`{.Agda} の集合の要素が一種類だけであり、それが `N0`{.Agda} の数項と `z`{.Agda} の集合の順序対であることを述べる。全称の連言肢は、`e`{.Agda} のどの要素もこの対であるとしてそれ以外を排除し、存在の連言肢は、ある要素がこの対であるとして空集合を排除する。対は `prAtL`{.Agda} で認識する。
<!--/-->

```agda
singleOf : ∀ {j} → Fin j → Fin j → Fin j → Formula S j
singleOf e N0 z = ∀̇∈ (var e) (prAtL i0 (sh 1 N0) (sh 1 z)) ∧̇ ∃̇∈ (var e) (prAtL i0 (sh 1 N0) (sh 1 z))
```

<!--en-->
**Lemma** (`Δ₀-singleOf`{.Agda}) The formula `singleOf e N0 z`{.Agda} is bounded. Both of its quantifiers range over the set at `e`{.Agda}, so the certificate is built from the constructors `δ-∀∈`{.Agda} and `δ-∃∈`{.Agda} for bounded quantifiers, `δ-∧`{.Agda} for the conjunction and the certificate `Δ₀-prAtL`{.Agda} of the pair atom. The certificates of the larger formulas below are assembled in the same way, one constructor for each connective or bounded quantifier, so no formula of this chapter has to be traversed by a decision procedure.
<!--zh-->
**引理** (`Δ₀-singleOf`{.Agda}) 公式 `singleOf e N0 z`{.Agda} 是有界的。它的两个量词都取遍 `e`{.Agda} 处的集合，所以证书由有界量词的构造子 `δ-∀∈`{.Agda} 与 `δ-∃∈`{.Agda}、合取的构造子 `δ-∧`{.Agda} 以及有序对原子的证书 `Δ₀-prAtL`{.Agda} 构成。下面那些更大的公式的证书也这样组装，每个联结词或有界量词对应一个构造子，所以本章没有哪条公式需要由判定程序遍历。
<!--ja-->
**補題** (`Δ₀-singleOf`{.Agda}) 論理式 `singleOf e N0 z`{.Agda} は有界である。二つの量化子はどちらも `e`{.Agda} の集合の上を走るので、証明書は有界量化子の構成子 `δ-∀∈`{.Agda} と `δ-∃∈`{.Agda}、連言の構成子 `δ-∧`{.Agda}、順序対の原子の証明書 `Δ₀-prAtL`{.Agda} から作られる。以下のより大きな論理式の証明書も同じように、結合子や有界量化子ごとに一つの構成子を使って組み立てる。そのため本章のどの論理式も、判定の手続きでたどる必要がない。
<!--/-->

```agda
Δ₀-singleOf : ∀ {j} (e N0 z : Fin j) → Δ₀ (singleOf e N0 z)
Δ₀-singleOf e N0 z = δ-∧ (δ-∀∈ (Δ₀-prAtL i0 (sh 1 N0) (sh 1 z))) (δ-∃∈ (Δ₀-prAtL i0 (sh 1 N0) (sh 1 z)))
```

<!--en-->
**Construction** (`definesB`{.Agda}) The formula `definesB x w y N0`{.Agda} says that the set at `x`{.Agda} is cut out of the set at `w`{.Agda} by the set at `y`{.Agda}. The set `y`{.Agda} plays the role of a satisfaction set of a formula of one variable, whose members are environments, so a member `z`{.Agda} of `w`{.Agda} is selected when its one-entry environment is in `y`{.Agda}, which is the bounded existential over `y`{.Agda} with `singleOf`{.Agda}. The first conjunct says that every member of `x`{.Agda} lies in `w`{.Agda} and is selected. The second says that every member of `w`{.Agda} that is selected lies in `x`{.Agda}. Each bounded quantifier shifts the positions of the outer sets by `sh`{.Agda}.
<!--zh-->
**构造** (`definesB`{.Agda}) 公式 `definesB x w y N0`{.Agda} 说 `x`{.Agda} 处的集合由 `y`{.Agda} 处的集合从 `w`{.Agda} 处的集合中截出。集合 `y`{.Agda} 扮演一个单变元公式的满足关系集的角色，它的成员是环境，所以当 `w`{.Agda} 的成员 `z`{.Agda} 的单条目环境属于 `y`{.Agda} 时，`z`{.Agda} 被选中，这就是借助 `singleOf`{.Agda} 对 `y`{.Agda} 所作的有界存在量词。第一个合取项说 `x`{.Agda} 的每个成员都属于 `w`{.Agda} 且被选中，第二个说 `w`{.Agda} 中每个被选中的成员都属于 `x`{.Agda}。每个有界量词都用 `sh`{.Agda} 移动外层集合的位置。
<!--ja-->
**構成** (`definesB`{.Agda}) 論理式 `definesB x w y N0`{.Agda} は、`x`{.Agda} の集合が `y`{.Agda} の集合によって `w`{.Agda} の集合から切り出されることを述べる。集合 `y`{.Agda} は一変数の論理式の充足集合の役を果たし、その要素は環境である。そこで `w`{.Agda} の要素 `z`{.Agda} は、その一項目の環境が `y`{.Agda} に属するときに選ばれる。これは `singleOf`{.Agda} による `y`{.Agda} 上の有界存在量化子である。第一の連言肢は、`x`{.Agda} のどの要素も `w`{.Agda} に属して選ばれることを述べ、第二の連言肢は、`w`{.Agda} の要素で選ばれるものはどれも `x`{.Agda} に属することを述べる。各有界量化子は、外側の集合の位置を `sh`{.Agda} でずらす。
<!--/-->

```agda
definesB : ∀ {j} → Fin j → Fin j → Fin j → Fin j → Formula S j
definesB x w y N0 =
    ∀̇∈ (var x) ((var i0 ∈̇ var (sh 1 w)) ∧̇ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1))
  ∧̇ ∀̇∈ (var w) (∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⇒̇ (var i0 ∈̇ var (sh 1 x)))
```

<!--en-->
**Lemma** (`Δ₀-definesB`{.Agda}) The formula `definesB x w y N0`{.Agda} is bounded. Its outer quantifiers range over the sets at `x`{.Agda} and `w`{.Agda}, its inner existentials over the set at `y`{.Agda}, and its atoms are memberships, certified by `δ-∈`{.Agda}. The two occurrences of `singleOf`{.Agda} sit under two binders and receive `Δ₀-singleOf`{.Agda} at the shifted positions.
<!--zh-->
**引理** (`Δ₀-definesB`{.Agda}) 公式 `definesB x w y N0`{.Agda} 是有界的。它的外层量词取遍 `x`{.Agda} 与 `w`{.Agda} 处的集合，内层存在量词取遍 `y`{.Agda} 处的集合，原子公式都是成员关系，由 `δ-∈`{.Agda} 证明。`singleOf`{.Agda} 的两次出现都位于两个约束子之下，在移动后的位置上取得 `Δ₀-singleOf`{.Agda}。
<!--ja-->
**補題** (`Δ₀-definesB`{.Agda}) 論理式 `definesB x w y N0`{.Agda} は有界である。外側の量化子は `x`{.Agda} と `w`{.Agda} の集合の上を、内側の存在量化子は `y`{.Agda} の集合の上を走り、原子論理式は帰属であって `δ-∈`{.Agda} で証明される。`singleOf`{.Agda} の二つの出現はどちらも二つの束縛子の下にあり、ずらした位置で `Δ₀-singleOf`{.Agda} を受け取る。
<!--/-->

```agda
Δ₀-definesB : ∀ {j} (x w y N0 : Fin j) → Δ₀ (definesB x w y N0)
Δ₀-definesB x w y N0 =
  δ-∧ (δ-∀∈ (δ-∧ δ-∈ (δ-∃∈ (Δ₀-singleOf i0 (sh 2 N0) i1))))
      (δ-∀∈ (δ-⇒ (δ-∃∈ (Δ₀-singleOf i0 (sh 2 N0) i1)) δ-∈))
```

<!--en-->
## Membership and covering

The satisfaction sets of formulas are recorded in the table, at keys. A key is the pair of an arity and the code of a formula, and a table entry is the pair of a key and its value, so reading them takes pair splitting. **Construction** (`memAt`{.Agda}) The membership clause says that every member `x`{.Agda} of `v`{.Agda} has a key `c`{.Agda} in the set of keys, which `sndEx`{.Agda} splits as the numeral one at `N f1`{.Agda} paired with some code, and a table entry that pairs `c`{.Agda} with a value `y`{.Agda}, such that `definesB`{.Agda} holds for `x`{.Agda}, `w`{.Agda} and `y`{.Agda}. Every quantifier ranges over a set that is already present: the members of `v`{.Agda}, the keys, the entries of the table and the containers of pairs.
<!--zh-->
## 成员与覆盖

公式的满足关系集记录在表中，位于键处。键是元数与公式的码所成的有序对，表的条目是键与它的取值所成的有序对，所以读取它们需要拆开有序对。**构造** (`memAt`{.Agda}) 成员子句说，`v`{.Agda} 的每个成员 `x`{.Agda} 都有键集中的一个键 `c`{.Agda}，`sndEx`{.Agda} 把它拆成 `N f1`{.Agda} 处的数码一与某个码的有序对，还有一个把 `c`{.Agda} 与取值 `y`{.Agda} 配成对的表条目，并使 `definesB`{.Agda} 对 `x`{.Agda}、`w`{.Agda}、`y`{.Agda} 成立。每个量词都取遍已经存在的集合：`v`{.Agda} 的成员、键、表的条目以及有序对的容器。
<!--ja-->
## 帰属と被覆

論理式の充足集合は、表の鍵のところに記録されている。鍵はアリティと論理式の符号の順序対であり、表の項目は鍵とその値の順序対なので、これらを読むには対を分解する必要がある。**構成** (`memAt`{.Agda}) 帰属の節は、`v`{.Agda} の各要素 `x`{.Agda} について、鍵の集合の鍵 `c`{.Agda} (`sndEx`{.Agda} が `N f1`{.Agda} の数項一とある符号の対に分ける) と、`c`{.Agda} を値 `y`{.Agda} と対にする表の項目があり、`x`{.Agda}、`w`{.Agda}、`y`{.Agda} について `definesB`{.Agda} が成り立つことを述べる。すべての量化子は、すでに存在する集合の上を走る。`v`{.Agda} の要素、鍵、表の項目、対の容器である。
<!--/-->

```agda
memAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
memAt v w T C N =
  ∀̇∈ (var v) (∃̇∈ (var (sh 1 C)) (sndEx i0 (sh 2 (N f1))
    (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))))))
```

<!--en-->
**Lemma** (`Δ₀-memAt`{.Agda}) The membership clause is bounded. The certificate follows the formula from the outside in: `δ-∀∈`{.Agda} for the members of `v`{.Agda}, `δ-∃∈`{.Agda} for the keys, `Δ₀-sndEx`{.Agda} for the splitting of the key, `δ-∃∈`{.Agda} for the entries of the table, `Δ₀-sndEx`{.Agda} again for the splitting of the entry, and `Δ₀-definesB`{.Agda} for the body.
<!--zh-->
**引理** (`Δ₀-memAt`{.Agda}) 成员子句是有界的。证书由外向内跟随公式：`v`{.Agda} 的成员用 `δ-∀∈`{.Agda}，键用 `δ-∃∈`{.Agda}，拆开键用 `Δ₀-sndEx`{.Agda}，表的条目用 `δ-∃∈`{.Agda}，拆开条目再用 `Δ₀-sndEx`{.Agda}，公式体则用 `Δ₀-definesB`{.Agda}。
<!--ja-->
**補題** (`Δ₀-memAt`{.Agda}) 帰属の節は有界である。証明書は論理式を外側から内側へたどる。`v`{.Agda} の要素には `δ-∀∈`{.Agda}、鍵には `δ-∃∈`{.Agda}、鍵の分解には `Δ₀-sndEx`{.Agda}、表の項目には `δ-∃∈`{.Agda}、項目の分解には再び `Δ₀-sndEx`{.Agda}、本体には `Δ₀-definesB`{.Agda} を用いる。
<!--/-->

```agda
Δ₀-memAt : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) → Δ₀ (memAt v w T C N)
Δ₀-memAt v w T C N =
  δ-∀∈ (δ-∃∈ (Δ₀-sndEx i0 (sh 2 (N f1))
    (δ-∃∈ (Δ₀-sndEx i0 i3 (Δ₀-definesB i6 (sh 7 w) i0 (sh 7 (N f0)))))))
```

<!--en-->
**Construction** (`allAt`{.Agda}) The covering clause runs in the converse direction. For every key `c`{.Agda} in the set of keys that `sndAll`{.Agda} splits as the numeral one paired with some code, there is a table entry pairing `c`{.Agda} with a value `y`{.Agda}, and a member `x`{.Agda} of `v`{.Agda} such that `definesB`{.Agda} holds for `x`{.Agda}, `w`{.Agda}, `y`{.Agda}. So every arity-one key contributes its cut-out set to `v`{.Agda}. That such keys are the keys of formulas of one variable is a fact about the set of keys, which `satAt`{.Agda} supplies later.
<!--zh-->
**构造** (`allAt`{.Agda}) 覆盖子句沿相反的方向进行。对键集中的每个键 `c`{.Agda}，只要 `sndAll`{.Agda} 把它拆成数码一与某个码的有序对，就有一个把 `c`{.Agda} 与取值 `y`{.Agda} 配成对的表条目，以及 `v`{.Agda} 的一个成员 `x`{.Agda}，使 `definesB`{.Agda} 对 `x`{.Agda}、`w`{.Agda}、`y`{.Agda} 成立。所以每个元数为一的键都为 `v`{.Agda} 贡献它所截出的集合。这样的键是单变元公式的键，这是关于键集的事实，由 `satAt`{.Agda} 在后面供给。
<!--ja-->
**構成** (`allAt`{.Agda}) 被覆の節は逆向きに進む。鍵の集合の各鍵 `c`{.Agda} について、`sndAll`{.Agda} が数項一とある符号の対に分けるなら、`c`{.Agda} を値 `y`{.Agda} と対にする表の項目と、`v`{.Agda} の要素 `x`{.Agda} があって、`x`{.Agda}、`w`{.Agda}、`y`{.Agda} について `definesB`{.Agda} が成り立つ。したがって、アリティ一の鍵はそれぞれ、自分が切り出す集合を `v`{.Agda} に寄与する。そのような鍵が一変数の論理式の鍵であることは鍵の集合についての事実であり、後で `satAt`{.Agda} が供給する。
<!--/-->

```agda
allAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
allAt v w T C N =
  ∀̇∈ (var C) (sndAll i0 (sh 1 (N f1))
    (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))))))
```

<!--en-->
**Lemma** (`Δ₀-allAt`{.Agda}) The covering clause is bounded, by the same kind of certificate: `δ-∀∈`{.Agda} for the keys, `Δ₀-sndAll`{.Agda} for the splitting of the key, `δ-∃∈`{.Agda} and `Δ₀-sndEx`{.Agda} for the entry, `δ-∃∈`{.Agda} for the member of `v`{.Agda}, and `Δ₀-definesB`{.Agda} for the body.
<!--zh-->
**引理** (`Δ₀-allAt`{.Agda}) 覆盖子句是有界的，证书也是同一类：键用 `δ-∀∈`{.Agda}，拆开键用 `Δ₀-sndAll`{.Agda}，条目用 `δ-∃∈`{.Agda} 与 `Δ₀-sndEx`{.Agda}，`v`{.Agda} 的成员用 `δ-∃∈`{.Agda}，公式体用 `Δ₀-definesB`{.Agda}。
<!--ja-->
**補題** (`Δ₀-allAt`{.Agda}) 被覆の節も有界であり、証明書も同じ種類である。鍵には `δ-∀∈`{.Agda}、鍵の分解には `Δ₀-sndAll`{.Agda}、項目には `δ-∃∈`{.Agda} と `Δ₀-sndEx`{.Agda}、`v`{.Agda} の要素には `δ-∃∈`{.Agda}、本体には `Δ₀-definesB`{.Agda} を用いる。
<!--/-->

```agda
Δ₀-allAt : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) → Δ₀ (allAt v w T C N)
Δ₀-allAt v w T C N =
  δ-∀∈ (Δ₀-sndAll i0 (sh 1 (N f1))
    (δ-∃∈ (Δ₀-sndEx i0 i3 (δ-∃∈ (Δ₀-definesB i0 (sh 7 w) i1 (sh 7 (N f0)))))))
```

<!--en-->
**Construction** (`defAt`{.Agda}) The description conjoins the two clauses. By itself it only relates the candidate output to the table and the set of keys. The definition is opaque, so that later arguments use it through the two rules below and not through its long expansion.
<!--zh-->
**构造** (`defAt`{.Agda}) 这条描述把两条子句合取起来。它本身只是把候选的输出同表与键集联系起来。这个定义是不透明的，这样后面的论证就通过下面的两条规则来使用它，而不通过它冗长的展开。
<!--ja-->
**構成** (`defAt`{.Agda}) この記述は二つの節の連言である。それ自体は、候補の出力を表と鍵の集合に関係づけるだけである。定義は opaque であり、後の議論は長い展開ではなく、以下の二つの規則を通してこれを使う。
<!--/-->

```agda
opaque
  defAt : ∀ {m} → Fin m → Fin m → Fin m → Fin m → (Fin 10 → Fin m) → Formula S m
  defAt v w T C N = memAt v w T C N ∧̇ allAt v w T C N
```

<!--en-->
**Lemma** (`defAt-out`{.Agda}) A proof of `defAt`{.Agda} yields the membership clause and the covering clause. The rule is proved in a block that unfolds `defAt`{.Agda}, where it is the identity on proofs.
<!--zh-->
**引理** (`defAt-out`{.Agda}) `defAt`{.Agda} 的证明给出成员子句与覆盖子句。这条规则在展开 `defAt`{.Agda} 的块中证明，在那里它作用于证明是恒等。
<!--ja-->
**補題** (`defAt-out`{.Agda}) `defAt`{.Agda} の証明は、帰属の節と被覆の節を与える。この規則は `defAt`{.Agda} を展開するブロックの中で証明され、そこでは証明の上で恒等である。
<!--/-->

```agda
opaque
  unfolding defAt

  defAt-out : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
            → ⟨ γ ⊨ defAt v w T C N ⟩♯ → ⟨ γ ⊨ memAt v w T C N ⟩♯ × ⟨ γ ⊨ allAt v w T C N ⟩♯
  defAt-out v w T C N γ h = h
```

<!--en-->
**Lemma** (`defAt-in`{.Agda}) Conversely, proofs of the two clauses combine into a proof of `defAt`{.Agda}.
<!--zh-->
**引理** (`defAt-in`{.Agda}) 反过来，两条子句的证明合成 `defAt`{.Agda} 的证明。
<!--ja-->
**補題** (`defAt-in`{.Agda}) 逆に、二つの節の証明は `defAt`{.Agda} の証明に合成される。
<!--/-->

```agda
  defAt-in : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m)
           → ⟨ γ ⊨ memAt v w T C N ⟩♯ → ⟨ γ ⊨ allAt v w T C N ⟩♯ → ⟨ γ ⊨ defAt v w T C N ⟩♯
  defAt-in v w T C N γ h1 h2 = h1 , h2
```

<!--en-->
**Theorem** (`Δ₀-defAt`{.Agda}) The description `defAt`{.Agda} is a Δ₀ formula. Inside the block it is the conjunction of the two clauses, so `δ-∧`{.Agda} combines `Δ₀-memAt`{.Agda} and `Δ₀-allAt`{.Agda}. Like the other certificates, this classifies the shape of the formula only; what the formula says about sets is the content of the rest of the chapter.
<!--zh-->
**定理** (`Δ₀-defAt`{.Agda}) 描述 `defAt`{.Agda} 是 Δ₀ 公式。在这个块中它是两条子句的合取，所以 `δ-∧`{.Agda} 把 `Δ₀-memAt`{.Agda} 与 `Δ₀-allAt`{.Agda} 组合起来。和其他证书一样，这只是对公式形状的分类；公式关于集合说了什么，是本章其余部分的内容。
<!--ja-->
**定理** (`Δ₀-defAt`{.Agda}) 記述 `defAt`{.Agda} は Δ₀ 論理式である。このブロックの中ではそれは二つの節の連言なので、`δ-∧`{.Agda} が `Δ₀-memAt`{.Agda} と `Δ₀-allAt`{.Agda} を組み合わせる。他の証明書と同じく、これは論理式の形を分類するだけである。論理式が集合について何を述べるかは、本章の残りの内容である。
<!--/-->

```agda
  Δ₀-defAt : ∀ {m} (v w T C : Fin m) (N : Fin 10 → Fin m) → Δ₀ (defAt v w T C N)
  Δ₀-defAt v w T C N = δ-∧ (Δ₀-memAt v w T C N) (Δ₀-allAt v w T C N)
```

<!--en-->
## The one-entry environment

The first building block is `singleOf`{.Agda}. Fix the positions `e`{.Agda}, `N0`{.Agda}, `z`{.Agda} of an environment `δ`{.Agda}, and assume that the position `N0`{.Agda} holds the numeral zero. Then the formula should say that the set at `e`{.Agda} is `envOne`{.Agda} of the set at `z`{.Agda}, and the assumption `q0`{.Agda} is what makes the pair in `singleOf`{.Agda} the pair of zero and the value. The two directions are proved in the fold below.
<!--zh-->
## 单条目环境

第一个构件是 `singleOf`{.Agda}。固定环境 `δ`{.Agda} 的位置 `e`{.Agda}、`N0`{.Agda}、`z`{.Agda}，并假设位置 `N0`{.Agda} 保存数码零。于是这条公式应当说：`e`{.Agda} 处的集合是 `z`{.Agda} 处集合的 `envOne`{.Agda}，而假设 `q0`{.Agda} 使 `singleOf`{.Agda} 中的有序对成为零与取值的有序对。两个方向在下面的折叠中证明。
<!--ja-->
## 一項目の環境

最初の部品は `singleOf`{.Agda} である。環境 `δ`{.Agda} の位置 `e`{.Agda}、`N0`{.Agda}、`z`{.Agda} を固定し、位置 `N0`{.Agda} が数項零を保持すると仮定する。すると、この論理式は `e`{.Agda} の集合が `z`{.Agda} の集合の `envOne`{.Agda} であることを述べるはずであり、仮定 `q0`{.Agda} は、`singleOf`{.Agda} の中の対を零と値の対にする。二つの方向は、以下の折りたたみの中で証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (e N0 z : Fin j) (δ : Vec S j) (q0 : (lookup N0 δ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Write `E`{.Agda} and `Z`{.Agda} for the sets at the positions `e`{.Agda} and `z`{.Agda}.
<!--zh-->
记 `e`{.Agda} 与 `z`{.Agda} 位置上的集合为 `E`{.Agda} 与 `Z`{.Agda}。
<!--ja-->
位置 `e`{.Agda} と `z`{.Agda} の集合を `E`{.Agda} と `Z`{.Agda} と書く。
<!--/-->

```agda
  private
    E = (lookup e δ) .fst
    Z = (lookup z δ) .fst
```

<!--en-->
**Lemma** (`singleOf-out`{.Agda}) If the formula `singleOf`{.Agda} is satisfied, then `E`{.Agda} equals `envOne Z`{.Agda}. **Proof** Extensionality reduces the claim to comparing members in both directions, and the satisfaction of `singleOf`{.Agda} is the pair of its two conjuncts, `hall`{.Agda} and `hex`{.Agda}.
<!--zh-->
**引理** (`singleOf-out`{.Agda}) 若公式 `singleOf`{.Agda} 被满足，则 `E`{.Agda} 等于 `envOne Z`{.Agda}。**证明** 外延性把问题归结为在两个方向上比较成员，而 `singleOf`{.Agda} 的满足是它两个合取项 `hall`{.Agda} 与 `hex`{.Agda} 的有序对。
<!--ja-->
**補題** (`singleOf-out`{.Agda}) 論理式 `singleOf`{.Agda} が充足されるなら、`E`{.Agda} は `envOne Z`{.Agda} に等しい。**証明** 外延性により、両方向で要素を比べればよい。`singleOf`{.Agda} の充足は、二つの連言肢 `hall`{.Agda} と `hex`{.Agda} の対である。
<!--/-->

```agda
  singleOf-out : ⟨ δ ⊨ singleOf e N0 z ⟩♯ → E ≡ envOne Z
  singleOf-out (hall , hex) = extensionality E (envOne Z) fwd bwd
    where
```

<!--en-->
Let `y`{.Agda} be a member of `E`{.Agda}. By `hall`{.Agda}, `y`{.Agda} is the pair of the numeral at `N0`{.Agda} and `Z`{.Agda}, which `pr-out`{.Agda} turns into an equation, and `q0`{.Agda} replaces the numeral by `# 0`{.Agda}. So `y`{.Agda} is the only entry of `envOne Z`{.Agda}, at the index zero.
<!--zh-->
设 `y`{.Agda} 是 `E`{.Agda} 的成员。由 `hall`{.Agda}，`y`{.Agda} 是 `N0`{.Agda} 处的数码与 `Z`{.Agda} 的有序对，`pr-out`{.Agda} 把这一点变成等式，`q0`{.Agda} 再把数码换成 `# 0`{.Agda}。所以 `y`{.Agda} 就是 `envOne Z`{.Agda} 的唯一条目，位于下标零。
<!--ja-->
`y`{.Agda} を `E`{.Agda} の要素とする。`hall`{.Agda} により `y`{.Agda} は `N0`{.Agda} の数項と `Z`{.Agda} の対であり、`pr-out`{.Agda} がこれを等式にして、`q0`{.Agda} が数項を `# 0`{.Agda} に置き換える。したがって `y`{.Agda} は `envOne Z`{.Agda} の唯一の項目であり、添字は零である。
<!--/-->

```agda
    fwd : (y : V♯) → y ∈ᵗ E → y ∈ᵗ envOne Z
    fwd y hy = ∣ lift zero , sym (pr-out i0 (sh 1 N0) (sh 1 z) (down (lookup e δ) y hy ∷ δ) (hall (down (lookup e δ) y hy) hy)
                                 ∙ cong (λ a → pr a Z) q0) ∣♯
```

<!--en-->
Conversely, let `y`{.Agda} be a member of `envOne Z`{.Agda}. This membership is a sheaf existential of an index of the one-entry environment together with an equation `qy`{.Agda}. The goal is a membership proposition, so `recΩ`{.Agda} eliminates it, and an index other than zero is impossible, which is the last case. For the index zero, `hex`{.Agda} supplies a member `y'`{.Agda} of `E`{.Agda} that is the pair of the numeral at `N0`{.Agda} and `Z`{.Agda}.
<!--zh-->
反过来，设 `y`{.Agda} 是 `envOne Z`{.Agda} 的成员。这一成员关系是单条目环境的某个下标与等式 `qy`{.Agda} 的层化存在量化。目标是成员关系命题，所以 `recΩ`{.Agda} 消去它，而零以外的下标是不可能的，这就是最后一种情形。对下标零，`hex`{.Agda} 给出 `E`{.Agda} 的一个成员 `y'`{.Agda}，它是 `N0`{.Agda} 处的数码与 `Z`{.Agda} 的有序对。
<!--ja-->
逆に、`y`{.Agda} を `envOne Z`{.Agda} の要素とする。この帰属は、一項目の環境の添字と等式 `qy`{.Agda} についての層化存在量化である。ゴールは帰属の命題なので `recΩ`{.Agda} がそれを除去し、零以外の添字は不可能であり、これが最後の場合である。添字が零のとき、`hex`{.Agda} は `E`{.Agda} の要素 `y'`{.Agda} で、`N0`{.Agda} の数項と `Z`{.Agda} の対であるものを与える。
<!--/-->

```agda
    bwd : (y : V♯) → y ∈ᵗ envOne Z → y ∈ᵗ E
    bwd y = recΩ (y ∈ E)
      (λ { (lift zero , qy) → recΩ (y ∈ E)
        (λ { (y' , (y'∈ , hy')) →
```

<!--en-->
The pair equation of `y'`{.Agda}, the equation `q0`{.Agda} and `qy`{.Agda} compose to an equation between `y'`{.Agda} and `y`{.Agda}, and transporting the membership of `y'`{.Agda} along it puts `y`{.Agda} in `E`{.Agda}.
<!--zh-->
`y'`{.Agda} 的有序对等式、等式 `q0`{.Agda} 与 `qy`{.Agda} 复合成 `y'`{.Agda} 与 `y`{.Agda} 之间的等式，沿它传输 `y'`{.Agda} 的成员关系，就把 `y`{.Agda} 放进 `E`{.Agda}。
<!--ja-->
`y'`{.Agda} の対の等式、`q0`{.Agda}、`qy`{.Agda} を合成すると `y'`{.Agda} と `y`{.Agda} の間の等式が得られ、それに沿って `y'`{.Agda} の帰属を輸送すれば `y`{.Agda} が `E`{.Agda} に入る。
<!--/-->

```agda
          subst (λ u → u ∈ᵗ E)
            (pr-out i0 (sh 1 N0) (sh 1 z) (y' ∷ δ) hy' ∙ cong (λ a → pr a Z) q0 ∙ qy) y'∈ })
```

<!--en-->
The inner elimination is applied to `hex`{.Agda}. The remaining case is the index above zero, which `envOne`{.Agda} does not have, and the pattern is eliminated as absurd.
<!--zh-->
内层的消去作用于 `hex`{.Agda}。剩下的是大于零的下标，`envOne`{.Agda} 没有这样的下标，这个模式作为荒谬情形被消去。
<!--ja-->
内側の除去は `hex`{.Agda} に適用される。残るのは零より大きい添字の場合で、`envOne`{.Agda} にはそのような添字がなく、このパターンは不合理として除かれる。
<!--/-->

```agda
        hex
         ; (lift (suc ()) , _) })
```

<!--en-->
**Lemma** (`singleOf-in`{.Agda}) Conversely, if `E`{.Agda} equals `envOne Z`{.Agda}, then `singleOf`{.Agda} is satisfied. **Proof** We prove the two conjuncts in turn.
<!--zh-->
**引理** (`singleOf-in`{.Agda}) 反过来，若 `E`{.Agda} 等于 `envOne Z`{.Agda}，则 `singleOf`{.Agda} 被满足。**证明** 我们依次证明两个合取项。
<!--ja-->
**補題** (`singleOf-in`{.Agda}) 逆に、`E`{.Agda} が `envOne Z`{.Agda} に等しいなら、`singleOf`{.Agda} は充足される。**証明** 二つの連言肢を順に証明する。
<!--/-->

```agda
  singleOf-in : E ≡ envOne Z → ⟨ δ ⊨ singleOf e N0 z ⟩♯
  singleOf-in q =
```

<!--en-->
For the universal conjunct, take a member `y`{.Agda} of `E`{.Agda}. It is a member of `envOne Z`{.Agda} by the given equation `q`{.Agda}, so `recPath`{.Agda}, the recursion on membership into equations, shows that `y`{.Agda} is the pair of `# 0`{.Agda} and `Z`{.Agda}. The equation `q0`{.Agda} turns it into the pair of the numeral at `N0`{.Agda} and `Z`{.Agda}, and `pr-in`{.Agda} gives the satisfaction of the pair formula.
<!--zh-->
对全称合取项，取 `E`{.Agda} 的成员 `y`{.Agda}。由给定的等式 `q`{.Agda}，它是 `envOne Z`{.Agda} 的成员，所以对成员关系递归并取值于等式的 `recPath`{.Agda} 说明 `y`{.Agda} 是 `# 0`{.Agda} 与 `Z`{.Agda} 的有序对。等式 `q0`{.Agda} 把它变成 `N0`{.Agda} 处的数码与 `Z`{.Agda} 的有序对，`pr-in`{.Agda} 再给出有序对公式的满足。
<!--ja-->
全称の連言肢のために、`E`{.Agda} の要素 `y`{.Agda} を取る。与えられた等式 `q`{.Agda} により `y`{.Agda} は `envOne Z`{.Agda} の要素なので、帰属に沿って等式へ向かう再帰 `recPath`{.Agda} が、`y`{.Agda} は `# 0`{.Agda} と `Z`{.Agda} の対であることを示す。等式 `q0`{.Agda} がそれを `N0`{.Agda} の数項と `Z`{.Agda} の対にし、`pr-in`{.Agda} が対の論理式の充足を与える。
<!--/-->

```agda
      (λ y hy → pr-in i0 (sh 1 N0) (sh 1 z) (y ∷ δ)
         (recPath (y .fst) (pr ((lookup N0 δ) .fst) Z)
           (λ { (lift zero , qy) → sym qy ∙ cong (λ a → pr a Z) (sym q0) ; (lift (suc ()) , _) })
           (subst (λ u → y .fst ∈ᵗ u) q hy)))
```

<!--en-->
For the existential conjunct, the pair of `# 0`{.Agda} and `Z`{.Agda} is a member of `envOne Z`{.Agda}, at the index zero, hence a member of `E`{.Agda} by `q`{.Agda}. It is the witness, and `pr-in`{.Agda} again verifies the pair formula for it.
<!--zh-->
对存在合取项，`# 0`{.Agda} 与 `Z`{.Agda} 的有序对是 `envOne Z`{.Agda} 的成员，位于下标零，因而由 `q`{.Agda} 是 `E`{.Agda} 的成员。它就是见证，`pr-in`{.Agda} 再为它验证有序对公式。
<!--ja-->
存在の連言肢のために、`# 0`{.Agda} と `Z`{.Agda} の対は添字零で `envOne Z`{.Agda} の要素であり、したがって `q`{.Agda} により `E`{.Agda} の要素である。これが証人であり、`pr-in`{.Agda} がそれについて対の論理式を検証する。
<!--/-->

```agda
    , ∣ yS , ( subst (λ u → pr (# 0) Z ∈ᵗ u) (sym q) ∣ lift zero , refl ∣♯
             , pr-in i0 (sh 1 N0) (sh 1 z) (yS ∷ δ) (cong (λ a → pr a Z) (sym q0)) ) ∣♯
```

<!--en-->
The witness has to be an element of `S`{.Agda}, and `down`{.Agda} turns the membership proof into one.
<!--zh-->
见证必须是 `S`{.Agda} 的元素，`down`{.Agda} 把成员关系的证明变成这样的元素。
<!--ja-->
証人は `S`{.Agda} の要素でなければならず、`down`{.Agda} が帰属の証明をそのような要素にする。
<!--/-->

```agda
    where
    yS : S
    yS = down (lookup e δ) (pr (# 0) Z) (subst (λ u → pr (# 0) Z ∈ᵗ u) (sym q) ∣ lift zero , refl ∣♯)
```

</div>
</details>

<!--en-->
## Cutting out, semantically

The cut relation says in the language of the hierarchy that a set is cut out by a value. For sets `X`{.Agda}, `Wv`{.Agda} and `Y`{.Agda} of the hierarchy, **Definition** (`Cuts`{.Agda}) `Cuts X Wv Y`{.Agda} is the pair of two conditions on elements `z`{.Agda} of `S`{.Agda}. Every member of `X`{.Agda} lies in `Wv`{.Agda} and has its one-entry environment in `Y`{.Agda}, and every member of `Wv`{.Agda} whose one-entry environment is in `Y`{.Agda} lies in `X`{.Agda}. So `X`{.Agda} consists of the members of `Wv`{.Agda} that `Y`{.Agda} selects. The quantification is over constructible sets, because the formulas speak about the elements of `S`{.Agda}.
<!--zh-->
## 语义上的截出

截出关系用层级的语言说出一个集合被一个取值截出。对层级的集合 `X`{.Agda}、`Wv`{.Agda} 与 `Y`{.Agda}，**定义** (`Cuts`{.Agda}) `Cuts X Wv Y`{.Agda} 是关于 `S`{.Agda} 的元素 `z`{.Agda} 的两个条件的有序对。`X`{.Agda} 的每个成员都属于 `Wv`{.Agda}，且它的单条目环境属于 `Y`{.Agda}；`Wv`{.Agda} 中单条目环境属于 `Y`{.Agda} 的每个成员都属于 `X`{.Agda}。所以 `X`{.Agda} 由 `Wv`{.Agda} 中被 `Y`{.Agda} 选中的成员组成。量化取遍可构造集合，因为公式谈论的是 `S`{.Agda} 的元素。
<!--ja-->
## 意味論的に切り出す

切り出しの関係は、集合が値によって切り出されることを階層の言葉で述べる。階層の集合 `X`{.Agda}、`Wv`{.Agda}、`Y`{.Agda} について、**定義** (`Cuts`{.Agda}) `Cuts X Wv Y`{.Agda} は、`S`{.Agda} の要素 `z`{.Agda} についての二つの条件の対である。`X`{.Agda} のどの要素も `Wv`{.Agda} に属してその一項目の環境が `Y`{.Agda} に属し、`Wv`{.Agda} の要素でその一項目の環境が `Y`{.Agda} に属するものはどれも `X`{.Agda} に属する。したがって `X`{.Agda} は、`Wv`{.Agda} の要素のうち `Y`{.Agda} が選ぶものからなる。論理式は `S`{.Agda} の要素について語るので、量化は構成可能集合の上を走る。
<!--/-->

```agda
Cuts : (X Wv Y : V♯) → Type (ℓ-suc ℓ)
Cuts X Wv Y = ((z : S) → z .fst ∈ᵗ X → (z .fst ∈ᵗ Wv) × (envOne (z .fst) ∈ᵗ Y))
            × ((z : S) → z .fst ∈ᵗ Wv → envOne (z .fst) ∈ᵗ Y → z .fst ∈ᵗ X)
```

<!--en-->
The formula `definesB`{.Agda} and the relation `Cuts`{.Agda} should agree. Fix the positions `x`{.Agda}, `w`{.Agda}, `y`{.Agda}, `N0`{.Agda}, with the position `N0`{.Agda} holding zero as before. The fold below proves that `definesB`{.Agda} is satisfied exactly when the sets at these positions are related by `Cuts`{.Agda}.
<!--zh-->
公式 `definesB`{.Agda} 与关系 `Cuts`{.Agda} 应当一致。固定位置 `x`{.Agda}、`w`{.Agda}、`y`{.Agda}、`N0`{.Agda}，位置 `N0`{.Agda} 仍保存零。下面的折叠证明：`definesB`{.Agda} 被满足，当且仅当这些位置上的集合满足关系 `Cuts`{.Agda}。
<!--ja-->
論理式 `definesB`{.Agda} と関係 `Cuts`{.Agda} は一致するはずである。位置 `x`{.Agda}、`w`{.Agda}、`y`{.Agda}、`N0`{.Agda} を固定し、位置 `N0`{.Agda} は前と同じく零を保持するものとする。以下の折りたたみは、`definesB`{.Agda} が充足されることが、これらの位置の集合が `Cuts`{.Agda} で関係づけられることとちょうど同値であることを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (x w y N0 : Fin j) (δ : Vec S j) (q0 : (lookup N0 δ) .fst ≡ # 0) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Write `X`{.Agda}, `Wv`{.Agda} and `Y`{.Agda} for the sets at the three positions, and `YS`{.Agda} for the position `y`{.Agda} as an element of `S`{.Agda}. The latter is needed because a bounded existential over `y`{.Agda} must name its witness as an element of `S`{.Agda}.
<!--zh-->
记三个位置上的集合为 `X`{.Agda}、`Wv`{.Agda} 与 `Y`{.Agda}，并把位置 `y`{.Agda} 记作 `S`{.Agda} 的元素 `YS`{.Agda}。后者是必要的，因为对 `y`{.Agda} 的有界存在量词必须把它的见证命名为 `S`{.Agda} 的元素。
<!--ja-->
三つの位置の集合を `X`{.Agda}、`Wv`{.Agda}、`Y`{.Agda} と書き、位置 `y`{.Agda} を `S`{.Agda} の要素として見たものを `YS`{.Agda} と書く。`YS`{.Agda} が必要なのは、`y`{.Agda} 上の有界存在量化子が、その証人を `S`{.Agda} の要素として名指さなければならないからである。
<!--/-->

```agda
  private
    X = (lookup x δ) .fst
    Wv = (lookup w δ) .fst
    Y = (lookup y δ) .fst

    YS = lookup y δ
```

<!--en-->
**Lemma** (`one-out`{.Agda}) If the bounded existential over `y`{.Agda} with `singleOf`{.Agda} is satisfied after adding a member `z`{.Agda}, then the one-entry environment of `z`{.Agda} lies in `Y`{.Agda}. **Proof** The witness is a member `e`{.Agda} of `Y`{.Agda} with `singleOf`{.Agda} satisfied, and `singleOf-out`{.Agda} identifies `e`{.Agda} with the one-entry environment of `z`{.Agda}. The goal is a membership proposition, so `recΩ`{.Agda} eliminates the witness and the membership of `e`{.Agda} is transported along that identification.
<!--zh-->
**引理** (`one-out`{.Agda}) 若加入成员 `z`{.Agda} 之后，对 `y`{.Agda} 带 `singleOf`{.Agda} 的有界存在量词被满足，则 `z`{.Agda} 的单条目环境属于 `Y`{.Agda}。**证明** 见证是 `Y`{.Agda} 的一个成员 `e`{.Agda}，它使 `singleOf`{.Agda} 被满足，`singleOf-out`{.Agda} 把 `e`{.Agda} 等同于 `z`{.Agda} 的单条目环境。目标是成员关系命题，所以 `recΩ`{.Agda} 消去见证，`e`{.Agda} 的成员关系沿这一等同传输。
<!--ja-->
**補題** (`one-out`{.Agda}) 要素 `z`{.Agda} を加えたとき、`y`{.Agda} 上の `singleOf`{.Agda} をもつ有界存在量化子が充足されるなら、`z`{.Agda} の一項目の環境は `Y`{.Agda} に属する。**証明** 証人は `Y`{.Agda} の要素 `e`{.Agda} で `singleOf`{.Agda} を充足するものであり、`singleOf-out`{.Agda} が `e`{.Agda} を `z`{.Agda} の一項目の環境と同一視する。ゴールは帰属の命題なので、`recΩ`{.Agda} が証人を除去し、`e`{.Agda} の帰属はこの同一視に沿って輸送される。
<!--/-->

```agda
    one-out : (z : S) → ⟨ (z ∷ δ) ⊨ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⟩♯ → envOne (z .fst) ∈ᵗ Y
    one-out z = recΩ (envOne (z .fst) ∈ Y)
      (λ { (e , (e∈ , he)) → subst (λ u → u ∈ᵗ Y) (singleOf-out i0 (sh 2 N0) i1 (e ∷ z ∷ δ) q0 he) e∈ })
```

<!--en-->
**Lemma** (`one-in`{.Agda}) Conversely, if the one-entry environment of `z`{.Agda} lies in `Y`{.Agda}, the bounded existential is satisfied. **Proof** The witness is that environment, presented as an element of `S`{.Agda} through `YS`{.Agda}, and `singleOf-in`{.Agda} verifies `singleOf`{.Agda} for it by `refl`{.Agda}.
<!--zh-->
**引理** (`one-in`{.Agda}) 反过来，若 `z`{.Agda} 的单条目环境属于 `Y`{.Agda}，则该有界存在量词被满足。**证明** 见证就是这个环境，经 `YS`{.Agda} 呈现为 `S`{.Agda} 的元素，`singleOf-in`{.Agda} 以 `refl`{.Agda} 为它验证 `singleOf`{.Agda}。
<!--ja-->
**補題** (`one-in`{.Agda}) 逆に、`z`{.Agda} の一項目の環境が `Y`{.Agda} に属するなら、その有界存在量化子は充足される。**証明** 証人はその環境であり、`YS`{.Agda} を通して `S`{.Agda} の要素として提示される。`singleOf-in`{.Agda} が `refl`{.Agda} によってそれについて `singleOf`{.Agda} を検証する。
<!--/-->

```agda
    one-in : (z : S) → envOne (z .fst) ∈ᵗ Y → ⟨ (z ∷ δ) ⊨ ∃̇∈ (var (sh 1 y)) (singleOf i0 (sh 2 N0) i1) ⟩♯
    one-in z h = ∣ down YS (envOne (z .fst)) h , (h , singleOf-in i0 (sh 2 N0) i1 (down YS (envOne (z .fst)) h ∷ z ∷ δ) q0 refl) ∣♯
```

<!--en-->
**Lemma** (`definesB-out`{.Agda}) If `definesB`{.Agda} is satisfied, the sets at the positions are related by `Cuts`{.Agda}. **Proof** The satisfaction of `definesB`{.Agda} is a pair `h1`{.Agda}, `h2`{.Agda}. The first conjunct gives, for a member `z`{.Agda} of `X`{.Agda}, its membership in `Wv`{.Agda} and the bounded existential, which `one-out`{.Agda} turns into membership of the one-entry environment in `Y`{.Agda}. The second conjunct is used on a member of `Wv`{.Agda} whose environment is in `Y`{.Agda}, with the existential supplied by `one-in`{.Agda}.
<!--zh-->
**引理** (`definesB-out`{.Agda}) 若 `definesB`{.Agda} 被满足，则这些位置上的集合满足关系 `Cuts`{.Agda}。**证明** `definesB`{.Agda} 的满足是有序对 `h1`{.Agda}、`h2`{.Agda}。第一个合取项对 `X`{.Agda} 的成员 `z`{.Agda} 给出它属于 `Wv`{.Agda} 以及有界存在量词，`one-out`{.Agda} 把后者变成单条目环境属于 `Y`{.Agda}。第二个合取项用于 `Wv`{.Agda} 的这样一个成员：它的环境属于 `Y`{.Agda}，存在量词由 `one-in`{.Agda} 供给。
<!--ja-->
**補題** (`definesB-out`{.Agda}) `definesB`{.Agda} が充足されるなら、これらの位置の集合は `Cuts`{.Agda} で関係づけられる。**証明** `definesB`{.Agda} の充足は対 `h1`{.Agda}、`h2`{.Agda} である。第一の連言肢は、`X`{.Agda} の要素 `z`{.Agda} について、それが `Wv`{.Agda} に属することと有界存在量化子を与え、`one-out`{.Agda} が有界存在量化子を一項目の環境が `Y`{.Agda} に属することに変える。第二の連言肢は、環境が `Y`{.Agda} に属する `Wv`{.Agda} の要素に使い、存在量化子は `one-in`{.Agda} が供給する。
<!--/-->

```agda
  definesB-out : ⟨ δ ⊨ definesB x w y N0 ⟩♯ → Cuts X Wv Y
  definesB-out (h1 , h2) = (λ z hz → h1 z hz .fst , one-out z (h1 z hz .snd)) , (λ z hw he → h2 z hw (one-in z he))
```

<!--en-->
**Lemma** (`definesB-in`{.Agda}) Conversely, a `Cuts`{.Agda} relation between the sets gives the satisfaction of `definesB`{.Agda}. The two conjuncts are filled from the two halves of the relation, with the conversions `one-in`{.Agda} and `one-out`{.Agda} exchanged.
<!--zh-->
**引理** (`definesB-in`{.Agda}) 反过来，这些集合之间的 `Cuts`{.Agda} 关系给出 `definesB`{.Agda} 的满足。两个合取项由关系的两半填入，转换 `one-in`{.Agda} 与 `one-out`{.Agda} 的用法对调。
<!--ja-->
**補題** (`definesB-in`{.Agda}) 逆に、集合の間の `Cuts`{.Agda} の関係は `definesB`{.Agda} の充足を与える。二つの連言肢は関係の二つの半分から埋められ、変換 `one-in`{.Agda} と `one-out`{.Agda} の使い方が入れ替わる。
<!--/-->

```agda
  definesB-in : Cuts X Wv Y → ⟨ δ ⊨ definesB x w y N0 ⟩♯
  definesB-in (o , i) = (λ z hz → o z hz .fst , one-in z (o z hz .snd)) , (λ z hw he → i z hw (one-out z he))
```

</div>
</details>

<!--en-->
## Reading the two clauses

The two clauses `memAt`{.Agda} and `allAt`{.Agda} are formulas, and the correctness proof needs them as statements about sets. The module `Read`{.Agda} gives both readings. For `memAt`{.Agda}, a member `x`{.Agda} of the candidate output yields merely a record of three things: a key `c`{.Agda} in the set of keys that is the pair of `# 1`{.Agda} and some `p`{.Agda}, a table entry pairing `c`{.Agda} with a value `y`{.Agda}, and the relation `Cuts`{.Agda} between `x`{.Agda}, the carrier and `y`{.Agda}. For `allAt`{.Agda}, a key of that shape yields merely a value `y`{.Agda} in the table and a member `x`{.Agda} of the output that `y`{.Agda} cuts out. In both readings the records live under a sheaf existential, so that nothing is chosen, and each reading has a converse that rebuilds the formula from such records. Only the tags are needed here, because the readings use the facts that `N f0`{.Agda} holds zero and `N f1`{.Agda} holds one.
<!--zh-->
## 读取两条子句

子句 `memAt`{.Agda} 与覆盖子句 `allAt`{.Agda} 都是公式，而正确性证明需要把它们当作关于集合的陈述。模块 `Read`{.Agda} 给出两种读取。对 `memAt`{.Agda}，候选输出的成员 `x`{.Agda} 仅仅给出由三样东西组成的记录：键集中的一个键 `c`{.Agda}，它是 `# 1`{.Agda} 与某个 `p`{.Agda} 的有序对；一个把 `c`{.Agda} 与取值 `y`{.Agda} 配成对的表条目；以及 `x`{.Agda}、载体与 `y`{.Agda} 之间的关系 `Cuts`{.Agda}。对 `allAt`{.Agda}，这种形状的键仅仅给出表中的一个取值 `y`{.Agda}，以及输出的一个被 `y`{.Agda} 截出的成员 `x`{.Agda}。两种读取中的记录都在层化存在量化之下，所以没有选取任何东西，而且每种读取都有逆向的一半，由这样的记录重建公式。这里只需要标签，因为读取用到 `N f0`{.Agda} 保存零、`N f1`{.Agda} 保存一这两个事实。
<!--ja-->
## 二つの節を読む

節 `memAt`{.Agda} と被覆の節 `allAt`{.Agda} は論理式であり、正しさの証明はこれらを集合についての主張として必要とする。モジュール `Read`{.Agda} が二つの読み取りを与える。`memAt`{.Agda} については、候補の出力の要素 `x`{.Agda} から、単に三つの組が得られる。鍵の集合の鍵 `c`{.Agda} で `# 1`{.Agda} とある `p`{.Agda} の対であるもの、`c`{.Agda} を値 `y`{.Agda} と対にする表の項目、そして `x`{.Agda}、台、`y`{.Agda} の間の関係 `Cuts`{.Agda} である。`allAt`{.Agda} については、その形の鍵から、表の値 `y`{.Agda} と、`y`{.Agda} が切り出す出力の要素 `x`{.Agda} が単に得られる。どちらの読み取りでも記録は層化存在量化の下にあり、何も選ばれない。各読み取りには、そのような記録から論理式を組み立て直す逆向きの半分がある。ここで必要なのはタグだけである。読み取りが、`N f0`{.Agda} が零を、`N f1`{.Agda} が一を保持するという事実を使うからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Read {m : ℕ} (v w T C : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Write `Vv`{.Agda}, `Wv`{.Agda} and `Tv`{.Agda} for the sets at the output, carrier and table positions.
<!--zh-->
记输出、载体与表这几个位置上的集合为 `Vv`{.Agda}、`Wv`{.Agda} 与 `Tv`{.Agda}。
<!--ja-->
出力、台、表の位置の集合を `Vv`{.Agda}、`Wv`{.Agda}、`Tv`{.Agda} と書く。
<!--/-->

```agda
  private
    Vv = (lookup v γ) .fst
    Wv = (lookup w γ) .fst
    Tv = (lookup T γ) .fst
```

<!--en-->
The set of keys is `Cv`{.Agda}, and `N1v`{.Agda} is the numeral that the position `N f1`{.Agda} holds.
<!--zh-->
键集记作 `Cv`{.Agda}，`N1v`{.Agda} 是位置 `N f1`{.Agda} 保存的数码。
<!--ja-->
鍵の集合を `Cv`{.Agda} と書き、`N1v`{.Agda} は位置 `N f1`{.Agda} が保持する数項である。
<!--/-->

```agda
    Cv = (lookup C γ) .fst
    N1v = (lookup (N f1) γ) .fst
```

<!--en-->
**Lemma** (`mem-out`{.Agda}) If the membership clause is satisfied, every member `x`{.Agda} of the output yields merely a record `c`{.Agda}, `p`{.Agda}, `y`{.Agda} as described: `c`{.Agda} in the set of keys, `c`{.Agda} equal to the pair of `# 1`{.Agda} and `p`{.Agda}, the pair of `c`{.Agda} and `y`{.Agda} in the table, and `Cuts`{.Agda} between `x`{.Agda}, the carrier and `y`{.Agda}.
<!--zh-->
**引理** (`mem-out`{.Agda}) 若成员子句被满足，则输出的每个成员 `x`{.Agda} 仅仅给出所述的记录 `c`{.Agda}、`p`{.Agda}、`y`{.Agda}：`c`{.Agda} 在键集中，`c`{.Agda} 等于 `# 1`{.Agda} 与 `p`{.Agda} 的有序对，`c`{.Agda} 与 `y`{.Agda} 的有序对在表中，且 `x`{.Agda}、载体与 `y`{.Agda} 之间有 `Cuts`{.Agda}。
<!--ja-->
**補題** (`mem-out`{.Agda}) 帰属の節が充足されるなら、出力の各要素 `x`{.Agda} から、述べた記録 `c`{.Agda}、`p`{.Agda}、`y`{.Agda} が単に得られる。すなわち、`c`{.Agda} は鍵の集合にあり、`c`{.Agda} は `# 1`{.Agda} と `p`{.Agda} の対に等しく、`c`{.Agda} と `y`{.Agda} の対は表にあり、`x`{.Agda}、台、`y`{.Agda} の間に `Cuts`{.Agda} が成り立つ。
<!--/-->

```agda
  mem-out : ⟨ γ ⊨ memAt v w T C N ⟩♯ → (x : S) → x .fst ∈ᵗ Vv
          → ∥ Σ[ c ∶ S ] Σ[ p ∶ S ] Σ[ y ∶ S ]
              ((c .fst ∈ᵗ Cv) × ((c .fst ≡ pr (# 1) (p .fst)) × ((pr (c .fst) (y .fst) ∈ᵗ Tv) × Cuts (x .fst) Wv (y .fst)))) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The clause applied to `x`{.Agda} is a sheaf existential of a key `c`{.Agda} in the set of keys with the remaining condition `hc`{.Agda}. Since the goal is again a sheaf existential, `bind♯`{.Agda} continues under it.
<!--zh-->
**证明** 子句作用于 `x`{.Agda} 是键集中键 `c`{.Agda} 与其余条件 `hc`{.Agda} 的层化存在量化。目标同样是层化存在量化，所以 `bind♯`{.Agda} 在其下接续。
<!--ja-->
**証明** 節を `x`{.Agda} に適用すると、鍵の集合の鍵 `c`{.Agda} と残りの条件 `hc`{.Agda} についての層化存在量化が得られる。ゴールもまた層化存在量化なので、`bind♯`{.Agda} がその下で継続する。
<!--/-->

```agda
  mem-out h x x∈ = bind♯ (h x x∈)
    (λ { (c , (c∈ , hc)) → bind♯
```

<!--en-->
The condition `hc`{.Agda} is `sndEx`{.Agda}: the key is the pair of the numeral at `N f1`{.Agda} with a component `p`{.Agda}, and a table entry exists. `sndEx-out`{.Agda} reads it, and the entry is then opened by one more `bind♯`{.Agda}.
<!--zh-->
条件 `hc`{.Agda} 是 `sndEx`{.Agda}：键是 `N f1`{.Agda} 处的数码与某个分量 `p`{.Agda} 的有序对，并且存在表条目。`sndEx-out`{.Agda} 读取它，再由又一个 `bind♯`{.Agda} 打开条目。
<!--ja-->
条件 `hc`{.Agda} は `sndEx`{.Agda} である。鍵は `N f1`{.Agda} の数項とある成分 `p`{.Agda} の対であり、表の項目が存在する。`sndEx-out`{.Agda} がそれを読み、項目はもう一つの `bind♯`{.Agda} で開かれる。
<!--/-->

```agda
      (sndEx-out i0 (sh 2 (N f1)) (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0))))) (c ∷ x ∷ γ) hc)
      (λ { (p , s , (ec , he)) → bind♯ he
```

<!--en-->
Let `e`{.Agda} be the table entry, with its remaining condition `hy`{.Agda}. The condition says that `e`{.Agda} is a pair of the key and a value, and `definesB`{.Agda} holds for the value. It is read by `sndEx-out`{.Agda} in the last line of the lemma, and the record is then assembled under `map♯`{.Agda}.
<!--zh-->
设 `e`{.Agda} 是表条目，其余条件为 `hy`{.Agda}。该条件说 `e`{.Agda} 是键与取值的有序对，并且 `definesB`{.Agda} 对该取值成立。它由引理最后一行的 `sndEx-out`{.Agda} 读取，记录则在 `map♯`{.Agda} 之下组装。
<!--ja-->
`e`{.Agda} を表の項目とし、残りの条件を `hy`{.Agda} とする。この条件は、`e`{.Agda} が鍵と値の対であり、その値について `definesB`{.Agda} が成り立つことを述べる。それは補題の最後の行の `sndEx-out`{.Agda} で読まれ、記録は `map♯`{.Agda} の下で組み立てられる。
<!--/-->

```agda
        (λ { (e , (e∈ , hy)) → map♯
          (λ { (y , s' , (ee , hd)) →
```

<!--en-->
The record is assembled from the data collected so far. The key `c`{.Agda} is in the set of keys, and its equation `ec`{.Agda} with the pair of the numeral at `N f1`{.Agda} becomes an equation with `# 1`{.Agda} by the tag hypothesis `tg f1`{.Agda}.
<!--zh-->
记录由到目前为止收集的数据组装。键 `c`{.Agda} 在键集中，它同 `N f1`{.Agda} 处数码的有序对的等式 `ec`{.Agda}，由标签假设 `tg f1`{.Agda} 变成与 `# 1`{.Agda} 的等式。
<!--ja-->
記録は、ここまでに集めたデータから組み立てられる。鍵 `c`{.Agda} は鍵の集合にあり、`N f1`{.Agda} の数項との対についての等式 `ec`{.Agda} は、タグの仮定 `tg f1`{.Agda} によって `# 1`{.Agda} との等式になる。
<!--/-->

```agda
            c , p , y , ( c∈ , ( ec ∙ cong (λ a → pr a (p .fst)) (tg f1)
```

<!--en-->
The pair of `c`{.Agda} and `y`{.Agda} is in the table, by the equation `ee`{.Agda} that identifies the entry `e`{.Agda} with it. The relation `Cuts`{.Agda} comes from `definesB-out`{.Agda}, in the environment extended by the seven sets collected on the way, using that the position `N f0`{.Agda} holds zero.
<!--zh-->
`c`{.Agda} 与 `y`{.Agda} 的有序对在表中，因为等式 `ee`{.Agda} 把条目 `e`{.Agda} 等同于它。关系 `Cuts`{.Agda} 来自 `definesB-out`{.Agda}，它在被沿途收集的七个集合扩充的环境中使用，并用到位置 `N f0`{.Agda} 保存零。
<!--ja-->
`c`{.Agda} と `y`{.Agda} の対は表にある。等式 `ee`{.Agda} が項目 `e`{.Agda} をそれと同一視するからである。関係 `Cuts`{.Agda} は `definesB-out`{.Agda} から得られ、途中で集めた七つの集合で拡張した環境の中で、位置 `N f0`{.Agda} が零を保持することを用いる。
<!--/-->

```agda
                        , ( subst (λ u → u ∈ᵗ Tv) ee e∈
                          , definesB-out i6 (sh 7 w) i0 (sh 7 (N f0)) (y ∷ s' ∷ e ∷ p ∷ s ∷ c ∷ x ∷ γ) (tg f0) hd ) ) ) })
```

<!--en-->
The last line reads the entry `e`{.Agda} with `sndEx-out`{.Agda}, in the environment that already contains `e`{.Agda}, the component `p`{.Agda}, its container and the key. It closes the three eliminations that the previous lines opened.
<!--zh-->
最后一行用 `sndEx-out`{.Agda} 读取条目 `e`{.Agda}，所在的环境已经含有 `e`{.Agda}、分量 `p`{.Agda}、它的容器与键。它闭合了前面几行打开的三重消去。
<!--ja-->
最後の行は、`sndEx-out`{.Agda} で項目 `e`{.Agda} を読む。その環境にはすでに `e`{.Agda}、成分 `p`{.Agda}、その容器、鍵が入っている。これで、前の行が開いた三つの除去が閉じる。
<!--/-->

```agda
          (sndEx-out i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0))) (e ∷ p ∷ s ∷ c ∷ x ∷ γ) hy) }) }) })
```

<!--en-->
**Lemma** (`mem-in`{.Agda}) Conversely, if every member of the output yields such a record, the membership clause is satisfied. **Proof** For a member `x`{.Agda} of the output, the given function `g`{.Agda} yields a record, and the clause is rebuilt from the record under `map♯`{.Agda}.
<!--zh-->
**引理** (`mem-in`{.Agda}) 反过来，若输出的每个成员都给出这样的记录，则成员子句被满足。**证明** 对输出的成员 `x`{.Agda}，给定的函数 `g`{.Agda} 给出一份记录，子句在 `map♯`{.Agda} 之下由这份记录重建。
<!--ja-->
**補題** (`mem-in`{.Agda}) 逆に、出力のすべての要素からそのような記録が得られるなら、帰属の節は充足される。**証明** 出力の要素 `x`{.Agda} について、与えられた関数 `g`{.Agda} が記録を与え、節は `map♯`{.Agda} の下でその記録から組み立て直される。
<!--/-->

```agda
  mem-in : ((x : S) → x .fst ∈ᵗ Vv
            → ∥ Σ[ c ∶ S ] Σ[ p ∶ S ] Σ[ y ∶ S ]
                ((c .fst ∈ᵗ Cv) × ((c .fst ≡ pr (# 1) (p .fst)) × ((pr (c .fst) (y .fst) ∈ᵗ Tv) × Cuts (x .fst) Wv (y .fst)))) ∥♯[ ℓ ])
         → ⟨ γ ⊨ memAt v w T C N ⟩♯
```

<!--en-->
The record is only a sheaf existential, and the clause to be proved is again one, so `map♯`{.Agda} applies. Under it we have a key `c`{.Agda} with its membership `c∈`{.Agda}, a component `p`{.Agda}, a value `y`{.Agda}, the equation `ec`{.Agda} of the key with the pair of `# 1`{.Agda} and `p`{.Agda}, the membership `e∈`{.Agda} of the entry in the table, and the relation `cuts`{.Agda}.
<!--zh-->
记录只是层化存在量化，要证明的子句也是，所以 `map♯`{.Agda} 适用。在它之下，我们有键 `c`{.Agda} 及其成员关系 `c∈`{.Agda}，分量 `p`{.Agda}，取值 `y`{.Agda}，键同 `# 1`{.Agda} 与 `p`{.Agda} 的有序对的等式 `ec`{.Agda}，条目属于表的成员关系 `e∈`{.Agda}，以及关系 `cuts`{.Agda}。
<!--ja-->
記録は層化存在量化にすぎず、証明すべき節もまたそうなので、`map♯`{.Agda} が適用できる。その下には、鍵 `c`{.Agda} とその帰属 `c∈`{.Agda}、成分 `p`{.Agda}、値 `y`{.Agda}、鍵が `# 1`{.Agda} と `p`{.Agda} の対に等しいという等式 `ec`{.Agda}、項目が表に属するという帰属 `e∈`{.Agda}、関係 `cuts`{.Agda} がある。
<!--/-->

```agda
  mem-in g x x∈ = map♯
    (λ { (c , p , y , (c∈ , (ec , (e∈ , cuts)))) →
```

<!--en-->
The formula quantifies over pair components and their containers, so the construction first prepares them. The equation `ec'`{.Agda} identifies the key with the pair of the numeral that the position holds and `p`{.Agda}, by the tag hypothesis `tg f1`{.Agda}. The environment `δ4`{.Agda} extends `γ`{.Agda} by the member `x`{.Agda}, the key, the container of the pair, built by `container`{.Agda}, and the component, in the order that the clause binds them. The table entry is presented as an element `eS`{.Agda} of `S`{.Agda} through `down`{.Agda}.
<!--zh-->
公式对有序对的分量及其容器量化，所以构造先把它们准备好。等式 `ec'`{.Agda} 由标签假设 `tg f1`{.Agda} 把键等同于该位置所保存数码与 `p`{.Agda} 的有序对。环境 `δ4`{.Agda} 按子句约束的顺序，用成员 `x`{.Agda}、键、由 `container`{.Agda} 构造的有序对的容器以及分量扩充 `γ`{.Agda}。表条目经 `down`{.Agda} 呈现为 `S`{.Agda} 的元素 `eS`{.Agda}。
<!--ja-->
論理式は対の成分とその容器について量化するので、構成はまずそれらを用意する。等式 `ec'`{.Agda} は、タグの仮定 `tg f1`{.Agda} によって、鍵をその位置が保持する数項と `p`{.Agda} の対と同一視する。環境 `δ4`{.Agda} は、節が束縛する順序で、要素 `x`{.Agda}、鍵、`container`{.Agda} が構成する対の容器、成分によって `γ`{.Agda} を拡張する。表の項目は `down`{.Agda} によって `S`{.Agda} の要素 `eS`{.Agda} として提示される。
<!--/-->

```agda
      let ec' : c .fst ≡ pr N1v (p .fst)
          ec' = ec ∙ cong (λ a → pr a (p .fst)) (sym (tg f1))
          δ4 = p ∷ container c (lookup (N f1) γ) p ec' .fst ∷ c ∷ x ∷ γ
          eS = down (lookup T γ) (pr (c .fst) (y .fst)) e∈
```

<!--en-->
The environment `δ7`{.Agda} adds the value, the container of the entry and the entry itself to `δ4`{.Agda}. The outer step `fillSnd`{.Agda} then fills the `sndEx`{.Agda} for the key with the component `p`{.Agda}.
<!--zh-->
环境 `δ7`{.Agda} 在 `δ4`{.Agda} 上添加取值、条目的容器与条目本身。外层的步骤 `fillSnd`{.Agda} 随后以分量 `p`{.Agda} 填充键的 `sndEx`{.Agda}。
<!--ja-->
環境 `δ7`{.Agda} は、`δ4`{.Agda} に値、項目の容器、項目自身を加える。外側の段階 `fillSnd`{.Agda} は次に、成分 `p`{.Agda} で鍵の `sndEx`{.Agda} を埋める。
<!--/-->

```agda
          δ7 = y ∷ container eS c y refl .fst ∷ eS ∷ δ4
      in c , ( c∈ , fillSnd i0 (c ∷ x ∷ γ) (lookup (N f1) γ) p ec'
                 (∃̇∈ (var (sh 4 T)) (sndEx i0 i3 (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))))
```

<!--en-->
The inner step fills the existential over the table with the entry `eS`{.Agda}, whose membership in the table is part of the record. A second `fillSnd`{.Agda} fills the `sndEx`{.Agda} of the entry with the value `y`{.Agda}, and `definesB-in`{.Agda} turns the relation `Cuts`{.Agda} of the record into the satisfaction of `definesB`{.Agda}.
<!--zh-->
内层的步骤用条目 `eS`{.Agda} 填充对表的存在量词，它属于表这一点是记录的一部分。第二个 `fillSnd`{.Agda} 以取值 `y`{.Agda} 填充条目的 `sndEx`{.Agda}，`definesB-in`{.Agda} 再把记录中的关系 `Cuts`{.Agda} 变成 `definesB`{.Agda} 的满足。
<!--ja-->
内側の段階は、表上の存在量化子を項目 `eS`{.Agda} で埋める。その表への所属は記録の一部である。二つ目の `fillSnd`{.Agda} は項目の `sndEx`{.Agda} を値 `y`{.Agda} で埋め、`definesB-in`{.Agda} は記録の関係 `Cuts`{.Agda} を `definesB`{.Agda} の充足に変える。
<!--/-->

```agda
                 ∣ eS , ( e∈ , fillSnd i0 (eS ∷ δ4) c y refl (definesB i6 (sh 7 w) i0 (sh 7 (N f0)))
                              (definesB-in i6 (sh 7 w) i0 (sh 7 (N f0)) δ7 (tg f0) cuts) i3 refl ) ∣♯
```

<!--en-->
The last arguments of the outer `fillSnd`{.Agda} are the position of the numeral and the trivial equation, and the final line applies `g`{.Agda} to the member of the output.
<!--zh-->
外层 `fillSnd`{.Agda} 的最后几个参数是数码的位置和平凡的等式，最后一行把 `g`{.Agda} 作用于输出的成员。
<!--ja-->
外側の `fillSnd`{.Agda} の最後の引数は数項の位置と自明な等式であり、最後の行は `g`{.Agda} を出力の要素に適用する。
<!--/-->

```agda
                 (sh 2 (N f1)) refl ) })
    (g x x∈)
```

<!--en-->
**Lemma** (`all-out`{.Agda}) If the covering clause is satisfied, then for every key `c`{.Agda} in the set of keys that is the pair of `# 1`{.Agda} and some `p`{.Agda}, there is merely a record `y`{.Agda}, `x`{.Agda}: the pair of `c`{.Agda} and `y`{.Agda} is in the table, `x`{.Agda} is a member of the output, and `Cuts`{.Agda} holds between `x`{.Agda}, the carrier and `y`{.Agda}. **Proof** The first line instantiates the clause at `c`{.Agda}.
<!--zh-->
**引理** (`all-out`{.Agda}) 若覆盖子句被满足，则对键集中每个是 `# 1`{.Agda} 与某个 `p`{.Agda} 的有序对的键 `c`{.Agda}，仅仅存在一份记录 `y`{.Agda}、`x`{.Agda}：`c`{.Agda} 与 `y`{.Agda} 的有序对在表中，`x`{.Agda} 是输出的成员，且 `x`{.Agda}、载体与 `y`{.Agda} 之间有 `Cuts`{.Agda}。**证明** 第一行在 `c`{.Agda} 处实例化子句。
<!--ja-->
**補題** (`all-out`{.Agda}) 被覆の節が充足されるなら、鍵の集合の鍵 `c`{.Agda} で `# 1`{.Agda} とある `p`{.Agda} の対であるものそれぞれについて、記録 `y`{.Agda}、`x`{.Agda} が単に存在する。すなわち、`c`{.Agda} と `y`{.Agda} の対は表にあり、`x`{.Agda} は出力の要素であり、`x`{.Agda}、台、`y`{.Agda} の間に `Cuts`{.Agda} が成り立つ。**証明** 最初の行は節を `c`{.Agda} で具体化する。
<!--/-->

```agda
  all-out : ⟨ γ ⊨ allAt v w T C N ⟩♯ → (c p : S) → c .fst ∈ᵗ Cv → c .fst ≡ pr (# 1) (p .fst)
          → ∥ Σ[ y ∶ S ] Σ[ x ∶ S ] ((pr (c .fst) (y .fst) ∈ᵗ Tv) × ((x .fst ∈ᵗ Vv) × Cuts (x .fst) Wv (y .fst))) ∥♯[ ℓ ]
```

<!--en-->
The key `c`{.Agda} has the shape that the clause asks for, so `useSnd`{.Agda} instantiates the universal `sndAll`{.Agda} at the component `p`{.Agda}, using the equation `ec'`{.Agda} with the numeral at `N f1`{.Agda}. The result is a table entry `e`{.Agda} with its remaining condition `hy`{.Agda}.
<!--zh-->
键 `c`{.Agda} 具有子句所要求的形状，所以 `useSnd`{.Agda} 用等式 `ec'`{.Agda} (同 `N f1`{.Agda} 处的数码) 在分量 `p`{.Agda} 处实例化全称的 `sndAll`{.Agda}。结果是表条目 `e`{.Agda} 及其余条件 `hy`{.Agda}。
<!--ja-->
鍵 `c`{.Agda} は節が求める形をしているので、`useSnd`{.Agda} が、`N f1`{.Agda} の数項との等式 `ec'`{.Agda} を用いて、全称の `sndAll`{.Agda} を成分 `p`{.Agda} で具体化する。結果は、表の項目 `e`{.Agda} とその残りの条件 `hy`{.Agda} である。
<!--/-->

```agda
  all-out h c p c∈ ec = bind♯
    (useSnd i0 (c ∷ γ) (lookup (N f1) γ) p ec'
      (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0))))))
      (sh 1 (N f1)) refl (h c c∈))
```

<!--en-->
The condition `hy`{.Agda} is read by `sndEx-out`{.Agda}: the entry is the pair of the key and a value `y`{.Agda}, and a member `x`{.Agda} of the output exists with `definesB`{.Agda}. One more `bind♯`{.Agda} opens that last existential.
<!--zh-->
条件 `hy`{.Agda} 由 `sndEx-out`{.Agda} 读取：条目是键与取值 `y`{.Agda} 的有序对，并且存在输出的成员 `x`{.Agda} 使 `definesB`{.Agda} 成立。再由一个 `bind♯`{.Agda} 打开最后的存在量词。
<!--ja-->
条件 `hy`{.Agda} は `sndEx-out`{.Agda} で読まれる。項目は鍵と値 `y`{.Agda} の対であり、`definesB`{.Agda} をもつ出力の要素 `x`{.Agda} が存在する。もう一つの `bind♯`{.Agda} が、この最後の存在量化子を開く。
<!--/-->

```agda
    (λ { (e , (e∈ , hy)) → bind♯
      (sndEx-out i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))) (e ∷ δ3) hy)
      (λ { (y , s' , (ee , hx)) → map♯
```

<!--en-->
The record is assembled under `map♯`{.Agda}. The entry is in the table, as before, and the relation `Cuts`{.Agda} comes from `definesB-out`{.Agda} at the extended environment, with the tag zero.
<!--zh-->
记录在 `map♯`{.Agda} 之下组装。条目像前面一样在表中，关系 `Cuts`{.Agda} 来自在扩充环境中使用标签零的 `definesB-out`{.Agda}。
<!--ja-->
記録は `map♯`{.Agda} の下で組み立てられる。項目は前と同じく表にあり、関係 `Cuts`{.Agda} は、拡張した環境でタグ零を用いる `definesB-out`{.Agda} から得られる。
<!--/-->

```agda
        (λ { (x , (x∈ , hd)) →
          y , x , ( subst (λ u → u ∈ᵗ Tv) ee e∈
                  , ( x∈ , definesB-out i0 (sh 7 w) i1 (sh 7 (N f0)) (x ∷ y ∷ s' ∷ e ∷ δ3) (tg f0) hd ) ) })
        hx }) })
```

<!--en-->
The equation `ec'`{.Agda} turns the equation of the key with `# 1`{.Agda} into one with the numeral that the position holds, by the tag hypothesis. The environment `δ3`{.Agda} adds the component, the container of the key and the key to `γ`{.Agda}.
<!--zh-->
等式 `ec'`{.Agda} 由标签假设把键同 `# 1`{.Agda} 的等式变成同该位置所保存数码的等式。环境 `δ3`{.Agda} 把分量、键的容器与键添加到 `γ`{.Agda} 上。
<!--ja-->
等式 `ec'`{.Agda} は、タグの仮定によって、鍵と `# 1`{.Agda} の等式を、その位置が保持する数項との等式に変える。環境 `δ3`{.Agda} は、成分、鍵の容器、鍵を `γ`{.Agda} に加える。
<!--/-->

```agda
    where
    ec' : c .fst ≡ pr N1v (p .fst)

    ec' = ec ∙ cong (λ a → pr a (p .fst)) (sym (tg f1))
    δ3 : Vec S (3 + m)
    δ3 = p ∷ container c (lookup (N f1) γ) p ec' .fst ∷ c ∷ γ
```

<!--en-->
**Lemma** (`all-in`{.Agda}) Conversely, if every key of that shape yields such a record, the covering clause is satisfied. **Proof** The clause is a universal over keys followed by `sndAll`{.Agda}, so `sndAll-in`{.Agda} reduces the goal to a function of a component `p`{.Agda}, a container and the equation `ec`{.Agda}. The function maps the given record into the satisfaction of the rest of the clause.
<!--zh-->
**引理** (`all-in`{.Agda}) 反过来，若这种形状的每个键都给出这样的记录，则覆盖子句被满足。**证明** 子句是对键的全称量词，后接 `sndAll`{.Agda}，所以 `sndAll-in`{.Agda} 把目标归结为一个函数，其参数是分量 `p`{.Agda}、容器与等式 `ec`{.Agda}。该函数把给定的记录映射到子句其余部分的满足。
<!--ja-->
**補題** (`all-in`{.Agda}) 逆に、その形の鍵のそれぞれからそのような記録が得られるなら、被覆の節は充足される。**証明** 節は鍵についての全称量化子に `sndAll`{.Agda} が続くものなので、`sndAll-in`{.Agda} はゴールを、成分 `p`{.Agda}、容器、等式 `ec`{.Agda} についての関数に帰着させる。その関数は、与えられた記録を節の残りの充足に写す。
<!--/-->

```agda
  all-in : ((c p : S) → c .fst ∈ᵗ Cv → c .fst ≡ pr (# 1) (p .fst)
            → ∥ Σ[ y ∶ S ] Σ[ x ∶ S ] ((pr (c .fst) (y .fst) ∈ᵗ Tv) × ((x .fst ∈ᵗ Vv) × Cuts (x .fst) Wv (y .fst))) ∥♯[ ℓ ])
         → ⟨ γ ⊨ allAt v w T C N ⟩♯
```

<!--en-->
The helper `sndAll-in'`{.Agda} supplies the key, and the function receives a component `p`{.Agda}, its container `s`{.Agda}, their memberships and the equation `ec`{.Agda} of the key with the pair of the numeral and `p`{.Agda}. The record is a sheaf existential and so is the goal, so `map♯`{.Agda} continues with a value `y`{.Agda}, a member `x`{.Agda} of the output, the membership `e∈`{.Agda} of the entry, the membership `x∈`{.Agda} and the relation `cuts`{.Agda}.
<!--zh-->
辅助函数 `sndAll-in'`{.Agda} 供给键，该函数接收分量 `p`{.Agda}、它的容器 `s`{.Agda}、它们的成员关系，以及键同数码与 `p`{.Agda} 的有序对的等式 `ec`{.Agda}。记录是层化存在量化，目标也是，所以 `map♯`{.Agda} 以取值 `y`{.Agda}、输出的成员 `x`{.Agda}、条目的成员关系 `e∈`{.Agda}、成员关系 `x∈`{.Agda} 与关系 `cuts`{.Agda} 接续。
<!--ja-->
補助関数 `sndAll-in'`{.Agda} が鍵を供給し、関数は成分 `p`{.Agda}、その容器 `s`{.Agda}、それらの帰属、そして鍵が数項と `p`{.Agda} の対に等しいという等式 `ec`{.Agda} を受け取る。記録は層化存在量化であり、ゴールもそうなので、`map♯`{.Agda} が、値 `y`{.Agda}、出力の要素 `x`{.Agda}、項目の帰属 `e∈`{.Agda}、帰属 `x∈`{.Agda}、関係 `cuts`{.Agda} によって継続する。
<!--/-->

```agda
  all-in g c c∈ = sndAll-in' (λ p s s∈ p∈ ec →
    map♯ (λ { (y , x , (e∈ , (x∈ , cuts))) →
```

<!--en-->
As before, the table entry is presented as an element `eS`{.Agda} of `S`{.Agda}, and the environment `δ6`{.Agda} lists the sets that the clause binds up to the value.
<!--zh-->
与前面一样，表条目被呈现为 `S`{.Agda} 的元素 `eS`{.Agda}，环境 `δ6`{.Agda} 列出子句直到取值为止所约束的集合。
<!--ja-->
前と同じく、表の項目は `S`{.Agda} の要素 `eS`{.Agda} として提示され、環境 `δ6`{.Agda} は、節が値までに束縛する集合を並べる。
<!--/-->

```agda
      let eS = down (lookup T γ) (pr (c .fst) (y .fst)) e∈
          δ6 = y ∷ container eS c y refl .fst ∷ eS ∷ p ∷ s ∷ c ∷ γ
```

<!--en-->
The entry fills the existential over the table, and a second `fillSnd`{.Agda} fills the entry's `sndEx`{.Agda} with the value `y`{.Agda}. The member `x`{.Agda} of the output, together with `definesB-in`{.Agda} applied to the relation `Cuts`{.Agda} of the record, satisfies the last existential.
<!--zh-->
条目填充对表的存在量词，第二个 `fillSnd`{.Agda} 以取值 `y`{.Agda} 填充条目的 `sndEx`{.Agda}。输出的成员 `x`{.Agda}，连同把 `definesB-in`{.Agda} 作用于记录中的关系 `Cuts`{.Agda} 所得的结果，满足最后的存在量词。
<!--ja-->
項目は表上の存在量化子を埋め、二つ目の `fillSnd`{.Agda} は項目の `sndEx`{.Agda} を値 `y`{.Agda} で埋める。出力の要素 `x`{.Agda} は、記録の関係 `Cuts`{.Agda} に `definesB-in`{.Agda} を適用したものとともに、最後の存在量化子を満たす。
<!--/-->

```agda
      in eS , ( e∈ , fillSnd i0 (eS ∷ p ∷ s ∷ c ∷ γ) c y refl (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0))))
                       ∣ x , (x∈ , definesB-in i0 (sh 7 w) i1 (sh 7 (N f0)) (x ∷ δ6) (tg f0) cuts) ∣♯ i3 refl ) })
```

<!--en-->
The record comes from the hypothesis `g`{.Agda}, applied to the key, the component and the membership of the key, with the equation `ec`{.Agda} converted into an equation with `# 1`{.Agda} by the tag hypothesis.
<!--zh-->
记录来自假设 `g`{.Agda}，它作用于键、分量以及键的成员关系，等式 `ec`{.Agda} 由标签假设转换成与 `# 1`{.Agda} 的等式。
<!--ja-->
記録は仮定 `g`{.Agda} から得られ、それは鍵、成分、鍵の帰属に適用される。このとき等式 `ec`{.Agda} は、タグの仮定によって `# 1`{.Agda} との等式に変換される。
<!--/-->

```agda
      (g c p c∈ (ec ∙ cong (λ a → pr a (p .fst)) (tg f1))))
```

<!--en-->
The helper `sndAll-in'`{.Agda} fixes the first arguments of `sndAll-in`{.Agda}, namely the position of the numeral and the body of the clause, in the environment extended by the key.
<!--zh-->
辅助函数 `sndAll-in'`{.Agda} 固定 `sndAll-in`{.Agda} 的前几个参数，即数码的位置与子句的主体，所在环境由键扩充。
<!--ja-->
補助関数 `sndAll-in'`{.Agda} は、`sndAll-in`{.Agda} の最初の引数、すなわち数項の位置と節の本体を、鍵で拡張した環境で固定する。
<!--/-->

```agda
    where
    sndAll-in' = sndAll-in i0 (sh 1 (N f1))
      (∃̇∈ (var (sh 3 T)) (sndEx i0 i3 (∃̇∈ (var (sh 6 v)) (definesB i0 (sh 7 w) i1 (sh 7 (N f0)))))) (c ∷ γ)
```

</div>
</details>

<!--en-->
## Correctness of the description

With the clauses read as statements about sets, the description can be compared with the definable power set. The comparison needs more than `defAt`{.Agda}: the position `w`{.Agda} must hold a carrier `W`{.Agda}, the tags must hold their numerals, and `satAt`{.Agda} must hold, so that the set of keys and the table are the genuine ones. The module `DefRead`{.Agda} takes these as parameters and combines three readers. `SatRead`{.Agda} identifies the keys and the table values of the candidate with codes and satisfaction sets over `W`{.Agda}. `Read`{.Agda} turns the two clauses into records. `DefOf`{.Agda}, applied to the underlying set of `W`{.Agda} and opened as `DA`{.Agda}, provides for each formula `ψ`{.Agda} of one variable over the names of `W`{.Agda} its definable subset `DA.defSet ψ`{.Agda}.
<!--zh-->
## 描述的正确性

在把两条子句读成关于集合的陈述之后，就可以拿这条描述同可定义幂集作比较。比较所需要的不止 `defAt`{.Agda}：位置 `w`{.Agda} 必须保存一个载体 `W`{.Agda}，标签必须保存各自的数码，并且 `satAt`{.Agda} 必须成立，这样键集与表才是真正的那一个。模块 `DefRead`{.Agda} 把这些取作参数，并结合三个读取器。`SatRead`{.Agda} 把候选的键与表的取值等同于 `W`{.Agda} 上的码与满足关系集。`Read`{.Agda} 把两条子句变成记录。`DefOf`{.Agda} 作用于 `W`{.Agda} 的[底层]{.gloss}集合并打开为 `DA`{.Agda}，对 `W`{.Agda} 的名字上每个单变元公式 `ψ`{.Agda}，提供它的可定义子集 `DA.defSet ψ`{.Agda}。
<!--ja-->
## 記述の正しさ

二つの節を集合についての主張として読めるようになったので、記述を定義可能冪集合と比べられる。比較に必要なのは `defAt`{.Agda} だけではない。位置 `w`{.Agda} が台 `W`{.Agda} を保持し、タグがそれぞれの数項を保持し、さらに `satAt`{.Agda} が成り立って、鍵の集合と表が本物であることが要る。モジュール `DefRead`{.Agda} はこれらを引数にとり、三つの読み取りを組み合わせる。`SatRead`{.Agda} は候補の鍵と表の値を、`W`{.Agda} 上の符号と充足集合に同一視する。`Read`{.Agda} は二つの節を記録に変える。`DefOf`{.Agda} は `W`{.Agda} の基礎となる集合に適用されて `DA`{.Agda} として開かれ、`W`{.Agda} の名前の上の一変数の論理式 `ψ`{.Agda} のそれぞれに、その定義可能部分集合 `DA.defSet ψ`{.Agda} を与える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefRead {m : ℕ} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
  (qw : (lookup w γ) .fst ≡ W .fst) (tg : Tags γ N) (hs : ⟨ γ ⊨ satAt T w C E N ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The alphabet of `W`{.Agda} gives names to the members of `W`{.Agda}. The module `Match`{.Agda}, re-exported from the satisfaction chapter, gives `decodeAll`{.Agda}, which reads a canonical code of arity `n`{.Agda} back as the code of a formula.
<!--zh-->
`W`{.Agda} 的字母表给 `W`{.Agda} 的元素取名。模块 `Match`{.Agda} 由满足关系一章重新导出，它给出 `decodeAll`{.Agda}，把元数为 `n`{.Agda} 的典范的码读回某条公式的码。
<!--ja-->
`W`{.Agda} のアルファベットは `W`{.Agda} の要素に名前を付ける。充足関係の章から再輸出されるモジュール `Match`{.Agda} は `decodeAll`{.Agda} を与え、アリティ `n`{.Agda} の正準な符号を論理式の符号として読み戻す。
<!--/-->

```agda
  open Alphabet W
  open Match W
```

<!--en-->
The three readers are opened as private modules, `SR`{.Agda} for the satisfied description `hs`{.Agda}, `RD`{.Agda} for the two clauses and `DA`{.Agda} for the definable subsets of the underlying set of `W`{.Agda}.
<!--zh-->
三个读取器作为私有模块打开：`SR`{.Agda} 对应被满足的描述 `hs`{.Agda}，`RD`{.Agda} 对应两条子句，`DA`{.Agda} 对应 `W`{.Agda} 的[底层]{.gloss}集合的可定义子集。
<!--ja-->
三つの読み取りは非公開のモジュールとして開く。`SR`{.Agda} は充足された記述 `hs`{.Agda} に、`RD`{.Agda} は二つの節に、`DA`{.Agda} は `W`{.Agda} の基礎となる集合の定義可能部分集合に対応する。
<!--/-->

```agda
  private module SR = SatRead T w C E N γ W qw tg hs
  private module RD = Read v w T C N γ tg
  private module DA = DefOf (W .fst)
```

<!--en-->
Write `Vv`{.Agda}, `Wv`{.Agda} and `Tv`{.Agda} for the sets at the output, carrier and table positions.
<!--zh-->
记输出、载体与表这几个位置上的集合为 `Vv`{.Agda}、`Wv`{.Agda} 与 `Tv`{.Agda}。
<!--ja-->
出力、台、表の位置の集合を `Vv`{.Agda}、`Wv`{.Agda}、`Tv`{.Agda} と書く。
<!--/-->

```agda
  private
    Vv = (lookup v γ) .fst
    Wv = (lookup w γ) .fst

    Tv = (lookup T γ) .fst
```

<!--en-->
The cut relation compares sets of the hierarchy with a satisfaction set, which is an element of `S`{.Agda} over the relabelled formula. The function `toS`{.Agda} relabels the constant names of a formula of one variable as elements of `S`{.Agda} by `asConst`{.Agda}.
<!--zh-->
截出关系把层级的集合同满足关系集作比较，后者是重新标注后的公式的满足关系集，作为 `S`{.Agda} 的元素。函数 `toS`{.Agda} 借助 `asConst`{.Agda}，把单变元公式的常元名重新标注为 `S`{.Agda} 的元素。
<!--ja-->
切り出しの関係は、階層の集合を充足集合と比べる。充足集合は、付け替えた論理式のもので、`S`{.Agda} の要素である。関数 `toS`{.Agda} は `asConst`{.Agda} によって、一変数の論理式の定数名を `S`{.Agda} の要素に付け替える。
<!--/-->

```agda
    toS : Formula Ab 1 → Formula S 1
    toS = mapFo (asConst W)
```

<!--en-->
**Lemma** (`valOf`{.Agda}) A value recorded in the table at the key of a formula `ψ`{.Agda} is the satisfaction set of the relabelled `ψ`{.Agda}. **Proof** The reader `SR.T-out`{.Agda} identifies the value with the uniform satisfaction at the canonical key, and `val-at`{.Agda} identifies that value with the satisfaction set. Two equations of underlying sets are composed.
<!--zh-->
**引理** (`valOf`{.Agda}) 表在公式 `ψ`{.Agda} 的键处记录的取值，是重新标注后的 `ψ`{.Agda} 的满足关系集。**证明** 读取器 `SR.T-out`{.Agda} 把该取值等同于典范键处的一致满足关系，`val-at`{.Agda} 再把那个取值等同于满足关系集。两个[底层]{.gloss}集合的等式复合在一起。
<!--ja-->
**補題** (`valOf`{.Agda}) 論理式 `ψ`{.Agda} の鍵で表に記録された値は、付け替えた `ψ`{.Agda} の充足集合である。**証明** 読み取り `SR.T-out`{.Agda} が値を正準な鍵での一様な充足関係と同一視し、`val-at`{.Agda} がその値を充足集合と同一視する。基礎となる集合の二つの等式が合成される。
<!--/-->

```agda
    valOf : (ψ : Formula Ab 1) (c y : S) → c .fst ≡ (keyS W ψ) .fst → pr (c .fst) (y .fst) ∈ᵗ Tv
          → y .fst ≡ (Sat W (toS ψ)) .fst
    valOf ψ c y qc h = SR.T-out c y h .snd ∙ cong (λ p → p .fst) (val-at W W ψ c (SR.T-out c y h .fst) qc)
```

<!--en-->
**Lemma** (`inSat`{.Agda}) If a formula `ψ`{.Agda} of one variable holds at the name `q`{.Agda}, the one-entry environment of the member `ι q`{.Agda} lies in the satisfaction set of `ψ`{.Agda}. **Proof** The bridge theorem `defSet-Sat`{.Agda} identifies membership of `ι q`{.Agda} in `DA.defSet ψ`{.Agda} with membership of its one-entry environment in the satisfaction set. The former membership holds with the witness `q`{.Agda} and `hq`{.Agda}.
<!--zh-->
**引理** (`inSat`{.Agda}) 若单变元公式 `ψ`{.Agda} 在名字 `q`{.Agda} 处成立，则成员 `ι q`{.Agda} 的单条目环境属于 `ψ`{.Agda} 的满足关系集。**证明** 桥接定理 `defSet-Sat`{.Agda} 把 `ι q`{.Agda} 属于 `DA.defSet ψ`{.Agda} 等同于它的单条目环境属于满足关系集。前一个成员关系由见证 `q`{.Agda} 与 `hq`{.Agda} 成立。
<!--ja-->
**補題** (`inSat`{.Agda}) 一変数の論理式 `ψ`{.Agda} が名前 `q`{.Agda} で成り立つなら、要素 `ι q`{.Agda} の一項目の環境は `ψ`{.Agda} の充足集合に属する。**証明** 橋渡しの定理 `defSet-Sat`{.Agda} は、`ι q`{.Agda} が `DA.defSet ψ`{.Agda} に属することを、その一項目の環境が充足集合に属することと同一視する。`ι q`{.Agda} の `DA.defSet ψ`{.Agda} への帰属は、証人 `q`{.Agda} と `hq`{.Agda} により成り立つ。
<!--/-->

```agda
    inSat : (ψ : Formula Ab 1) (q : Ab) → ⟨ DA.smallSat ψ q ⟩
          → envOne (ι q) ∈ᵗ (Sat W (toS ψ)) .fst
    inSat ψ q hq = subst ⟨_⟩♯ (defSet-Sat W ψ q) ∣ (q , hq) , refl ∣♯
```

<!--en-->
**Lemma** (`cut≡`{.Agda}) If a set `x`{.Agda} is related by `Cuts`{.Agda} to the carrier and the satisfaction set of `ψ`{.Agda}, then the definable subset `DA.defSet ψ`{.Agda} equals `x`{.Agda}. **Proof** By extensionality it suffices to compare members. The relation `Cuts`{.Agda} is the pair `o`{.Agda}, `i`{.Agda} of its two halves.
<!--zh-->
**引理** (`cut≡`{.Agda}) 若集合 `x`{.Agda} 同载体与 `ψ`{.Agda} 的满足关系集满足 `Cuts`{.Agda}，则可定义子集 `DA.defSet ψ`{.Agda} 等于 `x`{.Agda}。**证明** 由外延性，只需比较成员。关系 `Cuts`{.Agda} 是它两半 `o`{.Agda}、`i`{.Agda} 的有序对。
<!--ja-->
**補題** (`cut≡`{.Agda}) 集合 `x`{.Agda} が台と `ψ`{.Agda} の充足集合に対して `Cuts`{.Agda} で関係づけられているなら、定義可能部分集合 `DA.defSet ψ`{.Agda} は `x`{.Agda} に等しい。**証明** 外延性により、要素を比べれば十分である。関係 `Cuts`{.Agda} は二つの半分 `o`{.Agda}、`i`{.Agda} の対である。
<!--/-->

```agda
    cut≡ : (ψ : Formula Ab 1) (x : S) → Cuts (x .fst) Wv ((Sat W (toS ψ)) .fst) → DA.defSet ψ ≡ x .fst
    cut≡ ψ x (o , i) = extensionality (DA.defSet ψ) (x .fst) fwd bwd
      where
```

<!--en-->
Let `z`{.Agda} be a member of `DA.defSet ψ`{.Agda}. This membership is a sheaf existential of a name `q`{.Agda} at which `ψ`{.Agda} holds, together with an equation `e`{.Agda} of `ι q`{.Agda} with `z`{.Agda}. The goal is a membership proposition, so `recΩ`{.Agda} eliminates it.
<!--zh-->
设 `z`{.Agda} 是 `DA.defSet ψ`{.Agda} 的成员。这一成员关系是使 `ψ`{.Agda} 成立的名字 `q`{.Agda} 与 `ι q`{.Agda} 同 `z`{.Agda} 的等式 `e`{.Agda} 的层化存在量化。目标是成员关系命题，所以 `recΩ`{.Agda} 消去它。
<!--ja-->
`z`{.Agda} を `DA.defSet ψ`{.Agda} の要素とする。この帰属は、`ψ`{.Agda} が成り立つ名前 `q`{.Agda} と、`ι q`{.Agda} が `z`{.Agda} に等しいという等式 `e`{.Agda} についての層化存在量化である。ゴールは帰属の命題なので、`recΩ`{.Agda} がそれを除去する。
<!--/-->

```agda
      fwd : (z : V♯) → z ∈ᵗ DA.defSet ψ → z ∈ᵗ x .fst
      fwd z = recΩ (z ∈ x .fst)
        (λ { ((q , hq) , e) →
```

<!--en-->
The member `z`{.Agda} belongs to the carrier, because `ι q`{.Agda} does by `ι∈`{.Agda}, and its one-entry environment is in the satisfaction set by `inSat`{.Agda}, transported along `e`{.Agda}. The second half `i`{.Agda} of the relation then puts `z`{.Agda} in `x`{.Agda}.
<!--zh-->
成员 `z`{.Agda} 属于载体，因为 `ι q`{.Agda} 由 `ι∈`{.Agda} 属于载体；它的单条目环境由 `inSat`{.Agda} 沿 `e`{.Agda} 传输后属于满足关系集。关系的后一半 `i`{.Agda} 于是把 `z`{.Agda} 放进 `x`{.Agda}。
<!--ja-->
要素 `z`{.Agda} は台に属する。`ι q`{.Agda} が `ι∈`{.Agda} により台に属するからである。その一項目の環境は、`inSat`{.Agda} を `e`{.Agda} に沿って輸送することで充足集合に属する。すると関係の後半 `i`{.Agda} が `z`{.Agda} を `x`{.Agda} に入れる。
<!--/-->

```agda
          i (down W z (subst (λ u → u ∈ᵗ W .fst) e (ι∈ q)))
            (subst (λ u → z ∈ᵗ u) (sym qw) (subst (λ u → u ∈ᵗ W .fst) e (ι∈ q)))
            (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) e (inSat ψ q hq)) })
```

<!--en-->
Conversely, let `z`{.Agda} be a member of `x`{.Agda}. The first half `o`{.Agda} of the relation gives the membership of `z`{.Agda} in the carrier and of its environment in the satisfaction set. The membership in the carrier is a membership in a set of the hierarchy, and `∈-asFiber`{.Agda} turns it into a name `fib`{.Agda}, together with a path back to `z`{.Agda}.
<!--zh-->
反过来，设 `z`{.Agda} 是 `x`{.Agda} 的成员。关系的前一半 `o`{.Agda} 给出 `z`{.Agda} 属于载体，以及它的环境属于满足关系集。属于载体是层级中集合的成员关系，`∈-asFiber`{.Agda} 把它变成名字 `fib`{.Agda} 以及回到 `z`{.Agda} 的路径。
<!--ja-->
逆に、`z`{.Agda} を `x`{.Agda} の要素とする。関係の前半 `o`{.Agda} は、`z`{.Agda} が台に属することと、その環境が充足集合に属することを与える。台への帰属は階層の集合への帰属であり、`∈-asFiber`{.Agda} がそれを名前 `fib`{.Agda} と `z`{.Agda} へ戻る経路にする。
<!--/-->

```agda
      bwd : (z : V♯) → z ∈ᵗ x .fst → z ∈ᵗ DA.defSet ψ
      bwd z hz =
        let zS = down x z hz
            zW = subst (λ u → z ∈ᵗ u) qw (o zS hz .fst)
            fib = ∈-asFiber zW
```

<!--en-->
Transport the environment membership along that path, apply `defSet-Sat`{.Agda} backwards to get the membership of `ι (fib .fst)`{.Agda} in `DA.defSet ψ`{.Agda}, and transport back along the same path to conclude that `z`{.Agda} belongs to `DA.defSet ψ`{.Agda}.
<!--zh-->
沿该路径传输环境的成员关系，反向使用 `defSet-Sat`{.Agda} 得到 `ι (fib .fst)`{.Agda} 属于 `DA.defSet ψ`{.Agda}，再沿同一路径传回，便得到 `z`{.Agda} 属于 `DA.defSet ψ`{.Agda}。
<!--ja-->
環境の帰属をその経路に沿って輸送し、`defSet-Sat`{.Agda} を逆向きに使って `ι (fib .fst)`{.Agda} が `DA.defSet ψ`{.Agda} に属することを得て、同じ経路に沿って戻せば、`z`{.Agda} が `DA.defSet ψ`{.Agda} に属することが従う。
<!--/-->

```agda
        in subst (λ u → u ∈ᵗ DA.defSet ψ) (fib .snd)
             (subst ⟨_⟩♯ (sym (defSet-Sat W ψ (fib .fst)))
               (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) (sym (fib .snd)) (o zS hz .snd)))
```

<!--en-->
**Lemma** (`cuts-of`{.Agda}) Conversely, if `DA.defSet ψ`{.Agda} equals `x`{.Agda}, then `x`{.Agda} is related by `Cuts`{.Agda} to the carrier and the satisfaction set of `ψ`{.Agda}. **Proof** We give the two halves `o`{.Agda} and `i`{.Agda}.
<!--zh-->
**引理** (`cuts-of`{.Agda}) 反过来，若 `DA.defSet ψ`{.Agda} 等于 `x`{.Agda}，则 `x`{.Agda} 同载体与 `ψ`{.Agda} 的满足关系集满足 `Cuts`{.Agda}。**证明** 我们给出两半 `o`{.Agda} 与 `i`{.Agda}。
<!--ja-->
**補題** (`cuts-of`{.Agda}) 逆に、`DA.defSet ψ`{.Agda} が `x`{.Agda} に等しいなら、`x`{.Agda} は台と `ψ`{.Agda} の充足集合に対して `Cuts`{.Agda} で関係づけられる。**証明** 二つの半分 `o`{.Agda} と `i`{.Agda} を与える。
<!--/-->

```agda
    cuts-of : (ψ : Formula Ab 1) (x : S) → DA.defSet ψ ≡ x .fst → Cuts (x .fst) Wv ((Sat W (toS ψ)) .fst)
    cuts-of ψ x e = o , i
      where
```

<!--en-->
For the first half, a member `z`{.Agda} of `x`{.Agda} is a member of `DA.defSet ψ`{.Agda} by the equation, hence a name `q`{.Agda} at which `ψ`{.Agda} holds, with an equation `eq`{.Agda} of `ι q`{.Agda} and `z`{.Agda}. The half is a pair of two memberships, and both goals are membership propositions, so each is proved by its own `recΩ`{.Agda}. The first component says that `z`{.Agda} lies in the carrier, which holds because `ι q`{.Agda} does, by `ι∈`{.Agda}.
<!--zh-->
对前一半，`x`{.Agda} 的成员 `z`{.Agda} 由该等式是 `DA.defSet ψ`{.Agda} 的成员，因而有使 `ψ`{.Agda} 成立的名字 `q`{.Agda}，并有 `ι q`{.Agda} 与 `z`{.Agda} 的等式 `eq`{.Agda}。这一半是两个成员关系的有序对，两个目标都是成员关系命题，所以各用自己的 `recΩ`{.Agda} 证明。第一个分量说 `z`{.Agda} 属于载体，这成立是因为 `ι q`{.Agda} 由 `ι∈`{.Agda} 属于载体。
<!--ja-->
前半では、`x`{.Agda} の要素 `z`{.Agda} は等式により `DA.defSet ψ`{.Agda} の要素であり、したがって `ψ`{.Agda} が成り立つ名前 `q`{.Agda} と、`ι q`{.Agda} と `z`{.Agda} の等式 `eq`{.Agda} がある。この半分は二つの帰属の対であり、どちらのゴールも帰属の命題なので、それぞれ自分の `recΩ`{.Agda} で証明される。第一成分は `z`{.Agda} が台に属することを述べ、これは `ι q`{.Agda} が `ι∈`{.Agda} により台に属するから成り立つ。
<!--/-->

```agda
      o : (z : S) → z .fst ∈ᵗ x .fst → (z .fst ∈ᵗ Wv) × (envOne (z .fst) ∈ᵗ (Sat W (toS ψ)) .fst)
      o z hz = recΩ (z .fst ∈ Wv)
                 (λ { ((q , hq) , eq) → subst (λ u → z .fst ∈ᵗ u) (sym qw) (subst (λ u → u ∈ᵗ W .fst) eq (ι∈ q)) })
                 (subst (λ u → z .fst ∈ᵗ u) (sym e) hz)
```

<!--en-->
The second component says that the environment of `z`{.Agda} lies in the satisfaction set. It follows from `inSat`{.Agda} for the same name `q`{.Agda}, transported along `eq`{.Agda}.
<!--zh-->
第二个分量说 `z`{.Agda} 的环境属于满足关系集。它由对同一个名字 `q`{.Agda} 的 `inSat`{.Agda} 沿 `eq`{.Agda} 传输得到。
<!--ja-->
第二成分は `z`{.Agda} の環境が充足集合に属することを述べる。それは、同じ名前 `q`{.Agda} についての `inSat`{.Agda} を `eq`{.Agda} に沿って輸送して得られる。
<!--/-->

```agda
             , recΩ (envOne (z .fst) ∈ (Sat W (toS ψ)) .fst)
                 (λ { ((q , hq) , eq) → subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) eq (inSat ψ q hq) })
                 (subst (λ u → z .fst ∈ᵗ u) (sym e) hz)
```

<!--en-->
For the second half, let `z`{.Agda} be in the carrier with its environment in the satisfaction set. As before, `∈-asFiber`{.Agda} gives a name `fib`{.Agda} for `z`{.Agda}, and the equation `e`{.Agda} transports the final membership into `x`{.Agda}.
<!--zh-->
对后一半，设 `z`{.Agda} 在载体中，且它的环境在满足关系集中。像前面一样，`∈-asFiber`{.Agda} 给出 `z`{.Agda} 的名字 `fib`{.Agda}，等式 `e`{.Agda} 把最后得到的成员关系传输到 `x`{.Agda} 中。
<!--ja-->
後半では、`z`{.Agda} が台に属し、その環境が充足集合に属するとする。前と同じく `∈-asFiber`{.Agda} が `z`{.Agda} の名前 `fib`{.Agda} を与え、等式 `e`{.Agda} が最終的な帰属を `x`{.Agda} へ輸送する。
<!--/-->

```agda
      i : (z : S) → z .fst ∈ᵗ Wv → envOne (z .fst) ∈ᵗ (Sat W (toS ψ)) .fst → z .fst ∈ᵗ x .fst

      i z hw he =
        let fib = ∈-asFiber (subst (λ u → z .fst ∈ᵗ u) qw hw)
        in subst (λ u → z .fst ∈ᵗ u) e
```

<!--en-->
The membership of the environment of `ι (fib .fst)`{.Agda} in the satisfaction set gives, by `defSet-Sat`{.Agda} read backwards, the membership of `ι (fib .fst)`{.Agda} in `DA.defSet ψ`{.Agda}. Transporting along the path of the fibre, and then along `e`{.Agda}, puts `z`{.Agda} in `x`{.Agda}.
<!--zh-->
`ι (fib .fst)`{.Agda} 的环境属于满足关系集，由反向读取的 `defSet-Sat`{.Agda} 给出 `ι (fib .fst)`{.Agda} 属于 `DA.defSet ψ`{.Agda}。沿纤维的路径传输，再沿 `e`{.Agda} 传输，就把 `z`{.Agda} 放进 `x`{.Agda}。
<!--ja-->
`ι (fib .fst)`{.Agda} の環境が充足集合に属することから、逆向きに読んだ `defSet-Sat`{.Agda} により、`ι (fib .fst)`{.Agda} が `DA.defSet ψ`{.Agda} に属することが得られる。ファイバーの経路に沿って、続いて `e`{.Agda} に沿って輸送すれば、`z`{.Agda} が `x`{.Agda} に入る。
<!--/-->

```agda
             (subst (λ u → u ∈ᵗ DA.defSet ψ) (fib .snd)
               (subst ⟨_⟩♯ (sym (defSet-Sat W ψ (fib .fst)))

                 (subst (λ u → envOne u ∈ᵗ (Sat W (toS ψ)) .fst) (sym (fib .snd)) he)))
```

<!--en-->
**Theorem** (`def-sound`{.Agda}) If `defAt`{.Agda} is satisfied, the position `v`{.Agda} holds the definable power set `𝒟ₒ W`{.Agda}. **Proof** By extensionality we show the two inclusions. The two clauses of `defAt`{.Agda} are named `hm`{.Agda} and `ha`{.Agda}.
<!--zh-->
**定理** (`def-sound`{.Agda}) 若 `defAt`{.Agda} 被满足，则位置 `v`{.Agda} 保存可定义幂集 `𝒟ₒ W`{.Agda}。**证明** 由外延性，我们证明两个包含关系。`defAt`{.Agda} 的两条子句分别记作 `hm`{.Agda} 与 `ha`{.Agda}。
<!--ja-->
**定理** (`def-sound`{.Agda}) `defAt`{.Agda} が充足されるなら、位置 `v`{.Agda} は定義可能冪集合 `𝒟ₒ W`{.Agda} を保持する。**証明** 外延性により、二つの包含を示す。`defAt`{.Agda} の二つの節を `hm`{.Agda} と `ha`{.Agda} と名付ける。
<!--/-->

```agda
  def-sound : ⟨ γ ⊨ defAt v w T C N ⟩♯ → Vv ≡ 𝒟ₒ (W .fst)
  def-sound hd = extensionality Vv (𝒟ₒ (W .fst)) fwd bwd
    where
    hm = defAt-out v w T C N γ hd .fst
    ha = defAt-out v w T C N γ hd .snd
```

<!--en-->
For the first inclusion, let `x`{.Agda} be a member of the output. The membership clause gives, by `mem-out`{.Agda}, a record of a key `c`{.Agda}, a component `p`{.Agda} and a value `y`{.Agda}. The goal `x ∈ 𝒟ₒ W`{.Agda} is a membership proposition, so `recΩ`{.Agda} eliminates the record, and a second `recΩ`{.Agda} eliminates the decoding of the key.
<!--zh-->
对第一个包含关系，设 `x`{.Agda} 是输出的成员。成员子句借助 `mem-out`{.Agda} 给出由键 `c`{.Agda}、分量 `p`{.Agda} 与取值 `y`{.Agda} 构成的记录。目标 `x ∈ 𝒟ₒ W`{.Agda} 是成员关系命题，所以 `recΩ`{.Agda} 消去记录，第二个 `recΩ`{.Agda} 消去键的解码。
<!--ja-->
第一の包含のために、`x`{.Agda} を出力の要素とする。帰属の節は `mem-out`{.Agda} により、鍵 `c`{.Agda}、成分 `p`{.Agda}、値 `y`{.Agda} の記録を与える。ゴール `x ∈ 𝒟ₒ W`{.Agda} は帰属の命題なので、`recΩ`{.Agda} が記録を除去し、二つ目の `recΩ`{.Agda} が鍵の復号を除去する。
<!--/-->

```agda
    fwd : (x : V♯) → x ∈ᵗ Vv → x ∈ᵗ 𝒟ₒ (W .fst)
    fwd x hx = recΩ (x ∈ 𝒟ₒ (W .fst))
      (λ { (c , p , y , (c∈ , (ec , (e∈ , cuts)))) → recΩ (x ∈ 𝒟ₒ (W .fst))
        (λ { (ψ , qp) →
```

<!--en-->
The key `c`{.Agda} is in the set of keys, hence a canonical code by `SR.C-out`{.Agda}, and it is the pair of `# 1`{.Agda} and `p`{.Agda}. So `decodeAll`{.Agda} gives merely a formula `ψ`{.Agda} of one variable with `p`{.Agda} equal to its code, by `qp`{.Agda}, and `c`{.Agda} is the key of `ψ`{.Agda}. The value `y`{.Agda} is then the satisfaction set of `ψ`{.Agda} by `valOf`{.Agda}, the relation `Cuts`{.Agda} is transported to that set, `cut≡`{.Agda} gives `DA.defSet ψ ≡ x`{.Agda}, and the introduction rule `𝒟ₒ-intro`{.Agda} concludes.
<!--zh-->
键 `c`{.Agda} 在键集中，因而由 `SR.C-out`{.Agda} 是典范的码，并且它是 `# 1`{.Agda} 与 `p`{.Agda} 的有序对。于是 `decodeAll`{.Agda} 仅仅给出一条单变元公式 `ψ`{.Agda}，使 `p`{.Agda} 等于它的码 (等式 `qp`{.Agda})，而 `c`{.Agda} 就是 `ψ`{.Agda} 的键。取值 `y`{.Agda} 于是由 `valOf`{.Agda} 是 `ψ`{.Agda} 的满足关系集，关系 `Cuts`{.Agda} 被传输到这个集合上，`cut≡`{.Agda} 给出 `DA.defSet ψ ≡ x`{.Agda}，引入规则 `𝒟ₒ-intro`{.Agda} 即得结论。
<!--ja-->
鍵 `c`{.Agda} は鍵の集合にあり、したがって `SR.C-out`{.Agda} により正準な符号であり、`# 1`{.Agda} と `p`{.Agda} の対である。そこで `decodeAll`{.Agda} が、`p`{.Agda} がその符号に等しい (等式 `qp`{.Agda}) ような一変数の論理式 `ψ`{.Agda} を単に与え、`c`{.Agda} は `ψ`{.Agda} の鍵となる。値 `y`{.Agda} は `valOf`{.Agda} により `ψ`{.Agda} の充足集合であり、関係 `Cuts`{.Agda} はその集合へ輸送され、`cut≡`{.Agda} が `DA.defSet ψ ≡ x`{.Agda} を与え、導入規則 `𝒟ₒ-intro`{.Agda} が結論を出す。
<!--/-->

```agda
          𝒟ₒ-intro (W .fst) x ∣ ψ , cut≡ ψ xS

            (subst (λ u → Cuts x Wv u) (valOf ψ c y (ec ∙ cong (pr (# 1)) qp) e∈) cuts) ∣♯ })
        (decodeAll c (SR.C-out c c∈) 1 (p .fst) ec) })
```

<!--en-->
The membership clause is read at `x`{.Agda} presented as an element `xS`{.Agda} of `S`{.Agda}, which `down`{.Agda} provides.
<!--zh-->
成员子句在 `x`{.Agda} 处读取，这里 `x`{.Agda} 被呈现为 `S`{.Agda} 的元素 `xS`{.Agda}，由 `down`{.Agda} 提供。
<!--ja-->
帰属の節は、`down`{.Agda} が与える `S`{.Agda} の要素 `xS`{.Agda} として提示された `x`{.Agda} のところで読まれる。
<!--/-->

```agda
      (RD.mem-out hm xS hx)
      where
      xS : S

      xS = down (lookup v γ) x hx
```

<!--en-->
For the second inclusion, let `x`{.Agda} be a member of `𝒟ₒ W`{.Agda}. By `𝒟ₒ-inv`{.Agda}, `x`{.Agda} is merely the set defined by some formula `ψ`{.Agda}, with an equation `e`{.Agda}. The goal is a membership proposition, so we may eliminate this formula, and again the sheaf existential that the covering clause returns.
<!--zh-->
对第二个包含关系，设 `x`{.Agda} 是 `𝒟ₒ W`{.Agda} 的成员。由 `𝒟ₒ-inv`{.Agda}，`x`{.Agda} 仅仅是某条公式 `ψ`{.Agda} 所定义的集合，附带等式 `e`{.Agda}。目标是成员关系命题，所以可以消去这条公式，以及覆盖子句返回的层化存在量化。
<!--ja-->
第二の包含のために、`x`{.Agda} を `𝒟ₒ W`{.Agda} の要素とする。`𝒟ₒ-inv`{.Agda} により、`x`{.Agda} は単にある論理式 `ψ`{.Agda} が定義する集合であり、等式 `e`{.Agda} が付随する。ゴールは帰属の命題なので、この論理式と、被覆の節が返す層化存在量化を除去してよい。
<!--/-->

```agda
    bwd : (x : V♯) → x ∈ᵗ 𝒟ₒ (W .fst) → x ∈ᵗ Vv
    bwd x hx = recΩ (x ∈ Vv)
      (λ { (ψ , e) → recΩ (x ∈ Vv)
        (λ { (y , x' , (e∈ , (x'∈ , cuts))) →
```

<!--en-->
Suppose the covering clause has returned a value `y`{.Agda} in the table and a member `x'`{.Agda} of the output, with the relation `Cuts`{.Agda}. The key is the key of `ψ`{.Agda}, so `valOf`{.Agda} identifies `y`{.Agda} with the satisfaction set of `ψ`{.Agda}, and `cut≡`{.Agda} gives `DA.defSet ψ ≡ x'`{.Agda}.
<!--zh-->
设覆盖子句返回了表中的一个取值 `y`{.Agda} 与输出的一个成员 `x'`{.Agda}，并带有关系 `Cuts`{.Agda}。这个键是 `ψ`{.Agda} 的键，所以 `valOf`{.Agda} 把 `y`{.Agda} 等同于 `ψ`{.Agda} 的满足关系集，`cut≡`{.Agda} 给出 `DA.defSet ψ ≡ x'`{.Agda}。
<!--ja-->
被覆の節が、表の値 `y`{.Agda} と、関係 `Cuts`{.Agda} をもつ出力の要素 `x'`{.Agda} を返したとする。この鍵は `ψ`{.Agda} の鍵なので、`valOf`{.Agda} が `y`{.Agda} を `ψ`{.Agda} の充足集合と同一視し、`cut≡`{.Agda} が `DA.defSet ψ ≡ x'`{.Agda} を与える。
<!--/-->

```agda
          subst (λ u → u ∈ᵗ Vv)

            (sym (cut≡ ψ x' (subst (λ u → Cuts (x' .fst) Wv u) (valOf ψ (keyS W ψ) y refl e∈) cuts)) ∙ e)
            x'∈ })
```

<!--en-->
Combined with `e`{.Agda}, this identifies `x'`{.Agda} with `x`{.Agda}, so the membership of `x'`{.Agda} in the output transports to `x`{.Agda}. The covering clause itself is applied to the key of `ψ`{.Agda}, which is a canonical code and therefore in the set of keys by `SR.C-in`{.Agda}. It is the pair of `# 1`{.Agda} and the code of `ψ`{.Agda}, whose second component `sndS`{.Agda} builds, so the equation of the key is `refl`{.Agda}.
<!--zh-->
同 `e`{.Agda} 结合，这把 `x'`{.Agda} 等同于 `x`{.Agda}，所以 `x'`{.Agda} 属于输出，传输后即 `x`{.Agda} 属于输出。覆盖子句本身被用于 `ψ`{.Agda} 的键，它是典范的码，因而由 `SR.C-in`{.Agda} 在键集中。它是 `# 1`{.Agda} 与 `ψ`{.Agda} 的码的有序对，后者的第二分量由 `sndS`{.Agda} 构造，所以键的等式就是 `refl`{.Agda}。
<!--ja-->
`e`{.Agda} とあわせると、これは `x'`{.Agda} を `x`{.Agda} と同一視するので、`x'`{.Agda} の出力への帰属は `x`{.Agda} へ輸送される。被覆の節そのものは `ψ`{.Agda} の鍵に適用される。それは正準な符号であり、したがって `SR.C-in`{.Agda} により鍵の集合にある。それは `# 1`{.Agda} と `ψ`{.Agda} の符号の対であり、その第二成分は `sndS`{.Agda} が構成するので、鍵の等式は `refl`{.Agda} である。
<!--/-->

```agda
        (RD.all-out ha (keyS W ψ) (sndS (keyS W ψ) (# 1) (cd ψ) refl) (SR.C-in (keyS W ψ) (key∈AllCodes W ψ)) refl) })
      (𝒟ₒ-inv (W .fst) x hx)
```

<!--en-->
**Theorem** (`def-complete`{.Agda}) Conversely, if the position `v`{.Agda} holds the definable power set `𝒟ₒ W`{.Agda}, then `defAt`{.Agda} is satisfied. **Proof** By `defAt-in`{.Agda} it suffices to prove the membership clause `mem`{.Agda} and the covering clause `all`{.Agda}, under the equation `qv`{.Agda}.
<!--zh-->
**定理** (`def-complete`{.Agda}) 反过来，若位置 `v`{.Agda} 保存可定义幂集 `𝒟ₒ W`{.Agda}，则 `defAt`{.Agda} 被满足。**证明** 由 `defAt-in`{.Agda}，只需在等式 `qv`{.Agda} 之下证明成员子句 `mem`{.Agda} 与覆盖子句 `all`{.Agda}。
<!--ja-->
**定理** (`def-complete`{.Agda}) 逆に、位置 `v`{.Agda} が定義可能冪集合 `𝒟ₒ W`{.Agda} を保持するなら、`defAt`{.Agda} は充足される。**証明** `defAt-in`{.Agda} により、等式 `qv`{.Agda} のもとで帰属の節 `mem`{.Agda} と被覆の節 `all`{.Agda} を証明すれば十分である。
<!--/-->

```agda
  def-complete : Vv ≡ 𝒟ₒ (W .fst) → ⟨ γ ⊨ defAt v w T C N ⟩♯
  def-complete qv = defAt-in v w T C N γ mem all
    where
```

<!--en-->
Both clauses use the table entry of a formula `ψ`{.Agda} of one variable. The value is the uniform satisfaction at the key of `ψ`{.Agda}, whose pair with the key lies in the table by `SR.T-in`{.Agda}, and which is the satisfaction set of `ψ`{.Agda} by `val-at`{.Agda}. This is where `satAt`{.Agda} supplies the existence of the entry.
<!--zh-->
两条子句都用到单变元公式 `ψ`{.Agda} 的表条目。取值是一致满足关系在 `ψ`{.Agda} 的键处的值，它同键的有序对由 `SR.T-in`{.Agda} 在表中，并且由 `val-at`{.Agda} 它是 `ψ`{.Agda} 的满足关系集。条目的存在性正是由 `satAt`{.Agda} 供给。
<!--ja-->
どちらの節も、一変数の論理式 `ψ`{.Agda} の表の項目を用いる。値は `ψ`{.Agda} の鍵での一様な充足関係であり、それと鍵の対は `SR.T-in`{.Agda} により表にあり、`val-at`{.Agda} により `ψ`{.Agda} の充足集合である。項目の存在を供給するのは `satAt`{.Agda} である。
<!--/-->

```agda
    entry : (ψ : Formula Ab 1) → Σ[ y ∶ S ] ((pr ((keyS W ψ) .fst) (y .fst) ∈ᵗ Tv) × (y .fst ≡ (Sat W (toS ψ)) .fst))
    entry ψ = Table.val W W (keyS W ψ) (key∈AllCodes W ψ)
            , ( SR.T-in (keyS W ψ) (key∈AllCodes W ψ)
              , cong (λ p → p .fst) (val-at W W ψ (keyS W ψ) (key∈AllCodes W ψ) refl) )
```

<!--en-->
For the membership clause, `mem-in`{.Agda} asks, for each member `x`{.Agda} of the output, for a record. The member `x`{.Agda} belongs to `𝒟ₒ W`{.Agda} by `qv`{.Agda}, so `𝒟ₒ-inv`{.Agda}, in the last line, gives merely a formula `ψ`{.Agda} with `e`{.Agda}: `DA.defSet ψ ≡ x`{.Agda}. The record is built under `map♯`{.Agda}.
<!--zh-->
对成员子句，`mem-in`{.Agda} 要求为输出的每个成员 `x`{.Agda} 给出一份记录。成员 `x`{.Agda} 由 `qv`{.Agda} 属于 `𝒟ₒ W`{.Agda}，所以最后一行的 `𝒟ₒ-inv`{.Agda} 仅仅给出一条公式 `ψ`{.Agda} 与等式 `e`{.Agda}：`DA.defSet ψ ≡ x`{.Agda}。记录在 `map♯`{.Agda} 之下构造。
<!--ja-->
帰属の節について、`mem-in`{.Agda} は出力の各要素 `x`{.Agda} に記録を求める。要素 `x`{.Agda} は `qv`{.Agda} により `𝒟ₒ W`{.Agda} に属するので、最後の行の `𝒟ₒ-inv`{.Agda} が、論理式 `ψ`{.Agda} と等式 `e`{.Agda} (`DA.defSet ψ ≡ x`{.Agda}) を単に与える。記録は `map♯`{.Agda} の下で構成される。
<!--/-->

```agda
    mem : ⟨ γ ⊨ memAt v w T C N ⟩♯
    mem = RD.mem-in (λ x x∈ → map♯
      (λ { (ψ , e) →
```

<!--en-->
The record consists of the key of `ψ`{.Agda}, the component of that key built by `sndS`{.Agda}, and the value of the table entry. The key belongs to the set of keys by `SR.C-in`{.Agda}.
<!--zh-->
记录由 `ψ`{.Agda} 的键、由 `sndS`{.Agda} 构造的该键的分量，以及表条目的取值组成。键由 `SR.C-in`{.Agda} 属于键集。
<!--ja-->
記録は、`ψ`{.Agda} の鍵、`sndS`{.Agda} が構成するその鍵の成分、表の項目の値からなる。鍵は `SR.C-in`{.Agda} により鍵の集合に属する。
<!--/-->

```agda
        keyS W ψ , sndS (keyS W ψ) (# 1) (cd ψ) refl , entry ψ .fst
        , ( SR.C-in (keyS W ψ) (key∈AllCodes W ψ)
```

<!--en-->
The equation of the key with the pair of `# 1`{.Agda} and the component holds by `refl`{.Agda}. The entry is in the table by `SR.T-in`{.Agda}, and the relation `Cuts`{.Agda} is `cuts-of`{.Agda} for `e`{.Agda}, transported along the identification of the value with the satisfaction set.
<!--zh-->
键同 `# 1`{.Agda} 与分量的有序对的等式由 `refl`{.Agda} 成立。条目由 `SR.T-in`{.Agda} 在表中，关系 `Cuts`{.Agda} 是对 `e`{.Agda} 的 `cuts-of`{.Agda}，沿取值与满足关系集的等同传输。
<!--ja-->
鍵が `# 1`{.Agda} と成分の対に等しいという等式は `refl`{.Agda} により成り立つ。項目は `SR.T-in`{.Agda} により表にあり、関係 `Cuts`{.Agda} は `e`{.Agda} についての `cuts-of`{.Agda} を、値と充足集合の同一視に沿って輸送したものである。
<!--/-->

```agda
          , ( refl
            , ( entry ψ .snd .fst
              , subst (λ u → Cuts (x .fst) Wv u) (sym (entry ψ .snd .snd)) (cuts-of ψ x e) ) ) ) })
```

<!--en-->
The formula `ψ`{.Agda} comes from the last line, which applies `𝒟ₒ-inv`{.Agda} to `x`{.Agda} after moving it into `𝒟ₒ W`{.Agda} along `qv`{.Agda}. It exists only as a sheaf existential, so the record is built inside `map♯`{.Agda} and no formula is chosen.
<!--zh-->
公式 `ψ`{.Agda} 来自最后一行，它把 `x`{.Agda} 沿 `qv`{.Agda} 移入 `𝒟ₒ W`{.Agda} 后，对它使用 `𝒟ₒ-inv`{.Agda}。它只是层化存在量化，所以记录在 `map♯`{.Agda} 之内构造，没有选取任何公式。
<!--ja-->
論理式 `ψ`{.Agda} は最後の行から得られる。そこでは、`x`{.Agda} を `qv`{.Agda} に沿って `𝒟ₒ W`{.Agda} へ移したうえで `𝒟ₒ-inv`{.Agda} を適用する。それは層化存在量化として存在するだけなので、記録は `map♯`{.Agda} の内側で構成され、論理式は選ばれない。
<!--/-->

```agda
      (𝒟ₒ-inv (W .fst) (x .fst) (subst (λ u → x .fst ∈ᵗ u) qv x∈)))
```

<!--en-->
For the covering clause, `all-in`{.Agda} asks, for each key `c`{.Agda} in the set of keys that is the pair of `# 1`{.Agda} and a component `p`{.Agda}, for a record. The key `c`{.Agda} is a canonical code by `SR.C-out`{.Agda}, so `decodeAll`{.Agda}, in the last line, gives merely a formula `ψ`{.Agda} with `qp`{.Agda} showing that `p`{.Agda} is its code. The record is built under `map♯`{.Agda}.
<!--zh-->
对覆盖子句，`all-in`{.Agda} 要求为键集中每个是 `# 1`{.Agda} 与分量 `p`{.Agda} 的有序对的键 `c`{.Agda} 给出一份记录。键 `c`{.Agda} 由 `SR.C-out`{.Agda} 是典范的码，所以最后一行的 `decodeAll`{.Agda} 仅仅给出一条公式 `ψ`{.Agda}，`qp`{.Agda} 说明 `p`{.Agda} 是它的码。记录在 `map♯`{.Agda} 之下构造。
<!--ja-->
被覆の節について、`all-in`{.Agda} は、鍵の集合の鍵 `c`{.Agda} で `# 1`{.Agda} と成分 `p`{.Agda} の対であるものそれぞれに記録を求める。鍵 `c`{.Agda} は `SR.C-out`{.Agda} により正準な符号なので、最後の行の `decodeAll`{.Agda} が、`p`{.Agda} がその符号であることを示す `qp`{.Agda} をもつ論理式 `ψ`{.Agda} を単に与える。記録は `map♯`{.Agda} の下で構成される。
<!--/-->

```agda
    all : ⟨ γ ⊨ allAt v w T C N ⟩♯
    all = RD.all-in (λ c p c∈ ec → map♯
      (λ { (ψ , qp) →
```

<!--en-->
The equation `qp`{.Agda} turns the equation of `c`{.Agda} with the pair of `# 1`{.Agda} and `p`{.Agda} into the statement that `c`{.Agda} is the key of `ψ`{.Agda}.
<!--zh-->
等式 `qp`{.Agda} 把 `c`{.Agda} 同 `# 1`{.Agda} 与 `p`{.Agda} 的有序对的等式，变成 `c`{.Agda} 是 `ψ`{.Agda} 的键这一陈述。
<!--ja-->
等式 `qp`{.Agda} は、`c`{.Agda} が `# 1`{.Agda} と `p`{.Agda} の対に等しいという等式を、`c`{.Agda} が `ψ`{.Agda} の鍵であるという主張に変える。
<!--/-->

```agda
        let qc : c .fst ≡ (keyS W ψ) .fst
            qc = ec ∙ cong (pr (# 1)) qp
```

<!--en-->
The member of the output is the definable subset `DA.defSet ψ`{.Agda}. It belongs to `𝒟ₒ W`{.Agda} by the introduction rule `𝒟ₒ-intro`{.Agda}, with the witness `ψ`{.Agda}, hence to the position `v`{.Agda} by `qv`{.Agda}, and `down`{.Agda} presents it as an element `xS`{.Agda} of `S`{.Agda}.
<!--zh-->
输出的成员是可定义子集 `DA.defSet ψ`{.Agda}。它由引入规则 `𝒟ₒ-intro`{.Agda} (见证为 `ψ`{.Agda}) 属于 `𝒟ₒ W`{.Agda}，因而由 `qv`{.Agda} 属于位置 `v`{.Agda}，`down`{.Agda} 把它呈现为 `S`{.Agda} 的元素 `xS`{.Agda}。
<!--ja-->
出力の要素は定義可能部分集合 `DA.defSet ψ`{.Agda} である。それは導入規則 `𝒟ₒ-intro`{.Agda} (証人は `ψ`{.Agda}) により `𝒟ₒ W`{.Agda} に属し、したがって `qv`{.Agda} により位置 `v`{.Agda} に属する。`down`{.Agda} がそれを `S`{.Agda} の要素 `xS`{.Agda} として提示する。
<!--/-->

```agda
            xS : S
            xS = down (lookup v γ) (DA.defSet ψ)
                   (subst (λ u → DA.defSet ψ ∈ᵗ u) (sym qv) (𝒟ₒ-intro (W .fst) (DA.defSet ψ) ∣ ψ , refl ∣♯))
```

<!--en-->
The record consists of the table value of `ψ`{.Agda} and the member `xS`{.Agda}. The table entry is in the table at `c`{.Agda}, after transporting along the identification of `c`{.Agda} with the key of `ψ`{.Agda}.
<!--zh-->
记录由 `ψ`{.Agda} 的表取值与成员 `xS`{.Agda} 组成。表条目在 `c`{.Agda} 处属于表，这是沿 `c`{.Agda} 与 `ψ`{.Agda} 的键的等同传输得到的。
<!--ja-->
記録は、`ψ`{.Agda} の表の値と要素 `xS`{.Agda} からなる。表の項目は、`c`{.Agda} と `ψ`{.Agda} の鍵の同一視に沿って輸送することで、`c`{.Agda} のところで表に属する。
<!--/-->

```agda
        in entry ψ .fst , xS
         , ( subst (λ u → pr u ((entry ψ .fst) .fst) ∈ᵗ Tv) (sym qc) (entry ψ .snd .fst)
```

<!--en-->
The member `DA.defSet ψ`{.Agda} is in the output, and the relation `Cuts`{.Agda} between `DA.defSet ψ`{.Agda}, the carrier and the value is `cuts-of`{.Agda} at the trivial equation, transported along the identification of the value with the satisfaction set.
<!--zh-->
成员 `DA.defSet ψ`{.Agda} 在输出中，`DA.defSet ψ`{.Agda}、载体与取值之间的关系 `Cuts`{.Agda} 是在平凡等式处的 `cuts-of`{.Agda}，沿取值与满足关系集的等同传输。
<!--ja-->
要素 `DA.defSet ψ`{.Agda} は出力にあり、`DA.defSet ψ`{.Agda}、台、値の間の関係 `Cuts`{.Agda} は、自明な等式での `cuts-of`{.Agda} を、値と充足集合の同一視に沿って輸送したものである。
<!--/-->

```agda
           , ( subst (λ u → DA.defSet ψ ∈ᵗ u) (sym qv) (𝒟ₒ-intro (W .fst) (DA.defSet ψ) ∣ ψ , refl ∣♯)
             , subst (λ u → Cuts (DA.defSet ψ) Wv u) (sym (entry ψ .snd .snd)) (cuts-of ψ xS refl) ) ) })
```

<!--en-->
The decoding of the key, given by `decodeAll`{.Agda}, closes the construction. No formula is chosen: it is used only inside the sheaf existential.
<!--zh-->
由 `decodeAll`{.Agda} 给出的键的解码完成了构造。没有选取任何公式，它只在层化存在量化之内被使用。
<!--ja-->
`decodeAll`{.Agda} が与える鍵の復号が構成を閉じる。論理式は選ばれず、層化存在量化の内側でのみ使われる。
<!--/-->

```agda
      (decodeAll c (SR.C-out c c∈) 1 (p .fst) ec))
```

</div>
</details>

<!--en-->
## The exported statements

The two directions are exported as theorems about arbitrary positions. In both, the position `w`{.Agda} holds the carrier `W`{.Agda}, the tags are correct, and `satAt`{.Agda} holds for the table, the set of keys and the tower.

**Theorem** (`def-sound`{.Agda}) If `defAt`{.Agda} is satisfied, then the position `v`{.Agda} holds `𝒟ₒ W`{.Agda}.
<!--zh-->
## 输出的陈述

两个方向都作为关于任意位置的定理输出。在两者中，位置 `w`{.Agda} 保存载体 `W`{.Agda}，标签正确，并且 `satAt`{.Agda} 对表、键集与塔成立。

**定理** (`def-sound`{.Agda}) 若 `defAt`{.Agda} 被满足，则位置 `v`{.Agda} 保存 `𝒟ₒ W`{.Agda}。
<!--ja-->
## 輸出される主張

二つの方向は、任意の位置についての定理として輸出される。どちらでも、位置 `w`{.Agda} は台 `W`{.Agda} を保持し、タグは正しく、`satAt`{.Agda} は表、鍵の集合、塔について成り立つ。

**定理** (`def-sound`{.Agda}) `defAt`{.Agda} が充足されるなら、位置 `v`{.Agda} は `𝒟ₒ W`{.Agda} を保持する。
<!--/-->

```agda
def-sound : ∀ {m} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
          → (lookup w γ) .fst ≡ W .fst → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
          → ⟨ γ ⊨ defAt v w T C N ⟩♯ → (lookup v γ) .fst ≡ 𝒟ₒ (W .fst)
def-sound v w T C E N γ W qw tg hs = DefRead.def-sound v w T C E N γ W qw tg hs
```

<!--en-->
**Theorem** (`def-complete`{.Agda}) If the position `v`{.Agda} holds `𝒟ₒ W`{.Agda}, then `defAt`{.Agda} is satisfied.
<!--zh-->
**定理** (`def-complete`{.Agda}) 若位置 `v`{.Agda} 保存 `𝒟ₒ W`{.Agda}，则 `defAt`{.Agda} 被满足。
<!--ja-->
**定理** (`def-complete`{.Agda}) 位置 `v`{.Agda} が `𝒟ₒ W`{.Agda} を保持するなら、`defAt`{.Agda} は充足される。
<!--/-->

```agda
def-complete : ∀ {m} (v w T C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (W : S)
             → (lookup w γ) .fst ≡ W .fst → Tags γ N → ⟨ γ ⊨ satAt T w C E N ⟩♯
             → (lookup v γ) .fst ≡ 𝒟ₒ (W .fst) → ⟨ γ ⊨ defAt v w T C N ⟩♯
def-complete v w T C E N γ W qw tg hs = DefRead.def-complete v w T C E N γ W qw tg hs
```

<!--en-->
## Recap

The bounded formula `defAt`{.Agda}, certified by `Δ₀-defAt`{.Agda}, says that a candidate set consists of the subsets of the carrier cut out by the satisfaction sets that the table records at keys of arity one. Its two clauses, membership and covering, are read as records of a key, a table entry and a cut relation, and the cut relation agrees with the definable subset of a formula. Under `satAt`{.Agda}, with the carrier and the tags calibrated, `defAt`{.Agda} holds exactly when the candidate is the definable power set (`def-sound`{.Agda} and `def-complete`{.Agda}). Both directions use the formula that decodes a key only as a sheaf existential, so no defining formula is chosen for a subset, and the power set described is the definable one, not the full internal power set. The next chapter defines [adequate stages]{.term-ref #adequate-stage}, which contain the witness sets used by these internal descriptions.
<!--zh-->
## 小结

有界公式 `defAt`{.Agda} (其证书是 `Δ₀-defAt`{.Agda}) 说，候选集合由载体的这样一些子集组成：它们由表在元数为一的键处记录的满足关系集截出。它的两条子句，成员子句与覆盖子句，被读成由键、表条目与截出关系组成的记录，而截出关系同一条公式的可定义子集一致。在 `satAt`{.Agda} 之下，载体与标签已经校准时，`defAt`{.Agda} 成立当且仅当候选是可定义幂集 (`def-sound`{.Agda} 与 `def-complete`{.Agda})。两个方向都只在层化存在量化之内解码键，所以没有为任何子集选定定义它的公式，所描述的幂集是可定义幂集，而不是完整的内部幂集。下一章定义[充分层]{.term-ref #adequate-stage}，它含有这些内部描述所用的见证集合。
<!--ja-->
## まとめ

有界な論理式 `defAt`{.Agda} (その証明書は `Δ₀-defAt`{.Agda}) は、候補の集合が、表がアリティ一の鍵で記録する充足集合によって台から切り出される部分集合からなることを述べる。その二つの節、帰属と被覆は、鍵、表の項目、切り出しの関係の記録として読まれ、切り出しの関係は論理式の定義可能部分集合と一致する。`satAt`{.Agda} のもとで、台とタグが校正されているとき、`defAt`{.Agda} が成り立つことは候補が定義可能冪集合であることと同値である (`def-sound`{.Agda} と `def-complete`{.Agda})。どちらの方向も鍵を層化存在量化の内側でしか復号しないので、部分集合に定義する論理式は選ばれず、記述される冪集合は完全な内部の冪集合ではなく、定義可能なものである。次の章は[十分な段階]{.term-ref #adequate-stage}を定義する。それは、これらの内部記述が使う証人の集合を含む。
<!--/-->
