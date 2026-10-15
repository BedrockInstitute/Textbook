```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Definable subsets of a set
<!--zh-->
# 集合的可定义子集
<!--ja-->
# 集合の定義可能な部分集合
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import Base.InternalClassical using ( hasSize; sizeBy; ∧-small; ∨̃-small; ⇒-small )
```

<!--en-->
This chapter defines the operator `Def`{.Agda}, which collects the definable subsets of a set: those that a first-order formula defines, with parameters from the set, in the structure that membership induces on it. Satisfaction is read inside that structure and is small, so the result is again a set; the chapter proves the membership theorem `defSet-mem`{.Agda} and, for transitive sets, that a set is included in its `Def`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章定义算子 `Def`{.Agda}，它收集一个集合的可定义子集，即以该集合的元素为参数、由一阶公式在成员关系诱导的结构内所定义的子集。满足关系在该结构内部读取，并且是小的，因此结果仍是一个集合；本章证明成员关系定理 `defSet-mem`{.Agda}，并证明对传递集，集合包含于它的 `Def`{.Agda}。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は作用素 `Def`{.Agda} を定義する。これは集合の定義可能部分集合、すなわちその集合の元をパラメータとし、帰属関係が誘導する構造の中で一階論理式によって定義される部分集合を集める。充足関係はその構造の内部で読まれ、小さいので、結果もまた集合である。帰属関係の定理 `defSet-mem`{.Agda} を示し、推移的集合がその `Def`{.Agda} に含まれることを示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Definability {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; rec♯; map♯; module Connectives )
open import Base.InternalClassical using ( ¬¬→∥∥♯₀; ¬¬♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; sheafUniform; module TruthView; _↾_ )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈; ⊤̇ )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( mapΔ₀; ⊨-map )
import FOL.Semantics
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮̃ᵥ; extensionality; ∈-small; locallySmall )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ω♯r using ( sett-out )
```

<!--en-->
## Satisfaction inside a set

Which subsets of a set `A`{.Agda} can be singled out by a first-order formula? The answer is collected in one set, `Def`{.Agda}, and its definition rests on two choices. The formulas take the members of `A`{.Agda} as their constants, so the parameters come from `A`{.Agda}. And satisfaction is read in the structure that membership induces on `A`{.Agda}, where the quantifiers range over the members of `A`{.Agda} only. Opening the structure `𝒮̃ᵥ`{.Agda} brings the carrier `S`{.Agda} and the relation `_∈ˢ_`{.Agda} into scope, and `TruthView`{.Agda} supplies the Type-valued membership `_∈ᵗ_`{.Agda} and the notion `Transitive`{.Agda} of a transitive class. The connectives of the null propositions come from `Connectives`{.Agda}.
<!--zh-->
## 集合内部的满足关系

集合 `A`{.Agda} 的哪些子集可以由一阶公式挑选出来？答案收集在一个集合 `Def`{.Agda} 中，它的定义基于两个选择。公式以 `A`{.Agda} 的成员为常元，所以参数来自 `A`{.Agda}。满足关系则在成员关系于 `A`{.Agda} 上诱导的结构中读取，那里量词只在 `A`{.Agda} 的成员上取值。打开结构 `𝒮̃ᵥ`{.Agda}，载体 `S`{.Agda} 与关系 `_∈ˢ_`{.Agda} 进入作用域，`TruthView`{.Agda} 则提供 Type 值的成员关系 `_∈ᵗ_`{.Agda} 与传递类的概念 `Transitive`{.Agda}。零化命题的联结词来自 `Connectives`{.Agda}。
<!--ja-->
## 集合の内部での充足関係

集合 `A`{.Agda} のどの部分集合が一階論理式で取り出せるだろうか。答えは一つの集合 `Def`{.Agda} に集められ、その定義は二つの選択に基づく。論理式は `A`{.Agda} の成員を定数とするので、パラメータは `A`{.Agda} から来る。そして充足は、帰属関係が `A`{.Agda} の上に誘導する構造の中で読まれ、そこでは量化子は `A`{.Agda} の成員だけを動く。構造 `𝒮̃ᵥ`{.Agda} を開くと台 `S`{.Agda} と関係 `_∈ˢ_`{.Agda} がスコープに入り、`TruthView`{.Agda} が Type 値の帰属関係 `_∈ᵗ_`{.Agda} と推移的クラスの概念 `Transitive`{.Agda} を与える。零化命題の結合子は `Connectives`{.Agda} から来る。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
open Connectives {ℓ}
```

<!--en-->
## The definable subsets of a set

Everything below is relative to one set `A`{.Agda}, so it lives in the module `DefOf`{.Agda}. The class `M`{.Agda} selects the members of `A`{.Agda}, and the structure `𝒮M`{.Agda} is the one that `𝒮̃ᵥ`{.Agda} induces on them. A formula with constants from the presentation `⟪ A ⟫`{.Agda} is read in this structure, and the constant `m`{.Agda} denotes the member `ι m`{.Agda}. The truth value of such a formula lives at level `ℓ-suc ℓ`{.Agda}, one level above the index types of sets. Every quantifier of such a formula is bounded by `A`{.Agda}, so each truth value has a small copy, and a small copy can index a set. This is how the subset that a formula defines becomes a set of the hierarchy.
<!--zh-->
## 集合的可定义子集

以下一切都相对于一个集合 `A`{.Agda}，所以都在模块 `DefOf`{.Agda} 中。类 `M`{.Agda} 选出 `A`{.Agda} 的成员，结构 `𝒮M`{.Agda} 就是 `𝒮̃ᵥ`{.Agda} 在这些成员上诱导的结构。以呈现 `⟪ A ⟫`{.Agda} 的成员为常元的公式在这个结构中读取，常元 `m`{.Agda} 指称成员 `ι m`{.Agda}。这样的公式的真值位于等级 `ℓ-suc ℓ`{.Agda}，比集合的索引类型高一级。这样的公式的每个量词都以 `A`{.Agda} 为界，所以每个真值都有小副本，而小副本可以为集合充当索引。公式所定义的子集就是这样成为累积层级的集合的。
<!--ja-->
## 集合の定義可能部分集合

以下はすべて一つの集合 `A`{.Agda} に相対的なので、モジュール `DefOf`{.Agda} の中にある。クラス `M`{.Agda} は `A`{.Agda} の成員を選び、構造 `𝒮M`{.Agda} は `𝒮̃ᵥ`{.Agda} がそれらの上に誘導する構造である。提示 `⟪ A ⟫`{.Agda} の成員を定数とする論理式はこの構造の中で読まれ、定数 `m`{.Agda} は成員 `ι m`{.Agda} を指す。そのような論理式の真理値はレベル `ℓ-suc ℓ`{.Agda}、すなわち集合の添字型より一つ上にある。そのような論理式の量化子はどれも `A`{.Agda} で有界なので、各真理値は小さな複製をもち、小さな複製は集合の添字になれる。こうして論理式が定義する部分集合は階層の集合になる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module DefOf (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`M`{.Agda}) The class of members of `A`{.Agda} assigns to each set `x`{.Agda} the proposition that `x`{.Agda} belongs to `A`{.Agda}.
<!--zh-->
**定义** (`M`{.Agda}) `A`{.Agda} 的成员类给每个集合 `x`{.Agda} 指派命题「`x`{.Agda} 属于 `A`{.Agda}」。
<!--ja-->
**定義** (`M`{.Agda}) `A`{.Agda} の成員のクラスは、各集合 `x`{.Agda} に、`x`{.Agda} が `A`{.Agda} に属するという命題を割り当てる。
<!--/-->

```agda
  M : S → hProp (ℓ-suc ℓ)
  M x = (x ∈ˢ A) .fst
```

<!--en-->
**Definition** (`SM`{.Agda}) The carrier of the induced structure consists of the sets of the class `M`{.Agda}, that is, the sets together with a proof that they belong to `A`{.Agda}.
<!--zh-->
**定义** (`SM`{.Agda}) 诱导结构的载体由类 `M`{.Agda} 的集合构成，也就是集合连同它属于 `A`{.Agda} 的证明。
<!--ja-->
**定義** (`SM`{.Agda}) 誘導された構造の台は、クラス `M`{.Agda} の集合、すなわち集合とそれが `A`{.Agda} に属する証明の組からなる。
<!--/-->

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)
```

<!--en-->
**Definition** (`𝒮M`{.Agda}) The induced structure is the restriction `𝒮̃ᵥ ↾ M`{.Agda}. Its equality and membership are those of the hierarchy, read on first components.
<!--zh-->
**定义** (`𝒮M`{.Agda}) 诱导结构是限制 `𝒮̃ᵥ ↾ M`{.Agda}。它的等词与成员关系就是累积层级的，作用于第一分量。
<!--ja-->
**定義** (`𝒮M`{.Agda}) 誘導された構造は制限 `𝒮̃ᵥ ↾ M`{.Agda} である。その等号と帰属関係は階層のものであり、第一成分の上で読む。
<!--/-->

```agda
  𝒮M : ZFStructure (ℓ-suc ℓ) _
  𝒮M = 𝒮̃ᵥ ↾ M
```

<!--en-->
**Construction** (`ι`{.Agda}) The constants are the members of the presentation `⟪ A ⟫`{.Agda}. The constant `m`{.Agda} denotes the member `⟪ A ⟫↪ m`{.Agda}, together with the proof `member A m`{.Agda} that it belongs to `A`{.Agda}.
<!--zh-->
**构造** (`ι`{.Agda}) 常元是呈现 `⟪ A ⟫`{.Agda} 的成员。常元 `m`{.Agda} 指称成员 `⟪ A ⟫↪ m`{.Agda}，连同它属于 `A`{.Agda} 的证明 `member A m`{.Agda}。
<!--ja-->
**構成** (`ι`{.Agda}) 定数は提示 `⟪ A ⟫`{.Agda} の成員である。定数 `m`{.Agda} は成員 `⟪ A ⟫↪ m`{.Agda} を、それが `A`{.Agda} に属する証明 `member A m`{.Agda} とともに指す。
<!--/-->

```agda
  ι : ⟪ A ⟫ → SM
  ι m = ⟪ A ⟫↪ m , member A m
```

<!--en-->
We interpret the formulas with constants from `⟪ A ⟫`{.Agda} in the structure `𝒮M`{.Agda}, with the truth values `sheafTruth SM`{.Agda}. The module `SemanticsM.At`{.Agda} fixes the constant interpretation `ι`{.Agda}. We rename its satisfaction relation to `_⊨ᵐ_`{.Agda} and its evaluation of terms to `⟦_⟧ᵐ`{.Agda}, and we export them. From here on, satisfaction means this relation, with the quantifiers confined to the members of `A`{.Agda}.
<!--zh-->
我们在结构 `𝒮M`{.Agda} 中解释以 `⟪ A ⟫`{.Agda} 的成员为常元的公式，真值取 `sheafTruth SM`{.Agda}。模块 `SemanticsM.At`{.Agda} 固定常元解释 `ι`{.Agda}。我们把它的满足关系改名为 `_⊨ᵐ_`{.Agda}，把词项求值改名为 `⟦_⟧ᵐ`{.Agda}，并将它们导出。从这里起，满足关系一律指这个关系，量词只限于 `A`{.Agda} 的成员。
<!--ja-->
`⟪ A ⟫`{.Agda} の成員を定数とする論理式を、構造 `𝒮M`{.Agda} の中で、真理値 `sheafTruth SM`{.Agda} によって解釈する。モジュール `SemanticsM.At`{.Agda} は定数解釈 `ι`{.Agda} を固定する。その充足関係を `_⊨ᵐ_`{.Agda}、項の評価を `⟦_⟧ᵐ`{.Agda} と改名して公開する。以降、充足とはこの関係を指し、量化子は `A`{.Agda} の成員に限られる。
<!--/-->

```agda
  module SemanticsM = FOL.Semantics 𝒮M (sheafTruth SM)
  open SemanticsM.At ⟪ A ⟫ ι renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ ) public
```

<!--en-->
The truth value of a formula lives at level `ℓ-suc ℓ`{.Agda}, because its quantifiers range over the members of `A`{.Agda} as elements of the hierarchy. Every quantifier is nevertheless bounded by `A`{.Agda}, and `A`{.Agda} has the small type of members `⟪ A ⟫`{.Agda}. So a small copy can be built by induction on the formula, with no assumption beyond the presentations of sets. The atoms have small copies because the hierarchy is locally small (`∈-small`{.Agda}, `locallySmall`{.Agda}). The connectives preserve small copies, by `∧-small`{.Agda}, `∨̃-small`{.Agda} and `⇒-small`{.Agda}, and `sizeBy`{.Agda} builds a small copy from implications in both directions. A quantifier over the members of `A`{.Agda} becomes a quantifier over `⟪ A ⟫`{.Agda}. The helpers are sealed, so that later chapters see only the copies.

**Lemma** (`from`{.Agda}) Every member of `A`{.Agda} has a name in `⟪ A ⟫`{.Agda}: `∈-asFiber`{.Agda} gives the name and the path, and the path between the sets lifts to `SM`{.Agda} because membership in `A`{.Agda} is a proposition.
<!--zh-->
公式的真值位于等级 `ℓ-suc ℓ`{.Agda}，因为它的量词在作为[层级]{.term-ref #hierarchy}元素的 `A`{.Agda} 的成员上取值。然而每个量词都以 `A`{.Agda} 为界，而 `A`{.Agda} 有小的成员类型 `⟪ A ⟫`{.Agda}。因此小副本可以对公式归纳地构造，除了集合的呈现之外无需任何假设。原子公式有小副本，因为[层级]{.term-ref #hierarchy}是局部小的 (`∈-small`{.Agda}、`locallySmall`{.Agda})。联结词由 `∧-small`{.Agda}、`∨̃-small`{.Agda} 与 `⇒-small`{.Agda} 保持小副本，`sizeBy`{.Agda} 则由两个方向的蕴涵构造小副本。对 `A`{.Agda} 的成员的量词变为对 `⟪ A ⟫`{.Agda} 的量词。这些辅助引理都被封装，后面各章只看到副本。

**引理** (`from`{.Agda}) `A`{.Agda} 的每个成员在 `⟪ A ⟫`{.Agda} 中都有名字：`∈-asFiber`{.Agda} 给出名字与路径，由于属于 `A`{.Agda} 是命题，集合之间的路径可以提升到 `SM`{.Agda}。
<!--ja-->
論理式の真理値はレベル `ℓ-suc ℓ`{.Agda} にある。その量化子は、階層の要素としての `A`{.Agda} の成員を動くからである。しかし量化子はどれも `A`{.Agda} で有界であり、`A`{.Agda} は小さな成員の型 `⟪ A ⟫`{.Agda} をもつ。したがって小さな複製は、集合の提示のほかに仮定なしで、論理式についての帰納で構成できる。原子論理式は、階層が局所的に小さいので小さな複製をもつ (`∈-small`{.Agda}、`locallySmall`{.Agda})。結合子は `∧-small`{.Agda}、`∨̃-small`{.Agda}、`⇒-small`{.Agda} により小さな複製を保ち、`sizeBy`{.Agda} は両方向の含意から小さな複製を作る。`A`{.Agda} の成員についての量化子は `⟪ A ⟫`{.Agda} についての量化子になる。補助の定義は不透明にされ、後の章は複製だけを見る。

**補題** (`from`{.Agda}) `A`{.Agda} の各成員は `⟪ A ⟫`{.Agda} の中に名前をもつ。`∈-asFiber`{.Agda} が名前とパスを与え、`A`{.Agda} への所属は命題なので、集合の間のパスは `SM`{.Agda} へ持ち上がる。
<!--/-->

```agda
  opaque
    from : (x : SM) → Σ[ m ∶ ⟪ A ⟫ ] (ι m ≡ x)
    from x = ∈-asFiber (x .snd) .fst , Σ≡Prop (λ y → M y .snd) (∈-asFiber (x .snd) .snd)
```

<!--en-->
**Lemma** (`allS`{.Agda}) A universal quantifier over the members of `A`{.Agda} has a small copy when its body has small copies `sB`{.Agda}: the copy quantifies over the names `m`{.Agda} of `⟪ A ⟫`{.Agda}. Forward, a proof for all members is read at `ι m`{.Agda}. Backward, a member `x`{.Agda} is reached through its name `from x`{.Agda}.
<!--zh-->
**引理** (`allS`{.Agda}) 当主体有小副本 `sB`{.Agda} 时，对 `A`{.Agda} 的成员的全称量词有小副本：副本对 `⟪ A ⟫`{.Agda} 中的名字 `m`{.Agda} 作量化。正向，对所有成员的证明在 `ι m`{.Agda} 处读取。反向，成员 `x`{.Agda} 经由它的名字 `from x`{.Agda} 达到。
<!--ja-->
**補題** (`allS`{.Agda}) 本体が小さな複製 `sB`{.Agda} をもつとき、`A`{.Agda} の成員についての全称量化子は小さな複製をもつ。複製は `⟪ A ⟫`{.Agda} の名前 `m`{.Agda} について量化する。順方向では、すべての成員についての証明を `ι m`{.Agda} で読む。逆方向では、成員 `x`{.Agda} にその名前 `from x`{.Agda} を通って到達する。
<!--/-->

```agda
    allS : (B : SM → Ω♯⁺ ℓ) → ((x : SM) → hasSize ℓ (B x .fst))
         → hasSize ℓ ((∀[ x ∶ SM ] B x) .fst)
```

<!--en-->
**Proof** `sizeBy`{.Agda} takes the copy and the two directions.
<!--zh-->
**证明** `sizeBy`{.Agda} 接受这个副本与两个方向。
<!--ja-->
**証明** `sizeBy`{.Agda} が複製と二つの向きを受け取る。
<!--/-->

```agda
    allS B sB = sizeBy (∀[ x ∶ SM ] B x)
      (((m : ⟪ A ⟫) → ⟨ sB (ι m) .fst ⟩) , isPropΠ λ m → ⟨ sB (ι m) .fst ⟩isProp)
      (λ H m → equivFun (sB (ι m) .snd) (H (ι m)))
      (λ K x → subst (λ y → ⟨ B y ⟩♯) (from x .snd)
                 (invEq (sB (ι (from x .fst)) .snd) (K (from x .fst))))
```

<!--en-->
**Lemma** (`someS`{.Agda}) An existential quantifier over the members of `A`{.Agda} has a small copy: the reflection `¬¬♯ W`{.Agda}, the double negation of the small type `W`{.Agda} of suitable names. Forward, the sheaf existential is eliminated into the null proposition `¬¬♯ W`{.Agda}. Backward, `¬¬→∥∥♯₀`{.Agda} turns the double negation of a small existence into the sheaf existential at the same level, and `map♯`{.Agda} reads each name back as a member.
<!--zh-->
**引理** (`someS`{.Agda}) 对 `A`{.Agda} 的成员的存在量词有小副本：反射 `¬¬♯ W`{.Agda}，即由合适的名字组成的小类型 `W`{.Agda} 的双重否定。正向，层化存在量化被消去到零化命题 `¬¬♯ W`{.Agda} 中。反向，`¬¬→∥∥♯₀`{.Agda} 把小的存在的双重否定变成同一等级上的层化存在量化，`map♯`{.Agda} 把每个名字读回为成员。
<!--ja-->
**補題** (`someS`{.Agda}) `A`{.Agda} の成員についての存在量化子は小さな複製をもつ。それは反射 `¬¬♯ W`{.Agda}、すなわち適切な名前からなる小さな型 `W`{.Agda} の二重否定である。順方向では、層化存在量化を零化命題 `¬¬♯ W`{.Agda} へ除去する。逆方向では、`¬¬→∥∥♯₀`{.Agda} が小さな存在の二重否定を同じレベルの層化存在量化に変え、`map♯`{.Agda} が各名前を成員として読み戻す。
<!--/-->

```agda
    someS : (B : SM → Ω♯⁺ ℓ) → ((x : SM) → hasSize ℓ (B x .fst))
          → hasSize ℓ ((∃̃[ x ∶ SM ] B x) .fst)
```

<!--en-->
**Proof** Again `sizeBy`{.Agda} takes the copy and the two directions. The forward direction eliminates the sheaf existential into the null proposition `¬¬♯ W`{.Agda} by `rec♯`{.Agda}.
<!--zh-->
**证明** 同样由 `sizeBy`{.Agda} 接受副本与两个方向。正向由 `rec♯`{.Agda} 把层化存在量化消去到零化命题 `¬¬♯ W`{.Agda} 中。
<!--ja-->
**証明** これも `sizeBy`{.Agda} が複製と二つの向きを受け取る。順方向では、`rec♯`{.Agda} が層化存在量化を零化命題 `¬¬♯ W`{.Agda} へ除去する。
<!--/-->

```agda
    someS B sB = sizeBy (∃̃[ x ∶ SM ] B x) (¬¬♯ W .fst)
      (rec♯ (¬¬♯ W .fst) (¬¬♯ W .snd) λ u k →
```

<!--en-->
It gives the refutation `k`{.Agda} of `W`{.Agda} a name for the witness: `from`{.Agda} presents the witness by a name, and the small copy of `B`{.Agda} holds at that name, after transport along the equation that `from`{.Agda} supplies.
<!--zh-->
它把见证的名字交给 `W`{.Agda} 的反驳 `k`{.Agda}：`from`{.Agda} 用一个名字呈现见证，沿 `from`{.Agda} 提供的等式传输之后，`B`{.Agda} 的小副本在该名字处成立。
<!--ja-->
順方向は、`W`{.Agda} の反駁 `k`{.Agda} に証人の名前を渡す。`from`{.Agda} が証人を名前で提示し、`from`{.Agda} の与える等式に沿って輸送すると、`B`{.Agda} の小さな複製がその名前で成り立つ。
<!--/-->

```agda
         k (from (u .fst) .fst
           , equivFun (sB (ι (from (u .fst) .fst)) .snd)
               (subst (λ y → ⟨ B y ⟩♯) (sym (from (u .fst) .snd)) (u .snd))))
```

<!--en-->
The backward direction turns the double negation into a sheaf existential of a name by `¬¬→∥∥♯₀`{.Agda}, and `map♯`{.Agda} sends the name to its member, reading the property back through `invEq`{.Agda}.
<!--zh-->
反向由 `¬¬→∥∥♯₀`{.Agda} 把双重否定变成关于名字的层化存在量化，`map♯`{.Agda} 再把名字送到它的成员，并经 `invEq`{.Agda} 读回性质。
<!--ja-->
逆方向では、`¬¬→∥∥♯₀`{.Agda} が二重否定を名前についての層化存在量化に変え、`map♯`{.Agda} が名前をその成員へ送り、`invEq`{.Agda} を通して性質を読み戻す。
<!--/-->

```agda
      (λ nn → map♯ (λ w → ι (w .fst) , invEq (sB (ι (w .fst)) .snd) (w .snd)) (¬¬→∥∥♯₀ nn))
      where
```

<!--en-->
The type `W`{.Agda} collects the names whose members satisfy the small copy of the body; it is small.
<!--zh-->
类型 `W`{.Agda} 收集其成员满足主体的小副本的名字，它是小的。
<!--ja-->
型 `W`{.Agda} は、成員が本体の小さな複製を満たす名前を集めたものであり、小さい。
<!--/-->

```agda
      W : Type ℓ
      W = Σ[ m ∶ ⟪ A ⟫ ] ⟨ sB (ι m) .fst ⟩
```

<!--en-->
Satisfaction has small copies also for formulas whose constants are interpreted by any map `κ : K → SM`{.Agda} into the members of `A`{.Agda}, not only by `ι`{.Agda}. The submodule below fixes `κ`{.Agda}; `Z`{.Agda} is the semantics at that interpretation.
<!--zh-->
不只是由 `ι`{.Agda} 解释的公式，常元由任意映射 `κ : K → SM`{.Agda} 解释到 `A`{.Agda} 的成员中的公式，其满足关系也有小副本。下面的子模块固定 `κ`{.Agda}；`Z`{.Agda} 是该解释下的语义。
<!--ja-->
`ι`{.Agda} で解釈される論理式に限らず、定数を `A`{.Agda} の成員への任意の写像 `κ : K → SM`{.Agda} で解釈する論理式でも、充足は小さな複製をもつ。以下の部分モジュールは `κ`{.Agda} を固定し、`Z`{.Agda} はその解釈での意味論である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {ℓk : Level} {K : Type ℓk} (κ : K → SM) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`sat-small`{.Agda}) The truth value of a formula in an environment has a small copy. The proof is by induction on the formula: atoms by local smallness, the connectives by the kit, falsity by `sizeBy`{.Agda}, and the quantifiers, bounded or not, by `allS`{.Agda} and `someS`{.Agda}. The generality in `κ`{.Agda} lets a later chapter read formulas with other constants in the same structure.
<!--zh-->
**引理** (`sat-small`{.Agda}) 公式在环境中的真值有小副本。证明对公式归纳：原子公式用局部小性，联结词用上面的工具，假用 `sizeBy`{.Agda}，量词 (无论有界与否) 用 `allS`{.Agda} 与 `someS`{.Agda}。对 `κ`{.Agda} 的一般性让后面的一章能在同一结构中读带其他常元的公式。
<!--ja-->
**補題** (`sat-small`{.Agda}) 環境における論理式の真理値は小さな複製をもつ。証明は論理式についての帰納法による。原子論理式は局所的な小ささで、結合子は上の道具で、偽は `sizeBy`{.Agda} で、量化子は有界かどうかによらず `allS`{.Agda} と `someS`{.Agda} で扱う。`κ`{.Agda} についての一般性により、後の章は別の定数をもつ論理式を同じ構造の中で読める。
<!--/-->

```agda
    private module Z = SemanticsM.At K κ using ( _⊨_; ⟦_⟧ )
    opaque
      sat-small : ∀ {n} (φ : Formula K n) (δ : Vec SM n) → hasSize ℓ ((δ Z.⊨ φ) .fst)
```

<!--en-->
Atomic formulas have small copies because the hierarchy is locally small.
<!--zh-->
原子公式有小副本，因为[层级]{.term-ref #hierarchy}是局部小的。
<!--ja-->
原子論理式は、階層が局所的に小さいので小さな複製をもつ。
<!--/-->

```agda
      sat-small (t ∈̇ u)  δ = ∈-small (Z.⟦ t ⟧ δ .fst) (Z.⟦ u ⟧ δ .fst)
      sat-small (t ≐ u)  δ = locallySmall (Z.⟦ t ⟧ δ .fst) (Z.⟦ u ⟧ δ .fst)
```

<!--en-->
The connectives combine the copies of their parts, and falsity has the empty type as its copy.
<!--zh-->
联结词组合其各部分的副本，假则以空类型为副本。
<!--ja-->
結合子は部分の複製を組み合わせ、偽は空型を複製とする。
<!--/-->

```agda
      sat-small (φ ∧̇ ψ)  δ = ∧-small (δ Z.⊨ φ) (δ Z.⊨ ψ) (sat-small φ δ) (sat-small ψ δ)
      sat-small (φ ∨̇ ψ)  δ = ∨̃-small (δ Z.⊨ φ) (δ Z.⊨ ψ) (sat-small φ δ) (sat-small ψ δ)
      sat-small (φ ⇒̇ ψ)  δ = ⇒-small (δ Z.⊨ φ) (δ Z.⊨ ψ) (sat-small φ δ) (sat-small ψ δ)
      sat-small ⊥̇        δ = sizeBy ⊥ (⊥* , isProp⊥*) (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
```

<!--en-->
The quantifiers range over the members of `A`{.Agda}, so `someS`{.Agda} and `allS`{.Agda} apply to the copies of the body given by the induction.
<!--zh-->
量词在 `A`{.Agda} 的成员上取值，所以 `someS`{.Agda} 与 `allS`{.Agda} 作用于归纳给出的主体副本。
<!--ja-->
量化子は `A`{.Agda} の成員を動くので、帰納法が与える本体の複製に `someS`{.Agda} と `allS`{.Agda} を適用する。
<!--/-->

```agda
      sat-small (∃̇ φ)    δ = someS (λ x → (x ∷ δ) Z.⊨ φ) (λ x → sat-small φ (x ∷ δ))
      sat-small (∀̇ φ)    δ = allS (λ x → (x ∷ δ) Z.⊨ φ) (λ x → sat-small φ (x ∷ δ))
```

<!--en-->
A bounded universal quantifier is a universal quantifier of an implication, whose copy combines the copy of membership with that of the body.
<!--zh-->
有界全称量词是对一个蕴涵的全称量化，这个蕴涵的副本由成员关系的副本与主体的副本组合而成。
<!--ja-->
有界な全称量化子は含意の全称量化であり、その含意の複製は所属の複製と本体の複製を組み合わせたものである。
<!--/-->

```agda
      sat-small (∀̇∈ t φ) δ =
        allS (λ x → (x .fst ∈ˢ Z.⟦ t ⟧ δ .fst) ⇒ ((x ∷ δ) Z.⊨ φ))
          (λ x → ⇒-small (x .fst ∈ˢ Z.⟦ t ⟧ δ .fst) ((x ∷ δ) Z.⊨ φ)
                   (∈-small (x .fst) (Z.⟦ t ⟧ δ .fst)) (sat-small φ (x ∷ δ)))
```

<!--en-->
Dually, a bounded existential quantifier is an existential quantifier of a conjunction.
<!--zh-->
对偶地，有界存在量词是对一个合取的存在量化。
<!--ja-->
双対的に、有界な存在量化子は連言の存在量化である。
<!--/-->

```agda
      sat-small (∃̇∈ t φ) δ =
        someS (λ x → (x .fst ∈ˢ Z.⟦ t ⟧ δ .fst) ∧ ((x ∷ δ) Z.⊨ φ))
          (λ x → ∧-small (x .fst ∈ˢ Z.⟦ t ⟧ δ .fst) ((x ∷ δ) Z.⊨ φ)
                   (∈-small (x .fst) (Z.⟦ t ⟧ δ .fst)) (sat-small φ (x ∷ δ)))
```

</div>
</details>

<!--en-->
**Corollary** (`⊨ᵐ-small`{.Agda}) In particular, satisfaction with the constants of `⟪ A ⟫`{.Agda}, interpreted by `ι`{.Agda}, has small copies.
<!--zh-->
**推论** (`⊨ᵐ-small`{.Agda}) 特别地，以 `⟪ A ⟫`{.Agda} 的成员为常元、由 `ι`{.Agda} 解释的满足关系有小副本。
<!--ja-->
**系** (`⊨ᵐ-small`{.Agda}) 特に、`⟪ A ⟫`{.Agda} の成員を定数とし `ι`{.Agda} で解釈する充足は小さな複製をもつ。
<!--/-->

```agda
  ⊨ᵐ-small : ∀ {n} (φ : Formula ⟪ A ⟫ n) (δ : Vec SM n) → hasSize ℓ ((δ ⊨ᵐ φ) .fst)
  ⊨ᵐ-small = sat-small ι
```

<!--en-->
**Construction** (`smallSat`{.Agda}) For a formula `φ`{.Agda} with one free variable and a member `m`{.Agda} of the presentation, `smallSat φ m`{.Agda} is the small copy of satisfaction in the environment whose single entry is `ι m`{.Agda}. Any constants in `φ`{.Agda} are interpreted by `ι`{.Agda}, so the parameters of `φ`{.Agda} enter through constants and the entry of the environment only fixes where the free variable is evaluated.
<!--zh-->
**构造** (`smallSat`{.Agda}) 对只有一个自由变元的公式 `φ`{.Agda} 与呈现的成员 `m`{.Agda}，`smallSat φ m`{.Agda} 是在唯一一项为 `ι m`{.Agda} 的环境中满足关系的小副本。`φ`{.Agda} 中出现的常元都由 `ι`{.Agda} 解释，所以 `φ`{.Agda} 的参数经由常元进入，环境中的那一项只是固定自由变元在何处求值。
<!--ja-->
**構成** (`smallSat`{.Agda}) 自由変数が一つの論理式 `φ`{.Agda} と提示の成員 `m`{.Agda} に対し、`smallSat φ m`{.Agda} は、唯一の項が `ι m`{.Agda} である環境での充足の小さな複製である。`φ`{.Agda} の定数は `ι`{.Agda} で解釈されるので、`φ`{.Agda} のパラメータは定数を通して入り、環境の項は自由変数をどこで評価するかを固定するだけである。
<!--/-->

```agda
  smallSat : Formula ⟪ A ⟫ 1 → ⟪ A ⟫ → hProp ℓ
  smallSat φ m = ⊨ᵐ-small φ (ι m ∷ []) .fst
```

<!--en-->
**Lemma** (`sat→`{.Agda}) The small copy implies satisfaction, by the inverse of the equivalence that `⊨ᵐ-small`{.Agda} provides.
<!--zh-->
**引理** (`sat→`{.Agda}) 小副本蕴涵满足关系，这用 `⊨ᵐ-small`{.Agda} 所提供的等价的逆映射。
<!--ja-->
**補題** (`sat→`{.Agda}) 小さな複製は充足を含意する。`⊨ᵐ-small`{.Agda} の与える同値の逆写像による。
<!--/-->

```agda
  sat→ : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → ⟨ smallSat φ m ⟩ → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯
  sat→ φ m = invEq (⊨ᵐ-small φ (ι m ∷ []) .snd)
```

<!--en-->
**Lemma** (`sat←`{.Agda}) Satisfaction implies the small copy, by the forward map of the same equivalence.
<!--zh-->
**引理** (`sat←`{.Agda}) 满足关系蕴涵小副本，这用同一个等价的正向映射。
<!--ja-->
**補題** (`sat←`{.Agda}) 充足は小さな複製を含意する。同じ同値の順方向の写像による。
<!--/-->

```agda
  sat← : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫) → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯ → ⟨ smallSat φ m ⟩
  sat← φ m = equivFun (⊨ᵐ-small φ (ι m ∷ []) .snd)
```

<!--en-->
**Construction** (`defSet`{.Agda}) The subset defined by `φ`{.Agda} is indexed by the members `m`{.Agda} of the presentation at which the small copy of `φ`{.Agda} holds, and embeds them by `⟪ A ⟫↪`{.Agda}.
<!--zh-->
**构造** (`defSet`{.Agda}) `φ`{.Agda} 所定义的子集，以呈现中使 `φ`{.Agda} 的小副本成立的成员 `m`{.Agda} 为索引，并由 `⟪ A ⟫↪`{.Agda} 嵌入它们。
<!--ja-->
**構成** (`defSet`{.Agda}) `φ`{.Agda} が定義する部分集合は、提示の成員のうち `φ`{.Agda} の小さな複製が成り立つ `m`{.Agda} で添字づけられ、それらを `⟪ A ⟫↪`{.Agda} で埋め込む。
<!--/-->

```agda
  defSet : Formula ⟪ A ⟫ 1 → S
  defSet φ = sett (Σ[ m ∶ ⟪ A ⟫ ] ⟨ smallSat φ m ⟩) (λ p → ⟪ A ⟫↪ (p .fst))
```

<!--en-->
**Construction** (`Def`{.Agda}) The set `Def`{.Agda} collects the subsets defined by all formulas, and is indexed by the formulas themselves. A formula is an element of an inductive type at level `ℓ`{.Agda}, so it is a legitimate small index: the syntax serves as the index set.
<!--zh-->
**构造** (`Def`{.Agda}) 集合 `Def`{.Agda} 收集所有公式所定义的子集，以公式本身为索引。公式是等级 `ℓ`{.Agda} 的归纳类型的元素，所以是合法的小索引：语法充当索引集。
<!--ja-->
**構成** (`Def`{.Agda}) 集合 `Def`{.Agda} はすべての論理式が定義する部分集合を集め、論理式そのものを添字とする。論理式はレベル `ℓ`{.Agda} の帰納型の要素なので、正当な小さな添字である。構文が添字集合として働く。
<!--/-->

```agda
  Def : S
  Def = sett (Formula ⟪ A ⟫ 1) defSet
```

<!--en-->
**Lemma** (`defSet⊆A`{.Agda}) A subset defined by a formula is a subset of `A`{.Agda}. A member of `defSet φ`{.Agda} is the image of an index, which belongs to `A`{.Agda} by `member`{.Agda}. The target is null, so `sett-out`{.Agda} applies.
<!--zh-->
**引理** (`defSet⊆A`{.Agda}) 由公式定义的子集是 `A`{.Agda} 的子集。`defSet φ`{.Agda} 的成员是某个索引的像，它由 `member`{.Agda} 属于 `A`{.Agda}。目标是零化命题，所以 `sett-out`{.Agda} 可用。
<!--ja-->
**補題** (`defSet⊆A`{.Agda}) 論理式が定義する部分集合は `A`{.Agda} の部分集合である。`defSet φ`{.Agda} の成員はある添字の像であり、`member`{.Agda} により `A`{.Agda} に属する。目標は零化命題なので `sett-out`{.Agda} が使える。
<!--/-->

```agda
  defSet⊆A : (φ : Formula ⟪ A ⟫ 1) (y : S) → y ∈ᵗ defSet φ → y ∈ᵗ A
  defSet⊆A φ y = sett-out (M y) ((y ∈ˢ A) .snd) λ t q → subst (_∈ᵗ A) q (member A (t .fst))
```

<!--en-->
**Lemma** (`defSet-mem`{.Agda}) This is the membership theorem. A member `⟪ A ⟫↪ m`{.Agda} of `A`{.Agda} belongs to `defSet φ`{.Agda} exactly when `φ`{.Agda} is satisfied in the induced structure at `m`{.Agda}. By `Ω♯⁺≡`{.Agda}, the equality of the two truth values follows from an implication in each direction.
<!--zh-->
**引理** (`defSet-mem`{.Agda}) 这是成员关系定理。`A`{.Agda} 的成员 `⟪ A ⟫↪ m`{.Agda} 属于 `defSet φ`{.Agda}，当且仅当 `φ`{.Agda} 在诱导结构中于 `m`{.Agda} 处被满足。由 `Ω♯⁺≡`{.Agda}，两个真值的相等由两个方向的蕴涵得到。
<!--ja-->
**補題** (`defSet-mem`{.Agda}) これが帰属関係の定理である。`A`{.Agda} の成員 `⟪ A ⟫↪ m`{.Agda} が `defSet φ`{.Agda} に属するのは、`φ`{.Agda} が誘導された構造の `m`{.Agda} で充足されるとき、かつそのときに限る。`Ω♯⁺≡`{.Agda} により、二つの真理値の等式は各向きの含意から従う。
<!--/-->

```agda
  defSet-mem : (φ : Formula ⟪ A ⟫ 1) (m : ⟪ A ⟫)
             → (⟪ A ⟫↪ m ∈ˢ defSet φ) ≡ ((ι m ∷ []) ⊨ᵐ φ)
  defSet-mem φ m = Ω♯⁺≡ fwd bwd
    where
```

<!--en-->
A membership in `defSet φ`{.Agda} is a point of the fibre, an index `t`{.Agda} whose image is the member. By `↪-inj`{.Agda}, the first component of `t`{.Agda} is `m`{.Agda}, and `sat→`{.Agda} converts the small copy at `t`{.Agda} into satisfaction. The target is null, so `sett-out`{.Agda} applies.
<!--zh-->
`defSet φ`{.Agda} 中的成员关系是纤维中的一点，也就是像为该成员的索引 `t`{.Agda}。由 `↪-inj`{.Agda}，`t`{.Agda} 的第一分量就是 `m`{.Agda}，`sat→`{.Agda} 把 `t`{.Agda} 处的小副本转换成满足关系。目标是零化命题，所以 `sett-out`{.Agda} 可用。
<!--ja-->
`defSet φ`{.Agda} への帰属関係はファイバーの点、すなわち像がその成員である添字 `t`{.Agda} である。`↪-inj`{.Agda} により `t`{.Agda} の第一成分は `m`{.Agda} であり、`sat→`{.Agda} が `t`{.Agda} での小さな複製を充足に変換する。目標は零化命題なので `sett-out`{.Agda} が使える。
<!--/-->

```agda
    fwd : ⟪ A ⟫↪ m ∈ᵗ defSet φ → ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯
    fwd = sett-out (((ι m ∷ []) ⊨ᵐ φ) .fst) (((ι m ∷ []) ⊨ᵐ φ) .snd) λ t q →
      sat→ φ m (subst (λ k → ⟨ smallSat φ k ⟩) (↪-inj q) (t .snd))
```

<!--en-->
Conversely, satisfaction gives the small copy by `sat←`{.Agda}, and the pair of `m`{.Agda} with that copy is an index of the member, with the trivial path.
<!--zh-->
反过来，满足关系由 `sat←`{.Agda} 给出小副本，`m`{.Agda} 与该副本的序对就是该成员的索引，路径取平凡路径。
<!--ja-->
逆に、充足は `sat←`{.Agda} により小さな複製を与え、`m`{.Agda} とその複製の対が、自明なパスをもつその成員の添字である。
<!--/-->

```agda
    bwd : ⟨ (ι m ∷ []) ⊨ᵐ φ ⟩♯ → ⟪ A ⟫↪ m ∈ᵗ defSet φ
    bwd hφ = ∣ (m , s) , refl ∣♯
      where
```

<!--en-->
Here `s`{.Agda} is the small copy obtained from the hypothesis `hφ`{.Agda}.
<!--zh-->
这里 `s`{.Agda} 是由假设 `hφ`{.Agda} 得到的小副本。
<!--ja-->
ここで `s`{.Agda} は仮定 `hφ`{.Agda} から得られる小さな複製である。
<!--/-->

```agda
      s : ⟨ smallSat φ m ⟩
      s = sat← φ m hφ
```

<!--en-->
**Lemma** (`defSet⊤≡A`{.Agda}) The true formula `⊤̇`{.Agda} defines `A`{.Agda} itself. By `extensionality`{.Agda} it suffices to compare members. A member of `defSet ⊤̇`{.Agda} is a member of `A`{.Agda} by `defSet⊆A`{.Agda}.
<!--zh-->
**引理** (`defSet⊤≡A`{.Agda}) 真公式 `⊤̇`{.Agda} 定义的正是 `A`{.Agda} 本身。由 `extensionality`{.Agda}，只需比较成员。`defSet ⊤̇`{.Agda} 的成员由 `defSet⊆A`{.Agda} 是 `A`{.Agda} 的成员。
<!--ja-->
**補題** (`defSet⊤≡A`{.Agda}) 真の論理式 `⊤̇`{.Agda} が定義するのは `A`{.Agda} 自身である。`extensionality`{.Agda} により成員を比べれば十分である。`defSet ⊤̇`{.Agda} の成員は `defSet⊆A`{.Agda} により `A`{.Agda} の成員である。
<!--/-->

```agda
  defSet⊤≡A : defSet ⊤̇ ≡ A
  defSet⊤≡A = extensionality (defSet ⊤̇) A (defSet⊆A ⊤̇) sub
    where
    sub : (y : S) → y ∈ᵗ A → y ∈ᵗ defSet ⊤̇
```

<!--en-->
Conversely, let `y`{.Agda} belong to `A`{.Agda}. We find an index of `y`{.Agda} in `defSet ⊤̇`{.Agda}.
<!--zh-->
反过来，设 `y`{.Agda} 属于 `A`{.Agda}。我们要在 `defSet ⊤̇`{.Agda} 中找到 `y`{.Agda} 的索引。
<!--ja-->
逆に、`y`{.Agda} が `A`{.Agda} に属するとする。`defSet ⊤̇`{.Agda} における `y`{.Agda} の添字を見つける。
<!--/-->

```agda
    sub y y∈A = ∣ (m , s) , q ∣♯
      where
```

<!--en-->
The function `∈-asFiber`{.Agda} converts the membership of `y`{.Agda} in `A`{.Agda} into a member `m`{.Agda} of the presentation and a path `q`{.Agda} from its image to `y`{.Agda}.
<!--zh-->
函数 `∈-asFiber`{.Agda} 把 `y`{.Agda} 属于 `A`{.Agda} 的成员关系转换成呈现的成员 `m`{.Agda}，以及从它的像到 `y`{.Agda} 的路径 `q`{.Agda}。
<!--ja-->
関数 `∈-asFiber`{.Agda} は、`y`{.Agda} が `A`{.Agda} に属する帰属関係を、提示の成員 `m`{.Agda} と、その像から `y`{.Agda} へのパス `q`{.Agda} に変換する。
<!--/-->

```agda
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
```

<!--en-->
The true formula holds at every environment, so `sat←`{.Agda} gives the small copy.
<!--zh-->
真公式在每个环境中都成立，所以 `sat←`{.Agda} 给出小副本。
<!--ja-->
真の論理式はどの環境でも成り立つので、`sat←`{.Agda} が小さな複製を与える。
<!--/-->

```agda
      s : ⟨ smallSat ⊤̇ m ⟩
      s = sat← ⊤̇ m (λ z → z)
```

<!--en-->
**Lemma** (`Def∋⊆A`{.Agda}) A member of a member of `Def`{.Agda} belongs to `A`{.Agda}. The member of `Def`{.Agda} is defined by some formula, which `sett-out`{.Agda} reads off, and `defSet⊆A`{.Agda} applies to it.
<!--zh-->
**引理** (`Def∋⊆A`{.Agda}) `Def`{.Agda} 的成员的成员属于 `A`{.Agda}。`Def`{.Agda} 的成员由某个公式定义，`sett-out`{.Agda} 读出这个公式，再对它用 `defSet⊆A`{.Agda}。
<!--ja-->
**補題** (`Def∋⊆A`{.Agda}) `Def`{.Agda} の成員の成員は `A`{.Agda} に属する。`Def`{.Agda} の成員はある論理式で定義され、`sett-out`{.Agda} がその論理式を読み取り、それに `defSet⊆A`{.Agda} を適用する。
<!--/-->

```agda
  Def∋⊆A : (x : S) → x ∈ᵗ Def → (y : S) → y ∈ᵗ x → y ∈ᵗ A
  Def∋⊆A x x∈ y y∈x = sett-out (M y) ((y ∈ˢ A) .snd)
    (λ φ q → defSet⊆A φ y (subst (y ∈ᵗ_) (sym q) y∈x)) x∈
```

<!--en-->
If `A`{.Agda} is transitive, then `A`{.Agda} is included in `Def`{.Agda}, because each member of `A`{.Agda} is defined by an atomic formula. On the formulas of class `Δ₀`{.Agda}, the reading in the induced structure agrees with the reading in the hierarchy. The module `Refine`{.Agda} fixes the transitivity `Atrans`{.Agda} of `M`{.Agda}.
<!--zh-->
若 `A`{.Agda} 是传递的，则 `A`{.Agda} 包含于 `Def`{.Agda}，因为 `A`{.Agda} 的每个成员都由一个原子公式定义。对 `Δ₀`{.Agda} 类的公式，诱导结构中的读法与累积层级中的读法一致。模块 `Refine`{.Agda} 固定 `M`{.Agda} 的传递性 `Atrans`{.Agda}。
<!--ja-->
`A`{.Agda} が推移的なら、`A`{.Agda} の各成員は原子論理式で定義されるので、`A`{.Agda} は `Def`{.Agda} に含まれる。`Δ₀`{.Agda} の論理式については、誘導された構造での読みは階層での読みと一致する。モジュール `Refine`{.Agda} は `M`{.Agda} の推移性 `Atrans`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Refine (Atrans : Transitive M) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`atom`{.Agda}) For a member `mₐ`{.Agda} of the presentation, the atomic formula `atom mₐ`{.Agda} says that the free variable belongs to the constant `mₐ`{.Agda}.
<!--zh-->
**构造** (`atom`{.Agda}) 对呈现的成员 `mₐ`{.Agda}，原子公式 `atom mₐ`{.Agda} 说自由变元属于常元 `mₐ`{.Agda}。
<!--ja-->
**構成** (`atom`{.Agda}) 提示の成員 `mₐ`{.Agda} に対し、原子論理式 `atom mₐ`{.Agda} は、自由変数が定数 `mₐ`{.Agda} に属することを述べる。
<!--/-->

```agda
    atom : ⟪ A ⟫ → Formula ⟪ A ⟫ 1
    atom mₐ = var zero ∈̇ con mₐ
```

<!--en-->
**Lemma** (`defSet-atom≡`{.Agda}) The atomic formula defines the member itself: `defSet (atom mₐ)`{.Agda} equals `⟪ A ⟫↪ mₐ`{.Agda}. By `extensionality`{.Agda} we compare members in both directions.
<!--zh-->
**引理** (`defSet-atom≡`{.Agda}) 原子公式定义的就是这个成员本身：`defSet (atom mₐ)`{.Agda} 等于 `⟪ A ⟫↪ mₐ`{.Agda}。由 `extensionality`{.Agda}，我们在两个方向上比较成员。
<!--ja-->
**補題** (`defSet-atom≡`{.Agda}) 原子論理式が定義するのはその成員自身である。すなわち `defSet (atom mₐ)`{.Agda} は `⟪ A ⟫↪ mₐ`{.Agda} に等しい。`extensionality`{.Agda} により、両方向で成員を比べる。
<!--/-->

```agda
    defSet-atom≡ : (mₐ : ⟪ A ⟫) → defSet (atom mₐ) ≡ ⟪ A ⟫↪ mₐ
    defSet-atom≡ mₐ = extensionality (defSet (atom mₐ)) (⟪ A ⟫↪ mₐ) sub₁ sub₂
      where
```

<!--en-->
A member of `defSet (atom mₐ)`{.Agda} is the image of an index at which the atom is satisfied, and `sat→`{.Agda} turns the small copy into the membership of that image in `⟪ A ⟫↪ mₐ`{.Agda}. The target is null, so `sett-out`{.Agda} applies, and the membership is transported to the member.
<!--zh-->
`defSet (atom mₐ)`{.Agda} 的成员是某个使该原子被满足的索引的像，`sat→`{.Agda} 把小副本变成这个像属于 `⟪ A ⟫↪ mₐ`{.Agda} 的成员关系。目标是零化命题，所以 `sett-out`{.Agda} 可用，再把成员关系传输到该成员。
<!--ja-->
`defSet (atom mₐ)`{.Agda} の成員は、原子が充足される添字の像であり、`sat→`{.Agda} が小さな複製をその像が `⟪ A ⟫↪ mₐ`{.Agda} に属する帰属関係に変える。目標は零化命題なので `sett-out`{.Agda} が使え、帰属関係をその成員へ輸送する。
<!--/-->

```agda
      sub₁ : (y : S) → y ∈ᵗ defSet (atom mₐ) → y ∈ᵗ ⟪ A ⟫↪ mₐ
      sub₁ y = sett-out ((y ∈ˢ ⟪ A ⟫↪ mₐ) .fst) ((y ∈ˢ ⟪ A ⟫↪ mₐ) .snd) λ t q →
        subst (_∈ᵗ ⟪ A ⟫↪ mₐ) q (sat→ (atom mₐ) (t .fst) (t .snd))
```

<!--en-->
Conversely, let `y`{.Agda} belong to `⟪ A ⟫↪ mₐ`{.Agda}. Here the transitivity of `A`{.Agda} is used.
<!--zh-->
反过来，设 `y`{.Agda} 属于 `⟪ A ⟫↪ mₐ`{.Agda}。这里用到 `A`{.Agda} 的传递性。
<!--ja-->
逆に、`y`{.Agda} が `⟪ A ⟫↪ mₐ`{.Agda} に属するとする。ここで `A`{.Agda} の推移性を使う。
<!--/-->

```agda
      sub₂ : (y : S) → y ∈ᵗ ⟪ A ⟫↪ mₐ → y ∈ᵗ defSet (atom mₐ)
      sub₂ y y∈a = ∣ (m , s) , q ∣♯
        where
```

<!--en-->
Since `⟪ A ⟫↪ mₐ`{.Agda} belongs to `A`{.Agda}, its member `y`{.Agda} belongs to `A`{.Agda}.
<!--zh-->
由于 `⟪ A ⟫↪ mₐ`{.Agda} 属于 `A`{.Agda}，它的成员 `y`{.Agda} 属于 `A`{.Agda}。
<!--ja-->
`⟪ A ⟫↪ mₐ`{.Agda} は `A`{.Agda} に属するので、その成員 `y`{.Agda} は `A`{.Agda} に属する。
<!--/-->

```agda
        y∈A : y ∈ᵗ A
        y∈A = Atrans {x = ⟪ A ⟫↪ mₐ} {y = y} y∈a (member A mₐ)
```

<!--en-->
As before, `∈-asFiber`{.Agda} gives the index `m`{.Agda} of `y`{.Agda} and the path `q`{.Agda}.
<!--zh-->
和之前一样，`∈-asFiber`{.Agda} 给出 `y`{.Agda} 的索引 `m`{.Agda} 与路径 `q`{.Agda}。
<!--ja-->
先と同様に、`∈-asFiber`{.Agda} が `y`{.Agda} の添字 `m`{.Agda} とパス `q`{.Agda} を与える。
<!--/-->

```agda
        m : ⟪ A ⟫
        m = ∈-asFiber y∈A .fst
        q : ⟪ A ⟫↪ m ≡ y
        q = ∈-asFiber y∈A .snd
```

<!--en-->
The atom is satisfied at `m`{.Agda}, because `y`{.Agda} belongs to `⟪ A ⟫↪ mₐ`{.Agda}, and `sat←`{.Agda} gives the small copy.
<!--zh-->
原子公式在 `m`{.Agda} 处被满足，因为 `y`{.Agda} 属于 `⟪ A ⟫↪ mₐ`{.Agda}，`sat←`{.Agda} 给出小副本。
<!--ja-->
`y`{.Agda} が `⟪ A ⟫↪ mₐ`{.Agda} に属するので原子は `m`{.Agda} で充足され、`sat←`{.Agda} が小さな複製を与える。
<!--/-->

```agda
        s : ⟨ smallSat (atom mₐ) m ⟩
        s = sat← (atom mₐ) m (subst (_∈ᵗ ⟪ A ⟫↪ mₐ) (sym q) y∈a)
```

<!--en-->
**Lemma** (`A⊆Def`{.Agda}) If `A`{.Agda} is transitive, every member of `A`{.Agda} belongs to `Def`{.Agda}. A member `a`{.Agda} of `A`{.Agda} has an index `mₐ`{.Agda} in the presentation, and the atom `atom mₐ`{.Agda} defines `a`{.Agda} by `defSet-atom≡`{.Agda}.
<!--zh-->
**引理** (`A⊆Def`{.Agda}) 若 `A`{.Agda} 传递，则 `A`{.Agda} 的每个成员都属于 `Def`{.Agda}。`A`{.Agda} 的成员 `a`{.Agda} 在呈现中有索引 `mₐ`{.Agda}，原子公式 `atom mₐ`{.Agda} 由 `defSet-atom≡`{.Agda} 定义 `a`{.Agda}。
<!--ja-->
**補題** (`A⊆Def`{.Agda}) `A`{.Agda} が推移的なら、`A`{.Agda} の各成員は `Def`{.Agda} に属する。`A`{.Agda} の成員 `a`{.Agda} は提示に添字 `mₐ`{.Agda} をもち、原子論理式 `atom mₐ`{.Agda} が `defSet-atom≡`{.Agda} により `a`{.Agda} を定義する。
<!--/-->

```agda
    A⊆Def : (a : S) → a ∈ᵗ A → a ∈ᵗ Def
    A⊆Def a a∈ = ∣ atom (∈-asFiber a∈ .fst) , defSet-atom≡ (∈-asFiber a∈ .fst) ∙ ∈-asFiber a∈ .snd ∣♯
```

<!--en-->
The reading in the induced structure and the reading in the hierarchy agree on `Δ₀`{.Agda} formulas, because `A`{.Agda} is transitive. This is the absoluteness of `Δ₀`{.Agda} formulas for the class `M`{.Agda}, which the module `FOL.Absoluteness.Single`{.Agda} proves in the strong form (`sheafTruth`{.Agda}, uniform by `sheafUniform`{.Agda}). We name its instance `Abs`{.Agda}.
<!--zh-->
由于 `A`{.Agda} 传递，诱导结构中的读法与累积层级中的读法在 `Δ₀`{.Agda} 公式上一致。这是 `Δ₀`{.Agda} 公式对类 `M`{.Agda} 的绝对性，由模块 `FOL.Absoluteness.Single`{.Agda} 在强形式 (`sheafTruth`{.Agda}，由 `sheafUniform`{.Agda} 知它是一致的) 下证明。我们把它的实例命名为 `Abs`{.Agda}。
<!--ja-->
`A`{.Agda} が推移的なので、誘導された構造での読みと階層での読みは `Δ₀`{.Agda} の論理式で一致する。これはクラス `M`{.Agda} についての `Δ₀`{.Agda} 論理式の絶対性であり、モジュール `FOL.Absoluteness.Single`{.Agda} が強い形 (`sheafTruth`{.Agda}。`sheafUniform`{.Agda} により一様である) で証明する。その実例を `Abs`{.Agda} と名付ける。
<!--/-->

```agda
    module Abs = FOL.Absoluteness.Single 𝒮̃ᵥ sheafTruth sheafUniform M Atrans
```

<!--en-->
**Lemma** (`abs-defSet`{.Agda}) For a `Δ₀`{.Agda} formula `φ`{.Agda}, membership in the defined subset agrees with satisfaction in the hierarchy, after the constants of `φ`{.Agda} are replaced by the sets that they denote (`mapFo ι φ`{.Agda}).
<!--zh-->
**引理** (`abs-defSet`{.Agda}) 对 `Δ₀`{.Agda} 公式 `φ`{.Agda}，属于所定义的子集，与在累积层级中的满足关系一致，只需把 `φ`{.Agda} 的常元换成它们所指称的集合 (`mapFo ι φ`{.Agda})。
<!--ja-->
**補題** (`abs-defSet`{.Agda}) `Δ₀`{.Agda} の論理式 `φ`{.Agda} について、定義された部分集合への帰属は、`φ`{.Agda} の定数をそれが指す集合に置き換えた (`mapFo ι φ`{.Agda}) 上での階層での充足と一致する。
<!--/-->

```agda
    abs-defSet : (φ : Formula ⟪ A ⟫ 1) → Δ₀ φ → (m : ⟪ A ⟫)
               → (⟪ A ⟫↪ m ∈ˢ defSet φ)
                 ≡ ((⟪ A ⟫↪ m ∷ []) Abs.⊨ᵛ (mapFo ι φ))
```

<!--en-->
**Proof** The equality is a chain of three. First, `defSet-mem`{.Agda} identifies membership with satisfaction in the induced structure. Second, `⊨-map`{.Agda} identifies satisfaction of `φ`{.Agda} with satisfaction of `mapFo ι φ`{.Agda}, whose constants are the members themselves. Third, `Abs.abs₀`{.Agda} transfers the satisfaction of the `Δ₀`{.Agda} formula `mapΔ₀ ι d`{.Agda} from the induced structure to the hierarchy.
<!--zh-->
**证明** 这个等式是三步的链。第一步，`defSet-mem`{.Agda} 把属于关系等同于诱导结构中的满足关系。第二步，`⊨-map`{.Agda} 把 `φ`{.Agda} 的满足关系等同于 `mapFo ι φ`{.Agda} 的满足关系，后者的常元就是这些成员本身。第三步，`Abs.abs₀`{.Agda} 把 `Δ₀`{.Agda} 公式 `mapΔ₀ ι d`{.Agda} 的满足关系从诱导结构传到累积层级。
<!--ja-->
**証明** 等式は三段の連鎖である。第一に、`defSet-mem`{.Agda} が帰属を誘導された構造での充足と同一視する。第二に、`⊨-map`{.Agda} が `φ`{.Agda} の充足を、定数が成員そのものである `mapFo ι φ`{.Agda} の充足と同一視する。第三に、`Abs.abs₀`{.Agda} が `Δ₀`{.Agda} 論理式 `mapΔ₀ ι d`{.Agda} の充足を、誘導された構造から階層へ移す。
<!--/-->

```agda
    abs-defSet φ d m =
        defSet-mem φ m
      ∙ sym (⊨-map Abs.𝒮M (sheafTruth _) ι id φ (ι m ∷ []))
      ∙ Abs.abs₀ (mapΔ₀ ι d) (ι m ∷ [])
```

</div>
</details>

</div>
</details>

<!--en-->
## Recap

For a set `A`{.Agda}, the formulas with constants from the presentation `⟪ A ⟫`{.Agda} are read in the structure that membership induces on `A`{.Agda} (`𝒮M`{.Agda}). Their quantifiers are bounded by `A`{.Agda}, so their truth values have small copies (`⊨ᵐ-small`{.Agda}); each formula therefore defines a subset (`defSet`{.Agda}) and the subsets form a set (`Def`{.Agda}). The membership theorem `defSet-mem`{.Agda} identifies membership in a defined subset with satisfaction, every defined subset lies in `A`{.Agda} (`defSet⊆A`{.Agda}, `Def∋⊆A`{.Agda}), and `A`{.Agda} is defined by the true formula (`defSet⊤≡A`{.Agda}). When `A`{.Agda} is transitive, `A`{.Agda} is included in `Def`{.Agda} (`A⊆Def`{.Agda}), and for `Δ₀`{.Agda} formulas the induced reading agrees with the reading in the hierarchy (`abs-defSet`{.Agda}). The next chapter applies `Def`{.Agda} stage by stage to build the [constructible hierarchy]{.term-ref #constructible-hierarchy}.
<!--zh-->
## 小结

对集合 `A`{.Agda}，以呈现 `⟪ A ⟫`{.Agda} 的成员为常元的公式，在成员关系于 `A`{.Agda} 上诱导的结构 (`𝒮M`{.Agda}) 中读取。它们的量词以 `A`{.Agda} 为界，所以它们的真值有小副本 (`⊨ᵐ-small`{.Agda})，从而每个公式定义一个子集 (`defSet`{.Agda})，这些子集构成一个集合 (`Def`{.Agda})。成员关系定理 `defSet-mem`{.Agda} 把属于所定义的子集等同于满足关系，每个被定义的子集都包含于 `A`{.Agda} (`defSet⊆A`{.Agda}、`Def∋⊆A`{.Agda})，而 `A`{.Agda} 由真公式定义 (`defSet⊤≡A`{.Agda})。当 `A`{.Agda} 传递时，`A`{.Agda} 包含于 `Def`{.Agda} (`A⊆Def`{.Agda})，且对 `Δ₀`{.Agda} 公式，诱导结构中的读法与累积层级中的读法一致 (`abs-defSet`{.Agda})。下一章逐[层]{.term-ref #stage}应用 `Def`{.Agda} 来构造[可构造层级]{.term-ref #constructible-hierarchy}。
<!--ja-->
## まとめ

集合 `A`{.Agda} について、提示 `⟪ A ⟫`{.Agda} の成員を定数とする論理式は、帰属関係が `A`{.Agda} の上に誘導する構造 (`𝒮M`{.Agda}) の中で読まれる。それらの量化子は `A`{.Agda} で有界なので、真理値は小さな複製をもち (`⊨ᵐ-small`{.Agda})、各論理式は部分集合を定義し (`defSet`{.Agda})、それらの部分集合は集合をなす (`Def`{.Agda})。帰属関係の定理 `defSet-mem`{.Agda} は、定義された部分集合への帰属を充足と同一視し、定義された部分集合はどれも `A`{.Agda} に含まれ (`defSet⊆A`{.Agda}、`Def∋⊆A`{.Agda})、`A`{.Agda} は真の論理式で定義される (`defSet⊤≡A`{.Agda})。`A`{.Agda} が推移的なら `A`{.Agda} は `Def`{.Agda} に含まれ (`A⊆Def`{.Agda})、`Δ₀`{.Agda} の論理式については誘導された構造での読みが階層での読みと一致する (`abs-defSet`{.Agda})。次章は `Def`{.Agda} を段階ごとに適用して[構成可能階層]{.term-ref #constructible-hierarchy}を作る。
<!--/-->
