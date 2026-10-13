```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The constructible universe
<!--zh-->
# 可构造宇宙
<!--ja-->
# 構成可能宇宙
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter builds the [constructible hierarchy]{.term-intro #constructible-hierarchy}: the [stages]{.term-intro #stage} `Lset`{.Agda} are indexed by sets and defined by recursion on membership, each stage collecting the definable subsets of the earlier ones. It proves that the stages are transitive and increase along membership, and defines the class `isL`{.Agda} of sets lying in some stage with an ordinal index, the constructible universe, together with its structure `𝒮ʟ`{.Agda} and the satisfaction relation `_⊨_`{.Agda} that later chapters share. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章构造[可构造层级]{.term-intro #constructible-hierarchy}：各[层]{.term-intro #stage} `Lset`{.Agda} 以集合为索引，沿成员关系递归地定义，每一[层]{.term-ref #stage}收集前面各[层]{.term-ref #stage}的可定义子集。本章证明各[层]{.term-ref #stage}是传递的并且沿成员关系递增，并定义类 `isL`{.Agda}，即落在某个以序数为索引的[层]{.term-ref #stage}中的集合所构成的可构造宇宙，及其结构 `𝒮ʟ`{.Agda} 和后续各章共用的满足关系 `_⊨_`{.Agda}。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は[構成可能階層]{.term-intro #constructible-hierarchy}を構成する。各[段階]{.term-intro #stage} `Lset`{.Agda} は集合を添字とし、帰属関係に沿った再帰で定義され、先行する段階の定義可能部分集合を集める。段階が推移的であり、帰属関係に沿って増大することを示し、順序数を添字とするある段階に属する集合のクラス `isL`{.Agda}、すなわち構成可能宇宙と、その構造 `𝒮ʟ`{.Agda} および後の章が共有する充足関係 `_⊨_`{.Agda} を定義する。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Constructible {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; nullΠ; null∧; hProp♯; Ω♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; null∥∥♯
        ; isSheaf; glueSheaf; glueSheaf-β; sepSheaf )
open import FOL.ZFStructure
  using ( ZFStructure; sheafTruth; sheafUniform; stableTruth; stableUniform; module TruthView; _↾_ )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import V.Description
open import V.Hierarchy {ℓ}
  using ( V♯; trunc; 𝒮ᵥ; isSheafV♯; ∈-rec; ∈-rec-eq; ∈-induction; isProp∈ᵗ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ∅-empty; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ← )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
```

<!--en-->
## Definable subsets and transitive sets

A stage of the constructible hierarchy collects the subsets that the preceding stages define. Whether the stages are transitive depends on the operator `DefOf.Def`{.Agda} of the definability chapter and on the closure of transitivity under unions. We prepare these facts first, and the last section also needs `isoToIsEquiv`{.Agda} to show that the constructible sets form a sheaf.
<!--zh-->
## 可定义子集与传递集

可构造层级的一[层]{.term-ref #stage}收集前面各[层]{.term-ref #stage}所定义的子集。各[层]{.term-ref #stage}是否传递，取决于可定义性一章的算子 `DefOf.Def`{.Agda}，以及传递性对并的封闭。我们先准备这些事实；最后一节还要用 `isoToIsEquiv`{.Agda} 来证明可构造集合构成一个[层]{.term-ref #sheaf}。
<!--ja-->
## 定義可能部分集合と推移的集合

構成可能階層の一つの段階は、先行する段階が定義する部分集合を集める。段階が推移的であるかどうかは、定義可能性の章の作用素 `DefOf.Def`{.Agda} と、推移性が和集合で保たれることによる。まずこれらの事実を用意する。最後の節では、構成可能な集合が層をなすことを示すために `isoToIsEquiv`{.Agda} も使う。
<!--/-->

```agda
open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )
```

<!--en-->
Opening the structure `𝒮ᵥ`{.Agda} brings the carrier `S`{.Agda} and the relation `_∈ˢ_`{.Agda} into scope. From `TruthView`{.Agda} we take the Type-valued membership `_∈ᵗ_`{.Agda} and the notion `Transitive`{.Agda} of a transitive class, which contains every member of each of its elements.
<!--zh-->
打开结构 `𝒮ᵥ`{.Agda}，载体 `S`{.Agda} 与关系 `_∈ˢ_`{.Agda} 进入作用域。从 `TruthView`{.Agda} 取来 Type 值的成员关系 `_∈ᵗ_`{.Agda}，以及传递类的概念 `Transitive`{.Agda}：传递类包含其每个元素的所有成员。
<!--ja-->
構造 `𝒮ᵥ`{.Agda} を開くと、台 `S`{.Agda} と関係 `_∈ˢ_`{.Agda} がスコープに入る。`TruthView`{.Agda} からは Type 値の帰属関係 `_∈ᵗ_`{.Agda} と、推移的クラスの概念 `Transitive`{.Agda} を取る。推移的クラスは、各元のすべての要素を含む。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
```

<!--en-->
**Definition** (`𝒟`{.Agda}) We write `𝒟 A`{.Agda} for the set `DefOf.Def A`{.Agda} of the definability chapter: the subsets of `A`{.Agda} that a first-order formula with parameters from `A`{.Agda} defines in `(A, ∈)`.
<!--zh-->
**定义** (`𝒟`{.Agda}) 我们把可定义性一章的集合 `DefOf.Def A`{.Agda} 记作 `𝒟 A`{.Agda}：即 `A`{.Agda} 的那些子集，它们由以 `A`{.Agda} 的元素为参数的一阶公式在 `(A, ∈)` 中定义。
<!--ja-->
**定義** (`𝒟`{.Agda}) 定義可能性の章の集合 `DefOf.Def A`{.Agda} を `𝒟 A`{.Agda} と書く。すなわち `A`{.Agda} の部分集合のうち、`A`{.Agda} の元をパラメータとする一階論理式が `(A, ∈)` の中で定義するものである。
<!--/-->

```agda
𝒟 : S → S
𝒟 A = DefOf.Def A
```

<!--en-->
**Definition** (`isTransV`{.Agda}) A set `A`{.Agda} is transitive when every member of a member of `A`{.Agda} is a member of `A`{.Agda}. This is `Transitive`{.Agda} at the class of members of `A`{.Agda}. It lives at level `ℓ-suc ℓ`{.Agda}, because it quantifies over the carrier.
<!--zh-->
**定义** (`isTransV`{.Agda}) 集合 `A`{.Agda} 是传递的，当且仅当 `A`{.Agda} 的成员的每个成员都是 `A`{.Agda} 的成员。这就是 `Transitive`{.Agda} 在 `A`{.Agda} 的成员所成之类上的实例。它位于等级 `ℓ-suc ℓ`{.Agda}，因为它对载体量化。
<!--ja-->
**定義** (`isTransV`{.Agda}) 集合 `A`{.Agda} が推移的であるとは、`A`{.Agda} の成員の成員がすべて `A`{.Agda} の成員であることをいう。これは `A`{.Agda} の成員のクラスでの `Transitive`{.Agda} である。台について量化するので、レベル `ℓ-suc ℓ`{.Agda} にある。
<!--/-->

```agda
isTransV : S → Type (ℓ-suc ℓ)
isTransV A = Transitive (λ x → (x ∈ˢ A) .fst)
```

<!--en-->
**Lemma** (`isPropIsTransV`{.Agda}) Transitivity is a proposition. Two proofs have the same conclusion `y ∈ᵗ A`{.Agda} at every pair of memberships, and a membership is a proposition by `isProp∈ᵗ`{.Agda}.
<!--zh-->
**引理** (`isPropIsTransV`{.Agda}) 传递性是命题。两个证明在每对成员关系处的结论都是同一个 `y ∈ᵗ A`{.Agda}，而成员关系由 `isProp∈ᵗ`{.Agda} 是命题。
<!--ja-->
**補題** (`isPropIsTransV`{.Agda}) 推移性は命題である。二つの証明は、帰属関係の各組で同じ結論 `y ∈ᵗ A`{.Agda} をもち、帰属関係は `isProp∈ᵗ`{.Agda} により命題である。
<!--/-->

```agda
isPropIsTransV : (A : S) → isProp (isTransV A)
isPropIsTransV A p q i {x} {y} y∈x x∈A = isProp∈ᵗ y A (p y∈x x∈A) (q y∈x x∈A) i
```

<!--en-->
**Construction** (`isTransVₚ`{.Agda}) We package transitivity as a proposition of level `ℓ-suc ℓ`{.Agda}, so that nullness can be stated for it.
<!--zh-->
**构造** (`isTransVₚ`{.Agda}) 我们把传递性打包成等级 `ℓ-suc ℓ`{.Agda} 的命题，以便陈述它的零化性。
<!--ja-->
**構成** (`isTransVₚ`{.Agda}) 推移性をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめ、その零化性を述べられるようにする。
<!--/-->

```agda
isTransVₚ : S → hProp (ℓ-suc ℓ)
isTransVₚ A = isTransV A , isPropIsTransV A
```

<!--en-->
**Lemma** (`nullIsTransV`{.Agda}) Transitivity is a null proposition. Let an irrefutable proposition `P`{.Agda} and a proof of transitivity for each point of `P`{.Agda} be given. For fixed memberships, the conclusion `y ∈ˢ A`{.Agda} is null, because membership is, and it follows by gluing along `P`{.Agda}.
<!--zh-->
**引理** (`nullIsTransV`{.Agda}) 传递性是零化命题。给定不可反驳命题 `P`{.Agda}，以及 `P`{.Agda} 的每个点处的传递性证明。对固定的成员关系，结论 `y ∈ˢ A`{.Agda} 是零化命题，因为成员关系是，所以它沿 `P`{.Agda} 粘合而得。
<!--ja-->
**補題** (`nullIsTransV`{.Agda}) 推移性は零化命題である。反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各点での推移性の証明が与えられたとする。帰属関係を固定すると結論 `y ∈ˢ A`{.Agda} は零化命題である。帰属関係がそうだからであり、`P`{.Agda} に沿った貼り合わせから従う。
<!--/-->

```agda
nullIsTransV : (A : S) → isNull ℓ (isTransVₚ A)
nullIsTransV A P d f {x} {y} y∈x x∈A = (y ∈ˢ A) .snd P d λ p → f p y∈x x∈A
```

<!--en-->
**Lemma** (`∅-trans`{.Agda}) The empty set is transitive: it has no member `x`{.Agda}, by `∅-empty`{.Agda}.
<!--zh-->
**引理** (`∅-trans`{.Agda}) 空集是传递的：由 `∅-empty`{.Agda}，它没有成员 `x`{.Agda}。
<!--ja-->
**補題** (`∅-trans`{.Agda}) 空集合は推移的である。`∅-empty`{.Agda} により、成員 `x`{.Agda} が存在しない。
<!--/-->

```agda
∅-trans : isTransV ∅
∅-trans {x} y∈x x∈∅ = ⊥₀-rec (∅-empty x x∈∅)
```

<!--en-->
**Lemma** (`𝒟-trans`{.Agda}) The definable power set of a transitive set is transitive. Let `y`{.Agda} belong to `x`{.Agda}, and `x`{.Agda} to `𝒟 A`{.Agda}. A member of `𝒟 A`{.Agda} is a subset of `A`{.Agda} by `DefOf.Def∋⊆A`{.Agda}, so `y`{.Agda} belongs to `A`{.Agda}. A transitive `A`{.Agda} is included in `𝒟 A`{.Agda} by `DefOf.Refine.A⊆Def`{.Agda}, so `y`{.Agda} belongs to `𝒟 A`{.Agda}.
<!--zh-->
**引理** (`𝒟-trans`{.Agda}) 传递集的可定义幂集是传递的。设 `y`{.Agda} 属于 `x`{.Agda}，`x`{.Agda} 属于 `𝒟 A`{.Agda}。由 `DefOf.Def∋⊆A`{.Agda}，`𝒟 A`{.Agda} 的成员是 `A`{.Agda} 的子集，所以 `y`{.Agda} 属于 `A`{.Agda}。传递的 `A`{.Agda} 由 `DefOf.Refine.A⊆Def`{.Agda} 包含于 `𝒟 A`{.Agda}，所以 `y`{.Agda} 属于 `𝒟 A`{.Agda}。
<!--ja-->
**補題** (`𝒟-trans`{.Agda}) 推移的集合の定義可能冪集合は推移的である。`y`{.Agda} が `x`{.Agda} に、`x`{.Agda} が `𝒟 A`{.Agda} に属するとする。`DefOf.Def∋⊆A`{.Agda} により `𝒟 A`{.Agda} の成員は `A`{.Agda} の部分集合なので、`y`{.Agda} は `A`{.Agda} に属する。推移的な `A`{.Agda} は `DefOf.Refine.A⊆Def`{.Agda} により `𝒟 A`{.Agda} に含まれるので、`y`{.Agda} は `𝒟 A`{.Agda} に属する。
<!--/-->

```agda
𝒟-trans : ∀ {A} → isTransV A → isTransV (𝒟 A)
𝒟-trans {A} Atr {x} {y} y∈x x∈𝒟A =
  DefOf.Refine.A⊆Def A Atr y (DefOf.Def∋⊆A A x x∈𝒟A y y∈x)
```

<!--en-->
**Lemma** (`setUnion-trans`{.Agda}) The union of a small family of transitive sets is transitive.
<!--zh-->
**引理** (`setUnion-trans`{.Agda}) 传递集的小族之并是传递的。
<!--ja-->
**補題** (`setUnion-trans`{.Agda}) 推移的集合の小さな族の和集合は推移的である。
<!--/-->

```agda
setUnion-trans : (X : Type ℓ) (f : X → S) → ((x : X) → isTransV (f x))
               → isTransV (⋃ᶠ X f)
```

<!--en-->
**Proof** Let `v`{.Agda} belong to `u`{.Agda}, and `u`{.Agda} to the union. By `⋃ᶠ→`{.Agda}, `u`{.Agda} merely belongs to some `f x`{.Agda}. The goal that `v`{.Agda} belongs to the union is null, so `rec♯`{.Agda} eliminates the sheaf existential. Transitivity of `f x`{.Agda} puts `v`{.Agda} in `f x`{.Agda}, and `⋃ᶠ←`{.Agda} puts it in the union.
<!--zh-->
**证明** 设 `v`{.Agda} 属于 `u`{.Agda}，`u`{.Agda} 属于并集。由 `⋃ᶠ→`{.Agda}，`u`{.Agda} 仅仅属于某个 `f x`{.Agda}。目标「`v`{.Agda} 属于并集」是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化。`f x`{.Agda} 的传递性把 `v`{.Agda} 放进 `f x`{.Agda}，`⋃ᶠ←`{.Agda} 再把它放进并集。
<!--ja-->
**証明** `v`{.Agda} が `u`{.Agda} に、`u`{.Agda} が和集合に属するとする。`⋃ᶠ→`{.Agda} により、`u`{.Agda} は単にある `f x`{.Agda} に属する。目標「`v`{.Agda} が和集合に属する」は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去する。`f x`{.Agda} の推移性が `v`{.Agda} を `f x`{.Agda} に入れ、`⋃ᶠ←`{.Agda} がそれを和集合に入れる。
<!--/-->

```agda
setUnion-trans X f hf {u} {v} v∈u u∈⋃ =
  rec♯ ((v ∈ˢ ⋃ᶠ X f) .fst) ((v ∈ˢ ⋃ᶠ X f) .snd)
    (λ t → ⋃ᶠ← ∣ t .fst , hf (t .fst) v∈u (t .snd) ∣♯)
    (⋃ᶠ→ u∈⋃)
```

<!--en-->
## Ordinals

The indices of the tower are the ordinals of the hierarchy. Membership in the hierarchy is already extensional and well-founded, so an ordinal is simply a transitive set whose members are transitive.

**Definition** (`IsOrd`{.Agda}) A set `A`{.Agda} is an ordinal when it is transitive and every member of `A`{.Agda} is transitive.
<!--zh-->
## 序数

塔的索引是累积层级的序数。累积层级的成员关系本来就是外延的、良基的，所以序数就是其成员也传递的传递集。

**定义** (`IsOrd`{.Agda}) 集合 `A`{.Agda} 是序数，当且仅当它传递，且 `A`{.Agda} 的每个成员都传递。
<!--ja-->
## 順序数

塔の添字は階層の順序数である。階層の帰属関係はもともと外延的かつ整礎的なので、順序数とは、成員も推移的であるような推移的集合にほかならない。

**定義** (`IsOrd`{.Agda}) 集合 `A`{.Agda} が順序数であるとは、推移的で、かつ `A`{.Agda} のすべての成員が推移的であることをいう。
<!--/-->

```agda
IsOrd : S → Type (ℓ-suc ℓ)
IsOrd A = isTransV A × ((x : S) → x ∈ᵗ A → isTransV x)
```

<!--en-->
**Lemma** (`isPropIsOrd`{.Agda}) Being an ordinal is a proposition, because both components are: transitivity by `isPropIsTransV`{.Agda}, and the second by closure under dependent functions.
<!--zh-->
**引理** (`isPropIsOrd`{.Agda}) 是序数是命题，因为两个分量都是命题：传递性由 `isPropIsTransV`{.Agda}，第二个由对依值函数的封闭性。
<!--ja-->
**補題** (`isPropIsOrd`{.Agda}) 順序数であることは命題である。二つの成分がともに命題だからであり、推移性は `isPropIsTransV`{.Agda} により、第二成分は依存関数についての閉性による。
<!--/-->

```agda
isPropIsOrd : (A : S) → isProp (IsOrd A)
isPropIsOrd A = isProp× (isPropIsTransV A)
                  (isPropΠ λ x → isPropΠ λ _ → isPropIsTransV x)
```

<!--en-->
**Construction** (`IsOrdₚ`{.Agda}) We package the ordinal predicate as a proposition of level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**构造** (`IsOrdₚ`{.Agda}) 我们把序数谓词打包成等级 `ℓ-suc ℓ`{.Agda} 的命题。
<!--ja-->
**構成** (`IsOrdₚ`{.Agda}) 順序数の述語をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめる。
<!--/-->

```agda
IsOrdₚ : S → hProp (ℓ-suc ℓ)
IsOrdₚ A = IsOrd A , isPropIsOrd A
```

<!--en-->
**Lemma** (`nullIsOrd`{.Agda}) Being an ordinal is a null proposition. It is the conjunction of transitivity, null by `nullIsTransV`{.Agda}, and the statement that every member is transitive, null by closure under dependent functions (`nullΠ`{.Agda}). Conjunctions of null propositions are null by `null∧`{.Agda}.
<!--zh-->
**引理** (`nullIsOrd`{.Agda}) 是序数是零化命题。它是传递性与「每个成员都传递」的合取，前者由 `nullIsTransV`{.Agda} 是零化命题，后者由对依值函数的封闭性 (`nullΠ`{.Agda}) 是零化命题。零化命题的合取由 `null∧`{.Agda} 是零化命题。
<!--ja-->
**補題** (`nullIsOrd`{.Agda}) 順序数であることは零化命題である。これは、推移性と「どの成員も推移的である」という主張の連言であり、推移性は `nullIsTransV`{.Agda} により、成員についての主張は依存関数についての閉性 (`nullΠ`{.Agda}) により零化命題である。零化命題の連言は `null∧`{.Agda} により零化命題である。
<!--/-->

```agda
nullIsOrd : (A : S) → isNull ℓ (IsOrdₚ A)
nullIsOrd A = null∧ ℓ (isTransVₚ A) (∀[ x ∶ S ] ((x ∈ˢ A) .fst ⇒ isTransVₚ x))
  (nullIsTransV A)
  (nullΠ ℓ (λ x → (x ∈ˢ A) .fst ⇒ isTransVₚ x) λ x P d f r → nullIsTransV x P d λ p → f p r)
```

<!--en-->
## The tower of stages

The stage `Lset α`{.Agda} is indexed by a set `α`{.Agda} and defined by recursion on membership: it is the union of the sets `𝒟 (Lset β)`{.Agda} over the members `β`{.Agda} of `α`{.Agda}. This one equation covers zero, successors and limits at once. It accepts any set as an index, and the requirement that the index be an ordinal is imposed only where the class of constructible sets is defined. The definitions of `𝒟ₒ`{.Agda} and `Lset`{.Agda} are opaque, so the unfolding of `𝒟`{.Agda} and of the recursion stays out of later conversions, and it is exposed only in blocks that name it.

**Construction** (`𝒟ₒ`{.Agda}) The opaque copy of `𝒟`{.Agda} is the operator that the tower applies.
<!--zh-->
## [层]{.term-ref #stage}的塔

[层]{.term-ref #stage} `Lset α`{.Agda} 以集合 `α`{.Agda} 为索引，沿成员关系递归地定义：它是 `α`{.Agda} 的所有成员 `β`{.Agda} 所对应的集合 `𝒟 (Lset β)`{.Agda} 之并。这一个等式同时涵盖零、后继与极限。它接受任何集合作为索引，索引须为序数的要求只在定义可构造集合的类时才施加。`𝒟ₒ`{.Agda} 与 `Lset`{.Agda} 的定义是不透明的，因此 `𝒟`{.Agda} 与递归的展开不会进入后面的转换，只在点名展开它们的块中暴露。

**构造** (`𝒟ₒ`{.Agda}) `𝒟`{.Agda} 的不透明副本是塔所作用的算子。
<!--ja-->
## 段階の塔

段階 `Lset α`{.Agda} は集合 `α`{.Agda} で添字づけられ、帰属関係に沿った再帰で定義される。それは `α`{.Agda} の成員 `β`{.Agda} にわたる集合 `𝒟 (Lset β)`{.Agda} の和集合である。この一つの等式が、零、後者、極限を同時に覆う。任意の集合を添字として受け入れ、添字が順序数であるという要請は、構成可能な集合のクラスを定義するところでだけ課す。`𝒟ₒ`{.Agda} と `Lset`{.Agda} の定義は opaque であり、`𝒟`{.Agda} と再帰の展開は後の変換に入り込まず、名指しで展開するブロックでだけ現れる。

**構成** (`𝒟ₒ`{.Agda}) `𝒟`{.Agda} の opaque な写しが、塔の適用する作用素である。
<!--/-->

```agda
opaque
  𝒟ₒ : S → S
  𝒟ₒ A = 𝒟 A
```

<!--en-->
**Construction** (`LsetStep`{.Agda}) The step function receives an index set `α`{.Agda} and, for each member `β`{.Agda} of `α`{.Agda} with its membership proof, the value of the recursion at `β`{.Agda}. It takes the union, over the presentation `⟪ α ⟫`{.Agda}, of the sets `𝒟ₒ`{.Agda} applied to these values. The index `m`{.Agda} names the member `⟪ α ⟫↪ m`{.Agda}, and `member α m`{.Agda} proves that it belongs to `α`{.Agda}.
<!--zh-->
**构造** (`LsetStep`{.Agda}) 步函数接收索引集合 `α`{.Agda}，以及对 `α`{.Agda} 的每个成员 `β`{.Agda} (连同其成员关系证明) 递归在 `β`{.Agda} 处的值。它对呈现 `⟪ α ⟫`{.Agda} 取并，被并的集合是 `𝒟ₒ`{.Agda} 作用于这些值。索引 `m`{.Agda} 指名成员 `⟪ α ⟫↪ m`{.Agda}，`member α m`{.Agda} 证明它属于 `α`{.Agda}。
<!--ja-->
**構成** (`LsetStep`{.Agda}) ステップ関数は、添字の集合 `α`{.Agda} と、`α`{.Agda} の各成員 `β`{.Agda} とその帰属の証明に対する、`β`{.Agda} での再帰の値を受け取る。提示 `⟪ α ⟫`{.Agda} の上で、これらの値に `𝒟ₒ`{.Agda} を適用した集合の和集合をとる。添字 `m`{.Agda} は成員 `⟪ α ⟫↪ m`{.Agda} を名指し、`member α m`{.Agda} がそれが `α`{.Agda} に属する証明である。
<!--/-->

```agda
LsetStep : (α : S) → (∀ β → β ∈ᵗ α → S) → S
LsetStep α rec = ⋃ᶠ ⟪ α ⟫ (λ m → 𝒟ₒ (rec (⟪ α ⟫↪ m) (member α m)))
```

<!--en-->
**Construction** (`Lset`{.Agda}) The tower is the recursion on membership, `∈-rec`{.Agda}, of this step. The recursion needs the values to lie in sets (`trunc`{.Agda}) and in a sheaf (`isSheafV♯`{.Agda}), both of which hold for the hierarchy.
<!--zh-->
**构造** (`Lset`{.Agda}) 塔就是这个步函数沿成员关系的递归 `∈-rec`{.Agda}。递归要求取值位于集合 (`trunc`{.Agda}) 与[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda}) 中，累积层级两者皆满足。
<!--ja-->
**構成** (`Lset`{.Agda}) 塔は、このステップの帰属関係に沿った再帰 `∈-rec`{.Agda} である。再帰は値が集合 (`trunc`{.Agda}) かつ層 (`isSheafV♯`{.Agda}) に入ることを要求し、階層はそのどちらも満たす。
<!--/-->

```agda
opaque
  Lset : S → S
  Lset = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) LsetStep
```

<!--en-->
**Lemma** (`Lset-compute`{.Agda}) A stage equals the step applied to the earlier stages. This is a path, not a definitional equality, and it is the one controlled rewrite that later proofs use. The block unfolds `Lset`{.Agda} so that the recursion principle `∈-rec-eq`{.Agda} applies.
<!--zh-->
**引理** (`Lset-compute`{.Agda}) 一[层]{.term-ref #stage}等于步函数作用于前面各[层]{.term-ref #stage}。这是一条路径而非判断相等，它是后面的证明所用的唯一受控的改写。该块展开 `Lset`{.Agda}，使递归原理 `∈-rec-eq`{.Agda} 可用。
<!--ja-->
**補題** (`Lset-compute`{.Agda}) 段階は、先行する段階にステップを適用したものに等しい。これは判断的等しさではなくパスであり、後の証明が使う唯一の制御された書き換えである。このブロックは `Lset`{.Agda} を展開し、再帰原理 `∈-rec-eq`{.Agda} が使えるようにする。
<!--/-->

```agda
opaque
  unfolding Lset
  Lset-compute : (α : S) → Lset α ≡ LsetStep α (λ β _ → Lset β)
  Lset-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) LsetStep
```

<!--en-->
## Stages are transitive

**Lemma** (`𝒟ₒ-trans`{.Agda}) The opaque operator preserves transitivity. The block unfolds `𝒟ₒ`{.Agda}, and the statement is `𝒟-trans`{.Agda}.
<!--zh-->
## 各[层]{.term-ref #stage}是传递的

**引理** (`𝒟ₒ-trans`{.Agda}) 不透明的算子保持传递性。该块展开 `𝒟ₒ`{.Agda}，命题就是 `𝒟-trans`{.Agda}。
<!--ja-->
## 各段階は推移的である

**補題** (`𝒟ₒ-trans`{.Agda}) opaque な作用素は推移性を保つ。ブロックは `𝒟ₒ`{.Agda} を展開し、主張は `𝒟-trans`{.Agda} である。
<!--/-->

```agda
opaque
  unfolding 𝒟ₒ
  𝒟ₒ-trans : ∀ {A} → isTransV A → isTransV (𝒟ₒ A)
  𝒟ₒ-trans = 𝒟-trans
```

<!--en-->
**Lemma** (`Lset-trans`{.Agda}) Every stage is transitive. We use induction on membership, `∈-induction`{.Agda}, whose target must be a null proposition: transitivity of `Lset α`{.Agda} is null by `nullIsTransV`{.Agda}.
<!--zh-->
**引理** (`Lset-trans`{.Agda}) 每一[层]{.term-ref #stage}都是传递的。我们沿成员关系归纳 (`∈-induction`{.Agda})，其目标必须是零化命题：`Lset α`{.Agda} 的传递性由 `nullIsTransV`{.Agda} 是零化命题。
<!--ja-->
**補題** (`Lset-trans`{.Agda}) 各段階は推移的である。帰属関係に沿った帰納法 `∈-induction`{.Agda} を使う。その目標は零化命題でなければならず、`Lset α`{.Agda} の推移性は `nullIsTransV`{.Agda} により零化命題である。
<!--/-->

```agda
Lset-trans : (α : S) → isTransV (Lset α)
Lset-trans = ∈-induction (λ α → isTransVₚ (Lset α)) (λ α → nullIsTransV (Lset α)) step
  where
```

<!--en-->
Assume that every stage `Lset β`{.Agda} with `β`{.Agda} in `α`{.Agda} is transitive. Rewriting `Lset α`{.Agda} by `Lset-compute`{.Agda} turns the goal into the transitivity of a union, and `setUnion-trans`{.Agda} applies. Each set of the family is `𝒟ₒ (Lset (⟪ α ⟫↪ m))`{.Agda}, transitive by `𝒟ₒ-trans`{.Agda} and the induction hypothesis at the member named by `m`{.Agda}.
<!--zh-->
假设每个满足 `β`{.Agda} 属于 `α`{.Agda} 的[层]{.term-ref #stage} `Lset β`{.Agda} 都传递。用 `Lset-compute`{.Agda} 改写 `Lset α`{.Agda}，目标就化为一个并集的传递性，`setUnion-trans`{.Agda} 即可使用。族中的每个集合是 `𝒟ₒ (Lset (⟪ α ⟫↪ m))`{.Agda}，它由 `𝒟ₒ-trans`{.Agda} 和 `m`{.Agda} 所指成员处的归纳假设是传递的。
<!--ja-->
`β`{.Agda} が `α`{.Agda} に属するどの段階 `Lset β`{.Agda} も推移的だと仮定する。`Lset-compute`{.Agda} で `Lset α`{.Agda} を書き換えると、目標は和集合の推移性になり、`setUnion-trans`{.Agda} が使える。族の各集合は `𝒟ₒ (Lset (⟪ α ⟫↪ m))`{.Agda} で、`𝒟ₒ-trans`{.Agda} と、`m`{.Agda} が指す成員での帰納法の仮定により推移的である。
<!--/-->

```agda
  step : (α : S) → (∀ β → β ∈ᵗ α → isTransV (Lset β)) → isTransV (Lset α)
  step α IH = subst isTransV (sym (Lset-compute α))
    (setUnion-trans ⟪ α ⟫ (λ m → 𝒟ₒ (Lset (⟪ α ⟫↪ m)))
      (λ m → 𝒟ₒ-trans (IH (⟪ α ⟫↪ m) (member α m))))
```

<!--en-->
## Membership in a stage

To say which sets belong to a stage, we first read membership in the opaque operator. A member of `𝒟ₒ A`{.Agda} is the set defined by some formula, and by definition the statement is a sheaf existential over formulas. In a block that unfolds `𝒟ₒ`{.Agda}, the two directions are the identity, because `𝒟 A`{.Agda} is the set built by [sett](V.Hierarchy.html#V♯.sett){.Agda} from the index type `Formula ⟪ A ⟫ 1`{.Agda} and the map `DefOf.defSet A`{.Agda}, and membership in a set of this form is the sheaf existential over the fibre of the index map.

**Lemma** (`𝒟ₒ-intro`{.Agda}) If `x`{.Agda} is merely the set that some formula defines, then `x`{.Agda} belongs to `𝒟ₒ A`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}中的成员关系

要说明哪些集合属于某一[层]{.term-ref #stage}，我们先读不透明算子中的成员关系。`𝒟ₒ A`{.Agda} 的成员是某个公式所定义的集合，按定义这一陈述是对公式的层化存在量化。在展开 `𝒟ₒ`{.Agda} 的块中，两个方向都是恒等，因为 `𝒟 A`{.Agda} 是由 [sett](V.Hierarchy.html#V♯.sett){.Agda} 以索引类型 `Formula ⟪ A ⟫ 1`{.Agda} 和映射 `DefOf.defSet A`{.Agda} 构造的集合，而这种形式的集合中的成员关系就是索引映射的纤维上的层化存在量化。

**引理** (`𝒟ₒ-intro`{.Agda}) 若 `x`{.Agda} 仅仅是某个公式所定义的集合，则 `x`{.Agda} 属于 `𝒟ₒ A`{.Agda}。
<!--ja-->
## 段階への帰属関係

どの集合が段階に属するかを述べるために、まず opaque な作用素への帰属関係を読む。`𝒟ₒ A`{.Agda} の成員とは、ある論理式が定義する集合であり、定義によりこの主張は論理式についての層化存在量化である。`𝒟ₒ`{.Agda} を展開するブロックでは二つの向きは恒等写像である。`𝒟 A`{.Agda} が [sett](V.Hierarchy.html#V♯.sett){.Agda} によって添字の型 `Formula ⟪ A ⟫ 1`{.Agda} と写像 `DefOf.defSet A`{.Agda} から作られた集合であり、この形の集合への帰属関係が添字写像のファイバー上の層化存在量化だからである。

**補題** (`𝒟ₒ-intro`{.Agda}) `x`{.Agda} が単にある論理式の定義する集合であるなら、`x`{.Agda} は `𝒟ₒ A`{.Agda} に属する。
<!--/-->

```agda
opaque
  unfolding 𝒟ₒ
  𝒟ₒ-intro : (A x : S)
           → ∥ Σ[ φ ∶ Formula ⟪ A ⟫ 1 ] (DefOf.defSet A φ ≡ x) ∥♯[ ℓ ]
           → x ∈ᵗ 𝒟ₒ A
```

<!--en-->
**Proof** The data of the hypothesis is already a membership.
<!--zh-->
**证明** 假设的数据本身已经是一个成员关系。
<!--ja-->
**証明** 仮定のデータはそのまま帰属関係である。
<!--/-->

```agda
  𝒟ₒ-intro A x p = p
```

<!--en-->
**Lemma** (`𝒟ₒ-inv`{.Agda}) Conversely, a member of `𝒟ₒ A`{.Agda} is merely the set defined by some formula. No formula is chosen: the statement is a sheaf existential.
<!--zh-->
**引理** (`𝒟ₒ-inv`{.Agda}) 反过来，`𝒟ₒ A`{.Agda} 的成员仅仅是某个公式所定义的集合。这里没有选取公式：该陈述是层化存在量化。
<!--ja-->
**補題** (`𝒟ₒ-inv`{.Agda}) 逆に、`𝒟ₒ A`{.Agda} の成員は単にある論理式が定義する集合である。論理式は選ばれていない。この主張は層化存在量化である。
<!--/-->

```agda
  𝒟ₒ-inv : (A x : S) → x ∈ᵗ 𝒟ₒ A
         → ∥ Σ[ φ ∶ Formula ⟪ A ⟫ 1 ] (DefOf.defSet A φ ≡ x) ∥♯[ ℓ ]
  𝒟ₒ-inv A x p = p
```

<!--en-->
**Lemma** (`Lset⊆𝒟ₒ`{.Agda}) A stage is included in its own definable power set. Stages are transitive by `Lset-trans`{.Agda}, so `DefOf.Refine.A⊆Def`{.Agda} applies.
<!--zh-->
**引理** (`Lset⊆𝒟ₒ`{.Agda}) 一[层]{.term-ref #stage}包含于它自己的可定义幂集。各[层]{.term-ref #stage}由 `Lset-trans`{.Agda} 是传递的，所以 `DefOf.Refine.A⊆Def`{.Agda} 可用。
<!--ja-->
**補題** (`Lset⊆𝒟ₒ`{.Agda}) 段階は自身の定義可能冪集合に含まれる。段階は `Lset-trans`{.Agda} により推移的なので、`DefOf.Refine.A⊆Def`{.Agda} が使える。
<!--/-->

```agda
  Lset⊆𝒟ₒ : (β x : S) → x ∈ᵗ Lset β → x ∈ᵗ 𝒟ₒ (Lset β)
  Lset⊆𝒟ₒ β x = DefOf.Refine.A⊆Def (Lset β) (Lset-trans β) x
```

<!--en-->
**Lemma** (`𝒟ₒ∋⊆`{.Agda}) A member of `𝒟ₒ A`{.Agda} is a subset of `A`{.Agda}, which is `DefOf.Def∋⊆A`{.Agda}.
<!--zh-->
**引理** (`𝒟ₒ∋⊆`{.Agda}) `𝒟ₒ A`{.Agda} 的成员是 `A`{.Agda} 的子集，这就是 `DefOf.Def∋⊆A`{.Agda}。
<!--ja-->
**補題** (`𝒟ₒ∋⊆`{.Agda}) `𝒟ₒ A`{.Agda} の成員は `A`{.Agda} の部分集合であり、これは `DefOf.Def∋⊆A`{.Agda} である。
<!--/-->

```agda
  𝒟ₒ∋⊆ : (A x : S) → x ∈ᵗ 𝒟ₒ A → (y : S) → y ∈ᵗ x → y ∈ᵗ A
  𝒟ₒ∋⊆ A = DefOf.Def∋⊆A A
```

<!--en-->
**Lemma** (`Lset-in`{.Agda}) If `δ`{.Agda} is a member of `α`{.Agda} and `x`{.Agda} belongs to `𝒟ₒ (Lset δ)`{.Agda}, then `x`{.Agda} belongs to `Lset α`{.Agda}.
<!--zh-->
**引理** (`Lset-in`{.Agda}) 若 `δ`{.Agda} 是 `α`{.Agda} 的成员，且 `x`{.Agda} 属于 `𝒟ₒ (Lset δ)`{.Agda}，则 `x`{.Agda} 属于 `Lset α`{.Agda}。
<!--ja-->
**補題** (`Lset-in`{.Agda}) `δ`{.Agda} が `α`{.Agda} の成員で、`x`{.Agda} が `𝒟ₒ (Lset δ)`{.Agda} に属するなら、`x`{.Agda} は `Lset α`{.Agda} に属する。
<!--/-->

```agda
Lset-in : (α δ x : S) → δ ∈ᵗ α → x ∈ᵗ 𝒟ₒ (Lset δ) → x ∈ᵗ Lset α
```

<!--en-->
**Proof** Rewrite `Lset α`{.Agda} by its computation rule, so that the goal is a membership in the union over the presentation of `α`{.Agda}. The index `m`{.Agda} of that union is the one that names `δ`{.Agda}, and the hypothesis on `x`{.Agda} is transported to the member that `m`{.Agda} names.
<!--zh-->
**证明** 用计算规则改写 `Lset α`{.Agda}，目标就成为 `α`{.Agda} 的呈现上的并集中的成员关系。该并集的索引 `m`{.Agda} 取指名 `δ`{.Agda} 的那个，关于 `x`{.Agda} 的假设被传输到 `m`{.Agda} 所指的成员处。
<!--ja-->
**証明** 計算規則で `Lset α`{.Agda} を書き換えると、目標は `α`{.Agda} の提示上の和集合への帰属関係になる。その和集合の添字 `m`{.Agda} は `δ`{.Agda} を名指すものにとり、`x`{.Agda} についての仮定を `m`{.Agda} が指す成員へ輸送する。
<!--/-->

```agda
Lset-in α δ x δ∈α x∈𝒟ₒδ =
  subst (x ∈ᵗ_) (sym (Lset-compute α))
    (⋃ᶠ← ∣ m , subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) (sym p) x∈𝒟ₒδ ∣♯)
  where
```

<!--en-->
The index `m`{.Agda} is extracted by `∈-asFiber`{.Agda} from the membership of `δ`{.Agda} in `α`{.Agda}.
<!--zh-->
索引 `m`{.Agda} 由 `∈-asFiber`{.Agda} 从 `δ`{.Agda} 属于 `α`{.Agda} 的成员关系中提取。
<!--ja-->
添字 `m`{.Agda} は、`δ`{.Agda} が `α`{.Agda} に属する帰属関係から `∈-asFiber`{.Agda} によって取り出す。
<!--/-->

```agda
  m : ⟪ α ⟫
  m = ∈-asFiber δ∈α .fst
```

<!--en-->
The path `p`{.Agda} from the image of `m`{.Agda} to `δ`{.Agda} is what the transport uses.
<!--zh-->
从 `m`{.Agda} 的像到 `δ`{.Agda} 的路径 `p`{.Agda} 供传输使用。
<!--ja-->
`m`{.Agda} の像から `δ`{.Agda} へのパス `p`{.Agda} を輸送に使う。
<!--/-->

```agda
  p : ⟪ α ⟫↪ m ≡ δ
  p = ∈-asFiber δ∈α .snd
```

<!--en-->
**Lemma** (`Lset-out`{.Agda}) Conversely, a member `x`{.Agda} of `Lset α`{.Agda} merely comes from an earlier stage: there is a member `δ`{.Agda} of `α`{.Agda} with `x`{.Agda} in `𝒟ₒ (Lset δ)`{.Agda}. We rewrite by the computation rule, `⋃ᶠ→`{.Agda} gives an index `m`{.Agda}, and `map♯`{.Agda} turns it into `δ`{.Agda} equal to `⟪ α ⟫↪ m`{.Agda}. The witness is a sheaf existential because the union names no canonical predecessor.
<!--zh-->
**引理** (`Lset-out`{.Agda}) 反过来，`Lset α`{.Agda} 的成员 `x`{.Agda} 仅仅来自某个更早的[层]{.term-ref #stage}：存在 `α`{.Agda} 的成员 `δ`{.Agda}，使 `x`{.Agda} 属于 `𝒟ₒ (Lset δ)`{.Agda}。我们用计算规则改写，`⋃ᶠ→`{.Agda} 给出索引 `m`{.Agda}，`map♯`{.Agda} 再把它变成等于 `⟪ α ⟫↪ m`{.Agda} 的 `δ`{.Agda}。见证是层化存在量化，因为并集没有指定典范的前驱。
<!--ja-->
**補題** (`Lset-out`{.Agda}) 逆に、`Lset α`{.Agda} の成員 `x`{.Agda} は単にある先行する段階から来る。すなわち、`x`{.Agda} が `𝒟ₒ (Lset δ)`{.Agda} に属するような `α`{.Agda} の成員 `δ`{.Agda} が存在する。計算規則で書き換え、`⋃ᶠ→`{.Agda} が添字 `m`{.Agda} を与え、`map♯`{.Agda} がそれを `⟪ α ⟫↪ m`{.Agda} に等しい `δ`{.Agda} に変える。和集合が標準的な先行者を指定しないので、証人は層化存在量化である。
<!--/-->

```agda
Lset-out : (α x : S) → x ∈ᵗ Lset α
         → ∥ Σ[ δ ∶ S ] ((δ ∈ᵗ α) × (x ∈ᵗ 𝒟ₒ (Lset δ))) ∥♯[ ℓ ]
Lset-out α x x∈Lα = map♯
  (λ t → ⟪ α ⟫↪ (t .fst) , (member α (t .fst) , t .snd))
  (⋃ᶠ→ (subst (x ∈ᵗ_) (Lset-compute α) x∈Lα))
```

<!--en-->
**Lemma** (`Lset-mono`{.Agda}) Stages grow along membership: if `β`{.Agda} belongs to `α`{.Agda}, then every member of `Lset β`{.Agda} belongs to `Lset α`{.Agda}. By `Lset⊆𝒟ₒ`{.Agda} the member lies in `𝒟ₒ (Lset β)`{.Agda}, and `Lset-in`{.Agda} carries it into `Lset α`{.Agda}.
<!--zh-->
**引理** (`Lset-mono`{.Agda}) 各[层]{.term-ref #stage}沿成员关系递增：若 `β`{.Agda} 属于 `α`{.Agda}，则 `Lset β`{.Agda} 的每个成员都属于 `Lset α`{.Agda}。由 `Lset⊆𝒟ₒ`{.Agda}，该成员在 `𝒟ₒ (Lset β)`{.Agda} 中，`Lset-in`{.Agda} 再把它带进 `Lset α`{.Agda}。
<!--ja-->
**補題** (`Lset-mono`{.Agda}) 段階は帰属関係に沿って増大する。`β`{.Agda} が `α`{.Agda} に属するなら、`Lset β`{.Agda} の各成員は `Lset α`{.Agda} に属する。`Lset⊆𝒟ₒ`{.Agda} によりその成員は `𝒟ₒ (Lset β)`{.Agda} にあり、`Lset-in`{.Agda} がそれを `Lset α`{.Agda} へ運ぶ。
<!--/-->

```agda
Lset-mono : {α β : S} → β ∈ᵗ α → {x : S} → x ∈ᵗ Lset β → x ∈ᵗ Lset α
Lset-mono {α} {β} β∈α {x} x∈Lβ = Lset-in α β x β∈α (Lset⊆𝒟ₒ β x x∈Lβ)
```

<!--en-->
## Constructible sets

A set is constructible when it belongs to some stage whose index is an ordinal. Requiring the index to be an ordinal is where the tower, which accepts any set as an index, is restricted. The class is a proposition-valued predicate, so that it can be used to restrict the structure `𝒮ᵥ`{.Agda}.

**Definition** (`isL`{.Agda}) A set `x`{.Agda} is constructible when merely there are an ordinal `α`{.Agda} and a proof that `x`{.Agda} belongs to `Lset α`{.Agda}. The statement is a sheaf existential, so no canonical stage is attached to `x`{.Agda}.
<!--zh-->
## 可构造集合

集合是可构造的，当且仅当它属于某个以序数为索引的[层]{.term-ref #stage}。要求索引是序数，正是对接受任何集合为索引的塔所作的限制。这个类是取值于命题的谓词，因此可以用它来限制结构 `𝒮ᵥ`{.Agda}。

**定义** (`isL`{.Agda}) 集合 `x`{.Agda} 是可构造的，当且仅当仅仅存在序数 `α`{.Agda} 以及 `x`{.Agda} 属于 `Lset α`{.Agda} 的证明。这一陈述是层化存在量化，所以没有典范的[层]{.term-ref #stage}附属于 `x`{.Agda}。
<!--ja-->
## 構成可能な集合

集合が構成可能であるとは、添字が順序数であるようなある段階に属することをいう。添字が順序数であることを要求するところで、任意の集合を添字として受け入れる塔が制限される。このクラスは命題値の述語なので、構造 `𝒮ᵥ`{.Agda} を制限するのに使える。

**定義** (`isL`{.Agda}) 集合 `x`{.Agda} が構成可能であるとは、単に、順序数 `α`{.Agda} と、`x`{.Agda} が `Lset α`{.Agda} に属する証明が存在することをいう。この主張は層化存在量化なので、`x`{.Agda} に標準的な段階は付随しない。
<!--/-->

```agda
isL : S → hProp (ℓ-suc ℓ)
isL x = ∥ Σ[ α ∶ S ] (IsOrd α × (x ∈ᵗ Lset α)) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`nullIsL`{.Agda}) Constructibility is a null proposition, because it is a sheaf existential: this is `null∥∥♯`{.Agda}.
<!--zh-->
**引理** (`nullIsL`{.Agda}) 可构造性是零化命题，因为它是层化存在量化：这就是 `null∥∥♯`{.Agda}。
<!--ja-->
**補題** (`nullIsL`{.Agda}) 構成可能性は零化命題である。それが層化存在量化だからであり、これは `null∥∥♯`{.Agda} である。
<!--/-->

```agda
nullIsL : (x : S) → isNull ℓ (isL x)
nullIsL x = null∥∥♯ _
```

<!--en-->
**Lemma** (`isL-trans`{.Agda}) The class of constructible sets is transitive. Let `y`{.Agda} belong to a constructible set `x`{.Agda}. The goal `isL y`{.Agda} is null, so `rec♯`{.Agda} eliminates the witness of `x`{.Agda}: an ordinal `α`{.Agda} and a membership of `x`{.Agda} in `Lset α`{.Agda}. Since `Lset α`{.Agda} is transitive by `Lset-trans`{.Agda}, the set `y`{.Agda} belongs to it, with the same ordinal.
<!--zh-->
**引理** (`isL-trans`{.Agda}) 可构造集合的类是传递的。设 `y`{.Agda} 属于可构造集合 `x`{.Agda}。目标 `isL y`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去 `x`{.Agda} 的见证：序数 `α`{.Agda} 与 `x`{.Agda} 属于 `Lset α`{.Agda} 的成员关系。由 `Lset-trans`{.Agda}，`Lset α`{.Agda} 是传递的，所以 `y`{.Agda} 属于它，序数不变。
<!--ja-->
**補題** (`isL-trans`{.Agda}) 構成可能な集合のクラスは推移的である。`y`{.Agda} が構成可能な集合 `x`{.Agda} に属するとする。目標 `isL y`{.Agda} は零化命題なので、`rec♯`{.Agda} が `x`{.Agda} の証人、すなわち順序数 `α`{.Agda} と `x`{.Agda} が `Lset α`{.Agda} に属する帰属関係を除去する。`Lset α`{.Agda} は `Lset-trans`{.Agda} により推移的なので、`y`{.Agda} は同じ順序数でそれに属する。
<!--/-->

```agda
isL-trans : Transitive isL
isL-trans {x} {y} y∈x = rec♯ (isL y) (nullIsL y)
  (λ t → ∣ t .fst , (t .snd .fst , Lset-trans (t .fst) y∈x (t .snd .snd)) ∣♯)
```

<!--en-->
**Lemma** (`Lset→isL`{.Agda}) A member of a stage with an ordinal index is constructible: the ordinal, its ordinality and the membership form the witness.
<!--zh-->
**引理** (`Lset→isL`{.Agda}) 以序数为索引的[层]{.term-ref #stage}的成员是可构造的：序数、它是序数这一事实，以及成员关系，构成见证。
<!--ja-->
**補題** (`Lset→isL`{.Agda}) 添字が順序数であるような段階の成員は構成可能である。順序数、それが順序数であること、帰属関係が証人をなす。
<!--/-->

```agda
Lset→isL : (α : S) → IsOrd α → (x : S) → x ∈ᵗ Lset α → ⟨ isL x ⟩
Lset→isL α oα x x∈Lα = ∣ α , (oα , x∈Lα) ∣♯
```

<!--en-->
## The stable reading

The constructible universe is read in two ways. The later chapters build its sets in the sheaf reading of the hierarchy chapter, with the structure `𝒮ʟ`{.Agda} and the satisfaction relation `_⊨_`{.Agda} of the next two sections. The theorems that the constructible universe satisfies ZF read it in the stable reading, as the chapter on the description principle reads the hierarchy: membership and equality are the stable atoms of `V.Description.Stable.𝒮ᵥ`{.Agda}, and disjunction and existence are double negations. The carrier and the class `isL`{.Agda} are the same in both readings. The names of the stable reading are collected in the module `Stable`{.Agda} and written with its prefix, as in `Stable.𝒮ʟ`{.Agda}; the module comes first, so that the sheaf-reading names below remain unqualified.
<!--zh-->
## 稳定读法

可构造宇宙有两种读法。后续各章在累积层级一章的层读法中构造它的集合，使用接下来两节的结构 `𝒮ʟ`{.Agda} 与满足关系 `_⊨_`{.Agda}。关于可构造宇宙满足 ZF 的定理则在稳定读法中解释它，正如描述原理一章那样解释累积层级：成员关系与等词是 `V.Description.Stable.𝒮ᵥ`{.Agda} 的稳定原子，析取与存在取双重否定。两种读法的载体与类 `isL`{.Agda} 相同。稳定读法的名字收在模块 `Stable`{.Agda} 中，并带着它的前缀书写，例如 `Stable.𝒮ʟ`{.Agda}；这个模块放在前面，使下面层读法的名字可以不加前缀。
<!--ja-->
## 安定な読み方

構成可能宇宙は二通りに読まれる。後の章は、累積階層の章の層の読み方で、次の二つの節の構造 `𝒮ʟ`{.Agda} と充足関係 `_⊨_`{.Agda} を使ってその集合を作る。構成可能宇宙が ZF を満たすという定理は、記述原理の章が累積階層を読むのと同じく、それを安定な読み方で読む。帰属と等号は `V.Description.Stable.𝒮ᵥ`{.Agda} の安定な原子であり、選言と存在は二重否定である。台とクラス `isL`{.Agda} は二つの読み方で同じである。安定な読み方の名前はモジュール `Stable`{.Agda} にまとめ、`Stable.𝒮ʟ`{.Agda} のようにその接頭辞をつけて書く。このモジュールを先に置くので、以下の層の読み方の名前は接頭辞なしで使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Stable where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The stable structure of the hierarchy is referred to through a private abbreviation.
<!--zh-->
累积层级的稳定结构经一个私有缩写来引用。
<!--ja-->
累積階層の安定な構造は、非公開の略記を通して参照する。
<!--/-->

```agda
  private module SV = V.Description.Stable {ℓ}
```

<!--en-->
**Construction** (`Stable.𝒮ʟ`{.Agda}) The structure of the constructible universe in the stable reading restricts the stable structure of the hierarchy to the class `isL`{.Agda}. Its carrier is the type of constructible sets; its truth values are the stable propositions `Ω♯ (ℓ-suc ℓ)`{.Agda}.
<!--zh-->
**构造** (`Stable.𝒮ʟ`{.Agda}) 稳定读法中的可构造宇宙结构，是把累积层级的稳定结构限制到类 `isL`{.Agda} 上。它的载体是可构造集合的类型，真值是稳定命题 `Ω♯ (ℓ-suc ℓ)`{.Agda}。
<!--ja-->
**構成** (`Stable.𝒮ʟ`{.Agda}) 安定な読み方での構成可能宇宙の構造は、累積階層の安定な構造をクラス `isL`{.Agda} に制限したものである。その台は構成可能な集合の型であり、真理値は安定な命題 `Ω♯ (ℓ-suc ℓ)`{.Agda} である。
<!--/-->

```agda
  𝒮ʟ : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))
  𝒮ʟ = SV.𝒮ᵥ ↾ isL
```

<!--en-->
Satisfaction in the stable reading comes from the absoluteness machinery of the first-order part, instantiated at the stable structure with the truth values `stableTruth`{.Agda}, uniform by `stableUniform`{.Agda}. The class is transitive for the stable membership as well: `isL-trans`{.Agda} applies once the sealed membership is read back with `SV.∈→`{.Agda}. The module exports the satisfaction relation `_⊨ᵐ_`{.Agda} and the value `⟦_⟧ᵐ`{.Agda} of a term of this instance, renamed to the usual symbols, together with the absoluteness `abs₀`{.Agda} of Δ₀ formulas; other chapters reach them through the prefix `Stable`{.Agda}.
<!--zh-->
稳定读法中的满足关系来自一阶逻辑部分的绝对性设施，实例化在稳定结构上，真值取 `stableTruth`{.Agda}，由 `stableUniform`{.Agda} 知它是一致的。对稳定的成员关系，这个类同样是传递的：把封住的成员关系用 `SV.∈→`{.Agda} 读回之后，`isL-trans`{.Agda} 即可应用。本模块把这个实例的满足关系 `_⊨ᵐ_`{.Agda} 与项的值 `⟦_⟧ᵐ`{.Agda} 改用通常的符号导出，并导出 Δ₀ 公式的绝对性 `abs₀`{.Agda}；其他章经前缀 `Stable`{.Agda} 使用它们。
<!--ja-->
安定な読み方での充足関係は、一階論理の部の絶対性の仕組みを、真理値 `stableTruth`{.Agda} (`stableUniform`{.Agda} により一様である) とともに安定な構造で実例化して得る。このクラスは安定な帰属についても推移的である。封じられた帰属を `SV.∈→`{.Agda} で読み戻せば `isL-trans`{.Agda} が使える。このモジュールは、この実例の充足関係 `_⊨ᵐ_`{.Agda} と項の値 `⟦_⟧ᵐ`{.Agda} を通常の記号に改名し、Δ₀ 論理式の絶対性 `abs₀`{.Agda} とともに公開する。他の章は接頭辞 `Stable`{.Agda} を通してそれらを使う。
<!--/-->

```agda
  module AbsL = FOL.Absoluteness.Single SV.𝒮ᵥ stableTruth stableUniform isL
    (λ m → isL-trans (SV.∈→ m)) using ( _⊨ᵐ_; ⟦_⟧ᵐ; abs₀ )
  open AbsL public using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

</div>
</details>

<!--en-->
## The structure of the constructible universe
<!--zh-->
## 可构造宇宙的结构
<!--ja-->
## 構成可能宇宙の構造
<!--/-->

<!--en-->
**Construction** (`𝒮ʟ`{.Agda}) Restricting `𝒮ᵥ`{.Agda} to the class `isL`{.Agda} gives the structure of the constructible universe. Its elements are sets together with proofs of constructibility, and equality and membership are read through the first projection.
<!--zh-->
**构造** (`𝒮ʟ`{.Agda}) 把 `𝒮ᵥ`{.Agda} 限制到类 `isL`{.Agda} 上，便得到可构造宇宙的结构。它的元素是集合连同可构造性的证明，等词与成员关系经第一投影来读取。
<!--ja-->
**構成** (`𝒮ʟ`{.Agda}) `𝒮ᵥ`{.Agda} をクラス `isL`{.Agda} に制限すると、構成可能宇宙の構造が得られる。その元は集合と構成可能性の証明の組であり、等号と帰属関係は第一射影を通して読む。
<!--/-->

```agda
𝒮ʟ : ZFStructure (ℓ-suc ℓ) (hProp♯ ℓ (ℓ-suc ℓ))
𝒮ʟ = 𝒮ᵥ ↾ isL
```

<!--en-->
**Lemma** (`isSheafL`{.Agda}) The carrier of `𝒮ʟ`{.Agda} is a sheaf. We give an isomorphism between constructible sets and families of constructible sets indexed by an irrefutable proposition `P`{.Agda}, and `isoToIsEquiv`{.Agda} turns it into the sheaf condition.
<!--zh-->
**引理** (`isSheafL`{.Agda}) `𝒮ʟ`{.Agda} 的载体是[层]{.term-ref #sheaf}。我们给出可构造集合与由不可反驳命题 `P`{.Agda} 索引的可构造集合族之间的同构，`isoToIsEquiv`{.Agda} 把它变成[层]{.term-ref #sheaf}的条件。
<!--ja-->
**補題** (`isSheafL`{.Agda}) `𝒮ʟ`{.Agda} の台は層である。構成可能な集合と、反論不能な命題 `P`{.Agda} で添字づけられた構成可能な集合の族との間の同型を与え、`isoToIsEquiv`{.Agda} がそれを層の条件に変える。
<!--/-->

```agda
isSheafL : isSheaf ℓ (Σ[ x ∶ S ] ⟨ isL x ⟩)
isSheafL P d = isoToIsEquiv (iso (λ y _ → y) g sec ret)
  where
```

<!--en-->
A family of constructible sets is glued in the sheaf `V♯`{.Agda} by `glueSheaf`{.Agda}. The glued set is constructible, because `isL`{.Agda} is null, and over each point of `P`{.Agda} it is the member of the family, by `glueSheaf-β`{.Agda}.
<!--zh-->
可构造集合族在[层]{.term-ref #sheaf} `V♯`{.Agda} 中由 `glueSheaf`{.Agda} 粘合。粘合所得的集合是可构造的，因为 `isL`{.Agda} 是零化命题；在 `P`{.Agda} 的每个点处，它由 `glueSheaf-β`{.Agda} 就是族的成员。
<!--ja-->
構成可能な集合の族は、層 `V♯`{.Agda} の中で `glueSheaf`{.Agda} によって貼り合わされる。貼り合わせた集合は、`isL`{.Agda} が零化命題なので構成可能であり、`P`{.Agda} の各点では `glueSheaf-β`{.Agda} により族の成員である。
<!--/-->

```agda
  g : (⟨ P ⟩ → Σ[ x ∶ S ] ⟨ isL x ⟩) → Σ[ x ∶ S ] ⟨ isL x ⟩
  g k = glueSheaf isSheafV♯ P d (λ p → k p .fst)
      , nullIsL _ P d λ p →
          subst (λ w → ⟨ isL w ⟩) (sym (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)) (k p .snd)
```

<!--en-->
Gluing a family and then restricting to a point returns the family, by `glueSheaf-β`{.Agda}. Two constructible sets with the same underlying set are equal, by `Σ≡Prop`{.Agda}.
<!--zh-->
先粘合一个族再限制到一个点，便得回这个族，这由 `glueSheaf-β`{.Agda} 得到。[底层]{.gloss}集合相同的两个可构造集合相等，这由 `Σ≡Prop`{.Agda} 得到。
<!--ja-->
族を貼り合わせてからある点に制限すると、族に戻る。これは `glueSheaf-β`{.Agda} による。底の集合が同じ二つの構成可能な集合は、`Σ≡Prop`{.Agda} により等しい。
<!--/-->

```agda
  sec : (k : ⟨ P ⟩ → Σ[ x ∶ S ] ⟨ isL x ⟩) → (λ _ → g k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ v → isL v .snd) (glueSheaf-β isSheafV♯ P d (λ p → k p .fst) p)
```

<!--en-->
Gluing a constant family returns its value. The two sets agree by separation along `P`{.Agda}, `sepSheaf`{.Agda}, with `glueSheaf-β`{.Agda} at each point.
<!--zh-->
粘合一个常值族便得回它的值。两个集合沿 `P`{.Agda} 分离相等，即 `sepSheaf`{.Agda}，在每个点处用 `glueSheaf-β`{.Agda}。
<!--ja-->
定数の族を貼り合わせるとその値に戻る。二つの集合は `P`{.Agda} に沿った分離 `sepSheaf`{.Agda} により一致し、各点では `glueSheaf-β`{.Agda} を使う。
<!--/-->

```agda
  ret : (w : Σ[ x ∶ S ] ⟨ isL x ⟩) → g (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ v → isL v .snd)
    (sepSheaf isSheafV♯ P d _ _ λ p → glueSheaf-β isSheafV♯ P d (λ _ → w .fst) p)
```

<!--en-->
**Lemma** (`L≡`{.Agda}) Two constructible sets are equal when their underlying sets are, because constructibility is a proposition.
<!--zh-->
**引理** (`L≡`{.Agda}) 两个可构造集合，只要[底层]{.gloss}集合相等，它们就相等，因为可构造性是命题。
<!--ja-->
**補題** (`L≡`{.Agda}) 二つの構成可能な集合は、底の集合が等しければ等しい。構成可能性が命題だからである。
<!--/-->

```agda
L≡ : {x y : Σ[ x ∶ S ] ⟨ isL x ⟩} → x .fst ≡ y .fst → x ≡ y
L≡ = Σ≡Prop (λ v → (isL v) .snd)
```

<!--en-->
**Lemma** (`nullPathL`{.Agda}) Equality in `𝒮ʟ`{.Agda} is a null proposition. Paths glue along irrefutable propositions because the carrier is a sheaf: this is `sepSheaf`{.Agda} at `isSheafL`{.Agda}.
<!--zh-->
**引理** (`nullPathL`{.Agda}) `𝒮ʟ`{.Agda} 中的等词是零化命题。路径沿不可反驳命题粘合，因为载体是[层]{.term-ref #sheaf}：这就是 `isSheafL`{.Agda} 处的 `sepSheaf`{.Agda}。
<!--ja-->
**補題** (`nullPathL`{.Agda}) `𝒮ʟ`{.Agda} における等号は零化命題である。台が層なので、パスは反論不能な命題に沿って貼り合わされる。これは `isSheafL`{.Agda} での `sepSheaf`{.Agda} である。
<!--/-->

```agda
nullPathL : (x y : ZFStructure.S 𝒮ʟ) → isNull ℓ ((x ≡ y) , ZFStructure.isSetS 𝒮ʟ x y)
nullPathL x y P d f = sepSheaf isSheafL P d x y f
```

<!--en-->
## Satisfaction in the constructible universe

The later chapters read formulas in the constructible universe, and they all read them with one relation. The absoluteness machinery of the first-order part supplies it. Instantiating `FOL.Absoluteness.Single`{.Agda} at the structure `𝒮ᵥ`{.Agda} in the sheaf reading (`sheafTruth`{.Agda}, uniform by `sheafUniform`{.Agda}), the transitive class `isL`{.Agda} and its transitivity proof `isL-trans`{.Agda} gives the instance `AbsL`{.Agda}. This chapter makes three of its names available: the satisfaction relation `_⊨_`{.Agda} for environments of constructible sets, the value `⟦_⟧`{.Agda} of a term in such an environment, and `abs₀`{.Agda}, the absoluteness of Δ₀ formulas. The last says that the inner satisfaction of a Δ₀ formula equals the outer one, taken at the first projections of the environment. This instance of the sheaf reading is applied here and nowhere else. A fact that one chapter proves about `γ ⊨ φ`{.Agda} is therefore stated with the same relation in every chapter that uses it, so the type checker can match the two statements without unfolding the relation.
<!--zh-->
## 可构造宇宙中的满足关系

后续各章都在可构造宇宙中解释公式，而且都用同一个关系来解释。一阶逻辑部分的绝对性设施提供这个关系。把 `FOL.Absoluteness.Single`{.Agda} 实例化在层读法 (`sheafTruth`{.Agda}，由 `sheafUniform`{.Agda} 知它是一致的) 下的结构 `𝒮ᵥ`{.Agda}、传递类 `isL`{.Agda} 及其传递性证明 `isL-trans`{.Agda} 上，便得到实例 `AbsL`{.Agda}。本章提供其中的三个名字：可构造集合环境下的满足关系 `_⊨_`{.Agda}，项在这种环境下的值 `⟦_⟧`{.Agda}，以及 Δ₀ 公式的绝对性 `abs₀`{.Agda}。最后一个说，Δ₀ 公式的内层满足等于外层满足，后者在环境的第一投影处取值。层读法的这个实例只在这里应用。因此，某一章关于 `γ ⊨ φ`{.Agda} 证明的事实，在每个使用它的章节中都用同一个关系陈述，所以类型检查器匹配这两处陈述时无需展开这个关系。
<!--ja-->
## 構成可能宇宙での充足関係

後の章はみな構成可能宇宙で論理式を読み、しかも一つの同じ関係で読む。その関係は一階論理の部の絶対性の仕組みが与える。`FOL.Absoluteness.Single`{.Agda} を層の読み方 (`sheafTruth`{.Agda}。`sheafUniform`{.Agda} により一様である) での構造 `𝒮ᵥ`{.Agda}、推移的クラス `isL`{.Agda} とその推移性の証明 `isL-trans`{.Agda} で実例化すると、実例 `AbsL`{.Agda} が得られる。本章はそのうち三つの名前を提供する。構成可能集合の環境での充足関係 `_⊨_`{.Agda}、そのような環境での項の値 `⟦_⟧`{.Agda}、そして Δ₀ 論理式の絶対性 `abs₀`{.Agda} である。最後のものは、Δ₀ 論理式の内側の充足が、環境の第一射影で取った外側の充足に等しいことをいう。層の読み方のこの実例はここでだけ適用される。したがって、ある章が `γ ⊨ φ`{.Agda} について証明した事実は、それを使うどの章でも同じ関係で述べられ、型検査器は二つの主張を、この関係を展開せずに突き合わせられる。
<!--/-->

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ sheafTruth sheafUniform isL isL-trans using ( _⊨ᵐ_; ⟦_⟧ᵐ; abs₀ )
open AbsL public using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ ; ⟦_⟧ᵐ to ⟦_⟧ )
```

<!--en-->
## Recap

The definable power set `𝒟`{.Agda} preserves transitivity (`𝒟-trans`{.Agda}), as do the empty set (`∅-trans`{.Agda}) and unions of small families (`setUnion-trans`{.Agda}). The tower `Lset`{.Agda} is defined by recursion on membership from the step `LsetStep`{.Agda}, and its computation rule `Lset-compute`{.Agda} shows that every stage is transitive (`Lset-trans`{.Agda}) and that stages grow along membership (`Lset-in`{.Agda}, `Lset-out`{.Agda}, `Lset-mono`{.Agda}). A set is constructible (`isL`{.Agda}) when it merely belongs to a stage with an ordinal index (`IsOrd`{.Agda}). The class is transitive (`isL-trans`{.Agda}), and restricting `𝒮ᵥ`{.Agda} to it gives the structure `𝒮ʟ`{.Agda} of the constructible universe, whose carrier is a sheaf (`isSheafL`{.Agda}). Thus the constructible universe is a transitive class of the hierarchy, with the structure `𝒮ʟ`{.Agda}. The single instance `AbsL`{.Agda} of the absoluteness machinery at this class supplies the satisfaction relation `_⊨_`{.Agda} that all later chapters share. The module `Stable`{.Agda} reads the same class in the stable reading (`Stable.𝒮ʟ`{.Agda}, with its own satisfaction relation), the reading of the theorems that it satisfies ZF.
<!--zh-->
## 小结

可定义幂集 `𝒟`{.Agda} 保持传递性 (`𝒟-trans`{.Agda})，空集 (`∅-trans`{.Agda}) 与小族之并 (`setUnion-trans`{.Agda}) 也是如此。塔 `Lset`{.Agda} 由步函数 `LsetStep`{.Agda} 沿成员关系递归定义，其计算规则 `Lset-compute`{.Agda} 说明每一[层]{.term-ref #stage}都是传递的 (`Lset-trans`{.Agda})，并且各[层]{.term-ref #stage}沿成员关系递增 (`Lset-in`{.Agda}、`Lset-out`{.Agda}、`Lset-mono`{.Agda})。集合是可构造的 (`isL`{.Agda})，当且仅当它仅仅属于某个以序数 (`IsOrd`{.Agda}) 为索引的[层]{.term-ref #stage}。这个类是传递的 (`isL-trans`{.Agda})，把 `𝒮ᵥ`{.Agda} 限制到它上面便得到可构造宇宙的结构 `𝒮ʟ`{.Agda}，其载体是[层]{.term-ref #sheaf} (`isSheafL`{.Agda})。因此可构造宇宙是累积层级的一个传递类，带有结构 `𝒮ʟ`{.Agda}。绝对性设施在这个类上的唯一实例 `AbsL`{.Agda} 提供了后续各章共用的满足关系 `_⊨_`{.Agda}。模块 `Stable`{.Agda} 在稳定读法中解释同一个类 (`Stable.𝒮ʟ`{.Agda}，连同它自己的满足关系)，这是关于它满足 ZF 的定理所用的读法。
<!--ja-->
## まとめ

定義可能冪集合 `𝒟`{.Agda} は推移性を保ち (`𝒟-trans`{.Agda})、空集合 (`∅-trans`{.Agda}) と小さな族の和集合 (`setUnion-trans`{.Agda}) も同様である。塔 `Lset`{.Agda} はステップ `LsetStep`{.Agda} から帰属関係に沿った再帰で定義され、その計算規則 `Lset-compute`{.Agda} により、各段階は推移的であり (`Lset-trans`{.Agda})、段階は帰属関係に沿って増大する (`Lset-in`{.Agda}、`Lset-out`{.Agda}、`Lset-mono`{.Agda})。集合が構成可能である (`isL`{.Agda}) とは、添字が順序数 (`IsOrd`{.Agda}) であるようなある段階に単に属することである。このクラスは推移的であり (`isL-trans`{.Agda})、`𝒮ᵥ`{.Agda} をそれに制限すると構成可能宇宙の構造 `𝒮ʟ`{.Agda} が得られ、その台は層である (`isSheafL`{.Agda})。したがって、構成可能宇宙は階層の推移的なクラスであり、構造 `𝒮ʟ`{.Agda} をもつ。このクラスでの絶対性の仕組みの唯一の実例 `AbsL`{.Agda} が、後の章すべてが共有する充足関係 `_⊨_`{.Agda} を与える。モジュール `Stable`{.Agda} は同じクラスを安定な読み方で読む (`Stable.𝒮ʟ`{.Agda} と、それ自身の充足関係)。これが、それが ZF を満たすという定理の読み方である。
<!--/-->
