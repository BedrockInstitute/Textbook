```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The first stage meeting a set
<!--zh-->
# 首次与集合相交的层
<!--ja-->
# 集合と交わる最初の段階
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter shows that the least ordinal at which a property of ordinals holds is a successor with a unique predecessor, provided that an ordinal below it at whose successor the property holds is known to exist as a sheaf existential (`predOf`{.Agda}), and it gives every constructible set a bounding ordinal whose stage contains the set, its members and their members (`stageBound`{.Agda}). Together these make the stage at which a set is born a definite object and place a whole family of candidates in one common stage. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章证明：若在层化存在量化的意义下存在一个低于最小序数的序数，使序数性质在其后继处成立，则使该性质成立的最小序数是后继序数，且其前驱唯一 (`predOf`{.Agda})；本章还为每个可构造集合给出一个上界序数，其[层]{.term-ref #stage}包含该集合、它的元素以及元素的元素 (`stageBound`{.Agda})。二者合起来，使集合的[诞生层]{.term-ref #birth-stage}成为确定的对象，并使一整族候选者落在同一个[层]{.term-ref #stage}中。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、序数の性質が成り立つ最小の順序数について、それより小さい順序数でその後者において性質が成り立つものが層化存在量化の意味で存在するならば、その順序数は後者順序数であり、その前者は一意であることを示す (`predOf`{.Agda})。また、各構成可能集合に対し、その段階がこの集合、その要素、要素の要素を含む上界順序数を与える (`stageBound`{.Agda})。この二つにより、集合が誕生する段階は確定した対象となり、候補の族全体が一つの共通の段階に収まる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Choice.FirstIntersectionStage {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; null×; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; rec♯; map♯; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sep; trunc; 𝒮̃ᵥ; isSheafV♯; ∈-irrefl )
open import V.Constructions {ℓ} Ω♯r using ( sucV; ∈sucV→; self∈sucV; ω )
open import V.Ordinal {ℓ} Ω♯r
  using ( IsOrd; IsOrdₚ; isPropIsOrd; nullIsOrd; mem-ord; suc-ord; bound2; ω-ord )
import V.Description
open import L.Constructible {ℓ} Ω♯r
  using ( isL; Lset; Lset-trans; Lset-out; Lset-mono )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( suc∈or≡ )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ω♯r using ( Lset-suc )
```

<!--en-->
## Predecessors of an ordinal

Why is the ordinal at which a set first appears among the stages a successor? A member of `Lset σ`{.Agda} is formed in the definable power set of some earlier stage, and for an ordinal `δ`{.Agda} the stage `Lset (sucV δ)`{.Agda} is exactly the definable power set of `Lset δ`{.Agda}. To make this precise we need the notion of a predecessor, together with the fact that a predecessor, once it exists, is unique; uniqueness is what lets a predecessor known only as a [sheaf existential]{.term-ref #sheaf-existential} be read off as data. This section proves the elementary facts about predecessors that make that possible, and the next one gives the answer.

We work in the hierarchy `V♯`{.Agda} with its structure `𝒮̃ᵥ`{.Agda}. Its carrier is `S`{.Agda}, and `x ∈ᵗ y`{.Agda} is the type of proofs that `x`{.Agda} belongs to `y`{.Agda}. Leastness of an ordinal for a property, `isLeastOrd`{.Agda}, comes from the module `V.Description.LeastOrdinal`{.Agda} of the chapter on the description principle, applied at `Ω♯r`{.Agda}.
<!--zh-->
## 序数的前驱

为什么集合在各[层]{.term-ref #stage}中首次出现的序数是后继序数？`Lset σ`{.Agda} 的元素形成于某个更早的[层]{.term-ref #stage}的可定义幂集之中；而对序数 `δ`{.Agda}，[层]{.term-ref #stage} `Lset (sucV δ)`{.Agda} 恰是 `Lset δ`{.Agda} 的可定义幂集。要把这一点说精确，需要前驱的概念，以及「前驱一旦存在便唯一」这一事实；唯一性使得只以[层化存在量化]{.term-ref #sheaf-existential}形式已知的前驱可以作为数据读出。本节证明关于前驱的若干基本事实，使这一点成为可能；下一节给出回答。

我们在[层级]{.term-ref #hierarchy} `V♯`{.Agda} 及其结构 `𝒮̃ᵥ`{.Agda} 中工作。它的载体是 `S`{.Agda}，而 `x ∈ᵗ y`{.Agda} 是「`x`{.Agda} 属于 `y`{.Agda}」的证明所构成的类型。序数对某性质的最小性 `isLeastOrd`{.Agda} 来自描述原理一章的模块 `V.Description.LeastOrdinal`{.Agda}，在 `Ω♯r`{.Agda} 处应用。
<!--ja-->
## 順序数の前者

なぜ集合が諸段階の中で最初に現れる順序数は後者順序数なのか。`Lset σ`{.Agda} の要素は、より早い段階の定義可能冪集合の中で作られる。そして順序数 `δ`{.Agda} に対し、段階 `Lset (sucV δ)`{.Agda} はまさに `Lset δ`{.Agda} の定義可能冪集合である。これを正確にするには前者の概念と、前者は存在すれば一意であるという事実が要る。一意性があるから、[層化存在量化]{.term-ref #sheaf-existential}としてしか知られていない前者をデータとして読み出せる。この節は、それを可能にする前者についての基本的な事実を証明し、次の節がその答えを与える。

階層 `V♯`{.Agda} とその構造 `𝒮̃ᵥ`{.Agda} の中で議論する。台は `S`{.Agda} であり、`x ∈ᵗ y`{.Agda} は「`x`{.Agda} が `y`{.Agda} に属する」ことの証明の型である。ある性質について順序数が最小であること `isLeastOrd`{.Agda} は、記述原理の章のモジュール `V.Description.LeastOrdinal`{.Agda} を `Ω♯r`{.Agda} で適用して得る。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open V.Description.LeastOrdinal {ℓ} Ω♯r using ( isLeastOrd )
```

<!--en-->
**Definition** (`IsPredOf`{.Agda}) The type `IsPredOf σ δ`{.Agda} says that `δ`{.Agda} is a predecessor of `σ`{.Agda}: `δ`{.Agda} is an ordinal and `sucV δ ≡ σ`{.Agda}.
<!--zh-->
**定义** (`IsPredOf`{.Agda}) 类型 `IsPredOf σ δ`{.Agda} 说 `δ`{.Agda} 是 `σ`{.Agda} 的前驱：`δ`{.Agda} 是序数，且 `sucV δ ≡ σ`{.Agda}。
<!--ja-->
**定義** (`IsPredOf`{.Agda}) 型 `IsPredOf σ δ`{.Agda} は、`δ`{.Agda} が `σ`{.Agda} の前者であること、すなわち `δ`{.Agda} が順序数であり `sucV δ ≡ σ`{.Agda} であることを述べる。
<!--/-->

```agda
IsPredOf : S → S → Type (ℓ-suc ℓ)
IsPredOf σ δ = IsOrd δ × (sucV δ ≡ σ)
```

<!--en-->
Uniqueness of the predecessor rests on the injectivity of the successor on ordinals, and that in turn rests on one fact about membership. An ordinal cannot lie in a set that lies in it.

**Lemma** (`cycle₂`{.Agda}) Let `a`{.Agda} be an ordinal with `a ∈ᵗ b`{.Agda} and `b ∈ᵗ a`{.Agda}. Transitivity of `a`{.Agda}, the first component of `orda`{.Agda}, turns the two memberships into `a ∈ᵗ a`{.Agda}, which `∈-irrefl`{.Agda} refutes.
<!--zh-->
前驱的唯一性依赖后继在序数上的单射性，而后者又依赖关于成员关系的一个事实：序数不能属于一个属于它自身的集合。

**引理** (`cycle₂`{.Agda}) 设 `a`{.Agda} 是序数，且 `a ∈ᵗ b`{.Agda} 与 `b ∈ᵗ a`{.Agda} 同时成立。`a`{.Agda} 的传递性，即 `orda`{.Agda} 的第一分量，把这两个成员关系变成 `a ∈ᵗ a`{.Agda}，而 `∈-irrefl`{.Agda} 反驳了它。
<!--ja-->
前者の一意性は後者が順序数上で単射であることに基づき、それはさらに所属についての一つの事実に基づく。順序数は、自分に属する集合には属せない。

**補題** (`cycle₂`{.Agda}) `a`{.Agda} を順序数とし、`a ∈ᵗ b`{.Agda} と `b ∈ᵗ a`{.Agda} がともに成り立つとする。`a`{.Agda} の推移性、すなわち `orda`{.Agda} の第一成分が、この二つの所属を `a ∈ᵗ a`{.Agda} に変え、`∈-irrefl`{.Agda} がそれを反駁する。
<!--/-->

```agda
private
  cycle₂ : (a b : S) → IsOrd a → a ∈ᵗ b → b ∈ᵗ a → ⊥₀
  cycle₂ a b orda a∈b b∈a = ∈-irrefl a (orda .fst a∈b b∈a)
```

<!--en-->
**Lemma** (`mem-branch`{.Agda}) Let `δ`{.Agda} be an ordinal, let `δ'`{.Agda} belong to `sucV δ`{.Agda}, and suppose that `δ ∈ᵗ δ'`{.Agda}. Then `δ ≡ δ'`{.Agda}. By `∈sucV→`{.Agda}, the set `δ'`{.Agda} merely belongs to `δ`{.Agda} or equals it. The first alternative, together with `δ ∈ᵗ δ'`{.Agda}, is the two-cycle that `cycle₂`{.Agda} excludes, and the second gives the equation by symmetry. The goal `δ ≡ δ'`{.Agda} is a proposition by `trunc`{.Agda} and null by `sep`{.Agda}, which says that two sets equal under an irrefutable hypothesis are equal. This is what allows `rec♯`{.Agda} to eliminate the sheaf existential.
<!--zh-->
**引理** (`mem-branch`{.Agda}) 设 `δ`{.Agda} 是序数，`δ'`{.Agda} 属于 `sucV δ`{.Agda}，且 `δ ∈ᵗ δ'`{.Agda}。则 `δ ≡ δ'`{.Agda}。由 `∈sucV→`{.Agda}，集合 `δ'`{.Agda} 仅仅属于 `δ`{.Agda} 或等于它。第一种情形连同 `δ ∈ᵗ δ'`{.Agda} 构成 `cycle₂`{.Agda} 所排除的二元环，第二种情形由对称性给出等式。目标 `δ ≡ δ'`{.Agda} 由 `trunc`{.Agda} 是命题，由 `sep`{.Agda} 是零化命题；`sep`{.Agda} 说在不可反驳的假设下相等的两个集合相等。这使 `rec♯`{.Agda} 能够消去层化存在量化。
<!--ja-->
**補題** (`mem-branch`{.Agda}) `δ`{.Agda} を順序数とし、`δ'`{.Agda} が `sucV δ`{.Agda} に属し、`δ ∈ᵗ δ'`{.Agda} であるとする。このとき `δ ≡ δ'`{.Agda} である。`∈sucV→`{.Agda} により、集合 `δ'`{.Agda} は単に `δ`{.Agda} に属するか、`δ`{.Agda} に等しい。第一の場合は `δ ∈ᵗ δ'`{.Agda} とあわせて `cycle₂`{.Agda} が排除する二つ組の循環となり、第二の場合は対称性により等式が得られる。目標 `δ ≡ δ'`{.Agda} は `trunc`{.Agda} により命題であり、`sep`{.Agda} により零化命題である。`sep`{.Agda} は、反論不能な仮定のもとで等しい二つの集合が等しいことを述べる。これにより `rec♯`{.Agda} が層化存在量化を除去できる。
<!--/-->

```agda
  mem-branch : (δ δ' : S) → IsOrd δ → δ' ∈ᵗ sucV δ → δ ∈ᵗ δ' → δ ≡ δ'
  mem-branch δ δ' ordδ δ'∈sδ δ∈δ' = rec♯ ((δ ≡ δ') , trunc δ δ') (λ P d f → sep P d δ δ' f)
    (⊎-rec (λ δ'∈δ → ⊥₀-rec (cycle₂ δ δ' ordδ δ∈δ' δ'∈δ)) (λ δ'≡δ → sym δ'≡δ))
    (∈sucV→ δ'∈sδ)
```

<!--en-->
**Lemma** (`ord-suc-inj`{.Agda}) The successor is injective on ordinals: if `δ`{.Agda} is an ordinal and `sucV δ ≡ sucV δ'`{.Agda}, then `δ ≡ δ'`{.Agda}.
<!--zh-->
**引理** (`ord-suc-inj`{.Agda}) 后继在序数上是单射：若 `δ`{.Agda} 是序数且 `sucV δ ≡ sucV δ'`{.Agda}，则 `δ ≡ δ'`{.Agda}。
<!--ja-->
**補題** (`ord-suc-inj`{.Agda}) 後者は順序数上で単射である。`δ`{.Agda} が順序数で `sucV δ ≡ sucV δ'`{.Agda} ならば `δ ≡ δ'`{.Agda} である。
<!--/-->

```agda
ord-suc-inj : (δ δ' : S) → IsOrd δ → sucV δ ≡ sucV δ' → δ ≡ δ'
```

<!--en-->
**Proof** Let `e : sucV δ ≡ sucV δ'`{.Agda} be given. The goal is a proposition and null, as in `mem-branch`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential `∈sucV→ δ∈sδ'`{.Agda}: the set `δ`{.Agda} merely belongs to `δ'`{.Agda} or equals it. If `δ ≡ δ'`{.Agda}, there is nothing to prove. If `δ`{.Agda} belongs to `δ'`{.Agda}, then `mem-branch`{.Agda} applies, since `δ'`{.Agda} also belongs to `sucV δ`{.Agda}.
<!--zh-->
**证明** 设 `e : sucV δ ≡ sucV δ'`{.Agda}。与 `mem-branch`{.Agda} 中一样，目标是命题且是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化 `∈sucV→ δ∈sδ'`{.Agda}：集合 `δ`{.Agda} 仅仅属于 `δ'`{.Agda} 或等于它。若 `δ ≡ δ'`{.Agda}，无需再证。若 `δ`{.Agda} 属于 `δ'`{.Agda}，则 `mem-branch`{.Agda} 适用，因为 `δ'`{.Agda} 也属于 `sucV δ`{.Agda}。
<!--ja-->
**証明** `e : sucV δ ≡ sucV δ'`{.Agda} が与えられたとする。`mem-branch`{.Agda} と同様に目標は命題かつ零化命題なので、`rec♯`{.Agda} が層化存在量化 `∈sucV→ δ∈sδ'`{.Agda} を除去する。集合 `δ`{.Agda} は単に `δ'`{.Agda} に属するか、`δ'`{.Agda} に等しい。`δ ≡ δ'`{.Agda} なら示すことはない。`δ`{.Agda} が `δ'`{.Agda} に属するなら、`δ'`{.Agda} も `sucV δ`{.Agda} に属するので `mem-branch`{.Agda} が使える。
<!--/-->

```agda
ord-suc-inj δ δ' ordδ e = rec♯ ((δ ≡ δ') , trunc δ δ') (λ P d f → sep P d δ δ' f)
  (⊎-rec (mem-branch δ δ' ordδ δ'∈sδ) (λ δ≡δ' → δ≡δ'))
  (∈sucV→ δ∈sδ')
  where
```

<!--en-->
Both memberships used above come from `self∈sucV`{.Agda}, a set belonging to its own successor, transported along `e`{.Agda}: `δ`{.Agda} belongs to `sucV δ`{.Agda}, hence to `sucV δ'`{.Agda}, and symmetrically `δ'`{.Agda} belongs to `sucV δ'`{.Agda}, hence to `sucV δ`{.Agda}.
<!--zh-->
上面用到的两个成员关系都来自 `self∈sucV`{.Agda}，即集合属于它自己的后继，再沿 `e`{.Agda} 运输：`δ`{.Agda} 属于 `sucV δ`{.Agda}，从而属于 `sucV δ'`{.Agda}；对称地，`δ'`{.Agda} 属于 `sucV δ'`{.Agda}，从而属于 `sucV δ`{.Agda}。
<!--ja-->
上で使った二つの所属は、集合が自分の後者に属することを表す `self∈sucV`{.Agda} を `e`{.Agda} に沿って輸送したものである。`δ`{.Agda} は `sucV δ`{.Agda} に属し、したがって `sucV δ'`{.Agda} に属する。対称に、`δ'`{.Agda} は `sucV δ'`{.Agda} に属し、したがって `sucV δ`{.Agda} に属する。
<!--/-->

```agda
  δ∈sδ' : δ ∈ᵗ sucV δ'
  δ∈sδ' = subst (δ ∈ᵗ_) e (self∈sucV δ)
  δ'∈sδ : δ' ∈ᵗ sucV δ
  δ'∈sδ = subst (δ' ∈ᵗ_) (sym e) (self∈sucV δ')
```

<!--en-->
**Definition** (`IsPredOfₚ`{.Agda}) Being a predecessor is a proposition: the ordinality of `δ`{.Agda} is one by `isPropIsOrd`{.Agda}, and the equation `sucV δ ≡ σ`{.Agda} is one by `trunc`{.Agda}. We package it as a proposition for use with the elimination principles of the sheaf logic.
<!--zh-->
**定义** (`IsPredOfₚ`{.Agda}) 前驱性是命题：`δ`{.Agda} 是序数这一条件由 `isPropIsOrd`{.Agda} 是命题，等式 `sucV δ ≡ σ`{.Agda} 由 `trunc`{.Agda} 是命题。我们把它打包成命题，以便使用[层]{.term-ref #sheaf}逻辑的消去原理。
<!--ja-->
**定義** (`IsPredOfₚ`{.Agda}) 前者であることは命題である。`δ`{.Agda} が順序数であることは `isPropIsOrd`{.Agda} により、等式 `sucV δ ≡ σ`{.Agda} は `trunc`{.Agda} により命題である。層の論理の除去原理を使うために、これを命題として梱包する。
<!--/-->

```agda
IsPredOfₚ : S → S → hProp (ℓ-suc ℓ)
IsPredOfₚ σ δ = IsPredOf σ δ , isProp× (isPropIsOrd δ) (trunc (sucV δ) σ)
```

<!--en-->
**Lemma** (`nullIsPredOf`{.Agda}) Being a predecessor is a null proposition. The ordinality of `δ`{.Agda} is null by `nullIsOrd`{.Agda}, the equation is null by `sep`{.Agda} as before, and `null×`{.Agda} combines the two.
<!--zh-->
**引理** (`nullIsPredOf`{.Agda}) 前驱性是零化命题。`δ`{.Agda} 是序数这一条件由 `nullIsOrd`{.Agda} 是零化命题，等式如前由 `sep`{.Agda} 是零化命题，`null×`{.Agda} 把二者合并。
<!--ja-->
**補題** (`nullIsPredOf`{.Agda}) 前者であることは零化命題である。`δ`{.Agda} が順序数であることは `nullIsOrd`{.Agda} により、等式は先と同様に `sep`{.Agda} により零化命題であり、`null×`{.Agda} が二つを合わせる。
<!--/-->

```agda
nullIsPredOf : (σ δ : S) → isNull ℓ (IsPredOfₚ σ δ)
nullIsPredOf σ δ = null× ℓ (IsOrdₚ δ) ((sucV δ ≡ σ) , trunc (sucV δ) σ) (nullIsOrd δ)
  (λ P d f → sep P d (sucV δ) σ f)
```

<!--en-->
**Lemma** (`isPropPredOf`{.Agda}) An ordinal has at most one predecessor. Two predecessors `δ`{.Agda} and `δ'`{.Agda} of `σ`{.Agda} satisfy `sucV δ ≡ σ ≡ sucV δ'`{.Agda}, so `ord-suc-inj`{.Agda} equates them. Since `IsPredOfₚ σ d`{.Agda} is a proposition for every `d`{.Agda}, `Σ≡Prop`{.Agda} lifts the equation of the first components to an equation of the pairs.
<!--zh-->
**引理** (`isPropPredOf`{.Agda}) 一个序数至多有一个前驱。`σ`{.Agda} 的两个前驱 `δ`{.Agda} 与 `δ'`{.Agda} 满足 `sucV δ ≡ σ ≡ sucV δ'`{.Agda}，所以 `ord-suc-inj`{.Agda} 使二者相等。由于对每个 `d`{.Agda}，`IsPredOfₚ σ d`{.Agda} 都是命题，`Σ≡Prop`{.Agda} 把第一分量的等式提升为序对的等式。
<!--ja-->
**補題** (`isPropPredOf`{.Agda}) 順序数の前者は高々一つである。`σ`{.Agda} の二つの前者 `δ`{.Agda} と `δ'`{.Agda} は `sucV δ ≡ σ ≡ sucV δ'`{.Agda} を満たすので、`ord-suc-inj`{.Agda} がそれらを等しくする。任意の `d`{.Agda} に対して `IsPredOfₚ σ d`{.Agda} は命題なので、`Σ≡Prop`{.Agda} が第一成分の等式を対の等式へ持ち上げる。
<!--/-->

```agda
isPropPredOf : (σ : S) → isProp (Σ[ δ ∶ S ] IsPredOf σ δ)
isPropPredOf σ (δ , (ordδ , e)) (δ' , (ordδ' , e')) =
  Σ≡Prop (λ d → IsPredOfₚ σ d .snd) (ord-suc-inj δ δ' ordδ (e ∙ sym e'))
```

<!--en-->
## The least ordinal is a successor

Fix a property `P`{.Agda} of sets whose values are null propositions. Call an ordinal `σ`{.Agda} least for `P`{.Agda} when no ordinal that belongs to `σ`{.Agda} satisfies `P`{.Agda}. Suppose that `σ`{.Agda} is least for `P`{.Agda} and that some member `δ`{.Agda} of `σ`{.Agda} has `P`{.Agda} at its successor `sucV δ`{.Agda}. Then `σ`{.Agda} is the successor of `δ`{.Agda}: the ordinal `sucV δ`{.Agda} cannot lie in `σ`{.Agda}, because `P`{.Agda} holds at it and `σ`{.Agda} is least, and for a member `δ`{.Agda} of an ordinal the successor lies in `σ`{.Agda} or equals it. The module below proves this and shows where the hypothesis comes from.
<!--zh-->
## 最小序数是后继序数

固定集合上的性质 `P`{.Agda}，其取值为零化命题。称序数 `σ`{.Agda} 对 `P`{.Agda} 是最小的，当属于 `σ`{.Agda} 的序数都不满足 `P`{.Agda}。假设 `σ`{.Agda} 对 `P`{.Agda} 最小，且 `σ`{.Agda} 的某个元素 `δ`{.Agda} 使 `P`{.Agda} 在其后继 `sucV δ`{.Agda} 处成立。则 `σ`{.Agda} 是 `δ`{.Agda} 的后继：序数 `sucV δ`{.Agda} 不能属于 `σ`{.Agda}，因为 `P`{.Agda} 在它处成立而 `σ`{.Agda} 最小；而对序数 `σ`{.Agda} 的元素 `δ`{.Agda}，后继属于 `σ`{.Agda} 或等于 `σ`{.Agda}。下面的模块证明这一点，并说明这个假设从何而来。
<!--ja-->
## 最小の順序数は後者順序数である

集合上の性質 `P`{.Agda} で、値が零化命題であるものを固定する。順序数 `σ`{.Agda} に属する順序数がどれも `P`{.Agda} を満たさないとき、`σ`{.Agda} は `P`{.Agda} について最小であるという。`σ`{.Agda} が `P`{.Agda} について最小であり、`σ`{.Agda} のある要素 `δ`{.Agda} について、その後者 `sucV δ`{.Agda} で `P`{.Agda} が成り立つとする。このとき `σ`{.Agda} は `δ`{.Agda} の後者である。順序数 `sucV δ`{.Agda} は、そこで `P`{.Agda} が成り立ち `σ`{.Agda} が最小なので `σ`{.Agda} に属せず、順序数 `σ`{.Agda} の要素 `δ`{.Agda} については後者が `σ`{.Agda} に属するか `σ`{.Agda} に等しいからである。次のモジュールはこれを証明し、この仮定がどこから来るかを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : S → Ω♯⁺ ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Carved`{.Agda}) For `σ`{.Agda}, the type `Carved σ`{.Agda} collects the pairs of an element `δ`{.Agda} of `σ`{.Agda} and a proof that `P`{.Agda} holds at `sucV δ`{.Agda}.
<!--zh-->
**定义** (`Carved`{.Agda}) 对 `σ`{.Agda}，类型 `Carved σ`{.Agda} 收集这样的对：`σ`{.Agda} 的一个元素 `δ`{.Agda}，连同 `P`{.Agda} 在 `sucV δ`{.Agda} 处成立的证明。
<!--ja-->
**定義** (`Carved`{.Agda}) `σ`{.Agda} に対し、型 `Carved σ`{.Agda} は、`σ`{.Agda} の要素 `δ`{.Agda} と、`P`{.Agda} が `sucV δ`{.Agda} で成り立つことの証明との対を集める。
<!--/-->

```agda
  Carved : S → Type (ℓ-suc ℓ)
  Carved σ = Σ[ δ ∶ S ] ((δ ∈ᵗ σ) × ⟨ P (sucV δ) ⟩♯)
```

<!--en-->
**Lemma** (`atCarve`{.Agda}) Let `σ`{.Agda} be an ordinal that is least for `P`{.Agda}. A member of `Carved σ`{.Agda} yields a predecessor of `σ`{.Agda}.
<!--zh-->
**引理** (`atCarve`{.Agda}) 设 `σ`{.Agda} 是对 `P`{.Agda} 最小的序数。`Carved σ`{.Agda} 的一个元素给出 `σ`{.Agda} 的一个前驱。
<!--ja-->
**補題** (`atCarve`{.Agda}) `σ`{.Agda} を `P`{.Agda} について最小の順序数とする。`Carved σ`{.Agda} の要素は `σ`{.Agda} の前者を与える。
<!--/-->

```agda
  private
    atCarve : (σ : S) → IsOrd σ → isLeastOrd P σ → Carved σ → Σ[ δ ∶ S ] IsPredOf σ δ
```

<!--en-->
**Proof** Let `δ`{.Agda} belong to `σ`{.Agda}, with `m : ⟨ P (sucV δ) ⟩♯`{.Agda}. The predecessor is `δ`{.Agda} itself. It is an ordinal because it belongs to the ordinal `σ`{.Agda}, by `mem-ord`{.Agda}, and it remains to show `sucV δ ≡ σ`{.Agda}.
<!--zh-->
**证明** 设 `δ`{.Agda} 属于 `σ`{.Agda}，且 `m : ⟨ P (sucV δ) ⟩♯`{.Agda}。前驱就取 `δ`{.Agda} 本身。它属于序数 `σ`{.Agda}，由 `mem-ord`{.Agda} 知它是序数，剩下要证 `sucV δ ≡ σ`{.Agda}。
<!--ja-->
**証明** `δ`{.Agda} が `σ`{.Agda} に属し、`m : ⟨ P (sucV δ) ⟩♯`{.Agda} であるとする。前者として `δ`{.Agda} 自身を取る。`δ`{.Agda} は順序数 `σ`{.Agda} に属するので、`mem-ord`{.Agda} により順序数である。残るのは `sucV δ ≡ σ`{.Agda} の証明である。
<!--/-->

```agda
    atCarve σ ordσ least (δ , (δ∈σ , m)) = δ , (ordδ , suc≡σ)
      where
      ordδ : IsOrd δ
      ordδ = mem-ord {A = σ} ordσ δ δ∈σ
```

<!--en-->
For two ordinals with `δ ∈ᵗ σ`{.Agda}, `suc∈or≡`{.Agda} says that `sucV δ`{.Agda} merely belongs to `σ`{.Agda} or equals it. The goal is a proposition by `trunc`{.Agda} and null by `sep`{.Agda}, so `rec♯`{.Agda} eliminates this disjunction. If `sucV δ`{.Agda} belonged to `σ`{.Agda}, it would be an ordinal in `σ`{.Agda}, by `suc-ord`{.Agda}, at which `P`{.Agda} holds by `m`{.Agda}. The leastness of `σ`{.Agda} refutes that, and `⊥₀-rec`{.Agda} concludes from the contradiction. In the other case the equation is the one sought.
<!--zh-->
对满足 `δ ∈ᵗ σ`{.Agda} 的两个序数，`suc∈or≡`{.Agda} 说 `sucV δ`{.Agda} 仅仅属于 `σ`{.Agda} 或等于它。目标由 `trunc`{.Agda} 是命题，由 `sep`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去这个析取。若 `sucV δ`{.Agda} 属于 `σ`{.Agda}，则由 `suc-ord`{.Agda} 它是 `σ`{.Agda} 中的序数，且由 `m`{.Agda}，`P`{.Agda} 在它处成立；`σ`{.Agda} 的最小性反驳了这一点，`⊥₀-rec`{.Agda} 由矛盾得出结论。在另一种情形，等式正是所求。
<!--ja-->
`δ ∈ᵗ σ`{.Agda} を満たす二つの順序数について、`suc∈or≡`{.Agda} は `sucV δ`{.Agda} が単に `σ`{.Agda} に属するか `σ`{.Agda} に等しいと述べる。目標は `trunc`{.Agda} により命題であり、`sep`{.Agda} により零化命題なので、`rec♯`{.Agda} がこの選言を除去する。`sucV δ`{.Agda} が `σ`{.Agda} に属するなら、`suc-ord`{.Agda} によりそれは `σ`{.Agda} の中の順序数であり、`m`{.Agda} により `P`{.Agda} がそこで成り立つ。`σ`{.Agda} の最小性がこれを反駁し、`⊥₀-rec`{.Agda} が矛盾から結論を出す。もう一方の場合、等式はまさに求めるものである。
<!--/-->

```agda
      suc≡σ : sucV δ ≡ σ
      suc≡σ = rec♯ ((sucV δ ≡ σ) , trunc (sucV δ) σ) (λ P d f → sep P d (sucV δ) σ f)
        (⊎-rec (λ s∈σ → ⊥₀-rec (least (sucV δ) (suc-ord ordδ) m s∈σ)) (λ e → e))
        (suc∈or≡ δ σ ordδ ordσ δ∈σ)
```

<!--en-->
**Theorem** (`predOf`{.Agda}) Let `σ`{.Agda} be an ordinal that is least for `P`{.Agda}. If a member of `Carved σ`{.Agda} merely exists, then `σ`{.Agda} has a predecessor, and it is given as data.
<!--zh-->
**定理** (`predOf`{.Agda}) 设 `σ`{.Agda} 是对 `P`{.Agda} 最小的序数。若 `Carved σ`{.Agda} 的元素仅仅存在，则 `σ`{.Agda} 有前驱，并且该前驱作为数据给出。
<!--ja-->
**定理** (`predOf`{.Agda}) `σ`{.Agda} を `P`{.Agda} について最小の順序数とする。`Carved σ`{.Agda} の要素が単に存在するならば、`σ`{.Agda} は前者をもち、それはデータとして与えられる。
<!--/-->

```agda
  predOf : (σ : S) → IsOrd σ → isLeastOrd P σ → ∥ Carved σ ∥♯[ ℓ ] → Σ[ δ ∶ S ] IsPredOf σ δ
```

<!--en-->
**Proof** The hypothesis is a sheaf existential, so a predecessor cannot be opened out of it directly. We first apply `atCarve`{.Agda} under `map♯`{.Agda}, which turns the sheaf existential of a member of `Carved σ`{.Agda} into a sheaf existential of a predecessor. The hierarchy is a sheaf by `isSheafV♯`{.Agda}, the family `IsPredOfₚ σ`{.Agda} has null values by `nullIsPredOf`{.Agda}, and any two predecessors are equal by `isPropPredOf`{.Agda}, through the first projection. These are the hypotheses of `extract`{.Agda}, which returns a predecessor together with its property.
<!--zh-->
**证明** 假设是一个层化存在量化，所以不能从中直接打开前驱。我们先在 `map♯`{.Agda} 之下应用 `atCarve`{.Agda}，把关于 `Carved σ`{.Agda} 的元素的层化存在量化变成关于前驱的层化存在量化。[层级]{.term-ref #hierarchy}由 `isSheafV♯`{.Agda} 是[层]{.term-ref #sheaf}，族 `IsPredOfₚ σ`{.Agda} 的取值由 `nullIsPredOf`{.Agda} 是零化命题，任意两个前驱经第一投影由 `isPropPredOf`{.Agda} 相等。这些正是 `extract`{.Agda} 的假设，它返回前驱及其性质。
<!--ja-->
**証明** 仮定は層化存在量化なので、そこから前者を直接開くことはできない。まず `map♯`{.Agda} のもとで `atCarve`{.Agda} を適用し、`Carved σ`{.Agda} の要素についての層化存在量化を、前者についての層化存在量化に変える。階層は `isSheafV♯`{.Agda} により層であり、族 `IsPredOfₚ σ`{.Agda} の値は `nullIsPredOf`{.Agda} により零化命題であり、任意の二つの前者は第一射影を通して `isPropPredOf`{.Agda} により等しい。これらは `extract`{.Agda} の仮定であり、`extract`{.Agda} が前者とその性質を返す。
<!--/-->

```agda
  predOf σ ordσ least t = extract isSheafV♯ (IsPredOfₚ σ) (nullIsPredOf σ)
    (λ δ δ' p p' → cong (λ u → u .fst) (isPropPredOf σ (δ , p) (δ' , p')))
    (map♯ (atCarve σ ordσ least) t)
```

<!--en-->
**Lemma** (`carveAt`{.Agda}) Where does a member of `Carved σ`{.Agda} come from? Let `z`{.Agda} belong to `Lset σ`{.Agda}. Suppose that `P`{.Agda} holds at `sucV δ`{.Agda} for every `δ`{.Agda} such that `z`{.Agda} belongs to `Lset (sucV δ)`{.Agda}. Then `Carved σ`{.Agda} is merely inhabited.
<!--zh-->
**引理** (`carveAt`{.Agda}) `Carved σ`{.Agda} 的元素从何而来？设 `z`{.Agda} 属于 `Lset σ`{.Agda}。假设对每个使 `z`{.Agda} 属于 `Lset (sucV δ)`{.Agda} 的 `δ`{.Agda}，`P`{.Agda} 都在 `sucV δ`{.Agda} 处成立。则 `Carved σ`{.Agda} 仅仅有居民。
<!--ja-->
**補題** (`carveAt`{.Agda}) `Carved σ`{.Agda} の要素はどこから来るのか。`z`{.Agda} が `Lset σ`{.Agda} に属するとする。`z`{.Agda} が `Lset (sucV δ)`{.Agda} に属するような任意の `δ`{.Agda} について、`P`{.Agda} が `sucV δ`{.Agda} で成り立つと仮定する。このとき `Carved σ`{.Agda} は単に住人をもつ。
<!--/-->

```agda
  carveAt : (σ z : S) → z ∈ᵗ Lset σ
          → ((δ : S) → z ∈ᵗ Lset (sucV δ) → ⟨ P (sucV δ) ⟩♯)
          → ∥ Carved σ ∥♯[ ℓ ]
```

<!--en-->
**Proof** By `Lset-out`{.Agda}, the membership of `z`{.Agda} in `Lset σ`{.Agda} yields, merely, an element `δ`{.Agda} of `σ`{.Agda} such that `z`{.Agda} belongs to the definable power set of `Lset δ`{.Agda}. By `Lset-suc`{.Agda} that power set is `Lset (sucV δ)`{.Agda}, so the hypothesis gives `P`{.Agda} at `sucV δ`{.Agda}. Under `map♯`{.Agda}, the triple of `δ`{.Agda}, its membership in `σ`{.Agda} and this proof is a member of `Carved σ`{.Agda}.
<!--zh-->
**证明** 由 `Lset-out`{.Agda}，`z`{.Agda} 属于 `Lset σ`{.Agda} 这一事实仅仅给出 `σ`{.Agda} 的一个元素 `δ`{.Agda}，使 `z`{.Agda} 属于 `Lset δ`{.Agda} 的可定义幂集。由 `Lset-suc`{.Agda}，该幂集就是 `Lset (sucV δ)`{.Agda}，所以假设给出 `P`{.Agda} 在 `sucV δ`{.Agda} 处成立。在 `map♯`{.Agda} 之下，`δ`{.Agda}、它属于 `σ`{.Agda} 的证明与这个证明所构成的三元组就是 `Carved σ`{.Agda} 的一个元素。
<!--ja-->
**証明** `Lset-out`{.Agda} により、`z`{.Agda} が `Lset σ`{.Agda} に属することから、単に、`σ`{.Agda} の要素 `δ`{.Agda} で、`z`{.Agda} が `Lset δ`{.Agda} の定義可能冪集合に属するようなものが得られる。`Lset-suc`{.Agda} によりその冪集合は `Lset (sucV δ)`{.Agda} であるから、仮定が `P`{.Agda} の `sucV δ`{.Agda} での成立を与える。`map♯`{.Agda} のもとで、`δ`{.Agda}、それが `σ`{.Agda} に属することの証明、およびこの証明の三つ組は `Carved σ`{.Agda} の要素である。
<!--/-->

```agda
  carveAt σ z z∈Lσ k = map♯
    (λ t → t .fst , (t .snd .fst , k (t .fst) (subst (z ∈ᵗ_) (sym (Lset-suc (t .fst))) (t .snd .snd))))
    (Lset-out σ z z∈Lσ)
```

</div>
</details>

<!--en-->
## A common stage for a set and its members

The stage index of a constructible set `a`{.Agda} is an ordinal whose stage contains `a`{.Agda}. Constructions about `a`{.Agda} also involve its members and their members, and stages are transitive, so these lie in the same stage. A bounding ordinal above the stage index then places the set, its members and their members in one stage, however many candidates are drawn from them. Throughout, `p`{.Agda} is the proof that `a`{.Agda} is constructible, which `stage`{.Agda} needs as input.
<!--zh-->
## 集合及其元素的共同[层]{.term-ref #stage}

可构造集合 `a`{.Agda} 的层索引是一个序数，其[层]{.term-ref #stage}含有 `a`{.Agda}。关于 `a`{.Agda} 的构造也涉及它的元素以及元素的元素，而各[层]{.term-ref #stage}是传递的，所以它们落在同一个[层]{.term-ref #stage}中。于是层索引之上的一个上界序数，把该集合、它的元素与元素的元素放进同一个[层]{.term-ref #stage}，不论从中取出多少候选者。下文中 `p`{.Agda} 是 `a`{.Agda} 可构造的证明，这是 `stage`{.Agda} 所需的输入。
<!--ja-->
## 集合とその要素の共通の段階

構成可能集合 `a`{.Agda} の段階の添字は、その段階が `a`{.Agda} を含む順序数である。`a`{.Agda} についての構成は、その要素や要素の要素にも関わるが、段階は推移的なので、それらは同じ段階にある。段階の添字より上の上界順序数は、そこから候補をいくつ取り出しても、集合、その要素、要素の要素を一つの段階に収める。以下で `p`{.Agda} は `a`{.Agda} が構成可能であることの証明であり、`stage`{.Agda} が入力として要求するものである。
<!--/-->

<!--en-->
**Lemma** (`stage-below`{.Agda}) Every member `x`{.Agda} of `a`{.Agda} belongs to the stage at the stage index of `a`{.Agda}. The set `a`{.Agda} itself belongs to that stage by `stage-mem`{.Agda}, and stages are transitive by `Lset-trans`{.Agda}.
<!--zh-->
**引理** (`stage-below`{.Agda}) `a`{.Agda} 的每个元素 `x`{.Agda} 都属于 `a`{.Agda} 的层索引处的[层]{.term-ref #stage}。集合 `a`{.Agda} 本身由 `stage-mem`{.Agda} 属于该[层]{.term-ref #stage}，而各[层]{.term-ref #stage}由 `Lset-trans`{.Agda} 是传递的。
<!--ja-->
**補題** (`stage-below`{.Agda}) `a`{.Agda} の各要素 `x`{.Agda} は、`a`{.Agda} の段階の添字における段階に属する。集合 `a`{.Agda} 自身は `stage-mem`{.Agda} によりその段階に属し、段階は `Lset-trans`{.Agda} により推移的である。
<!--/-->

```agda
stage-below : (a : S) (p : ⟨ isL a ⟩) (x : S) → x ∈ᵗ a → x ∈ᵗ Lset (stage a p)
stage-below a p x x∈a = Lset-trans (stage a p) x∈a (stage-mem a p)
```

<!--en-->
**Lemma** (`stage-below₂`{.Agda}) A member `y`{.Agda} of a member `x`{.Agda} of `a`{.Agda} also belongs to that stage. By `stage-below`{.Agda}, `x`{.Agda} belongs to it, and transitivity moves `y`{.Agda} into it.
<!--zh-->
**引理** (`stage-below₂`{.Agda}) `a`{.Agda} 的元素 `x`{.Agda} 的元素 `y`{.Agda} 也属于该[层]{.term-ref #stage}。由 `stage-below`{.Agda}，`x`{.Agda} 属于该[层]{.term-ref #stage}，再由传递性，`y`{.Agda} 也进入该[层]{.term-ref #stage}。
<!--ja-->
**補題** (`stage-below₂`{.Agda}) `a`{.Agda} の要素 `x`{.Agda} の要素 `y`{.Agda} も、その段階に属する。`stage-below`{.Agda} により `x`{.Agda} がその段階に属し、推移性が `y`{.Agda} をそこへ移す。
<!--/-->

```agda
stage-below₂ : (a : S) (p : ⟨ isL a ⟩) (x y : S) → y ∈ᵗ x → x ∈ᵗ a → y ∈ᵗ Lset (stage a p)
stage-below₂ a p x y y∈x x∈a = Lset-trans (stage a p) y∈x (stage-below a p x x∈a)
```

<!--en-->
**Construction** (`stageBound`{.Agda}) The stage index of `a`{.Agda} is an ordinal by `stage-ord`{.Agda}, and so is `ω`{.Agda} by `ω-ord`{.Agda}. Applying `bound2`{.Agda} to the two gives an ordinal `β`{.Agda} that has both as members. This `β`{.Agda} is the bounding ordinal: it lies above `ω`{.Agda} and above the stage index of `a`{.Agda}.
<!--zh-->
**构造** (`stageBound`{.Agda}) `a`{.Agda} 的层索引由 `stage-ord`{.Agda} 是序数，`ω`{.Agda} 由 `ω-ord`{.Agda} 是序数。对二者应用 `bound2`{.Agda}，得到一个以二者为元素的序数 `β`{.Agda}。这个 `β`{.Agda} 就是上界序数：它既在 `ω`{.Agda} 之上，也在 `a`{.Agda} 的层索引之上。
<!--ja-->
**構成** (`stageBound`{.Agda}) `a`{.Agda} の段階の添字は `stage-ord`{.Agda} により順序数であり、`ω`{.Agda} も `ω-ord`{.Agda} により順序数である。この二つに `bound2`{.Agda} を適用すると、両方を要素にもつ順序数 `β`{.Agda} が得られる。この `β`{.Agda} が上界順序数であり、`ω`{.Agda} の上にも `a`{.Agda} の段階の添字の上にもある。
<!--/-->

```agda
stageBound : (a : S) (p : ⟨ isL a ⟩) → Σ[ β ∶ S ] (IsOrd β × (ω ∈ᵗ β) × (stage a p ∈ᵗ β))
stageBound a p = bound2 ω (stage a p) ω-ord (stage-ord a p)
```

<!--en-->
**Lemma** (`bound-below₂`{.Agda}) A member `y`{.Agda} of a member `x`{.Agda} of `a`{.Agda} belongs to the stage at the bounding ordinal. It belongs to the stage at the stage index by `stage-below₂`{.Agda}, and stages grow along membership: since the stage index belongs to the bounding ordinal, `Lset-mono`{.Agda} carries the member into the larger stage.
<!--zh-->
**引理** (`bound-below₂`{.Agda}) `a`{.Agda} 的元素 `x`{.Agda} 的元素 `y`{.Agda} 属于上界序数处的[层]{.term-ref #stage}。由 `stage-below₂`{.Agda}，它属于层索引处的[层]{.term-ref #stage}；而各[层]{.term-ref #stage}沿成员关系递增：层索引属于上界序数，所以 `Lset-mono`{.Agda} 把该元素带入更大的[层]{.term-ref #stage}。
<!--ja-->
**補題** (`bound-below₂`{.Agda}) `a`{.Agda} の要素 `x`{.Agda} の要素 `y`{.Agda} は、上界順序数における段階に属する。`stage-below₂`{.Agda} により `y`{.Agda} は段階の添字における段階に属し、段階は所属に沿って増大する。段階の添字が上界順序数に属するので、`Lset-mono`{.Agda} がその要素をより大きな段階へ運ぶ。
<!--/-->

```agda
bound-below₂ : (a : S) (p : ⟨ isL a ⟩) (x y : S) → y ∈ᵗ x → x ∈ᵗ a
             → y ∈ᵗ Lset (stageBound a p .fst)
bound-below₂ a p x y y∈x x∈a =
  Lset-mono (stageBound a p .snd .snd .snd) (stage-below₂ a p x y y∈x x∈a)
```

<!--en-->
## Recap

An ordinal has at most one predecessor (`isPropPredOf`{.Agda}), because the successor is injective on ordinals (`ord-suc-inj`{.Agda}), and being a predecessor is a null proposition (`nullIsPredOf`{.Agda}). Hence, for an ordinal that is least for a property, a member of `Carved σ`{.Agda} that only merely exists already determines the predecessor as data (`predOf`{.Agda}), and a set in `Lset σ`{.Agda} supplies such a member whenever the property at `sucV δ`{.Agda} follows from membership of the set in `Lset (sucV δ)`{.Agda} (`carveAt`{.Agda}). The stage index of a constructible set, a bounding ordinal above it and above `ω`{.Agda} (`stageBound`{.Agda}), and the common stage of a set and of its members and their members (`bound-below₂`{.Agda}) complete the picture. Thus the stage at which a set is born is a definite object, and a family of candidates drawn from the set and its members lies in one common stage.
<!--zh-->
## 小结

一个序数至多有一个前驱 (`isPropPredOf`{.Agda})，因为后继在序数上是单射 (`ord-suc-inj`{.Agda})；而前驱性是零化命题 (`nullIsPredOf`{.Agda})。因此，对某性质下最小的序数，一个仅仅存在的 `Carved σ`{.Agda} 的元素已经把前驱作为数据确定下来 (`predOf`{.Agda})；而 `Lset σ`{.Agda} 中的集合，只要该性质在 `sucV δ`{.Agda} 处可由它属于 `Lset (sucV δ)`{.Agda} 推出，就提供这样的元素 (`carveAt`{.Agda})。可构造集合的层索引、其上且在 `ω`{.Agda} 之上的上界序数 (`stageBound`{.Agda})，以及集合与其元素、元素的元素的共同[层]{.term-ref #stage} (`bound-below₂`{.Agda})，补全了整幅图景。于是集合的[诞生层]{.term-ref #birth-stage}是确定的对象，而取自该集合及其元素的一整族候选者落在同一个[层]{.term-ref #stage}中。
<!--ja-->
## まとめ

順序数の前者は高々一つである (`isPropPredOf`{.Agda})。後者が順序数上で単射であり (`ord-suc-inj`{.Agda})、前者であることが零化命題だからである (`nullIsPredOf`{.Agda})。したがって、ある性質について最小の順序数に対しては、単に存在するだけの `Carved σ`{.Agda} の要素が前者をデータとして確定する (`predOf`{.Agda})。`Lset σ`{.Agda} の中の集合は、`sucV δ`{.Agda} での性質が `Lset (sucV δ)`{.Agda} への所属から従うならば、そのような要素を与える (`carveAt`{.Agda})。構成可能集合の段階の添字、その上かつ `ω`{.Agda} の上にある上界順序数 (`stageBound`{.Agda})、そして集合とその要素、要素の要素の共通の段階 (`bound-below₂`{.Agda}) が全体像を完成させる。こうして集合が誕生する段階は確定した対象となり、その集合とその要素から取った候補の族は一つの共通の段階に収まる。
<!--/-->
