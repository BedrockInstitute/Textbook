```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinal closure and finite ordinals
<!--zh-->
# 序数的封闭性与有限序数
<!--ja-->
# 順序数の閉性と有限順序数
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter shows that the empty set, successors and unions of small families of ordinals are ordinals (`∅-ord`{.Agda}, `suc-ord`{.Agda}, `setUnion-ord`{.Agda}), and that every small family of ordinals lies below a single ordinal, `boundingOrd`{.Agda}. It also shows that the [numerals]{.term-ref #numeral} and `ω`{.Agda} are ordinals, and reads the order of the natural numbers back from membership between [numerals]{.term-ref #numeral}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章证明空集、序数的后继以及小序数族的并都是序数 (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda})，并证明每个小的序数族都落在同一个序数之下，即 `boundingOrd`{.Agda}。本章还证明[数码]{.term-ref #numeral}与 `ω`{.Agda} 都是序数，并从[数码]{.term-ref #numeral}之间的成员关系读回自然数的序。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、空集合、順序数の後者、および小さい順序数の族の和集合が順序数であること (`∅-ord`{.Agda}、`suc-ord`{.Agda}、`setUnion-ord`{.Agda}) と、小さい順序数の族がすべて一つの順序数の下にあること `boundingOrd`{.Agda} を示す。[数項]{.term-ref #numeral}と `ω`{.Agda} が順序数であることも示し、[数項]{.term-ref #numeral}の間の帰属関係から自然数の順序を読み戻す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Ordinal {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; ∈-irrefl )
open import V.Constructions {ℓ} Ω♯r
  using ( ∅; ∅-empty; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ←; sucV; ∈sucV→; ∈sucV-inl; self∈sucV
        ; #_; ω; ω→; #-in-ω )
open import V.Coding {ℓ} Ω♯r using ( #mono )
open import L.Constructible {ℓ} Ω♯r
  using ( isTransV; nullIsTransV; ∅-trans; setUnion-trans
        ; IsOrd; isPropIsOrd; nullIsOrd; isTransVₚ )
```

<!--en-->
## Zero and successors

An ordinal is a transitive set whose members are transitive, that is, a witness of `IsOrd`{.Agda}. The first question is which operations on sets keep this property, and the answer starts with zero and the successor. Opening the structure `𝒮ᵥ`{.Agda} brings the carrier `S`{.Agda} and the relation `_∈ˢ_`{.Agda} into scope, and `TruthView`{.Agda} adds the Type-valued membership `_∈ᵗ_`{.Agda}.
<!--zh-->
## 零与后继

序数是其成员也都传递的传递集，也就是 `IsOrd`{.Agda} 的见证。首先要问，对集合的哪些运算保持这一性质，答案从零和后继开始。打开结构 `𝒮ᵥ`{.Agda}，载体 `S`{.Agda} 与关系 `_∈ˢ_`{.Agda} 进入作用域，`TruthView`{.Agda} 则补充 Type 值的成员关系 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 零と後者

順序数とは、推移的集合であってその成員も推移的であるもの、すなわち `IsOrd`{.Agda} の証拠である。最初の問いは、集合のどの操作がこの性質を保つかであり、答えは零と後者から始まる。構造 `𝒮ᵥ`{.Agda} を開くと台 `S`{.Agda} と関係 `_∈ˢ_`{.Agda} がスコープに入り、`TruthView`{.Agda} が Type 値の帰属関係 `_∈ᵗ_`{.Agda} を加える。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Indices of [numerals]{.term-ref #numeral} are compared in the order of the natural numbers. We use the strict order `_<_`{.Agda}, the step `≤-suc`{.Agda}, and the trichotomy `_≟_`{.Agda} with its three outcomes `lt`{.Agda}, `eq`{.Agda} and `gt`{.Agda}, in the last section.
<!--zh-->
[数码]{.term-ref #numeral}的序号按自然数的序比较。我们在最后一节中使用严格序 `_<_`{.Agda}、一步 `≤-suc`{.Agda}，以及带有三种结果 `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} 的三歧比较 `_≟_`{.Agda}。
<!--ja-->
[数項]{.term-ref #numeral}の添字は自然数の順序で比べる。最後の節で、狭義の順序 `_<_`{.Agda}、一歩 `≤-suc`{.Agda}、そして三つの結果 `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} をもつ三分律 `_≟_`{.Agda} を使う。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using ( _<_; ≤-suc; _≟_; lt; eq; gt; Trichotomy )
```

<!--en-->
**Lemma** (`∅-ord`{.Agda}) The empty set is an ordinal. It is transitive by `∅-trans`{.Agda}, and it has no member whose transitivity would need a proof, by `∅-empty`{.Agda}.
<!--zh-->
**引理** (`∅-ord`{.Agda}) 空集是序数。它由 `∅-trans`{.Agda} 是传递的，又由 `∅-empty`{.Agda} 它没有需要证明传递性的成员。
<!--ja-->
**補題** (`∅-ord`{.Agda}) 空集合は順序数である。`∅-trans`{.Agda} により推移的であり、`∅-empty`{.Agda} により、推移性の証明を要する成員をもたない。
<!--/-->

```agda
∅-ord : IsOrd ∅
∅-ord = ∅-trans , (λ x x∈∅ → ⊥₀-rec (∅-empty x x∈∅))
```

<!--en-->
**Lemma** (`suc-ord`{.Agda}) The successor of an ordinal is an ordinal. Let `A`{.Agda} be an ordinal, given by its transitivity `Atr`{.Agda} and the transitivity `Amem`{.Agda} of its members. We prove the two components for `sucV A`{.Agda}, starting with transitivity.
<!--zh-->
**引理** (`suc-ord`{.Agda}) 序数的后继是序数。设 `A`{.Agda} 是序数，由它的传递性 `Atr`{.Agda} 与其成员的传递性 `Amem`{.Agda} 给出。我们对 `sucV A`{.Agda} 证明这两个分量，先证传递性。
<!--ja-->
**補題** (`suc-ord`{.Agda}) 順序数の後者は順序数である。`A`{.Agda} を、その推移性 `Atr`{.Agda} と成員の推移性 `Amem`{.Agda} で与えられる順序数とする。`sucV A`{.Agda} について二つの成分を示し、まず推移性から始める。
<!--/-->

```agda
suc-ord : ∀ {A} → IsOrd A → IsOrd (sucV A)
suc-ord {A} (Atr , Amem) = trans-sucV , mem-sucV
  where
  trans-sucV : isTransV (sucV A)
```

<!--en-->
Let `y`{.Agda} belong to `x`{.Agda}, and `x`{.Agda} to `sucV A`{.Agda}. By `∈sucV→`{.Agda}, `x`{.Agda} belongs to `A`{.Agda} or equals `A`{.Agda}, as a sheaf existential. The goal that `y`{.Agda} belongs to `sucV A`{.Agda} is null, so `rec♯`{.Agda} eliminates it. If `x`{.Agda} belongs to `A`{.Agda}, then `Atr`{.Agda} puts `y`{.Agda} in `A`{.Agda}. If `x`{.Agda} equals `A`{.Agda}, then `y`{.Agda} is in `A`{.Agda} by transport. In both cases `∈sucV-inl`{.Agda} moves `y`{.Agda} into the successor.
<!--zh-->
设 `y`{.Agda} 属于 `x`{.Agda}，`x`{.Agda} 属于 `sucV A`{.Agda}。由 `∈sucV→`{.Agda}，`x`{.Agda} 属于 `A`{.Agda} 或等于 `A`{.Agda}，这是层化存在量化。目标「`y`{.Agda} 属于 `sucV A`{.Agda}」是零化命题，所以 `rec♯`{.Agda} 可以消去它。若 `x`{.Agda} 属于 `A`{.Agda}，则 `Atr`{.Agda} 把 `y`{.Agda} 放进 `A`{.Agda}。若 `x`{.Agda} 等于 `A`{.Agda}，则经传输 `y`{.Agda} 在 `A`{.Agda} 中。两种情形下，`∈sucV-inl`{.Agda} 都把 `y`{.Agda} 移入后继。
<!--ja-->
`y`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} が `sucV A`{.Agda} に属するとする。`∈sucV→`{.Agda} により、`x`{.Agda} は `A`{.Agda} に属するか `A`{.Agda} に等しく、これは層化存在量化である。目標「`y`{.Agda} が `sucV A`{.Agda} に属する」は零化命題なので、`rec♯`{.Agda} で除去できる。`x`{.Agda} が `A`{.Agda} に属するなら、`Atr`{.Agda} が `y`{.Agda} を `A`{.Agda} に入れる。`x`{.Agda} が `A`{.Agda} に等しいなら、輸送によって `y`{.Agda} は `A`{.Agda} にある。どちらの場合も `∈sucV-inl`{.Agda} が `y`{.Agda} を後者へ移す。
<!--/-->

```agda
  trans-sucV {x} {y} y∈x x∈suc = rec♯ ((y ∈ˢ sucV A) .fst) ((y ∈ˢ sucV A) .snd)
    (⊎-rec (λ x∈A → ∈sucV-inl (Atr y∈x x∈A))
           (λ x≡A → ∈sucV-inl (subst (y ∈ᵗ_) x≡A y∈x)))
    (∈sucV→ x∈suc)
```

<!--en-->
For the members, let `x`{.Agda} belong to `sucV A`{.Agda}. It belongs to `A`{.Agda}, and is transitive by `Amem`{.Agda}, or it equals `A`{.Agda}, and is transitive by `Atr`{.Agda}. The goal `isTransV x`{.Agda} is null by `nullIsTransV`{.Agda}.
<!--zh-->
关于成员，设 `x`{.Agda} 属于 `sucV A`{.Agda}。它或者属于 `A`{.Agda}，由 `Amem`{.Agda} 是传递的；或者等于 `A`{.Agda}，由 `Atr`{.Agda} 是传递的。目标 `isTransV x`{.Agda} 由 `nullIsTransV`{.Agda} 是零化命题。
<!--ja-->
成員については、`x`{.Agda} が `sucV A`{.Agda} に属するとする。`x`{.Agda} は `A`{.Agda} に属して `Amem`{.Agda} により推移的であるか、`A`{.Agda} に等しく `Atr`{.Agda} により推移的であるかのどちらかである。目標 `isTransV x`{.Agda} は `nullIsTransV`{.Agda} により零化命題である。
<!--/-->

```agda
  mem-sucV : (x : S) → x ∈ᵗ sucV A → isTransV x
  mem-sucV x x∈suc = rec♯ (isTransVₚ x) (nullIsTransV x)
    (⊎-rec (λ x∈A → Amem x x∈A)
           (λ x≡A → subst isTransV (sym x≡A) Atr))
    (∈sucV→ x∈suc)
```

<!--en-->
## Unions and bounds

The union of a family of ordinals is again an ordinal, and adding the successor to each ordinal of the family gives an ordinal that lies above all of them. A family here is indexed by a type of level `ℓ`{.Agda}, so that its union is a set of the hierarchy.

**Lemma** (`setUnion-ord`{.Agda}) The union `⋃ᶠ X f`{.Agda} of a family of ordinals is an ordinal. Its transitivity is `setUnion-trans`{.Agda}, applied to the first components of the ordinals.
<!--zh-->
## 并与上界

序数族的并仍是序数，而给族中每个序数添上后继，便得到一个位于它们全体之上的序数。这里的族以等级 `ℓ`{.Agda} 的类型为索引，使它的并是累积层级的集合。

**引理** (`setUnion-ord`{.Agda}) 序数族的并 `⋃ᶠ X f`{.Agda} 是序数。它的传递性是 `setUnion-trans`{.Agda}，作用于各序数的第一分量。
<!--ja-->
## 和集合と上界

順序数の族の和集合はまた順序数であり、族の各順序数にその後者を加えると、それらすべての上にある順序数が得られる。ここでの族はレベル `ℓ`{.Agda} の型で添字づけられ、その和集合は階層の集合である。

**補題** (`setUnion-ord`{.Agda}) 順序数の族の和集合 `⋃ᶠ X f`{.Agda} は順序数である。その推移性は、各順序数の第一成分に `setUnion-trans`{.Agda} を適用したものである。
<!--/-->

```agda
setUnion-ord : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
             → IsOrd (⋃ᶠ X f)
setUnion-ord X f hf = setUnion-trans X f (λ x → hf x .fst) , memTr
  where
```

<!--en-->
For the members, let `z`{.Agda} belong to the union. By `⋃ᶠ→`{.Agda} it merely belongs to some `f x`{.Agda}, and the goal `isTransV z`{.Agda} is null, so `rec♯`{.Agda} eliminates the sheaf existential. A member of the ordinal `f x`{.Agda} is transitive by its second component.
<!--zh-->
关于成员，设 `z`{.Agda} 属于并集。由 `⋃ᶠ→`{.Agda}，它仅仅属于某个 `f x`{.Agda}，而目标 `isTransV z`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化。序数 `f x`{.Agda} 的成员由它的第二分量是传递的。
<!--ja-->
成員については、`z`{.Agda} が和集合に属するとする。`⋃ᶠ→`{.Agda} により、`z`{.Agda} は単にある `f x`{.Agda} に属し、目標 `isTransV z`{.Agda} は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去する。順序数 `f x`{.Agda} の成員は、その第二成分により推移的である。
<!--/-->

```agda
  memTr : (z : S) → z ∈ᵗ ⋃ᶠ X f → isTransV z
  memTr z z∈⋃ = rec♯ (isTransVₚ z) (nullIsTransV z)
    (λ t → hf (t .fst) .snd z (t .snd)) (⋃ᶠ→ z∈⋃)
```

<!--en-->
**Theorem** (`boundingOrd`{.Agda}) Every small family of ordinals lies below a single ordinal: there is an ordinal `β`{.Agda} with `f x`{.Agda} in `β`{.Agda} for every index `x`{.Agda}. The ordinal is the union of the successors of the members of the family.
<!--zh-->
**定理** (`boundingOrd`{.Agda}) 每个小的序数族都落在同一个序数之下：存在序数 `β`{.Agda}，使对每个索引 `x`{.Agda} 都有 `f x`{.Agda} 属于 `β`{.Agda}。这个序数是该族各成员的后继之并。
<!--ja-->
**定理** (`boundingOrd`{.Agda}) 小さな順序数の族はすべて一つの順序数の下にある。すなわち、各添字 `x`{.Agda} について `f x`{.Agda} が `β`{.Agda} に属するような順序数 `β`{.Agda} が存在する。この順序数は、族の各成員の後者の和集合である。
<!--/-->

```agda
boundingOrd : (X : Type ℓ) (f : X → S) → ((x : X) → IsOrd (f x))
            → Σ[ β ∶ S ] (IsOrd β × ((x : X) → f x ∈ᵗ β))
boundingOrd X f hf = β , (ordβ , memβ)
  where
```

<!--en-->
The family `g`{.Agda} replaces each ordinal `f x`{.Agda} by its successor.
<!--zh-->
族 `g`{.Agda} 把每个序数 `f x`{.Agda} 换成它的后继。
<!--ja-->
族 `g`{.Agda} は各順序数 `f x`{.Agda} をその後者に置き換える。
<!--/-->

```agda
  g : X → S
  g x = sucV (f x)
```

<!--en-->
The bound `β`{.Agda} is the union of this family.
<!--zh-->
上界 `β`{.Agda} 是这个族的并。
<!--ja-->
上界 `β`{.Agda} はこの族の和集合である。
<!--/-->

```agda
  β : S
  β = ⋃ᶠ X g
```

<!--en-->
It is an ordinal by `setUnion-ord`{.Agda}, because the successor of an ordinal is one by `suc-ord`{.Agda}.
<!--zh-->
它由 `setUnion-ord`{.Agda} 是序数，因为序数的后继由 `suc-ord`{.Agda} 是序数。
<!--ja-->
それは `setUnion-ord`{.Agda} により順序数である。順序数の後者は `suc-ord`{.Agda} により順序数だからである。
<!--/-->

```agda
  ordβ : IsOrd β
  ordβ = setUnion-ord X g (λ x → suc-ord (hf x))
```

<!--en-->
Each `f x`{.Agda} belongs to its own successor by `self∈sucV`{.Agda}, and hence to the union by `⋃ᶠ←`{.Agda}.
<!--zh-->
每个 `f x`{.Agda} 由 `self∈sucV`{.Agda} 属于它自己的后继，因而由 `⋃ᶠ←`{.Agda} 属于并集。
<!--ja-->
各 `f x`{.Agda} は `self∈sucV`{.Agda} により自身の後者に属し、したがって `⋃ᶠ←`{.Agda} により和集合に属する。
<!--/-->

```agda
  memβ : (x : X) → f x ∈ᵗ β
  memβ x = ⋃ᶠ← ∣ x , self∈sucV (f x) ∣♯
```

<!--en-->
**Lemma** (`bound2`{.Agda}) Two ordinals have a common ordinal bound. We apply `boundingOrd`{.Agda} to the family indexed by the lift of `Bool`{.Agda} to level `ℓ`{.Agda}, with value `σ₁`{.Agda} at `true`{.Agda} and `σ₂`{.Agda} at `false`{.Agda}.
<!--zh-->
**引理** (`bound2`{.Agda}) 两个序数有共同的序数上界。我们把 `boundingOrd`{.Agda} 作用于以 `Bool`{.Agda} 提升到等级 `ℓ`{.Agda} 所得类型为索引的族，它在 `true`{.Agda} 处取值 `σ₁`{.Agda}，在 `false`{.Agda} 处取值 `σ₂`{.Agda}。
<!--ja-->
**補題** (`bound2`{.Agda}) 二つの順序数は共通の順序数の上界をもつ。`Bool`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた型で添字づけられ、`true`{.Agda} で `σ₁`{.Agda}、`false`{.Agda} で `σ₂`{.Agda} をとる族に `boundingOrd`{.Agda} を適用する。
<!--/-->

```agda
bound2 : (σ₁ σ₂ : S) → IsOrd σ₁ → IsOrd σ₂
       → Σ[ β ∶ S ] (IsOrd β × (σ₁ ∈ᵗ β) × (σ₂ ∈ᵗ β))
bound2 σ₁ σ₂ o₁ o₂ =
  r .fst , (r .snd .fst , r .snd .snd (lift true) , r .snd .snd (lift false))
  where
```

<!--en-->
The family `f`{.Agda} takes the two ordinals as its values.
<!--zh-->
族 `f`{.Agda} 以这两个序数为取值。
<!--ja-->
族 `f`{.Agda} は二つの順序数を値としてとる。
<!--/-->

```agda
  f : Lift {ℓ-zero} {ℓ} Bool → S
  f (lift true)  = σ₁
  f (lift false) = σ₂
```

<!--en-->
Its values are ordinals, by the hypotheses `o₁`{.Agda} and `o₂`{.Agda}.
<!--zh-->
它的取值是序数，这由假设 `o₁`{.Agda} 与 `o₂`{.Agda} 保证。
<!--ja-->
その値は、仮定 `o₁`{.Agda} と `o₂`{.Agda} により順序数である。
<!--/-->

```agda
  fo : (b : Lift {ℓ-zero} {ℓ} Bool) → IsOrd (f b)
  fo (lift true)  = o₁
  fo (lift false) = o₂
```

<!--en-->
The result `r`{.Agda} of `boundingOrd`{.Agda} supplies the bound, its ordinality, and the two memberships.
<!--zh-->
`boundingOrd`{.Agda} 的结果 `r`{.Agda} 提供上界、它是序数这一事实，以及两个成员关系。
<!--ja-->
`boundingOrd`{.Agda} の結果 `r`{.Agda} が、上界、それが順序数であること、二つの帰属関係を供給する。
<!--/-->

```agda
  r : Σ[ β ∶ S ] (IsOrd β × ((b : Lift Bool) → f b ∈ᵗ β))
  r = boundingOrd (Lift {ℓ-zero} {ℓ} Bool) f fo
```

<!--en-->
## Finite ordinals and ω

The [numerals]{.term-ref #numeral} and the set `ω`{.Agda} of natural numbers are built from the empty set, successors and unions, so they are ordinals. We first record that the members of an ordinal are ordinals.

**Lemma** (`mem-ord`{.Agda}) A member `x`{.Agda} of an ordinal `A`{.Agda} is an ordinal. It is transitive by the second component of `A`{.Agda}. A member `y`{.Agda} of `x`{.Agda} belongs to `A`{.Agda} by the transitivity `Atr`{.Agda}, so `y`{.Agda} is transitive as well.
<!--zh-->
## 有限序数与 ω

[数码]{.term-ref #numeral}与自然数集 `ω`{.Agda} 由空集、后继与并构造，所以它们是序数。我们先记下：序数的成员是序数。

**引理** (`mem-ord`{.Agda}) 序数 `A`{.Agda} 的成员 `x`{.Agda} 是序数。它由 `A`{.Agda} 的第二分量是传递的。`x`{.Agda} 的成员 `y`{.Agda} 由传递性 `Atr`{.Agda} 属于 `A`{.Agda}，所以 `y`{.Agda} 也是传递的。
<!--ja-->
## 有限順序数と ω

[数項]{.term-ref #numeral}と自然数の集合 `ω`{.Agda} は、空集合、後者、和集合から作られるので、順序数である。まず、順序数の成員が順序数であることを記しておく。

**補題** (`mem-ord`{.Agda}) 順序数 `A`{.Agda} の成員 `x`{.Agda} は順序数である。`x`{.Agda} は `A`{.Agda} の第二成分により推移的である。`x`{.Agda} の成員 `y`{.Agda} は推移性 `Atr`{.Agda} により `A`{.Agda} に属するので、`y`{.Agda} も推移的である。
<!--/-->

```agda
mem-ord : ∀ {A} → IsOrd A → (x : S) → x ∈ᵗ A → IsOrd x
mem-ord {A} (Atr , Amem) x x∈A =
  Amem x x∈A , (λ y y∈x → Amem y (Atr y∈x x∈A))
```

<!--en-->
**Lemma** (`numeral-ord`{.Agda}) Every [numeral]{.term-ref #numeral} is an ordinal, by induction on the index: `# 0`{.Agda} is `∅`{.Agda}, an ordinal by `∅-ord`{.Agda}, and `# (suc n)`{.Agda} is a successor, an ordinal by `suc-ord`{.Agda}.
<!--zh-->
**引理** (`numeral-ord`{.Agda}) 每个[数码]{.term-ref #numeral}都是序数，对序号归纳：`# 0`{.Agda} 是 `∅`{.Agda}，由 `∅-ord`{.Agda} 是序数；`# (suc n)`{.Agda} 是后继，由 `suc-ord`{.Agda} 是序数。
<!--ja-->
**補題** (`numeral-ord`{.Agda}) どの[数項]{.term-ref #numeral}も順序数である。添字についての帰納法による。`# 0`{.Agda} は `∅`{.Agda} で `∅-ord`{.Agda} により順序数であり、`# (suc n)`{.Agda} は後者で `suc-ord`{.Agda} により順序数である。
<!--/-->

```agda
numeral-ord : (n : ℕ) → IsOrd (# n)
numeral-ord 0       = ∅-ord
numeral-ord (suc n) = suc-ord (numeral-ord n)
```

<!--en-->
**Lemma** (`#∈ω`{.Agda}) Each [numeral]{.term-ref #numeral} belongs to `ω`{.Agda}, which is `#-in-ω`{.Agda} under the name used here.
<!--zh-->
**引理** (`#∈ω`{.Agda}) 每个[数码]{.term-ref #numeral}都属于 `ω`{.Agda}，这就是 `#-in-ω`{.Agda}，只是在此处换了名字。
<!--ja-->
**補題** (`#∈ω`{.Agda}) 各[数項]{.term-ref #numeral}は `ω`{.Agda} に属する。これはここで使う名前での `#-in-ω`{.Agda} である。
<!--/-->

```agda
#∈ω : (k : ℕ) → (# k) ∈ᵗ ω
#∈ω = #-in-ω
```

<!--en-->
**Lemma** (`numeral-mem`{.Agda}) A member of a [numeral]{.term-ref #numeral} belongs to `ω`{.Agda}. The proof is by induction on the [numeral]{.term-ref #numeral}. Nothing belongs to `# 0`{.Agda}.
<!--zh-->
**引理** (`numeral-mem`{.Agda}) [数码]{.term-ref #numeral}的成员属于 `ω`{.Agda}。证明对[数码]{.term-ref #numeral}归纳。没有任何东西属于 `# 0`{.Agda}。
<!--ja-->
**補題** (`numeral-mem`{.Agda}) [数項]{.term-ref #numeral}の成員は `ω`{.Agda} に属する。証明は[数項]{.term-ref #numeral}についての帰納法による。`# 0`{.Agda} には何も属さない。
<!--/-->

```agda
numeral-mem : (k : ℕ) (y : S) → y ∈ᵗ (# k) → y ∈ᵗ ω
numeral-mem 0       y y∈ = ⊥₀-rec (∅-empty y y∈)
```

<!--en-->
A member of `# (suc k)`{.Agda} belongs to `# k`{.Agda} or equals `# k`{.Agda}, by `∈sucV→`{.Agda}. The goal is null, so `rec♯`{.Agda} eliminates the sheaf existential. In the first case the induction hypothesis applies, and in the second case `#∈ω`{.Agda} applies after transport.
<!--zh-->
`# (suc k)`{.Agda} 的成员由 `∈sucV→`{.Agda} 属于 `# k`{.Agda} 或等于 `# k`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化。第一种情形用归纳假设，第二种情形传输后用 `#∈ω`{.Agda}。
<!--ja-->
`# (suc k)`{.Agda} の成員は、`∈sucV→`{.Agda} により `# k`{.Agda} に属するか `# k`{.Agda} に等しい。目標は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去する。第一の場合は帰納法の仮定を使い、第二の場合は輸送した後で `#∈ω`{.Agda} を使う。
<!--/-->

```agda
numeral-mem (suc k) y y∈ = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
  (⊎-rec (λ y∈#k → numeral-mem k y y∈#k)
         (λ y≡#k → subst (_∈ᵗ ω) (sym y≡#k) (#∈ω k)))
  (∈sucV→ y∈)
```

<!--en-->
**Lemma** (`ω-mem-ord`{.Agda}) A member of `ω`{.Agda} is an ordinal. By `ω→`{.Agda} it is merely a [numeral]{.term-ref #numeral}. The goal `IsOrd y`{.Agda} is null by `nullIsOrd`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential, and a [numeral]{.term-ref #numeral} is an ordinal by `numeral-ord`{.Agda}.
<!--zh-->
**引理** (`ω-mem-ord`{.Agda}) `ω`{.Agda} 的成员是序数。由 `ω→`{.Agda}，它仅仅是某个[数码]{.term-ref #numeral}。目标 `IsOrd y`{.Agda} 由 `nullIsOrd`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化，而[数码]{.term-ref #numeral}由 `numeral-ord`{.Agda} 是序数。
<!--ja-->
**補題** (`ω-mem-ord`{.Agda}) `ω`{.Agda} の成員は順序数である。`ω→`{.Agda} により、それは単にある[数項]{.term-ref #numeral}である。目標 `IsOrd y`{.Agda} は `nullIsOrd`{.Agda} により零化命題なので、`rec♯`{.Agda} が層化存在量化を除去し、[数項]{.term-ref #numeral}は `numeral-ord`{.Agda} により順序数である。
<!--/-->

```agda
ω-mem-ord : (y : S) → y ∈ᵗ ω → IsOrd y
ω-mem-ord y y∈ω = rec♯ (IsOrd y , isPropIsOrd y) (nullIsOrd y)
  (λ t → subst IsOrd (sym (t .snd)) (numeral-ord (t .fst)))
  (ω→ y∈ω)
```

<!--en-->
**Theorem** (`ω-ord`{.Agda}) The set `ω`{.Agda} is an ordinal. Its members are transitive, because they are ordinals by `ω-mem-ord`{.Agda}. For the transitivity of `ω`{.Agda}, let `y`{.Agda} belong to `x`{.Agda} and `x`{.Agda} to `ω`{.Agda}.
<!--zh-->
**定理** (`ω-ord`{.Agda}) 集合 `ω`{.Agda} 是序数。它的成员是传递的，因为由 `ω-mem-ord`{.Agda} 它们是序数。关于 `ω`{.Agda} 的传递性，设 `y`{.Agda} 属于 `x`{.Agda}，`x`{.Agda} 属于 `ω`{.Agda}。
<!--ja-->
**定理** (`ω-ord`{.Agda}) 集合 `ω`{.Agda} は順序数である。その成員は `ω-mem-ord`{.Agda} により順序数なので推移的である。`ω`{.Agda} の推移性については、`y`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} が `ω`{.Agda} に属するとする。
<!--/-->

```agda
ω-ord : IsOrd ω
ω-ord = trans-ω , (λ x x∈ω → ω-mem-ord x x∈ω .fst)
  where
  trans-ω : isTransV ω
```

<!--en-->
By `ω→`{.Agda}, `x`{.Agda} is merely a [numeral]{.term-ref #numeral} `# k`{.Agda}. The goal is null, so `rec♯`{.Agda} eliminates the sheaf existential, and `y`{.Agda} belongs to `# k`{.Agda} after transport, hence to `ω`{.Agda} by `numeral-mem`{.Agda}.
<!--zh-->
由 `ω→`{.Agda}，`x`{.Agda} 仅仅是某个[数码]{.term-ref #numeral} `# k`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化，`y`{.Agda} 经传输属于 `# k`{.Agda}，因而由 `numeral-mem`{.Agda} 属于 `ω`{.Agda}。
<!--ja-->
`ω→`{.Agda} により、`x`{.Agda} は単にある[数項]{.term-ref #numeral} `# k`{.Agda} である。目標は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去し、`y`{.Agda} は輸送によって `# k`{.Agda} に属し、したがって `numeral-mem`{.Agda} により `ω`{.Agda} に属する。
<!--/-->

```agda
  trans-ω {x} {y} y∈x x∈ω = rec♯ ((y ∈ˢ ω) .fst) ((y ∈ˢ ω) .snd)
    (λ t → numeral-mem (t .fst) y (subst (y ∈ᵗ_) (t .snd) y∈x))
    (ω→ x∈ω)
```

<!--en-->
## Membership between [numerals]{.term-ref #numeral}

Membership between [numerals]{.term-ref #numeral} reflects the order of the indices. Smaller [numerals]{.term-ref #numeral} belong to larger ones by `#mono`{.Agda}, and the converse is read off from the members of a [numeral]{.term-ref #numeral}.

**Lemma** (`∈#-elim`{.Agda}) A member of the [numeral]{.term-ref #numeral} `# n`{.Agda} is merely a [numeral]{.term-ref #numeral} `# m`{.Agda} with `m < n`{.Agda}. The proof is by induction on `n`{.Agda}, and nothing belongs to `# 0`{.Agda}.
<!--zh-->
## [数码]{.term-ref #numeral}之间的成员关系

[数码]{.term-ref #numeral}之间的成员关系反映序号的次序。由 `#mono`{.Agda}，较小的[数码]{.term-ref #numeral}属于较大的[数码]{.term-ref #numeral}，反方向则从[数码]{.term-ref #numeral}的成员读出。

**引理** (`∈#-elim`{.Agda}) [数码]{.term-ref #numeral} `# n`{.Agda} 的成员仅仅是某个满足 `m < n`{.Agda} 的[数码]{.term-ref #numeral} `# m`{.Agda}。证明对 `n`{.Agda} 归纳，没有任何东西属于 `# 0`{.Agda}。
<!--ja-->
## [数項]{.term-ref #numeral}の間の帰属関係

[数項]{.term-ref #numeral}の間の帰属関係は、添字の順序を反映する。小さい[数項]{.term-ref #numeral}は `#mono`{.Agda} により大きい[数項]{.term-ref #numeral}に属し、逆向きは[数項]{.term-ref #numeral}の成員から読み取る。

**補題** (`∈#-elim`{.Agda}) [数項]{.term-ref #numeral} `# n`{.Agda} の成員は、単に `m < n`{.Agda} を満たすある[数項]{.term-ref #numeral} `# m`{.Agda} である。証明は `n`{.Agda} についての帰納法による。`# 0`{.Agda} には何も属さない。
<!--/-->

```agda
∈#-elim : (n : ℕ) (z : S) → z ∈ᵗ (# n)
        → ∥ Σ[ m ∶ ℕ ] ((m < n) × (z ≡ # m)) ∥♯[ ℓ ]
∈#-elim 0       z h = ⊥₀-rec (∅-empty z h)
```

<!--en-->
A member of `# (suc n)`{.Agda} belongs to `# n`{.Agda} or equals `# n`{.Agda}. The goal is a sheaf existential, which is null by `null∥∥♯`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential of `∈sucV→`{.Agda}. In the first case the induction hypothesis gives `m < n`{.Agda}, and `≤-suc`{.Agda} gives `m < suc n`{.Agda}. In the second case `m`{.Agda} is `n`{.Agda}, and `n < suc n`{.Agda} holds by the pair `0 , refl`{.Agda}.
<!--zh-->
`# (suc n)`{.Agda} 的成员属于 `# n`{.Agda} 或等于 `# n`{.Agda}。目标是层化存在量化，由 `null∥∥♯`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去 `∈sucV→`{.Agda} 给出的层化存在量化。第一种情形，归纳假设给出 `m < n`{.Agda}，`≤-suc`{.Agda} 给出 `m < suc n`{.Agda}。第二种情形，`m`{.Agda} 就是 `n`{.Agda}，`n < suc n`{.Agda} 由序对 `0 , refl`{.Agda} 成立。
<!--ja-->
`# (suc n)`{.Agda} の成員は `# n`{.Agda} に属するか `# n`{.Agda} に等しい。目標は層化存在量化で、`null∥∥♯`{.Agda} により零化命題なので、`rec♯`{.Agda} が `∈sucV→`{.Agda} の与える層化存在量化を除去する。第一の場合、帰納法の仮定が `m < n`{.Agda} を与え、`≤-suc`{.Agda} が `m < suc n`{.Agda} を与える。第二の場合、`m`{.Agda} は `n`{.Agda} であり、`n < suc n`{.Agda} は対 `0 , refl`{.Agda} で成り立つ。
<!--/-->

```agda
∈#-elim (suc n) z h = rec♯ ∥ Σ[ m ∶ ℕ ] ((m < suc n) × (z ≡ # m)) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  (⊎-rec (λ z∈#n → map♯ (λ t → t .fst , ≤-suc (t .snd .fst) , t .snd .snd) (∈#-elim n z z∈#n))
         (λ e → ∣ n , (0 , refl) , e ∣♯))
  (∈sucV→ h)
```

<!--en-->
**Lemma** (`#∈#-elim`{.Agda}) If the [numeral]{.term-ref #numeral} `# a`{.Agda} belongs to `# b`{.Agda}, then `a < b`{.Agda}. We compare `a`{.Agda} and `b`{.Agda} by trichotomy.
<!--zh-->
**引理** (`#∈#-elim`{.Agda}) 若[数码]{.term-ref #numeral} `# a`{.Agda} 属于 `# b`{.Agda}，则 `a < b`{.Agda}。我们用三分律比较 `a`{.Agda} 与 `b`{.Agda}。
<!--ja-->
**補題** (`#∈#-elim`{.Agda}) [数項]{.term-ref #numeral} `# a`{.Agda} が `# b`{.Agda} に属するなら `a < b`{.Agda} である。`a`{.Agda} と `b`{.Agda} を三分律で比べる。
<!--/-->

```agda
#∈#-elim : (a b : ℕ) → (# a) ∈ᵗ (# b) → a < b
#∈#-elim a b h = decide (a ≟ b)
  where
  decide : Trichotomy a b → a < b
```

<!--en-->
If `a < b`{.Agda}, there is nothing to prove. If `a`{.Agda} equals `b`{.Agda}, the hypothesis puts `# a`{.Agda} in itself, which `∈-irrefl`{.Agda} refutes. If `b < a`{.Agda}, then `# b`{.Agda} belongs to `# a`{.Agda} by `#mono`{.Agda}, and the transitivity of the ordinal `# a`{.Agda} puts `# a`{.Agda} in itself, which `∈-irrefl`{.Agda} again refutes. Thus only `a < b`{.Agda} remains.
<!--zh-->
若 `a < b`{.Agda}，无需证明。若 `a`{.Agda} 等于 `b`{.Agda}，假设把 `# a`{.Agda} 放进它自身，这被 `∈-irrefl`{.Agda} 反驳。若 `b < a`{.Agda}，则由 `#mono`{.Agda} 有 `# b`{.Agda} 属于 `# a`{.Agda}，序数 `# a`{.Agda} 的传递性把 `# a`{.Agda} 放进它自身，这又被 `∈-irrefl`{.Agda} 反驳。因此只剩 `a < b`{.Agda}。
<!--ja-->
`a < b`{.Agda} なら示すことはない。`a`{.Agda} が `b`{.Agda} に等しいなら、仮定が `# a`{.Agda} を自身に属させ、`∈-irrefl`{.Agda} がこれを反駁する。`b < a`{.Agda} なら、`#mono`{.Agda} により `# b`{.Agda} は `# a`{.Agda} に属し、順序数 `# a`{.Agda} の推移性が `# a`{.Agda} を自身に属させ、これも `∈-irrefl`{.Agda} が反駁する。したがって `a < b`{.Agda} だけが残る。
<!--/-->

```agda
  decide (lt a<b) = a<b
  decide (eq a≡b) = ⊥₀-rec (∈-irrefl (# a) (subst (λ k → # a ∈ᵗ # k) (sym a≡b) h))
  decide (gt b<a) = ⊥₀-rec (∈-irrefl (# a) (numeral-ord a .fst h (#mono b a b<a)))
```

<!--en-->
## Recap

The empty set (`∅-ord`{.Agda}), successors (`suc-ord`{.Agda}) and unions of small families (`setUnion-ord`{.Agda}) are ordinals, and every small family of ordinals lies below a single ordinal (`boundingOrd`{.Agda}, `bound2`{.Agda}). The members of an ordinal are ordinals (`mem-ord`{.Agda}), so the [numerals]{.term-ref #numeral} (`numeral-ord`{.Agda}) and `ω`{.Agda} (`ω-ord`{.Agda}) are ordinals. Membership between [numerals]{.term-ref #numeral} reflects the order of the indices (`∈#-elim`{.Agda}, `#∈#-elim`{.Agda}). Wherever a proof eliminates a sheaf existential, its target is a null proposition (`isTransVₚ`{.Agda}, `nullIsOrd`{.Agda}). Thus the closure properties on which bounding rests hold for the ordinals of the cumulative hierarchy.
<!--zh-->
## 小结

空集 (`∅-ord`{.Agda})、后继 (`suc-ord`{.Agda}) 与小族之并 (`setUnion-ord`{.Agda}) 都是序数，每个小的序数族都落在同一个序数之下 (`boundingOrd`{.Agda}、`bound2`{.Agda})。序数的成员是序数 (`mem-ord`{.Agda})，所以[数码]{.term-ref #numeral} (`numeral-ord`{.Agda}) 与 `ω`{.Agda} (`ω-ord`{.Agda}) 是序数。[数码]{.term-ref #numeral}之间的成员关系反映序号的次序 (`∈#-elim`{.Agda}、`#∈#-elim`{.Agda})。凡证明消去层化存在量化之处，目标都是零化命题 (`isTransVₚ`{.Agda}、`nullIsOrd`{.Agda})。因此，取界所依赖的封闭性质对累积层级的序数成立。
<!--ja-->
## まとめ

空集合 (`∅-ord`{.Agda})、後者 (`suc-ord`{.Agda})、小さな族の和集合 (`setUnion-ord`{.Agda}) は順序数であり、小さな順序数の族はすべて一つの順序数の下にある (`boundingOrd`{.Agda}、`bound2`{.Agda})。順序数の成員は順序数なので (`mem-ord`{.Agda})、[数項]{.term-ref #numeral} (`numeral-ord`{.Agda}) と `ω`{.Agda} (`ω-ord`{.Agda}) は順序数である。[数項]{.term-ref #numeral}の間の帰属関係は添字の順序を反映する (`∈#-elim`{.Agda}、`#∈#-elim`{.Agda})。証明が層化存在量化を除去する箇所では、目標はいつも零化命題である (`isTransVₚ`{.Agda}、`nullIsOrd`{.Agda})。したがって、上界の構成が依拠する閉性は、累積階層の順序数について成り立つ。
<!--/-->
