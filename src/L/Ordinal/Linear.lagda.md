```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Ordinals are linearly ordered by membership
<!--zh-->
# 序数由成员关系线性排序
<!--ja-->
# 順序数は所属によって線形に順序付けられる
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves that ordinals are linearly ordered by membership: of any two ordinals, one belongs to the other or the two are equal (`ord-tri`{.Agda}), stated with the sheaf existential. The proof reasons classically inside the logic of sheaves, by induction along membership into null propositions, together with extensionality. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明序数按成员关系线性有序：任意两个序数中，一个属于另一个，或者二者相等 (`ord-tri`{.Agda})，该结论以层化存在量化陈述。证明在层的逻辑内部作经典推理，借助到零化命题的沿成员关系归纳，并使用外延性。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、順序数が帰属関係によって線型順序をなすこと、すなわち任意の二つの順序数について一方が他方に属するか二つが等しいこと (`ord-tri`{.Agda}) を示す。この結論は層化存在量化で述べられる。証明は層の論理の内部で古典的に推論し、零化命題への帰属関係に沿った帰納と外延性を用いる。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Ordinal.Linear {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( module Classical; Ω♯r→Ω₀r; Ω♯r→NR )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; extensionality; ∈-induction )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( isProp∈ᵗ )
open import L.Constructible {ℓ} Ωr using ( IsOrd )
open import L.Ordinal {ℓ} Ωr using ( mem-ord )
```


<!--en-->
## Inclusion and its failure

Comparing two ordinals needs one classical step: if `A`{.Agda} is not included in `B`{.Agda}, then some element of `A`{.Agda} lies outside `B`{.Agda}. The metatheory has no excluded middle, so it gives this step only in the logic of null propositions, with the conclusion stated by the sheaf existential.
<!--zh-->
## 包含及其失败

比较两个序数需要一个经典的步骤：若 `A`{.Agda} 不包含于 `B`{.Agda}，则 `A`{.Agda} 中有元素在 `B`{.Agda} 之外。元理论没有排中律，所以这一步只在零化命题的逻辑中成立，结论要用层化存在量化陈述。
<!--ja-->
## 包含とその否定

二つの順序数を比べるには、古典的なステップが一つ必要である。`A`{.Agda} が `B`{.Agda} に含まれないなら、`A`{.Agda} のある要素が `B`{.Agda} の外にある。メタ理論には排中律がないので、このステップは零化命題の論理の中でだけ成り立ち、結論は層化存在量化で述べられる。
<!--/-->

<!--en-->
We work in the cumulative hierarchy with its structure `𝒮ᵥ`{.Agda}, and write `x ∈ᵗ y`{.Agda} for the membership type. Ω♯-resizing contains null resizing, by `Ω♯r→NR`{.Agda}, and null resizing makes the logic of null propositions classical. The module `Classical`{.Agda} provides the two consequences used below: every null proposition at level `ℓ-suc ℓ`{.Agda} is stable (`null→stable`{.Agda}), and a null goal can be proved by cases on any proposition at that level (`byCases`{.Agda}).
<!--zh-->
我们在累积层级及其结构 `𝒮ᵥ`{.Agda} 中工作，并用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型。层化命题宇宙换级经 `Ω♯r→NR`{.Agda} 包含零化命题换级，而零化命题换级使零化命题的逻辑成为经典逻辑。模块 `Classical`{.Agda} 提供下面用到的两个推论：层级 `ℓ-suc ℓ`{.Agda} 上的每个零化命题都是稳定命题 (`null→stable`{.Agda})，并且零化的目标可以对该层级上的任意命题分情形来证明 (`byCases`{.Agda})。
<!--ja-->
累積階層とその構造 `𝒮ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書く。層化命題宇宙リサイズは `Ω♯r→NR`{.Agda} により零化命題リサイズを含み、零化命題リサイズは零化命題の論理を古典的にする。モジュール `Classical`{.Agda} は以下で使う二つの帰結を与える。レベル `ℓ-suc ℓ`{.Agda} のすべての零化命題は安定であり (`null→stable`{.Agda})、零化命題であるゴールは、そのレベルの任意の命題についての場合分けで証明できる (`byCases`{.Agda})。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (Ω♯r→NR Ωr) using ( null→stable; byCases )
```

<!--en-->
**Construction** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda})

- `_⊆ᵇ_`{.Agda} The relation `A ⊆ᵇ B`{.Agda} says that every element of `A`{.Agda} is an element of `B`{.Agda}.
- `⊆ᵇ-prop`{.Agda} This packages the inclusion as a proposition at level `ℓ-suc ℓ`{.Agda}, because each membership type is a proposition.
<!--zh-->
**构造** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda})

- `_⊆ᵇ_`{.Agda} 关系 `A ⊆ᵇ B`{.Agda} 说 `A`{.Agda} 的每个元素都是 `B`{.Agda} 的元素。
- `⊆ᵇ-prop`{.Agda} 它把包含关系包装成层级 `ℓ-suc ℓ`{.Agda} 上的命题，因为每个成员关系类型都是命题。
<!--ja-->
**構成** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda})

- `_⊆ᵇ_`{.Agda} 関係 `A ⊆ᵇ B`{.Agda} は、`A`{.Agda} のすべての要素が `B`{.Agda} の要素であることを述べる。
- `⊆ᵇ-prop`{.Agda} これは、各帰属の型が命題であることから、この包含をレベル `ℓ-suc ℓ`{.Agda} の命題としてまとめる。
<!--/-->

```agda
_⊆ᵇ_ : S → S → Type (ℓ-suc ℓ)
A ⊆ᵇ B = (x : S) → x ∈ᵗ A → x ∈ᵗ B

⊆ᵇ-prop : (A B : S) → hProp (ℓ-suc ℓ)
⊆ᵇ-prop A B = (A ⊆ᵇ B) , isPropΠ (λ x → isPropΠ (λ _ → isProp∈ᵗ x B))
```

<!--en-->
**Lemma** (`ext-⊆ᵇ`{.Agda}) Mutual inclusion gives equality. This is the extensionality of the hierarchy, `extensionality`{.Agda}, read with the inclusions as hypotheses.
<!--zh-->
**引理** (`ext-⊆ᵇ`{.Agda}) 相互包含给出相等。这就是累积层级的外延性 `extensionality`{.Agda}，只是把两个包含关系当作假设。
<!--ja-->
**補題** (`ext-⊆ᵇ`{.Agda}) 相互の包含は等しさを与える。これは累積階層の外延性 `extensionality`{.Agda} を、二つの包含を仮定として読んだものである。
<!--/-->

```agda
ext-⊆ᵇ : {A B : S} → A ⊆ᵇ B → B ⊆ᵇ A → A ≡ B
ext-⊆ᵇ {A} {B} = extensionality A B
```

<!--en-->
**Lemma** (`¬⊆ᵇ→witness`{.Agda}) If `A`{.Agda} is not included in `B`{.Agda}, then an element of `A`{.Agda} outside `B`{.Agda} exists, in the sense of the sheaf existential.
<!--zh-->
**引理** (`¬⊆ᵇ→witness`{.Agda}) 若 `A`{.Agda} 不包含于 `B`{.Agda}，则在层化存在量化的意义下，存在 `A`{.Agda} 的一个元素在 `B`{.Agda} 之外。
<!--ja-->
**補題** (`¬⊆ᵇ→witness`{.Agda}) `A`{.Agda} が `B`{.Agda} に含まれないなら、層化存在量化の意味で、`A`{.Agda} の要素で `B`{.Agda} の外にあるものが存在する。
<!--/-->

```agda
¬⊆ᵇ→witness : (A B : S) → (A ⊆ᵇ B → ⊥₀)
            → ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The goal is a sheaf existential, hence null, hence stable by `null→stable`{.Agda}. So we may assume `¬wit`{.Agda}, that no witness exists, and must reach a contradiction with `¬sub`{.Agda}. To contradict it we show `A ⊆ᵇ B`{.Agda}. Let `x ∈ᵗ A`{.Agda}. The statement `x ∈ᵗ B`{.Agda} is null, hence stable, so it suffices to refute `¬x∈B`{.Agda}; but `x`{.Agda} would then be a witness, contradicting `¬wit`{.Agda}.
<!--zh-->
**证明** 目标是层化存在量化，所以是零化命题，从而由 `null→stable`{.Agda} 是稳定命题。于是可以假设 `¬wit`{.Agda}，即不存在见证，并需要与 `¬sub`{.Agda} 导出矛盾。为此证明 `A ⊆ᵇ B`{.Agda}。设 `x ∈ᵗ A`{.Agda}。命题 `x ∈ᵗ B`{.Agda} 是零化命题，从而是稳定命题，所以只需反驳 `¬x∈B`{.Agda}；但这时 `x`{.Agda} 就是一个见证，与 `¬wit`{.Agda} 矛盾。
<!--ja-->
**証明** ゴールは層化存在量化なので零化命題であり、`null→stable`{.Agda} により安定である。したがって `¬wit`{.Agda}、すなわち証人が存在しないと仮定してよく、`¬sub`{.Agda} と矛盾することを示せばよい。そのために `A ⊆ᵇ B`{.Agda} を示す。`x ∈ᵗ A`{.Agda} とする。`x ∈ᵗ B`{.Agda} は零化命題なので安定であり、`¬x∈B`{.Agda} を反駁すれば十分である。しかしそのとき `x`{.Agda} は証人であり、`¬wit`{.Agda} に反する。
<!--/-->

```agda
¬⊆ᵇ→witness A B ¬sub = null→stable Witness (null∥∥♯ _) λ ¬wit → ¬sub λ x x∈A →
  null→stable ((x ∈ˢ B) .fst) ((x ∈ˢ B) .snd) λ ¬x∈B → ¬wit ∣ x , (x∈A , ¬x∈B) ∣♯
  where
```

<!--en-->
The proposition `Witness`{.Agda} names the goal, so that `null→stable`{.Agda} can be applied to it.
<!--zh-->
命题 `Witness`{.Agda} 给目标命名，以便对它应用 `null→stable`{.Agda}。
<!--ja-->
命題 `Witness`{.Agda} はゴールに名前を与え、それに `null→stable`{.Agda} を適用できるようにする。
<!--/-->

```agda
  Witness : hProp (ℓ-suc ℓ)
  Witness = ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) ∥♯ₚ[ ℓ ]
```

<!--en-->
## Comparing two ordinals

Two ordinals are comparable: one belongs to the other, or they are equal. The type `Tri A B`{.Agda} lists the three alternatives, and the theorem states them under the sheaf existential.
<!--zh-->
## 比较两个序数

任意两个序数都可比较：一个属于另一个，或者二者相等。类型 `Tri A B`{.Agda} 列出这三种情形，定理则在层化存在量化之下陈述它们。
<!--ja-->
## 二つの順序数の比較

任意の二つの順序数は比較できる。一方が他方に属するか、二つが等しい。型 `Tri A B`{.Agda} がこの三つの場合を並べ、定理はそれらを層化存在量化の下で述べる。
<!--/-->

<!--en-->
**Construction** (`Tri`{.Agda} `Tri♯`{.Agda})

- `Tri`{.Agda} The type `Tri A B`{.Agda} is the sum of `A ∈ᵗ B`{.Agda}, `A ≡ B`{.Agda} and `B ∈ᵗ A`{.Agda}.
- `Tri♯`{.Agda} The proposition `Tri♯ A B`{.Agda} is its sheaf existential, a null proposition.
<!--zh-->
**构造** (`Tri`{.Agda} `Tri♯`{.Agda})

- `Tri`{.Agda} 类型 `Tri A B`{.Agda} 是 `A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda} 与 `B ∈ᵗ A`{.Agda} 的和。
- `Tri♯`{.Agda} 命题 `Tri♯ A B`{.Agda} 是它的层化存在量化，是零化命题。
<!--ja-->
**構成** (`Tri`{.Agda} `Tri♯`{.Agda})

- `Tri`{.Agda} 型 `Tri A B`{.Agda} は `A ∈ᵗ B`{.Agda}、`A ≡ B`{.Agda}、`B ∈ᵗ A`{.Agda} の直和である。
- `Tri♯`{.Agda} 命題 `Tri♯ A B`{.Agda} はその層化存在量化であり、零化命題である。
<!--/-->

```agda
Tri : S → S → Type (ℓ-suc ℓ)
Tri A B = (A ∈ᵗ B) ⊎ ((A ≡ B) ⊎ (B ∈ᵗ A))

Tri♯ : S → S → hProp (ℓ-suc ℓ)
Tri♯ A B = ∥ Tri A B ∥♯ₚ[ ℓ ]
```

<!--en-->
**Theorem** (`ord-tri`{.Agda}) For ordinals `A`{.Agda} and `B`{.Agda}, the sheaf existential of `Tri A B`{.Agda} holds.
<!--zh-->
**定理** (`ord-tri`{.Agda}) 对序数 `A`{.Agda} 与 `B`{.Agda}，`Tri A B`{.Agda} 的层化存在量化成立。
<!--ja-->
**定理** (`ord-tri`{.Agda}) 順序数 `A`{.Agda} と `B`{.Agda} について、`Tri A B`{.Agda} の層化存在量化が成り立つ。
<!--/-->

```agda
ord-tri : (A : S) → IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
```

<!--en-->
**Proof** We induct along membership on `A`{.Agda}, and for fixed `A`{.Agda} on `B`{.Agda}. Both inductions run into null propositions, because the conclusion is a sheaf existential.
<!--zh-->
**证明** 先对 `A`{.Agda} 沿成员关系归纳，再对固定的 `A`{.Agda} 对 `B`{.Agda} 归纳。两次归纳的目标都是零化命题，因为结论是层化存在量化。
<!--ja-->
**証明** まず `A`{.Agda} について、次に固定した `A`{.Agda} のもとで `B`{.Agda} について、帰属関係に沿って帰納する。結論が層化存在量化なので、どちらの帰納も零化命題への帰納である。
<!--/-->

```agda
ord-tri = ∈-induction ZA nullZA stepA
  where
```

<!--en-->
The outer predicate `ZA`{.Agda} asks, for an ordinal `A`{.Agda}, that every ordinal `B`{.Agda} satisfy `Tri♯ A B`{.Agda}.
<!--zh-->
外层谓词 `ZA`{.Agda} 要求：对序数 `A`{.Agda}，每个序数 `B`{.Agda} 都满足 `Tri♯ A B`{.Agda}。
<!--ja-->
外側の述語 `ZA`{.Agda} は、順序数 `A`{.Agda} について、すべての順序数 `B`{.Agda} が `Tri♯ A B`{.Agda} を満たすことを求める。
<!--/-->

```agda
  ZA : S → hProp (ℓ-suc ℓ)
  ZA A = (IsOrd A → (B : S) → IsOrd B → ∥ Tri A B ∥♯[ ℓ ])
       , isPropΠ λ _ → isPropΠ λ B → isPropΠ λ _ → Tri♯ A B .snd
```

<!--en-->
It is null: once `o`{.Agda}, `B`{.Agda} and `o'`{.Agda} are fixed, its values lie in the null proposition `Tri♯ A B`{.Agda}, so `null∥∥♯`{.Agda} transports a family over a dense proposition to a value.
<!--zh-->
它是零化的：固定 `o`{.Agda}、`B`{.Agda} 与 `o'`{.Agda} 之后，它的取值落在零化命题 `Tri♯ A B`{.Agda} 中，所以 `null∥∥♯`{.Agda} 把稠密命题上的族化为一个值。
<!--ja-->
これは零化的である。`o`{.Agda}、`B`{.Agda}、`o'`{.Agda} を固定すれば値は零化命題 `Tri♯ A B`{.Agda} に入るので、`null∥∥♯`{.Agda} が稠密命題上の族を一つの値にまとめる。
<!--/-->

```agda
  nullZA : (A : S) → isNull ℓ (ZA A)
  nullZA A P d f o B o' = null∥∥♯ _ P d λ p → f p o B o'
```

<!--en-->
In the outer step, assume the claim for all elements of `A`{.Agda}, as `IHA`{.Agda}, and that `A`{.Agda} is an ordinal. Then fix `A`{.Agda} and induct on `B`{.Agda}.
<!--zh-->
在外层归纳步中，假设命题对 `A`{.Agda} 的所有元素成立 (记作 `IHA`{.Agda})，并设 `A`{.Agda} 是序数。然后固定 `A`{.Agda}，对 `B`{.Agda} 归纳。
<!--ja-->
外側のステップでは、`A`{.Agda} のすべての要素について主張が成り立つと仮定し (これを `IHA`{.Agda} とする)、`A`{.Agda} を順序数とする。そして `A`{.Agda} を固定し、`B`{.Agda} について帰納する。
<!--/-->

```agda
  stepA : (A : S) → (∀ A' → A' ∈ᵗ A → ⟨ ZA A' ⟩) → ⟨ ZA A ⟩
  stepA A IHA ordA = ∈-induction ZB nullZB stepB
    where
```

<!--en-->
For fixed `A`{.Agda}, the inner predicate `ZB`{.Agda} asks that an ordinal `B`{.Agda} satisfy `Tri♯ A B`{.Agda}. It is null for the same reason.
<!--zh-->
对固定的 `A`{.Agda}，内层谓词 `ZB`{.Agda} 要求序数 `B`{.Agda} 满足 `Tri♯ A B`{.Agda}。它因同样的原因是零化的。
<!--ja-->
`A`{.Agda} を固定したとき、内側の述語 `ZB`{.Agda} は順序数 `B`{.Agda} が `Tri♯ A B`{.Agda} を満たすことを求める。同じ理由でこれも零化的である。
<!--/-->

```agda
    ZB : S → hProp (ℓ-suc ℓ)
    ZB B = (IsOrd B → ∥ Tri A B ∥♯[ ℓ ]) , isPropΠ λ _ → Tri♯ A B .snd
    nullZB : (B : S) → isNull ℓ (ZB B)
    nullZB B P d f o = null∥∥♯ _ P d λ p → f p o
```

<!--en-->
In the inner step, assume the claim for all ordinal elements `B'`{.Agda} of `B`{.Agda}, as `IHB`{.Agda}.
<!--zh-->
在内层归纳步中，假设命题对 `B`{.Agda} 的所有序数元素 `B'`{.Agda} 成立 (记作 `IHB`{.Agda})。
<!--ja-->
内側のステップでは、`B`{.Agda} の順序数である各要素 `B'`{.Agda} について主張が成り立つと仮定する (これを `IHB`{.Agda} とする)。
<!--/-->

```agda
    stepB : (B : S) → (∀ B' → B' ∈ᵗ B → IsOrd B' → ∥ Tri A B' ∥♯[ ℓ ])
          → IsOrd B → ∥ Tri A B ∥♯[ ℓ ]
```

<!--en-->
The goal `Tri♯ A B`{.Agda} is null, and `⊆ᵇ-prop A B`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda}, so `byCases`{.Agda} can split on whether `A`{.Agda} is included in `B`{.Agda}. Suppose `A ⊆ᵇ B`{.Agda} and split again on `B ⊆ᵇ A`{.Agda}. If both inclusions hold, `ext-⊆ᵇ`{.Agda} gives `A ≡ B`{.Agda}. If `B`{.Agda} is not included in `A`{.Agda}, `¬⊆ᵇ→witness`{.Agda} supplies an element of `B`{.Agda} outside `A`{.Agda}, and `fromB`{.Agda} turns it into `A ∈ᵗ B`{.Agda}. If `A`{.Agda} is not included in `B`{.Agda}, the same lemma supplies an element of `A`{.Agda} outside `B`{.Agda}, and `fromA`{.Agda} turns it into `B ∈ᵗ A`{.Agda}. Each result is injected into the sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
目标 `Tri♯ A B`{.Agda} 是零化命题，且 `⊆ᵇ-prop A B`{.Agda} 是层级 `ℓ-suc ℓ`{.Agda} 上的命题，所以 `byCases`{.Agda} 可以对 `A`{.Agda} 是否包含于 `B`{.Agda} 分情形。设 `A ⊆ᵇ B`{.Agda}，再对 `B ⊆ᵇ A`{.Agda} 分情形。若两个包含都成立，`ext-⊆ᵇ`{.Agda} 给出 `A ≡ B`{.Agda}。若 `B`{.Agda} 不包含于 `A`{.Agda}，`¬⊆ᵇ→witness`{.Agda} 给出 `B`{.Agda} 中在 `A`{.Agda} 之外的元素，`fromB`{.Agda} 把它变成 `A ∈ᵗ B`{.Agda}。若 `A`{.Agda} 不包含于 `B`{.Agda}，同一引理给出 `A`{.Agda} 中在 `B`{.Agda} 之外的元素，`fromA`{.Agda} 把它变成 `B ∈ᵗ A`{.Agda}。每个结果都由 `∣_∣♯`{.Agda} 注入层化存在量化。
<!--ja-->
ゴール `Tri♯ A B`{.Agda} は零化命題であり、`⊆ᵇ-prop A B`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の命題なので、`byCases`{.Agda} で `A`{.Agda} が `B`{.Agda} に含まれるかどうかで場合分けできる。`A ⊆ᵇ B`{.Agda} とし、さらに `B ⊆ᵇ A`{.Agda} で場合分けする。両方の包含が成り立つなら、`ext-⊆ᵇ`{.Agda} が `A ≡ B`{.Agda} を与える。`B`{.Agda} が `A`{.Agda} に含まれないなら、`¬⊆ᵇ→witness`{.Agda} が `B`{.Agda} の要素で `A`{.Agda} の外にあるものを与え、`fromB`{.Agda} がそれを `A ∈ᵗ B`{.Agda} に変える。`A`{.Agda} が `B`{.Agda} に含まれないなら、同じ補題が `A`{.Agda} の要素で `B`{.Agda} の外にあるものを与え、`fromA`{.Agda} がそれを `B ∈ᵗ A`{.Agda} に変える。それぞれの結果は `∣_∣♯`{.Agda} によって層化存在量化に入れられる。
<!--/-->

```agda
    stepB B IHB ordB =
      byCases (⊆ᵇ-prop A B) (Tri♯ A B) (null∥∥♯ _)
        (λ A⊆B → byCases (⊆ᵇ-prop B A) (Tri♯ A B) (null∥∥♯ _)
          (λ B⊆A → ∣ inr (inl (ext-⊆ᵇ A⊆B B⊆A)) ∣♯)
          (λ ¬B⊆A → ∣ inl (rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) fromB
                                (¬⊆ᵇ→witness B A ¬B⊆A)) ∣♯))
        (λ ¬A⊆B → ∣ inr (inr (rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) fromA
                                   (¬⊆ᵇ→witness A B ¬A⊆B))) ∣♯)
      where
```

<!--en-->
Suppose `A ⊆ᵇ B`{.Agda} and let `b`{.Agda} be an element of `B`{.Agda} outside `A`{.Agda}. The element `b`{.Agda} is an ordinal by `mem-ord`{.Agda}, so the inner induction hypothesis `IHB`{.Agda} compares `A`{.Agda} with `b`{.Agda}. The goal `A ∈ᵗ B`{.Agda} is null, so `rec♯`{.Agda} lets us treat the three alternatives one at a time, in the function `at`{.Agda}.
<!--zh-->
设 `A ⊆ᵇ B`{.Agda}，并设 `b`{.Agda} 是 `B`{.Agda} 中在 `A`{.Agda} 之外的元素。由 `mem-ord`{.Agda}，`b`{.Agda} 是序数，所以内层归纳假设 `IHB`{.Agda} 比较 `A`{.Agda} 与 `b`{.Agda}。目标 `A ∈ᵗ B`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们逐个处理这三种情形，即函数 `at`{.Agda}。
<!--ja-->
`A ⊆ᵇ B`{.Agda} とし、`b`{.Agda} を `B`{.Agda} の要素で `A`{.Agda} の外にあるものとする。`b`{.Agda} は `mem-ord`{.Agda} により順序数なので、内側の帰納仮定 `IHB`{.Agda} が `A`{.Agda} と `b`{.Agda} を比較する。ゴール `A ∈ᵗ B`{.Agda} は零化命題なので、`rec♯`{.Agda} により三つの場合を一つずつ扱える。これが関数 `at`{.Agda} である。
<!--/-->

```agda
      fromB : Σ[ b ∶ S ] ((b ∈ᵗ B) × (b ∈ᵗ A → ⊥₀)) → A ∈ᵗ B
      fromB (b , (b∈B , ¬b∈A)) = rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) at
        (IHB b b∈B (mem-ord {A = B} ordB b b∈B))
        where
```

<!--en-->
If `A ∈ᵗ b`{.Agda}, then `A ∈ᵗ B`{.Agda}, because `b ∈ᵗ B`{.Agda} and the ordinal `B`{.Agda} is transitive. If `A ≡ b`{.Agda}, then `b ∈ᵗ B`{.Agda} transports to `A ∈ᵗ B`{.Agda}. The third alternative `b ∈ᵗ A`{.Agda} contradicts the hypothesis `¬b∈A`{.Agda}. Thus `A ∈ᵗ B`{.Agda} in every case.
<!--zh-->
若 `A ∈ᵗ b`{.Agda}，则因 `b ∈ᵗ B`{.Agda} 且序数 `B`{.Agda} 传递，得 `A ∈ᵗ B`{.Agda}。若 `A ≡ b`{.Agda}，则 `b ∈ᵗ B`{.Agda} 传输为 `A ∈ᵗ B`{.Agda}。第三种情形 `b ∈ᵗ A`{.Agda} 与假设 `¬b∈A`{.Agda} 矛盾。因此在每种情形下都有 `A ∈ᵗ B`{.Agda}。
<!--ja-->
`A ∈ᵗ b`{.Agda} なら、`b ∈ᵗ B`{.Agda} かつ順序数 `B`{.Agda} が推移的なので `A ∈ᵗ B`{.Agda} である。`A ≡ b`{.Agda} なら、`b ∈ᵗ B`{.Agda} を輸送して `A ∈ᵗ B`{.Agda} を得る。第三の場合 `b ∈ᵗ A`{.Agda} は仮定 `¬b∈A`{.Agda} に反する。したがってどの場合も `A ∈ᵗ B`{.Agda} である。
<!--/-->

```agda
        at : Tri A b → A ∈ᵗ B
        at (inl A∈b)       = ordB .fst A∈b b∈B
        at (inr (inl A≡b)) = subst (_∈ᵗ B) (sym A≡b) b∈B
        at (inr (inr b∈A)) = ⊥₀-rec (¬b∈A b∈A)
```

<!--en-->
The other case is symmetric. Let `a`{.Agda} be an element of `A`{.Agda} outside `B`{.Agda}. It is an ordinal by `mem-ord`{.Agda}, and the outer induction hypothesis `IHA`{.Agda}, applied to `a`{.Agda} and `B`{.Agda}, compares them. Again `rec♯`{.Agda} treats the alternatives one at a time, now to prove `B ∈ᵗ A`{.Agda}.
<!--zh-->
另一种情形是对称的。设 `a`{.Agda} 是 `A`{.Agda} 中在 `B`{.Agda} 之外的元素。由 `mem-ord`{.Agda}，它是序数，外层归纳假设 `IHA`{.Agda} 作用于 `a`{.Agda} 与 `B`{.Agda}，比较二者。`rec♯`{.Agda} 仍然逐个处理这些情形，这次是为了证明 `B ∈ᵗ A`{.Agda}。
<!--ja-->
もう一方の場合は対称的である。`a`{.Agda} を `A`{.Agda} の要素で `B`{.Agda} の外にあるものとする。`a`{.Agda} は `mem-ord`{.Agda} により順序数であり、外側の帰納仮定 `IHA`{.Agda} を `a`{.Agda} と `B`{.Agda} に適用して比較する。ここでも `rec♯`{.Agda} が場合を一つずつ扱い、今度は `B ∈ᵗ A`{.Agda} を示す。
<!--/-->

```agda
      fromA : Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀)) → B ∈ᵗ A
      fromA (a , (a∈A , ¬a∈B)) = rec♯ ((B ∈ˢ A) .fst) ((B ∈ˢ A) .snd) at
        (IHA a a∈A (mem-ord {A = A} ordA a a∈A) B ordB)
        where
```

<!--en-->
The alternative `a ∈ᵗ B`{.Agda} contradicts `¬a∈B`{.Agda}. If `a ≡ B`{.Agda}, then `a ∈ᵗ A`{.Agda} transports to `B ∈ᵗ A`{.Agda}. If `B ∈ᵗ a`{.Agda}, then `B ∈ᵗ A`{.Agda}, because `a ∈ᵗ A`{.Agda} and the ordinal `A`{.Agda} is transitive. Thus `B ∈ᵗ A`{.Agda} in every case.
<!--zh-->
情形 `a ∈ᵗ B`{.Agda} 与 `¬a∈B`{.Agda} 矛盾。若 `a ≡ B`{.Agda}，则 `a ∈ᵗ A`{.Agda} 传输为 `B ∈ᵗ A`{.Agda}。若 `B ∈ᵗ a`{.Agda}，则因 `a ∈ᵗ A`{.Agda} 且序数 `A`{.Agda} 传递，得 `B ∈ᵗ A`{.Agda}。因此在每种情形下都有 `B ∈ᵗ A`{.Agda}。
<!--ja-->
場合 `a ∈ᵗ B`{.Agda} は `¬a∈B`{.Agda} に反する。`a ≡ B`{.Agda} なら、`a ∈ᵗ A`{.Agda} を輸送して `B ∈ᵗ A`{.Agda} を得る。`B ∈ᵗ a`{.Agda} なら、`a ∈ᵗ A`{.Agda} かつ順序数 `A`{.Agda} が推移的なので `B ∈ᵗ A`{.Agda} である。したがってどの場合も `B ∈ᵗ A`{.Agda} である。
<!--/-->

```agda
        at : Tri a B → B ∈ᵗ A
        at (inl a∈B)       = ⊥₀-rec (¬a∈B a∈B)
        at (inr (inl a≡B)) = subst (_∈ᵗ A) a≡B a∈A
        at (inr (inr B∈a)) = ordA .fst B∈a a∈A
```

<!--en-->
## Recap

Of any two ordinals, one belongs to the other or the two are equal, as a sheaf existential (`ord-tri`{.Agda}). The proof is a double induction along membership, and its classical input is confined to `null→stable`{.Agda}, which yields `¬⊆ᵇ→witness`{.Agda}, and to `byCases`{.Agda}. Both come from null resizing, which is part of Ω♯-resizing, so no excluded middle is assumed outside the logic of null propositions.
<!--zh-->
## 小结

任意两个序数中，一个属于另一个，或者二者相等，这以层化存在量化陈述 (`ord-tri`{.Agda})。证明是沿成员关系的双重归纳，其中经典的输入只限于 `null→stable`{.Agda} (它给出 `¬⊆ᵇ→witness`{.Agda}) 与 `byCases`{.Agda}。二者都来自零化命题换级，后者是层化命题宇宙换级的一部分，所以在零化命题的逻辑之外没有假设任何排中律。
<!--ja-->
## まとめ

任意の二つの順序数について、一方が他方に属するか二つが等しい。これは層化存在量化で述べられる (`ord-tri`{.Agda})。証明は帰属関係に沿った二重帰納であり、古典的な入力は `null→stable`{.Agda} (これが `¬⊆ᵇ→witness`{.Agda} を与える) と `byCases`{.Agda} に限られる。どちらも零化命題リサイズから来るが、これは層化命題宇宙リサイズの一部なので、零化命題の論理の外では排中律を何も仮定していない。
<!--/-->
