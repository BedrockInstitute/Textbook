```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Locating ordinals in the constructible hierarchy
<!--zh-->
# 在可构造层级中定位序数
<!--ja-->
# 構成可能階層の中で順序数を位置付ける
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter locates the ordinals within the stages of the constructible hierarchy: an ordinal in a stage belongs to the stage's index (`ord∈Lset→∈`{.Agda}), and every ordinal appears at its [successor stage]{.term-intro #successor-stage} (`ord∈Lset-suc`{.Agda}). It also gives a bounded formula `φ-ord`{.Agda} that recognizes ordinals, and shows that every ordinal lies in the constructible universe (`isL-ord`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章确定序数在可构造层级各[层]{.term-ref #stage}中的位置：出现在某一[层]{.term-ref #stage}中的序数属于该[层]{.term-ref #stage}的索引 (`ord∈Lset→∈`{.Agda})，而每个序数都在它的[后继层]{.term-intro #successor-stage}中出现 (`ord∈Lset-suc`{.Agda})。本章还给出识别序数的有界公式 `φ-ord`{.Agda}，并证明每个序数都属于可构造宇宙 (`isL-ord`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は、順序数が構成可能階層の各段階のどこに現れるかを定める。段階に現れる順序数はその[段階の添字]{.term-ref #stage-index}に属し (`ord∈Lset→∈`{.Agda})、すべての順序数はその[後者の段階]{.term-intro #successor-stage}に現れる (`ord∈Lset-suc`{.Agda})。また順序数を認識する有界な論理式 `φ-ord`{.Agda} を与え、すべての順序数が構成可能宇宙に属すること (`isL-ord`{.Agda}) を示す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Ordinal.Stages {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∀̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-∧; δ-∀∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; extensionality; ∈-induction; ∈-irrefl; isProp∈ᵗ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( sucV; ∈sucV→; ∈sucV-inl; self∈sucV )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; isTransV; mem-ord; suc-ord )
open import V.Rank {ℓ} Ω♯r using ( rank; rank-upper; rank-ord; rank-fix )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )
open import L.Constructible {ℓ} Ω♯r
  using ( Lset; Lset-trans; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv; Lset-mono; Lset-in; Lset-out
        ; isL; Lset→isL )
```

<!--en-->
## Successors and the order of ordinals

The comparison `ord-tri`{.Agda} has three consequences that the rest of the chapter uses. Inclusion between ordinals gives membership in a successor. A successor is the next ordinal after its predecessor. And an ordinal that lies in the stage at its successor index lies in the stage at every ordinal above it.

We work in the structure `𝒮̃ᵥ`{.Agda} of the hierarchy, and write `x ∈ᵗ y`{.Agda} for the membership type.
<!--zh-->
## 后继与序数的次序

比较结果 `ord-tri`{.Agda} 有三个推论，本章其余部分都要用到。序数之间的包含给出属于后继。后继是其前驱之后的下一个序数。而在其后继索引处的[层]{.term-ref #stage}中的序数，也在比它更大的每个序数处的[层]{.term-ref #stage}中。

我们在累积层级的结构 `𝒮̃ᵥ`{.Agda} 中工作，并用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型。
<!--ja-->
## 後者と順序数の順序

比較 `ord-tri`{.Agda} には、本章の残りで使う三つの帰結がある。順序数どうしの包含は、後者への所属を与える。後者は前者の次の順序数である。そして、後者の添字における段階に属する順序数は、それより大きな各順序数における段階にも属する。

累積階層の構造 `𝒮̃ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書く。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
**Construction** (`∈-case`{.Agda} `≡-case`{.Agda})

- `∈-case`{.Agda} If `a ∈ᵗ b`{.Agda}, then `a ∈ᵗ sucV b`{.Agda}, because the successor contains the elements of its predecessor.
- `≡-case`{.Agda} If `a ≡ b`{.Agda}, then `a ∈ᵗ sucV b`{.Agda}, because `b`{.Agda} belongs to its own successor, by `self∈sucV`{.Agda}.
<!--zh-->
**构造** (`∈-case`{.Agda} `≡-case`{.Agda})

- `∈-case`{.Agda} 若 `a ∈ᵗ b`{.Agda}，则 `a ∈ᵗ sucV b`{.Agda}，因为后继含有其前驱的元素。
- `≡-case`{.Agda} 若 `a ≡ b`{.Agda}，则 `a ∈ᵗ sucV b`{.Agda}，因为由 `self∈sucV`{.Agda}，`b`{.Agda} 属于它自己的后继。
<!--ja-->
**構成** (`∈-case`{.Agda} `≡-case`{.Agda})

- `∈-case`{.Agda} `a ∈ᵗ b`{.Agda} ならば `a ∈ᵗ sucV b`{.Agda} である。後者は前者の要素を含むからである。
- `≡-case`{.Agda} `a ≡ b`{.Agda} ならば `a ∈ᵗ sucV b`{.Agda} である。`self∈sucV`{.Agda} により、`b`{.Agda} は自分自身の後者に属するからである。
<!--/-->

```agda
private
  ∈-case : (a b : S) → a ∈ᵗ b → a ∈ᵗ sucV b
  ∈-case a b a∈b = ∈sucV-inl a∈b

  ≡-case : (a b : S) → a ≡ b → a ∈ᵗ sucV b
  ≡-case a b a≡b = subst (_∈ᵗ sucV b) (sym a≡b) (self∈sucV b)
```

<!--en-->
**Lemma** (`wit-case`{.Agda}) If `a`{.Agda} is included in `b`{.Agda} and `b ∈ᵗ a`{.Agda}, then `a ∈ᵗ sucV b`{.Agda}. The hypotheses are contradictory: they give `b ∈ᵗ b`{.Agda}, which `∈-irrefl`{.Agda} refutes.
<!--zh-->
**引理** (`wit-case`{.Agda}) 若 `a`{.Agda} 包含于 `b`{.Agda} 且 `b ∈ᵗ a`{.Agda}，则 `a ∈ᵗ sucV b`{.Agda}。这些假设本身矛盾：它们给出 `b ∈ᵗ b`{.Agda}，而 `∈-irrefl`{.Agda} 反驳了这一点。
<!--ja-->
**補題** (`wit-case`{.Agda}) `a`{.Agda} が `b`{.Agda} に含まれ、かつ `b ∈ᵗ a`{.Agda} ならば、`a ∈ᵗ sucV b`{.Agda} である。仮定は矛盾している。`b ∈ᵗ b`{.Agda} が得られ、それを `∈-irrefl`{.Agda} が反駁する。
<!--/-->

```agda
  wit-case : (a b : S) → ((y : S) → y ∈ᵗ a → y ∈ᵗ b) → b ∈ᵗ a → a ∈ᵗ sucV b
  wit-case a b a⊆b b∈a = ⊥₀-rec (∈-irrefl b (a⊆b b b∈a))
```

<!--en-->
**Lemma** (`⊆→∈suc`{.Agda}) If `a`{.Agda} and `b`{.Agda} are ordinals and `a`{.Agda} is included in `b`{.Agda}, then `a ∈ᵗ sucV b`{.Agda}.
<!--zh-->
**引理** (`⊆→∈suc`{.Agda}) 若 `a`{.Agda} 与 `b`{.Agda} 是序数，且 `a`{.Agda} 包含于 `b`{.Agda}，则 `a ∈ᵗ sucV b`{.Agda}。
<!--ja-->
**補題** (`⊆→∈suc`{.Agda}) `a`{.Agda} と `b`{.Agda} が順序数で、`a`{.Agda} が `b`{.Agda} に含まれるなら、`a ∈ᵗ sucV b`{.Agda} である。
<!--/-->

```agda
⊆→∈suc : (a b : S) → IsOrd a → IsOrd b
       → ((y : S) → y ∈ᵗ a → y ∈ᵗ b) → a ∈ᵗ sucV b
```

<!--en-->
**Proof** The sheaf existential from `ord-tri`{.Agda} compares `a`{.Agda} with `b`{.Agda}. The goal is a membership, hence null, so `rec♯`{.Agda} lets us treat the three alternatives one at a time: `a ∈ᵗ b`{.Agda} is `∈-case`{.Agda}, `a ≡ b`{.Agda} is `≡-case`{.Agda}, and `b ∈ᵗ a`{.Agda} is `wit-case`{.Agda}.
<!--zh-->
**证明** `ord-tri`{.Agda} 给出的层化存在量化比较 `a`{.Agda} 与 `b`{.Agda}。目标是一个成员关系，所以是零化命题，`rec♯`{.Agda} 允许我们逐个处理三种情形：`a ∈ᵗ b`{.Agda} 用 `∈-case`{.Agda}，`a ≡ b`{.Agda} 用 `≡-case`{.Agda}，`b ∈ᵗ a`{.Agda} 用 `wit-case`{.Agda}。
<!--ja-->
**証明** `ord-tri`{.Agda} が与える層化存在量化が `a`{.Agda} と `b`{.Agda} を比較する。ゴールは帰属なので零化命題であり、`rec♯`{.Agda} により三つの場合を一つずつ扱える。`a ∈ᵗ b`{.Agda} は `∈-case`{.Agda}、`a ≡ b`{.Agda} は `≡-case`{.Agda}、`b ∈ᵗ a`{.Agda} は `wit-case`{.Agda} による。
<!--/-->

```agda
⊆→∈suc a b orda ordb a⊆b = rec♯ ((a ∈ˢ sucV b) .fst) ((a ∈ˢ sucV b) .snd)
  (⊎-rec (∈-case a b) (⊎-rec (≡-case a b) (wit-case a b a⊆b)))
  (ord-tri a orda b ordb)
```

<!--en-->
**Definition** (`Out`{.Agda}) For sets `β`{.Agda} and `α`{.Agda}, the type `Out β α`{.Agda} is the sum of `sucV β ∈ᵗ α`{.Agda} and `sucV β ≡ α`{.Agda}: the successor of `β`{.Agda} is below `α`{.Agda} or equal to it.
<!--zh-->
**定义** (`Out`{.Agda}) 对集合 `β`{.Agda} 与 `α`{.Agda}，类型 `Out β α`{.Agda} 是 `sucV β ∈ᵗ α`{.Agda} 与 `sucV β ≡ α`{.Agda} 的和：`β`{.Agda} 的后继在 `α`{.Agda} 之下，或者等于 `α`{.Agda}。
<!--ja-->
**定義** (`Out`{.Agda}) 集合 `β`{.Agda} と `α`{.Agda} について、型 `Out β α`{.Agda} は `sucV β ∈ᵗ α`{.Agda} と `sucV β ≡ α`{.Agda} の直和である。`β`{.Agda} の後者は `α`{.Agda} より下にあるか、`α`{.Agda} に等しい。
<!--/-->

```agda
private
  Out : S → S → Type (ℓ-suc ℓ)
  Out β α = (sucV β ∈ᵗ α) ⊎ (sucV β ≡ α)
```

<!--en-->
**Lemma** (`overshoot`{.Agda}) Let `α`{.Agda} be an ordinal with `β ∈ᵗ α`{.Agda}. Then `α ∈ᵗ sucV β`{.Agda} is absurd. Membership in the successor is a sheaf existential of two cases, by `∈sucV→`{.Agda}, and the empty proposition is null, so `rec♯`{.Agda} treats each. If `α ∈ᵗ β`{.Agda}, the transitivity of `α`{.Agda} with `β ∈ᵗ α`{.Agda} gives `α ∈ᵗ α`{.Agda}. If `α ≡ β`{.Agda}, then `β ∈ᵗ α`{.Agda} becomes `α ∈ᵗ α`{.Agda}. Both contradict `∈-irrefl`{.Agda}.
<!--zh-->
**引理** (`overshoot`{.Agda}) 设 `α`{.Agda} 是序数且 `β ∈ᵗ α`{.Agda}。则 `α ∈ᵗ sucV β`{.Agda} 不可能成立。属于后继是两种情形的层化存在量化，由 `∈sucV→`{.Agda} 给出；空命题是零化命题，所以 `rec♯`{.Agda} 逐个处理。若 `α ∈ᵗ β`{.Agda}，则 `α`{.Agda} 的传递性与 `β ∈ᵗ α`{.Agda} 给出 `α ∈ᵗ α`{.Agda}。若 `α ≡ β`{.Agda}，则 `β ∈ᵗ α`{.Agda} 变成 `α ∈ᵗ α`{.Agda}。二者都与 `∈-irrefl`{.Agda} 矛盾。
<!--ja-->
**補題** (`overshoot`{.Agda}) `α`{.Agda} を順序数とし、`β ∈ᵗ α`{.Agda} とする。このとき `α ∈ᵗ sucV β`{.Agda} は成り立たない。後者への所属は `∈sucV→`{.Agda} により二つの場合の層化存在量化であり、空命題は零化命題なので、`rec♯`{.Agda} がそれぞれを扱う。`α ∈ᵗ β`{.Agda} なら、`α`{.Agda} の推移性と `β ∈ᵗ α`{.Agda} から `α ∈ᵗ α`{.Agda} が得られる。`α ≡ β`{.Agda} なら、`β ∈ᵗ α`{.Agda} が `α ∈ᵗ α`{.Agda} になる。どちらも `∈-irrefl`{.Agda} に反する。
<!--/-->

```agda
  overshoot : (β α : S) → IsOrd α → β ∈ᵗ α → α ∈ᵗ sucV β → ⊥₀
  overshoot β α ordα β∈α α∈sβ = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ)
    (⊎-rec (λ α∈β → lift (∈-irrefl α (ordα .fst α∈β β∈α)))
           (λ α≡β → lift (∈-irrefl α (subst (_∈ᵗ α) (sym α≡β) β∈α))))
    (∈sucV→ α∈sβ) .lower
```

<!--en-->
**Lemma** (`suc∈or≡`{.Agda}) If `β`{.Agda} and `α`{.Agda} are ordinals with `β ∈ᵗ α`{.Agda}, then the successor of `β`{.Agda} is below `α`{.Agda} or equal to it, as a sheaf existential. There is no ordinal strictly between an ordinal and its successor.
<!--zh-->
**引理** (`suc∈or≡`{.Agda}) 若 `β`{.Agda} 与 `α`{.Agda} 是序数且 `β ∈ᵗ α`{.Agda}，则 `β`{.Agda} 的后继在 `α`{.Agda} 之下或等于 `α`{.Agda}，这以层化存在量化陈述。序数与其后继之间没有别的序数。
<!--ja-->
**補題** (`suc∈or≡`{.Agda}) `β`{.Agda} と `α`{.Agda} が順序数で `β ∈ᵗ α`{.Agda} ならば、`β`{.Agda} の後者は `α`{.Agda} より下にあるか `α`{.Agda} に等しい。これは層化存在量化で述べられる。順序数とその後者の間には、別の順序数がない。
<!--/-->

```agda
suc∈or≡ : (β α : S) → IsOrd β → IsOrd α → β ∈ᵗ α
        → ∥ (sucV β ∈ᵗ α) ⊎ (sucV β ≡ α) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The successor of an ordinal is an ordinal, by `suc-ord`{.Agda}, so `ord-tri`{.Agda} compares `sucV β`{.Agda} with `α`{.Agda}. The goal is null, so `rec♯`{.Agda} treats the alternatives in the function `go`{.Agda}.
<!--zh-->
**证明** 序数的后继是序数，由 `suc-ord`{.Agda}，所以 `ord-tri`{.Agda} 比较 `sucV β`{.Agda} 与 `α`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 在函数 `go`{.Agda} 中逐个处理这些情形。
<!--ja-->
**証明** 順序数の後者は順序数であり (`suc-ord`{.Agda})、`ord-tri`{.Agda} が `sucV β`{.Agda} と `α`{.Agda} を比較する。ゴールは零化命題なので、`rec♯`{.Agda} が関数 `go`{.Agda} の中で各場合を一つずつ扱う。
<!--/-->

```agda
suc∈or≡ β α ordβ ordα β∈α =
  rec♯ ∥ Out β α ∥♯ₚ[ ℓ ] (null∥∥♯ _) go (ord-tri (sucV β) (suc-ord ordβ) α ordα)
  where
```

<!--en-->
If `sucV β ∈ᵗ α`{.Agda} or `sucV β ≡ α`{.Agda}, that alternative is the answer. The remaining alternative `α ∈ᵗ sucV β`{.Agda} is refuted by `overshoot`{.Agda}.
<!--zh-->
若 `sucV β ∈ᵗ α`{.Agda} 或 `sucV β ≡ α`{.Agda}，该情形就是答案。其余的情形 `α ∈ᵗ sucV β`{.Agda} 被 `overshoot`{.Agda} 反驳。
<!--ja-->
`sucV β ∈ᵗ α`{.Agda} または `sucV β ≡ α`{.Agda} なら、その場合が答えである。残る場合 `α ∈ᵗ sucV β`{.Agda} は `overshoot`{.Agda} が反駁する。
<!--/-->

```agda
  go : Tri (sucV β) α → ∥ Out β α ∥♯[ ℓ ]
  go (inl s∈α)        = ∣ inl s∈α ∣♯
  go (inr (inl s≡α))  = ∣ inr s≡α ∣♯
  go (inr (inr α∈sβ)) = ⊥₀-rec (overshoot β α ordα β∈α α∈sβ)
```

<!--en-->
**Lemma** (`Lset-cumul`{.Agda}) Let `β ∈ᵗ α`{.Agda} be ordinals. If `β`{.Agda} lies in the stage `Lset (sucV β)`{.Agda}, then it lies in the stage `Lset α`{.Agda}.
<!--zh-->
**引理** (`Lset-cumul`{.Agda}) 设 `β ∈ᵗ α`{.Agda} 是序数。若 `β`{.Agda} 在[层]{.term-ref #stage} `Lset (sucV β)`{.Agda} 中，则它在[层]{.term-ref #stage} `Lset α`{.Agda} 中。
<!--ja-->
**補題** (`Lset-cumul`{.Agda}) `β ∈ᵗ α`{.Agda} を順序数とする。`β`{.Agda} が段階 `Lset (sucV β)`{.Agda} に属するなら、段階 `Lset α`{.Agda} にも属する。
<!--/-->

```agda
Lset-cumul : (β α : S) → IsOrd β → IsOrd α → β ∈ᵗ α
           → β ∈ᵗ Lset (sucV β) → β ∈ᵗ Lset α
```

<!--en-->
**Proof** By `suc∈or≡`{.Agda}, the successor of `β`{.Agda} is below `α`{.Agda} or equal to it, and the goal is null, so `rec♯`{.Agda} treats the two cases. If `sucV β ∈ᵗ α`{.Agda}, the stage `Lset (sucV β)`{.Agda} is included in `Lset α`{.Agda} by `Lset-mono`{.Agda}. If `sucV β ≡ α`{.Agda}, we rewrite the stage along the equation.
<!--zh-->
**证明** 由 `suc∈or≡`{.Agda}，`β`{.Agda} 的后继在 `α`{.Agda} 之下或等于 `α`{.Agda}，目标是零化命题，所以 `rec♯`{.Agda} 处理这两种情形。若 `sucV β ∈ᵗ α`{.Agda}，由 `Lset-mono`{.Agda}，[层]{.term-ref #stage} `Lset (sucV β)`{.Agda} 包含于 `Lset α`{.Agda}。若 `sucV β ≡ α`{.Agda}，则沿这个等式改写[层]{.term-ref #stage}。
<!--ja-->
**証明** `suc∈or≡`{.Agda} により、`β`{.Agda} の後者は `α`{.Agda} より下にあるか `α`{.Agda} に等しい。ゴールは零化命題なので、`rec♯`{.Agda} が二つの場合を扱う。`sucV β ∈ᵗ α`{.Agda} なら、`Lset-mono`{.Agda} により段階 `Lset (sucV β)`{.Agda} は `Lset α`{.Agda} に含まれる。`sucV β ≡ α`{.Agda} なら、等式に沿って段階を書き換える。
<!--/-->

```agda
Lset-cumul β α ordβ ordα β∈α β∈Lsβ =
  rec♯ ((β ∈ˢ Lset α) .fst) ((β ∈ˢ Lset α) .snd)
    (⊎-rec (λ s∈α → Lset-mono {α = α} {β = sucV β} s∈α {x = β} β∈Lsβ)
           (λ s≡α → subst (λ w → β ∈ᵗ Lset w) s≡α β∈Lsβ))
    (suc∈or≡ β α ordβ ordα β∈α)
```

<!--en-->
## Ordinals in a stage lie below its index

An ordinal that belongs to the stage `Lset α`{.Agda} is an element of `α`{.Agda}. The reason is rank: every element of the stage has rank in `α`{.Agda}, and an ordinal is its own rank.

**Lemma** (`rank-Lset`{.Agda}) Let `α`{.Agda} be an ordinal. Every element `x`{.Agda} of the stage `Lset α`{.Agda} has `rank x ∈ᵗ α`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}中的序数位于其索引之下

属于[层]{.term-ref #stage} `Lset α`{.Agda} 的序数是 `α`{.Agda} 的元素。原因在于秩：[层]{.term-ref #stage}的每个元素的秩都在 `α`{.Agda} 中，而序数的秩就是它自身。

**引理** (`rank-Lset`{.Agda}) 设 `α`{.Agda} 是序数。[层]{.term-ref #stage} `Lset α`{.Agda} 的每个元素 `x`{.Agda} 都满足 `rank x ∈ᵗ α`{.Agda}。
<!--ja-->
## 段階の中の順序数はその添字より下にある

段階 `Lset α`{.Agda} に属する順序数は `α`{.Agda} の要素である。理由は階数にある。段階の各要素の階数は `α`{.Agda} に属し、順序数の階数はそれ自身である。

**補題** (`rank-Lset`{.Agda}) `α`{.Agda} を順序数とする。段階 `Lset α`{.Agda} の各要素 `x`{.Agda} について `rank x ∈ᵗ α`{.Agda} である。
<!--/-->

```agda
rank-Lset : (α : S) → IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α
```

<!--en-->
**Proof** We induct along membership on `α`{.Agda}, proving the claim for all elements of the stage at once.
<!--zh-->
**证明** 对 `α`{.Agda} 沿成员关系归纳，一次性对[层]{.term-ref #stage}的所有元素证明这个命题。
<!--ja-->
**証明** `α`{.Agda} について帰属関係に沿って帰納し、段階のすべての要素についての主張を一度に示す。
<!--/-->

```agda
rank-Lset = ∈-induction Z nullZ step
  where
```

<!--en-->
The predicate `Z`{.Agda} states the claim for an ordinal `α`{.Agda}, and it is a proposition because each membership type is.
<!--zh-->
谓词 `Z`{.Agda} 对序数 `α`{.Agda} 陈述这个命题，它是命题，因为每个成员关系类型都是命题。
<!--ja-->
述語 `Z`{.Agda} は順序数 `α`{.Agda} についての主張を述べ、各帰属の型が命題なので、これは命題である。
<!--/-->

```agda
  Z : S → hProp (ℓ-suc ℓ)
  Z α = (IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α)
      , isPropΠ λ _ → isPropΠ λ x → isPropΠ λ _ → isProp∈ᵗ (rank x) α
```

<!--en-->
It is null, because its values are memberships, which are null propositions: the proposition `rank x ∈ˢ α`{.Agda} carries its own nullness proof, which absorbs a family over an irrefutable proposition.
<!--zh-->
它是零化的，因为它的取值是成员关系，而成员关系是零化命题：命题 `rank x ∈ˢ α`{.Agda} 自带零化性的证明，它吸收不可反驳命题上的族。
<!--ja-->
これは零化的である。値が帰属であり、帰属は零化命題だからである。命題 `rank x ∈ˢ α`{.Agda} は自身の零化性の証明をもち、それが反論不能な命題上の族を吸収する。
<!--/-->

```agda
  nullZ : (α : S) → isNull ℓ (Z α)
  nullZ α P d f o x r = (rank x ∈ˢ α) .snd P d λ p → f p o x r
```

<!--en-->
In the inductive step, let `α`{.Agda} be an ordinal and `x`{.Agda} an element of its stage. Assume the claim for every ordinal `β`{.Agda} with `β ∈ᵗ α`{.Agda}.
<!--zh-->
在归纳步中，设 `α`{.Agda} 是序数，`x`{.Agda} 是其[层]{.term-ref #stage}的元素。假设命题对每个满足 `β ∈ᵗ α`{.Agda} 的序数 `β`{.Agda} 成立。
<!--ja-->
帰納ステップでは、`α`{.Agda} を順序数、`x`{.Agda} をその段階の要素とする。`β ∈ᵗ α`{.Agda} を満たす各順序数 `β`{.Agda} について主張が成り立つと仮定する。
<!--/-->

```agda
  step : (α : S)
       → (∀ β → β ∈ᵗ α → IsOrd β → (x : S) → x ∈ᵗ Lset β → rank x ∈ᵗ β)
       → IsOrd α → (x : S) → x ∈ᵗ Lset α → rank x ∈ᵗ α
```

<!--en-->
By `Lset-out`{.Agda}, the element `x`{.Agda} lies in the definable subsets of an earlier stage `Lset β`{.Agda} with `β ∈ᵗ α`{.Agda}, as a sheaf existential. The goal is null, so `rec♯`{.Agda} lets us use such a `β`{.Agda}. This is the function `fromStage`{.Agda}.
<!--zh-->
由 `Lset-out`{.Agda}，元素 `x`{.Agda} 以层化存在量化的方式落在某个更早的[层]{.term-ref #stage} `Lset β`{.Agda} 的可定义子集中，其中 `β ∈ᵗ α`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 允许我们使用这样的 `β`{.Agda}。这就是函数 `fromStage`{.Agda}。
<!--ja-->
`Lset-out`{.Agda} により、要素 `x`{.Agda} は、層化存在量化の意味で、`β ∈ᵗ α`{.Agda} を満たすある早い段階 `Lset β`{.Agda} の定義可能部分集合に属する。ゴールは零化命題なので、`rec♯`{.Agda} によりそのような `β`{.Agda} を使える。これが関数 `fromStage`{.Agda} である。
<!--/-->

```agda
  step α IH ordα x x∈Lα =
    rec♯ ((rank x ∈ˢ α) .fst) ((rank x ∈ˢ α) .snd) fromStage (Lset-out α x x∈Lα)
    where
```

<!--en-->
Fix such a `β`{.Agda}. We bound the rank of `x`{.Agda} by `β`{.Agda}: the rank of `x`{.Agda} is included in `β`{.Agda}, hence belongs to the successor of `β`{.Agda}, hence belongs to `β`{.Agda} or equals it, and in both cases it belongs to `α`{.Agda}.
<!--zh-->
固定这样的 `β`{.Agda}。我们用 `β`{.Agda} 界住 `x`{.Agda} 的秩：`x`{.Agda} 的秩包含于 `β`{.Agda}，因而属于 `β`{.Agda} 的后继，因而属于 `β`{.Agda} 或等于 `β`{.Agda}，两种情形下它都属于 `α`{.Agda}。
<!--ja-->
そのような `β`{.Agda} を固定する。`x`{.Agda} の階数を `β`{.Agda} で抑える。`x`{.Agda} の階数は `β`{.Agda} に含まれ、したがって `β`{.Agda} の後者に属し、したがって `β`{.Agda} に属するか `β`{.Agda} に等しく、どちらの場合も `α`{.Agda} に属する。
<!--/-->

```agda
    fromStage : Σ[ β ∶ S ] ((β ∈ᵗ α) × (x ∈ᵗ 𝒟ₒ (Lset β))) → rank x ∈ᵗ α
    fromStage (β , β∈α , x∈𝒟ₒLβ) = rankx∈α
      where
```

<!--en-->
The ordinal `β`{.Agda} is an element of the ordinal `α`{.Agda}, so it is an ordinal by `mem-ord`{.Agda}. The set `x`{.Agda} is a definable subset of `Lset β`{.Agda}, and a definable subset is included in the set it is defined over, by `DefOf.Def∋⊆A`{.Agda}; this gives `x⊆Lβ`{.Agda}.
<!--zh-->
序数 `β`{.Agda} 是序数 `α`{.Agda} 的元素，所以由 `mem-ord`{.Agda} 它是序数。集合 `x`{.Agda} 是 `Lset β`{.Agda} 的可定义子集，而可定义子集包含于它所依附的集合，这是 `DefOf.Def∋⊆A`{.Agda}；由此得到 `x⊆Lβ`{.Agda}。
<!--ja-->
順序数 `β`{.Agda} は順序数 `α`{.Agda} の要素なので、`mem-ord`{.Agda} により順序数である。集合 `x`{.Agda} は `Lset β`{.Agda} の定義可能部分集合であり、定義可能部分集合はそれが定義された集合に含まれる (`DefOf.Def∋⊆A`{.Agda})。これが `x⊆Lβ`{.Agda} を与える。
<!--/-->

```agda
      ordβ : IsOrd β
      ordβ = mem-ord {A = α} ordα β β∈α
      x⊆Lβ : (y : S) → y ∈ᵗ x → y ∈ᵗ Lset β
      x⊆Lβ = DefOf.Def∋⊆A (Lset β) x (𝒟ₒ-inv (Lset β) x x∈𝒟ₒLβ)
```

<!--en-->
By the induction hypothesis at `β`{.Agda}, the rank of each element of `x`{.Agda} belongs to `β`{.Agda} (`ry∈β`{.Agda}). Then `rank-upper`{.Agda} gives the inclusion of `rank x`{.Agda} in `β`{.Agda} (`rankx⊆β`{.Agda}).
<!--zh-->
由 `β`{.Agda} 处的归纳假设，`x`{.Agda} 的每个元素的秩都属于 `β`{.Agda} (`ry∈β`{.Agda})。于是 `rank-upper`{.Agda} 给出 `rank x`{.Agda} 包含于 `β`{.Agda} (`rankx⊆β`{.Agda})。
<!--ja-->
`β`{.Agda} での帰納仮定により、`x`{.Agda} の各要素の階数は `β`{.Agda} に属する (`ry∈β`{.Agda})。すると `rank-upper`{.Agda} が `rank x`{.Agda} の `β`{.Agda} への包含を与える (`rankx⊆β`{.Agda})。
<!--/-->

```agda
      ry∈β : (y : S) → y ∈ᵗ x → rank y ∈ᵗ β
      ry∈β y y∈x = IH β β∈α ordβ y (x⊆Lβ y y∈x)
      rankx⊆β : (z : S) → z ∈ᵗ rank x → z ∈ᵗ β
      rankx⊆β = rank-upper x β ordβ ry∈β
```

<!--en-->
The rank of `x`{.Agda} is an ordinal, by `rank-ord`{.Agda}, so `⊆→∈suc`{.Agda} puts it in the successor of `β`{.Agda}. Membership in a successor is a sheaf existential of two cases. If `rank x ∈ᵗ β`{.Agda}, then `rank x ∈ᵗ α`{.Agda} by the transitivity of `α`{.Agda}, since `β ∈ᵗ α`{.Agda}. If `rank x ≡ β`{.Agda}, then `β ∈ᵗ α`{.Agda} transports along the equation. Thus `rank x ∈ᵗ α`{.Agda} in both cases.
<!--zh-->
由 `rank-ord`{.Agda}，`x`{.Agda} 的秩是序数，所以 `⊆→∈suc`{.Agda} 把它放进 `β`{.Agda} 的后继。属于后继是两种情形的层化存在量化。若 `rank x ∈ᵗ β`{.Agda}，则因 `β ∈ᵗ α`{.Agda}，由 `α`{.Agda} 的传递性得 `rank x ∈ᵗ α`{.Agda}。若 `rank x ≡ β`{.Agda}，则 `β ∈ᵗ α`{.Agda} 沿等式传输。因此两种情形下都有 `rank x ∈ᵗ α`{.Agda}。
<!--ja-->
`rank-ord`{.Agda} により `x`{.Agda} の階数は順序数なので、`⊆→∈suc`{.Agda} がそれを `β`{.Agda} の後者に入れる。後者への所属は二つの場合の層化存在量化である。`rank x ∈ᵗ β`{.Agda} なら、`β ∈ᵗ α`{.Agda} と `α`{.Agda} の推移性から `rank x ∈ᵗ α`{.Agda} である。`rank x ≡ β`{.Agda} なら、`β ∈ᵗ α`{.Agda} を等式に沿って輸送する。したがってどちらの場合も `rank x ∈ᵗ α`{.Agda} である。
<!--/-->

```agda
      rankx∈α : rank x ∈ᵗ α
      rankx∈α = rec♯ ((rank x ∈ˢ α) .fst) ((rank x ∈ˢ α) .snd)
        (⊎-rec (λ rx∈β → ordα .fst rx∈β β∈α)
               (λ rx≡β → subst (_∈ᵗ α) (sym rx≡β) β∈α))
        (∈sucV→ (⊆→∈suc (rank x) β (rank-ord x) ordβ rankx⊆β))
```

<!--en-->
**Theorem** (`ord∈Lset→∈`{.Agda}) If an ordinal `x`{.Agda} belongs to the stage `Lset α`{.Agda} of an ordinal `α`{.Agda}, then `x ∈ᵗ α`{.Agda}. By `rank-Lset`{.Agda}, the rank of `x`{.Agda} belongs to `α`{.Agda}, and by `rank-fix`{.Agda} the rank of the ordinal `x`{.Agda} is `x`{.Agda}.
<!--zh-->
**定理** (`ord∈Lset→∈`{.Agda}) 若序数 `x`{.Agda} 属于序数 `α`{.Agda} 的[层]{.term-ref #stage} `Lset α`{.Agda}，则 `x ∈ᵗ α`{.Agda}。由 `rank-Lset`{.Agda}，`x`{.Agda} 的秩属于 `α`{.Agda}；由 `rank-fix`{.Agda}，序数 `x`{.Agda} 的秩就是 `x`{.Agda}。
<!--ja-->
**定理** (`ord∈Lset→∈`{.Agda}) 順序数 `x`{.Agda} が順序数 `α`{.Agda} の段階 `Lset α`{.Agda} に属するなら、`x ∈ᵗ α`{.Agda} である。`rank-Lset`{.Agda} により `x`{.Agda} の階数は `α`{.Agda} に属し、`rank-fix`{.Agda} により順序数 `x`{.Agda} の階数は `x`{.Agda} である。
<!--/-->

```agda
ord∈Lset→∈ : (α : S) → IsOrd α → (x : S) → IsOrd x → x ∈ᵗ Lset α → x ∈ᵗ α
ord∈Lset→∈ α ordα x ordx x∈Lα =
  subst (_∈ᵗ α) (rank-fix x ordx) (rank-Lset α ordα x x∈Lα)
```

<!--en-->
## A bounded formula for ordinals

Being an ordinal can be said by a formula whose quantifiers range over elements of elements: a set is transitive, and each of its elements is transitive. Such a formula uses only bounded quantifiers, so its truth in a transitive stage agrees with its truth in the whole hierarchy.

**Definition** (`φ-ord`{.Agda}) For every type `K`{.Agda} of constants, the formula `φ-ord`{.Agda} has one free variable, the candidate set.
<!--zh-->
## 识别序数的有界公式

「是序数」可以用一个公式来说，它的量词只在元素的元素之间取值：集合是传递的，且它的每个元素都是传递的。这样的公式只用有界量词，所以它在传递的[层]{.term-ref #stage}中的真假与它在整个累积层级中的真假一致。

**定义** (`φ-ord`{.Agda}) 对每个常元类型 `K`{.Agda}，公式 `φ-ord`{.Agda} 有一个自由变元，即待检验的集合。
<!--ja-->
## 順序数を認識する有界な論理式

順序数であることは、量化子が要素の要素の範囲を動く論理式で述べられる。集合が推移的であり、その各要素も推移的であることである。このような論理式は有界量化子だけを使うので、推移的な段階の中での真偽は、累積階層全体での真偽と一致する。

**定義** (`φ-ord`{.Agda}) 定数の任意の型 `K`{.Agda} について、論理式 `φ-ord`{.Agda} は自由変数を一つもち、それが検査される集合である。
<!--/-->

```agda
φ-ord : ∀ {ℓk} {K : Type ℓk} → Formula K 1
```

<!--en-->
The first conjunct says that every element of an element of the candidate is an element of the candidate. The second says that every element of the candidate is transitive: an element of an element of an element is an element of the middle one.
<!--zh-->
第一个合取支说：待检验集合的元素的元素仍是它的元素。第二个说：待检验集合的每个元素都是传递的，即元素的元素的元素是中间那个元素的元素。
<!--ja-->
第一の連言肢は、検査される集合の要素の要素がその集合の要素であることを述べる。第二の連言肢は、検査される集合の各要素が推移的であること、すなわち要素の要素の要素が中間の要素の要素であることを述べる。
<!--/-->

```agda
φ-ord =
  (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero)))))
  ∧̇
  (∀̇∈ (var zero)
    (∀̇∈ (var zero) (∀̇∈ (var zero) (var zero ∈̇ var (suc (suc zero))))))
```

<!--en-->
**Lemma** (`φ-ord-Δ₀`{.Agda}) The formula `φ-ord`{.Agda} is Δ₀. It is a conjunction of bounded universal quantifications over atomic membership statements, and `δ-∧`{.Agda}, `δ-∀∈`{.Agda} and `δ-∈`{.Agda} record exactly this.
<!--zh-->
**引理** (`φ-ord-Δ₀`{.Agda}) 公式 `φ-ord`{.Agda} 是 Δ₀ 的。它是对原子成员关系陈述的有界全称量化的合取，`δ-∧`{.Agda}、`δ-∀∈`{.Agda} 与 `δ-∈`{.Agda} 恰好记录了这一点。
<!--ja-->
**補題** (`φ-ord-Δ₀`{.Agda}) 論理式 `φ-ord`{.Agda} は Δ₀ である。これは原子的な帰属の主張に対する有界全称量化の連言であり、`δ-∧`{.Agda}、`δ-∀∈`{.Agda}、`δ-∈`{.Agda} がまさにそれを記録する。
<!--/-->

```agda
φ-ord-Δ₀ : ∀ {ℓk} {K : Type ℓk} → Δ₀ (φ-ord {K = K})
φ-ord-Δ₀ = δ-∧ (δ-∀∈ (δ-∀∈ δ-∈)) (δ-∀∈ (δ-∀∈ (δ-∀∈ δ-∈)))
```

<!--en-->
## The ordinals of a stage are definable in it

If every element of an ordinal `α`{.Agda} lies in the stage `Lset α`{.Agda}, then `α`{.Agda} is a definable subset of that stage: it is the set of the ordinals in the stage, defined by `φ-ord`{.Agda}. This is what will put `α`{.Agda} into the next stage.

The module below fixes an ordinal `α`{.Agda}. We write `A`{.Agda} for the stage `Lset α`{.Agda}. The module `DefOf`{.Agda} supplies its definable subsets, and the stage is transitive, which makes the absoluteness of Δ₀ formulas available.
<!--zh-->
## [层]{.term-ref #stage}的序数在[层]{.term-ref #stage}内可定义

若序数 `α`{.Agda} 的每个元素都在[层]{.term-ref #stage} `Lset α`{.Agda} 中，则 `α`{.Agda} 是该[层]{.term-ref #stage}的可定义子集：它是该[层]{.term-ref #stage}中的序数所组成的集合，由 `φ-ord`{.Agda} 定义。这正是把 `α`{.Agda} 放进下一[层]{.term-ref #stage}的依据。

下面的模块固定一个序数 `α`{.Agda}。我们把[层]{.term-ref #stage} `Lset α`{.Agda} 记作 `A`{.Agda}。模块 `DefOf`{.Agda} 提供它的可定义子集，而这个[层]{.term-ref #stage}是传递的，于是 Δ₀ 公式的绝对性可以使用。
<!--ja-->
## 段階の順序数はその段階の中で定義可能である

順序数 `α`{.Agda} の各要素が段階 `Lset α`{.Agda} に属するなら、`α`{.Agda} はその段階の定義可能部分集合である。それは段階の中の順序数からなる集合であり、`φ-ord`{.Agda} で定義される。これが `α`{.Agda} を次の段階に入れる根拠になる。

次のモジュールは順序数 `α`{.Agda} を固定する。段階 `Lset α`{.Agda} を `A`{.Agda} と書く。モジュール `DefOf`{.Agda} がその定義可能部分集合を与え、段階は推移的なので、Δ₀ 論理式の絶対性が使える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module OrdAt (α : S) (ordα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    A : S
    A = Lset α
```

<!--en-->
The module `DefA`{.Agda} is the definability of the stage `A`{.Agda}. Its refinement `RefA`{.Agda}, by the transitivity `Lset-trans α`{.Agda} of the stage, adds absoluteness, and we open its satisfaction relation `_⊨ᵛ_`{.Agda} in the whole hierarchy.
<!--zh-->
模块 `DefA`{.Agda} 是[层]{.term-ref #stage} `A`{.Agda} 的可定义性。它的精化 `RefA`{.Agda} 利用[层]{.term-ref #stage}的传递性 `Lset-trans α`{.Agda} 加入绝对性，我们打开它在整个累积层级中的满足关系 `_⊨ᵛ_`{.Agda}。
<!--ja-->
モジュール `DefA`{.Agda} は段階 `A`{.Agda} の定義可能性である。その精密化 `RefA`{.Agda} は、段階の推移性 `Lset-trans α`{.Agda} によって絶対性を加え、累積階層全体での充足関係 `_⊨ᵛ_`{.Agda} を開く。
<!--/-->

```agda
    module DefA = DefOf A
    module RefA = DefA.Refine (Lset-trans α)
    open RefA.Abs using ( _⊨ᵛ_ )
```

<!--en-->
The formula `φ`{.Agda} is `φ-ord`{.Agda}, with the elements of the stage as constants.
<!--zh-->
公式 `φ`{.Agda} 就是 `φ-ord`{.Agda}，以[层]{.term-ref #stage}的元素为常元。
<!--ja-->
論理式 `φ`{.Agda} は `φ-ord`{.Agda} であり、段階の要素を定数とする。
<!--/-->

```agda
    φ : Formula ⟪ A ⟫ 1
    φ = φ-ord {K = ⟪ A ⟫}
```

<!--en-->
**Lemma** (`⊨ᵛ→ord`{.Agda}) If the element of the stage indexed by `m`{.Agda} satisfies `φ`{.Agda} in the hierarchy, then it is an ordinal.
<!--zh-->
**引理** (`⊨ᵛ→ord`{.Agda}) 若[层]{.term-ref #stage}中下标为 `m`{.Agda} 的元素在累积层级中满足 `φ`{.Agda}，则它是序数。
<!--ja-->
**補題** (`⊨ᵛ→ord`{.Agda}) [段階の添字]{.term-ref #stage-index} `m`{.Agda} の要素が累積階層で `φ`{.Agda} を満たすなら、それは順序数である。
<!--/-->

```agda
  ⊨ᵛ→ord : (m : ⟪ A ⟫) → ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
         → IsOrd (⟪ A ⟫↪ m)
```

<!--en-->
**Proof** Unfolding satisfaction of the conjunction, `sat`{.Agda} is a pair. Its two components are the two conjuncts of `φ-ord`{.Agda} as statements about the hierarchy, and they are the two components of being an ordinal.
<!--zh-->
**证明** 展开合取的满足关系，`sat`{.Agda} 是一个序对。它的两个分量是 `φ-ord`{.Agda} 的两个合取支作为关于累积层级的陈述，也正是「是序数」的两个分量。
<!--ja-->
**証明** 連言の充足を展開すると、`sat`{.Agda} は対である。その二つの成分は `φ-ord`{.Agda} の二つの連言肢を累積階層についての主張として読んだものであり、順序数であることの二つの成分にあたる。
<!--/-->

```agda
  ⊨ᵛ→ord m sat = transB , memTransB
    where
```

<!--en-->
The first component is the transitivity of the element `⟪ A ⟫↪ m`{.Agda}. The second, applied to an element `x`{.Agda} of it, is the transitivity of `x`{.Agda}.
<!--zh-->
第一个分量是元素 `⟪ A ⟫↪ m`{.Agda} 的传递性。第二个分量作用于它的元素 `x`{.Agda}，就是 `x`{.Agda} 的传递性。
<!--ja-->
第一の成分は要素 `⟪ A ⟫↪ m`{.Agda} の推移性である。第二の成分をその要素 `x`{.Agda} に適用すれば、`x`{.Agda} の推移性になる。
<!--/-->

```agda
    transB : isTransV (⟪ A ⟫↪ m)
    transB {x} {y} y∈x x∈B = sat .fst x x∈B y y∈x
    memTransB : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → isTransV x
    memTransB x x∈B {y} {z} z∈y y∈x = sat .snd x x∈B y y∈x z z∈y
```

<!--en-->
**Lemma** (`ord→⊨ᵛ`{.Agda}) Conversely, if the element indexed by `m`{.Agda} is an ordinal, then it satisfies `φ`{.Agda} in the hierarchy.
<!--zh-->
**引理** (`ord→⊨ᵛ`{.Agda}) 反之，若下标为 `m`{.Agda} 的元素是序数，则它在累积层级中满足 `φ`{.Agda}。
<!--ja-->
**補題** (`ord→⊨ᵛ`{.Agda}) 逆に、添字 `m`{.Agda} の要素が順序数なら、それは累積階層で `φ`{.Agda} を満たす。
<!--/-->

```agda
  ord→⊨ᵛ : (m : ⟪ A ⟫) → IsOrd (⟪ A ⟫↪ m)
         → ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
```

<!--en-->
**Proof** The satisfaction of `φ-ord`{.Agda} is again a pair. We build it from the two components of the ordinal: the transitivity of the element gives `c1`{.Agda}, and the transitivity of its elements gives `c2`{.Agda}.
<!--zh-->
**证明** `φ-ord`{.Agda} 的满足关系同样是一个序对。我们用序数的两个分量来构造它：元素本身的传递性给出 `c1`{.Agda}，它的元素的传递性给出 `c2`{.Agda}。
<!--ja-->
**証明** `φ-ord`{.Agda} の充足もやはり対である。順序数の二つの成分からそれを作る。要素自身の推移性が `c1`{.Agda} を、その要素の推移性が `c2`{.Agda} を与える。
<!--/-->

```agda
  ord→⊨ᵛ m ord = c1 , c2
    where
```

<!--en-->
The component `c1`{.Agda} is the transitivity of the element, and `c2`{.Agda} is the transitivity of each of its elements, both read as bounded statements.
<!--zh-->
分量 `c1`{.Agda} 是元素本身的传递性，`c2`{.Agda} 是它的每个元素的传递性，二者都读作有界陈述。
<!--ja-->
成分 `c1`{.Agda} は要素自身の推移性、`c2`{.Agda} はその各要素の推移性であり、どちらも有界な主張として読まれる。
<!--/-->

```agda
    c1 : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → (y : S) → y ∈ᵗ x → y ∈ᵗ ⟪ A ⟫↪ m
    c1 x x∈B y y∈x = ord .fst y∈x x∈B
    c2 : (x : S) → x ∈ᵗ ⟪ A ⟫↪ m → (y : S) → y ∈ᵗ x
       → (z : S) → z ∈ᵗ y → z ∈ᵗ x
    c2 x x∈B y y∈x z z∈y = ord .snd x x∈B z∈y y∈x
```

<!--en-->
**Lemma** (`defSet-φ-ord`{.Agda}) If every element of `α`{.Agda} lies in `A`{.Agda}, then the subset of `A`{.Agda} defined by `φ`{.Agda} is `α`{.Agda}.
<!--zh-->
**引理** (`defSet-φ-ord`{.Agda}) 若 `α`{.Agda} 的每个元素都在 `A`{.Agda} 中，则 `A`{.Agda} 中由 `φ`{.Agda} 定义的子集就是 `α`{.Agda}。
<!--ja-->
**補題** (`defSet-φ-ord`{.Agda}) `α`{.Agda} の各要素が `A`{.Agda} に属するなら、`A`{.Agda} の中で `φ`{.Agda} によって定義される部分集合は `α`{.Agda} である。
<!--/-->

```agda
  defSet-φ-ord : ((β : S) → β ∈ᵗ α → β ∈ᵗ A) → DefA.defSet φ ≡ α
```

<!--en-->
**Proof** By `extensionality`{.Agda}, it suffices to show the two inclusions `sub₁`{.Agda} and `sub₂`{.Agda}.
<!--zh-->
**证明** 由 `extensionality`{.Agda}，只需证明两个包含关系 `sub₁`{.Agda} 与 `sub₂`{.Agda}。
<!--ja-->
**証明** `extensionality`{.Agda} により、二つの包含 `sub₁`{.Agda} と `sub₂`{.Agda} を示せば十分である。
<!--/-->

```agda
  defSet-φ-ord α⊆A = extensionality (DefA.defSet φ) α sub₁ sub₂
    where
```

<!--en-->
Let `y`{.Agda} belong to the defined subset. We show that `y`{.Agda} is an ordinal in the stage, and then `ord∈Lset→∈`{.Agda} puts `y`{.Agda} in `α`{.Agda}.
<!--zh-->
设 `y`{.Agda} 属于被定义的子集。我们证明 `y`{.Agda} 是[层]{.term-ref #stage}中的序数，然后 `ord∈Lset→∈`{.Agda} 把 `y`{.Agda} 放进 `α`{.Agda}。
<!--ja-->
`y`{.Agda} が定義された部分集合に属するとする。`y`{.Agda} が段階の中の順序数であることを示せば、`ord∈Lset→∈`{.Agda} が `y`{.Agda} を `α`{.Agda} に入れる。
<!--/-->

```agda
    sub₁ : (y : S) → y ∈ᵗ DefA.defSet φ → y ∈ᵗ α
    sub₁ y y∈def = ord∈Lset→∈ α ordα y ordy y∈A
      where
```

<!--en-->
A definable subset of `A`{.Agda} is included in `A`{.Agda}, by `DefA.defSet⊆A`{.Agda}, so `y ∈ᵗ A`{.Agda}. Its membership in the stage supplies an index `m`{.Agda}, by `∈-asFiber`{.Agda}.
<!--zh-->
`A`{.Agda} 的可定义子集包含于 `A`{.Agda}，这是 `DefA.defSet⊆A`{.Agda}，所以 `y ∈ᵗ A`{.Agda}。由 `∈-asFiber`{.Agda}，它在[层]{.term-ref #stage}中的成员关系给出下标 `m`{.Agda}。
<!--ja-->
`A`{.Agda} の定義可能部分集合は `A`{.Agda} に含まれ (`DefA.defSet⊆A`{.Agda})、したがって `y ∈ᵗ A`{.Agda} である。段階への所属は、`∈-asFiber`{.Agda} により、添字 `m`{.Agda} を与える。
<!--/-->

```agda
      y∈A : y ∈ᵗ A
      y∈A = DefA.defSet⊆A φ y y∈def
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
```

<!--en-->
The same fibre gives a path `q`{.Agda} from the `m`{.Agda}-th element to `y`{.Agda}. Transport along `q`{.Agda} shows that the `m`{.Agda}-th element belongs to the defined subset. By absoluteness, `RefA.abs-defSet`{.Agda} with `φ-ord-Δ₀`{.Agda}, this means that it satisfies `φ`{.Agda} in the whole hierarchy. This is `sat`{.Agda}.
<!--zh-->
同一个纤维还给出从第 `m`{.Agda} 个元素到 `y`{.Agda} 的路径 `q`{.Agda}。沿 `q`{.Agda} 传输表明第 `m`{.Agda} 个元素属于被定义的子集。由绝对性，即 `RefA.abs-defSet`{.Agda} 配合 `φ-ord-Δ₀`{.Agda}，这意味着它在整个累积层级中满足 `φ`{.Agda}。这就是 `sat`{.Agda}。
<!--ja-->
同じファイバーが、`m`{.Agda} 番目の要素から `y`{.Agda} へのパス `q`{.Agda} も与える。`q`{.Agda} に沿って輸送すると、`m`{.Agda} 番目の要素が定義された部分集合に属することが分かる。絶対性、すなわち `RefA.abs-defSet`{.Agda} と `φ-ord-Δ₀`{.Agda} により、これはそれが累積階層全体で `φ`{.Agda} を満たすことを意味する。これが `sat`{.Agda} である。
<!--/-->

```agda
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
      sat : ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
      sat = subst ⟨_⟩♯ (RefA.abs-defSet φ φ-ord-Δ₀ m)
              (subst (_∈ᵗ DefA.defSet φ) (sym q) y∈def)
```

<!--en-->
By `⊨ᵛ→ord`{.Agda}, the `m`{.Agda}-th element is an ordinal, and so is `y`{.Agda}, after transport along `q`{.Agda}.
<!--zh-->
由 `⊨ᵛ→ord`{.Agda}，第 `m`{.Agda} 个元素是序数，沿 `q`{.Agda} 传输后 `y`{.Agda} 也是序数。
<!--ja-->
`⊨ᵛ→ord`{.Agda} により `m`{.Agda} 番目の要素は順序数であり、`q`{.Agda} に沿って輸送すれば `y`{.Agda} も順序数である。
<!--/-->

```agda
      ordy : IsOrd y
      ordy = subst IsOrd q (⊨ᵛ→ord m sat)
```

<!--en-->
Conversely, let `y ∈ᵗ α`{.Agda}. We show that `y`{.Agda} belongs to the defined subset, by satisfying the formula.
<!--zh-->
反之，设 `y ∈ᵗ α`{.Agda}。我们通过满足公式来证明 `y`{.Agda} 属于被定义的子集。
<!--ja-->
逆に `y ∈ᵗ α`{.Agda} とする。論理式を満たすことで、`y`{.Agda} が定義された部分集合に属することを示す。
<!--/-->

```agda
    sub₂ : (y : S) → y ∈ᵗ α → y ∈ᵗ DefA.defSet φ
    sub₂ y y∈α = subst (_∈ᵗ DefA.defSet φ) q
      (subst ⟨_⟩♯ (sym (RefA.abs-defSet φ φ-ord-Δ₀ m)) sat)
      where
```

<!--en-->
The element `y`{.Agda} is an ordinal, by `mem-ord`{.Agda} (`ordy`{.Agda}), and it lies in `A`{.Agda} by the hypothesis `α⊆A`{.Agda} (`y∈A`{.Agda}).
<!--zh-->
元素 `y`{.Agda} 由 `mem-ord`{.Agda} 是序数 (`ordy`{.Agda})，并且由假设 `α⊆A`{.Agda} 在 `A`{.Agda} 中 (`y∈A`{.Agda})。
<!--ja-->
要素 `y`{.Agda} は `mem-ord`{.Agda} により順序数であり (`ordy`{.Agda})、仮定 `α⊆A`{.Agda} により `A`{.Agda} に属する (`y∈A`{.Agda})。
<!--/-->

```agda
      ordy : IsOrd y
      ordy = mem-ord {A = α} ordα y y∈α
      y∈A : y ∈ᵗ A
      y∈A = α⊆A y y∈α
```

<!--en-->
As before, the membership in the stage supplies an index `m`{.Agda} and a path `q`{.Agda}.
<!--zh-->
和前面一样，在[层]{.term-ref #stage}中的成员关系给出下标 `m`{.Agda} 与路径 `q`{.Agda}。
<!--ja-->
先ほどと同様に、段階への所属が添字 `m`{.Agda} とパス `q`{.Agda} を与える。
<!--/-->

```agda
      m : ⟪ A ⟫
      m = ∈-asFiber y∈A .fst
      q : ⟪ A ⟫↪ m ≡ y
      q = ∈-asFiber y∈A .snd
```

<!--en-->
The `m`{.Agda}-th element is an ordinal, so `ord→⊨ᵛ`{.Agda} gives `sat`{.Agda}: it satisfies `φ`{.Agda} in the hierarchy. By absoluteness this is membership in the defined subset, and transport along `q`{.Agda} turns it into `y`{.Agda}.
<!--zh-->
第 `m`{.Agda} 个元素是序数，所以 `ord→⊨ᵛ`{.Agda} 给出 `sat`{.Agda}：它在累积层级中满足 `φ`{.Agda}。由绝对性这就是属于被定义的子集，沿 `q`{.Agda} 传输后得到 `y`{.Agda} 的情形。
<!--ja-->
`m`{.Agda} 番目の要素は順序数なので、`ord→⊨ᵛ`{.Agda} が `sat`{.Agda} を与える。それは累積階層で `φ`{.Agda} を満たす。絶対性によりこれは定義された部分集合への所属であり、`q`{.Agda} に沿った輸送で `y`{.Agda} についての主張になる。
<!--/-->

```agda
      sat : ⟨ (⟪ A ⟫↪ m ∷ []) ⊨ᵛ (mapFo DefA.ι φ) ⟩♯
      sat = ord→⊨ᵛ m (subst IsOrd (sym q) ordy)
```

</div>
</details>

<!--en-->
## Every ordinal appears at its successor stage

The stage `Lset (sucV α)`{.Agda} consists of the definable subsets of `Lset α`{.Agda}. An ordinal `α`{.Agda} belongs to it as soon as `α`{.Agda} is definable over `Lset α`{.Agda}, and `defSet-φ-ord`{.Agda} shows that it is, provided `α`{.Agda} is included in `Lset α`{.Agda}. That inclusion comes from induction: each `β ∈ᵗ α`{.Agda} lies in `Lset (sucV β)`{.Agda} by hypothesis, hence in `Lset α`{.Agda} by `Lset-cumul`{.Agda}.

**Lemma** (`𝒟ₒ→Lset-suc`{.Agda}) An element of the definable subsets of `Lset α`{.Agda} lies in the next stage, `Lset (sucV α)`{.Agda}. This is `Lset-in`{.Agda} with the index `α ∈ᵗ sucV α`{.Agda}.
<!--zh-->
## 每个序数都出现在其后继层中

[层]{.term-ref #stage} `Lset (sucV α)`{.Agda} 由 `Lset α`{.Agda} 的可定义子集组成。序数 `α`{.Agda} 只要在 `Lset α`{.Agda} 上可定义，就属于它；而只要 `α`{.Agda} 包含于 `Lset α`{.Agda}，`defSet-φ-ord`{.Agda} 就表明 `α`{.Agda} 确实可定义。这个包含来自归纳：每个 `β ∈ᵗ α`{.Agda} 由假设在 `Lset (sucV β)`{.Agda} 中，因而由 `Lset-cumul`{.Agda} 在 `Lset α`{.Agda} 中。

**引理** (`𝒟ₒ→Lset-suc`{.Agda}) `Lset α`{.Agda} 的可定义子集中的元素落在下一[层]{.term-ref #stage} `Lset (sucV α)`{.Agda} 中。这是以 `α ∈ᵗ sucV α`{.Agda} 为下标的 `Lset-in`{.Agda}。
<!--ja-->
## すべての順序数はその後者の段階に現れる

段階 `Lset (sucV α)`{.Agda} は `Lset α`{.Agda} の定義可能部分集合からなる。順序数 `α`{.Agda} は、`Lset α`{.Agda} の上で定義可能であればこの段階に属し、`α`{.Agda} が `Lset α`{.Agda} に含まれるなら、`defSet-φ-ord`{.Agda} がそれを保証する。この包含は帰納から来る。各 `β ∈ᵗ α`{.Agda} は仮定により `Lset (sucV β)`{.Agda} に属し、したがって `Lset-cumul`{.Agda} により `Lset α`{.Agda} に属する。

**補題** (`𝒟ₒ→Lset-suc`{.Agda}) `Lset α`{.Agda} の定義可能部分集合の要素は、次の段階 `Lset (sucV α)`{.Agda} に属する。これは添字 `α ∈ᵗ sucV α`{.Agda} による `Lset-in`{.Agda} である。
<!--/-->

```agda
private
  𝒟ₒ→Lset-suc : (α : S) → α ∈ᵗ 𝒟ₒ (Lset α) → α ∈ᵗ Lset (sucV α)
  𝒟ₒ→Lset-suc α α∈𝒟ₒ = Lset-in (sucV α) α α (self∈sucV α) α∈𝒟ₒ
```

<!--en-->
**Theorem** (`ord∈Lset-suc`{.Agda}) Every ordinal `α`{.Agda} belongs to the stage `Lset (sucV α)`{.Agda}.
<!--zh-->
**定理** (`ord∈Lset-suc`{.Agda}) 每个序数 `α`{.Agda} 都属于[层]{.term-ref #stage} `Lset (sucV α)`{.Agda}。
<!--ja-->
**定理** (`ord∈Lset-suc`{.Agda}) すべての順序数 `α`{.Agda} は段階 `Lset (sucV α)`{.Agda} に属する。
<!--/-->

```agda
ord∈Lset-suc : (α : S) → IsOrd α → α ∈ᵗ Lset (sucV α)
```

<!--en-->
**Proof** We induct along membership on `α`{.Agda}, on the claim that an ordinal belongs to the stage at its successor.
<!--zh-->
**证明** 对 `α`{.Agda} 沿成员关系归纳，所证的命题是：序数属于其后继处的[层]{.term-ref #stage}。
<!--ja-->
**証明** `α`{.Agda} について帰属関係に沿って帰納する。示す主張は、順序数がその後者の段階に属することである。
<!--/-->

```agda
ord∈Lset-suc = ∈-induction Z nullZ step
  where
```

<!--en-->
The predicate `Z`{.Agda} states the claim for an ordinal `α`{.Agda}, and it is a proposition because each membership type is.
<!--zh-->
谓词 `Z`{.Agda} 对序数 `α`{.Agda} 陈述这个命题，它是命题，因为每个成员关系类型都是命题。
<!--ja-->
述語 `Z`{.Agda} は順序数 `α`{.Agda} についての主張を述べ、各帰属の型が命題なので、これは命題である。
<!--/-->

```agda
  Z : S → hProp (ℓ-suc ℓ)
  Z α = (IsOrd α → α ∈ᵗ Lset (sucV α)) , isPropΠ λ _ → isProp∈ᵗ α (Lset (sucV α))
```

<!--en-->
The predicate is null, because its values are memberships, which carry their own nullness proofs.
<!--zh-->
这个谓词是零化的，因为它的取值是成员关系，成员关系自带零化性的证明。
<!--ja-->
この述語は零化的である。値が帰属であり、帰属は自身の零化性の証明をもつからである。
<!--/-->

```agda
  nullZ : (α : S) → isNull ℓ (Z α)
  nullZ α P d f o = (α ∈ˢ Lset (sucV α)) .snd P d λ p → f p o
```

<!--en-->
In the inductive step, every ordinal element `β`{.Agda} of `α`{.Agda} is assumed to lie in `Lset (sucV β)`{.Agda}.
<!--zh-->
在归纳步中，假设 `α`{.Agda} 的每个序数元素 `β`{.Agda} 都在 `Lset (sucV β)`{.Agda} 中。
<!--ja-->
帰納ステップでは、`α`{.Agda} の順序数である各要素 `β`{.Agda} が `Lset (sucV β)`{.Agda} に属すると仮定する。
<!--/-->

```agda
  step : (α : S) → (∀ β → β ∈ᵗ α → IsOrd β → β ∈ᵗ Lset (sucV β))
       → IsOrd α → α ∈ᵗ Lset (sucV α)
```

<!--en-->
By `𝒟ₒ→Lset-suc`{.Agda}, it remains to show that `α`{.Agda} belongs to the definable subsets of `Lset α`{.Agda}. This needs two facts, `α⊆A`{.Agda} and `α∈𝒟ₒ`{.Agda}.
<!--zh-->
由 `𝒟ₒ→Lset-suc`{.Agda}，剩下要证的是 `α`{.Agda} 属于 `Lset α`{.Agda} 的可定义子集。这需要两个事实：`α⊆A`{.Agda} 与 `α∈𝒟ₒ`{.Agda}。
<!--ja-->
`𝒟ₒ→Lset-suc`{.Agda} により、`α`{.Agda} が `Lset α`{.Agda} の定義可能部分集合に属することを示せば十分である。そのために二つの事実 `α⊆A`{.Agda} と `α∈𝒟ₒ`{.Agda} が要る。
<!--/-->

```agda
  step α IH ordα = 𝒟ₒ→Lset-suc α α∈𝒟ₒ
    where
```

<!--en-->
First, `α`{.Agda} is included in `Lset α`{.Agda}. An element `β`{.Agda} of `α`{.Agda} is an ordinal by `mem-ord`{.Agda}, it lies in `Lset (sucV β)`{.Agda} by the induction hypothesis, and `Lset-cumul`{.Agda} moves it into `Lset α`{.Agda}.
<!--zh-->
首先，`α`{.Agda} 包含于 `Lset α`{.Agda}。`α`{.Agda} 的元素 `β`{.Agda} 由 `mem-ord`{.Agda} 是序数，由归纳假设它在 `Lset (sucV β)`{.Agda} 中，`Lset-cumul`{.Agda} 再把它移进 `Lset α`{.Agda}。
<!--ja-->
まず、`α`{.Agda} は `Lset α`{.Agda} に含まれる。`α`{.Agda} の要素 `β`{.Agda} は `mem-ord`{.Agda} により順序数であり、帰納仮定により `Lset (sucV β)`{.Agda} に属し、`Lset-cumul`{.Agda} がそれを `Lset α`{.Agda} へ移す。
<!--/-->

```agda
    α⊆A : (β : S) → β ∈ᵗ α → β ∈ᵗ Lset α
    α⊆A β β∈α = Lset-cumul β α ordβ ordα β∈α (IH β β∈α ordβ)
      where
      ordβ : IsOrd β
      ordβ = mem-ord {A = α} ordα β β∈α
```

<!--en-->
Second, `α`{.Agda} is a definable subset of `Lset α`{.Agda}. The formula is `φ-ord`{.Agda}, with the elements of the stage as constants, and `defSet-φ-ord`{.Agda} shows that it defines `α`{.Agda}. The membership in the definable subsets is introduced by `𝒟ₒ-intro`{.Agda} from this formula, packaged as a sheaf existential.
<!--zh-->
其次，`α`{.Agda} 是 `Lset α`{.Agda} 的可定义子集。所用公式是 `φ-ord`{.Agda}，以[层]{.term-ref #stage}的元素为常元，`defSet-φ-ord`{.Agda} 表明它定义了 `α`{.Agda}。属于可定义子集由 `𝒟ₒ-intro`{.Agda} 从这个公式引入，公式被包装为层化存在量化。
<!--ja-->
次に、`α`{.Agda} は `Lset α`{.Agda} の定義可能部分集合である。論理式は `φ-ord`{.Agda} で、段階の要素を定数とし、`defSet-φ-ord`{.Agda} がそれが `α`{.Agda} を定義することを示す。定義可能部分集合への所属は、この論理式を層化存在量化として包み、`𝒟ₒ-intro`{.Agda} で導入される。
<!--/-->

```agda
    α∈𝒟ₒ : α ∈ᵗ 𝒟ₒ (Lset α)
    α∈𝒟ₒ = 𝒟ₒ-intro (Lset α) α
      ∣ φ-ord {K = ⟪ Lset α ⟫} , OrdAt.defSet-φ-ord α ordα α⊆A ∣♯
```

<!--en-->
## Ordinals are constructible

An ordinal belongs to the stage of its successor, whose index is again an ordinal. This is what constructibility asks for.

**Theorem** (`isL-ord`{.Agda}) Every ordinal `x`{.Agda} is constructible. The index of a stage that contains `x`{.Agda} is `sucV x`{.Agda}, an ordinal by `suc-ord`{.Agda}, and `ord∈Lset-suc`{.Agda} gives `x ∈ᵗ Lset (sucV x)`{.Agda}.
<!--zh-->
## 序数是可构造的

序数属于其后继的[层]{.term-ref #stage}，而这个[层]{.term-ref #stage}的索引仍是序数。这正是可构造性所要求的。

**定理** (`isL-ord`{.Agda}) 每个序数 `x`{.Agda} 都是可构造的。含有 `x`{.Agda} 的[层]{.term-ref #stage}的索引是 `sucV x`{.Agda}，由 `suc-ord`{.Agda} 它是序数，而 `ord∈Lset-suc`{.Agda} 给出 `x ∈ᵗ Lset (sucV x)`{.Agda}。
<!--ja-->
## 順序数は構成可能である

順序数はその後者の段階に属し、その[段階の添字]{.term-ref #stage-index}もまた順序数である。これが構成可能性の求めるものである。

**定理** (`isL-ord`{.Agda}) すべての順序数 `x`{.Agda} は構成可能である。`x`{.Agda} を含む[段階の添字]{.term-ref #stage-index}は `sucV x`{.Agda} であり、`suc-ord`{.Agda} により順序数で、`ord∈Lset-suc`{.Agda} が `x ∈ᵗ Lset (sucV x)`{.Agda} を与える。
<!--/-->

```agda
opaque
  isL-ord : (x : V♯) → IsOrd x → ⟨ isL x ⟩
  isL-ord x ox = Lset→isL (sucV x) (suc-ord ox) x (ord∈Lset-suc x ox)
```

<!--en-->
**Definition** (`ordL`{.Agda}) An ordinal, paired with its constructibility, is an element of the constructible universe.
<!--zh-->
**定义** (`ordL`{.Agda}) 序数连同它的可构造性，是可构造宇宙的一个元素。
<!--ja-->
**定義** (`ordL`{.Agda}) 順序数とその構成可能性の対は、構成可能宇宙の要素である。
<!--/-->

```agda
ordL : (x : V♯) → IsOrd x → Σ[ x ∶ V♯ ] ⟨ isL x ⟩
ordL x ox = x , isL-ord x ox
```

<!--en-->
## Recap

An ordinal in a stage lies below the stage's index (`ord∈Lset→∈`{.Agda}), by rank, and every ordinal appears at the stage of its successor (`ord∈Lset-suc`{.Agda}), because the bounded formula `φ-ord`{.Agda} defines it over the stage before. Thus every ordinal lies in the constructible universe (`isL-ord`{.Agda}), and every ordinal found in a stage `Lset α`{.Agda} is an element of `α`{.Agda}.
<!--zh-->
## 小结

[层]{.term-ref #stage}中的序数位于该[层索引]{.term-ref #stage-index}之下 (`ord∈Lset→∈`{.Agda})，这由秩得出；每个序数都出现在其后继层中 (`ord∈Lset-suc`{.Agda})，因为有界公式 `φ-ord`{.Agda} 在前一[层]{.term-ref #stage}之上定义了它。因此每个序数都属于可构造宇宙 (`isL-ord`{.Agda})，并且[层]{.term-ref #stage} `Lset α`{.Agda} 中的每个序数都是 `α`{.Agda} 的元素。
<!--ja-->
## まとめ

段階の中の順序数はその[段階の添字]{.term-ref #stage-index}より下にあり (`ord∈Lset→∈`{.Agda})、これは階数から従う。すべての順序数はその後者の段階に現れる (`ord∈Lset-suc`{.Agda})。有界な論理式 `φ-ord`{.Agda} が、一つ前の段階の上でそれを定義するからである。したがってすべての順序数は構成可能宇宙に属し (`isL-ord`{.Agda})、段階 `Lset α`{.Agda} の中に見つかる順序数はすべて `α`{.Agda} の要素である。
<!--/-->
