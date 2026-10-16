```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Small presentations of sets
<!--zh-->
# 集合的小呈现
<!--ja-->
# 集合の小さな提示
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing; isEssSmall )
```

<!--en-->
Every set of the cumulative hierarchy `V♯`{.Agda} is built from an index type at level `ℓ`{.Agda}, yet its members form the type `Mem v`{.Agda}, one level higher. Can the members of every set nevertheless be indexed by a type at level `ℓ`{.Agda}, that is, is `Mem v`{.Agda} essentially small? The index type of a set `sett X ix`{.Agda} is not yet the answer. Several indices may name the same member. And by the definition of membership, a member is the value of an index only in the sense of the sheaf existential.

We first show that the type of members is a sheaf. We then treat the two kinds of sets: a glued set through the members of its parts, and a presented set by coding each member through its characteristic function. An eliminator into propositions combines the two cases into the theorem `small`{.Agda}. Finally we name the resulting small type `⟪ v ⟫`{.Agda}, the canonical presentation of `v`{.Agda}. We prove the laws by which its indices name the members of `v`{.Agda}, and extract a unique index from a sheaf existential.

The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda. The assumption has a single role here: it gives the small truth values codes at level `ℓ`{.Agda}, which the case of presented sets needs. The other principle, the [description principle]{.term-ref #description-principle}, is not needed.
<!--zh-->
累积层级 `V♯`{.Agda} 的每个集合都由等级 `ℓ`{.Agda} 上的指标类型构造而成，它的元素却构成高一级的类型 `Mem v`{.Agda}。每个集合的元素能否仍以等级 `ℓ`{.Agda} 上的类型为指标？也就是说，`Mem v`{.Agda} 是否本质上是小的？集合 `sett X ix`{.Agda} 的指标类型还不是答案：几个指标可能命名同一个元素，而按成员关系的定义，元素只在层化存在量化的意义下是某个指标的取值。

我们先证明元素类型是[层]{.term-ref #sheaf}，再分别处理两种集合：粘合集合借助其各部分的元素处理，呈现集合则用特征函数为每个元素编码。取值于命题的消去子把两种情形合成定理 `small`{.Agda}。最后，我们把所得的小类型命名为 `v`{.Agda} 的典范呈现 `⟪ v ⟫`{.Agda}，证明它的指标如何命名 `v`{.Agda} 的元素，并从层化存在量化中提取唯一的指标。

本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一。这一假设在本章只有一个作用：为小真值提供等级 `ℓ`{.Agda} 上的编码，呈现集合的情形需要它。另一条原理[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
累積階層 `V♯`{.Agda} のどの集合もレベル `ℓ`{.Agda} の添字の型から作られるが、その要素は一つ上のレベルの型 `Mem v`{.Agda} をなす。それでも、すべての集合の要素をレベル `ℓ`{.Agda} の型で添字づけられるだろうか。すなわち、`Mem v`{.Agda} は本質的に小さいだろうか。集合 `sett X ix`{.Agda} の添字の型は、まだ答えではない。いくつかの添字が同じ要素を名指しうるうえ、帰属の定義により、要素は層化存在量化の意味でしか添字の値でないからである。

まず要素の型が層であることを示し、次に二種類の集合を扱う。貼り合わせた集合はその各部分の要素を通して、提示された集合は各要素を特性関数で符号化して扱う。命題への除去子が二つの場合を定理 `small`{.Agda} にまとめる。最後に、得られた小さな型を `v`{.Agda} の正準な提示 `⟪ v ⟫`{.Agda} と名付ける。その添字が `v`{.Agda} の要素を名指す法則を示し、層化存在量化から一意な添字を取り出す。

本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つである。この仮定の役割は本章では一つだけであり、提示された集合の場合に必要な、小さな真理値のレベル `ℓ`{.Agda} での符号を与える。もう一つの原理である[記述原理]{.term-ref #description-principle}は必要ない。
<!--/-->

```agda
module V.Presentation {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; sepSheaf; isSheafΠ; isSheafΣnull; isSheaf→null
        ; isSheafHProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; absurd♯; extract )
open import Base.Resizing using ( isPropIsEssSmall; module Encoding )
open import Base.InternalClassical using ( hasSize; ∥∥♯-small; ¬¬→∥∥♯₀ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮̃ᵥ; elimProp; Path♯; nullPath
        ; Mem; isProp∈ᵗ; _~_; ≡→~; ~→≡; ∈-small )
```

<!--en-->
## The type of members

A set `v : V♯`{.Agda} has the type `Mem v`{.Agda} of its members, the dependent pairs of an element `z`{.Agda} and a proof that `z`{.Agda} belongs to `v`{.Agda}. This section shows that `Mem v`{.Agda} is a sheaf. The smallness proof below eliminates a sheaf existential into a type built from `Mem v`{.Agda}, and such an elimination needs a null target. In the structure `𝒮̃ᵥ`{.Agda}, membership is a null proposition, and `z ∈ᵗ v`{.Agda} denotes its underlying type.
<!--zh-->
## 元素类型

集合 `v : V♯`{.Agda} 带有它的元素类型 `Mem v`{.Agda}，即由元素 `z`{.Agda} 与 `z`{.Agda} 属于 `v`{.Agda} 的证明构成的依值对。本节证明 `Mem v`{.Agda} 是[层]{.term-ref #sheaf}。下面关于小性的证明要把层化存在量化消去到由 `Mem v`{.Agda} 构造的类型中，这样的消去要求目标是零化的。在结构 `𝒮̃ᵥ`{.Agda} 中，成员关系是零化命题，`z ∈ᵗ v`{.Agda} 记它的底层类型。
<!--ja-->
## 要素の型

集合 `v : V♯`{.Agda} には、その要素の型 `Mem v`{.Agda} が伴う。これは、元 `z`{.Agda} と、`z`{.Agda} が `v`{.Agda} に属する証明との依存対である。本節では `Mem v`{.Agda} が層であることを示す。以下の小ささの証明は、層化存在量化を `Mem v`{.Agda} から作った型へ除去するが、そのような除去には零化的な行き先が要る。構造 `𝒮̃ᵥ`{.Agda} では帰属は零化命題であり、`z ∈ᵗ v`{.Agda} はその基礎型を表す。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Types are compared by equivalence throughout. The Cubical library supplies the fibre `fiber`{.Agda} of a function and the composition `compEquiv`{.Agda} and inversion `invEquiv`{.Agda} of equivalences. It also supplies the equivalence `equivΠCod`{.Agda} induced on the codomain of a dependent function type, and the equivalence `propBiimpl→Equiv`{.Agda} of two propositions that imply each other. The round-trip laws of an equivalence are `secEq`{.Agda} and `retEq`{.Agda}. Finally, `isSetΠ`{.Agda} says that functions into an h-set form an h-set, and `funExt⁻`{.Agda} reads a path between functions pointwise.
<!--zh-->
本章始终用等价比较类型。Cubical 库提供函数的纤维 `fiber`{.Agda}，以及等价的复合 `compEquiv`{.Agda} 与求逆 `invEquiv`{.Agda}。它还提供依值函数类型在值域上诱导的等价 `equivΠCod`{.Agda}，以及互相蕴涵的两个命题之间的等价 `propBiimpl→Equiv`{.Agda}。等价的往返律是 `secEq`{.Agda} 与 `retEq`{.Agda}。最后，`isSetΠ`{.Agda} 说明值在 h-集合中的函数构成 h-集合，`funExt⁻`{.Agda} 则逐点读取函数之间的路径。
<!--ja-->
本章では型を一貫して同値で比べる。Cubical ライブラリは、関数のファイバー `fiber`{.Agda} と、同値の合成 `compEquiv`{.Agda} および逆 `invEquiv`{.Agda} を与える。さらに、依存関数型の値域に誘導される同値 `equivΠCod`{.Agda} と、互いに含意する二つの命題の間の同値 `propBiimpl→Equiv`{.Agda} も与える。同値の往復則は `secEq`{.Agda} と `retEq`{.Agda} である。最後に、`isSetΠ`{.Agda} は h-集合への関数が h-集合をなすことを述べ、`funExt⁻`{.Agda} は関数の間のパスを各点で読む。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv
  using ( fiber; compEquiv; invEquiv; equivΠCod; propBiimpl→Equiv; secEq; retEq )
open import Cubical.Foundations.HLevels using ( isSetΠ )
```

<!--en-->
For sheaves and Σ types the library supplies three more lemmas. A map that becomes an equivalence after composition with an equivalence is itself an equivalence (`isEquiv[equivFunA≃B∘f]→isEquiv[f]`{.Agda}); this is how the sheaf condition travels along an equivalence. An equivalence of second components induces an equivalence of Σ types (`Σ-cong-equiv-snd`{.Agda}). The domain of a function is equivalent to the total space of its fibres (`totalEquiv`{.Agda}).
<!--zh-->
对[层]{.term-ref #sheaf}与 Σ 类型，库还提供另外三条引理。与某个等价复合后成为等价的映射本身是等价 (`isEquiv[equivFunA≃B∘f]→isEquiv[f]`{.Agda})；[层]{.term-ref #sheaf}的条件正是借此沿等价传递。第二分量上的等价诱导 Σ 类型之间的等价 (`Σ-cong-equiv-snd`{.Agda})。函数的定义域等价于其各纤维的全空间 (`totalEquiv`{.Agda})。
<!--ja-->
層と Σ 型のために、ライブラリはさらに三つの補題を与える。同値と合成すると同値になる写像は、それ自身が同値である (`isEquiv[equivFunA≃B∘f]→isEquiv[f]`{.Agda})。層の条件はこれによって同値に沿って移る。第二成分の同値は Σ 型の同値を誘導する (`Σ-cong-equiv-snd`{.Agda})。関数の定義域は、そのファイバー全体の全空間と同値である (`totalEquiv`{.Agda})。
<!--/-->

```agda
open import Cubical.Foundations.Equiv.Properties using ( isEquiv[equivFunA≃B∘f]→isEquiv[f] )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )
open import Cubical.Functions.Fibration using ( totalEquiv )
```

<!--en-->
**Lemma** (`isSheaf≃`{.Agda}) For types `X`{.Agda} and `Y`{.Agda}, an equivalence `e : X ≃ Y`{.Agda} turns a proof that `Y`{.Agda} is a sheaf into a proof that `X`{.Agda} is one. Let `P`{.Agda} be irrefutable. The constant map of `X`{.Agda} followed by `e`{.Agda} applied pointwise is, by computation, `e`{.Agda} followed by the constant map of `Y`{.Agda}. That composite is an equivalence, because `Y`{.Agda} is a sheaf, so the first library lemma above makes the constant map of `X`{.Agda} an equivalence.
<!--zh-->
**引理** (`isSheaf≃`{.Agda}) 给定类型 `X`{.Agda} 与 `Y`{.Agda}，等价 `e : X ≃ Y`{.Agda} 把「`Y`{.Agda} 是[层]{.term-ref #sheaf}」的证明变成「`X`{.Agda} 是[层]{.term-ref #sheaf}」的证明。设 `P`{.Agda} 不可反驳。先取 `X`{.Agda} 的常值映射、再逐点作用 `e`{.Agda}，按计算就等于先作用 `e`{.Agda}、再取 `Y`{.Agda} 的常值映射。由于 `Y`{.Agda} 是[层]{.term-ref #sheaf}，后一个复合是等价，于是上面的第一条库引理使 `X`{.Agda} 的常值映射成为等价。
<!--ja-->
**補題** (`isSheaf≃`{.Agda}) 型 `X`{.Agda} と `Y`{.Agda} に対し、同値 `e : X ≃ Y`{.Agda} は、`Y`{.Agda} が層であることの証明を `X`{.Agda} が層であることの証明に変える。`P`{.Agda} を反論不能とする。`X`{.Agda} の定値写像の後に `e`{.Agda} を各点で作用させたものは、計算により、`e`{.Agda} の後に `Y`{.Agda} の定値写像をとったものである。`Y`{.Agda} が層なのでこの合成は同値であり、上の最初のライブラリ補題により `X`{.Agda} の定値写像も同値になる。
<!--/-->

```agda
isSheaf≃ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ Y → isSheaf ℓ X
isSheaf≃ e sY P d =
  isEquiv[equivFunA≃B∘f]→isEquiv[f] (λ x _ → x) (equivΠCod λ _ → e) (compEquiv e (_ , sY P d) .snd)
```

<!--en-->
**Lemma** (`isSheafMem`{.Agda}) For a set `a`{.Agda}, the type `Mem a`{.Agda} of its members is a sheaf.
<!--zh-->
**引理** (`isSheafMem`{.Agda}) 给定集合 `a`{.Agda}，它的元素类型 `Mem a`{.Agda} 是[层]{.term-ref #sheaf}。
<!--ja-->
**補題** (`isSheafMem`{.Agda}) 集合 `a`{.Agda} に対し、その要素の型 `Mem a`{.Agda} は層である。
<!--/-->

```agda
isSheafMem : (a : V♯) → isSheaf ℓ (Mem a)
```

<!--en-->
**Proof** Let `P`{.Agda} be a proposition, and `d`{.Agda} a proof that it is irrefutable. The goal is that the constant map `λ w _ → w`{.Agda}, from `Mem a`{.Agda} to the families `⟨ P ⟩ → Mem a`{.Agda}, is an equivalence. We give an inverse `glueM`{.Agda}, which glues a family of members into one member, and the two round-trip laws `sec`{.Agda} and `ret`{.Agda}. Then `isoToEquiv`{.Agda} turns this isomorphism into an equivalence.
<!--zh-->
**证明** 设 `P`{.Agda} 为命题，`d`{.Agda} 证明它不可反驳。目标是：从 `Mem a`{.Agda} 到族 `⟨ P ⟩ → Mem a`{.Agda} 的常值映射 `λ w _ → w`{.Agda} 是等价。我们给出把一族元素粘合成一个元素的逆映射 `glueM`{.Agda}，以及两条往返律 `sec`{.Agda} 与 `ret`{.Agda}；`isoToEquiv`{.Agda} 把这个同构变成等价。
<!--ja-->
**証明** `P`{.Agda} を命題とし、`d`{.Agda} をそれが反論不能であることの証明とする。ゴールは、`Mem a`{.Agda} から族 `⟨ P ⟩ → Mem a`{.Agda} への定値写像 `λ w _ → w`{.Agda} が同値であることである。要素の族を一つの要素に貼り合わせる逆写像 `glueM`{.Agda} と、二つの往復則 `sec`{.Agda} と `ret`{.Agda} を与え、`isoToEquiv`{.Agda} がこの同型を同値に変える。
<!--/-->

```agda
isSheafMem a P d = isoToEquiv (iso (λ w _ → w) glueM sec ret) .snd
  where
```

<!--en-->
For a family `k`{.Agda} of members, the glued element is `glue P d (λ p → k p .fst)`{.Agda}. It belongs to `a`{.Agda}. Under each proof `p`{.Agda}, `glue-β`{.Agda} identifies it with `k p .fst`{.Agda}, and the membership `k p .snd`{.Agda} transports back along that path. Membership in `a`{.Agda} is a null proposition, so a membership under every proof of the irrefutable `P`{.Agda} is a membership.
<!--zh-->
对一族元素 `k`{.Agda}，粘合得到的元素是 `glue P d (λ p → k p .fst)`{.Agda}。它属于 `a`{.Agda}。在每个证明 `p`{.Agda} 之下，`glue-β`{.Agda} 把它与 `k p .fst`{.Agda} 等同，成员关系证明 `k p .snd`{.Agda} 沿这条路径反向传输。属于 `a`{.Agda} 是零化命题，所以在不可反驳的 `P`{.Agda} 的每个证明之下成立的成员关系就是成员关系。
<!--ja-->
要素の族 `k`{.Agda} に対し、貼り合わせた元は `glue P d (λ p → k p .fst)`{.Agda} である。これは `a`{.Agda} に属する。各証明 `p`{.Agda} のもとで `glue-β`{.Agda} がそれを `k p .fst`{.Agda} と同一視し、帰属の証明 `k p .snd`{.Agda} はそのパスに沿って逆向きに輸送される。`a`{.Agda} への帰属は零化命題なので、反論不能な `P`{.Agda} の各証明のもとで成り立つ帰属は、そのまま帰属である。
<!--/-->

```agda
  glueM : (⟨ P ⟩ → Mem a) → Mem a
  glueM k = glue P d (λ p → k p .fst)
          , (glue P d (λ p → k p .fst) ∈ a) .snd P d
              λ p → subst (_∈ᵗ a) (sym (glue-β P d (λ p → k p .fst) p)) (k p .snd)
```

<!--en-->
The first round-trip law says that gluing `k`{.Agda} and then forgetting the proof returns `k`{.Agda}. By function extensionality we compare at each `p`{.Agda}. Membership is a proposition, so `Σ≡Prop`{.Agda} reduces the comparison to the first components, where `glue-β`{.Agda} gives the path.
<!--zh-->
第一条往返律说：先粘合 `k`{.Agda}、再忘掉证明，得回 `k`{.Agda}。由函数外延性，只需在每个 `p`{.Agda} 处比较。成员关系是命题，所以 `Σ≡Prop`{.Agda} 把比较化为第一分量的比较，而 `glue-β`{.Agda} 给出那里的路径。
<!--ja-->
第一の往復則は、`k`{.Agda} を貼り合わせてから証明を忘れると `k`{.Agda} に戻ることを述べる。関数外延性により各 `p`{.Agda} で比べればよい。帰属は命題なので、`Σ≡Prop`{.Agda} が比較を第一成分の比較に帰着させ、そこでは `glue-β`{.Agda} がパスを与える。
<!--/-->

```agda
  sec : (k : ⟨ P ⟩ → Mem a) → (λ _ → glueM k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z a) (glue-β P d (λ p → k p .fst) p)
```

<!--en-->
The second round-trip law says that gluing the constant family at a member `w`{.Agda} returns `w`{.Agda}. Again `Σ≡Prop`{.Agda} reduces the goal to the first components. These agree under every proof of `P`{.Agda} by `glue-β`{.Agda}, and the separation constructor `sep`{.Agda} turns agreement under an irrefutable hypothesis into a path. Thus the constant map is an equivalence, and `Mem a`{.Agda} is a sheaf.
<!--zh-->
第二条往返律说：在元素 `w`{.Agda} 处粘合常值族，得回 `w`{.Agda}。同样由 `Σ≡Prop`{.Agda}，目标化为第一分量的相等。由 `glue-β`{.Agda}，它们在 `P`{.Agda} 的每个证明之下相合，而分离构造子 `sep`{.Agda} 把在不可反驳的假设之下的相合变成路径。因此常值映射是等价，`Mem a`{.Agda} 是[层]{.term-ref #sheaf}。
<!--ja-->
第二の往復則は、要素 `w`{.Agda} での定値の族を貼り合わせると `w`{.Agda} に戻ることを述べる。ここでも `Σ≡Prop`{.Agda} により、ゴールは第一成分の等しさになる。それらは `glue-β`{.Agda} により `P`{.Agda} の各証明のもとで一致し、分離の構成子 `sep`{.Agda} が反論不能な仮定のもとでの一致をパスに変える。したがって定値写像は同値であり、`Mem a`{.Agda} は層である。
<!--/-->

```agda
  ret : (w : Mem a) → glueM (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ z → isProp∈ᵗ z a)
    (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))
```

<!--en-->
## Members of a glued set

A glued set `glue P d h`{.Agda} comes from a family `h`{.Agda} of sets over the proofs of an irrefutable proposition `P`{.Agda}. By the clause of `_∈_`{.Agda} for `glue`{.Agda}, an element belongs to the glued set exactly when it belongs to `h p`{.Agda} under every proof `p`{.Agda}. A member of the glued set should therefore be a family that assigns a member of `h p`{.Agda} to each `p`{.Agda}. Its type should then be small once the types of members of the parts are. The module below fixes `P`{.Agda}, `d`{.Agda} and `h`{.Agda}. It uses no assumption.
<!--zh-->
## 粘合集合的元素

粘合集合 `glue P d h`{.Agda} 来自不可反驳命题 `P`{.Agda} 的各个证明之上的一族集合 `h`{.Agda}。按 `_∈_`{.Agda} 对 `glue`{.Agda} 的子句，一个元素属于粘合集合，当且仅当它在每个证明 `p`{.Agda} 之下都属于 `h p`{.Agda}。因此粘合集合的元素应当是一族：它为每个 `p`{.Agda} 指定 `h p`{.Agda} 的一个元素；而只要各部分的元素类型是小的，这个类型也应当是小的。下面的模块固定 `P`{.Agda}、`d`{.Agda} 与 `h`{.Agda}，不用任何假设。
<!--ja-->
## 貼り合わせた集合の要素

貼り合わせた集合 `glue P d h`{.Agda} は、反論不能な命題 `P`{.Agda} の証明の上の集合の族 `h`{.Agda} から作られる。`_∈_`{.Agda} の `glue`{.Agda} についての節により、元が貼り合わせた集合に属するのは、各証明 `p`{.Agda} のもとでそれが `h p`{.Agda} に属するときであり、そのときに限る。したがって貼り合わせた集合の要素は、各 `p`{.Agda} に `h p`{.Agda} の要素を割り当てる族であるはずであり、各部分の要素の型が小さければその型も小さいはずである。次のモジュールは `P`{.Agda}、`d`{.Agda}、`h`{.Agda} を固定し、仮定を何も用いない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`glueMemIso`{.Agda}) The members of `glue P d h`{.Agda} correspond to the families that assign a member of `h p`{.Agda} to each proof `p`{.Agda} of `P`{.Agda}.
<!--zh-->
**构造** (`glueMemIso`{.Agda}) `glue P d h`{.Agda} 的元素对应于这样的族：它为 `P`{.Agda} 的每个证明 `p`{.Agda} 指定 `h p`{.Agda} 的一个元素。
<!--ja-->
**構成** (`glueMemIso`{.Agda}) `glue P d h`{.Agda} の要素は、`P`{.Agda} の各証明 `p`{.Agda} に `h p`{.Agda} の要素を割り当てる族に対応する。
<!--/-->

```agda
  glueMemIso : Iso (Mem (glue P d h)) ((p : ⟨ P ⟩) → Mem (h p))
```

<!--en-->
**Proof** The isomorphism repeats the pattern of `isSheafMem`{.Agda}, with the part `h p`{.Agda} in place of the fixed set `a`{.Agda}. It remains to give the two maps `to`{.Agda} and `from`{.Agda} and their round-trip laws.
<!--zh-->
**证明** 这个同构重复 `isSheafMem`{.Agda} 的模式，只是用部分 `h p`{.Agda} 代替固定的集合 `a`{.Agda}。接下来要给出两个映射 `to`{.Agda}、`from`{.Agda} 及其往返律。
<!--ja-->
**証明** この同型は `isSheafMem`{.Agda} と同じ形をとり、固定した集合 `a`{.Agda} の代わりに部分 `h p`{.Agda} を使う。残るのは、二つの写像 `to`{.Agda} と `from`{.Agda}、およびその往復則を与えることである。
<!--/-->

```agda
  glueMemIso = iso to from sec ret
    where
```

<!--en-->
A member `w`{.Agda} of the glued set gives, at each proof `p`{.Agda}, the same element `w .fst`{.Agda} with the `p`{.Agda}-component `w .snd p`{.Agda} of its membership proof.
<!--zh-->
粘合集合的元素 `w`{.Agda} 在每个证明 `p`{.Agda} 处给出同一个元素 `w .fst`{.Agda}，并配上其成员关系证明的 `p`{.Agda} 分量 `w .snd p`{.Agda}。
<!--ja-->
貼り合わせた集合の要素 `w`{.Agda} は、各証明 `p`{.Agda} で同じ元 `w .fst`{.Agda} と、その帰属の証明の `p`{.Agda} 成分 `w .snd p`{.Agda} を与える。
<!--/-->

```agda
    to : Mem (glue P d h) → (p : ⟨ P ⟩) → Mem (h p)
    to w p = w .fst , w .snd p
```

<!--en-->
Conversely, a family `t`{.Agda} glues to the element `glue P d (λ p → t p .fst)`{.Agda}. Under each proof `p`{.Agda} this element belongs to `h p`{.Agda}: `glue-β`{.Agda} identifies it with `t p .fst`{.Agda}, and the membership `t p .snd`{.Agda} transports back along that path.
<!--zh-->
反过来，族 `t`{.Agda} 粘合成元素 `glue P d (λ p → t p .fst)`{.Agda}。在每个证明 `p`{.Agda} 之下，这个元素属于 `h p`{.Agda}：`glue-β`{.Agda} 把它与 `t p .fst`{.Agda} 等同，成员关系证明 `t p .snd`{.Agda} 沿这条路径反向传输。
<!--ja-->
逆に、族 `t`{.Agda} は元 `glue P d (λ p → t p .fst)`{.Agda} に貼り合わされる。各証明 `p`{.Agda} のもとでこの元は `h p`{.Agda} に属する。`glue-β`{.Agda} がそれを `t p .fst`{.Agda} と同一視し、帰属の証明 `t p .snd`{.Agda} がそのパスに沿って逆向きに輸送されるからである。
<!--/-->

```agda
    from : ((p : ⟨ P ⟩) → Mem (h p)) → Mem (glue P d h)
    from t = glue P d (λ p → t p .fst)
           , λ p → subst (_∈ᵗ h p) (sym (glue-β P d (λ p → t p .fst) p)) (t p .snd)
```

<!--en-->
Starting from a family, gluing and then restricting returns the family: at each `p`{.Agda} the first components agree by `glue-β`{.Agda}, and `Σ≡Prop`{.Agda} discards the membership proofs.
<!--zh-->
从一族元素出发，先粘合再限制，得回这一族：在每个 `p`{.Agda} 处，第一分量由 `glue-β`{.Agda} 相合，`Σ≡Prop`{.Agda} 则不必再管成员关系证明。
<!--ja-->
族から出発して、貼り合わせてから制限すると、もとの族に戻る。各 `p`{.Agda} で第一成分は `glue-β`{.Agda} によって一致し、帰属の証明は `Σ≡Prop`{.Agda} によって考えなくてよい。
<!--/-->

```agda
    sec : (t : (p : ⟨ P ⟩) → Mem (h p)) → to (from t) ≡ t
    sec t = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z (h p)) (glue-β P d (λ p → t p .fst) p)
```

<!--en-->
Starting from a member, restricting and then gluing returns the member: the first components agree under every proof of `P`{.Agda} by `glue-β`{.Agda}, so they are equal by `sep`{.Agda}.
<!--zh-->
从一个元素出发，先限制再粘合，得回这个元素：由 `glue-β`{.Agda}，第一分量在 `P`{.Agda} 的每个证明之下相合，因而由 `sep`{.Agda} 相等。
<!--ja-->
要素から出発して、制限してから貼り合わせると、その要素に戻る。第一成分は `glue-β`{.Agda} により `P`{.Agda} の各証明のもとで一致するので、`sep`{.Agda} によって等しい。
<!--/-->

```agda
    ret : (w : Mem (glue P d h)) → from (to w) ≡ w
    ret w = Σ≡Prop (λ z → isProp∈ᵗ z (glue P d h))
      (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))
```

<!--en-->
**Lemma** (`glueSmall`{.Agda}) If `Mem (h p)`{.Agda} is essentially small for every proof `p`{.Agda}, then so is `Mem (glue P d h)`{.Agda}. Write `ih p`{.Agda} for the given small type of `Mem (h p)`{.Agda} with its equivalence. The small type for the glued set is the dependent function type `(p : ⟨ P ⟩) → ih p .fst`{.Agda}, at level `ℓ`{.Agda} because `⟨ P ⟩`{.Agda} and every `ih p .fst`{.Agda} are. The equivalences `ih p .snd`{.Agda}, applied on the codomain by `equivΠCod`{.Agda}, carry it to the families of members. The inverse of `glueMemIso`{.Agda} carries these to the members of the glued set.
<!--zh-->
**引理** (`glueSmall`{.Agda}) 若对每个证明 `p`{.Agda}，`Mem (h p)`{.Agda} 都本质上是小的，则 `Mem (glue P d h)`{.Agda} 也是。把给定的 `Mem (h p)`{.Agda} 的小类型连同其等价记作 `ih p`{.Agda}。粘合集合的小类型是依值函数类型 `(p : ⟨ P ⟩) → ih p .fst`{.Agda}；由于 `⟨ P ⟩`{.Agda} 与每个 `ih p .fst`{.Agda} 都在等级 `ℓ`{.Agda}，它也在等级 `ℓ`{.Agda}。等价 `ih p .snd`{.Agda} 经 `equivΠCod`{.Agda} 作用在值域上，把它变到元素族，`glueMemIso`{.Agda} 的逆再把元素族变到粘合集合的元素。
<!--ja-->
**補題** (`glueSmall`{.Agda}) どの証明 `p`{.Agda} についても `Mem (h p)`{.Agda} が本質的に小さいなら、`Mem (glue P d h)`{.Agda} も本質的に小さい。与えられた `Mem (h p)`{.Agda} の小さな型とその同値を `ih p`{.Agda} と書く。貼り合わせた集合の小さな型は依存関数型 `(p : ⟨ P ⟩) → ih p .fst`{.Agda} であり、`⟨ P ⟩`{.Agda} とどの `ih p .fst`{.Agda} もレベル `ℓ`{.Agda} にあるので、これもレベル `ℓ`{.Agda} にある。同値 `ih p .snd`{.Agda} を `equivΠCod`{.Agda} で値域に作用させると要素の族へ移り、`glueMemIso`{.Agda} の逆がそれを貼り合わせた集合の要素へ移す。
<!--/-->

```agda
  glueSmall : ((p : ⟨ P ⟩) → isEssSmall (Mem (h p))) → isEssSmall (Mem (glue P d h))
  glueSmall ih = ((p : ⟨ P ⟩) → ih p .fst)
               , compEquiv (equivΠCod λ p → ih p .snd) (invEquiv (isoToEquiv glueMemIso))
```

</div>
</details>

<!--en-->
## Members of a presented set

A presented set `sett X ix`{.Agda} comes with a type at level `ℓ`{.Agda}, the index type `X`{.Agda}, and each index `a`{.Agda} names the member `ix a`{.Agda}. Why not take `X`{.Agda} itself as the small type of members? It fails in two ways. Several indices may name the same member, so `X`{.Agda} may have too many elements. And by the clause of `_∈_`{.Agda} for `sett`{.Agda}, a member is the value of an index only in the sense of the sheaf existential. So a member need not come with an index.

We therefore describe a member `w`{.Agda} by what it says about each index: at an index `a`{.Agda}, the truth value of the bisimulation `ix a ~ w`{.Agda}. This is a small truth value, an element of [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} at level `ℓ`{.Agda}, but the type of small truth values lives at level `ℓ-suc ℓ`{.Agda}. This is where the chapter uses its assumption. [Ω♯-resizing]{.term-ref #omega-not-not-resizing} supplies a type `Ω`{.Agda} at level `ℓ`{.Agda} equivalent to it, with the maps `code`{.Agda} and `decode`{.Agda}, and opening `Encoding`{.Agda} at `Ω♯r`{.Agda} brings them into scope.
<!--zh-->
## 呈现集合的元素

呈现集合 `sett X ix`{.Agda} 自带一个等级 `ℓ`{.Agda} 上的类型，即指标类型 `X`{.Agda}，每个指标 `a`{.Agda} 命名元素 `ix a`{.Agda}。为什么不直接把 `X`{.Agda} 当作小的元素类型？这有两处行不通。几个指标可能命名同一个元素，所以 `X`{.Agda} 的元素可能太多。而按 `_∈_`{.Agda} 对 `sett`{.Agda} 的子句，元素只在层化存在量化的意义下是某个指标的取值，所以元素未必带有指标。

因此我们用一个元素 `w`{.Agda} 对每个指标所说的话来描述它：在指标 `a`{.Agda} 处，取互模拟 `ix a ~ w`{.Agda} 的真值。这是小真值，即等级 `ℓ`{.Agda} 上的 [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} 的元素，但小真值的类型位于等级 `ℓ-suc ℓ`{.Agda}。本章正是在这里用到它的假设。[Ω♯ 降级]{.term-ref #omega-not-not-resizing}提供等级 `ℓ`{.Agda} 上与之等价的类型 `Ω`{.Agda}，以及映射 `code`{.Agda} 与 `decode`{.Agda}；在 `Ω♯r`{.Agda} 处打开 `Encoding`{.Agda}，就把它们引入作用域。
<!--ja-->
## 提示された集合の要素

提示された集合 `sett X ix`{.Agda} には、レベル `ℓ`{.Agda} の型である添字の型 `X`{.Agda} が伴い、各添字 `a`{.Agda} は要素 `ix a`{.Agda} を名指す。`X`{.Agda} そのものを要素の小さな型にしないのはなぜか。二つの点でうまくいかない。いくつかの添字が同じ要素を名指しうるので、`X`{.Agda} の元は多すぎることがある。また、`_∈_`{.Agda} の `sett`{.Agda} についての節により、要素は層化存在量化の意味でしか添字の値でないので、要素が添字を伴うとは限らない。

そこで要素 `w`{.Agda} を、それが各添字について述べることで記述する。添字 `a`{.Agda} では、双模倣 `ix a ~ w`{.Agda} の真理値をとる。これは小さな真理値、すなわちレベル `ℓ`{.Agda} の [Ω♯](Base.DoubleNegationSheaf.html#Ω♯){.Agda} の元であるが、小さな真理値の型はレベル `ℓ-suc ℓ`{.Agda} にある。本章が仮定を使うのはここである。[Ω♯ リサイズ]{.term-ref #omega-not-not-resizing}は、それと同値なレベル `ℓ`{.Agda} の型 `Ω`{.Agda} と、写像 `code`{.Agda} および `decode`{.Agda} を与える。`Ω♯r`{.Agda} で `Encoding`{.Agda} を開けば、それらが使えるようになる。
<!--/-->

```agda
open Encoding Ω♯r
```

<!--en-->
**Lemma** (`isSheafΩ`{.Agda}) The coding type `Ω`{.Agda} is a sheaf, so codes that are equal under an irrefutable hypothesis are equal; `nullFib`{.Agda} below compares codes in this way. The small truth values form a sheaf (`isSheafHProp♯`{.Agda}), and `isSheaf≃`{.Agda} carries the sheaf property back along the equivalence `Ω♯r .snd`{.Agda} between `Ω`{.Agda} and them.
<!--zh-->
**引理** (`isSheafΩ`{.Agda}) 编码类型 `Ω`{.Agda} 是[层]{.term-ref #sheaf}，所以在不可反驳的假设之下相等的编码就相等；下面的 `nullFib`{.Agda} 正是这样比较编码的。小真值构成[层]{.term-ref #sheaf} (`isSheafHProp♯`{.Agda})，而 `isSheaf≃`{.Agda} 沿 `Ω`{.Agda} 与小真值之间的等价 `Ω♯r .snd`{.Agda} 把[层]{.term-ref #sheaf}的性质传回 `Ω`{.Agda}。
<!--ja-->
**補題** (`isSheafΩ`{.Agda}) 符号化の型 `Ω`{.Agda} は層である。したがって反論不能な仮定のもとで等しい符号は等しく、下の `nullFib`{.Agda} はこのようにして符号を比べる。小さな真理値は層をなし (`isSheafHProp♯`{.Agda})、`isSheaf≃`{.Agda} が、`Ω`{.Agda} と小さな真理値との同値 `Ω♯r .snd`{.Agda} に沿って層であることを `Ω`{.Agda} へ戻す。
<!--/-->

```agda
private
  isSheafΩ : isSheaf ℓ Ω
  isSheafΩ = isSheaf≃ (Ω♯r .snd) (isSheafHProp♯ {ℓ} {ℓ})
```

<!--en-->
The module below fixes a presentation, an index type `X`{.Agda} at level `ℓ`{.Agda} and a map `ix`{.Agda}. Its helpers are private, and its result is `settSmall`{.Agda}.
<!--zh-->
下面的模块固定一个呈现，即等级 `ℓ`{.Agda} 上的指标类型 `X`{.Agda} 与映射 `ix`{.Agda}。它的辅助定义都是私有的，结果是 `settSmall`{.Agda}。
<!--ja-->
次のモジュールは提示を一つ、すなわちレベル `ℓ`{.Agda} の添字の型 `X`{.Agda} と写像 `ix`{.Agda} を固定する。補助定義はすべて私的であり、結果は `settSmall`{.Agda} である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (X : Type ℓ) (ix : X → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
We abbreviate the presented set `sett X ix`{.Agda} by `v`{.Agda}.
<!--zh-->
我们把呈现集合 `sett X ix`{.Agda} 简记为 `v`{.Agda}。
<!--ja-->
提示された集合 `sett X ix`{.Agda} を `v`{.Agda} と略記する。
<!--/-->

```agda
  private
    v : V♯
    v = sett X ix
```

<!--en-->
**Construction** (`χ`{.Agda}) For a member `w`{.Agda} of `v`{.Agda}, the function `χ w : X → Ω`{.Agda} sends an index `a`{.Agda} to the code of the truth value `ix a ~ w .fst`{.Agda}. That truth value says that the element named by `a`{.Agda} is bisimilar to the member. We call `χ w`{.Agda} the **characteristic function** of `w`{.Agda}.
<!--zh-->
**构造** (`χ`{.Agda}) 对 `v`{.Agda} 的元素 `w`{.Agda}，函数 `χ w : X → Ω`{.Agda} 把指标 `a`{.Agda} 送到真值 `ix a ~ w .fst`{.Agda} 的编码，这个真值说的是「`a`{.Agda} 所命名的元素与该元素互模拟」。我们称 `χ w`{.Agda} 为 `w`{.Agda} 的**特征函数**。
<!--ja-->
**構成** (`χ`{.Agda}) `v`{.Agda} の要素 `w`{.Agda} に対し、関数 `χ w : X → Ω`{.Agda} は添字 `a`{.Agda} を真理値 `ix a ~ w .fst`{.Agda} の符号に送る。この真理値は「`a`{.Agda} が名指す元はその要素と双模倣である」と述べる。`χ w`{.Agda} を `w`{.Agda} の**特性関数**と呼ぶ。
<!--/-->

```agda
    χ : Mem v → X → Ω
    χ w a = code (ix a ~ w .fst)
```

<!--en-->
Does the characteristic function forget anything about the member?

**Lemma** (`χ-inj`{.Agda}) It does not: for members `w`{.Agda} and `w'`{.Agda} of `v`{.Agda}, a path `χ w ≡ χ w'`{.Agda} gives `w ≡ w'`{.Agda}.
<!--zh-->
特征函数会不会丢失元素的信息？

**引理** (`χ-inj`{.Agda}) 不会：对 `v`{.Agda} 的元素 `w`{.Agda} 与 `w'`{.Agda}，路径 `χ w ≡ χ w'`{.Agda} 给出 `w ≡ w'`{.Agda}。
<!--ja-->
特性関数は要素について何かを忘れるだろうか。

**補題** (`χ-inj`{.Agda}) 忘れない。`v`{.Agda} の要素 `w`{.Agda} と `w'`{.Agda} に対し、パス `χ w ≡ χ w'`{.Agda} から `w ≡ w'`{.Agda} が得られる。
<!--/-->

```agda
    χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
```

<!--en-->
**Proof** Membership is a proposition, so by `Σ≡Prop`{.Agda} the goal becomes the path `w .fst ≡ w' .fst`{.Agda} in `V♯`{.Agda}. This path type is a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} may eliminate the membership `w .snd`{.Agda}, a sheaf existential of an index, into it. It remains to treat an actual index, which the helper `same`{.Agda} does.
<!--zh-->
**证明** 成员关系是命题，所以由 `Σ≡Prop`{.Agda}，目标化为 `V♯`{.Agda} 中的路径 `w .fst ≡ w' .fst`{.Agda}。由 `nullPath`{.Agda}，这个路径类型是零化命题，而成员关系证明 `w .snd`{.Agda} 是一个指标的层化存在量化，所以 `rec♯`{.Agda} 可以把它消去到这个命题中。接下来只需处理一个实际的指标，这由辅助定义 `same`{.Agda} 完成。
<!--ja-->
**証明** 帰属は命題なので、`Σ≡Prop`{.Agda} によりゴールは `V♯`{.Agda} のパス `w .fst ≡ w' .fst`{.Agda} となる。このパス型は `nullPath`{.Agda} により零化命題なので、`rec♯`{.Agda} で帰属の証明 `w .snd`{.Agda}、すなわち添字の層化存在量化をそこへ除去できる。残るのは実際の添字を扱うことであり、補助定義 `same`{.Agda} がそれを行う。
<!--/-->

```agda
    χ-inj w w' q = Σ≡Prop (λ u → isProp∈ᵗ u v)
      (rec♯ (Path♯ (w .fst) (w' .fst)) (nullPath _ _) same (w .snd))
      where
```

<!--en-->
Let `a`{.Agda} be an index with `p : ix a ≡ w .fst`{.Agda}. Then `≡→~ p`{.Agda} shows that `ix a`{.Agda} is bisimilar to `w .fst`{.Agda}. The truth values `ix a ~ w .fst`{.Agda} and `ix a ~ w' .fst`{.Agda} are equal by `eq`{.Agda} below, so `ix a`{.Agda} is bisimilar to `w' .fst`{.Agda} as well, and `~→≡`{.Agda} turns this into a path `ix a ≡ w' .fst`{.Agda}. Composing with the reverse of `p`{.Agda} gives the path from `w .fst`{.Agda} to `w' .fst`{.Agda}.
<!--zh-->
设 `a`{.Agda} 是带有 `p : ix a ≡ w .fst`{.Agda} 的指标。于是 `≡→~ p`{.Agda} 表明 `ix a`{.Agda} 与 `w .fst`{.Agda} 互模拟。由下面的 `eq`{.Agda}，真值 `ix a ~ w .fst`{.Agda} 与 `ix a ~ w' .fst`{.Agda} 相等，所以 `ix a`{.Agda} 也与 `w' .fst`{.Agda} 互模拟，而 `~→≡`{.Agda} 把它变成路径 `ix a ≡ w' .fst`{.Agda}。再与 `p`{.Agda} 的反向路径复合，就得到从 `w .fst`{.Agda} 到 `w' .fst`{.Agda} 的路径。
<!--ja-->
`a`{.Agda} を `p : ix a ≡ w .fst`{.Agda} をもつ添字とする。このとき `≡→~ p`{.Agda} は `ix a`{.Agda} が `w .fst`{.Agda} と双模倣であることを示す。下の `eq`{.Agda} により真理値 `ix a ~ w .fst`{.Agda} と `ix a ~ w' .fst`{.Agda} は等しいので、`ix a`{.Agda} は `w' .fst`{.Agda} とも双模倣であり、`~→≡`{.Agda} がこれをパス `ix a ≡ w' .fst`{.Agda} に変える。`p`{.Agda} の逆と合成すれば、`w .fst`{.Agda} から `w' .fst`{.Agda} へのパスが得られる。
<!--/-->

```agda
      same : fiber ix (w .fst) → w .fst ≡ w' .fst
      same (a , p) = sym p ∙ ~→≡ (ix a) (w' .fst) (subst ⟨_⟩♯ eq (≡→~ p))
        where
```

<!--en-->
The two truth values have the same code at `a`{.Agda}: this is the hypothesis `q`{.Agda} read pointwise by `funExt⁻`{.Agda}. Decoding a code returns its truth value (`decode-code`{.Agda}), so the two truth values are equal. Thus members with the same characteristic function are equal.
<!--zh-->
这两个真值在 `a`{.Agda} 处有相同的编码：这正是用 `funExt⁻`{.Agda} 逐点读取假设 `q`{.Agda} 的结果。对编码解码得回原来的真值 (`decode-code`{.Agda})，所以两个真值相等。因此特征函数相同的元素相等。
<!--ja-->
二つの真理値は `a`{.Agda} で同じ符号をもつ。これは仮定 `q`{.Agda} を `funExt⁻`{.Agda} で各点に読んだものである。符号を復号するとその真理値に戻る (`decode-code`{.Agda}) ので、二つの真理値は等しい。したがって特性関数が同じ要素は等しい。
<!--/-->

```agda
        eq : (ix a ~ w .fst) ≡ (ix a ~ w' .fst)
        eq = sym (decode-code _) ∙ cong decode (funExt⁻ q a) ∙ decode-code _
```

<!--en-->
Which functions `X → Ω`{.Agda} are characteristic functions of members? The answer is read off the fibres of `χ`{.Agda}.

**Construction** (`Fibₚ`{.Agda}) For `c : X → Ω`{.Agda}, `Fibₚ c`{.Agda} is the fibre of `χ`{.Agda} over `c`{.Agda}, as a proposition at level `ℓ-suc ℓ`{.Agda}; the subscript ₚ marks this packaging. Two points of the fibre have equal members by `χ-inj`{.Agda}, and their paths to `c`{.Agda} are equal because `X → Ω`{.Agda} is an h-set (`isSetΠ`{.Agda}, `isSetΩ`{.Agda}); `Σ≡Prop`{.Agda} combines the two.
<!--zh-->
哪些函数 `X → Ω`{.Agda} 是元素的特征函数？答案可以从 `χ`{.Agda} 的纤维读出。

**构造** (`Fibₚ`{.Agda}) 对 `c : X → Ω`{.Agda}，`Fibₚ c`{.Agda} 是 `χ`{.Agda} 在 `c`{.Agda} 之上的纤维，作为等级 `ℓ-suc ℓ`{.Agda} 上的命题；下标 ₚ 标明这种打包。由 `χ-inj`{.Agda}，纤维中两点的元素相等；由于 `X → Ω`{.Agda} 是 h-集合 (`isSetΠ`{.Agda}、`isSetΩ`{.Agda})，它们到 `c`{.Agda} 的路径也相等；`Σ≡Prop`{.Agda} 把两者合起来。
<!--ja-->
どの関数 `X → Ω`{.Agda} が要素の特性関数だろうか。答えは `χ`{.Agda} のファイバーから読み取れる。

**構成** (`Fibₚ`{.Agda}) `c : X → Ω`{.Agda} に対し、`Fibₚ c`{.Agda} は `c`{.Agda} 上の `χ`{.Agda} のファイバーを、レベル `ℓ-suc ℓ`{.Agda} の命題としてまとめたものである。下付き文字 ₚ はこのまとめ方を示す。ファイバーの二点の要素は `χ-inj`{.Agda} により等しく、それらの `c`{.Agda} へのパスは `X → Ω`{.Agda} が h-集合である (`isSetΠ`{.Agda}、`isSetΩ`{.Agda}) ので等しい。`Σ≡Prop`{.Agda} がこの二つを合わせる。
<!--/-->

```agda
    Fibₚ : (X → Ω) → hProp (ℓ-suc ℓ)
    Fibₚ c = fiber χ c , λ u u' →
      Σ≡Prop (λ _ → isSetΠ (λ _ → isSetΩ) _ _) (χ-inj (u .fst) (u' .fst) (u .snd ∙ sym (u' .snd)))
```

<!--en-->
**Lemma** (`nullFib`{.Agda}) For every `c`{.Agda}, the proposition `Fibₚ c`{.Agda} is null. The fibre is the Σ type, over the sheaf `Mem v`{.Agda} (`isSheafMem`{.Agda}), of the conditions `χ w ≡ c`{.Agda}. Each condition is a null proposition. Indeed `X → Ω`{.Agda} is a sheaf by `isSheafΠ`{.Agda} and `isSheafΩ`{.Agda}, and in a sheaf two elements equal under an irrefutable hypothesis are equal (`sepSheaf`{.Agda}). So the fibre is a sheaf by `isSheafΣnull`{.Agda}, and a proposition that is a sheaf is null (`isSheaf→null`{.Agda}).
<!--zh-->
**引理** (`nullFib`{.Agda}) 对每个 `c`{.Agda}，命题 `Fibₚ c`{.Agda} 是零化的。这个纤维是[层]{.term-ref #sheaf} `Mem v`{.Agda} (`isSheafMem`{.Agda}) 之上条件 `χ w ≡ c`{.Agda} 的 Σ 类型。每个条件都是零化命题：由 `isSheafΠ`{.Agda} 与 `isSheafΩ`{.Agda}，`X → Ω`{.Agda} 是[层]{.term-ref #sheaf}，而在[层]{.term-ref #sheaf}中，在不可反驳的假设之下相等的两个元素就相等 (`sepSheaf`{.Agda})。于是由 `isSheafΣnull`{.Agda}，纤维是[层]{.term-ref #sheaf}，而作为[层]{.term-ref #sheaf}的命题是零化的 (`isSheaf→null`{.Agda})。
<!--ja-->
**補題** (`nullFib`{.Agda}) どの `c`{.Agda} についても、命題 `Fibₚ c`{.Agda} は零化的である。このファイバーは、層 `Mem v`{.Agda} (`isSheafMem`{.Agda}) の上の条件 `χ w ≡ c`{.Agda} の Σ 型である。各条件は零化命題である。`X → Ω`{.Agda} は `isSheafΠ`{.Agda} と `isSheafΩ`{.Agda} により層であり、層では反論不能な仮定のもとで等しい二つの元は等しい (`sepSheaf`{.Agda}) からである。したがってファイバーは `isSheafΣnull`{.Agda} により層であり、層である命題は零化的である (`isSheaf→null`{.Agda})。
<!--/-->

```agda
    nullFib : (c : X → Ω) → isNull ℓ (Fibₚ c)
    nullFib c = isSheaf→null (Fibₚ c)
      (isSheafΣnull (isSheafMem v) (λ w → (χ w ≡ c) , isSetΠ (λ _ → isSetΩ) _ _)
        λ w P d → sepSheaf (isSheafΠ λ _ → isSheafΩ) P d (χ w) c)
```

<!--en-->
The fibre lies at level `ℓ-suc ℓ`{.Agda}, as `Mem v`{.Agda} does. We compare it with a type at level `ℓ`{.Agda} built from the indices alone.

**Construction** (`Hit`{.Agda}) For `c : X → Ω`{.Agda}, `Hit c`{.Agda} is the type of indices `a`{.Agda} whose member `(ix a , ∣ a , refl ∣♯)`{.Agda} has the characteristic function `c`{.Agda}; we say that such an index hits `c`{.Agda}. Several indices may name the same member, so `Hit c`{.Agda} need not be a proposition. The comparison uses the proposition `isIrrefutable (Hit c)`{.Agda}, which says that `Hit c`{.Agda} cannot be refuted.
<!--zh-->
纤维与 `Mem v`{.Agda} 一样位于等级 `ℓ-suc ℓ`{.Agda}。我们把它与一个只由指标构成、位于等级 `ℓ`{.Agda} 的类型比较。

**构造** (`Hit`{.Agda}) 对 `c : X → Ω`{.Agda}，`Hit c`{.Agda} 是这样的指标 `a`{.Agda} 所成的类型：它命名的元素 `(ix a , ∣ a , refl ∣♯)`{.Agda} 的特征函数是 `c`{.Agda}；我们说这样的指标命中 `c`{.Agda}。几个指标可能命名同一个元素，所以 `Hit c`{.Agda} 未必是命题。比较用的是命题 `isIrrefutable (Hit c)`{.Agda}，它说 `Hit c`{.Agda} 不可反驳。
<!--ja-->
ファイバーは、`Mem v`{.Agda} と同じくレベル `ℓ-suc ℓ`{.Agda} にある。これを、添字だけから作るレベル `ℓ`{.Agda} の型と比べる。

**構成** (`Hit`{.Agda}) `c : X → Ω`{.Agda} に対し、`Hit c`{.Agda} は、名指す要素 `(ix a , ∣ a , refl ∣♯)`{.Agda} の特性関数が `c`{.Agda} であるような添字 `a`{.Agda} の型である。このような添字は `c`{.Agda} に命中するという。いくつかの添字が同じ要素を名指しうるので、`Hit c`{.Agda} は命題とは限らない。比較に使うのは、`Hit c`{.Agda} が反論不能であることを述べる命題 `isIrrefutable (Hit c)`{.Agda} である。
<!--/-->

```agda
    Hit : (X → Ω) → Type ℓ
    Hit c = Σ[ a ∶ X ] (χ (ix a , ∣ a , refl ∣♯) ≡ c)
```

<!--en-->
**Lemma** (`Fib→`{.Agda}) If `c`{.Agda} is the characteristic function of a member `w`{.Agda}, then `Hit c`{.Agda} is irrefutable. Let `k`{.Agda} refute `Hit c`{.Agda}; the goal is an element of `⊥₀`{.Agda}. The membership `w .snd`{.Agda} is a sheaf existential of an index `u`{.Agda} with `ix (u .fst) ≡ w .fst`{.Agda}, and `absurd♯`{.Agda} refutes it once every such index is refuted. Each one hits `c`{.Agda}: applying the characteristic function to the path `u .snd`{.Agda} identifies the code of its member with `χ w`{.Agda}, which is `c`{.Agda} by `q`{.Agda}. So `k`{.Agda} refutes it.
<!--zh-->
**引理** (`Fib→`{.Agda}) 若 `c`{.Agda} 是元素 `w`{.Agda} 的特征函数，则 `Hit c`{.Agda} 不可反驳。设 `k`{.Agda} 反驳 `Hit c`{.Agda}；目标是 `⊥₀`{.Agda} 的元素。成员关系证明 `w .snd`{.Agda} 是满足 `ix (u .fst) ≡ w .fst`{.Agda} 的指标 `u`{.Agda} 的层化存在量化，只要每个这样的指标都被反驳，`absurd♯`{.Agda} 就反驳它。每个这样的指标都命中 `c`{.Agda}：对路径 `u .snd`{.Agda} 作用特征函数，就把它所命名元素的编码等同于 `χ w`{.Agda}，而由 `q`{.Agda}，这就是 `c`{.Agda}。所以 `k`{.Agda} 反驳了它。
<!--ja-->
**補題** (`Fib→`{.Agda}) `c`{.Agda} が要素 `w`{.Agda} の特性関数なら、`Hit c`{.Agda} は反論不能である。`k`{.Agda} が `Hit c`{.Agda} を反証するとする。ゴールは `⊥₀`{.Agda} の元である。帰属の証明 `w .snd`{.Agda} は `ix (u .fst) ≡ w .fst`{.Agda} を満たす添字 `u`{.Agda} の層化存在量化であり、そのような添字がどれも反証されれば `absurd♯`{.Agda} がそれを反証する。そのような添字はどれも `c`{.Agda} に命中する。パス `u .snd`{.Agda} に特性関数を作用させると、その添字が名指す要素の符号は `χ w`{.Agda} と同一視され、これは `q`{.Agda} により `c`{.Agda} である。したがって `k`{.Agda} がそれを反証する。
<!--/-->

```agda
    Fib→ : (c : X → Ω) → ⟨ Fibₚ c ⟩ → isIrrefutable (Hit c)
    Fib→ c (w , q) k = absurd♯
      (λ u → k (u .fst , cong (λ z a → code (ix a ~ z)) (u .snd) ∙ q)) (w .snd)
```

<!--en-->
**Lemma** (`Fib←`{.Agda}) Conversely, if `Hit c`{.Agda} is irrefutable, then the fibre over `c`{.Agda} is inhabited. The type `Hit c`{.Agda} lies at level `ℓ`{.Agda}, the level of the irrefutable propositions that test nullness here, so `¬¬→∥∥♯₀`{.Agda} turns the hypothesis into a sheaf existential. The fibre is null by `nullFib`{.Agda}, so `rec♯`{.Agda} eliminates the sheaf existential into it, and it remains to treat an actual index `u`{.Agda} that hits `c`{.Agda}. That index names the member `(ix (u .fst) , ∣ u .fst , refl ∣♯)`{.Agda}, whose characteristic function is `c`{.Agda} by `u .snd`{.Agda}.
<!--zh-->
**引理** (`Fib←`{.Agda}) 反过来，若 `Hit c`{.Agda} 不可反驳，则 `c`{.Agda} 之上的纤维有元素。类型 `Hit c`{.Agda} 位于等级 `ℓ`{.Agda}，即这里检验零化性的不可反驳命题所在的等级，所以 `¬¬→∥∥♯₀`{.Agda} 把假设变成层化存在量化。由 `nullFib`{.Agda} 纤维是零化的，所以 `rec♯`{.Agda} 把层化存在量化消去到纤维中，接下来只需处理一个命中 `c`{.Agda} 的实际指标 `u`{.Agda}。这个指标命名元素 `(ix (u .fst) , ∣ u .fst , refl ∣♯)`{.Agda}，由 `u .snd`{.Agda}，它的特征函数是 `c`{.Agda}。
<!--ja-->
**補題** (`Fib←`{.Agda}) 逆に、`Hit c`{.Agda} が反論不能なら、`c`{.Agda} 上のファイバーは元をもつ。型 `Hit c`{.Agda} はレベル `ℓ`{.Agda}、すなわちここで零化性を検査する反論不能な命題のレベルにあるので、`¬¬→∥∥♯₀`{.Agda} が仮定を層化存在量化に変える。ファイバーは `nullFib`{.Agda} により零化的なので、`rec♯`{.Agda} が層化存在量化をファイバーへ除去し、残るのは `c`{.Agda} に命中する実際の添字 `u`{.Agda} を扱うことである。その添字は要素 `(ix (u .fst) , ∣ u .fst , refl ∣♯)`{.Agda} を名指し、その特性関数は `u .snd`{.Agda} により `c`{.Agda} である。
<!--/-->

```agda
    Fib← : (c : X → Ω) → isIrrefutable (Hit c) → ⟨ Fibₚ c ⟩
    Fib← c nn = rec♯ (Fibₚ c) (nullFib c)
      (λ u → (ix (u .fst) , ∣ u .fst , refl ∣♯) , u .snd) (¬¬→∥∥♯₀ nn)
```

<!--en-->
**Lemma** (`Fib≃`{.Agda}) For every `c`{.Agda}, the fibre over `c`{.Agda} is equivalent to `isIrrefutable (Hit c)`{.Agda}: both are propositions, and `Fib→`{.Agda} and `Fib←`{.Agda} are the two implications (`propBiimpl→Equiv`{.Agda}).
<!--zh-->
**引理** (`Fib≃`{.Agda}) 对每个 `c`{.Agda}，`c`{.Agda} 之上的纤维等价于 `isIrrefutable (Hit c)`{.Agda}：两者都是命题，而 `Fib→`{.Agda} 与 `Fib←`{.Agda} 是两个方向的蕴涵 (`propBiimpl→Equiv`{.Agda})。
<!--ja-->
**補題** (`Fib≃`{.Agda}) どの `c`{.Agda} についても、`c`{.Agda} 上のファイバーは `isIrrefutable (Hit c)`{.Agda} と同値である。どちらも命題であり、`Fib→`{.Agda} と `Fib←`{.Agda} が二つの含意である (`propBiimpl→Equiv`{.Agda})。
<!--/-->

```agda
    Fib≃ : (c : X → Ω) → ⟨ Fibₚ c ⟩ ≃ isIrrefutable (Hit c)
    Fib≃ c = propBiimpl→Equiv (Fibₚ c .snd) (isProp→ isProp⊥) (Fib→ c) (Fib← c)
```

<!--en-->
In the figure, the three boxes are the index type $X$, the type $\mathsf{Mem}\,v$ of members and the type $X \to \Omega$ of characteristic functions, with their universe levels below. Write $\iota$ for the map that sends an index `a`{.Agda} to the member `(ix a , ∣ a , refl ∣♯)`{.Agda} that it names. The indices $a_1$ and $a_2$ name the same member $w_1$, and the dashed outline groups them as the indices that hit $c_1 = \chi\,w_1$. No member has the characteristic function $c_3$, and no index hits it. The figure draws every member as the value of an index. In general a member is the value of an index only in the sense of the sheaf existential. This is why `Fib≃`{.Agda} uses the irrefutability of `Hit c`{.Agda} and not `Hit c`{.Agda} itself.
<!--zh-->
图中的三个框依次是指标类型 $X$、元素类型 $\mathsf{Mem}\,v$ 与特征函数的类型 $X \to \Omega$，框下标出它们的宇宙等级。把指标 `a`{.Agda} 送到它所命名的元素 `(ix a , ∣ a , refl ∣♯)`{.Agda} 的映射记作 $\iota$。指标 $a_1$ 与 $a_2$ 命名同一个元素 $w_1$，虚线框把它们圈在一起，它们正是命中 $c_1 = \chi\,w_1$ 的指标。没有元素以 $c_3$ 为特征函数，也没有指标命中它。图中把每个元素都画成某个指标的取值；一般而言，元素只在层化存在量化的意义下是指标的取值，这就是 `Fib≃`{.Agda} 用 `Hit c`{.Agda} 的不可反驳性、而不用 `Hit c`{.Agda} 本身的原因。
<!--ja-->
図中の三つの枠は、添字の型 $X$、要素の型 $\mathsf{Mem}\,v$、特性関数の型 $X \to \Omega$ であり、その下に宇宙レベルを記す。添字 `a`{.Agda} をそれが名指す要素 `(ix a , ∣ a , refl ∣♯)`{.Agda} に送る写像を $\iota$ と書く。添字 $a_1$ と $a_2$ は同じ要素 $w_1$ を名指し、破線の枠はそれらを $c_1 = \chi\,w_1$ に命中する添字としてまとめる。特性関数が $c_3$ である要素はなく、$c_3$ に命中する添字もない。図ではどの要素もある添字の値として描いている。一般には要素は層化存在量化の意味でしか添字の値でなく、そのため `Fib≃`{.Agda} は `Hit c`{.Agda} そのものではなく、その反論不能性を用いる。
<!--/-->

<figure class="book-diagram path-figure" id="fig-presented-members" aria-describedby="fig-presented-members-caption">
<div class="diagram-framed">
<div class="path-stage" style="aspect-ratio:480/300">
<svg viewBox="0 0 480 300" aria-hidden="true" focusable="false">
<rect class="diagram-space-shape" x="10" y="50" width="120" height="210"/>
<rect class="diagram-space-shape" x="180" y="50" width="120" height="210"/>
<rect class="diagram-space-shape" x="350" y="50" width="120" height="210"/>
<path class="diagram-guide" d="M28 72 H106 V168 H28 Z"/>
<path class="diagram-map-line" d="M90.9 96 L234.1 119"/>
<path class="diagram-map-tip" d="M226.5 121.9 L234.1 119 L227.8 114"/>
<path class="diagram-map-line" d="M90.9 144 L234.1 121"/>
<path class="diagram-map-tip" d="M227.8 126 L234.1 121 L226.5 118.1"/>
<path class="diagram-map-line" d="M91 215 L234 215"/>
<path class="diagram-map-tip" d="M227 219 L234 215 L227 211"/>
<path class="diagram-map-line" d="M246 120 L389 120"/>
<path class="diagram-map-tip" d="M382 124 L389 120 L382 116"/>
<path class="diagram-map-line" d="M246 215 L389 215"/>
<path class="diagram-map-tip" d="M382 219 L389 215 L382 211"/>
<circle class="diagram-point" cx="85" cy="95" r="4"/>
<circle class="diagram-point" cx="85" cy="145" r="4"/>
<circle class="diagram-point" cx="85" cy="215" r="4"/>
<circle class="diagram-point" cx="240" cy="120" r="4"/>
<circle class="diagram-point" cx="240" cy="215" r="4"/>
<circle class="diagram-point" cx="395" cy="120" r="4"/>
<circle class="diagram-point" cx="395" cy="215" r="4"/>
<circle class="diagram-point" cx="395" cy="78" r="4"/>
</svg>
<span class="path-label" style="left:14.58%;top:10%">$X$</span>
<span class="path-label" style="left:50%;top:10%">$\mathsf{Mem}\,v$</span>
<span class="path-label" style="left:85.42%;top:10%">$X \to \Omega$</span>
<span class="path-label" style="left:14.58%;top:94%">$\ell$</span>
<span class="path-label" style="left:50%;top:94%">$\ell+1$</span>
<span class="path-label" style="left:85.42%;top:94%">$\ell$</span>
<span class="path-label" style="left:11.67%;top:31.67%">$a_1$</span>
<span class="path-label" style="left:11.67%;top:48.33%">$a_2$</span>
<span class="path-label" style="left:11.67%;top:71.67%">$a_3$</span>
<span class="path-label" style="left:50%;top:48%">$w_1$</span>
<span class="path-label" style="left:50%;top:79.67%">$w_2$</span>
<span class="path-label" style="left:88.54%;top:26%">$c_3$</span>
<span class="path-label" style="left:88.54%;top:40%">$c_1$</span>
<span class="path-label" style="left:88.54%;top:71.67%">$c_2$</span>
<span class="path-label" style="left:32.29%;top:28.67%">$\iota$</span>
<span class="path-label" style="left:66.25%;top:34%">$\chi$</span>
</div>
</div>
<figcaption id="fig-presented-members-caption">
<!--en-->
Distinct members have distinct characteristic functions, and a function $c$ is the characteristic function of a member exactly when $\mathsf{Hit}\,c$ cannot be refuted
<!--zh-->
不同的元素有不同的特征函数；函数 $c$ 是某个元素的特征函数，当且仅当 $\mathsf{Hit}\,c$ 不可反驳
<!--ja-->
異なる要素は異なる特性関数をもち、関数 $c$ がある要素の特性関数であるのは $\mathsf{Hit}\,c$ が反論不能であるときに限る
<!--/-->
</figcaption>
</figure>

<!--en-->
**Theorem** (`settSmall`{.Agda}) The type of members of `v`{.Agda} is essentially small. The small type is `Σ[ c ∶ (X → Ω) ] isIrrefutable (Hit c)`{.Agda}, the characteristic functions that cannot be refuted to be hit. It lies at level `ℓ`{.Agda} because `X → Ω`{.Agda} and every `isIrrefutable (Hit c)`{.Agda} do. The equivalence first replaces each `isIrrefutable (Hit c)`{.Agda} by the fibre over `c`{.Agda}, using `Fib≃`{.Agda} inside the Σ type (`Σ-cong-equiv-snd`{.Agda}). It then collects the fibres of `χ`{.Agda} into its domain `Mem v`{.Agda} (`totalEquiv χ`{.Agda}).
<!--zh-->
**定理** (`settSmall`{.Agda}) `v`{.Agda} 的元素类型本质上是小的。小类型是 `Σ[ c ∶ (X → Ω) ] isIrrefutable (Hit c)`{.Agda}，即被命中这件事不可反驳的那些特征函数。由于 `X → Ω`{.Agda} 与每个 `isIrrefutable (Hit c)`{.Agda} 都在等级 `ℓ`{.Agda}，它也在等级 `ℓ`{.Agda}。所需的等价先借助 `Σ-cong-equiv-snd`{.Agda} 在 Σ 类型内部使用 `Fib≃`{.Agda}，把每个 `isIrrefutable (Hit c)`{.Agda} 换成 `c`{.Agda} 之上的纤维；再把 `χ`{.Agda} 的各纤维汇集成它的定义域 `Mem v`{.Agda} (`totalEquiv χ`{.Agda})。
<!--ja-->
**定理** (`settSmall`{.Agda}) `v`{.Agda} の要素の型は本質的に小さい。小さな型は `Σ[ c ∶ (X → Ω) ] isIrrefutable (Hit c)`{.Agda}、すなわち命中されることが反論不能な特性関数である。`X → Ω`{.Agda} とどの `isIrrefutable (Hit c)`{.Agda} もレベル `ℓ`{.Agda} にあるので、これもレベル `ℓ`{.Agda} にある。同値は、まず `Σ-cong-equiv-snd`{.Agda} により Σ 型の内側で `Fib≃`{.Agda} を使い、各 `isIrrefutable (Hit c)`{.Agda} を `c`{.Agda} 上のファイバーに置き換える。次に `χ`{.Agda} のファイバーをその定義域 `Mem v`{.Agda} にまとめる (`totalEquiv χ`{.Agda})。
<!--/-->

```agda
  settSmall : isEssSmall (Mem v)
  settSmall = (Σ[ c ∶ (X → Ω) ] isIrrefutable (Hit c))
            , compEquiv (Σ-cong-equiv-snd λ c → invEquiv (Fib≃ c)) (invEquiv (totalEquiv χ))
```

</div>
</details>

<!--en-->
## Every set has a small type of members

The two cases now combine. From a case for presented sets and a case for glued sets, the eliminator `elimProp`{.Agda} of `V♯`{.Agda} proves a family of propositions for every set. The path constructors need no case, because the family is propositional. Being essentially small is a proposition (`isPropIsEssSmall`{.Agda}). The table compares the two cases.

| set | small type of members | induction hypothesis | assumption |
|---|---|---|---|
| `sett X ix`{.Agda} | characteristic functions hit irrefutably | not used | `Ω♯r`{.Agda} |
| `glue P d h`{.Agda} | families of small types of the parts | used | none |
: The two cases of `small`{.Agda}
<!--zh-->
## 每个集合的元素类型都是小的

现在把两种情形合起来。`V♯`{.Agda} 的消去子 `elimProp`{.Agda} 由呈现集合的情形与粘合集合的情形，对每个集合证明一族命题；由于这一族取值于命题，路径构造子不需要单独的情形。本质上是小的这一性质是命题 (`isPropIsEssSmall`{.Agda})。下表比较这两种情形。

| 集合 | 小的元素类型 | 归纳假设 | 假设 |
|---|---|---|---|
| `sett X ix`{.Agda} | 被命中不可反驳的特征函数 | 不用 | `Ω♯r`{.Agda} |
| `glue P d h`{.Agda} | 各部分小类型所成的族 | 用到 | 无 |
: `small`{.Agda} 的两种情形
<!--ja-->
## すべての集合の要素の型は小さい

ここで二つの場合をまとめる。`V♯`{.Agda} の除去子 `elimProp`{.Agda} は、提示された集合の場合と貼り合わせた集合の場合から、命題の族をすべての集合について証明する。族が命題に値をとるので、パスの構成子には場合が要らない。本質的に小さいことは命題である (`isPropIsEssSmall`{.Agda})。表は二つの場合を比べる。

| 集合 | 要素の小さな型 | 帰納法の仮定 | 仮定 |
|---|---|---|---|
| `sett X ix`{.Agda} | 命中されることが反論不能な特性関数 | 使わない | `Ω♯r`{.Agda} |
| `glue P d h`{.Agda} | 各部分の小さな型の族 | 使う | なし |
: `small`{.Agda} の二つの場合
<!--/-->

<!--en-->
**Theorem** (`small`{.Agda}) For every set `v`{.Agda}, the type `Mem v`{.Agda} is essentially small. The case of `sett X ix`{.Agda} is `settSmall X ix`{.Agda}, which ignores the induction hypothesis, and the case of `glue P d h`{.Agda} is `glueSmall`{.Agda} applied to the induction hypothesis `ih`{.Agda}.
<!--zh-->
**定理** (`small`{.Agda}) 对每个集合 `v`{.Agda}，类型 `Mem v`{.Agda} 本质上是小的。`sett X ix`{.Agda} 的情形是 `settSmall X ix`{.Agda}，它不用归纳假设；`glue P d h`{.Agda} 的情形是把 `glueSmall`{.Agda} 作用于归纳假设 `ih`{.Agda}。
<!--ja-->
**定理** (`small`{.Agda}) すべての集合 `v`{.Agda} について、型 `Mem v`{.Agda} は本質的に小さい。`sett X ix`{.Agda} の場合は帰納法の仮定を使わない `settSmall X ix`{.Agda} であり、`glue P d h`{.Agda} の場合は帰納法の仮定 `ih`{.Agda} に `glueSmall`{.Agda} を適用したものである。
<!--/-->

```agda
small : (v : V♯) → isEssSmall (Mem v)
small = elimProp (λ v → isPropIsEssSmall (Mem v)) (λ X ix _ → settSmall X ix)
                 (λ P d h ih → glueSmall P d h ih)
```

<!--en-->
## The canonical presentation

The theorem gives each set a small type of members, and the preceding chapter gave each membership a small copy (`∈-small`{.Agda}). This section names both small forms and embeds the small type of members into the hierarchy. It then proves the laws by which the indices name the members of a set.

**Definition** (`_∈ₛ_`{.Agda}) For sets `a`{.Agda} and `b`{.Agda}, we write `a ∈ₛ b`{.Agda} for the small copy of the membership proposition given by `∈-small a b`{.Agda}, a proposition at level `ℓ`{.Agda}. The subscript ₛ reads *small*. No assumption is involved.
<!--zh-->
## 典范呈现

上面的定理给每个集合一个小的元素类型，上一章则给每个成员关系一个小副本 (`∈-small`{.Agda})。本节为这两种小形式命名，把小的元素类型嵌入累积层级，并证明它的指标如何命名集合的元素。

**定义** (`_∈ₛ_`{.Agda}) 给定集合 `a`{.Agda} 与 `b`{.Agda}，我们把 `∈-small a b`{.Agda} 给出的成员关系命题的小副本记作 `a ∈ₛ b`{.Agda}，它是等级 `ℓ`{.Agda} 上的命题。下标 ₛ 读作*小*。这里不涉及任何假设。
<!--ja-->
## 正準な提示

上の定理はどの集合にも要素の小さな型を与え、前章はどの帰属にも小さな複製を与えた (`∈-small`{.Agda})。本節では、この二つの小さな形に名前を付け、要素の小さな型を累積階層に埋め込み、その添字が集合の要素を名指す法則を示す。

**定義** (`_∈ₛ_`{.Agda}) 集合 `a`{.Agda} と `b`{.Agda} に対し、`∈-small a b`{.Agda} が与える帰属の命題の小さな複製を `a ∈ₛ b`{.Agda} と書く。これはレベル `ℓ`{.Agda} の命題である。下付き文字 ₛ は*小さい*と読む。仮定は何も関わらない。
<!--/-->

```agda
infix 20 _∈ₛ_
_∈ₛ_ : V♯ → V♯ → hProp ℓ
a ∈ₛ b = ∈-small a b .fst
```

<!--en-->
**Fact** (`∈∈ₛ`{.Agda}) Membership and its small copy imply each other: the two maps are the two directions of the equivalence in `∈-small a b`{.Agda}.
<!--zh-->
**事实** (`∈∈ₛ`{.Agda}) 成员关系与它的小副本互相蕴涵：两个映射就是 `∈-small a b`{.Agda} 中那个等价的两个方向。
<!--ja-->
**事実** (`∈∈ₛ`{.Agda}) 帰属とその小さな複製は互いに含意する。二つの写像は `∈-small a b`{.Agda} の同値の二つの向きである。
<!--/-->

```agda
∈∈ₛ : {a b : V♯} → (a ∈ᵗ b → ⟨ a ∈ₛ b ⟩) × (⟨ a ∈ₛ b ⟩ → a ∈ᵗ b)
∈∈ₛ {a} {b} = equivFun (∈-small a b .snd) , invEq (∈-small a b .snd)
```

<!--en-->
**Definition** (`⟪_⟫`{.Agda}) For a set `v`{.Agda}, the small type `⟪ v ⟫`{.Agda} is the first component of `small v`{.Agda}; we call its elements the indices of `v`{.Agda}. With the map `⟪_⟫↪`{.Agda} below, it is the **canonical presentation** of `v`{.Agda}. The definition is sealed with `opaque`{.Agda}, so outside this block only the equivalence `⟪_⟫≃`{.Agda} below says what `⟪ v ⟫`{.Agda} is.
<!--zh-->
**定义** (`⟪_⟫`{.Agda}) 给定集合 `v`{.Agda}，小类型 `⟪ v ⟫`{.Agda} 是 `small v`{.Agda} 的第一分量；我们把它的元素称为 `v`{.Agda} 的指标。连同下面的映射 `⟪_⟫↪`{.Agda}，它就是 `v`{.Agda} 的**典范呈现**。这个定义用 `opaque`{.Agda} 封住，所以在这一块之外，只有下面的等价 `⟪_⟫≃`{.Agda} 说明 `⟪ v ⟫`{.Agda} 是什么。
<!--ja-->
**定義** (`⟪_⟫`{.Agda}) 集合 `v`{.Agda} に対し、小さな型 `⟪ v ⟫`{.Agda} は `small v`{.Agda} の第一成分である。その元を `v`{.Agda} の添字と呼ぶ。下の写像 `⟪_⟫↪`{.Agda} と合わせたものが、`v`{.Agda} の**正準な提示**である。この定義は `opaque`{.Agda} で封じられているので、このブロックの外で `⟪ v ⟫`{.Agda} が何であるかを述べるのは、下の同値 `⟪_⟫≃`{.Agda} だけである。
<!--/-->

```agda
opaque
  ⟪_⟫ : V♯ → Type ℓ
  ⟪ v ⟫ = small v .fst
```

<!--en-->
**Construction** (`⟪_⟫≃`{.Agda}) For a set `v`{.Agda}, `⟪ v ⟫≃`{.Agda} is the equivalence between `⟪ v ⟫`{.Agda} and `Mem v`{.Agda}, the second component of `small v`{.Agda}.
<!--zh-->
**构造** (`⟪_⟫≃`{.Agda}) 给定集合 `v`{.Agda}，`⟪ v ⟫≃`{.Agda} 是 `⟪ v ⟫`{.Agda} 与 `Mem v`{.Agda} 之间的等价，即 `small v`{.Agda} 的第二分量。
<!--ja-->
**構成** (`⟪_⟫≃`{.Agda}) 集合 `v`{.Agda} に対し、`⟪ v ⟫≃`{.Agda} は `⟪ v ⟫`{.Agda} と `Mem v`{.Agda} の間の同値であり、`small v`{.Agda} の第二成分である。
<!--/-->

```agda
  ⟪_⟫≃ : (v : V♯) → ⟪ v ⟫ ≃ Mem v
  ⟪ v ⟫≃ = small v .snd
```

<!--en-->
**Construction** (`⟪_⟫↪`{.Agda}) An index `m : ⟪ v ⟫`{.Agda} names an element of the hierarchy, the first component of the member `equivFun ⟪ v ⟫≃ m`{.Agda}. The hooked arrow reads *embeds*: distinct indices name distinct elements, as `↪-inj`{.Agda} below shows.
<!--zh-->
**构造** (`⟪_⟫↪`{.Agda}) 指标 `m : ⟪ v ⟫`{.Agda} 命名累积层级的一个元素，即元素 `equivFun ⟪ v ⟫≃ m`{.Agda} 的第一分量。带钩的箭头读作*嵌入*：不同的指标命名不同的元素，下面的 `↪-inj`{.Agda} 证明这一点。
<!--ja-->
**構成** (`⟪_⟫↪`{.Agda}) 添字 `m : ⟪ v ⟫`{.Agda} は累積階層の元を名指す。それは要素 `equivFun ⟪ v ⟫≃ m`{.Agda} の第一成分である。鉤付きの矢印は*埋め込む*と読む。異なる添字は異なる元を名指し、下の `↪-inj`{.Agda} がこれを示す。
<!--/-->

```agda
⟪_⟫↪ : (v : V♯) → ⟪ v ⟫ → V♯
⟪ v ⟫↪ m = equivFun ⟪ v ⟫≃ m .fst
```

<!--en-->
**Lemma** (`member`{.Agda}) For a set `v`{.Agda} and an index `m`{.Agda}, the element `⟪ v ⟫↪ m`{.Agda} belongs to `v`{.Agda}. The proof is the second component of the same member.
<!--zh-->
**引理** (`member`{.Agda}) 给定集合 `v`{.Agda} 与指标 `m`{.Agda}，元素 `⟪ v ⟫↪ m`{.Agda} 属于 `v`{.Agda}。证明是同一个元素的第二分量。
<!--ja-->
**補題** (`member`{.Agda}) 集合 `v`{.Agda} と添字 `m`{.Agda} に対し、元 `⟪ v ⟫↪ m`{.Agda} は `v`{.Agda} に属する。証明は同じ要素の第二成分である。
<!--/-->

```agda
member : (v : V♯) (m : ⟪ v ⟫) → ⟪ v ⟫↪ m ∈ᵗ v
member v m = equivFun ⟪ v ⟫≃ m .snd
```

<!--en-->
**Lemma** (`∈-asFiber`{.Agda}) Conversely, a membership `r : z ∈ᵗ v`{.Agda} gives an index `m`{.Agda} with `⟪ v ⟫↪ m ≡ z`{.Agda}, as data and with no truncation. The index is the inverse of the equivalence applied to the member `(z , r)`{.Agda}, and the round-trip law `secEq`{.Agda} gives the path. A membership in a presented set is only a sheaf existential of an index; through the canonical presentation it yields an actual index.
<!--zh-->
**引理** (`∈-asFiber`{.Agda}) 反过来，成员关系证明 `r : z ∈ᵗ v`{.Agda} 给出满足 `⟪ v ⟫↪ m ≡ z`{.Agda} 的指标 `m`{.Agda}，它是数据，无需截断。这个指标是把等价的逆作用于元素 `(z , r)`{.Agda} 的结果，往返律 `secEq`{.Agda} 给出那条路径。呈现集合的成员关系只是一个指标的层化存在量化；经由典范呈现，它给出一个实际的指标。
<!--ja-->
**補題** (`∈-asFiber`{.Agda}) 逆に、帰属の証明 `r : z ∈ᵗ v`{.Agda} は `⟪ v ⟫↪ m ≡ z`{.Agda} を満たす添字 `m`{.Agda} を、切り詰めなしのデータとして与える。その添字は要素 `(z , r)`{.Agda} に同値の逆を適用したものであり、往復則 `secEq`{.Agda} がパスを与える。提示された集合への帰属は添字の層化存在量化にすぎないが、正準な提示を通せば実際の添字が得られる。
<!--/-->

```agda
∈-asFiber : {z v : V♯} → z ∈ᵗ v → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z)
∈-asFiber {z} {v} r = invEq ⟪ v ⟫≃ (z , r) , cong (λ w → w .fst) (secEq ⟪ v ⟫≃ (z , r))
```

<!--en-->
**Lemma** (`↪-inj`{.Agda}) For indices `m`{.Agda} and `n`{.Agda} of `v`{.Agda}, a path `⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} gives `m ≡ n`{.Agda}. Membership is a proposition, so `Σ≡Prop`{.Agda} lifts the path between the elements to a path between the members. The inverse of the equivalence carries it to the indices, and the round-trip law `retEq`{.Agda} identifies the results with `m`{.Agda} and `n`{.Agda}.
<!--zh-->
**引理** (`↪-inj`{.Agda}) 对 `v`{.Agda} 的指标 `m`{.Agda} 与 `n`{.Agda}，路径 `⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} 给出 `m ≡ n`{.Agda}。成员关系是命题，所以 `Σ≡Prop`{.Agda} 把元素之间的路径提升为 `Mem v`{.Agda} 中的路径。等价的逆把它带到指标，往返律 `retEq`{.Agda} 再把结果等同于 `m`{.Agda} 与 `n`{.Agda}。
<!--ja-->
**補題** (`↪-inj`{.Agda}) `v`{.Agda} の添字 `m`{.Agda} と `n`{.Agda} に対し、パス `⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n`{.Agda} から `m ≡ n`{.Agda} が得られる。帰属は命題なので、`Σ≡Prop`{.Agda} が元の間のパスを `Mem v`{.Agda} のパスに持ち上げる。同値の逆がそれを添字へ運び、往復則 `retEq`{.Agda} が結果を `m`{.Agda} と `n`{.Agda} に同一視する。
<!--/-->

```agda
↪-inj : {v : V♯} {m n : ⟪ v ⟫} → ⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n → m ≡ n
↪-inj {v} {m} {n} p = sym (retEq ⟪ v ⟫≃ m)
  ∙ cong (invEq ⟪ v ⟫≃) (Σ≡Prop (λ z → isProp∈ᵗ z v) p)
  ∙ retEq ⟪ v ⟫≃ n
```

<!--en-->
Which propositions about the members of a set have small copies? A sheaf existential over the members of `v`{.Agda} quantifies over all of `V♯`{.Agda}, a type at level `ℓ-suc ℓ`{.Agda}, although only members of `v`{.Agda} can be witnesses.

**Lemma** (`∃∈-small`{.Agda}) Let `v`{.Agda} be a set and `B`{.Agda} a family of propositions on `V♯`{.Agda} with small copies `sB`{.Agda}. Then the sheaf existential that some member of `v`{.Agda} satisfies `B`{.Agda} has a small copy.
<!--zh-->
关于集合元素的哪些命题有小副本？关于 `v`{.Agda} 的元素的层化存在量化要对整个 `V♯`{.Agda} 量化，这是等级 `ℓ-suc ℓ`{.Agda} 上的类型，尽管只有 `v`{.Agda} 的元素才能充当见证。

**引理** (`∃∈-small`{.Agda}) 给定集合 `v`{.Agda} 以及 `V♯`{.Agda} 上带有小副本 `sB`{.Agda} 的命题族 `B`{.Agda}，「`v`{.Agda} 的某个元素满足 `B`{.Agda}」这一层化存在量化有小副本。
<!--ja-->
集合の要素についてのどの命題が小さな複製をもつだろうか。`v`{.Agda} の要素についての層化存在量化は、レベル `ℓ-suc ℓ`{.Agda} の型である `V♯`{.Agda} 全体にわたって量化する。しかし証人になれるのは `v`{.Agda} の要素だけである。

**補題** (`∃∈-small`{.Agda}) 集合 `v`{.Agda} と、小さな複製 `sB`{.Agda} をもつ `V♯`{.Agda} 上の命題の族 `B`{.Agda} に対し、`v`{.Agda} のある要素が `B`{.Agda} を満たすという層化存在量化は小さな複製をもつ。
<!--/-->

```agda
∃∈-small : ∀ {ℓb} (v : V♯) (B : V♯ → hProp ℓb) → ((z : V♯) → hasSize ℓ (B z))
         → hasSize ℓ ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Proof** By `∥∥♯-small`{.Agda}, a sheaf existential over a type has a small copy as soon as that type has maps to and from a type at level `ℓ`{.Agda}. We take the indices `m`{.Agda} of `v`{.Agda} at which the small copy of `B`{.Agda} holds, the type `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩`{.Agda}. It remains to give the two maps.
<!--zh-->
**证明** 由 `∥∥♯-small`{.Agda}，只要一个类型与某个等级 `ℓ`{.Agda} 上的类型之间有来回映射，它上面的层化存在量化就有小副本。我们取使 `B`{.Agda} 的小副本成立的那些 `v`{.Agda} 的指标 `m`{.Agda}，即类型 `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩`{.Agda}。接下来要给出两个映射。
<!--ja-->
**証明** `∥∥♯-small`{.Agda} により、ある型の上の層化存在量化は、その型とレベル `ℓ`{.Agda} の型との間に往復の写像があれば小さな複製をもつ。`B`{.Agda} の小さな複製が成り立つ `v`{.Agda} の添字 `m`{.Agda}、すなわち型 `Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩`{.Agda} をとる。残るのは二つの写像を与えることである。
<!--/-->

```agda
∃∈-small v B sB = ∥∥♯-small (Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩) to from
  where
```

<!--en-->
The map `to`{.Agda} sends a witness `z`{.Agda} to the index that `∈-asFiber`{.Agda} gives for its membership. It carries the proof of `B z`{.Agda} back along the path from the named element to `z`{.Agda}, and into the small copy.
<!--zh-->
映射 `to`{.Agda} 把见证 `z`{.Agda} 送到 `∈-asFiber`{.Agda} 为其成员关系给出的指标。它沿从所命名元素到 `z`{.Agda} 的路径把 `B z`{.Agda} 的证明反向搬运，再放进小副本。
<!--ja-->
写像 `to`{.Agda} は、証人 `z`{.Agda} を、その帰属から `∈-asFiber`{.Agda} が与える添字へ送る。`B z`{.Agda} の証明は、名指された元から `z`{.Agda} へのパスに沿って逆向きに運ばれ、小さな複製へ移される。
<!--/-->

```agda
  to : Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩) → Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩
  to (z , z∈ , b) = ∈-asFiber z∈ .fst
    , equivFun (sB (⟪ v ⟫↪ (∈-asFiber z∈ .fst)) .snd) (subst (λ w → ⟨ B w ⟩) (sym (∈-asFiber z∈ .snd)) b)
```

<!--en-->
The map `from`{.Agda} sends an index `m`{.Agda} to the element `⟪ v ⟫↪ m`{.Agda}, which belongs to `v`{.Agda} by `member`{.Agda}, and reads the small copy back as a proof of `B`{.Agda}. Thus the small copy needs no assumption beyond the Ω♯-resizing that builds `⟪ v ⟫`{.Agda}.
<!--zh-->
映射 `from`{.Agda} 把指标 `m`{.Agda} 送到元素 `⟪ v ⟫↪ m`{.Agda}，由 `member`{.Agda}，它属于 `v`{.Agda}；小副本则被读回为 `B`{.Agda} 的证明。因此这个小副本除了构造 `⟪ v ⟫`{.Agda} 所用的 Ω♯ 降级之外，不需要任何假设。
<!--ja-->
写像 `from`{.Agda} は、添字 `m`{.Agda} を `member`{.Agda} により `v`{.Agda} に属する元 `⟪ v ⟫↪ m`{.Agda} に送り、小さな複製を `B`{.Agda} の証明として読み戻す。したがってこの小さな複製は、`⟪ v ⟫`{.Agda} を作る Ω♯ リサイズのほかに仮定を必要としない。
<!--/-->

```agda
  from : Σ[ m ∶ ⟪ v ⟫ ] ⟨ sB (⟪ v ⟫↪ m) .fst ⟩ → Σ[ z ∶ V♯ ] ((z ∈ᵗ v) × ⟨ B z ⟩)
  from (m , s) = ⟪ v ⟫↪ m , member v m , invEq (sB (⟪ v ⟫↪ m) .snd) s
```

<!--en-->
## Sheaf structure and extraction

Through the equivalence `⟪ v ⟫≃`{.Agda}, the canonical presentation inherits the structure of `Mem v`{.Agda}: it is a sheaf and an h-set. A sheaf existential cannot in general be opened to give data. It can when the target is a sheaf and the witness is unique, and the canonical presentation is such a target.

**Lemma** (`isSheaf⟪⟫`{.Agda}) For a set `a`{.Agda}, the type `⟪ a ⟫`{.Agda} is a sheaf: `isSheaf≃`{.Agda} carries the sheaf property of `Mem a`{.Agda} (`isSheafMem`{.Agda}) along `⟪ a ⟫≃`{.Agda}.
<!--zh-->
## [层]{.term-ref #sheaf}结构与提取

经由等价 `⟪ v ⟫≃`{.Agda}，典范呈现继承 `Mem v`{.Agda} 的结构：它是[层]{.term-ref #sheaf}，也是 h-集合。层化存在量化一般不能打开来给出数据，但当目标是[层]{.term-ref #sheaf}且见证唯一时可以，而典范呈现正是这样的目标。

**引理** (`isSheaf⟪⟫`{.Agda}) 给定集合 `a`{.Agda}，类型 `⟪ a ⟫`{.Agda} 是[层]{.term-ref #sheaf}：`isSheaf≃`{.Agda} 沿 `⟪ a ⟫≃`{.Agda} 传递 `Mem a`{.Agda} 的[层]{.term-ref #sheaf}性质 (`isSheafMem`{.Agda})。
<!--ja-->
## 層の構造と取り出し

同値 `⟪ v ⟫≃`{.Agda} を通して、正準な提示は `Mem v`{.Agda} の構造を受け継ぐ。それは層であり、h-集合でもある。層化存在量化は一般にはデータを与えるために開けないが、行き先が層で証人が一意なら開ける。正準な提示はまさにそのような行き先である。

**補題** (`isSheaf⟪⟫`{.Agda}) 集合 `a`{.Agda} に対し、型 `⟪ a ⟫`{.Agda} は層である。`isSheaf≃`{.Agda} が `Mem a`{.Agda} が層であること (`isSheafMem`{.Agda}) を `⟪ a ⟫≃`{.Agda} に沿って移す。
<!--/-->

```agda
isSheaf⟪⟫ : (a : V♯) → isSheaf ℓ ⟪ a ⟫
isSheaf⟪⟫ a = isSheaf≃ ⟪ a ⟫≃ (isSheafMem a)
```

<!--en-->
**Lemma** (`isSet⟪⟫`{.Agda}) For a set `a`{.Agda}, the type `⟪ a ⟫`{.Agda} is an h-set. The type `Mem a`{.Agda} is a Σ type over the h-set `V♯`{.Agda} (`trunc`{.Agda}) whose second components are propositions, so it is an h-set (`isSetΣ`{.Agda}). Then `isOfHLevelRespectEquiv`{.Agda} carries this along the inverse of `⟪ a ⟫≃`{.Agda}.
<!--zh-->
**引理** (`isSet⟪⟫`{.Agda}) 给定集合 `a`{.Agda}，类型 `⟪ a ⟫`{.Agda} 是 h-集合。类型 `Mem a`{.Agda} 是 h-集合 `V♯`{.Agda} (`trunc`{.Agda}) 上第二分量为命题的 Σ 类型，因而是 h-集合 (`isSetΣ`{.Agda})；`isOfHLevelRespectEquiv`{.Agda} 再沿 `⟪ a ⟫≃`{.Agda} 的逆传递这一性质。
<!--ja-->
**補題** (`isSet⟪⟫`{.Agda}) 集合 `a`{.Agda} に対し、型 `⟪ a ⟫`{.Agda} は h-集合である。型 `Mem a`{.Agda} は h-集合 `V♯`{.Agda} (`trunc`{.Agda}) の上の、第二成分が命題である Σ 型なので h-集合であり (`isSetΣ`{.Agda})、`isOfHLevelRespectEquiv`{.Agda} がこれを `⟪ a ⟫≃`{.Agda} の逆に沿って移す。
<!--/-->

```agda
isSet⟪⟫ : (a : V♯) → isSet ⟪ a ⟫
isSet⟪⟫ a = isOfHLevelRespectEquiv 2 (invEquiv ⟪ a ⟫≃) (isSetΣ trunc λ z → isProp→isSet (isProp∈ᵗ z a))
```

<!--en-->
**Theorem** (`extract⟪⟫`{.Agda}) Let `v`{.Agda} be a set and `φ`{.Agda} a condition on its indices, valued in propositions that are null (`nφ`{.Agda}) and satisfied by at most one index. If some index satisfies `φ`{.Agda} in the sense of the sheaf existential, then we obtain an actual index together with its proof of `φ`{.Agda}. This is the definite description `extract`{.Agda} at the sheaf `⟪ v ⟫`{.Agda}, which `isSheaf⟪⟫`{.Agda} provides. Like `⟪_⟫`{.Agda}, it is sealed with `opaque`{.Agda}, so a consumer sees its type and not its definition.
<!--zh-->
**定理** (`extract⟪⟫`{.Agda}) 设 `v`{.Agda} 为集合，`φ`{.Agda} 为其指标上的条件，取值于零化的命题 (`nφ`{.Agda})，且至多一个指标满足它。若在层化存在量化的意义下有某个指标满足 `φ`{.Agda}，我们就得到一个实际的指标及其满足 `φ`{.Agda} 的证明。这就是在[层]{.term-ref #sheaf} `⟪ v ⟫`{.Agda} 上的限定摹状词 `extract`{.Agda}，而 `isSheaf⟪⟫`{.Agda} 保证 `⟪ v ⟫`{.Agda} 是[层]{.term-ref #sheaf}。与 `⟪_⟫`{.Agda} 一样，它用 `opaque`{.Agda} 封住，所以使用者只看到它的类型，看不到它的定义。
<!--ja-->
**定理** (`extract⟪⟫`{.Agda}) `v`{.Agda} を集合とし、`φ`{.Agda} をその添字上の条件とする。`φ`{.Agda} は零化的な命題に値をとり (`nφ`{.Agda})、高々一つの添字しか満たさないとする。層化存在量化の意味である添字が `φ`{.Agda} を満たすなら、実際の添字とそれが `φ`{.Agda} を満たす証明が得られる。これは層 `⟪ v ⟫`{.Agda} における確定記述 `extract`{.Agda} であり、層であることは `isSheaf⟪⟫`{.Agda} が与える。`⟪_⟫`{.Agda} と同じく `opaque`{.Agda} で封じられているので、使う側に見えるのは型だけで、定義は見えない。
<!--/-->

```agda
opaque
  extract⟪⟫ : (v : V♯) (φ : ⟪ v ⟫ → hProp (ℓ-suc ℓ)) → ((m : ⟪ v ⟫) → isNull ℓ (φ m))
            → ((m n : ⟪ v ⟫) → ⟨ φ m ⟩ → ⟨ φ n ⟩ → m ≡ n)
            → ∥ Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩ ∥♯[ ℓ ] → Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩
  extract⟪⟫ v φ nφ u t = extract (isSheaf⟪⟫ v) φ nφ u t
```

<!--en-->
## Recap

The type of members of a set is a sheaf (`isSheafMem`{.Agda}, through `isSheaf≃`{.Agda}). The members of a glued set are the families of members of its parts (`glueMemIso`{.Agda}), so their type is small when those of the parts are (`glueSmall`{.Agda}). A member of a presented set is determined by its characteristic function into the codes `Ω`{.Agda} of the small truth values (`χ`{.Agda}, `χ-inj`{.Agda}). A function is the characteristic function of a member exactly when the indices that hit it cannot be refuted (`Fib≃`{.Agda}), so the type of members is small (`settSmall`{.Agda}). This is the only use of `Ω♯r`{.Agda}. The eliminator into propositions combines the two cases (`small`{.Agda}). Membership has the small copy `_∈ₛ_`{.Agda} (`∈∈ₛ`{.Agda}). In the canonical presentation `⟪_⟫`{.Agda}, every index names a member (`⟪_⟫↪`{.Agda}, `member`{.Agda}), every member has an index (`∈-asFiber`{.Agda}), and distinct indices name distinct members (`↪-inj`{.Agda}). A sheaf existential over the members of a set has a small copy when its condition has small copies (`∃∈-small`{.Agda}). The canonical presentation is a sheaf and an h-set (`isSheaf⟪⟫`{.Agda}, `isSet⟪⟫`{.Agda}), and a unique index can be extracted from a sheaf existential (`extract⟪⟫`{.Agda}). Thus the members of every set are indexed by a type at level `ℓ`{.Agda}, and Ω♯-resizing is the only assumption used. The next chapter builds the standard sets of the hierarchy on these presentations.
<!--zh-->
## 小结

集合的元素类型是[层]{.term-ref #sheaf} (`isSheafMem`{.Agda}，借助 `isSheaf≃`{.Agda})。粘合集合的元素就是其各部分的元素族 (`glueMemIso`{.Agda})，所以只要各部分的元素类型是小的，它的元素类型也是小的 (`glueSmall`{.Agda})。呈现集合的元素由它到小真值的编码 `Ω`{.Agda} 的特征函数决定 (`χ`{.Agda}、`χ-inj`{.Agda})。一个函数是某个元素的特征函数，当且仅当命中它的指标不可反驳 (`Fib≃`{.Agda})，所以元素类型是小的 (`settSmall`{.Agda})；`Ω♯r`{.Agda} 只用在这里。取值于命题的消去子把两种情形合起来 (`small`{.Agda})。成员关系有小副本 `_∈ₛ_`{.Agda} (`∈∈ₛ`{.Agda})。在典范呈现 `⟪_⟫`{.Agda} 中，每个指标都命名一个元素 (`⟪_⟫↪`{.Agda}、`member`{.Agda})，每个元素都有指标 (`∈-asFiber`{.Agda})，不同的指标命名不同的元素 (`↪-inj`{.Agda})。关于集合元素的层化存在量化，只要其条件有小副本，就有小副本 (`∃∈-small`{.Agda})。典范呈现是[层]{.term-ref #sheaf}，也是 h-集合 (`isSheaf⟪⟫`{.Agda}、`isSet⟪⟫`{.Agda})，并且可以从层化存在量化中提取唯一的指标 (`extract⟪⟫`{.Agda})。因此每个集合的元素都能以等级 `ℓ`{.Agda} 上的类型为指标，所用的假设只有 Ω♯ 降级。下一章在这些呈现之上构造累积层级中的标准集合。
<!--ja-->
## まとめ

集合の要素の型は層である (`isSheafMem`{.Agda}、`isSheaf≃`{.Agda} を通して)。貼り合わせた集合の要素はその各部分の要素の族であり (`glueMemIso`{.Agda})、各部分の要素の型が小さければその型も小さい (`glueSmall`{.Agda})。提示された集合の要素は、小さな真理値の符号 `Ω`{.Agda} への特性関数で決まる (`χ`{.Agda}、`χ-inj`{.Agda})。関数がある要素の特性関数であるのは、それに命中する添字が反論不能であるときに限るので (`Fib≃`{.Agda})、要素の型は小さい (`settSmall`{.Agda})。`Ω♯r`{.Agda} が使われるのはここだけである。命題への除去子が二つの場合をまとめる (`small`{.Agda})。帰属は小さな複製 `_∈ₛ_`{.Agda} をもつ (`∈∈ₛ`{.Agda})。正準な提示 `⟪_⟫`{.Agda} では、どの添字も要素を名指し (`⟪_⟫↪`{.Agda}、`member`{.Agda})、どの要素も添字をもち (`∈-asFiber`{.Agda})、異なる添字は異なる要素を名指す (`↪-inj`{.Agda})。集合の要素についての層化存在量化は、条件が小さな複製をもてば小さな複製をもつ (`∃∈-small`{.Agda})。正準な提示は層であり h-集合でもあり (`isSheaf⟪⟫`{.Agda}、`isSet⟪⟫`{.Agda})、層化存在量化から一意な添字を取り出せる (`extract⟪⟫`{.Agda})。こうして、すべての集合の要素はレベル `ℓ`{.Agda} の型で添字づけられ、用いる仮定は Ω♯ リサイズだけである。次章では、これらの提示の上に累積階層の標準的な集合を作る。
<!--/-->
