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
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves that ordinals are linearly ordered by membership: of any two ordinals, one belongs to the other or the two are equal (`ord-tri`{.Agda}), stated with the sheaf existential. The proof reasons classically inside the logic of sheaves, by induction along membership into null propositions, together with extensionality. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章证明序数按成员关系线性有序：任意两个序数中，一个属于另一个，或者二者相等 (`ord-tri`{.Agda})，该结论以层化存在量化陈述。证明在[层]{.term-ref #sheaf}的逻辑内部作经典推理，借助到零化命题的沿成员关系归纳，并使用外延性。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は、順序数が帰属関係によって線型順序をなすこと、すなわち任意の二つの順序数について一方が他方に属するか二つが等しいこと (`ord-tri`{.Agda}) を示す。この結論は層化存在量化で述べられる。証明は層の論理の内部で古典的に推論し、零化命題への帰属関係に沿った帰納と外延性を用いる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Ordinal.Linear {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import Base.InternalClassical using ( hasSize; byCasesˢ; null→stableˢ; ¬¬→∥∥♯₀ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; extensionality; ∈-induction; ∈-small; isProp∈ᵗ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd; mem-ord )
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
We work in the cumulative hierarchy with its structure `𝒮̃ᵥ`{.Agda}, and write `x ∈ᵗ y`{.Agda} for the membership type. Membership and inclusion are propositions at level `ℓ-suc ℓ`{.Agda}, but they have small copies: membership by the local smallness of the hierarchy (`∈-small`{.Agda}), and inclusion because a set has a small type of members `⟪ A ⟫`{.Agda}. Classical reasoning about them therefore needs no assumption beyond the presentations of sets: `byCasesˢ`{.Agda} and `null→stableˢ`{.Agda} decide them through their copies. `propBiimpl→Equiv`{.Agda} builds the equivalence of a copy from two implications.
<!--zh-->
我们在累积层级及其结构 `𝒮̃ᵥ`{.Agda} 中工作，并用 `x ∈ᵗ y`{.Agda} 表示成员关系的类型。成员关系与包含关系是等级 `ℓ-suc ℓ`{.Agda} 上的命题，但它们有小副本：成员关系的小副本来自[层级]{.term-ref #hierarchy}的局部小性 (`∈-small`{.Agda})，包含关系的小副本来自集合有小的成员类型 `⟪ A ⟫`{.Agda}。因此关于它们的经典推理除了集合的呈现之外不需要任何假设：`byCasesˢ`{.Agda} 与 `null→stableˢ`{.Agda} 经由副本来判定它们。`propBiimpl→Equiv`{.Agda} 由两个蕴涵构造副本的等价。
<!--ja-->
累積階層とその構造 `𝒮̃ᵥ`{.Agda} の中で議論し、帰属の型を `x ∈ᵗ y`{.Agda} と書く。帰属と包含はレベル `ℓ-suc ℓ`{.Agda} の命題であるが、小さな複製をもつ。帰属は階層の局所的な小ささにより (`∈-small`{.Agda})、包含は集合が小さな成員の型 `⟪ A ⟫`{.Agda} をもつことによる。したがってそれらについての古典的な推論には、集合の提示のほかに仮定は要らない。`byCasesˢ`{.Agda} と `null→stableˢ`{.Agda} が複製を通してそれらを判定する。`propBiimpl→Equiv`{.Agda} は二つの含意から複製の同値を作る。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )
```

<!--en-->
**Construction** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda})

- `_⊆ᵇ_`{.Agda} The relation `A ⊆ᵇ B`{.Agda} says that every element of `A`{.Agda} is an element of `B`{.Agda}.
- `⊆ᵇ-prop`{.Agda} This packages the inclusion as a proposition at level `ℓ-suc ℓ`{.Agda}, because each membership type is a proposition.
<!--zh-->
**构造** (`_⊆ᵇ_`{.Agda} `⊆ᵇ-prop`{.Agda})

- `_⊆ᵇ_`{.Agda} 关系 `A ⊆ᵇ B`{.Agda} 说 `A`{.Agda} 的每个元素都是 `B`{.Agda} 的元素。
- `⊆ᵇ-prop`{.Agda} 它把包含关系包装成等级 `ℓ-suc ℓ`{.Agda} 上的命题，因为每个成员关系类型都是命题。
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
**Lemma** (`⊆ᵇ-small`{.Agda}) Inclusion has a small copy: it suffices to check the members of `A`{.Agda} named by `⟪ A ⟫`{.Agda}, each through the small copy of its membership in `B`{.Agda}. Conversely, every element of `A`{.Agda} has a name, by `∈-asFiber`{.Agda}.
<!--zh-->
**引理** (`⊆ᵇ-small`{.Agda}) 包含关系有小副本：只需检查由 `⟪ A ⟫`{.Agda} 命名的 `A`{.Agda} 的成员，每个都经由它属于 `B`{.Agda} 的小副本。反过来，`A`{.Agda} 的每个元素都有名字，这由 `∈-asFiber`{.Agda} 给出。
<!--ja-->
**補題** (`⊆ᵇ-small`{.Agda}) 包含は小さな複製をもつ。`⟪ A ⟫`{.Agda} が名づける `A`{.Agda} の成員だけを、それぞれ `B`{.Agda} への帰属の小さな複製を通して調べればよい。逆に、`A`{.Agda} のすべての要素は `∈-asFiber`{.Agda} により名前をもつ。
<!--/-->

```agda
⊆ᵇ-small : (A B : S) → hasSize ℓ (⊆ᵇ-prop A B)
⊆ᵇ-small A B = (((m : ⟪ A ⟫) → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩) , isPropΠ λ m → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩isProp)
```

<!--en-->
Both sides are propositions, so `propBiimpl→Equiv`{.Agda} builds the equivalence from two implications. Forward, an inclusion restricted to the named members is converted by `equivFun`{.Agda}. Backward, an element `x`{.Agda} of `A`{.Agda} has a name by `∈-asFiber`{.Agda}, and `invEq`{.Agda} turns the small membership of that name back into membership of `x`{.Agda} in `B`{.Agda}, along the fibre equation.
<!--zh-->
两边都是命题，所以 `propBiimpl→Equiv`{.Agda} 由两个蕴含构造等价。正向，限制在被命名成员上的包含经 `equivFun`{.Agda} 转换。反向，`A`{.Agda} 的元素 `x`{.Agda} 由 `∈-asFiber`{.Agda} 有名字，`invEq`{.Agda} 把这个名字的小成员关系沿纤维等式变回 `x`{.Agda} 属于 `B`{.Agda}。
<!--ja-->
両辺は命題なので、`propBiimpl→Equiv`{.Agda} が二つの含意から同値を作る。順方向では、名前のついた成員に制限した包含を `equivFun`{.Agda} で変換する。逆方向では、`A`{.Agda} の要素 `x`{.Agda} は `∈-asFiber`{.Agda} により名前をもち、`invEq`{.Agda} がその名前の小さな帰属を、ファイバーの等式に沿って `x`{.Agda} の `B`{.Agda} への帰属に戻す。
<!--/-->

```agda
  , propBiimpl→Equiv ⟨ ⊆ᵇ-prop A B ⟩isProp (isPropΠ λ m → ⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩isProp)
      (λ h m → equivFun (∈-small (⟪ A ⟫↪ m) B .snd) (h (⟪ A ⟫↪ m) (member A m)))
      (λ k x x∈A → subst (_∈ᵗ B) (∈-asFiber x∈A .snd)
         (invEq (∈-small (⟪ A ⟫↪ (∈-asFiber x∈A .fst)) B .snd) (k (∈-asFiber x∈A .fst))))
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
**Proof** Search for the witness among the names of the members of `A`{.Agda}. The type `X`{.Agda} of names whose member lies outside `B`{.Agda} is small, so at its own level the sheaf existential is its double negation (`¬¬→∥∥♯₀`{.Agda}), and `out`{.Agda} turns a name into a witness. It remains to show that `X`{.Agda} is irrefutable. Suppose `¬x`{.Agda}, that no name is in `X`{.Agda}; we contradict `¬sub`{.Agda} by showing `A ⊆ᵇ B`{.Agda}. Let `x ∈ᵗ A`{.Agda}. The statement `x ∈ᵗ B`{.Agda} is null and has a small copy, hence is stable by `null→stableˢ`{.Agda}, so it suffices to refute `¬x∈B`{.Agda}; but then the name of `x`{.Agda} would lie in `X`{.Agda}.
<!--zh-->
**证明** 在 `A`{.Agda} 的成员的名字中寻找见证。其成员在 `B`{.Agda} 之外的名字构成的类型 `X`{.Agda} 是小的，所以在它自己的等级上，层化存在量化就是它的双重否定 (`¬¬→∥∥♯₀`{.Agda})，而 `out`{.Agda} 把名字变成见证。剩下要证明 `X`{.Agda} 是不可反驳的。设 `¬x`{.Agda}，即没有名字属于 `X`{.Agda}；我们通过证明 `A ⊆ᵇ B`{.Agda} 与 `¬sub`{.Agda} 导出矛盾。设 `x ∈ᵗ A`{.Agda}。命题 `x ∈ᵗ B`{.Agda} 是零化命题且有小副本，所以由 `null→stableˢ`{.Agda} 是稳定命题，只需反驳 `¬x∈B`{.Agda}；但这时 `x`{.Agda} 的名字就属于 `X`{.Agda}。
<!--ja-->
**証明** `A`{.Agda} の成員の名前の中から証人を探す。成員が `B`{.Agda} の外にある名前の型 `X`{.Agda} は小さいので、それ自身のレベルでは層化存在量化はその二重否定であり (`¬¬→∥∥♯₀`{.Agda})、`out`{.Agda} が名前を証人に変える。あとは `X`{.Agda} が反論不能であることを示せばよい。`¬x`{.Agda}、すなわちどの名前も `X`{.Agda} に属さないと仮定し、`A ⊆ᵇ B`{.Agda} を示して `¬sub`{.Agda} と矛盾させる。`x ∈ᵗ A`{.Agda} とする。`x ∈ᵗ B`{.Agda} は零化命題で小さな複製をもつので、`null→stableˢ`{.Agda} により安定であり、`¬x∈B`{.Agda} を反駁すれば十分である。しかしそのとき `x`{.Agda} の名前は `X`{.Agda} に属する。
<!--/-->

```agda
¬⊆ᵇ→witness A B ¬sub = map♯ out (¬¬→∥∥♯₀ irrefutable)
  where
```

<!--en-->
The type `X`{.Agda} collects the names of the members of `A`{.Agda} whose membership in `B`{.Agda} fails, read through its small copy; it lives at level `ℓ`{.Agda}.
<!--zh-->
类型 `X`{.Agda} 收集 `A`{.Agda} 的成员中不属于 `B`{.Agda} 者的名字，成员关系经由其小副本来读；它位于等级 `ℓ`{.Agda}。
<!--ja-->
型 `X`{.Agda} は、`A`{.Agda} の成員のうち `B`{.Agda} への帰属が成り立たないものの名前を集める。帰属はその小さな複製を通して読む。この型はレベル `ℓ`{.Agda} にある。
<!--/-->

```agda
  X : Type ℓ
  X = Σ[ m ∶ ⟪ A ⟫ ] (⟨ ∈-small (⟪ A ⟫↪ m) B .fst ⟩ → ⊥₀)
```

<!--en-->
A name in `X`{.Agda} gives a witness: its member lies in `A`{.Agda} by `member`{.Agda}, and outside `B`{.Agda} through the copy.
<!--zh-->
`X`{.Agda} 中的名字给出见证：它的成员由 `member`{.Agda} 属于 `A`{.Agda}，并经由副本在 `B`{.Agda} 之外。
<!--ja-->
`X`{.Agda} の名前は証人を与える。その成員は `member`{.Agda} により `A`{.Agda} に属し、複製を通して `B`{.Agda} の外にある。
<!--/-->

```agda
  out : X → Σ[ a ∶ S ] ((a ∈ᵗ A) × (a ∈ᵗ B → ⊥₀))
  out (m , ¬m) = ⟪ A ⟫↪ m , member A m , λ h → ¬m (equivFun (∈-small (⟪ A ⟫↪ m) B .snd) h)
```

<!--en-->
Irrefutability is the argument of the proof: from `¬x`{.Agda} every element of `A`{.Agda} lies in `B`{.Agda}, against `¬sub`{.Agda}.
<!--zh-->
不可反驳性就是证明中的论证：由 `¬x`{.Agda}，`A`{.Agda} 的每个元素都属于 `B`{.Agda}，与 `¬sub`{.Agda} 矛盾。
<!--ja-->
反論不能性が証明の論証である。`¬x`{.Agda} から `A`{.Agda} のすべての要素が `B`{.Agda} に属し、`¬sub`{.Agda} に反する。
<!--/-->

```agda
  irrefutable : isIrrefutable X
  irrefutable ¬x = ¬sub λ x x∈A →
```

<!--en-->
Membership of an element `x`{.Agda} of `A`{.Agda} in `B`{.Agda} is a null proposition with the small copy `∈-small`{.Agda}, so `null→stableˢ`{.Agda} reduces it to refuting `¬x∈B`{.Agda}. If `x`{.Agda} were outside `B`{.Agda}, then its name from `∈-asFiber`{.Agda}, with the failure of the small membership, would be an element of `X`{.Agda}, which `¬x`{.Agda} excludes.
<!--zh-->
`A`{.Agda} 的元素 `x`{.Agda} 属于 `B`{.Agda} 是有小副本 `∈-small`{.Agda} 的零化命题，所以 `null→stableˢ`{.Agda} 把它化归为反驳 `¬x∈B`{.Agda}。若 `x`{.Agda} 在 `B`{.Agda} 之外，则它由 `∈-asFiber`{.Agda} 得到的名字连同小成员关系的失败，就是 `X`{.Agda} 的元素，而 `¬x`{.Agda} 排除了这一点。
<!--ja-->
`A`{.Agda} の要素 `x`{.Agda} の `B`{.Agda} への帰属は小さな複製 `∈-small`{.Agda} をもつ零化命題なので、`null→stableˢ`{.Agda} がそれを `¬x∈B`{.Agda} の反駁に帰着させる。`x`{.Agda} が `B`{.Agda} の外にあるなら、`∈-asFiber`{.Agda} による名前と小さな帰属の不成立の組は `X`{.Agda} の要素になるが、`¬x`{.Agda} はそれを排除する。
<!--/-->

```agda
    null→stableˢ ((x ∈ˢ B) .fst) (∈-small x B) ((x ∈ˢ B) .snd) λ ¬x∈B →
      ¬x (∈-asFiber x∈A .fst
         , (λ s → ¬x∈B (subst (_∈ᵗ B) (∈-asFiber x∈A .snd)
                          (invEq (∈-small (⟪ A ⟫↪ (∈-asFiber x∈A .fst)) B .snd) s))))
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
It is null: once `o`{.Agda}, `B`{.Agda} and `o'`{.Agda} are fixed, its values lie in the null proposition `Tri♯ A B`{.Agda}, so `null∥∥♯`{.Agda} transports a family over an irrefutable proposition to a value.
<!--zh-->
它是零化的：固定 `o`{.Agda}、`B`{.Agda} 与 `o'`{.Agda} 之后，它的取值落在零化命题 `Tri♯ A B`{.Agda} 中，所以 `null∥∥♯`{.Agda} 把不可反驳命题上的族化为一个值。
<!--ja-->
これは零化的である。`o`{.Agda}、`B`{.Agda}、`o'`{.Agda} を固定すれば値は零化命題 `Tri♯ A B`{.Agda} に入るので、`null∥∥♯`{.Agda} が反論不能な命題上の族を一つの値にまとめる。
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
The goal `Tri♯ A B`{.Agda} is null, and `⊆ᵇ-prop A B`{.Agda} is a proposition at level `ℓ-suc ℓ`{.Agda} with the small copy `⊆ᵇ-small A B`{.Agda}, so `byCasesˢ`{.Agda} can split on whether `A`{.Agda} is included in `B`{.Agda}.
<!--zh-->
目标 `Tri♯ A B`{.Agda} 是零化命题，且 `⊆ᵇ-prop A B`{.Agda} 是等级 `ℓ-suc ℓ`{.Agda} 上有小副本 `⊆ᵇ-small A B`{.Agda} 的命题，所以 `byCasesˢ`{.Agda} 可以对 `A`{.Agda} 是否包含于 `B`{.Agda} 分情形。
<!--ja-->
ゴール `Tri♯ A B`{.Agda} は零化命題であり、`⊆ᵇ-prop A B`{.Agda} はレベル `ℓ-suc ℓ`{.Agda} の命題で小さな複製 `⊆ᵇ-small A B`{.Agda} をもつので、`byCasesˢ`{.Agda} で `A`{.Agda} が `B`{.Agda} に含まれるかどうかで場合分けできる。
<!--/-->

```agda
    stepB B IHB ordB =
      byCasesˢ (⊆ᵇ-prop A B) (⊆ᵇ-small A B) (Tri♯ A B) (null∥∥♯ _)
```

<!--en-->
Suppose `A ⊆ᵇ B`{.Agda} and split again on `B ⊆ᵇ A`{.Agda}. If both inclusions hold, `ext-⊆ᵇ`{.Agda} gives `A ≡ B`{.Agda}.
<!--zh-->
设 `A ⊆ᵇ B`{.Agda}，再对 `B ⊆ᵇ A`{.Agda} 分情形。若两个包含都成立，`ext-⊆ᵇ`{.Agda} 给出 `A ≡ B`{.Agda}。
<!--ja-->
`A ⊆ᵇ B`{.Agda} とし、さらに `B ⊆ᵇ A`{.Agda} で場合分けする。両方の包含が成り立つなら、`ext-⊆ᵇ`{.Agda} が `A ≡ B`{.Agda} を与える。
<!--/-->

```agda
        (λ A⊆B → byCasesˢ (⊆ᵇ-prop B A) (⊆ᵇ-small B A) (Tri♯ A B) (null∥∥♯ _)
          (λ B⊆A → ∣ inr (inl (ext-⊆ᵇ A⊆B B⊆A)) ∣♯)
```

<!--en-->
If `B`{.Agda} is not included in `A`{.Agda}, `¬⊆ᵇ→witness`{.Agda} supplies an element of `B`{.Agda} outside `A`{.Agda}, and `fromB`{.Agda} turns it into `A ∈ᵗ B`{.Agda}.
<!--zh-->
若 `B`{.Agda} 不包含于 `A`{.Agda}，`¬⊆ᵇ→witness`{.Agda} 给出 `B`{.Agda} 中在 `A`{.Agda} 之外的元素，`fromB`{.Agda} 把它变成 `A ∈ᵗ B`{.Agda}。
<!--ja-->
`B`{.Agda} が `A`{.Agda} に含まれないなら、`¬⊆ᵇ→witness`{.Agda} が `B`{.Agda} の要素で `A`{.Agda} の外にあるものを与え、`fromB`{.Agda} がそれを `A ∈ᵗ B`{.Agda} に変える。
<!--/-->

```agda
          (λ ¬B⊆A → ∣ inl (rec♯ ((A ∈ˢ B) .fst) ((A ∈ˢ B) .snd) fromB
                                (¬⊆ᵇ→witness B A ¬B⊆A)) ∣♯))
```

<!--en-->
If `A`{.Agda} is not included in `B`{.Agda}, the same lemma supplies an element of `A`{.Agda} outside `B`{.Agda}, and `fromA`{.Agda} turns it into `B ∈ᵗ A`{.Agda}. Each result is injected into the sheaf existential by `∣_∣♯`{.Agda}.
<!--zh-->
若 `A`{.Agda} 不包含于 `B`{.Agda}，同一引理给出 `A`{.Agda} 中在 `B`{.Agda} 之外的元素，`fromA`{.Agda} 把它变成 `B ∈ᵗ A`{.Agda}。每个结果都由 `∣_∣♯`{.Agda} 注入层化存在量化。
<!--ja-->
`A`{.Agda} が `B`{.Agda} に含まれないなら、同じ補題が `A`{.Agda} の要素で `B`{.Agda} の外にあるものを与え、`fromA`{.Agda} がそれを `B ∈ᵗ A`{.Agda} に変える。それぞれの結果は `∣_∣♯`{.Agda} によって層化存在量化に入れられる。
<!--/-->

```agda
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

Of any two ordinals, one belongs to the other or the two are equal, as a sheaf existential (`ord-tri`{.Agda}). The proof is a double induction along membership, and its classical input is confined to `null→stableˢ`{.Agda}, which yields `¬⊆ᵇ→witness`{.Agda}, and to `byCasesˢ`{.Agda}. Both apply to membership and inclusion through their small copies, so the argument needs nothing beyond Ω♯-resizing, which gives every set its small type of members.
<!--zh-->
## 小结

任意两个序数中，一个属于另一个，或者二者相等，这以层化存在量化陈述 (`ord-tri`{.Agda})。证明是沿成员关系的双重归纳，其中经典的输入只限于 `null→stableˢ`{.Agda} (它给出 `¬⊆ᵇ→witness`{.Agda}) 与 `byCasesˢ`{.Agda}。二者都经由小副本作用于成员关系与包含关系，所以论证只需要为每个集合提供小成员类型的 Ω♯ 降级，此外别无所需。
<!--ja-->
## まとめ

任意の二つの順序数について、一方が他方に属するか二つが等しい。これは層化存在量化で述べられる (`ord-tri`{.Agda})。証明は帰属関係に沿った二重帰納であり、古典的な入力は `null→stableˢ`{.Agda} (これが `¬⊆ᵇ→witness`{.Agda} を与える) と `byCasesˢ`{.Agda} に限られる。どちらも小さな複製を通して帰属と包含に適用されるので、論証に要るのは、すべての集合に小さな成員の型を与える Ω♯ リサイズだけである。
<!--/-->
