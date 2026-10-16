```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Quantifying over coded pairs and finite formula families
<!--zh-->
# 对码化有序对分量与有穷公式族量化
<!--ja-->
# 符号化された順序対の成分と有限論理式族を量化する
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter supplies the shared finite-slot machinery of coded formulas: names for deeply nested variable positions, finite conjunctions and disjunctions (`bigAnd`{.Agda}, `bigOr`{.Agda}), and the bounded quantifiers `sndEx`{.Agda}, `sndAll`{.Agda}, `bothEx`{.Agda} and `bothAll`{.Agda} over the components of a coded pair. Each quantifier is built from bounded quantifiers around the pair atom `prAtL`{.Agda}, and comes with introduction and elimination lemmas; further lemmas hide the container witnesses. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the description principle, is not needed here.
<!--zh-->
本章提供码化公式共用的有穷槽位机制：深度嵌套变元位置的命名，有穷合取与有穷析取 (`bigAnd`{.Agda}、`bigOr`{.Agda})，以及对码化有序对的分量作量化的有界量词 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda} 和 `bothAll`{.Agda}。每个量词都由绕着有序对原子 `prAtL`{.Agda} 的有界量词构成，并附有引入与消去引理；另有引理隐藏容器见证。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条描述原理在这里用不到。
<!--ja-->
本章は符号化された論理式が共通して用いる有限スロットの仕組みを与える。深く入れ子になった変数位置の名前、有限個の連言と選言 (`bigAnd`{.Agda}、`bigOr`{.Agda})、そして符号化された順序対の成分についての有界量化子 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda}、`bothAll`{.Agda} である。各量化子は順序対の原子 `prAtL`{.Agda} を囲む有界量化子から作られ、導入補題と除去補題を伴う。さらに別の補題が容器の証人を隠す。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの記述原理はここでは必要ない。
<!--/-->

```agda
module L.Coding.Quantification {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; _∧̇_; _∨̇_; _⇒̇_; ∃̇∈; ∀̇∈ )
open import FOL.LevyHierarchy  using ( Δ₀; δ-∧; δ-⇒; δ-∀∈; δ-∃∈ )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_,_⁆; ⁅_⁆s; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̃ʟ; isL-trans; _⊨̃_ )
open import L.Absoluteness {ℓ} Ω♯r using ( Δ₀-relabelFo )
open import L.Coding.PairFormulas {ℓ} Ω♯r using ( Δ₀-prAt; ∈pair-introL; ∈pair-introR )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prAtL-adequate; container )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; sucAtL-adequate; i0; i1; i11; sh )
```

<!--en-->
## Elements of the model and satisfaction

A coded formula is evaluated in `L` at an [environment]{.term-ref #variable-environment}, a vector `γ`{.Agda} of constructible sets with one entry for each free variable. A free variable is given by a position in `Fin m`{.Agda}, a [variable position]{.term-ref #variable-position} that we also call a slot, and `lookup`{.Agda} reads the entry at a position. The satisfaction `γ ⊨̃ φ`{.Agda} of a formula is a null proposition, and `⟨_⟩♯`{.Agda} takes its underlying type. A constructible set is a pair whose first component is a set of the hierarchy `V♯`{.Agda}; the carrier of such pairs is `S`{.Agda}, and `_∈ᵗ_`{.Agda} is membership between sets of the hierarchy.
<!--zh-->
## 模型的元素与满足关系

码化公式在 `L` 中于[环境]{.term-ref #variable-environment}处求值，环境是由可构造集合组成的向量 `γ`{.Agda}，每个自由变元对应一项。自由变元由 `Fin m`{.Agda} 中的位置给出，这是一个[变元位置]{.term-ref #variable-position}，我们也称之为槽位，而 `lookup`{.Agda} 读取某个位置上的项。公式的满足关系 `γ ⊨̃ φ`{.Agda} 是零化命题，`⟨_⟩♯`{.Agda} 取它的底层类型。可构造集合是第一分量为[层级]{.term-ref #hierarchy} `V♯`{.Agda} 中集合的序对；这类序对的载体是 `S`{.Agda}，`_∈ᵗ_`{.Agda} 是[层级]{.term-ref #hierarchy}中集合之间的成员关系。
<!--ja-->
## モデルの要素と充足関係

符号化された論理式は `L` の中で[環境]{.term-ref #variable-environment}において評価される。環境は構成可能集合のベクトル `γ`{.Agda} であり、自由変数ごとに一つの項目をもつ。自由変数は `Fin m`{.Agda} の位置で与えられ、これは[変数位置]{.term-ref #variable-position}であって、スロットとも呼ぶ。`lookup`{.Agda} はある位置の項目を読む。論理式の充足関係 `γ ⊨̃ φ`{.Agda} は零化命題であり、`⟨_⟩♯`{.Agda} がその基礎型をとる。構成可能集合は、第一成分が階層 `V♯`{.Agda} の集合である対であり、そのような対の台が `S`{.Agda} である。`_∈ᵗ_`{.Agda} は階層の集合の間の帰属関係である。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open ZFStructure 𝒮̃ʟ using ( S )
```

<!--en-->
## Reading a pair atom

The atom `prAtL q u v`{.Agda} says that the set at position `q`{.Agda} is the ordered pair of the sets at positions `u`{.Agda} and `v`{.Agda}. Here `pr a b`{.Agda} is the Kuratowski pair of the hierarchy. Its adequacy theorem `prAtL-adequate`{.Agda} identifies the satisfaction of the atom with the equation between the underlying sets. The two lemmas below turn this identification into the two directions that proofs actually use, at an environment `γ`{.Agda}.

**Lemma** (`pr-out`{.Agda}) If `prAtL q u v`{.Agda} is satisfied at `γ`{.Agda}, the underlying set at `q`{.Agda} equals the pair of the underlying sets at `u`{.Agda} and `v`{.Agda}.
<!--zh-->
## 读取有序对原子

原子 `prAtL q u v`{.Agda} 说：位置 `q`{.Agda} 处的集合是位置 `u`{.Agda} 与 `v`{.Agda} 处集合的有序对。这里 `pr a b`{.Agda} 是[层级]{.term-ref #hierarchy}中的 Kuratowski 有序对。它的充分性定理 `prAtL-adequate`{.Agda} 把该原子的满足关系等同于[底层]{.gloss}集合之间的等式。下面两条引理把这一等同化为证明实际使用的两个方向，其中环境为 `γ`{.Agda}。

**引理** (`pr-out`{.Agda}) 若 `prAtL q u v`{.Agda} 在 `γ`{.Agda} 处被满足，则 `q`{.Agda} 处的[底层]{.gloss}集合等于 `u`{.Agda} 与 `v`{.Agda} 处[底层]{.gloss}集合的有序对。
<!--ja-->
## 順序対の原子を読む

原子 `prAtL q u v`{.Agda} は、位置 `q`{.Agda} の集合が位置 `u`{.Agda} と `v`{.Agda} の集合の順序対であることを述べる。ここで `pr a b`{.Agda} は階層の Kuratowski 順序対である。その妥当性定理 `prAtL-adequate`{.Agda} は、この原子の充足関係を基礎となる集合の間の等式と同一視する。以下の二つの補題は、この同一視を証明で実際に使う二つの向きに直したもので、環境は `γ`{.Agda} である。

**補題** (`pr-out`{.Agda}) `prAtL q u v`{.Agda} が `γ`{.Agda} で充足されるなら、`q`{.Agda} の基礎となる集合は `u`{.Agda} と `v`{.Agda} の基礎となる集合の順序対に等しい。
<!--/-->

```agda
pr-out : ∀ {m} (q u v : Fin m) (γ : Vec S m) → ⟨ γ ⊨̃ prAtL q u v ⟩♯
       → (lookup q γ) .fst ≡ pr ((lookup u γ) .fst) ((lookup v γ) .fst)
```

<!--en-->
**Proof** Transport the hypothesis along `prAtL-adequate`{.Agda}.
<!--zh-->
**证明** 沿 `prAtL-adequate`{.Agda} 传输假设。
<!--ja-->
**証明** 仮定を `prAtL-adequate`{.Agda} に沿って輸送する。
<!--/-->

```agda
pr-out q u v γ h = subst ⟨_⟩♯ (prAtL-adequate q u v γ) h
```

<!--en-->
**Lemma** (`pr-in`{.Agda}) Conversely, the equation between the underlying sets yields the satisfaction of `prAtL q u v`{.Agda}. The proof transports the equation along the inverse of `prAtL-adequate`{.Agda}.
<!--zh-->
**引理** (`pr-in`{.Agda}) 反过来，[底层]{.gloss}集合之间的等式给出 `prAtL q u v`{.Agda} 的满足关系。证明沿 `prAtL-adequate`{.Agda} 的逆传输这个等式。
<!--ja-->
**補題** (`pr-in`{.Agda}) 逆に、基礎となる集合の間の等式から `prAtL q u v`{.Agda} の充足関係が得られる。証明は、その等式を `prAtL-adequate`{.Agda} の逆に沿って輸送する。
<!--/-->

```agda
pr-in : ∀ {m} (q u v : Fin m) (γ : Vec S m)
      → (lookup q γ) .fst ≡ pr ((lookup u γ) .fst) ((lookup v γ) .fst)
      → ⟨ γ ⊨̃ prAtL q u v ⟩♯
pr-in q u v γ e = subst ⟨_⟩♯ (sym (prAtL-adequate q u v γ)) e
```

<!--en-->
## Components of a constructible pair

If a constructible set equals the pair of two sets of the hierarchy, are those two sets constructible again? They are, because constructible sets are closed under membership. For a set `x`{.Agda} of `L` and a member `y`{.Agda} of its underlying set, `isL-trans`{.Agda} shows that `y`{.Agda} is constructible, so `y`{.Agda} becomes an element of `S`{.Agda}.

**Construction** (`down`{.Agda}) The function `down x y h`{.Agda} sends a membership proof `h`{.Agda} of `y`{.Agda} in the underlying set of `x`{.Agda} to the element `y`{.Agda} of `S`{.Agda}.
<!--zh-->
## 可构造有序对的分量

若一个可构造集合等于[层级]{.term-ref #hierarchy}中两个集合的有序对，这两个集合还是可构造的吗？是的，因为可构造集合对成员关系封闭。对 `L` 的集合 `x`{.Agda} 及其[底层]{.gloss}集合的成员 `y`{.Agda}，`isL-trans`{.Agda} 证明 `y`{.Agda} 是可构造的，于是 `y`{.Agda} 成为 `S`{.Agda} 的元素。

**构造** (`down`{.Agda}) 函数 `down x y h`{.Agda} 把「`y`{.Agda} 属于 `x`{.Agda} 的[底层]{.gloss}集合」的证明 `h`{.Agda} 送到 `S`{.Agda} 的元素 `y`{.Agda}。
<!--ja-->
## 構成可能な対の成分

構成可能集合が階層の二つの集合の順序対に等しいとき、その二つの集合はまた構成可能だろうか。構成可能集合は所属について閉じているので、構成可能である。`L` の集合 `x`{.Agda} とその基礎となる集合の成員 `y`{.Agda} について、`isL-trans`{.Agda} は `y`{.Agda} が構成可能であることを示し、したがって `y`{.Agda} は `S`{.Agda} の要素になる。

**構成** (`down`{.Agda}) 関数 `down x y h`{.Agda} は、`y`{.Agda} が `x`{.Agda} の基礎となる集合に属するという証明 `h`{.Agda} を、`S`{.Agda} の要素 `y`{.Agda} に送る。
<!--/-->

```agda
down : (x : S) (y : V♯) → y ∈ᵗ x .fst → S
down x y h = y , isL-trans {x = x .fst} {y = y} h (x .snd)
```

<!--en-->
**Construction** (`fstS`{.Agda} `sndS`{.Agda}) Suppose `x .fst ≡ pr u v`{.Agda}. The pair is the set `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda}, so its member `⁅ u , v ⁆`{.Agda} lies in `x`{.Agda} by `∈pair-introR`{.Agda}, and `u`{.Agda} and `v`{.Agda} lie in `⁅ u , v ⁆`{.Agda} by `∈pair-introL`{.Agda} and `∈pair-introR`{.Agda}. Applying `down`{.Agda} twice, through the member `⁅ u , v ⁆`{.Agda}, gives the components as elements of `S`{.Agda}.

- `fstS`{.Agda} is the first component, as an element of `S`{.Agda}.
- `sndS`{.Agda} is the second component, as an element of `S`{.Agda}.
<!--zh-->
**构造** (`fstS`{.Agda} `sndS`{.Agda}) 设 `x .fst ≡ pr u v`{.Agda}。这个有序对是集合 `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda}，所以它的成员 `⁅ u , v ⁆`{.Agda} 由 `∈pair-introR`{.Agda} 属于 `x`{.Agda}，而 `u`{.Agda} 与 `v`{.Agda} 分别由 `∈pair-introL`{.Agda} 与 `∈pair-introR`{.Agda} 属于 `⁅ u , v ⁆`{.Agda}。经成员 `⁅ u , v ⁆`{.Agda} 两次应用 `down`{.Agda}，就得到作为 `S`{.Agda} 元素的两个分量。

- `fstS`{.Agda} 是第一分量，作为 `S`{.Agda} 的元素。
- `sndS`{.Agda} 是第二分量，作为 `S`{.Agda} 的元素。
<!--ja-->
**構成** (`fstS`{.Agda} `sndS`{.Agda}) `x .fst ≡ pr u v`{.Agda} とする。この対は集合 `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda} なので、その成員 `⁅ u , v ⁆`{.Agda} は `∈pair-introR`{.Agda} により `x`{.Agda} に属し、`u`{.Agda} と `v`{.Agda} はそれぞれ `∈pair-introL`{.Agda} と `∈pair-introR`{.Agda} により `⁅ u , v ⁆`{.Agda} に属する。成員 `⁅ u , v ⁆`{.Agda} を経由して `down`{.Agda} を二度適用すると、二つの成分が `S`{.Agda} の要素として得られる。

- `fstS`{.Agda} は第一成分を `S`{.Agda} の要素として与える。
- `sndS`{.Agda} は第二成分を `S`{.Agda} の要素として与える。
<!--/-->

```agda
fstS sndS : (x : S) (u v : V♯) → x .fst ≡ pr u v → S
fstS x u v e = down (down x ⁅ u , v ⁆ (subst (⁅ u , v ⁆ ∈ᵗ_) (sym e) (∈pair-introR {u = ⁅ u ⁆s} {v = ⁅ u , v ⁆} refl))) u (∈pair-introL {u = u} {v = v} refl)
sndS x u v e = down (down x ⁅ u , v ⁆ (subst (⁅ u , v ⁆ ∈ᵗ_) (sym e) (∈pair-introR {u = ⁅ u ⁆s} {v = ⁅ u , v ⁆} refl))) v (∈pair-introR {u = u} {v = v} refl)
```

<!--en-->
## Named positions

The macros of the coded formulas bind many variables, one after another, and each binder pushes the outer variables one position inward. The innermost position is `i0`{.Agda}, the next is `i1`{.Agda}, and in general the name formed from i and the numeral `k`{.Agda} is the position `k`{.Agda} binders deep, which exists in every environment with more than `k`{.Agda} entries. The first twelve names, up to `i11`{.Agda}, come with the expressions. The definitions below continue the sequence to `i19`{.Agda}, each name being the successor position of the previous one.

**Construction** (`i12`{.Agda} `i13`{.Agda})

- `i12`{.Agda} is the successor position of `i11`{.Agda}, in an environment with at least thirteen entries.
- `i13`{.Agda} is the successor position of `i12`{.Agda}, with at least fourteen entries.
<!--zh-->
## 具名位置

编码公式的宏会一个接一个地约束许多变元，每个约束子都把外层变元向内推移一个位置。最内层的位置是 `i0`{.Agda}，其次是 `i1`{.Agda}，一般地，由 i 与数字 `k`{.Agda} 组成的名字是向内 `k`{.Agda} 个约束子的位置，它存在于每个多于 `k`{.Agda} 项的环境中。前十二个名字直到 `i11`{.Agda} 都随表达式一并给出。下面的定义把这个序列延伸到 `i19`{.Agda}，每个名字都是前一个名字的后继位置。

**构造** (`i12`{.Agda} `i13`{.Agda})

- `i12`{.Agda} 是 `i11`{.Agda} 的后继位置，所在环境至少有十三项。
- `i13`{.Agda} 是 `i12`{.Agda} 的后继位置，环境至少有十四项。
<!--ja-->
## 名前付きの位置

符号化された論理式のマクロは、多くの変数を次々に束縛し、束縛子ごとに外側の変数が一つ内側の位置へずれる。最も内側の位置は `i0`{.Agda}、その次が `i1`{.Agda} であり、一般に i と数字 `k`{.Agda} からなる名前は `k`{.Agda} 個の束縛子の分だけ内側にある位置で、`k`{.Agda} より多くの項目をもつすべての環境に存在する。最初の十二個の名前は `i11`{.Agda} まで、式とともに与えられる。以下の定義は列を `i19`{.Agda} まで延ばし、各名前は直前の名前の次の位置である。

**構成** (`i12`{.Agda} `i13`{.Agda})

- `i12`{.Agda} は `i11`{.Agda} の次の位置であり、項目が十三個以上の環境にある。
- `i13`{.Agda} は `i12`{.Agda} の次の位置であり、項目が十四個以上の環境にある。
<!--/-->

```agda
i12 : ∀ {j} → Fin (13 + j)
i12 = suc i11
i13 : ∀ {j} → Fin (14 + j)
i13 = suc i12
```

<!--en-->
**Construction** (`i14`{.Agda} `i15`{.Agda})

- `i14`{.Agda} is the successor position of `i13`{.Agda}, with at least fifteen entries.
- `i15`{.Agda} is the successor position of `i14`{.Agda}, with at least sixteen entries.
<!--zh-->
**构造** (`i14`{.Agda} `i15`{.Agda})

- `i14`{.Agda} 是 `i13`{.Agda} 的后继位置，环境至少有十五项。
- `i15`{.Agda} 是 `i14`{.Agda} 的后继位置，环境至少有十六项。
<!--ja-->
**構成** (`i14`{.Agda} `i15`{.Agda})

- `i14`{.Agda} は `i13`{.Agda} の次の位置であり、項目が十五個以上の環境にある。
- `i15`{.Agda} は `i14`{.Agda} の次の位置であり、項目が十六個以上の環境にある。
<!--/-->

```agda
i14 : ∀ {j} → Fin (15 + j)
i14 = suc i13
i15 : ∀ {j} → Fin (16 + j)
i15 = suc i14
```

<!--en-->
**Construction** (`i16`{.Agda} `i17`{.Agda})

- `i16`{.Agda} is the successor position of `i15`{.Agda}, with at least seventeen entries.
- `i17`{.Agda} is the successor position of `i16`{.Agda}, with at least eighteen entries.
<!--zh-->
**构造** (`i16`{.Agda} `i17`{.Agda})

- `i16`{.Agda} 是 `i15`{.Agda} 的后继位置，环境至少有十七项。
- `i17`{.Agda} 是 `i16`{.Agda} 的后继位置，环境至少有十八项。
<!--ja-->
**構成** (`i16`{.Agda} `i17`{.Agda})

- `i16`{.Agda} は `i15`{.Agda} の次の位置であり、項目が十七個以上の環境にある。
- `i17`{.Agda} は `i16`{.Agda} の次の位置であり、項目が十八個以上の環境にある。
<!--/-->

```agda
i16 : ∀ {j} → Fin (17 + j)
i16 = suc i15
i17 : ∀ {j} → Fin (18 + j)
i17 = suc i16
```

<!--en-->
**Construction** (`i18`{.Agda} `i19`{.Agda})

- `i18`{.Agda} is the successor position of `i17`{.Agda}, with at least nineteen entries.
- `i19`{.Agda} is the successor position of `i18`{.Agda}, with at least twenty entries.
<!--zh-->
**构造** (`i18`{.Agda} `i19`{.Agda})

- `i18`{.Agda} 是 `i17`{.Agda} 的后继位置，环境至少有十九项。
- `i19`{.Agda} 是 `i18`{.Agda} 的后继位置，环境至少有二十项。
<!--ja-->
**構成** (`i18`{.Agda} `i19`{.Agda})

- `i18`{.Agda} は `i17`{.Agda} の次の位置であり、項目が十九個以上の環境にある。
- `i19`{.Agda} は `i18`{.Agda} の次の位置であり、項目が二十個以上の環境にある。
<!--/-->

```agda
i18 : ∀ {j} → Fin (19 + j)
i18 = suc i17
i19 : ∀ {j} → Fin (20 + j)
i19 = suc i18
```

<!--en-->
## Finite conjunctions and disjunctions

The same positions are also used as indices. A finite family of formulas is indexed by `Fin (suc n)`{.Agda}, and the patterns `f0`{.Agda} to `f9`{.Agda} name its first ten indices, so that a clause can match on them directly. Each pattern is the successor of the previous one, and `f0`{.Agda} is `zero`{.Agda}.
<!--zh-->
## 有穷合取与有穷析取

同样的位置也用作下标。有穷公式族以 `Fin (suc n)`{.Agda} 为下标，模式 `f0`{.Agda} 至 `f9`{.Agda} 命名它的前十个下标，所以子句可以直接对它们作模式匹配。每个模式都是前一个的后继，而 `f0`{.Agda} 就是 `zero`{.Agda}。
<!--ja-->
## 有限個の連言と選言

同じ位置は添字としても使われる。有限個の論理式の族は `Fin (suc n)`{.Agda} で添字づけられ、パターン `f0`{.Agda} から `f9`{.Agda} はその最初の十個の添字を名付けるので、節はそれらに直接パターンマッチできる。各パターンは直前のものの後者であり、`f0`{.Agda} は `zero`{.Agda} である。
<!--/-->

```agda
pattern f0 = zero
pattern f1 = suc f0
pattern f2 = suc f1
pattern f3 = suc f2
pattern f4 = suc f3
```

<!--en-->
The remaining patterns continue the chain.
<!--zh-->
其余的模式继续这条链。
<!--ja-->
残りのパターンはこの連鎖を続ける。
<!--/-->

```agda
pattern f5 = suc f4
pattern f6 = suc f5
pattern f7 = suc f6
pattern f8 = suc f7
pattern f9 = suc f8
```

<!--en-->
The constructors of a coded formula family are finitely many, and a statement about a family must range over all of them. For this we fold any nonempty finite family `φ : Fin (suc n) → Formula S m`{.Agda} into a single formula.

**Construction** (`bigOr`{.Agda} `bigAnd`{.Agda})

- `bigOr`{.Agda} is the disjunction of the whole family, `φ zero`{.Agda}, then `φ (suc zero)`{.Agda}, and so on, joined by `_∨̇_`{.Agda} and nested to the right.
- `bigAnd`{.Agda} is the corresponding conjunction.

In both, the family with one member is that member, and a larger family splits into its first member and the fold of the rest.
<!--zh-->
码化公式族的构造子只有有穷多个，关于一个族的陈述必须涵盖所有这些构造子。为此，我们把任何非空有穷公式族 `φ : Fin (suc n) → Formula S m`{.Agda} 折叠成单个公式。

**构造** (`bigOr`{.Agda} `bigAnd`{.Agda})

- `bigOr`{.Agda} 是整个族的析取：`φ zero`{.Agda}、`φ (suc zero)`{.Agda} 等等依次由 `_∨̇_`{.Agda} 连接，向右嵌套。
- `bigAnd`{.Agda} 是相应的合取。

在两者中，只有一个成员的族就是那个成员，较大的族则拆成它的第一个成员与其余部分的折叠。
<!--ja-->
符号化された論理式の族の構成子は有限個であり、族についての主張はそのすべてにわたらなければならない。そのために、空でない有限個の論理式の族 `φ : Fin (suc n) → Formula S m`{.Agda} を一つの論理式に畳み込む。

**構成** (`bigOr`{.Agda} `bigAnd`{.Agda})

- `bigOr`{.Agda} は族全体の選言で、`φ zero`{.Agda}、`φ (suc zero)`{.Agda} などを順に `_∨̇_`{.Agda} で結び、右に入れ子になる。
- `bigAnd`{.Agda} は対応する連言である。

どちらでも、成員が一つの族はその成員であり、より大きな族は最初の成員と残りの畳み込みに分かれる。
<!--/-->

```agda
bigOr bigAnd : ∀ {m} (n : ℕ) → (Fin (suc n) → Formula S m) → Formula S m
bigOr 0 φ = φ zero
bigOr (suc n) φ = φ zero ∨̇ bigOr n (λ k → φ (suc k))
bigAnd 0 φ = φ zero
bigAnd (suc n) φ = φ zero ∧̇ bigAnd n (λ k → φ (suc k))
```

<!--en-->
The four lemmas below hold at a fixed environment `γ`{.Agda}. A disjunction is satisfied as a sheaf existential, so reading a disjunct out of `bigOr`{.Agda} returns the index only under the sheaf existential. A conjunction is satisfied by an ordinary pair, so `bigAnd`{.Agda} can be read out at every index.
<!--zh-->
下面四条引理在固定的环境 `γ`{.Agda} 下成立。析取的满足关系是层化存在量化，所以从 `bigOr`{.Agda} 中读出某个析取项时，下标只在层化存在量化之下返回。合取由普通的序对满足，所以 `bigAnd`{.Agda} 可以在每个下标处读出。
<!--ja-->
以下の四つの補題は固定された環境 `γ`{.Agda} で成り立つ。選言は層化存在量化として充足されるので、`bigOr`{.Agda} から選言項を読み出すと、添字は層化存在量化の下でのみ返る。連言は通常の対で充足されるので、`bigAnd`{.Agda} はどの添字でも読み出せる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`bigOr-in`{.Agda}) If the disjunct at index `k`{.Agda} is satisfied, so is `bigOr n φ`{.Agda}.
<!--zh-->
**引理** (`bigOr-in`{.Agda}) 若下标 `k`{.Agda} 处的析取项被满足，则 `bigOr n φ`{.Agda} 被满足。
<!--ja-->
**補題** (`bigOr-in`{.Agda}) 添字 `k`{.Agda} の選言項が充足されるなら、`bigOr n φ`{.Agda} も充足される。
<!--/-->

```agda
  bigOr-in : (n : ℕ) (φ : Fin (suc n) → Formula S m) (k : Fin (suc n))
           → ⟨ γ ⊨̃ φ k ⟩♯ → ⟨ γ ⊨̃ bigOr n φ ⟩♯
```

<!--en-->
**Proof** Induct on `n`{.Agda} and split on `k`{.Agda}. With one member, the hypothesis is the goal. If `k`{.Agda} is `zero`{.Agda}, the left injection `inl h`{.Agda} under `∣_∣♯`{.Agda} gives the first disjunct. If `k`{.Agda} is `suc k`{.Agda}, the induction hypothesis for the tail gives the satisfaction of the rest, and `inr`{.Agda} under `∣_∣♯`{.Agda} embeds it.
<!--zh-->
**证明** 对 `n`{.Agda} 归纳并对 `k`{.Agda} 分情形。只有一个成员时，假设就是目标。若 `k`{.Agda} 是 `zero`{.Agda}，则 `∣_∣♯`{.Agda} 之下的左内射 `inl h`{.Agda} 给出第一个析取项。若 `k`{.Agda} 是 `suc k`{.Agda}，则对尾部用归纳假设得到其余部分的满足关系，再由 `∣_∣♯`{.Agda} 之下的 `inr`{.Agda} 嵌入。
<!--ja-->
**証明** `n`{.Agda} についての帰納法で、`k`{.Agda} について場合分けする。成員が一つなら、仮定が目標である。`k`{.Agda} が `zero`{.Agda} なら、`∣_∣♯`{.Agda} の下の左入射 `inl h`{.Agda} が最初の選言項を与える。`k`{.Agda} が `suc k`{.Agda} なら、尾部への帰納法の仮定が残りの充足関係を与え、`∣_∣♯`{.Agda} の下の `inr`{.Agda} がそれを埋め込む。
<!--/-->

```agda
  bigOr-in 0 φ zero h = h
  bigOr-in (suc n) φ zero h = ∣ inl h ∣♯
  bigOr-in (suc n) φ (suc k) h = ∣ inr (bigOr-in n (λ j → φ (suc j)) k h) ∣♯
```

<!--en-->
**Lemma** (`bigOr-out`{.Agda}) If `bigOr n φ`{.Agda} is satisfied, some disjunct is satisfied. The index is returned under the sheaf existential, since the disjunction itself is.
<!--zh-->
**引理** (`bigOr-out`{.Agda}) 若 `bigOr n φ`{.Agda} 被满足，则某个析取项被满足。析取本身是层化存在量化，所以下标在层化存在量化之下返回。
<!--ja-->
**補題** (`bigOr-out`{.Agda}) `bigOr n φ`{.Agda} が充足されるなら、ある選言項が充足される。選言そのものが層化存在量化なので、添字は層化存在量化の下で返る。
<!--/-->

```agda
  bigOr-out : (n : ℕ) (φ : Fin (suc n) → Formula S m) → ⟨ γ ⊨̃ bigOr n φ ⟩♯
            → ∥ Σ[ k ∶ Fin (suc n) ] ⟨ γ ⊨̃ φ k ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
**Proof** With one member the index is `zero`{.Agda}. Otherwise the hypothesis `h₀`{.Agda} is a sheaf existential of the two cases, and `bind♯`{.Agda} lets us treat each case while staying under the existential. In the first case the index is `zero`{.Agda}. In the second case the recursive call on the tail returns an index under the existential, and `map♯`{.Agda} shifts it by `suc`{.Agda}.
<!--zh-->
**证明** 只有一个成员时下标是 `zero`{.Agda}。否则假设 `h₀`{.Agda} 是两种情形的层化存在量化，`bind♯`{.Agda} 让我们在保持于存在量化之下的同时处理每种情形。第一种情形下标是 `zero`{.Agda}。第二种情形中，对尾部的递归调用在存在量化之下返回一个下标，`map♯`{.Agda} 再用 `suc`{.Agda} 把它后移。
<!--ja-->
**証明** 成員が一つなら添字は `zero`{.Agda} である。そうでなければ、仮定 `h₀`{.Agda} は二つの場合の層化存在量化であり、`bind♯`{.Agda} により存在量化の下にとどまったまま各場合を扱える。第一の場合、添字は `zero`{.Agda} である。第二の場合、尾部への再帰呼び出しが存在量化の下で添字を返し、`map♯`{.Agda} がそれを `suc`{.Agda} でずらす。
<!--/-->

```agda
  bigOr-out 0 φ h = ∣ zero , h ∣♯
  bigOr-out (suc n) φ h₀ = bind♯ h₀
    (⊎-rec (λ h → ∣ zero , h ∣♯)
           (λ h → map♯ (λ t → suc (t .fst) , t .snd) (bigOr-out n (λ j → φ (suc j)) h)))
```

<!--en-->
**Lemma** (`bigAnd-in`{.Agda}) If every conjunct is satisfied, so is `bigAnd n φ`{.Agda}. The proof pairs the first conjunct with the induction hypothesis for the tail.
<!--zh-->
**引理** (`bigAnd-in`{.Agda}) 若每个合取项都被满足，则 `bigAnd n φ`{.Agda} 被满足。证明把第一个合取项与对尾部的归纳假设配成序对。
<!--ja-->
**補題** (`bigAnd-in`{.Agda}) すべての連言項が充足されるなら、`bigAnd n φ`{.Agda} も充足される。証明は最初の連言項と尾部への帰納法の仮定を対にする。
<!--/-->

```agda
  bigAnd-in : (n : ℕ) (φ : Fin (suc n) → Formula S m)
            → ((k : Fin (suc n)) → ⟨ γ ⊨̃ φ k ⟩♯) → ⟨ γ ⊨̃ bigAnd n φ ⟩♯
  bigAnd-in 0 φ h = h zero
  bigAnd-in (suc n) φ h = h zero , bigAnd-in n (λ j → φ (suc j)) (λ k → h (suc k))
```

<!--en-->
**Lemma** (`bigAnd-out`{.Agda}) If `bigAnd n φ`{.Agda} is satisfied, every conjunct is. At index `zero`{.Agda} we take the first component, and at `suc k`{.Agda} we recurse into the second component, which satisfies the fold of the tail.
<!--zh-->
**引理** (`bigAnd-out`{.Agda}) 若 `bigAnd n φ`{.Agda} 被满足，则每个合取项都被满足。在下标 `zero`{.Agda} 处取第一分量，在 `suc k`{.Agda} 处递归进入第二分量，它满足尾部的折叠。
<!--ja-->
**補題** (`bigAnd-out`{.Agda}) `bigAnd n φ`{.Agda} が充足されるなら、すべての連言項が充足される。添字 `zero`{.Agda} では第一成分をとり、`suc k`{.Agda} では第二成分へ再帰する。第二成分は尾部の畳み込みを充足する。
<!--/-->

```agda
  bigAnd-out : (n : ℕ) (φ : Fin (suc n) → Formula S m) → ⟨ γ ⊨̃ bigAnd n φ ⟩♯
             → (k : Fin (suc n)) → ⟨ γ ⊨̃ φ k ⟩♯
  bigAnd-out 0 φ h zero = h
  bigAnd-out (suc n) φ h zero = h .fst
  bigAnd-out (suc n) φ h (suc k) = bigAnd-out n (λ j → φ (suc j)) (h .snd) k
```

</div>
</details>

<!--en-->
## Boundedness and the successor atom

The quantifiers defined next are meant to be bounded. The pair atom is bounded: `prAtL`{.Agda} is the lift of an atom that is bounded in the hierarchy, and `Δ₀-relabelFo`{.Agda} carries that certificate over to the model.

**Lemma** (`Δ₀-prAtL`{.Agda}) The atom `prAtL q u v`{.Agda} is a `Δ₀`{.Agda} formula.
<!--zh-->
## 有界性与后继原子

接下来定义的量词应当是有界的。有序对原子是有界的：`prAtL`{.Agda} 是[层级]{.term-ref #hierarchy}中一个有界原子的提升，`Δ₀-relabelFo`{.Agda} 把那个证书带到模型中。

**引理** (`Δ₀-prAtL`{.Agda}) 原子 `prAtL q u v`{.Agda} 是 `Δ₀`{.Agda} 公式。
<!--ja-->
## 有界性と後者の原子

次に定義する量化子は有界であるべきものである。順序対の原子は有界である。`prAtL`{.Agda} は階層で有界な原子の持ち上げであり、`Δ₀-relabelFo`{.Agda} がその証明書をモデルへ運ぶ。

**補題** (`Δ₀-prAtL`{.Agda}) 原子 `prAtL q u v`{.Agda} は `Δ₀`{.Agda} 論理式である。
<!--/-->

```agda
Δ₀-prAtL : ∀ {m} (q u v : Fin m) → Δ₀ (prAtL q u v)
Δ₀-prAtL q u v = Δ₀-relabelFo _ (Δ₀-prAt q u v)
```

<!--en-->
The successor atom `sucAtL i j`{.Agda} has the same kind of reading: the set at position `j`{.Agda} is the successor `sucV`{.Agda} of the set at position `i`{.Agda}. The adequacy theorem `sucAtL-adequate`{.Agda} gives the two directions below, by the same transport as for `pr-out`{.Agda} and `pr-in`{.Agda}.

**Lemma** (`suc-out`{.Agda}) If `sucAtL i j`{.Agda} is satisfied at `γ`{.Agda}, the underlying set at `j`{.Agda} equals the successor of the underlying set at `i`{.Agda}.
<!--zh-->
后继原子 `sucAtL i j`{.Agda} 有同样的读法：位置 `j`{.Agda} 处的集合是位置 `i`{.Agda} 处集合的后继 `sucV`{.Agda}。充分性定理 `sucAtL-adequate`{.Agda} 以与 `pr-out`{.Agda}、`pr-in`{.Agda} 相同的传输给出下面两个方向。

**引理** (`suc-out`{.Agda}) 若 `sucAtL i j`{.Agda} 在 `γ`{.Agda} 处被满足，则 `j`{.Agda} 处的[底层]{.gloss}集合等于 `i`{.Agda} 处[底层]{.gloss}集合的后继。
<!--ja-->
後者の原子 `sucAtL i j`{.Agda} も同じ読み方をもつ。位置 `j`{.Agda} の集合は位置 `i`{.Agda} の集合の後者 `sucV`{.Agda} である。妥当性定理 `sucAtL-adequate`{.Agda} が、`pr-out`{.Agda} と `pr-in`{.Agda} と同じ輸送によって、以下の二つの向きを与える。

**補題** (`suc-out`{.Agda}) `sucAtL i j`{.Agda} が `γ`{.Agda} で充足されるなら、`j`{.Agda} の基礎となる集合は `i`{.Agda} の基礎となる集合の後者に等しい。
<!--/-->

```agda
suc-out : ∀ {m} (i j : Fin m) (γ : Vec S m) → ⟨ γ ⊨̃ sucAtL i j ⟩♯
        → (lookup j γ) .fst ≡ sucV ((lookup i γ) .fst)
suc-out i j γ h = subst ⟨_⟩♯ (sucAtL-adequate i j γ) h
```

<!--en-->
**Lemma** (`suc-in`{.Agda}) Conversely, the equation yields the satisfaction of `sucAtL i j`{.Agda}, by transport along the inverse of `sucAtL-adequate`{.Agda}.
<!--zh-->
**引理** (`suc-in`{.Agda}) 反过来，这个等式给出 `sucAtL i j`{.Agda} 的满足关系，方法是沿 `sucAtL-adequate`{.Agda} 的逆传输。
<!--ja-->
**補題** (`suc-in`{.Agda}) 逆に、この等式から `sucAtL i j`{.Agda} の充足関係が得られる。`sucAtL-adequate`{.Agda} の逆に沿って輸送すればよい。
<!--/-->

```agda
suc-in : ∀ {m} (i j : Fin m) (γ : Vec S m)
       → (lookup j γ) .fst ≡ sucV ((lookup i γ) .fst) → ⟨ γ ⊨̃ sucAtL i j ⟩♯
suc-in i j γ e = subst ⟨_⟩♯ (sym (sucAtL-adequate i j γ)) e
```

<!--en-->
## Quantifiers over the components of a pair

Coded syntax repeatedly quantifies over the components of a pair held at some position. A bounded formula cannot name a component directly, since the pair `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda} has no fixed outer bound to quantify over. It can quantify over a member of the pair that contains both components, the container `⁅ u , v ⁆`{.Agda}, and then over a component inside the container. Four macros do this, in existential and universal form. Each takes the position `x`{.Agda} of the pair and a body.

In `sndEx`{.Agda} and `sndAll`{.Agda} the first component is already held at a position `u`{.Agda}, and only the second component is bound. The body lives in the environment `v ∷ s ∷ γ`{.Agda}, with `s`{.Agda} the container and `v`{.Agda} the second component. Positions of the outer environment are moved past the two new binders by `sh 2`{.Agda}.

**Construction** (`sndEx`{.Agda}) There are a container `s`{.Agda} in the pair and a member `v`{.Agda} of `s`{.Agda} such that the pair at `x`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, and the body holds.
<!--zh-->
## 对有序对分量的量词

码化语法反复对某个位置上的有序对的分量量化。有界公式不能直接指名分量，因为有序对 `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda} 没有可供量化的固定外层界限。它可以对包含两个分量的有序对成员量化，即容器 `⁅ u , v ⁆`{.Agda}，再对容器中的分量量化。四个宏以存在与全称两种形式做这件事。每个宏取有序对所在的位置 `x`{.Agda} 和一个公式体。

在 `sndEx`{.Agda} 与 `sndAll`{.Agda} 中，第一分量已在位置 `u`{.Agda} 处，只约束第二分量。公式体处于环境 `v ∷ s ∷ γ`{.Agda} 中，其中 `s`{.Agda} 是容器，`v`{.Agda} 是第二分量。外层环境的位置由 `sh 2`{.Agda} 移过两个新的约束子。

**构造** (`sndEx`{.Agda}) 有序对中存在容器 `s`{.Agda}，`s`{.Agda} 中存在成员 `v`{.Agda}，使 `x`{.Agda} 处的有序对是 `u`{.Agda} 与 `v`{.Agda} 的有序对，并且公式体成立。
<!--ja-->
## 順序対の成分についての量化子

符号化された構文は、ある位置にある順序対の成分について繰り返し量化する。有界な論理式は成分を直接名指せない。順序対 `⁅ ⁅ u ⁆s , ⁅ u , v ⁆ ⁆`{.Agda} には、量化の範囲となる固定された外側の界限がないからである。両方の成分を含む対の成員、すなわち容器 `⁅ u , v ⁆`{.Agda} について量化し、続いて容器の中の成分について量化することはできる。四つのマクロが、存在と全称の形でこれを行う。各マクロは、対のある位置 `x`{.Agda} と本体を受け取る。

`sndEx`{.Agda} と `sndAll`{.Agda} では、第一成分はすでに位置 `u`{.Agda} にあり、束縛するのは第二成分だけである。本体は環境 `v ∷ s ∷ γ`{.Agda} の中にあり、`s`{.Agda} は容器、`v`{.Agda} は第二成分である。外側の環境の位置は `sh 2`{.Agda} によって二つの新しい束縛子の分だけずらされる。

**構成** (`sndEx`{.Agda}) 対の中に容器 `s`{.Agda} と `s`{.Agda} の成員 `v`{.Agda} が存在し、`x`{.Agda} の対が `u`{.Agda} と `v`{.Agda} の対であり、本体が成り立つ。
<!--/-->

```agda
sndEx : ∀ {m} → Fin m → Fin m → Formula S (2 + m) → Formula S m
sndEx x u body =
  ∃̇∈ (var x) (∃̇∈ (var i0) (prAtL (sh 2 x) (sh 2 u) i0 ∧̇ body))
```

<!--en-->
**Construction** (`sndAll`{.Agda}) For every container `s`{.Agda} in the pair and every member `v`{.Agda} of `s`{.Agda}, if the pair at `x`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, then the body holds.
<!--zh-->
**构造** (`sndAll`{.Agda}) 对有序对中的每个容器 `s`{.Agda} 和 `s`{.Agda} 的每个成员 `v`{.Agda}，若 `x`{.Agda} 处的有序对是 `u`{.Agda} 与 `v`{.Agda} 的有序对，则公式体成立。
<!--ja-->
**構成** (`sndAll`{.Agda}) 対の中のすべての容器 `s`{.Agda} と `s`{.Agda} のすべての成員 `v`{.Agda} について、`x`{.Agda} の対が `u`{.Agda} と `v`{.Agda} の対であるなら、本体が成り立つ。
<!--/-->

```agda
sndAll : ∀ {m} → Fin m → Fin m → Formula S (2 + m) → Formula S m
sndAll x u body =
  ∀̇∈ (var x) (∀̇∈ (var i0) (prAtL (sh 2 x) (sh 2 u) i0 ⇒̇ body))
```

<!--en-->
In `bothEx`{.Agda} and `bothAll`{.Agda} neither component is held at a position, so both are bound inside the container. The body lives in the environment `v ∷ u ∷ s ∷ γ`{.Agda}, and the pair atom reads the second component at `i0`{.Agda} and the first at `i1`{.Agda}.

**Construction** (`bothEx`{.Agda}) There are a container `s`{.Agda} in the pair and members `u`{.Agda} and `v`{.Agda} of `s`{.Agda} such that the pair at `x`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, and the body holds.
<!--zh-->
在 `bothEx`{.Agda} 与 `bothAll`{.Agda} 中，两个分量都不在某个位置上，所以都在容器内部被约束。公式体处于环境 `v ∷ u ∷ s ∷ γ`{.Agda} 中，有序对原子在 `i0`{.Agda} 处读第二分量，在 `i1`{.Agda} 处读第一分量。

**构造** (`bothEx`{.Agda}) 有序对中存在容器 `s`{.Agda}，`s`{.Agda} 中存在成员 `u`{.Agda} 与 `v`{.Agda}，使 `x`{.Agda} 处的有序对是 `u`{.Agda} 与 `v`{.Agda} 的有序对，并且公式体成立。
<!--ja-->
`bothEx`{.Agda} と `bothAll`{.Agda} では、どちらの成分もある位置にはないので、両方が容器の内側で束縛される。本体は環境 `v ∷ u ∷ s ∷ γ`{.Agda} の中にあり、順序対の原子は第二成分を `i0`{.Agda} で、第一成分を `i1`{.Agda} で読む。

**構成** (`bothEx`{.Agda}) 対の中に容器 `s`{.Agda} と `s`{.Agda} の成員 `u`{.Agda}、`v`{.Agda} が存在し、`x`{.Agda} の対が `u`{.Agda} と `v`{.Agda} の対であり、本体が成り立つ。
<!--/-->

```agda
bothEx : ∀ {m} → Fin m → Formula S (3 + m) → Formula S m
bothEx x body =
  ∃̇∈ (var x) (∃̇∈ (var i0) (∃̇∈ (var i1) (prAtL (sh 3 x) i1 i0 ∧̇ body)))
```

<!--en-->
**Construction** (`bothAll`{.Agda}) For every container `s`{.Agda} in the pair and all members `u`{.Agda} and `v`{.Agda} of `s`{.Agda}, if the pair at `x`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, then the body holds.
<!--zh-->
**构造** (`bothAll`{.Agda}) 对有序对中的每个容器 `s`{.Agda} 和 `s`{.Agda} 的所有成员 `u`{.Agda}、`v`{.Agda}，若 `x`{.Agda} 处的有序对是 `u`{.Agda} 与 `v`{.Agda} 的有序对，则公式体成立。
<!--ja-->
**構成** (`bothAll`{.Agda}) 対の中のすべての容器 `s`{.Agda} と `s`{.Agda} のすべての成員 `u`{.Agda}、`v`{.Agda} について、`x`{.Agda} の対が `u`{.Agda} と `v`{.Agda} の対であるなら、本体が成り立つ。
<!--/-->

```agda
bothAll : ∀ {m} → Fin m → Formula S (3 + m) → Formula S m
bothAll x body =
  ∀̇∈ (var x) (∀̇∈ (var i0) (∀̇∈ (var i1) (prAtL (sh 3 x) i1 i0 ⇒̇ body)))
```

<!--en-->
The macros keep a bounded body bounded. Each new quantifier ranges over the pair or over the container, and the pair atom is bounded by `Δ₀-prAtL`{.Agda}. A formula built with them therefore receives its certificate from the certificate of its body, without a traversal of the whole formula. We record it for the two macros over the second component.

**Lemma** (`Δ₀-sndEx`{.Agda}) If the body is a `Δ₀`{.Agda} formula, so is `sndEx x u body`{.Agda}. The two bounded existentials are `δ-∃∈`{.Agda}, and the conjunction of the pair atom with the body is `δ-∧`{.Agda}.
<!--zh-->
这些宏保持公式体的有界性。每个新量词都取遍有序对或容器，有序对原子由 `Δ₀-prAtL`{.Agda} 是有界的。因此用它们构造的公式可以从公式体的证书得到自己的证书，而不必遍历整条公式。我们对第二分量上的两个宏记下这一点。

**引理** (`Δ₀-sndEx`{.Agda}) 若公式体是 `Δ₀`{.Agda} 公式，则 `sndEx x u body`{.Agda} 也是。两个有界存在量词由 `δ-∃∈`{.Agda} 给出，有序对原子与公式体的合取由 `δ-∧`{.Agda} 给出。
<!--ja-->
これらのマクロは、有界な本体を有界なまま保つ。新しい量化子はどれも対か容器の上を走り、順序対の原子は `Δ₀-prAtL`{.Agda} により有界である。したがって、これらで作った論理式は、論理式全体をたどらなくても、本体の証明書から自分の証明書を得る。第二成分についての二つのマクロについて、このことを記録しておく。

**補題** (`Δ₀-sndEx`{.Agda}) 本体が `Δ₀`{.Agda} 論理式なら、`sndEx x u body`{.Agda} もそうである。二つの有界存在量化子は `δ-∃∈`{.Agda} であり、順序対の原子と本体の連言は `δ-∧`{.Agda} である。
<!--/-->

```agda
Δ₀-sndEx : ∀ {m} (x u : Fin m) {body : Formula S (2 + m)} → Δ₀ body → Δ₀ (sndEx x u body)
Δ₀-sndEx x u d = δ-∃∈ (δ-∃∈ (δ-∧ (Δ₀-prAtL (sh 2 x) (sh 2 u) i0) d))
```

<!--en-->
**Lemma** (`Δ₀-sndAll`{.Agda}) Likewise for `sndAll x u body`{.Agda}, with `δ-∀∈`{.Agda} for the bounded universals and `δ-⇒`{.Agda} for the implication from the pair atom to the body.
<!--zh-->
**引理** (`Δ₀-sndAll`{.Agda}) `sndAll x u body`{.Agda} 同理，有界全称量词由 `δ-∀∈`{.Agda} 给出，从有序对原子到公式体的蕴涵由 `δ-⇒`{.Agda} 给出。
<!--ja-->
**補題** (`Δ₀-sndAll`{.Agda}) `sndAll x u body`{.Agda} についても同様である。有界全称量化子は `δ-∀∈`{.Agda} であり、順序対の原子から本体への含意は `δ-⇒`{.Agda} である。
<!--/-->

```agda
Δ₀-sndAll : ∀ {m} (x u : Fin m) {body : Formula S (2 + m)} → Δ₀ body → Δ₀ (sndAll x u body)
Δ₀-sndAll x u d = δ-∀∈ (δ-∀∈ (δ-⇒ (Δ₀-prAtL (sh 2 x) (sh 2 u) i0) d))
```

<!--en-->
## Reading the quantifiers over the second component

The satisfaction of these formulas unfolds into nested statements over containers and components. The lemmas below state it in terms of the data one actually wants: the container `s`{.Agda}, the component `v`{.Agda}, the equation `X ≡ pr U (v .fst)`{.Agda} between the underlying sets, and the body at the extended environment. The existential macros are satisfied as sheaf existentials, so their `out` lemmas return the data under the sheaf existential. The universal macros take the data as explicit arguments.

The module below fixes the position `x`{.Agda} of the pair, the position `u`{.Agda} of its first component, the body and the environment `γ`{.Agda}. The names `X`{.Agda} and `U`{.Agda} are the underlying sets at those positions.
<!--zh-->
## 读取对第二分量的量词

这些公式的满足关系展开为关于容器与分量的嵌套陈述。下面的引理用人们真正需要的数据来陈述它：容器 `s`{.Agda}、分量 `v`{.Agda}、[底层]{.gloss}集合之间的等式 `X ≡ pr U (v .fst)`{.Agda}，以及在扩张后的环境中的公式体。存在型的宏的满足关系是层化存在量化，所以它们的 `out` 引理在层化存在量化之下返回数据。全称型的宏则把数据作为显式参数。

下面的模块固定有序对的位置 `x`{.Agda}、其第一分量的位置 `u`{.Agda}、公式体和环境 `γ`{.Agda}。名字 `X`{.Agda} 与 `U`{.Agda} 是这些位置上的[底层]{.gloss}集合。
<!--ja-->
## 第二成分についての量化子を読む

これらの論理式の充足関係は、容器と成分についての入れ子の主張に展開される。以下の補題は、それを実際に必要なデータで述べる。容器 `s`{.Agda}、成分 `v`{.Agda}、基礎となる集合の間の等式 `X ≡ pr U (v .fst)`{.Agda}、そして拡張された環境での本体である。存在型のマクロは層化存在量化として充足されるので、その `out` 補題はデータを層化存在量化の下で返す。全称型のマクロは、データを明示的な引数として受け取る。

次のモジュールは、対の位置 `x`{.Agda}、その第一成分の位置 `u`{.Agda}、本体、環境 `γ`{.Agda} を固定する。名前 `X`{.Agda} と `U`{.Agda} は、それらの位置の基礎となる集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x u : Fin m) (body : Formula S (2 + m)) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    X = (lookup x γ) .fst
    U = (lookup u γ) .fst
```

<!--en-->
**Lemma** (`sndEx-out`{.Agda}) If `sndEx x u body`{.Agda} is satisfied at `γ`{.Agda}, then there merely exist a component `v`{.Agda} and a container `s`{.Agda} with `X ≡ pr U (v .fst)`{.Agda} such that the body holds at `v ∷ s ∷ γ`{.Agda}. Merely means under the sheaf existential.
<!--zh-->
**引理** (`sndEx-out`{.Agda}) 若 `sndEx x u body`{.Agda} 在 `γ`{.Agda} 处被满足，则仅仅存在分量 `v`{.Agda} 与容器 `s`{.Agda}，使 `X ≡ pr U (v .fst)`{.Agda}，并且公式体在 `v ∷ s ∷ γ`{.Agda} 处成立。仅仅指在层化存在量化之下。
<!--ja-->
**補題** (`sndEx-out`{.Agda}) `sndEx x u body`{.Agda} が `γ`{.Agda} で充足されるなら、`X ≡ pr U (v .fst)`{.Agda} をみたす成分 `v`{.Agda} と容器 `s`{.Agda} が単に存在し、本体が `v ∷ s ∷ γ`{.Agda} で成り立つ。ここで単にとは、層化存在量化の下ということである。
<!--/-->

```agda
  sndEx-out : ⟨ γ ⊨̃ sndEx x u body ⟩♯
            → ∥ Σ[ v ∶ S ] Σ[ s ∶ S ] ((X ≡ pr U (v .fst)) × ⟨ (v ∷ s ∷ γ) ⊨̃ body ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis `h₀`{.Agda} is a sheaf existential of a container `t`{.Agda}, under which sits another sheaf existential of a component `r`{.Agda}. The function `bind♯`{.Agda} opens the outer one and `map♯`{.Agda} the inner one. The equation comes from `pr-out`{.Agda} applied to the pair atom in `r`{.Agda}, and the body is carried over unchanged.
<!--zh-->
**证明** 假设 `h₀`{.Agda} 是关于容器 `t`{.Agda} 的层化存在量化，其下又有一个关于分量 `r`{.Agda} 的层化存在量化。函数 `bind♯`{.Agda} 打开外层，`map♯`{.Agda} 打开内层。等式来自把 `pr-out`{.Agda} 作用于 `r`{.Agda} 中的有序对原子，公式体则原样带过。
<!--ja-->
**証明** 仮定 `h₀`{.Agda} は容器 `t`{.Agda} についての層化存在量化であり、その下に成分 `r`{.Agda} についての別の層化存在量化がある。関数 `bind♯`{.Agda} が外側を、`map♯`{.Agda} が内側を開く。等式は `r`{.Agda} の中の順序対の原子に `pr-out`{.Agda} を適用して得られ、本体はそのまま持ち越される。
<!--/-->

```agda
  sndEx-out h₀ = bind♯ h₀ (λ t → map♯
    (λ r → r .fst , t .fst
         , (pr-out (sh 2 x) (sh 2 u) i0 (r .fst ∷ t .fst ∷ γ) (r .snd .snd .fst)
           , r .snd .snd .snd))
    (t .snd .snd))
```

<!--en-->
**Lemma** (`sndEx-in`{.Agda}) Conversely, a component `v`{.Agda}, a container `s`{.Agda} that is a member of `X`{.Agda} with `v`{.Agda} a member of `s`{.Agda}, the equation `X ≡ pr U (v .fst)`{.Agda} and the body at `v ∷ s ∷ γ`{.Agda} give the satisfaction of `sndEx x u body`{.Agda}. The proof introduces the two sheaf existentials with `∣_∣♯`{.Agda} and rebuilds the pair atom by `pr-in`{.Agda}.
<!--zh-->
**引理** (`sndEx-in`{.Agda}) 反过来，分量 `v`{.Agda}、属于 `X`{.Agda} 的容器 `s`{.Agda} 且 `v`{.Agda} 属于 `s`{.Agda}、等式 `X ≡ pr U (v .fst)`{.Agda}，以及 `v ∷ s ∷ γ`{.Agda} 处的公式体，合起来给出 `sndEx x u body`{.Agda} 的满足关系。证明用 `∣_∣♯`{.Agda} 引入双重层化存在量化，并用 `pr-in`{.Agda} 重建有序对原子。
<!--ja-->
**補題** (`sndEx-in`{.Agda}) 逆に、成分 `v`{.Agda}、`X`{.Agda} の成員である容器 `s`{.Agda} と、その `s`{.Agda} の成員である `v`{.Agda}、等式 `X ≡ pr U (v .fst)`{.Agda}、そして `v ∷ s ∷ γ`{.Agda} での本体から、`sndEx x u body`{.Agda} の充足関係が得られる。証明は `∣_∣♯`{.Agda} で二つの層化存在量化を導入し、`pr-in`{.Agda} で順序対の原子を再構成する。
<!--/-->

```agda
  sndEx-in : (v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
           → ⟨ (v ∷ s ∷ γ) ⊨̃ body ⟩♯ → ⟨ γ ⊨̃ sndEx x u body ⟩♯
  sndEx-in v s s∈ v∈ e hb = ∣ s , (s∈ , ∣ v , (v∈ , (pr-in (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e , hb)) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`sndAll-out`{.Agda}) If `sndAll x u body`{.Agda} is satisfied, then for every container `s`{.Agda} in `X`{.Agda}, every member `v`{.Agda} of `s`{.Agda} and every equation `X ≡ pr U (v .fst)`{.Agda}, the body holds at `v ∷ s ∷ γ`{.Agda}. The proof applies the hypothesis to the container and the component, with the pair atom rebuilt by `pr-in`{.Agda}.
<!--zh-->
**引理** (`sndAll-out`{.Agda}) 若 `sndAll x u body`{.Agda} 被满足，则对 `X`{.Agda} 中的每个容器 `s`{.Agda}、`s`{.Agda} 的每个成员 `v`{.Agda} 以及每个等式 `X ≡ pr U (v .fst)`{.Agda}，公式体在 `v ∷ s ∷ γ`{.Agda} 处成立。证明把假设作用于容器与分量，有序对原子由 `pr-in`{.Agda} 重建。
<!--ja-->
**補題** (`sndAll-out`{.Agda}) `sndAll x u body`{.Agda} が充足されるなら、`X`{.Agda} の中のすべての容器 `s`{.Agda}、`s`{.Agda} のすべての成員 `v`{.Agda}、およびすべての等式 `X ≡ pr U (v .fst)`{.Agda} について、本体は `v ∷ s ∷ γ`{.Agda} で成り立つ。証明は仮定を容器と成分に適用し、順序対の原子は `pr-in`{.Agda} で再構成する。
<!--/-->

```agda
  sndAll-out : ⟨ γ ⊨̃ sndAll x u body ⟩♯
             → (v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
             → ⟨ (v ∷ s ∷ γ) ⊨̃ body ⟩♯
  sndAll-out h v s s∈ v∈ e = h s s∈ v v∈ (pr-in (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e)
```

<!--en-->
**Lemma** (`sndAll-in`{.Agda}) Conversely, a function giving the body for all such data yields the satisfaction of `sndAll x u body`{.Agda}. It is applied to the pair atom after `pr-out`{.Agda} turns the atom into an equation.
<!--zh-->
**引理** (`sndAll-in`{.Agda}) 反过来，一个对所有这类数据给出公式体的函数，给出 `sndAll x u body`{.Agda} 的满足关系。先由 `pr-out`{.Agda} 把原子化为等式，再把它作用于其上。
<!--ja-->
**補題** (`sndAll-in`{.Agda}) 逆に、そのようなデータのすべてに対して本体を与える関数から、`sndAll x u body`{.Agda} の充足関係が得られる。`pr-out`{.Agda} が原子を等式に直した後で、その関数を適用する。
<!--/-->

```agda
  sndAll-in : ((v s : S) → s .fst ∈ᵗ X → v .fst ∈ᵗ s .fst → X ≡ pr U (v .fst)
               → ⟨ (v ∷ s ∷ γ) ⊨̃ body ⟩♯)
            → ⟨ γ ⊨̃ sndAll x u body ⟩♯
  sndAll-in k s s∈ v v∈ e = k v s s∈ v∈ (pr-out (sh 2 x) (sh 2 u) i0 (v ∷ s ∷ γ) e)
```

</div>
</details>

<!--en-->
## Reading the quantifiers over both components

The same four readings hold for the macros that bind both components. The body now lives at `v ∷ u ∷ s ∷ γ`{.Agda}, and the existential `out` lemma opens three nested sheaf existentials instead of two. The module below fixes the position `x`{.Agda} of the pair, the body and the environment `γ`{.Agda}, and `X`{.Agda} is the underlying set at `x`{.Agda}.
<!--zh-->
## 读取对两个分量的量词

对约束两个分量的宏，同样的四种读法成立。公式体现在处于 `v ∷ u ∷ s ∷ γ`{.Agda}，存在型的 `out` 引理要打开三重而不是双重嵌套的层化存在量化。下面的模块固定有序对的位置 `x`{.Agda}、公式体和环境 `γ`{.Agda}，`X`{.Agda} 是 `x`{.Agda} 处的[底层]{.gloss}集合。
<!--ja-->
## 両方の成分についての量化子を読む

両方の成分を束縛するマクロについても、同じ四つの読み方が成り立つ。本体は `v ∷ u ∷ s ∷ γ`{.Agda} にあり、存在型の `out` 補題は二つではなく三つの入れ子の層化存在量化を開く。次のモジュールは、対の位置 `x`{.Agda}、本体、環境 `γ`{.Agda} を固定し、`X`{.Agda} は `x`{.Agda} の基礎となる集合である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x : Fin m) (body : Formula S (3 + m)) (γ : Vec S m) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    X = (lookup x γ) .fst
```

<!--en-->
**Lemma** (`bothEx-out`{.Agda}) If `bothEx x body`{.Agda} is satisfied at `γ`{.Agda}, then there merely exist components `u`{.Agda} and `v`{.Agda} and a container `s`{.Agda} with `X ≡ pr (u .fst) (v .fst)`{.Agda} such that the body holds at `v ∷ u ∷ s ∷ γ`{.Agda}.
<!--zh-->
**引理** (`bothEx-out`{.Agda}) 若 `bothEx x body`{.Agda} 在 `γ`{.Agda} 处被满足，则仅仅存在分量 `u`{.Agda}、`v`{.Agda} 与容器 `s`{.Agda}，使 `X ≡ pr (u .fst) (v .fst)`{.Agda}，并且公式体在 `v ∷ u ∷ s ∷ γ`{.Agda} 处成立。
<!--ja-->
**補題** (`bothEx-out`{.Agda}) `bothEx x body`{.Agda} が `γ`{.Agda} で充足されるなら、`X ≡ pr (u .fst) (v .fst)`{.Agda} をみたす成分 `u`{.Agda}、`v`{.Agda} と容器 `s`{.Agda} が単に存在し、本体が `v ∷ u ∷ s ∷ γ`{.Agda} で成り立つ。
<!--/-->

```agda
  bothEx-out : ⟨ γ ⊨̃ bothEx x body ⟩♯
             → ∥ Σ[ u ∶ S ] Σ[ v ∶ S ] Σ[ s ∶ S ]
                 ((X ≡ pr (u .fst) (v .fst)) × ⟨ (v ∷ u ∷ s ∷ γ) ⊨̃ body ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The hypothesis is a sheaf existential of a container `t₁`{.Agda}, then of a first component `t₂`{.Agda}, then of a second component `r`{.Agda}. Two uses of `bind♯`{.Agda} open the outer layers and `map♯`{.Agda} opens the last. As before, `pr-out`{.Agda} turns the pair atom into the equation, here with the positions `i1`{.Agda} and `i0`{.Agda} of the first and second components.
<!--zh-->
**证明** 假设是依次关于容器 `t₁`{.Agda}、第一分量 `t₂`{.Agda}、第二分量 `r`{.Agda} 的层化存在量化。两次 `bind♯`{.Agda} 打开外层，`map♯`{.Agda} 打开最内层。同前，`pr-out`{.Agda} 把有序对原子化为等式，这里用的是第一、第二分量的位置 `i1`{.Agda} 与 `i0`{.Agda}。
<!--ja-->
**証明** 仮定は、容器 `t₁`{.Agda}、第一成分 `t₂`{.Agda}、第二成分 `r`{.Agda} の順の層化存在量化である。二回の `bind♯`{.Agda} が外側の段を開き、`map♯`{.Agda} が最後の段を開く。前と同じく `pr-out`{.Agda} が順序対の原子を等式に直す。ここで使う位置は、第一・第二成分の `i1`{.Agda} と `i0`{.Agda} である。
<!--/-->

```agda
  bothEx-out h₀ = bind♯ h₀ (λ t₁ → bind♯ (t₁ .snd .snd) (λ t₂ → map♯
    (λ r → t₂ .fst , r .fst , t₁ .fst
         , (pr-out (sh 3 x) i1 i0 (r .fst ∷ t₂ .fst ∷ t₁ .fst ∷ γ) (r .snd .snd .fst)
           , r .snd .snd .snd))
    (t₂ .snd .snd)))
```

<!--en-->
**Lemma** (`bothEx-in`{.Agda}) Conversely, the components `u`{.Agda} and `v`{.Agda}, a container `s`{.Agda} in `X`{.Agda} containing both, the equation `X ≡ pr (u .fst) (v .fst)`{.Agda} and the body at `v ∷ u ∷ s ∷ γ`{.Agda} give the satisfaction of `bothEx x body`{.Agda}, by introducing the three sheaf existentials in turn.
<!--zh-->
**引理** (`bothEx-in`{.Agda}) 反过来，分量 `u`{.Agda} 与 `v`{.Agda}、`X`{.Agda} 中包含二者的容器 `s`{.Agda}、等式 `X ≡ pr (u .fst) (v .fst)`{.Agda}，以及 `v ∷ u ∷ s ∷ γ`{.Agda} 处的公式体，依次引入三重层化存在量化，给出 `bothEx x body`{.Agda} 的满足关系。
<!--ja-->
**補題** (`bothEx-in`{.Agda}) 逆に、成分 `u`{.Agda}、`v`{.Agda}、両方を含む `X`{.Agda} の中の容器 `s`{.Agda}、等式 `X ≡ pr (u .fst) (v .fst)`{.Agda}、`v ∷ u ∷ s ∷ γ`{.Agda} での本体から、三つの層化存在量化を順に導入して `bothEx x body`{.Agda} の充足関係が得られる。
<!--/-->

```agda
  bothEx-in : (u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
            → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨̃ body ⟩♯ → ⟨ γ ⊨̃ bothEx x body ⟩♯
  bothEx-in u v s s∈ u∈ v∈ e hb =
    ∣ s , (s∈ , ∣ u , (u∈ , ∣ v , (v∈ , (pr-in (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e , hb)) ∣♯) ∣♯) ∣♯
```

<!--en-->
**Lemma** (`bothAll-out`{.Agda}) If `bothAll x body`{.Agda} is satisfied, the body holds at `v ∷ u ∷ s ∷ γ`{.Agda} for every container `s`{.Agda} in `X`{.Agda}, all members `u`{.Agda} and `v`{.Agda} of `s`{.Agda}, and every equation `X ≡ pr (u .fst) (v .fst)`{.Agda}.
<!--zh-->
**引理** (`bothAll-out`{.Agda}) 若 `bothAll x body`{.Agda} 被满足，则对 `X`{.Agda} 中的每个容器 `s`{.Agda}、`s`{.Agda} 的所有成员 `u`{.Agda} 与 `v`{.Agda}，以及每个等式 `X ≡ pr (u .fst) (v .fst)`{.Agda}，公式体在 `v ∷ u ∷ s ∷ γ`{.Agda} 处成立。
<!--ja-->
**補題** (`bothAll-out`{.Agda}) `bothAll x body`{.Agda} が充足されるなら、`X`{.Agda} の中のすべての容器 `s`{.Agda}、`s`{.Agda} のすべての成員 `u`{.Agda}、`v`{.Agda}、およびすべての等式 `X ≡ pr (u .fst) (v .fst)`{.Agda} について、本体は `v ∷ u ∷ s ∷ γ`{.Agda} で成り立つ。
<!--/-->

```agda
  bothAll-out : ⟨ γ ⊨̃ bothAll x body ⟩♯
              → (u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
              → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨̃ body ⟩♯
  bothAll-out h u v s s∈ u∈ v∈ e = h s s∈ u u∈ v v∈ (pr-in (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e)
```

<!--en-->
**Lemma** (`bothAll-in`{.Agda}) Conversely, a function giving the body for all such data yields the satisfaction of `bothAll x body`{.Agda}, after `pr-out`{.Agda} turns the pair atom into the equation.
<!--zh-->
**引理** (`bothAll-in`{.Agda}) 反过来，一个对所有这类数据给出公式体的函数，在 `pr-out`{.Agda} 把有序对原子化为等式之后，给出 `bothAll x body`{.Agda} 的满足关系。
<!--ja-->
**補題** (`bothAll-in`{.Agda}) 逆に、そのようなデータのすべてに対して本体を与える関数から、`pr-out`{.Agda} が順序対の原子を等式に直した後で、`bothAll x body`{.Agda} の充足関係が得られる。
<!--/-->

```agda
  bothAll-in : ((u v s : S) → s .fst ∈ᵗ X → u .fst ∈ᵗ s .fst → v .fst ∈ᵗ s .fst
                → X ≡ pr (u .fst) (v .fst) → ⟨ (v ∷ u ∷ s ∷ γ) ⊨̃ body ⟩♯)
             → ⟨ γ ⊨̃ bothAll x body ⟩♯
  bothAll-in k s s∈ u u∈ v v∈ e = k u v s s∈ u∈ v∈ (pr-out (sh 3 x) i1 i0 (v ∷ u ∷ s ∷ γ) e)
```

</div>
</details>

<!--en-->
## Supplying the container

The readers above ask the caller for a container, but a caller usually knows only that the pair at `x`{.Agda} has components `u`{.Agda} and `v`{.Agda}. The container is determined by the pair: `container`{.Agda} turns the equation `X ≡ pr (u .fst) (v .fst)`{.Agda} into a member `s`{.Agda} of the pair that contains both components. The four lemmas below insert this container, so that a caller reasons about the components alone. The module fixes the position `x`{.Agda}, the environment `γ`{.Agda}, the two components `u`{.Agda}, `v`{.Agda} and the equation `e`{.Agda}.
<!--zh-->
## 提供容器

上面的读取引理要求调用者给出容器，但调用者通常只知道 `x`{.Agda} 处的有序对有分量 `u`{.Agda} 与 `v`{.Agda}。容器由有序对决定：`container`{.Agda} 把等式 `X ≡ pr (u .fst) (v .fst)`{.Agda} 变成有序对的一个同时包含两个分量的成员 `s`{.Agda}。下面四条引理插入这个容器，使调用者只需对分量作推理。模块固定位置 `x`{.Agda}、环境 `γ`{.Agda}、两个分量 `u`{.Agda}、`v`{.Agda} 和等式 `e`{.Agda}。
<!--ja-->
## 容器を供給する

上の読み取りの補題は呼び出し側に容器を求めるが、呼び出し側が通常知っているのは、`x`{.Agda} の対が成分 `u`{.Agda} と `v`{.Agda} をもつことだけである。容器は対によって決まる。`container`{.Agda} は等式 `X ≡ pr (u .fst) (v .fst)`{.Agda} から、両方の成分を含む対の成員 `s`{.Agda} を作る。以下の四つの補題がこの容器を挿入するので、呼び出し側は成分だけについて推論すればよい。モジュールは位置 `x`{.Agda}、環境 `γ`{.Agda}、二つの成分 `u`{.Agda}、`v`{.Agda}、等式 `e`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {m : ℕ} (x : Fin m) (γ : Vec S m) (u v : S)
         (e : (lookup x γ) .fst ≡ pr (u .fst) (v .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    c = container (lookup x γ) u v e
```

<!--en-->
**Lemma** (`fillSnd`{.Agda}) Suppose the body holds at `v ∷ c .fst ∷ γ`{.Agda}, and the position `ui`{.Agda} holds a set whose underlying set is `u .fst`{.Agda}. Then `sndEx x ui body`{.Agda} is satisfied at `γ`{.Agda}. The proof is `sndEx-in`{.Agda} at the component `v`{.Agda} and the container `c .fst`{.Agda}, with the equation `e`{.Agda} adjusted along `qu`{.Agda} to read `pr`{.Agda} of the underlying set at `ui`{.Agda}.
<!--zh-->
**引理** (`fillSnd`{.Agda}) 设公式体在 `v ∷ c .fst ∷ γ`{.Agda} 处成立，且位置 `ui`{.Agda} 上的集合的[底层]{.gloss}集合是 `u .fst`{.Agda}。则 `sndEx x ui body`{.Agda} 在 `γ`{.Agda} 处被满足。证明是在分量 `v`{.Agda} 和容器 `c .fst`{.Agda} 处使用 `sndEx-in`{.Agda}，并沿 `qu`{.Agda} 调整等式 `e`{.Agda}，使它读作对 `ui`{.Agda} 处[底层]{.gloss}集合取 `pr`{.Agda}。
<!--ja-->
**補題** (`fillSnd`{.Agda}) 本体が `v ∷ c .fst ∷ γ`{.Agda} で成り立ち、位置 `ui`{.Agda} の集合の基礎となる集合が `u .fst`{.Agda} であるとする。このとき `sndEx x ui body`{.Agda} は `γ`{.Agda} で充足される。証明は、成分 `v`{.Agda} と容器 `c .fst`{.Agda} で `sndEx-in`{.Agda} を用い、等式 `e`{.Agda} を `qu`{.Agda} に沿って調整して、`ui`{.Agda} の基礎となる集合の `pr`{.Agda} として読めるようにする。
<!--/-->

```agda
  fillSnd : (body : Formula S (2 + m)) → ⟨ (v ∷ c .fst ∷ γ) ⊨̃ body ⟩♯
          → (ui : Fin m) → (lookup ui γ) .fst ≡ u .fst → ⟨ γ ⊨̃ sndEx x ui body ⟩♯
  fillSnd body hb ui qu = sndEx-in x ui body γ v (c .fst) (c .snd .fst) (c .snd .snd .snd)
    (e ∙ cong (λ w → pr w (v .fst)) (sym qu)) hb
```

<!--en-->
**Lemma** (`fillBoth`{.Agda}) If the body holds at `v ∷ u ∷ c .fst ∷ γ`{.Agda}, then `bothEx x body`{.Agda} is satisfied at `γ`{.Agda}. This is `bothEx-in`{.Agda} with the container and its two memberships taken from `c`{.Agda}.
<!--zh-->
**引理** (`fillBoth`{.Agda}) 若公式体在 `v ∷ u ∷ c .fst ∷ γ`{.Agda} 处成立，则 `bothEx x body`{.Agda} 在 `γ`{.Agda} 处被满足。这就是 `bothEx-in`{.Agda}，其容器及两个成员关系取自 `c`{.Agda}。
<!--ja-->
**補題** (`fillBoth`{.Agda}) 本体が `v ∷ u ∷ c .fst ∷ γ`{.Agda} で成り立つなら、`bothEx x body`{.Agda} は `γ`{.Agda} で充足される。これは `bothEx-in`{.Agda} であり、容器とその二つの所属は `c`{.Agda} から取る。
<!--/-->

```agda
  fillBoth : (body : Formula S (3 + m)) → ⟨ (v ∷ u ∷ c .fst ∷ γ) ⊨̃ body ⟩♯
           → ⟨ γ ⊨̃ bothEx x body ⟩♯
  fillBoth body hb = bothEx-in x body γ u v (c .fst) (c .snd .fst) (c .snd .snd .fst)
    (c .snd .snd .snd) e hb
```

<!--en-->
**Lemma** (`useSnd`{.Agda}) Conversely, from `sndAll x ui body`{.Agda} at `γ`{.Agda}, with `ui`{.Agda} holding the first component as in `fillSnd`{.Agda}, we obtain the body at `v ∷ c .fst ∷ γ`{.Agda}. This is `sndAll-out`{.Agda} at the given container and component.
<!--zh-->
**引理** (`useSnd`{.Agda}) 反过来，由 `γ`{.Agda} 处的 `sndAll x ui body`{.Agda}，并设 `ui`{.Agda} 如 `fillSnd`{.Agda} 中那样持有第一分量，得到 `v ∷ c .fst ∷ γ`{.Agda} 处的公式体。这就是在给定的容器与分量处使用 `sndAll-out`{.Agda}。
<!--ja-->
**補題** (`useSnd`{.Agda}) 逆に、`γ`{.Agda} での `sndAll x ui body`{.Agda} から、`ui`{.Agda} が `fillSnd`{.Agda} と同様に第一成分を保持しているとして、`v ∷ c .fst ∷ γ`{.Agda} での本体が得られる。これは与えられた容器と成分での `sndAll-out`{.Agda} である。
<!--/-->

```agda
  useSnd : (body : Formula S (2 + m)) (ui : Fin m) → (lookup ui γ) .fst ≡ u .fst
         → ⟨ γ ⊨̃ sndAll x ui body ⟩♯ → ⟨ (v ∷ c .fst ∷ γ) ⊨̃ body ⟩♯
  useSnd body ui qu h = sndAll-out x ui body γ h v (c .fst) (c .snd .fst) (c .snd .snd .snd)
    (e ∙ cong (λ w → pr w (v .fst)) (sym qu))
```

<!--en-->
**Lemma** (`useBoth`{.Agda}) From `bothAll x body`{.Agda} at `γ`{.Agda} we obtain the body at `v ∷ u ∷ c .fst ∷ γ`{.Agda}. This is `bothAll-out`{.Agda} at the given container and components.
<!--zh-->
**引理** (`useBoth`{.Agda}) 由 `γ`{.Agda} 处的 `bothAll x body`{.Agda}，得到 `v ∷ u ∷ c .fst ∷ γ`{.Agda} 处的公式体。这就是在给定的容器与分量处使用 `bothAll-out`{.Agda}。
<!--ja-->
**補題** (`useBoth`{.Agda}) `γ`{.Agda} での `bothAll x body`{.Agda} から、`v ∷ u ∷ c .fst ∷ γ`{.Agda} での本体が得られる。これは与えられた容器と成分での `bothAll-out`{.Agda} である。
<!--/-->

```agda
  useBoth : (body : Formula S (3 + m)) → ⟨ γ ⊨̃ bothAll x body ⟩♯
          → ⟨ (v ∷ u ∷ c .fst ∷ γ) ⊨̃ body ⟩♯
  useBoth body h = bothAll-out x body γ h u v (c .fst) (c .snd .fst) (c .snd .snd .fst)
    (c .snd .snd .snd) e
```

</div>
</details>

<!--en-->
## Recap

The named positions `i12`{.Agda} to `i19`{.Agda} and the patterns `f0`{.Agda} to `f9`{.Agda} extend the shared vocabulary for deeply nested variables and for finite families. The folds `bigOr`{.Agda} and `bigAnd`{.Agda} turn a finite family of formulas into one formula, with readers `bigOr-in`{.Agda}, `bigOr-out`{.Agda}, `bigAnd-in`{.Agda} and `bigAnd-out`{.Agda}. The pair atom is read by `pr-out`{.Agda} and `pr-in`{.Agda}, its components are recovered by `fstS`{.Agda} and `sndS`{.Agda}, and the successor atom is read by `suc-out`{.Agda} and `suc-in`{.Agda}. The bounded quantifiers `sndEx`{.Agda}, `sndAll`{.Agda}, `bothEx`{.Agda} and `bothAll`{.Agda} bind the components of a coded pair through an internal container, and their introduction and elimination lemmas state their meaning in terms of components. Thus the filling lemmas `fillSnd`{.Agda}, `fillBoth`{.Agda}, `useSnd`{.Agda} and `useBoth`{.Agda} let later chapters reason about components without exhibiting the container.
<!--zh-->
## 回顾

具名位置 `i12`{.Agda} 至 `i19`{.Agda} 与模式 `f0`{.Agda} 至 `f9`{.Agda} 扩充了处理深度嵌套变元和有穷族的共用词汇。折叠 `bigOr`{.Agda} 与 `bigAnd`{.Agda} 把有穷公式族变成一个公式，并配有读取引理 `bigOr-in`{.Agda}、`bigOr-out`{.Agda}、`bigAnd-in`{.Agda} 与 `bigAnd-out`{.Agda}。有序对原子由 `pr-out`{.Agda} 与 `pr-in`{.Agda} 读取，其分量由 `fstS`{.Agda} 与 `sndS`{.Agda} 恢复，后继原子由 `suc-out`{.Agda} 与 `suc-in`{.Agda} 读取。有界量词 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda} 与 `bothAll`{.Agda} 经内部容器约束码化有序对的分量，它们的引入与消去引理用分量陈述其含义。因此，填充引理 `fillSnd`{.Agda}、`fillBoth`{.Agda}、`useSnd`{.Agda} 与 `useBoth`{.Agda} 使后续章节无需给出容器，就能对分量作推理。
<!--ja-->
## まとめ

名前付きの位置 `i12`{.Agda} から `i19`{.Agda} とパターン `f0`{.Agda} から `f9`{.Agda} は、深く入れ子になった変数と有限個の族のための共通の語彙を拡張する。畳み込み `bigOr`{.Agda} と `bigAnd`{.Agda} は有限個の論理式の族を一つの論理式にし、読み取りの補題 `bigOr-in`{.Agda}、`bigOr-out`{.Agda}、`bigAnd-in`{.Agda}、`bigAnd-out`{.Agda} を伴う。順序対の原子は `pr-out`{.Agda} と `pr-in`{.Agda} で読まれ、その成分は `fstS`{.Agda} と `sndS`{.Agda} で回復され、後者の原子は `suc-out`{.Agda} と `suc-in`{.Agda} で読まれる。有界量化子 `sndEx`{.Agda}、`sndAll`{.Agda}、`bothEx`{.Agda}、`bothAll`{.Agda} は、内部の容器を通して符号化された順序対の成分を束縛し、それらの導入補題と除去補題が意味を成分で述べる。こうして、充填の補題 `fillSnd`{.Agda}、`fillBoth`{.Agda}、`useSnd`{.Agda}、`useBoth`{.Agda} により、後続の章は容器を示さずに成分について推論できる。
<!--/-->
