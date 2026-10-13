```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Formulas for singletons and pairs
<!--zh-->
# 单元素集与有序对的公式
<!--ja-->
# 一元集合と対を表す論理式
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter writes the bounded formulas `sglAt`{.Agda}, `pairAt`{.Agda} and `prAt`{.Agda}, which recognize by membership alone a singleton, an unordered pair and a Kuratowski ordered pair. Its adequacy theorem `prAt-adequate`{.Agda} identifies satisfaction of `prAt`{.Agda} with the proposition that one value is the pair `pr`{.Agda} of two others, and these readers are the basis of all later coding of environments and formulas. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章写出有界公式 `sglAt`{.Agda}、`pairAt`{.Agda} 和 `prAt`{.Agda}，它们仅凭成员关系识别单元素集、无序对和 Kuratowski 有序对。充分性定理 `prAt-adequate`{.Agda} 把 `prAt`{.Agda} 的满足关系等同于「某个值是另外两个值的对 `pr`{.Agda}」这一命题，这些读式是后文对环境与公式作编码的基础。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は有界な論理式 `sglAt`{.Agda}、`pairAt`{.Agda}、`prAt`{.Agda} を書き下す。これらは所属だけで一元集合、非順序対、Kuratowski 順序対を認識する。妥当性定理 `prAt-adequate`{.Agda} は、`prAt`{.Agda} の充足関係を「ある値が他の二つの値の対 `pr`{.Agda} である」という命題と同一視し、これらの読解式が後の環境と論理式の符号化の基礎になる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Coding.PairFormulas {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯ )
open import FOL.Syntax
  using ( var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; extensionality; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_,_⁆; pair→; pair←; ⁅_⁆s; singl→; singl← )
open import V.Coding {ℓ} Ω♯r using ( pr )
```

<!--en-->
## Semantics over the hierarchy

A first-order formula speaks only of membership and equality, so an object-language formula can recognize a set only by saying which members it has. The target of recognition is the Kuratowski pair `pr U W`{.Agda}, which is the unordered pair of the singleton of `U`{.Agda} and the unordered pair of `U`{.Agda} and `W`{.Agda}. The formulas are read in the hierarchy `𝒮̃ᵥ`{.Agda}, where the underlying type of membership is written `_∈ᵗ_`{.Agda}.
<!--zh-->
## [层级]{.term-ref #hierarchy}上的语义

一阶公式只能谈论成员关系与等词，所以对象语言的公式只能通过说明一个集合有哪些成员来识别它。识别的目标是 Kuratowski 有序对 `pr U W`{.Agda}，即由 `U`{.Agda} 的单元素集与 `U`{.Agda}、`W`{.Agda} 的无序对所组成的无序对。这些公式在[层级]{.term-ref #hierarchy} `𝒮̃ᵥ`{.Agda} 中读出，其中成员关系的底层类型记作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 階層上の意味論

一階の論理式が語れるのは所属と等号だけなので、対象言語の論理式は、集合がどのような成員をもつかを述べることでしか、その集合を認識できない。認識の対象は Kuratowski 順序対 `pr U W`{.Agda} であり、これは `U`{.Agda} の一元集合と `U`{.Agda}、`W`{.Agda} の非順序対からなる非順序対である。論理式は階層 `𝒮̃ᵥ`{.Agda} の中で読まれ、所属の基礎型は `_∈ᵗ_`{.Agda} と書かれる。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Membership in a pair is a disjunction that does not say which side holds. Such a disjunction lives under the sheaf existential, and `sumMap`{.Agda}, the map on sums, will apply a function to each alternative.
<!--zh-->
成员属于一个对是一个不说明哪一边成立的析取。这样的析取住在层化存在量化之下，而和类型上的映射 `sumMap`{.Agda} 将对每个选项分别应用一个函数。
<!--ja-->
対への所属は、どちら側が成り立つかを述べない選言である。そのような選言は層化存在量化の下にあり、直和上の写像 `sumMap`{.Agda} が各選択肢に別々の関数を適用する。
<!--/-->

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
```

<!--en-->
For satisfaction, we use the generic semantics `Sem`{.Agda} over `𝒮̃ᵥ`{.Agda}, with truth values in the null propositions through `sheafTruth V♯`{.Agda}. The constant interpretation is the identity: a constant is a set and denotes itself. So `γ ⊨ φ`{.Agda} is the truth value of `φ`{.Agda} in the environment `γ`{.Agda}, and `⟦ var k ⟧ γ`{.Agda} is the set that `γ`{.Agda} assigns to position `k`{.Agda}.
<!--zh-->
关于满足关系，我们使用 `𝒮̃ᵥ`{.Agda} 上的泛型语义 `Sem`{.Agda}，真值经 `sheafTruth V♯`{.Agda} 取在零化命题中。常元解释是恒等函数：常元是集合，指它自身。于是 `γ ⊨ φ`{.Agda} 是 `φ`{.Agda} 在环境 `γ`{.Agda} 中的真值，`⟦ var k ⟧ γ`{.Agda} 是 `γ`{.Agda} 赋给位置 `k`{.Agda} 的集合。
<!--ja-->
充足関係には、`𝒮̃ᵥ`{.Agda} 上の汎用の意味論 `Sem`{.Agda} を使い、真理値は `sheafTruth V♯`{.Agda} を通して零化命題にとる。定数解釈は恒等関数であり、定数は集合で、それ自身を指す。したがって `γ ⊨ φ`{.Agda} は環境 `γ`{.Agda} での `φ`{.Agda} の真理値であり、`⟦ var k ⟧ γ`{.Agda} は `γ`{.Agda} が位置 `k`{.Agda} に割り当てる集合である。
<!--/-->

```agda
module Sem = FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯)
open Sem.At V♯ id using ( _⊨_; ⟦_⟧ )
```

<!--en-->
## Members of singletons and pairs

The library of the hierarchy describes membership in `⁅ u ⁆s`{.Agda} and in `⁅ u , v ⁆`{.Agda}. We restate it in the form used below. A member of a singleton equals the element, and any set equal to the element is a member.

**Construction** (`∈sgl-elim`{.Agda} `∈sgl-intro`{.Agda})

- `∈sgl-elim`{.Agda} shows that if `y`{.Agda} belongs to the singleton of `u`{.Agda}, then `y`{.Agda} equals `u`{.Agda}.
- `∈sgl-intro`{.Agda} shows that if `y`{.Agda} equals `u`{.Agda}, then `y`{.Agda} belongs to the singleton of `u`{.Agda}.
<!--zh-->
## 单元素集与无序对的成员

[层级]{.term-ref #hierarchy}的库描述了属于 `⁅ u ⁆s`{.Agda} 与属于 `⁅ u , v ⁆`{.Agda} 的含义。我们把它改写成下面使用的形式。单元素集的成员等于那个元素，而任何等于该元素的集合都是成员。

**构造** (`∈sgl-elim`{.Agda} `∈sgl-intro`{.Agda})

- `∈sgl-elim`{.Agda} 表明：若 `y`{.Agda} 属于 `u`{.Agda} 的单元素集，则 `y`{.Agda} 等于 `u`{.Agda}。
- `∈sgl-intro`{.Agda} 表明：若 `y`{.Agda} 等于 `u`{.Agda}，则 `y`{.Agda} 属于 `u`{.Agda} 的单元素集。
<!--ja-->
## 一元集合と非順序対の成員

階層のライブラリは、`⁅ u ⁆s`{.Agda} と `⁅ u , v ⁆`{.Agda} への所属を記述している。これを以下で使う形に言い換える。一元集合の成員はその元に等しく、その元に等しい集合はすべて成員である。

**構成** (`∈sgl-elim`{.Agda} `∈sgl-intro`{.Agda})

- `∈sgl-elim`{.Agda} は、`y`{.Agda} が `u`{.Agda} の一元集合に属するなら `y`{.Agda} が `u`{.Agda} に等しいことを示す。
- `∈sgl-intro`{.Agda} は、`y`{.Agda} が `u`{.Agda} に等しいなら `y`{.Agda} が `u`{.Agda} の一元集合に属することを示す。
<!--/-->

```agda
∈sgl-elim : {u y : V♯} → y ∈ᵗ ⁅ u ⁆s → y ≡ u
∈sgl-elim = singl→

∈sgl-intro : {u y : V♯} → y ≡ u → y ∈ᵗ ⁅ u ⁆s
∈sgl-intro = singl←
```

<!--en-->
For a pair, the analysis of a member is weaker: `y`{.Agda} equals `u`{.Agda} or equals `v`{.Agda}, but the disjunction sits under the sheaf existential `∥ _ ∥♯[ ℓ ]`{.Agda}, since membership does not choose a side.

**Lemma** (`∈pair-elim`{.Agda}) A member of `⁅ u , v ⁆`{.Agda} equals `u`{.Agda} or `v`{.Agda}, in the sense of the sheaf existential.
<!--zh-->
对于无序对，分析一个成员得到的结论较弱：`y`{.Agda} 等于 `u`{.Agda} 或等于 `v`{.Agda}，但这个析取位于层化存在量化 `∥ _ ∥♯[ ℓ ]`{.Agda} 之下，因为成员关系并不选定一边。

**引理** (`∈pair-elim`{.Agda}) `⁅ u , v ⁆`{.Agda} 的成员等于 `u`{.Agda} 或 `v`{.Agda}，其含义是层化存在量化意义下的。
<!--ja-->
非順序対については、成員の分析から得られる結論はより弱い。`y`{.Agda} は `u`{.Agda} に等しいか `v`{.Agda} に等しいが、所属はどちら側かを選ばないので、この選言は層化存在量化 `∥ _ ∥♯[ ℓ ]`{.Agda} の下にある。

**補題** (`∈pair-elim`{.Agda}) `⁅ u , v ⁆`{.Agda} の成員は、層化存在量化の意味で `u`{.Agda} か `v`{.Agda} に等しい。
<!--/-->

```agda
∈pair-elim : {u v y : V♯} → y ∈ᵗ ⁅ u , v ⁆ → ∥ (y ≡ u) ⊎ (y ≡ v) ∥♯[ ℓ ]
∈pair-elim = pair→
```

<!--en-->
Conversely, an equation with either component places a set in the pair, by sealing the equation as the chosen alternative.

**Construction** (`∈pair-introL`{.Agda} `∈pair-introR`{.Agda})

- `∈pair-introL`{.Agda} shows that if `y`{.Agda} equals `u`{.Agda}, then `y`{.Agda} belongs to `⁅ u , v ⁆`{.Agda}.
- `∈pair-introR`{.Agda} shows that if `y`{.Agda} equals `v`{.Agda}, then `y`{.Agda} belongs to `⁅ u , v ⁆`{.Agda}.
<!--zh-->
反过来，一个与任一分量的等式，把相应封装成选定的那个选项，就把集合放进了这个对。

**构造** (`∈pair-introL`{.Agda} `∈pair-introR`{.Agda})

- `∈pair-introL`{.Agda} 表明：若 `y`{.Agda} 等于 `u`{.Agda}，则 `y`{.Agda} 属于 `⁅ u , v ⁆`{.Agda}。
- `∈pair-introR`{.Agda} 表明：若 `y`{.Agda} 等于 `v`{.Agda}，则 `y`{.Agda} 属于 `⁅ u , v ⁆`{.Agda}。
<!--ja-->
逆に、どちらかの成分との等式は、それを選ばれた選択肢として封じることで、集合を対に属させる。

**構成** (`∈pair-introL`{.Agda} `∈pair-introR`{.Agda})

- `∈pair-introL`{.Agda} は、`y`{.Agda} が `u`{.Agda} に等しいなら `y`{.Agda} が `⁅ u , v ⁆`{.Agda} に属することを示す。
- `∈pair-introR`{.Agda} は、`y`{.Agda} が `v`{.Agda} に等しいなら `y`{.Agda} が `⁅ u , v ⁆`{.Agda} に属することを示す。
<!--/-->

```agda
∈pair-introL : {u v y : V♯} → y ≡ u → y ∈ᵗ ⁅ u , v ⁆
∈pair-introL e = pair← ∣ inl e ∣♯

∈pair-introR : {u v y : V♯} → y ≡ v → y ∈ᵗ ⁅ u , v ⁆
∈pair-introR e = pair← ∣ inr e ∣♯
```

<!--en-->
## Characterizing singletons and pairs

Extensionality turns a description of all members into an equation of sets. A set `x`{.Agda} that contains `u`{.Agda} and has no other member is the singleton of `u`{.Agda}.

**Lemma** (`sgl-char`{.Agda}) If `u`{.Agda} belongs to `x`{.Agda} and every member of `x`{.Agda} equals `u`{.Agda}, then `x`{.Agda} equals `⁅ u ⁆s`{.Agda}.
<!--zh-->
## 单元素集与无序对的刻画

外延性把对所有成员的描述变成集合之间的等式。包含 `u`{.Agda} 且没有其他成员的集合 `x`{.Agda}，就是 `u`{.Agda} 的单元素集。

**引理** (`sgl-char`{.Agda}) 若 `u`{.Agda} 属于 `x`{.Agda}，且 `x`{.Agda} 的每个成员都等于 `u`{.Agda}，则 `x`{.Agda} 等于 `⁅ u ⁆s`{.Agda}。
<!--ja-->
## 一元集合と非順序対の特徴づけ

外延性は、すべての成員の記述を集合の等式に変える。`u`{.Agda} を含み、ほかに成員をもたない集合 `x`{.Agda} は、`u`{.Agda} の一元集合である。

**補題** (`sgl-char`{.Agda}) `u`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} のすべての成員が `u`{.Agda} に等しいなら、`x`{.Agda} は `⁅ u ⁆s`{.Agda} に等しい。
<!--/-->

```agda
sgl-char : (x u : V♯) → u ∈ᵗ x → ((y : V♯) → y ∈ᵗ x → y ≡ u) → x ≡ ⁅ u ⁆s
sgl-char x u hu hall = extensionality x ⁅ u ⁆s sub₁ sub₂
  where
```

<!--en-->
**Proof** Extensionality asks for the two inclusions. A member of `x`{.Agda} equals `u`{.Agda} by the hypothesis `hall`{.Agda}, so `∈sgl-intro`{.Agda} places it in the singleton. Conversely, a member of the singleton equals `u`{.Agda} by `∈sgl-elim`{.Agda}, and rewriting the hypothesis `hu`{.Agda} along this equation places it in `x`{.Agda}.
<!--zh-->
**证明** 外延性要求两个包含关系。`x`{.Agda} 的成员由假设 `hall`{.Agda} 等于 `u`{.Agda}，所以 `∈sgl-intro`{.Agda} 把它放进单元素集。反过来，单元素集的成员由 `∈sgl-elim`{.Agda} 等于 `u`{.Agda}，沿这个等式改写假设 `hu`{.Agda}，就把它放进 `x`{.Agda}。
<!--ja-->
**証明** 外延性は二つの包含を要求する。`x`{.Agda} の成員は仮定 `hall`{.Agda} により `u`{.Agda} に等しいので、`∈sgl-intro`{.Agda} がそれを一元集合に入れる。逆に、一元集合の成員は `∈sgl-elim`{.Agda} により `u`{.Agda} に等しく、この等式に沿って仮定 `hu`{.Agda} を書き換えると、それが `x`{.Agda} に入る。
<!--/-->

```agda
  sub₁ : (y : V♯) → y ∈ᵗ x → y ∈ᵗ ⁅ u ⁆s
  sub₁ y hy = ∈sgl-intro (hall y hy)
  sub₂ : (y : V♯) → y ∈ᵗ ⁅ u ⁆s → y ∈ᵗ x
  sub₂ y hy = subst (_∈ᵗ x) (sym (∈sgl-elim hy)) hu
```

<!--en-->
For a pair, the hypothesis on the members is weaker, because it is a sheaf existential.

**Lemma** (`pair-char`{.Agda}) If `u`{.Agda} and `v`{.Agda} belong to `x`{.Agda}, and every member of `x`{.Agda} equals `u`{.Agda} or `v`{.Agda} in the sense of the sheaf existential, then `x`{.Agda} equals `⁅ u , v ⁆`{.Agda}.
<!--zh-->
对于无序对，关于成员的假设较弱，因为它是层化存在量化。

**引理** (`pair-char`{.Agda}) 若 `u`{.Agda} 与 `v`{.Agda} 属于 `x`{.Agda}，且 `x`{.Agda} 的每个成员在层化存在量化的意义下等于 `u`{.Agda} 或 `v`{.Agda}，则 `x`{.Agda} 等于 `⁅ u , v ⁆`{.Agda}。
<!--ja-->
非順序対については、成員についての仮定は層化存在量化なので、より弱い。

**補題** (`pair-char`{.Agda}) `u`{.Agda} と `v`{.Agda} が `x`{.Agda} に属し、`x`{.Agda} のすべての成員が層化存在量化の意味で `u`{.Agda} か `v`{.Agda} に等しいなら、`x`{.Agda} は `⁅ u , v ⁆`{.Agda} に等しい。
<!--/-->

```agda
pair-char : (x u v : V♯) → u ∈ᵗ x → v ∈ᵗ x
          → ((y : V♯) → y ∈ᵗ x → ∥ (y ≡ u) ⊎ (y ≡ v) ∥♯[ ℓ ])
          → x ≡ ⁅ u , v ⁆
pair-char x u v hu hv hall = extensionality x ⁅ u , v ⁆ sub₁ sub₂
  where
```

<!--en-->
**Proof** For the first inclusion, a member `y`{.Agda} of `x`{.Agda} satisfies the disjunction `hall y hy`{.Agda}. The goal, membership in the pair, is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential, and `∈pair-introL`{.Agda} or `∈pair-introR`{.Agda} handles each alternative.
<!--zh-->
**证明** 第一个包含：`x`{.Agda} 的成员 `y`{.Agda} 满足析取 `hall y hy`{.Agda}。目标，即属于这个对，是零化命题，所以 `rec♯`{.Agda} 可以消去层化存在量化，每个选项分别由 `∈pair-introL`{.Agda} 或 `∈pair-introR`{.Agda} 处理。
<!--ja-->
**証明** 第一の包含では、`x`{.Agda} の成員 `y`{.Agda} は選言 `hall y hy`{.Agda} を満たす。目標、すなわち対への所属は零化命題なので、`rec♯`{.Agda} で層化存在量化を消去でき、各選択肢は `∈pair-introL`{.Agda} または `∈pair-introR`{.Agda} が処理する。
<!--/-->

```agda
  sub₁ : (y : V♯) → y ∈ᵗ x → y ∈ᵗ ⁅ u , v ⁆
  sub₁ y hy = rec♯ ((y ∈ ⁅ u , v ⁆) .fst) ((y ∈ ⁅ u , v ⁆) .snd)
    (⊎-rec (∈pair-introL {u = u} {v = v}) (∈pair-introR {u = u} {v = v})) (hall y hy)
```

<!--en-->
For the second inclusion, `∈pair-elim`{.Agda} splits a member of the pair into the two alternatives. In each, rewriting the hypothesis `hu`{.Agda} or `hv`{.Agda} along the equation places the member in `x`{.Agda}.
<!--zh-->
第二个包含：`∈pair-elim`{.Agda} 把这个对的成员拆成两个选项。在每个选项中，沿等式改写假设 `hu`{.Agda} 或 `hv`{.Agda}，就把该成员放进 `x`{.Agda}。
<!--ja-->
第二の包含では、`∈pair-elim`{.Agda} が対の成員を二つの選択肢に分ける。各選択肢で、等式に沿って仮定 `hu`{.Agda} または `hv`{.Agda} を書き換えると、その成員が `x`{.Agda} に入る。
<!--/-->

```agda
  sub₂ : (y : V♯) → y ∈ᵗ ⁅ u , v ⁆ → y ∈ᵗ x
  sub₂ y hy = rec♯ ((y ∈ x) .fst) ((y ∈ x) .snd)
    (⊎-rec (λ e → subst (_∈ᵗ x) (sym e) hu)
           (λ e → subst (_∈ᵗ x) (sym e) hv)) (∈pair-elim hy)
```

<!--en-->
## Recognizing a Kuratowski pair

The Kuratowski pair `pr U W`{.Agda} has exactly two members: the singleton of `U`{.Agda} and the unordered pair of `U`{.Agda} and `W`{.Agda}. A set `Q`{.Agda} is this pair when it has a member of each kind and no other member. We name the two kinds by their defining conditions on a set `w`{.Agda}, in the form that the reading formulas will test.

**Definition** (`SglOf`{.Agda}) The condition `SglOf U w`{.Agda} says that `U`{.Agda} belongs to `w`{.Agda} and every member of `w`{.Agda} equals `U`{.Agda}.
<!--zh-->
## 识别 Kuratowski 有序对

Kuratowski 有序对 `pr U W`{.Agda} 恰有两个成员：`U`{.Agda} 的单元素集，以及 `U`{.Agda} 与 `W`{.Agda} 的无序对。集合 `Q`{.Agda} 是这个对，当且仅当它有这两种成员各一个，且没有别的成员。我们用对集合 `w`{.Agda} 的定义条件来命名这两种成员，所取的形式正是后面的读取公式要检验的。

**定义** (`SglOf`{.Agda}) 条件 `SglOf U w`{.Agda} 说：`U`{.Agda} 属于 `w`{.Agda}，且 `w`{.Agda} 的每个成员都等于 `U`{.Agda}。
<!--ja-->
## Kuratowski 順序対の認識

Kuratowski 順序対 `pr U W`{.Agda} の成員はちょうど二つ、`U`{.Agda} の一元集合と `U`{.Agda}、`W`{.Agda} の非順序対である。集合 `Q`{.Agda} がこの対であるのは、この二種類の成員をそれぞれもち、ほかに成員をもたないときである。この二種類を、集合 `w`{.Agda} についての定義条件で名づける。形は、後の読解式が検査するものである。

**定義** (`SglOf`{.Agda}) 条件 `SglOf U w`{.Agda} は、`U`{.Agda} が `w`{.Agda} に属し、`w`{.Agda} のすべての成員が `U`{.Agda} に等しいことを述べる。
<!--/-->

```agda
private
  SglOf : V♯ → V♯ → Type (ℓ-suc ℓ)
  SglOf U w = (U ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → z ≡ U)
```

<!--en-->
**Definition** (`PairOf`{.Agda}) The condition `PairOf U W w`{.Agda} says that `U`{.Agda} and `W`{.Agda} belong to `w`{.Agda}, and every member of `w`{.Agda} equals `U`{.Agda} or `W`{.Agda} in the sense of the sheaf existential.
<!--zh-->
**定义** (`PairOf`{.Agda}) 条件 `PairOf U W w`{.Agda} 说：`U`{.Agda} 与 `W`{.Agda} 属于 `w`{.Agda}，且 `w`{.Agda} 的每个成员在层化存在量化的意义下等于 `U`{.Agda} 或 `W`{.Agda}。
<!--ja-->
**定義** (`PairOf`{.Agda}) 条件 `PairOf U W w`{.Agda} は、`U`{.Agda} と `W`{.Agda} が `w`{.Agda} に属し、`w`{.Agda} のすべての成員が層化存在量化の意味で `U`{.Agda} か `W`{.Agda} に等しいことを述べる。
<!--/-->

```agda
  PairOf : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
  PairOf U W w =
    (U ∈ᵗ w) × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ (z ≡ U) ⊎ (z ≡ W) ∥♯[ ℓ ]))
```

<!--en-->
The characterization lemmas show that the two conditions pin down the sets they describe.

**Construction** (`sglOf→≡`{.Agda} `pairOf→≡`{.Agda})

- `sglOf→≡`{.Agda} shows by `sgl-char`{.Agda} that if `SglOf U w`{.Agda} holds, then `w`{.Agda} equals the singleton of `U`{.Agda}.
- `pairOf→≡`{.Agda} shows by `pair-char`{.Agda} that if `PairOf U W w`{.Agda} holds, then `w`{.Agda} equals the pair of `U`{.Agda} and `W`{.Agda}.
<!--zh-->
刻画引理表明，这两个条件确定了它们所描述的集合。

**构造** (`sglOf→≡`{.Agda} `pairOf→≡`{.Agda})

- `sglOf→≡`{.Agda} 由 `sgl-char`{.Agda} 表明：若 `SglOf U w`{.Agda} 成立，则 `w`{.Agda} 等于 `U`{.Agda} 的单元素集。
- `pairOf→≡`{.Agda} 由 `pair-char`{.Agda} 表明：若 `PairOf U W w`{.Agda} 成立，则 `w`{.Agda} 等于 `U`{.Agda} 与 `W`{.Agda} 的无序对。
<!--ja-->
特徴づけの補題は、この二つの条件が、記述する集合を定めることを示す。

**構成** (`sglOf→≡`{.Agda} `pairOf→≡`{.Agda})

- `sglOf→≡`{.Agda} は、`sgl-char`{.Agda} により、`SglOf U w`{.Agda} が成り立つなら `w`{.Agda} が `U`{.Agda} の一元集合に等しいことを示す。
- `pairOf→≡`{.Agda} は、`pair-char`{.Agda} により、`PairOf U W w`{.Agda} が成り立つなら `w`{.Agda} が `U`{.Agda} と `W`{.Agda} の非順序対に等しいことを示す。
<!--/-->

```agda
  sglOf→≡ : {U w : V♯} → SglOf U w → w ≡ ⁅ U ⁆s
  sglOf→≡ {U} {w} (hu , hall) = sgl-char w U hu hall

  pairOf→≡ : {U W w : V♯} → PairOf U W w → w ≡ ⁅ U , W ⁆
  pairOf→≡ {U} {W} {w} (hu , hv , hall) = pair-char w U W hu hv hall
```

<!--en-->
The singleton and the pair satisfy their own conditions, by the membership lemmas above.

**Construction** (`sglOf⁅⁆`{.Agda} `pairOf⁅⁆`{.Agda})

- `sglOf⁅⁆`{.Agda} shows by `∈sgl-intro`{.Agda} and `∈sgl-elim`{.Agda} that the singleton of `U`{.Agda} satisfies `SglOf U`{.Agda}.
- `pairOf⁅⁆`{.Agda} shows by `∈pair-introL`{.Agda}, `∈pair-introR`{.Agda} and `∈pair-elim`{.Agda} that the pair of `U`{.Agda} and `W`{.Agda} satisfies `PairOf U W`{.Agda}.
<!--zh-->
单元素集和无序对满足它们各自的条件，这由上面的成员引理得出。

**构造** (`sglOf⁅⁆`{.Agda} `pairOf⁅⁆`{.Agda})

- `sglOf⁅⁆`{.Agda} 由 `∈sgl-intro`{.Agda} 与 `∈sgl-elim`{.Agda} 表明 `U`{.Agda} 的单元素集满足 `SglOf U`{.Agda}。
- `pairOf⁅⁆`{.Agda} 由 `∈pair-introL`{.Agda}、`∈pair-introR`{.Agda} 与 `∈pair-elim`{.Agda} 表明 `U`{.Agda} 与 `W`{.Agda} 的无序对满足 `PairOf U W`{.Agda}。
<!--ja-->
一元集合と非順序対は、それぞれの条件を満たす。これは上の所属の補題から従う。

**構成** (`sglOf⁅⁆`{.Agda} `pairOf⁅⁆`{.Agda})

- `sglOf⁅⁆`{.Agda} は、`∈sgl-intro`{.Agda} と `∈sgl-elim`{.Agda} により、`U`{.Agda} の一元集合が `SglOf U`{.Agda} を満たすことを示す。
- `pairOf⁅⁆`{.Agda} は、`∈pair-introL`{.Agda}、`∈pair-introR`{.Agda}、`∈pair-elim`{.Agda} により、`U`{.Agda} と `W`{.Agda} の非順序対が `PairOf U W`{.Agda} を満たすことを示す。
<!--/-->

```agda
  sglOf⁅⁆ : (U : V♯) → SglOf U ⁅ U ⁆s
  sglOf⁅⁆ U = ∈sgl-intro refl , (λ z z∈ → ∈sgl-elim z∈)

  pairOf⁅⁆ : (U W : V♯) → PairOf U W ⁅ U , W ⁆
  pairOf⁅⁆ U W = ∈pair-introL refl , ∈pair-introR refl , (λ z z∈ → ∈pair-elim z∈)
```

<!--en-->
The conditions are transported along equations of sets: a set equal to the singleton or the pair satisfies the corresponding condition.

**Construction** (`sglOf-subst`{.Agda} `pairOf-subst`{.Agda})

- `sglOf-subst`{.Agda} shows that if `w`{.Agda} equals the singleton of `U`{.Agda}, then `SglOf U w`{.Agda} holds.
- `pairOf-subst`{.Agda} shows that if `w`{.Agda} equals the pair of `U`{.Agda} and `W`{.Agda}, then `PairOf U W w`{.Agda} holds.
<!--zh-->
这两个条件可以沿集合之间的等式搬运：等于单元素集或无序对的集合满足相应的条件。

**构造** (`sglOf-subst`{.Agda} `pairOf-subst`{.Agda})

- `sglOf-subst`{.Agda} 表明：若 `w`{.Agda} 等于 `U`{.Agda} 的单元素集，则 `SglOf U w`{.Agda} 成立。
- `pairOf-subst`{.Agda} 表明：若 `w`{.Agda} 等于 `U`{.Agda} 与 `W`{.Agda} 的无序对，则 `PairOf U W w`{.Agda} 成立。
<!--ja-->
この二つの条件は、集合の等式に沿って運べる。一元集合または非順序対に等しい集合は、対応する条件を満たす。

**構成** (`sglOf-subst`{.Agda} `pairOf-subst`{.Agda})

- `sglOf-subst`{.Agda} は、`w`{.Agda} が `U`{.Agda} の一元集合に等しいなら `SglOf U w`{.Agda} が成り立つことを示す。
- `pairOf-subst`{.Agda} は、`w`{.Agda} が `U`{.Agda} と `W`{.Agda} の非順序対に等しいなら `PairOf U W w`{.Agda} が成り立つことを示す。
<!--/-->

```agda
  sglOf-subst : {U w : V♯} → w ≡ ⁅ U ⁆s → SglOf U w
  sglOf-subst {U} e = subst (SglOf U) (sym e) (sglOf⁅⁆ U)

  pairOf-subst : {U W w : V♯} → w ≡ ⁅ U , W ⁆ → PairOf U W w
  pairOf-subst {U} {W} e = subst (PairOf U W) (sym e) (pairOf⁅⁆ U W)
```

<!--en-->
The characterization of the Kuratowski pair has two directions. In the forward direction, three hypotheses on `Q`{.Agda} suffice: some member satisfies `SglOf U`{.Agda}, some member satisfies `PairOf U W`{.Agda}, and every member satisfies one of the two. All three are stated under the sheaf existential.

**Lemma** (`prChar-fwd`{.Agda}) Under these three hypotheses, `Q`{.Agda} equals `pr U W`{.Agda}.
<!--zh-->
Kuratowski 有序对的刻画有两个方向。正向只需要关于 `Q`{.Agda} 的三个假设：某个成员满足 `SglOf U`{.Agda}，某个成员满足 `PairOf U W`{.Agda}，并且每个成员满足二者之一。三个假设都陈述在层化存在量化之下。

**引理** (`prChar-fwd`{.Agda}) 在这三个假设下，`Q`{.Agda} 等于 `pr U W`{.Agda}。
<!--ja-->
Kuratowski 順序対の特徴づけには二つの方向がある。順方向では、`Q`{.Agda} についての三つの仮定で足りる。ある成員が `SglOf U`{.Agda} を満たし、ある成員が `PairOf U W`{.Agda} を満たし、すべての成員がその二つのどちらかを満たす。三つとも層化存在量化の下で述べられる。

**補題** (`prChar-fwd`{.Agda}) この三つの仮定の下で、`Q`{.Agda} は `pr U W`{.Agda} に等しい。
<!--/-->

```agda
prChar-fwd : (Q U W : V♯)
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ]
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ]
  → ((y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ])
  → Q ≡ pr U W
```

<!--en-->
**Proof** The set `pr U W`{.Agda} is the pair of `⁅ U ⁆s`{.Agda} and `⁅ U , W ⁆`{.Agda}, so `pair-char`{.Agda} asks for three facts. The first hypothesis yields a member `w`{.Agda} of `Q`{.Agda} satisfying `SglOf U`{.Agda}; the equation `sglOf→≡`{.Agda} identifies it with the singleton, so the singleton belongs to `Q`{.Agda}. The elimination is into membership in `Q`{.Agda}, a null proposition, so `rec♯`{.Agda} applies.
<!--zh-->
**证明** 集合 `pr U W`{.Agda} 是 `⁅ U ⁆s`{.Agda} 与 `⁅ U , W ⁆`{.Agda} 的无序对，所以 `pair-char`{.Agda} 要求三件事实。第一个假设给出 `Q`{.Agda} 的一个满足 `SglOf U`{.Agda} 的成员 `w`{.Agda}；等式 `sglOf→≡`{.Agda} 把它等同于单元素集，所以单元素集属于 `Q`{.Agda}。这里消去的目标是属于 `Q`{.Agda}，它是零化命题，所以可用 `rec♯`{.Agda}。
<!--ja-->
**証明** 集合 `pr U W`{.Agda} は `⁅ U ⁆s`{.Agda} と `⁅ U , W ⁆`{.Agda} の非順序対なので、`pair-char`{.Agda} は三つの事実を要求する。第一の仮定は、`SglOf U`{.Agda} を満たす `Q`{.Agda} の成員 `w`{.Agda} を与える。等式 `sglOf→≡`{.Agda} がそれを一元集合と同一視するので、一元集合は `Q`{.Agda} に属する。この消去の目標は `Q`{.Agda} への所属で、これは零化命題なので `rec♯`{.Agda} が使える。
<!--/-->

```agda
prChar-fwd Q U W h₁ h₂ h₃ = pair-char Q ⁅ U ⁆s ⁅ U , W ⁆
  (rec♯ ((⁅ U ⁆s ∈ Q) .fst) ((⁅ U ⁆s ∈ Q) .snd)
    (λ t → subst (_∈ᵗ Q) (sglOf→≡ (t .snd .snd)) (t .snd .fst)) h₁)
```

<!--en-->
The second hypothesis does the same for the pair, with `pairOf→≡`{.Agda}.
<!--zh-->
第二个假设借助 `pairOf→≡`{.Agda} 对无序对作同样的事。
<!--ja-->
第二の仮定は、`pairOf→≡`{.Agda} を用いて非順序対について同じことを行う。
<!--/-->

```agda
  (rec♯ ((⁅ U , W ⁆ ∈ Q) .fst) ((⁅ U , W ⁆ ∈ Q) .snd)
    (λ t → subst (_∈ᵗ Q) (pairOf→≡ (t .snd .snd)) (t .snd .fst)) h₂)
```

<!--en-->
For the third fact, `map♯`{.Agda} and `sumMap`{.Agda} convert the alternatives `SglOf`{.Agda} and `PairOf`{.Agda} of each member into the equations required by `pair-char`{.Agda}.
<!--zh-->
对第三件事实，`map♯`{.Agda} 与 `sumMap`{.Agda} 把每个成员的选项 `SglOf`{.Agda} 与 `PairOf`{.Agda} 转换为 `pair-char`{.Agda} 所需要的等式。
<!--ja-->
第三の事実については、`map♯`{.Agda} と `sumMap`{.Agda} が、各成員の選択肢 `SglOf`{.Agda} と `PairOf`{.Agda} を `pair-char`{.Agda} が必要とする等式に変換する。
<!--/-->

```agda
  (λ y hy → map♯ (sumMap sglOf→≡ pairOf→≡) (h₃ y hy))
```

<!--en-->
In the backward direction, an equation `Q ≡ pr U W`{.Agda} yields the same three facts, bundled as a triple.

**Lemma** (`prChar-bwd`{.Agda}) If `Q`{.Agda} equals `pr U W`{.Agda}, then some member of `Q`{.Agda} satisfies `SglOf U`{.Agda}, some member satisfies `PairOf U W`{.Agda}, and every member satisfies one of the two.
<!--zh-->
反向时，等式 `Q ≡ pr U W`{.Agda} 给出同样的三件事实，打包成一个三元组。

**引理** (`prChar-bwd`{.Agda}) 若 `Q`{.Agda} 等于 `pr U W`{.Agda}，则 `Q`{.Agda} 的某个成员满足 `SglOf U`{.Agda}，某个成员满足 `PairOf U W`{.Agda}，且每个成员满足二者之一。
<!--ja-->
逆方向では、等式 `Q ≡ pr U W`{.Agda} が同じ三つの事実を与え、三つ組にまとめられる。

**補題** (`prChar-bwd`{.Agda}) `Q`{.Agda} が `pr U W`{.Agda} に等しいなら、`Q`{.Agda} のある成員が `SglOf U`{.Agda} を満たし、ある成員が `PairOf U W`{.Agda} を満たし、すべての成員がその二つのどちらかを満たす。
<!--/-->

```agda
prChar-bwd : (Q U W : V♯) → Q ≡ pr U W
  → (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ])
  × ((∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ])
  × ((y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ]))
```

<!--en-->
**Proof** The equation `e`{.Agda} moves membership in `pr U W`{.Agda} to membership in `Q`{.Agda}; call this move `inQ`{.Agda}.
<!--zh-->
**证明** 等式 `e`{.Agda} 把属于 `pr U W`{.Agda} 搬运成属于 `Q`{.Agda}，我们把这一步称作 `inQ`{.Agda}。
<!--ja-->
**証明** 等式 `e`{.Agda} は `pr U W`{.Agda} への所属を `Q`{.Agda} への所属に運ぶ。この移動を `inQ`{.Agda} と呼ぶ。
<!--/-->

```agda
prChar-bwd Q U W e = h₁ , h₂ , h₃
  where
  inQ : {z : V♯} → z ∈ᵗ pr U W → z ∈ᵗ Q
  inQ {z} h = subst (z ∈ᵗ_) (sym e) h
```

<!--en-->
The singleton `⁅ U ⁆s`{.Agda} is the first member of `pr U W`{.Agda}, so it belongs to `Q`{.Agda}, and it satisfies `SglOf U`{.Agda} by `sglOf⁅⁆`{.Agda}.
<!--zh-->
单元素集 `⁅ U ⁆s`{.Agda} 是 `pr U W`{.Agda} 的第一个成员，所以它属于 `Q`{.Agda}，并且由 `sglOf⁅⁆`{.Agda} 满足 `SglOf U`{.Agda}。
<!--ja-->
一元集合 `⁅ U ⁆s`{.Agda} は `pr U W`{.Agda} の第一の成員なので `Q`{.Agda} に属し、`sglOf⁅⁆`{.Agda} により `SglOf U`{.Agda} を満たす。
<!--/-->

```agda
  h₁ : ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × SglOf U w) ∥♯[ ℓ ]
  h₁ = ∣ ⁅ U ⁆s , (inQ (∈pair-introL refl) , sglOf⁅⁆ U) ∣♯
```

<!--en-->
Likewise, the pair `⁅ U , W ⁆`{.Agda} is the second member of `pr U W`{.Agda}, and it satisfies `PairOf U W`{.Agda} by `pairOf⁅⁆`{.Agda}.
<!--zh-->
同样，无序对 `⁅ U , W ⁆`{.Agda} 是 `pr U W`{.Agda} 的第二个成员，并且由 `pairOf⁅⁆`{.Agda} 满足 `PairOf U W`{.Agda}。
<!--ja-->
同様に、非順序対 `⁅ U , W ⁆`{.Agda} は `pr U W`{.Agda} の第二の成員であり、`pairOf⁅⁆`{.Agda} により `PairOf U W`{.Agda} を満たす。
<!--/-->

```agda
  h₂ : ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × PairOf U W w) ∥♯[ ℓ ]
  h₂ = ∣ ⁅ U , W ⁆ , (inQ (∈pair-introR refl) , pairOf⁅⁆ U W) ∣♯
```

<!--en-->
Finally, a member `y`{.Agda} of `Q`{.Agda} is a member of `pr U W`{.Agda}, so `∈pair-elim`{.Agda} says that it equals the singleton or the pair. The transport lemmas `sglOf-subst`{.Agda} and `pairOf-subst`{.Agda} turn each alternative into the required condition.
<!--zh-->
最后，`Q`{.Agda} 的成员 `y`{.Agda} 是 `pr U W`{.Agda} 的成员，所以 `∈pair-elim`{.Agda} 说它等于单元素集或无序对。搬运引理 `sglOf-subst`{.Agda} 与 `pairOf-subst`{.Agda} 把每个选项变成所需的条件。
<!--ja-->
最後に、`Q`{.Agda} の成員 `y`{.Agda} は `pr U W`{.Agda} の成員なので、`∈pair-elim`{.Agda} により一元集合か非順序対に等しい。運搬の補題 `sglOf-subst`{.Agda} と `pairOf-subst`{.Agda} が各選択肢を求める条件に変える。
<!--/-->

```agda
  h₃ : (y : V♯) → y ∈ᵗ Q → ∥ SglOf U y ⊎ PairOf U W y ∥♯[ ℓ ]
  h₃ y y∈Q = map♯ (⊎-rec (λ q → inl (sglOf-subst q)) (λ q → inr (pairOf-subst q)))
    (∈pair-elim (subst (y ∈ᵗ_) e y∈Q))
```

<!--en-->
## The reading formulas

The three characterizations are now written as formulas. Positions are de Bruijn indices into the environment. Inside a bounded quantifier the bound variable takes index zero, and every outer position shifts by `suc`{.Agda}.

**Construction** (`sglAt`{.Agda}) The formula `sglAt k i`{.Agda} says that the set at position `i`{.Agda} belongs to the set at position `k`{.Agda}, and every member of the latter equals it. This is the condition `SglOf`{.Agda} with the singleton's generator at `i`{.Agda}.
<!--zh-->
## 读取公式

现在把这三个刻画写成公式。位置是环境中的 de Bruijn 索引。在有界量词之内，约束变元取索引零，所有外层位置都要加 `suc`{.Agda}。

**构造** (`sglAt`{.Agda}) 公式 `sglAt k i`{.Agda} 说：位置 `i`{.Agda} 处的集合属于位置 `k`{.Agda} 处的集合，并且后者的每个成员都等于它。这就是条件 `SglOf`{.Agda}，其中单元素集的生成元在位置 `i`{.Agda}。
<!--ja-->
## 読解式

三つの特徴づけを論理式として書く。位置は環境への de Bruijn 添字である。有界量化子の内側では、束縛変数が添字零をとり、外側の位置はすべて `suc`{.Agda} だけずれる。

**構成** (`sglAt`{.Agda}) 論理式 `sglAt k i`{.Agda} は、位置 `i`{.Agda} の集合が位置 `k`{.Agda} の集合に属し、位置 `k`{.Agda} の集合のすべての成員がそれに等しいことを述べる。これは条件 `SglOf`{.Agda} であり、一元集合の生成元が位置 `i`{.Agda} にある。
<!--/-->

```agda
sglAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
sglAt k i = (var i ∈̇ var k) ∧̇ (∀̇∈ (var k) (var zero ≐ var (suc i)))
```

<!--en-->
**Construction** (`pairAt`{.Agda}) The formula `pairAt k i j`{.Agda} says that the sets at positions `i`{.Agda} and `j`{.Agda} belong to the set at `k`{.Agda}, and every member of the latter equals one of them. This is the condition `PairOf`{.Agda}. The disjunction is the formula connective `∨̇`{.Agda}; its semantics is the sheaf disjunction, which matches the sheaf existential in `PairOf`{.Agda}.
<!--zh-->
**构造** (`pairAt`{.Agda}) 公式 `pairAt k i j`{.Agda} 说：位置 `i`{.Agda} 与 `j`{.Agda} 处的集合属于位置 `k`{.Agda} 处的集合，并且后者的每个成员都等于二者之一。这就是条件 `PairOf`{.Agda}。其中的析取是公式联结词 `∨̇`{.Agda}，它的语义是层化析取，与 `PairOf`{.Agda} 中的层化存在量化相匹配。
<!--ja-->
**構成** (`pairAt`{.Agda}) 論理式 `pairAt k i j`{.Agda} は、位置 `i`{.Agda} と `j`{.Agda} の集合が位置 `k`{.Agda} の集合に属し、位置 `k`{.Agda} の集合のすべての成員がそのどちらかに等しいことを述べる。これは条件 `PairOf`{.Agda} である。選言は論理式の結合子 `∨̇`{.Agda} であり、その意味論は層化された選言で、`PairOf`{.Agda} の層化存在量化に対応する。
<!--/-->

```agda
pairAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
pairAt k i j = (var i ∈̇ var k) ∧̇ ((var j ∈̇ var k)
            ∧̇ (∀̇∈ (var k) ((var zero ≐ var (suc i)) ∨̇ (var zero ≐ var (suc j)))))
```

<!--en-->
**Construction** (`prAt`{.Agda}) The formula `prAt q u v`{.Agda} says that the set at `q`{.Agda} has a member satisfying `sglAt`{.Agda} for `u`{.Agda}, a member satisfying `pairAt`{.Agda} for `u`{.Agda} and `v`{.Agda}, and no member of any other kind. The first two clauses are bounded existential quantifiers and the third is a bounded universal one. In each, the variable of the quantifier is the set tested, at index zero, and `u`{.Agda} and `v`{.Agda} shift to `suc u`{.Agda} and `suc v`{.Agda}.
<!--zh-->
**构造** (`prAt`{.Agda}) 公式 `prAt q u v`{.Agda} 说：位置 `q`{.Agda} 处的集合有一个成员对 `u`{.Agda} 满足 `sglAt`{.Agda}，有一个成员对 `u`{.Agda} 与 `v`{.Agda} 满足 `pairAt`{.Agda}，并且没有其他种类的成员。前两个子句是有界存在量词，第三个是有界全称量词。在每个量词中，量词的变元是被检验的集合，取索引零，而 `u`{.Agda} 与 `v`{.Agda} 移位为 `suc u`{.Agda} 与 `suc v`{.Agda}。
<!--ja-->
**構成** (`prAt`{.Agda}) 論理式 `prAt q u v`{.Agda} は、位置 `q`{.Agda} の集合が、`u`{.Agda} について `sglAt`{.Agda} を満たす成員と、`u`{.Agda}、`v`{.Agda} について `pairAt`{.Agda} を満たす成員をもち、ほかの種類の成員をもたないことを述べる。最初の二つの節は有界存在量化子であり、三つ目は有界全称量化子である。各量化子では、量化子の変数が検査される集合で添字零をとり、`u`{.Agda} と `v`{.Agda} は `suc u`{.Agda} と `suc v`{.Agda} にずれる。
<!--/-->

```agda
prAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
prAt q u v = (∃̇∈ (var q) (sglAt zero (suc u)))
          ∧̇ ((∃̇∈ (var q) (pairAt zero (suc u) (suc v)))
          ∧̇ (∀̇∈ (var q) (sglAt zero (suc u) ∨̇ pairAt zero (suc u) (suc v))))
```

<!--en-->
Every clause is an atom, a connective or a bounded quantifier, so the syntactic check `checkΔ₀`{.Agda} accepts the formula with the trivial proof `tt`{.Agda}.

**Lemma** (`Δ₀-prAt`{.Agda}) The formula `prAt q u v`{.Agda} is Δ₀.
<!--zh-->
每个子句都是原子公式、联结词或有界量词，所以语法检查 `checkΔ₀`{.Agda} 以平凡证明 `tt`{.Agda} 接受这个公式。

**引理** (`Δ₀-prAt`{.Agda}) 公式 `prAt q u v`{.Agda} 是 Δ₀ 的。
<!--ja-->
どの節も原子論理式、結合子、有界量化子のいずれかなので、構文検査 `checkΔ₀`{.Agda} は自明な証明 `tt`{.Agda} でこの論理式を受理する。

**補題** (`Δ₀-prAt`{.Agda}) 論理式 `prAt q u v`{.Agda} は Δ₀ である。
<!--/-->

```agda
Δ₀-prAt : ∀ {n} (q u v : Fin n) → Δ₀ (prAt q u v)
Δ₀-prAt q u v = checkΔ₀ (prAt q u v) tt
```

<!--en-->
## Adequacy

The theorem identifies satisfaction of `prAt q u v`{.Agda} with the proposition that the set at `q`{.Agda} equals the Kuratowski pair of the sets at `u`{.Agda} and `v`{.Agda}. The right side is the equation as an element of [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} at level `ℓ`{.Agda}: the path type `Path♯`{.Agda}, with its nullness `nullPath`{.Agda}.

**Theorem** (`prAt-adequate`{.Agda}) For every environment `γ`{.Agda}, the satisfaction of `prAt q u v`{.Agda} equals the proposition that `⟦ var q ⟧ γ`{.Agda} is `pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ)`{.Agda}.
<!--zh-->
## 充分性

这个定理把 `prAt q u v`{.Agda} 的满足关系等同于这样一个命题：位置 `q`{.Agda} 处的集合等于位置 `u`{.Agda} 与 `v`{.Agda} 处集合的 Kuratowski 有序对。右边是作为等级 `ℓ`{.Agda} 上 [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} 的元素的这个等式：路径类型 `Path♯`{.Agda}，连同它的零化性 `nullPath`{.Agda}。

**定理** (`prAt-adequate`{.Agda}) 对每个环境 `γ`{.Agda}，`prAt q u v`{.Agda} 的满足关系等于命题「`⟦ var q ⟧ γ`{.Agda} 是 `pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ)`{.Agda}」。
<!--ja-->
## 妥当性

この定理は、`prAt q u v`{.Agda} の充足関係を、位置 `q`{.Agda} の集合が位置 `u`{.Agda} と `v`{.Agda} の集合の Kuratowski 順序対に等しいという命題と同一視する。右辺はこの等式をレベル `ℓ`{.Agda} の [Ω♯⁺](Base.DoubleNegationSheaf.html#Ω♯⁺){.Agda} の要素としたもので、パス型 `Path♯`{.Agda} とその零化性 `nullPath`{.Agda} からなる。

**定理** (`prAt-adequate`{.Agda}) 任意の環境 `γ`{.Agda} について、`prAt q u v`{.Agda} の充足関係は、`⟦ var q ⟧ γ`{.Agda} が `pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ)`{.Agda} であるという命題に等しい。
<!--/-->

```agda
prAt-adequate : ∀ {n} (q u v : Fin n) (γ : Vec V♯ n)
              → (γ ⊨ prAt q u v)
              ≡ (Path♯ (⟦ var q ⟧ γ) (pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ))
                , nullPath (⟦ var q ⟧ γ) (pr (⟦ var u ⟧ γ) (⟦ var v ⟧ γ)))
```

<!--en-->
**Proof** Both sides are null propositions, so by `Ω♯⁺≡`{.Agda} it suffices to give an implication each way. Unfolding the semantics, satisfaction of `prAt q u v`{.Agda} is a triple of exactly the three facts of the characterization, with the entries at `q`{.Agda}, `u`{.Agda} and `v`{.Agda} read by `⟦ var q ⟧ γ`{.Agda} and so on. The triple is therefore the argument of `prChar-fwd`{.Agda}, which gives the equation. Conversely, an equation is sent by `prChar-bwd`{.Agda} to the triple.
<!--zh-->
**证明** 两边都是零化命题，所以由 `Ω♯⁺≡`{.Agda}，只需给出两个方向的蕴含。展开语义，`prAt q u v`{.Agda} 的满足关系恰是刻画中三件事实组成的三元组，位置 `q`{.Agda}、`u`{.Agda}、`v`{.Agda} 处的取值分别由 `⟦ var q ⟧ γ`{.Agda} 等读出。所以这个三元组就是 `prChar-fwd`{.Agda} 的参数，它给出等式。反过来，等式经 `prChar-bwd`{.Agda} 被送到这个三元组。
<!--ja-->
**証明** 両辺は零化命題なので、`Ω♯⁺≡`{.Agda} により、各方向の含意を与えれば足りる。意味論を展開すると、`prAt q u v`{.Agda} の充足関係は、特徴づけの三つの事実からなる三つ組であり、位置 `q`{.Agda}、`u`{.Agda}、`v`{.Agda} の値はそれぞれ `⟦ var q ⟧ γ`{.Agda} などで読まれる。したがってこの三つ組は `prChar-fwd`{.Agda} の引数であり、等式を与える。逆に、等式は `prChar-bwd`{.Agda} によってこの三つ組に送られる。
<!--/-->

```agda
prAt-adequate q u v γ = Ω♯⁺≡
  (λ h → prChar-fwd (⟦ var q ⟧ γ) (⟦ var u ⟧ γ) (⟦ var v ⟧ γ) (h .fst) (h .snd .fst) (h .snd .snd))
  (λ e → prChar-bwd (⟦ var q ⟧ γ) (⟦ var u ⟧ γ) (⟦ var v ⟧ γ) e)
```
