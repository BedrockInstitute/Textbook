```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Rank descent through coded pairs
<!--zh-->
# 沿编码对作秩下降
<!--ja-->
# 符号化された対に沿う階数降下
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter proves that the rank of each component of a coded pair, and of each part of a tagged pair of parts, is strictly below the rank of the code, by composing membership steps through the unordered pair of the Kuratowski construction (`payload≺`{.Agda}, `leftPart`{.Agda}, `rightPart`{.Agda}). Membership alone does not descend through a pair, so this rank comparison is the measure that justifies recursion over codes. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章证明，码化有序对的每个分量，以及带标签的双部分之对的每个部分，其秩都严格小于该码的秩；证明的办法是沿 Kuratowski 构造中的无序对把若干步成员关系复合起来 (`payload≺`{.Agda}、`leftPart`{.Agda}、`rightPart`{.Agda})。仅凭成员关系无法穿过一个对作下降，故这一秩的比较就是为沿编码递归提供依据的度量。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は、符号化された順序対の各成分と、タグ付きの二部分の対の各部分について、その階数が符号の階数より真に小さいことを証明する。証明は、Kuratowski 対の構成に現れる非順序対を通して所属の各段階を合成して行う (`payload≺`{.Agda}、`leftPart`{.Agda}、`rightPart`{.Agda})。所属だけでは対を通って降下できないので、この階数の比較が符号上の再帰を正当化する尺度になる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Coding.Descent {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( ⁅_,_⁆; pair←; ⁅_⁆s )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import V.Rank {ℓ} Ω♯r using ( rank; rank-mono; rank-ord )
```

<!--en-->
## Rank instead of membership

A recursion over codes processes, at each step, an immediate component of the code it is given, so it needs a measure that decreases strictly from the code to that component. Membership does not supply one. The Kuratowski pair is `pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}: the component `b`{.Agda} belongs to the unordered pair `⁅ a , b ⁆`{.Agda}, and that pair belongs to `pr a b`{.Agda}, but the intermediate set `⁅ a , b ⁆`{.Agda} is not itself a code. An induction on membership therefore cannot carry a hypothesis about codes across it.

Rank can. It increases strictly along membership, and its values are ordinals, whose membership is transitive, so a chain of membership steps collapses into a single comparison of ranks. The statements below take place in the cumulative hierarchy. Opening its structure `𝒮̃ᵥ`{.Agda} makes the carrier `S`{.Agda}, which is `V♯`{.Agda} itself, available, and `x ∈ᵗ y`{.Agda} is the underlying type of the membership truth value.
<!--zh-->
## 用秩代替成员关系

对码的递归在每一步处理所给码的一个直接分量，因此需要一个从码到该分量严格下降的度量。成员关系提供不了这样的度量。Kuratowski 有序对是 `pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}：分量 `b`{.Agda} 属于无序对 `⁅ a , b ⁆`{.Agda}，而这个无序对属于 `pr a b`{.Agda}，但中间的集合 `⁅ a , b ⁆`{.Agda} 本身并不是码。所以对成员关系的归纳无法把关于码的假设带过这一步。

秩可以。秩沿成员关系严格递增，它的取值是序数，而序数的成员关系是传递的，于是一串成员关系步骤可以合并为一次秩的比较。下面的陈述发生在累积层级中。打开它的结构 `𝒮̃ᵥ`{.Agda}，就得到载体 `S`{.Agda} (即 `V♯`{.Agda} 本身)，而 `x ∈ᵗ y`{.Agda} 是成员关系真值的底层类型。
<!--ja-->
## 帰属関係に代えて階数を用いる

符号上の再帰は、各ステップで与えられた符号の直接の成分を処理するので、符号からその成分へ真に減少する尺度を必要とする。帰属関係はそれを与えない。Kuratowski 対は `pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda} であり、成分 `b`{.Agda} は非順序対 `⁅ a , b ⁆`{.Agda} に属し、この非順序対が `pr a b`{.Agda} に属するが、中間の集合 `⁅ a , b ⁆`{.Agda} 自身は符号ではない。したがって帰属関係についての帰納法は、符号に関する仮定をこの段を越えて運べない。

階数ならそれができる。階数は帰属関係に沿って真に増大し、その値は順序数であって、順序数の帰属関係は推移的である。そのため、帰属関係の段の連鎖は階数の一回の比較にまとめられる。以下の主張は累積階層で述べる。その構造 `𝒮̃ᵥ`{.Agda} を開くと台 `S`{.Agda} (すなわち `V♯`{.Agda} 自身) が使えるようになり、`x ∈ᵗ y`{.Agda} は帰属関係の真理値の基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## Two membership steps

The descent rests on two facts about arbitrary sets. The first is the membership edge into an unordered pair. Membership in `⁅ u , v ⁆`{.Agda} is classified only up to the sheaf existential, since membership does not say which side holds. A descent proof, however, knows which component it follows, and for an explicit choice no existential is needed.

**Lemma** (`pair∈`{.Agda}) If `w`{.Agda} is explicitly equal to `u`{.Agda} or to `v`{.Agda}, then `w`{.Agda} belongs to `⁅ u , v ⁆`{.Agda}. The proof seals the chosen alternative with `∣_∣♯`{.Agda} and applies `pair←`{.Agda}.
<!--zh-->
## 两个成员关系步骤

下降依赖关于任意集合的两件事实。第一件是进入无序对的成员关系边。`⁅ u , v ⁆`{.Agda} 的成员只在层化存在量化的意义下被分类，因为成员关系并不说明哪一边成立。但下降的证明知道自己沿着哪个分量走，对明确的选择就不再需要存在量化。

**引理** (`pair∈`{.Agda}) 若 `w`{.Agda} 明确地等于 `u`{.Agda} 或等于 `v`{.Agda}，则 `w`{.Agda} 属于 `⁅ u , v ⁆`{.Agda}。证明用 `∣_∣♯`{.Agda} 封装所选的选项，再应用 `pair←`{.Agda}。
<!--ja-->
## 帰属関係の二つの段

下降は任意の集合についての二つの事実に基づく。第一は、非順序対への帰属関係の辺である。`⁅ u , v ⁆`{.Agda} の成員は、どちら側が成り立つかを帰属関係が述べないので、層化存在量化の意味でしか分類されない。しかし下降の証明は自分がどの成分をたどっているかを知っており、明示的な選択には存在量化は要らない。

**補題** (`pair∈`{.Agda}) `w`{.Agda} が明示的に `u`{.Agda} または `v`{.Agda} に等しいなら、`w`{.Agda} は `⁅ u , v ⁆`{.Agda} に属する。証明では、選ばれた選択肢を `∣_∣♯`{.Agda} で封じ、`pair←`{.Agda} を適用する。
<!--/-->

```agda
pair∈ : (u v w : S) → (w ≡ u) ⊎ (w ≡ v) → w ∈ᵗ ⁅ u , v ⁆
pair∈ u v w h = pair← ∣ h ∣♯
```

<!--en-->
The second fact turns one membership edge and a rank descent into a rank descent. The measure is the rank, so the comparison is made between ranks rather than between the sets themselves.

**Lemma** (`trans≺`{.Agda}) If `x`{.Agda} belongs to `y`{.Agda} and the rank of `y`{.Agda} belongs to the rank of `z`{.Agda}, then the rank of `x`{.Agda} belongs to the rank of `z`{.Agda}.
<!--zh-->
第二件事实把一条成员关系边和一次秩的下降合成为一次秩的下降。度量是秩，所以比较发生在秩之间，而不是集合本身之间。

**引理** (`trans≺`{.Agda}) 若 `x`{.Agda} 属于 `y`{.Agda}，且 `y`{.Agda} 的秩属于 `z`{.Agda} 的秩，则 `x`{.Agda} 的秩属于 `z`{.Agda} 的秩。
<!--ja-->
第二の事実は、帰属関係の一つの辺と階数の一回の下降を、階数の一回の下降に合成する。尺度は階数なので、比較は集合そのものの間ではなく階数の間で行う。

**補題** (`trans≺`{.Agda}) `x`{.Agda} が `y`{.Agda} に属し、`y`{.Agda} の階数が `z`{.Agda} の階数に属するなら、`x`{.Agda} の階数は `z`{.Agda} の階数に属する。
<!--/-->

```agda
trans≺ : (x y z : S) → x ∈ᵗ y → rank y ∈ᵗ rank z → rank x ∈ᵗ rank z
```

<!--en-->
**Proof** By `rank-mono`{.Agda}, the membership `x∈y`{.Agda} gives `rank x ∈ᵗ rank y`{.Agda}. The rank of `z`{.Agda} is an ordinal by `rank-ord`{.Agda}, and the first component `rank-ord z .fst`{.Agda} says that the set `rank z`{.Agda} is transitive. Applying it to `rank x ∈ᵗ rank y`{.Agda} and `rank y ∈ᵗ rank z`{.Agda} yields `rank x ∈ᵗ rank z`{.Agda}. Transitivity of membership is available here because `rank z`{.Agda} is a transitive set, which an arbitrary set need not be.
<!--zh-->
**证明** 由 `rank-mono`{.Agda}，成员关系 `x∈y`{.Agda} 给出 `rank x ∈ᵗ rank y`{.Agda}。`z`{.Agda} 的秩由 `rank-ord`{.Agda} 是序数，其第一个分量 `rank-ord z .fst`{.Agda} 说集合 `rank z`{.Agda} 是传递的。把它作用于 `rank x ∈ᵗ rank y`{.Agda} 与 `rank y ∈ᵗ rank z`{.Agda}，得到 `rank x ∈ᵗ rank z`{.Agda}。这里能用成员关系的传递性，是因为 `rank z`{.Agda} 是传递集，而任意集合不一定是传递集。
<!--ja-->
**証明** `rank-mono`{.Agda} により、帰属関係 `x∈y`{.Agda} は `rank x ∈ᵗ rank y`{.Agda} を与える。`z`{.Agda} の階数は `rank-ord`{.Agda} により順序数であり、その第一成分 `rank-ord z .fst`{.Agda} は集合 `rank z`{.Agda} が推移的であることを述べる。これを `rank x ∈ᵗ rank y`{.Agda} と `rank y ∈ᵗ rank z`{.Agda} に適用すると `rank x ∈ᵗ rank z`{.Agda} が得られる。ここで帰属関係の推移性が使えるのは `rank z`{.Agda} が推移的集合だからであり、任意の集合は推移的とは限らない。
<!--/-->

```agda
trans≺ x y z x∈y ry∈rz = rank-ord z .fst (rank-mono x y x∈y) ry∈rz
```

<!--en-->
## Descent into a coded pair

With these two steps, the descent for a coded pair follows from the shape of the Kuratowski pair. A component `x`{.Agda} of `pr a b`{.Agda} reaches the code through two membership edges: `x`{.Agda} belongs to `⁅ a , b ⁆`{.Agda}, and `⁅ a , b ⁆`{.Agda} belongs to `pr a b`{.Agda}, as the right member of the outer unordered pair `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}.

**Lemma** (`pair-component≺`{.Agda}) If `x`{.Agda} is explicitly `a`{.Agda} or `b`{.Agda}, then the rank of `x`{.Agda} belongs to the rank of `pr a b`{.Agda}.
<!--zh-->
## 沿编码对下降

有了这两个步骤，编码对的下降就可由 Kuratowski 有序对的形状得出。`pr a b`{.Agda} 的分量 `x`{.Agda} 经过两条成员关系边到达这个码：`x`{.Agda} 属于 `⁅ a , b ⁆`{.Agda}，而 `⁅ a , b ⁆`{.Agda} 作为外层无序对 `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda} 的右成员，属于 `pr a b`{.Agda}。

**引理** (`pair-component≺`{.Agda}) 若 `x`{.Agda} 明确地是 `a`{.Agda} 或 `b`{.Agda}，则 `x`{.Agda} 的秩属于 `pr a b`{.Agda} 的秩。
<!--ja-->
## 符号化された対に沿う下降

この二つの段があれば、符号化された対の下降は Kuratowski 対の形から従う。`pr a b`{.Agda} の成分 `x`{.Agda} は、二つの帰属関係の辺を通って符号に達する。`x`{.Agda} は `⁅ a , b ⁆`{.Agda} に属し、`⁅ a , b ⁆`{.Agda} は外側の非順序対 `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda} の右の成員として `pr a b`{.Agda} に属する。

**補題** (`pair-component≺`{.Agda}) `x`{.Agda} が明示的に `a`{.Agda} または `b`{.Agda} であるなら、`x`{.Agda} の階数は `pr a b`{.Agda} の階数に属する。
<!--/-->

```agda
pair-component≺ : (a b x : S) → (x ≡ a) ⊎ (x ≡ b) → rank x ∈ᵗ rank (pr a b)
```

<!--en-->
**Proof** The first edge is `pair∈ a b x h`{.Agda}, which uses the given choice `h`{.Agda}. For the second edge the choice is `inr refl`{.Agda}: the pair `⁅ a , b ⁆`{.Agda} is by definition the right member of the outer pair, so `pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)`{.Agda} proves its membership in `pr a b`{.Agda}, and `rank-mono`{.Agda} turns that into a rank inequality. Then `trans≺`{.Agda} composes the two edges. The middle set `⁅ a , b ⁆`{.Agda} appears only inside this proof; the statement mentions just the code and the chosen component.
<!--zh-->
**证明** 第一条边是 `pair∈ a b x h`{.Agda}，它用到所给的选择 `h`{.Agda}。第二条边的选择是 `inr refl`{.Agda}：按定义，无序对 `⁅ a , b ⁆`{.Agda} 就是外层无序对的右成员，所以 `pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)`{.Agda} 证明它属于 `pr a b`{.Agda}，`rank-mono`{.Agda} 再把这一点变成秩的不等式。然后 `trans≺`{.Agda} 把两条边复合起来。中间的集合 `⁅ a , b ⁆`{.Agda} 只出现在这个证明之中，陈述里只提到码和选定的分量。
<!--ja-->
**証明** 第一の辺は `pair∈ a b x h`{.Agda} であり、与えられた選択 `h`{.Agda} を使う。第二の辺の選択は `inr refl`{.Agda} である。定義により非順序対 `⁅ a , b ⁆`{.Agda} は外側の対の右の成員なので、`pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)`{.Agda} がその `pr a b`{.Agda} への帰属を証明し、`rank-mono`{.Agda} がそれを階数の不等式に変える。続いて `trans≺`{.Agda} が二つの辺を合成する。中間の集合 `⁅ a , b ⁆`{.Agda} はこの証明の中にだけ現れ、主張に現れるのは符号と選ばれた成分だけである。
<!--/-->

```agda
pair-component≺ a b x h = trans≺ x ⁅ a , b ⁆ (pr a b) (pair∈ a b x h)
  (rank-mono ⁅ a , b ⁆ (pr a b) (pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)))
```

<!--en-->
The payload of a tagged pair is its right component, so the descent from a payload to its tagged code is the previous lemma with the choice `inr refl`{.Agda}.

**Lemma** (`payload≺`{.Agda}) For every tag `c`{.Agda}, the rank of `z`{.Agda} belongs to the rank of `pr c z`{.Agda}. The tag is an arbitrary set; it need not be a [numeral]{.term-ref #numeral}.
<!--zh-->
带标签对的载荷是它的右分量，所以从载荷到其带标签码的下降，就是上一条引理取选择 `inr refl`{.Agda}。

**引理** (`payload≺`{.Agda}) 对每个标签 `c`{.Agda}，`z`{.Agda} 的秩属于 `pr c z`{.Agda} 的秩。标签是任意的集合，不必是[数码]{.term-ref #numeral}。
<!--ja-->
タグ付き対のペイロードはその右成分なので、ペイロードからそのタグ付きの符号への下降は、前の補題で選択を `inr refl`{.Agda} としたものである。

**補題** (`payload≺`{.Agda}) 任意のタグ `c`{.Agda} について、`z`{.Agda} の階数は `pr c z`{.Agda} の階数に属する。タグは任意の集合であり、[数項]{.term-ref #numeral}である必要はない。
<!--/-->

```agda
payload≺ : (c z : S) → rank z ∈ᵗ rank (pr c z)
payload≺ c z = pair-component≺ c z z (inr refl)
```

<!--en-->
## Descent into the parts of a tagged pair

A tagged pair of parts has the form `pr c (pr a b)`{.Agda}: a tag `c`{.Agda} followed by a payload that is itself a pair. Both parts of the payload must lie below the whole, and the two sides differ, because `a`{.Agda} is reached through the pair `pr a b`{.Agda}, while `b`{.Agda} is reached through the payload descent twice. The tag is never descended into.

**Lemma** (`leftPart`{.Agda}) The rank of the first part `a`{.Agda} belongs to the rank of `pr c (pr a b)`{.Agda}.
<!--zh-->
## 沿带标签的双部分之对下降

带标签的双部分之对形如 `pr c (pr a b)`{.Agda}：一个标签 `c`{.Agda}，后面跟着一个本身也是对的载荷。载荷的两个部分都必须落在整体之下，而两侧并不相同：`a`{.Agda} 要穿过对 `pr a b`{.Agda} 才能到达，`b`{.Agda} 则是两次载荷下降。标签从不被下降进入。

**引理** (`leftPart`{.Agda}) 第一部分 `a`{.Agda} 的秩属于 `pr c (pr a b)`{.Agda} 的秩。
<!--ja-->
## タグ付きの二部分の対に沿う下降

タグ付きの二部分の対は `pr c (pr a b)`{.Agda} の形をもつ。タグ `c`{.Agda} の後に、それ自身が対であるペイロードが続く。ペイロードの二つの部分はどちらも全体の下にあるべきだが、二つの側は同じではない。`a`{.Agda} は対 `pr a b`{.Agda} を通って到達し、`b`{.Agda} はペイロードの下降を二回行って到達する。タグの中へは下降しない。

**補題** (`leftPart`{.Agda}) 第一の部分 `a`{.Agda} の階数は `pr c (pr a b)`{.Agda} の階数に属する。
<!--/-->

```agda
leftPart : (c a b : S) → rank a ∈ᵗ rank (pr c (pr a b))
```

<!--en-->
**Proof** The part `a`{.Agda} is the left component of the payload, so `pair-component≺ a b a (inl refl)`{.Agda} gives `rank a ∈ᵗ rank (pr a b)`{.Agda}. The payload descent `payload≺ c (pr a b)`{.Agda} gives `rank (pr a b) ∈ᵗ rank (pr c (pr a b))`{.Agda}. The two edges compose by the transitivity of the ordinal `rank (pr c (pr a b))`{.Agda}, which is `rank-ord (pr c (pr a b)) .fst`{.Agda}.
<!--zh-->
**证明** 部分 `a`{.Agda} 是载荷的左分量，所以 `pair-component≺ a b a (inl refl)`{.Agda} 给出 `rank a ∈ᵗ rank (pr a b)`{.Agda}。载荷下降 `payload≺ c (pr a b)`{.Agda} 给出 `rank (pr a b) ∈ᵗ rank (pr c (pr a b))`{.Agda}。这两条边由序数 `rank (pr c (pr a b))`{.Agda} 的传递性复合，即 `rank-ord (pr c (pr a b)) .fst`{.Agda}。
<!--ja-->
**証明** 部分 `a`{.Agda} はペイロードの左成分なので、`pair-component≺ a b a (inl refl)`{.Agda} が `rank a ∈ᵗ rank (pr a b)`{.Agda} を与える。ペイロードの下降 `payload≺ c (pr a b)`{.Agda} は `rank (pr a b) ∈ᵗ rank (pr c (pr a b))`{.Agda} を与える。この二つの辺は順序数 `rank (pr c (pr a b))`{.Agda} の推移性、すなわち `rank-ord (pr c (pr a b)) .fst`{.Agda} で合成される。
<!--/-->

```agda
leftPart c a b = rank-ord (pr c (pr a b)) .fst
  (pair-component≺ a b a (inl refl)) (payload≺ c (pr a b))
```

<!--en-->
**Lemma** (`rightPart`{.Agda}) The rank of the second part `b`{.Agda} belongs to the rank of `pr c (pr a b)`{.Agda}.
<!--zh-->
**引理** (`rightPart`{.Agda}) 第二部分 `b`{.Agda} 的秩属于 `pr c (pr a b)`{.Agda} 的秩。
<!--ja-->
**補題** (`rightPart`{.Agda}) 第二の部分 `b`{.Agda} の階数は `pr c (pr a b)`{.Agda} の階数に属する。
<!--/-->

```agda
rightPart : (c a b : S) → rank b ∈ᵗ rank (pr c (pr a b))
```

<!--en-->
**Proof** The part `b`{.Agda} is the right component of the payload `pr a b`{.Agda}, so both edges are payload descents: `payload≺ a b`{.Agda} goes from `b`{.Agda} to `pr a b`{.Agda}, and `payload≺ c (pr a b)`{.Agda} goes from the payload to the whole. They compose in the same way. Thus in both lemmas the conclusion has the same shape: the rank of an immediate part belongs to the rank of the whole.
<!--zh-->
**证明** 部分 `b`{.Agda} 是载荷 `pr a b`{.Agda} 的右分量，所以两条边都是载荷下降：`payload≺ a b`{.Agda} 从 `b`{.Agda} 到 `pr a b`{.Agda}，`payload≺ c (pr a b)`{.Agda} 从载荷到整体。它们以同样的方式复合。因此两条引理的结论形状相同：直接部分的秩属于整体的秩。
<!--ja-->
**証明** 部分 `b`{.Agda} はペイロード `pr a b`{.Agda} の右成分なので、二つの辺はどちらもペイロードの下降である。`payload≺ a b`{.Agda} は `b`{.Agda} から `pr a b`{.Agda} へ、`payload≺ c (pr a b)`{.Agda} はペイロードから全体へ進む。これらは同じ仕方で合成される。したがって二つの補題の結論は同じ形をもつ。直接の部分の階数が全体の階数に属する。
<!--/-->

```agda
rightPart c a b = rank-ord (pr c (pr a b)) .fst (payload≺ a b) (payload≺ c (pr a b))
```

<!--en-->
## Recap

Membership cannot cross the intermediate pair of a Kuratowski pair, so rank replaces it. The lemmas `pair∈`{.Agda} and `trans≺`{.Agda} turn an explicit alternative and a membership edge into rank comparisons. The lemmas `pair-component≺`{.Agda} and `payload≺`{.Agda} descend from a component to its Kuratowski pair, and `leftPart`{.Agda} and `rightPart`{.Agda} descend from either part of a tagged pair of parts to the whole. Thus each immediate part of a code has strictly smaller rank than the code, which is the decrease that a recursion over codes requires.
<!--zh-->
## 小结

成员关系无法穿过 Kuratowski 有序对的中间对，所以用秩来代替它。引理 `pair∈`{.Agda} 与 `trans≺`{.Agda} 把明确的选项和成员关系边变成秩的比较。引理 `pair-component≺`{.Agda} 与 `payload≺`{.Agda} 从分量下降到它的 Kuratowski 有序对，`leftPart`{.Agda} 与 `rightPart`{.Agda} 则从带标签的双部分之对的任一部分下降到整体。因此码的每个直接部分的秩都严格小于该码的秩，这正是对码作递归所要求的下降。
<!--ja-->
## まとめ

帰属関係は Kuratowski 対の中間の対を越えられないので、階数がそれに代わる。補題 `pair∈`{.Agda} と `trans≺`{.Agda} は、明示的な選択肢と帰属関係の辺を階数の比較に変える。補題 `pair-component≺`{.Agda} と `payload≺`{.Agda} は成分からその Kuratowski 対へ下降し、`leftPart`{.Agda} と `rightPart`{.Agda} はタグ付きの二部分の対の各部分から全体へ下降する。したがって符号の直接の部分はどれも符号より真に小さい階数をもち、これが符号上の再帰の要求する減少である。
<!--/-->
