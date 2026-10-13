```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Finite environments as set-coded graphs
<!--zh-->
# 作为集合编码图的有穷环境
<!--ja-->
# 集合で符号化した有限環境
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter represents a finite environment as a set, the graph of pairs of a [numeral]{.term-ref #numeral} index with its value, and proves with `lookup-spec`{.Agda} that lookup in this graph is exact. It then writes bounded formulas `sucAt`{.Agda}, `shiftPairAt`{.Agda} and `consAt`{.Agda} saying that one index is the successor of another, that one entry is the shift of another, and that one graph is an environment extended by a new value, each with an adequacy theorem. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章把有穷环境表示为一个集合，即「[数码]{.term-ref #numeral}下标与取值」之对的图，并用 `lookup-spec`{.Agda} 证明在这张图中的查值是精确的。随后写出有界公式 `sucAt`{.Agda}、`shiftPairAt`{.Agda} 和 `consAt`{.Agda}，分别说出一个下标是另一个的后继、一个条目是另一个移位的结果、一张图是环境添加一个新值后的扩张，每条都附有充分性定理。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は有限環境を集合として、すなわち「[数項]{.term-ref #numeral}の添字とその値」の対のグラフとして表し、`lookup-spec`{.Agda} によってこのグラフでの参照が正確であることを示す。続いて有界な論理式 `sucAt`{.Agda}、`shiftPairAt`{.Agda}、`consAt`{.Agda} を書き下す。これらはそれぞれ、ある添字が別の添字の後者であること、ある項目が別の項目の移動であること、あるグラフが環境に新しい値を加えた拡張であることを述べ、各々に妥当性定理を伴う。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module L.Coding.Environment {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; map♯; bind♯; null∥∥♯; recΩ )
open import FOL.Syntax using ( var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈; ⊥̇ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-∀∈ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; sett; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r
  using ( ⁅_,_⁆; ⁅_⁆s; ∅; ∅-empty; sucV; ∈sucV→; ∈sucV-inl; self∈sucV; #_ )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′ )
open import L.Coding.PairFormulas {ℓ} Ω♯r
  using ( prAt; prAt-adequate; prChar-fwd; prChar-bwd
        ; ∈pair-introL; ∈pair-introR )
```

<!--en-->
## Environments as graphs

A formula with `n`{.Agda} free variables is evaluated in an environment, an assignment of `n`{.Agda} sets to its positions. To reason about environments inside the object language, an environment must itself be a set of the hierarchy. We encode a function `g : Fin n → V♯`{.Agda} by its graph, the set of Kuratowski pairs of a [numeral]{.term-ref #numeral} index with the value at that index. The formula `prAt`{.Agda} of the preceding chapter recognizes such pairs by membership alone, and this chapter builds the formulas that recognize the operations on graphs. The membership of the hierarchy is written `_∈ᵗ_`{.Agda}.
<!--zh-->
## 作为图的环境

带 `n`{.Agda} 个自由变元的公式在环境中求值，环境把 `n`{.Agda} 个集合分配给各个位置。要在对象语言内部谈论环境，环境本身必须是[层级]{.term-ref #hierarchy}中的一个集合。我们用图来编码函数 `g : Fin n → V♯`{.Agda}：图是「[数码]{.term-ref #numeral}下标与该下标处的取值」所成的 Kuratowski 有序对的集合。上一章的公式 `prAt`{.Agda} 仅凭成员关系就能识别这样的对，本章则构造识别图上各种运算的公式。[层级]{.term-ref #hierarchy}的成员关系记作 `_∈ᵗ_`{.Agda}。
<!--ja-->
## グラフとしての環境

`n`{.Agda} 個の自由変数をもつ論理式は、`n`{.Agda} 個の集合を各位置に割り当てる環境で評価される。対象言語の内部で環境について論じるには、環境自体が階層の集合でなければならない。関数 `g : Fin n → V♯`{.Agda} を、そのグラフ、すなわち[数項]{.term-ref #numeral}の添字とその添字での値の Kuratowski 順序対の集合で符号化する。前章の論理式 `prAt`{.Agda} は、所属だけでそのような対を認識する。本章では、グラフ上の演算を認識する論理式を作る。階層の所属関係は `_∈ᵗ_`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Two library items are needed. The map `sumMap`{.Agda} on sums applies a function to each alternative of a disjunction, and `inj-toℕ`{.Agda} says that a position of `Fin n`{.Agda} is determined by its numeric value.
<!--zh-->
需要两个库中的对象。和类型上的映射 `sumMap`{.Agda} 把函数分别施于析取的两个选项，`inj-toℕ`{.Agda} 说明 `Fin n`{.Agda} 的位置由其数值确定。
<!--ja-->
ライブラリから二つの項目を使う。直和上の写像 `sumMap`{.Agda} は選言の各選択肢に関数を適用し、`inj-toℕ`{.Agda} は `Fin n`{.Agda} の位置がその数値で決まることを述べる。
<!--/-->

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
open import Cubical.Data.FinData using ( inj-toℕ )
```

<!--en-->
Satisfaction is the generic semantics over `𝒮ᵥ`{.Agda}, with constants interpreted by the identity, as in the preceding chapter. So `γ ⊨ φ`{.Agda} is the truth value of `φ`{.Agda} in the environment `γ`{.Agda}, and `⟦ var k ⟧ γ`{.Agda} is the entry of `γ`{.Agda} at position `k`{.Agda}.
<!--zh-->
满足关系是 `𝒮ᵥ`{.Agda} 上的泛型语义，常元解释取恒等函数，与上一章相同。于是 `γ ⊨ φ`{.Agda} 是 `φ`{.Agda} 在环境 `γ`{.Agda} 中的真值，`⟦ var k ⟧ γ`{.Agda} 是 `γ`{.Agda} 在位置 `k`{.Agda} 处的分量。
<!--ja-->
充足関係は `𝒮ᵥ`{.Agda} 上の汎用の意味論で、前章と同じく定数解釈は恒等関数である。したがって `γ ⊨ φ`{.Agda} は環境 `γ`{.Agda} での `φ`{.Agda} の真理値であり、`⟦ var k ⟧ γ`{.Agda} は `γ`{.Agda} の位置 `k`{.Agda} の成分である。
<!--/-->

```agda
module Sem = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open Sem.At V♯ id using ( _⊨_; ⟦_⟧ )
```

<!--en-->
**Definition** (`env`{.Agda}) The graph of `g : Fin n → V♯`{.Agda} is the set whose members are the pairs `pr (# (toℕ i)) (g i)`{.Agda}, one for each `i : Fin n`{.Agda}. It is built by `sett`{.Agda} from the index type `Fin n`{.Agda}, lifted to the universe level of the hierarchy.
<!--zh-->
**定义** (`env`{.Agda}) `g : Fin n → V♯`{.Agda} 的图，是以有序对 `pr (# (toℕ i)) (g i)`{.Agda} 为成员的集合，每个 `i : Fin n`{.Agda} 对应一个。它由 `sett`{.Agda} 以下标类型 `Fin n`{.Agda} 构造，下标类型已提升到[层级]{.term-ref #hierarchy}所在的宇宙等级。
<!--ja-->
**定義** (`env`{.Agda}) `g : Fin n → V♯`{.Agda} のグラフは、各 `i : Fin n`{.Agda} に対する対 `pr (# (toℕ i)) (g i)`{.Agda} を成員とする集合である。これは添字の型 `Fin n`{.Agda} から `sett`{.Agda} で作られ、添字の型は階層の宇宙レベルに持ち上げられている。
<!--/-->

```agda
env : ∀ {n} → (Fin n → V♯) → V♯
env {n} g = sett (Lift {ℓ-zero} {ℓ} (Fin n))
                 (λ li → pr (# (toℕ (lower li))) (g (lower li)))
```

<!--en-->
Lookup in the graph is exact. A pair of the index `i`{.Agda} with a value `v`{.Agda} belongs to the graph exactly when `v`{.Agda} is the value `g i`{.Agda}. Since both sides are null propositions, the equation is proved by `hProp♯≡`{.Agda} from two implications.

**Lemma** (`lookup-spec`{.Agda}) For `g`{.Agda}, `i`{.Agda} and `v`{.Agda}, membership of `pr (# (toℕ i)) v`{.Agda} in `env g`{.Agda} equals the proposition that `v`{.Agda} equals `g i`{.Agda}.
<!--zh-->
在图中查值是精确的。下标 `i`{.Agda} 与取值 `v`{.Agda} 的有序对属于图，当且仅当 `v`{.Agda} 就是取值 `g i`{.Agda}。两边都是零化命题，所以等式由 `hProp♯≡`{.Agda} 从两个蕴含得出。

**引理** (`lookup-spec`{.Agda}) 对 `g`{.Agda}、`i`{.Agda} 与 `v`{.Agda}，`pr (# (toℕ i)) v`{.Agda} 属于 `env g`{.Agda}，等于「`v`{.Agda} 等于 `g i`{.Agda}」这个命题。
<!--ja-->
グラフでの参照は正確である。添字 `i`{.Agda} と値 `v`{.Agda} の対がグラフに属するのは、`v`{.Agda} が値 `g i`{.Agda} であるときに限る。両辺は零化命題なので、等式は二つの含意から `hProp♯≡`{.Agda} で証明される。

**補題** (`lookup-spec`{.Agda}) `g`{.Agda}、`i`{.Agda}、`v`{.Agda} に対して、`pr (# (toℕ i)) v`{.Agda} が `env g`{.Agda} に属することは、`v`{.Agda} が `g i`{.Agda} に等しいという命題に等しい。
<!--/-->

```agda
lookup-spec : ∀ {n} (g : Fin n → V♯) (i : Fin n) (v : V♯)
  → (pr (# (toℕ i)) v ∈ env g) ≡ (Path♯ v (g i) , nullPath v (g i))
lookup-spec {n} g i v = hProp♯≡ fwd bwd
  where
```

<!--en-->
**Proof** In the forward direction, a member of the graph is, by the definition of `sett`{.Agda}, a pair `pr (# (toℕ lj)) (g lj)`{.Agda} for some index `lj`{.Agda}. The function `step`{.Agda} takes such an index together with the equation of pairs.
<!--zh-->
**证明** 正向：按 `sett`{.Agda} 的定义，图的成员是某个下标 `lj`{.Agda} 对应的有序对 `pr (# (toℕ lj)) (g lj)`{.Agda}。函数 `step`{.Agda} 接受这样的下标和有序对的等式。
<!--ja-->
**証明** 順方向では、`sett`{.Agda} の定義により、グラフの成員はある添字 `lj`{.Agda} に対する対 `pr (# (toℕ lj)) (g lj)`{.Agda} である。関数 `step`{.Agda} は、そのような添字と対の等式を受け取る。
<!--/-->

```agda
  step : (lj : Lift {ℓ-zero} {ℓ} (Fin n))
       → pr (# (toℕ (lower lj))) (g (lower lj)) ≡ pr (# (toℕ i)) v
       → v ≡ g i
```

<!--en-->
The injectivity `pr-inj`{.Agda} of the pair splits the equation of pairs into an equation of [numerals]{.term-ref #numeral} and an equation of values. The [numerals]{.term-ref #numeral} give equal positions by `#-inj′`{.Agda} and `inj-toℕ`{.Agda}, so the value `g (lower lj)`{.Agda} is `g i`{.Agda}, and it equals `v`{.Agda} by the second equation.
<!--zh-->
有序对的单射性 `pr-inj`{.Agda} 把有序对的等式拆成[数码]{.term-ref #numeral}的等式和取值的等式。[数码]{.term-ref #numeral}的等式经 `#-inj′`{.Agda} 与 `inj-toℕ`{.Agda} 给出位置相等，所以取值 `g (lower lj)`{.Agda} 就是 `g i`{.Agda}，并由第二个等式等于 `v`{.Agda}。
<!--ja-->
対の単射性 `pr-inj`{.Agda} は、対の等式を[数項]{.term-ref #numeral}の等式と値の等式に分ける。[数項]{.term-ref #numeral}の等式から `#-inj′`{.Agda} と `inj-toℕ`{.Agda} により位置が等しいことが分かり、したがって値 `g (lower lj)`{.Agda} は `g i`{.Agda} であり、第二の等式により `v`{.Agda} に等しい。
<!--/-->

```agda
  step lj e = sym (ps .snd) ∙ cong g (inj-toℕ (#-inj′ (ps .fst)))
    where
    ps : (# (toℕ (lower lj)) ≡ # (toℕ i)) × (g (lower lj) ≡ v)
    ps = pr-inj e
```

<!--en-->
The forward direction eliminates the membership into the equation, which is a null proposition, by `recΩ`{.Agda} and `step`{.Agda}. Backward, if `v`{.Agda} equals `g i`{.Agda}, the index `lift i`{.Agda} witnesses membership.
<!--zh-->
正向用 `recΩ`{.Agda} 与 `step`{.Agda} 把成员关系消去到等式，它是零化命题。反向：若 `v`{.Agda} 等于 `g i`{.Agda}，下标 `lift i`{.Agda} 就见证了成员关系。
<!--ja-->
順方向は `recΩ`{.Agda} と `step`{.Agda} により所属を等式へ消去する。等式は零化命題である。逆方向では、`v`{.Agda} が `g i`{.Agda} に等しければ、添字 `lift i`{.Agda} が所属を保証する。
<!--/-->

```agda
  fwd : pr (# (toℕ i)) v ∈ᵗ env g → v ≡ g i
  fwd = recΩ (Path♯ v (g i) , nullPath v (g i)) (λ t → step (t .fst) (t .snd))
  bwd : v ≡ g i → pr (# (toℕ i)) v ∈ᵗ env g
  bwd e = ∣ lift i , cong (pr (# (toℕ i))) (sym e) ∣♯
```

<!--en-->
## The successor of an index

Extending an environment shifts every index by one, so the formulas must relate an index to its successor. The von Neumann successor of `I`{.Agda} is the set `J`{.Agda} that contains `I`{.Agda}, contains every member of `I`{.Agda}, and has no other members than the members of `I`{.Agda} and `I`{.Agda} itself. Each condition is bounded.

**Construction** (`sucAt`{.Agda}) The formula `sucAt i j`{.Agda} says that the set at `i`{.Agda} belongs to the set at `j`{.Agda}, that every member of the former belongs to the latter, and that every member of the latter belongs to the former or equals it. The bound variable of each quantifier takes index zero, so the outer positions `i`{.Agda} and `j`{.Agda} appear shifted by `suc`{.Agda}.
<!--zh-->
## 下标的后继

扩展环境会把每个下标移动一位，所以公式必须把一个下标与它的后继联系起来。`I`{.Agda} 的冯·诺伊曼后继是这样的集合 `J`{.Agda}：它包含 `I`{.Agda}，包含 `I`{.Agda} 的每个成员，并且除了 `I`{.Agda} 的成员与 `I`{.Agda} 本身之外没有别的成员。每个条件都是有界的。

**构造** (`sucAt`{.Agda}) 公式 `sucAt i j`{.Agda} 说：位置 `i`{.Agda} 处的集合属于位置 `j`{.Agda} 处的集合，前者的每个成员都属于后者，后者的每个成员属于前者或等于前者。每个量词的约束变元取索引零，所以外层位置 `i`{.Agda} 与 `j`{.Agda} 出现时要加 `suc`{.Agda}。
<!--ja-->
## 添字の後者

環境を拡張すると各添字が一つずれるので、論理式は添字とその後者を結びつけなければならない。`I`{.Agda} のフォン・ノイマンの後者は、`I`{.Agda} を含み、`I`{.Agda} のすべての成員を含み、`I`{.Agda} の成員と `I`{.Agda} 自身のほかに成員をもたない集合 `J`{.Agda} である。各条件は有界である。

**構成** (`sucAt`{.Agda}) 論理式 `sucAt i j`{.Agda} は、位置 `i`{.Agda} の集合が位置 `j`{.Agda} の集合に属し、`i`{.Agda} の集合のすべての成員が `j`{.Agda} の集合に属し、`j`{.Agda} の集合のすべての成員が `i`{.Agda} の集合に属するか `i`{.Agda} の集合に等しいことを述べる。各量化子の束縛変数は添字零をとるので、外側の位置 `i`{.Agda} と `j`{.Agda} は `suc`{.Agda} だけずれて現れる。
<!--/-->

```agda
sucAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
sucAt i j = (var i ∈̇ var j)
         ∧̇ ((∀̇∈ (var i) (var zero ∈̇ var (suc j)))
         ∧̇ (∀̇∈ (var j) ((var zero ∈̇ var (suc i)) ∨̇ (var zero ≐ var (suc i)))))
```

<!--en-->
The formula is built from atoms, a conjunction, a disjunction and bounded universal quantifiers, so a Δ₀ witness is assembled directly from the constructors `δ-∧`{.Agda}, `δ-∈`{.Agda}, `δ-∀∈`{.Agda}, `δ-∨`{.Agda} and `δ-≐`{.Agda}.

**Lemma** (`Δ₀-sucAt`{.Agda}) The formula `sucAt i j`{.Agda} is Δ₀.
<!--zh-->
这个公式由原子公式、合取、析取和有界全称量词构成，所以 Δ₀ 见证可以直接由构造子 `δ-∧`{.Agda}、`δ-∈`{.Agda}、`δ-∀∈`{.Agda}、`δ-∨`{.Agda} 和 `δ-≐`{.Agda} 组装。

**引理** (`Δ₀-sucAt`{.Agda}) 公式 `sucAt i j`{.Agda} 是 Δ₀ 的。
<!--ja-->
この論理式は原子論理式、連言、選言、有界全称量化子から作られているので、Δ₀ の証拠は構成子 `δ-∧`{.Agda}、`δ-∈`{.Agda}、`δ-∀∈`{.Agda}、`δ-∨`{.Agda}、`δ-≐`{.Agda} から直接組み立てられる。

**補題** (`Δ₀-sucAt`{.Agda}) 論理式 `sucAt i j`{.Agda} は Δ₀ である。
<!--/-->

```agda
Δ₀-sucAt : ∀ {n} (i j : Fin n) → Δ₀ (sucAt i j)
Δ₀-sucAt i j = δ-∧ δ-∈ (δ-∧ (δ-∀∈ δ-∈) (δ-∀∈ (δ-∨ δ-∈ δ-≐)))
```

<!--en-->
The adequacy theorem rests on two characterizations of the successor in the hierarchy. The first reads the three conditions of `sucAt`{.Agda} as a hypothesis and concludes that `J`{.Agda} is the successor of `I`{.Agda}. The last condition is stated under the sheaf existential, because the hierarchy does not decide which side of the disjunction holds.

**Lemma** (`suc-char`{.Agda}) If `I`{.Agda} belongs to `J`{.Agda}, every member of `I`{.Agda} belongs to `J`{.Agda}, and every member of `J`{.Agda} belongs to `I`{.Agda} or equals it, then `J`{.Agda} equals `sucV I`{.Agda}.
<!--zh-->
充分性定理依赖[层级]{.term-ref #hierarchy}中后继的两个刻画。第一个把 `sucAt`{.Agda} 的三个条件当作假设，结论是 `J`{.Agda} 为 `I`{.Agda} 的后继。最后一个条件陈述在层化存在量化之下，因为[层级]{.term-ref #hierarchy}并不判定析取的哪一边成立。

**引理** (`suc-char`{.Agda}) 若 `I`{.Agda} 属于 `J`{.Agda}，`I`{.Agda} 的每个成员属于 `J`{.Agda}，且 `J`{.Agda} 的每个成员属于 `I`{.Agda} 或等于 `I`{.Agda}，则 `J`{.Agda} 等于 `sucV I`{.Agda}。
<!--ja-->
妥当性定理は、階層における後者の二つの特徴づけに基づく。第一のものは、`sucAt`{.Agda} の三つの条件を仮定として読み、`J`{.Agda} が `I`{.Agda} の後者であると結論する。最後の条件は層化存在量化の下で述べられる。階層は選言のどちら側が成り立つかを判定しないからである。

**補題** (`suc-char`{.Agda}) `I`{.Agda} が `J`{.Agda} に属し、`I`{.Agda} のすべての成員が `J`{.Agda} に属し、`J`{.Agda} のすべての成員が `I`{.Agda} に属するか `I`{.Agda} に等しいなら、`J`{.Agda} は `sucV I`{.Agda} に等しい。
<!--/-->

```agda
private
  suc-char : (I J : V♯)
    → I ∈ᵗ J
    → ((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
```

<!--en-->
The first two hypotheses together say that `sucV I`{.Agda}, which consists of `I`{.Agda} and its members, is included in `J`{.Agda}. The third hypothesis is the reverse inclusion, read member by member, and the conclusion is the equation that the two inclusions yield.
<!--zh-->
前两个假设合起来说：由 `I`{.Agda} 及其成员组成的 `sucV I`{.Agda} 包含于 `J`{.Agda}。第三个假设是逐个成员读出的反向包含，结论就是两个包含给出的等式。
<!--ja-->
最初の二つの仮定を合わせると、`I`{.Agda} とその成員からなる `sucV I`{.Agda} が `J`{.Agda} に含まれることになる。第三の仮定は成員ごとに読んだ逆向きの包含であり、結論は二つの包含から得られる等式である。
<!--/-->

```agda
    → ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ])
    → J ≡ sucV I
```

<!--en-->
**Proof** Extensionality asks for two inclusions.
<!--zh-->
**证明** 外延性要求两个包含关系。
<!--ja-->
**証明** 外延性は二つの包含を要求する。
<!--/-->

```agda
  suc-char I J hIJ mono cover = extensionality J (sucV I) sub₁ sub₂
    where
```

<!--en-->
A member `z`{.Agda} of `J`{.Agda} satisfies the third hypothesis. The goal is membership in `sucV I`{.Agda}, a null proposition, so `recΩ`{.Agda} eliminates the disjunction. If `z`{.Agda} belongs to `I`{.Agda}, then `∈sucV-inl`{.Agda} applies. If `z`{.Agda} equals `I`{.Agda}, then `self∈sucV`{.Agda} gives membership after rewriting along the equation.
<!--zh-->
`J`{.Agda} 的成员 `z`{.Agda} 满足第三个假设。目标是属于 `sucV I`{.Agda}，它是零化命题，所以 `recΩ`{.Agda} 可以消去析取。若 `z`{.Agda} 属于 `I`{.Agda}，使用 `∈sucV-inl`{.Agda}。若 `z`{.Agda} 等于 `I`{.Agda}，沿等式改写后由 `self∈sucV`{.Agda} 得出属于。
<!--ja-->
`J`{.Agda} の成員 `z`{.Agda} は第三の仮定を満たす。目標は `sucV I`{.Agda} への所属で、これは零化命題なので、`recΩ`{.Agda} で選言を消去できる。`z`{.Agda} が `I`{.Agda} に属するなら `∈sucV-inl`{.Agda} を使う。`z`{.Agda} が `I`{.Agda} に等しいなら、等式に沿って書き換えたうえで `self∈sucV`{.Agda} が所属を与える。
<!--/-->

```agda
    sub₁ : (z : V♯) → z ∈ᵗ J → z ∈ᵗ sucV I
```

<!--en-->
Here `recΩ`{.Agda} is available because membership in `sucV I`{.Agda} is a null proposition.
<!--zh-->
这里 `recΩ`{.Agda} 可用，因为属于 `sucV I`{.Agda} 是零化命题。
<!--ja-->
ここで `recΩ`{.Agda} が使えるのは、`sucV I`{.Agda} への所属が零化命題だからである。
<!--/-->

```agda
    sub₁ z z∈J = recΩ (z ∈ sucV I)
      (⊎-rec
        (λ h → ∈sucV-inl h)
        (λ e → subst (_∈ᵗ sucV I) (sym e) (self∈sucV I)))
      (cover z z∈J)
```

<!--en-->
Conversely, `∈sucV→`{.Agda} splits a member `z`{.Agda} of `sucV I`{.Agda} into the cases that `z`{.Agda} belongs to `I`{.Agda} or equals `I`{.Agda}. In the first case the second hypothesis `mono`{.Agda} applies, and in the second case `hIJ`{.Agda} gives membership after rewriting.
<!--zh-->
反过来，`∈sucV→`{.Agda} 把 `sucV I`{.Agda} 的成员 `z`{.Agda} 分成属于 `I`{.Agda} 与等于 `I`{.Agda} 两种情形。第一种情形用第二个假设 `mono`{.Agda}，第二种情形沿等式改写后由 `hIJ`{.Agda} 得出属于。
<!--ja-->
逆に、`∈sucV→`{.Agda} は `sucV I`{.Agda} の成員 `z`{.Agda} を、`I`{.Agda} に属する場合と `I`{.Agda} に等しい場合に分ける。第一の場合は第二の仮定 `mono`{.Agda} を使い、第二の場合は書き換えたうえで `hIJ`{.Agda} が所属を与える。
<!--/-->

```agda
    sub₂ : (z : V♯) → z ∈ᵗ sucV I → z ∈ᵗ J
```

<!--en-->
The elimination `recΩ`{.Agda} is again available, because membership in `J`{.Agda} is a null proposition.
<!--zh-->
这里 `recΩ`{.Agda} 同样可用，因为属于 `J`{.Agda} 是零化命题。
<!--ja-->
ここでも `recΩ`{.Agda} が使える。`J`{.Agda} への所属は零化命題だからである。
<!--/-->

```agda
    sub₂ z z∈s = recΩ (z ∈ J)
      (⊎-rec
        (λ h → mono z h)
        (λ e → subst (_∈ᵗ J) (sym e) hIJ))
      (∈sucV→ z∈s)
```

<!--en-->
The second characterization is the converse: the successor satisfies all three conditions.

**Lemma** (`suc-intro`{.Agda}) If `J`{.Agda} equals `sucV I`{.Agda}, then `I`{.Agda} belongs to `J`{.Agda}, every member of `I`{.Agda} belongs to `J`{.Agda}, and every member of `J`{.Agda} belongs to `I`{.Agda} or equals it.
<!--zh-->
第二个刻画是它的逆：后继满足这三个条件。

**引理** (`suc-intro`{.Agda}) 若 `J`{.Agda} 等于 `sucV I`{.Agda}，则 `I`{.Agda} 属于 `J`{.Agda}，`I`{.Agda} 的每个成员属于 `J`{.Agda}，且 `J`{.Agda} 的每个成员属于 `I`{.Agda} 或等于 `I`{.Agda}。
<!--ja-->
第二の特徴づけはその逆で、後者は三つの条件をすべて満たす。

**補題** (`suc-intro`{.Agda}) `J`{.Agda} が `sucV I`{.Agda} に等しいなら、`I`{.Agda} は `J`{.Agda} に属し、`I`{.Agda} のすべての成員は `J`{.Agda} に属し、`J`{.Agda} のすべての成員は `I`{.Agda} に属するか `I`{.Agda} に等しい。
<!--/-->

```agda
  suc-intro : (I J : V♯) → J ≡ sucV I
    → (I ∈ᵗ J)
    × (((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
    × ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ]))
```

<!--en-->
**Proof** After rewriting along the equation `e`{.Agda}, the three components are `self∈sucV`{.Agda}, `∈sucV-inl`{.Agda} and `∈sucV→`{.Agda}.
<!--zh-->
**证明** 沿等式 `e`{.Agda} 改写之后，三个分量分别是 `self∈sucV`{.Agda}、`∈sucV-inl`{.Agda} 和 `∈sucV→`{.Agda}。
<!--ja-->
**証明** 等式 `e`{.Agda} に沿って書き換えると、三つの成分はそれぞれ `self∈sucV`{.Agda}、`∈sucV-inl`{.Agda}、`∈sucV→`{.Agda} である。
<!--/-->

```agda
  suc-intro I J e =
      subst (I ∈ᵗ_) (sym e) (self∈sucV I)
    , (λ z h → subst (z ∈ᵗ_) (sym e) (∈sucV-inl h))
    , (λ z z∈J → ∈sucV→ (subst (z ∈ᵗ_) e z∈J))
```

<!--en-->
The adequacy theorem identifies satisfaction of `sucAt i j`{.Agda} with the proposition that the set at `j`{.Agda} is the successor of the set at `i`{.Agda}.

**Theorem** (`sucAt-adequate`{.Agda}) For every environment `γ`{.Agda}, the satisfaction of `sucAt i j`{.Agda} equals the proposition that `⟦ var j ⟧ γ`{.Agda} equals `sucV (⟦ var i ⟧ γ)`{.Agda}.
<!--zh-->
充分性定理把 `sucAt i j`{.Agda} 的满足关系等同于这样的命题：位置 `j`{.Agda} 处的集合是位置 `i`{.Agda} 处集合的后继。

**定理** (`sucAt-adequate`{.Agda}) 对每个环境 `γ`{.Agda}，`sucAt i j`{.Agda} 的满足关系等于命题「`⟦ var j ⟧ γ`{.Agda} 等于 `sucV (⟦ var i ⟧ γ)`{.Agda}」。
<!--ja-->
妥当性定理は、`sucAt i j`{.Agda} の充足関係を、位置 `j`{.Agda} の集合が位置 `i`{.Agda} の集合の後者であるという命題と同一視する。

**定理** (`sucAt-adequate`{.Agda}) 任意の環境 `γ`{.Agda} について、`sucAt i j`{.Agda} の充足関係は、`⟦ var j ⟧ γ`{.Agda} が `sucV (⟦ var i ⟧ γ)`{.Agda} に等しいという命題に等しい。
<!--/-->

```agda
sucAt-adequate : ∀ {n} (i j : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ sucAt i j)
  ≡ (Path♯ (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ))
    , nullPath (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ)))
```

<!--en-->
**Proof** The two directions are `suc-char`{.Agda} and `suc-intro`{.Agda} at the values of the two positions. The three components of satisfaction are exactly the three hypotheses of `suc-char`{.Agda}.
<!--zh-->
**证明** 两个方向分别是 `suc-char`{.Agda} 与 `suc-intro`{.Agda} 在两个位置的取值处的实例。满足关系的三个分量恰是 `suc-char`{.Agda} 的三个假设。
<!--ja-->
**証明** 二つの方向は、二つの位置の値での `suc-char`{.Agda} と `suc-intro`{.Agda} である。充足関係の三つの成分は、ちょうど `suc-char`{.Agda} の三つの仮定である。
<!--/-->

```agda
sucAt-adequate i j γ = hProp♯≡
  (λ h → suc-char (⟦ var i ⟧ γ) (⟦ var j ⟧ γ) (h .fst) (h .snd .fst) (h .snd .snd))
  (suc-intro (⟦ var i ⟧ γ) (⟦ var j ⟧ γ))
```

<!--en-->
## Shifting an entry

An entry of the graph `env (cons m g)`{.Agda} at a positive index is an entry of `env g`{.Agda} whose [numeral]{.term-ref #numeral} index has been replaced by its successor. So we need a formula that relates two entries: `p`{.Agda} is a pair `pr i v`{.Agda}, and `p'`{.Agda} is the pair `pr (sucV i) v`{.Agda} with the same value and the shifted index.

**Construction** (`shiftPairAt`{.Agda}) The formula `shiftPairAt p' p`{.Agda} says that the entry at `p'`{.Agda} is the shift of the entry at `p`{.Agda}.
<!--zh-->
## 移位一个条目

图 `env (cons m g)`{.Agda} 在正下标处的条目，是 `env g`{.Agda} 的条目，其[数码]{.term-ref #numeral}下标被换成了它的后继。所以我们需要一个联系两个条目的公式：`p`{.Agda} 是有序对 `pr i v`{.Agda}，`p'`{.Agda} 是有序对 `pr (sucV i) v`{.Agda}，取值相同而下标被移位。

**构造** (`shiftPairAt`{.Agda}) 公式 `shiftPairAt p' p`{.Agda} 说：位置 `p'`{.Agda} 处的条目是位置 `p`{.Agda} 处条目的移位。
<!--ja-->
## 項目の移動

グラフ `env (cons m g)`{.Agda} の正の添字での項目は、`env g`{.Agda} の項目で[数項]{.term-ref #numeral}の添字をその後者に置き換えたものである。そこで二つの項目を結びつける論理式が必要になる。`p`{.Agda} は対 `pr i v`{.Agda} であり、`p'`{.Agda} は値が同じで添字が移動した対 `pr (sucV i) v`{.Agda} である。

**構成** (`shiftPairAt`{.Agda}) 論理式 `shiftPairAt p' p`{.Agda} は、位置 `p'`{.Agda} の項目が位置 `p`{.Agda} の項目の移動であることを述べる。
<!--/-->

```agda
shiftPairAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
```

<!--en-->
The formula uses only bounded quantifiers, so every variable must be reached by membership from `p`{.Agda} or `p'`{.Agda}. From `p = pr i v`{.Agda}, the first quantifier reaches its member `c`{.Agda}, which is the pair of `i`{.Agda} and `v`{.Agda}, and the next two reach `i`{.Agda} and `v`{.Agda} inside `c`{.Agda}. From `p'`{.Agda} the next quantifier reaches the member `c'`{.Agda}, the pair of the shifted index with `v`{.Agda}, and the last reaches the shifted index `j`{.Agda} inside it. The body then says three things in the extended environment `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda}: that `p`{.Agda} is `pr i v`{.Agda}, that `p'`{.Agda} is `pr j v`{.Agda}, and that `j`{.Agda} is the successor of `i`{.Agda}. The outer positions `p`{.Agda} and `p'`{.Agda} are shifted by five.
<!--zh-->
这个公式只用有界量词，所以每个变元都必须通过成员关系从 `p`{.Agda} 或 `p'`{.Agda} 到达。由 `p = pr i v`{.Agda}，第一个量词到达它的成员 `c`{.Agda}，即 `i`{.Agda} 与 `v`{.Agda} 的对，接下来两个量词在 `c`{.Agda} 之内到达 `i`{.Agda} 与 `v`{.Agda}。从 `p'`{.Agda} 出发，下一个量词到达成员 `c'`{.Agda}，即移位后的下标与 `v`{.Agda} 的对，最后一个量词在其中到达移位后的下标 `j`{.Agda}。公式主体在扩展环境 `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda} 中说三件事：`p`{.Agda} 是 `pr i v`{.Agda}，`p'`{.Agda} 是 `pr j v`{.Agda}，`j`{.Agda} 是 `i`{.Agda} 的后继。外层位置 `p`{.Agda} 与 `p'`{.Agda} 要移位五次。
<!--ja-->
この論理式は有界量化子だけを使うので、すべての変数は所属によって `p`{.Agda} か `p'`{.Agda} から到達されなければならない。`p = pr i v`{.Agda} から、最初の量化子はその成員 `c`{.Agda}、すなわち `i`{.Agda} と `v`{.Agda} の対に到達し、次の二つが `c`{.Agda} の中で `i`{.Agda} と `v`{.Agda} に到達する。`p'`{.Agda} からは、次の量化子が成員 `c'`{.Agda}、すなわち移動後の添字と `v`{.Agda} の対に到達し、最後の量化子がその中で移動後の添字 `j`{.Agda} に到達する。本体は拡張された環境 `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda} で三つのことを述べる。`p`{.Agda} が `pr i v`{.Agda} であること、`p'`{.Agda} が `pr j v`{.Agda} であること、`j`{.Agda} が `i`{.Agda} の後者であることである。外側の位置 `p`{.Agda} と `p'`{.Agda} は五回ずれる。
<!--/-->

```agda
shiftPairAt p' p =
  ∃̇∈ (var p)
    (∃̇∈ (var zero)
      (∃̇∈ (var (suc zero))
```

<!--en-->
These three quantifiers descend into `p`{.Agda}. The first ranges over the members of the set at `p`{.Agda} and binds `c`{.Agda}. When the second quantifier opens, `c`{.Agda} has index zero, and when the third opens it has index one, so both range over the members of `c`{.Agda} and bind `i`{.Agda} and `v`{.Agda}.

The next two quantifiers start from `p'`{.Agda}. Three binders have been opened since the outer environment, so its position is `suc (suc (suc p'))`{.Agda}. The last quantifier ranges over the members of the newly bound `c'`{.Agda}, again at index zero, and binds `j`{.Agda}.
<!--zh-->
这三个量词深入 `p`{.Agda}。第一个量词遍历位置 `p`{.Agda} 处集合的成员，约束 `c`{.Agda}。第二个量词展开时 `c`{.Agda} 的索引为零，第三个量词展开时它的索引为一，所以二者都遍历 `c`{.Agda} 的成员，分别约束 `i`{.Agda} 与 `v`{.Agda}。

接下来的两个量词从 `p'`{.Agda} 出发。自外层环境以来已经展开了三个约束，所以它的位置是 `suc (suc (suc p'))`{.Agda}。最后一个量词遍历新约束的 `c'`{.Agda} 的成员，它的索引同样是零，约束 `j`{.Agda}。
<!--ja-->
この三つの量化子は `p`{.Agda} の内部へ降りていく。第一の量化子は位置 `p`{.Agda} の集合の成員を動き、`c`{.Agda} を束縛する。第二の量化子が開くとき `c`{.Agda} の添字は零であり、第三の量化子が開くときは一であるから、どちらも `c`{.Agda} の成員を動き、それぞれ `i`{.Agda} と `v`{.Agda} を束縛する。

次の二つの量化子は `p'`{.Agda} から出発する。外側の環境から三つの束縛子が開かれているので、その位置は `suc (suc (suc p'))`{.Agda} である。最後の量化子は新しく束縛された `c'`{.Agda} の成員を動き、その添字はやはり零であり、`j`{.Agda} を束縛する。
<!--/-->

```agda
        (∃̇∈ (var (suc (suc (suc p'))))
          (∃̇∈ (var zero)
```

<!--en-->
In the body the environment is `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda}, so `j`{.Agda}, `c'`{.Agda}, `v`{.Agda}, `i`{.Agda} and `c`{.Agda} have the indices zero to four. The pairs `c`{.Agda} and `c'`{.Agda} do not occur in the body: they serve only to bound the search for `i`{.Agda}, `v`{.Agda} and `j`{.Agda}. The conjuncts compare the set at `p`{.Agda} with the pair at indices three and two, the set at `p'`{.Agda} with the pair at indices zero and two, and the index zero with the successor of index three.
<!--zh-->
在公式主体中，环境是 `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda}，所以 `j`{.Agda}、`c'`{.Agda}、`v`{.Agda}、`i`{.Agda}、`c`{.Agda} 的索引依次为零到四。有序对 `c`{.Agda} 与 `c'`{.Agda} 不出现在主体中：它们只用来为 `i`{.Agda}、`v`{.Agda}、`j`{.Agda} 的搜索划定范围。三个合取项分别把位置 `p`{.Agda} 处的集合与索引三、二处的有序对比较，把位置 `p'`{.Agda} 处的集合与索引零、二处的有序对比较，并把索引零与索引三的后继比较。
<!--ja-->
本体での環境は `j ∷ c' ∷ v ∷ i ∷ c ∷ γ`{.Agda} であるから、`j`{.Agda}、`c'`{.Agda}、`v`{.Agda}、`i`{.Agda}、`c`{.Agda} の添字は順に零から四である。対 `c`{.Agda} と `c'`{.Agda} は本体に現れない。これらは `i`{.Agda}、`v`{.Agda}、`j`{.Agda} の探索範囲を限るためだけに使われる。三つの連言肢は、位置 `p`{.Agda} の集合を添字三と二の対と比べ、位置 `p'`{.Agda} の集合を添字零と二の対と比べ、添字零を添字三の後者と比べる。
<!--/-->

```agda
            ( prAt (suc (suc (suc (suc (suc p)))))
                   (suc (suc (suc zero))) (suc (suc zero))
            ∧̇ ( prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
            ∧̇ sucAt (suc (suc (suc zero))) zero ))))))
```

<!--en-->
The adequacy theorem states that satisfaction is the sheaf existential, over `i`{.Agda} and `v`{.Agda}, of the two equations `p ≡ pr i v`{.Agda} and `p' ≡ pr (sucV i) v`{.Agda}, with `p`{.Agda} and `p'`{.Agda} read as the entries of the environment.

**Theorem** (`shiftPairAt-adequate`{.Agda}) Satisfaction of `shiftPairAt p' p`{.Agda} in `γ`{.Agda} equals the proposition that some `i`{.Agda} and `v`{.Agda} exist, in the sense of the sheaf existential, with `⟦ var p ⟧ γ`{.Agda} equal to `pr i v`{.Agda} and `⟦ var p' ⟧ γ`{.Agda} equal to `pr (sucV i) v`{.Agda}.
<!--zh-->
充分性定理说：满足关系就是对 `i`{.Agda} 与 `v`{.Agda} 的层化存在量化，其中包含两个等式 `p ≡ pr i v`{.Agda} 与 `p' ≡ pr (sucV i) v`{.Agda}，而 `p`{.Agda} 与 `p'`{.Agda} 取为环境的分量。

**定理** (`shiftPairAt-adequate`{.Agda}) `shiftPairAt p' p`{.Agda} 在 `γ`{.Agda} 中的满足关系，等于这样的命题：在层化存在量化的意义下存在 `i`{.Agda} 与 `v`{.Agda}，使 `⟦ var p ⟧ γ`{.Agda} 等于 `pr i v`{.Agda}，且 `⟦ var p' ⟧ γ`{.Agda} 等于 `pr (sucV i) v`{.Agda}。
<!--ja-->
妥当性定理は、充足関係が `i`{.Agda} と `v`{.Agda} についての層化存在量化であり、二つの等式 `p ≡ pr i v`{.Agda} と `p' ≡ pr (sucV i) v`{.Agda} を含むことを述べる。ここで `p`{.Agda} と `p'`{.Agda} は環境の成分として読まれる。

**定理** (`shiftPairAt-adequate`{.Agda}) `γ`{.Agda} での `shiftPairAt p' p`{.Agda} の充足関係は、層化存在量化の意味で `i`{.Agda} と `v`{.Agda} が存在して `⟦ var p ⟧ γ`{.Agda} が `pr i v`{.Agda} に等しく、`⟦ var p' ⟧ γ`{.Agda} が `pr (sucV i) v`{.Agda} に等しいという命題に等しい。
<!--/-->

```agda
shiftPairAt-adequate : ∀ {n} (p' p : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ shiftPairAt p' p)
  ≡ (∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ]
       ((⟦ var p ⟧ γ ≡ pr i v) × (⟦ var p' ⟧ γ ≡ pr (sucV i) v)) ∥♯ₚ[ ℓ ]
    , null∥∥♯ _)
```

<!--en-->
**Proof** Both sides are null propositions, so by `hProp♯≡`{.Agda} we give a forward and a backward implication.
<!--zh-->
**证明** 两边都是零化命题，所以由 `hProp♯≡`{.Agda}，给出正向与反向的蕴含即可。
<!--ja-->
**証明** 両辺は零化命題なので、`hProp♯≡`{.Agda} により、順方向と逆方向の含意を与えればよい。
<!--/-->

```agda
shiftPairAt-adequate p' p γ = hProp♯≡ fwd bwd
  where
```

<!--en-->
We abbreviate the two entries by `P`{.Agda} and `P'`{.Agda}.
<!--zh-->
我们用 `P`{.Agda} 与 `P'`{.Agda} 简记这两个条目。
<!--ja-->
二つの項目を `P`{.Agda} と `P'`{.Agda} と略記する。
<!--/-->

```agda
  P : V♯
  P = ⟦ var p ⟧ γ
  P' : V♯
  P' = ⟦ var p' ⟧ γ
```

<!--en-->
The target of the forward direction is the sheaf existential `Tgt`{.Agda} of the two equations.
<!--zh-->
正向的目标是这两个等式的层化存在量化 `Tgt`{.Agda}。
<!--ja-->
順方向の目標は、二つの等式の層化存在量化 `Tgt`{.Agda} である。
<!--/-->

```agda
  Tgt : Type (ℓ-suc ℓ)
  Tgt = ∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ] ((P ≡ pr i v) × (P' ≡ pr (sucV i) v)) ∥♯[ ℓ ]
```

<!--en-->
Once the five witnesses are unfolded, the three satisfactions must be turned into equations. The function `conclude`{.Agda} receives the witnesses `c`{.Agda}, `i`{.Agda}, `v`{.Agda}, `c'`{.Agda} and `j`{.Agda} of the five quantifiers, and the three satisfactions in the extended environment, one for each conjunct.
<!--zh-->
五个见证展开之后，要把三个满足关系变成等式。函数 `conclude`{.Agda} 接受五个量词的见证 `c`{.Agda}、`i`{.Agda}、`v`{.Agda}、`c'`{.Agda}、`j`{.Agda}，以及扩展环境中的三个满足关系，每个合取项一个。
<!--ja-->
五つの証人を展開したあと、三つの充足関係を等式に変えなければならない。関数 `conclude`{.Agda} は、五つの量化子の証人 `c`{.Agda}、`i`{.Agda}、`v`{.Agda}、`c'`{.Agda}、`j`{.Agda} と、各連言肢に対応する拡張環境での三つの充足関係を受け取る。
<!--/-->

```agda
  conclude : (c i v c' j : V♯)
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p))))) (suc (suc (suc zero))) (suc (suc zero)) ⟩♯
```

<!--en-->
The second satisfaction concerns `p'`{.Agda}, with `j`{.Agda} at index zero in place of `i`{.Agda}, and the third is the successor condition from index three to index zero, that is from `i`{.Agda} to `j`{.Agda}.
<!--zh-->
第二个满足关系涉及 `p'`{.Agda}，其中索引零处的 `j`{.Agda} 代替了 `i`{.Agda}；第三个是从索引三到索引零的后继条件，也就是从 `i`{.Agda} 到 `j`{.Agda}。
<!--ja-->
第二の充足関係は `p'`{.Agda} にかかわり、`i`{.Agda} の代わりに添字零の `j`{.Agda} が現れる。第三は添字三から添字零への後者条件、すなわち `i`{.Agda} から `j`{.Agda} への条件である。
<!--/-->

```agda
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero)) ⟩♯
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ) ⊨ sucAt (suc (suc (suc zero))) zero ⟩♯
    → Tgt
```

<!--en-->
The result is the pair `i , v`{.Agda} with two equations. The first satisfaction becomes `P ≡ pr i v`{.Agda} by `prAt-adequate`{.Agda}. The second becomes `P' ≡ pr j v`{.Agda} in the same way, and the third becomes `j ≡ sucV i`{.Agda} by `sucAt-adequate`{.Agda}. Congruence of the pair `pr`{.Agda} in the first argument composes the last two into `P' ≡ pr (sucV i) v`{.Agda}.
<!--zh-->
结果是 `i , v`{.Agda} 以及两个等式。第一个满足关系由 `prAt-adequate`{.Agda} 变成 `P ≡ pr i v`{.Agda}。第二个同样变成 `P' ≡ pr j v`{.Agda}，第三个由 `sucAt-adequate`{.Agda} 变成 `j ≡ sucV i`{.Agda}。对有序对 `pr`{.Agda} 的第一个参数作同余，就把后两个合成 `P' ≡ pr (sucV i) v`{.Agda}。
<!--ja-->
結果は `i , v`{.Agda} と二つの等式である。第一の充足関係は `prAt-adequate`{.Agda} により `P ≡ pr i v`{.Agda} になる。第二も同様に `P' ≡ pr j v`{.Agda} になり、第三は `sucAt-adequate`{.Agda} により `j ≡ sucV i`{.Agda} になる。対 `pr`{.Agda} の第一引数についての合同性が、後の二つを `P' ≡ pr (sucV i) v`{.Agda} にまとめる。
<!--/-->

```agda
  conclude c i v c' j sat₁ sat₂ sat₃ =
    ∣ i , v
```

<!--en-->
The witnesses of the target are `i`{.Agda} and `v`{.Agda}. The first equation is the first satisfaction read through `prAt-adequate`{.Agda} in the extended environment, where the shifted position of `p`{.Agda} evaluates to `P`{.Agda}.
<!--zh-->
目标的见证是 `i`{.Agda} 与 `v`{.Agda}。第一个等式是在扩展环境中经 `prAt-adequate`{.Agda} 读出的第一个满足关系，在那里 `p`{.Agda} 移位后的位置取值为 `P`{.Agda}。
<!--ja-->
目標の証人は `i`{.Agda} と `v`{.Agda} である。第一の等式は、拡張された環境で `prAt-adequate`{.Agda} を通して読んだ第一の充足関係である。そこでは `p`{.Agda} のずれた位置の値が `P`{.Agda} になる。
<!--/-->

```agda
    , subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p)))))
          (suc (suc (suc zero))) (suc (suc zero)) (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₁
```

<!--en-->
The second equation is a composite of two paths. Its first step is the second satisfaction, read through `prAt-adequate`{.Agda} as `P' ≡ pr j v`{.Agda}.
<!--zh-->
第二个等式是两条路径的复合。第一步是第二个满足关系，经 `prAt-adequate`{.Agda} 读作 `P' ≡ pr j v`{.Agda}。
<!--ja-->
第二の等式は二つの道の合成である。第一段は第二の充足関係であり、`prAt-adequate`{.Agda} を通して `P' ≡ pr j v`{.Agda} と読まれる。
<!--/-->

```agda
    , (subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
          (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₂
```

<!--en-->
The second step replaces `j`{.Agda} by `sucV i`{.Agda} in the first component of the pair. The required equation `j ≡ sucV i`{.Agda} is the third satisfaction read through `sucAt-adequate`{.Agda}.
<!--zh-->
第二步把有序对第一个分量中的 `j`{.Agda} 换成 `sucV i`{.Agda}。所需的等式 `j ≡ sucV i`{.Agda} 是经 `sucAt-adequate`{.Agda} 读出的第三个满足关系。
<!--ja-->
第二段は、対の第一成分の `j`{.Agda} を `sucV i`{.Agda} に置き換える。必要な等式 `j ≡ sucV i`{.Agda} は、`sucAt-adequate`{.Agda} を通して読んだ第三の充足関係である。
<!--/-->

```agda
       ∙ cong (λ z → pr z v)
          (subst ⟨_⟩♯
            (sucAt-adequate (suc (suc (suc zero))) zero (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
            sat₃))
    ∣♯
```

<!--en-->
The forward direction unfolds the five nested sheaf existentials with `bind♯`{.Agda}, which is available since the target `Tgt`{.Agda} is again a sheaf existential. The innermost step applies `conclude`{.Agda} to the five witnesses and the three conjuncts of the satisfaction.
<!--zh-->
正向用 `bind♯`{.Agda} 展开五重嵌套的层化存在量化，这是可行的，因为目标 `Tgt`{.Agda} 同样是层化存在量化。最内层对五个见证和满足关系的三个合取项应用 `conclude`{.Agda}。
<!--ja-->
順方向では、`bind♯`{.Agda} で五重に入れ子になった層化存在量化を展開する。目標 `Tgt`{.Agda} もまた層化存在量化なので、これができる。最も内側の段階で、五つの証人と充足関係の三つの連言肢に `conclude`{.Agda} を適用する。
<!--/-->

```agda
  fwd : ⟨ γ ⊨ shiftPairAt p' p ⟩♯ → Tgt
  fwd h = bind♯ h (λ t₁ →
    bind♯ (t₁ .snd .snd) (λ t₂ →
    bind♯ (t₂ .snd .snd) (λ t₃ →
```

<!--en-->
Each step yields a triple: the witness, its membership in the bounding set, and the satisfaction of the rest of the formula. So each `bind♯`{.Agda} continues with the third component `.snd .snd`{.Agda} of the previous one. The first three steps open `c`{.Agda}, `i`{.Agda} and `v`{.Agda}, and the last two open `c'`{.Agda} and `j`{.Agda}. The third component of `t₅`{.Agda} is the satisfaction of the threefold conjunction, whose components are passed to `conclude`{.Agda}.
<!--zh-->
每一步给出一个三元组：见证、它属于界定集合的证明，以及公式其余部分的满足关系。所以每个 `bind♯`{.Agda} 都接着上一步的第三个分量 `.snd .snd`{.Agda} 继续。前三步展开 `c`{.Agda}、`i`{.Agda}、`v`{.Agda}，后两步展开 `c'`{.Agda} 与 `j`{.Agda}。`t₅`{.Agda} 的第三个分量是三重合取的满足关系，它的各分量交给 `conclude`{.Agda}。
<!--ja-->
各段は三つ組を与える。証人、範囲を限る集合へのその所属、論理式の残りの部分の充足関係である。そこで各 `bind♯`{.Agda} は、一つ前の段の第三成分 `.snd .snd`{.Agda} から続ける。最初の三段は `c`{.Agda}、`i`{.Agda}、`v`{.Agda} を開き、残りの二段は `c'`{.Agda} と `j`{.Agda} を開く。`t₅`{.Agda} の第三成分は三重の連言の充足関係であり、その各成分が `conclude`{.Agda} に渡される。
<!--/-->

```agda
    bind♯ (t₃ .snd .snd) (λ t₄ →
    bind♯ (t₄ .snd .snd) (λ t₅ →
      conclude (t₁ .fst) (t₂ .fst) (t₃ .fst) (t₄ .fst) (t₅ .fst)
        (t₅ .snd .snd .fst) (t₅ .snd .snd .snd .fst) (t₅ .snd .snd .snd .snd))))))
```

<!--en-->
For the backward direction, let `i`{.Agda} and `v`{.Agda} be given with `P ≡ pr i v`{.Agda} and `P' ≡ pr (sucV i) v`{.Agda}. The witnesses are chosen to match the nesting of the quantifiers.

- `c`{.Agda}, defined as `⁅ i , v ⁆`{.Agda}, is the second member of `P`{.Agda}, by `∈pair-introR`{.Agda}.
- `i`{.Agda} and `v`{.Agda} are the two members of `c`{.Agda}, by `∈pair-introL`{.Agda} and `∈pair-introR`{.Agda}.
- `c'`{.Agda}, defined as `⁅ sucV i , v ⁆`{.Agda}, is the second member of `P'`{.Agda}, and `sucV i`{.Agda} is its first member.

The three satisfactions are the equations `eP`{.Agda} and `eP'`{.Agda} and the reflexivity of `sucV i`{.Agda}, each moved into the extended environment by the adequacy theorems, read backwards.
<!--zh-->
反向时，设 `i`{.Agda} 与 `v`{.Agda} 满足 `P ≡ pr i v`{.Agda} 与 `P' ≡ pr (sucV i) v`{.Agda}。见证按量词的嵌套方式选取。

- `c`{.Agda} (定义为 `⁅ i , v ⁆`{.Agda}) 是 `P`{.Agda} 的第二个成员，由 `∈pair-introR`{.Agda} 得出。
- `i`{.Agda} 与 `v`{.Agda} 是 `c`{.Agda} 的两个成员，由 `∈pair-introL`{.Agda} 与 `∈pair-introR`{.Agda} 得出。
- `c'`{.Agda} (定义为 `⁅ sucV i , v ⁆`{.Agda}) 是 `P'`{.Agda} 的第二个成员，`sucV i`{.Agda} 是它的第一个成员。

三个满足关系就是等式 `eP`{.Agda}、`eP'`{.Agda} 以及 `sucV i`{.Agda} 的自反性，每个都由倒着读的充分性定理搬运到扩展环境中。
<!--ja-->
逆方向では、`P ≡ pr i v`{.Agda} と `P' ≡ pr (sucV i) v`{.Agda} を満たす `i`{.Agda} と `v`{.Agda} が与えられたとする。証人は量化子の入れ子に合わせて選ぶ。

- `c`{.Agda} (`⁅ i , v ⁆`{.Agda} と定める) は `P`{.Agda} の第二の成員であり、`∈pair-introR`{.Agda} による。
- `i`{.Agda} と `v`{.Agda} は `c`{.Agda} の二つの成員であり、`∈pair-introL`{.Agda} と `∈pair-introR`{.Agda} による。
- `c'`{.Agda} (`⁅ sucV i , v ⁆`{.Agda} と定める) は `P'`{.Agda} の第二の成員であり、`sucV i`{.Agda} はその第一の成員である。

三つの充足関係は、等式 `eP`{.Agda}、`eP'`{.Agda} と `sucV i`{.Agda} の反射性であり、それぞれ逆向きに読んだ妥当性定理によって拡張環境に運ばれる。
<!--/-->

```agda
  build : (i v : V♯) → P ≡ pr i v → P' ≡ pr (sucV i) v → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  build i v eP eP' =
```

<!--en-->
Since `pr i v`{.Agda} is the Kuratowski pair of `⁅ i ⁆s`{.Agda} and `⁅ i , v ⁆`{.Agda}, the set `c`{.Agda}, defined as `⁅ i , v ⁆`{.Agda}, is its second member by `∈pair-introR`{.Agda}. The equation `eP`{.Agda} transports this membership from `pr i v`{.Agda} to `P`{.Agda}.
<!--zh-->
由于 `pr i v`{.Agda} 是 `⁅ i ⁆s`{.Agda} 与 `⁅ i , v ⁆`{.Agda} 的 Kuratowski 对，由 `∈pair-introR`{.Agda}，集合 `c`{.Agda} (定义为 `⁅ i , v ⁆`{.Agda}) 是它的第二个成员。等式 `eP`{.Agda} 把这个成员关系从 `pr i v`{.Agda} 搬运到 `P`{.Agda}。
<!--ja-->
`pr i v`{.Agda} は `⁅ i ⁆s`{.Agda} と `⁅ i , v ⁆`{.Agda} の Kuratowski 対なので、`∈pair-introR`{.Agda} により集合 `c`{.Agda} (`⁅ i , v ⁆`{.Agda} と定める) はその第二の成員である。等式 `eP`{.Agda} がこの所属を `pr i v`{.Agda} から `P`{.Agda} へ運ぶ。
<!--/-->

```agda
    ∣ ⁅ i , v ⁆
    , subst (⁅ i , v ⁆ ∈ᵗ_) (sym eP)
        (∈pair-introR {u = ⁅ i ⁆s} {v = ⁅ i , v ⁆} {y = ⁅ i , v ⁆} refl)
```

<!--en-->
Inside `c`{.Agda}, the index `i`{.Agda} is the left member and the value `v`{.Agda} the right member. These memberships hold by definition of the unordered pair, so no transport is needed.
<!--zh-->
在 `c`{.Agda} 之内，下标 `i`{.Agda} 是左成员，值 `v`{.Agda} 是右成员。这两个成员关系由无序对的定义直接成立，无需搬运。
<!--ja-->
`c`{.Agda} の中では、添字 `i`{.Agda} が左の成員、値 `v`{.Agda} が右の成員である。これらの所属は非順序対の定義からそのまま成り立つので、運ぶ必要はない。
<!--/-->

```agda
    , ∣ i , ∈pair-introL {u = i} {v = v} {y = i} refl
      , ∣ v , ∈pair-introR {u = i} {v = v} {y = v} refl
```

<!--en-->
The quantifiers over `p'`{.Agda} are treated in the same way. The set `c'`{.Agda}, defined as `⁅ sucV i , v ⁆`{.Agda}, is the second member of `pr (sucV i) v`{.Agda}, and the equation `eP'`{.Agda} moves this membership to `P'`{.Agda}.
<!--zh-->
关于 `p'`{.Agda} 的量词同样处理。集合 `c'`{.Agda} (定义为 `⁅ sucV i , v ⁆`{.Agda}) 是 `pr (sucV i) v`{.Agda} 的第二个成员，等式 `eP'`{.Agda} 把这个成员关系搬到 `P'`{.Agda}。
<!--ja-->
`p'`{.Agda} についての量化子も同じように扱う。集合 `c'`{.Agda} (`⁅ sucV i , v ⁆`{.Agda} と定める) は `pr (sucV i) v`{.Agda} の第二の成員であり、等式 `eP'`{.Agda} がこの所属を `P'`{.Agda} へ移す。
<!--/-->

```agda
        , ∣ ⁅ sucV i , v ⁆
          , subst (⁅ sucV i , v ⁆ ∈ᵗ_) (sym eP')
              (∈pair-introR {u = ⁅ sucV i ⁆s} {v = ⁅ sucV i , v ⁆}
                            {y = ⁅ sucV i , v ⁆} refl)
```

<!--en-->
The last witness is `j`{.Agda}, defined as `sucV i`{.Agda}; it is the left member of `c'`{.Agda}. All five witnesses are now chosen, and what remains is the satisfaction of the body in the environment `sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ`{.Agda}.
<!--zh-->
最后一个见证是 `j`{.Agda} (定义为 `sucV i`{.Agda})，它是 `c'`{.Agda} 的左成员。五个见证至此都已选定，剩下的是公式主体在环境 `sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ`{.Agda} 中的满足关系。
<!--ja-->
最後の証人は `j`{.Agda} (`sucV i`{.Agda} と定める) であり、`c'`{.Agda} の左の成員である。これで五つの証人がすべて選ばれ、残るのは環境 `sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ`{.Agda} での本体の充足関係である。
<!--/-->

```agda
          , ∣ sucV i
            , ∈pair-introL {u = sucV i} {v = v} {y = sucV i} refl
```

<!--en-->
The first conjunct asks that `P`{.Agda} be the pair at indices three and two, which are `i`{.Agda} and `v`{.Agda}. This is the equation `eP`{.Agda}, turned into a satisfaction by `prAt-adequate`{.Agda} read from right to left.
<!--zh-->
第一个合取项要求 `P`{.Agda} 是索引三、二处的有序对，这两个索引处是 `i`{.Agda} 与 `v`{.Agda}。这正是等式 `eP`{.Agda}，由从右向左读的 `prAt-adequate`{.Agda} 变成满足关系。
<!--ja-->
第一の連言肢は、`P`{.Agda} が添字三と二の対、すなわち `i`{.Agda} と `v`{.Agda} の対であることを求める。これは等式 `eP`{.Agda} であり、右から左へ読んだ `prAt-adequate`{.Agda} によって充足関係に変わる。
<!--/-->

```agda
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p)))))
                  (suc (suc (suc zero))) (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP
```

<!--en-->
The second conjunct asks that `P'`{.Agda} be the pair of `sucV i`{.Agda} and `v`{.Agda}, at indices zero and two, which is the equation `eP'`{.Agda}.
<!--zh-->
第二个合取项要求 `P'`{.Agda} 是索引零、二处的 `sucV i`{.Agda} 与 `v`{.Agda} 的有序对，这正是等式 `eP'`{.Agda}。
<!--ja-->
第二の連言肢は、`P'`{.Agda} が添字零と二にある `sucV i`{.Agda} と `v`{.Agda} の対であることを求める。これは等式 `eP'`{.Agda} である。
<!--/-->

```agda
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP'
```

<!--en-->
The third conjunct asks that the set at index zero be the successor of the set at index three. Both sides are `sucV i`{.Agda}, so `refl`{.Agda} suffices.
<!--zh-->
第三个合取项要求索引零处的集合是索引三处集合的后继。两边都是 `sucV i`{.Agda}，所以 `refl`{.Agda} 就够了。
<!--ja-->
第三の連言肢は、添字零の集合が添字三の集合の後者であることを求める。両辺とも `sucV i`{.Agda} なので、`refl`{.Agda} で足りる。
<!--/-->

```agda
            , subst ⟨_⟩♯
                (sym (sucAt-adequate (suc (suc (suc zero))) zero
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                refl
            ∣♯
```

<!--en-->
The remaining brackets close the sheaf existentials for `c'`{.Agda}, `v`{.Agda}, `i`{.Agda} and `c`{.Agda}, from the inside out. The backward direction thus builds in one term the five witnesses that the forward direction unpacks with five `bind♯`{.Agda} steps.
<!--zh-->
其余的括号由内向外依次结束 `c'`{.Agda}、`v`{.Agda}、`i`{.Agda}、`c`{.Agda} 的层化存在量化。于是反向在一个项中构造出正向用五步 `bind♯`{.Agda} 拆开的五个见证。
<!--ja-->
残りの括弧は、内側から順に `c'`{.Agda}、`v`{.Agda}、`i`{.Agda}、`c`{.Agda} の層化存在量化を閉じる。こうして逆方向は、順方向が五段の `bind♯`{.Agda} でほどく五つの証人を一つの項で組み立てる。
<!--/-->

```agda
          ∣♯
        ∣♯
      ∣♯
    ∣♯
```

<!--en-->
The backward implication applies `build`{.Agda} after eliminating the sheaf existential of the target by `recΩ`{.Agda}, which is possible since the goal, satisfaction, is a null proposition.
<!--zh-->
反向的蕴含先用 `recΩ`{.Agda} 消去目标中的层化存在量化，再应用 `build`{.Agda}；这是可行的，因为目标，即满足关系，是零化命题。
<!--ja-->
逆方向の含意は、目標の層化存在量化を `recΩ`{.Agda} で消去してから `build`{.Agda} を適用する。目標である充足関係は零化命題なので、これができる。
<!--/-->

```agda
  bwd : Tgt → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  bwd = recΩ (γ ⊨ shiftPairAt p' p)
    (λ t → build (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd))
```

<!--en-->
## The entry at index zero

The first entry of `env (cons m g)`{.Agda} is the pair `pr ∅ m`{.Agda}, whose index is the empty set. The formulas of this chapter use variables only, so there is no variable at hand that denotes `∅`{.Agda}. The empty set is expressed by its defining property instead: a set `z`{.Agda} is empty when every `y`{.Agda} in `z`{.Agda} yields a contradiction. This is the bounded formula `∀̇∈ (var zero) ⊥̇`{.Agda} for the innermost variable. Three readers parallel [sglAt](L.Coding.PairFormulas.html#sglAt){.Agda}, [pairAt](L.Coding.PairFormulas.html#pairAt){.Agda} and `prAt`{.Agda}, with the empty set in the place of the element `u`{.Agda}.

**Construction** (`sgl0At`{.Agda}) The formula `sgl0At k`{.Agda} says that the set at `k`{.Agda} has an empty member and that all of its members are empty. This is the singleton of the empty set.
<!--zh-->
## 下标零处的条目

`env (cons m g)`{.Agda} 的第一个条目是有序对 `pr ∅ m`{.Agda}，其下标是空集。本章的公式只使用变元，所以手头没有指称 `∅`{.Agda} 的变元。空集改由其定义性质来表达：集合 `z`{.Agda} 是空集，当且仅当 `z`{.Agda} 中的任何 `y`{.Agda} 都导出矛盾。对最内层的变元，这就是有界公式 `∀̇∈ (var zero) ⊥̇`{.Agda}。三个读取公式分别对应 [sglAt](L.Coding.PairFormulas.html#sglAt){.Agda}、[pairAt](L.Coding.PairFormulas.html#pairAt){.Agda} 与 `prAt`{.Agda}，只是以空集代替元素 `u`{.Agda}。

**构造** (`sgl0At`{.Agda}) 公式 `sgl0At k`{.Agda} 说：位置 `k`{.Agda} 处的集合有一个空成员，并且它的所有成员都是空集。这就是空集的单元素集。
<!--ja-->
## 添字零の項目

`env (cons m g)`{.Agda} の最初の項目は対 `pr ∅ m`{.Agda} であり、その添字は空集合である。本章の論理式は変数だけを使うので、`∅`{.Agda} を指す変数は手元にない。そこで空集合をその定義的な性質で表す。集合 `z`{.Agda} が空であるとは、`z`{.Agda} のどの `y`{.Agda} からも矛盾が導かれることである。最も内側の変数についてこれは有界論理式 `∀̇∈ (var zero) ⊥̇`{.Agda} である。三つの読解式は [sglAt](L.Coding.PairFormulas.html#sglAt){.Agda}、[pairAt](L.Coding.PairFormulas.html#pairAt){.Agda}、`prAt`{.Agda} に並行し、要素 `u`{.Agda} の代わりに空集合を使う。

**構成** (`sgl0At`{.Agda}) 論理式 `sgl0At k`{.Agda} は、位置 `k`{.Agda} の集合が空の成員をもち、そのすべての成員が空であることを述べる。これは空集合の一元集合である。
<!--/-->

```agda
sgl0At : ∀ {n} → Fin n → Formula V♯ n
sgl0At k = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
        ∧̇ (∀̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
```

<!--en-->
**Construction** (`pair0At`{.Agda}) The formula `pair0At k j`{.Agda} says that the set at `k`{.Agda} has an empty member, that the set at `j`{.Agda} belongs to it, and that every member is empty or equals the set at `j`{.Agda}. This is the pair of the empty set and the set at `j`{.Agda}.
<!--zh-->
**构造** (`pair0At`{.Agda}) 公式 `pair0At k j`{.Agda} 说：位置 `k`{.Agda} 处的集合有一个空成员，位置 `j`{.Agda} 处的集合属于它，并且它的每个成员是空集或等于位置 `j`{.Agda} 处的集合。这就是空集与位置 `j`{.Agda} 处集合的无序对。
<!--ja-->
**構成** (`pair0At`{.Agda}) 論理式 `pair0At k j`{.Agda} は、位置 `k`{.Agda} の集合が空の成員をもち、位置 `j`{.Agda} の集合がそれに属し、すべての成員が空であるか位置 `j`{.Agda} の集合に等しいことを述べる。これは空集合と位置 `j`{.Agda} の集合の非順序対である。
<!--/-->

```agda
pair0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
pair0At k j = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
           ∧̇ ((var j ∈̇ var k)
           ∧̇ (∀̇∈ (var k) ((∀̇∈ (var zero) ⊥̇) ∨̇ (var zero ≐ var (suc j)))))
```

<!--en-->
**Construction** (`tag0At`{.Agda}) The formula `tag0At s x`{.Agda} says that the set at `s`{.Agda} is the Kuratowski pair of the empty set with the set at `x`{.Agda}. It has the shape of `prAt`{.Agda}: a member satisfying `sgl0At`{.Agda}, a member satisfying `pair0At`{.Agda}, and no other member.
<!--zh-->
**构造** (`tag0At`{.Agda}) 公式 `tag0At s x`{.Agda} 说：位置 `s`{.Agda} 处的集合是空集与位置 `x`{.Agda} 处集合的 Kuratowski 有序对。它与 `prAt`{.Agda} 形状相同：一个满足 `sgl0At`{.Agda} 的成员，一个满足 `pair0At`{.Agda} 的成员，并且没有别的成员。
<!--ja-->
**構成** (`tag0At`{.Agda}) 論理式 `tag0At s x`{.Agda} は、位置 `s`{.Agda} の集合が空集合と位置 `x`{.Agda} の集合の Kuratowski 順序対であることを述べる。形は `prAt`{.Agda} と同じで、`sgl0At`{.Agda} を満たす成員、`pair0At`{.Agda} を満たす成員、ほかに成員がないことからなる。
<!--/-->

```agda
tag0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
tag0At s x = (∃̇∈ (var s) (sgl0At zero))
          ∧̇ ((∃̇∈ (var s) (pair0At zero (suc x)))
          ∧̇ (∀̇∈ (var s) (sgl0At zero ∨̇ pair0At zero (suc x))))
```

<!--en-->
The adequacy theorem for `tag0At`{.Agda} should follow from `prChar-fwd`{.Agda} and `prChar-bwd`{.Agda}. Those lemmas, however, speak of the condition [SglOf](L.Coding.PairFormulas.html#SglOf){.Agda} at `∅`{.Agda}, with `∅`{.Agda} as an element, whereas the semantics of `sgl0At`{.Agda} speaks of emptiness. We therefore name the semantic side and compare. A set is empty when it has no member, in the universe level of the semantics.

**Definition** (`Empty'`{.Agda}) The type `Empty' z`{.Agda} says that every `y`{.Agda} in `z`{.Agda} yields the empty type.
<!--zh-->
`tag0At`{.Agda} 的充分性定理应当由 `prChar-fwd`{.Agda} 与 `prChar-bwd`{.Agda} 推出。但这两条引理谈论的是以 `∅`{.Agda} 为元素的条件，即 `∅`{.Agda} 处的 [SglOf](L.Coding.PairFormulas.html#SglOf){.Agda}，而 `sgl0At`{.Agda} 的语义谈论的是空性。所以我们给语义一侧命名，再作比较。集合是空的，当且仅当它没有成员，这里取语义所在的宇宙等级。

**定义** (`Empty'`{.Agda}) 类型 `Empty' z`{.Agda} 说：`z`{.Agda} 中的每个 `y`{.Agda} 都导出空类型。
<!--ja-->
`tag0At`{.Agda} の妥当性定理は `prChar-fwd`{.Agda} と `prChar-bwd`{.Agda} から従うはずである。しかしこれらの補題が語るのは `∅`{.Agda} を要素とする条件、すなわち `∅`{.Agda} での [SglOf](L.Coding.PairFormulas.html#SglOf){.Agda} であり、`sgl0At`{.Agda} の意味論が語るのは空であることである。そこで意味論の側に名前を付けて比較する。集合が空であるとは成員をもたないことであり、ここでは意味論の宇宙レベルで考える。

**定義** (`Empty'`{.Agda}) 型 `Empty' z`{.Agda} は、`z`{.Agda} のどの `y`{.Agda} からも空型が導かれることを述べる。
<!--/-->

```agda
private
  Empty' : V♯ → Type (ℓ-suc ℓ)
  Empty' z = (y : V♯) → y ∈ᵗ z → ⊥* {ℓ-suc ℓ}
```

<!--en-->
**Lemma** (`empty'→∅`{.Agda}) A set with no member equals `∅`{.Agda}. By extensionality, a member of `z`{.Agda} is refuted by the hypothesis, and a member of `∅`{.Agda} is refuted by `∅-empty`{.Agda}.
<!--zh-->
**引理** (`empty'→∅`{.Agda}) 没有成员的集合等于 `∅`{.Agda}。由外延性，`z`{.Agda} 的成员被假设反驳，`∅`{.Agda} 的成员被 `∅-empty`{.Agda} 反驳。
<!--ja-->
**補題** (`empty'→∅`{.Agda}) 成員をもたない集合は `∅`{.Agda} に等しい。外延性により、`z`{.Agda} の成員は仮定によって、`∅`{.Agda} の成員は `∅-empty`{.Agda} によって反駁される。
<!--/-->

```agda
  empty'→∅ : (z : V♯) → Empty' z → z ≡ ∅
  empty'→∅ z hz = extensionality z ∅
    (λ y h → ⊥*-rec (hz y h))
    (λ y h → ⊥₀-rec (∅-empty y h))
```

<!--en-->
**Lemma** (`∅→empty'`{.Agda}) A set equal to `∅`{.Agda} has no member, by rewriting along the equation and applying `∅-empty`{.Agda}.
<!--zh-->
**引理** (`∅→empty'`{.Agda}) 等于 `∅`{.Agda} 的集合没有成员，沿等式改写后应用 `∅-empty`{.Agda} 即可。
<!--ja-->
**補題** (`∅→empty'`{.Agda}) `∅`{.Agda} に等しい集合は成員をもたない。等式に沿って書き換えて `∅-empty`{.Agda} を適用すればよい。
<!--/-->

```agda
  ∅→empty' : (z : V♯) → z ≡ ∅ → Empty' z
  ∅→empty' z e y y∈z = lift (∅-empty y (subst (y ∈ᵗ_) e y∈z))
```

<!--en-->
The semantics of `sgl0At`{.Agda} and `pair0At`{.Agda} is described by two types.

**Definition** (`EmptySgl`{.Agda}) The type `EmptySgl w`{.Agda} says that some member of `w`{.Agda} is empty, in the sense of the sheaf existential, and that every member of `w`{.Agda} is empty.
<!--zh-->
`sgl0At`{.Agda} 与 `pair0At`{.Agda} 的语义由两个类型描述。

**定义** (`EmptySgl`{.Agda}) 类型 `EmptySgl w`{.Agda} 说：`w`{.Agda} 有一个空成员，这在层化存在量化的意义下成立，并且 `w`{.Agda} 的每个成员都是空集。
<!--ja-->
`sgl0At`{.Agda} と `pair0At`{.Agda} の意味論は二つの型で記述される。

**定義** (`EmptySgl`{.Agda}) 型 `EmptySgl w`{.Agda} は、`w`{.Agda} のある成員が層化存在量化の意味で空であることと、`w`{.Agda} のすべての成員が空であることを述べる。
<!--/-->

```agda
  EmptySgl : V♯ → Type (ℓ-suc ℓ)
  EmptySgl w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
            × ((z : V♯) → z ∈ᵗ w → Empty' z)
```

<!--en-->
**Definition** (`EmptyPair`{.Agda}) The type `EmptyPair W w`{.Agda} says that `w`{.Agda} has an empty member, that `W`{.Agda} belongs to `w`{.Agda}, and that every member of `w`{.Agda} is empty or equals `W`{.Agda}, the last in the sense of the sheaf existential.
<!--zh-->
**定义** (`EmptyPair`{.Agda}) 类型 `EmptyPair W w`{.Agda} 说：`w`{.Agda} 有一个空成员，`W`{.Agda} 属于 `w`{.Agda}，并且 `w`{.Agda} 的每个成员是空集或等于 `W`{.Agda}，最后一项在层化存在量化的意义下成立。
<!--ja-->
**定義** (`EmptyPair`{.Agda}) 型 `EmptyPair W w`{.Agda} は、`w`{.Agda} が空の成員をもち、`W`{.Agda} が `w`{.Agda} に属し、`w`{.Agda} のすべての成員が空であるか `W`{.Agda} に等しいことを述べる。最後は層化存在量化の意味である。
<!--/-->

```agda
  EmptyPair : V♯ → V♯ → Type (ℓ-suc ℓ)
  EmptyPair W w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
               × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ Empty' z ⊎ (z ≡ W) ∥♯[ ℓ ]))
```

<!--en-->
The other side is the condition of `prChar-fwd`{.Agda} and `prChar-bwd`{.Agda} with the element `∅`{.Agda}.

**Construction** (`SglOf∅`{.Agda} `PairOf∅`{.Agda})

- `SglOf∅`{.Agda} says that `∅`{.Agda} belongs to `w`{.Agda} and every member of `w`{.Agda} equals `∅`{.Agda}.
- `PairOf∅`{.Agda} says that `∅`{.Agda} and `W`{.Agda} belong to `w`{.Agda} and every member of `w`{.Agda} equals `∅`{.Agda} or `W`{.Agda}, in the sense of the sheaf existential.
<!--zh-->
另一侧是 `prChar-fwd`{.Agda} 与 `prChar-bwd`{.Agda} 的条件，其中的元素取 `∅`{.Agda}。

**构造** (`SglOf∅`{.Agda} `PairOf∅`{.Agda})

- `SglOf∅`{.Agda} 说：`∅`{.Agda} 属于 `w`{.Agda}，且 `w`{.Agda} 的每个成员都等于 `∅`{.Agda}。
- `PairOf∅`{.Agda} 说：`∅`{.Agda} 与 `W`{.Agda} 属于 `w`{.Agda}，且 `w`{.Agda} 的每个成员在层化存在量化的意义下等于 `∅`{.Agda} 或 `W`{.Agda}。
<!--ja-->
もう一方の側は、元を `∅`{.Agda} とした `prChar-fwd`{.Agda} と `prChar-bwd`{.Agda} の条件である。

**構成** (`SglOf∅`{.Agda} `PairOf∅`{.Agda})

- `SglOf∅`{.Agda} は、`∅`{.Agda} が `w`{.Agda} に属し、`w`{.Agda} のすべての成員が `∅`{.Agda} に等しいことを述べる。
- `PairOf∅`{.Agda} は、`∅`{.Agda} と `W`{.Agda} が `w`{.Agda} に属し、`w`{.Agda} のすべての成員が層化存在量化の意味で `∅`{.Agda} か `W`{.Agda} に等しいことを述べる。
<!--/-->

```agda
  SglOf∅ : V♯ → Type (ℓ-suc ℓ)
  SglOf∅ w = (∅ ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → z ≡ ∅)

  PairOf∅ : V♯ → V♯ → Type (ℓ-suc ℓ)
  PairOf∅ W w = (∅ ∈ᵗ w) × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ (z ≡ ∅) ⊎ (z ≡ W) ∥♯[ ℓ ]))
```

<!--en-->
The two sides are equivalent. The only subtlety is the element `∅`{.Agda}: an empty member of `w`{.Agda} is `∅`{.Agda} itself, by `empty'→∅`{.Agda}.

**Lemma** (`empty-member`{.Agda}) If some member of `w`{.Agda} is empty, then `∅`{.Agda} belongs to `w`{.Agda}.
<!--zh-->
两侧是等价的。唯一的微妙之处是元素 `∅`{.Agda}：`w`{.Agda} 的空成员由 `empty'→∅`{.Agda} 就是 `∅`{.Agda} 本身。

**引理** (`empty-member`{.Agda}) 若 `w`{.Agda} 有某个空成员，则 `∅`{.Agda} 属于 `w`{.Agda}。
<!--ja-->
二つの側は同値である。微妙な点は元 `∅`{.Agda} だけで、`w`{.Agda} の空の成員は、`empty'→∅`{.Agda} により `∅`{.Agda} そのものである。

**補題** (`empty-member`{.Agda}) `w`{.Agda} のある成員が空であれば、`∅`{.Agda} は `w`{.Agda} に属する。
<!--/-->

```agda
  empty-member : (w : V♯) → ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ] → ∅ ∈ᵗ w
  empty-member w = recΩ (∅ ∈ w)
    (λ t → subst (_∈ᵗ w) (empty'→∅ (t .fst) (t .snd .snd)) (t .snd .fst))
```

<!--en-->
**Lemma** (`EmptySgl→SglOf∅`{.Agda}) An `EmptySgl w`{.Agda} yields `SglOf∅ w`{.Agda}: the member `∅`{.Agda} comes from `empty-member`{.Agda}, and every member equals `∅`{.Agda} by `empty'→∅`{.Agda}.
<!--zh-->
**引理** (`EmptySgl→SglOf∅`{.Agda}) `EmptySgl w`{.Agda} 给出 `SglOf∅ w`{.Agda}：成员 `∅`{.Agda} 来自 `empty-member`{.Agda}，每个成员由 `empty'→∅`{.Agda} 等于 `∅`{.Agda}。
<!--ja-->
**補題** (`EmptySgl→SglOf∅`{.Agda}) `EmptySgl w`{.Agda} から `SglOf∅ w`{.Agda} が得られる。成員 `∅`{.Agda} は `empty-member`{.Agda} から、すべての成員が `∅`{.Agda} に等しいことは `empty'→∅`{.Agda} から従う。
<!--/-->

```agda
  EmptySgl→SglOf∅ : (w : V♯) → EmptySgl w → SglOf∅ w
  EmptySgl→SglOf∅ w (h₁ , hall) = empty-member w h₁ , (λ z hz → empty'→∅ z (hall z hz))
```

<!--en-->
**Lemma** (`EmptyPair→PairOf∅`{.Agda}) An `EmptyPair W w`{.Agda} yields `PairOf∅ W w`{.Agda}. In the disjunction of each member, `sumMap`{.Agda} applies `empty'→∅`{.Agda} to the first alternative and leaves the second unchanged.
<!--zh-->
**引理** (`EmptyPair→PairOf∅`{.Agda}) `EmptyPair W w`{.Agda} 给出 `PairOf∅ W w`{.Agda}。对每个成员的析取，`sumMap`{.Agda} 把 `empty'→∅`{.Agda} 施于第一个选项，第二个选项保持不变。
<!--ja-->
**補題** (`EmptyPair→PairOf∅`{.Agda}) `EmptyPair W w`{.Agda} から `PairOf∅ W w`{.Agda} が得られる。各成員の選言では、`sumMap`{.Agda} が第一の選択肢に `empty'→∅`{.Agda} を適用し、第二の選択肢はそのままにする。
<!--/-->

```agda
  EmptyPair→PairOf∅ : (W w : V♯) → EmptyPair W w → PairOf∅ W w
  EmptyPair→PairOf∅ W w (h₁ , hW , hall) = empty-member w h₁ , hW
    , (λ z hz → map♯ (sumMap (empty'→∅ z) (λ e → e)) (hall z hz))
```

<!--en-->
**Lemma** (`SglOf∅→EmptySgl`{.Agda}) Conversely, a `SglOf∅ w`{.Agda} yields `EmptySgl w`{.Agda}. The member `∅`{.Agda} is empty by `∅→empty'`{.Agda}, and so is every member, since it equals `∅`{.Agda}.
<!--zh-->
**引理** (`SglOf∅→EmptySgl`{.Agda}) 反过来，`SglOf∅ w`{.Agda} 给出 `EmptySgl w`{.Agda}。成员 `∅`{.Agda} 由 `∅→empty'`{.Agda} 是空集，每个成员也是，因为它等于 `∅`{.Agda}。
<!--ja-->
**補題** (`SglOf∅→EmptySgl`{.Agda}) 逆に、`SglOf∅ w`{.Agda} から `EmptySgl w`{.Agda} が得られる。成員 `∅`{.Agda} は `∅→empty'`{.Agda} により空であり、すべての成員も `∅`{.Agda} に等しいので空である。
<!--/-->

```agda
  SglOf∅→EmptySgl : (w : V♯) → SglOf∅ w → EmptySgl w
  SglOf∅→EmptySgl w (h∅ , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (λ z z∈w → ∅→empty' z (hall z z∈w))
```

<!--en-->
**Lemma** (`PairOf∅→EmptyPair`{.Agda}) Likewise, a `PairOf∅ W w`{.Agda} yields `EmptyPair W w`{.Agda}, where `map♯`{.Agda} converts the first alternative of each disjunction by `∅→empty'`{.Agda}.
<!--zh-->
**引理** (`PairOf∅→EmptyPair`{.Agda}) 同样，`PairOf∅ W w`{.Agda} 给出 `EmptyPair W w`{.Agda}，其中 `map♯`{.Agda} 用 `∅→empty'`{.Agda} 转换每个析取的第一个选项。
<!--ja-->
**補題** (`PairOf∅→EmptyPair`{.Agda}) 同様に、`PairOf∅ W w`{.Agda} から `EmptyPair W w`{.Agda} が得られる。ここで `map♯`{.Agda} が各選言の第一の選択肢を `∅→empty'`{.Agda} で変換する。
<!--/-->

```agda
  PairOf∅→EmptyPair : (W w : V♯) → PairOf∅ W w → EmptyPair W w
  PairOf∅→EmptyPair W w (h∅ , hW , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (hW , λ z z∈w → map♯ (⊎-rec (λ e → inl (∅→empty' z e)) (λ e → inr e))
        (hall z z∈w))
```

<!--en-->
The hypotheses of `prChar-fwd`{.Agda} and `prChar-bwd`{.Agda} share one shape: a member satisfying a first condition, a member satisfying a second condition, and every member satisfying one of the two. We name the shape, because the translation between the two sides acts on both conditions at once.

**Definition** (`PairWitness`{.Agda}) The type `PairWitness P R Q`{.Agda} is the triple of these three statements about `Q`{.Agda}, for conditions `P`{.Agda} and `R`{.Agda}.
<!--zh-->
`prChar-fwd`{.Agda} 与 `prChar-bwd`{.Agda} 的假设形状相同：一个满足第一个条件的成员，一个满足第二个条件的成员，且每个成员满足二者之一。我们给这个形状命名，因为两侧之间的翻译同时作用于两个条件。

**定义** (`PairWitness`{.Agda}) 对条件 `P`{.Agda} 与 `R`{.Agda}，类型 `PairWitness P R Q`{.Agda} 是关于 `Q`{.Agda} 的这三条陈述所成的三元组。
<!--ja-->
`prChar-fwd`{.Agda} と `prChar-bwd`{.Agda} の仮定は同じ形をしている。第一の条件を満たす成員、第二の条件を満たす成員、そしてすべての成員が二つのどちらかを満たすことである。この形に名前を付ける。二つの側の間の翻訳が、二つの条件に同時に働くからである。

**定義** (`PairWitness`{.Agda}) 条件 `P`{.Agda} と `R`{.Agda} に対し、型 `PairWitness P R Q`{.Agda} は `Q`{.Agda} についてのこの三つの主張の三つ組である。
<!--/-->

```agda
  PairWitness : (V♯ → Type (ℓ-suc ℓ)) → (V♯ → Type (ℓ-suc ℓ)) → V♯ → Type (ℓ-suc ℓ)
  PairWitness P R Q = ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × P w) ∥♯[ ℓ ]
    × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × R w) ∥♯[ ℓ ]
    × ((y : V♯) → y ∈ᵗ Q → ∥ P y ⊎ R y ∥♯[ ℓ ]))
```

<!--en-->
A witness for conditions `P`{.Agda} and `R`{.Agda} can be transported to conditions `P'`{.Agda} and `R'`{.Agda} that they imply.

**Lemma** (`map-witness`{.Agda}) If `P`{.Agda} implies `P'`{.Agda} and `R`{.Agda} implies `R'`{.Agda} on all sets, then `PairWitness P R Q`{.Agda} implies `PairWitness P' R' Q`{.Agda}.
<!--zh-->
条件 `P`{.Agda} 与 `R`{.Agda} 的见证，可以搬运到它们所蕴含的条件 `P'`{.Agda} 与 `R'`{.Agda}。

**引理** (`map-witness`{.Agda}) 若在所有集合上 `P`{.Agda} 蕴含 `P'`{.Agda}，`R`{.Agda} 蕴含 `R'`{.Agda}，则 `PairWitness P R Q`{.Agda} 蕴含 `PairWitness P' R' Q`{.Agda}。
<!--ja-->
条件 `P`{.Agda} と `R`{.Agda} についての証拠は、それらが含意する条件 `P'`{.Agda} と `R'`{.Agda} に運べる。

**補題** (`map-witness`{.Agda}) すべての集合上で `P`{.Agda} が `P'`{.Agda} を、`R`{.Agda} が `R'`{.Agda} を含意するなら、`PairWitness P R Q`{.Agda} は `PairWitness P' R' Q`{.Agda} を含意する。
<!--/-->

```agda
  map-witness : {P R P' R' : V♯ → Type (ℓ-suc ℓ)} (Q : V♯)
    → ((w : V♯) → P w → P' w) → ((w : V♯) → R w → R' w)
    → PairWitness P R Q → PairWitness P' R' Q
```

<!--en-->
**Proof** The first two components are transported under the sheaf existential by `map♯`{.Agda}, and the third by applying `sumMap`{.Agda} to the two alternatives.
<!--zh-->
**证明** 前两个分量在层化存在量化之下用 `map♯`{.Agda} 搬运，第三个分量对两个选项应用 `sumMap`{.Agda} 搬运。
<!--ja-->
**証明** 最初の二つの成分は層化存在量化の下で `map♯`{.Agda} により運ばれ、第三の成分は二つの選択肢に `sumMap`{.Agda} を適用して運ばれる。
<!--/-->

```agda
  map-witness Q f g (h₁ , h₂ , h₃) =
      map♯ (λ t → t .fst , (t .snd .fst , f (t .fst) (t .snd .snd))) h₁
    , map♯ (λ t → t .fst , (t .snd .fst , g (t .fst) (t .snd .snd))) h₂
    , (λ y hy → map♯ (sumMap (f y) (g y)) (h₃ y hy))
```

<!--en-->
The characterization of the pair `pr ∅ W`{.Agda} through emptiness follows by translating the conditions with the lemmas above.

**Lemma** (`prChar∅-fwd`{.Agda}) If `Q`{.Agda} has a member with `EmptySgl`{.Agda}, a member with `EmptyPair W`{.Agda}, and every member satisfies one of the two, then `Q`{.Agda} equals `pr ∅ W`{.Agda}.
<!--zh-->
通过空性对 `pr ∅ W`{.Agda} 的刻画，只需用上面的引理翻译条件即可得到。

**引理** (`prChar∅-fwd`{.Agda}) 若 `Q`{.Agda} 有一个满足 `EmptySgl`{.Agda} 的成员，一个满足 `EmptyPair W`{.Agda} 的成员，且每个成员满足二者之一，则 `Q`{.Agda} 等于 `pr ∅ W`{.Agda}。
<!--ja-->
空であることによる `pr ∅ W`{.Agda} の特徴づけは、上の補題で条件を翻訳すれば得られる。

**補題** (`prChar∅-fwd`{.Agda}) `Q`{.Agda} が `EmptySgl`{.Agda} を満たす成員と `EmptyPair W`{.Agda} を満たす成員をもち、すべての成員がその二つのどちらかを満たすなら、`Q`{.Agda} は `pr ∅ W`{.Agda} に等しい。
<!--/-->

```agda
prChar∅-fwd : (Q W : V♯)
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  → ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ])
  → Q ≡ pr ∅ W
```

<!--en-->
**Proof** The three hypotheses form a `PairWitness`{.Agda} for `EmptySgl`{.Agda} and `EmptyPair W`{.Agda}. By `map-witness`{.Agda} and the two translations, it becomes a `PairWitness`{.Agda} for `SglOf∅`{.Agda} and `PairOf∅ W`{.Agda}, which is the hypothesis of `prChar-fwd`{.Agda}.
<!--zh-->
**证明** 三个假设构成关于 `EmptySgl`{.Agda} 与 `EmptyPair W`{.Agda} 的 `PairWitness`{.Agda}。经 `map-witness`{.Agda} 与两个翻译，它变成关于 `SglOf∅`{.Agda} 与 `PairOf∅ W`{.Agda} 的 `PairWitness`{.Agda}，这正是 `prChar-fwd`{.Agda} 的假设。
<!--ja-->
**証明** 三つの仮定は `EmptySgl`{.Agda} と `EmptyPair W`{.Agda} についての `PairWitness`{.Agda} をなす。`map-witness`{.Agda} と二つの翻訳により、それは `SglOf∅`{.Agda} と `PairOf∅ W`{.Agda} についての `PairWitness`{.Agda} になり、これが `prChar-fwd`{.Agda} の仮定である。
<!--/-->

```agda
prChar∅-fwd Q W h₁ h₂ h₃ = prChar-fwd Q ∅ W (h .fst) ((h .snd) .fst) ((h .snd) .snd)
  where
  h : PairWitness SglOf∅ (PairOf∅ W) Q
  h = map-witness Q EmptySgl→SglOf∅ (EmptyPair→PairOf∅ W) (h₁ , h₂ , h₃)
```

<!--en-->
**Lemma** (`prChar∅-bwd`{.Agda}) Conversely, if `Q`{.Agda} equals `pr ∅ W`{.Agda}, then `Q`{.Agda} has the three properties in terms of emptiness. The proof applies `map-witness`{.Agda} with the reverse translations to the result of `prChar-bwd`{.Agda}.
<!--zh-->
**引理** (`prChar∅-bwd`{.Agda}) 反过来，若 `Q`{.Agda} 等于 `pr ∅ W`{.Agda}，则 `Q`{.Agda} 具有以空性表述的三条性质。证明把 `map-witness`{.Agda} 与反向的翻译应用于 `prChar-bwd`{.Agda} 的结果。
<!--ja-->
**補題** (`prChar∅-bwd`{.Agda}) 逆に、`Q`{.Agda} が `pr ∅ W`{.Agda} に等しいなら、`Q`{.Agda} は空であることで述べた三つの性質をもつ。証明は、`prChar-bwd`{.Agda} の結果に、逆向きの翻訳とともに `map-witness`{.Agda} を適用する。
<!--/-->

```agda
prChar∅-bwd : (Q W : V♯) → Q ≡ pr ∅ W
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  × ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ]))
prChar∅-bwd Q W e = map-witness Q SglOf∅→EmptySgl (PairOf∅→EmptyPair W) (prChar-bwd Q ∅ W e)
```

<!--en-->
**Theorem** (`tag0At-adequate`{.Agda}) For every environment `γ`{.Agda}, the satisfaction of `tag0At s x`{.Agda} equals the proposition that `⟦ var s ⟧ γ`{.Agda} equals `pr ∅ (⟦ var x ⟧ γ)`{.Agda}.
<!--zh-->
**定理** (`tag0At-adequate`{.Agda}) 对每个环境 `γ`{.Agda}，`tag0At s x`{.Agda} 的满足关系等于命题「`⟦ var s ⟧ γ`{.Agda} 等于 `pr ∅ (⟦ var x ⟧ γ)`{.Agda}」。
<!--ja-->
**定理** (`tag0At-adequate`{.Agda}) 任意の環境 `γ`{.Agda} について、`tag0At s x`{.Agda} の充足関係は、`⟦ var s ⟧ γ`{.Agda} が `pr ∅ (⟦ var x ⟧ γ)`{.Agda} に等しいという命題に等しい。
<!--/-->

```agda
tag0At-adequate : ∀ {n} (s x : Fin n) (γ : Vec V♯ n)
                → (γ ⊨ tag0At s x)
                ≡ (Path♯ (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ))
                  , nullPath (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ)))
```

<!--en-->
**Proof** The two directions are `prChar∅-fwd`{.Agda} and `prChar∅-bwd`{.Agda}. The semantics of `tag0At`{.Agda} is exactly the triple of the hypotheses.
<!--zh-->
**证明** 两个方向分别是 `prChar∅-fwd`{.Agda} 与 `prChar∅-bwd`{.Agda}。`tag0At`{.Agda} 的语义恰是这些假设组成的三元组。
<!--ja-->
**証明** 二つの方向は `prChar∅-fwd`{.Agda} と `prChar∅-bwd`{.Agda} である。`tag0At`{.Agda} の意味論は、これらの仮定の三つ組そのものである。
<!--/-->

```agda
tag0At-adequate s x γ = hProp♯≡
  (λ h → prChar∅-fwd _ _ (h .fst) (h .snd .fst) (h .snd .snd))
  (λ e → prChar∅-bwd _ _ e)
```


<!--en-->
## Extending an environment

Extending the environment by a new value `m`{.Agda} at index zero shifts the old values to the successor indices. The function `cons`{.Agda} does this for functions on `Fin`{.Agda}, and the graph of the extension is the object that `consAt`{.Agda} will recognize.

**Definition** (`cons`{.Agda}) The function `cons m g`{.Agda} sends `zero`{.Agda} to `m`{.Agda} and `suc i`{.Agda} to `g i`{.Agda}.
<!--zh-->
## 扩展环境

用新值 `m`{.Agda} 在下标零处扩展环境，会把旧的取值移到后继下标。函数 `cons`{.Agda} 对 `Fin`{.Agda} 上的函数完成这件事，而扩展后的图就是 `consAt`{.Agda} 要识别的对象。

**定义** (`cons`{.Agda}) 函数 `cons m g`{.Agda} 把 `zero`{.Agda} 送到 `m`{.Agda}，把 `suc i`{.Agda} 送到 `g i`{.Agda}。
<!--ja-->
## 環境の拡張

新しい値 `m`{.Agda} を添字零で環境に加えると、古い値は後者の添字にずれる。関数 `cons`{.Agda} は `Fin`{.Agda} 上の関数についてこれを行い、拡張後のグラフが `consAt`{.Agda} の認識する対象である。

**定義** (`cons`{.Agda}) 関数 `cons m g`{.Agda} は `zero`{.Agda} を `m`{.Agda} に、`suc i`{.Agda} を `g i`{.Agda} に送る。
<!--/-->

```agda
cons : ∀ {ℓ'} {X : Type ℓ'} {n : ℕ} → X → (Fin n → X) → Fin (suc n) → X
cons m g zero    = m
cons m g (suc i) = g i
```

<!--en-->
Three conditions describe that a set `e'`{.Agda} is the graph of `cons m g`{.Agda}, where `e`{.Agda} is the graph of `g`{.Agda}:

- `e'`{.Agda} contains the entry `pr ∅ m`{.Agda} for index zero.
- Every entry of `e`{.Agda} has its shift in `e'`{.Agda}.
- Every entry of `e'`{.Agda} is the entry for index zero or the shift of an entry of `e`{.Agda}.

**Construction** (`consAt`{.Agda}) The formula `consAt e' m e`{.Agda} says these three things, using `tag0At`{.Agda} for the first and `shiftPairAt`{.Agda} for the others. The positions of `e'`{.Agda} and `e`{.Agda} are shifted by `suc`{.Agda} inside the quantifiers.
<!--zh-->
集合 `e'`{.Agda} 是 `cons m g`{.Agda} 的图，其中 `e`{.Agda} 是 `g`{.Agda} 的图，这由三个条件描述：

- `e'`{.Agda} 含有下标零对应的条目 `pr ∅ m`{.Agda}。
- `e`{.Agda} 的每个条目的移位都在 `e'`{.Agda} 中。
- `e'`{.Agda} 的每个条目，或是下标零对应的条目，或是 `e`{.Agda} 的某个条目的移位。

**构造** (`consAt`{.Agda}) 公式 `consAt e' m e`{.Agda} 说出这三件事，第一件用 `tag0At`{.Agda}，其余用 `shiftPairAt`{.Agda}。在量词之内，`e'`{.Agda} 与 `e`{.Agda} 的位置要加 `suc`{.Agda}。
<!--ja-->
`e`{.Agda} が `g`{.Agda} のグラフであるとき、集合 `e'`{.Agda} が `cons m g`{.Agda} のグラフであることは、次の三つの条件で記述される。

- `e'`{.Agda} は添字零の項目 `pr ∅ m`{.Agda} を含む。
- `e`{.Agda} のすべての項目の移動が `e'`{.Agda} にある。
- `e'`{.Agda} のすべての項目は、添字零の項目か、`e`{.Agda} のある項目の移動である。

**構成** (`consAt`{.Agda}) 論理式 `consAt e' m e`{.Agda} はこの三つのことを述べる。第一には `tag0At`{.Agda}、残りには `shiftPairAt`{.Agda} を使う。量化子の内側では `e'`{.Agda} と `e`{.Agda} の位置は `suc`{.Agda} だけずれる。
<!--/-->

```agda
consAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
```

<!--en-->
The three conjuncts of the formula, in order, are the clauses above. Inside the quantifiers, the new bound variable has index zero.
<!--zh-->
公式的三个合取项依次就是上面的三个子句。在量词之内，新的约束变元取索引零。
<!--ja-->
論理式の三つの連言肢は、順に上の三つの条件である。量化子の内側では、新しい束縛変数が添字零をとる。
<!--/-->

```agda
consAt e' m e =
  (∃̇∈ (var e') (tag0At zero (suc m)))
  ∧̇ ((∀̇∈ (var e) (∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero))))
  ∧̇ (∀̇∈ (var e') ((tag0At zero (suc m))
                   ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero)))))
```

<!--en-->
Every quantifier of the formula is bounded and the syntactic check applies.

**Lemma** (`Δ₀-consAt`{.Agda}) The formula `consAt e' m e`{.Agda} is Δ₀, by `checkΔ₀`{.Agda}.
<!--zh-->
这个公式的每个量词都是有界的，语法检查适用。

**引理** (`Δ₀-consAt`{.Agda}) 公式 `consAt e' m e`{.Agda} 是 Δ₀ 的，由 `checkΔ₀`{.Agda} 得出。
<!--ja-->
この論理式のすべての量化子は有界であり、構文検査が適用できる。

**補題** (`Δ₀-consAt`{.Agda}) 論理式 `consAt e' m e`{.Agda} は Δ₀ であり、`checkΔ₀`{.Agda} による。
<!--/-->

```agda
Δ₀-consAt : ∀ {n} (e' m e : Fin n) → Δ₀ (consAt e' m e)
Δ₀-consAt e' m e = checkΔ₀ (consAt e' m e) tt
```

<!--en-->
The adequacy theorem has a hypothesis: the set at `e`{.Agda} is the graph of some `g`{.Agda}. Under this hypothesis, satisfaction of `consAt e' m e`{.Agda} is the proposition that the set at `e'`{.Agda} is the graph of the extension of `g`{.Agda} by the value at `m`{.Agda}.

**Theorem** (`consAt-adequate`{.Agda}) If `⟦ var e ⟧ γ`{.Agda} equals `env g`{.Agda}, then satisfaction of `consAt e' m e`{.Agda} equals the proposition that `⟦ var e' ⟧ γ`{.Agda} equals `env (cons (⟦ var m ⟧ γ) g)`{.Agda}.
<!--zh-->
充分性定理有一个假设：位置 `e`{.Agda} 处的集合是某个 `g`{.Agda} 的图。在此假设下，`consAt e' m e`{.Agda} 的满足关系等于这样的命题：位置 `e'`{.Agda} 处的集合是 `g`{.Agda} 以位置 `m`{.Agda} 处的值扩展之后的图。

**定理** (`consAt-adequate`{.Agda}) 若 `⟦ var e ⟧ γ`{.Agda} 等于 `env g`{.Agda}，则 `consAt e' m e`{.Agda} 的满足关系等于命题「`⟦ var e' ⟧ γ`{.Agda} 等于 `env (cons (⟦ var m ⟧ γ) g)`{.Agda}」。
<!--ja-->
妥当性定理には仮定がある。位置 `e`{.Agda} の集合が、ある `g`{.Agda} のグラフであることである。この仮定の下で、`consAt e' m e`{.Agda} の充足関係は、位置 `e'`{.Agda} の集合が `g`{.Agda} を位置 `m`{.Agda} の値で拡張したもののグラフであるという命題である。

**定理** (`consAt-adequate`{.Agda}) `⟦ var e ⟧ γ`{.Agda} が `env g`{.Agda} に等しいなら、`consAt e' m e`{.Agda} の充足関係は、`⟦ var e' ⟧ γ`{.Agda} が `env (cons (⟦ var m ⟧ γ) g)`{.Agda} に等しいという命題に等しい。
<!--/-->

```agda
consAt-adequate : ∀ {n} (e' m e : Fin n) (γ : Vec V♯ n)
  {k : ℕ} (g : Fin k → V♯)
  → ⟦ var e ⟧ γ ≡ env g
```

<!--en-->
The conclusion is an equation between null propositions. Its right side is the path type from the set at `e'`{.Agda} to the graph of `cons (⟦ var m ⟧ γ) g`{.Agda}, packaged with `nullPath`{.Agda}, the proof that this path type is null.
<!--zh-->
结论是零化命题之间的等式。右边是从位置 `e'`{.Agda} 处的集合到 `cons (⟦ var m ⟧ γ) g`{.Agda} 的图的路径类型，并附上 `nullPath`{.Agda}，即这个路径类型是零化的证明。
<!--ja-->
結論は零化命題どうしの等式である。右辺は、位置 `e'`{.Agda} の集合から `cons (⟦ var m ⟧ γ) g`{.Agda} のグラフへの道の型であり、この道の型が零化であることの証明 `nullPath`{.Agda} と組にされている。
<!--/-->

```agda
  → (γ ⊨ consAt e' m e)
  ≡ (Path♯ (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g))
    , nullPath (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g)))
```

<!--en-->
**Proof** Both sides are null propositions, so by `hProp♯≡`{.Agda} we give a forward and a backward implication.
<!--zh-->
**证明** 两边都是零化命题，所以由 `hProp♯≡`{.Agda}，给出正向与反向的蕴含即可。
<!--ja-->
**証明** 両辺は零化命題なので、`hProp♯≡`{.Agda} により、順方向と逆方向の含意を与えればよい。
<!--/-->

```agda
consAt-adequate e' m e γ {k} g hE = hProp♯≡ fwd bwd
  where
```

<!--en-->
The value at `m`{.Agda} is abbreviated by `M`{.Agda}, and the value at `e`{.Agda}, which is the graph of `g`{.Agda}, by `E`{.Agda}.
<!--zh-->
位置 `m`{.Agda} 处的取值简记为 `M`{.Agda}，位置 `e`{.Agda} 处的取值 (即 `g`{.Agda} 的图) 简记为 `E`{.Agda}。
<!--ja-->
位置 `m`{.Agda} の値を `M`{.Agda}、位置 `e`{.Agda} の値を `E`{.Agda} と略記する。これは `g`{.Agda} のグラフである。
<!--/-->

```agda
  M : V♯
  M = ⟦ var m ⟧ γ
  E : V♯
  E = ⟦ var e ⟧ γ
```

<!--en-->
The value at `e'`{.Agda} is `E'`{.Agda}. The extended function is `G'`{.Agda}, whose graph is the intended value of `E'`{.Agda}.
<!--zh-->
位置 `e'`{.Agda} 处的取值记为 `E'`{.Agda}。扩展后的函数是 `G'`{.Agda}，它的图就是 `E'`{.Agda} 的预期取值。
<!--ja-->
位置 `e'`{.Agda} の値を `E'`{.Agda} と書く。拡張後の関数が `G'`{.Agda} であり、そのグラフが `E'`{.Agda} の期待される値である。
<!--/-->

```agda
  E' : V♯
  E' = ⟦ var e' ⟧ γ
  G' : Fin (suc k) → V♯
  G' = cons M g
```

<!--en-->
Shifting an entry preserves equations: if the pairs `pr a x`{.Agda} and `pr b y`{.Agda} are equal, then so are `pr (sucV a) x`{.Agda} and `pr (sucV b) y`{.Agda}. The injectivity of the pair gives the equations `a ≡ b`{.Agda} and `x ≡ y`{.Agda}, which are transported by congruence.

**Lemma** (`shift-path`{.Agda}) An equation of pairs `pr a x ≡ pr b y`{.Agda} yields the equation `pr (sucV a) x ≡ pr (sucV b) y`{.Agda}.
<!--zh-->
移位保持等式：若有序对 `pr a x`{.Agda} 与 `pr b y`{.Agda} 相等，则 `pr (sucV a) x`{.Agda} 与 `pr (sucV b) y`{.Agda} 也相等。有序对的单射性给出等式 `a ≡ b`{.Agda} 与 `x ≡ y`{.Agda}，再经同余搬运。

**引理** (`shift-path`{.Agda}) 有序对的等式 `pr a x ≡ pr b y`{.Agda} 给出等式 `pr (sucV a) x ≡ pr (sucV b) y`{.Agda}。
<!--ja-->
項目の移動は等式を保つ。対 `pr a x`{.Agda} と `pr b y`{.Agda} が等しいなら、`pr (sucV a) x`{.Agda} と `pr (sucV b) y`{.Agda} も等しい。対の単射性が等式 `a ≡ b`{.Agda} と `x ≡ y`{.Agda} を与え、それらを合同性で運ぶ。

**補題** (`shift-path`{.Agda}) 対の等式 `pr a x ≡ pr b y`{.Agda} から、等式 `pr (sucV a) x ≡ pr (sucV b) y`{.Agda} が得られる。
<!--/-->

```agda
  shift-path : {a b x y : V♯} → pr a x ≡ pr b y → pr (sucV a) x ≡ pr (sucV b) y
  shift-path {a} {b} {x} {y} e = cong₂ (λ a b → pr (sucV a) b) (p .fst) (p .snd)
    where
    p : (a ≡ b) × (x ≡ y)
    p = pr-inj e
```

<!--en-->
The forward direction has two halves, one for each inclusion of extensionality. For the inclusion into the graph of the extension, the third conjunct of the formula says that every entry `y`{.Agda} of `E'`{.Agda} is tagged by zero or is the shift of an entry of `E`{.Agda}. The function `classify`{.Agda} turns this into membership in `env G'`{.Agda}.

**Lemma** (`classify`{.Agda}) If every member `y`{.Agda} of `E'`{.Agda} satisfies `tag0At zero (suc m)`{.Agda} or has an entry of `E`{.Agda} which `shiftPairAt`{.Agda} relates to it, in the sense of the sheaf existential, then every member of `E'`{.Agda} belongs to `env G'`{.Agda}.
<!--zh-->
正向有两半，对应外延性的两个包含。对于进入扩展图的包含，公式的第三个合取项说：`E'`{.Agda} 的每个条目 `y`{.Agda}，或者标签为零，或者是 `E`{.Agda} 的某个条目的移位。函数 `classify`{.Agda} 把这一点变成属于 `env G'`{.Agda}。

**引理** (`classify`{.Agda}) 若 `E'`{.Agda} 的每个成员 `y`{.Agda} 满足 `tag0At zero (suc m)`{.Agda}，或者在层化存在量化的意义下有 `E`{.Agda} 的一个条目与它由 `shiftPairAt`{.Agda} 相联系，则 `E'`{.Agda} 的每个成员都属于 `env G'`{.Agda}。
<!--ja-->
順方向には、外延性の二つの包含に対応する二つの半分がある。拡張のグラフへの包含については、論理式の第三の連言肢が、`E'`{.Agda} のすべての項目 `y`{.Agda} は零でタグ付けされているか、`E`{.Agda} のある項目の移動であると述べる。関数 `classify`{.Agda} はこれを `env G'`{.Agda} への所属に変える。

**補題** (`classify`{.Agda}) `E'`{.Agda} のすべての成員 `y`{.Agda} が `tag0At zero (suc m)`{.Agda} を満たすか、層化存在量化の意味で `E`{.Agda} の項目で `shiftPairAt`{.Agda} により結ばれるものをもつなら、`E'`{.Agda} のすべての成員は `env G'`{.Agda} に属する。
<!--/-->

```agda
  classify : ((y : V♯) → y ∈ᵗ E'
               → ∥ ⟨ (y ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
                 ⊎ ⟨ (y ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ])
           → (y : V♯) → y ∈ᵗ E' → y ∈ᵗ env G'
```

<!--en-->
**Proof** The goal is membership in `env G'`{.Agda}, a null proposition, so `recΩ`{.Agda} eliminates each sheaf existential. In the tagged case, `tag0At-adequate`{.Agda} says that `y`{.Agda} equals `pr ∅ M`{.Agda}, and the index `lift zero`{.Agda} witnesses membership in the graph of the extension. In the shifted case, the witness `p`{.Agda} of the bounded existential belongs to `E`{.Agda}, so by the hypothesis `hE`{.Agda} it is an entry `pr (# (toℕ j)) (g j)`{.Agda}. By `shiftPairAt-adequate`{.Agda}, `p`{.Agda} equals some `pr i v`{.Agda} and `y`{.Agda} equals `pr (sucV i) v`{.Agda}. Then `shift-path`{.Agda} identifies `y`{.Agda} with the entry of `G'`{.Agda} at the index `suc j`{.Agda}.
<!--zh-->
**证明** 目标是属于 `env G'`{.Agda}，它是零化命题，所以 `recΩ`{.Agda} 可以消去每一个层化存在量化。在标签为零的情形，`tag0At-adequate`{.Agda} 说 `y`{.Agda} 等于 `pr ∅ M`{.Agda}，下标 `lift zero`{.Agda} 见证了它属于扩展的图。在移位的情形，有界存在量词的见证 `p`{.Agda} 属于 `E`{.Agda}，所以由假设 `hE`{.Agda}，它是某个条目 `pr (# (toℕ j)) (g j)`{.Agda}。由 `shiftPairAt-adequate`{.Agda}，`p`{.Agda} 等于某个 `pr i v`{.Agda}，且 `y`{.Agda} 等于 `pr (sucV i) v`{.Agda}。于是 `shift-path`{.Agda} 把 `y`{.Agda} 等同于 `G'`{.Agda} 在下标 `suc j`{.Agda} 处的条目。
<!--ja-->
**証明** 目標は `env G'`{.Agda} への所属で、これは零化命題なので、`recΩ`{.Agda} で各層化存在量化を消去できる。零でタグ付けされた場合、`tag0At-adequate`{.Agda} により `y`{.Agda} は `pr ∅ M`{.Agda} に等しく、添字 `lift zero`{.Agda} が拡張のグラフへの所属を保証する。移動の場合、有界存在量化の証人 `p`{.Agda} は `E`{.Agda} に属するので、仮定 `hE`{.Agda} によりある項目 `pr (# (toℕ j)) (g j)`{.Agda} である。`shiftPairAt-adequate`{.Agda} により、`p`{.Agda} はある `pr i v`{.Agda} に等しく、`y`{.Agda} は `pr (sucV i) v`{.Agda} に等しい。すると `shift-path`{.Agda} が `y`{.Agda} を、`G'`{.Agda} の添字 `suc j`{.Agda} での項目と同一視する。
<!--/-->

```agda
  classify h₃ y y∈E' = recΩ (y ∈ env G')
    (⊎-rec
```

<!--en-->
In the tagged case, the satisfaction `tsat`{.Agda} becomes the equation `y ≡ pr ∅ M`{.Agda} by `tag0At-adequate`{.Agda}. The pair `pr ∅ M`{.Agda} is the entry of `G'`{.Agda} at index zero, so `lift zero`{.Agda} is the required index.
<!--zh-->
在带标签的情形，满足关系 `tsat`{.Agda} 由 `tag0At-adequate`{.Agda} 变成等式 `y ≡ pr ∅ M`{.Agda}。有序对 `pr ∅ M`{.Agda} 是 `G'`{.Agda} 在下标零处的条目，所以 `lift zero`{.Agda} 就是所需的下标。
<!--ja-->
タグ付きの場合、充足関係 `tsat`{.Agda} は `tag0At-adequate`{.Agda} により等式 `y ≡ pr ∅ M`{.Agda} になる。対 `pr ∅ M`{.Agda} は添字零での `G'`{.Agda} の項目なので、`lift zero`{.Agda} が求める添字である。
<!--/-->

```agda
      (λ tsat →
        ∣ lift zero
        , sym (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (y ∷ γ)) tsat) ∣♯)
```

<!--en-->
The shifted case opens three sheaf existentials in turn. The first, `t₁`{.Agda}, is the bounded existential of the formula: a member `p`{.Agda} of `E`{.Agda}. The second, `t₂`{.Agda}, is an index `j`{.Agda} of `g`{.Agda} with `pr (# (toℕ j)) (g j) ≡ p`{.Agda}. The third, `t₃`{.Agda}, gives `i`{.Agda} and `v`{.Agda} with `p ≡ pr i v`{.Agda} and `y ≡ pr (sucV i) v`{.Agda}.
<!--zh-->
移位的情形依次展开三个层化存在量化。第一个 `t₁`{.Agda} 是公式中的有界存在量词：`E`{.Agda} 的一个成员 `p`{.Agda}。第二个 `t₂`{.Agda} 是 `g`{.Agda} 的一个下标 `j`{.Agda}，满足 `pr (# (toℕ j)) (g j) ≡ p`{.Agda}。第三个 `t₃`{.Agda} 给出 `i`{.Agda} 与 `v`{.Agda}，满足 `p ≡ pr i v`{.Agda} 与 `y ≡ pr (sucV i) v`{.Agda}。
<!--ja-->
移動の場合は、三つの層化存在量化を順に開く。第一の `t₁`{.Agda} は論理式の有界存在量化で、`E`{.Agda} の成員 `p`{.Agda} である。第二の `t₂`{.Agda} は `pr (# (toℕ j)) (g j) ≡ p`{.Agda} を満たす `g`{.Agda} の添字 `j`{.Agda} である。第三の `t₃`{.Agda} は、`p ≡ pr i v`{.Agda} と `y ≡ pr (sucV i) v`{.Agda} を満たす `i`{.Agda} と `v`{.Agda} を与える。
<!--/-->

```agda
      (λ ssat → recΩ (y ∈ env G')
        (λ t₁ → recΩ (y ∈ env G')
          (λ t₂ → recΩ (y ∈ env G')
```

<!--en-->
The index of `y`{.Agda} in `G'`{.Agda} is the successor of `j`{.Agda}. The equation first glues the two descriptions of `p`{.Agda}, as `pr i v`{.Agda} and as the entry of `g`{.Agda} at `j`{.Agda}, and shifts the result with `shift-path`{.Agda}. Since `# (suc n)`{.Agda} is `sucV (# n)`{.Agda} by definition, the shifted entry is the entry of `G'`{.Agda} at `suc j`{.Agda}. The second equation of `t₃`{.Agda} then identifies the shifted pair with `y`{.Agda}.
<!--zh-->
`y`{.Agda} 在 `G'`{.Agda} 中的下标是 `j`{.Agda} 的后继。等式先把 `p`{.Agda} 的两种描述粘合起来，即 `pr i v`{.Agda} 与 `g`{.Agda} 在 `j`{.Agda} 处的条目，再用 `shift-path`{.Agda} 把结果移位。由于 `# (suc n)`{.Agda} 按定义就是 `sucV (# n)`{.Agda}，移位后的条目就是 `G'`{.Agda} 在 `suc j`{.Agda} 处的条目。然后 `t₃`{.Agda} 的第二个等式把移位后的有序对等同于 `y`{.Agda}。
<!--ja-->
`G'`{.Agda} における `y`{.Agda} の添字は `j`{.Agda} の後者である。等式はまず `p`{.Agda} の二つの記述、すなわち `pr i v`{.Agda} と添字 `j`{.Agda} での `g`{.Agda} の項目を貼り合わせ、その結果を `shift-path`{.Agda} で移動する。`# (suc n)`{.Agda} は定義により `sucV (# n)`{.Agda} なので、移動した項目は添字 `suc j`{.Agda} での `G'`{.Agda} の項目である。続いて `t₃`{.Agda} の第二の等式が、移動した対を `y`{.Agda} と同一視する。
<!--/-->

```agda
            (λ t₃ →
                ∣ lift (suc (lower (t₂ .fst)))
                , sym (shift-path (sym (t₃ .snd .snd .fst) ∙ sym (t₂ .snd)))
                ∙ sym (t₃ .snd .snd .snd) ∣♯)
```

<!--en-->
The witness `t₃`{.Agda} comes from the satisfaction in `t₁`{.Agda}. In the environment `p ∷ y ∷ γ`{.Agda}, the formula `shiftPairAt (suc zero) zero`{.Agda} relates `y`{.Agda} to `p`{.Agda}, and `shiftPairAt-adequate`{.Agda} turns it into the sheaf existential of the two pair equations.
<!--zh-->
见证 `t₃`{.Agda} 来自 `t₁`{.Agda} 中的满足关系。在环境 `p ∷ y ∷ γ`{.Agda} 中，公式 `shiftPairAt (suc zero) zero`{.Agda} 把 `y`{.Agda} 与 `p`{.Agda} 联系起来，`shiftPairAt-adequate`{.Agda} 把它变成两个有序对等式的层化存在量化。
<!--ja-->
証人 `t₃`{.Agda} は `t₁`{.Agda} の中の充足関係から来る。環境 `p ∷ y ∷ γ`{.Agda} で、論理式 `shiftPairAt (suc zero) zero`{.Agda} は `y`{.Agda} を `p`{.Agda} と結び、`shiftPairAt-adequate`{.Agda} がそれを二つの対の等式の層化存在量化に変える。
<!--/-->

```agda
            (subst ⟨_⟩♯ (shiftPairAt-adequate (suc zero) zero (t₁ .fst ∷ y ∷ γ))
                   (t₁ .snd .snd)))
```

<!--en-->
The witness `t₂`{.Agda} comes from the membership of `p`{.Agda} in `E`{.Agda}, moved along `hE`{.Agda} to membership in `env g`{.Agda}, which is the sheaf existential of an index. The outermost argument is the third conjunct `h₃`{.Agda} applied to `y`{.Agda}.
<!--zh-->
见证 `t₂`{.Agda} 来自 `p`{.Agda} 属于 `E`{.Agda}，沿 `hE`{.Agda} 移成属于 `env g`{.Agda}，而后者正是关于下标的层化存在量化。最外层的参数是第三个合取项 `h₃`{.Agda} 在 `y`{.Agda} 处的应用。
<!--ja-->
証人 `t₂`{.Agda} は `p`{.Agda} の `E`{.Agda} への所属から来る。この所属は `hE`{.Agda} に沿って `env g`{.Agda} への所属に移され、それは添字についての層化存在量化である。最も外側の引数は、第三の連言肢 `h₃`{.Agda} を `y`{.Agda} に適用したものである。
<!--/-->

```agda
          (subst (t₁ .fst ∈ᵗ_) hE (t₁ .snd .fst)))
        ssat))
    (h₃ y y∈E')
```

<!--en-->
The other inclusion goes from the graph of the extension to `E'`{.Agda}. An entry of `env G'`{.Agda} has an index `j`{.Agda} in `Fin (suc k)`{.Agda}, and the proof proceeds by the two cases of `cons`{.Agda}.

**Lemma** (`covered`{.Agda}) If the formula provides the entry for index zero in `E'`{.Agda}, and provides in `E'` a shift of every member of `E`{.Agda}, then every member of `env G'`{.Agda} belongs to `E'`{.Agda}.
<!--zh-->
另一个包含从扩展的图进入 `E'`{.Agda}。`env G'`{.Agda} 的条目有一个 `Fin (suc k)`{.Agda} 中的下标 `j`{.Agda}，证明按 `cons`{.Agda} 的两种情形进行。

**引理** (`covered`{.Agda}) 若公式在 `E'`{.Agda} 中提供了下标零的条目，并且对 `E`{.Agda} 的每个成员在 `E'`{.Agda} 中提供了它的移位，则 `env G'`{.Agda} 的每个成员都属于 `E'`{.Agda}。
<!--ja-->
もう一方の包含は、拡張のグラフから `E'`{.Agda} へ向かう。`env G'`{.Agda} の項目は `Fin (suc k)`{.Agda} の添字 `j`{.Agda} をもち、証明は `cons`{.Agda} の二つの場合に従って進む。

**補題** (`covered`{.Agda}) 論理式が `E'`{.Agda} の中に添字零の項目を与え、`E`{.Agda} のすべての成員の移動を `E'`{.Agda} の中に与えるなら、`env G'`{.Agda} のすべての成員は `E'`{.Agda} に属する。
<!--/-->

```agda
  covered : ⟨ γ ⊨ ∃̇∈ (var e') (tag0At zero (suc m)) ⟩♯
          → ((p : V♯) → p ∈ᵗ E
              → ⟨ (p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)) ⟩♯)
          → (y : V♯) → y ∈ᵗ env G' → y ∈ᵗ E'
```

<!--en-->
**Proof** The membership of `y`{.Agda} in `env G'`{.Agda} is a sheaf existential, and the goal is membership in `E'`{.Agda}, so `recΩ`{.Agda} gives an index `j`{.Agda} with `pr (# (toℕ j)) (G' j) ≡ y`{.Agda}. The local function `byKey`{.Agda} handles it.
<!--zh-->
**证明** `y`{.Agda} 属于 `env G'`{.Agda} 是层化存在量化，而目标是属于 `E'`{.Agda}，所以 `recΩ`{.Agda} 给出下标 `j`{.Agda}，使 `pr (# (toℕ j)) (G' j) ≡ y`{.Agda}。局部函数 `byKey`{.Agda} 处理这个下标。
<!--ja-->
**証明** `y`{.Agda} が `env G'`{.Agda} に属することは層化存在量化であり、目標は `E'`{.Agda} への所属なので、`recΩ`{.Agda} は `pr (# (toℕ j)) (G' j) ≡ y`{.Agda} を満たす添字 `j`{.Agda} を与える。局所関数 `byKey`{.Agda} がそれを処理する。
<!--/-->

```agda
  covered h₁ h₂ y y∈G' = recΩ (y ∈ E')
    (λ t → byKey (lower (t .fst)) (t .snd))
    y∈G'
    where
```

<!--en-->
The function `byKey`{.Agda} takes the index and the equation to `y`{.Agda}.
<!--zh-->
函数 `byKey`{.Agda} 接受下标以及通向 `y`{.Agda} 的等式。
<!--ja-->
関数 `byKey`{.Agda} は、添字と `y`{.Agda} への等式を受け取る。
<!--/-->

```agda
    byKey : (j : Fin (suc k)) → pr (# (toℕ j)) (G' j) ≡ y → y ∈ᵗ E'
```

<!--en-->
At index zero, the entry is `pr ∅ M`{.Agda}. The first conjunct `h₁`{.Agda} supplies a member of `E'`{.Agda} that `tag0At-adequate`{.Agda} identifies with this pair, so `y`{.Agda} belongs to `E'`{.Agda}.
<!--zh-->
在下标零处，条目是 `pr ∅ M`{.Agda}。第一个合取项 `h₁`{.Agda} 提供 `E'`{.Agda} 的一个成员，由 `tag0At-adequate`{.Agda} 它等同于这个有序对，所以 `y`{.Agda} 属于 `E'`{.Agda}。
<!--ja-->
添字零では、項目は `pr ∅ M`{.Agda} である。第一の連言肢 `h₁`{.Agda} が `E'`{.Agda} の成員を与え、`tag0At-adequate`{.Agda} がそれをこの対と同一視するので、`y`{.Agda} は `E'`{.Agda} に属する。
<!--/-->

```agda
    byKey zero eq = recΩ (y ∈ E')
      (λ t →
```

<!--en-->
The witness `t`{.Agda} supplied by `h₁`{.Agda} is a member of `E'`{.Agda} together with the satisfaction of its tag. By `tag0At-adequate`{.Agda} that member equals `pr ∅ M`{.Agda}, and `eq`{.Agda} continues the path to `y`{.Agda}. The membership of the witness in `E'`{.Agda} is transported along the composite.
<!--zh-->
`h₁`{.Agda} 提供的见证 `t`{.Agda} 是 `E'`{.Agda} 的一个成员，连同它的标签的满足关系。由 `tag0At-adequate`{.Agda}，这个成员等于 `pr ∅ M`{.Agda}，`eq`{.Agda} 再把路径延伸到 `y`{.Agda}。见证属于 `E'`{.Agda} 的证明沿这条复合路径搬运。
<!--ja-->
`h₁`{.Agda} が与える証人 `t`{.Agda} は、`E'`{.Agda} の成員とそのタグの充足関係の組である。`tag0At-adequate`{.Agda} によりその成員は `pr ∅ M`{.Agda} に等しく、`eq`{.Agda} が道を `y`{.Agda} まで延ばす。証人の `E'`{.Agda} への所属は、この合成に沿って運ばれる。
<!--/-->

```agda
        subst (_∈ᵗ E')
          (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (t .fst ∷ γ)) (t .snd .snd) ∙ eq)
          (t .snd .fst))
      h₁
```

<!--en-->
At index `suc i₀`{.Agda}, the entry is the shift of the entry `pr (# (toℕ i₀)) (g i₀)`{.Agda} of `E`{.Agda}, which belongs to `E`{.Agda} by `hE`{.Agda}. The second conjunct `h₂`{.Agda} gives a member of `E'`{.Agda} related to it by `shiftPairAt`{.Agda}. By `shiftPairAt-adequate`{.Agda} and `shift-path`{.Agda}, this member equals `y`{.Agda}.
<!--zh-->
在下标 `suc i₀`{.Agda} 处，条目是 `E`{.Agda} 的条目 `pr (# (toℕ i₀)) (g i₀)`{.Agda} 的移位，这个条目由 `hE`{.Agda} 属于 `E`{.Agda}。第二个合取项 `h₂`{.Agda} 给出 `E'`{.Agda} 的一个由 `shiftPairAt`{.Agda} 与它相联系的成员。由 `shiftPairAt-adequate`{.Agda} 与 `shift-path`{.Agda}，这个成员等于 `y`{.Agda}。
<!--ja-->
添字 `suc i₀`{.Agda} では、項目は `E`{.Agda} の項目 `pr (# (toℕ i₀)) (g i₀)`{.Agda} の移動であり、その項目は `hE`{.Agda} により `E`{.Agda} に属する。第二の連言肢 `h₂`{.Agda} は、`shiftPairAt`{.Agda} によりそれと結ばれる `E'`{.Agda} の成員を与える。`shiftPairAt-adequate`{.Agda} と `shift-path`{.Agda} により、この成員は `y`{.Agda} に等しい。
<!--/-->

```agda
    byKey (suc i₀) eq = recΩ (y ∈ E')
      (λ t₁ → recΩ (y ∈ E')
        (λ t₂ →
```

<!--en-->
The witness `t₁`{.Agda} is a member `x`{.Agda} of `E'`{.Agda} with the satisfaction of the shift relation, and `t₂`{.Agda} gives `a`{.Agda} and `b`{.Agda} with `pr (# (toℕ i₀)) (g i₀) ≡ pr a b`{.Agda} and `x ≡ pr (sucV a) b`{.Agda}. The path from `x`{.Agda} to `y`{.Agda} has three steps: the second equation of `t₂`{.Agda}, the shift of the first equation by `shift-path`{.Agda}, and `eq`{.Agda}.
<!--zh-->
见证 `t₁`{.Agda} 是 `E'`{.Agda} 的成员 `x`{.Agda} 连同移位关系的满足关系，`t₂`{.Agda} 给出 `a`{.Agda} 与 `b`{.Agda}，满足 `pr (# (toℕ i₀)) (g i₀) ≡ pr a b`{.Agda} 与 `x ≡ pr (sucV a) b`{.Agda}。从 `x`{.Agda} 到 `y`{.Agda} 的路径分三步：`t₂`{.Agda} 的第二个等式，用 `shift-path`{.Agda} 移位后的第一个等式，以及 `eq`{.Agda}。
<!--ja-->
証人 `t₁`{.Agda} は `E'`{.Agda} の成員 `x`{.Agda} と移動関係の充足関係の組であり、`t₂`{.Agda} は `pr (# (toℕ i₀)) (g i₀) ≡ pr a b`{.Agda} と `x ≡ pr (sucV a) b`{.Agda} を満たす `a`{.Agda} と `b`{.Agda} を与える。`x`{.Agda} から `y`{.Agda} への道は三段からなる。`t₂`{.Agda} の第二の等式、`shift-path`{.Agda} で移動した第一の等式、そして `eq`{.Agda} である。
<!--/-->

```agda
          subst (_∈ᵗ E')
            (t₂ .snd .snd .snd
             ∙ shift-path (sym (t₂ .snd .snd .fst))
             ∙ eq)
            (t₁ .snd .fst))
```

<!--en-->
The witness `t₂`{.Agda} is obtained from the satisfaction in `t₁`{.Agda}. In the environment `x ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ`{.Agda}, the formula `shiftPairAt zero (suc zero)`{.Agda} says that `x`{.Agda} is the shift of the old entry, and `shiftPairAt-adequate`{.Agda} unfolds this into the two pair equations.
<!--zh-->
见证 `t₂`{.Agda} 由 `t₁`{.Agda} 中的满足关系得到。在环境 `x ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ`{.Agda} 中，公式 `shiftPairAt zero (suc zero)`{.Agda} 说 `x`{.Agda} 是旧条目的移位，`shiftPairAt-adequate`{.Agda} 把它展开成两个有序对等式。
<!--ja-->
証人 `t₂`{.Agda} は `t₁`{.Agda} の中の充足関係から得られる。環境 `x ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ`{.Agda} で、論理式 `shiftPairAt zero (suc zero)`{.Agda} は `x`{.Agda} が古い項目の移動であることを述べ、`shiftPairAt-adequate`{.Agda} がこれを二つの対の等式に展開する。
<!--/-->

```agda
        (subst ⟨_⟩♯
          (shiftPairAt-adequate zero (suc zero) (t₁ .fst ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ))
          (t₁ .snd .snd)))
```

<!--en-->
The witness `t₁`{.Agda} itself is the second conjunct `h₂`{.Agda} applied to the old entry `pr (# (toℕ i₀)) (g i₀)`{.Agda}. Its membership in `E`{.Agda} is the index `lift i₀`{.Agda} of `env g`{.Agda}, moved to `E`{.Agda} along `hE`{.Agda}.
<!--zh-->
见证 `t₁`{.Agda} 本身是第二个合取项 `h₂`{.Agda} 在旧条目 `pr (# (toℕ i₀)) (g i₀)`{.Agda} 处的应用。旧条目属于 `E`{.Agda}，是因为下标 `lift i₀`{.Agda} 见证它属于 `env g`{.Agda}，再沿 `hE`{.Agda} 移到 `E`{.Agda}。
<!--ja-->
証人 `t₁`{.Agda} 自身は、第二の連言肢 `h₂`{.Agda} を古い項目 `pr (# (toℕ i₀)) (g i₀)`{.Agda} に適用したものである。古い項目が `E`{.Agda} に属するのは、添字 `lift i₀`{.Agda} が `env g`{.Agda} への所属を保証し、それを `hE`{.Agda} に沿って `E`{.Agda} へ移すからである。
<!--/-->

```agda
      (h₂ (pr (# (toℕ i₀)) (g i₀))
          (subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE) ∣ lift i₀ , refl ∣♯))
```

<!--en-->
Extensionality combines the two inclusions. The third conjunct of satisfaction is the hypothesis of `classify`{.Agda}, and the first two conjuncts are the hypotheses of `covered`{.Agda}.
<!--zh-->
外延性把两个包含合起来。满足关系的第三个合取项是 `classify`{.Agda} 的假设，前两个合取项是 `covered`{.Agda} 的假设。
<!--ja-->
外延性が二つの包含を結ぶ。充足関係の第三の連言肢は `classify`{.Agda} の仮定であり、最初の二つの連言肢は `covered`{.Agda} の仮定である。
<!--/-->

```agda
  fwd : ⟨ γ ⊨ consAt e' m e ⟩♯ → E' ≡ env G'
  fwd h = extensionality E' (env G') (classify (h .snd .snd)) (covered (h .fst) (h .snd .fst))
```

<!--en-->
For the backward direction, suppose that `E'`{.Agda} equals `env G'`{.Agda}. The proof must supply a witness for each of the three conjuncts of the formula. The conjuncts use the following entries.

- The tagged entry `pr (# 0) M`{.Agda} belongs to `E'`{.Agda} through the index `lift zero`{.Agda}, and it satisfies `tag0At`{.Agda} by `tag0At-adequate`{.Agda}.
- For an entry `p`{.Agda} of `E`{.Agda} with index `lower (t .fst)`{.Agda}, the witness is the entry of `E'`{.Agda} at the successor index, and `shiftPairAt-adequate`{.Agda} certifies the relation with the pair `# (toℕ (lower (t .fst))) , g (lower (t .fst))`{.Agda}.
- For an entry of `E'`{.Agda}, the local function `byKey'`{.Agda} considers its index: zero gives the tagged alternative, and a successor index gives the shift of an entry of `E`{.Agda}.

**Lemma** (`byKey'`{.Agda}) An entry `p'`{.Agda} of `E'`{.Agda} with index `j`{.Agda} satisfies `tag0At`{.Agda} or is the shift of an entry of `E`{.Agda}, in the sense of the sheaf existential.
<!--zh-->
反向时，设 `E'`{.Agda} 等于 `env G'`{.Agda}。证明要为公式的三个合取项各给出一个见证，用到的条目如下。

- 带标签的条目 `pr (# 0) M`{.Agda} 经下标 `lift zero`{.Agda} 属于 `E'`{.Agda}，并由 `tag0At-adequate`{.Agda} 满足 `tag0At`{.Agda}。
- 对 `E`{.Agda} 的条目 `p`{.Agda}，其下标为 `lower (t .fst)`{.Agda}，见证是 `E'`{.Agda} 在后继下标处的条目，而 `shiftPairAt-adequate`{.Agda} 以有序对 `# (toℕ (lower (t .fst))) , g (lower (t .fst))`{.Agda} 担保这个关系。
- 对 `E'`{.Agda} 的条目，局部函数 `byKey'`{.Agda} 考察它的下标：下标为零给出带标签的选项，后继下标给出 `E`{.Agda} 某个条目的移位。

**引理** (`byKey'`{.Agda}) `E'`{.Agda} 中下标为 `j`{.Agda} 的条目 `p'`{.Agda}，或者满足 `tag0At`{.Agda}，或者在层化存在量化的意义下是 `E`{.Agda} 某个条目的移位。
<!--ja-->
逆方向では、`E'`{.Agda} が `env G'`{.Agda} に等しいとする。証明は、論理式の三つの連言肢のそれぞれに証人を与えなければならない。用いる項目は次のとおりである。

- タグ付き項目 `pr (# 0) M`{.Agda} は添字 `lift zero`{.Agda} を通して `E'`{.Agda} に属し、`tag0At-adequate`{.Agda} により `tag0At`{.Agda} を満たす。
- 添字が `lower (t .fst)`{.Agda} である `E`{.Agda} の項目 `p`{.Agda} に対しては、証人は後者の添字での `E'`{.Agda} の項目であり、`shiftPairAt-adequate`{.Agda} が対 `# (toℕ (lower (t .fst))) , g (lower (t .fst))`{.Agda} によってこの関係を保証する。
- `E'`{.Agda} の項目に対しては、局所関数 `byKey'`{.Agda} がその添字を調べる。零ならタグ付きの選択肢が、後者の添字なら `E`{.Agda} のある項目の移動が得られる。

**補題** (`byKey'`{.Agda}) 添字が `j`{.Agda} である `E'`{.Agda} の項目 `p'`{.Agda} は、`tag0At`{.Agda} を満たすか、層化存在量化の意味で `E`{.Agda} のある項目の移動である。
<!--/-->

```agda
  bwd : E' ≡ env G' → ⟨ γ ⊨ consAt e' m e ⟩♯
  bwd e'eq =
```

<!--en-->
The first conjunct needs a member of `E'`{.Agda} tagged by zero. The entry `pr (# 0) M`{.Agda} belongs to `env G'`{.Agda} with index `lift zero`{.Agda}, hence to `E'`{.Agda} along `e'eq`{.Agda}, and its tag holds by `refl`{.Agda} through `tag0At-adequate`{.Agda}.
<!--zh-->
第一个合取项需要 `E'`{.Agda} 中一个标签为零的成员。条目 `pr (# 0) M`{.Agda} 以下标 `lift zero`{.Agda} 属于 `env G'`{.Agda}，从而沿 `e'eq`{.Agda} 属于 `E'`{.Agda}，它的标签经 `tag0At-adequate`{.Agda} 由 `refl`{.Agda} 成立。
<!--ja-->
第一の連言肢には、零でタグ付けされた `E'`{.Agda} の成員が必要である。項目 `pr (# 0) M`{.Agda} は添字 `lift zero`{.Agda} で `env G'`{.Agda} に属し、したがって `e'eq`{.Agda} に沿って `E'`{.Agda} に属する。そのタグは `tag0At-adequate`{.Agda} を通して `refl`{.Agda} により成り立つ。
<!--/-->

```agda
      ∣ pr (# 0) M
      , subst (pr (# 0) M ∈ᵗ_) (sym e'eq) ∣ lift zero , refl ∣♯
      , subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (pr (# 0) M ∷ γ))) refl ∣♯
```

<!--en-->
The second conjunct ranges over the members `p`{.Agda} of `E`{.Agda}. The goal is a satisfaction, which is a null proposition, so `recΩ`{.Agda} may extract from the membership of `p`{.Agda} in `env g`{.Agda} an index `j`{.Agda} with `pr (# (toℕ j)) (g j) ≡ p`{.Agda}.
<!--zh-->
第二个合取项遍历 `E`{.Agda} 的成员 `p`{.Agda}。目标是满足关系，它是零化命题，所以 `recΩ`{.Agda} 可以从 `p`{.Agda} 属于 `env g`{.Agda} 中取出下标 `j`{.Agda}，使 `pr (# (toℕ j)) (g j) ≡ p`{.Agda}。
<!--ja-->
第二の連言肢は `E`{.Agda} の成員 `p`{.Agda} を動く。目標は充足関係であり零化命題なので、`recΩ`{.Agda} は `p`{.Agda} の `env g`{.Agda} への所属から、`pr (# (toℕ j)) (g j) ≡ p`{.Agda} を満たす添字 `j`{.Agda} を取り出せる。
<!--/-->

```agda
    , (λ p p∈E → recΩ ((p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)))
        (λ t →
```

<!--en-->
The witness in `E'`{.Agda} is the entry of `G'`{.Agda} at the successor index `suc j`{.Agda}. It belongs to `env G'`{.Agda} by that index, and to `E'`{.Agda} along `e'eq`{.Agda}.
<!--zh-->
`E'`{.Agda} 中的见证是 `G'`{.Agda} 在后继下标 `suc j`{.Agda} 处的条目。它以这个下标属于 `env G'`{.Agda}，并沿 `e'eq`{.Agda} 属于 `E'`{.Agda}。
<!--ja-->
`E'`{.Agda} の中の証人は、後者の添字 `suc j`{.Agda} での `G'`{.Agda} の項目である。それはこの添字で `env G'`{.Agda} に属し、`e'eq`{.Agda} に沿って `E'`{.Agda} に属する。
<!--/-->

```agda
          ∣ pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst)))
          , subst (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∈ᵗ_)
              (sym e'eq) ∣ lift (suc (lower (t .fst))) , refl ∣♯
```

<!--en-->
The shift relation is again produced from adequacy read backwards, with `a`{.Agda} defined as `# (toℕ j)`{.Agda} and `b`{.Agda} as `g j`{.Agda}. The first equation is `p ≡ pr a b`{.Agda}, which is the reverse of the index equation. The second holds by `refl`{.Agda}, because the entry at `suc j`{.Agda} is `pr (sucV a) b`{.Agda} by the definition of `#_`{.Agda}.
<!--zh-->
移位关系同样由倒着读的充分性定理产生，其中 `a`{.Agda} 定义为 `# (toℕ j)`{.Agda}，`b`{.Agda} 定义为 `g j`{.Agda}。第一个等式 `p ≡ pr a b`{.Agda} 是下标等式的反向。第二个由 `refl`{.Agda} 成立，因为按 `#_`{.Agda} 的定义，`suc j`{.Agda} 处的条目就是 `pr (sucV a) b`{.Agda}。
<!--ja-->
移動関係はここでも逆向きに読んだ妥当性定理から作られ、`a`{.Agda} を `# (toℕ j)`{.Agda}、`b`{.Agda} を `g j`{.Agda} とする。第一の等式 `p ≡ pr a b`{.Agda} は添字の等式を逆にしたものである。第二の等式は `refl`{.Agda} で成り立つ。`#_`{.Agda} の定義により、`suc j`{.Agda} での項目はちょうど `pr (sucV a) b`{.Agda} だからである。
<!--/-->

```agda
          , subst ⟨_⟩♯
              (sym (shiftPairAt-adequate zero (suc zero)
                (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∷ p ∷ γ)))
              ∣ # (toℕ (lower (t .fst))) , g (lower (t .fst)) , sym (t .snd) , refl ∣♯ ∣♯)
        (subst (p ∈ᵗ_) hE p∈E))
```

<!--en-->
The third conjunct ranges over the members `p'`{.Agda} of `E'`{.Agda}. Along `e'eq`{.Agda} each is a member of `env G'`{.Agda}, so `recΩ`{.Agda} extracts its index, and `byKey'`{.Agda} decides the alternative from that index.
<!--zh-->
第三个合取项遍历 `E'`{.Agda} 的成员 `p'`{.Agda}。沿 `e'eq`{.Agda}，每个这样的成员都属于 `env G'`{.Agda}，所以 `recΩ`{.Agda} 取出它的下标，再由 `byKey'`{.Agda} 根据这个下标决定取哪个选项。
<!--ja-->
第三の連言肢は `E'`{.Agda} の成員 `p'`{.Agda} を動く。`e'eq`{.Agda} に沿ってそれぞれは `env G'`{.Agda} の成員なので、`recΩ`{.Agda} がその添字を取り出し、`byKey'`{.Agda} がその添字から選択肢を決める。
<!--/-->

```agda
    , (λ p' p'∈E' → recΩ ((p' ∷ γ) ⊨ (tag0At zero (suc m)
                          ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero))))
        (λ t → byKey' p' (lower (t .fst)) (t .snd))
        (subst (p' ∈ᵗ_) e'eq p'∈E'))
    where
```

<!--en-->
The remaining local function `byKey'`{.Agda} has the following statement.
<!--zh-->
剩下的局部函数 `byKey'`{.Agda} 的陈述如下。
<!--ja-->
残りの局所関数 `byKey'`{.Agda} の主張は次のとおりである。
<!--/-->

```agda
    byKey' : (p' : V♯) (j : Fin (suc k))
           → pr (# (toℕ j)) (G' j) ≡ p'
           → ∥ ⟨ (p' ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
             ⊎ ⟨ (p' ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
At index zero, the entry is the tagged pair, and the left alternative follows from `tag0At-adequate`{.Agda}.
<!--zh-->
在下标零处，条目是带标签的有序对，左选项由 `tag0At-adequate`{.Agda} 得出。
<!--ja-->
添字零では、項目はタグ付きの対であり、左の選択肢は `tag0At-adequate`{.Agda} から従う。
<!--/-->

```agda
    byKey' p' zero eq =
      ∣ inl (subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (p' ∷ γ))) (sym eq)) ∣♯
```

<!--en-->
At `suc i₀`{.Agda}, the entry is the shift of the pair `pr (# (toℕ i₀)) (g i₀)`{.Agda}, which belongs to `E`{.Agda} by `hE`{.Agda} and is related to `p'`{.Agda} by `shiftPairAt-adequate`{.Agda}. This is the right alternative.
<!--zh-->
在 `suc i₀`{.Agda} 处，条目是有序对 `pr (# (toℕ i₀)) (g i₀)`{.Agda} 的移位，这个有序对由 `hE`{.Agda} 属于 `E`{.Agda}，并由 `shiftPairAt-adequate`{.Agda} 与 `p'`{.Agda} 相联系。这是右选项。
<!--ja-->
`suc i₀`{.Agda} では、項目は対 `pr (# (toℕ i₀)) (g i₀)`{.Agda} の移動であり、その対は `hE`{.Agda} により `E`{.Agda} に属し、`shiftPairAt-adequate`{.Agda} により `p'`{.Agda} と結ばれる。これが右の選択肢である。
<!--/-->

```agda
    byKey' p' (suc i₀) eq =
      ∣ inr ∣ pr (# (toℕ i₀)) (g i₀)
            , subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE)
                ∣ lift i₀ , refl ∣♯
```

<!--en-->
The relation between `p'`{.Agda} and the old entry is certified as in `bwd`{.Agda}: the old entry is `pr (# (toℕ i₀)) (g i₀)`{.Agda} by `refl`{.Agda}, and `p'`{.Agda} is its shift by the reversed index equation `sym eq`{.Agda}.
<!--zh-->
`p'`{.Agda} 与旧条目之间的关系按与 `bwd`{.Agda} 中相同的方式担保：旧条目由 `refl`{.Agda} 就是 `pr (# (toℕ i₀)) (g i₀)`{.Agda}，而 `p'`{.Agda} 由反向的下标等式 `sym eq`{.Agda} 是它的移位。
<!--ja-->
`p'`{.Agda} と古い項目との関係は `bwd`{.Agda} と同じように保証される。古い項目は `refl`{.Agda} によって `pr (# (toℕ i₀)) (g i₀)`{.Agda} であり、`p'`{.Agda} は逆にした添字の等式 `sym eq`{.Agda} によってその移動である。
<!--/-->

```agda
            , subst ⟨_⟩♯
                (sym (shiftPairAt-adequate (suc zero) zero
                  (pr (# (toℕ i₀)) (g i₀) ∷ p' ∷ γ)))
                ∣ # (toℕ i₀) , g i₀ , refl , sym eq ∣♯ ∣♯ ∣♯
```
