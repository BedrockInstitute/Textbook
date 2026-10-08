```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Numerals in a successor-closed ordinal stage
<!--zh-->
# 对后继封闭的序数层中的数码
<!--ja-->
# 後者演算について閉じた順序数段階の数項
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves that, for an ordinal that contains the empty set and is closed under successors, every finite von Neumann numeral lies in the stage of the constructible hierarchy indexed by that ordinal. The argument is first carried out for any monotone family of stages (`BoundOver`{.Agda}) and then specialized to the constructible hierarchy, where `numeralL`{.Agda} gives the numerals of the model. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明：对于包含空集且对后继封闭的序数，每个有穷冯·诺伊曼数码都属于可构造层级中以该序数为索引的[层]{.term-ref #stage}。论证先对任意单调的[层]{.term-ref #stage}族进行 (`BoundOver`{.Agda})，再特化到可构造层级，其中 `numeralL`{.Agda} 给出模型中的数码。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、空集合を含み後者演算について閉じた順序数に対して、すべての有限なフォン・ノイマン数項が、その順序数で添字づけられた構成可能階層の段階に属することを証明する。議論はまず任意の単調な段階の族について行い (`BoundOver`{.Agda})、その後に構成可能階層へ特殊化する。そこでは `numeralL`{.Agda} がモデルの数項を与える。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.NumeralBound {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; #_; sucV )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( IsOrd; Lset; Lset-mono )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( numeralL; numeralL-fst )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( numeral-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset-suc )
```

<!--en-->
## Membership in the hierarchy

The bounds proved here are memberships of numerals in stages, so we first fix how membership is written. The structure `𝒮ᵥ`{.Agda} gives the hierarchy `V♯`{.Agda} a membership relation whose truth values are null propositions. Opening the structure names its carrier `S`{.Agda}. Viewing its truth values through `sheafTruth V♯`{.Agda} gives the relation `_∈ᵗ_`{.Agda}, where `x ∈ᵗ y`{.Agda} is the underlying type of the truth value of `x`{.Agda} belongs to `y`{.Agda}.
<!--zh-->
## [层级]{.term-ref #hierarchy}中的成员关系

本章证明的界都是数码属于某一[层]{.term-ref #stage}，所以先固定成员关系的写法。结构 `𝒮ᵥ`{.Agda} 为[层级]{.term-ref #hierarchy} `V♯`{.Agda} 提供取值于零化命题的成员关系。打开该结构就得到它的载体 `S`{.Agda}。经 `sheafTruth V♯`{.Agda} 来看它的真值，就得到关系 `_∈ᵗ_`{.Agda}，其中 `x ∈ᵗ y`{.Agda} 是「`x`{.Agda} 属于 `y`{.Agda}」这一真值的底层类型。
<!--ja-->
## 階層における帰属関係

本章で示す上界はどれも数項がある段階に属するという主張なので、まず帰属関係の書き方を定める。構造 `𝒮ᵥ`{.Agda} は階層 `V♯`{.Agda} に、零化命題に値をとる帰属関係を与える。この構造を開くと台 `S`{.Agda} が得られる。その真理値を `sheafTruth V♯`{.Agda} を通して見ると関係 `_∈ᵗ_`{.Agda} が得られ、`x ∈ᵗ y`{.Agda} は「`x`{.Agda} は `y`{.Agda} に属する」という真理値の基礎型である。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
## A bound for monotone families of stages

Let `lam`{.Agda} be an ordinal that contains `∅`{.Agda} and is closed under successors. For a family of stages `T`{.Agda} with two properties, every finite von Neumann numeral `# k`{.Agda} lies in `T lam`{.Agda}. The proof has two halves. Induction on `k`{.Agda} puts `# k`{.Agda} in `lam`{.Agda}, using only the two closure facts. To pass from the index to the stage, note that a numeral is an ordinal, so it lies in the stage indexed by its own successor; monotonicity of `T`{.Agda} then carries that membership up to `T lam`{.Agda}, because the successor of `# k`{.Agda} lies in `lam`{.Agda}.

The module below fixes the family `T`{.Agda} and the two properties. The first, `T-mono`{.Agda}, says that if `β ∈ᵗ α`{.Agda}, every member of `T β`{.Agda} is a member of `T α`{.Agda}. The second, `T-ord`{.Agda}, says that an ordinal `δ`{.Agda} belongs to `T (sucV δ)`{.Agda}. The remaining parameters describe the index: a set `lam`{.Agda}, a certificate `ordλ`{.Agda} that it is an ordinal, its closure `succλ`{.Agda} under `sucV`{.Agda}, and the membership `∅∈λ`{.Agda}. The two lemmas below do not consume `ordλ`{.Agda}; it is carried for the instances that need it.
<!--zh-->
## 单调[层]{.term-ref #stage}族的界

设 `lam`{.Agda} 是包含 `∅`{.Agda} 且对后继封闭的序数。对于满足两条性质的[层]{.term-ref #stage}族 `T`{.Agda}，每个有穷冯·诺伊曼数码 `# k`{.Agda} 都属于 `T lam`{.Agda}。证明分两半。对 `k`{.Agda} 归纳，只用两条封闭性，把 `# k`{.Agda} 放入 `lam`{.Agda}。要从指标走到[层]{.term-ref #stage}：数码是序数，所以它属于以自身后继为指标的[层]{.term-ref #stage}；又因为 `# k`{.Agda} 的后继属于 `lam`{.Agda}，`T`{.Agda} 的单调性便把这一成员关系提升到 `T lam`{.Agda}。

下面的模块固定[层]{.term-ref #stage}族 `T`{.Agda} 和这两条性质。第一条 `T-mono`{.Agda} 说：若 `β ∈ᵗ α`{.Agda}，则 `T β`{.Agda} 的每个成员都是 `T α`{.Agda} 的成员。第二条 `T-ord`{.Agda} 说：序数 `δ`{.Agda} 属于 `T (sucV δ)`{.Agda}。其余参数刻画指标：集合 `lam`{.Agda}、它是序数的证书 `ordλ`{.Agda}、它对 `sucV`{.Agda} 的封闭性 `succλ`{.Agda}，以及成员关系 `∅∈λ`{.Agda}。下面的两个引理并不消耗 `ordλ`{.Agda}；保留它是为了需要它的实例。
<!--ja-->
## 単調な段階の族に対する上界

`lam`{.Agda} を `∅`{.Agda} を含み後者演算について閉じた順序数とする。二つの性質をもつ段階の族 `T`{.Agda} に対して、有限のフォン・ノイマン数項 `# k`{.Agda} はすべて `T lam`{.Agda} に属する。証明は二つの半分からなる。`k`{.Agda} についての帰納法により、二つの閉包の事実だけを用いて `# k`{.Agda} を `lam`{.Agda} に入れる。添字から段階へ移るには、数項が順序数であることから、それが自身の後者を添字とする段階に属することを使う。`# k`{.Agda} の後者は `lam`{.Agda} に属するので、`T`{.Agda} の単調性がその所属を `T lam`{.Agda} まで引き上げる。

次のモジュールは族 `T`{.Agda} と二つの性質を固定する。第一の `T-mono`{.Agda} は、`β ∈ᵗ α`{.Agda} ならば `T β`{.Agda} の各成員が `T α`{.Agda} の成員であることを述べる。第二の `T-ord`{.Agda} は、順序数 `δ`{.Agda} が `T (sucV δ)`{.Agda} に属することを述べる。残りのパラメータは添字を記述する。集合 `lam`{.Agda}、それが順序数であることの証明書 `ordλ`{.Agda}、`sucV`{.Agda} についての閉包 `succλ`{.Agda}、所属 `∅∈λ`{.Agda} である。以下の二つの補題は `ordλ`{.Agda} を消費しない。これはそれを必要とする実例のために持ち回られる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module BoundOver
  (T : S → S)
  (T-mono : {α β : S} → β ∈ᵗ α → {x : S} → x ∈ᵗ T β → x ∈ᵗ T α)
  (T-ord : (δ : S) → IsOrd δ → δ ∈ᵗ T (sucV δ))
  (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`#∈λ`{.Agda}) Every numeral belongs to `lam`{.Agda}.
<!--zh-->
**引理** (`#∈λ`{.Agda}) 每个数码都属于 `lam`{.Agda}。
<!--ja-->
**補題** (`#∈λ`{.Agda}) どの数項も `lam`{.Agda} に属する。
<!--/-->

```agda
  #∈λ : (k : ℕ) → (# k) ∈ᵗ lam
```

<!--en-->
**Proof** Induct on `k`{.Agda}. At zero, `# 0`{.Agda} is `∅`{.Agda}, so the hypothesis `∅∈λ`{.Agda} is the answer. At `suc k`{.Agda}, the numeral `# (suc k)`{.Agda} is `sucV (# k)`{.Agda} by definition, so `succλ`{.Agda} applied to `# k`{.Agda} and the induction hypothesis `#∈λ k`{.Agda} gives the goal. Each numeral costs one use of the closure of `lam`{.Agda}.
<!--zh-->
**证明** 对 `k`{.Agda} 归纳。在零处，`# 0`{.Agda} 就是 `∅`{.Agda}，所以假设 `∅∈λ`{.Agda} 即是答案。在 `suc k`{.Agda} 处，数码 `# (suc k)`{.Agda} 按定义就是 `sucV (# k)`{.Agda}，所以把 `succλ`{.Agda} 作用于 `# k`{.Agda} 和归纳假设 `#∈λ k`{.Agda} 即得目标。每个数码恰好用一次 `lam`{.Agda} 的封闭性。
<!--ja-->
**証明** `k`{.Agda} についての帰納法による。零では、`# 0`{.Agda} が `∅`{.Agda} そのものなので、仮定 `∅∈λ`{.Agda} が答えである。`suc k`{.Agda} では、数項 `# (suc k)`{.Agda} は定義により `sucV (# k)`{.Agda} であるから、`succλ`{.Agda} を `# k`{.Agda} と帰納法の仮定 `#∈λ k`{.Agda} に適用すれば目標が得られる。各数項は `lam`{.Agda} の閉包を一度だけ使う。
<!--/-->

```agda
  #∈λ 0    = ∅∈λ
  #∈λ (suc k) = succλ (# k) (#∈λ k)
```

<!--en-->
**Lemma** (`#∈Tλ`{.Agda}) Every numeral belongs to the stage `T lam`{.Agda}.
<!--zh-->
**引理** (`#∈Tλ`{.Agda}) 每个数码都属于[层]{.term-ref #stage} `T lam`{.Agda}。
<!--ja-->
**補題** (`#∈Tλ`{.Agda}) どの数項も段階 `T lam`{.Agda} に属する。
<!--/-->

```agda
  #∈Tλ : (k : ℕ) → (# k) ∈ᵗ T lam
```

<!--en-->
**Proof** Let `k`{.Agda} be given. The numeral `# k`{.Agda} is an ordinal by `numeral-ord k`{.Agda}, so `T-ord`{.Agda} places it in `T (sucV (# k))`{.Agda}. The index `sucV (# k)`{.Agda} is `# (suc k)`{.Agda}, which belongs to `lam`{.Agda} by `#∈λ (suc k)`{.Agda}. This is the premise of `T-mono`{.Agda} for `β`{.Agda} equal to `sucV (# k)`{.Agda} and `α`{.Agda} equal to `lam`{.Agda}, and `T-mono`{.Agda} moves `# k`{.Agda} from `T (sucV (# k))`{.Agda} to `T lam`{.Agda}.
<!--zh-->
**证明** 给定 `k`{.Agda}。由 `numeral-ord k`{.Agda}，数码 `# k`{.Agda} 是序数，所以 `T-ord`{.Agda} 把它放进 `T (sucV (# k))`{.Agda}。指标 `sucV (# k)`{.Agda} 就是 `# (suc k)`{.Agda}，由 `#∈λ (suc k)`{.Agda} 它属于 `lam`{.Agda}。这正是 `T-mono`{.Agda} 在 `β`{.Agda} 取 `sucV (# k)`{.Agda}、`α`{.Agda} 取 `lam`{.Agda} 时的前提，于是 `T-mono`{.Agda} 把 `# k`{.Agda} 从 `T (sucV (# k))`{.Agda} 移到 `T lam`{.Agda}。
<!--ja-->
**証明** `k`{.Agda} が与えられたとする。`numeral-ord k`{.Agda} により数項 `# k`{.Agda} は順序数なので、`T-ord`{.Agda} がそれを `T (sucV (# k))`{.Agda} に入れる。添字 `sucV (# k)`{.Agda} は `# (suc k)`{.Agda} であり、`#∈λ (suc k)`{.Agda} により `lam`{.Agda} に属する。これは `β`{.Agda} を `sucV (# k)`{.Agda}、`α`{.Agda} を `lam`{.Agda} としたときの `T-mono`{.Agda} の前提であり、`T-mono`{.Agda} が `# k`{.Agda} を `T (sucV (# k))`{.Agda} から `T lam`{.Agda} へ移す。
<!--/-->

```agda
  #∈Tλ k = T-mono {α = lam} {β = sucV (# k)} (#∈λ (suc k))
    {x = # k} (T-ord (# k) (numeral-ord k))
```

</div>
</details>

<!--en-->
## Numerals in the constructible hierarchy

The constructible stages `Lset`{.Agda} are monotone along membership of indices (`Lset-mono`{.Agda}), and every ordinal belongs to the stage indexed by its successor (`ord∈Lset-suc`{.Agda}). These are exactly the two properties required of `T`{.Agda}, so the general bound applies to the constructible hierarchy. The module below takes the same hypotheses on the index as `BoundOver`{.Agda} and instantiates the family by `Lset`{.Agda}. It then states the result for the numerals `numeralL k`{.Agda} that the model itself provides.
<!--zh-->
## 可构造层级中的数码

可构造[层]{.term-ref #stage} `Lset`{.Agda} 沿指标的成员关系单调 (`Lset-mono`{.Agda})，并且每个序数都属于以其后继为指标的[层]{.term-ref #stage} (`ord∈Lset-suc`{.Agda})。这恰是对 `T`{.Agda} 所要求的两条性质，所以一般的界适用于可构造层级。下面的模块对指标取与 `BoundOver`{.Agda} 相同的假设，并把[层]{.term-ref #stage}族实例化为 `Lset`{.Agda}。随后它对模型自身提供的数码 `numeralL k`{.Agda} 陈述结论。
<!--ja-->
## 構成可能階層における数項

構成可能な段階 `Lset`{.Agda} は添字の所属に沿って単調であり (`Lset-mono`{.Agda})、各順序数はその後者を添字とする段階に属する (`ord∈Lset-suc`{.Agda})。これらはまさに `T`{.Agda} に要求した二つの性質なので、一般の上界は構成可能階層に適用できる。次のモジュールは添字について `BoundOver`{.Agda} と同じ仮定をおき、族を `Lset`{.Agda} で実体化する。そのうえで、モデル自身が与える数項 `numeralL k`{.Agda} についての結論を述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (lam : S) (ordλ : IsOrd lam)
             (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
             (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening `BoundOver`{.Agda} at `Lset`{.Agda}, `Lset-mono`{.Agda} and `ord∈Lset-suc`{.Agda}, with the index data passed through unchanged, makes `#∈λ`{.Agda} and `#∈Tλ`{.Agda} available for the stage `Lset lam`{.Agda}. The opening is public, so the bound is exported with the module.
<!--zh-->
在 `Lset`{.Agda}、`Lset-mono`{.Agda} 和 `ord∈Lset-suc`{.Agda} 处打开 `BoundOver`{.Agda}，并把指标数据原样传入，就得到 `#∈λ`{.Agda} 与 `#∈Tλ`{.Agda} 在[层]{.term-ref #stage} `Lset lam`{.Agda} 上的版本。这个打开是公开的，所以界随模块一并导出。
<!--ja-->
`BoundOver`{.Agda} を `Lset`{.Agda}、`Lset-mono`{.Agda}、`ord∈Lset-suc`{.Agda} で開き、添字のデータをそのまま渡すと、`#∈λ`{.Agda} と `#∈Tλ`{.Agda} が段階 `Lset lam`{.Agda} について使えるようになる。この開き方は公開なので、上界はモジュールとともに公開される。
<!--/-->

```agda
  open BoundOver Lset Lset-mono ord∈Lset-suc lam ordλ succλ ∅∈λ public
```

<!--en-->
**Lemma** (`num∈λ`{.Agda}) The underlying set of every model numeral `numeralL k`{.Agda} belongs to the stage `Lset lam`{.Agda}.
<!--zh-->
**引理** (`num∈λ`{.Agda}) 每个模型数码 `numeralL k`{.Agda} 的[底层]{.gloss}集合都属于[层]{.term-ref #stage} `Lset lam`{.Agda}。
<!--ja-->
**補題** (`num∈λ`{.Agda}) モデルの数項 `numeralL k`{.Agda} の基礎となる集合はすべて段階 `Lset lam`{.Agda} に属する。
<!--/-->

```agda
  num∈λ : (k : ℕ) → (numeralL k) .fst ∈ᵗ Lset lam
```

<!--en-->
**Proof** Inside the model, a numeral is not the ambient ordinal itself but an element `numeralL k`{.Agda} whose first component is that ordinal. The path `numeralL-fst k`{.Agda} identifies the first component with `# k`{.Agda}. Transporting `#∈Tλ k`{.Agda} along its inverse, with the predicate `_∈ᵗ Lset lam`{.Agda}, gives the claim. The bound is transferred by one transport, and the induction is not repeated.
<!--zh-->
**证明** 在模型内部，数码不是周遭序数本身，而是一个元素 `numeralL k`{.Agda}，它的第一分量才是那个序数。路径 `numeralL-fst k`{.Agda} 把第一分量与 `# k`{.Agda} 等同。取谓词 `_∈ᵗ Lset lam`{.Agda}，沿它的逆路径传输 `#∈Tλ k`{.Agda}，即得所求。这条界经一次传输转移过来，不必重做归纳。
<!--ja-->
**証明** モデルの内部では、数項は周囲の順序数そのものではなく、第一成分がその順序数である要素 `numeralL k`{.Agda} である。パス `numeralL-fst k`{.Agda} が第一成分を `# k`{.Agda} と同一視する。述語 `_∈ᵗ Lset lam`{.Agda} をとり、その逆パスに沿って `#∈Tλ k`{.Agda} を輸送すれば主張が得られる。上界は一度の輸送で移され、帰納法は繰り返されない。
<!--/-->

```agda
  num∈λ k = subst (_∈ᵗ Lset lam) (sym (numeralL-fst k)) (#∈Tλ k)
```

</div>
</details>

