```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding inside the cumulative hierarchy
<!--zh-->
# 累积层级内的符号化
<!--ja-->
# 累積階層の内部での符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
This chapter supplies the two injective operations that the generic coding of syntax requires over the carrier of the cumulative hierarchy: the [numerals]{.term-ref #numeral} `#_`{.Agda}, injective by `#-inj`{.Agda}, and the Kuratowski [ordered pair]{.term-intro #ordered-pair} `pr`{.Agda}, injective by `pr-inj`{.Agda}. Feeding them to the generic construction yields `VCode`{.Agda}, the coding of terms and formulas as elements of `V♯`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, the [description principle]{.term-ref #description-principle}, is not needed here.
<!--zh-->
本章在累积层级的载体上提供通用语法编码所需的两个单射运算：[数码]{.term-ref #numeral} `#_`{.Agda}，其单射性为 `#-inj`{.Agda}；以及 Kuratowski [有序对]{.term-intro #ordered-pair} `pr`{.Agda}，其单射性为 `pr-inj`{.Agda}。把它们交给通用构造，便得到 `VCode`{.Agda}，即把词项与公式编码为 `V♯`{.Agda} 的元素。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
本章は累積階層の台の上に、構文の一般的な符号化が要求する二つの単射な操作を与える。すなわち、単射性が `#-inj`{.Agda} で示される[数項]{.term-ref #numeral} `#_`{.Agda} と、単射性が `pr-inj`{.Agda} で示される Kuratowski の[順序対]{.term-intro #ordered-pair} `pr`{.Agda} である。これらを一般的な構成に渡して、項と論理式を `V♯`{.Agda} の元として符号化する `VCode`{.Agda} を得る。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの[記述原理]{.term-ref #description-principle}はここでは必要ない。
<!--/-->

```agda
module V.Coding {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Coding
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; ∈-irrefl; Path♯; nullPath )
open import V.Constructions {ℓ} Ω♯r
  using ( ⁅_⁆s; singl→; singl←; ⁅_,_⁆; pair→; pair←; #_; self∈sucV; ∈sucV-inl )
```

<!--en-->
## [Numerals]{.term-ref #numeral} are injective

The generic coding of `FOL.Coding`{.Agda} needs two operations on the carrier. One is an injective pairing, and the other is an injective map from the natural numbers. If two pieces of syntax received the same set, the coding could not be inverted. The hierarchy supplies the [numerals]{.term-ref #numeral} `#_`{.Agda} for the second operation. A smaller [numeral]{.term-ref #numeral} belongs to a larger one and no set belongs to itself, so distinct [numerals]{.term-ref #numeral} are distinct sets. We write `z ∈ᵗ x`{.Agda} for the type of proofs that `z`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
## [数码]{.term-ref #numeral}是单射的

`FOL.Coding`{.Agda} 的通用编码需要载体上的两个操作：一个是单射的配对，另一个是从自然数出发的单射映射。若两段语法得到同一个集合，编码就无法还原。第二个操作由[数码]{.term-ref #numeral} `#_`{.Agda} 提供：较小的[数码]{.term-ref #numeral}属于较大的[数码]{.term-ref #numeral}，而没有集合属于自身，所以相异的[数码]{.term-ref #numeral}是相异的集合。我们把「`z`{.Agda} 属于 `x`{.Agda}」的证明所在的类型记作 `z ∈ᵗ x`{.Agda}。
<!--ja-->
## [数項]{.term-ref #numeral}は単射である

`FOL.Coding`{.Agda} の一般的な符号化は台の上の二つの操作を必要とする。一つは単射な対の操作、もう一つは自然数からの単射な写像である。二つの構文が同じ集合に対応してしまうと、符号化は逆にたどれない。自然数からの単射な写像には[数項]{.term-ref #numeral} `#_`{.Agda} を用いる。小さい[数項]{.term-ref #numeral}は大きい[数項]{.term-ref #numeral}に属し、どの集合も自分自身には属さないので、異なる[数項]{.term-ref #numeral}は異なる集合である。`z`{.Agda} が `x`{.Agda} に属するという証明の型を `z ∈ᵗ x`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Comparing two [numerals]{.term-ref #numeral} compares their indices in the order of the natural numbers. The function `<-split`{.Agda} splits `m < suc n`{.Agda} into `m < n`{.Agda} or `m ≡ n`{.Agda}, `¬-<-zero`{.Agda} refutes `m < 0`{.Agda}, and the [trichotomy]{.term-intro #trichotomy} `m ≟ n`{.Agda} yields one of `lt`{.Agda}, `eq`{.Agda} and `gt`{.Agda}.
<!--zh-->
比较两个[数码]{.term-ref #numeral}，就是在自然数的序上比较它们的序号。函数 `<-split`{.Agda} 把 `m < suc n`{.Agda} 分成 `m < n`{.Agda} 或 `m ≡ n`{.Agda}，`¬-<-zero`{.Agda} 反驳 `m < 0`{.Agda}，三歧比较 `m ≟ n`{.Agda} 给出 `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} 之一。
<!--ja-->
二つの[数項]{.term-ref #numeral}を比べることは、自然数の順序で添字を比べることである。関数 `<-split`{.Agda} は `m < suc n`{.Agda} を `m < n`{.Agda} または `m ≡ n`{.Agda} に分け、`¬-<-zero`{.Agda} は `m < 0`{.Agda} を反駁し、[三分律]{.term-intro #trichotomy} `m ≟ n`{.Agda} は `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} のいずれかを与える。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using ( _<_; <-split; ¬-<-zero; _≟_; lt; eq; gt )
```

<!--en-->
**Lemma** (`#mono`{.Agda}) A smaller [numeral]{.term-ref #numeral} belongs to a larger one.

**Proof** By induction on the larger index `n`{.Agda}, so that every step is a successor and no arithmetic on indices is needed. If `n`{.Agda} is zero, the hypothesis `m < 0`{.Agda} is refuted by `¬-<-zero`{.Agda}.
<!--zh-->
**引理** (`#mono`{.Agda}) 较小的[数码]{.term-ref #numeral}属于较大的[数码]{.term-ref #numeral}。

**证明** 沿较大的序号 `n`{.Agda} 归纳，这样每一步都是后继，序号上不需要任何算术。若 `n`{.Agda} 为零，假设 `m < 0`{.Agda} 被 `¬-<-zero`{.Agda} 反驳。
<!--ja-->
**補題** (`#mono`{.Agda}) 小さい[数項]{.term-ref #numeral}は大きい[数項]{.term-ref #numeral}に属する。

**証明** 大きいほうの添字 `n`{.Agda} についての帰納法による。各ステップが後者になるので、添字の算術は要らない。`n`{.Agda} が零のとき、仮定 `m < 0`{.Agda} は `¬-<-zero`{.Agda} によって反駁される。
<!--/-->

```agda
#mono : (m n : ℕ) → m < n → # m ∈ᵗ # n
#mono m zero    m<0    = ⊥₀-rec (¬-<-zero m<0)
```

<!--en-->
If `n`{.Agda} is a successor, `<-split`{.Agda} splits the hypothesis `m < suc n`{.Agda} into `m < n`{.Agda} and `m ≡ n`{.Agda}. In the first case the induction hypothesis puts `# m`{.Agda} in `# n`{.Agda}, and `∈sucV-inl`{.Agda} keeps it in the successor. In the second case `# m`{.Agda} is `# n`{.Agda} after transport, and `# n`{.Agda} belongs to its own successor by `self∈sucV`{.Agda}. The target is an ordinary type, so `⊎-rec`{.Agda} suffices.
<!--zh-->
若 `n`{.Agda} 是后继，`<-split`{.Agda} 把假设 `m < suc n`{.Agda} 分成 `m < n`{.Agda} 与 `m ≡ n`{.Agda}。第一种情形，归纳假设把 `# m`{.Agda} 放进 `# n`{.Agda}，`∈sucV-inl`{.Agda} 再把它保留在后继之中。第二种情形，经传输后 `# m`{.Agda} 就是 `# n`{.Agda}，而 `# n`{.Agda} 由 `self∈sucV`{.Agda} 属于它自己的后继。目标是普通类型，所以 `⊎-rec`{.Agda} 就够了。
<!--ja-->
`n`{.Agda} が後者のときは、`<-split`{.Agda} が仮定 `m < suc n`{.Agda} を `m < n`{.Agda} と `m ≡ n`{.Agda} に分ける。`m < n`{.Agda} の場合、帰納法の仮定が `# m`{.Agda} を `# n`{.Agda} に属させ、`∈sucV-inl`{.Agda} がそれを後者の中に保つ。`m ≡ n`{.Agda} の場合、輸送によって `# m`{.Agda} は `# n`{.Agda} となり、`# n`{.Agda} は `self∈sucV`{.Agda} により自身の後者に属する。目標は普通の型なので `⊎-rec`{.Agda} で足りる。
<!--/-->

```agda
#mono m (suc n) m<sucn = ⊎-rec
  (λ m<n → ∈sucV-inl (#mono m n m<n))
  (λ m≡n → subst (λ M → # M ∈ᵗ # suc n) (sym m≡n) (self∈sucV (# n)))
  (<-split m<sucn)
```

<!--en-->
**Lemma** (`#-inj`{.Agda}) The [numerals]{.term-ref #numeral} of distinct indices are distinct sets.

**Proof** Compare `m`{.Agda} and `n`{.Agda} by trichotomy. If they are equal, there is nothing to prove. If `m < n`{.Agda}, monotonicity gives `# m ∈ᵗ # n`{.Agda}, and transporting along `#m≡#n`{.Agda} gives `# n ∈ᵗ # n`{.Agda}, which `∈-irrefl`{.Agda} refutes. The case `n < m`{.Agda} is symmetric. Thus in every case that is not an equality we reach a contradiction.
<!--zh-->
**引理** (`#-inj`{.Agda}) 序号相异的[数码]{.term-ref #numeral}是相异的集合。

**证明** 用[三分律]{.term-intro #trichotomy}比较 `m`{.Agda} 与 `n`{.Agda}。若二者相等，无需证明。若 `m < n`{.Agda}，单调性给出 `# m ∈ᵗ # n`{.Agda}，沿 `#m≡#n`{.Agda} 传输得到 `# n ∈ᵗ # n`{.Agda}，这被 `∈-irrefl`{.Agda} 反驳。情形 `n < m`{.Agda} 对称。因此凡不是相等的情形都导出矛盾。
<!--ja-->
**補題** (`#-inj`{.Agda}) 添字の異なる[数項]{.term-ref #numeral}は異なる集合である。

**証明** `m`{.Agda} と `n`{.Agda} を三分律で比べる。等しければ示すことはない。`m < n`{.Agda} なら、単調性が `# m ∈ᵗ # n`{.Agda} を与え、`#m≡#n`{.Agda} に沿って輸送すると `# n ∈ᵗ # n`{.Agda} となり、`∈-irrefl`{.Agda} がこれを反駁する。`n < m`{.Agda} の場合も対称である。したがって等しくないどの場合も矛盾に至る。
<!--/-->

```agda
#-inj : (m n : ℕ) → # m ≡ # n → m ≡ n
#-inj m n #m≡#n with m ≟ n
... | eq m≡n = m≡n
... | lt m<n = ⊥₀-rec (∈-irrefl (# n) (subst (_∈ᵗ # n) #m≡#n (#mono m n m<n)))
... | gt n<m = ⊥₀-rec (∈-irrefl (# m) (subst (_∈ᵗ # m) (sym #m≡#n) (#mono n m n<m)))
```

<!--en-->
**Lemma** (`#-inj′`{.Agda}) The generic coding takes the injectivity of the [numerals]{.term-ref #numeral} with implicit arguments, so we restate `#-inj`{.Agda} in that form.
<!--zh-->
**引理** (`#-inj′`{.Agda}) 通用编码以隐式参数的形式接收[数码]{.term-ref #numeral}的单射性，所以我们把 `#-inj`{.Agda} 改写成这种形式。
<!--ja-->
**補題** (`#-inj′`{.Agda}) 一般的な符号化は[数項]{.term-ref #numeral}の単射性を暗黙引数の形で受け取るので、`#-inj`{.Agda} をその形に言い換える。
<!--/-->

```agda
#-inj′ : ∀ {m n} → # m ≡ # n → m ≡ n
#-inj′ {m} {n} = #-inj m n
```

<!--en-->
## Kuratowski pairs

The injective pairing is Kuratowski's: the pair of `a`{.Agda} and `b`{.Agda} is the set whose members are the singleton of `a`{.Agda} and the unordered pair of `a`{.Agda} and `b`{.Agda}. The first component is read off the singleton, and the second component off the unordered pair. We prepare four facts about singletons and unordered pairs in a private block.

**Lemma** (`inl∈⁅,⁆`{.Agda}) An element equal to the first entry belongs to the pair, by `pair←`{.Agda} at the left alternative.
<!--zh-->
## Kuratowski 对

单射的配对采用 Kuratowski 的做法：`a`{.Agda} 与 `b`{.Agda} 的对，是以 `a`{.Agda} 的单元素集和 `a`{.Agda}、`b`{.Agda} 的无序对为成员的那个集合。第一分量从单元素集读出，第二分量从无序对读出。我们在一个私有块中准备关于单元素集与无序对的四个事实。

**引理** (`inl∈⁅,⁆`{.Agda}) 等于第一项的元素属于这个对：对左选项用 `pair←`{.Agda}。
<!--ja-->
## Kuratowski の順序対

単射な対は Kuratowski による。`a`{.Agda} と `b`{.Agda} の対とは、`a`{.Agda} の一元集合と `a`{.Agda}、`b`{.Agda} の非順序対とを成員とする集合である。第一成分は一元集合から、第二成分は非順序対から読み取る。一元集合と非順序対についての四つの事実を、private ブロックで用意する。

**補題** (`inl∈⁅,⁆`{.Agda}) 第一項に等しい要素は対に属する。左の選択肢に `pair←`{.Agda} を使えばよい。
<!--/-->

```agda
private
  inl∈⁅,⁆ : {a b x : V♯} → x ≡ a → x ∈ᵗ ⁅ a , b ⁆
  inl∈⁅,⁆ e = pair← ∣ inl e ∣♯
```

<!--en-->
**Lemma** (`inr∈⁅,⁆`{.Agda}) An element equal to the second entry belongs to the pair, by `pair←`{.Agda} at the right alternative.
<!--zh-->
**引理** (`inr∈⁅,⁆`{.Agda}) 等于第二项的元素属于这个对：对右选项用 `pair←`{.Agda}。
<!--ja-->
**補題** (`inr∈⁅,⁆`{.Agda}) 第二項に等しい要素は対に属する。右の選択肢に `pair←`{.Agda} を使えばよい。
<!--/-->

```agda
  inr∈⁅,⁆ : {a b x : V♯} → x ≡ b → x ∈ᵗ ⁅ a , b ⁆
  inr∈⁅,⁆ e = pair← ∣ inr e ∣♯
```

<!--en-->
**Lemma** (`singl-inj`{.Agda}) Singletons determine their element. The set `a`{.Agda} belongs to `⁅ a ⁆s`{.Agda} by `singl←`{.Agda}, hence to `⁅ c ⁆s`{.Agda} after transport along `q`{.Agda}, and `singl→`{.Agda} turns this membership into `a ≡ c`{.Agda}.
<!--zh-->
**引理** (`singl-inj`{.Agda}) 单元素集确定它的元素。集合 `a`{.Agda} 由 `singl←`{.Agda} 属于 `⁅ a ⁆s`{.Agda}，沿 `q`{.Agda} 传输后属于 `⁅ c ⁆s`{.Agda}，再由 `singl→`{.Agda} 把这个成员关系变成 `a ≡ c`{.Agda}。
<!--ja-->
**補題** (`singl-inj`{.Agda}) 一元集合はその要素を決定する。集合 `a`{.Agda} は `singl←`{.Agda} により `⁅ a ⁆s`{.Agda} に属し、`q`{.Agda} に沿った輸送の後は `⁅ c ⁆s`{.Agda} に属する。`singl→`{.Agda} がこの帰属関係を `a ≡ c`{.Agda} に変える。
<!--/-->

```agda
  singl-inj : {a c : V♯} → ⁅ a ⁆s ≡ ⁅ c ⁆s → a ≡ c
  singl-inj {a} q = singl→ (subst (a ∈ᵗ_) q (singl← refl))
```

<!--en-->
**Lemma** (`singl≡pair`{.Agda}) If a singleton `⁅ a ⁆s`{.Agda} equals a pair `⁅ c , d ⁆`{.Agda}, then both entries equal `a`{.Agda}. Indeed `c`{.Agda} and `d`{.Agda} belong to `⁅ c , d ⁆`{.Agda}, hence to `⁅ a ⁆s`{.Agda} after transport along the reversed equation, and `singl→`{.Agda} identifies each with `a`{.Agda}.
<!--zh-->
**引理** (`singl≡pair`{.Agda}) 若单元素集 `⁅ a ⁆s`{.Agda} 等于对 `⁅ c , d ⁆`{.Agda}，则两项都等于 `a`{.Agda}。事实上，`c`{.Agda} 与 `d`{.Agda} 属于 `⁅ c , d ⁆`{.Agda}，沿反转的等式传输后属于 `⁅ a ⁆s`{.Agda}，`singl→`{.Agda} 再把它们各自等同于 `a`{.Agda}。
<!--ja-->
**補題** (`singl≡pair`{.Agda}) 一元集合 `⁅ a ⁆s`{.Agda} が対 `⁅ c , d ⁆`{.Agda} に等しければ、両方の項が `a`{.Agda} に等しい。実際、`c`{.Agda} と `d`{.Agda} は `⁅ c , d ⁆`{.Agda} に属し、反転した等式に沿って輸送すると `⁅ a ⁆s`{.Agda} に属し、`singl→`{.Agda} がそれぞれを `a`{.Agda} と同一視する。
<!--/-->

```agda
  singl≡pair : {a c d : V♯} → ⁅ a ⁆s ≡ ⁅ c , d ⁆ → (c ≡ a) × (d ≡ a)
  singl≡pair {a} {c} {d} q =
      singl→ (subst (c ∈ᵗ_) (sym q) (inl∈⁅,⁆ {a = c} {b = d} refl))
    , singl→ (subst (d ∈ᵗ_) (sym q) (inr∈⁅,⁆ {a = c} {b = d} refl))
```

<!--en-->
**Construction** (`pr`{.Agda}) The Kuratowski pair of `a`{.Agda} and `b`{.Agda} is `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}.
<!--zh-->
**构造** (`pr`{.Agda}) `a`{.Agda} 与 `b`{.Agda} 的 Kuratowski 对是 `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}。
<!--ja-->
**構成** (`pr`{.Agda}) `a`{.Agda} と `b`{.Agda} の Kuratowski 対は `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda} である。
<!--/-->

```agda
pr : V♯ → V♯ → V♯
pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆
```

<!--en-->
**Lemma** (`pr-inj`{.Agda}) Equal pairs have equal components.

**Proof** Both components are paths of the hierarchy, whose type `Path♯`{.Agda} is a null proposition by `nullPath`{.Agda}. We may therefore eliminate the sheaf existentials of `pair→`{.Agda} with `rec♯`{.Agda}, and every case analysis below is such an elimination. We prove `a ≡ c`{.Agda} first.
<!--zh-->
**引理** (`pr-inj`{.Agda}) 相等的对有相等的分量。

**证明** 两个分量都是累积层级中的路径，其类型 `Path♯`{.Agda} 由 `nullPath`{.Agda} 是零化命题。因此我们可以用 `rec♯`{.Agda} 消去 `pair→`{.Agda} 给出的层化存在量化，下面的每个分情形都是这样的消去。我们先证 `a ≡ c`{.Agda}。
<!--ja-->
**補題** (`pr-inj`{.Agda}) 等しい対は等しい成分をもつ。

**証明** 二つの成分はどちらも階層のパスであり、その型 `Path♯`{.Agda} は `nullPath`{.Agda} により零化命題である。したがって `pair→`{.Agda} が与える層化存在量化は `rec♯`{.Agda} で除去でき、以下の場合分けはすべてその除去である。まず `a ≡ c`{.Agda} を示す。
<!--/-->

```agda
pr-inj : ∀ {a b c d} → pr a b ≡ pr c d → (a ≡ c) × (b ≡ d)
pr-inj {a} {b} {c} {d} p = a≡c , b≡d
  where
  a≡c : a ≡ c
```

<!--en-->
The singleton `⁅ a ⁆s`{.Agda} belongs to `pr a b`{.Agda}, hence by `p`{.Agda} to `pr c d`{.Agda}. So it equals `⁅ c ⁆s`{.Agda} or `⁅ c , d ⁆`{.Agda}. The first case is `singl-inj`{.Agda}. In the second case `singl≡pair`{.Agda} gives `c ≡ a`{.Agda}, which we reverse.
<!--zh-->
单元素集 `⁅ a ⁆s`{.Agda} 属于 `pr a b`{.Agda}，因而由 `p`{.Agda} 属于 `pr c d`{.Agda}。所以它等于 `⁅ c ⁆s`{.Agda} 或 `⁅ c , d ⁆`{.Agda}。第一种情形是 `singl-inj`{.Agda}。第二种情形由 `singl≡pair`{.Agda} 得到 `c ≡ a`{.Agda}，再把它反转。
<!--ja-->
一元集合 `⁅ a ⁆s`{.Agda} は `pr a b`{.Agda} に属し、したがって `p`{.Agda} により `pr c d`{.Agda} に属する。よってそれは `⁅ c ⁆s`{.Agda} または `⁅ c , d ⁆`{.Agda} に等しい。`⁅ c ⁆s`{.Agda} に等しい場合は `singl-inj`{.Agda} である。`⁅ c , d ⁆`{.Agda} に等しい場合は `singl≡pair`{.Agda} が `c ≡ a`{.Agda} を与え、それを反転する。
<!--/-->

```agda
  a≡c = rec♯ (Path♯ a c) (nullPath a c) (⊎-rec singl-inj (λ e → sym (singl≡pair e .fst)))
    (pair→ (subst (⁅ a ⁆s ∈ᵗ_) p (inl∈⁅,⁆ {b = ⁅ a , b ⁆} refl)))
```

<!--en-->
The second components are harder, because a pair `⁅ a , a ⁆`{.Agda} collapses to a singleton. We first treat the degenerate case: if `a ≡ b`{.Agda}, then `d ≡ b`{.Agda}. The unordered pair `⁅ c , d ⁆`{.Agda} belongs to `pr c d`{.Agda}, hence to `pr a b`{.Agda}, so it equals `⁅ a ⁆s`{.Agda} or `⁅ a , b ⁆`{.Agda}; the goal is a null path, so `rec♯`{.Agda} may split on this. If it equals `⁅ a ⁆s`{.Agda}, then `d ≡ a`{.Agda} by `singl≡pair`{.Agda}, and `a ≡ b`{.Agda} finishes.
<!--zh-->
第二分量更难，因为对 `⁅ a , a ⁆`{.Agda} 会坍缩成单元素集。我们先处理退化情形：若 `a ≡ b`{.Agda}，则 `d ≡ b`{.Agda}。无序对 `⁅ c , d ⁆`{.Agda} 属于 `pr c d`{.Agda}，因而属于 `pr a b`{.Agda}，所以它等于 `⁅ a ⁆s`{.Agda} 或 `⁅ a , b ⁆`{.Agda}；目标是零化的路径，所以 `rec♯`{.Agda} 可以据此分情形。若它等于 `⁅ a ⁆s`{.Agda}，则由 `singl≡pair`{.Agda} 得 `d ≡ a`{.Agda}，再由 `a ≡ b`{.Agda} 即得结论。
<!--ja-->
第二成分はより難しい。対 `⁅ a , a ⁆`{.Agda} は一元集合に潰れるからである。まず退化した場合を扱う。`a ≡ b`{.Agda} ならば `d ≡ b`{.Agda} である。非順序対 `⁅ c , d ⁆`{.Agda} は `pr c d`{.Agda} に属し、したがって `pr a b`{.Agda} に属するので、`⁅ a ⁆s`{.Agda} または `⁅ a , b ⁆`{.Agda} に等しい。目標は零化されたパスなので、`rec♯`{.Agda} でこれを場合分けできる。`⁅ a ⁆s`{.Agda} に等しければ、`singl≡pair`{.Agda} から `d ≡ a`{.Agda} となり、`a ≡ b`{.Agda} で結論が出る。
<!--/-->

```agda
  d≡b-from-K : a ≡ b → d ≡ b
  d≡b-from-K a≡b = rec♯ (Path♯ d b) (nullPath d b)
    (⊎-rec
      (λ e → singl≡pair (sym e) .snd ∙ a≡b)
```

<!--en-->
If it equals `⁅ a , b ⁆`{.Agda}, then `d`{.Agda} belongs to `⁅ a , b ⁆`{.Agda}, so `d ≡ a`{.Agda} or `d ≡ b`{.Agda}, and the first alternative again uses `a ≡ b`{.Agda}.
<!--zh-->
若它等于 `⁅ a , b ⁆`{.Agda}，则 `d`{.Agda} 属于 `⁅ a , b ⁆`{.Agda}，于是 `d ≡ a`{.Agda} 或 `d ≡ b`{.Agda}，第一个选项同样用到 `a ≡ b`{.Agda}。
<!--ja-->
`⁅ a , b ⁆`{.Agda} に等しければ、`d`{.Agda} は `⁅ a , b ⁆`{.Agda} に属し、`d ≡ a`{.Agda} または `d ≡ b`{.Agda} となる。第一の選択肢でも `a ≡ b`{.Agda} を使う。
<!--/-->

```agda
      (λ e → rec♯ (Path♯ d b) (nullPath d b)
        (⊎-rec (λ d≡a → d≡a ∙ a≡b) (λ d≡b → d≡b))
        (pair→ (subst (d ∈ᵗ_) e (inr∈⁅,⁆ {a = c} refl)))))
```

<!--en-->
The outer split is `pair→`{.Agda} applied to the membership of `⁅ c , d ⁆`{.Agda} in `pr a b`{.Agda}, obtained along the equation `p`{.Agda}.
<!--zh-->
外层的分情形是对 `⁅ c , d ⁆`{.Agda} 属于 `pr a b`{.Agda} 应用 `pair→`{.Agda}，这个成员关系沿等式 `p`{.Agda} 得到。
<!--ja-->
外側の場合分けは、等式 `p`{.Agda} に沿って得た `⁅ c , d ⁆`{.Agda} の `pr a b`{.Agda} への所属に `pair→`{.Agda} を適用したものである。
<!--/-->

```agda
    (pair→ (subst (⁅ c , d ⁆ ∈ᵗ_) (sym p) (inr∈⁅,⁆ {a = ⁅ c ⁆s} refl)))
```

<!--en-->
For the general case, the unordered pair `⁅ a , b ⁆`{.Agda} belongs to `pr a b`{.Agda}, hence to `pr c d`{.Agda}, so it equals `⁅ c ⁆s`{.Agda} or `⁅ c , d ⁆`{.Agda}. If it equals `⁅ c ⁆s`{.Agda}, then `b ≡ c`{.Agda} by `singl≡pair`{.Agda}, so `a ≡ b`{.Agda} follows from `a ≡ c`{.Agda}, and the degenerate case gives `d ≡ b`{.Agda}.
<!--zh-->
一般情形：无序对 `⁅ a , b ⁆`{.Agda} 属于 `pr a b`{.Agda}，因而属于 `pr c d`{.Agda}，所以它等于 `⁅ c ⁆s`{.Agda} 或 `⁅ c , d ⁆`{.Agda}。若它等于 `⁅ c ⁆s`{.Agda}，则由 `singl≡pair`{.Agda} 得 `b ≡ c`{.Agda}，于是由 `a ≡ c`{.Agda} 得 `a ≡ b`{.Agda}，退化情形给出 `d ≡ b`{.Agda}。
<!--ja-->
一般の場合を扱う。非順序対 `⁅ a , b ⁆`{.Agda} は `pr a b`{.Agda} に属し、したがって `pr c d`{.Agda} に属するので、`⁅ c ⁆s`{.Agda} または `⁅ c , d ⁆`{.Agda} に等しい。`⁅ c ⁆s`{.Agda} に等しければ、`singl≡pair`{.Agda} から `b ≡ c`{.Agda} となり、`a ≡ c`{.Agda} から `a ≡ b`{.Agda} が従い、退化した場合が `d ≡ b`{.Agda} を与える。
<!--/-->

```agda
  b≡d : b ≡ d
  b≡d = rec♯ (Path♯ b d) (nullPath b d)
    (⊎-rec
      (λ e → sym (d≡b-from-K (a≡c ∙ sym (singl≡pair (sym e) .snd))))
```

<!--en-->
If it equals `⁅ c , d ⁆`{.Agda}, then `b`{.Agda} belongs to `⁅ c , d ⁆`{.Agda}, so `b ≡ c`{.Agda} or `b ≡ d`{.Agda}. The first alternative reduces to the degenerate case as before, and the second is the goal.
<!--zh-->
若它等于 `⁅ c , d ⁆`{.Agda}，则 `b`{.Agda} 属于 `⁅ c , d ⁆`{.Agda}，于是 `b ≡ c`{.Agda} 或 `b ≡ d`{.Agda}。第一个选项和之前一样化归为退化情形，第二个选项就是目标。
<!--ja-->
`⁅ c , d ⁆`{.Agda} に等しければ、`b`{.Agda} は `⁅ c , d ⁆`{.Agda} に属し、`b ≡ c`{.Agda} または `b ≡ d`{.Agda} となる。第一の選択肢は先と同じく退化した場合に帰着し、第二の選択肢が目標である。
<!--/-->

```agda
      (λ e → rec♯ (Path♯ b d) (nullPath b d)
        (⊎-rec (λ b≡c → sym (d≡b-from-K (a≡c ∙ sym b≡c))) (λ b≡d → b≡d))
        (pair→ (subst (b ∈ᵗ_) e (inr∈⁅,⁆ {a = a} refl)))))
```

<!--en-->
The outer split is `pair→`{.Agda} applied to the membership of `⁅ a , b ⁆`{.Agda} in `pr c d`{.Agda}, along `p`{.Agda}. Thus `b ≡ d`{.Agda} in every case.
<!--zh-->
外层的分情形是沿 `p`{.Agda} 对 `⁅ a , b ⁆`{.Agda} 属于 `pr c d`{.Agda} 应用 `pair→`{.Agda}。因此在每种情形下都有 `b ≡ d`{.Agda}。
<!--ja-->
外側の場合分けは、`p`{.Agda} に沿って `⁅ a , b ⁆`{.Agda} の `pr c d`{.Agda} への所属に `pair→`{.Agda} を適用したものである。したがってどの場合も `b ≡ d`{.Agda} である。
<!--/-->

```agda
    (pair→ (subst (⁅ a , b ⁆ ∈ᵗ_) p (inr∈⁅,⁆ {a = ⁅ a ⁆s} refl)))
```

<!--en-->
## The coding

The generic construction takes the structure `𝒮̃ᵥ`{.Agda}, the Kuratowski pair `pr`{.Agda} with its injectivity `pr-inj`{.Agda}, and the [numerals]{.term-ref #numeral} `#_`{.Agda} with `#-inj′`{.Agda}. It codes the terms and formulas of the object language as elements of `V♯`{.Agda} and proves that the codes are injective.

**Construction** (`VCode`{.Agda}) The coding of the cumulative hierarchy is the instance of `FOL.Coding`{.Agda} at these data.
<!--zh-->
## 编码

通用构造接收结构 `𝒮̃ᵥ`{.Agda}、Kuratowski 对 `pr`{.Agda} 及其单射性 `pr-inj`{.Agda}，以及[数码]{.term-ref #numeral} `#_`{.Agda} 及其单射性 `#-inj′`{.Agda}。它把对象语言的词项与公式编码为 `V♯`{.Agda} 的元素，并证明编码是单射的。

**构造** (`VCode`{.Agda}) 累积层级的编码，就是 `FOL.Coding`{.Agda} 在这些数据上的实例。
<!--ja-->
## 符号化

一般的な構成は、構造 `𝒮̃ᵥ`{.Agda}、Kuratowski 対 `pr`{.Agda} とその単射性 `pr-inj`{.Agda}、[数項]{.term-ref #numeral} `#_`{.Agda} とその単射性 `#-inj′`{.Agda} を受け取る。それは対象言語の項と論理式を `V♯`{.Agda} の元として符号化し、符号が単射であることを証明する。

**構成** (`VCode`{.Agda}) 累積階層の符号化は、これらのデータでの `FOL.Coding`{.Agda} の実例である。
<!--/-->

```agda
module VCode = FOL.Coding {ℓ} 𝒮̃ᵥ pr pr-inj #_ #-inj′
```

<!--en-->
## Recap

The [numerals]{.term-ref #numeral} are injective (`#-inj`{.Agda}), by monotonicity (`#mono`{.Agda}) and the irreflexivity of membership. The Kuratowski pair is injective (`pr-inj`{.Agda}), by the membership facts about singletons and unordered pairs and a separate treatment of the case `a ≡ b`{.Agda}. Both proofs eliminate the sheaf existentials of `pair→`{.Agda} with `rec♯`{.Agda}, into null propositions only. Thus the generic coding applies to the cumulative hierarchy (`VCode`{.Agda}), and the terms and formulas of the object language become sets of `V♯`{.Agda} with injective codes.
<!--zh-->
## 小结

[数码]{.term-ref #numeral}是单射的 (`#-inj`{.Agda})，这由单调性 (`#mono`{.Agda}) 与成员关系的无自环性得到。Kuratowski 对是单射的 (`pr-inj`{.Agda})，这由关于单元素集与无序对的成员关系事实，以及对 `a ≡ b`{.Agda} 这一情形的单独处理得到。两个证明都用 `rec♯`{.Agda} 消去 `pair→`{.Agda} 给出的层化存在量化，目标始终是零化命题。因此通用编码适用于累积层级 (`VCode`{.Agda})，对象语言的词项与公式成为 `V♯`{.Agda} 中带单射编码的集合。
<!--ja-->
## まとめ

[数項]{.term-ref #numeral}は単射であり (`#-inj`{.Agda})、それは単調性 (`#mono`{.Agda}) と帰属関係の反射なし性による。Kuratowski 対は単射であり (`pr-inj`{.Agda})、それは一元集合と非順序対についての帰属関係の事実と、`a ≡ b`{.Agda} の場合の別扱いによる。どちらの証明も、`pair→`{.Agda} が与える層化存在量化を `rec♯`{.Agda} で、零化命題へだけ除去する。したがって一般的な符号化は累積階層に適用でき (`VCode`{.Agda})、対象言語の項と論理式は、単射な符号をもつ `V♯`{.Agda} の集合になる。
<!--/-->
