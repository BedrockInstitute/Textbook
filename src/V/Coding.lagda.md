```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding inside the cumulative hierarchy
<!--zh-->
# 累积层级内的编码
<!--ja-->
# 累積階層の内部での符号化
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
The coding of syntax in `FOL.Coding`{.Agda} works in the carrier of any structure with two injective operations, a pairing and a map from the natural numbers. Injectivity ensures that distinct pieces of syntax receive distinct codes. No structure has yet been shown to supply them. Does the cumulative hierarchy `V♯`{.Agda}? This chapter answers yes. We first prove that the [numerals]{.term-ref #numeral} `#_`{.Agda} of the preceding chapter are injective (`#-inj`{.Agda}). We then define the Kuratowski [ordered pair]{.term-intro #ordered-pair} `pr`{.Agda} and prove it injective (`pr-inj`{.Agda}). Finally, applying the generic coding to these data yields `VCode`{.Agda}.

The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing. It uses the assumption only through the singletons, unordered pairs and successors of the preceding chapter. The [description principle]{.term-ref #description-principle}, the other principle the development assumes beyond Cubical Agda, is not needed here.
<!--zh-->
`FOL.Coding`{.Agda} 中的语法编码，可以在任何带有两个单射操作的结构的载体中进行：一个配对，以及一个从自然数出发的映射。单射性保证不同的语法得到不同的码。目前还没有证明哪个结构提供这两个操作。累积层级 `V♯`{.Agda} 提供吗？本章给出肯定的回答。我们先证明上一章的[数码]{.term-ref #numeral} `#_`{.Agda} 是单射 (`#-inj`{.Agda})，再定义 Kuratowski [有序对]{.term-intro #ordered-pair} `pr`{.Agda} 并证明它是单射 (`pr-inj`{.Agda})，最后把这些数据交给通用编码，得到 `VCode`{.Agda}。

本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数。它只经由上一章的单元素集、无序对与后继用到这一假设。本书在 Cubical Agda 之外假设的另一条原理[描述原理]{.term-ref #description-principle}在这里用不到。
<!--ja-->
`FOL.Coding`{.Agda} の構文の符号化は、二つの単射な操作をもつ任意の構造の台の中で行える。対を作る操作と自然数からの写像である。単射性により、異なる構文は異なる符号を受け取る。この二つを与える構造は、まだ示されていない。累積階層 `V♯`{.Agda} はそれを与えるだろうか。本章の答えは肯定である。まず前章の[数項]{.term-ref #numeral} `#_`{.Agda} が単射であることを示す (`#-inj`{.Agda})。次に Kuratowski の[順序対]{.term-intro #ordered-pair} `pr`{.Agda} を定義して単射であることを示し (`pr-inj`{.Agda})、最後にこれらのデータを一般的な符号化に渡して `VCode`{.Agda} を得る。

本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。この仮定は、前章の一元集合、非順序対、後者を通してのみ使われる。本書が Cubical Agda に加えて仮定するもう一つの原理である[記述原理]{.term-ref #description-principle}は、ここでは必要ない。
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

Injectivity of the [numerals]{.term-ref #numeral} says that a path `# m ≡ # n`{.Agda} gives `m ≡ n`{.Agda}. Membership tells them apart: for `m < n`{.Agda} the set `# m`{.Agda} belongs to `# n`{.Agda}, while no set belongs to itself, so `# m`{.Agda} and `# n`{.Agda} cannot be equal. We write `z ∈ᵗ x`{.Agda} for the type of proofs that `z`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
## [数码]{.term-ref #numeral}是单射的

[数码]{.term-ref #numeral}的单射性是说：路径 `# m ≡ # n`{.Agda} 给出 `m ≡ n`{.Agda}。成员关系能把它们区分开：当 `m < n`{.Agda} 时，集合 `# m`{.Agda} 属于 `# n`{.Agda}，而没有集合属于它自身，所以 `# m`{.Agda} 与 `# n`{.Agda} 不能相等。我们把「`z`{.Agda} 属于 `x`{.Agda}」的证明所在的类型记作 `z ∈ᵗ x`{.Agda}。
<!--ja-->
## [数項]{.term-ref #numeral}は単射である

[数項]{.term-ref #numeral}の単射性とは、パス `# m ≡ # n`{.Agda} から `m ≡ n`{.Agda} が得られることである。帰属関係がそれらを区別する。`m < n`{.Agda} なら集合 `# m`{.Agda} は `# n`{.Agda} に属するが、どの集合も自分自身には属さないので、`# m`{.Agda} と `# n`{.Agda} は等しくなりえない。`z`{.Agda} が `x`{.Agda} に属するという証明の型を `z ∈ᵗ x`{.Agda} と書く。
<!--/-->

```agda
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The argument compares the numbers `m`{.Agda} and `n`{.Agda} in the order `_<_`{.Agda} of the natural numbers. The function `<-split`{.Agda} splits `m < suc n`{.Agda} into `m < n`{.Agda} or `m ≡ n`{.Agda}, `¬-<-zero`{.Agda} refutes `m < 0`{.Agda}, and the [trichotomy]{.term-intro #trichotomy} `m ≟ n`{.Agda} yields one of `lt`{.Agda}, `eq`{.Agda} and `gt`{.Agda}.
<!--zh-->
论证在自然数的序 `_<_`{.Agda} 下比较两个数 `m`{.Agda} 与 `n`{.Agda}。函数 `<-split`{.Agda} 把 `m < suc n`{.Agda} 分成 `m < n`{.Agda} 或 `m ≡ n`{.Agda}，`¬-<-zero`{.Agda} 反驳 `m < 0`{.Agda}，[三分律]{.term-intro #trichotomy} `m ≟ n`{.Agda} 给出 `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} 之一。
<!--ja-->
議論は二つの数 `m`{.Agda} と `n`{.Agda} を自然数の順序 `_<_`{.Agda} で比べる。関数 `<-split`{.Agda} は `m < suc n`{.Agda} を `m < n`{.Agda} または `m ≡ n`{.Agda} に分け、`¬-<-zero`{.Agda} は `m < 0`{.Agda} を反駁し、[三分律]{.term-intro #trichotomy} `m ≟ n`{.Agda} は `lt`{.Agda}、`eq`{.Agda}、`gt`{.Agda} のいずれかを与える。
<!--/-->

```agda
open import Cubical.Data.Nat.Order using ( _<_; <-split; ¬-<-zero; _≟_; lt; eq; gt )
```

<!--en-->
**Lemma** (`#mono`{.Agda}) For natural numbers `m < n`{.Agda}, the [numeral]{.term-ref #numeral} `# m`{.Agda} belongs to `# n`{.Agda}.

**Proof** By induction on the larger number `n`{.Agda}, so that each step passes from a [numeral]{.term-ref #numeral} to its successor and no arithmetic is needed. If `n`{.Agda} is `0`, the hypothesis `m < 0`{.Agda} is refuted by `¬-<-zero`{.Agda}, and `⊥₀-rec`{.Agda} closes the goal.
<!--zh-->
**引理** (`#mono`{.Agda}) 给定自然数 `m < n`{.Agda}，[数码]{.term-ref #numeral} `# m`{.Agda} 属于 `# n`{.Agda}。

**证明** 对较大的数 `n`{.Agda} 归纳，这样每一步都从一个[数码]{.term-ref #numeral}走到它的后继，不需要任何算术。若 `n`{.Agda} 为 `0`，假设 `m < 0`{.Agda} 被 `¬-<-zero`{.Agda} 反驳，`⊥₀-rec`{.Agda} 了结目标。
<!--ja-->
**補題** (`#mono`{.Agda}) 自然数 `m < n`{.Agda} に対し、[数項]{.term-ref #numeral} `# m`{.Agda} は `# n`{.Agda} に属する。

**証明** 大きいほうの数 `n`{.Agda} についての帰納法による。こうすれば各段は[数項]{.term-ref #numeral}からその後者へ進み、算術は要らない。`n`{.Agda} が `0` のとき、仮定 `m < 0`{.Agda} は `¬-<-zero`{.Agda} によって反駁され、`⊥₀-rec`{.Agda} がゴールを閉じる。
<!--/-->

```agda
#mono : (m n : ℕ) → m < n → # m ∈ᵗ # n
#mono m zero    m<0    = ⊥₀-rec (¬-<-zero m<0)
```

<!--en-->
If `n`{.Agda} is a successor, `<-split`{.Agda} splits the hypothesis `m < suc n`{.Agda} into `m < n`{.Agda} or `m ≡ n`{.Agda}. This is an ordinary sum, so `⊎-rec`{.Agda} treats the two cases. If `m < n`{.Agda}, the induction hypothesis puts `# m`{.Agda} in `# n`{.Agda}, and `∈sucV-inl`{.Agda} keeps it in the successor of `# n`{.Agda}, which is `# suc n`{.Agda}. If `m ≡ n`{.Agda}, transport along this path turns the goal into `# n ∈ᵗ # suc n`{.Agda}, and `self∈sucV`{.Agda} proves it.
<!--zh-->
若 `n`{.Agda} 是后继，`<-split`{.Agda} 把假设 `m < suc n`{.Agda} 分成 `m < n`{.Agda} 或 `m ≡ n`{.Agda}。这是普通的和类型，所以由 `⊎-rec`{.Agda} 处理两种情形。若 `m < n`{.Agda}，归纳假设把 `# m`{.Agda} 放进 `# n`{.Agda}，`∈sucV-inl`{.Agda} 再把它保留在 `# n`{.Agda} 的后继之中，也就是 `# suc n`{.Agda} 之中。若 `m ≡ n`{.Agda}，沿这条路径传输，目标化为 `# n ∈ᵗ # suc n`{.Agda}，由 `self∈sucV`{.Agda} 证得。
<!--ja-->
`n`{.Agda} が後者のときは、`<-split`{.Agda} が仮定 `m < suc n`{.Agda} を `m < n`{.Agda} または `m ≡ n`{.Agda} に分ける。これは通常の和なので、`⊎-rec`{.Agda} が二つの場合を扱う。`m < n`{.Agda} の場合、帰納法の仮定が `# m`{.Agda} を `# n`{.Agda} に属させ、`∈sucV-inl`{.Agda} がそれを `# n`{.Agda} の後者、すなわち `# suc n`{.Agda} の中に保つ。`m ≡ n`{.Agda} の場合、このパスに沿って輸送するとゴールは `# n ∈ᵗ # suc n`{.Agda} となり、`self∈sucV`{.Agda} がそれを証明する。
<!--/-->

```agda
#mono m (suc n) m<sucn = ⊎-rec
  (λ m<n → ∈sucV-inl (#mono m n m<n))
  (λ m≡n → subst (λ M → # M ∈ᵗ # suc n) (sym m≡n) (self∈sucV (# n)))
  (<-split m<sucn)
```

<!--en-->
**Lemma** (`#-inj`{.Agda}) For natural numbers `m`{.Agda} and `n`{.Agda}, a path `# m ≡ # n`{.Agda} gives `m ≡ n`{.Agda}.

**Proof** Compare `m`{.Agda} and `n`{.Agda} by trichotomy. If `m ≡ n`{.Agda}, that is the goal. If `m < n`{.Agda}, `#mono`{.Agda} gives `# m ∈ᵗ # n`{.Agda}, and transport along the hypothesis `#m≡#n`{.Agda} gives `# n ∈ᵗ # n`{.Agda}. This is refuted by `∈-irrefl`{.Agda}, and `⊥₀-rec`{.Agda} closes the goal. The case `n < m`{.Agda} is symmetric, with the reversed hypothesis. Thus equal [numerals]{.term-ref #numeral} have equal numbers.
<!--zh-->
**引理** (`#-inj`{.Agda}) 给定自然数 `m`{.Agda} 与 `n`{.Agda}，路径 `# m ≡ # n`{.Agda} 给出 `m ≡ n`{.Agda}。

**证明** 用三分律比较 `m`{.Agda} 与 `n`{.Agda}。若 `m ≡ n`{.Agda}，这就是目标。若 `m < n`{.Agda}，`#mono`{.Agda} 给出 `# m ∈ᵗ # n`{.Agda}，沿假设 `#m≡#n`{.Agda} 传输得到 `# n ∈ᵗ # n`{.Agda}。它被 `∈-irrefl`{.Agda} 反驳，`⊥₀-rec`{.Agda} 了结目标。情形 `n < m`{.Agda} 对称，只需把假设反转。因此相等的[数码]{.term-ref #numeral}有相等的数。
<!--ja-->
**補題** (`#-inj`{.Agda}) 自然数 `m`{.Agda} と `n`{.Agda} に対し、パス `# m ≡ # n`{.Agda} から `m ≡ n`{.Agda} が得られる。

**証明** `m`{.Agda} と `n`{.Agda} を三分律で比べる。`m ≡ n`{.Agda} なら、それがゴールである。`m < n`{.Agda} なら、`#mono`{.Agda} が `# m ∈ᵗ # n`{.Agda} を与え、仮定 `#m≡#n`{.Agda} に沿って輸送すると `# n ∈ᵗ # n`{.Agda} となる。これは `∈-irrefl`{.Agda} によって反駁され、`⊥₀-rec`{.Agda} がゴールを閉じる。`n < m`{.Agda} の場合は、仮定を反転すれば対称である。したがって等しい[数項]{.term-ref #numeral}の数は等しい。
<!--/-->

```agda
#-inj : (m n : ℕ) → # m ≡ # n → m ≡ n
#-inj m n #m≡#n with m ≟ n
... | eq m≡n = m≡n
... | lt m<n = ⊥₀-rec (∈-irrefl (# n) (subst (_∈ᵗ # n) #m≡#n (#mono m n m<n)))
... | gt n<m = ⊥₀-rec (∈-irrefl (# m) (subst (_∈ᵗ # m) (sym #m≡#n) (#mono n m n<m)))
```

<!--en-->
**Lemma** (`#-inj′`{.Agda}) The same statement with `m`{.Agda} and `n`{.Agda} implicit, the form in which `FOL.Coding`{.Agda} takes the injectivity of its map from the natural numbers.
<!--zh-->
**引理** (`#-inj′`{.Agda}) 同一陈述，只是 `m`{.Agda} 与 `n`{.Agda} 为隐式参数；`FOL.Coding`{.Agda} 正是以这种形式接收其自然数映射的单射性。
<!--ja-->
**補題** (`#-inj′`{.Agda}) `m`{.Agda} と `n`{.Agda} を暗黙引数にした同じ主張である。`FOL.Coding`{.Agda} は自然数からの写像の単射性をこの形で受け取る。
<!--/-->

```agda
#-inj′ : ∀ {m n} → # m ≡ # n → m ≡ n
#-inj′ {m} {n} = #-inj m n
```

<!--en-->
## Kuratowski pairs

The unordered pair `⁅ a , b ⁆`{.Agda} of the preceding chapter cannot serve as the pairing. Its members are `a`{.Agda} and `b`{.Agda} with no order between them, so it does not record which entry comes first. Kuratowski's pair records the order by a singleton. The pair of `a`{.Agda} and `b`{.Agda} is the set whose members are the singleton `⁅ a ⁆s`{.Agda} and the unordered pair `⁅ a , b ⁆`{.Agda}. The first entry is read off the singleton, and the second off the unordered pair. We first collect what membership and equality say about singletons and unordered pairs. These lemmas are private to the chapter.

**Construction** (`inl∈⁅,⁆`{.Agda} `inr∈⁅,⁆`{.Agda}) An element equal to an entry of `⁅ a , b ⁆`{.Agda} belongs to it.

- `inl∈⁅,⁆`{.Agda} treats the first entry, by `pair←`{.Agda} at the left alternative.
- `inr∈⁅,⁆`{.Agda} treats the second entry, by `pair←`{.Agda} at the right alternative.
<!--zh-->
## Kuratowski 有序对

上一章的无序对 `⁅ a , b ⁆`{.Agda} 不能充当配对：它的元素是 `a`{.Agda} 与 `b`{.Agda}，两者之间没有次序，所以它不记录哪一项在前。Kuratowski 的做法用单元素集记录次序。`a`{.Agda} 与 `b`{.Agda} 的有序对，是以单元素集 `⁅ a ⁆s`{.Agda} 和无序对 `⁅ a , b ⁆`{.Agda} 为元素的集合；第一项从单元素集读出，第二项从无序对读出。我们先汇集成员关系与相等关于单元素集和无序对的结论。这些引理是本章私有的。

**构造** (`inl∈⁅,⁆`{.Agda} `inr∈⁅,⁆`{.Agda}) 等于 `⁅ a , b ⁆`{.Agda} 某一项的元素属于它。

- `inl∈⁅,⁆`{.Agda} 处理第一项：对左选项用 `pair←`{.Agda}。
- `inr∈⁅,⁆`{.Agda} 处理第二项：对右选项用 `pair←`{.Agda}。
<!--ja-->
## Kuratowski の順序対

前章の非順序対 `⁅ a , b ⁆`{.Agda} は対の操作として使えない。その要素は `a`{.Agda} と `b`{.Agda} であって両者の間に順序はなく、どちらの項が先かを記録しないからである。Kuratowski の対は一元集合によって順序を記録する。`a`{.Agda} と `b`{.Agda} の対とは、一元集合 `⁅ a ⁆s`{.Agda} と非順序対 `⁅ a , b ⁆`{.Agda} を要素とする集合であり、第一項は一元集合から、第二項は非順序対から読み取る。まず、帰属と等しさが一元集合と非順序対について述べることをまとめる。これらの補題は本章の私的な定義である。

**構成** (`inl∈⁅,⁆`{.Agda} `inr∈⁅,⁆`{.Agda}) `⁅ a , b ⁆`{.Agda} の項に等しい元はそれに属する。

- `inl∈⁅,⁆`{.Agda} は第一項を扱い、左の選択肢に `pair←`{.Agda} を使う。
- `inr∈⁅,⁆`{.Agda} は第二項を扱い、右の選択肢に `pair←`{.Agda} を使う。
<!--/-->

```agda
private
  inl∈⁅,⁆ : {a b x : V♯} → x ≡ a → x ∈ᵗ ⁅ a , b ⁆
  inl∈⁅,⁆ e = pair← ∣ inl e ∣♯
  inr∈⁅,⁆ : {a b x : V♯} → x ≡ b → x ∈ᵗ ⁅ a , b ⁆
  inr∈⁅,⁆ e = pair← ∣ inr e ∣♯
```

<!--en-->
**Lemma** (`singl-inj`{.Agda}) For sets `a`{.Agda} and `c`{.Agda}, a path `q : ⁅ a ⁆s ≡ ⁅ c ⁆s`{.Agda} gives `a ≡ c`{.Agda}. The set `a`{.Agda} belongs to `⁅ a ⁆s`{.Agda} by `singl←`{.Agda}, hence to `⁅ c ⁆s`{.Agda} after transport along `q`{.Agda}, and `singl→`{.Agda} turns this membership into `a ≡ c`{.Agda}.
<!--zh-->
**引理** (`singl-inj`{.Agda}) 给定集合 `a`{.Agda} 与 `c`{.Agda}，路径 `q : ⁅ a ⁆s ≡ ⁅ c ⁆s`{.Agda} 给出 `a ≡ c`{.Agda}。集合 `a`{.Agda} 由 `singl←`{.Agda} 属于 `⁅ a ⁆s`{.Agda}，沿 `q`{.Agda} 传输后属于 `⁅ c ⁆s`{.Agda}，`singl→`{.Agda} 再把这个成员关系变成 `a ≡ c`{.Agda}。
<!--ja-->
**補題** (`singl-inj`{.Agda}) 集合 `a`{.Agda} と `c`{.Agda} に対し、パス `q : ⁅ a ⁆s ≡ ⁅ c ⁆s`{.Agda} から `a ≡ c`{.Agda} が得られる。集合 `a`{.Agda} は `singl←`{.Agda} により `⁅ a ⁆s`{.Agda} に属し、`q`{.Agda} に沿って輸送すると `⁅ c ⁆s`{.Agda} に属する。`singl→`{.Agda} がこの帰属を `a ≡ c`{.Agda} に変える。
<!--/-->

```agda
  singl-inj : {a c : V♯} → ⁅ a ⁆s ≡ ⁅ c ⁆s → a ≡ c
  singl-inj {a} q = singl→ (subst (a ∈ᵗ_) q (singl← refl))
```

<!--en-->
**Lemma** (`singl≡pair`{.Agda}) For sets `a`{.Agda}, `c`{.Agda} and `d`{.Agda}, a path `q : ⁅ a ⁆s ≡ ⁅ c , d ⁆`{.Agda} gives `c ≡ a`{.Agda} and `d ≡ a`{.Agda}. Both `c`{.Agda} and `d`{.Agda} belong to `⁅ c , d ⁆`{.Agda}, by `inl∈⁅,⁆`{.Agda} and `inr∈⁅,⁆`{.Agda}. Transport along the reversed path puts them in `⁅ a ⁆s`{.Agda}, and `singl→`{.Agda} identifies each with `a`{.Agda}.
<!--zh-->
**引理** (`singl≡pair`{.Agda}) 给定集合 `a`{.Agda}、`c`{.Agda}、`d`{.Agda}，路径 `q : ⁅ a ⁆s ≡ ⁅ c , d ⁆`{.Agda} 给出 `c ≡ a`{.Agda} 与 `d ≡ a`{.Agda}。由 `inl∈⁅,⁆`{.Agda} 与 `inr∈⁅,⁆`{.Agda}，`c`{.Agda} 与 `d`{.Agda} 都属于 `⁅ c , d ⁆`{.Agda}。沿反转的路径传输，它们属于 `⁅ a ⁆s`{.Agda}，`singl→`{.Agda} 再把它们各自等同于 `a`{.Agda}。
<!--ja-->
**補題** (`singl≡pair`{.Agda}) 集合 `a`{.Agda}、`c`{.Agda}、`d`{.Agda} に対し、パス `q : ⁅ a ⁆s ≡ ⁅ c , d ⁆`{.Agda} から `c ≡ a`{.Agda} と `d ≡ a`{.Agda} が得られる。`inl∈⁅,⁆`{.Agda} と `inr∈⁅,⁆`{.Agda} により、`c`{.Agda} と `d`{.Agda} はどちらも `⁅ c , d ⁆`{.Agda} に属する。反転したパスに沿って輸送するとそれらは `⁅ a ⁆s`{.Agda} に属し、`singl→`{.Agda} がそれぞれを `a`{.Agda} と同一視する。
<!--/-->

```agda
  singl≡pair : {a c d : V♯} → ⁅ a ⁆s ≡ ⁅ c , d ⁆ → (c ≡ a) × (d ≡ a)
  singl≡pair {a} {c} {d} q =
      singl→ (subst (c ∈ᵗ_) (sym q) (inl∈⁅,⁆ {a = c} {b = d} refl))
    , singl→ (subst (d ∈ᵗ_) (sym q) (inr∈⁅,⁆ {a = c} {b = d} refl))
```

<!--en-->
**Construction** (`pr`{.Agda}) For sets `a`{.Agda} and `b`{.Agda}, the Kuratowski pair `pr a b`{.Agda} is `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}.
<!--zh-->
**构造** (`pr`{.Agda}) 给定集合 `a`{.Agda} 与 `b`{.Agda}，Kuratowski 有序对 `pr a b`{.Agda} 是 `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda}。
<!--ja-->
**構成** (`pr`{.Agda}) 集合 `a`{.Agda} と `b`{.Agda} に対し、Kuratowski の順序対 `pr a b`{.Agda} は `⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆`{.Agda} である。
<!--/-->

```agda
pr : V♯ → V♯ → V♯
pr a b = ⁅ ⁅ a ⁆s , ⁅ a , b ⁆ ⁆
```

<!--en-->
**Lemma** (`pr-inj`{.Agda}) For sets `a`{.Agda}, `b`{.Agda}, `c`{.Agda} and `d`{.Agda}, a path `p : pr a b ≡ pr c d`{.Agda} gives `a ≡ c`{.Agda} and `b ≡ d`{.Agda}.

**Proof** Along `p`{.Agda}, each member of `pr a b`{.Agda} is a member of `pr c d`{.Agda}, so by `pair→`{.Agda} it equals `⁅ c ⁆s`{.Agda} or `⁅ c , d ⁆`{.Agda}. This disjunction is a sheaf existential. Both goals are paths in `V♯`{.Agda}, whose type `Path♯`{.Agda} is a null proposition by `nullPath`{.Agda}, so `rec♯`{.Agda} may eliminate it; every case split below is such an elimination. The table lists the four cases for the two members of `pr a b`{.Agda}. The last two need the degenerate case `a ≡ b`{.Agda}, in which `⁅ a , b ⁆`{.Agda} has the same members as a singleton. We prove `a ≡ c`{.Agda} first.

| member of `pr a b`{.Agda} | equals | conclusion |
|---|---|---|
| `⁅ a ⁆s`{.Agda} | `⁅ c ⁆s`{.Agda} | `a ≡ c`{.Agda} by `singl-inj`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⁅ c , d ⁆`{.Agda} | `c ≡ a`{.Agda} by `singl≡pair`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⁅ c ⁆s`{.Agda} | `b ≡ c`{.Agda}, hence `a ≡ b`{.Agda}: degenerate |
| `⁅ a , b ⁆`{.Agda} | `⁅ c , d ⁆`{.Agda} | `b ≡ c`{.Agda} (degenerate) or `b ≡ d`{.Agda} |
: The members of `pr a b`{.Agda} as members of `pr c d`{.Agda}
<!--zh-->
**引理** (`pr-inj`{.Agda}) 给定集合 `a`{.Agda}、`b`{.Agda}、`c`{.Agda}、`d`{.Agda}，路径 `p : pr a b ≡ pr c d`{.Agda} 给出 `a ≡ c`{.Agda} 与 `b ≡ d`{.Agda}。

**证明** 沿 `p`{.Agda}，`pr a b`{.Agda} 的每个元素都是 `pr c d`{.Agda} 的元素，所以由 `pair→`{.Agda}，它等于 `⁅ c ⁆s`{.Agda} 或 `⁅ c , d ⁆`{.Agda}。这个析取是层化存在量化。两个目标都是 `V♯`{.Agda} 中的路径，其类型 `Path♯`{.Agda} 由 `nullPath`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 可以消去它；下面的每次分情形都是这样的消去。下表列出 `pr a b`{.Agda} 两个元素的四种情形。后两种需要退化情形 `a ≡ b`{.Agda}：这时 `⁅ a , b ⁆`{.Agda} 与一个单元素集有相同的元素。我们先证 `a ≡ c`{.Agda}。

| `pr a b`{.Agda} 的元素 | 等于 | 结论 |
|---|---|---|
| `⁅ a ⁆s`{.Agda} | `⁅ c ⁆s`{.Agda} | 由 `singl-inj`{.Agda} 得 `a ≡ c`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⁅ c , d ⁆`{.Agda} | 由 `singl≡pair`{.Agda} 得 `c ≡ a`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⁅ c ⁆s`{.Agda} | `b ≡ c`{.Agda}，从而 `a ≡ b`{.Agda}：退化 |
| `⁅ a , b ⁆`{.Agda} | `⁅ c , d ⁆`{.Agda} | `b ≡ c`{.Agda} (退化) 或 `b ≡ d`{.Agda} |
: `pr a b`{.Agda} 的元素作为 `pr c d`{.Agda} 的元素
<!--ja-->
**補題** (`pr-inj`{.Agda}) 集合 `a`{.Agda}、`b`{.Agda}、`c`{.Agda}、`d`{.Agda} に対し、パス `p : pr a b ≡ pr c d`{.Agda} から `a ≡ c`{.Agda} と `b ≡ d`{.Agda} が得られる。

**証明** `p`{.Agda} に沿えば、`pr a b`{.Agda} の各要素は `pr c d`{.Agda} の要素であり、`pair→`{.Agda} により `⁅ c ⁆s`{.Agda} または `⁅ c , d ⁆`{.Agda} に等しい。この選言は層化存在量化である。二つのゴールはどちらも `V♯`{.Agda} のパスであり、その型 `Path♯`{.Agda} は `nullPath`{.Agda} により零化命題なので、`rec♯`{.Agda} でこれを除去できる。以下の場合分けはすべてこの除去である。表は `pr a b`{.Agda} の二つの要素について四つの場合を挙げる。後の二つには退化した場合 `a ≡ b`{.Agda} が必要であり、このとき `⁅ a , b ⁆`{.Agda} は一元集合と同じ要素をもつ。まず `a ≡ c`{.Agda} を示す。

| `pr a b`{.Agda} の要素 | 等しいもの | 結論 |
|---|---|---|
| `⁅ a ⁆s`{.Agda} | `⁅ c ⁆s`{.Agda} | `singl-inj`{.Agda} により `a ≡ c`{.Agda} |
| `⁅ a ⁆s`{.Agda} | `⁅ c , d ⁆`{.Agda} | `singl≡pair`{.Agda} により `c ≡ a`{.Agda} |
| `⁅ a , b ⁆`{.Agda} | `⁅ c ⁆s`{.Agda} | `b ≡ c`{.Agda}、よって `a ≡ b`{.Agda}：退化 |
| `⁅ a , b ⁆`{.Agda} | `⁅ c , d ⁆`{.Agda} | `b ≡ c`{.Agda} (退化) または `b ≡ d`{.Agda} |
: `pr c d`{.Agda} の要素としての `pr a b`{.Agda} の要素
<!--/-->

```agda
pr-inj : ∀ {a b c d} → pr a b ≡ pr c d → (a ≡ c) × (b ≡ d)
pr-inj {a} {b} {c} {d} p = a≡c , b≡d
  where
  a≡c : a ≡ c
```

<!--en-->
The singleton `⁅ a ⁆s`{.Agda} is the first entry of `pr a b`{.Agda} (`inl∈⁅,⁆`{.Agda}), so it belongs to `pr c d`{.Agda} after transport along `p`{.Agda}. Split on what it equals. If it equals `⁅ c ⁆s`{.Agda}, `singl-inj`{.Agda} gives `a ≡ c`{.Agda}. If it equals `⁅ c , d ⁆`{.Agda}, `singl≡pair`{.Agda} gives `c ≡ a`{.Agda}, which we reverse.
<!--zh-->
单元素集 `⁅ a ⁆s`{.Agda} 是 `pr a b`{.Agda} 的第一项 (`inl∈⁅,⁆`{.Agda})，所以沿 `p`{.Agda} 传输后属于 `pr c d`{.Agda}。按它等于什么分情形。若它等于 `⁅ c ⁆s`{.Agda}，`singl-inj`{.Agda} 给出 `a ≡ c`{.Agda}。若它等于 `⁅ c , d ⁆`{.Agda}，`singl≡pair`{.Agda} 给出 `c ≡ a`{.Agda}，再把它反转。
<!--ja-->
一元集合 `⁅ a ⁆s`{.Agda} は `pr a b`{.Agda} の第一項である (`inl∈⁅,⁆`{.Agda}) ので、`p`{.Agda} に沿って輸送すると `pr c d`{.Agda} に属する。それが何に等しいかで場合分けする。`⁅ c ⁆s`{.Agda} に等しければ、`singl-inj`{.Agda} が `a ≡ c`{.Agda} を与える。`⁅ c , d ⁆`{.Agda} に等しければ、`singl≡pair`{.Agda} が `c ≡ a`{.Agda} を与え、それを反転する。
<!--/-->

```agda
  a≡c = rec♯ (Path♯ a c) (nullPath a c) (⊎-rec singl-inj (λ e → sym (singl≡pair e .fst)))
    (pair→ (subst (⁅ a ⁆s ∈ᵗ_) p (inl∈⁅,⁆ {b = ⁅ a , b ⁆} refl)))
```

<!--en-->
The second entries are harder, because they are read off unordered pairs. We first treat the degenerate case in the helper `d≡b-from-K`{.Agda}: if `a ≡ b`{.Agda}, then `d ≡ b`{.Agda}. Here we use the second member of `pr c d`{.Agda}. The unordered pair `⁅ c , d ⁆`{.Agda} belongs to `pr c d`{.Agda}, hence to `pr a b`{.Agda} along the reversed `p`{.Agda}, so it equals `⁅ a ⁆s`{.Agda} or `⁅ a , b ⁆`{.Agda}. If it equals `⁅ a ⁆s`{.Agda}, `singl≡pair`{.Agda} gives `d ≡ a`{.Agda}, and `a ≡ b`{.Agda} finishes.
<!--zh-->
第二项更难，因为它们要从无序对读出。我们先在辅助定义 `d≡b-from-K`{.Agda} 中处理退化情形：若 `a ≡ b`{.Agda}，则 `d ≡ b`{.Agda}。这里用到 `pr c d`{.Agda} 的第二个元素。无序对 `⁅ c , d ⁆`{.Agda} 属于 `pr c d`{.Agda}，沿反转的 `p`{.Agda} 属于 `pr a b`{.Agda}，所以它等于 `⁅ a ⁆s`{.Agda} 或 `⁅ a , b ⁆`{.Agda}。若它等于 `⁅ a ⁆s`{.Agda}，`singl≡pair`{.Agda} 给出 `d ≡ a`{.Agda}，再接上 `a ≡ b`{.Agda} 即得。
<!--ja-->
第二項は非順序対から読み取るので、より難しい。まず補助定義 `d≡b-from-K`{.Agda} で退化した場合を扱う。`a ≡ b`{.Agda} ならば `d ≡ b`{.Agda} である。ここでは `pr c d`{.Agda} の第二の要素を使う。非順序対 `⁅ c , d ⁆`{.Agda} は `pr c d`{.Agda} に属し、反転した `p`{.Agda} に沿って `pr a b`{.Agda} に属するので、`⁅ a ⁆s`{.Agda} または `⁅ a , b ⁆`{.Agda} に等しい。`⁅ a ⁆s`{.Agda} に等しければ、`singl≡pair`{.Agda} が `d ≡ a`{.Agda} を与え、`a ≡ b`{.Agda} をつなげば結論が出る。
<!--/-->

```agda
  d≡b-from-K : a ≡ b → d ≡ b
  d≡b-from-K a≡b = rec♯ (Path♯ d b) (nullPath d b)
    (⊎-rec
      (λ e → singl≡pair (sym e) .snd ∙ a≡b)
```

<!--en-->
If it equals `⁅ a , b ⁆`{.Agda}, then `d`{.Agda}, the second entry of `⁅ c , d ⁆`{.Agda}, belongs to `⁅ a , b ⁆`{.Agda}, so `pair→`{.Agda} gives `d ≡ a`{.Agda} or `d ≡ b`{.Agda}. The first alternative again uses `a ≡ b`{.Agda}, and the second is the goal.
<!--zh-->
若它等于 `⁅ a , b ⁆`{.Agda}，则 `⁅ c , d ⁆`{.Agda} 的第二项 `d`{.Agda} 属于 `⁅ a , b ⁆`{.Agda}，于是 `pair→`{.Agda} 给出 `d ≡ a`{.Agda} 或 `d ≡ b`{.Agda}。第一个选项同样接上 `a ≡ b`{.Agda}，第二个选项就是目标。
<!--ja-->
`⁅ a , b ⁆`{.Agda} に等しければ、`⁅ c , d ⁆`{.Agda} の第二項 `d`{.Agda} は `⁅ a , b ⁆`{.Agda} に属するので、`pair→`{.Agda} が `d ≡ a`{.Agda} または `d ≡ b`{.Agda} を与える。第一の選択肢でもふたたび `a ≡ b`{.Agda} をつなぎ、第二の選択肢がゴールである。
<!--/-->

```agda
      (λ e → rec♯ (Path♯ d b) (nullPath d b)
        (⊎-rec (λ d≡a → d≡a ∙ a≡b) (λ d≡b → d≡b))
        (pair→ (subst (d ∈ᵗ_) e (inr∈⁅,⁆ {a = c} refl)))))
```

<!--en-->
The split itself is `pair→`{.Agda} applied to the membership of `⁅ c , d ⁆`{.Agda} in `pr a b`{.Agda}, obtained along the reversed `p`{.Agda}.
<!--zh-->
这次分情形本身，是对 `⁅ c , d ⁆`{.Agda} 属于 `pr a b`{.Agda} 的成员关系应用 `pair→`{.Agda}；这个成员关系沿反转的 `p`{.Agda} 得到。
<!--ja-->
この場合分けそのものは、反転した `p`{.Agda} に沿って得た `⁅ c , d ⁆`{.Agda} の `pr a b`{.Agda} への帰属に `pair→`{.Agda} を適用したものである。
<!--/-->

```agda
    (pair→ (subst (⁅ c , d ⁆ ∈ᵗ_) (sym p) (inr∈⁅,⁆ {a = ⁅ c ⁆s} refl)))
```

<!--en-->
For `b ≡ d`{.Agda}, the unordered pair `⁅ a , b ⁆`{.Agda} belongs to `pr a b`{.Agda}, hence to `pr c d`{.Agda} along `p`{.Agda}, so it equals `⁅ c ⁆s`{.Agda} or `⁅ c , d ⁆`{.Agda}. If it equals `⁅ c ⁆s`{.Agda}, `singl≡pair`{.Agda} gives `b ≡ c`{.Agda}. With `a ≡ c`{.Agda} this gives `a ≡ b`{.Agda}, so the degenerate case gives `d ≡ b`{.Agda}, which we reverse.
<!--zh-->
再证 `b ≡ d`{.Agda}。无序对 `⁅ a , b ⁆`{.Agda} 属于 `pr a b`{.Agda}，沿 `p`{.Agda} 属于 `pr c d`{.Agda}，所以它等于 `⁅ c ⁆s`{.Agda} 或 `⁅ c , d ⁆`{.Agda}。若它等于 `⁅ c ⁆s`{.Agda}，`singl≡pair`{.Agda} 给出 `b ≡ c`{.Agda}。结合 `a ≡ c`{.Agda} 得 `a ≡ b`{.Agda}，于是退化情形给出 `d ≡ b`{.Agda}，再把它反转。
<!--ja-->
次に `b ≡ d`{.Agda} を示す。非順序対 `⁅ a , b ⁆`{.Agda} は `pr a b`{.Agda} に属し、`p`{.Agda} に沿って `pr c d`{.Agda} に属するので、`⁅ c ⁆s`{.Agda} または `⁅ c , d ⁆`{.Agda} に等しい。`⁅ c ⁆s`{.Agda} に等しければ、`singl≡pair`{.Agda} が `b ≡ c`{.Agda} を与える。`a ≡ c`{.Agda} と合わせて `a ≡ b`{.Agda} となるので、退化した場合が `d ≡ b`{.Agda} を与え、それを反転する。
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
若它等于 `⁅ c , d ⁆`{.Agda}，则 `b`{.Agda} 属于 `⁅ c , d ⁆`{.Agda}，于是 `b ≡ c`{.Agda} 或 `b ≡ d`{.Agda}。第一个选项和前面一样化归为退化情形，第二个选项就是目标。
<!--ja-->
`⁅ c , d ⁆`{.Agda} に等しければ、`b`{.Agda} は `⁅ c , d ⁆`{.Agda} に属するので、`b ≡ c`{.Agda} または `b ≡ d`{.Agda} となる。第一の選択肢は先と同じく退化した場合に帰着し、第二の選択肢がゴールである。
<!--/-->

```agda
      (λ e → rec♯ (Path♯ b d) (nullPath b d)
        (⊎-rec (λ b≡c → sym (d≡b-from-K (a≡c ∙ sym b≡c))) (λ b≡d → b≡d))
        (pair→ (subst (b ∈ᵗ_) e (inr∈⁅,⁆ {a = a} refl)))))
```

<!--en-->
The split itself is `pair→`{.Agda} applied to the membership of `⁅ a , b ⁆`{.Agda} in `pr c d`{.Agda}, obtained along `p`{.Agda}. Thus `b ≡ d`{.Agda} in every case, and `pr`{.Agda} is injective.
<!--zh-->
这次分情形本身，是对 `⁅ a , b ⁆`{.Agda} 属于 `pr c d`{.Agda} 的成员关系应用 `pair→`{.Agda}；这个成员关系沿 `p`{.Agda} 得到。因此在每种情形下都有 `b ≡ d`{.Agda}，`pr`{.Agda} 是单射。
<!--ja-->
この場合分けそのものは、`p`{.Agda} に沿って得た `⁅ a , b ⁆`{.Agda} の `pr c d`{.Agda} への帰属に `pair→`{.Agda} を適用したものである。したがってどの場合も `b ≡ d`{.Agda} であり、`pr`{.Agda} は単射である。
<!--/-->

```agda
    (pair→ (subst (⁅ a , b ⁆ ∈ᵗ_) p (inr∈⁅,⁆ {a = ⁅ a ⁆s} refl)))
```

<!--en-->
## The coding

The generic construction takes a structure, a pairing with its injectivity, and a map from the natural numbers with its injectivity. Of the structure it uses only the carrier, so the structure `𝒮̃ᵥ`{.Agda} with carrier `V♯`{.Agda} serves.

**Construction** (`VCode`{.Agda}) The coding of the cumulative hierarchy is the instance of `FOL.Coding`{.Agda} at `𝒮̃ᵥ`{.Agda}, `pr`{.Agda} with `pr-inj`{.Agda}, and `#_`{.Agda} with `#-inj′`{.Agda}. It codes the terms and formulas whose constant names are elements of `V♯`{.Agda} as elements of `V♯`{.Agda}, and distinct formulas over the same context receive distinct codes.
<!--zh-->
## 编码

通用构造接收一个结构、一个配对及其单射性，以及一个从自然数出发的映射及其单射性。它只用到结构的载体，所以载体为 `V♯`{.Agda} 的结构 `𝒮̃ᵥ`{.Agda} 即可。

**构造** (`VCode`{.Agda}) 累积层级的编码，是 `FOL.Coding`{.Agda} 在 `𝒮̃ᵥ`{.Agda}、`pr`{.Agda} 及 `pr-inj`{.Agda}、`#_`{.Agda} 及 `#-inj′`{.Agda} 上的实例。它把常元名为 `V♯`{.Agda} 中元素的词项与公式编码为 `V♯`{.Agda} 的元素，同一语境下不同的公式得到不同的码。
<!--ja-->
## 符号化

一般的な構成は、構造、対の操作とその単射性、自然数からの写像とその単射性を受け取る。構造については台しか使わないので、台が `V♯`{.Agda} である構造 `𝒮̃ᵥ`{.Agda} で足りる。

**構成** (`VCode`{.Agda}) 累積階層の符号化は、`𝒮̃ᵥ`{.Agda}、`pr`{.Agda} と `pr-inj`{.Agda}、`#_`{.Agda} と `#-inj′`{.Agda} における `FOL.Coding`{.Agda} の実例である。これは定数名が `V♯`{.Agda} の元である項と論理式を `V♯`{.Agda} の元として符号化し、同じ文脈の異なる論理式には異なる符号を与える。
<!--/-->

```agda
module VCode = FOL.Coding {ℓ} 𝒮̃ᵥ pr pr-inj #_ #-inj′
```

<!--en-->
## Recap

The [numerals]{.term-ref #numeral} are injective (`#-inj`{.Agda}, and `#-inj′`{.Agda} with implicit arguments): a smaller [numeral]{.term-ref #numeral} belongs to a larger one (`#mono`{.Agda}), and no set belongs to itself. The Kuratowski pair `pr`{.Agda} is injective (`pr-inj`{.Agda}), by what membership and equality say about singletons and unordered pairs (`singl-inj`{.Agda}, `singl≡pair`{.Agda}) and a separate treatment of the degenerate case `a ≡ b`{.Agda}. Its proof splits the disjunctions of `pair→`{.Agda} with `rec♯`{.Agda}, which is possible because every goal is a path in `V♯`{.Agda}. Thus the cumulative hierarchy supplies the two injective operations that the generic coding needs. With them, `VCode`{.Agda} codes terms and formulas as elements of `V♯`{.Agda}, and distinct formulas receive distinct codes. The next chapter turns to the ordinals of the hierarchy.
<!--zh-->
## 小结

[数码]{.term-ref #numeral}是单射 (`#-inj`{.Agda}，以及参数隐式的 `#-inj′`{.Agda})：较小的[数码]{.term-ref #numeral}属于较大的[数码]{.term-ref #numeral} (`#mono`{.Agda})，而没有集合属于它自身。Kuratowski 有序对 `pr`{.Agda} 是单射 (`pr-inj`{.Agda})，这来自成员关系与相等关于单元素集和无序对的结论 (`singl-inj`{.Agda}、`singl≡pair`{.Agda})，以及对退化情形 `a ≡ b`{.Agda} 的单独处理。它的证明用 `rec♯`{.Agda} 分解 `pair→`{.Agda} 给出的析取；之所以可行，是因为每个目标都是 `V♯`{.Agda} 中的路径。因此累积层级提供了通用编码所需的两个单射操作。借助它们，`VCode`{.Agda} 把词项与公式编码为 `V♯`{.Agda} 的元素，不同的公式得到不同的码。下一章转向累积层级的序数。
<!--ja-->
## まとめ

[数項]{.term-ref #numeral}は単射である (`#-inj`{.Agda}、および引数を暗黙にした `#-inj′`{.Agda})。小さい[数項]{.term-ref #numeral}は大きい[数項]{.term-ref #numeral}に属し (`#mono`{.Agda})、どの集合も自分自身には属さないからである。Kuratowski の順序対 `pr`{.Agda} は単射であり (`pr-inj`{.Agda})、それは帰属と等しさが一元集合と非順序対について述べること (`singl-inj`{.Agda}、`singl≡pair`{.Agda}) と、退化した場合 `a ≡ b`{.Agda} の別扱いによる。その証明は `pair→`{.Agda} が与える選言を `rec♯`{.Agda} で分解する。これができるのは、どのゴールも `V♯`{.Agda} のパスだからである。したがって累積階層は、一般的な符号化が必要とする二つの単射な操作を与える。それらにより `VCode`{.Agda} は項と論理式を `V♯`{.Agda} の元として符号化し、異なる論理式に異なる符号を与える。次章では累積階層の順序数を扱う。
<!--/-->
