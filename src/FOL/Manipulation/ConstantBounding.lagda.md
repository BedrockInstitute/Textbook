```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.ConstantBounding where
```

<!--en-->
# Constant bounding
<!--zh-->
# 常元有界性
<!--ja-->
# 定数の有界性
<!--/-->

```agda
open import Base.Prelude
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy
  using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo )
```

<!--en-->

The map `mapFo f`{.Agda} replaces every constant of a formula along a function `f : K → K'`{.Agda}. Sometimes the replacement is defined only for some constants. A predicate `P : K → Type ℓp`{.Agda} then marks the constants that have an image, and the image of `c`{.Agda} is computed from a proof `p : P c`{.Agda}. Such a partial map can act only on a formula whose constants all satisfy `P`{.Agda}, and at each constant it needs the proof. How should a formula carry these proofs?

We answer with a certificate that follows the construction of terms and formulas. We define it, show that a certificate for `P`{.Agda} also serves for every predicate that `P`{.Agda} implies, and then apply a partial map to a certified formula. The result agrees with the original once both are mapped into a common constant domain, and it keeps the original's Δ₀ witness. Everything in this chapter is syntax; no constant is given a meaning.
<!--zh-->

`mapFo f`{.Agda} 沿函数 `f : K → K'`{.Agda} 替换公式中的每个常元。有时这种替换只对一部分常元有定义：谓词 `P : K → Type ℓp`{.Agda} 标出有像的常元，而 `c`{.Agda} 的像要由一个证明 `p : P c`{.Agda} 算出。这样的部分映射只能作用于常元都满足 `P`{.Agda} 的公式，并且在每个常元处都需要相应的证明。公式应当怎样携带这些证明？

我们的回答是一份随词项与公式的构造而定的证书。我们先定义它，再证明 `P`{.Agda} 的证书也是 `P`{.Agda} 所蕴涵的任何谓词的证书，最后把部分映射作用于带证书的公式。把结果与原公式都映入一个公共常元域后，二者相同；结果还保留原公式的 Δ₀ 见证。本章只涉及语法，不为任何常元指定含义。
<!--ja-->

`mapFo f`{.Agda} は、関数 `f : K → K'`{.Agda} に沿って論理式のすべての定数を置き換える。置き換えが一部の定数にしか定義されていないこともある。そのときは述語 `P : K → Type ℓp`{.Agda} が像をもつ定数を指定し、`c`{.Agda} の像は証明 `p : P c`{.Agda} から計算される。このような部分写像が作用できるのは、定数がすべて `P`{.Agda} を満たす論理式だけであり、しかも各定数でその証明を必要とする。論理式はこれらの証明をどのように携えればよいだろうか。

答えは、項と論理式の構成に沿って定まる証明書である。まずこれを定義し、次に `P`{.Agda} の証明書が `P`{.Agda} から含意される任意の述語の証明書にもなることを示し、最後に部分写像を証明書付きの論理式に適用する。結果と元の論理式をともに共通の定数域へ写すと両者は一致し、結果は元の論理式の Δ₀ の証拠も保つ。本章は構文だけを扱い、どの定数にも意味を与えない。
<!--/-->

<!--en-->
## The certificate

What must accompany a term before the partial map can act on it? A constant `con c`{.Agda} needs a proof of `P c`{.Agda}, while a variable `var i`{.Agda} contains no constant and needs nothing. A formula needs these proofs for each of its terms, including the bound of a bounded quantifier; its connectives and quantifiers add no requirement of their own. A certificate that collects the proofs in this way is defined by recursion on the term or formula.

**Construction** (`BoundedTm`{.Agda} `BoundedFo`{.Agda}) For a predicate `P : K → Type ℓp`{.Agda} on a constant domain `K`{.Agda}, define the certificates for terms and formulas of every [arity]{.term-ref #arity} `n`{.Agda}, with values in `Type ℓp`{.Agda}.

- `BoundedTm`{.Agda} gives `P c`{.Agda} for a constant `con c`{.Agda}, and the unit type `⊤*`{.Agda} at level `ℓp`{.Agda} for a variable.
- `BoundedFo`{.Agda} gives the product of the certificates of the parts of a formula. The parts are the two terms of an atomic formula, the two subformulas of a connective, or the bound and the body of a bounded quantifier. Falsity `⊥̇`{.Agda} gives `⊤*`{.Agda}, and an unbounded quantifier gives the certificate of its body.
<!--zh-->
## 证书

部分映射作用于词项之前，词项必须附带什么？常元 `con c`{.Agda} 需要 `P c`{.Agda} 的证明；变元 `var i`{.Agda} 不含常元，什么也不需要。公式对它的每个词项都需要这些证明，有界量词的界限也包括在内；联结词与量词本身不增加要求。按这种方式收集证明的证书，对词项或公式递归定义。

**构造** (`BoundedTm`{.Agda} `BoundedFo`{.Agda}) 给定常元域 `K`{.Agda} 上的谓词 `P : K → Type ℓp`{.Agda}，对各[元数]{.term-ref #arity} `n`{.Agda} 的词项与公式定义证书，其值位于 `Type ℓp`{.Agda}。

- `BoundedTm`{.Agda} 对常元 `con c`{.Agda} 给出 `P c`{.Agda}，对变元给出等级 `ℓp`{.Agda} 上的单元类型 `⊤*`{.Agda}。
- `BoundedFo`{.Agda} 给出公式各部分证书的积，这些部分是原子公式的两个词项、联结词的两个子公式，或有界量词的界限与公式体。假 `⊥̇`{.Agda} 给出 `⊤*`{.Agda}，无界量词给出其公式体的证书。
<!--ja-->
## 証明書

部分写像を項に適用する前に、項には何が添えられていなければならないか。定数 `con c`{.Agda} には `P c`{.Agda} の証明が要り、変数 `var i`{.Agda} は定数を含まないので何も要らない。論理式は、有界量化子の限界も含めて、そのすべての項についてこれらの証明を必要とする。結合子と量化子そのものは要求を加えない。このように証明を集める証明書を、項または論理式についての再帰で定める。

**構成** (`BoundedTm`{.Agda} `BoundedFo`{.Agda}) 定数域 `K`{.Agda} 上の述語 `P : K → Type ℓp`{.Agda} に対し、各[アリティ]{.term-ref #arity} `n`{.Agda} の項と論理式の証明書を、`Type ℓp`{.Agda} に値をとるものとして定める。

- `BoundedTm`{.Agda} は、定数 `con c`{.Agda} には `P c`{.Agda} を、変数にはレベル `ℓp`{.Agda} の単元型 `⊤*`{.Agda} を与える。
- `BoundedFo`{.Agda} は、論理式の各部分の証明書の積を与える。部分とは、原子論理式の二つの項、結合子の二つの部分論理式、または有界量化子の限界と本体である。偽 `⊥̇`{.Agda} には `⊤*`{.Agda} を、非有界量化子には本体の証明書を与える。
<!--/-->

```agda
BoundedTm : ∀ {ℓk ℓp} {K : Type ℓk} (P : K → Type ℓp) {n} → Term K n → Type ℓp
BoundedTm P (con c) = P c
BoundedTm P (var i) = ⊤*

BoundedFo : ∀ {ℓk ℓp} {K : Type ℓk} (P : K → Type ℓp) {n} → Formula K n → Type ℓp
BoundedFo P (t ∈̇ u)  = BoundedTm P t × BoundedTm P u
```

<!--en-->
The second kind of atomic formula and the propositional forms follow; a connective pairs the certificates of its two subformulas.
<!--zh-->
接下来是第二种原子公式与命题形式；联结词把两个子公式的证书配成对。
<!--ja-->
続いて第二の原子論理式と命題の形式である。結合子は二つの部分論理式の証明書を組にする。
<!--/-->

```agda
BoundedFo P (t ≐ u)  = BoundedTm P t × BoundedTm P u
BoundedFo P (φ ∧̇ ψ)  = BoundedFo P φ × BoundedFo P ψ
BoundedFo P (φ ∨̇ ψ)  = BoundedFo P φ × BoundedFo P ψ
BoundedFo P (φ ⇒̇ ψ)  = BoundedFo P φ × BoundedFo P ψ
BoundedFo P ⊥̇        = ⊤*
```

<!--en-->
A quantifier binds a variable and adds no constant. An unbounded quantifier therefore passes on the certificate of its body, and a bounded quantifier also carries the certificate of its bound.
<!--zh-->
量词约束一个变元，不增加常元，所以无界量词沿用公式体的证书；有界量词还带上界限的证书。
<!--ja-->
量化子は変数を一つ束縛するだけで定数を加えないので、非有界量化子は本体の証明書をそのまま用いる。有界量化子は限界の証明書も伴う。
<!--/-->

```agda
BoundedFo P (∃̇ φ)    = BoundedFo P φ
BoundedFo P (∀̇ φ)    = BoundedFo P φ
BoundedFo P (∀̇∈ t φ) = BoundedTm P t × BoundedFo P φ
BoundedFo P (∃̇∈ t φ) = BoundedTm P t × BoundedFo P φ
```

<!--en-->
For example, take constants `c`{.Agda} and `d`{.Agda} and the formula `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda}. Its certificate type computes to `(P c × P d) × (⊤* × P c)`{.Agda}. The constant `c`{.Agda} occurs twice and receives two proofs, one at each occurrence; the bound variable contributes only `⊤*`{.Agda}.

Why one proof per occurrence, rather than one per constant? Collecting the constants of `φ`{.Agda} without repetition would require deciding whether two occurrences are the same constant, and equality on `K`{.Agda} need not be decidable. The certificate makes no such comparison. It needs no search either. Since `BoundedFo P φ`{.Agda} is computed from `φ`{.Agda}, a function that splits on `φ`{.Agda} sees the certificate become a pair, or a proof of `P c`{.Agda} at a constant. It takes the components it needs.
<!--zh-->
例如，取常元 `c`{.Agda} 与 `d`{.Agda}，以及公式 `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda}。它的证书类型计算为 `(P c × P d) × (⊤* × P c)`{.Agda}。常元 `c`{.Agda} 出现两次，得到两份证明，每次出现各一份；约束变元只贡献 `⊤*`{.Agda}。

为什么每次出现各要一份证明，而不是每个常元一份？若要不重复地收集 `φ`{.Agda} 的常元，就得判定两次出现是否是同一个常元，而 `K`{.Agda} 上的相等未必可判定。证书不作这种比较，也不需要搜索。由于 `BoundedFo P φ`{.Agda} 由 `φ`{.Agda} 计算而来，对 `φ`{.Agda} 分情形的函数会看到证书变成一个对，或在常元处变成 `P c`{.Agda} 的证明，再从中取出所需的分量。
<!--ja-->
たとえば定数 `c`{.Agda} と `d`{.Agda}、および論理式 `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda} をとる。その証明書の型は `(P c × P d) × (⊤* × P c)`{.Agda} と計算される。定数 `c`{.Agda} は二回現れ、出現ごとに一つずつ、二つの証明を受け取る。束縛変数が寄与するのは `⊤*`{.Agda} だけである。

なぜ定数ごとではなく出現ごとに証明を一つ求めるのか。`φ`{.Agda} の定数を重複なく集めるには、二つの出現が同じ定数かどうかを判定しなければならないが、`K`{.Agda} の等しさが決定可能とは限らない。証明書はそのような比較をしない。探索も要らない。`BoundedFo P φ`{.Agda} は `φ`{.Agda} から計算されるので、`φ`{.Agda} で場合分けする関数には証明書が対として、定数では `P c`{.Agda} の証明として見え、必要な成分をそこから取り出せる。
<!--/-->

<!--en-->
## Monotonicity

A certificate is written for one predicate. If every constant that satisfies `P`{.Agda} also satisfies `Q`{.Agda}, can a `P`{.Agda}-certificate be used where a `Q`{.Agda}-certificate is required? The proofs sit at the constants, so it suffices to convert each of them. The submodule below fixes predicates `P`{.Agda} and `Q`{.Agda} on `K`{.Agda}, whose values may lie at different levels. It also fixes a pointwise implication `P⊆Q`{.Agda}, which turns each proof of `P c`{.Agda} into one of `Q c`{.Agda}.
<!--zh-->
## 单调性

证书是针对一个谓词写下的。若满足 `P`{.Agda} 的常元都满足 `Q`{.Agda}，那么 `P`{.Agda} 的证书能否用在需要 `Q`{.Agda} 的证书之处？证明都位于常元处，所以只需逐一转换。下面的子模块固定 `K`{.Agda} 上的谓词 `P`{.Agda} 与 `Q`{.Agda} (二者的值可以位于不同等级)，以及逐点蕴涵 `P⊆Q`{.Agda}，它把 `P c`{.Agda} 的每个证明变为 `Q c`{.Agda} 的证明。
<!--ja-->
## 単調性

証明書は一つの述語に対して書かれる。`P`{.Agda} を満たす定数がすべて `Q`{.Agda} を満たすなら、`Q`{.Agda} の証明書が必要な場所で `P`{.Agda} の証明書を使えるだろうか。証明は定数の位置にあるので、それぞれを変換すれば足りる。次の部分モジュールは、`K`{.Agda} 上の述語 `P`{.Agda} と `Q`{.Agda} (値は異なるレベルにあってよい) と、`P c`{.Agda} の各証明を `Q c`{.Agda} の証明に変える各点の含意 `P⊆Q`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓk ℓp ℓq} {K : Type ℓk} {P : K → Type ℓp} {Q : K → Type ℓq}
         (P⊆Q : (c : K) → P c → Q c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`BoundedTm-mono`{.Agda}) For a term `t`{.Agda}, every `P`{.Agda}-certificate of `t`{.Agda} gives a `Q`{.Agda}-certificate of `t`{.Agda}.

**Proof** Split on `t`{.Agda}. For a constant `con c`{.Agda}, the certificate is a proof of `P c`{.Agda}, and `P⊆Q c`{.Agda} converts it. For a variable, the goal is `⊤*`{.Agda} at the level of `Q`{.Agda}, and `tt*`{.Agda} fills it.
<!--zh-->
**引理** (`BoundedTm-mono`{.Agda}) 给定词项 `t`{.Agda}，`t`{.Agda} 的每个 `P`{.Agda} 证书都给出 `t`{.Agda} 的一个 `Q`{.Agda} 证书。

**证明** 对 `t`{.Agda} 分情形。对常元 `con c`{.Agda}，证书是 `P c`{.Agda} 的证明，由 `P⊆Q c`{.Agda} 转换。对变元，目标是 `Q`{.Agda} 所在等级上的 `⊤*`{.Agda}，由 `tt*`{.Agda} 给出。
<!--ja-->
**補題** (`BoundedTm-mono`{.Agda}) 項 `t`{.Agda} に対し、`t`{.Agda} の `P`{.Agda} の証明書はどれも `t`{.Agda} の `Q`{.Agda} の証明書を与える。

**証明** `t`{.Agda} で場合分けする。定数 `con c`{.Agda} では証明書は `P c`{.Agda} の証明であり、`P⊆Q c`{.Agda} がそれを変換する。変数ではゴールは `Q`{.Agda} のレベルの `⊤*`{.Agda} であり、`tt*`{.Agda} がそれを与える。
<!--/-->

```agda
  BoundedTm-mono : ∀ {n} (t : Term K n) → BoundedTm P t → BoundedTm Q t
  BoundedTm-mono (con c) p = P⊆Q c p
  BoundedTm-mono (var i) _ = tt*
```

<!--en-->
**Lemma** (`BoundedFo-mono`{.Agda}) For a formula `φ`{.Agda}, every `P`{.Agda}-certificate of `φ`{.Agda} gives a `Q`{.Agda}-certificate of the same formula.
<!--zh-->
**引理** (`BoundedFo-mono`{.Agda}) 给定公式 `φ`{.Agda}，`φ`{.Agda} 的每个 `P`{.Agda} 证书都给出同一公式的一个 `Q`{.Agda} 证书。
<!--ja-->
**補題** (`BoundedFo-mono`{.Agda}) 論理式 `φ`{.Agda} に対し、`φ`{.Agda} の `P`{.Agda} の証明書はどれも同じ論理式の `Q`{.Agda} の証明書を与える。
<!--/-->

```agda
  BoundedFo-mono : ∀ {n} (φ : Formula K n) → BoundedFo P φ → BoundedFo Q φ
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. For an atomic formula, the certificate is a pair of term certificates, and `BoundedTm-mono`{.Agda} converts each of them.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。对原子公式，证书是两个词项证书组成的对，`BoundedTm-mono`{.Agda} 分别转换它们。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子論理式では証明書は二つの項の証明書の対であり、`BoundedTm-mono`{.Agda} がそれぞれを変換する。
<!--/-->

```agda
  BoundedFo-mono (t ∈̇ u)  (ht , hu) = BoundedTm-mono t ht , BoundedTm-mono u hu
  BoundedFo-mono (t ≐ u)  (ht , hu) = BoundedTm-mono t ht , BoundedTm-mono u hu
```

<!--en-->
For a connective, the induction hypotheses convert the certificates of both subformulas. Falsity needs only `tt*`{.Agda}.
<!--zh-->
对联结词，归纳假设转换两个子公式的证书。假只需要 `tt*`{.Agda}。
<!--ja-->
結合子では、帰納法の仮定が二つの部分論理式の証明書を変換する。偽には `tt*`{.Agda} だけで足りる。
<!--/-->

```agda
  BoundedFo-mono (φ ∧̇ ψ)  (hφ , hψ) = BoundedFo-mono φ hφ , BoundedFo-mono ψ hψ
  BoundedFo-mono (φ ∨̇ ψ)  (hφ , hψ) = BoundedFo-mono φ hφ , BoundedFo-mono ψ hψ
  BoundedFo-mono (φ ⇒̇ ψ)  (hφ , hψ) = BoundedFo-mono φ hφ , BoundedFo-mono ψ hψ
  BoundedFo-mono ⊥̇        _         = tt*
```

<!--en-->
An unbounded quantifier converts the certificate of its body by the induction hypothesis. A bounded quantifier also converts the certificate of its bound with `BoundedTm-mono`{.Agda}, since the bound may contain constants. Thus every certificate for `P`{.Agda} becomes one for `Q`{.Agda}.
<!--zh-->
无界量词经归纳假设转换公式体的证书。有界量词还要用 `BoundedTm-mono`{.Agda} 转换界限的证书，因为界限可能含有常元。因此，`P`{.Agda} 的每份证书都变为 `Q`{.Agda} 的证书。
<!--ja-->
非有界量化子は、帰納法の仮定によって本体の証明書を変換する。有界量化子では、限界が定数を含みうるので、その証明書も `BoundedTm-mono`{.Agda} で変換する。したがって、`P`{.Agda} のどの証明書も `Q`{.Agda} の証明書になる。
<!--/-->

```agda
  BoundedFo-mono (∃̇ φ)    hφ        = BoundedFo-mono φ hφ
  BoundedFo-mono (∀̇ φ)    hφ        = BoundedFo-mono φ hφ
  BoundedFo-mono (∀̇∈ t φ) (ht , hφ) = BoundedTm-mono t ht , BoundedFo-mono φ hφ
  BoundedFo-mono (∃̇∈ t φ) (ht , hφ) = BoundedTm-mono t ht , BoundedFo-mono φ hφ
```
</div>
</details>

<!--en-->
## Relabelling along a partial map

We now apply a partial map to a certified formula. We first define the application on terms and formulas. We then show that the result agrees with the original in a common constant domain, and finally that it keeps the original's Δ₀ witness.

The data are as follows. A predicate `P`{.Agda} on the source constant domain `K`{.Agda} and a map `down : (c : K) → P c → K'`{.Agda} into the target constant domain `K'`{.Agda} form the partial map. A map defined on all of `K`{.Agda} would not do. If `K'`{.Agda} consists of the pairs of a constant `c`{.Agda} and a proof of `P c`{.Agda}, a constant without such a proof has no image. To compare a formula over `K`{.Agda} with one over `K'`{.Agda}, we also fix a common constant domain `W`{.Agda} with maps `fromK : K → W`{.Agda} and `fromK' : K' → W`{.Agda}. The partial map must respect them: `down-correct`{.Agda} gives, for every `c`{.Agda} and `p : P c`{.Agda}, a path `fromK' (down c p) ≡ fromK c`{.Agda}.

For example, take `K'`{.Agda} to be `Σ[ c ∶ K ] P c`{.Agda}, `W`{.Agda} to be `K`{.Agda} itself, `fromK`{.Agda} to be `id`{.Agda}, and `fromK'`{.Agda} to be the first projection `λ x → x .fst`{.Agda}. The partial map `λ c p → c , p`{.Agda} pairs a constant with its proof, and `down-correct`{.Agda} holds by `refl`{.Agda}, since the first projection of `(c , p)`{.Agda} is `c`{.Agda}. The submodule `Relabel`{.Agda} fixes these data in general.
<!--zh-->
## 沿部分映射作常元改名

现在把部分映射作用于带证书的公式。我们先在词项与公式上定义这一作用，再证明结果在公共常元域中与原公式相符，最后证明它保留原公式的 Δ₀ 见证。

所需的数据如下。源常元域 `K`{.Agda} 上的谓词 `P`{.Agda}，与映到目标常元域 `K'`{.Agda} 的映射 `down : (c : K) → P c → K'`{.Agda}，一起构成部分映射。在整个 `K`{.Agda} 上有定义的映射不够用：若 `K'`{.Agda} 由常元 `c`{.Agda} 与 `P c`{.Agda} 的证明组成的对构成，没有这种证明的常元就没有像。为了比较 `K`{.Agda} 上的公式与 `K'`{.Agda} 上的公式，我们还固定一个公共常元域 `W`{.Agda} 以及映射 `fromK : K → W`{.Agda} 与 `fromK' : K' → W`{.Agda}。部分映射必须与它们相容：`down-correct`{.Agda} 对每个 `c`{.Agda} 与 `p : P c`{.Agda} 给出路径 `fromK' (down c p) ≡ fromK c`{.Agda}。

例如，取 `K'`{.Agda} 为 `Σ[ c ∶ K ] P c`{.Agda}，`W`{.Agda} 为 `K`{.Agda} 本身，`fromK`{.Agda} 为 `id`{.Agda}，`fromK'`{.Agda} 为第一投影 `λ x → x .fst`{.Agda}。部分映射 `λ c p → c , p`{.Agda} 把常元与其证明配成对；由于 `(c , p)`{.Agda} 的第一投影就是 `c`{.Agda}，`down-correct`{.Agda} 由 `refl`{.Agda} 成立。子模块 `Relabel`{.Agda} 一般地固定这些数据。
<!--ja-->
## 部分写像に沿った定数の改名

ここで部分写像を証明書付きの論理式に適用する。まず項と論理式に対するこの作用を定義し、次に結果が共通の定数域で元の論理式と一致することを示し、最後に元の論理式の Δ₀ の証拠が保たれることを示す。

必要なデータは次のとおりである。源の定数域 `K`{.Agda} 上の述語 `P`{.Agda} と、目標の定数域 `K'`{.Agda} への写像 `down : (c : K) → P c → K'`{.Agda} が部分写像をなす。`K`{.Agda} 全体で定義された写像では足りない。`K'`{.Agda} が定数 `c`{.Agda} と `P c`{.Agda} の証明の対からなる場合、そのような証明をもたない定数には像がないからである。`K`{.Agda} 上の論理式と `K'`{.Agda} 上の論理式を比べるために、さらに共通の定数域 `W`{.Agda} と写像 `fromK : K → W`{.Agda}、`fromK' : K' → W`{.Agda} を固定する。部分写像はこれらと整合しなければならない。`down-correct`{.Agda} は、各 `c`{.Agda} と `p : P c`{.Agda} に対してパス `fromK' (down c p) ≡ fromK c`{.Agda} を与える。

たとえば `K'`{.Agda} を `Σ[ c ∶ K ] P c`{.Agda}、`W`{.Agda} を `K`{.Agda} 自身、`fromK`{.Agda} を `id`{.Agda}、`fromK'`{.Agda} を第一射影 `λ x → x .fst`{.Agda} とする。部分写像 `λ c p → c , p`{.Agda} は定数とその証明を組にし、`(c , p)`{.Agda} の第一射影は `c`{.Agda} なので、`down-correct`{.Agda} は `refl`{.Agda} で成り立つ。部分モジュール `Relabel`{.Agda} は、これらのデータを一般に固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Relabel
  {ℓk ℓk' ℓv ℓp : Level}
  {K  : Type ℓk}
  {K' : Type ℓk'}
  {W  : Type ℓv}
  (fromK  : K → W)
  (fromK' : K' → W)
  (P      : K → Type ℓp)
  (down   : (c : K) → P c → K')
  (down-correct : (c : K) (p : P c) → fromK' (down c p) ≡ fromK c)
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`relabelTm`{.Agda} `relabelFo`{.Agda}) For a term or formula over `K`{.Agda} with a `P`{.Agda}-certificate, define a term or formula over `K'`{.Agda} of the same [arity]{.term-ref #arity}. It replaces each constant by its image under `down`{.Agda}.

- `relabelTm`{.Agda} sends `con c`{.Agda} with certificate `p : P c`{.Agda} to `con (down c p)`{.Agda}, and returns a variable unchanged.
- `relabelFo`{.Agda} applies `relabelTm`{.Agda} to each term of a formula, with the certificate of that term, and keeps every connective and quantifier.
<!--zh-->
**构造** (`relabelTm`{.Agda} `relabelFo`{.Agda}) 给定 `K`{.Agda} 上带 `P`{.Agda} 证书的词项或公式，定义 `K'`{.Agda} 上[元数]{.term-ref #arity}相同的词项或公式，它把每个常元换成该常元在 `down`{.Agda} 下的像。

- `relabelTm`{.Agda} 把带证书 `p : P c`{.Agda} 的 `con c`{.Agda} 送到 `con (down c p)`{.Agda}，变元原样返回。
- `relabelFo`{.Agda} 用每个词项自己的证书对它施加 `relabelTm`{.Agda}，并保留每个联结词与量词。
<!--ja-->
**構成** (`relabelTm`{.Agda} `relabelFo`{.Agda}) `K`{.Agda} 上の項または論理式とその `P`{.Agda} の証明書に対し、各定数を `down`{.Agda} による像に置き換えた、同じ[アリティ]{.term-ref #arity}の `K'`{.Agda} 上の項または論理式を定める。

- `relabelTm`{.Agda} は、証明書 `p : P c`{.Agda} をもつ `con c`{.Agda} を `con (down c p)`{.Agda} に送り、変数はそのまま返す。
- `relabelFo`{.Agda} は、論理式の各項にその項の証明書を添えて `relabelTm`{.Agda} を適用し、結合子と量化子はすべて保つ。
<!--/-->

```agda
  relabelTm : ∀ {n} (t : Term K n) → BoundedTm P t → Term K' n
  relabelTm (con c) p = con (down c p)
  relabelTm (var i) _ = var i

  relabelFo : ∀ {n} (φ : Formula K n) → BoundedFo P φ → Formula K' n
```

<!--en-->
An atomic formula is rebuilt from its two relabelled terms, and a connective from its two relabelled subformulas; each part receives its own component of the certificate.
<!--zh-->
原子公式由改名后的两个词项重建，联结词由改名后的两个子公式重建；每个部分取证书中属于自己的分量。
<!--ja-->
原子論理式は改名した二つの項から、結合子は改名した二つの部分論理式から組み立て直される。各部分は証明書のうち自分の成分を受け取る。
<!--/-->

```agda
  relabelFo (t ∈̇ u)  (ht , hu) = relabelTm t ht ∈̇ relabelTm u hu
  relabelFo (t ≐ u)  (ht , hu) = relabelTm t ht ≐ relabelTm u hu
  relabelFo (φ ∧̇ ψ)  (hφ , hψ) = relabelFo φ hφ ∧̇ relabelFo ψ hψ
  relabelFo (φ ∨̇ ψ)  (hφ , hψ) = relabelFo φ hφ ∨̇ relabelFo ψ hψ
  relabelFo (φ ⇒̇ ψ)  (hφ , hψ) = relabelFo φ hφ ⇒̇ relabelFo ψ hψ
```

<!--en-->
Falsity has no constants. A quantifier keeps its position, and a bounded quantifier also receives its relabelled bound.
<!--zh-->
假不含常元。量词留在原位，有界量词还得到改名后的界限。
<!--ja-->
偽は定数を含まない。量化子は元の位置にとどまり、有界量化子は改名した限界も受け取る。
<!--/-->

```agda
  relabelFo ⊥̇        _         = ⊥̇
  relabelFo (∃̇ φ)    hφ        = ∃̇ relabelFo φ hφ
  relabelFo (∀̇ φ)    hφ        = ∀̇ relabelFo φ hφ
  relabelFo (∀̇∈ t φ) (ht , hφ) = ∀̇∈ (relabelTm t ht) (relabelFo φ hφ)
  relabelFo (∃̇∈ t φ) (ht , hφ) = ∃̇∈ (relabelTm t ht) (relabelFo φ hφ)
```

<!--en-->
In the example `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda} with certificate `((p₁ , q) , (tt* , p₂))`{.Agda}, `relabelFo`{.Agda} gives `(con (down c p₁) ∈̇ con (down d q)) ∧̇ ∃̇ (var zero ≐ con (down c p₂))`{.Agda}. Variables and the quantifier are untouched. The two occurrences of `c`{.Agda} receive the images of two proofs. Since `P c`{.Agda} need not be a proposition, `down c p₁`{.Agda} and `down c p₂`{.Agda} may differ in `K'`{.Agda}.

### Agreement with the original

Is `relabelFo φ h`{.Agda} the same formula as `φ`{.Agda}? The two lie over different constant domains, so no path can compare them directly. We map both into `W`{.Agda} with `mapFo`{.Agda}: the relabelled formula along `fromK'`{.Agda}, and the original along `fromK`{.Agda}. At a single constant, `down-correct`{.Agda} already says that the two routes agree. In the example, `down c p₁`{.Agda} and `down c p₂`{.Agda} may differ, but their images `fromK' (down c p₁)`{.Agda} and `fromK' (down c p₂)`{.Agda} both equal `fromK c`{.Agda}.

In the figure, the top map sends a formula `φ`{.Agda} with certificate `h`{.Agda} to `relabelFo φ h`{.Agda}, the right map is `mapFo fromK'`{.Agda}, and the diagonal map is `mapFo fromK`{.Agda}. The top map applies only to a formula with a certificate, which is shown above the triangle. The two lemmas below say that the two routes from `φ`{.Agda} to `Formula W n`{.Agda} agree.
<!--zh-->
在例子 `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda} 中，取证书 `((p₁ , q) , (tt* , p₂))`{.Agda}，`relabelFo`{.Agda} 给出 `(con (down c p₁) ∈̇ con (down d q)) ∧̇ ∃̇ (var zero ≐ con (down c p₂))`{.Agda}。变元与量词不变。`c`{.Agda} 的两次出现得到两份证明的像。由于 `P c`{.Agda} 未必是命题，`down c p₁`{.Agda} 与 `down c p₂`{.Agda} 在 `K'`{.Agda} 中可能不同。

### 与原公式相符

`relabelFo φ h`{.Agda} 与 `φ`{.Agda} 是同一条公式吗？二者位于不同的常元域上，无法直接用路径比较。我们用 `mapFo`{.Agda} 把二者都映入 `W`{.Agda}：改名后的公式沿 `fromK'`{.Agda}，原公式沿 `fromK`{.Agda}。在单个常元处，`down-correct`{.Agda} 已经说明两条路线一致。在例子中，`down c p₁`{.Agda} 与 `down c p₂`{.Agda} 可能不同，但它们的像 `fromK' (down c p₁)`{.Agda} 与 `fromK' (down c p₂)`{.Agda} 都等于 `fromK c`{.Agda}。

图中的上方映射把带证书 `h`{.Agda} 的公式 `φ`{.Agda} 送到 `relabelFo φ h`{.Agda}，右侧映射是 `mapFo fromK'`{.Agda}，斜向映射是 `mapFo fromK`{.Agda}。上方映射只适用于带证书的公式，证书写在三角形上方。下面两条引理说的是，从 `φ`{.Agda} 到 `Formula W n`{.Agda} 的两条路线一致。
<!--ja-->
例の `(con c ∈̇ con d) ∧̇ ∃̇ (var zero ≐ con c)`{.Agda} に証明書 `((p₁ , q) , (tt* , p₂))`{.Agda} を添えると、`relabelFo`{.Agda} は `(con (down c p₁) ∈̇ con (down d q)) ∧̇ ∃̇ (var zero ≐ con (down c p₂))`{.Agda} を与える。変数と量化子は変わらない。`c`{.Agda} の二つの出現は二つの証明の像を受け取る。`P c`{.Agda} は命題とは限らないので、`down c p₁`{.Agda} と `down c p₂`{.Agda} は `K'`{.Agda} で異なりうる。

### 元の論理式との一致

`relabelFo φ h`{.Agda} は `φ`{.Agda} と同じ論理式だろうか。両者は異なる定数域の上にあるので、パスで直接比べることはできない。そこで `mapFo`{.Agda} によって両方を `W`{.Agda} へ写す。改名した論理式は `fromK'`{.Agda} に沿って、元の論理式は `fromK`{.Agda} に沿って写す。一つの定数については、`down-correct`{.Agda} がすでに二つの経路の一致を述べている。例では `down c p₁`{.Agda} と `down c p₂`{.Agda} が異なりうるが、その像 `fromK' (down c p₁)`{.Agda} と `fromK' (down c p₂)`{.Agda} はどちらも `fromK c`{.Agda} に等しい。

図中の上の写像は、証明書 `h`{.Agda} をもつ論理式 `φ`{.Agda} を `relabelFo φ h`{.Agda} へ送り、右の写像は `mapFo fromK'`{.Agda}、斜めの写像は `mapFo fromK`{.Agda} である。上の写像は証明書をもつ論理式にだけ適用でき、その証明書は三角形の上に示してある。次の二つの補題は、`φ`{.Agda} から `Formula W n`{.Agda} への二つの経路が一致することを述べる。
<!--/-->

<figure class="book-diagram type-comparison" id="fig-partial-relabelling" aria-describedby="fig-partial-relabelling-caption">
<div class="diagram-framed type-comparison-panel">

$$h : \mathsf{BoundedFo}\;P\;\varphi$$

<div class="factorization-stage">
<svg viewBox="0 0 500 230" aria-hidden="true" focusable="false">
<path class="diagram-map-line" d="M150 50 H275"/>
<path class="diagram-map-tip" d="M266 45 L275 50 L266 55"/>
<path class="diagram-map-line" d="M375 76 V160"/>
<path class="diagram-map-tip" d="M370 151 L375 160 L380 151"/>
<path class="diagram-map-line" d="M95 74 L285 165"/>
<path class="diagram-map-tip" d="M273 167 L285 165 L278 155"/>
</svg>
<span class="factorization-label" style="left:12%;top:21.7%">$\mathsf{Formula}\;K\;n$</span>
<span class="factorization-label" style="left:75%;top:21.7%">$\mathsf{Formula}\;K'\;n$</span>
<span class="factorization-label" style="left:75%;top:82.6%">$\mathsf{Formula}\;W\;n$</span>
<span class="factorization-label" style="left:42.5%;top:10%">$\mathsf{relabelFo}\;{-}\;h$</span>
<span class="factorization-label factorization-long-map">$\mathsf{mapFo}\;\mathit{fromK}$</span>
<span class="factorization-label" style="left:89%;top:52%">$\mathsf{mapFo}\;\mathit{fromK}'$</span>
</div>

$$\mathsf{mapFo}\;\mathit{fromK}'\;(\mathsf{relabelFo}\;\varphi\;h) \equiv \mathsf{mapFo}\;\mathit{fromK}\;\varphi$$

</div>
<figcaption id="fig-partial-relabelling-caption">
<!--en-->
Relabelling a certified formula and then mapping it into `W`{.Agda} gives the original formula mapped into `W`{.Agda}
<!--zh-->
对带证书的公式先作常元改名、再映入 `W`{.Agda}，得到的就是原公式映入 `W`{.Agda} 的结果
<!--ja-->
証明書をもつ論理式の定数を改名してから `W`{.Agda} へ写すと、元の論理式を `W`{.Agda} へ写したものが得られる
<!--/-->
</figcaption>
</figure>

<!--en-->
**Lemma** (`relabelTm-correct`{.Agda}) For a term `t`{.Agda} with certificate `h`{.Agda}, mapping `relabelTm t h`{.Agda} along `fromK'`{.Agda} gives the same term over `W`{.Agda} as mapping `t`{.Agda} along `fromK`{.Agda}. The equality is a path in `Term W n`{.Agda}.

**Proof** Split on `t`{.Agda}. For a constant `con c`{.Agda} with certificate `p`{.Agda}, the goal is `con (fromK' (down c p)) ≡ con (fromK c)`{.Agda}, and `cong con`{.Agda} applied to `down-correct c p`{.Agda} gives it. For a variable, both sides compute to the same variable, and the path is `refl`{.Agda}.
<!--zh-->
**引理** (`relabelTm-correct`{.Agda}) 给定带证书 `h`{.Agda} 的词项 `t`{.Agda}，沿 `fromK'`{.Agda} 映射 `relabelTm t h`{.Agda} 与沿 `fromK`{.Agda} 映射 `t`{.Agda}，得到 `W`{.Agda} 上的同一个词项。这里的相等是 `Term W n`{.Agda} 中的路径。

**证明** 对 `t`{.Agda} 分情形。对带证书 `p`{.Agda} 的常元 `con c`{.Agda}，目标是 `con (fromK' (down c p)) ≡ con (fromK c)`{.Agda}，把 `cong con`{.Agda} 作用于 `down-correct c p`{.Agda} 即得。对变元，两边计算为同一个变元，路径是 `refl`{.Agda}。
<!--ja-->
**補題** (`relabelTm-correct`{.Agda}) 証明書 `h`{.Agda} をもつ項 `t`{.Agda} に対し、`relabelTm t h`{.Agda} を `fromK'`{.Agda} に沿って写したものと、`t`{.Agda} を `fromK`{.Agda} に沿って写したものは、`W`{.Agda} 上の同じ項である。この等しさは `Term W n`{.Agda} のパスである。

**証明** `t`{.Agda} で場合分けする。証明書 `p`{.Agda} をもつ定数 `con c`{.Agda} では、ゴールは `con (fromK' (down c p)) ≡ con (fromK c)`{.Agda} であり、`down-correct c p`{.Agda} に `cong con`{.Agda} を適用すれば得られる。変数では両辺が同じ変数に計算されるので、パスは `refl`{.Agda} である。
<!--/-->

```agda
  relabelTm-correct : ∀ {n} (t : Term K n) (h : BoundedTm P t)
                    → mapTm fromK' (relabelTm t h) ≡ mapTm fromK t
  relabelTm-correct (con c) p = cong con (down-correct c p)
  relabelTm-correct (var i) _ = refl
```

<!--en-->
**Lemma** (`relabelFo-correct`{.Agda}) For a formula `φ`{.Agda} with certificate `h`{.Agda}, mapping `relabelFo φ h`{.Agda} along `fromK'`{.Agda} gives the same formula over `W`{.Agda} as mapping `φ`{.Agda} along `fromK`{.Agda}.
<!--zh-->
**引理** (`relabelFo-correct`{.Agda}) 给定带证书 `h`{.Agda} 的公式 `φ`{.Agda}，沿 `fromK'`{.Agda} 映射 `relabelFo φ h`{.Agda} 与沿 `fromK`{.Agda} 映射 `φ`{.Agda}，得到 `W`{.Agda} 上的同一条公式。
<!--ja-->
**補題** (`relabelFo-correct`{.Agda}) 証明書 `h`{.Agda} をもつ論理式 `φ`{.Agda} に対し、`relabelFo φ h`{.Agda} を `fromK'`{.Agda} に沿って写したものと、`φ`{.Agda} を `fromK`{.Agda} に沿って写したものは、`W`{.Agda} 上の同じ論理式である。
<!--/-->

```agda
  relabelFo-correct : ∀ {n} (φ : Formula K n) (h : BoundedFo P φ)
                    → mapFo fromK' (relabelFo φ h) ≡ mapFo fromK φ
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. For an atomic formula `t ∈̇ u`{.Agda}, the goal compares the two mapped atoms, and `cong₂ _∈̇_`{.Agda} combines the paths that `relabelTm-correct`{.Agda} gives for `t`{.Agda} and `u`{.Agda}. Equality atoms use `cong₂ _≐_`{.Agda}.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。对原子公式 `t ∈̇ u`{.Agda}，目标比较映射后的两个原子，`cong₂ _∈̇_`{.Agda} 把 `relabelTm-correct`{.Agda} 对 `t`{.Agda} 与 `u`{.Agda} 给出的路径合在一起。相等原子用 `cong₂ _≐_`{.Agda}。
<!--ja-->
**証明** `φ`{.Agda} についての帰納法による。原子論理式 `t ∈̇ u`{.Agda} では、ゴールは写した二つの原子を比べるものであり、`relabelTm-correct`{.Agda} が `t`{.Agda} と `u`{.Agda} について与えるパスを `cong₂ _∈̇_`{.Agda} がまとめる。等号の原子では `cong₂ _≐_`{.Agda} を使う。
<!--/-->

```agda
  relabelFo-correct (t ∈̇ u) (ht , hu) =
    cong₂ _∈̇_ (relabelTm-correct t ht) (relabelTm-correct u hu)
  relabelFo-correct (t ≐ u) (ht , hu) =
    cong₂ _≐_ (relabelTm-correct t ht) (relabelTm-correct u hu)
```

<!--en-->
A conjunction or disjunction combines the induction hypotheses for its two subformulas in the same way.
<!--zh-->
合取与析取以同样的方式合并两个子公式的归纳假设。
<!--ja-->
連言と選言は、二つの部分論理式についての帰納法の仮定を同じようにまとめる。
<!--/-->

```agda
  relabelFo-correct (φ ∧̇ ψ) (hφ , hψ) =
    cong₂ _∧̇_ (relabelFo-correct φ hφ) (relabelFo-correct ψ hψ)
  relabelFo-correct (φ ∨̇ ψ) (hφ , hψ) =
    cong₂ _∨̇_ (relabelFo-correct φ hφ) (relabelFo-correct ψ hψ)
```

<!--en-->
Implication is handled in the same way. Falsity contains no constants, both routes give `⊥̇`{.Agda}, and the path is `refl`{.Agda}. An unbounded quantifier applies `cong`{.Agda} to the induction hypothesis for its body.
<!--zh-->
蕴涵同理。假不含常元，两条路线都得到 `⊥̇`{.Agda}，路径是 `refl`{.Agda}。无界量词把 `cong`{.Agda} 作用于公式体的归纳假设。
<!--ja-->
含意も同様である。偽は定数を含まず、どちらの経路でも `⊥̇`{.Agda} になるので、パスは `refl`{.Agda} である。非有界量化子は、本体についての帰納法の仮定に `cong`{.Agda} を適用する。
<!--/-->

```agda
  relabelFo-correct (φ ⇒̇ ψ) (hφ , hψ) =
    cong₂ _⇒̇_ (relabelFo-correct φ hφ) (relabelFo-correct ψ hψ)
  relabelFo-correct ⊥̇ _ = refl
  relabelFo-correct (∃̇ φ) hφ = cong ∃̇_ (relabelFo-correct φ hφ)
  relabelFo-correct (∀̇ φ) hφ = cong ∀̇_ (relabelFo-correct φ hφ)
```

<!--en-->
A bounded quantifier combines the path for its bound, given by `relabelTm-correct`{.Agda}, with the induction hypothesis for its body. Thus the two routes agree for every certified formula.
<!--zh-->
有界量词把 `relabelTm-correct`{.Agda} 给出的界限路径与公式体的归纳假设合在一起。因此，对每条带证书的公式，两条路线都一致。
<!--ja-->
有界量化子は、`relabelTm-correct`{.Agda} による限界のパスと、本体についての帰納法の仮定をまとめる。したがって、証明書をもつすべての論理式について二つの経路は一致する。
<!--/-->

```agda
  relabelFo-correct (∀̇∈ t φ) (ht , hφ) =
    cong₂ ∀̇∈ (relabelTm-correct t ht) (relabelFo-correct φ hφ)
  relabelFo-correct (∃̇∈ t φ) (ht , hφ) =
    cong₂ ∃̇∈ (relabelTm-correct t ht) (relabelFo-correct φ hφ)
```

<!--en-->
### The Δ₀ witness

Does the relabelled formula keep the original's Δ₀ witness? For a map defined on every constant, [mapΔ₀](FOL.Manipulation.Relabelling.html#mapΔ₀){.Agda} carries a Δ₀ witness along `mapFo f`{.Agda}, because replacing constants moves no quantifier. The same holds here.

**Lemma** (`Δ₀-relabelFo`{.Agda}) For a formula `φ`{.Agda} with certificate `h`{.Agda}, a Δ₀ witness for `φ`{.Agda} gives one for `relabelFo φ h`{.Agda}.

**Proof** By recursion on the Δ₀ witness. The witness fixes the shape of `φ`{.Agda}, and with it the shape of `h`{.Agda}, which is split only to reach the certificates of the parts. An atomic witness has no arguments, and the relabelled formula is again atomic, so `δ-∈`{.Agda} is again a witness; likewise `δ-≐`{.Agda}.
<!--zh-->
### Δ₀ 见证

改名后的公式是否保留原公式的 Δ₀ 见证？对在每个常元上都有定义的映射，[mapΔ₀](FOL.Manipulation.Relabelling.html#mapΔ₀){.Agda} 沿 `mapFo f`{.Agda} 搬运 Δ₀ 见证，因为替换常元不移动任何量词。这里也是如此。

**引理** (`Δ₀-relabelFo`{.Agda}) 给定带证书 `h`{.Agda} 的公式 `φ`{.Agda}，`φ`{.Agda} 的 Δ₀ 见证给出 `relabelFo φ h`{.Agda} 的 Δ₀ 见证。

**证明** 对 Δ₀ 见证递归。见证确定了 `φ`{.Agda} 的形状，从而确定了 `h`{.Agda} 的形状；拆开 `h`{.Agda} 只是为了取得各部分的证书。原子见证不带参数，改名后的公式仍是原子公式，所以 `δ-∈`{.Agda} 仍是见证；`δ-≐`{.Agda} 同理。
<!--ja-->
### Δ₀ の証拠

改名した論理式は、元の論理式の Δ₀ の証拠を保つだろうか。すべての定数で定義された写像については、[mapΔ₀](FOL.Manipulation.Relabelling.html#mapΔ₀){.Agda} が Δ₀ の証拠を `mapFo f`{.Agda} に沿って移す。定数を置き換えても量化子は動かないからである。ここでも同じことが成り立つ。

**補題** (`Δ₀-relabelFo`{.Agda}) 証明書 `h`{.Agda} をもつ論理式 `φ`{.Agda} に対し、`φ`{.Agda} の Δ₀ の証拠から `relabelFo φ h`{.Agda} の Δ₀ の証拠が得られる。

**証明** Δ₀ の証拠についての再帰による。証拠が `φ`{.Agda} の形を定め、それによって `h`{.Agda} の形も定まる。`h`{.Agda} を分解するのは、各部分の証明書を取り出すためだけである。原子の証拠は引数をもたず、改名した論理式もまた原子論理式なので、`δ-∈`{.Agda} がふたたび証拠になる。`δ-≐`{.Agda} も同様である。
<!--/-->

```agda
  Δ₀-relabelFo : ∀ {n} {φ : Formula K n} (h : BoundedFo P φ) → Δ₀ φ → Δ₀ (relabelFo φ h)
  Δ₀-relabelFo (ht , hu) δ-∈       = δ-∈
  Δ₀-relabelFo (ht , hu) δ-≐       = δ-≐
```

<!--en-->
A connective rebuilds its witness from the witnesses for its two relabelled subformulas, and falsity keeps `δ-⊥`{.Agda}.
<!--zh-->
联结词用改名后两个子公式的见证重建自己的见证，假保留 `δ-⊥`{.Agda}。
<!--ja-->
結合子は、改名した二つの部分論理式の証拠から自分の証拠を組み立て直し、偽は `δ-⊥`{.Agda} のままである。
<!--/-->

```agda
  Δ₀-relabelFo (hφ , hψ) (δ-∧ c d) = δ-∧ (Δ₀-relabelFo hφ c) (Δ₀-relabelFo hψ d)
  Δ₀-relabelFo (hφ , hψ) (δ-∨ c d) = δ-∨ (Δ₀-relabelFo hφ c) (Δ₀-relabelFo hψ d)
  Δ₀-relabelFo (hφ , hψ) (δ-⇒ c d) = δ-⇒ (Δ₀-relabelFo hφ c) (Δ₀-relabelFo hψ d)
  Δ₀-relabelFo _         δ-⊥       = δ-⊥
```

<!--en-->
A bounded quantifier wraps the witness for its relabelled body. The certificate of its bound is not used here, because a Δ₀ witness places no condition on the bound. `Δ₀`{.Agda} has no constructor for an unbounded quantifier, so these are all the cases. Thus relabelling along a partial map keeps a formula's Δ₀ witness.
<!--zh-->
有界量词包装改名后公式体的见证。这里用不到界限的证书，因为 Δ₀ 见证对界限没有要求。`Δ₀`{.Agda} 没有无界量词的构造子，所以情形到此为止。因此，沿部分映射作常元改名保留公式的 Δ₀ 见证。
<!--ja-->
有界量化子は、改名した本体の証拠を包む。Δ₀ の証拠は限界に条件を課さないので、ここでは限界の証明書を使わない。`Δ₀`{.Agda} には非有界量化子の構成子がないので、場合はこれで尽きる。したがって、部分写像に沿った定数の改名は、論理式の Δ₀ の証拠を保つ。
<!--/-->

```agda
  Δ₀-relabelFo (ht , hφ) (δ-∀∈ c)  = δ-∀∈ (Δ₀-relabelFo hφ c)
  Δ₀-relabelFo (ht , hφ) (δ-∃∈ c)  = δ-∃∈ (Δ₀-relabelFo hφ c)
```
</div>
</details>

<!--en-->
## Recap

A certificate `BoundedFo P φ`{.Agda} holds one proof of `P`{.Agda} for each occurrence of a constant in `φ`{.Agda}, at the place of the occurrence. No two constants are ever compared. A certificate for `P`{.Agda} also serves for every predicate that `P`{.Agda} implies. Given a partial map `down`{.Agda} that respects the maps into a common constant domain, `relabelFo`{.Agda} replaces the constants of a certified formula. Mapped into the common constant domain, the result is the original formula mapped there, and a Δ₀ witness carries over. Thus a partial map of constants acts on every formula whose constants all lie in its domain. The next chapter counts and lists the constant occurrences of a formula.
<!--zh-->
## 小结

证书 `BoundedFo P φ`{.Agda} 为 `φ`{.Agda} 中常元的每次出现保存一份 `P`{.Agda} 的证明，放在该出现所在的位置，因此从不需要比较两个常元。`P`{.Agda} 的证书也是 `P`{.Agda} 所蕴涵的任何谓词的证书。给定与公共常元域的映射相容的部分映射 `down`{.Agda}，`relabelFo`{.Agda} 替换带证书公式中的常元。映入公共常元域后，结果就是原公式映入那里的像，Δ₀ 见证也随之保留。因此，部分常元映射可作用于常元都在其定义域内的每条公式。下一章计数并列出公式中常元的各次出现。
<!--ja-->
## まとめ

証明書 `BoundedFo P φ`{.Agda} は、`φ`{.Agda} における定数の各出現について `P`{.Agda} の証明を一つずつ、その出現の位置に保持する。そのため二つの定数を比べることはない。`P`{.Agda} の証明書は、`P`{.Agda} から含意される任意の述語の証明書にもなる。共通の定数域への写像と整合する部分写像 `down`{.Agda} が与えられれば、`relabelFo`{.Agda} は証明書付きの論理式の定数を置き換える。共通の定数域へ写すと、結果は元の論理式をそこへ写したものに一致し、Δ₀ の証拠も引き継がれる。したがって、定数の部分写像は、定数がすべてその定義域にあるどの論理式にも作用する。次章では、論理式における定数の出現を数え、列挙する。
<!--/-->
