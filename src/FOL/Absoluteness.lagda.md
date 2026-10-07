```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Absoluteness where
```

<!--en-->
# Absoluteness
<!--zh-->
# 绝对性
<!--ja-->
# 絶対性
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; hProp♯≡; map♯; module Connectives )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism; wkₜ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView; _↾_; module Semantic )
open import FOL.Syntax using ( Term; con; var; Formula )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈
  ; Σ₁; σ-Δ₀; σ-∃; Π₁; π-Δ₀; π-∀ )
import FOL.Semantics
```

<!--en-->

A formula is absolute when interpreting it in a transitive substructure gives the same truth value as interpreting it in the ambient structure. Here the substructure has carrier `𝒮 ↾ M`, whose elements are pairs consisting of an ambient element and evidence that it belongs to the class `M`; the ambient interpretation uses the same syntax after projecting those pairs with `fst`. Transitivity supplies the key step: if a bound belongs to `M`, then every member of that bound belongs to `M` as well.

The chapter proves by induction that every Δ₀ formula has equal inner and outer truth values. Atomic formulas follow from agreement of term evaluation, connectives preserve the induction hypotheses, and transitivity is needed exactly when a bounded quantifier must turn an ambient member into an element of the substructure. The final results extend this equality to one-way laws: Σ₁ truth passes upward from the substructure, while Π₁ truth passes downward from the ambient structure.
<!--zh-->

若一条公式在传递子结构中的解释与在外围结构中的解释具有相同真值，就称它是绝对的。这里子结构的载体是 `𝒮 ↾ M`，其元素由一个外围元素及其属于类 `M` 的证据组成；外围解释则在用 `fst` 投影这些序对后使用同一套语法。传递性提供关键一步：若某个界属于 `M`，那么该界的每个元素也属于 `M`。

本章通过归纳证明每条 Δ₀ 公式的内外真值相等。原子公式归结为词项求值的一致，联结词保持归纳假设，而有界量词必须把外围元素变成子结构元素时才需要传递性。最后再把这一等式推广为两个单向规律：Σ₁ 真值从子结构向上传递到外围结构，Π₁ 真值则从外围结构向下传递到子结构。
<!--ja-->

推移的部分構造で論理式を解釈した真理値が、周囲の構造で解釈した真理値と等しいとき、その論理式は絶対的である。ここで部分構造の台 `𝒮 ↾ M` の元は、周囲の元と、それがクラス `M` に属する証拠との対である。周囲での解釈には、それらの対を `fst` で射影したうえで同じ構文を使う。推移性が与える要点は、ある範囲が `M` に属すれば、その範囲の各要素も `M` に属するということである。

本章では、すべての Δ₀ 論理式について内側と外側の真理値が等しいことを帰納法で証明する。原子論理式は項の評価の一致に帰着し、結合子は帰納法の仮定を保つ。推移性が必要になるのは、有界量化子が周囲の元を部分構造の元に直す箇所だけである。最後にこの等式を一方向の法則へ拡張し、Σ₁ の真理は部分構造から周囲の構造へ上向きに、Π₁ の真理は周囲の構造から部分構造へ下向きに保存されることを示す。
<!--/-->

<!--en-->
Structures here are proposition-valued: a `ZFStructureₕ`{.Agda} has a carrier whose equality and membership take values in `hProp ℓ`, so a satisfaction statement is a proposition with an underlying type, and two satisfaction statements can be compared by path equality. Two further notions carry the mathematics. `Transitive`{.Agda} is the closure condition `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M`: a member of an element of `M` is again in `M`. And `_↾_`{.Agda} restricts a structure to a class, taking as its new carrier the pairs of an element with evidence that it lies in the class; what changes is what counts as an element, while the relations are inherited along the first projection.
<!--zh-->
这里的结构是命题值的：`ZFStructureₕ`{.Agda} 的载体带有取值于 `hProp ℓ` 的等词与成员关系，因此一条满足陈述是带有底层类型的命题，两条满足陈述可以用路径相等来比较。另有两个概念承载数学内容。其一是 `Transitive`{.Agda}，即闭合条件 `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M`：`M` 中元素的元素仍属于 `M`。其二是 `_↾_`{.Agda}，它把结构限制到一个类，新载体由「元素配上其属于该类的证据」的对组成；改变的是什么算作元素，而各关系沿第一投影继承。
<!--ja-->
ここでの構造は命題値である。`ZFStructureₕ`{.Agda} の台の等号と所属は `hProp ℓ` に値を取るので、充足の主張は基礎型をもつ命題になり、二つの充足の主張はパスとしての等しさで比較できる。数学的内容を担う概念がさらに二つある。第一は `Transitive`{.Agda} で、閉性の条件 `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M`、すなわち `M` の要素の要素も `M` に属することを述べる。第二は `_↾_`{.Agda} で、構造をクラスへ制限し、「要素と、それがクラスに属する証拠」の対を新しい台とする。変わるのは何を要素とみなすかだけで、関係は第一射影に沿って引き継がれる。
<!--/-->

<!--en-->
On the syntactic side, formulas have constants `con` and variables `var` and the two bounded quantifiers `∀̇∈` and `∃̇∈`, whose range is the members of a term's value. The Lévy hierarchy enters through its inductive characterizations: `Δ₀`{.Agda} is the inductive class of formulas built from atomic membership and equality by the propositional connectives and the bounded quantifiers, with constructors named `δ-`. `Σ₁`{.Agda} and `Π₁`{.Agda} are built on top: either a Δ₀ formula, or an unbounded existential (respectively universal) whose matrix is again Σ₁ (respectively Π₁), witnessed by `σ-∃`{.Agda} and `π-∀`{.Agda}. These witnesses are exactly the induction data the absoluteness proof will consume.
<!--zh-->
句法方面，公式有常元 `con`、变元 `var`，以及两个有界量词 `∀̇∈` 与 `∃̇∈`，其范围是某词项取值的元素。Lévy 层谱以归纳刻画的方式进入：`Δ₀`{.Agda} 是由原子成员关系与等词出发、经命题联结词与有界量词生成的公式的归纳类，构造子名为 `δ-`。`Σ₁`{.Agda} 与 `Π₁`{.Agda} 建立其上：要么是一条 Δ₀ 公式，要么是一个无界存在 (相应地全称) 量词、其母式仍为 Σ₁ (相应地 Π₁)，由 `σ-∃`{.Agda} 与 `π-∀`{.Agda} 见证。这些见证正是绝对性证明将要消耗的归纳数据。
<!--ja-->
構文の側では、論理式には定数 `con` と変数 `var`、そして項の値の要素を範囲とする二つの有界量化子 `∀̇∈` と `∃̇∈` が現れる。Lévy 階層は帰納的特徴づけを通して登場する。`Δ₀`{.Agda} は、原始的な所属と等号から出発し、命題結合子と有界量化子で作られる論理式の帰納的な類であり、その構成子には `δ-` 系の名前が付いている。`Σ₁`{.Agda} と `Π₁`{.Agda} はその上に築かれる。Δ₀ 論理式であるか、無制限の存在 (それぞれ全称) 量化子を持ち母式が再び Σ₁ (それぞれ Π₁) であるかで、`σ-∃`{.Agda} と `π-∀`{.Agda} が証拠となる。これらの証拠こそ、絶対性の証明が消費する帰納のデータである。
<!--/-->

<!--en-->
The semantics is generic, so the chapter will use it twice over the same syntax, once for each world. Three pieces of notation serve the proofs to come: `map`{.Agda} applies the first projection to a whole environment, `⇔toPath`{.Agda} turns two implications into a path of truth values, and the truncation machinery appears as `PT`{.Agda} because satisfaction of an unbounded existential is a merely-inhabited type, so transferring witnesses between the two worlds happens under truncation.
<!--zh-->
语义是泛型的，因此本章将在同一套语法上使用它两次，每个世界一次。三个记号服务于后续证明：`map`{.Agda} 把第一投影作用到整个环境，`⇔toPath`{.Agda} 把两个蕴涵合成真值的路径，而截断工具以 `PT`{.Agda} 出现：无界存在量词的满足是仅要求存在的类型，因此见证在两个世界之间的转移发生在截断之下。
<!--ja-->
意味論は汎用的なので、本章では同じ構文の上で世界ごとに二回使うことになる。これからの証明のために三つの記法がある。`map`{.Agda} は環境全体に第一射影を適用し、`⇔toPath`{.Agda} は二つの含意を真理値のパスに合成する。切断の機構が `PT`{.Agda} として現れるのは、無制限の存在量化子の充足が単に inhabited な型だからである。したがって証拠の二世界間の移動は切断の下で行われる。
<!--/-->

<!--en-->
## The setting: one syntax, two semantics

Fix an ambient structure `𝒮` and a transitive class `M`; the inner world is the restriction `𝒮 ↾ M`, whose carrier `SM` consists of the members of `M`. The syntax takes `K := SM`: a constant in a formula must be a member of `M`, so the parameter discipline is enforced by the type. The same formula family then receives **two semantics**: evaluated outside, in `𝒮`, with constants interpreted through `fst`{.Agda}; and evaluated inside, in `𝒮 ↾ M`, with constants standing for themselves. Relativization is thus not a syntactic operation but two readings of one generic semantics; the superscripts `ᵛ` and `ᵐ` on the satisfaction symbols read "evaluated where".
<!--zh-->
## 设置：一套语法，两套语义

固定环境结构 `𝒮` 与传递类 `M`；内层世界是限制结构 `𝒮 ↾ M`，其载体 `SM` 由 `M` 的元素组成。语法取 `K := SM`：公式中的常元必须是 `M` 的元素，参数须满足的规则由类型强制保证。同一族公式于是得到**两套语义**：在外层 `𝒮` 中求值，常元经 `fst`{.Agda} 解释；在内层 `𝒮 ↾ M` 中求值，常元即其自身。相对化因此不是句法操作，而是同一泛型语义的两种读法；满足符号上的上标 `ᵛ` 与 `ᵐ` 读作「在哪里求值」。
<!--ja-->
## 設定：一つの構文と二つの意味論

周囲の構造 `𝒮` と推移的クラス `M` を固定する。内側の世界は制限 `𝒮 ↾ M` であり、その台 `SM` は `M` の要素からなる。構文は `K := SM` を取る。論理式に現れる定数は `M` の要素でなければならず、パラメータについての規律が型で強制される。同じ論理式の族はこうして**二つの意味論**を受け取る。外側では `𝒮` の中で、定数を `fst`{.Agda} で解釈して評価し、内側では `𝒮 ↾ M` の中で、定数がそれ自身を表すものとして評価する。相対化は構文操作ではなく、一つの汎用的な意味論の二つの読み方なのである。充足を表す記号の上付き `ᵛ` と `ᵐ` は「どこで評価したか」を読み取る目印である。
<!--/-->

<!--en-->
The section works under three fixed parameters: a structure `𝒮`, a class `M` valued in `hProp ℓ` on its carrier, and a proof `trans` of transitivity. The carrier `S` and the truth-valued relations `_∈ˢ_`, `_≈ˢ_` belong to `𝒮`; the hProp operations `∧`, `∨`, `⇒` interpret the connectives. Nothing about `M` is used yet except that it is a class; transitivity enters the proof of the theorem, not the definitions that state it.
<!--zh-->
本节在三个固定参数下工作：结构 `𝒮`、其载体上取值于 `hProp ℓ` 的类 `M`、以及传递性的证明 `trans`。载体 `S` 与真值关系 `_∈ˢ_`、`_≈ˢ_` 属于 `𝒮`；`hProp` 上的直接运算 `∧`、`∨`、`⇒` 解释各联结词。目前只用到 `M` 是一个类这一事实；传递性进入的是定理的证明，而不是陈述定理的定义。
<!--ja-->
この節は三つの固定パラメータのもとで進む。構造 `𝒮`、その台上で `hProp ℓ` に値を取るクラス `M`、そして推移性の証明 `trans` である。台 `S` と真理値の関係 `_∈ˢ_`、`_≈ˢ_` は `𝒮` に属し、`hProp` 上の直接の演算 `∧`、`∨`、`⇒` が結合子を解釈する。現時点で `M` について使うのはそれがクラスであることだけである。推移性が現れるのは定理の証明であり、それを述べる定義ではない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Single {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ))
              (M : ZFStructure.S 𝒮 → hProp (ℓ-suc ℓ))
              (trans : TruthView.Transitive 𝒮 (sheafTruth _) M) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ZFStructure 𝒮
  open Connectives {ℓ}
```

<!--en-->
The carrier of the inner world is the Σ-type `SM`: a pair of an element of `S` with evidence that it lies in `M`. Since `𝒮 ↾ M` interprets its relations on first projections, an inner element and its `fst`{.Agda} image name the same inhabitant of `S` as far as `𝒮` is concerned. The generic semantics is then used twice over this carrier: once evaluating in the outer structure `𝒮`, once in the restriction `𝒮M`. The two readings share the syntax because both take constant domain `SM`; they differ only in the structure and in the constant interpretation.
<!--zh-->
内层世界的载体是 Σ 类型 `SM`：`S` 的一个元素配上它属于 `M` 的证据。由于 `𝒮 ↾ M` 的关系都在第一投影上解释，就 `𝒮` 而言，内层元素与其 `fst`{.Agda} 像指称 `S` 中同一个 inhabitant。泛型语义于是在这个载体上使用两次：一次在外层结构 `𝒮` 中求值，一次在限制结构 `𝒮M` 中求值。两种读法共享语法，因为常元域都取 `SM`；差别只在结构与常元解释。
<!--ja-->
内側の世界の台は Σ 型 `SM` である。`S` の要素に、それが `M` に属する証拠を対にしたものである。`𝒮 ↾ M` の関係は第一射影の上で解釈されるので、`𝒮` の目には、内側の要素とその `fst`{.Agda} による像は `S` の同じ inhabitant を指す。汎用の意味論はこの台の上で二回使われる。一度は外側の構造 `𝒮` で評価し、一度は制限 `𝒮M` で評価する。両者の読み方が構文を共有するのは、定数域をともに `SM` とするからで、違いは構造と定数解釈にだけある。
<!--/-->

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)

  𝒮M : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ)
  𝒮M = 𝒮 ↾ M

  module SemV = FOL.Semantics 𝒮 (sheafTruth S)
```

<!--en-->
The outer reading uses the constant interpretation `ι := (λ p → p .fst)`{.Agda}: a constant naming a member of `M`{.Agda} denotes that member itself in `𝒮`{.Agda}. The fixed notation is `_⊨ᵛ_`{.Agda} for satisfaction in `𝒮`{.Agda} and `⟦_⟧ᵛ`{.Agda} for term values.
<!--zh-->
外层读法采用常元解释 `ι := (λ p → p .fst)`{.Agda}：命名某个 `M`{.Agda} 元素的常元在 `𝒮`{.Agda} 中就指那个元素本身。固定记号为：`𝒮`{.Agda} 中的满足写作 `_⊨ᵛ_`{.Agda}，词项取值写作 `⟦_⟧ᵛ`{.Agda}。
<!--ja-->
外側の読み方は定数解釈 `ι := (λ p → p .fst)`{.Agda} を用いる。`M`{.Agda} の要素を名指す定数は、`𝒮`{.Agda} の中ではその要素そのものを指す。記号は固定される。`𝒮`{.Agda} での充足は `_⊨ᵛ_`{.Agda}、項の値は `⟦_⟧ᵛ`{.Agda} と書く。
<!--/-->

```agda
  module SemM = FOL.Semantics 𝒮M (sheafTruth SM)

  open module V = SemV.At SM (λ p → p .fst) public
    renaming ( _⊨_ to _⊨ᵛ_ ; ⟦_⟧ to ⟦_⟧ᵛ )
  open module Mse = SemM.At SM id public
```

<!--en-->
The inner reading uses `ι := id`{.Agda}: inside `𝒮 ↾ M`, a constant is the pair it names, and the relations of the restriction read off that pair's first projection. Hence an inner atomic statement `xm ∈ˢ ym` means exactly `xm .fst ∈ˢ ym .fst` in `𝒮`, which is why the two satisfaction relations can be compared at all. The notation is `_⊨ᵐ_` and `⟦_⟧ᵐ`, so each formula can be read both as `δ ⊨ᵐ φ` (inside) and as `(map (λ p → p .fst) δ) ⊨ᵛ φ` (outside).
<!--zh-->
内层读法采用 `ι := id`{.Agda}：在 `𝒮 ↾ M` 中，常元就是它所命名的对，而限制结构的关系读出该对的第一投影。于是内层的原子命题 `xm ∈ˢ ym` 恰好意味着 `𝒮` 中的 `xm .fst ∈ˢ ym .fst`，这正是两条满足关系能够比较的原因。记号为 `_⊨ᵐ_` 与 `⟦_⟧ᵐ`，因此每条公式既可读作内层的 `δ ⊨ᵐ φ`，也可读作外层的 `(map (λ p → p .fst) δ) ⊨ᵛ φ`。
<!--ja-->
内側の読み方は `ι := id`{.Agda} を用いる。`𝒮 ↾ M` の中では定数はそれが名指す対そのものであり、制限の関係はその対の第一射影を読み取る。したがって、内側の原子的な主張 `xm ∈ˢ ym` は、`𝒮` ではちょうど `xm .fst ∈ˢ ym .fst` を意味する。これが二つの充足関係を比較できる理由である。記号は `_⊨ᵐ_` と `⟦_⟧ᵐ` となり、各論理式は内側の `δ ⊨ᵐ φ` としても外側の `(map (λ p → p .fst) δ) ⊨ᵛ φ` としても読める。
<!--/-->

```agda
    renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
```

<!--en-->
The two worlds differ only in how environments are read: an inner environment `δ : Vec SM n`{.Agda} names outer values through `fst`{.Agda}, so `map (λ p → p .fst) δ`{.Agda} is the corresponding outer environment. Two lemmas connect the term evaluation on the two sides. A constant evaluates to its own first projection on both sides, and a variable is a lookup in both worlds, so the dictionary is settled at the atoms.
<!--zh-->
两个世界的差别只在环境的读法：内层环境 `δ : Vec SM n`{.Agda} 经 `fst`{.Agda} 给出外层的取值，`map (λ p → p .fst) δ`{.Agda} 就是相应的外层环境。两条引理连接两侧的词项求值。常元在两侧都取自己的第一投影为值，变元在两个世界都只是一次查表，因此词典问题在原子层面就已解决。
<!--ja-->
二つの世界の違いは環境の読み方にだけある。内側の環境 `δ : Vec SM n`{.Agda} は `fst`{.Agda} を通して外側の値を名指すので、`map (λ p → p .fst) δ`{.Agda} が対応する外側の環境である。二つの補題が両側の項の評価を結ぶ。定数はどちらの側でも自分の第一射影を値とし、変数はどちらの世界でも一回の参照にすぎない。したがって辞書の問題は原子の段階で解決される。
<!--/-->

<!--en-->
The first lemma commutes lookup with projection, pointwise along the vector: reading the `i`-th entry of the projected environment is the same as projecting the `i`-th entry. The proof is a case split on the index, `refl` at the head and recursion down the tail, since both `lookup` and `map` compute entry by entry.
<!--zh-->
第一条引理使查表与投影逐项交换：读取投影后环境的第 `i` 项，等于投影第 `i` 项。证明对下标分情形：表头处是 `refl`，尾部递归，因为 `lookup` 与 `map` 都是逐项计算的。
<!--ja-->
最初の補題は、参照と射影を項ごとに交換する。射影後の環境の第 `i` 項を読むことは、第 `i` 項を射影することと同じである。証明は添字で場合分けし、先頭では `refl`、尾では再帰する。`lookup` と `map` がどちらも項ごとに計算されるからである。
<!--/-->

```agda
  private module HV = Semantic 𝒮 (sheafTruth S) {K = SM} (λ p → p .fst)
  private module HM = Semantic 𝒮M (sheafTruth SM) {K = SM} (λ m → m)
  private module HVd = Hyperdoctrine HV.hyperdoctrine
  private module HMd = Hyperdoctrine HM.hyperdoctrine
  private module AV = SemV.Agree SM (λ p → p .fst)
  private module AM = SemM.Agree SM (λ m → m)

  private
    fsts : ∀ {n} → HM.Env n → HV.Env n
    fsts δ i = δ i .fst

    tm-fst : ∀ {n} (t : Term SM n) (δ : HM.Env n) → HV.⟦ t ⟧ₜ (fsts δ) ≡ HM.⟦ t ⟧ₜ δ .fst
    tm-fst (con c) δ = refl
    tm-fst (var i) δ = refl

    wk-ev : ∀ {n} (t : Term SM n) (x : S) (ρ : HV.Env n) → HV.⟦ wkₜ t ⟧ₜ (HV.cons x ρ) ≡ HV.⟦ t ⟧ₜ ρ
    wk-ev (con c) x ρ = refl
    wk-ev (var i) x ρ = refl

    cons-fst : ∀ {n} (xm : SM) (δ : HM.Env n) → fsts (HM.cons xm δ) ≡ HV.cons (xm .fst) (fsts δ)
    cons-fst xm δ = funExt λ { zero → refl ; (suc i) → refl }

    inM : ∀ {n} (t : Term SM n) (δ : HM.Env n) (x : S)
        → ⟨ x ∈ˢ HV.⟦ wkₜ t ⟧ₜ (HV.cons x (fsts δ)) ⟩♯ → x ∈ᶜ M
    inM t δ x hx = trans (subst (λ s → ⟨ x ∈ˢ s ⟩♯) (wk-ev t x (fsts δ) ∙ tm-fst t δ) hx)
                         (HM.⟦ t ⟧ₜ δ .snd)

    lookup-map : ∀ {n} (δ : Vec SM n) → fsts (AM.look δ) ≡ AV.look (map (λ p → p .fst) δ)
    lookup-map δ = funExt λ i → go i δ
      where
      go : ∀ {n} (i : Fin n) (δ : Vec SM n) → lookup i δ .fst ≡ lookup i (map (λ p → p .fst) δ)
      go zero    (m ∷ δ) = refl
      go (suc i) (m ∷ δ) = go i δ

  restrict : Morphism HV.hyperdoctrine HM.hyperdoctrine
  restrict = record
    { act    = λ p δ → p (fsts δ)
    ; act-[] = λ a σ → funExt λ δ → cong a (funExt λ i → tm-fst (σ i) δ)
    ; act-⊤  = refl
    ; act-⊥  = refl
    ; act-∧  = λ a b → refl
    ; act-∨  = λ a b → refl
    ; act-⇒  = λ a b → refl
    ; act-∈  = refl
    ; act-≈  = refl }

  private
    open Morphism restrict using ( Obligation; preservation; UpObligation; exact→up; preservation-up )

    Δ₀-obligation : ∀ {n} {φ : Formula SM n} → Δ₀ φ → Obligation φ
    Δ₀-obligation δ-∈ = tt*
    Δ₀-obligation δ-≐ = tt*
    Δ₀-obligation (δ-∧ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-∨ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-⇒ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation δ-⊥ = tt*
    Δ₀-obligation (δ-∀∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ → hProp♯≡ (fwd δ) (bwd δ)
      where
      B : HVd.Pred _
      B = HVd.bound t HVd.⇒ HVd.⟦ φ ⟧
      fwd : (δ : HM.Env _) → ⟨ HVd.∀[ B ] (fsts δ) ⟩♯ → ⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩♯
      fwd δ h xm = subst (λ r → ⟨ B r ⟩♯) (sym (cons-fst xm δ)) (h (xm .fst))
      bwd : (δ : HM.Env _) → ⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩♯ → ⟨ HVd.∀[ B ] (fsts δ) ⟩♯
      bwd δ h x hx = subst (λ r → ⟨ B r ⟩♯) (cons-fst (x , inM t δ x hx) δ) (h (x , inM t δ x hx)) hx
    Δ₀-obligation (δ-∃∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ → hProp♯≡ (fwd δ) (bwd δ)
      where
      C : HVd.Pred _
      C = HVd.bound t HVd.∧ HVd.⟦ φ ⟧
      fwd : (δ : HM.Env _) → ⟨ HVd.∃[ C ] (fsts δ) ⟩♯ → ⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩♯
      fwd δ = map♯ λ w → (w .fst , inM t δ (w .fst) (w .snd .fst))
        , subst (λ r → ⟨ C r ⟩♯) (sym (cons-fst (w .fst , inM t δ (w .fst) (w .snd .fst)) δ)) (w .snd)
      bwd : (δ : HM.Env _) → ⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩♯ → ⟨ HVd.∃[ C ] (fsts δ) ⟩♯
      bwd δ = map♯ λ w → w .fst .fst , subst (λ r → ⟨ C r ⟩♯) (cons-fst (w .fst) δ) (w .snd)

    Σ₁-obligation : ∀ {n} {φ : Formula SM n} → Σ₁ φ → UpObligation φ
    Σ₁-obligation (σ-Δ₀ d) = exact→up _ (Δ₀-obligation d)
    Σ₁-obligation (σ-∃ {φ = φ} s) = Σ₁-obligation s , λ δ →
      map♯ λ w → w .fst .fst , subst (λ r → ⟨ HVd.⟦ φ ⟧ r ⟩♯) (cons-fst (w .fst) δ) (w .snd)

  opaque
    abs₀ : ∀ {n} {φ : Formula SM n} → Δ₀ φ → (δ : Vec SM n)
         → (δ ⊨ᵐ φ) ≡ ((map (λ p → p .fst) δ) ⊨ᵛ φ)
    abs₀ {φ = φ} d δ =
        sym (AM.agree φ δ)
      ∙ sym (cong (λ h → h (AM.look δ)) (preservation Δ₀ Δ₀-obligation d))
      ∙ cong HVd.⟦ φ ⟧ (lookup-map δ)
      ∙ AV.agree φ (map (λ p → p .fst) δ)

  σ₁-up : ∀ {n} {φ : Formula SM n} → Σ₁ φ → (δ : Vec SM n)
        → ⟨ δ ⊨ᵐ φ ⟩♯ → ⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩♯
  σ₁-up {φ = φ} s δ h =
    subst ⟨_⟩♯ (AV.agree φ (map (λ p → p .fst) δ))
      (subst (λ r → ⟨ HVd.⟦ φ ⟧ r ⟩♯) (lookup-map δ)
        (preservation-up Σ₁ Σ₁-obligation s (AM.look δ)
          (subst ⟨_⟩♯ (sym (AM.agree φ δ)) h)))

  π₁-down : ∀ {n} {φ : Formula SM n} → Π₁ φ → (δ : Vec SM n)
```

<!--en-->
The downward law is its mirror. The Δ₀ case transports along `sym (abs₀ d δ)`, and the Π₁ case `π-∀` is an unbounded universal: given an outer verifier `h`, it is instantiated at `xm .fst` for each inner element `xm`, and the recursive call proves the body at the extended environment. No truncation appears here, since satisfaction of a universal is a meet, the greatest truth value below all the per-element contributions, and it is verified explicitly by giving the verifier; and the unbounded steps use no transitivity, because unbounded quantifiers range over the whole carrier, where the pair construction and the projection are already available.
<!--zh-->
向下律是它的镜像。Δ₀ 情形沿 `sym (abs₀ d δ)` 传输；Π₁ 情形 `π-∀` 是无界全称：给定外层验证者 `h`，对每个内层元素 `xm` 在 `xm .fst` 处实例化，递归调用在扩展后的环境中证明母式。这里不出现截断，因为全称的满足是一个下确界，即低于所有逐元素贡献的最大真值，直接给出验证者即可显式验证；无界步骤不使用传递性，因为无界量词遍历整个载体，在那里对构造与投影本就可用。
<!--ja-->
下向きの法則はその鏡像である。Δ₀ の場合は `sym (abs₀ d δ)` に沿って輸送し、Π₁ の場合 `π-∀` は無制限の全称量化である。外側の検証者 `h` が与えられると、各内側の要素 `xm` に対して `xm .fst` でインスタンス化し、再帰呼び出しが拡張された環境で母式を証明する。ここに切断は現れない。全称の充足は下限、すなわち要素ごとの寄与すべての下にある最大の真理値であり、検証者を直接与えることで明示的に検証できるからである。そして無制限の段階に推移性は使われない。無制限の量化子は台全体を走査し、そこでは対の構成と射影がはじめから使えるからである。
<!--/-->

```agda
          → ⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩♯ → ⟨ δ ⊨ᵐ φ ⟩♯
  π₁-down (π-Δ₀ d) δ = subst ⟨_⟩♯ (sym (abs₀ d δ))
  π₁-down (π-∀ s)  δ h xm = π₁-down s (xm ∷ δ) (h (xm .fst))
```
</div>
</details>

<!--en-->
## Recap

The boundary is exact. Under transitivity, Δ₀ truth agrees between `𝒮 ↾ M` and `𝒮`: `abs₀`{.Agda} gives a path of truth values for every Δ₀ witness. The bounded universal uses transitivity when passing from an inner verifier to arbitrary outer members of the bound; the bounded existential uses it when an outer witness must be admitted to the inner carrier. From this base, `σ₁-up`{.Agda} preserves Σ₁ truth upward and `π₁-down`{.Agda} preserves Π₁ truth downward. The reverse directions are unavailable in general: an arbitrary outer existential witness need not lie in `M`, while an inner universal verifier says nothing about outer elements outside `M`.
<!--zh-->
## 小结

边界是精确的。在传递性之下，Δ₀ 真值在 `𝒮 ↾ M` 与 `𝒮` 之间一致：`abs₀`{.Agda} 为每条 Δ₀ 见证给出真值的路径。有界全称从内层验证者走向界的任意外层元素时使用传递性；有界存在则在外层见证必须进入内层载体时使用它。在此基础上，`σ₁-up`{.Agda} 向上保持 Σ₁ 真值，`π₁-down`{.Agda} 向下保持 Π₁ 真值。反方向一般不能成立：任意外层存在见证未必属于 `M`，而内层全称验证者也没有说明 `M` 之外的外层元素。
<!--ja-->
## まとめ

境界は明確である。推移性のもとで、Δ₀ の真理値は `𝒮 ↾ M` と `𝒮` の間で一致し、`abs₀`{.Agda} は各 Δ₀ の証拠に真理値のパスを与える。有界全称では、内側の検証者を界の任意の外側の要素へ適用するときに推移性を使う。有界存在では、外側の証人を内側の台へ入れるときに使う。この基底から、`σ₁-up`{.Agda} は Σ₁ の真理を上向きに、`π₁-down`{.Agda} は Π₁ の真理を下向きに保存する。逆方向は一般には得られない。任意の外側の存在証人が `M` に属するとは限らず、内側の全称検証者は `M` の外側の要素について何も述べないからである。
<!--/-->
