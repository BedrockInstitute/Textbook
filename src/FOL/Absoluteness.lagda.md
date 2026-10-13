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
open import FOL.Hyperdoctrine using ( TruthValues; Hyperdoctrine; Morphism; wkₜ )
open import FOL.ZFStructure using ( ZFStructure; Uniform; module TruthView; _↾_; module Pullback )
open import FOL.Syntax using ( Term; con; var; Formula )
open import FOL.LevyHierarchy using
  ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈
  ; Σ₁; σ-Δ₀; σ-∃; Π₁; π-Δ₀; π-∀ )
import FOL.Semantics
```

<!--en-->

A formula is absolute when interpreting it in a transitive substructure gives the same truth value as interpreting it in the ambient structure. Here the substructure has carrier `𝒮 ↾ M`, whose elements are pairs consisting of an ambient element and evidence that it belongs to the class `M`; the ambient interpretation uses the same syntax after projecting those pairs with `fst`. Transitivity supplies the key step: if a bound belongs to `M`, then every member of that bound belongs to `M` as well.

The chapter derives from the preservation theorem of hyperdoctrines that every Δ₀ formula has equal inner and outer truth values. Restriction defines a morphism between the semantic hyperdoctrines of the two worlds, and this morphism respects atoms by definition and connectives because the two worlds read their truth values alike. The only obligations left are therefore at the bounded quantifiers, and transitivity is needed exactly there, when a bounded quantifier must turn an ambient member into an element of the substructure. The final results extend this equality to one-way laws: Σ₁ truth passes upward from the substructure, by the one-sided preservation theorem, while Π₁ truth passes downward from the ambient structure, by induction.
<!--zh-->

若一条公式在传递子结构中的解释与在外围结构中的解释具有相同真值，就称它是绝对的。这里子结构的载体是 `𝒮 ↾ M`，其元素由一个外围元素及其属于类 `M` 的证据组成；外围解释则在用 `fst` 投影这些序对后使用同一套语法。传递性提供关键一步：若某个界属于 `M`，那么该界的每个元素也属于 `M`。

本章从语境谓词预层的保持定理推出每条 Δ₀ 公式的内外真值相等。限制定义了两个世界的语义语境谓词预层之间的一个态射，这个态射按定义尊重原子，又因两个世界以同样方式读真值而尊重联结词。因此剩下的义务只出现在有界量词处，传递性正是在这里，即有界量词必须把外围元素变成子结构元素时才需要。最后再把这一等式推广为两个单向规律：Σ₁ 真值从子结构向上传递到外围结构，由单向保持定理得到；Π₁ 真值则从外围结构向下传递到子结构，由归纳得到。
<!--ja-->

推移的部分構造で論理式を解釈した真理値が、周囲の構造で解釈した真理値と等しいとき、その論理式は絶対的である。ここで部分構造の台 `𝒮 ↾ M` の元は、周囲の元と、それがクラス `M` に属する証拠との対である。周囲での解釈には、それらの対を `fst` で射影したうえで同じ構文を使う。推移性が与える要点は、ある範囲が `M` に属すれば、その範囲の各要素も `M` に属するということである。

本章では、ハイパードクトリンの保存定理から、すべての Δ₀ 論理式について内側と外側の真理値が等しいことを導く。制限は二つの世界の意味論的なハイパードクトリンの間の射を定め、この射は原子を定義によって尊重し、二つの世界が真理値を同じように読むので結合子も尊重する。したがって残る義務は有界量化子の箇所だけであり、推移性が必要になるのは、有界量化子が周囲の元を部分構造の元に直す箇所だけである。最後にこの等式を一方向の法則へ拡張し、Σ₁ の真理は部分構造から周囲の構造へ上向きに、片側の保存定理によって保存され、Π₁ の真理は周囲の構造から部分構造へ下向きに、帰納法によって保存されることを示す。
<!--/-->

<!--en-->
Structures here take their truth values in any set `Ω`{.Agda}, read by a family `𝒯`{.Agda} of truth-value objects, one over each carrier in `Type (ℓ-suc ℓ)`{.Agda}. The inner and the outer world have different carriers, so they use different members of the family, and the family must be uniform (`Uniform`{.Agda}): a truth value holds over one carrier exactly when it holds over another. The sheaf reading has this property ([sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda}), since its underlying type [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} does not mention the carrier. Two further notions carry the mathematics. [Transitive](FOL.ZFStructure.html#TruthView.Transitive){.Agda} is the closure condition `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M`, where `y ∈ᵗ x` is the underlying type of the membership truth value: a member of an element of `M` is again in `M`. And `_↾_`{.Agda} restricts a structure to a class, taking as its new carrier the pairs of an element with evidence that it lies in the class; what changes is what counts as an element, while the relations are inherited along the first projection.
<!--zh-->
这里的结构取值于任意集合 `Ω`{.Agda}，并由一族真值对象 `𝒯`{.Agda} 来读，`Type (ℓ-suc ℓ)`{.Agda} 中的每个载体上各有一个。内层世界与外层世界的载体不同，所以用到族中不同的成员，而这个族必须是一致的 (`Uniform`{.Agda})：一个真值在一个载体上成立，当且仅当它在另一个载体上成立。层读法有这个性质 ([sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda})，因为它的底层类型 [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} 不涉及载体。另有两个概念承载数学内容。其一是 [Transitive](FOL.ZFStructure.html#TruthView.Transitive){.Agda}，即闭合条件 `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M`，其中 `y ∈ᵗ x` 是成员关系真值的底层类型：`M` 中元素的元素仍属于 `M`。其二是 `_↾_`{.Agda}，它把结构限制到一个类，新载体由「元素配上其属于该类的证据」的对组成；改变的是什么算作元素，而各关系沿第一投影继承。
<!--ja-->
ここでの構造は任意の集合 `Ω`{.Agda} に値をとり、`Type (ℓ-suc ℓ)`{.Agda} の各台の上に一つずつある真理値対象の族 `𝒯`{.Agda} で読まれる。内側の世界と外側の世界は台が異なるので、族の異なる成員を使う。そのため族は一様 (`Uniform`{.Agda}) でなければならない。真理値が一つの台の上で成り立つのは、別の台の上で成り立つときちょうどである。層の読み方はこの性質をもつ ([sheafUniform](FOL.ZFStructure.html#sheafUniform){.Agda})。その基礎型 [⟨_⟩♯](Base.DoubleNegationSheaf.html#⟨_⟩♯){.Agda} が台に言及しないからである。数学的内容を担う概念がさらに二つある。第一は [Transitive](FOL.ZFStructure.html#TruthView.Transitive){.Agda} で、閉性の条件 `y ∈ᵗ x → x ∈ᶜ M → y ∈ᶜ M` (ここで `y ∈ᵗ x` は所属の真理値の基礎型である)、すなわち `M` の要素の要素も `M` に属することを述べる。第二は `_↾_`{.Agda} で、構造をクラスへ制限し、「要素と、それがクラスに属する証拠」の対を新しい台とする。変わるのは何を要素とみなすかだけで、関係は第一射影に沿って引き継がれる。
<!--/-->

<!--en-->
On the syntactic side, formulas have constants `con` and variables `var` and the two bounded quantifiers `∀̇∈` and `∃̇∈`, whose range is the members of a term's value. The Lévy hierarchy enters through its inductive characterizations: `Δ₀`{.Agda} is the inductive class of formulas built from atomic membership and equality by the propositional connectives and the bounded quantifiers, with constructors named `δ-`. `Σ₁`{.Agda} and `Π₁`{.Agda} are built on top: either a Δ₀ formula, or an unbounded existential (respectively universal) whose matrix is again Σ₁ (respectively Π₁), witnessed by `σ-∃`{.Agda} and `π-∀`{.Agda}. These witnesses are exactly the data on which the obligations and proofs below recurse.
<!--zh-->
句法方面，公式有常元 `con`、变元 `var`，以及两个有界量词 `∀̇∈` 与 `∃̇∈`，其范围是某词项取值的元素。Lévy 层谱以归纳刻画的方式进入：`Δ₀`{.Agda} 是由原子成员关系与等词出发、经命题联结词与有界量词生成的公式的归纳类，构造子名为 `δ-`。`Σ₁`{.Agda} 与 `Π₁`{.Agda} 建立其上：要么是一条 Δ₀ 公式，要么是一个无界存在 (相应地全称) 量词、其母式仍为 Σ₁ (相应地 Π₁)，由 `σ-∃`{.Agda} 与 `π-∀`{.Agda} 见证。这些见证正是下面的义务与证明所递归的数据。
<!--ja-->
構文の側では、論理式には定数 `con` と変数 `var`、そして項の値の要素を範囲とする二つの有界量化子 `∀̇∈` と `∃̇∈` が現れる。Lévy 階層は帰納的特徴づけを通して登場する。`Δ₀`{.Agda} は、原始的な所属と等号から出発し、命題結合子と有界量化子で作られる論理式の帰納的な類であり、その構成子には `δ-` 系の名前が付いている。`Σ₁`{.Agda} と `Π₁`{.Agda} はその上に築かれる。Δ₀ 論理式であるか、無制限の存在 (それぞれ全称) 量化子を持ち母式が再び Σ₁ (それぞれ Π₁) であるかで、`σ-∃`{.Agda} と `π-∀`{.Agda} が証拠となる。これらの証拠こそ、以下の義務と証明が再帰する対象のデータである。
<!--/-->

<!--en-->
The semantics is generic, so the chapter will use it twice over the same syntax, once for each world. Two pieces of notation serve the proofs to come: `map`{.Agda} applies the first projection to a whole environment, and the truth-value object of each world, with its laws of introduction and elimination, moves witnesses between the two worlds. A truth value proved in one world is carried to the other by uniformity.
<!--zh-->
语义是泛型的，因此本章将在同一套语法上使用它两次，每个世界一次。两样东西服务于后续证明：`map`{.Agda} 把第一投影作用到整个环境；每个世界的真值对象连同其引入与消去规律，在两个世界之间搬运见证。在一个世界中证明的真值由一致性带到另一个世界。
<!--ja-->
意味論は汎用的なので、本章では同じ構文の上で世界ごとに二回使うことになる。これからの証明には二つのものが役立つ。`map`{.Agda} は環境全体に第一射影を適用し、各世界の真理値対象はその導入則と除去則によって証人を二つの世界の間で移す。一方の世界で証明された真理値は、一様性によって他方の世界へ運ばれる。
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
The section works under five fixed parameters: a structure `𝒮` whose carrier lives at level `ℓ-suc ℓ` and whose truth values lie in `Ω`, a family `𝒯` of truth-value objects with a proof `uniform` that it is uniform, a class `M` valued in `hProp (ℓ-suc ℓ)`{.Agda} on the carrier, and a proof `trans` of transitivity for the truth-value object over the carrier. The carrier `S` and the relations `_∈ˢ_`, `_≈ˢ_` belong to `𝒮`; the connectives and quantifiers of the truth-value objects interpret the logical symbols. Nothing about `M` is used yet except that it is a class; transitivity enters the proof of the theorem, not the definitions that state it.
<!--zh-->
本节在五个固定参数下工作：载体等级为 `ℓ-suc ℓ`、真值在 `Ω` 中的结构 `𝒮`，一族真值对象 `𝒯` 连同它是一致的证明 `uniform`，载体上取值于 `hProp (ℓ-suc ℓ)`{.Agda} 的类 `M`，以及关于载体上的真值对象的传递性证明 `trans`。载体 `S` 与关系 `_∈ˢ_`、`_≈ˢ_` 属于 `𝒮`；真值对象的联结词与量词解释各逻辑符号。目前只用到 `M` 是一个类这一事实；传递性进入的是定理的证明，而不是陈述定理的定义。
<!--ja-->
この節は五つの固定パラメータのもとで進む。台のレベルが `ℓ-suc ℓ` で真理値が `Ω` にある構造 `𝒮`、真理値対象の族 `𝒯` とそれが一様であることの証明 `uniform`、台の上で `hProp (ℓ-suc ℓ)`{.Agda} に値を取るクラス `M`、そして台の上の真理値対象に関する推移性の証明 `trans` である。台 `S` と関係 `_∈ˢ_`、`_≈ˢ_` は `𝒮` に属し、真理値対象の結合子と量化子が論理記号を解釈する。現時点で `M` について使うのはそれがクラスであることだけである。推移性が現れるのは定理の証明であり、それを述べる定義ではない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Worlds {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
              (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ))
              (M : ZFStructure.S 𝒮 → hProp (ℓ-suc ℓ)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ZFStructure 𝒮
```

<!--en-->
The carrier of the inner world is the Σ-type `SM`: a pair of an element of `S` with evidence that it lies in `M`. Since `𝒮 ↾ M` interprets its relations on first projections, an inner element and its `fst`{.Agda} image name the same inhabitant of `S` as far as `𝒮` is concerned. The generic semantics is then used twice over this carrier: once evaluating in the outer structure `𝒮` with the truth-value object `𝒯 S`{.Agda}, once in the restriction `𝒮M` with `𝒯 SM`{.Agda}. The two readings share the syntax because both take constant domain `SM`; they differ only in the structure and in the constant interpretation.
<!--zh-->
内层世界的载体是 Σ 类型 `SM`：`S` 的一个元素配上它属于 `M` 的证据。由于 `𝒮 ↾ M` 的关系都在第一投影上解释，就 `𝒮` 而言，内层元素与其 `fst`{.Agda} 像指称 `S` 中同一个 inhabitant。泛型语义于是在这个载体上使用两次：一次以真值对象 `𝒯 S`{.Agda} 在外层结构 `𝒮` 中求值，一次以 `𝒯 SM`{.Agda} 在限制结构 `𝒮M` 中求值。两种读法共享语法，因为常元域都取 `SM`；差别只在结构与常元解释。
<!--ja-->
内側の世界の台は Σ 型 `SM` である。`S` の要素に、それが `M` に属する証拠を対にしたものである。`𝒮 ↾ M` の関係は第一射影の上で解釈されるので、`𝒮` の目には、内側の要素とその `fst`{.Agda} による像は `S` の同じ inhabitant を指す。汎用の意味論はこの台の上で二回使われる。一度は真理値対象 `𝒯 S`{.Agda} で外側の構造 `𝒮` において評価し、一度は `𝒯 SM`{.Agda} で制限 `𝒮M` において評価する。両者の読み方が構文を共有するのは、定数域をともに `SM` とするからで、違いは構造と定数解釈にだけある。
<!--/-->

```agda
  SM : Type (ℓ-suc ℓ)
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)

  𝒮M : ZFStructure (ℓ-suc ℓ) Ω
  𝒮M = 𝒮 ↾ M

  module SemV = FOL.Semantics 𝒮 (𝒯 S)
```

<!--en-->
The outer reading uses the constant interpretation `ι = (λ p → p .fst)`{.Agda}: a constant naming a member of `M`{.Agda} denotes that member itself in `𝒮`{.Agda}. The fixed notation is `_⊨ᵛ_`{.Agda} for satisfaction in `𝒮`{.Agda} and `⟦_⟧ᵛ`{.Agda} for term values.
<!--zh-->
外层读法采用常元解释 `ι = (λ p → p .fst)`{.Agda}：命名某个 `M`{.Agda} 元素的常元在 `𝒮`{.Agda} 中就指那个元素本身。固定记号为：`𝒮`{.Agda} 中的满足写作 `_⊨ᵛ_`{.Agda}，词项取值写作 `⟦_⟧ᵛ`{.Agda}。
<!--ja-->
外側の読み方は定数解釈 `ι = (λ p → p .fst)`{.Agda} を用いる。`M`{.Agda} の要素を名指す定数は、`𝒮`{.Agda} の中ではその要素そのものを指す。記号は固定される。`𝒮`{.Agda} での充足は `_⊨ᵛ_`{.Agda}、項の値は `⟦_⟧ᵛ`{.Agda} と書く。
<!--/-->

```agda
  module SemM = FOL.Semantics 𝒮M (𝒯 SM)

  open module V = SemV.At SM (λ p → p .fst) public
    renaming ( _⊨_ to _⊨ᵛ_ ; ⟦_⟧ to ⟦_⟧ᵛ )
  open module Mse = SemM.At SM id public
```

<!--en-->
The inner reading uses `ι = id`{.Agda}: inside `𝒮 ↾ M`, a constant is the pair it names, and the relations of the restriction read off that pair's first projection. Hence an inner atomic statement `xm ∈ˢ ym` means exactly `xm .fst ∈ˢ ym .fst` in `𝒮`, which is why the two satisfaction relations can be compared at all. The notation is `_⊨ᵐ_` and `⟦_⟧ᵐ`, so each formula can be read both as `δ ⊨ᵐ φ` (inside) and as `(map (λ p → p .fst) δ) ⊨ᵛ φ` (outside).
<!--zh-->
内层读法采用 `ι = id`{.Agda}：在 `𝒮 ↾ M` 中，常元就是它所命名的对，而限制结构的关系读出该对的第一投影。于是内层的原子命题 `xm ∈ˢ ym` 恰好意味着 `𝒮` 中的 `xm .fst ∈ˢ ym .fst`，这正是两条满足关系能够比较的原因。记号为 `_⊨ᵐ_` 与 `⟦_⟧ᵐ`，因此每条公式既可读作内层的 `δ ⊨ᵐ φ`，也可读作外层的 `(map (λ p → p .fst) δ) ⊨ᵛ φ`。
<!--ja-->
内側の読み方は `ι = id`{.Agda} を用いる。`𝒮 ↾ M` の中では定数はそれが名指す対そのものであり、制限の関係はその対の第一射影を読み取る。したがって、内側の原子的な主張 `xm ∈ˢ ym` は、`𝒮` ではちょうど `xm .fst ∈ˢ ym .fst` を意味する。これが二つの充足関係を比較できる理由である。記号は `_⊨ᵐ_` と `⟦_⟧ᵐ` となり、各論理式は内側の `δ ⊨ᵐ φ` としても外側の `(map (λ p → p .fst) δ) ⊨ᵛ φ` としても読める。
<!--/-->

```agda
    renaming ( _⊨_ to _⊨ᵐ_ ; ⟦_⟧ to ⟦_⟧ᵐ )
```

</div>
</details>

<!--en-->
The module `Single`{.Agda} takes, besides the three parameters of `Worlds`{.Agda}, the uniformity proof `uniform`{.Agda} and the transitivity proof `trans`{.Agda}.
<!--zh-->
模块 `Single`{.Agda} 除了 `Worlds`{.Agda} 的三个参数之外，还接受一致性证明 `uniform`{.Agda} 与传递性证明 `trans`{.Agda}。
<!--ja-->
モジュール `Single`{.Agda} は、`Worlds`{.Agda} の三つのパラメータに加えて、一様性の証明 `uniform`{.Agda} と推移性の証明 `trans`{.Agda} を受け取る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Single {ℓ ℓΩ} {Ω : Type ℓΩ} (𝒮 : ZFStructure (ℓ-suc ℓ) Ω)
              (𝒯 : (X : Type (ℓ-suc ℓ)) → TruthValues X Ω (ℓ-suc ℓ)) (uniform : Uniform 𝒯)
              (M : ZFStructure.S 𝒮 → hProp (ℓ-suc ℓ))
              (trans : TruthView.Transitive 𝒮 (𝒯 (ZFStructure.S 𝒮)) M) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The two readings are those of `Worlds`{.Agda} at the same structure, family and class, and `Single`{.Agda} re-exports them.

Performance note: the readings live in their own module with three parameters. Defined inside `Single`{.Agda}, with its five parameters, they made the chapters that read formulas through the satisfaction relation of the constructible universe slower by about 7 % (`L.Coding.CodeDomainAdequacy` 10.3 s against 9.7 s for the sheaf-specific version, with the same number of conversion checks); in their own module the difference is within 3 %.
<!--zh-->
两种读法就是 `Worlds`{.Agda} 在同一结构、同一族与同一类处的读法，`Single`{.Agda} 把它们重新导出。

性能说明：两种读法放在只有三个参数的独立模块中。若在有五个参数的 `Single`{.Agda} 内定义，经由可构造宇宙的满足关系读公式的各章会慢约 7 % (`L.Coding.CodeDomainAdequacy` 为 10.3 秒，而专用于层读法的版本为 9.7 秒，转换检查的次数相同)；放在独立模块中，差别在 3 % 以内。
<!--ja-->
二つの読み方は、同じ構造、族、クラスでの `Worlds`{.Agda} の読み方であり、`Single`{.Agda} はそれらを再エクスポートする。

性能についての注記：二つの読み方は、パラメータが三つだけの独立したモジュールに置く。パラメータが五つの `Single`{.Agda} の中で定義すると、構成可能宇宙の充足関係を通して論理式を読む章が約 7 % 遅くなった (`L.Coding.CodeDomainAdequacy` で 10.3 秒、層の読み方に特化した版では 9.7 秒であり、変換検査の回数は同じであった)。独立したモジュールに置くと、差は 3 % 以内である。
<!--/-->

```agda
  open ZFStructure 𝒮
  open Worlds 𝒮 𝒯 M public
```

<!--en-->
The two worlds differ only in how environments are read: an inner environment `δ : Vec SM n`{.Agda} names outer values through `fst`{.Agda}, so `map (λ p → p .fst) δ`{.Agda} is the corresponding outer environment. The proofs below, however, work in the semantic hyperdoctrines of the two structures, whose predicates are functions on environments `Fin n → S`. The hyperdoctrine `HV` is the outer one, with constants read through `fst`{.Agda}, and `HM` is the inner one, with constants read as themselves.

Performance note: `HV` and `HM` are the hyperdoctrines [Sem₂](FOL.ZFStructure.html#Pullback.Sem₂){.Agda} and [Sem₁](FOL.ZFStructure.html#Pullback.Sem₁){.Agda} of the application `P` of `Pullback`{.Agda}, so the declared type of `restrict`{.Agda} is literally the type of `P.Along.morphism`; two separately built hyperdoctrines would be compared field by field.
<!--zh-->
两个世界的差别只在环境的读法：内层环境 `δ : Vec SM n`{.Agda} 经 `fst`{.Agda} 给出外层的取值，`map (λ p → p .fst) δ`{.Agda} 就是相应的外层环境。不过下面的证明在两个结构的语义语境谓词预层中进行，其谓词是环境 `Fin n → S` 上的函数。语境谓词预层 `HV` 是外层的那个，常元经 `fst`{.Agda} 解释；`HM` 是内层的那个，常元即其自身。

性能说明：`HV` 与 `HM` 就是 `Pullback`{.Agda} 的应用 `P` 中的语境谓词预层 [Sem₂](FOL.ZFStructure.html#Pullback.Sem₂){.Agda} 与 [Sem₁](FOL.ZFStructure.html#Pullback.Sem₁){.Agda}，所以 `restrict`{.Agda} 的声明类型与 `P.Along.morphism` 的类型字面相同；分别构造的两个语境谓词预层会被逐个字段比较。
<!--ja-->
二つの世界の違いは環境の読み方にだけある。内側の環境 `δ : Vec SM n`{.Agda} は `fst`{.Agda} を通して外側の値を名指すので、`map (λ p → p .fst) δ`{.Agda} が対応する外側の環境である。ただし以下の証明は、二つの構造の意味論的なハイパードクトリンの中で行う。その述語は環境 `Fin n → S` 上の関数である。ハイパードクトリン `HV` は外側のもので定数を `fst`{.Agda} で解釈し、`HM` は内側のもので定数をそれ自身として解釈する。

性能についての注記：`HV` と `HM` は `Pullback`{.Agda} の適用 `P` のハイパードクトリン [Sem₂](FOL.ZFStructure.html#Pullback.Sem₂){.Agda} と [Sem₁](FOL.ZFStructure.html#Pullback.Sem₁){.Agda} なので、`restrict`{.Agda} の宣言された型は `P.Along.morphism` の型と字句どおり一致する。別々に作った二つのハイパードクトリンなら、フィールドごとに比較されることになる。
<!--/-->

```agda
  private module P = Pullback {K = SM} 𝒮M 𝒮 (𝒯 SM) (𝒯 S) (uniform SM S) (λ m → m) (λ p → p .fst)
  open P using () renaming ( module Sem₂ to HV ; module Sem₁ to HM )
```

<!--en-->
A vector is converted into such an environment by [look](FOL.Semantics.html#Agree.look){.Agda}, and [agree](FOL.Semantics.html#Agree.agree){.Agda} identifies the interpretation in each hyperdoctrine with satisfaction. The modules `HVd` and `HMd` open the two hyperdoctrines, and `AV` and `AM` are the agreement modules of the outer and the inner reading. `AM` writes its truth-value object as `𝒯 SM`{.Agda}, the spelling passed to `Pullback`{.Agda} for `HM`. In the sheaf reading, a spelling that only unfolds to the same object made the comparison of the two hyperdoctrines run past 180 s.
<!--zh-->
向量经 [look](FOL.Semantics.html#Agree.look){.Agda} 转为这样的环境，而 [agree](FOL.Semantics.html#Agree.agree){.Agda} 把各语境谓词预层中的解释与满足等同起来。模块 `HVd` 与 `HMd` 打开这两个语境谓词预层，`AV` 与 `AM` 分别是外层读法与内层读法的相符模块。`AM` 把真值对象写作 `𝒯 SM`{.Agda}，与为 `HM` 传给 `Pullback`{.Agda} 的写法相同。在层读法中，若写法只在展开后才是同一个对象，两个语境谓词预层之间的比较超过了 180 秒。
<!--ja-->
ベクトルは [look](FOL.Semantics.html#Agree.look){.Agda} によってそのような環境になり、[agree](FOL.Semantics.html#Agree.agree){.Agda} が各ハイパードクトリンでの解釈を充足と同一視する。モジュール `HVd` と `HMd` は二つのハイパードクトリンを開き、`AV` と `AM` はそれぞれ外側の読み方と内側の読み方の一致のモジュールである。`AM` は真理値対象を、`HM` のために `Pullback`{.Agda} へ渡すのと同じく `𝒯 SM`{.Agda} と書く。層の読み方で、展開して初めて同じ対象になる書き方をすると、二つのハイパードクトリンの比較が 180 秒を超えた。
<!--/-->

```agda
  private module HVd = Hyperdoctrine HV.hyperdoctrine
  private module HMd = Hyperdoctrine HM.hyperdoctrine
  private module AV = SemV.Agree SM (λ p → p .fst)
  private module AM = FOL.Semantics.Agree 𝒮M (𝒯 SM) SM (λ m → m)
```

<!--en-->
The truth-value objects of the two worlds are `TV`{.Agda} and `TM`{.Agda}.
<!--zh-->
两个世界的真值对象是 `TV`{.Agda} 与 `TM`{.Agda}。
<!--ja-->
二つの世界の真理値対象は `TV`{.Agda} と `TM`{.Agda} である。
<!--/-->

```agda
  private module TV = TruthValues (𝒯 S)
  private module TM = TruthValues (𝒯 SM)
```

<!--en-->
Uniformity gives the passages `toM`{.Agda} and `toV`{.Agda} between them: a truth value that holds in one world holds in the other.
<!--zh-->
一致性给出它们之间的过渡 `toM`{.Agda} 与 `toV`{.Agda}：在一个世界中成立的真值在另一个世界中也成立。
<!--ja-->
一様性がその間の移行 `toM`{.Agda} と `toV`{.Agda} を与える。一方の世界で成り立つ真理値は、他方の世界でも成り立つ。
<!--/-->

```agda
  private
    toM : (a : Ω) → TV.⟨ a ⟩ → TM.⟨ a ⟩
    toM a = uniform S SM a .fst
    toV : (a : Ω) → TM.⟨ a ⟩ → TV.⟨ a ⟩
    toV a = uniform S SM a .snd
```

<!--en-->
The projection `fsts`{.Agda} sends an inner environment to the outer one by projecting each entry. The lemmas that follow are private helpers about it.
<!--zh-->
投影 `fsts`{.Agda} 逐项投影，把内层环境送到外层环境。后面的引理都是关于它的私有辅助引理。
<!--ja-->
射影 `fsts`{.Agda} は各成分を射影して、内側の環境を外側の環境へ送る。以下の補題は、これに関する私的な補助補題である。
<!--/-->

```agda
    fsts : ∀ {n} → HM.Env n → HV.Env n
    fsts δ i = δ i .fst
```

<!--en-->
Four small lemmas connect the term evaluation on the two sides. One of them, that a weakened term ignores the new variable, is the lemma [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda} of the chapter on structures, which the outer hyperdoctrine provides as `HV.ev-wk`{.Agda}. The other three are proved here.

**Lemma** (`tm-fst`{.Agda}) A constant evaluates to its own first projection on both sides, and a variable is a lookup in both worlds, so the outer value of a term at the projected environment is the first projection of its inner value. Both cases hold by `refl`{.Agda}.
<!--zh-->
四条小引理连接两侧的词项求值。其中一条说弱化后的项不理会新变元，它就是结构一章的引理 [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda}，外层语境谓词预层以 `HV.ev-wk`{.Agda} 提供它。其余三条在这里证明。

**引理** (`tm-fst`{.Agda}) 常元在两侧都取自己的第一投影为值，变元在两个世界都只是一次查表，所以词项在投影后环境处的外层取值，就是它内层取值的第一投影。两种情形都由 `refl`{.Agda} 成立。
<!--ja-->
四つの小さな補題が両側の項の評価を結ぶ。そのうち、弱めた項が新しい変数を無視するという一つは構造の章の補題 [ev-wk](FOL.ZFStructure.html#Semantic.ev-wk){.Agda} であり、外側のハイパードクトリンが `HV.ev-wk`{.Agda} として与える。残りの三つをここで証明する。

**補題** (`tm-fst`{.Agda}) 定数はどちらの側でも自分の第一射影を値とし、変数はどちらの世界でも一回の参照にすぎない。したがって、項の射影後の環境での外側の値は、その内側の値の第一射影である。どちらの場合も `refl`{.Agda} で成り立つ。
<!--/-->

```agda
    tm-fst : ∀ {n} (t : Term SM n) (δ : HM.Env n) → HV.⟦ t ⟧ₜ (fsts δ) ≡ HM.⟦ t ⟧ₜ δ .fst
    tm-fst (con c) δ = refl
    tm-fst (var i) δ = refl
```

<!--en-->
**Lemma** (`cons-fst`{.Agda}) Projecting an extended environment extends the projection: `fsts (HM.cons xm δ)`{.Agda} is `HV.cons (xm .fst) (fsts δ)`{.Agda}. The proof is a case split on the position, with `refl`{.Agda} in both cases.
<!--zh-->
**引理** (`cons-fst`{.Agda}) 扩展环境的投影就是投影的扩展：`fsts (HM.cons xm δ)`{.Agda} 等于 `HV.cons (xm .fst) (fsts δ)`{.Agda}。证明对位置分情形，两种情形都是 `refl`{.Agda}。
<!--ja-->
**補題** (`cons-fst`{.Agda}) 拡張した環境の射影は射影の拡張である。`fsts (HM.cons xm δ)`{.Agda} は `HV.cons (xm .fst) (fsts δ)`{.Agda} に等しい。証明は位置で場合分けし、どちらの場合も `refl`{.Agda} である。
<!--/-->

```agda
    cons-fst : ∀ {n} (xm : SM) (δ : HM.Env n) → fsts (HM.cons xm δ) ≡ HV.cons (xm .fst) (fsts δ)
    cons-fst xm δ = funExt λ { zero → refl ; (suc i) → refl }
```

<!--en-->
**Lemma** (`inM`{.Agda}) The fourth lemma is where transitivity enters. If `x`{.Agda} is a member of the outer value of the weakened bound `t`{.Agda} in the extended environment, then `x`{.Agda} lies in `M`{.Agda}. By `HV.ev-wk`{.Agda} and `tm-fst`{.Agda} that value is the first projection of an inner element, which lies in `M`{.Agda}, and `trans`{.Agda} carries membership from the bound to its member.
<!--zh-->
**引理** (`inM`{.Agda}) 第四条引理是传递性进入之处。若 `x`{.Agda} 属于弱化后的界 `t`{.Agda} 在扩展环境中的外层取值，则 `x`{.Agda} 属于 `M`{.Agda}。由 `HV.ev-wk`{.Agda} 与 `tm-fst`{.Agda}，这个取值是某个内层元素的第一投影，而该元素属于 `M`{.Agda}；`trans`{.Agda} 再把属于关系从界传到它的元素。
<!--ja-->
**補題** (`inM`{.Agda}) 四つ目の補題が推移性の入る箇所である。`x`{.Agda} が弱めた界 `t`{.Agda} の拡張した環境での外側の値の要素であれば、`x`{.Agda} は `M`{.Agda} に属する。`HV.ev-wk`{.Agda} と `tm-fst`{.Agda} により、この値はある内側の要素の第一射影であり、その要素が `M`{.Agda} に属する。そして `trans`{.Agda} が所属を界からその要素へ運ぶ。
<!--/-->

```agda
    inM : ∀ {n} (t : Term SM n) (δ : HM.Env n) (x : S)
        → TV.⟨ x ∈ˢ HV.⟦ wkₜ t ⟧ₜ (HV.cons x (fsts δ)) ⟩ → x ∈ᶜ M
    inM t δ x hx = trans (subst (λ s → TV.⟨ x ∈ˢ s ⟩) (HV.ev-wk t x (fsts δ) ∙ tm-fst t δ) hx)
                         (HM.⟦ t ⟧ₜ δ .snd)
```

<!--en-->
**Lemma** (`lookup-map`{.Agda}) The last lemma of the block commutes lookup with projection, pointwise along the vector: reading the `i`-th entry of the projected environment is the same as projecting the `i`-th entry. Here `AM.look δ`{.Agda} is the environment of an inner vector, and `AV.look`{.Agda} of the projected vector gives the outer environment.
<!--zh-->
**引理** (`lookup-map`{.Agda}) 该块的最后一条引理使查表与投影沿向量逐项交换：读取投影后环境的第 `i` 项，等于投影第 `i` 项。这里 `AM.look δ`{.Agda} 是内层向量的环境，对投影后的向量取 `AV.look`{.Agda} 则给出外层环境。
<!--ja-->
**補題** (`lookup-map`{.Agda}) この区画の最後の補題は、参照と射影をベクトルに沿って項ごとに交換する。射影後の環境の第 `i` 項を読むことは、第 `i` 項を射影することと同じである。ここで `AM.look δ`{.Agda} は内側のベクトルの環境であり、射影したベクトルの `AV.look`{.Agda} が外側の環境を与える。
<!--/-->

```agda
    lookup-map : ∀ {n} (δ : Vec SM n) → fsts (AM.look δ) ≡ AV.look (map (λ p → p .fst) δ)
```

<!--en-->
**Proof** The proof is a case split on the index, `refl`{.Agda} at the head and recursion down the tail, since both `lookup`{.Agda} and `map`{.Agda} compute entry by entry.
<!--zh-->
**证明** 证明对下标分情形：表头处是 `refl`{.Agda}，尾部递归，因为 `lookup`{.Agda} 与 `map`{.Agda} 都是逐项计算的。
<!--ja-->
**証明** 証明は添字で場合分けし、先頭では `refl`{.Agda}、尾では再帰する。`lookup`{.Agda} と `map`{.Agda} がどちらも項ごとに計算されるからである。
<!--/-->

```agda
    lookup-map δ = funExt λ i → go i δ
      where
      go : ∀ {n} (i : Fin n) (δ : Vec SM n) → lookup i δ .fst ≡ lookup i (map (λ p → p .fst) δ)
      go zero    (m ∷ δ) = refl
      go (suc i) (m ∷ δ) = go i δ
```

<!--en-->
**Construction** (`restrict`{.Agda}) Restriction is the morphism `restrict`{.Agda} from `HV` to `HM` that `Pullback`{.Agda} builds along the first projection: it sends an outer predicate `p` to the inner predicate that applies `p` to the projected environment. Its three conditions hold by `refl`{.Agda}: a constant of `SM` is read outside through its first projection, and the inner relations are the outer relations read on first projections.
<!--zh-->
**构造** (`restrict`{.Agda}) 限制是 `Pullback`{.Agda} 沿第一投影构造的从 `HV` 到 `HM` 的态射 `restrict`{.Agda}：它把外层谓词 `p` 送到在投影后的环境处应用 `p` 的内层谓词。它的三个条件都由 `refl`{.Agda} 成立：`SM` 的常元在外层经其第一投影读出，而内层的关系就是在第一投影上读出的外层关系。
<!--ja-->
**構成** (`restrict`{.Agda}) 制限は、`Pullback`{.Agda} が第一射影に沿って作る `HV` から `HM` への射 `restrict`{.Agda} である。外側の述語 `p` を、射影した環境で `p` を適用する内側の述語へ送る。その三つの条件はどれも `refl`{.Agda} で成り立つ。`SM` の定数は外側ではその第一射影として読まれ、内側の関係は第一射影の上で読んだ外側の関係だからである。
<!--/-->

```agda
  restrict : Morphism HV.hyperdoctrine HM.hyperdoctrine
  restrict = P.Along.morphism (λ p → p .fst) (λ c → refl) (λ x y → refl) (λ x y → refl)
```

<!--en-->
Quantifiers need not commute, so the preservation theorem asks for an equation only at the quantifier nodes of the formulas in question. The module of `restrict`{.Agda} supplies the obligation `Obligation`{.Agda}, which collects these equations, its one-sided form `UpObligation`{.Agda}, the passage `exact→up`{.Agda} from the first to the second, and the two preservation theorems `preservation`{.Agda} and `preservation-up`{.Agda}.
<!--zh-->
量词则不必交换，所以保持定理只在所论公式的量词结点处要求等式。`restrict`{.Agda} 的模块提供义务 `Obligation`{.Agda}，它收集这些等式；也提供它的单向形式 `UpObligation`{.Agda}、从前者到后者的转换 `exact→up`{.Agda}，以及两条保持定理 `preservation`{.Agda} 与 `preservation-up`{.Agda}。
<!--ja-->
量化子は可換とは限らないので、保存定理は対象の論理式の量化子の節点でだけ等式を求める。`restrict`{.Agda} のモジュールは、これらの等式を集める義務 `Obligation`{.Agda}、その片側の形 `UpObligation`{.Agda}、`Obligation`{.Agda} から `UpObligation`{.Agda} への移行 `exact→up`{.Agda}、そして二つの保存定理 `preservation`{.Agda} と `preservation-up`{.Agda} を与える。
<!--/-->

```agda
  private
    open Morphism restrict using ( Obligation; preservation; UpObligation; exact→up; preservation-up )
```

<!--en-->
**Lemma** (`Δ₀-obligation`{.Agda}) For a Δ₀ witness, the obligation of the formula can be met. The function `Δ₀-obligation`{.Agda} collects the required equations by recursion on the witness.
<!--zh-->
**引理** (`Δ₀-obligation`{.Agda}) 对 Δ₀ 见证，公式的义务可以满足。函数 `Δ₀-obligation`{.Agda} 对见证递归地收集所需的等式。
<!--ja-->
**補題** (`Δ₀-obligation`{.Agda}) Δ₀ の証拠に対しては、論理式の義務を満たせる。関数 `Δ₀-obligation`{.Agda} は、証拠についての再帰によって必要な等式を集める。
<!--/-->

```agda
    Δ₀-obligation : ∀ {n} {φ : Formula SM n} → Δ₀ φ → Obligation φ
```

<!--en-->
**Proof** Recurse on the witness. Atoms impose no obligation.
<!--zh-->
**证明** 对见证递归。原子不施加义务。
<!--ja-->
**証明** 証拠について再帰する。原子は義務を課さない。
<!--/-->

```agda
    Δ₀-obligation δ-∈ = tt*
    Δ₀-obligation δ-≐ = tt*
```

<!--en-->
A connective imposes the obligations of its two parts, and falsity imposes none.
<!--zh-->
联结词施加其两部分的义务，假则不施加义务。
<!--ja-->
結合子はその二つの部分の義務を課し、偽は義務を課さない。
<!--/-->

```agda
    Δ₀-obligation (δ-∧ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-∨ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation (δ-⇒ d e) = Δ₀-obligation d , Δ₀-obligation e
    Δ₀-obligation δ-⊥ = tt*
```

<!--en-->
A bounded universal adds one equation: the outer universal over the guarded body, read at the projected environment, is the inner universal. The guarded body `B`{.Agda} says that membership in the bound implies the body, and each equation is proved by the extensionality `TM.Ω-ext`{.Agda} of the inner truth values from two implications.
<!--zh-->
有界全称增加一个等式：外层的全称量化在投影后的环境处的取值，等于内层的全称量化。带界的公式体 `B`{.Agda} 说属于界蕴涵公式体，每个等式都由内层真值的外延性 `TM.Ω-ext`{.Agda} 从两个蕴涵证明。
<!--ja-->
有界全称は等式を一つ加える。射影した環境で読んだ外側の全称量化が、内側の全称量化に等しいというものである。界を伴う本体 `B`{.Agda} は、界への所属が本体を含意することを述べ、各等式は内側の真理値の外延性 `TM.Ω-ext`{.Agda} により二つの含意から証明される。
<!--/-->

```agda
    Δ₀-obligation (δ-∀∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ →
      TM.Ω-ext (λ h → fwd δ (toV (HVd.∀[ B ] (fsts δ)) h)) (λ h → toM (HVd.∀[ B ] (fsts δ)) (bwd δ h))
      where
      B : HVd.Pred _
      B = HVd.bound t HVd.⇒ HVd.⟦ φ ⟧
```

<!--en-->
The step `fwd`{.Agda} from the outer verifier to the inner one instantiates it at the first projection of the inner element `xm`{.Agda}, and `cons-fst`{.Agda} identifies the resulting environments.
<!--zh-->
从外层验证者到内层验证者的一步 `fwd`{.Agda}，只需在内层元素 `xm`{.Agda} 的第一投影处实例化，再由 `cons-fst`{.Agda} 等同所得的环境。
<!--ja-->
外側の検証者から内側の検証者への段 `fwd`{.Agda} は、内側の要素 `xm`{.Agda} の第一射影で実例化するだけでよく、`cons-fst`{.Agda} が得られた環境を同一視する。
<!--/-->

```agda
      fwd : (δ : HM.Env _) → TV.⟨ HVd.∀[ B ] (fsts δ) ⟩ → TM.⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩
      fwd δ h = TM.∀-intro λ xm → toM (B (fsts (HM.cons xm δ)))
        (subst (λ r → TV.⟨ B r ⟩) (sym (cons-fst xm δ)) (TV.∀-elim h (xm .fst)))
```

<!--en-->
The step `bwd`{.Agda} from the inner verifier to the outer one must turn an arbitrary outer member `x`{.Agda} of the bound into an inner element. The membership `hx`{.Agda} and `inM`{.Agda} supply the evidence that `x`{.Agda} lies in `M`{.Agda}, and `hx`{.Agda} is then handed to the instantiated verifier as its guard.
<!--zh-->
从内层验证者到外层验证者的一步 `bwd`{.Agda}，则必须把界的任意外层元素 `x`{.Agda} 变成内层元素。成员关系证明 `hx`{.Agda} 与 `inM`{.Agda} 给出 `x`{.Agda} 属于 `M`{.Agda} 的证据，`hx`{.Agda} 随后作为界的条件交给实例化后的验证者。
<!--ja-->
内側の検証者から外側の検証者への段 `bwd`{.Agda} は、界の任意の外側の要素 `x`{.Agda} を内側の要素に直す必要がある。所属の証明 `hx`{.Agda} と `inM`{.Agda} が `x`{.Agda} が `M`{.Agda} に属する証拠を与え、`hx`{.Agda} はその後、界の条件として実例化された検証者に渡される。
<!--/-->

```agda
      bwd : (δ : HM.Env _) → TM.⟨ HMd.∀[ (λ ρ → B (fsts ρ)) ] δ ⟩ → TV.⟨ HVd.∀[ B ] (fsts δ) ⟩
      bwd δ h = TV.∀-intro λ x → TV.⇒-intro λ hx → TV.⇒-elim
        (subst (λ r → TV.⟨ B r ⟩) (cons-fst (x , inM t δ x hx) δ)
          (toV (B (fsts (HM.cons (x , inM t δ x hx) δ))) (TM.∀-elim h (x , inM t δ x hx)))) hx
```

<!--en-->
For a bounded existential the roles are reversed. The guarded body `C`{.Agda} is the conjunction of the guard with the body, and the equation is again proved by `TM.Ω-ext`{.Agda} from two implications, now between existentials.
<!--zh-->
对有界存在，角色互换。带界的公式体 `C`{.Agda} 是界的条件与公式体的合取，等式同样由 `TM.Ω-ext`{.Agda} 从两个蕴涵证明，只是这里的蕴涵发生在存在量化之间。
<!--ja-->
有界存在では役割が入れ替わる。界を伴う本体 `C`{.Agda} は界の条件と本体の連言であり、等式はここでも二つの含意から `TM.Ω-ext`{.Agda} で証明される。ただし含意は存在量化の間にある。
<!--/-->

```agda
    Δ₀-obligation (δ-∃∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ →
      TM.Ω-ext (λ h → fwd δ (toV (HVd.∃[ C ] (fsts δ)) h)) (λ h → toM (HVd.∃[ C ] (fsts δ)) (bwd δ h))
      where
      C : HVd.Pred _
      C = HVd.bound t HVd.∧ HVd.⟦ φ ⟧
```

<!--en-->
An outer witness is admitted to the inner carrier by `inM`{.Agda}, using the membership in the bound that the witness carries, and the rest of the witness is transported along `cons-fst`{.Agda}. The step runs inside the elimination `TV.∃-elim`{.Agda} of the outer existential, into the inner existential, which is a truth value there by uniformity.
<!--zh-->
外层见证由 `inM`{.Agda} 纳入内层载体，所用的是见证自带的属于界的证明，见证的其余部分沿 `cons-fst`{.Agda} 传输。这一步在外层存在量化的消去 `TV.∃-elim`{.Agda} 之内进行，目标是内层的存在量化；由一致性，它在外层也是真值。
<!--ja-->
外側の証人は、証人自身がもつ界への所属を使って `inM`{.Agda} によって内側の台へ入れられ、証人の残りは `cons-fst`{.Agda} に沿って移される。この段は外側の存在量化の除去 `TV.∃-elim`{.Agda} の中で行われ、行き先は内側の存在量化である。一様性により、それは外側でも真理値である。
<!--/-->

```agda
      fwd : (δ : HM.Env _) → TV.⟨ HVd.∃[ C ] (fsts δ) ⟩ → TM.⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩
      fwd δ h = toM E (TV.∃-elim {c = E} step h)
        where
        E : Ω
        E = HMd.∃[ (λ ρ → C (fsts ρ)) ] δ
```

<!--en-->
The step at an outer witness `x`{.Agda} with its guarded body `c`{.Agda} introduces the inner existential at `x`{.Agda} paired with `inM`{.Agda}.
<!--zh-->
在外层见证 `x`{.Agda} 及其带界公式体 `c`{.Agda} 处，这一步以 `x`{.Agda} 配上 `inM`{.Agda} 引入内层存在量化。
<!--ja-->
外側の証人 `x`{.Agda} とその界を伴う本体 `c`{.Agda} での一段は、`x`{.Agda} に `inM`{.Agda} を組にして内側の存在量化を導入する。
<!--/-->

```agda
        step : (x : S) → TV.⟨ C (HV.cons x (fsts δ)) ⟩ → TV.⟨ E ⟩
        step x c = toV E (TM.∃-intro (x , inM t δ x (TV.∧-fst c))
          (toM (C (fsts (HM.cons (x , inM t δ x (TV.∧-fst c)) δ)))
            (subst (λ r → TV.⟨ C r ⟩) (sym (cons-fst (x , inM t δ x (TV.∧-fst c)) δ)) c)))
```

<!--en-->
An inner witness is projected to an outer one, inside the elimination `TM.∃-elim`{.Agda} of the inner existential.
<!--zh-->
内层见证被投影为外层见证，这在内层存在量化的消去 `TM.∃-elim`{.Agda} 之内进行。
<!--ja-->
内側の証人は外側の証人へ射影される。これは内側の存在量化の除去 `TM.∃-elim`{.Agda} の中で行われる。
<!--/-->

```agda
      bwd : (δ : HM.Env _) → TM.⟨ HMd.∃[ (λ ρ → C (fsts ρ)) ] δ ⟩ → TV.⟨ HVd.∃[ C ] (fsts δ) ⟩
      bwd δ h = toV E (TM.∃-elim {c = E} step h)
        where
        E : Ω
        E = HVd.∃[ C ] (fsts δ)
```

<!--en-->
The step at an inner witness `xm`{.Agda} introduces the outer existential at its first projection.
<!--zh-->
在内层见证 `xm`{.Agda} 处，这一步在它的第一投影处引入外层存在量化。
<!--ja-->
内側の証人 `xm`{.Agda} での一段は、その第一射影で外側の存在量化を導入する。
<!--/-->

```agda
        step : (xm : SM) → TM.⟨ C (fsts (HM.cons xm δ)) ⟩ → TM.⟨ E ⟩
        step xm c = toM E (TV.∃-intro (xm .fst)
          (toV (C (HV.cons (xm .fst) (fsts δ))) (subst (λ r → TM.⟨ C r ⟩) (cons-fst xm δ) c)))
```

<!--en-->
**Lemma** (`Σ₁-obligation`{.Agda}) For Σ₁ the exact equation fails in general, since an outer witness need not lie in `M`, so only the one-sided obligation is used, an entailment at each unbounded existential. The obligation `Σ₁-obligation`{.Agda} is built by recursion on the witness, using `exact→up`{.Agda} at a Δ₀ core and, at an unbounded existential, the fact that an inner witness projects to an outer one, eliminated by `TM.∃-elim`{.Agda}.
<!--zh-->
**引理** (`Σ₁-obligation`{.Agda}) 对 Σ₁，精确的等式一般不成立，因为外层的存在见证未必属于 `M`，所以只用单向义务，即在每个无界存在处要求一个蕴涵。义务 `Σ₁-obligation`{.Agda} 对见证递归构造，在 Δ₀ 内核处用 `exact→up`{.Agda}，在无界存在处用内层见证经 `TM.∃-elim`{.Agda} 投影为外层见证这一事实。
<!--ja-->
**補題** (`Σ₁-obligation`{.Agda}) Σ₁ では正確な等式は一般には成り立たない。外側の存在証人が `M` に属するとは限らないからである。そこで片側の義務、すなわち各無制限の存在量化子での含意だけを使う。義務 `Σ₁-obligation`{.Agda} は証拠についての再帰で構成され、Δ₀ の核では `exact→up`{.Agda} を、無制限の存在量化子では内側の証人が `TM.∃-elim`{.Agda} を通して外側の証人へ射影されることを使う。
<!--/-->

```agda
    Σ₁-obligation : ∀ {n} {φ : Formula SM n} → Σ₁ φ → UpObligation φ
    Σ₁-obligation (σ-Δ₀ d) = exact→up _ (Δ₀-obligation d)
    Σ₁-obligation (σ-∃ {φ = φ} s) = Σ₁-obligation s , λ δ → TM.∃-elim {c = HVd.∃[ HVd.⟦ φ ⟧ ] (fsts δ)}
      λ xm c → toM (HVd.∃[ HVd.⟦ φ ⟧ ] (fsts δ)) (TV.∃-intro (xm .fst)
        (toV (HVd.⟦ φ ⟧ (HV.cons (xm .fst) (fsts δ))) (subst (λ r → TM.⟨ HVd.⟦ φ ⟧ r ⟩) (cons-fst xm δ) c)))
```

<!--en-->
**Theorem** (`abs₀`{.Agda}) Δ₀ truth agrees between the inner and the outer structure. The theorem `abs₀`{.Agda} is an instance of `preservation`{.Agda} for the class Δ₀ along `restrict`{.Agda}, not a direct induction. Its statement is a path of truth values, not a mere implication: for every Δ₀ witness `d`{.Agda} certifying `φ`{.Agda} and every environment `δ`{.Agda} into `SM`{.Agda}, inner satisfaction `δ ⊨ᵐ φ`{.Agda} is equal to outer satisfaction under the projected environment. It is declared `opaque`{.Agda}, so its body is not unfolded where it is used.
<!--zh-->
**定理** (`abs₀`{.Agda}) Δ₀ 真值在内层与外层结构之间一致。定理 `abs₀`{.Agda} 是沿 `restrict`{.Agda} 对 Δ₀ 类应用 `preservation`{.Agda} 的一个实例，而不是直接归纳。它陈述的是真值的路径，而不仅是蕴涵：对每条证明 `φ`{.Agda} 是 Δ₀ 的见证 `d`{.Agda} 及指向 `SM`{.Agda} 的每个环境 `δ`{.Agda}，内层满足 `δ ⊨ᵐ φ`{.Agda} 等于投影后环境下的外层满足。它声明为 `opaque`{.Agda}，所以使用处不会展开它的定义体。
<!--ja-->
**定理** (`abs₀`{.Agda}) Δ₀ の真理値は、内側の構造と外側の構造で一致する。定理 `abs₀`{.Agda} は、`restrict`{.Agda} に沿って Δ₀ のクラスに `preservation`{.Agda} を適用した例であり、直接の帰納法ではない。主張は単なる含意ではなく真理値のパスである。`φ`{.Agda} が Δ₀ であることを証明する証拠 `d`{.Agda} と `SM`{.Agda} への環境 `δ`{.Agda} のそれぞれに対して、内側の充足 `δ ⊨ᵐ φ`{.Agda} は射影後の環境での外側の充足と等しい。これは `opaque`{.Agda} と宣言されているので、使用箇所で本体は展開されない。
<!--/-->

```agda
  opaque
    abs₀ : ∀ {n} {φ : Formula SM n} → Δ₀ φ → (δ : Vec SM n)
         → (δ ⊨ᵐ φ) ≡ ((map (λ p → p .fst) δ) ⊨ᵛ φ)
```

<!--en-->
**Proof** The chain starts from inner satisfaction. First `AM.agree`{.Agda} turns it into the inner interpretation at `AM.look δ`{.Agda}. Second, `preservation`{.Agda} with the obligations `Δ₀-obligation`{.Agda} identifies the inner interpretation with the outer interpretation read at the projected environment `fsts (AM.look δ)`{.Agda}. Third, `lookup-map`{.Agda} rewrites that environment as the lookup environment of the projected vector, and fourth, `AV.agree`{.Agda} returns to outer satisfaction.
<!--zh-->
**证明** 这条链从内层满足出发。第一，`AM.agree`{.Agda} 把它变成 `AM.look δ`{.Agda} 处的内层解释。第二，用义务 `Δ₀-obligation`{.Agda} 的 `preservation`{.Agda} 把内层解释等同于在投影后环境 `fsts (AM.look δ)`{.Agda} 处读取的外层解释。第三，`lookup-map`{.Agda} 把该环境改写为投影后向量的查表环境，第四，`AV.agree`{.Agda} 回到外层满足。
<!--ja-->
**証明** 鎖は内側の充足から始まる。第一に、`AM.agree`{.Agda} がそれを `AM.look δ`{.Agda} での内側の解釈に変える。第二に、義務 `Δ₀-obligation`{.Agda} をもつ `preservation`{.Agda} が、内側の解釈を射影後の環境 `fsts (AM.look δ)`{.Agda} で読んだ外側の解釈と同一視する。第三に、`lookup-map`{.Agda} がその環境を射影したベクトルの参照の環境に書き換え、第四に、`AV.agree`{.Agda} が外側の充足へ戻る。
<!--/-->

```agda
    abs₀ {φ = φ} d δ =
        sym (AM.agree φ δ)
      ∙ sym (cong (λ h → h (AM.look δ)) (preservation Δ₀ Δ₀-obligation d))
      ∙ cong HVd.⟦ φ ⟧ (lookup-map δ)
      ∙ AV.agree φ (map (λ p → p .fst) δ)
```

<!--en-->
**Theorem** (`σ₁-up`{.Agda}) Σ₁ truth passes upward from the inner structure to the outer one. The theorem `σ₁-up`{.Agda} is an instance of `preservation-up`{.Agda}, the one-sided preservation theorem, followed by the passage `toV`{.Agda} from the inner reading to the outer one.
<!--zh-->
**定理** (`σ₁-up`{.Agda}) Σ₁ 真值从内层结构向上传递到外层结构。定理 `σ₁-up`{.Agda} 是单向保持定理 `preservation-up`{.Agda} 的一个实例，随后经 `toV`{.Agda} 从内层读法过渡到外层读法。
<!--ja-->
**定理** (`σ₁-up`{.Agda}) Σ₁ の真理は内側の構造から外側の構造へ上向きに保存される。定理 `σ₁-up`{.Agda} は、片側の保存定理 `preservation-up`{.Agda} の一例であり、その後 `toV`{.Agda} で内側の読み方から外側の読み方へ移る。
<!--/-->

```agda
  σ₁-up : ∀ {n} {φ : Formula SM n} → Σ₁ φ → (δ : Vec SM n)
        → TM.⟨ δ ⊨ᵐ φ ⟩ → TV.⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩
```

<!--en-->
**Proof** The hypothesis is first read as the inner interpretation by `AM.agree`{.Agda}. Then `preservation-up`{.Agda} with the obligation `Σ₁-obligation`{.Agda} carries it to the outer interpretation at the environment `fsts (AM.look δ)`{.Agda}. Finally `lookup-map`{.Agda} rewrites the environment, and `AV.agree`{.Agda} returns to outer satisfaction.
<!--zh-->
**证明** 先由 `AM.agree`{.Agda} 把假设读作内层解释。然后带义务 `Σ₁-obligation`{.Agda} 的 `preservation-up`{.Agda} 把它传到环境 `fsts (AM.look δ)`{.Agda} 处的外层解释。最后 `lookup-map`{.Agda} 改写环境，`AV.agree`{.Agda} 回到外层满足。
<!--ja-->
**証明** まず仮定を `AM.agree`{.Agda} によって内側の解釈として読む。次に、義務 `Σ₁-obligation`{.Agda} をもつ `preservation-up`{.Agda} がそれを環境 `fsts (AM.look δ)`{.Agda} での外側の解釈へ運ぶ。最後に `lookup-map`{.Agda} が環境を書き換え、`AV.agree`{.Agda} が外側の充足へ戻る。
<!--/-->

```agda
  σ₁-up {φ = φ} s δ h = subst TV.⟨_⟩ (AV.agree φ (map (λ p → p .fst) δ))
    (toV (HVd.⟦ φ ⟧ (AV.look (map (λ p → p .fst) δ))) (subst (λ r → TM.⟨ HVd.⟦ φ ⟧ r ⟩) (lookup-map δ)
      (preservation-up Σ₁ Σ₁-obligation s (AM.look δ) (subst TM.⟨_⟩ (sym (AM.agree φ δ)) h))))
```

<!--en-->
**Theorem** (`π₁-down`{.Agda}) The downward law is its mirror: Π₁ truth passes downward from the outer structure to the inner one.
<!--zh-->
**定理** (`π₁-down`{.Agda}) 向下律是它的镜像：Π₁ 真值从外层结构向下传递到内层结构。
<!--ja-->
**定理** (`π₁-down`{.Agda}) 下向きの法則はその鏡像である。Π₁ の真理は外側の構造から内側の構造へ下向きに保存される。
<!--/-->

```agda
  π₁-down : ∀ {n} {φ : Formula SM n} → Π₁ φ → (δ : Vec SM n)
          → TV.⟨ (map (λ p → p .fst) δ) ⊨ᵛ φ ⟩ → TM.⟨ δ ⊨ᵐ φ ⟩
```

<!--en-->
**Proof** The Δ₀ case transports along `sym (abs₀ d δ)`{.Agda}, and the Π₁ case `π-∀`{.Agda} is an unbounded universal: given an outer verifier `h`{.Agda}, it is instantiated at `xm .fst`{.Agda} for each inner element `xm`{.Agda}, and the recursive call proves the body at the extended environment. No truncation appears here, since satisfaction of a universal is a meet, the greatest truth value below all the per-element contributions, and it is verified explicitly by giving the verifier; and the unbounded steps use no transitivity, because unbounded quantifiers range over the whole carrier, where the pair construction and the projection are already available.
<!--zh-->
**证明** Δ₀ 情形沿 `sym (abs₀ d δ)`{.Agda} 传输；Π₁ 情形 `π-∀`{.Agda} 是无界全称：给定外层验证者 `h`{.Agda}，对每个内层元素 `xm`{.Agda} 在 `xm .fst`{.Agda} 处实例化，递归调用在扩展后的环境中证明母式。这里不出现截断，因为全称的满足是一个下确界，即低于所有逐元素贡献的最大真值，直接给出验证者即可显式验证；无界步骤不使用传递性，因为无界量词遍历整个载体，在那里对构造与投影本就可用。
<!--ja-->
**証明** Δ₀ の場合は `sym (abs₀ d δ)`{.Agda} に沿って輸送し、Π₁ の場合 `π-∀`{.Agda} は無制限の全称量化である。外側の検証者 `h`{.Agda} が与えられると、各内側の要素 `xm`{.Agda} に対して `xm .fst`{.Agda} でインスタンス化し、再帰呼び出しが拡張された環境で母式を証明する。ここに切断は現れない。全称の充足は下限、すなわち要素ごとの寄与すべての下にある最大の真理値であり、検証者を直接与えることで明示的に検証できるからである。そして無制限の段階に推移性は使われない。無制限の量化子は台全体を走査し、そこでは対の構成と射影がはじめから使えるからである。
<!--/-->

```agda
  π₁-down {φ = φ} (π-Δ₀ d) δ h = toM (δ ⊨ᵐ φ) (subst TV.⟨_⟩ (sym (abs₀ d δ)) h)
  π₁-down (π-∀ s)          δ h = TM.∀-intro λ xm → π₁-down s (xm ∷ δ) (TV.∀-elim h (xm .fst))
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
