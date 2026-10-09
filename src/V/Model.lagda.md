```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The cumulative hierarchy models ZF
<!--zh-->
# 累积层级是 ZF 的模型
<!--ja-->
# 累積階層は ZF のモデル
<!--/-->

```agda
open import Base.Prelude
```

<!--en-->
This chapter proves that the structure `𝒮ᵥ`{.Agda} on the cumulative hierarchy is a model of Zermelo-Fraenkel set theory under Ω♯⁺-resizing, `V⊨ZF`{.Agda}, and records, axiom by axiom, which part of the assumption each axiom consumes. The weak model `V⊨ZF₀`{.Agda} needs no assumption: extensionality and foundation come from the hierarchy itself, the empty set, pairs and the numerals are given by explicit index types, separation by small conditions and by `Δ₀`{.Agda} formulas uses the small truth values of membership and equality, and replacement reads its set through a mere presentation. The lift `liftV`{.Agda} adds union and power set from Ω♯-resizing and separation for all formulas from null resizing, and `V⊨ZF`{.Agda} assembles the two. The presentation theorem `presentation`{.Agda} shows that Ω♯-resizing is exactly the statement that every set has a small type of members. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章证明累积层级上的结构 `𝒮ᵥ`{.Agda} 在 Ω♯⁺ 降级下是 ZF 的模型 (`V⊨ZF`{.Agda})，并逐条公理记录每条公理消耗了假设的哪一部分。弱模型 `V⊨ZF₀`{.Agda} 不需要任何假设：外延公理与基础公理来自[层级]{.term-ref #hierarchy}本身，空集、配对与数码由显式的索引类型给出，按小条件与按 `Δ₀`{.Agda} 公式的分离使用成员关系与等词的小真值，替换则经由一个单纯的呈现读出它的集合。提升 `liftV`{.Agda} 由 Ω♯ 降级添加并与幂集，由零化命题降级添加对所有公式的分离，`V⊨ZF`{.Agda} 把两者合成。呈现定理 `presentation`{.Agda} 说明，Ω♯ 降级恰好就是「每个集合都有小的成员类型」这一陈述。本章以宇宙等级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は累積階層上の構造 `𝒮ᵥ`{.Agda} が Ω♯⁺ リサイズのもとで ZF のモデルであること (`V⊨ZF`{.Agda}) を示し、各公理が仮定のどの部分を消費するかを公理ごとに記録する。弱いモデル `V⊨ZF₀`{.Agda} は仮定を必要としない。外延性公理と基礎の公理は階層そのものから得られ、空集合、対、数項は明示的な添字型で与えられ、小さな条件と `Δ₀`{.Agda} の論理式による分出は帰属関係と等号の小さな真理値を使い、置換は単なる提示を通してその集合を読む。持ち上げ `liftV`{.Agda} は、Ω♯ リサイズから和集合と冪集合を、零化命題リサイズからすべての論理式による分出を加え、`V⊨ZF`{.Agda} が両者を組み上げる。提示定理 `presentation`{.Agda} は、Ω♯ リサイズが、すべての集合が小さな成員の型をもつという主張にほかならないことを示す。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Model {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; sepHProp♯; glueSheaf; glueSheaf-β; ∥_∥♯[_]; ∣_∣♯
        ; irrefutable♯; rec♯; map♯; null¬; absurd♯; Ω♯; Ω♯≡; ↑⁺; module Connectives; decProp
        ; irrefutableDec )
open import Base.Resizing
  using ( hasSize; NullResizing; isEssSmall; Ω♯Resizing; Ω♯⁺Resizing; Ω♯⁺Resizing→NullResizing
        ; Ω♯⁺Resizing→Ω♯Resizing; isPropHasSize )
open import Base.InternalClassical using ( null→stable₀; ¬¬→∥∥♯₀; ∥∥♯≃¬¬ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; _∈_; 𝒮ᵥ; extensionalV; foundationV; elimProp
        ; isSheafV♯; Path♯; nullPath; Mem; locallySmall; ∈-small; ∈-smallNull; presented
        ; separate₀; separate₀→; separate₀← )
import V.Presentation
```

<!--en-->
## The setting

The structure `𝒮ᵥ`{.Agda} has the cumulative hierarchy as its carrier and takes its truth values in the null propositions `Ω♯⁺ ℓ`{.Agda}. A model of ZF is a structure whose records supply witnesses for the axioms, and every witness is an assertion of this logic. Opening the structure brings the carrier `S`{.Agda} and the relations `_≈ˢ_`{.Agda} and `_∈ˢ_`{.Agda} into scope, and `TruthView`{.Agda} adds the Type-valued membership `_∈ᵗ_`{.Agda}.
<!--zh-->
## 设定

结构 `𝒮ᵥ`{.Agda} 以累积层级为载体，真值取在零化命题 `Ω♯⁺ ℓ`{.Agda} 中。ZF 的模型是这样一种结构：它的 record 为各条公理提供见证，而每个见证都是这套逻辑中的一条断言。打开该结构，载体 `S`{.Agda} 与关系 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} 进入作用域，`TruthView`{.Agda} 则补充 Type 值的成员关系 `_∈ᵗ_`{.Agda}。
<!--ja-->
## 設定

構造 `𝒮ᵥ`{.Agda} は累積階層を台とし、真理値を零化命題 `Ω♯⁺ ℓ`{.Agda} にとる。ZF のモデルとは、その record が各公理の証拠を与える構造であり、どの証拠もこの論理の主張である。構造を開くと台 `S`{.Agda} と関係 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} がスコープに入り、`TruthView`{.Agda} が Type 値の帰属関係 `_∈ᵗ_`{.Agda} を加える。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The connectives of the null propositions come from `Connectives`{.Agda}: the conjunction `∧̃`{.Agda}, the disjunction `∨̃`{.Agda} and the implication `⇒̃`{.Agda}, with quantifiers over the carrier. Disjunction and existence are sheaf existentials.
<!--zh-->
零化命题的联结词来自 `Connectives`{.Agda}：合取 `∧̃`{.Agda}、析取 `∨̃`{.Agda}、蕴涵 `⇒̃`{.Agda}，以及对载体的量词。析取与存在都是层化存在量化。
<!--ja-->
零化命題の結合子は `Connectives`{.Agda} から来る。連言 `∧̃`{.Agda}、選言 `∨̃`{.Agda}、含意 `⇒̃`{.Agda}、そして台についての量化子である。選言と存在は層化存在量化である。
<!--/-->

```agda
open Connectives {ℓ}
```

<!--en-->
The records that state the axioms are those of `FOL.ZFModel`{.Agda} at the structure `𝒮ᵥ`{.Agda}. The type `SetOf Q`{.Agda} collects the sets whose members are exactly the elements satisfying a condition `Q`{.Agda}, and `setOf-unique`{.Agda} shows that such a set is unique once extensionality holds. The record `isZFModel`{.Agda} lists the axioms of ZF. The record `isZF₀Model`{.Agda} lists those that need no assumption, `ZFLift`{.Agda} lists the others, and `assemble`{.Agda} joins the two. The inclusion `_⊆ˢ_`{.Agda} is the condition of the power set.
<!--zh-->
陈述公理的 record 来自 `FOL.ZFModel`{.Agda} 在结构 `𝒮ᵥ`{.Agda} 处的实例。类型 `SetOf Q`{.Agda} 收集其成员恰是满足条件 `Q`{.Agda} 的元素的那些集合，`setOf-unique`{.Agda} 说明只要外延性成立，这样的集合是唯一的。record `isZFModel`{.Agda} 列出 ZF 的公理；`isZF₀Model`{.Agda} 列出不需要假设的那些，`ZFLift`{.Agda} 列出其余的，`assemble`{.Agda} 把两者合成。包含 `_⊆ˢ_`{.Agda} 是幂集的条件。
<!--ja-->
公理を述べる record は、構造 `𝒮ᵥ`{.Agda} での `FOL.ZFModel`{.Agda} のものである。型 `SetOf Q`{.Agda} は、成員がちょうど条件 `Q`{.Agda} を満たす要素であるような集合を集め、`setOf-unique`{.Agda} は外延性が成り立てばそのような集合が一意であることを示す。record `isZFModel`{.Agda} は ZF の公理を並べ、`isZF₀Model`{.Agda} は仮定を要しない公理を、`ZFLift`{.Agda} は残りを並べ、`assemble`{.Agda} が両者を組み上げる。包含 `_⊆ˢ_`{.Agda} は冪集合の条件である。
<!--/-->

```agda
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique; isZFModel; _⊆ˢ_; isZF₀Model; ZFLift; assemble )
```

<!--en-->
Formulas are interpreted by the semantics of `FOL.Semantics`{.Agda} at the structure `𝒮ᵥ`{.Agda}, with the truth values `sheafTruth V♯`{.Agda}. The module `At`{.Agda} fixes a constant interpretation, and at the identity a constant stands for the set that it names. We use the satisfaction relation `_⊨_`{.Agda} and the evaluation of terms `⟦_⟧`{.Agda}.
<!--zh-->
公式由 `FOL.Semantics`{.Agda} 的语义在结构 `𝒮ᵥ`{.Agda} 处解释，真值取 `sheafTruth V♯`{.Agda}。模块 `At`{.Agda} 固定一个常元解释，取恒等时常元就指它所命名的集合。我们使用满足关系 `_⊨_`{.Agda} 与词项求值 `⟦_⟧`{.Agda}。
<!--ja-->
論理式は `FOL.Semantics`{.Agda} の意味論によって構造 `𝒮ᵥ`{.Agda} で解釈され、真理値は `sheafTruth V♯`{.Agda} である。モジュール `At`{.Agda} は定数解釈を固定し、恒等写像のとき定数はその名が指す集合を表す。充足関係 `_⊨_`{.Agda} と項の評価 `⟦_⟧`{.Agda} を使う。
<!--/-->

```agda
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_; ⟦_⟧ )
```

<!--en-->
We also need fibres, the composition of equivalences, the equivalence between two logically equivalent propositions (`propBiimpl→Equiv`{.Agda}), and the fact that being contractible is a proposition (`isPropIsContr`{.Agda}).
<!--zh-->
我们还需要纤维、类型等价的复合、两个逻辑等价的命题之间的等价 (`propBiimpl→Equiv`{.Agda})，以及可缩性是命题这一事实 (`isPropIsContr`{.Agda})。
<!--ja-->
さらに、ファイバー、型同値の合成、論理的に同値な二つの命題の間の同値 (`propBiimpl→Equiv`{.Agda})、そして可縮であることが命題であるという事実 (`isPropIsContr`{.Agda}) を使う。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber; compEquiv; propBiimpl→Equiv )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
```

<!--en-->
**Lemma** (`realize`{.Agda}) Every axiom of the chapter says that the set of elements satisfying a condition `Q`{.Agda} exists and is unique, and the proofs follow one pattern. Given a candidate `b`{.Agda}, a function `to`{.Agda} from membership in `b`{.Agda} to `Q`{.Agda} and a function `from`{.Agda} in the other direction, `Ω♯⁺≡`{.Agda} identifies the truth values `x ∈ˢ b`{.Agda} and `Q x`{.Agda}. Then `setOf-unique`{.Agda}, with the extensionality of the hierarchy, shows that `SetOf Q`{.Agda} is contractible.
<!--zh-->
**引理** (`realize`{.Agda}) 本章每条公理都说：满足条件 `Q`{.Agda} 的元素所成的集合存在且唯一，证明遵循同一个模式。给定候选集合 `b`{.Agda}、从属于 `b`{.Agda} 到 `Q`{.Agda} 的函数 `to`{.Agda}，以及反方向的函数 `from`{.Agda}，`Ω♯⁺≡`{.Agda} 把真值 `x ∈ˢ b`{.Agda} 与 `Q x`{.Agda} 等同起来。再由 `setOf-unique`{.Agda} 和累积层级的外延性，`SetOf Q`{.Agda} 是可缩的。
<!--ja-->
**補題** (`realize`{.Agda}) この章のどの公理も、条件 `Q`{.Agda} を満たす要素からなる集合が存在し一意であることを述べ、証明は一つの型に従う。候補の集合 `b`{.Agda}、`b`{.Agda} への帰属から `Q`{.Agda} への関数 `to`{.Agda}、逆向きの関数 `from`{.Agda} が与えられたとき、`Ω♯⁺≡`{.Agda} が真理値 `x ∈ˢ b`{.Agda} と `Q x`{.Agda} を同一視する。すると `setOf-unique`{.Agda} と階層の外延性により、`SetOf Q`{.Agda} は可縮である。
<!--/-->

```agda
realize : (Q : S → Ω♯⁺ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → Ω♯⁺≡ (to x) (from x))
```

<!--en-->
A membership in a set of the form `sett X ix`{.Agda} is a sheaf existential over a fibre, and `rec♯`{.Agda} eliminates it into null propositions. The private helper `sett-out`{.Agda} reads an index and its path off a point of the fibre.
<!--zh-->
形如 `sett X ix`{.Agda} 的集合中的成员关系是纤维上的层化存在量化，`rec♯`{.Agda} 把它消去到零化命题中。私有的辅助函数 `sett-out`{.Agda} 从纤维的一点读出索引与路径。
<!--ja-->
`sett X ix`{.Agda} の形の集合への帰属関係はファイバー上の層化存在量化であり、`rec♯`{.Agda} がそれを零化命題へ除去する。private の補助関数 `sett-out`{.Agda} は、ファイバーの点から添字とパスを読み取る。
<!--/-->

```agda
private
  sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
           → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
  sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)
```

<!--en-->
## The weak model

The empty set, pairs and the numerals are sets with explicit index types. A numeral `# n`{.Agda} is indexed by `Fin n`{.Agda}, so no presentation of an earlier numeral is needed.
<!--zh-->
## 弱模型

空集、配对与数码都是带有显式索引类型的集合。数码 `# n`{.Agda} 以 `Fin n`{.Agda} 为索引，因此不需要先前数码的呈现。
<!--ja-->
## 弱いモデル

空集合、対、数項は、明示的な添字型をもつ集合である。数項 `# n`{.Agda} は `Fin n`{.Agda} で添字づけられるので、前の数項の提示は必要ない。
<!--/-->

```agda
private
  ∅ : V♯
  ∅ = sett (⊥* {ℓ}) (λ ())
```

<!--en-->
**Construction** (`⁅_,_⁆`{.Agda}) The pair of `a`{.Agda} and `b`{.Agda} is indexed by two points, sent to `a`{.Agda} and to `b`{.Agda}.
<!--zh-->
**构造** (`⁅_,_⁆`{.Agda}) `a`{.Agda} 与 `b`{.Agda} 的配对以两个点为索引，它们分别被送到 `a`{.Agda} 与 `b`{.Agda}。
<!--ja-->
**構成** (`⁅_,_⁆`{.Agda}) `a`{.Agda} と `b`{.Agda} の対は二点で添字づけられ、それらは `a`{.Agda} と `b`{.Agda} に送られる。
<!--/-->

```agda
  ⁅_,_⁆ : V♯ → V♯ → V♯
  ⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))
```

<!--en-->
**Construction** (`fin`{.Agda}) The function `fin n`{.Agda} enumerates the members of the numeral `# n`{.Agda}. For the successor `suc n`{.Agda}, the index `zero`{.Agda} gives the numeral `# n`{.Agda} itself, written out as a family indexed by `Fin n`{.Agda}, and the index `suc i`{.Agda} gives the entry `fin n i`{.Agda}. So the members of the numeral `# (suc n)`{.Agda} are `# n`{.Agda} and the members of `# n`{.Agda}.
<!--zh-->
**构造** (`fin`{.Agda}) 函数 `fin n`{.Agda} 枚举数码 `# n`{.Agda} 的成员。对后继 `suc n`{.Agda}，索引 `zero`{.Agda} 给出数码 `# n`{.Agda} 本身，它被写成以 `Fin n`{.Agda} 为索引的族；索引 `suc i`{.Agda} 给出项 `fin n i`{.Agda}。所以数码 `# (suc n)`{.Agda} 的成员是 `# n`{.Agda} 以及 `# n`{.Agda} 的成员。
<!--ja-->
**構成** (`fin`{.Agda}) 関数 `fin n`{.Agda} は数項 `# n`{.Agda} の成員を列挙する。後者 `suc n`{.Agda} では、添字 `zero`{.Agda} が数項 `# n`{.Agda} 自身を `Fin n`{.Agda} で添字づけられた族として書き下したものを与え、添字 `suc i`{.Agda} が項 `fin n i`{.Agda} を与える。したがって数項 `# (suc n)`{.Agda} の成員は、`# n`{.Agda} と `# n`{.Agda} の成員である。
<!--/-->

```agda
  fin : (n : ℕ) → Fin n → V♯
  fin (suc n) zero    = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
  fin (suc n) (suc i) = fin n i
```

<!--en-->
**Construction** (`#_`{.Agda}) The numeral `# n`{.Agda} lists its members by `fin n`{.Agda}, over the lift of `Fin n`{.Agda} to level `ℓ`{.Agda}.
<!--zh-->
**构造** (`#_`{.Agda}) 数码 `# n`{.Agda} 以 `Fin n`{.Agda} 提升到等级 `ℓ`{.Agda} 所得的类型为索引，用 `fin n`{.Agda} 列出它的成员。
<!--ja-->
**構成** (`#_`{.Agda}) 数項 `# n`{.Agda} は、`Fin n`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた型の上で、`fin n`{.Agda} によって成員を列挙する。
<!--/-->

```agda
  infix 30 #_
  #_ : ℕ → V♯
  # n = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
```

<!--en-->
**Construction** (`ω`{.Agda}) The set of natural numbers is indexed by the lift of `ℕ`{.Agda} and sends `n`{.Agda} to the numeral `# n`{.Agda}.
<!--zh-->
**构造** (`ω`{.Agda}) 自然数集以 `ℕ`{.Agda} 的提升为索引，并把 `n`{.Agda} 送到数码 `# n`{.Agda}。
<!--ja-->
**構成** (`ω`{.Agda}) 自然数の集合は `ℕ`{.Agda} の持ち上げで添字づけられ、`n`{.Agda} を数項 `# n`{.Agda} に送る。
<!--/-->

```agda
  ω : V♯
  ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)
```

<!--en-->
**Lemma** (`emptyZ`{.Agda}) The empty set realizes the false condition `⊥̃`{.Agda}. A member of `∅`{.Agda} is a sheaf existential over a fibre whose index lies in the empty type, so `absurd♯`{.Agda} turns it into a contradiction, with `⊥*-rec`{.Agda} refuting the index. In the other direction nothing satisfies `⊥̃`{.Agda}, which the absurd pattern records.
<!--zh-->
**引理** (`emptyZ`{.Agda}) 空集实现了假条件 `⊥̃`{.Agda}。`∅`{.Agda} 的成员是纤维上的层化存在量化，其索引位于空类型，所以 `absurd♯`{.Agda} 把它变成矛盾，其中 `⊥*-rec`{.Agda} 反驳索引。反方向上没有任何东西满足 `⊥̃`{.Agda}，荒谬模式记录了这一点。
<!--ja-->
**補題** (`emptyZ`{.Agda}) 空集合は偽の条件 `⊥̃`{.Agda} を実現する。`∅`{.Agda} の成員は、添字が空型にあるファイバー上の層化存在量化なので、`absurd♯`{.Agda} がそれを矛盾に変え、`⊥*-rec`{.Agda} が添字を反駁する。逆向きには `⊥̃`{.Agda} を満たすものがなく、不条理パターンがそれを記録する。
<!--/-->

```agda
emptyZ : isContr (SetOf (λ _ → ⊥̃))
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()
```

<!--en-->
**Lemma** (`pairZ`{.Agda}) The pair `⁅ a , b ⁆`{.Agda} realizes the condition `(x ≈ˢ a) ∨̃ (x ≈ˢ b)`{.Agda}, the disjunction of the sheaf logic. Both directions apply `map♯`{.Agda} to a conversion between a point of the fibre and an alternative. The function `which`{.Agda} sorts a point of the fibre by its index.
<!--zh-->
**引理** (`pairZ`{.Agda}) 配对 `⁅ a , b ⁆`{.Agda} 实现条件 `(x ≈ˢ a) ∨̃ (x ≈ˢ b)`{.Agda}，即[层]{.term-ref #sheaf}上逻辑的析取。两个方向都是把 `map♯`{.Agda} 作用于纤维的一点与一个选项之间的转换。函数 `which`{.Agda} 按索引对纤维的点分类。
<!--ja-->
**補題** (`pairZ`{.Agda}) 対 `⁅ a , b ⁆`{.Agda} は条件 `(x ≈ˢ a) ∨̃ (x ≈ˢ b)`{.Agda}、すなわち層の論理の選言を実現する。どちらの向きも、ファイバーの点と選択肢の間の変換に `map♯`{.Agda} を適用する。関数 `which`{.Agda} はファイバーの点を添字によって振り分ける。
<!--/-->

```agda
pairZ : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
pairZ a b = realize _ ⁅ a , b ⁆ (λ x → map♯ which) (λ x → map♯ back)
  where
  which : {x : S} → fiber (⊎-rec (λ _ → a) (λ _ → b)) x → (x ≡ a) ⊎ (x ≡ b)
```

<!--en-->
The index `inl _`{.Agda} gives the left alternative and the index `inr _`{.Agda} the right one, each with the path of the fibre reversed.
<!--zh-->
索引 `inl _`{.Agda} 给出左选项，索引 `inr _`{.Agda} 给出右选项，纤维的路径都要反转。
<!--ja-->
添字 `inl _`{.Agda} は左の選択肢を、添字 `inr _`{.Agda} は右の選択肢を与え、どちらもファイバーのパスを反転する。
<!--/-->

```agda
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
```

<!--en-->
The function `back`{.Agda} goes the other way: the left alternative uses the index `inl tt*`{.Agda} and the right alternative the index `inr tt*`{.Agda}.
<!--zh-->
函数 `back`{.Agda} 走相反的方向：左选项用索引 `inl tt*`{.Agda}，右选项用索引 `inr tt*`{.Agda}。
<!--ja-->
関数 `back`{.Agda} は逆向きである。左の選択肢は添字 `inl tt*`{.Agda} を、右の選択肢は添字 `inr tt*`{.Agda} を使う。
<!--/-->

```agda
  back : {x : S} → (x ≡ a) ⊎ (x ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p
```

<!--en-->
**Lemma** (`numeral-zero`{.Agda}) Nothing belongs to the numeral `# 0`{.Agda}. An index would be an element of the lift of `Fin 0`{.Agda}, which is empty, so `sett-out`{.Agda} applies with the absurd pattern `lift ()`{.Agda}. The target `⊥₀`{.Agda} is null, as in the chapter on set constructions.
<!--zh-->
**引理** (`numeral-zero`{.Agda}) 没有任何东西属于数码 `# 0`{.Agda}。索引会是 `Fin 0`{.Agda} 的提升中的元素，而它是空的，所以 `sett-out`{.Agda} 配合荒谬模式 `lift ()`{.Agda} 即可。目标 `⊥₀`{.Agda} 是零化命题，与集合构造一章相同。
<!--ja-->
**補題** (`numeral-zero`{.Agda}) 数項 `# 0`{.Agda} には何も属さない。添字は `Fin 0`{.Agda} の持ち上げの要素になるが、それは空なので、不条理パターン `lift ()`{.Agda} とともに `sett-out`{.Agda} が使える。目標 `⊥₀`{.Agda} は、集合の構成の章と同じく零化命題である。
<!--/-->

```agda
numeral-zero : (z : S) → z ∈ᵗ # zero → ⊥₀
numeral-zero z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ { (lift ()) }
```

<!--en-->
**Lemma** (`numeral-suc→`{.Agda}) A member of `# (suc n)`{.Agda} belongs to `# n`{.Agda} or equals `# n`{.Agda}, in the sense of the sheaf existential. The function `which`{.Agda} sorts the index of a point of the fibre.
<!--zh-->
**引理** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} 的成员属于 `# n`{.Agda} 或等于 `# n`{.Agda}，这是在层化存在量化的意义下说的。函数 `which`{.Agda} 对纤维中一点的索引分类。
<!--ja-->
**補題** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} の成員は、層化存在量化の意味で、`# n`{.Agda} に属するか `# n`{.Agda} に等しい。関数 `which`{.Agda} はファイバーの点の添字を振り分ける。
<!--/-->

```agda
numeral-suc→ : (n : ℕ) (z : S) → z ∈ᵗ # (suc n) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ]
numeral-suc→ n z = map♯ which
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → (z ∈ᵗ # n) ⊎ (z ≡ # n)
```

<!--en-->
The index `lift zero`{.Agda} is the numeral `# n`{.Agda} itself, which gives the equality after the path is reversed. An index `lift (suc i)`{.Agda} is the index `lift i`{.Agda} of a member of `# n`{.Agda}, with the same path.
<!--zh-->
索引 `lift zero`{.Agda} 就是数码 `# n`{.Agda} 本身，路径反转后即得等式。索引 `lift (suc i)`{.Agda} 是 `# n`{.Agda} 的成员的索引 `lift i`{.Agda}，路径相同。
<!--ja-->
添字 `lift zero`{.Agda} は数項 `# n`{.Agda} 自身であり、パスを反転すれば等式が得られる。添字 `lift (suc i)`{.Agda} は `# n`{.Agda} の成員の添字 `lift i`{.Agda} で、パスは同じである。
<!--/-->

```agda
  which (lift zero    , p) = inr (sym p)
  which (lift (suc i) , p) = inl ∣ lift i , p ∣♯
```

<!--en-->
**Lemma** (`numeral-suc←`{.Agda}) Conversely, each alternative gives a member of `# (suc n)`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} eliminates the sheaf existential and leaves the case analysis `back`{.Agda}.
<!--zh-->
**引理** (`numeral-suc←`{.Agda}) 反过来，每个选项都给出 `# (suc n)`{.Agda} 的一个成员。目标是零化命题，所以 `rec♯`{.Agda} 消去层化存在量化，留下分情形 `back`{.Agda}。
<!--ja-->
**補題** (`numeral-suc←`{.Agda}) 逆に、どちらの選択肢も `# (suc n)`{.Agda} の成員を与える。目標は零化命題なので、`rec♯`{.Agda} が層化存在量化を除去し、場合分け `back`{.Agda} が残る。
<!--/-->

```agda
numeral-suc← : (n : ℕ) (z : S) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ] → z ∈ᵗ # (suc n)
numeral-suc← n z = rec♯ ((z ∈ # (suc n)) .fst) ((z ∈ # (suc n)) .snd) back
  where
  back : (z ∈ᵗ # n) ⊎ (z ≡ # n) → z ∈ᵗ # (suc n)
```

<!--en-->
A member of `# n`{.Agda} has its index shifted by one, which `map♯`{.Agda} applies under the sheaf existential. An equality with `# n`{.Agda} uses the index `lift zero`{.Agda}.
<!--zh-->
`# n`{.Agda} 的成员的索引向后移一位，`map♯`{.Agda} 在层化存在量化之下作用这个移位。与 `# n`{.Agda} 的等式则使用索引 `lift zero`{.Agda}。
<!--ja-->
`# n`{.Agda} の成員の添字は一つ後ろへずらされ、`map♯`{.Agda} がそれを層化存在量化の下で適用する。`# n`{.Agda} との等式は添字 `lift zero`{.Agda} を使う。
<!--/-->

```agda
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) m
  back (inr p) = ∣ lift zero , sym p ∣♯
```

<!--en-->
**Lemma** (`infinityZ`{.Agda}) The set `ω`{.Agda} realizes the condition that `x`{.Agda} equals some numeral, stated as a sheaf existential over the lift of `ℕ`{.Agda} to level `ℓ-suc ℓ`{.Agda}. Both directions only change the level of the lifted index, with the path reversed.
<!--zh-->
**引理** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} 实现条件「`x`{.Agda} 等于某个数码」，这个条件表述为对 `ℕ` 提升到等级 `ℓ-suc ℓ` 所得类型的层化存在量化。两个方向都只是改变提升索引的等级，路径反转。
<!--ja-->
**補題** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} は「`x`{.Agda} がある数項に等しい」という条件を実現する。この条件は、`ℕ` をレベル `ℓ-suc ℓ` へ持ち上げた型の上の層化存在量化で述べられる。どちらの向きも持ち上げた添字のレベルを変えるだけで、パスは反転する。
<!--/-->

```agda
infinityZ : isContr (SetOf (λ x → ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ # (lower n)))
infinityZ = realize _ ω
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
```

<!--en-->
Separation by a condition valued in the small truth values `Ω♯ ℓ`{.Agda} is `separate₀`{.Agda} of the hierarchy chapter.
<!--zh-->
按取值于小真值 `Ω♯ ℓ`{.Agda} 的条件分离，就是[层级]{.term-ref #hierarchy}一章的 `separate₀`{.Agda}。
<!--ja-->
小さな真理値 `Ω♯ ℓ`{.Agda} に値をとる条件による分出は、階層の章の `separate₀`{.Agda} である。
<!--/-->

```agda
separationZ₀ : (a : S) (Q : S → Ω♯ ℓ) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑⁺ (Q x)))
separationZ₀ a Q = realize _ (separate₀ Q a)
  (λ x m → separate₀→ Q x a m .fst , lift (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (h .fst) (lower (h .snd)))
```

<!--en-->
A formula of the class `Δ₀`{.Agda} has a truth value with a small copy. Atomic formulas are small by `∈-small`{.Agda} and `locallySmall`{.Agda}, and the connectives preserve smallness, a disjunction through `∥∥♯≃¬¬`{.Agda}. A bounded quantifier ranges over the members of a set. Having a small copy is a null proposition (`nullSmall`{.Agda}), so the set may be taken in the form `sett X ix`{.Agda} given by `presented`{.Agda}, and the quantifier is then read over the small index type `X`{.Agda}.
<!--zh-->
`Δ₀`{.Agda} 类公式的真值有一个小副本。原子公式由 `∈-small`{.Agda} 与 `locallySmall`{.Agda} 知是小的，联结词保持小性，析取则经由 `∥∥♯≃¬¬`{.Agda}。有界量词的范围是一个集合的成员。拥有小副本是零化命题 (`nullSmall`{.Agda})，所以可以把这个集合取成 `presented`{.Agda} 给出的形式 `sett X ix`{.Agda}，然后在小索引类型 `X`{.Agda} 上解读量词。
<!--ja-->
`Δ₀`{.Agda} の論理式の真理値は小さな複製をもつ。原子論理式は `∈-small`{.Agda} と `locallySmall`{.Agda} によって小さく、結合子は小ささを保つ。選言は `∥∥♯≃¬¬`{.Agda} を通る。有界量化子は集合の成員を範囲とする。小さな複製をもつことは零化命題である (`nullSmall`{.Agda}) から、その集合を `presented`{.Agda} の与える形 `sett X ix`{.Agda} にとってよく、量化子は小さな添字型 `X`{.Agda} の上で読まれる。
<!--/-->

<!--en-->
We write `Small A`{.Agda} for the proposition that a null proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} has a small copy. It is a proposition by `isPropHasSize`{.Agda}.
<!--zh-->
我们把「等级 `ℓ-suc ℓ`{.Agda} 的零化命题 `A`{.Agda} 有小副本」这一命题记作 `Small A`{.Agda}。由 `isPropHasSize`{.Agda}，它是命题。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} の零化命題 `A`{.Agda} が小さな複製をもつという命題を `Small A`{.Agda} と書く。`isPropHasSize`{.Agda} により、これは命題である。
<!--/-->

```agda
private
  Small : (A : hProp (ℓ-suc ℓ)) → hProp (ℓ-suc ℓ)
  Small A = hasSize ℓ A , isPropHasSize ℓ A
```

<!--en-->
**Lemma** (`nullSmall`{.Agda}) Having a small copy is a null proposition. Let an irrefutable proposition `P`{.Agda} be given, with a small copy `f p`{.Agda} of `A`{.Agda} for each `p`{.Agda} in `P`{.Agda}. The small copy of `A`{.Agda} is the universal quantification over `P`{.Agda} of these copies. A proof of `A`{.Agda} gives a proof of each copy, and conversely the copies give proofs of `A`{.Agda} indexed by `P`{.Agda}, which the nullness `nA`{.Agda} of `A`{.Agda} glues.
<!--zh-->
**引理** (`nullSmall`{.Agda}) 拥有小副本是零化命题。给定不可反驳命题 `P`{.Agda}，并对 `P`{.Agda} 中的每个 `p`{.Agda} 给定 `A`{.Agda} 的小副本 `f p`{.Agda}。`A`{.Agda} 的小副本就是这些副本在 `P`{.Agda} 上的全称量化。`A`{.Agda} 的证明给出每个副本的证明；反过来，这些副本给出由 `P`{.Agda} 索引的 `A`{.Agda} 的证明，再由 `A`{.Agda} 的零化性 `nA`{.Agda} 把它们粘合起来。
<!--ja-->
**補題** (`nullSmall`{.Agda}) 小さな複製をもつことは零化命題である。反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各 `p`{.Agda} に対する `A`{.Agda} の小さな複製 `f p`{.Agda} が与えられたとする。`A`{.Agda} の小さな複製は、これらの複製の `P`{.Agda} についての全称量化である。`A`{.Agda} の証明は各複製の証明を与え、逆に複製たちは `P`{.Agda} で添字づけられた `A`{.Agda} の証明を与えて、`A`{.Agda} の零化性 `nA`{.Agda} がそれを貼り合わせる。
<!--/-->

```agda
  nullSmall : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → isNull ℓ (Small A)
  nullSmall A nA P d f = (∀[ p ∶ ⟨ P ⟩ ] f p .fst)
    , propBiimpl→Equiv ⟨ A ⟩isProp (isPropΠ λ p → ⟨ f p .fst ⟩isProp)
        (λ a p → equivFun (f p .snd) a)
        (λ k → nA P d λ p → invEq (f p .snd) (k p))
```

<!--en-->
**Construction** (`small`{.Agda}) A proposition `Q`{.Agda} at level `ℓ`{.Agda} with maps in both directions to a truth value `A`{.Agda} is a small copy of its underlying proposition, by `propBiimpl→Equiv`{.Agda}.
<!--zh-->
**构造** (`small`{.Agda}) 等级 `ℓ`{.Agda} 的命题 `Q`{.Agda} 若与真值 `A`{.Agda} 之间有双向的映射，则它是 `A`{.Agda} 的[底层]{.gloss}命题的小副本，这由 `propBiimpl→Equiv`{.Agda} 得到。
<!--ja-->
**構成** (`small`{.Agda}) レベル `ℓ`{.Agda} の命題 `Q`{.Agda} が真理値 `A`{.Agda} との間に双方向の写像をもてば、`propBiimpl→Equiv`{.Agda} により `Q`{.Agda} は `A`{.Agda} の基礎となる命題の小さな複製である。
<!--/-->

```agda
  small : (A : Ω♯⁺ ℓ) (Q : hProp ℓ) → (⟨ A ⟩♯ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ A ⟩♯) → hasSize ℓ (A .fst)
  small A Q f g = Q , propBiimpl→Equiv ⟨ A .fst ⟩isProp ⟨ Q ⟩isProp f g
```

<!--en-->
The private module `Bounded`{.Agda} handles a set `v`{.Agda} that is given as `sett X ix`{.Agda} by a path `pv`{.Agda}. Quantifying over the members of `v`{.Agda} is then quantifying over the small index type `X`{.Agda}. The module also fixes a truth value `B`{.Agda} depending on a set, and a small copy `Q`{.Agda} of `B`{.Agda} at every set. It shows that the bounded universal and existential quantifications of `B`{.Agda} over `v`{.Agda} have small copies.
<!--zh-->
私有模块 `Bounded`{.Agda} 处理由路径 `pv`{.Agda} 呈现为 `sett X ix`{.Agda} 的集合 `v`{.Agda}。此时对 `v`{.Agda} 的成员量化就是对小索引类型 `X`{.Agda} 量化。该模块还固定一个依赖于集合的真值 `B`{.Agda}，以及 `B`{.Agda} 在每个集合处的小副本 `Q`{.Agda}。它证明 `B`{.Agda} 在 `v`{.Agda} 上的有界全称量化与有界存在量化都有小副本。
<!--ja-->
private モジュール `Bounded`{.Agda} は、パス `pv`{.Agda} によって `v`{.Agda} が `sett X ix`{.Agda} として与えられている場合を扱う。このとき `v`{.Agda} の成員についての量化は、小さな添字型 `X`{.Agda} についての量化である。モジュールはさらに、集合に依存する真理値 `B`{.Agda} と、各集合での `B`{.Agda} の小さな複製 `Q`{.Agda} を固定する。そして `v`{.Agda} 上の `B`{.Agda} の有界全称量化と有界存在量化が小さな複製をもつことを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Bounded (v : V♯) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v) (B : S → Ω♯⁺ ℓ) (Q : (x : S) → hasSize ℓ (B x .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`mem`{.Agda}) Each index `x`{.Agda} gives a member of `v`{.Agda}: `ix x`{.Agda} belongs to `sett X ix`{.Agda} at the index `x`{.Agda}, and `pv`{.Agda} transports this to `v`{.Agda}.
<!--zh-->
**引理** (`mem`{.Agda}) 每个索引 `x`{.Agda} 给出 `v`{.Agda} 的一个成员：`ix x`{.Agda} 在索引 `x`{.Agda} 处属于 `sett X ix`{.Agda}，再由 `pv`{.Agda} 传输到 `v`{.Agda}。
<!--ja-->
**補題** (`mem`{.Agda}) 各添字 `x`{.Agda} は `v`{.Agda} の成員を与える。`ix x`{.Agda} は添字 `x`{.Agda} で `sett X ix`{.Agda} に属し、`pv`{.Agda} がこれを `v`{.Agda} へ輸送する。
<!--/-->

```agda
  mem : (x : X) → ix x ∈ᵗ v
  mem x = subst (ix x ∈ᵗ_) pv ∣ x , refl ∣♯
```

<!--en-->
**Lemma** (`out`{.Agda}) Conversely, every member `z`{.Agda} of `v`{.Agda} is merely the image of an index: transport the membership along the reversed `pv`{.Agda} to a membership in `sett X ix`{.Agda}, which is that sheaf existential.
<!--zh-->
**引理** (`out`{.Agda}) 反过来，`v`{.Agda} 的每个成员 `z`{.Agda} 仅仅是某个索引的像：沿反转的 `pv`{.Agda} 把成员关系传输成 `sett X ix`{.Agda} 中的成员关系，它就是那个层化存在量化。
<!--ja-->
**補題** (`out`{.Agda}) 逆に、`v`{.Agda} の各成員 `z`{.Agda} は単にある添字の像である。帰属関係を反転した `pv`{.Agda} に沿って `sett X ix`{.Agda} への帰属関係へ輸送すれば、それがその層化存在量化である。
<!--/-->

```agda
  out : (z : S) → z ∈ᵗ v → ∥ fiber ix z ∥♯[ ℓ ]
  out z m = subst (z ∈ᵗ_) (sym pv) m
```

<!--en-->
**Lemma** (`all-small`{.Agda}) The bounded universal quantification of `B`{.Agda} over `v`{.Agda} has a small copy.
<!--zh-->
**引理** (`all-small`{.Agda}) `B`{.Agda} 在 `v`{.Agda} 上的有界全称量化有小副本。
<!--ja-->
**補題** (`all-small`{.Agda}) `v`{.Agda} 上の `B`{.Agda} の有界全称量化は小さな複製をもつ。
<!--/-->

```agda
  all-small : hasSize ℓ ((∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) .fst)
```

<!--en-->
**Proof** The small copy is the quantification `∀[ x ∶ X ] Q (ix x) .fst`{.Agda} over the index type. From the bounded statement, instantiate at the member `ix x`{.Agda} given by `mem`{.Agda}, and convert with the equivalence of `Q`{.Agda}. Conversely, given the quantification over the indices and a member `z`{.Agda} of `v`{.Agda}, `out`{.Agda} supplies an index of `z`{.Agda}. The goal `B z`{.Agda} is null, so `rec♯`{.Agda} eliminates this sheaf existential, and the index is transported to `z`{.Agda}.
<!--zh-->
**证明** 小副本是对索引类型的量化 `∀[ x ∶ X ] Q (ix x) .fst`{.Agda}。由有界陈述出发，在 `mem`{.Agda} 给出的成员 `ix x`{.Agda} 处实例化，并用 `Q`{.Agda} 的等价转换。反过来，给定对索引的量化和 `v`{.Agda} 的成员 `z`{.Agda}，`out`{.Agda} 提供 `z`{.Agda} 的一个索引。目标 `B z`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 消去这个层化存在量化，再把索引传输到 `z`{.Agda}。
<!--ja-->
**証明** 小さな複製は、添字型についての量化 `∀[ x ∶ X ] Q (ix x) .fst`{.Agda} である。有界な主張から出発して、`mem`{.Agda} が与える成員 `ix x`{.Agda} で具体化し、`Q`{.Agda} の同値で変換する。逆に、添字についての量化と `v`{.Agda} の成員 `z`{.Agda} が与えられると、`out`{.Agda} が `z`{.Agda} の添字を供給する。目標 `B z`{.Agda} は零化命題なので、`rec♯`{.Agda} がこの層化存在量化を除去し、添字を `z`{.Agda} へ輸送する。
<!--/-->

```agda
  all-small = small (∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) (∀[ x ∶ X ] Q (ix x) .fst)
    (λ H x → equivFun (Q (ix x) .snd) (H (ix x) (mem x)))
    (λ K z m → rec♯ (B z .fst) (B z .snd)
        (λ u → subst (λ z → ⟨ B z ⟩♯) (u .snd) (invEq (Q (ix (u .fst)) .snd) (K (u .fst))))
        (out z m))
```

<!--en-->
**Lemma** (`some-small`{.Agda}) The bounded existential quantification of `B`{.Agda} over `v`{.Agda} has a small copy.
<!--zh-->
**引理** (`some-small`{.Agda}) `B`{.Agda} 在 `v`{.Agda} 上的有界存在量化有小副本。
<!--ja-->
**補題** (`some-small`{.Agda}) `v`{.Agda} 上の `B`{.Agda} の有界存在量化は小さな複製をもつ。
<!--/-->

```agda
  some-small : hasSize ℓ ((∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) .fst)
```

<!--en-->
**Proof** The small copy is the double negation `¬ ¬ W`{.Agda} of the mere existence `W`{.Agda} of an index at which the small copy of `B`{.Agda} holds. In one direction, a witness `z`{.Agda} in `v`{.Agda} is merely an index by `out`{.Agda}. If `W`{.Agda} were refuted, that index would give a contradiction, which `absurd♯`{.Agda} derives under the sheaf existential. In the other direction, `¬¬→∥∥♯₀`{.Agda} turns the double negation into a sheaf existential over indices, and `map♯`{.Agda} sends the index `x`{.Agda} to the member `ix x`{.Agda} of `v`{.Agda}.
<!--zh-->
**证明** 小副本是 `W`{.Agda} 的双重否定 `¬ ¬ W`{.Agda}，其中 `W`{.Agda} 是「存在某个索引使 `B`{.Agda} 的小副本成立」这一仅仅存在。一个方向上，`v`{.Agda} 中的见证 `z`{.Agda} 由 `out`{.Agda} 仅仅是某个索引。若 `W`{.Agda} 被反驳，这个索引就给出矛盾，`absurd♯`{.Agda} 在层化存在量化之下推出这一点。另一个方向上，`¬¬→∥∥♯₀`{.Agda} 把双重否定变成对索引的层化存在量化，`map♯`{.Agda} 再把索引 `x`{.Agda} 送到 `v`{.Agda} 的成员 `ix x`{.Agda}。
<!--ja-->
**証明** 小さな複製は、`W`{.Agda} の二重否定 `¬ ¬ W`{.Agda} である。ここで `W`{.Agda} は「`B`{.Agda} の小さな複製が成り立つ添字が存在する」という単なる存在である。一方の向きでは、`v`{.Agda} の中の証人 `z`{.Agda} は `out`{.Agda} により単にある添字である。`W`{.Agda} が反駁されるとすれば、その添字が矛盾を与え、`absurd♯`{.Agda} が層化存在量化の下でそれを導く。他方の向きでは、`¬¬→∥∥♯₀`{.Agda} が二重否定を添字についての層化存在量化に変え、`map♯`{.Agda} が添字 `x`{.Agda} を `v`{.Agda} の成員 `ix x`{.Agda} へ送る。
<!--/-->

```agda
  some-small = small (∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) (¬ ¬ W)
    (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u k →
       absurd♯ (λ w → k ∣ w .fst , equivFun (Q (ix (w .fst)) .snd)
                         (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd)) ∣₁)
         (out (u .fst) (u .snd .fst)))
    (λ nn → map♯ (λ w → ix (w .fst) , mem (w .fst) , invEq (Q (ix (w .fst)) .snd) (w .snd))
                 (¬¬→∥∥♯₀ nn))
```

<!--en-->
The proposition `W`{.Agda} is the mere existence of an index satisfying the small copy of the condition. It lives at level `ℓ`{.Agda}.
<!--zh-->
命题 `W`{.Agda} 是「存在满足条件的小副本的索引」这一仅仅存在，它位于等级 `ℓ`{.Agda}。
<!--ja-->
命題 `W`{.Agda} は、条件の小さな複製を満たす添字が存在するという単なる存在であり、レベル `ℓ`{.Agda} にある。
<!--/-->

```agda
    where
    W : hProp ℓ
    W = ∃[ x ∶ X ] Q (ix x) .fst
```

</div>
</details>

<!--en-->
**Lemma** (`Δ₀-small`{.Agda}) For a `Δ₀`{.Agda} formula `φ`{.Agda} and an environment `γ`{.Agda}, the truth value of `φ`{.Agda} at `γ`{.Agda} has a small copy. The proof follows the derivation of `Δ₀ φ`{.Agda}, with one clause for each way of building such a formula. The atomic formulas are small by `∈-small`{.Agda} and `locallySmall`{.Agda}, applied to the values of the two terms.
<!--zh-->
**引理** (`Δ₀-small`{.Agda}) 对 `Δ₀`{.Agda} 公式 `φ`{.Agda} 与环境 `γ`{.Agda}，`φ`{.Agda} 在 `γ`{.Agda} 处的真值有小副本。证明沿 `Δ₀ φ`{.Agda} 的推导进行，每种构造这类公式的方式对应一个子句。原子公式由 `∈-small`{.Agda} 与 `locallySmall`{.Agda} 知是小的，它们作用于两个词项的值。
<!--ja-->
**補題** (`Δ₀-small`{.Agda}) `Δ₀`{.Agda} の論理式 `φ`{.Agda} と環境 `γ`{.Agda} について、`φ`{.Agda} の `γ`{.Agda} での真理値は小さな複製をもつ。証明は `Δ₀ φ`{.Agda} の導出に従い、そのような論理式の作り方ごとに一つの節がある。原子論理式は、二つの項の値に適用した `∈-small`{.Agda} と `locallySmall`{.Agda} により小さい。
<!--/-->

```agda
Δ₀-small : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)
Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧ γ) (⟦ u ⟧ γ)
```

<!--en-->
For a conjunction, the conjunction of the two small copies is a small copy, by `small`{.Agda}. The copies `Qφ`{.Agda} and `Qψ`{.Agda} come from the induction hypotheses.
<!--zh-->
对于合取，两个小副本的合取就是小副本，这由 `small`{.Agda} 得到。副本 `Qφ`{.Agda} 与 `Qψ`{.Agda} 来自归纳假设。
<!--ja-->
連言については、二つの小さな複製の連言が小さな複製であり、これは `small`{.Agda} による。複製 `Qφ`{.Agda} と `Qψ`{.Agda} は帰納法の仮定から来る。
<!--/-->

```agda
Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∧̃ (γ ⊨ ψ)) (Qφ .fst ∧ Qψ .fst)
  (λ h → equivFun (Qφ .snd) (h .fst) , equivFun (Qψ .snd) (h .snd))
  (λ q → invEq (Qφ .snd) (q .fst) , invEq (Qψ .snd) (q .snd))
  where
  Qφ = Δ₀-small dφ γ
```

<!--en-->
The copy `Qψ`{.Agda} of the second conjunct is obtained in the same way.
<!--zh-->
第二个合取项的副本 `Qψ`{.Agda} 以同样的方式得到。
<!--ja-->
第二の連言肢の複製 `Qψ`{.Agda} も同様に得られる。
<!--/-->

```agda
  Qψ = Δ₀-small dψ γ
```

<!--en-->
A disjunction is a sheaf existential of a sum, which `∥∥♯≃¬¬`{.Agda} identifies with a double negation. The small copy is therefore `¬ ¬ (Qφ .fst ∨ Qψ .fst)`{.Agda}, and each direction of the equivalence applies the conversions of the two disjuncts under `map♯`{.Agda}.
<!--zh-->
析取是和类型的层化存在量化，`∥∥♯≃¬¬`{.Agda} 把它等同于双重否定。所以小副本是 `¬ ¬ (Qφ .fst ∨ Qψ .fst)`{.Agda}，等价的每个方向都在 `map♯`{.Agda} 之下作用两个析取项的转换。
<!--ja-->
選言は直和の層化存在量化であり、`∥∥♯≃¬¬`{.Agda} がそれを二重否定と同一視する。したがって小さな複製は `¬ ¬ (Qφ .fst ∨ Qψ .fst)`{.Agda} であり、同値の各向きは二つの選言肢の変換を `map♯`{.Agda} の下で適用する。
<!--/-->

```agda
Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∨̃ (γ ⊨ ψ)) (¬ ¬ (Qφ .fst ∨ Qψ .fst))
  (λ h → equivFun (∥∥♯≃¬¬ _)
           (map♯ (⊎-rec (λ a → inl (equivFun (Qφ .snd) a)) (λ b → inr (equivFun (Qψ .snd) b))) h))
  (λ nn → map♯ (⊎-rec (λ a → inl (invEq (Qφ .snd) a)) (λ b → inr (invEq (Qψ .snd) b)))
               (invEq (∥∥♯≃¬¬ _) nn))
```

<!--en-->
The copy `Qφ`{.Agda} of the first disjunct comes from the induction hypothesis.
<!--zh-->
第一个析取项的副本 `Qφ`{.Agda} 来自归纳假设。
<!--ja-->
第一の選言肢の複製 `Qφ`{.Agda} は帰納法の仮定から来る。
<!--/-->

```agda
  where
  Qφ = Δ₀-small dφ γ
```

<!--en-->
The copy `Qψ`{.Agda} of the second disjunct is obtained in the same way.
<!--zh-->
第二个析取项的副本 `Qψ`{.Agda} 以同样的方式得到。
<!--ja-->
第二の選言肢の複製 `Qψ`{.Agda} も同様に得られる。
<!--/-->

```agda
  Qψ = Δ₀-small dψ γ
```

<!--en-->
An implication needs no double negation. The small copy is the implication `Qφ .fst ⇒ Qψ .fst`{.Agda} of the two copies, and the equivalence composes with their conversions.
<!--zh-->
蕴涵不需要双重否定。小副本是两个副本的蕴涵 `Qφ .fst ⇒ Qψ .fst`{.Agda}，等价由它们的转换复合而成。
<!--ja-->
含意には二重否定が要らない。小さな複製は二つの複製の含意 `Qφ .fst ⇒ Qψ .fst`{.Agda} であり、同値はそれらの変換を合成したものである。
<!--/-->

```agda
Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ⇒̃ (γ ⊨ ψ)) (Qφ .fst ⇒ Qψ .fst)
  (λ h q → equivFun (Qψ .snd) (h (invEq (Qφ .snd) q)))
  (λ k a → invEq (Qψ .snd) (k (equivFun (Qφ .snd) a)))
  where
  Qφ = Δ₀-small dφ γ
```

<!--en-->
The copy `Qψ`{.Agda} of the conclusion is obtained in the same way.
<!--zh-->
结论的副本 `Qψ`{.Agda} 以同样的方式得到。
<!--ja-->
結論の複製 `Qψ`{.Agda} も同様に得られる。
<!--/-->

```agda
  Qψ = Δ₀-small dψ γ
```

<!--en-->
The false formula has the false proposition `⊥`{.Agda} as its small copy, and both directions are `⊥*-rec`{.Agda}.
<!--zh-->
假公式以假命题 `⊥`{.Agda} 为小副本，两个方向都是 `⊥*-rec`{.Agda}。
<!--ja-->
偽の論理式は偽の命題 `⊥`{.Agda} を小さな複製とし、どちらの向きも `⊥*-rec`{.Agda} である。
<!--/-->

```agda
Δ₀-small δ-⊥ γ = small ⊥̃ ⊥ (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
```

<!--en-->
A bounded universal quantifier `∀̇∈ t φ`{.Agda} ranges over the members of the set `⟦ t ⟧ γ`{.Agda}. Having a small copy is a null proposition (`nullSmall`{.Agda}), and the set is merely presented as `sett X ix`{.Agda} (`presented`{.Agda}). We therefore eliminate that presentation with `rec♯`{.Agda} and apply `Bounded.all-small`{.Agda} to the body `φ`{.Agda} in the extended environment, whose small copies come from the induction hypothesis.
<!--zh-->
有界全称量词 `∀̇∈ t φ`{.Agda} 的范围是集合 `⟦ t ⟧ γ`{.Agda} 的成员。拥有小副本是零化命题 (`nullSmall`{.Agda})，而该集合仅仅被呈现为 `sett X ix`{.Agda} (`presented`{.Agda})。因此我们用 `rec♯`{.Agda} 消去这个呈现，并把 `Bounded.all-small`{.Agda} 作用于扩张环境中的公式体 `φ`{.Agda}，它的小副本来自归纳假设。
<!--ja-->
有界全称量化子 `∀̇∈ t φ`{.Agda} は集合 `⟦ t ⟧ γ`{.Agda} の成員を範囲とする。小さな複製をもつことは零化命題であり (`nullSmall`{.Agda})、この集合は単に `sett X ix`{.Agda} として提示されている (`presented`{.Agda})。そこで `rec♯`{.Agda} でその提示を除去し、拡張した環境での本体 `φ`{.Agda} に `Bounded.all-small`{.Agda} を適用する。その小さな複製は帰納法の仮定から来る。
<!--/-->

```agda
Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∀̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∀̇∈ t φ) .fst) ((γ ⊨ ∀̇∈ t φ) .snd))
    (λ pr → Bounded.all-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))
```

<!--en-->
The bounded existential quantifier `∃̇∈ t φ`{.Agda} is treated in the same way, with `Bounded.some-small`{.Agda} in place of `Bounded.all-small`{.Agda}.
<!--zh-->
有界存在量词 `∃̇∈ t φ`{.Agda} 以同样的方式处理，只是用 `Bounded.some-small`{.Agda} 代替 `Bounded.all-small`{.Agda}。
<!--ja-->
有界存在量化子 `∃̇∈ t φ`{.Agda} も同様に扱い、`Bounded.all-small`{.Agda} の代わりに `Bounded.some-small`{.Agda} を使う。
<!--/-->

```agda
Δ₀-small (δ-∃∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∃̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∃̇∈ t φ) .fst) ((γ ⊨ ∃̇∈ t φ) .snd))
    (λ pr → Bounded.some-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))
```

<!--en-->
A small copy of a truth value of `Ω♯⁺ ℓ`{.Agda} is a small truth value, since nullness passes along the equivalence (`code♯`{.Agda}). Separation by a `Δ₀`{.Agda} formula is separation by the code of its truth value.
<!--zh-->
`Ω♯⁺ ℓ`{.Agda} 中真值的小副本是一个小真值，因为零化性沿等价传递 (`code♯`{.Agda})。按 `Δ₀`{.Agda} 公式的分离，就是按其真值编码的分离。
<!--ja-->
`Ω♯⁺ ℓ`{.Agda} の真理値の小さな複製は小さな真理値である。零化性は同値に沿って移るからである (`code♯`{.Agda})。`Δ₀`{.Agda} の論理式による分出は、その真理値の符号による分出である。
<!--/-->

```agda
code♯ : (A : Ω♯⁺ ℓ) → hasSize ℓ (A .fst) → Ω♯ ℓ
code♯ A (Q , e) = Q , λ P d f → equivFun e (A .snd P d λ p → invEq e (f p))
```

<!--en-->
**Lemma** (`separationBy`{.Agda}) If the truth value of a formula `φ`{.Agda} has a small copy at every set `x`{.Agda}, then the elements of `a`{.Agda} satisfying `φ`{.Agda} form a set. The set is the separation `separate₀ Q a`{.Agda} by the small truth value `Q x`{.Agda}. The two directions given to `realize`{.Agda} convert between `Q x`{.Agda} and the truth value of `φ`{.Agda} by the equivalence `sm x .snd`{.Agda}.
<!--zh-->
**引理** (`separationBy`{.Agda}) 若公式 `φ`{.Agda} 的真值在每个集合 `x`{.Agda} 处都有小副本，则 `a`{.Agda} 中满足 `φ`{.Agda} 的元素构成一个集合。这个集合就是按小真值 `Q x`{.Agda} 的分离 `separate₀ Q a`{.Agda}。交给 `realize`{.Agda} 的两个方向用等价 `sm x .snd`{.Agda} 在 `Q x`{.Agda} 与 `φ`{.Agda} 的真值之间转换。
<!--ja-->
**補題** (`separationBy`{.Agda}) 論理式 `φ`{.Agda} の真理値がどの集合 `x`{.Agda} でも小さな複製をもつなら、`a`{.Agda} の要素のうち `φ`{.Agda} を満たすものは集合をなす。その集合は小さな真理値 `Q x`{.Agda} による分出 `separate₀ Q a`{.Agda} である。`realize`{.Agda} に渡す二つの向きは、同値 `sm x .snd`{.Agda} によって `Q x`{.Agda} と `φ`{.Agda} の真理値の間を変換する。
<!--/-->

```agda
separationBy : (a : S) (φ : Formula S 1) → ((x : S) → hasSize ℓ (((x ∷ []) ⊨ φ) .fst))
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationBy a φ sm = realize _ (separate₀ Q a)
  (λ x m → separate₀→ Q x a m .fst , invEq (sm x .snd) (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (h .fst) (equivFun (sm x .snd) (h .snd)))
```

<!--en-->
The condition `Q x`{.Agda} is the small truth value of `(x ∷ []) ⊨ φ`{.Agda}, which `code♯`{.Agda} obtains from the small copy `sm x`{.Agda}.
<!--zh-->
条件 `Q x`{.Agda} 是 `(x ∷ []) ⊨ φ`{.Agda} 的小真值，由 `code♯`{.Agda} 从小副本 `sm x`{.Agda} 得到。
<!--ja-->
条件 `Q x`{.Agda} は `(x ∷ []) ⊨ φ`{.Agda} の小さな真理値であり、`code♯`{.Agda} が小さな複製 `sm x`{.Agda} から得る。
<!--/-->

```agda
  where
  Q : S → Ω♯ ℓ
  Q x = code♯ ((x ∷ []) ⊨ φ) (sm x)
```

<!--en-->
**Lemma** (`separationΔ₀`{.Agda}) Separation by a `Δ₀`{.Agda} formula is the special case in which the small copies come from `Δ₀-small`{.Agda}.
<!--zh-->
**引理** (`separationΔ₀`{.Agda}) 按 `Δ₀`{.Agda} 公式的分离是小副本来自 `Δ₀-small`{.Agda} 的特例。
<!--ja-->
**補題** (`separationΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式による分出は、小さな複製が `Δ₀-small`{.Agda} から来る特別な場合である。
<!--/-->

```agda
separationΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationΔ₀ a φ dφ = separationBy a φ λ x → Δ₀-small dφ (x ∷ [])
```

<!--en-->
Replacement needs no presentation either. Its conclusion `isContr (SetOf Q)`{.Agda} is a null proposition (`nullSetOf`{.Agda}), so by `elimProp`{.Agda} the domain may be taken to be `sett X ix`{.Agda}, and the image is then `sett X F`{.Agda}, where `F x`{.Agda} is the unique value at `ix x`{.Agda}.
<!--zh-->
替换同样不需要呈现。它的结论 `isContr (SetOf Q)`{.Agda} 是零化命题 (`nullSetOf`{.Agda})，所以借助 `elimProp`{.Agda} 可以把定义域取为 `sett X ix`{.Agda}，此时像就是 `sett X F`{.Agda}，其中 `F x`{.Agda} 是 `ix x`{.Agda} 处的唯一值。
<!--ja-->
置換も提示を必要としない。その結論 `isContr (SetOf Q)`{.Agda} は零化命題である (`nullSetOf`{.Agda}) から、`elimProp`{.Agda} によって定義域を `sett X ix`{.Agda} としてよく、そのとき像は `sett X F`{.Agda} である。ここで `F x`{.Agda} は `ix x`{.Agda} での一意な値である。
<!--/-->

```agda
nullSetOf : (Q : S → Ω♯⁺ ℓ) → isNull ℓ (SetOf Q , λ u v → setOf-unique extensionalV Q u .snd v)
nullSetOf Q P d f = v , spec
  where
```

<!--en-->
For a family `f`{.Agda} of realizations indexed by `P`{.Agda}, the set `g p`{.Agda} is the one chosen by the realization at `p`{.Agda}.
<!--zh-->
对由 `P`{.Agda} 索引的实现族 `f`{.Agda}，集合 `g p`{.Agda} 是 `p`{.Agda} 处的实现所选的集合。
<!--ja-->
`P`{.Agda} で添字づけられた実現の族 `f`{.Agda} に対し、集合 `g p`{.Agda} は `p`{.Agda} での実現が選ぶ集合である。
<!--/-->

```agda
  g : ⟨ P ⟩ → V♯
  g p = f p .fst
```

<!--en-->
These sets are glued along the irrefutable proposition `P`{.Agda}, since the hierarchy is a sheaf (`isSheafV♯`{.Agda}).
<!--zh-->
累积层级是[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，所以这些集合沿不可反驳命题 `P`{.Agda} 粘合。
<!--ja-->
階層は層であるから (`isSheafV♯`{.Agda})、これらの集合は反論不能な命題 `P`{.Agda} に沿って貼り合わされる。
<!--/-->

```agda
  v : V♯
  v = glueSheaf isSheafV♯ P d g
```

<!--en-->
The specification is checked by separating truth values along `P`{.Agda}. For each `p`{.Agda}, the glued set agrees with `g p`{.Agda} by `glueSheaf-β`{.Agda}, and `g p`{.Agda} realizes `Q`{.Agda} by the realization `f p`{.Agda}.
<!--zh-->
规格通过沿 `P`{.Agda} 分离真值来检验。对每个 `p`{.Agda}，粘合所得的集合由 `glueSheaf-β`{.Agda} 与 `g p`{.Agda} 一致，而 `g p`{.Agda} 由实现 `f p`{.Agda} 实现 `Q`{.Agda}。
<!--ja-->
仕様は `P`{.Agda} に沿って真理値を分離することで確かめる。各 `p`{.Agda} について、貼り合わせた集合は `glueSheaf-β`{.Agda} により `g p`{.Agda} と一致し、`g p`{.Agda} は実現 `f p`{.Agda} によって `Q`{.Agda} を実現する。
<!--/-->

```agda
  spec : (x : S) → (x ∈ v) ≡ Q x
  spec x = sepHProp♯ P d (x ∈ v) (Q x) λ p →
    cong (x ∈_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x
```

<!--en-->
The statement of replacement fixes a formula `φ`{.Agda} with two free variables, `y`{.Agda} for the value and `x`{.Agda} for the argument. If `φ`{.Agda} defines a function on the members of a set `a`{.Agda}, the image is the set of its values. The proof is by `elimProp`{.Agda} on `a`{.Agda}: the conclusion is null, so `a`{.Agda} may be taken to be `sett X ix`{.Agda} or a gluing. The module fixes `φ`{.Agda}.
<!--zh-->
替换的陈述固定一个带两个自由变元的公式 `φ`{.Agda}，其中 `y`{.Agda} 表示值，`x`{.Agda} 表示自变量。若 `φ`{.Agda} 在集合 `a`{.Agda} 的成员上定义了一个函数，则像就是它的值所成的集合。证明对 `a`{.Agda} 用 `elimProp`{.Agda}：结论是零化命题，所以可以把 `a`{.Agda} 取成 `sett X ix`{.Agda} 或一个粘合。该模块固定 `φ`{.Agda}。
<!--ja-->
置換の主張は、二つの自由変数をもつ論理式 `φ`{.Agda} を固定する。`y`{.Agda} は値、`x`{.Agda} は引数である。`φ`{.Agda} が集合 `a`{.Agda} の成員の上の関数を定めるなら、像はその値の集合である。証明は `a`{.Agda} についての `elimProp`{.Agda} による。結論は零化命題なので、`a`{.Agda} は `sett X ix`{.Agda} または貼り合わせにとってよい。このモジュールは `φ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : Formula S 2) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The condition on `y`{.Agda} is that some member `x`{.Agda} of `a`{.Agda} satisfies `φ`{.Agda} at the pair `y`{.Agda}, `x`{.Agda}. We call it `Img a y`{.Agda}.
<!--zh-->
关于 `y`{.Agda} 的条件是：`a`{.Agda} 的某个成员 `x`{.Agda} 使 `φ`{.Agda} 在序对 `y`{.Agda}、`x`{.Agda} 处成立。我们把它记作 `Img a y`{.Agda}。
<!--ja-->
`y`{.Agda} に対する条件は、`a`{.Agda} のある成員 `x`{.Agda} について `φ`{.Agda} が対 `y`{.Agda}、`x`{.Agda} で成り立つことである。これを `Img a y`{.Agda} と書く。
<!--/-->

```agda
  private
    Img : S → S → Ω♯⁺ ℓ
    Img a y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)
```

<!--en-->
The hypothesis of replacement says that `φ`{.Agda} is functional on `a`{.Agda}: each member `x`{.Agda} has exactly one value `y`{.Agda} with `φ`{.Agda}. We call this type `Fun a`{.Agda}.
<!--zh-->
替换的假设是 `φ`{.Agda} 在 `a`{.Agda} 上是函数式的：每个成员 `x`{.Agda} 恰有一个使 `φ`{.Agda} 成立的值 `y`{.Agda}。我们把这个类型记作 `Fun a`{.Agda}。
<!--ja-->
置換の仮定は、`φ`{.Agda} が `a`{.Agda} の上で関数的であること、すなわち各成員 `x`{.Agda} に `φ`{.Agda} を満たす値 `y`{.Agda} がちょうど一つあることである。この型を `Fun a`{.Agda} と書く。
<!--/-->

```agda
    Fun : S → Type (ℓ-suc ℓ)
    Fun a = (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)
```

<!--en-->
For a fixed `a`{.Agda}, the claim `Goal a`{.Agda} says that functionality gives a unique image. It is a proposition, because contractibility is.
<!--zh-->
对固定的 `a`{.Agda}，命题 `Goal a`{.Agda} 说：函数性给出唯一的像。它是命题，因为可缩性是命题。
<!--ja-->
固定した `a`{.Agda} に対し、主張 `Goal a`{.Agda} は、関数性が一意な像を与えると述べる。可縮であることが命題なので、これは命題である。
<!--/-->

```agda
    Goal : S → hProp (ℓ-suc (ℓ-suc ℓ))
    Goal a = (Fun a → isContr (SetOf (Img a))) , isPropΠ λ _ → isPropIsContr
```

<!--en-->
**Construction** (`settCase`{.Agda}) Consider first `a`{.Agda} of the form `sett X ix`{.Agda}, with functionality `fc`{.Agda}. The image is realized by the set `image`{.Agda} below, so `realize`{.Agda} applies.
<!--zh-->
**构造** (`settCase`{.Agda}) 先考虑 `a`{.Agda} 形如 `sett X ix`{.Agda}，函数性为 `fc`{.Agda} 的情形。像由下面的集合 `image`{.Agda} 实现，所以可用 `realize`{.Agda}。
<!--ja-->
**構成** (`settCase`{.Agda}) まず `a`{.Agda} が `sett X ix`{.Agda} の形で、関数性が `fc`{.Agda} である場合を考える。像は下の集合 `image`{.Agda} によって実現されるので、`realize`{.Agda} が使える。
<!--/-->

```agda
    settCase : (X : Type ℓ) (ix : X → V♯) → Fun (sett X ix) → isContr (SetOf (Img (sett X ix)))
    settCase X ix fc = realize _ image out inn
      where
```

<!--en-->
The letter `a`{.Agda} abbreviates the set `sett X ix`{.Agda}.
<!--zh-->
字母 `a`{.Agda} 是集合 `sett X ix`{.Agda} 的缩写。
<!--ja-->
文字 `a`{.Agda} は集合 `sett X ix`{.Agda} の略記である。
<!--/-->

```agda
      a : S
      a = sett X ix
```

<!--en-->
The value `F x`{.Agda} is the center of the contractible type of values that `fc`{.Agda} gives at the member `ix x`{.Agda}.
<!--zh-->
值 `F x`{.Agda} 是 `fc`{.Agda} 在成员 `ix x`{.Agda} 处给出的可缩值类型的中心。
<!--ja-->
値 `F x`{.Agda} は、`fc`{.Agda} が成員 `ix x`{.Agda} で与える可縮な値の型の中心である。
<!--/-->

```agda
      F : X → S
      F x = fc (ix x) ∣ x , refl ∣♯ .fst .fst
```

<!--en-->
The image is the set `sett X F`{.Agda}, indexed by the same type as `a`{.Agda}.
<!--zh-->
像是集合 `sett X F`{.Agda}，它与 `a`{.Agda} 用同一个类型作索引。
<!--ja-->
像は集合 `sett X F`{.Agda} であり、`a`{.Agda} と同じ型で添字づけられる。
<!--/-->

```agda
      image : S
      image = sett X F
```

<!--en-->
**Lemma** (`out`{.Agda}) A member of the image satisfies `Img a y`{.Agda}. Its index `x`{.Agda} gives the witness `ix x`{.Agda}, a member of `a`{.Agda}, and `φ`{.Agda} holds at the value `F x`{.Agda} by the choice of `F`{.Agda}, after transport along the path of the index.
<!--zh-->
**引理** (`out`{.Agda}) 像的成员满足 `Img a y`{.Agda}。它的索引 `x`{.Agda} 给出见证 `ix x`{.Agda}，它是 `a`{.Agda} 的成员；而由 `F`{.Agda} 的选取，`φ`{.Agda} 在值 `F x`{.Agda} 处成立，再沿索引的路径传输。
<!--ja-->
**補題** (`out`{.Agda}) 像の成員は `Img a y`{.Agda} を満たす。その添字 `x`{.Agda} は `a`{.Agda} の成員である証人 `ix x`{.Agda} を与え、`F`{.Agda} の選び方により `φ`{.Agda} は値 `F x`{.Agda} で成り立ち、添字のパスに沿って輸送する。
<!--/-->

```agda
      out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
      out y = map♯ λ u → ix (u .fst) , ∣ u .fst , refl ∣♯
        , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .fst .snd)
```

<!--en-->
**Lemma** (`inn`{.Agda}) Conversely, suppose that `y`{.Agda} satisfies `Img a y`{.Agda}, so some member of `a`{.Agda} has `φ`{.Agda} at `y`{.Agda}. The goal `y ∈ image`{.Agda} is null, so `rec♯`{.Agda} eliminates the sheaf existential twice, once for the witness and once for the index of that member in `sett X ix`{.Agda}. By the uniqueness of the value at `ix x`{.Agda}, `y`{.Agda} equals `F x`{.Agda}, so `x`{.Agda} is an index of `y`{.Agda} in the image.
<!--zh-->
**引理** (`inn`{.Agda}) 反过来，设 `y`{.Agda} 满足 `Img a y`{.Agda}，即 `a`{.Agda} 的某个成员使 `φ`{.Agda} 在 `y`{.Agda} 处成立。目标 `y ∈ image`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 两次消去层化存在量化：一次针对见证，一次针对该成员在 `sett X ix`{.Agda} 中的索引。由 `ix x`{.Agda} 处的值唯一，`y`{.Agda} 等于 `F x`{.Agda}，所以 `x`{.Agda} 是 `y`{.Agda} 在像中的索引。
<!--ja-->
**補題** (`inn`{.Agda}) 逆に、`y`{.Agda} が `Img a y`{.Agda} を満たす、すなわち `a`{.Agda} のある成員が `y`{.Agda} で `φ`{.Agda} を成り立たせるとする。目標 `y ∈ image`{.Agda} は零化命題なので、`rec♯`{.Agda} が層化存在量化を二度除去する。一度は証人について、もう一度はその成員の `sett X ix`{.Agda} における添字についてである。`ix x`{.Agda} での値の一意性により `y`{.Agda} は `F x`{.Agda} に等しく、したがって `x`{.Agda} は像における `y`{.Agda} の添字である。
<!--/-->

```agda
      inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
      inn y = rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd) λ w →
        rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd)
          (λ u → ∣ u .fst
               , cong (λ p → p .fst)
                   (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .snd
                     (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
          (w .snd .fst)
```

<!--en-->
**Construction** (`glueCase`{.Agda}) Consider next `a`{.Agda} of the form `glue P d h`{.Agda}, where `P`{.Agda} is irrefutable and each `h p`{.Agda} satisfies the claim.
<!--zh-->
**构造** (`glueCase`{.Agda}) 再考虑 `a`{.Agda} 形如 `glue P d h`{.Agda}，其中 `P`{.Agda} 不可反驳，且每个 `h p`{.Agda} 都满足该命题的情形。
<!--ja-->
**構成** (`glueCase`{.Agda}) 次に `a`{.Agda} が `glue P d h`{.Agda} の形で、`P`{.Agda} が反論不能であり各 `h p`{.Agda} が主張を満たす場合を考える。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ Goal (h p) ⟩) → ⟨ Goal (glue P d h) ⟩
```

<!--en-->
A member of `h p`{.Agda} is a member of the glued set by the gluing law, so `φ`{.Agda} is functional on `h p`{.Agda}, and the induction hypothesis gives a realization of its image. These realizations, transported along the gluing laws, glue along `P`{.Agda} by `nullSetOf`{.Agda}, and `setOf-unique`{.Agda} shows that the result is unique.
<!--zh-->
由粘合律，`h p`{.Agda} 的成员是粘合集合的成员，所以 `φ`{.Agda} 在 `h p`{.Agda} 上是函数式的，归纳假设给出它的像的一个实现。这些实现沿粘合律传输后，由 `nullSetOf`{.Agda} 沿 `P`{.Agda} 粘合，而 `setOf-unique`{.Agda} 说明结果是唯一的。
<!--ja-->
粘合の法則により `h p`{.Agda} の成員は貼り合わせた集合の成員なので、`φ`{.Agda} は `h p`{.Agda} の上で関数的であり、帰納法の仮定がその像の実現を与える。これらの実現を貼り合わせの法則に沿って輸送すると、`nullSetOf`{.Agda} により `P`{.Agda} に沿って貼り合わされ、`setOf-unique`{.Agda} が結果の一意性を示す。
<!--/-->

```agda
    glueCase P d h ih fc = setOf-unique extensionalV (Img (glue P d h))
      (nullSetOf (Img (glue P d h)) P d λ p →
        subst (λ a → SetOf (Img a)) (sym (glue-β P d h p))
          (ih p (λ x m → fc x (subst (x ∈ᵗ_) (sym (glue-β P d h p)) m)) .fst))
```

<!--en-->
**Lemma** (`replacementZ`{.Agda}) Replacement holds for every set `a`{.Agda}. The claim `Goal a`{.Agda} is a proposition, so `elimProp`{.Agda} reduces it to the two cases `settCase`{.Agda} and `glueCase`{.Agda}.
<!--zh-->
**引理** (`replacementZ`{.Agda}) 替换对每个集合 `a`{.Agda} 成立。命题 `Goal a`{.Agda} 是命题，所以 `elimProp`{.Agda} 把它化归为 `settCase`{.Agda} 与 `glueCase`{.Agda} 两种情形。
<!--ja-->
**補題** (`replacementZ`{.Agda}) 置換はすべての集合 `a`{.Agda} で成り立つ。主張 `Goal a`{.Agda} は命題なので、`elimProp`{.Agda} がそれを二つの場合 `settCase`{.Agda} と `glueCase`{.Agda} に帰着させる。
<!--/-->

```agda
  replacementZ : (a : S) → Fun a → isContr (SetOf (Img a))
  replacementZ = elimProp (λ a → Goal a .snd) (λ X ix _ → settCase X ix) glueCase
```

</div>
</details>

<!--en-->
**Theorem** (`V⊨ZF₀`{.Agda}) The cumulative hierarchy is a weak model of ZF, with no assumption.
<!--zh-->
**定理** (`V⊨ZF₀`{.Agda}) 累积层级是 ZF 的弱模型，无需任何假设。
<!--ja-->
**定理** (`V⊨ZF₀`{.Agda}) 累積階層は、仮定なしに ZF の弱いモデルである。
<!--/-->

```agda
V⊨ZF₀ : isZF₀Model
V⊨ZF₀ = record
  { extensional     = extensionalV
  ; foundation      = foundationV
  ; hasEmpty        = emptyZ
```

<!--en-->
The fields for pairing, the two restricted forms of separation and replacement are the lemmas `pairZ`{.Agda}, `separationZ₀`{.Agda}, `separationΔ₀`{.Agda} and `replacementZ`{.Agda}. Replacement takes its arguments in the order of the record.
<!--zh-->
配对、两种受限形式的分离与替换的字段，依次是引理 `pairZ`{.Agda}、`separationZ₀`{.Agda}、`separationΔ₀`{.Agda} 与 `replacementZ`{.Agda}。替换按 record 的顺序接收参数。
<!--ja-->
対、二つの制限された形の分出、置換のフィールドは、補題 `pairZ`{.Agda}、`separationZ₀`{.Agda}、`separationΔ₀`{.Agda}、`replacementZ`{.Agda} である。置換は record の順に引数を受け取る。
<!--/-->

```agda
  ; hasPair         = pairZ
  ; hasSeparation₀  = separationZ₀
  ; hasSeparationΔ₀ = separationΔ₀
  ; hasReplacement  = λ a φ → replacementZ φ a
```

<!--en-->
The remaining fields give the numerals with their membership laws, and infinity: `ω`{.Agda} collects the numerals.
<!--zh-->
其余的字段给出数码及其成员关系规律，以及无穷：`ω`{.Agda} 收集了数码。
<!--ja-->
残りのフィールドは、数項とその帰属関係の法則、そして無限を与える。`ω`{.Agda} が数項を集める。
<!--/-->

```agda
  ; numeral         = #_
  ; numeral-zero    = numeral-zero
  ; numeral-suc     = λ n z → numeral-suc→ n z , numeral-suc← n z
  ; hasInfinity     = infinityZ }
```

<!--en-->
## The lift

Union and power set need, for every set, a function out of its members, and that is what the presentations of the preceding chapters provide. They are taken from Ω♯-resizing alone.
<!--zh-->
## 提升

并与幂集需要对每个集合都有一个从其成员出发的函数，而这正是前几章的呈现所提供的。它们只取自 Ω♯ 降级。
<!--ja-->
## 持ち上げ

和集合と冪集合は、すべての集合についてその成員からの関数を必要とし、それを与えるのが前の諸章の提示である。これらは Ω♯ リサイズだけから得られる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lift₀ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open import V.Constructions {ℓ} Ω♯r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )

  unionZ : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))
  unionZ a = realize _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)

  powerZ : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
  powerZ a = realize _ (𝒫V a) (λ x → power→) (λ x → power←)
```

</div>
</details>

<!--en-->
Separation for an arbitrary formula needs a small copy of a truth value with unbounded quantifiers, which lives at level `ℓ-suc ℓ`{.Agda}. Null resizing supplies it, and no presentation is used.
<!--zh-->
对任意公式的分离需要带无界量词的真值的小副本，而这样的真值位于等级 `ℓ-suc ℓ`{.Agda}。零化命题降级提供这个副本，过程中不用任何呈现。
<!--ja-->
任意の論理式による分出には、有界でない量化子を含む真理値の小さな複製が必要であり、そのような真理値はレベル `ℓ-suc ℓ`{.Agda} にある。零化命題リサイズがその複製を与え、提示はまったく使わない。
<!--/-->

```agda
separationNullResizing : NullResizing ℓ → (a : S) (φ : Formula S 1)
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationNullResizing nr a φ = separationBy a φ λ x → nr (((x ∷ []) ⊨ φ) .fst) (((x ∷ []) ⊨ φ) .snd)
```

<!--en-->
**Construction** (`liftV`{.Agda}) Ω♯⁺-resizing lifts the weak model: union and power set from its Ω♯-resizing half, separation from its null-resizing half.
<!--zh-->
**构造** (`liftV`{.Agda}) Ω♯⁺ 降级提升弱模型：并与幂集取自它的 Ω♯ 降级一半，分离取自它的零化命题降级一半。
<!--ja-->
**構成** (`liftV`{.Agda}) Ω♯⁺ リサイズは弱いモデルを持ち上げる。和集合と冪集合はその Ω♯ リサイズの半分から、分出はその零化命題リサイズの半分から得る。
<!--/-->

```agda
liftV : Ω♯⁺Resizing ℓ → ZFLift V⊨ZF₀
liftV Ω♯⁺r = record
  { hasUnion      = Lift₀.unionZ (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  ; hasSeparation = separationNullResizing (Ω♯⁺Resizing→NullResizing Ω♯⁺r)
  ; hasPower      = Lift₀.powerZ (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) }
```

<!--en-->
**Theorem** (`V⊨ZF`{.Agda}) Under Ω♯⁺-resizing, the cumulative hierarchy is a model of ZF: the weak model assembled with its lift.
<!--zh-->
**定理** (`V⊨ZF`{.Agda}) 在 Ω♯⁺ 降级之下，累积层级是 ZF 的模型：它就是弱模型与其提升的合成。
<!--ja-->
**定理** (`V⊨ZF`{.Agda}) Ω♯⁺ リサイズのもとで、累積階層は ZF のモデルである。それは弱いモデルとその持ち上げを組み上げたものである。
<!--/-->

```agda
V⊨ZF : Ω♯⁺Resizing ℓ → isZFModel
V⊨ZF Ω♯⁺r = assemble V⊨ZF₀ (liftV Ω♯⁺r)
```

<!--en-->
The ledger of the theorem, read off the two records:

| Axiom | Consumes | Supplied by |
| --- | --- | --- |
| extensionality | none | `extensionalV`{.Agda} |
| foundation | none | `foundationV`{.Agda} |
| empty set | none | `emptyZ`{.Agda} |
| pairing | none | `pairZ`{.Agda} |
| separation by small conditions and `Δ₀`{.Agda} formulas | none | `separationZ₀`{.Agda}, `separationΔ₀`{.Agda} |
| replacement | none | `replacementZ`{.Agda} |
| infinity | none | `infinityZ`{.Agda} |
| union | Ω♯-resizing | `Lift₀.unionZ`{.Agda} |
| power set | Ω♯-resizing | `Lift₀.powerZ`{.Agda} |
| separation for every formula | null resizing | `separationNullResizing`{.Agda} |
: Which part of Ω♯⁺-resizing each axiom of ZF consumes in the cumulative hierarchy
<!--zh-->
从两个 record 读出的该定理的账目：

| 公理 | 消耗 | 提供者 |
| --- | --- | --- |
| 外延 | 无 | `extensionalV`{.Agda} |
| 基础 | 无 | `foundationV`{.Agda} |
| 空集 | 无 | `emptyZ`{.Agda} |
| 配对 | 无 | `pairZ`{.Agda} |
| 按小条件与 `Δ₀`{.Agda} 公式分离 | 无 | `separationZ₀`{.Agda}、`separationΔ₀`{.Agda} |
| 替换 | 无 | `replacementZ`{.Agda} |
| 无穷 | 无 | `infinityZ`{.Agda} |
| 并 | Ω♯ 降级 | `Lift₀.unionZ`{.Agda} |
| 幂集 | Ω♯ 降级 | `Lift₀.powerZ`{.Agda} |
| 对任意公式分离 | 零化命题降级 | `separationNullResizing`{.Agda} |
: 在累积层级中，ZF 的每条公理消耗 Ω♯⁺ 降级的哪一部分
<!--ja-->
二つの record から読み取れる、この定理の帳簿は次のとおりである。

| 公理 | 消費するもの | 供給するもの |
| --- | --- | --- |
| 外延性 | なし | `extensionalV`{.Agda} |
| 基礎 | なし | `foundationV`{.Agda} |
| 空集合 | なし | `emptyZ`{.Agda} |
| 対 | なし | `pairZ`{.Agda} |
| 小さな条件と `Δ₀`{.Agda} の論理式による分出 | なし | `separationZ₀`{.Agda}、`separationΔ₀`{.Agda} |
| 置換 | なし | `replacementZ`{.Agda} |
| 無限 | なし | `infinityZ`{.Agda} |
| 和集合 | Ω♯ リサイズ | `Lift₀.unionZ`{.Agda} |
| 冪集合 | Ω♯ リサイズ | `Lift₀.powerZ`{.Agda} |
| 任意の論理式による分出 | 零化命題リサイズ | `separationNullResizing`{.Agda} |
: 累積階層において、ZF の各公理が Ω♯⁺ リサイズのどの部分を消費するか
<!--/-->

<!--en-->
## The presentation theorem

Ω♯-resizing is not merely sufficient for presentations; it is what they say. The two-element set `{∅, {∅}}`{.Agda} already has a type of members equivalent to `Ω♯ ℓ`{.Agda}: a small truth value `Q`{.Agda} gives the member glued along the decision of `Q`{.Agda}, which is `{∅}`{.Agda} where `Q`{.Agda} holds and `∅`{.Agda} where it is refuted, and a member `z`{.Agda} gives the small truth value of `∅ ∈ z`{.Agda}.
<!--zh-->
## 呈现定理

Ω♯ 降级对呈现而言不只是充分的；它正是呈现所说的内容。二元集合 `{∅, {∅}}`{.Agda} 的成员类型就已经等价于 `Ω♯ ℓ`{.Agda}：小真值 `Q`{.Agda} 给出沿 `Q`{.Agda} 的判定粘合而得的成员，它在 `Q`{.Agda} 成立处是 `{∅}`{.Agda}，在被反驳处是 `∅`{.Agda}；成员 `z`{.Agda} 则给出 `∅ ∈ z`{.Agda} 的小真值。
<!--ja-->
## 提示定理

Ω♯ リサイズは、提示にとって十分であるだけではない。それは提示が述べることそのものである。二元集合 `{∅, {∅}}`{.Agda} の成員の型はすでに `Ω♯ ℓ`{.Agda} と同値である。小さな真理値 `Q`{.Agda} は、`Q`{.Agda} の判定に沿って貼り合わせた成員を与え、それは `Q`{.Agda} が成り立つところでは `{∅}`{.Agda}、反駁されるところでは `∅`{.Agda} である。成員 `z`{.Agda} は `∅ ∈ z`{.Agda} の小さな真理値を与える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module TwoElement where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`one`{.Agda} `two`{.Agda})

- `one`{.Agda} is the set `{∅}`{.Agda}, indexed by one point.
- `two`{.Agda} is the set `{∅, {∅}}`{.Agda}, indexed by two points sent to `∅`{.Agda} and to `one`{.Agda}.
<!--zh-->
**构造** (`one`{.Agda} `two`{.Agda})

- `one`{.Agda} 是集合 `{∅}`{.Agda}，以一个点为索引。
- `two`{.Agda} 是集合 `{∅, {∅}}`{.Agda}，以两个点为索引，它们分别被送到 `∅`{.Agda} 与 `one`{.Agda}。
<!--ja-->
**構成** (`one`{.Agda} `two`{.Agda})

- `one`{.Agda} は集合 `{∅}`{.Agda} で、一点で添字づけられる。
- `two`{.Agda} は集合 `{∅, {∅}}`{.Agda} で、二点で添字づけられ、それらは `∅`{.Agda} と `one`{.Agda} に送られる。
<!--/-->

```agda
  one two : V♯
  one = sett (⊤* {ℓ}) (λ _ → ∅)
  two = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → ∅) (λ _ → one))
```

<!--en-->
**Lemma** (`∅∉∅`{.Agda}) The empty set has no member: an index would be an element of the empty type.
<!--zh-->
**引理** (`∅∉∅`{.Agda}) 空集没有成员：索引会是空类型中的元素。
<!--ja-->
**補題** (`∅∉∅`{.Agda}) 空集合には成員がない。添字は空型の要素になってしまうからである。
<!--/-->

```agda
  ∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
  ∅∉∅ = absurd♯ λ u → ⊥*-rec (u .fst)
```

<!--en-->
**Lemma** (`∅∈one`{.Agda}) The empty set belongs to `one`{.Agda}, at its unique index.
<!--zh-->
**引理** (`∅∈one`{.Agda}) 空集属于 `one`{.Agda}，在它唯一的索引处。
<!--ja-->
**補題** (`∅∈one`{.Agda}) 空集合は `one`{.Agda} に属する。その唯一の添字においてである。
<!--/-->

```agda
  ∅∈one : ∅ ∈ᵗ one
  ∅∈one = ∣ tt* , refl ∣♯
```

<!--en-->
**Construction** (`sub`{.Agda}) A small truth value `Q`{.Agda} selects a member of `two`{.Agda}. The decision of `Q`{.Agda}, the proposition `decProp (Q .fst)`{.Agda}, need not hold, but it is irrefutable by `irrefutableDec`{.Agda}, so we may glue along it. The set `sub Q`{.Agda} is `one`{.Agda} where `Q`{.Agda} holds and `∅`{.Agda} where `Q`{.Agda} is refuted.
<!--zh-->
**构造** (`sub`{.Agda}) 小真值 `Q`{.Agda} 选出 `two`{.Agda} 的一个成员。`Q`{.Agda} 的判定，即命题 `decProp (Q .fst)`{.Agda}，未必成立，但由 `irrefutableDec`{.Agda} 它是不可反驳的，所以可以沿它粘合。集合 `sub Q`{.Agda} 在 `Q`{.Agda} 成立处是 `one`{.Agda}，在 `Q`{.Agda} 被反驳处是 `∅`{.Agda}。
<!--ja-->
**構成** (`sub`{.Agda}) 小さな真理値 `Q`{.Agda} は `two`{.Agda} の成員を一つ選ぶ。`Q`{.Agda} の判定、すなわち命題 `decProp (Q .fst)`{.Agda} は成り立つとは限らないが、`irrefutableDec`{.Agda} により反論不能なので、それに沿って貼り合わせられる。集合 `sub Q`{.Agda} は `Q`{.Agda} が成り立つところでは `one`{.Agda}、`Q`{.Agda} が反駁されるところでは `∅`{.Agda} である。
<!--/-->

```agda
  sub : Ω♯ ℓ → V♯
  sub Q = glue (decProp (Q .fst)) (irrefutableDec (Q .fst)) (⊎-rec (λ _ → one) (λ _ → ∅))
```

<!--en-->
**Lemma** (`sub∈two`{.Agda}) The glued set belongs to `two`{.Agda}. The goal is a membership, which is null, so `irrefutable♯`{.Agda} reduces it to a membership for each decision of `Q`{.Agda}.
<!--zh-->
**引理** (`sub∈two`{.Agda}) 粘合所得的集合属于 `two`{.Agda}。目标是成员关系，它是零化命题，所以 `irrefutable♯`{.Agda} 把它化归为对 `Q`{.Agda} 的每个判定的成员关系。
<!--ja-->
**補題** (`sub∈two`{.Agda}) 貼り合わせた集合は `two`{.Agda} に属する。目標は帰属関係で零化命題なので、`irrefutable♯`{.Agda} がそれを `Q`{.Agda} の各判定に対する帰属関係に帰着させる。
<!--/-->

```agda
  sub∈two : (Q : Ω♯ ℓ) → sub Q ∈ᵗ two
  sub∈two Q = irrefutable♯ P d which
    where
```

<!--en-->
The letters `P`{.Agda}, `d`{.Agda} and `h`{.Agda} abbreviate the decision of `Q`{.Agda}, its irrefutability, and the family being glued.
<!--zh-->
字母 `P`{.Agda}、`d`{.Agda}、`h`{.Agda} 分别是 `Q`{.Agda} 的判定、它的不可反驳性，以及被粘合的族的缩写。
<!--ja-->
文字 `P`{.Agda}、`d`{.Agda}、`h`{.Agda} は、`Q`{.Agda} の判定、その反論不能性、貼り合わせる族の略記である。
<!--/-->

```agda
    P = decProp (Q .fst)
    d = irrefutableDec (Q .fst)
    h = ⊎-rec (λ _ → one) (λ _ → ∅)
```

<!--en-->
For a proof of `Q`{.Agda} the set is `one`{.Agda}, with the index `inr tt*`{.Agda}. For a refutation it is `∅`{.Agda}, with the index `inl tt*`{.Agda}. In both cases the path is the gluing law `glue-β`{.Agda}, reversed.
<!--zh-->
对 `Q`{.Agda} 的证明，该集合是 `one`{.Agda}，索引为 `inr tt*`{.Agda}；对反驳，它是 `∅`{.Agda}，索引为 `inl tt*`{.Agda}。两种情形下的路径都是粘合律 `glue-β`{.Agda} 的反转。
<!--ja-->
`Q`{.Agda} の証明に対しては集合は `one`{.Agda} で、添字は `inr tt*`{.Agda} である。反駁に対しては `∅`{.Agda} で、添字は `inl tt*`{.Agda} である。どちらの場合もパスは貼り合わせの法則 `glue-β`{.Agda} の反転である。
<!--/-->

```agda
    which : ⟨ P ⟩ → ∥ fiber (⊎-rec (λ _ → ∅) (λ _ → one)) (sub Q) ∥♯[ ℓ ]
    which (inl q)  = ∣ inr tt* , sym (glue-β P d h (inl q)) ∣♯
    which (inr nq) = ∣ inl tt* , sym (glue-β P d h (inr nq)) ∣♯
```

<!--en-->
**Construction** (`has∅`{.Agda}) A set `z`{.Agda} gives the small truth value of the membership of `∅`{.Agda} in `z`{.Agda}, with its nullness, by `∈-small`{.Agda} and `∈-smallNull`{.Agda}.
<!--zh-->
**构造** (`has∅`{.Agda}) 集合 `z`{.Agda} 给出 `∅`{.Agda} 属于 `z`{.Agda} 的小真值，连同它的零化性，这由 `∈-small`{.Agda} 与 `∈-smallNull`{.Agda} 得到。
<!--ja-->
**構成** (`has∅`{.Agda}) 集合 `z`{.Agda} は、`∅`{.Agda} が `z`{.Agda} に属するという小さな真理値をその零化性とともに与える。これは `∈-small`{.Agda} と `∈-smallNull`{.Agda} による。
<!--/-->

```agda
  has∅ : V♯ → Ω♯ ℓ
  has∅ z = ∈-small ∅ z .fst , ∈-smallNull ∅ z
```

<!--en-->
**Lemma** (`member→one`{.Agda}) A member `z`{.Agda} of `two`{.Agda} that contains `∅`{.Agda} equals `one`{.Agda}. The goal is a path, null by `nullPath`{.Agda}, so `rec♯`{.Agda} reads the index of `z`{.Agda} in `two`{.Agda}.
<!--zh-->
**引理** (`member→one`{.Agda}) `two`{.Agda} 的含有 `∅`{.Agda} 的成员 `z`{.Agda} 等于 `one`{.Agda}。目标是路径，由 `nullPath`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 读出 `z`{.Agda} 在 `two`{.Agda} 中的索引。
<!--ja-->
**補題** (`member→one`{.Agda}) `two`{.Agda} の成員 `z`{.Agda} で `∅`{.Agda} を含むものは `one`{.Agda} に等しい。目標はパスで、`nullPath`{.Agda} により零化命題なので、`rec♯`{.Agda} が `z`{.Agda} の `two`{.Agda} における添字を読み取る。
<!--/-->

```agda
  member→one : (z : V♯) → z ∈ᵗ two → ∅ ∈ᵗ z → one ≡ z
  member→one z m h = rec♯ (Path♯ one z) (nullPath one z) which m
    where
```

<!--en-->
If the index is `inl _`{.Agda}, then `z`{.Agda} is `∅`{.Agda}, and the hypothesis that `∅`{.Agda} belongs to `z`{.Agda} contradicts `∅∉∅`{.Agda}. If the index is `inr _`{.Agda}, the path of the fibre is the required equality.
<!--zh-->
若索引是 `inl _`{.Agda}，则 `z`{.Agda} 是 `∅`{.Agda}，而 `∅`{.Agda} 属于 `z`{.Agda} 的假设与 `∅∉∅`{.Agda} 矛盾。若索引是 `inr _`{.Agda}，纤维的路径就是所需的等式。
<!--ja-->
添字が `inl _`{.Agda} なら `z`{.Agda} は `∅`{.Agda} であり、`∅`{.Agda} が `z`{.Agda} に属するという仮定は `∅∉∅`{.Agda} に矛盾する。添字が `inr _`{.Agda} なら、ファイバーのパスが求める等式である。
<!--/-->

```agda
    which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → one ≡ z
    which (inl _ , p) = ⊥₀-rec (∅∉∅ (subst (∅ ∈ᵗ_) (sym p) h))
    which (inr _ , p) = p
```

<!--en-->
**Lemma** (`member→∅`{.Agda}) A member `z`{.Agda} of `two`{.Agda} that does not contain `∅`{.Agda} equals `∅`{.Agda}, by the same reading of the index.
<!--zh-->
**引理** (`member→∅`{.Agda}) `two`{.Agda} 的不含 `∅`{.Agda} 的成员 `z`{.Agda} 等于 `∅`{.Agda}，仍由对索引的同样读法得到。
<!--ja-->
**補題** (`member→∅`{.Agda}) `two`{.Agda} の成員 `z`{.Agda} で `∅`{.Agda} を含まないものは `∅`{.Agda} に等しい。添字を同じように読めばよい。
<!--/-->

```agda
  member→∅ : (z : V♯) → z ∈ᵗ two → (∅ ∈ᵗ z → ⊥₀) → ∅ ≡ z
  member→∅ z m nh = rec♯ (Path♯ ∅ z) (nullPath ∅ z) which m
    where
```

<!--en-->
The index `inl _`{.Agda} gives the equality directly. The index `inr _`{.Agda} makes `z`{.Agda} equal `one`{.Agda}, which contains `∅`{.Agda} by `∅∈one`{.Agda}, against the hypothesis.
<!--zh-->
索引 `inl _`{.Agda} 直接给出等式。索引 `inr _`{.Agda} 使 `z`{.Agda} 等于 `one`{.Agda}，而 `one`{.Agda} 由 `∅∈one`{.Agda} 含有 `∅`{.Agda}，与假设矛盾。
<!--ja-->
添字 `inl _`{.Agda} は等式を直接与える。添字 `inr _`{.Agda} は `z`{.Agda} を `one`{.Agda} に等しくするが、`one`{.Agda} は `∅∈one`{.Agda} により `∅`{.Agda} を含み、仮定に反する。
<!--/-->

```agda
    which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → ∅ ≡ z
    which (inl _ , p) = p
    which (inr _ , p) = ⊥₀-rec (nh (subst (∅ ∈ᵗ_) p ∅∈one))
```

<!--en-->
**Construction** (`Φ`{.Agda}) The map from truth values to members sends `Q`{.Agda} to `sub Q`{.Agda} with its membership in `two`{.Agda}.
<!--zh-->
**构造** (`Φ`{.Agda}) 从真值到成员的映射把 `Q`{.Agda} 送到 `sub Q`{.Agda}，连同它属于 `two`{.Agda} 的证明。
<!--ja-->
**構成** (`Φ`{.Agda}) 真理値から成員への写像は、`Q`{.Agda} を `sub Q`{.Agda} とその `two`{.Agda} への帰属の証明に送る。
<!--/-->

```agda
  Φ : Ω♯ ℓ → Mem two
  Φ Q = sub Q , sub∈two Q
```

<!--en-->
**Construction** (`Ψ`{.Agda}) The map from members to truth values sends `z`{.Agda} to the small truth value of the membership of `∅`{.Agda} in `z`{.Agda}.
<!--zh-->
**构造** (`Ψ`{.Agda}) 从成员到真值的映射把 `z`{.Agda} 送到 `∅`{.Agda} 属于 `z`{.Agda} 的小真值。
<!--ja-->
**構成** (`Ψ`{.Agda}) 成員から真理値への写像は、`z`{.Agda} を `∅`{.Agda} が `z`{.Agda} に属するという小さな真理値に送る。
<!--/-->

```agda
  Ψ : Mem two → Ω♯ ℓ
  Ψ (z , _) = has∅ z
```

<!--en-->
**Lemma** (`ΨΦ`{.Agda}) Reading off the truth value of `sub T`{.Agda} returns `T`{.Agda}. By `Ω♯≡`{.Agda} it suffices to give implications in both directions. Suppose that `∅`{.Agda} belongs to `sub T`{.Agda}. If `T`{.Agda} were refuted by `nq`{.Agda}, the membership at the decision `inr nq`{.Agda} would put `∅`{.Agda} in `∅`{.Agda}, which `∅∉∅`{.Agda} forbids. Since `T`{.Agda} is null, `null→stable₀`{.Agda} turns this double negation into a proof of `T`{.Agda}.
<!--zh-->
**引理** (`ΨΦ`{.Agda}) 读出 `sub T`{.Agda} 的真值，得回 `T`{.Agda}。由 `Ω♯≡`{.Agda}，只需给出两个方向的蕴涵。设 `∅`{.Agda} 属于 `sub T`{.Agda}。若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则在判定 `inr nq`{.Agda} 处的成员关系会把 `∅`{.Agda} 放进 `∅`{.Agda}，这被 `∅∉∅`{.Agda} 禁止。因为 `T`{.Agda} 是零化命题，`null→stable₀`{.Agda} 把这个双重否定变成 `T`{.Agda} 的证明。
<!--ja-->
**補題** (`ΨΦ`{.Agda}) `sub T`{.Agda} の真理値を読み取ると `T`{.Agda} に戻る。`Ω♯≡`{.Agda} により、両方向の含意を与えれば十分である。`∅`{.Agda} が `sub T`{.Agda} に属するとする。`T`{.Agda} が `nq`{.Agda} で反駁されるとすれば、判定 `inr nq`{.Agda} での帰属関係が `∅`{.Agda} を `∅`{.Agda} に属させるが、`∅∉∅`{.Agda} がこれを禁じる。`T`{.Agda} は零化命題なので、`null→stable₀`{.Agda} がこの二重否定を `T`{.Agda} の証明に変える。
<!--/-->

```agda
  ΨΦ : (T : Ω♯ ℓ) → Ψ (Φ T) ≡ T
  ΨΦ T = Ω♯≡ (λ h → null→stable₀ (T .fst) (T .snd) λ nq → ∅∉∅ (invEq (∈-small ∅ (sub T) .snd) h (inr nq)))
             (λ q → equivFun (∈-small ∅ (sub T) .snd) (in∅ q))
    where
```

<!--en-->
For the other direction, a proof of `T`{.Agda} gives a membership of `∅`{.Agda} in `sub T`{.Agda}, which is a function on decisions. At `inl _`{.Agda} it is `∅∈one`{.Agda}, and at `inr nq`{.Agda} the refutation `nq`{.Agda} meets the proof `q`{.Agda}. The small membership is then obtained by the equivalence of `∈-small`{.Agda}.
<!--zh-->
对于另一个方向，`T`{.Agda} 的证明给出 `∅`{.Agda} 属于 `sub T`{.Agda} 的成员关系，它是定义在判定上的函数。在 `inl _`{.Agda} 处它是 `∅∈one`{.Agda}，在 `inr nq`{.Agda} 处反驳 `nq`{.Agda} 遇到证明 `q`{.Agda}。小成员关系再由 `∈-small`{.Agda} 的等价得到。
<!--ja-->
もう一方の向きでは、`T`{.Agda} の証明が `∅`{.Agda} の `sub T`{.Agda} への帰属関係を与え、これは判定上の関数である。`inl _`{.Agda} では `∅∈one`{.Agda} であり、`inr nq`{.Agda} では反駁 `nq`{.Agda} が証明 `q`{.Agda} に出会う。小さな帰属関係は `∈-small`{.Agda} の同値から得られる。
<!--/-->

```agda
    in∅ : ⟨ T ⟩♯ → ∅ ∈ᵗ sub T
    in∅ q (inl _)  = ∅∈one
    in∅ q (inr nq) = ⊥₀-rec (nq q)
```

<!--en-->
**Lemma** (`ΦΨ`{.Agda}) Building a member from the truth value of its containment of `∅`{.Agda} returns the member. Members with equal sets are equal, so we must prove `sub Q ≡ z`{.Agda}, a path. It is separated along the irrefutable decision of `Q`{.Agda} by `sep`{.Agda}.
<!--zh-->
**引理** (`ΦΨ`{.Agda}) 由成员是否含有 `∅`{.Agda} 的真值造出成员，得回原来的成员。集合相等的成员相等，所以要证的是路径 `sub Q ≡ z`{.Agda}。它由 `sep`{.Agda} 沿 `Q`{.Agda} 的不可反驳的判定分离。
<!--ja-->
**補題** (`ΦΨ`{.Agda}) 成員が `∅`{.Agda} を含むかの真理値から成員を作ると、もとの成員に戻る。集合が等しい成員は等しいので、示すべきはパス `sub Q ≡ z`{.Agda} である。これを `sep`{.Agda} によって `Q`{.Agda} の反論不能な判定に沿って分離する。
<!--/-->

```agda
  ΦΨ : (w : Mem two) → Φ (Ψ w) ≡ w
  ΦΨ (z , m) = Σ≡Prop (λ z → (z ∈ two) .fst .snd) (sep P d (sub Q) z k)
    where
```

<!--en-->
Here `Q`{.Agda} is the truth value of the membership of `∅`{.Agda} in `z`{.Agda}, and `P`{.Agda}, `d`{.Agda}, `h`{.Agda} are as in `sub`{.Agda}.
<!--zh-->
这里 `Q`{.Agda} 是 `∅`{.Agda} 属于 `z`{.Agda} 的真值，`P`{.Agda}、`d`{.Agda}、`h`{.Agda} 与 `sub`{.Agda} 中相同。
<!--ja-->
ここで `Q`{.Agda} は `∅`{.Agda} が `z`{.Agda} に属するという真理値であり、`P`{.Agda}、`d`{.Agda}、`h`{.Agda} は `sub`{.Agda} と同じである。
<!--/-->

```agda
    Q = has∅ z
    P = decProp (Q .fst)
    d = irrefutableDec (Q .fst)
    h = ⊎-rec (λ _ → one) (λ _ → ∅)
```

<!--en-->
For a proof `q`{.Agda} of `Q`{.Agda}, the gluing law identifies `sub Q`{.Agda} with `one`{.Agda}, and `member→one`{.Agda} identifies `one`{.Agda} with `z`{.Agda}. For a refutation `nq`{.Agda}, the gluing law identifies `sub Q`{.Agda} with `∅`{.Agda}, and `member→∅`{.Agda} identifies `∅`{.Agda} with `z`{.Agda}.
<!--zh-->
对 `Q`{.Agda} 的证明 `q`{.Agda}，粘合律把 `sub Q`{.Agda} 等同于 `one`{.Agda}，`member→one`{.Agda} 再把 `one`{.Agda} 等同于 `z`{.Agda}。对反驳 `nq`{.Agda}，粘合律把 `sub Q`{.Agda} 等同于 `∅`{.Agda}，`member→∅`{.Agda} 再把 `∅`{.Agda} 等同于 `z`{.Agda}。
<!--ja-->
`Q`{.Agda} の証明 `q`{.Agda} に対しては、貼り合わせの法則が `sub Q`{.Agda} を `one`{.Agda} と同一視し、`member→one`{.Agda} が `one`{.Agda} を `z`{.Agda} と同一視する。反駁 `nq`{.Agda} に対しては、貼り合わせの法則が `sub Q`{.Agda} を `∅`{.Agda} と同一視し、`member→∅`{.Agda} が `∅`{.Agda} を `z`{.Agda} と同一視する。
<!--/-->

```agda
    k : ⟨ P ⟩ → sub Q ≡ z
    k (inl q)  = glue-β P d h (inl q) ∙ member→one z m (invEq (∈-small ∅ z .snd) q)
    k (inr nq) = glue-β P d h (inr nq) ∙ member→∅ z m (λ h' → nq (equivFun (∈-small ∅ z .snd) h'))
```

<!--en-->
**Construction** (`Mem-two≃Ω♯`{.Agda}) The maps `Ψ`{.Agda} and `Φ`{.Agda}, with the two homotopies `ΨΦ`{.Agda} and `ΦΨ`{.Agda}, form an isomorphism between the members of `two`{.Agda} and the small truth values, hence an equivalence.
<!--zh-->
**构造** (`Mem-two≃Ω♯`{.Agda}) 映射 `Ψ`{.Agda} 与 `Φ`{.Agda}，连同两个同伦 `ΨΦ`{.Agda} 与 `ΦΨ`{.Agda}，构成 `two`{.Agda} 的成员与小真值之间的同构，因而是一个等价。
<!--ja-->
**構成** (`Mem-two≃Ω♯`{.Agda}) 写像 `Ψ`{.Agda} と `Φ`{.Agda} は、二つのホモトピー `ΨΦ`{.Agda}、`ΦΨ`{.Agda} とともに、`two`{.Agda} の成員と小さな真理値の間の同型をなし、したがって同値である。
<!--/-->

```agda
  Mem-two≃Ω♯ : Mem two ≃ Ω♯ ℓ
  Mem-two≃Ω♯ = isoToEquiv (iso Ψ Φ ΨΦ ΦΨ)
```

</div>
</details>

<!--en-->
**Theorem** (`presentation`{.Agda}) Every set of the hierarchy has an essentially small type of members exactly when Ω♯-resizing holds. One direction is `small`{.Agda} of the presentation chapter; the other reads a small copy of `Ω♯ ℓ`{.Agda} off the members of `{∅, {∅}}`{.Agda}.
<!--zh-->
**定理** (`presentation`{.Agda}) [层级]{.term-ref #hierarchy}中每个集合都有本质上小的成员类型，当且仅当 Ω♯ 降级成立。一个方向是呈现一章的 `small`{.Agda}；另一个方向从 `{∅, {∅}}`{.Agda} 的成员读出 `Ω♯ ℓ`{.Agda} 的小副本。
<!--ja-->
**定理** (`presentation`{.Agda}) 階層のすべての集合が本質的に小さな成員の型をもつのは、Ω♯ リサイズが成り立つときであり、そのときに限る。一方の向きは提示の章の `small`{.Agda} であり、他方は `{∅, {∅}}`{.Agda} の成員から `Ω♯ ℓ`{.Agda} の小さな複製を読み取る。
<!--/-->

```agda
presentation : (Ω♯Resizing ℓ → (v : V♯) → isEssSmall (Mem v))
             × (((v : V♯) → isEssSmall (Mem v)) → Ω♯Resizing ℓ)
presentation = (λ Ω♯r → V.Presentation.small Ω♯r)
             , λ sm → sm TwoElement.two .fst , compEquiv (sm TwoElement.two .snd) TwoElement.Mem-two≃Ω♯
```
