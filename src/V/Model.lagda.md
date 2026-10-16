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
The preceding chapters built the cumulative hierarchy `V♯`{.Agda}, its set constructions and its stable structure `𝒮̄ᵥ`{.Agda}, in which the book reads set theory. Is the hierarchy, read in this way, a model of ZF? The book assumes two principles, the description principle and Ω♯-resizing, so the question has a second part: which axioms hold with no assumption, and which assumption does each of the others consume? This chapter answers both parts with the theorem `V⊨ZF`{.Agda} and a ledger that lists, axiom by axiom, the assumption consumed. We assemble the axioms that need no assumption into a weak model, characterize Ω♯-resizing by the small types of members of sets, and build a lift that gives each remaining axiom only the assumption it consumes. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
前面各章构造了累积层级 `V♯`{.Agda}、其中的集合构造，以及它的稳定结构 `𝒮̄ᵥ`{.Agda}；本书就在这个结构中读集合论。这样读出的层级是 ZF 的模型吗？本书假设两条原理，即描述原理与 Ω♯ 降级，所以这个问题还有第二部分：哪些公理无需任何假设即成立，其余每条公理又消耗哪一条假设？本章以定理 `V⊨ZF`{.Agda} 和一张账目回答这两部分，账目逐条列出每条公理所消耗的假设。我们先证明无需假设的公理，并把它们合成弱模型；再证明 Ω♯ 降级恰好就是「每个集合都有本质上小的元素类型」这一陈述；最后构造提升，它为其余每条公理只取用该公理所消耗的假设。本章以宇宙等级 `ℓ`{.Agda} 为参数。
<!--ja-->
前の諸章は、累積階層 `V♯`{.Agda} とその集合の構成、そして安定な構造 `𝒮̄ᵥ`{.Agda} を作った。本書はこの構造で集合論を読む。このように読んだ階層は ZF のモデルだろうか。本書は記述原理と Ω♯ リサイズという二つの原理を仮定するので、この問いには第二の部分がある。どの公理が仮定なしに成り立ち、残りの各公理はどの仮定を消費するのか。本章は、定理 `V⊨ZF`{.Agda} と、各公理が消費する仮定を公理ごとに並べた帳簿によって、この二つに答える。まず仮定を要しない公理を証明して弱いモデルにまとめ、次に Ω♯ リサイズが「すべての集合が本質的に小さな要素の型をもつ」という主張にほかならないことを示し、最後に、残りの各公理についてそれが消費する仮定だけをとる持ち上げを構成する。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Model {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; Ω♯⁺; ⟨_⟩♯; glueSheaf; glueSheaf-β; ∥_∥♯[_]; ∣_∣♯; ∥∥♯→¬¬
        ; irrefutable♯; rec♯; map♯; absurd♯; Ω♯; Ω♯≡; module Connectives; decProp
        ; irrefutableDec )
open import Base.Resizing using ( StableResizing; Ω♯Resizing; isEssSmall; lowerNull; liftΩ♯ )
open import Base.InternalClassical
  using ( hasSize; isPropHasSize; nullHasSize; sizeBy; ∧-small; ∨̃-small; ⇒-small; ¬¬→∥∥♯₀; ¬¬♯; _∨̄_; null→stableˢ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
open import FOL.Syntax using ( Term; con; var; Formula; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; _∈_; 𝒮̃ᵥ; extensionality; foundationV; elimProp
        ; isSheafV♯; Path♯; nullPath; Mem; locallySmall; ∈-small; ∈-smallNull; presented
        ; separate₀; separate₀→; separate₀← )
open import V.Description using ( Description; describe; Description→StableResizing; 𝒮̄ᵥ; stable∈; ∈→; ∈←; ≈→; ≈← )
import V.Presentation
```

<!--en-->
## The setting

The model reads set theory in the stable structure `𝒮̄ᵥ`{.Agda} of the chapter on the description principle. Its carrier is `V♯`{.Agda}, and its equality and membership are the stable atoms, truth values of `Ω♯ (ℓ-suc ℓ)`{.Agda}. This section opens that structure and takes the axioms of ZF as named types. It then proves the two axioms that come from the hierarchy itself, extensionality and foundation, and the lemma `realize`{.Agda}, on which every existence proof of the chapter rests.
<!--zh-->
## 设定

模型在描述原理一章的稳定结构 `𝒮̄ᵥ`{.Agda} 中读集合论。它的载体是 `V♯`{.Agda}，等词与成员关系是稳定原子，即 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中的真值。本节先打开这个结构，并把 ZF 的公理取为具名类型；再证明直接来自层级本身的两条公理，即外延公理与基础公理，以及引理 `realize`{.Agda}，本章的每个存在性证明都建立在它之上。
<!--ja-->
## 設定

モデルは、記述原理の章の安定な構造 `𝒮̄ᵥ`{.Agda} で集合論を読む。台は `V♯`{.Agda} であり、等号と帰属は安定な原子、すなわち `Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値である。本節はまずこの構造を開き、ZF の公理を名前つきの型としてとる。次に、階層そのものから得られる二つの公理、すなわち外延性公理と基礎の公理を証明し、さらに本章のすべての存在の証明が依拠する補題 `realize`{.Agda} を証明する。
<!--/-->

<!--en-->
Opening `𝒮̄ᵥ`{.Agda} brings the carrier `S`{.Agda} and the stable relations `_≈ˢ_`{.Agda} and `_∈ˢ_`{.Agda} into scope. The membership of the hierarchy chapter remains available as a type, `x ∈ᵗ y`{.Agda}, from the truth-value view of the strong form `𝒮̃ᵥ`{.Agda}. The set constructions of the earlier chapters state their membership laws with this type, and `∈→`{.Agda} and `∈←`{.Agda} convert between it and the stable membership.
<!--zh-->
打开 `𝒮̄ᵥ`{.Agda}，载体 `S`{.Agda} 与稳定关系 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} 进入作用域。累积层级一章的成员关系仍以类型 `x ∈ᵗ y`{.Agda} 的形式可用，它来自强形式 `𝒮̃ᵥ`{.Agda} 的真值视图。前面各章的集合构造都用这个类型陈述其成员关系规律，而 `∈→`{.Agda} 与 `∈←`{.Agda} 在它与稳定成员关系之间相互转换。
<!--ja-->
`𝒮̄ᵥ`{.Agda} を開くと、台 `S`{.Agda} と安定な関係 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} がスコープに入る。累積階層の章の帰属は、強い形 `𝒮̃ᵥ`{.Agda} の真理値の見方から、型 `x ∈ᵗ y`{.Agda} として引き続き使える。前の諸章の集合の構成は帰属の法則をこの型で述べ、`∈→`{.Agda} と `∈←`{.Agda} がこれと安定な帰属の間を行き来する。
<!--/-->

```agda
open ZFStructure (𝒮̄ᵥ {ℓ})
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The connectives of the stable reading are the operations of the truth-value object `stableTruth V♯`{.Agda}, which we use with the prefix `T`{.Agda}. Conjunction `T._∧_`{.Agda}, implication `T._⇒_`{.Agda} and universal quantification `T.∀[_]`{.Agda} are the type formers themselves. Disjunction `T._∨_`{.Agda} and existence `T.∃[_]`{.Agda} are the barred `_∨̄_`{.Agda} and its existential counterpart, the double negations of a sum and of a Σ type.
<!--zh-->
稳定读法的联结词是真值对象 `stableTruth V♯`{.Agda} 的运算，我们带前缀 `T`{.Agda} 使用它们。合取 `T._∧_`{.Agda}、蕴涵 `T._⇒_`{.Agda} 与全称量化 `T.∀[_]`{.Agda} 就是类型构造本身。析取 `T._∨_`{.Agda} 与存在 `T.∃[_]`{.Agda} 是带横线的 `_∨̄_`{.Agda} 及其存在形式，即和类型与 Σ 类型的双重否定。
<!--ja-->
安定な読み方の結合子は真理値対象 `stableTruth V♯`{.Agda} の演算であり、接頭辞 `T`{.Agda} をつけて使う。連言 `T._∧_`{.Agda}、含意 `T._⇒_`{.Agda}、全称量化 `T.∀[_]`{.Agda} は型の構成そのものである。選言 `T._∨_`{.Agda} と存在 `T.∃[_]`{.Agda} は横線つきの `_∨̄_`{.Agda} とその存在の形であり、直和型と Σ 型の二重否定である。
<!--/-->

```agda
private module T = TruthValues (stableTruth V♯)
```

<!--en-->
The axioms come from `FOL.ZFModel`{.Agda}, where each is stated once as a named type. We instantiate that chapter at the structure `𝒮̄ᵥ`{.Agda} and the family `stableTruth`{.Agda}, and call the instance `Model`{.Agda}. A realizer of a class `Q`{.Agda} is a set whose members are exactly the elements at which `Q`{.Agda} holds. The type `SetOf Q`{.Agda} collects the realizers, and `setOf-unique`{.Agda} shows that under extensionality a class has at most one. The record `isZFModel`{.Agda} lists the axioms of ZF. The weak model `isZF₀Model`{.Agda} lists those that this chapter proves with no assumption, the lift `ZFLift`{.Agda} lists the others, and `assemble`{.Agda} joins the two. Each lemma below proves one axiom and states it by name, as in `pairZ : Pairing`{.Agda}.
<!--zh-->
公理来自 `FOL.ZFModel`{.Agda}，那里把每条公理都只陈述一次，写成具名类型。我们在结构 `𝒮̄ᵥ`{.Agda} 与真值族 `stableTruth`{.Agda} 处实例化那一章，并把这个实例称为 `Model`{.Agda}。类 `Q`{.Agda} 的实现者是这样的集合：它的元素恰是使 `Q`{.Agda} 成立的那些元素。类型 `SetOf Q`{.Agda} 收集这些实现者，`setOf-unique`{.Agda} 说明在外延性之下一个类至多有一个实现者。记录类型 `isZFModel`{.Agda} 列出 ZF 的公理。弱模型 `isZF₀Model`{.Agda} 列出本章无需假设即可证明的那些公理，提升 `ZFLift`{.Agda} 列出其余的公理，`assemble`{.Agda} 把两者合成。下面每个引理证明一条公理，并以该公理的名字陈述，例如 `pairZ : Pairing`{.Agda}。
<!--ja-->
公理は `FOL.ZFModel`{.Agda} から来る。そこでは各公理が名前つきの型として一度だけ述べられている。その章を構造 `𝒮̄ᵥ`{.Agda} と真理値の族 `stableTruth`{.Agda} で実体化し、その実体を `Model`{.Agda} と呼ぶ。クラス `Q`{.Agda} の実現者とは、要素がちょうど `Q`{.Agda} が成り立つ元であるような集合である。型 `SetOf Q`{.Agda} は実現者を集め、`setOf-unique`{.Agda} は、外延性のもとでクラスの実現者が高々一つであることを示す。レコード型 `isZFModel`{.Agda} は ZF の公理を並べる。弱いモデル `isZF₀Model`{.Agda} は本章が仮定なしに証明する公理を、持ち上げ `ZFLift`{.Agda} は残りを並べ、`assemble`{.Agda} が両者を組み上げる。以下の各補題は一つの公理を証明し、それをその公理の名前で述べる。たとえば `pairZ : Pairing`{.Agda} である。
<!--/-->

```agda
module Model = FOL.ZFModel (𝒮̄ᵥ {ℓ}) stableTruth
open Model using ( SetOf; setOf-unique; isZFModel; isZF₀Model; ZFLift; assemble; replacement-from-data
                  ; Extensionality; Foundation; EmptySet; Pairing; Union; Separation; SeparationΔ₀
                  ; PowerSet; NumeralZero; Infinity )
```

<!--en-->
From the Cubical library we take fibres of functions, the composition of equivalences, the equivalence of two propositions that imply each other, and the fact that contractibility is a proposition.
<!--zh-->
我们从 Cubical 库中取用函数的纤维、类型等价的复合、互相蕴涵的两个命题之间的等价，以及可缩性是命题这一事实。
<!--ja-->
Cubical ライブラリからは、関数のファイバー、型同値の合成、互いに導き合う二つの命題の間の同値、そして可縮であることが命題であるという事実をとる。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber; compEquiv; propBiimpl→Equiv )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
```

<!--en-->
**Lemma** (`extensionalZ`{.Agda}) Two sets with the same stable members are equal. The hypothesis gives, for every `x`{.Agda}, a path of truth values `x ∈ˢ a ≡ x ∈ˢ b`{.Agda}. The extensionality of the hierarchy chapter (`extensionality`{.Agda}) asks instead for maps between the memberships `z ∈ᵗ a`{.Agda} and `z ∈ᵗ b`{.Agda}. Each map makes a membership stable with `∈←`{.Agda}, transports it along the path, and reads it back with `∈→`{.Agda}.
<!--zh-->
**引理** (`extensionalZ`{.Agda}) 稳定元素相同的两个集合相等。前提对每个 `x`{.Agda} 给出真值之间的路径 `x ∈ˢ a ≡ x ∈ˢ b`{.Agda}。累积层级一章的外延性 (`extensionality`{.Agda}) 则要求成员关系 `z ∈ᵗ a`{.Agda} 与 `z ∈ᵗ b`{.Agda} 之间的映射。每个映射先用 `∈←`{.Agda} 把成员关系变成稳定的，再沿路径传输，最后用 `∈→`{.Agda} 读回。
<!--ja-->
**補題** (`extensionalZ`{.Agda}) 安定な要素が同じ二つの集合は等しい。仮定は、各 `x`{.Agda} について真理値のパス `x ∈ˢ a ≡ x ∈ˢ b`{.Agda} を与える。一方、累積階層の章の外延性 (`extensionality`{.Agda}) は、帰属 `z ∈ᵗ a`{.Agda} と `z ∈ᵗ b`{.Agda} の間の写像を求める。それぞれの写像は、帰属を `∈←`{.Agda} で安定なものにし、パスに沿って輸送し、`∈→`{.Agda} で読み戻す。
<!--/-->

```agda
extensionalZ : Extensionality
extensionalZ {a} {b} h = extensionality a b
  (λ z m → ∈→ (subst ⟨_⟩♯ (h z) (∈← m)))
  (λ z m → ∈→ (subst ⟨_⟩♯ (sym (h z)) (∈← m)))
```

<!--en-->
**Lemma** (`foundationZ`{.Agda}) Foundation asks that every set be accessible for the stable membership, in the sheafified sense `Reading.WellFounded♯`{.Agda}. The hierarchy chapter proved this for its own membership (`foundationV`{.Agda}), and `∈→`{.Agda} reads a stable membership as such a membership. Let `x`{.Agda} be given, and induct on the accessibility proof `foundationV x`{.Agda} (`Hierarchy.ElimProp.elim`{.Agda}); the goal `Reading.Acc♯ x`{.Agda} is a proposition. At an accessibility step, a stable predecessor `y`{.Agda} of `x`{.Agda} is a predecessor after `∈→`{.Agda}, so the induction hypothesis makes `y`{.Agda} accessible. A gluing of accessibility proofs becomes the gluing `Reading.glue`{.Agda}.
<!--zh-->
**引理** (`foundationZ`{.Agda}) 基础公理要求每个集合对稳定成员关系都是可及的，这里的可及性取层化的意义 `Reading.WellFounded♯`{.Agda}。累积层级一章对它自己的成员关系证明了这一点 (`foundationV`{.Agda})，而 `∈→`{.Agda} 把稳定成员关系读作那种成员关系。给定 `x`{.Agda}，对可及性证明 `foundationV x`{.Agda} 归纳 (`Hierarchy.ElimProp.elim`{.Agda})；目标 `Reading.Acc♯ x`{.Agda} 是命题。在可及性的一步中，`x`{.Agda} 的稳定前驱 `y`{.Agda} 经 `∈→`{.Agda} 成为前驱，所以归纳假设说明 `y`{.Agda} 是可及的。可及性证明的粘合则变成粘合 `Reading.glue`{.Agda}。
<!--ja-->
**補題** (`foundationZ`{.Agda}) 基礎の公理は、すべての集合が安定な帰属について層化された意味 `Reading.WellFounded♯`{.Agda} で到達可能であることを求める。累積階層の章は自分の帰属についてこれを証明しており (`foundationV`{.Agda})、`∈→`{.Agda} は安定な帰属をその帰属として読む。`x`{.Agda} が与えられたとし、到達可能性の証明 `foundationV x`{.Agda} についての帰納法 (`Hierarchy.ElimProp.elim`{.Agda}) を使う。目標 `Reading.Acc♯ x`{.Agda} は命題である。到達可能性の一歩では、`x`{.Agda} の安定な先行者 `y`{.Agda} は `∈→`{.Agda} によって先行者となるので、帰納法の仮定により `y`{.Agda} は到達可能である。到達可能性の証明の貼り合わせは、貼り合わせ `Reading.glue`{.Agda} になる。
<!--/-->

```agda
foundationZ : Foundation
foundationZ x = Hierarchy.ElimProp.elim {Z = λ {y} _ → Reading.Acc♯ y} (λ _ → Reading.isPropAcc♯)
  (λ f ih → Reading.acc λ y r → ih y (∈→ r))
  (λ P d h ih → Reading.glue P d ih)
  (foundationV x)
```

<!--en-->
Here `Hierarchy`{.Agda} and `Reading`{.Agda} are the instances of `Sheafified`{.Agda} for the membership of the hierarchy chapter and for the stable membership.
<!--zh-->
这里 `Hierarchy`{.Agda} 与 `Reading`{.Agda} 是 `Sheafified`{.Agda} 的两个实例，分别针对累积层级一章的成员关系与稳定成员关系。
<!--ja-->
ここで `Hierarchy`{.Agda} と `Reading`{.Agda} は `Sheafified`{.Agda} の実例であり、それぞれ累積階層の章の帰属と安定な帰属についてのものである。
<!--/-->

```agda
  where
  module Hierarchy = Sheafified _∈ᵗ_ ℓ
  module Reading = Sheafified (λ y z → ⟨ y ∈ˢ z ⟩♯) ℓ
```

<!--en-->
Most axioms of ZF assert that a class has exactly one realizer, in the form `isContr (SetOf Q)`{.Agda}. How is such a statement proved for the hierarchy? We exhibit a candidate set and compare its members with the class in both directions; extensionality then makes the candidate the only realizer.

**Lemma** (`realize`{.Agda}) Let a class `Q`{.Agda} and a candidate `b`{.Agda} be given, with functions `to`{.Agda} and `from`{.Agda} between each membership `x ∈ᵗ b`{.Agda} and the proofs of `Q x`{.Agda}. Then `b`{.Agda} is the unique realizer of `Q`{.Agda}. The two functions use the membership of the hierarchy chapter, which `∈→`{.Agda} and `∈←`{.Agda} convert, and `Ω♯≡`{.Agda} turns the resulting implications into the path `x ∈ˢ b ≡ Q x`{.Agda}. With `extensionalZ`{.Agda}, `setOf-unique`{.Agda} then makes `SetOf Q`{.Agda} contractible.
<!--zh-->
ZF 的大多数公理断言某个类恰有一个实现者，形式为 `isContr (SetOf Q)`{.Agda}。在层级中怎样证明这样的陈述？我们先给出一个候选集合，从两个方向把它的元素与这个类比较；外延性随后保证候选集合是唯一的实现者。

**引理** (`realize`{.Agda}) 给定类 `Q`{.Agda} 与候选集合 `b`{.Agda}，以及把每个成员关系 `x ∈ᵗ b`{.Agda} 送到 `Q x`{.Agda} 的证明的函数 `to`{.Agda} 和反方向的函数 `from`{.Agda}。那么 `b`{.Agda} 是 `Q`{.Agda} 的唯一实现者。这两个函数使用累积层级一章的成员关系，由 `∈→`{.Agda} 与 `∈←`{.Agda} 转换；`Ω♯≡`{.Agda} 把所得的两个蕴涵变成路径 `x ∈ˢ b ≡ Q x`{.Agda}。再由 `extensionalZ`{.Agda}，`setOf-unique`{.Agda} 说明 `SetOf Q`{.Agda} 是可缩的。
<!--ja-->
ZF の公理の多くは、あるクラスがちょうど一つの実現者をもつことを `isContr (SetOf Q)`{.Agda} の形で主張する。階層ではこのような主張をどう証明するのだろうか。候補の集合を示し、その要素をクラスと両方向に比べる。すると外延性により、候補が唯一の実現者となる。

**補題** (`realize`{.Agda}) クラス `Q`{.Agda} と候補 `b`{.Agda}、そして各帰属 `x ∈ᵗ b`{.Agda} を `Q x`{.Agda} の証明に送る関数 `to`{.Agda} と、逆向きの関数 `from`{.Agda} が与えられたとする。このとき `b`{.Agda} は `Q`{.Agda} の唯一の実現者である。二つの関数は累積階層の章の帰属を使い、それを `∈→`{.Agda} と `∈←`{.Agda} が変換する。`Ω♯≡`{.Agda} は得られた二つの含意をパス `x ∈ˢ b ≡ Q x`{.Agda} に変える。あとは `extensionalZ`{.Agda} とともに `setOf-unique`{.Agda} が `SetOf Q`{.Agda} を可縮にする。
<!--/-->

```agda
realize : (Q : S → Ω♯ (ℓ-suc ℓ)) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalZ Q
  (b , λ x → Ω♯≡ (λ m → to x (∈→ m)) (λ q → ∈← (from x q)))
```

<!--en-->
## The weak model

The weak model holds the axioms that the hierarchy satisfies with no assumption. Extensionality and foundation are proved above. This section builds the empty set, pairs, the numerals and the set `ω`{.Agda}, and proves their axioms; the next section proves separation by `Δ₀`{.Agda} formulas, the last field.

The chapter on set constructions builds these sets too, but in a module that takes Ω♯-resizing, and its successors index the members of a set by a presentation of that set. The weak model must use no assumption, so we build the sets again with explicit index types. A numeral `# n`{.Agda} is indexed by `Fin n`{.Agda}, so no presentation of an earlier numeral is needed.

**Construction** (`∅`{.Agda}) The empty set is indexed by the empty type `⊥*`{.Agda}.
<!--zh-->
## 弱模型

弱模型包含层级无需任何假设即满足的公理。外延公理与基础公理已在上面证明。本节构造空集、配对、数码与集合 `ω`{.Agda}，并证明它们的公理；下一节证明最后一个字段，即按 `Δ₀`{.Agda} 公式的分离。

集合构造一章也构造了这些集合，但它们位于一个以 Ω♯ 降级为参数的模块中，而且那里的后继用集合的呈现来索引其元素。弱模型不能使用任何假设，所以我们以显式的索引类型重新构造这些集合。数码 `# n`{.Agda} 以 `Fin n`{.Agda} 为索引，因此不需要先前数码的呈现。

**构造** (`∅`{.Agda}) 空集以空类型 `⊥*`{.Agda} 为索引。
<!--ja-->
## 弱いモデル

弱いモデルは、階層が仮定なしに満たす公理からなる。外延性公理と基礎の公理は上で証明した。本節では空集合、対、数項、集合 `ω`{.Agda} を構成し、それらの公理を証明する。最後のフィールドである `Δ₀`{.Agda} の論理式による分出は次節で証明する。

集合の構成の章もこれらの集合を構成するが、それは Ω♯ リサイズを引数にとるモジュールの中にあり、そこでは集合の後者の要素が、その集合の提示で添字づけられる。弱いモデルは仮定を使えないので、明示的な添字型によってこれらの集合を構成し直す。数項 `# n`{.Agda} は `Fin n`{.Agda} で添字づけられるので、それより前の数項の提示は必要ない。

**構成** (`∅`{.Agda}) 空集合は空型 `⊥*`{.Agda} で添字づけられる。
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
**Construction** (`fin`{.Agda}) The function `fin n`{.Agda} lists the members of the numeral `# n`{.Agda}, one for each index in `Fin n`{.Agda}. At the successor `suc n`{.Agda}, the index `zero`{.Agda} gives the numeral `# n`{.Agda} itself, written out as a family indexed by `Fin n`{.Agda}, and the index `suc i`{.Agda} gives the member `fin n i`{.Agda} of `# n`{.Agda}. So the members of `# (suc n)`{.Agda} are `# n`{.Agda} and the members of `# n`{.Agda}, as the von Neumann successor requires.
<!--zh-->
**构造** (`fin`{.Agda}) 函数 `fin n`{.Agda} 列出数码 `# n`{.Agda} 的元素，`Fin n`{.Agda} 中每个索引对应一个。在后继 `suc n`{.Agda} 处，索引 `zero`{.Agda} 给出数码 `# n`{.Agda} 本身，它被写成以 `Fin n`{.Agda} 为索引的族；索引 `suc i`{.Agda} 给出 `# n`{.Agda} 的元素 `fin n i`{.Agda}。所以 `# (suc n)`{.Agda} 的元素是 `# n`{.Agda} 以及 `# n`{.Agda} 的元素，这正是冯·诺伊曼后继的要求。
<!--ja-->
**構成** (`fin`{.Agda}) 関数 `fin n`{.Agda} は、数項 `# n`{.Agda} の要素を `Fin n`{.Agda} の添字ごとに一つずつ並べる。後者 `suc n`{.Agda} では、添字 `zero`{.Agda} は数項 `# n`{.Agda} 自身を `Fin n`{.Agda} で添字づけられた族として書き下したものを与え、添字 `suc i`{.Agda} は `# n`{.Agda} の要素 `fin n i`{.Agda} を与える。したがって `# (suc n)`{.Agda} の要素は `# n`{.Agda} と `# n`{.Agda} の要素であり、フォン・ノイマンの後者が求めるとおりである。
<!--/-->

```agda
  fin : (n : ℕ) → Fin n → V♯
  fin (suc n) zero    = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
  fin (suc n) (suc i) = fin n i
```

<!--en-->
**Construction** (`#_`{.Agda}) The numeral `# n`{.Agda} lists its members by `fin n`{.Agda}, over the lift of `Fin n`{.Agda} to level `ℓ`{.Agda}.
<!--zh-->
**构造** (`#_`{.Agda}) 数码 `# n`{.Agda} 以 `Fin n`{.Agda} 提升到等级 `ℓ`{.Agda} 所得的类型为索引，用 `fin n`{.Agda} 列出它的元素。
<!--ja-->
**構成** (`#_`{.Agda}) 数項 `# n`{.Agda} は、`Fin n`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた型の上で、`fin n`{.Agda} によって要素を並べる。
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
**Lemma** (`emptyZ`{.Agda}) The empty set realizes the false class `T.⊥`{.Agda}. A member of `∅`{.Agda} is a sheaf existential over a fibre whose index lies in the empty type, so `absurd♯`{.Agda} refutes it, with `⊥*-rec`{.Agda} refuting the index. Conversely, `T.⊥`{.Agda} has no proof, and the absurd pattern closes that direction.
<!--zh-->
**引理** (`emptyZ`{.Agda}) 空集实现假类 `T.⊥`{.Agda}。`∅`{.Agda} 的元素是纤维上的层化存在量化，而纤维的索引位于空类型中，所以 `absurd♯`{.Agda} 反驳它，其中 `⊥*-rec`{.Agda} 反驳这个索引。反过来，`T.⊥`{.Agda} 没有证明，荒谬模式处理这个方向。
<!--ja-->
**補題** (`emptyZ`{.Agda}) 空集合は偽のクラス `T.⊥`{.Agda} を実現する。`∅`{.Agda} の要素は、添字が空型にあるファイバー上の層化存在量化なので、`absurd♯`{.Agda} がそれを反駁し、`⊥*-rec`{.Agda} が添字を反駁する。逆に、`T.⊥`{.Agda} には証明がなく、不合理パターンがこの向きを処理する。
<!--/-->

```agda
emptyZ : EmptySet
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()
```

<!--en-->
**Lemma** (`pairZ`{.Agda}) The pair `⁅ a , b ⁆`{.Agda} realizes the class `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}, whose disjunction is the double negation of a sum. Let a member `x`{.Agda} of the pair be given. Its membership is a sheaf existential over a fibre. The function `map♯ which`{.Agda} sorts the index of a point of the fibre into an alternative, and `∥∥♯→¬¬`{.Agda} passes to the double negation. Conversely, membership is stable (`stable∈`{.Agda}), so it suffices to refute a refutation `k`{.Agda} of the membership. Under the double negation we may assume an alternative, and `back`{.Agda} turns it into a point of the fibre, against `k`{.Agda}.
<!--zh-->
**引理** (`pairZ`{.Agda}) 配对 `⁅ a , b ⁆`{.Agda} 实现类 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}，其中的析取是和类型的双重否定。给定配对的元素 `x`{.Agda}。它的成员关系是纤维上的层化存在量化；`map♯ which`{.Agda} 按纤维中一点的索引把它分到某个选项，`∥∥♯→¬¬`{.Agda} 再从层化存在量化过渡到双重否定。反过来，成员关系是稳定的 (`stable∈`{.Agda})，所以只需反驳成员关系的一个反驳 `k`{.Agda}。在双重否定之下可以假设某个选项成立，`back`{.Agda} 把它变成纤维中的一点，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`pairZ`{.Agda}) 対 `⁅ a , b ⁆`{.Agda} はクラス `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda} を実現する。この選言は直和型の二重否定である。対の要素 `x`{.Agda} が与えられたとする。その帰属はファイバー上の層化存在量化である。`map♯ which`{.Agda} がファイバーの点の添字によってどちらかの選択肢に振り分け、`∥∥♯→¬¬`{.Agda} が層化存在量化から二重否定へ移る。逆に、帰属は安定である (`stable∈`{.Agda}) ので、帰属の反駁 `k`{.Agda} を反駁すればよい。二重否定のもとでは選択肢の一方を仮定してよく、`back`{.Agda} がそれをファイバーの点に変えて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
pairZ : Pairing
pairZ a b = realize _ ⁅ a , b ⁆
  (λ x m → ∥∥♯→¬¬ (map♯ which m))
  (λ x nn → stable∈ x ⁅ a , b ⁆ λ k → nn (λ s → k ∣ back s ∣♯))
```

<!--en-->
The function `which`{.Agda} sorts a point of the fibre by its index into one of the two stable equalities.
<!--zh-->
函数 `which`{.Agda} 按索引把纤维中的一点分到两个稳定相等之一。
<!--ja-->
関数 `which`{.Agda} は、ファイバーの点をその添字によって二つの安定な相等の一方へ振り分ける。
<!--/-->

```agda
  where
  which : {x : S} → fiber (⊎-rec (λ _ → a) (λ _ → b)) x → ⟨ x ≈ˢ a ⟩♯ ⊎ ⟨ x ≈ˢ b ⟩♯
```

<!--en-->
The index `inl _`{.Agda} gives the left alternative and the index `inr _`{.Agda} the right one, each with the path of the fibre reversed and read as a stable equality by `≈←`{.Agda}.
<!--zh-->
索引 `inl _`{.Agda} 给出左边的选项，索引 `inr _`{.Agda} 给出右边的选项；两者都把纤维的路径反向，再由 `≈←`{.Agda} 读作稳定的相等。
<!--ja-->
添字 `inl _`{.Agda} は左の選択肢を、添字 `inr _`{.Agda} は右の選択肢を与える。どちらもファイバーのパスを逆にし、`≈←`{.Agda} で安定な相等として読む。
<!--/-->

```agda
  which (inl _ , p) = inl (≈← (sym p))
  which (inr _ , p) = inr (≈← (sym p))
```

<!--en-->
The function `back`{.Agda} goes the other way: the left alternative uses the index `inl tt*`{.Agda} and the right alternative the index `inr tt*`{.Agda}, with the path read off the stable equality by `≈→`{.Agda}.
<!--zh-->
函数 `back`{.Agda} 走反方向：左边的选项用索引 `inl tt*`{.Agda}，右边的选项用索引 `inr tt*`{.Agda}，路径则由 `≈→`{.Agda} 从稳定的相等读出。
<!--ja-->
関数 `back`{.Agda} は逆向きに進む。左の選択肢は添字 `inl tt*`{.Agda} を、右の選択肢は添字 `inr tt*`{.Agda} を使い、パスは `≈→`{.Agda} で安定な相等から読み取る。
<!--/-->

```agda
  back : {x : S} → ⟨ x ≈ˢ a ⟩♯ ⊎ ⟨ x ≈ˢ b ⟩♯ → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym (≈→ p)
  back (inr p) = inr tt* , sym (≈→ p)
```

<!--en-->
**Lemma** (`numeral-zero`{.Agda}) Nothing belongs to the numeral `# 0`{.Agda}. Read through `∈→`{.Agda}, a membership is a sheaf existential of an index in the lift of `Fin 0`{.Agda}, which is empty, so `absurd♯`{.Agda} refutes it with the absurd pattern `lift ()`{.Agda}.
<!--zh-->
**引理** (`numeral-zero`{.Agda}) 没有任何元素属于数码 `# 0`{.Agda}。经 `∈→`{.Agda} 读出后，成员关系是 `Fin 0`{.Agda} 的提升中索引的层化存在量化，而这个提升是空的，所以 `absurd♯`{.Agda} 配合荒谬模式 `lift ()`{.Agda} 反驳它。
<!--ja-->
**補題** (`numeral-zero`{.Agda}) 数項 `# 0`{.Agda} に属するものはない。`∈→`{.Agda} で読むと、帰属は `Fin 0`{.Agda} の持ち上げの中の添字の層化存在量化であり、その持ち上げは空であるから、`absurd♯`{.Agda} が不合理パターン `lift ()`{.Agda} とともにそれを反駁する。
<!--/-->

```agda
numeral-zero : NumeralZero #_
numeral-zero z m = absurd♯ (λ { (lift () , _) }) (∈→ m)
```

<!--en-->
**Lemma** (`numeral-suc→`{.Agda}) A stable member of `# (suc n)`{.Agda} belongs to `# n`{.Agda} or equals `# n`{.Agda}, in the disjunction `_∨̄_`{.Agda} of the stable reading. Read through `∈→`{.Agda}, the membership is a sheaf existential over a fibre; `which`{.Agda} sorts the index of its point, and `∥∥♯→¬¬`{.Agda} passes to the double negation.
<!--zh-->
**引理** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} 的稳定元素属于 `# n`{.Agda} 或等于 `# n`{.Agda}，这里的「或」是稳定读法的析取 `_∨̄_`{.Agda}。经 `∈→`{.Agda} 读出后，成员关系是纤维上的层化存在量化；`which`{.Agda} 按其中一点的索引分情形，`∥∥♯→¬¬`{.Agda} 再过渡到双重否定。
<!--ja-->
**補題** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} の安定な要素は、安定な読み方の選言 `_∨̄_`{.Agda} の意味で、`# n`{.Agda} に属するか `# n`{.Agda} に等しい。`∈→`{.Agda} で読むと帰属はファイバー上の層化存在量化であり、`which`{.Agda} がその点の添字で場合分けし、`∥∥♯→¬¬`{.Agda} が二重否定へ移る。
<!--/-->

```agda
numeral-suc→ : (n : ℕ) (z : S) → ⟨ z ∈ˢ # (suc n) ⟩♯ → ⟨ z ∈ˢ # n ∨̄ z ≈ˢ # n ⟩♯
numeral-suc→ n z m = ∥∥♯→¬¬ (map♯ which (∈→ m))
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → ⟨ z ∈ˢ # n ⟩♯ ⊎ ⟨ z ≈ˢ # n ⟩♯
```

<!--en-->
The index `lift zero`{.Agda} is the numeral `# n`{.Agda} itself, which gives the stable equality after the path is reversed. An index `lift (suc i)`{.Agda} is the index `lift i`{.Agda} of a member of `# n`{.Agda}, with the same path, and `∈←`{.Agda} makes that membership stable.
<!--zh-->
索引 `lift zero`{.Agda} 就是数码 `# n`{.Agda} 本身，把路径反向后给出稳定的相等。索引 `lift (suc i)`{.Agda} 是 `# n`{.Agda} 的某个元素的索引 `lift i`{.Agda}，路径不变，`∈←`{.Agda} 把这个成员关系变成稳定的。
<!--ja-->
添字 `lift zero`{.Agda} は数項 `# n`{.Agda} そのものであり、パスを逆にすると安定な相等を与える。添字 `lift (suc i)`{.Agda} は `# n`{.Agda} の要素の添字 `lift i`{.Agda} であってパスは同じであり、`∈←`{.Agda} がその帰属を安定なものにする。
<!--/-->

```agda
  which (lift zero    , p) = inr (≈← (sym p))
  which (lift (suc i) , p) = inl (∈← ∣ lift i , p ∣♯)
```

<!--en-->
**Lemma** (`numeral-suc←`{.Agda}) Conversely, each alternative gives a stable member of `# (suc n)`{.Agda}. Membership is stable, so the double negation of the alternatives suffices: under a refutation `k`{.Agda} of the membership we may assume an alternative, and `back`{.Agda} turns it into a membership, against `k`{.Agda}.
<!--zh-->
**引理** (`numeral-suc←`{.Agda}) 反过来，每个选项都给出 `# (suc n)`{.Agda} 的稳定元素。成员关系是稳定的，所以选项的双重否定就足够了：在成员关系的反驳 `k`{.Agda} 之下可以假设某个选项成立，`back`{.Agda} 把它变成成员关系，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`numeral-suc←`{.Agda}) 逆に、各選択肢は `# (suc n)`{.Agda} の安定な要素を与える。帰属は安定なので、選択肢の二重否定で足りる。帰属の反駁 `k`{.Agda} のもとで選択肢の一方を仮定してよく、`back`{.Agda} がそれを帰属に変えて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
numeral-suc← : (n : ℕ) (z : S) → ⟨ z ∈ˢ # n ∨̄ z ≈ˢ # n ⟩♯ → ⟨ z ∈ˢ # (suc n) ⟩♯
numeral-suc← n z nn = ∈← (stable∈ z (# (suc n)) λ k → nn (λ s → k (back s)))
  where
  back : ⟨ z ∈ˢ # n ⟩♯ ⊎ ⟨ z ≈ˢ # n ⟩♯ → z ∈ᵗ # (suc n)
```

<!--en-->
A member of `# n`{.Agda} has its index shifted by one, which `map♯`{.Agda} applies under the sheaf existential. An equality with `# n`{.Agda} uses the index `lift zero`{.Agda}.
<!--zh-->
`# n`{.Agda} 的元素把索引加一，`map♯`{.Agda} 在层化存在量化之下施行这一步。与 `# n`{.Agda} 相等的情形用索引 `lift zero`{.Agda}。
<!--ja-->
`# n`{.Agda} の要素は添字を一つずらし、`map♯`{.Agda} がそれを層化存在量化のもとで施す。`# n`{.Agda} との等しさには添字 `lift zero`{.Agda} を使う。
<!--/-->

```agda
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) (∈→ m)
  back (inr p) = ∣ lift zero , sym (≈→ p) ∣♯
```

<!--en-->
**Lemma** (`infinityZ`{.Agda}) The set `ω`{.Agda} realizes the class of elements equal to some numeral. The existence in this class ranges over the lift of `ℕ`{.Agda} to level `ℓ-suc ℓ`{.Agda}, while the indices of `ω`{.Agda} lie in its lift to level `ℓ`{.Agda}. Both directions therefore move an index between the two lifts and reverse the path. From membership to the class, `∥∥♯→¬¬`{.Agda} passes from the sheaf existential to the double negation; back again, the stability of membership lets us refute a refutation `k`{.Agda}, as for pairs.
<!--zh-->
**引理** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} 实现「等于某个数码」的元素所成的类。这个类中的存在量化取遍 `ℕ`{.Agda} 提升到等级 `ℓ-suc ℓ`{.Agda} 所得的类型，而 `ω`{.Agda} 的索引位于它提升到等级 `ℓ`{.Agda} 所得的类型。因此两个方向都在两个提升之间搬动索引，并把路径反向。从成员关系到类，`∥∥♯→¬¬`{.Agda} 从层化存在量化过渡到双重否定；回来的方向与配对一样，借成员关系的稳定性去反驳一个反驳 `k`{.Agda}。
<!--ja-->
**補題** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} は、ある数項に等しい元のクラスを実現する。このクラスの存在は `ℕ`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} へ持ち上げた型を動き、`ω`{.Agda} の添字は `ℕ`{.Agda} をレベル `ℓ`{.Agda} へ持ち上げた型にある。したがってどちらの向きも、二つの持ち上げの間で添字を移し、パスを逆にする。帰属からクラスへは、`∥∥♯→¬¬`{.Agda} が層化存在量化から二重否定へ移る。戻る向きでは、対の場合と同じく、帰属の安定性によって反駁 `k`{.Agda} を反駁する。
<!--/-->

```agda
infinityZ : Infinity #_
infinityZ = realize _ ω
  (λ x m → ∥∥♯→¬¬ (map♯ (λ u → lift (lower (u .fst)) , ≈← (sym (u .snd))) m))
  (λ x nn → stable∈ x ω λ k → nn (λ u →
     k ∣ lift (lower (u .fst)) , sym (≈→ (u .snd)) ∣♯))
```

<!--en-->
## Separation

Separation is the one axiom of the weak model that takes a formula. The hierarchy chapter already separates a set by any condition valued in the small truth values (`separate₀`{.Agda}). We first read that construction as a theorem of the model. We then give the truth value of every `Δ₀`{.Agda} formula a small copy, so that separation by such a formula becomes separation by a small condition.

**Theorem** (`separationZ₀`{.Agda}) Separation by a condition `Q`{.Agda} valued in the small truth values `Ω♯ ℓ`{.Agda} holds with no assumption. The condition is read in `Ω♯ (ℓ-suc ℓ)`{.Agda} through the lift `liftΩ♯`{.Agda} of the chapter on resizing. The separated set is `separate₀ Q a`{.Agda}, and a proof of the condition is wrapped in `lift`{.Agda} and unwrapped by `lower`{.Agda}.
<!--zh-->
## 分离

分离是弱模型中唯一以公式为参数的公理。累积层级一章已经能按任何取值于小真值的条件分离集合 (`separate₀`{.Agda})。我们先把这个构造读作模型的一条定理，再为每个 `Δ₀`{.Agda} 公式的真值给出小副本，使按这种公式的分离成为按小条件的分离。

**定理** (`separationZ₀`{.Agda}) 按取值于小真值 `Ω♯ ℓ`{.Agda} 的条件 `Q`{.Agda} 分离，无需任何假设即成立。这个条件经降级一章的提升 `liftΩ♯`{.Agda} 在 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中读出。分离所得的集合是 `separate₀ Q a`{.Agda}，条件的证明用 `lift`{.Agda} 包装，再用 `lower`{.Agda} 取出。
<!--ja-->
## 分出

分出は、弱いモデルの公理のうち論理式をとる唯一のものである。累積階層の章は、小さな真理値に値をとる任意の条件で集合をすでに分離している (`separate₀`{.Agda})。まずこの構成をモデルの定理として読む。次に、すべての `Δ₀`{.Agda} の論理式の真理値に小さな複製を与え、そのような論理式による分出を小さな条件による分出にする。

**定理** (`separationZ₀`{.Agda}) 小さな真理値 `Ω♯ ℓ`{.Agda} に値をとる条件 `Q`{.Agda} による分出は、仮定なしに成り立つ。条件は、リサイズの章の持ち上げ `liftΩ♯`{.Agda} を通して `Ω♯ (ℓ-suc ℓ)`{.Agda} で読む。分出された集合は `separate₀ Q a`{.Agda} であり、条件の証明は `lift`{.Agda} で包み、`lower`{.Agda} で取り出す。
<!--/-->

```agda
separationZ₀ : (a : S) (Q : S → Ω♯ ℓ) → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ liftΩ♯ (Q x)))
separationZ₀ a Q = realize _ (separate₀ Q a)
  (λ x m → ∈← (separate₀→ Q x a m .fst) , lift (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (∈→ (h .fst)) (lower (h .snd)))
```

<!--en-->
The theorem is not a field of the weak model. The axioms of `FOL.ZFModel`{.Agda} are stated for every family of truth values, while a condition valued in `Ω♯ ℓ`{.Agda} belongs to this one. The field is separation by `Δ₀`{.Agda} formulas, which reduces to the small case once the truth value of such a formula has a small copy. We obtain the copies in the strong form first. There the structure `𝒮̃ᵥ`{.Agda} of the hierarchy chapter reads formulas in the null propositions `Ω♯⁺ ℓ`{.Agda} through `sheafTruth`{.Agda}. Membership and equality have small copies, and a bounded quantifier ranges over a set presented by a small index type (`Δ₀-small`{.Agda}). A null proposition with a small copy is stable, so on `Δ₀`{.Agda} formulas the strong form and the stable reading imply each other (`agreeΔ₀`{.Agda}), and the copies pass to the stable reading.

Both lemmas are proved in the private module `SheafReading`{.Agda}. It fixes a type `K`{.Agda} of constants and an interpretation `ι`{.Agda} of them in `V♯`{.Agda}, and it opens the semantics of both forms at `ι`{.Agda}. This chapter applies it at the identity interpretation, where every set is its own constant.
<!--zh-->
这条定理不是弱模型的字段。`FOL.ZFModel`{.Agda} 的公理对任意真值族陈述，而取值于 `Ω♯ ℓ`{.Agda} 的条件只属于这一个真值族。弱模型的字段是按 `Δ₀`{.Agda} 公式的分离；只要这种公式的真值有小副本，它就化归为小条件的情形。我们先在强形式中得到这些副本。在那里，累积层级一章的结构 `𝒮̃ᵥ`{.Agda} 经 `sheafTruth`{.Agda} 在零化命题 `Ω♯⁺ ℓ`{.Agda} 中读公式；成员关系与相等都有小副本，而有界量词的范围是以小索引类型呈现的集合 (`Δ₀-small`{.Agda})。有小副本的零化命题是稳定的，所以在 `Δ₀`{.Agda} 公式上强形式与稳定读法互相蕴涵 (`agreeΔ₀`{.Agda})，副本便传到稳定读法。

这两个引理都在私有模块 `SheafReading`{.Agda} 中证明。它固定常元的类型 `K`{.Agda} 以及常元在 `V♯`{.Agda} 中的解释 `ι`{.Agda}，并在 `ι`{.Agda} 下打开两种形式的语义。本章在恒等解释下使用它，此时每个集合就是它自己的常元。
<!--ja-->
この定理は弱いモデルのフィールドではない。`FOL.ZFModel`{.Agda} の公理は任意の真理値の族について述べられるが、`Ω♯ ℓ`{.Agda} に値をとる条件はこの族に固有のものだからである。弱いモデルのフィールドは `Δ₀`{.Agda} の論理式による分出であり、そのような論理式の真理値が小さな複製をもてば、小さな条件の場合に帰着する。複製はまず強い形で得る。そこでは累積階層の章の構造 `𝒮̃ᵥ`{.Agda} が `sheafTruth`{.Agda} を通して零化命題 `Ω♯⁺ ℓ`{.Agda} で論理式を読む。帰属と相等は小さな複製をもち、有界な量化子は小さな添字型で提示された集合を動く (`Δ₀-small`{.Agda})。小さな複製をもつ零化命題は安定なので、`Δ₀`{.Agda} の論理式では強い形と安定な読み方は互いに導き合い (`agreeΔ₀`{.Agda})、複製は安定な読み方へ移る。

二つの補題は private モジュール `SheafReading`{.Agda} の中で証明する。このモジュールは定数の型 `K`{.Agda} と、その `V♯`{.Agda} での解釈 `ι`{.Agda} を固定し、`ι`{.Agda} のもとで二つの形の意味論を開く。本章はこれを恒等解釈で使う。そこではどの集合もそれ自身の定数である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module SheafReading {ℓk} {K : Type ℓk} (ι : K → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Formulas are interpreted at the structure `𝒮̃ᵥ`{.Agda} with the truth values `sheafTruth V♯`{.Agda}, at the interpretation `ι`{.Agda} of constants. We write `γ ⊨̃ φ`{.Agda}, read *`γ`{.Agda} satisfies `φ`{.Agda} in the strong form*, and `⟦ t ⟧̃ γ`{.Agda} for the value of a term; the tilde marks the strong form, as in `𝒮̃ᵥ`{.Agda}. The connectives of the null propositions come from `Connectives`{.Agda}, where disjunction and existence are sheaf existentials.
<!--zh-->
公式在结构 `𝒮̃ᵥ`{.Agda} 处以真值 `sheafTruth V♯`{.Agda} 解释，常元取解释 `ι`{.Agda}。我们把满足写作 `γ ⊨̃ φ`{.Agda}，读作「`γ`{.Agda} 在强形式中满足 `φ`{.Agda}」，并把词项的值写作 `⟦ t ⟧̃ γ`{.Agda}；与 `𝒮̃ᵥ`{.Agda} 一样，波浪号标出强形式。零化命题的联结词来自 `Connectives`{.Agda}，其中析取与存在都是层化存在量化。
<!--ja-->
論理式は構造 `𝒮̃ᵥ`{.Agda} で真理値 `sheafTruth V♯`{.Agda} により解釈され、定数は解釈 `ι`{.Agda} をとる。充足を `γ ⊨̃ φ`{.Agda} と書いて「`γ`{.Agda} は強い形で `φ`{.Agda} を充足する」と読み、項の値を `⟦ t ⟧̃ γ`{.Agda} と書く。`𝒮̃ᵥ`{.Agda} と同じく、波線は強い形を表す。零化命題の結合子は `Connectives`{.Agda} から来て、そこでは選言と存在は層化存在量化である。
<!--/-->

```agda
  open FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯) using ( module At )
  open At K ι using () renaming ( _⊨_ to _⊨̃_ ; ⟦_⟧ to ⟦_⟧̃ )
  open Connectives {ℓ}
```

<!--en-->
We write `Small A`{.Agda} for the proposition that a null proposition `A`{.Agda} at level `ℓ-suc ℓ`{.Agda} has a small copy. It is a proposition by `isPropHasSize`{.Agda}.
<!--zh-->
我们把「等级 `ℓ-suc ℓ`{.Agda} 的零化命题 `A`{.Agda} 有小副本」这一命题记作 `Small A`{.Agda}。由 `isPropHasSize`{.Agda}，它是命题。
<!--ja-->
レベル `ℓ-suc ℓ`{.Agda} の零化命題 `A`{.Agda} が小さな複製をもつという命題を `Small A`{.Agda} と書く。`isPropHasSize`{.Agda} により、これは命題である。
<!--/-->

```agda
  Small : (A : hProp (ℓ-suc ℓ)) → hProp (ℓ-suc ℓ)
  Small A = hasSize ℓ A , isPropHasSize ℓ A
```

<!--en-->
The module `Bounded`{.Agda} fixes a set `v`{.Agda} together with a presentation of it: a small index type `X`{.Agda}, a family `ix`{.Agda} and a path `pv`{.Agda} from `sett X ix`{.Agda} to `v`{.Agda}. Quantifying over the members of `v`{.Agda} then amounts to quantifying over `X`{.Agda}. The module also fixes, for each set `x`{.Agda}, a null proposition `B x`{.Agda} with a small copy `Q x`{.Agda}. It shows that the bounded universal and existential quantifications of `B`{.Agda} over `v`{.Agda} have small copies.
<!--zh-->
模块 `Bounded`{.Agda} 固定集合 `v`{.Agda} 及其一个呈现：小索引类型 `X`{.Agda}、族 `ix`{.Agda}，以及从 `sett X ix`{.Agda} 到 `v`{.Agda} 的路径 `pv`{.Agda}。此时对 `v`{.Agda} 的元素量化就等于对 `X`{.Agda} 量化。该模块还对每个集合 `x`{.Agda} 固定零化命题 `B x`{.Agda} 及其小副本 `Q x`{.Agda}，并证明 `B`{.Agda} 在 `v`{.Agda} 上的有界全称量化与有界存在量化都有小副本。
<!--ja-->
モジュール `Bounded`{.Agda} は、集合 `v`{.Agda} とその提示、すなわち小さな添字型 `X`{.Agda}、族 `ix`{.Agda}、`sett X ix`{.Agda} から `v`{.Agda} へのパス `pv`{.Agda} を固定する。このとき `v`{.Agda} の要素についての量化は `X`{.Agda} についての量化と同じことになる。モジュールはさらに、各集合 `x`{.Agda} について零化命題 `B x`{.Agda} とその小さな複製 `Q x`{.Agda} を固定し、`v`{.Agda} 上の `B`{.Agda} の有界全称量化と有界存在量化が小さな複製をもつことを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Bounded (v : V♯) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v) (B : S → Ω♯⁺ ℓ) (Q : (x : S) → hasSize ℓ (B x .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`mem`{.Agda}) Each index `x`{.Agda} gives a member of `v`{.Agda}: `ix x`{.Agda} belongs to `sett X ix`{.Agda} at the index `x`{.Agda}, and `pv`{.Agda} transports this membership to `v`{.Agda}.
<!--zh-->
**引理** (`mem`{.Agda}) 每个索引 `x`{.Agda} 给出 `v`{.Agda} 的一个元素：`ix x`{.Agda} 在索引 `x`{.Agda} 处属于 `sett X ix`{.Agda}，`pv`{.Agda} 再把这个成员关系传输到 `v`{.Agda}。
<!--ja-->
**補題** (`mem`{.Agda}) 各添字 `x`{.Agda} は `v`{.Agda} の要素を与える。`ix x`{.Agda} は添字 `x`{.Agda} で `sett X ix`{.Agda} に属し、`pv`{.Agda} がこの帰属を `v`{.Agda} へ輸送する。
<!--/-->

```agda
    mem : (x : X) → ix x ∈ᵗ v
    mem x = subst (ix x ∈ᵗ_) pv ∣ x , refl ∣♯
```

<!--en-->
**Lemma** (`out`{.Agda}) Conversely, every member `z`{.Agda} of `v`{.Agda} is the image of an index, in the sense of the sheaf existential. Transporting the membership along the reversed path `pv`{.Agda} gives a membership in `sett X ix`{.Agda}, which is that sheaf existential.
<!--zh-->
**引理** (`out`{.Agda}) 反过来，在层化存在量化的意义下，`v`{.Agda} 的每个元素 `z`{.Agda} 都是某个索引的像。沿反向的路径 `pv`{.Agda} 传输成员关系，就得到属于 `sett X ix`{.Agda} 的成员关系，它正是那个层化存在量化。
<!--ja-->
**補題** (`out`{.Agda}) 逆に、`v`{.Agda} の各要素 `z`{.Agda} は、層化存在量化の意味である添字の像である。帰属を逆にしたパス `pv`{.Agda} に沿って輸送すると `sett X ix`{.Agda} への帰属が得られ、それがその層化存在量化である。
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
    all-small : hasSize ℓ ((∀[ z ∶ S ] (z ∈ v) ⇒ B z) .fst)
```

<!--en-->
**Proof** The small copy is the dependent function type `(x : X) → ⟨ Q (ix x) .fst ⟩`{.Agda} over the index type, and `sizeBy`{.Agda} asks for maps in both directions. From the bounded statement, instantiate at the member `ix x`{.Agda} given by `mem`{.Agda}, and convert with the equivalence of `Q (ix x)`{.Agda}. Conversely, let the quantification over the indices and a member `z`{.Agda} of `v`{.Agda} be given. The goal `B z`{.Agda} is null, so `rec♯`{.Agda} lets us use an index of `z`{.Agda} supplied by `out`{.Agda}; the copy at that index converts back to `B`{.Agda} and is transported to `z`{.Agda}.
<!--zh-->
**证明** 小副本是索引类型上的依值函数类型 `(x : X) → ⟨ Q (ix x) .fst ⟩`{.Agda}，`sizeBy`{.Agda} 要求两个方向的映射。从有界陈述出发，在 `mem`{.Agda} 给出的元素 `ix x`{.Agda} 处实例化，再用 `Q (ix x)`{.Agda} 的等价转换。反过来，给定对索引的量化和 `v`{.Agda} 的元素 `z`{.Agda}。目标 `B z`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 允许我们使用 `out`{.Agda} 提供的 `z`{.Agda} 的索引；该索引处的副本转换回 `B`{.Agda}，再传输到 `z`{.Agda}。
<!--ja-->
**証明** 小さな複製は、添字型の上の依存関数型 `(x : X) → ⟨ Q (ix x) .fst ⟩`{.Agda} であり、`sizeBy`{.Agda} は両方向の写像を求める。有界な主張からは、`mem`{.Agda} が与える要素 `ix x`{.Agda} で具体化し、`Q (ix x)`{.Agda} の同値で変換する。逆に、添字についての量化と `v`{.Agda} の要素 `z`{.Agda} が与えられたとする。目標 `B z`{.Agda} は零化命題なので、`rec♯`{.Agda} により `out`{.Agda} が与える `z`{.Agda} の添字を使ってよい。その添字での複製を `B`{.Agda} に戻し、`z`{.Agda} へ輸送する。
<!--/-->

```agda
    all-small = sizeBy (∀[ z ∶ S ] (z ∈ v) ⇒ B z)
      (((x : X) → ⟨ Q (ix x) .fst ⟩) , isPropΠ λ x → ⟨ Q (ix x) .fst ⟩isProp)
      (λ H x → equivFun (Q (ix x) .snd) (H (ix x) (mem x)))
      (λ K z m → rec♯ (B z .fst) (B z .snd)
          (λ u → subst (λ z → ⟨ B z ⟩♯) (u .snd) (invEq (Q (ix (u .fst)) .snd) (K (u .fst)))) (out z m))
```

<!--en-->
**Lemma** (`some-small`{.Agda}) The bounded existential quantification of `B`{.Agda} over `v`{.Agda} has a small copy.
<!--zh-->
**引理** (`some-small`{.Agda}) `B`{.Agda} 在 `v`{.Agda} 上的有界存在量化有小副本。
<!--ja-->
**補題** (`some-small`{.Agda}) `v`{.Agda} 上の `B`{.Agda} の有界存在量化は小さな複製をもつ。
<!--/-->

```agda
    some-small : hasSize ℓ ((∃̃[ z ∶ S ] (z ∈ v) ∧ B z) .fst)
```

<!--en-->
**Proof** The small copy is `¬¬♯ W`{.Agda}, the double negation of the type `W`{.Agda}, defined below, of indices at which the small copy of `B`{.Agda} holds. Let a witness `z`{.Agda} of the bounded existential be given; the target `¬¬♯ W`{.Agda} is null, so `rec♯`{.Agda} lets us use it. Suppose that `k`{.Agda} refutes `W`{.Agda}. By `out`{.Agda}, `z`{.Agda} has an index in the sense of the sheaf existential, and each such index, with the transported proof of `B`{.Agda}, is an element of `W`{.Agda}, against `k`{.Agda}. The function `absurd♯`{.Agda} draws this contradiction under the sheaf existential.
<!--zh-->
**证明** 小副本是 `¬¬♯ W`{.Agda}，即类型 `W`{.Agda} 的双重否定；`W`{.Agda} 在下面定义，由使 `B`{.Agda} 的小副本成立的索引组成。给定有界存在量化的见证 `z`{.Agda}；目标 `¬¬♯ W`{.Agda} 是零化的，所以 `rec♯`{.Agda} 允许我们使用这个见证。设 `k`{.Agda} 反驳 `W`{.Agda}。由 `out`{.Agda}，在层化存在量化的意义下 `z`{.Agda} 有一个索引；每个这样的索引连同传输过来的 `B`{.Agda} 的证明都是 `W`{.Agda} 的元素，与 `k`{.Agda} 矛盾。函数 `absurd♯`{.Agda} 在层化存在量化之下推出这个矛盾。
<!--ja-->
**証明** 小さな複製は `¬¬♯ W`{.Agda}、すなわち型 `W`{.Agda} の二重否定である。`W`{.Agda} は下で定義し、`B`{.Agda} の小さな複製が成り立つ添字からなる。有界な存在の証人 `z`{.Agda} が与えられたとする。目標 `¬¬♯ W`{.Agda} は零化的なので、`rec♯`{.Agda} によりこの証人を使ってよい。`k`{.Agda} が `W`{.Agda} を反駁するとする。`out`{.Agda} により `z`{.Agda} は層化存在量化の意味で添字をもち、そのような添字は輸送した `B`{.Agda} の証明とともに `W`{.Agda} の元となって、`k`{.Agda} と矛盾する。関数 `absurd♯`{.Agda} が層化存在量化のもとでこの矛盾を導く。
<!--/-->

```agda
    some-small = sizeBy (∃̃[ z ∶ S ] (z ∈ v) ∧ B z) (¬¬♯ W .fst)
      (rec♯ (¬¬♯ W .fst) (¬¬♯ W .snd) λ u k →
         absurd♯ (λ w → k (w .fst , equivFun (Q (ix (w .fst)) .snd)
                           (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd))))
           (out (u .fst) (u .snd .fst)))
```

<!--en-->
In the other direction, `¬¬→∥∥♯₀`{.Agda} turns the double negation into a sheaf existential over indices, and `map♯`{.Agda} sends the index `x`{.Agda} to the member `ix x`{.Agda} of `v`{.Agda}.
<!--zh-->
另一个方向上，`¬¬→∥∥♯₀`{.Agda} 把双重否定变成对索引的层化存在量化，`map♯`{.Agda} 再把索引 `x`{.Agda} 送到 `v`{.Agda} 的元素 `ix x`{.Agda}。
<!--ja-->
他方の向きでは、`¬¬→∥∥♯₀`{.Agda} が二重否定を添字についての層化存在量化に変え、`map♯`{.Agda} が添字 `x`{.Agda} を `v`{.Agda} の要素 `ix x`{.Agda} へ送る。
<!--/-->

```agda
      (λ nn → map♯ (λ w → ix (w .fst) , mem (w .fst) , invEq (Q (ix (w .fst)) .snd) (w .snd))
                   (¬¬→∥∥♯₀ nn))
```

<!--en-->
The type `W`{.Agda} collects the indices satisfying the small copy of the condition. It lies at level `ℓ`{.Agda}.
<!--zh-->
类型 `W`{.Agda} 收集满足条件的小副本的索引，它位于等级 `ℓ`{.Agda}。
<!--ja-->
型 `W`{.Agda} は、条件の小さな複製を満たす添字を集めたものであり、レベル `ℓ`{.Agda} にある。
<!--/-->

```agda
      where
      W : Type ℓ
      W = Σ[ x ∶ X ] ⟨ Q (ix x) .fst ⟩
```

</div>
</details>

<!--en-->
**Lemma** (`Δ₀-small`{.Agda}) For a `Δ₀`{.Agda} formula `φ`{.Agda} and an environment `γ`{.Agda}, the truth value of `φ`{.Agda} at `γ`{.Agda} has a small copy. The proof follows the derivation of `Δ₀ φ`{.Agda}, with one clause for each way of building such a formula. The atomic formulas are small by `∈-small`{.Agda} and `locallySmall`{.Agda}, applied to the values of the two terms.
<!--zh-->
**引理** (`Δ₀-small`{.Agda}) 给定 `Δ₀`{.Agda} 公式 `φ`{.Agda} 与环境 `γ`{.Agda}，`φ`{.Agda} 在 `γ`{.Agda} 处的真值有小副本。证明沿 `Δ₀ φ`{.Agda} 的推导进行，构造这类公式的每种方式对应一个子句。原子公式由作用于两个词项之值的 `∈-small`{.Agda} 与 `locallySmall`{.Agda} 得知是小的。
<!--ja-->
**補題** (`Δ₀-small`{.Agda}) `Δ₀`{.Agda} の論理式 `φ`{.Agda} と環境 `γ`{.Agda} に対し、`φ`{.Agda} の `γ`{.Agda} での真理値は小さな複製をもつ。証明は `Δ₀ φ`{.Agda} の導出に従い、そのような論理式の作り方ごとに一つの節がある。原子論理式は、二つの項の値に適用した `∈-small`{.Agda} と `locallySmall`{.Agda} により小さい。
<!--/-->

```agda
  Δ₀-small : ∀ {n} {φ : Formula K n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨̃ φ) .fst)
  Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧̃ γ) (⟦ u ⟧̃ γ)
  Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧̃ γ) (⟦ u ⟧̃ γ)
```

<!--en-->
The connectives preserve small copies, by `∧-small`{.Agda}, `∨̃-small`{.Agda} and `⇒-small`{.Agda}, applied to the small copies of the two parts that the induction hypotheses give. The false formula has the empty type `⊥*`{.Agda} as its small copy, by `sizeBy`{.Agda}, and both directions are `⊥*-rec`{.Agda}.
<!--zh-->
联结词保持小副本：`∧-small`{.Agda}、`∨̃-small`{.Agda} 与 `⇒-small`{.Agda} 作用于归纳假设给出的两部分的小副本。假公式以空类型 `⊥*`{.Agda} 为小副本，这由 `sizeBy`{.Agda} 得到，两个方向都是 `⊥*-rec`{.Agda}。
<!--ja-->
結合子は `∧-small`{.Agda}、`∨̃-small`{.Agda}、`⇒-small`{.Agda} により小さな複製を保つ。これらは帰納法の仮定が与える二つの部分の小さな複製に適用する。偽の論理式は `sizeBy`{.Agda} により空型 `⊥*`{.Agda} を小さな複製とし、どちらの向きも `⊥*-rec`{.Agda} である。
<!--/-->

```agda
  Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = ∧-small (γ ⊨̃ φ) (γ ⊨̃ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = ∨̃-small (γ ⊨̃ φ) (γ ⊨̃ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = ⇒-small (γ ⊨̃ φ) (γ ⊨̃ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small δ-⊥ γ = sizeBy ⊥ (⊥* , isProp⊥*) (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
```

<!--en-->
A bounded universal quantifier `∀̇∈ t φ`{.Agda} ranges over the members of the set `⟦ t ⟧̃ γ`{.Agda}. Having a small copy is a null proposition (`nullHasSize`{.Agda}), and the set is presented as some `sett X ix`{.Agda}, in the sense of the sheaf existential (`presented`{.Agda}). We therefore eliminate that presentation with `rec♯`{.Agda} and apply `Bounded.all-small`{.Agda} to the body `φ`{.Agda} in the extended environment, whose small copies come from the induction hypothesis.
<!--zh-->
有界全称量词 `∀̇∈ t φ`{.Agda} 的范围是集合 `⟦ t ⟧̃ γ`{.Agda} 的元素。具有小副本是零化命题 (`nullHasSize`{.Agda})，而该集合在层化存在量化的意义下呈现为某个 `sett X ix`{.Agda} (`presented`{.Agda})。因此我们用 `rec♯`{.Agda} 消去这个呈现，并把 `Bounded.all-small`{.Agda} 作用于扩张环境中的公式体 `φ`{.Agda}，它的小副本来自归纳假设。
<!--ja-->
有界全称量化子 `∀̇∈ t φ`{.Agda} は集合 `⟦ t ⟧̃ γ`{.Agda} の要素を範囲とする。小さな複製をもつことは零化命題であり (`nullHasSize`{.Agda})、この集合は層化存在量化の意味である `sett X ix`{.Agda} として提示されている (`presented`{.Agda})。そこで `rec♯`{.Agda} でその提示を除去し、拡張した環境での本体 `φ`{.Agda} に `Bounded.all-small`{.Agda} を適用する。その小さな複製は帰納法の仮定から来る。
<!--/-->

```agda
  Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ =
    rec♯ (Small ((γ ⊨̃ ∀̇∈ t φ) .fst)) (nullHasSize ((γ ⊨̃ ∀̇∈ t φ) .fst) ((γ ⊨̃ ∀̇∈ t φ) .snd))
      (λ pr → Bounded.all-small (⟦ t ⟧̃ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
                (λ x → (x ∷ γ) ⊨̃ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
      (presented (⟦ t ⟧̃ γ))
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
    rec♯ (Small ((γ ⊨̃ ∃̇∈ t φ) .fst)) (nullHasSize ((γ ⊨̃ ∃̇∈ t φ) .fst) ((γ ⊨̃ ∃̇∈ t φ) .snd))
      (λ pr → Bounded.some-small (⟦ t ⟧̃ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
                (λ x → (x ∷ γ) ⊨̃ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
      (presented (⟦ t ⟧̃ γ))
```

<!--en-->
The stable reading interprets the same formulas at the structure `𝒮̄ᵥ`{.Agda} with the truth values `stableTruth V♯`{.Agda}, at the same interpretation `ι`{.Agda}. We write `γ ⊨̄ φ`{.Agda}, read *`γ`{.Agda} satisfies `φ`{.Agda} in the stable reading*, and `⟦ t ⟧̄ γ`{.Agda}, with the bar of the stable reading. A term has the same value in both forms (`sameValue`{.Agda}). The two structures share the carrier `V♯`{.Agda}, and in either one a constant is evaluated by `ι`{.Agda} and a variable by the environment, so both clauses are `refl`{.Agda}.
<!--zh-->
稳定读法在结构 `𝒮̄ᵥ`{.Agda} 处以真值 `stableTruth V♯`{.Agda} 解释同样的公式，常元的解释同样是 `ι`{.Agda}。我们写 `γ ⊨̄ φ`{.Agda}，读作「`γ`{.Agda} 在稳定读法中满足 `φ`{.Agda}」，并写 `⟦ t ⟧̄ γ`{.Agda}，横线表示稳定读法。词项在两种形式中取值相同 (`sameValue`{.Agda})。两个结构有相同的载体 `V♯`{.Agda}，在其中任何一个中，常元都由 `ι`{.Agda} 求值，变元都由环境求值，所以两个子句都是 `refl`{.Agda}。
<!--ja-->
安定な読み方は、同じ論理式を構造 `𝒮̄ᵥ`{.Agda} で真理値 `stableTruth V♯`{.Agda} により、同じ解釈 `ι`{.Agda} で読む。`γ ⊨̄ φ`{.Agda} と書いて「`γ`{.Agda} は安定な読み方で `φ`{.Agda} を充足する」と読み、`⟦ t ⟧̄ γ`{.Agda} とも書く。横線は安定な読み方を表す。項は二つの形で同じ値をとる (`sameValue`{.Agda})。二つの構造は台 `V♯`{.Agda} を共有し、どちらでも定数は `ι`{.Agda} で、変数は環境で評価されるので、二つの節はどちらも `refl`{.Agda} である。
<!--/-->

```agda
  open FOL.Semantics.At 𝒮̄ᵥ (stableTruth V♯) K ι using () renaming ( _⊨_ to _⊨̄_ ; ⟦_⟧ to ⟦_⟧̄ )
  sameValue : ∀ {n} (t : Term K n) (γ : Vec S n) → ⟦ t ⟧̃ γ ≡ ⟦ t ⟧̄ γ
  sameValue (con c) γ = refl
  sameValue (var i) γ = refl
```

<!--en-->
**Lemma** (`agreeΔ₀`{.Agda}) The strong form and the stable reading of a `Δ₀`{.Agda} formula imply each other, with no assumption.
<!--zh-->
**引理** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} 公式的强形式与稳定读法互相蕴涵，无需任何假设。
<!--ja-->
**補題** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式の強い形と安定な読み方は、仮定なしに互いに導き合う。
<!--/-->

```agda
  agreeΔ₀ : ∀ {n} {φ : Formula K n} → Δ₀ φ → (γ : Vec S n)
          → (⟨ γ ⊨̃ φ ⟩♯ → ⟨ γ ⊨̄ φ ⟩♯) × (⟨ γ ⊨̄ φ ⟩♯ → ⟨ γ ⊨̃ φ ⟩♯)
```

<!--en-->
**Proof** By induction on the derivation of `Δ₀ φ`{.Agda}; each clause gives the two directions as a pair. For an atomic membership, the two terms have the same values by `sameValue`{.Agda}, and `∈←`{.Agda} and `∈→`{.Agda} pass between the membership of the hierarchy chapter and the stable one.
<!--zh-->
**证明** 对 `Δ₀ φ`{.Agda} 的推导归纳；每个子句都把两个方向写成一对。对原子成员关系，两个词项由 `sameValue`{.Agda} 取值相同，而 `∈←`{.Agda} 与 `∈→`{.Agda} 在累积层级一章的成员关系与稳定成员关系之间转换。
<!--ja-->
**証明** `Δ₀ φ`{.Agda} の導出についての帰納法による。各節は二つの向きを対として与える。原子的な帰属では、二つの項は `sameValue`{.Agda} により同じ値をとり、`∈←`{.Agda} と `∈→`{.Agda} が累積階層の章の帰属と安定な帰属の間を行き来する。
<!--/-->

```agda
  agreeΔ₀ (δ-∈ {t = t} {u}) γ =
      (λ m → ∈← (subst2 _∈ᵗ_ (sameValue t γ) (sameValue u γ) m))
    , (λ m → subst2 _∈ᵗ_ (sym (sameValue t γ)) (sym (sameValue u γ)) (∈→ m))
```

<!--en-->
Equality is converted in the same way, with `≈←`{.Agda} and `≈→`{.Agda} and paths composed with `sameValue`{.Agda}.
<!--zh-->
等词以同样的方式转换，用 `≈←`{.Agda} 与 `≈→`{.Agda}，并把路径与 `sameValue`{.Agda} 复合。
<!--ja-->
等号も同じように変換する。`≈←`{.Agda} と `≈→`{.Agda} を使い、パスを `sameValue`{.Agda} と合成する。
<!--/-->

```agda
  agreeΔ₀ (δ-≐ {t = t} {u}) γ =
      (λ p → ≈← (sym (sameValue t γ) ∙ p ∙ sameValue u γ))
    , (λ p → sameValue t γ ∙ ≈→ p ∙ sym (sameValue u γ))
```

<!--en-->
Conjunction is the same type former in both forms, so the induction hypotheses convert its parts.
<!--zh-->
合取在两种形式中是相同的类型构造，所以归纳假设逐部分转换。
<!--ja-->
連言は二つの形で同じ型の構成なので、帰納法の仮定が各部分を変換する。
<!--/-->

```agda
  agreeΔ₀ (δ-∧ dφ dψ) γ =
      (λ h → agreeΔ₀ dφ γ .fst (h .fst) , agreeΔ₀ dψ γ .fst (h .snd))
    , (λ h → agreeΔ₀ dφ γ .snd (h .fst) , agreeΔ₀ dψ γ .snd (h .snd))
```

<!--en-->
So is implication; its antecedent is converted in the opposite direction.
<!--zh-->
蕴涵也是如此；它的前件按相反的方向转换。
<!--ja-->
含意も同様であり、前件は逆向きに変換する。
<!--/-->

```agda
  agreeΔ₀ (δ-⇒ dφ dψ) γ =
      (λ f a → agreeΔ₀ dψ γ .fst (f (agreeΔ₀ dφ γ .snd a)))
    , (λ f a → agreeΔ₀ dψ γ .snd (f (agreeΔ₀ dφ γ .fst a)))
```

<!--en-->
Falsity is empty in both forms, and the bounded universal quantifier is a function in both, with the membership in its bound converted along `sameValue`{.Agda}.
<!--zh-->
假在两种形式中都是空的；有界全称量词在两种形式中都是函数，界中的成员关系沿 `sameValue`{.Agda} 转换。
<!--ja-->
偽はどちらの形でも空であり、有界全称量化子はどちらでも関数である。上界への帰属は `sameValue`{.Agda} に沿って変換する。
<!--/-->

```agda
  agreeΔ₀ δ-⊥ γ = (λ b → ⊥*-rec b) , (λ b → ⊥*-rec b)
  agreeΔ₀ (δ-∀∈ {t = t} dφ) γ =
      (λ h x m → agreeΔ₀ dφ (x ∷ γ) .fst (h x (subst (x ∈ᵗ_) (sym (sameValue t γ)) (∈→ m))))
    , (λ h x m → agreeΔ₀ dφ (x ∷ γ) .snd (h x (∈← (subst (x ∈ᵗ_) (sameValue t γ) m))))
```

<!--en-->
Disjunction and the bounded existential quantifier differ between the forms: they are sheaf existentials in the strong form and double negations in the stable reading. A sheaf existential gives its double negation (`∥∥♯→¬¬`{.Agda}). Conversely, the truth value of a `Δ₀`{.Agda} formula in the strong form is null and has a small copy (`Δ₀-small`{.Agda}), so it is stable (`null→stableˢ`{.Agda}). It therefore suffices to refute a refutation `k`{.Agda} of it. Under the double negation we may assume an alternative, and the induction hypothesis turns it into a witness against `k`{.Agda}.
<!--zh-->
析取与有界存在量词在两种形式中不同：在强形式中是层化存在量化，在稳定读法中是双重否定。层化存在量化给出它的双重否定 (`∥∥♯→¬¬`{.Agda})。反过来，`Δ₀`{.Agda} 公式在强形式中的真值是零化的，并且有小副本 (`Δ₀-small`{.Agda})，所以它是稳定的 (`null→stableˢ`{.Agda})，只需反驳它的一个反驳 `k`{.Agda}。在双重否定之下可以假设某个选项成立，归纳假设把它变成与 `k`{.Agda} 矛盾的见证。
<!--ja-->
選言と有界存在量化子は二つの形で異なる。強い形では層化存在量化であり、安定な読み方では二重否定である。層化存在量化はその二重否定を与える (`∥∥♯→¬¬`{.Agda})。逆に、`Δ₀`{.Agda} の論理式の強い形での真理値は零化的で小さな複製をもつ (`Δ₀-small`{.Agda}) ので安定であり (`null→stableˢ`{.Agda})、その反駁 `k`{.Agda} を反駁すればよい。二重否定のもとでは選択肢の一方を仮定してよく、帰納法の仮定がそれを `k`{.Agda} と矛盾する証人に変える。
<!--/-->

```agda
  agreeΔ₀ (δ-∨ {φ = φ} {ψ} dφ dψ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ a → inl (agreeΔ₀ dφ γ .fst a)) (λ b → inr (agreeΔ₀ dψ γ .fst b))) s))
    , (λ nn → null→stableˢ ((γ ⊨̃ φ ∨̇ ψ) .fst) (Δ₀-small (δ-∨ dφ dψ) γ) ((γ ⊨̃ φ ∨̇ ψ) .snd) λ k →
        nn (λ s → k ∣ ⊎-rec (λ a → inl (agreeΔ₀ dφ γ .snd a)) (λ b → inr (agreeΔ₀ dψ γ .snd b)) s ∣♯))
```

<!--en-->
The bounded existential quantifier is treated in the same way, with the membership in its bound converted along `sameValue`{.Agda}.
<!--zh-->
有界存在量词以同样方式处理，界中的成员关系沿 `sameValue`{.Agda} 转换。
<!--ja-->
有界存在量化子も同じように扱い、上界への帰属は `sameValue`{.Agda} に沿って変換する。
<!--/-->

```agda
  agreeΔ₀ (δ-∃∈ {t = t} {φ} dφ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , ∈← (subst (x ∈ᵗ_) (sameValue t γ) m) , agreeΔ₀ dφ (x ∷ γ) .fst h) s))
    , (λ nn → null→stableˢ ((γ ⊨̃ ∃̇∈ t φ) .fst) (Δ₀-small (δ-∃∈ {t = t} dφ) γ) ((γ ⊨̃ ∃̇∈ t φ) .snd) λ k →
        nn (λ (x , m , h) →
          k ∣ x , subst (x ∈ᵗ_) (sym (sameValue t γ)) (∈→ m) , agreeΔ₀ dφ (x ∷ γ) .snd h ∣♯))
```

</div>
</details>

<!--en-->
We make `Δ₀-small`{.Agda} and `agreeΔ₀`{.Agda} public under their own names. Each takes the interpretation `ι`{.Agda} as its first explicit argument, and the rest of `SheafReading`{.Agda} stays private.
<!--zh-->
我们把 `Δ₀-small`{.Agda} 与 `agreeΔ₀`{.Agda} 以原名公开。两者都以解释 `ι`{.Agda} 为第一个显式参数，`SheafReading`{.Agda} 的其余部分仍是私有的。
<!--ja-->
`Δ₀-small`{.Agda} と `agreeΔ₀`{.Agda} を、それぞれの名前のまま公開する。どちらも解釈 `ι`{.Agda} を最初の明示的な引数にとり、`SheafReading`{.Agda} の残りは private のままである。
<!--/-->

```agda
open SheafReading public using ( Δ₀-small; agreeΔ₀ )
```

<!--en-->
From here on, formulas are read in the model: the semantics of `FOL.Semantics`{.Agda} at the structure `𝒮̄ᵥ`{.Agda}, with the truth values `stableTruth V♯`{.Agda} and the identity interpretation of constants, again written `γ ⊨̄ φ`{.Agda}.
<!--zh-->
从这里开始，公式在模型中读出：即 `FOL.Semantics`{.Agda} 在结构 `𝒮̄ᵥ`{.Agda} 处的语义，真值为 `stableTruth V♯`{.Agda}，常元取恒等解释，仍记作 `γ ⊨̄ φ`{.Agda}。
<!--ja-->
ここからは論理式をモデルの中で読む。すなわち、構造 `𝒮̄ᵥ`{.Agda} での `FOL.Semantics`{.Agda} の意味論であり、真理値は `stableTruth V♯`{.Agda}、定数は恒等解釈である。これも `γ ⊨̄ φ`{.Agda} と書く。
<!--/-->

```agda
open FOL.Semantics 𝒮̄ᵥ (stableTruth V♯) using ( module At )
open At S (λ x → x) using () renaming ( _⊨_ to _⊨̄_ )
```

<!--en-->
How does a small copy of a truth value give a condition for `separate₀`{.Agda}? That construction takes a small truth value, an element of `Ω♯ ℓ`{.Agda}: a proposition at level `ℓ`{.Agda} that is null for the irrefutable propositions of level `ℓ`{.Agda}. A small copy has the right level, and its nullness comes from the truth value it copies.

**Construction** (`code♯`{.Agda}) For a truth value `A`{.Agda} of `Ω♯ (ℓ-suc ℓ)`{.Agda} with a small copy `(Q , e)`{.Agda}, the small truth value `code♯ A (Q , e)`{.Agda} is `Q`{.Agda} with this nullness. The truth value `A`{.Agda} is null at its own level, hence at level `ℓ`{.Agda} by `lowerNull`{.Agda}, and the equivalence `e`{.Agda} carries nullness from `A`{.Agda} to `Q`{.Agda}.
<!--zh-->
真值的小副本怎样给出 `separate₀`{.Agda} 所需的条件？那个构造接受小真值，即 `Ω♯ ℓ`{.Agda} 的元素：等级 `ℓ`{.Agda} 上、对等级 `ℓ`{.Agda} 的不可反驳命题零化的命题。小副本的等级正合适，它的零化性则来自它所复制的真值。

**构造** (`code♯`{.Agda}) 给定 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中的真值 `A`{.Agda} 及其小副本 `(Q , e)`{.Agda}，小真值 `code♯ A (Q , e)`{.Agda} 就是带有这种零化性的 `Q`{.Agda}。真值 `A`{.Agda} 在自身等级上是零化的，由 `lowerNull`{.Agda} 在等级 `ℓ`{.Agda} 上也是零化的，而等价 `e`{.Agda} 把零化性从 `A`{.Agda} 带到 `Q`{.Agda}。
<!--ja-->
真理値の小さな複製は、`separate₀`{.Agda} の条件をどのように与えるのだろうか。その構成がとるのは小さな真理値、すなわち `Ω♯ ℓ`{.Agda} の元であり、レベル `ℓ`{.Agda} の命題で、レベル `ℓ`{.Agda} の反論不能な命題について零化的なものである。小さな複製はレベルが合っており、その零化性は複製のもとの真理値から得られる。

**構成** (`code♯`{.Agda}) `Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値 `A`{.Agda} とその小さな複製 `(Q , e)`{.Agda} に対し、小さな真理値 `code♯ A (Q , e)`{.Agda} は、この零化性をもつ `Q`{.Agda} である。真理値 `A`{.Agda} は自分のレベルで零化的であり、`lowerNull`{.Agda} によりレベル `ℓ`{.Agda} でも零化的である。同値 `e`{.Agda} が零化性を `A`{.Agda} から `Q`{.Agda} へ運ぶ。
<!--/-->

```agda
code♯ : (A : Ω♯ (ℓ-suc ℓ)) → hasSize ℓ (A .fst) → Ω♯ ℓ
code♯ A (Q , e) = Q , λ P d f → equivFun e (lowerNull (A .fst) (A .snd) P d λ p → invEq e (f p))
```

<!--en-->
**Lemma** (`separationBy`{.Agda}) If the truth value of a formula `φ`{.Agda} at every set `x`{.Agda} has a small copy `sm x`{.Agda}, then the elements of `a`{.Agda} satisfying `φ`{.Agda} form a set. The set is `separate₀ Q a`{.Agda}, where `Q x`{.Agda} is the code of the truth value at `x`{.Agda}. In the two directions given to `realize`{.Agda}, the equivalence `sm x .snd`{.Agda} converts between `Q x`{.Agda} and the truth value of `φ`{.Agda}, and `∈→`{.Agda} and `∈←`{.Agda} convert the membership in `a`{.Agda}.
<!--zh-->
**引理** (`separationBy`{.Agda}) 若公式 `φ`{.Agda} 在每个集合 `x`{.Agda} 处的真值都有小副本 `sm x`{.Agda}，则 `a`{.Agda} 中满足 `φ`{.Agda} 的元素构成一个集合。这个集合是 `separate₀ Q a`{.Agda}，其中 `Q x`{.Agda} 是 `x`{.Agda} 处真值的编码。在交给 `realize`{.Agda} 的两个方向中，等价 `sm x .snd`{.Agda} 在 `Q x`{.Agda} 与 `φ`{.Agda} 的真值之间转换，`∈→`{.Agda} 与 `∈←`{.Agda} 转换属于 `a`{.Agda} 的成员关系。
<!--ja-->
**補題** (`separationBy`{.Agda}) 論理式 `φ`{.Agda} のすべての集合 `x`{.Agda} での真理値が小さな複製 `sm x`{.Agda} をもつなら、`φ`{.Agda} を満たす `a`{.Agda} の要素は集合をなす。その集合は `separate₀ Q a`{.Agda} であり、`Q x`{.Agda} は `x`{.Agda} での真理値の符号である。`realize`{.Agda} に渡す二つの向きでは、同値 `sm x .snd`{.Agda} が `Q x`{.Agda} と `φ`{.Agda} の真理値の間を変換し、`∈→`{.Agda} と `∈←`{.Agda} が `a`{.Agda} への帰属を変換する。
<!--/-->

```agda
separationBy : (a : S) (φ : Formula S 1) → ((x : S) → hasSize ℓ (((x ∷ []) ⊨̄ φ) .fst))
             → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨̄ φ)))
separationBy a φ sm = realize _ (separate₀ Q a)
  (λ x m → ∈← (separate₀→ Q x a m .fst) , invEq (sm x .snd) (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (∈→ (h .fst)) (equivFun (sm x .snd) (h .snd)))
```

<!--en-->
The condition `Q x`{.Agda} is the small truth value of `(x ∷ []) ⊨̄ φ`{.Agda}, which `code♯`{.Agda} obtains from the small copy `sm x`{.Agda}.
<!--zh-->
条件 `Q x`{.Agda} 是 `(x ∷ []) ⊨̄ φ`{.Agda} 的小真值，由 `code♯`{.Agda} 从小副本 `sm x`{.Agda} 得到。
<!--ja-->
条件 `Q x`{.Agda} は `(x ∷ []) ⊨̄ φ`{.Agda} の小さな真理値であり、`code♯`{.Agda} が小さな複製 `sm x`{.Agda} から得る。
<!--/-->

```agda
  where
  Q : S → Ω♯ ℓ
  Q x = code♯ ((x ∷ []) ⊨̄ φ) (sm x)
```

<!--en-->
**Lemma** (`separationΔ₀`{.Agda}) Separation by `Δ₀`{.Agda} formulas holds with no assumption. For a `Δ₀`{.Agda} formula, `Δ₀-small`{.Agda} at the identity interpretation gives a small copy of its truth value in the strong form. By `agreeΔ₀`{.Agda} it is also a copy of the truth value in the stable reading: both are propositions and each implies the other (`propBiimpl→Equiv`{.Agda}). Then `separationBy`{.Agda} applies.
<!--zh-->
**引理** (`separationΔ₀`{.Agda}) 按 `Δ₀`{.Agda} 公式的分离无需任何假设即成立。对 `Δ₀`{.Agda} 公式，恒等解释下的 `Δ₀-small`{.Agda} 给出它在强形式中的真值的小副本。由 `agreeΔ₀`{.Agda}，这也是它在稳定读法中的真值的副本：两者都是命题，并且互相蕴涵 (`propBiimpl→Equiv`{.Agda})。于是 `separationBy`{.Agda} 适用。
<!--ja-->
**補題** (`separationΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式による分出は仮定なしに成り立つ。`Δ₀`{.Agda} の論理式について、恒等解釈での `Δ₀-small`{.Agda} は強い形での真理値の小さな複製を与える。`agreeΔ₀`{.Agda} により、それは安定な読み方での真理値の複製でもある。どちらも命題であり、互いに導き合うからである (`propBiimpl→Equiv`{.Agda})。あとは `separationBy`{.Agda} を適用する。
<!--/-->

```agda
separationΔ₀ : SeparationΔ₀
separationΔ₀ a φ dφ = separationBy a φ λ x → let s = Δ₀-small (λ y → y) dφ (x ∷ []) ; e = agreeΔ₀ (λ y → y) dφ (x ∷ []) in
  s .fst , propBiimpl→Equiv ⟨ ((x ∷ []) ⊨̄ φ) .fst ⟩isProp ⟨ s .fst ⟩isProp
    (λ h → equivFun (s .snd) (e .snd h)) (λ q → e .fst (invEq (s .snd) q))
```

<!--en-->
**Theorem** (`V⊨ZF₀`{.Agda}) The cumulative hierarchy is a weak model of ZF, with no assumption. Extensionality and foundation are `extensionalZ`{.Agda} and `foundationZ`{.Agda}, and the empty set is `emptyZ`{.Agda}.
<!--zh-->
**定理** (`V⊨ZF₀`{.Agda}) 累积层级是 ZF 的弱模型，无需任何假设。外延与基础是 `extensionalZ`{.Agda} 与 `foundationZ`{.Agda}，空集是 `emptyZ`{.Agda}。
<!--ja-->
**定理** (`V⊨ZF₀`{.Agda}) 累積階層は、仮定なしに ZF の弱いモデルである。外延性と基礎は `extensionalZ`{.Agda} と `foundationZ`{.Agda} であり、空集合は `emptyZ`{.Agda} である。
<!--/-->

```agda
V⊨ZF₀ : isZF₀Model
V⊨ZF₀ = record
  { extensional     = extensionalZ
  ; foundation      = foundationZ
  ; hasEmpty        = emptyZ
```

<!--en-->
The fields for pairing and separation by `Δ₀`{.Agda} formulas are the lemmas `pairZ`{.Agda} and `separationΔ₀`{.Agda}.
<!--zh-->
配对与按 `Δ₀`{.Agda} 公式分离的字段，依次是引理 `pairZ`{.Agda} 与 `separationΔ₀`{.Agda}。
<!--ja-->
対と `Δ₀`{.Agda} の論理式による分出のフィールドは、補題 `pairZ`{.Agda} と `separationΔ₀`{.Agda} である。
<!--/-->

```agda
  ; hasPair         = pairZ
  ; hasSeparationΔ₀ = separationΔ₀
```

<!--en-->
The remaining fields are the numerals `#_`{.Agda} with their two membership laws, and infinity, where `ω`{.Agda} collects the numerals.
<!--zh-->
其余的字段是数码 `#_`{.Agda} 及其两条成员关系规律，以及无穷，其中 `ω`{.Agda} 收集了数码。
<!--ja-->
残りのフィールドは、数項 `#_`{.Agda} とその二つの帰属の法則、そして無限であり、`ω`{.Agda} が数項を集める。
<!--/-->

```agda
  ; numeral         = #_
  ; numeral-zero    = numeral-zero
  ; numeral-suc     = λ n z → numeral-suc→ n z , numeral-suc← n z
  ; hasInfinity     = infinityZ }
```

<!--en-->
## Small types of members

The lift below takes Ω♯-resizing for union and power set. The chapter on set constructions builds both through the canonical presentations of sets. Under Ω♯-resizing every set has an essentially small type of members, equivalent to a type at level `ℓ`{.Agda} ([small](V.Presentation.html#small){.Agda}), and union and power set index their members by such a type. Could a principle weaker than Ω♯-resizing give every set an essentially small type of members? This section shows that it cannot: the property implies Ω♯-resizing.

One set already decides the matter. The two-element set with members `∅`{.Agda} and `{∅}`{.Agda} has a type of members equivalent to `Ω♯ ℓ`{.Agda}. A small truth value `Q`{.Agda} gives the member glued along the decision of `Q`{.Agda}: it is `{∅}`{.Agda} where `Q`{.Agda} holds and `∅`{.Agda} where `Q`{.Agda} is refuted. Conversely, a member `z`{.Agda} gives the small truth value of `∅ ∈ z`{.Agda}. So if this set has an essentially small type of members, so has `Ω♯ ℓ`{.Agda}, and that is Ω♯-resizing. The private module `TwoElement`{.Agda} builds the set and the equivalence.
<!--zh-->
## 小的元素类型

下面的提升为并与幂集取用 Ω♯ 降级。集合构造一章通过集合的典范呈现构造这两者：在 Ω♯ 降级之下，每个集合都有本质上小的元素类型，它等价于等级 `ℓ`{.Agda} 上的一个类型 ([small](V.Presentation.html#small){.Agda})，并与幂集都用这样的类型来索引其元素。比 Ω♯ 降级更弱的原理，能否让每个集合都有本质上小的元素类型？本节说明不能：这个性质蕴涵 Ω♯ 降级。

一个集合就足以说明问题。以 `∅`{.Agda} 与 `{∅}`{.Agda} 为元素的二元集合，其元素类型等价于 `Ω♯ ℓ`{.Agda}。小真值 `Q`{.Agda} 给出沿 `Q`{.Agda} 的判定粘合而得的元素，它在 `Q`{.Agda} 成立处是 `{∅}`{.Agda}，在 `Q`{.Agda} 被反驳处是 `∅`{.Agda}；元素 `z`{.Agda} 则给回 `∅ ∈ z`{.Agda} 的小真值。所以，若这个集合有本质上小的元素类型，`Ω♯ ℓ`{.Agda} 也就有，而这正是 Ω♯ 降级。私有模块 `TwoElement`{.Agda} 构造这个集合与这个等价。
<!--ja-->
## 小さな要素の型

下の持ち上げは、和集合と冪集合のために Ω♯ リサイズをとる。集合の構成の章は、どちらも集合の正準な提示を通して構成する。Ω♯ リサイズのもとでは、すべての集合が本質的に小さな要素の型、すなわちレベル `ℓ`{.Agda} の型と同値な要素の型をもち ([small](V.Presentation.html#small){.Agda})、和集合と冪集合はそのような型で要素を添字づける。Ω♯ リサイズより弱い原理で、すべての集合に本質的に小さな要素の型を与えられるだろうか。本節はそれができないこと、すなわちこの性質が Ω♯ リサイズを導くことを示す。

一つの集合でこの問いは決まる。`∅`{.Agda} と `{∅}`{.Agda} を要素とする二元集合の要素の型は `Ω♯ ℓ`{.Agda} と同値である。小さな真理値 `Q`{.Agda} は、`Q`{.Agda} の判定に沿って貼り合わせた要素を与え、それは `Q`{.Agda} が成り立つところでは `{∅}`{.Agda}、反駁されるところでは `∅`{.Agda} である。逆に要素 `z`{.Agda} は `∅ ∈ z`{.Agda} の小さな真理値を与える。したがって、この集合が本質的に小さな要素の型をもてば `Ω♯ ℓ`{.Agda} もそうであり、それが Ω♯ リサイズである。private モジュール `TwoElement`{.Agda} がこの集合と同値を構成する。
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
- `two`{.Agda} is the two-element set, indexed by two points sent to `∅`{.Agda} and to `one`{.Agda}.
<!--zh-->
**构造** (`one`{.Agda} `two`{.Agda})

- `one`{.Agda} 是集合 `{∅}`{.Agda}，以一个点为索引。
- `two`{.Agda} 是二元集合，以两个点为索引，它们分别被送到 `∅`{.Agda} 与 `one`{.Agda}。
<!--ja-->
**構成** (`one`{.Agda} `two`{.Agda})

- `one`{.Agda} は集合 `{∅}`{.Agda} で、一点で添字づけられる。
- `two`{.Agda} は二元集合で、二点で添字づけられ、それらは `∅`{.Agda} と `one`{.Agda} に送られる。
<!--/-->

```agda
  one two : V♯
  one = sett (⊤* {ℓ}) (λ _ → ∅)
  two = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → ∅) (λ _ → one))
```

<!--en-->
**Lemma** (`∅∉∅`{.Agda}) The empty set has no member: an index would be an element of the empty type.
<!--zh-->
**引理** (`∅∉∅`{.Agda}) 空集没有元素：索引会是空类型中的元素。
<!--ja-->
**補題** (`∅∉∅`{.Agda}) 空集合には要素がない。添字は空型の元になってしまうからである。
<!--/-->

```agda
  ∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
  ∅∉∅ = absurd♯ λ u → ⊥*-rec (u .fst)
```

<!--en-->
**Lemma** (`∅∈one`{.Agda}) The empty set belongs to `one`{.Agda}, at its unique index.
<!--zh-->
**引理** (`∅∈one`{.Agda}) 空集在 `one`{.Agda} 唯一的索引处属于 `one`{.Agda}。
<!--ja-->
**補題** (`∅∈one`{.Agda}) 空集合は、`one`{.Agda} の唯一の添字において `one`{.Agda} に属する。
<!--/-->

```agda
  ∅∈one : ∅ ∈ᵗ one
  ∅∈one = ∣ tt* , refl ∣♯
```

<!--en-->
**Construction** (`sub`{.Agda}) A small truth value `Q`{.Agda} selects a member of `two`{.Agda}. The decision of `Q`{.Agda}, the proposition `decProp (Q .fst)`{.Agda} that `Q`{.Agda} holds or is refuted, need not hold, but it is irrefutable (`irrefutableDec`{.Agda}), so we may glue along it. The set `sub Q`{.Agda} is `one`{.Agda} under a proof of `Q`{.Agda} and `∅`{.Agda} under a refutation.
<!--zh-->
**构造** (`sub`{.Agda}) 小真值 `Q`{.Agda} 选出 `two`{.Agda} 的一个元素。`Q`{.Agda} 的判定，即「`Q`{.Agda} 成立或被反驳」这一命题 `decProp (Q .fst)`{.Agda}，未必成立，但它是不可反驳的 (`irrefutableDec`{.Agda})，所以可以沿它粘合。集合 `sub Q`{.Agda} 在 `Q`{.Agda} 的证明之下是 `one`{.Agda}，在反驳之下是 `∅`{.Agda}。
<!--ja-->
**構成** (`sub`{.Agda}) 小さな真理値 `Q`{.Agda} は `two`{.Agda} の要素を一つ選ぶ。`Q`{.Agda} の判定、すなわち `Q`{.Agda} が成り立つか反駁されるという命題 `decProp (Q .fst)`{.Agda} は成り立つとは限らないが、反論不能である (`irrefutableDec`{.Agda}) ので、それに沿って貼り合わせられる。集合 `sub Q`{.Agda} は、`Q`{.Agda} の証明のもとでは `one`{.Agda}、反駁のもとでは `∅`{.Agda} である。
<!--/-->

```agda
  sub : Ω♯ ℓ → V♯
  sub Q = glue (decProp (Q .fst)) (irrefutableDec (Q .fst)) (⊎-rec (λ _ → one) (λ _ → ∅))
```

<!--en-->
**Lemma** (`sub∈two`{.Agda}) The glued set belongs to `two`{.Agda}. Membership in `two`{.Agda} is a sheaf existential, and a sheaf existential glues along irrefutable propositions (`irrefutable♯`{.Agda}). So it suffices to give a witness under each decision of `Q`{.Agda}.
<!--zh-->
**引理** (`sub∈two`{.Agda}) 粘合所得的集合属于 `two`{.Agda}。属于 `two`{.Agda} 的成员关系是层化存在量化，而层化存在量化可以沿不可反驳命题粘合 (`irrefutable♯`{.Agda})。所以只需在 `Q`{.Agda} 的每个判定之下给出见证。
<!--ja-->
**補題** (`sub∈two`{.Agda}) 貼り合わせた集合は `two`{.Agda} に属する。`two`{.Agda} への帰属は層化存在量化であり、層化存在量化は反論不能な命題に沿って貼り合わせられる (`irrefutable♯`{.Agda})。したがって、`Q`{.Agda} の各判定のもとで証人を与えればよい。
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
对 `Q`{.Agda} 的证明，该集合是 `one`{.Agda}，索引为 `inr tt*`{.Agda}；对反驳，它是 `∅`{.Agda}，索引为 `inl tt*`{.Agda}。两种情形下的路径都是粘合律 `glue-β`{.Agda} 的反向。
<!--ja-->
`Q`{.Agda} の証明に対しては集合は `one`{.Agda} で、添字は `inr tt*`{.Agda} である。反駁に対しては `∅`{.Agda} で、添字は `inl tt*`{.Agda} である。どちらの場合もパスは貼り合わせの法則 `glue-β`{.Agda} を逆にしたものである。
<!--/-->

```agda
    which : ⟨ P ⟩ → ∥ fiber (⊎-rec (λ _ → ∅) (λ _ → one)) (sub Q) ∥♯[ ℓ ]
    which (inl q)  = ∣ inr tt* , sym (glue-β P d h (inl q)) ∣♯
    which (inr nq) = ∣ inl tt* , sym (glue-β P d h (inr nq)) ∣♯
```

<!--en-->
**Construction** (`has∅`{.Agda}) A set `z`{.Agda} gives the small truth value of the membership of `∅`{.Agda} in `z`{.Agda}: its small copy `∈-small`{.Agda} together with the nullness `∈-smallNull`{.Agda} of that copy.
<!--zh-->
**构造** (`has∅`{.Agda}) 集合 `z`{.Agda} 给出 `∅`{.Agda} 属于 `z`{.Agda} 的小真值：它的小副本 `∈-small`{.Agda}，连同这个副本的零化性 `∈-smallNull`{.Agda}。
<!--ja-->
**構成** (`has∅`{.Agda}) 集合 `z`{.Agda} は、`∅`{.Agda} が `z`{.Agda} に属するという小さな真理値を与える。それはその小さな複製 `∈-small`{.Agda} と、その複製の零化性 `∈-smallNull`{.Agda} の組である。
<!--/-->

```agda
  has∅ : V♯ → Ω♯ ℓ
  has∅ z = ∈-small ∅ z .fst , ∈-smallNull ∅ z
```

<!--en-->
**Lemma** (`member→one`{.Agda}) A member `z`{.Agda} of `two`{.Agda} that contains `∅`{.Agda} equals `one`{.Agda}. The goal is a path, which is null (`nullPath`{.Agda}), so `rec♯`{.Agda} lets us use an index of `z`{.Agda} in `two`{.Agda}.
<!--zh-->
**引理** (`member→one`{.Agda}) `two`{.Agda} 中含有 `∅`{.Agda} 的元素 `z`{.Agda} 等于 `one`{.Agda}。目标是路径，它是零化的 (`nullPath`{.Agda})，所以 `rec♯`{.Agda} 允许我们使用 `z`{.Agda} 在 `two`{.Agda} 中的一个索引。
<!--ja-->
**補題** (`member→one`{.Agda}) `∅`{.Agda} を含む `two`{.Agda} の要素 `z`{.Agda} は `one`{.Agda} に等しい。目標はパスであり零化的である (`nullPath`{.Agda}) ので、`rec♯`{.Agda} により `z`{.Agda} の `two`{.Agda} における添字を使ってよい。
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
**引理** (`member→∅`{.Agda}) `two`{.Agda} 中不含 `∅`{.Agda} 的元素 `z`{.Agda} 等于 `∅`{.Agda}，仍由对索引的同样读法得到。
<!--ja-->
**補題** (`member→∅`{.Agda}) `∅`{.Agda} を含まない `two`{.Agda} の要素 `z`{.Agda} は `∅`{.Agda} に等しい。添字を同じように読めばよい。
<!--/-->

```agda
  member→∅ : (z : V♯) → z ∈ᵗ two → (∅ ∈ᵗ z → ⊥₀) → ∅ ≡ z
  member→∅ z m nh = rec♯ (Path♯ ∅ z) (nullPath ∅ z) which m
    where
```

<!--en-->
The index `inl _`{.Agda} gives the equality directly. The index `inr _`{.Agda} makes `z`{.Agda} equal to `one`{.Agda}, which contains `∅`{.Agda} by `∅∈one`{.Agda}, against the hypothesis.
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
**构造** (`Φ`{.Agda}) 从真值到元素的映射把 `Q`{.Agda} 送到 `sub Q`{.Agda}，连同它属于 `two`{.Agda} 的证明。
<!--ja-->
**構成** (`Φ`{.Agda}) 真理値から要素への写像は、`Q`{.Agda} を `sub Q`{.Agda} とその `two`{.Agda} への帰属の証明に送る。
<!--/-->

```agda
  Φ : Ω♯ ℓ → Mem two
  Φ Q = sub Q , sub∈two Q
```

<!--en-->
**Construction** (`Ψ`{.Agda}) The map from members to truth values sends `z`{.Agda} to the small truth value of the membership of `∅`{.Agda} in `z`{.Agda}.
<!--zh-->
**构造** (`Ψ`{.Agda}) 从元素到真值的映射把 `z`{.Agda} 送到 `∅`{.Agda} 属于 `z`{.Agda} 的小真值。
<!--ja-->
**構成** (`Ψ`{.Agda}) 要素から真理値への写像は、`z`{.Agda} を `∅`{.Agda} が `z`{.Agda} に属するという小さな真理値に送る。
<!--/-->

```agda
  Ψ : Mem two → Ω♯ ℓ
  Ψ (z , _) = has∅ z
```

<!--en-->
**Lemma** (`ΨΦ`{.Agda}) Reading off the truth value of `sub T`{.Agda} returns `T`{.Agda}. By `Ω♯≡`{.Agda} it suffices to give implications in both directions. Suppose that `∅`{.Agda} belongs to `sub T`{.Agda}. A refutation `nq`{.Agda} of `T`{.Agda} is impossible: the membership, applied at the decision `inr nq`{.Agda}, would put `∅`{.Agda} in `∅`{.Agda}, against `∅∉∅`{.Agda}. Thus `T`{.Agda} is irrefutable. The truth value `T`{.Agda} is null, so it follows from any irrefutable proposition that implies it; applied to `T`{.Agda} itself with the identity map, its nullness gives a proof of `T`{.Agda}.
<!--zh-->
**引理** (`ΨΦ`{.Agda}) 读出 `sub T`{.Agda} 的真值，得回 `T`{.Agda}。由 `Ω♯≡`{.Agda}，只需给出两个方向的蕴涵。设 `∅`{.Agda} 属于 `sub T`{.Agda}。`T`{.Agda} 不可能有反驳 `nq`{.Agda}：否则把这个成员关系作用于判定 `inr nq`{.Agda}，会把 `∅`{.Agda} 放进 `∅`{.Agda}，与 `∅∉∅`{.Agda} 矛盾。因此 `T`{.Agda} 是不可反驳的。真值 `T`{.Agda} 是零化的，所以它可由任何蕴涵它的不可反驳命题推出；把它的零化性用于 `T`{.Agda} 自身，并取恒等映射，就得到 `T`{.Agda} 的证明。
<!--ja-->
**補題** (`ΨΦ`{.Agda}) `sub T`{.Agda} の真理値を読み取ると `T`{.Agda} に戻る。`Ω♯≡`{.Agda} により、両方向の含意を与えれば十分である。`∅`{.Agda} が `sub T`{.Agda} に属するとする。`T`{.Agda} の反駁 `nq`{.Agda} はありえない。この帰属を判定 `inr nq`{.Agda} に適用すると `∅`{.Agda} が `∅`{.Agda} に属することになり、`∅∉∅`{.Agda} に反するからである。したがって `T`{.Agda} は反論不能である。真理値 `T`{.Agda} は零化的なので、それを導く反論不能な命題があれば成り立つ。その零化性を `T`{.Agda} 自身と恒等写像に適用すると、`T`{.Agda} の証明が得られる。
<!--/-->

```agda
  ΨΦ : (T : Ω♯ ℓ) → Ψ (Φ T) ≡ T
  ΨΦ T = Ω♯≡ (λ h → T .snd (T .fst) (λ nq → ∅∉∅ (invEq (∈-small ∅ (sub T) .snd) h (inr nq))) λ t → t)
             (λ q → equivFun (∈-small ∅ (sub T) .snd) (in∅ q))
    where
```

<!--en-->
For the other direction, a proof `q`{.Agda} of `T`{.Agda} gives a membership of `∅`{.Agda} in `sub T`{.Agda}, which is a function on decisions. At `inl _`{.Agda} it is `∅∈one`{.Agda}, and at `inr nq`{.Agda} the refutation `nq`{.Agda} meets the proof `q`{.Agda}. The small membership is then obtained by the equivalence of `∈-small`{.Agda}.
<!--zh-->
另一个方向上，`T`{.Agda} 的证明 `q`{.Agda} 给出 `∅`{.Agda} 属于 `sub T`{.Agda} 的成员关系，它是定义在判定上的函数。在 `inl _`{.Agda} 处它是 `∅∈one`{.Agda}，在 `inr nq`{.Agda} 处反驳 `nq`{.Agda} 遇到证明 `q`{.Agda}。小的成员关系再由 `∈-small`{.Agda} 的等价得到。
<!--ja-->
もう一方の向きでは、`T`{.Agda} の証明 `q`{.Agda} が `∅`{.Agda} の `sub T`{.Agda} への帰属を与え、これは判定の上の関数である。`inl _`{.Agda} では `∅∈one`{.Agda} であり、`inr nq`{.Agda} では反駁 `nq`{.Agda} が証明 `q`{.Agda} に出会う。小さな帰属は `∈-small`{.Agda} の同値から得られる。
<!--/-->

```agda
    in∅ : ⟨ T ⟩♯ → ∅ ∈ᵗ sub T
    in∅ q (inl _)  = ∅∈one
    in∅ q (inr nq) = ⊥₀-rec (nq q)
```

<!--en-->
**Lemma** (`ΦΨ`{.Agda}) Building a member from the truth value of its containing `∅`{.Agda} returns the member. Membership in `two`{.Agda} is a proposition, so two members with the same set are equal (`Σ≡Prop`{.Agda}), and the goal becomes the path `sub Q ≡ z`{.Agda}. The decision of `Q`{.Agda} is irrefutable, so by `sep`{.Agda} it suffices to prove the path under each decision.
<!--zh-->
**引理** (`ΦΨ`{.Agda}) 由元素是否含有 `∅`{.Agda} 的真值造出元素，得回原来的元素。属于 `two`{.Agda} 的成员关系是命题，所以集合相同的两个元素相等 (`Σ≡Prop`{.Agda})，目标化为路径 `sub Q ≡ z`{.Agda}。`Q`{.Agda} 的判定是不可反驳的，所以由 `sep`{.Agda}，只需在每个判定之下证明这条路径。
<!--ja-->
**補題** (`ΦΨ`{.Agda}) 要素が `∅`{.Agda} を含むかどうかの真理値から要素を作ると、もとの要素に戻る。`two`{.Agda} への帰属は命題なので、集合が同じ二つの要素は等しく (`Σ≡Prop`{.Agda})、目標はパス `sub Q ≡ z`{.Agda} となる。`Q`{.Agda} の判定は反論不能なので、`sep`{.Agda} により、各判定のもとでこのパスを示せばよい。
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
**Construction** (`Mem-two≃Ω♯`{.Agda}) The maps `Ψ`{.Agda} and `Φ`{.Agda}, with the homotopies `ΨΦ`{.Agda} and `ΦΨ`{.Agda}, form an isomorphism between the members of `two`{.Agda} and the small truth values, hence an equivalence.
<!--zh-->
**构造** (`Mem-two≃Ω♯`{.Agda}) 映射 `Ψ`{.Agda} 与 `Φ`{.Agda}，连同两个同伦 `ΨΦ`{.Agda} 与 `ΦΨ`{.Agda}，构成 `two`{.Agda} 的元素与小真值之间的同构，因而给出一个类型等价。
<!--ja-->
**構成** (`Mem-two≃Ω♯`{.Agda}) 写像 `Ψ`{.Agda} と `Φ`{.Agda} は、二つのホモトピー `ΨΦ`{.Agda}、`ΦΨ`{.Agda} とともに、`two`{.Agda} の要素と小さな真理値の間の同型をなし、したがって型同値を与える。
<!--/-->

```agda
  Mem-two≃Ω♯ : Mem two ≃ Ω♯ ℓ
  Mem-two≃Ω♯ = isoToEquiv (iso Ψ Φ ΨΦ ΦΨ)
```

</div>
</details>

<!--en-->
**Theorem** (`presentation`{.Agda}) Every set of the hierarchy has an essentially small type of members exactly when Ω♯-resizing holds. One direction is [small](V.Presentation.html#small){.Agda} of the presentation chapter. Conversely, if every set has one, then the small type of members of `TwoElement.two`{.Agda}, composed with `TwoElement.Mem-two≃Ω♯`{.Agda}, is a small type equivalent to `Ω♯ ℓ`{.Agda}.
<!--zh-->
**定理** (`presentation`{.Agda}) 层级中每个集合都有本质上小的元素类型，当且仅当 Ω♯ 降级成立。一个方向是呈现一章的 [small](V.Presentation.html#small){.Agda}。反过来，若每个集合都有这样的类型，则 `TwoElement.two`{.Agda} 的小元素类型与 `TwoElement.Mem-two≃Ω♯`{.Agda} 复合，就是一个与 `Ω♯ ℓ`{.Agda} 等价的小类型。
<!--ja-->
**定理** (`presentation`{.Agda}) 階層のすべての集合が本質的に小さな要素の型をもつのは、Ω♯ リサイズが成り立つときであり、そのときに限る。一方の向きは提示の章の [small](V.Presentation.html#small){.Agda} である。逆に、すべての集合がそのような型をもつなら、`TwoElement.two`{.Agda} の小さな要素の型を `TwoElement.Mem-two≃Ω♯`{.Agda} と合成したものが、`Ω♯ ℓ`{.Agda} と同値な小さな型である。
<!--/-->

```agda
presentation : (Ω♯Resizing ℓ → (v : V♯) → isEssSmall (Mem v))
             × (((v : V♯) → isEssSmall (Mem v)) → Ω♯Resizing ℓ)
presentation = (λ Ω♯r → V.Presentation.small Ω♯r)
             , λ sm → sm TwoElement.two .fst , compEquiv (sm TwoElement.two .snd) TwoElement.Mem-two≃Ω♯
```

<!--en-->
## The lift

The lift supplies the four remaining axioms, each from the assumption it consumes: union and power set from Ω♯-resizing, separation for every formula from stable resizing, and replacement from the description principle. The module `Lift₀`{.Agda} takes an instance `Ω♯r`{.Agda} of Ω♯-resizing and proves the first two.
<!--zh-->
## 提升

提升提供其余四条公理，每条都取自它所消耗的假设：并与幂集取自 Ω♯ 降级，对任意公式的分离取自稳定命题降级，替换取自描述原理。模块 `Lift₀`{.Agda} 以 Ω♯ 降级的实例 `Ω♯r`{.Agda} 为参数，证明前两条。
<!--ja-->
## 持ち上げ

持ち上げは残りの四つの公理を、それぞれが消費する仮定から与える。和集合と冪集合は Ω♯ リサイズから、任意の論理式による分出は安定命題リサイズから、置換は記述原理から得る。モジュール `Lift₀`{.Agda} は Ω♯ リサイズの実例 `Ω♯r`{.Agda} を引数にとり、最初の二つを証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lift₀ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The chapter on set constructions provides the union `⋃_`{.Agda} and the power set `𝒫V`{.Agda}, with membership laws stated for the membership `_∈ᵗ_`{.Agda} of the hierarchy chapter.
<!--zh-->
集合构造一章提供并 `⋃_`{.Agda} 与幂集 `𝒫V`{.Agda}，其成员关系规律对累积层级一章的成员关系 `_∈ᵗ_`{.Agda} 陈述。
<!--ja-->
集合の構成の章は、和集合 `⋃_`{.Agda} と冪集合 `𝒫V`{.Agda} を与え、その帰属の法則は累積階層の章の帰属 `_∈ᵗ_`{.Agda} について述べられている。
<!--/-->

```agda
  open import V.Constructions {ℓ} Ω♯r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )
```

<!--en-->
**Lemma** (`unionZ`{.Agda}) The union `⋃ a`{.Agda} realizes the class of elements that belong to some member of `a`{.Agda}, with the existence of the stable reading. Let `x`{.Agda} belong to the union. By `⋃→`{.Agda} it belongs to some member of `a`{.Agda}, in the sense of the sheaf existential; `∈←`{.Agda} makes the two memberships stable, and `∥∥♯→¬¬`{.Agda} passes to the double negation. Conversely, membership in the union is stable, so it suffices to refute a refutation `k`{.Agda} of it. Under the double negation we may assume a member of `a`{.Agda} that contains `x`{.Agda}, and `⋃←`{.Agda} puts `x`{.Agda} in the union, against `k`{.Agda}.
<!--zh-->
**引理** (`unionZ`{.Agda}) 并 `⋃ a`{.Agda} 实现「属于 `a`{.Agda} 的某个元素」的元素所成的类，其中的存在取稳定读法的意义。设 `x`{.Agda} 属于并。由 `⋃→`{.Agda}，在层化存在量化的意义下 `x`{.Agda} 属于 `a`{.Agda} 的某个元素；`∈←`{.Agda} 把这两个成员关系变成稳定的，`∥∥♯→¬¬`{.Agda} 再过渡到双重否定。反过来，属于并的成员关系是稳定的，所以只需反驳它的一个反驳 `k`{.Agda}。在双重否定之下可以假设 `a`{.Agda} 有一个包含 `x`{.Agda} 的元素，而 `⋃←`{.Agda} 把 `x`{.Agda} 放进并中，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`unionZ`{.Agda}) 和集合 `⋃ a`{.Agda} は、安定な読み方の存在の意味で `a`{.Agda} のある要素に属する元のクラスを実現する。`x`{.Agda} が和集合に属するとする。`⋃→`{.Agda} により、`x`{.Agda} は層化存在量化の意味で `a`{.Agda} のある要素に属する。`∈←`{.Agda} がその二つの帰属を安定なものにし、`∥∥♯→¬¬`{.Agda} が二重否定へ移る。逆に、和集合への帰属は安定なので、その反駁 `k`{.Agda} を反駁すればよい。二重否定のもとでは `x`{.Agda} を含む `a`{.Agda} の要素を仮定してよく、`⋃←`{.Agda} が `x`{.Agda} を和集合に入れて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
  unionZ : Union
  unionZ a = realize _ (⋃ a)
    (λ x m → ∥∥♯→¬¬ (map♯ (λ u → u .fst , ∈← (u .snd .fst) , ∈← (u .snd .snd)) (⋃→ m)))
    (λ x nn → stable∈ x (⋃ a) λ k → nn (λ u →
       k (⋃← ∣ u .fst , ∈→ (u .snd .fst) , ∈→ (u .snd .snd) ∣♯)))
```

<!--en-->
**Lemma** (`powerZ`{.Agda}) The set `𝒫V a`{.Agda} realizes the class of subsets of `a`{.Agda} in the stable reading (`Model._⊆ˢ_`{.Agda}). A proof of such an inclusion is a function from the stable members of a set to stable members of `a`{.Agda}. The laws `power→`{.Agda} and `power←`{.Agda} relate membership in `𝒫V a`{.Agda} to an inclusion between memberships of the hierarchy chapter, and `∈→`{.Agda} and `∈←`{.Agda} convert each membership.
<!--zh-->
**引理** (`powerZ`{.Agda}) 集合 `𝒫V a`{.Agda} 实现稳定读法中 `a`{.Agda} 的子集所成的类 (`Model._⊆ˢ_`{.Agda})，这个类的证明是从某个集合的稳定元素到 `a`{.Agda} 的稳定元素的函数。规律 `power→`{.Agda} 与 `power←`{.Agda} 把属于 `𝒫V a`{.Agda} 的成员关系与累积层级一章的成员关系之间的包含联系起来，`∈→`{.Agda} 与 `∈←`{.Agda} 转换每个成员关系。
<!--ja-->
**補題** (`powerZ`{.Agda}) 集合 `𝒫V a`{.Agda} は、安定な読み方での `a`{.Agda} の部分集合のクラス (`Model._⊆ˢ_`{.Agda}) を実現する。このクラスの証明は、ある集合の安定な要素から `a`{.Agda} の安定な要素への関数である。法則 `power→`{.Agda} と `power←`{.Agda} は、`𝒫V a`{.Agda} への帰属を累積階層の章の帰属の間の包含に結びつけ、`∈→`{.Agda} と `∈←`{.Agda} が各帰属を変換する。
<!--/-->

```agda
  powerZ : PowerSet
  powerZ a = realize _ (𝒫V a)
    (λ x m z k → ∈← (power→ m z (∈→ k)))
    (λ x h → power← λ z k → ∈→ (h z (∈← k)))
```

</div>
</details>

<!--en-->
**Lemma** (`separationStableResizing`{.Agda}) Stable resizing gives separation for every formula. A formula may have unbounded quantifiers, so its truth value need not have a small copy for free. That truth value lies in `Ω♯ (ℓ-suc ℓ)`{.Agda}, so it is null at its own level, which is exactly the hypothesis of stable resizing; the copy then gives separation by `separationBy`{.Agda}. No presentation is used, so Ω♯-resizing is not needed.
<!--zh-->
**引理** (`separationStableResizing`{.Agda}) 稳定命题降级给出对任意公式的分离。公式可以带有无界量词，所以它的真值未必免费地有小副本。这个真值属于 `Ω♯ (ℓ-suc ℓ)`{.Agda}，因而在自身等级上是零化的，这恰好是稳定命题降级的前提；得到的副本再经 `separationBy`{.Agda} 给出分离。这里不使用任何呈现，所以不需要 Ω♯ 降级。
<!--ja-->
**補題** (`separationStableResizing`{.Agda}) 安定命題リサイズは任意の論理式による分出を与える。論理式は有界でない量化子をもちうるので、その真理値が無償で小さな複製をもつとは限らない。その真理値は `Ω♯ (ℓ-suc ℓ)`{.Agda} に属するので自分のレベルで零化的であり、これはちょうど安定命題リサイズの仮定である。得られた複製から `separationBy`{.Agda} が分出を与える。提示は使わないので、Ω♯ リサイズは要らない。
<!--/-->

```agda
separationStableResizing : StableResizing ℓ → Separation
separationStableResizing sr a φ = separationBy a φ λ x → sr (((x ∷ []) ⊨̄ φ) .fst) (((x ∷ []) ⊨̄ φ) .snd)
```

<!--en-->
Replacement states its hypothesis as a truth value: each member of `a`{.Agda} has exactly one value, a unique existence in the stable reading. The proof has two steps. With the values given as data, the image exists with no assumption (`replacementZ`{.Agda} below). Turning the hypothesis into such data extracts a set described uniquely up to double negation, which is what the description principle provides (`describe`{.Agda}).

The image is built by `elimProp`{.Agda} on the domain. At a glued domain, the image is glued from the images of the parts, and for this the type of realizers of a class must be null.

**Lemma** (`nullSetOf`{.Agda}) For every class `Q`{.Agda} valued in `Ω♯ (ℓ-suc ℓ)`{.Agda}, the type `SetOf Q`{.Agda} of its realizers, a proposition by `setOf-unique`{.Agda} and `extensionalZ`{.Agda}, is null at level `ℓ`{.Agda}. Let an irrefutable proposition `P`{.Agda} and a family `f`{.Agda} of realizers over its proofs be given. We construct a realizer `v`{.Agda} together with its specification `spec`{.Agda}.
<!--zh-->
替换把它的前提陈述为真值：`a`{.Agda} 的每个元素恰有一个值，这是稳定读法中的唯一存在。证明分两步。当值作为数据给出时，像无需任何假设就存在 (下面的 `replacementZ`{.Agda})。把前提变成这样的数据，就是取出一个在双重否定意义下被唯一刻画的集合，而这正是描述原理所提供的 (`describe`{.Agda})。

像由对定义域的 `elimProp`{.Agda} 构造。在粘合的定义域处，像由各部分的像粘合而成，为此一个类的实现者所成的类型必须是零化的。

**引理** (`nullSetOf`{.Agda}) 对每个取值于 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的类 `Q`{.Agda}，它的实现者所成的类型 `SetOf Q`{.Agda} 在等级 `ℓ`{.Agda} 上是零化的；由 `setOf-unique`{.Agda} 与 `extensionalZ`{.Agda}，这个类型是命题。给定不可反驳命题 `P`{.Agda}，以及由它的证明索引的实现者族 `f`{.Agda}。我们构造实现者 `v`{.Agda} 及其规格 `spec`{.Agda}。
<!--ja-->
置換は仮定を真理値として述べる。`a`{.Agda} の各要素はちょうど一つの値をもつ、という安定な読み方の一意存在である。証明は二段階からなる。値がデータとして与えられれば、像は仮定なしに存在する (下の `replacementZ`{.Agda})。仮定をそのようなデータに変えることは、二重否定の意味で一意に記述される集合を取り出すことであり、それを与えるのが記述原理である (`describe`{.Agda})。

像は定義域についての `elimProp`{.Agda} で作る。貼り合わせた定義域では、像は各部分の像から貼り合わせられ、そのためにはクラスの実現者の型が零化的でなければならない。

**補題** (`nullSetOf`{.Agda}) `Ω♯ (ℓ-suc ℓ)`{.Agda} に値をとる任意のクラス `Q`{.Agda} について、その実現者の型 `SetOf Q`{.Agda} はレベル `ℓ`{.Agda} で零化的である。この型は `setOf-unique`{.Agda} と `extensionalZ`{.Agda} により命題である。反論不能な命題 `P`{.Agda} と、その証明で添字づけられた実現者の族 `f`{.Agda} が与えられたとする。実現者 `v`{.Agda} とその仕様 `spec`{.Agda} を構成する。
<!--/-->

```agda
nullSetOf : (Q : S → Ω♯ (ℓ-suc ℓ)) → isNull ℓ (SetOf Q , λ u v → setOf-unique extensionalZ Q u .snd v)
nullSetOf Q P d f = v , spec
  where
```

<!--en-->
For each proof `p`{.Agda}, the set `g p`{.Agda} is the realizer that `f p`{.Agda} provides.
<!--zh-->
对每个证明 `p`{.Agda}，集合 `g p`{.Agda} 是 `f p`{.Agda} 所提供的实现者。
<!--ja-->
各証明 `p`{.Agda} に対し、集合 `g p`{.Agda} は `f p`{.Agda} が与える実現者である。
<!--/-->

```agda
  g : ⟨ P ⟩ → V♯
  g p = f p .fst
```

<!--en-->
These sets glue along the irrefutable proposition `P`{.Agda}, because the hierarchy is a sheaf at level `ℓ`{.Agda} (`isSheafV♯`{.Agda}).
<!--zh-->
累积层级是等级 `ℓ`{.Agda} 上的[层]{.term-ref #sheaf} (`isSheafV♯`{.Agda})，所以这些集合沿不可反驳命题 `P`{.Agda} 粘合。
<!--ja-->
階層はレベル `ℓ`{.Agda} で層であるから (`isSheafV♯`{.Agda})、これらの集合は反論不能な命題 `P`{.Agda} に沿って貼り合わされる。
<!--/-->

```agda
  v : V♯
  v = glueSheaf isSheafV♯ P d g
```

<!--en-->
Under a proof `p`{.Agda}, the glued set equals `g p`{.Agda} by `glueSheaf-β`{.Agda}, and `g p`{.Agda} realizes `Q`{.Agda}; so the truth values `x ∈ˢ v`{.Agda} and `Q x`{.Agda} are equal under each proof of `P`{.Agda}.
<!--zh-->
在证明 `p`{.Agda} 之下，粘合所得的集合由 `glueSheaf-β`{.Agda} 等于 `g p`{.Agda}，而 `g p`{.Agda} 实现 `Q`{.Agda}；所以在 `P`{.Agda} 的每个证明之下，真值 `x ∈ˢ v`{.Agda} 与 `Q x`{.Agda} 相等。
<!--ja-->
証明 `p`{.Agda} のもとでは、貼り合わせた集合は `glueSheaf-β`{.Agda} により `g p`{.Agda} に等しく、`g p`{.Agda} は `Q`{.Agda} を実現する。したがって `P`{.Agda} の各証明のもとで、真理値 `x ∈ˢ v`{.Agda} と `Q x`{.Agda} は等しい。
<!--/-->

```agda
  path : (x : S) (p : ⟨ P ⟩) → (x ∈ˢ v) ≡ Q x
  path x p = cong (x ∈ˢ_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x
```

<!--en-->
It remains to remove the hypothesis `p`{.Agda}. Both truth values lie in `Ω♯ (ℓ-suc ℓ)`{.Agda}, so they are null at their own level and, by `lowerNull`{.Agda}, at level `ℓ`{.Agda}. Each implication between them therefore holds as soon as it holds under every proof of `P`{.Agda}, where the path transports it, and `Ω♯≡`{.Agda} combines the two implications.
<!--zh-->
接下来要去掉前提 `p`{.Agda}。两个真值都属于 `Ω♯ (ℓ-suc ℓ)`{.Agda}，所以它们在自身等级上是零化的，由 `lowerNull`{.Agda} 在等级 `ℓ`{.Agda} 上也是零化的。因此它们之间的每个蕴涵，只要在 `P`{.Agda} 的每个证明之下成立就成立，而在那里路径负责传输；`Ω♯≡`{.Agda} 再把两个蕴涵合在一起。
<!--ja-->
残るのは仮定 `p`{.Agda} を取り除くことである。二つの真理値はどちらも `Ω♯ (ℓ-suc ℓ)`{.Agda} に属するので、自分のレベルで零化的であり、`lowerNull`{.Agda} によりレベル `ℓ`{.Agda} でも零化的である。したがってその間の各含意は、`P`{.Agda} の各証明のもとで成り立てば成り立ち、そこではパスが輸送を担う。`Ω♯≡`{.Agda} が二つの含意をまとめる。
<!--/-->

```agda
  spec : (x : S) → (x ∈ˢ v) ≡ Q x
  spec x = Ω♯≡ (λ m → lowerNull (Q x .fst) (Q x .snd) P d λ p → subst ⟨_⟩♯ (path x p) m)
               (λ q → lowerNull ((x ∈ˢ v) .fst) ((x ∈ˢ v) .snd) P d λ p → subst ⟨_⟩♯ (sym (path x p)) q)
```

<!--en-->
The statement of replacement fixes a formula `φ`{.Agda} with two free variables, `y`{.Agda} for the value and `x`{.Agda} for the argument. If `φ`{.Agda} defines a function on the members of a set `a`{.Agda}, the image is the set of its values. The anonymous module below fixes `φ`{.Agda}.
<!--zh-->
替换的陈述固定一个带两个自由变元的公式 `φ`{.Agda}，其中 `y`{.Agda} 表示值，`x`{.Agda} 表示自变量。若 `φ`{.Agda} 在集合 `a`{.Agda} 的元素上定义了一个函数，则像就是它的值所成的集合。下面的匿名模块固定 `φ`{.Agda}。
<!--ja-->
置換の主張は、二つの自由変数をもつ論理式 `φ`{.Agda} を固定する。`y`{.Agda} は値、`x`{.Agda} は引数である。`φ`{.Agda} が集合 `a`{.Agda} の要素の上の関数を定めるなら、像はその値の集合である。下の無名モジュールが `φ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : Formula S 2) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The class of the image, `Img a y`{.Agda}, says that some member `x`{.Agda} of `a`{.Agda} satisfies `φ`{.Agda} at the value `y`{.Agda} and the argument `x`{.Agda}, with the existence of the stable reading. It is the class in the conclusion of the axiom.
<!--zh-->
像的类 `Img a y`{.Agda} 说：在稳定读法的存在意义下，`a`{.Agda} 的某个元素 `x`{.Agda} 使 `φ`{.Agda} 在值 `y`{.Agda} 与自变量 `x`{.Agda} 处成立。它就是公理结论中的类。
<!--ja-->
像のクラス `Img a y`{.Agda} は、安定な読み方の存在の意味で、`a`{.Agda} のある要素 `x`{.Agda} について `φ`{.Agda} が値 `y`{.Agda} と引数 `x`{.Agda} で成り立つことを述べる。これが公理の結論に現れるクラスである。
<!--/-->

```agda
  private
    Img : S → S → Ω♯ (ℓ-suc ℓ)
    Img a y = T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨̄ φ)) ]
```

<!--en-->
The data form of the hypothesis says that `φ`{.Agda} is functional on `a`{.Agda}: each stable member `x`{.Agda} has a contractible type of values `y`{.Agda} with `φ`{.Agda}. We call this type `Fun a`{.Agda}.
<!--zh-->
前提的数据形式说 `φ`{.Agda} 在 `a`{.Agda} 上是函数式的：每个稳定元素 `x`{.Agda} 都有一个可缩的类型，由使 `φ`{.Agda} 成立的值 `y`{.Agda} 组成。我们把这个类型记作 `Fun a`{.Agda}。
<!--ja-->
仮定のデータの形は、`φ`{.Agda} が `a`{.Agda} の上で関数的であること、すなわち各安定な要素 `x`{.Agda} について `φ`{.Agda} を満たす値 `y`{.Agda} の型が可縮であることを述べる。この型を `Fun a`{.Agda} と書く。
<!--/-->

```agda
    Fun : S → Type (ℓ-suc ℓ)
    Fun a = (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨̄ φ ⟩♯)
```

<!--en-->
For a fixed `a`{.Agda}, the proposition `Goal a`{.Agda} says that functionality on `a`{.Agda} gives a unique realizer of the image. It is a proposition because contractibility is one (`isPropIsContr`{.Agda}).
<!--zh-->
对固定的 `a`{.Agda}，命题 `Goal a`{.Agda} 说：在 `a`{.Agda} 上的函数性给出像的唯一实现者。它是命题，因为可缩性是命题 (`isPropIsContr`{.Agda})。
<!--ja-->
固定した `a`{.Agda} に対し、命題 `Goal a`{.Agda} は、`a`{.Agda} の上の関数性が像の一意な実現者を与えることを述べる。可縮であることが命題なので (`isPropIsContr`{.Agda})、これは命題である。
<!--/-->

```agda
    Goal : S → hProp (ℓ-suc (ℓ-suc ℓ))
    Goal a = (Fun a → isContr (SetOf (Img a))) , isPropΠ λ _ → isPropIsContr
```

<!--en-->
**Construction** (`settCase`{.Agda}) Consider first a set `sett X ix`{.Agda} with functionality `fc`{.Agda}. Its image is the set `image`{.Agda} below, and `realize`{.Agda} reduces the claim to the maps `out`{.Agda} and `inn`{.Agda} between membership in `image`{.Agda} and the class `Img a`{.Agda}.
<!--zh-->
**构造** (`settCase`{.Agda}) 先考虑集合 `sett X ix`{.Agda}，其函数性为 `fc`{.Agda}。它的像是下面的集合 `image`{.Agda}，而 `realize`{.Agda} 把断言化归为属于 `image`{.Agda} 的成员关系与类 `Img a`{.Agda} 之间的映射 `out`{.Agda} 与 `inn`{.Agda}。
<!--ja-->
**構成** (`settCase`{.Agda}) まず、関数性 `fc`{.Agda} をもつ集合 `sett X ix`{.Agda} を考える。その像は下の集合 `image`{.Agda} であり、`realize`{.Agda} が主張を、`image`{.Agda} への帰属とクラス `Img a`{.Agda} の間の写像 `out`{.Agda} と `inn`{.Agda} に帰着させる。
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
The value `F x`{.Agda} is the centre of the contractible type of values that `fc`{.Agda} gives at the stable member `ix x`{.Agda}.
<!--zh-->
值 `F x`{.Agda} 是 `fc`{.Agda} 在稳定元素 `ix x`{.Agda} 处给出的可缩值类型的中心。
<!--ja-->
値 `F x`{.Agda} は、`fc`{.Agda} が安定な要素 `ix x`{.Agda} で与える可縮な値の型の中心である。
<!--/-->

```agda
      F : X → S
      F x = fc (ix x) (∈← ∣ x , refl ∣♯) .fst .fst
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
**Lemma** (`out`{.Agda}) A member `y`{.Agda} of the image satisfies `Img a y`{.Agda}. Its membership is a sheaf existential of an index `x`{.Agda} with a path from `F x`{.Agda} to `y`{.Agda}. The witness is `ix x`{.Agda}, a stable member of `a`{.Agda}, and `φ`{.Agda} holds at `F x`{.Agda} by the definition of `F`{.Agda}, hence at `y`{.Agda} after transport along the path. Finally `∥∥♯→¬¬`{.Agda} passes from the sheaf existential to the double negation.
<!--zh-->
**引理** (`out`{.Agda}) 像的元素 `y`{.Agda} 满足 `Img a y`{.Agda}。它的成员关系是对索引 `x`{.Agda} 的层化存在量化，带有从 `F x`{.Agda} 到 `y`{.Agda} 的路径。见证是 `ix x`{.Agda}，它是 `a`{.Agda} 的稳定元素；由 `F`{.Agda} 的定义，`φ`{.Agda} 在 `F x`{.Agda} 处成立，沿路径传输后在 `y`{.Agda} 处成立。最后 `∥∥♯→¬¬`{.Agda} 从层化存在量化过渡到双重否定。
<!--ja-->
**補題** (`out`{.Agda}) 像の要素 `y`{.Agda} は `Img a y`{.Agda} を満たす。その帰属は、`F x`{.Agda} から `y`{.Agda} へのパスをもつ添字 `x`{.Agda} の層化存在量化である。証人は `a`{.Agda} の安定な要素 `ix x`{.Agda} であり、`F`{.Agda} の定義により `φ`{.Agda} は `F x`{.Agda} で成り立ち、パスに沿って輸送すれば `y`{.Agda} で成り立つ。最後に `∥∥♯→¬¬`{.Agda} が層化存在量化から二重否定へ移る。
<!--/-->

```agda
      out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
      out y m = ∥∥♯→¬¬ (map♯ (λ u → ix (u .fst) , ∈← ∣ u .fst , refl ∣♯
        , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨̄ φ ⟩♯) (u .snd)
                (fc (ix (u .fst)) (∈← ∣ u .fst , refl ∣♯) .fst .snd)) m)
```

<!--en-->
**Lemma** (`inn`{.Agda}) Conversely, suppose that `y`{.Agda} satisfies `Img a y`{.Agda}. Membership in the image is stable, so it suffices to refute a refutation `k`{.Agda} of it. Under the double negation we may assume a witness `w`{.Agda}: a stable member of `a`{.Agda} with `φ`{.Agda} at `y`{.Agda}. Its membership in `sett X ix`{.Agda}, read by `∈→`{.Agda}, is a sheaf existential of an index, which `absurd♯`{.Agda} eliminates into the contradiction.
<!--zh-->
**引理** (`inn`{.Agda}) 反过来，设 `y`{.Agda} 满足 `Img a y`{.Agda}。属于像的成员关系是稳定的，所以只需反驳它的一个反驳 `k`{.Agda}。在双重否定之下可以假设有见证 `w`{.Agda}：`a`{.Agda} 的一个稳定元素，使 `φ`{.Agda} 在 `y`{.Agda} 处成立。经 `∈→`{.Agda} 读出后，它属于 `sett X ix`{.Agda} 的成员关系是某个索引的层化存在量化，`absurd♯`{.Agda} 把它消去到矛盾。
<!--ja-->
**補題** (`inn`{.Agda}) 逆に、`y`{.Agda} が `Img a y`{.Agda} を満たすとする。像への帰属は安定なので、その反駁 `k`{.Agda} を反駁すればよい。二重否定のもとで証人 `w`{.Agda}、すなわち `y`{.Agda} で `φ`{.Agda} を成り立たせる `a`{.Agda} の安定な要素を仮定してよい。その `sett X ix`{.Agda} への帰属は、`∈→`{.Agda} で読むと添字の層化存在量化であり、`absurd♯`{.Agda} がそれを矛盾へ除去する。
<!--/-->

```agda
      inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
      inn y nn = stable∈ y image λ k → nn (λ w → absurd♯
```

<!--en-->
By the uniqueness of the value at `ix x`{.Agda}, `y`{.Agda} equals `F x`{.Agda}, so `x`{.Agda} is an index of `y`{.Agda} in the image, against `k`{.Agda}.
<!--zh-->
由 `ix x`{.Agda} 处的值唯一，`y`{.Agda} 等于 `F x`{.Agda}，所以 `x`{.Agda} 是 `y`{.Agda} 在像中的索引，与 `k`{.Agda} 矛盾。
<!--ja-->
`ix x`{.Agda} での値の一意性により `y`{.Agda} は `F x`{.Agda} に等しく、したがって `x`{.Agda} は像における `y`{.Agda} の添字であり、`k`{.Agda} と矛盾する。
<!--/-->

```agda
          (λ u → k ∣ u .fst
               , cong (λ p → p .fst)
                   (fc (ix (u .fst)) (∈← ∣ u .fst , refl ∣♯) .snd
                     (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨̄ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
```

<!--en-->
The index comes from the stable membership of the witness in `a`{.Agda}.
<!--zh-->
索引来自见证属于 `a`{.Agda} 的稳定成员关系。
<!--ja-->
添字は、証人の `a`{.Agda} への安定な帰属から得られる。
<!--/-->

```agda
          (∈→ (w .snd .fst)))
```

<!--en-->
**Construction** (`glueCase`{.Agda}) Consider next a glued set `glue P d h`{.Agda}, where `P`{.Agda} is irrefutable and `Goal (h p)`{.Agda} holds for each proof `p`{.Agda}.
<!--zh-->
**构造** (`glueCase`{.Agda}) 再考虑粘合集合 `glue P d h`{.Agda}，其中 `P`{.Agda} 不可反驳，且对每个证明 `p`{.Agda} 都有 `Goal (h p)`{.Agda}。
<!--ja-->
**構成** (`glueCase`{.Agda}) 次に、貼り合わせた集合 `glue P d h`{.Agda} を考える。ここで `P`{.Agda} は反論不能であり、各証明 `p`{.Agda} について `Goal (h p)`{.Agda} が成り立つ。
<!--/-->

```agda
    glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ Goal (h p) ⟩) → ⟨ Goal (glue P d h) ⟩
```

<!--en-->
By the gluing law, a stable member of `h p`{.Agda} is a stable member of the glued set. So `φ`{.Agda} is functional on `h p`{.Agda}, and the induction hypothesis gives a realizer of its image. Transported along the gluing laws, these realizers glue along `P`{.Agda} by `nullSetOf`{.Agda}, and `setOf-unique`{.Agda} shows that the result is unique.
<!--zh-->
由粘合律，`h p`{.Agda} 的稳定元素是粘合集合的稳定元素，所以 `φ`{.Agda} 在 `h p`{.Agda} 上是函数式的，归纳假设给出它的像的一个实现者。这些实现者沿粘合律传输后，由 `nullSetOf`{.Agda} 沿 `P`{.Agda} 粘合，而 `setOf-unique`{.Agda} 说明结果是唯一的。
<!--ja-->
貼り合わせの法則により `h p`{.Agda} の安定な要素は貼り合わせた集合の安定な要素なので、`φ`{.Agda} は `h p`{.Agda} の上で関数的であり、帰納法の仮定がその像の実現者を与える。これらの実現者を貼り合わせの法則に沿って輸送すると、`nullSetOf`{.Agda} により `P`{.Agda} に沿って貼り合わされ、`setOf-unique`{.Agda} が結果の一意性を示す。
<!--/-->

```agda
    glueCase P d h ih fc = setOf-unique extensionalZ (Img (glue P d h))
      (nullSetOf (Img (glue P d h)) P d λ p →
        subst (λ a → SetOf (Img a)) (sym (glue-β P d h p))
          (ih p (λ x m → fc x (subst (λ a → ⟨ x ∈ˢ a ⟩♯) (sym (glue-β P d h p)) m)) .fst))
```

<!--en-->
**Lemma** (`replacementZ`{.Agda}) Replacement with the values given as data holds for every set `a`{.Agda}, with no assumption. The claim `Goal a`{.Agda} is a proposition, so `elimProp`{.Agda} reduces it to the two cases `settCase`{.Agda} and `glueCase`{.Agda}.
<!--zh-->
**引理** (`replacementZ`{.Agda}) 值作为数据给出的替换对每个集合 `a`{.Agda} 成立，无需任何假设。断言 `Goal a`{.Agda} 是命题，所以 `elimProp`{.Agda} 把它化归为 `settCase`{.Agda} 与 `glueCase`{.Agda} 两种情形。
<!--ja-->
**補題** (`replacementZ`{.Agda}) 値をデータとして与える置換は、仮定なしにすべての集合 `a`{.Agda} で成り立つ。主張 `Goal a`{.Agda} は命題なので、`elimProp`{.Agda} がそれを二つの場合 `settCase`{.Agda} と `glueCase`{.Agda} に帰着させる。
<!--/-->

```agda
  replacementZ : (a : S) → Fun a → isContr (SetOf (Img a))
  replacementZ = elimProp (λ a → Goal a .snd) (λ X ix _ → settCase X ix) glueCase
```

</div>
</details>

<!--en-->
**Construction** (`liftV`{.Agda}) The lift takes exactly what it consumes. Union and power set take Ω♯-resizing `Ω♯r`{.Agda}, and separation takes stable resizing `sr`{.Agda}.
<!--zh-->
**构造** (`liftV`{.Agda}) 提升恰好取用它所消耗的东西。并与幂集取 Ω♯ 降级 `Ω♯r`{.Agda}，分离取稳定命题降级 `sr`{.Agda}。
<!--ja-->
**構成** (`liftV`{.Agda}) 持ち上げは消費するものだけをとる。和集合と冪集合は Ω♯ リサイズ `Ω♯r`{.Agda} を、分出は安定命題リサイズ `sr`{.Agda} をとる。
<!--/-->

```agda
liftV : Description ℓ → StableResizing ℓ → Ω♯Resizing ℓ → ZFLift
liftV ds sr Ω♯r = record
  { hasUnion       = Lift₀.unionZ Ω♯r
  ; hasSeparation  = separationStableResizing sr
```

<!--en-->
Replacement takes the description principle `ds`{.Agda}. The lemma `replacement-from-data`{.Agda} of `FOL.ZFModel`{.Agda} turns the data form `replacementZ`{.Agda} into the axiom. It needs two facts: the truth values extract unique witnesses, which is `describe ds`{.Agda}, and a stable equality gives a path, which is `≈→`{.Agda}.
<!--zh-->
替换取描述原理 `ds`{.Agda}。`FOL.ZFModel`{.Agda} 的引理 `replacement-from-data`{.Agda} 在两个条件下把数据形式 `replacementZ`{.Agda} 变成公理：真值能取出唯一的见证，这就是 `describe ds`{.Agda}；稳定的相等给出路径，这就是 `≈→`{.Agda}。
<!--ja-->
置換は記述原理 `ds`{.Agda} をとる。`FOL.ZFModel`{.Agda} の補題 `replacement-from-data`{.Agda} は、真理値が一意な証人を取り出せること (`describe ds`{.Agda}) と、安定な相等がパスを与えること (`≈→`{.Agda}) のもとで、データの形 `replacementZ`{.Agda} を公理に変える。
<!--/-->

```agda
  ; hasReplacement = replacement-from-data (describe ds) ≈→ (λ a φ → replacementZ φ a)
  ; hasPower       = Lift₀.powerZ Ω♯r }
```

<!--en-->
**Theorem** (`V⊨ZF`{.Agda}) Under the description principle and Ω♯-resizing, the cumulative hierarchy is a model of ZF. It is the weak model `V⊨ZF₀`{.Agda} assembled with the lift, and the lift receives stable resizing from the description principle (`Description→StableResizing`{.Agda}).
<!--zh-->
**定理** (`V⊨ZF`{.Agda}) 在描述原理与 Ω♯ 降级之下，累积层级是 ZF 的模型。它是弱模型 `V⊨ZF₀`{.Agda} 与提升的合成，而提升所需的稳定命题降级来自描述原理 (`Description→StableResizing`{.Agda})。
<!--ja-->
**定理** (`V⊨ZF`{.Agda}) 記述原理と Ω♯ リサイズのもとで、累積階層は ZF のモデルである。それは弱いモデル `V⊨ZF₀`{.Agda} と持ち上げを組み上げたものであり、持ち上げは安定命題リサイズを記述原理から受け取る (`Description→StableResizing`{.Agda})。
<!--/-->

```agda
V⊨ZF : Description ℓ → Ω♯Resizing ℓ → isZFModel
V⊨ZF ds Ω♯r = assemble V⊨ZF₀ (liftV ds (Description→StableResizing ds) Ω♯r)
```

<!--en-->
## Recap

The cumulative hierarchy, read in the stable reading through `𝒮̄ᵥ`{.Agda}, is a model of ZF. Every existence axiom is proved through `realize`{.Agda}: a candidate set and maps in both directions between its members and the class. With no assumption, `extensionalZ`{.Agda}, `foundationZ`{.Agda}, `emptyZ`{.Agda}, `pairZ`{.Agda}, the numeral laws and `infinityZ`{.Agda} hold. So does `separationΔ₀`{.Agda}, because the truth value of a `Δ₀`{.Agda} formula has a small copy (`Δ₀-small`{.Agda}) and the strong form and the stable reading agree on such formulas (`agreeΔ₀`{.Agda}). Together these form the weak model `V⊨ZF₀`{.Agda}. The theorem `presentation`{.Agda} shows that Ω♯-resizing is exactly the statement that every set has an essentially small type of members. The lift `liftV`{.Agda} takes union and power set from Ω♯-resizing, separation for every formula from stable resizing, and replacement from the description principle, and `V⊨ZF`{.Agda} assembles the two records. The ledger of the theorem, read off the two records:

| Axiom | Consumes | Supplied by |
| --- | --- | --- |
| extensionality | none | `extensionalZ`{.Agda} |
| foundation | none | `foundationZ`{.Agda} |
| empty set | none | `emptyZ`{.Agda} |
| pairing | none | `pairZ`{.Agda} |
| separation by `Δ₀`{.Agda} formulas | none | `separationΔ₀`{.Agda} |
| infinity | none | `infinityZ`{.Agda} |
| union | Ω♯-resizing | `Lift₀.unionZ`{.Agda} |
| power set | Ω♯-resizing | `Lift₀.powerZ`{.Agda} |
| separation for every formula | stable resizing | `separationStableResizing`{.Agda} |
| replacement | the description principle | `replacement-from-data`{.Agda} with `describe`{.Agda} |
: Which assumption each axiom of ZF consumes in the cumulative hierarchy

Two statements consume nothing and stand beside the records rather than in the ledger: separation by small conditions, `separationZ₀`{.Agda}, because the records state their axioms for every family of truth values, and replacement with the values given as data, `replacementZ`{.Agda}, because the axiom states its hypothesis as a truth value. Stable resizing is not a separate assumption of `V⊨ZF`{.Agda}, since the description principle implies it. Thus the hierarchy is a model of ZF under the two assumptions of the book. The ledger answers the opening question axiom by axiom: six axioms need no assumption, union and power set consume Ω♯-resizing, separation for every formula consumes stable resizing, and replacement consumes the description principle.

The next chapter collects the subsets of a set that a first-order formula defines with parameters from the set, and shows that they again form a set.
<!--zh-->
## 小结

在稳定读法中经 `𝒮̄ᵥ`{.Agda} 读出的累积层级是 ZF 的模型。每条存在性公理都借 `realize`{.Agda} 证明：给出一个候选集合，以及它的元素与类之间两个方向的映射。无需任何假设，`extensionalZ`{.Agda}、`foundationZ`{.Agda}、`emptyZ`{.Agda}、`pairZ`{.Agda}、数码的规律与 `infinityZ`{.Agda} 都成立。`separationΔ₀`{.Agda} 也成立，因为 `Δ₀`{.Agda} 公式的真值有小副本 (`Δ₀-small`{.Agda})，而且强形式与稳定读法在这种公式上一致 (`agreeΔ₀`{.Agda})。它们一起构成弱模型 `V⊨ZF₀`{.Agda}。定理 `presentation`{.Agda} 说明，Ω♯ 降级恰好就是「每个集合都有本质上小的元素类型」这一陈述。提升 `liftV`{.Agda} 由 Ω♯ 降级得到并与幂集，由稳定命题降级得到对任意公式的分离，由描述原理得到替换；`V⊨ZF`{.Agda} 把两个记录合成。从这两个记录读出的该定理的账目如下：

| 公理 | 消耗 | 提供者 |
| --- | --- | --- |
| 外延 | 无 | `extensionalZ`{.Agda} |
| 基础 | 无 | `foundationZ`{.Agda} |
| 空集 | 无 | `emptyZ`{.Agda} |
| 配对 | 无 | `pairZ`{.Agda} |
| 按 `Δ₀`{.Agda} 公式分离 | 无 | `separationΔ₀`{.Agda} |
| 无穷 | 无 | `infinityZ`{.Agda} |
| 并 | Ω♯ 降级 | `Lift₀.unionZ`{.Agda} |
| 幂集 | Ω♯ 降级 | `Lift₀.powerZ`{.Agda} |
| 对任意公式分离 | 稳定命题降级 | `separationStableResizing`{.Agda} |
| 替换 | 描述原理 | 配合 `describe`{.Agda} 的 `replacement-from-data`{.Agda} |
: 在累积层级中，ZF 的每条公理消耗哪一条假设

有两个陈述什么也不消耗，它们位于两个记录之外，而不是账目中的行：按小条件的分离 `separationZ₀`{.Agda}，因为记录对任意真值族陈述它们的公理；以及值作为数据给出的替换 `replacementZ`{.Agda}，因为公理把它的前提陈述为真值。稳定命题降级不是 `V⊨ZF`{.Agda} 的单独假设，因为描述原理蕴涵它。因此，在本书的两个假设之下层级是 ZF 的模型，而账目逐条回答了开头的问题：六条公理无需任何假设，并与幂集消耗 Ω♯ 降级，对任意公式的分离消耗稳定命题降级，替换消耗描述原理。

下一章收集集合中能由一阶公式以该集合的元素为参数定义的子集，并证明它们又构成一个集合。
<!--ja-->
## まとめ

安定な読み方で `𝒮̄ᵥ`{.Agda} を通して読んだ累積階層は、ZF のモデルである。存在の公理はどれも `realize`{.Agda} によって証明される。候補の集合と、その要素とクラスの間の両方向の写像を与えればよい。仮定なしに、`extensionalZ`{.Agda}、`foundationZ`{.Agda}、`emptyZ`{.Agda}、`pairZ`{.Agda}、数項の法則、`infinityZ`{.Agda} が成り立つ。`separationΔ₀`{.Agda} も成り立つ。`Δ₀`{.Agda} の論理式の真理値は小さな複製をもち (`Δ₀-small`{.Agda})、そのような論理式では強い形と安定な読み方が一致するからである (`agreeΔ₀`{.Agda})。これらが合わさって弱いモデル `V⊨ZF₀`{.Agda} をなす。定理 `presentation`{.Agda} は、Ω♯ リサイズが「すべての集合が本質的に小さな要素の型をもつ」という主張にほかならないことを示す。持ち上げ `liftV`{.Agda} は、和集合と冪集合を Ω♯ リサイズから、任意の論理式による分出を安定命題リサイズから、置換を記述原理から得て、`V⊨ZF`{.Agda} が二つのレコードを組み上げる。二つのレコードから読み取れる、この定理の帳簿は次のとおりである。

| 公理 | 消費するもの | 供給するもの |
| --- | --- | --- |
| 外延性 | なし | `extensionalZ`{.Agda} |
| 基礎 | なし | `foundationZ`{.Agda} |
| 空集合 | なし | `emptyZ`{.Agda} |
| 対 | なし | `pairZ`{.Agda} |
| `Δ₀`{.Agda} の論理式による分出 | なし | `separationΔ₀`{.Agda} |
| 無限 | なし | `infinityZ`{.Agda} |
| 和集合 | Ω♯ リサイズ | `Lift₀.unionZ`{.Agda} |
| 冪集合 | Ω♯ リサイズ | `Lift₀.powerZ`{.Agda} |
| 任意の論理式による分出 | 安定命題リサイズ | `separationStableResizing`{.Agda} |
| 置換 | 記述原理 | `describe`{.Agda} を伴う `replacement-from-data`{.Agda} |
: 累積階層において、ZF の各公理がどの仮定を消費するか

二つの言明は何も消費せず、帳簿の行ではなくレコードとは別に立つ。小さな条件による分出 `separationZ₀`{.Agda} は、レコードが公理を任意の真理値の族について述べるからであり、値をデータとして与える置換 `replacementZ`{.Agda} は、公理が仮定を真理値として述べるからである。安定命題リサイズは `V⊨ZF`{.Agda} の独立した仮定ではない。記述原理がそれを導くからである。こうして階層は本書の二つの仮定のもとで ZF のモデルであり、帳簿は冒頭の問いに公理ごとに答える。六つの公理は仮定を要せず、和集合と冪集合は Ω♯ リサイズを、任意の論理式による分出は安定命題リサイズを、置換は記述原理を消費する。

次章では、集合の部分集合のうち、その集合の要素をパラメータとする一階の論理式で定義されるものを集め、それらがふたたび集合をなすことを示す。
<!--/-->
