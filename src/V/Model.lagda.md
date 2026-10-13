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
The cumulative hierarchy was built to be a universe of sets. Whether it is one is a question about the axioms of ZF, and in a book that assumes as little as possible it is also a question of price: which axioms hold for free, and which ones need which principle. This chapter proves that the cumulative hierarchy, read in the stable reading through the structure `Stable.𝒮ᵥ`{.Agda} of the chapter on the description principle, is a model of Zermelo-Fraenkel set theory under the description principle and Ω♯-resizing (`V⊨ZF`{.Agda}), and records, axiom by axiom, which assumption each axiom consumes. The weak model `V⊨ZF₀`{.Agda} needs no assumption: extensionality and foundation come from the hierarchy itself, the empty set, pairs and the numerals are given by explicit index types, and separation by `Δ₀`{.Agda} formulas uses the small copies of bounded formulas. Separation by small conditions holds as well, as a theorem beside the weak model. The lift `liftV`{.Agda} takes exactly what it consumes: union and power set from Ω♯-resizing, separation for all formulas from stable resizing, and replacement from the description principle. `V⊨ZF`{.Agda} assembles the two and obtains stable resizing from the description principle. The presentation theorem `presentation`{.Agda} shows that Ω♯-resizing is exactly the statement that every set has a small type of members. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
累积层级是为了成为集合的宇宙而构造的。它是否真是集合的宇宙，是关于 ZF 公理的问题；在一本尽量少作假设的书中，这也是关于代价的问题：哪些公理免费成立，哪些公理需要哪一条原理。本章证明，在稳定读法下经由描述原理一章的结构 `Stable.𝒮ᵥ`{.Agda} 阅读的累积层级，在描述原理与 Ω♯ 降级之下是 ZF 的模型 (`V⊨ZF`{.Agda})，并逐条公理记录每条公理消耗哪一条假设。弱模型 `V⊨ZF₀`{.Agda} 不需要任何假设：外延公理与基础公理来自[层级]{.term-ref #hierarchy}本身，空集、配对与数码由显式的索引类型给出，按 `Δ₀`{.Agda} 公式的分离使用有界公式的小副本。按小条件的分离也成立，它是弱模型之外的一条定理。提升 `liftV`{.Agda} 恰好取用它所消耗的东西：由 Ω♯ 降级得到并与幂集，由稳定命题降级得到对所有公式的分离，由描述原理得到替换。`V⊨ZF`{.Agda} 把两者合成，并由描述原理得到稳定命题降级。呈现定理 `presentation`{.Agda} 说明，Ω♯ 降级恰好就是「每个集合都有小的元素类型」这一陈述。本章以宇宙等级 `ℓ`{.Agda} 为参数。
<!--ja-->
累積階層は集合の宇宙となるように構成された。それが実際に集合の宇宙であるかは ZF の公理についての問いであり、仮定をできるだけ少なくする本書では、代価についての問いでもある。どの公理が無償で成り立ち、どの公理がどの原理を必要とするのか。本章は、記述原理の章の構造 `Stable.𝒮ᵥ`{.Agda} を通して安定な読み方で読んだ累積階層が、記述原理と Ω♯ リサイズのもとで ZF のモデルであること (`V⊨ZF`{.Agda}) を示し、各公理がどの仮定を消費するかを公理ごとに記録する。弱いモデル `V⊨ZF₀`{.Agda} は仮定を必要としない。外延性公理と基礎の公理は階層そのものから得られ、空集合、対、数項は明示的な添字型で与えられ、`Δ₀`{.Agda} の論理式による分出は有界な論理式の小さな複製を使う。小さな条件による分出も、弱いモデルとは別の定理として成り立つ。持ち上げ `liftV`{.Agda} は消費するものだけをとる。Ω♯ リサイズから和集合と冪集合を、安定命題リサイズからすべての論理式による分出を、記述原理から置換を得る。`V⊨ZF`{.Agda} は両者を組み上げ、安定命題リサイズを記述原理から得る。提示定理 `presentation`{.Agda} は、Ω♯ リサイズが、すべての集合が小さな要素の型をもつという主張にほかならないことを示す。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Model {ℓ : Level} where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; hProp♯; ⟨_⟩♯; glueSheaf; glueSheaf-β; ∥_∥♯[_]; ∣_∣♯; ∥∥♯→¬¬
        ; irrefutable♯; rec♯; map♯; null¬; absurd♯; Ω♯; Ω♯≡; module Connectives; decProp
        ; irrefutableDec )
open import Base.Resizing using ( StableResizing; Ω♯Resizing; isEssSmall; lowerNull; liftΩ♯ )
open import Base.InternalClassical
  using ( hasSize; isPropHasSize; nullHasSize; sizeBy; ∧̃-small; ∨̃-small; ⇒̃-small; ¬¬→∥∥♯₀; ¬¬♯; null→stableˢ )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; module TruthView )
open import FOL.Syntax using ( Term; con; var; Formula; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; _∈_; 𝒮ᵥ; extensionality; foundationV; elimProp
        ; isSheafV♯; Path♯; nullPath; Mem; locallySmall; ∈-small; ∈-smallNull; presented
        ; separate₀; separate₀→; separate₀← )
open import V.Description using ( Description; describe; Description→StableResizing )
import V.Presentation
```

<!--en-->
## The setting

The model is the hierarchy with the stable structure of the chapter on the description principle. Its carrier is `V♯`{.Agda}, and its equality and membership are the stable atoms, truth values of `Ω♯ (ℓ-suc ℓ)`{.Agda} tested at their own level, where classical logic is free. The module `Stable`{.Agda} of that chapter is taken at the level `ℓ`{.Agda} of this one, and its names are used with the prefix `Stable`{.Agda}.
<!--zh-->
## 设定

模型是带有描述原理一章的稳定结构的累积层级。它的载体是 `V♯`{.Agda}，等词与成员关系是稳定原子，即在自身等级上检验的 `Ω♯ (ℓ-suc ℓ)`{.Agda} 的真值，在那里经典逻辑是免费的。那一章的模块 `Stable`{.Agda} 取在本章的等级 `ℓ`{.Agda} 上，它的名字带前缀 `Stable`{.Agda} 使用。
<!--ja-->
## 設定

モデルは、記述原理の章の安定な構造をもつ累積階層である。台は `V♯`{.Agda} であり、等号と帰属は安定な原子、すなわち自分のレベルで検査される `Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値であって、そこでは古典論理が無償である。その章のモジュール `Stable`{.Agda} を本章のレベル `ℓ`{.Agda} でとり、その名前は接頭辞 `Stable`{.Agda} をつけて使う。
<!--/-->

```agda
private module Stable = V.Description.Stable {ℓ}
```

<!--en-->
Opening the structure brings the carrier `S`{.Agda} and the stable relations `_≈ˢ_`{.Agda} and `_∈ˢ_`{.Agda} into scope. The membership of the hierarchy chapter stays available as a type, `x ∈ᵗ y`{.Agda}, from the truth-value view of its structure `𝒮ᵥ`{.Agda}. The set constructions of the earlier chapters state their membership laws in that form, and `Stable.∈→`{.Agda} and `Stable.∈←`{.Agda} pass between it and the stable membership.
<!--zh-->
打开该结构，载体 `S`{.Agda} 与稳定关系 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} 进入作用域。累积层级一章的成员关系仍以类型 `x ∈ᵗ y`{.Agda} 的形式可用，它来自该章结构 `𝒮ᵥ`{.Agda} 的真值视图。前面各章的集合构造都以这种形式陈述其成员关系规律，而 `Stable.∈→`{.Agda} 与 `Stable.∈←`{.Agda} 在它与稳定的成员关系之间来回转换。
<!--ja-->
構造を開くと、台 `S`{.Agda} と安定な関係 `_≈ˢ_`{.Agda}、`_∈ˢ_`{.Agda} がスコープに入る。累積階層の章の帰属は、その構造 `𝒮ᵥ`{.Agda} の真理値の見方から、型 `x ∈ᵗ y`{.Agda} として引き続き使える。前の諸章の集合の構成は帰属の法則をこの形で述べ、`Stable.∈→`{.Agda} と `Stable.∈←`{.Agda} がそれと安定な帰属の間を行き来する。
<!--/-->

```agda
open ZFStructure Stable.𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
The connectives of the stable reading are the operations of the truth-value object `stableTruth V♯`{.Agda}, written with the prefix `T`{.Agda}. The conjunction `T._∧_`{.Agda}, the implication `T._⇒_`{.Agda} and the universal quantifier `T.∀[_]`{.Agda} are the type formers themselves, while the disjunction `T._∨_`{.Agda} and the existence `T.∃[_]`{.Agda} are reflections `¬¬♯`{.Agda}, double negations of a sum and of a Σ type.
<!--zh-->
稳定读法的联结词是真值对象 `stableTruth V♯`{.Agda} 的运算，带前缀 `T`{.Agda} 书写。合取 `T._∧_`{.Agda}、蕴涵 `T._⇒_`{.Agda} 与全称量化 `T.∀[_]`{.Agda} 就是类型构造本身，而析取 `T._∨_`{.Agda} 与存在 `T.∃[_]`{.Agda} 是反射 `¬¬♯`{.Agda}，即和类型与 Σ 类型的双重否定。
<!--ja-->
安定な読み方の結合子は、真理値対象 `stableTruth V♯`{.Agda} の演算であり、接頭辞 `T`{.Agda} をつけて書く。連言 `T._∧_`{.Agda}、含意 `T._⇒_`{.Agda}、全称量化 `T.∀[_]`{.Agda} は型の構成そのものであり、選言 `T._∨_`{.Agda} と存在 `T.∃[_]`{.Agda} は反射 `¬¬♯`{.Agda}、すなわち直和型と Σ 型の二重否定である。
<!--/-->

```agda
private module T = TruthValues (stableTruth V♯)
```

<!--en-->
The axioms are stated once each, as named types, in `FOL.ZFModel`{.Agda}, and the records that collect them are taken at the structure `Stable.𝒮ᵥ`{.Agda}, read through `stableTruth`{.Agda}. The type `SetOf Q`{.Agda} collects the sets whose members are exactly the elements satisfying a condition `Q`{.Agda}, and `setOf-unique`{.Agda} shows that such a set is unique once extensionality holds. The record `isZFModel`{.Agda} lists the axioms of ZF. The record `isZF₀Model`{.Agda} lists those that need no assumption, `ZFLift`{.Agda} lists the others, and `assemble`{.Agda} joins the two; all three use the same named axioms. A lemma below that proves one axiom states it by its name, for example `pairZ : Pairing`{.Agda}.
<!--zh-->
公理在 `FOL.ZFModel`{.Agda} 中各自只陈述一次，写成具名类型；汇集它们的 record 在结构 `Stable.𝒮ᵥ`{.Agda} 处取用，并经 `stableTruth`{.Agda} 来读。类型 `SetOf Q`{.Agda} 收集其元素恰是满足条件 `Q`{.Agda} 的那些集合，`setOf-unique`{.Agda} 说明只要外延性成立，这样的集合是唯一的。record `isZFModel`{.Agda} 列出 ZF 的公理；`isZF₀Model`{.Agda} 列出不需要假设的那些，`ZFLift`{.Agda} 列出其余的，`assemble`{.Agda} 把两者合成；三者用的是同样的具名公理。下面证明某一条公理的引理用该公理的名字陈述，例如 `pairZ : Pairing`{.Agda}。
<!--ja-->
公理は `FOL.ZFModel`{.Agda} で名前つきの型として一度ずつ述べられ、それらを集める record をここでは構造 `Stable.𝒮ᵥ`{.Agda} でとり、`stableTruth`{.Agda} を通して読む。型 `SetOf Q`{.Agda} は、要素がちょうど条件 `Q`{.Agda} を満たすものであるような集合を集め、`setOf-unique`{.Agda} は外延性が成り立てばそのような集合が一意であることを示す。record `isZFModel`{.Agda} は ZF の公理を並べ、`isZF₀Model`{.Agda} は仮定を要しない公理を、`ZFLift`{.Agda} は残りを並べ、`assemble`{.Agda} が両者を組み上げる。三つとも同じ名前つきの公理を使う。以下で一つの公理を証明する補題は、その公理を名前で述べる。たとえば `pairZ : Pairing`{.Agda} である。
<!--/-->

```agda
module Model = FOL.ZFModel Stable.𝒮ᵥ stableTruth
open Model using ( SetOf; setOf-unique; isZFModel; isZF₀Model; ZFLift; assemble; replacement-from-data
                  ; Extensionality; Foundation; EmptySet; Pairing; Union; Separation; SeparationΔ₀
                  ; PowerSet; NumeralZero; Infinity )
```

<!--en-->
We also need fibres, the composition of equivalences, and the fact that being contractible is a proposition (`isPropIsContr`{.Agda}).
<!--zh-->
我们还需要纤维、类型等价的复合，以及可缩性是命题这一事实 (`isPropIsContr`{.Agda})。
<!--ja-->
さらに、ファイバー、型同値の合成、そして可縮であることが命題であるという事実 (`isPropIsContr`{.Agda}) を使う。
<!--/-->

```agda
open import Cubical.Foundations.Equiv using ( fiber; compEquiv; propBiimpl→Equiv )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
```

<!--en-->
**Lemma** (`extensionalZ`{.Agda}) Two sets with the same stable members are equal. The hypothesis is a path of truth values `x ∈ˢ a ≡ x ∈ˢ b`{.Agda} for every `x`{.Agda}. The extensionality of the hierarchy chapter (`extensionality`{.Agda}) asks for maps between memberships `z ∈ᵗ a`{.Agda} and `z ∈ᵗ b`{.Agda}; each is a transport along the path, between the two read lemmas of the stable membership.
<!--zh-->
**引理** (`extensionalZ`{.Agda}) 稳定元素相同的两个集合相等。前提是对每个 `x`{.Agda} 的真值路径 `x ∈ˢ a ≡ x ∈ˢ b`{.Agda}。累积层级一章的外延性 (`extensionality`{.Agda}) 要求成员关系 `z ∈ᵗ a`{.Agda} 与 `z ∈ᵗ b`{.Agda} 之间的映射；每个映射都是沿该路径的传输，夹在稳定成员关系的两个读取引理之间。
<!--ja-->
**補題** (`extensionalZ`{.Agda}) 安定な要素が同じ二つの集合は等しい。仮定は、各 `x`{.Agda} についての真理値のパス `x ∈ˢ a ≡ x ∈ˢ b`{.Agda} である。累積階層の章の外延性 (`extensionality`{.Agda}) は帰属 `z ∈ᵗ a`{.Agda} と `z ∈ᵗ b`{.Agda} の間の写像を求める。それぞれはパスに沿った輸送であり、安定な帰属の二つの読み取りの補題で挟まれる。
<!--/-->

```agda
extensionalZ : Extensionality
extensionalZ {a} {b} h = extensionality a b
  (λ z m → Stable.∈→ (subst ⟨_⟩♯ (h z) (Stable.∈← m)))
  (λ z m → Stable.∈→ (subst ⟨_⟩♯ (sym (h z)) (Stable.∈← m)))
```

<!--en-->
**Lemma** (`foundationZ`{.Agda}) Foundation asks for the sheafified well-foundedness `Reading.WellFounded♯`{.Agda} of the stable membership at level `ℓ`{.Agda}. The hierarchy chapter proved it for its own membership (`foundationV`{.Agda}), and the two relations have the same proofs. An accessibility proof for the one relation is turned into one for the other by induction on accessibility (`Hierarchy.ElimProp.elim`{.Agda}): a stable predecessor is a predecessor after `Stable.∈→`{.Agda}, and a gluing is sent to a gluing.
<!--zh-->
**引理** (`foundationZ`{.Agda}) 基础公理要求稳定成员关系在等级 `ℓ`{.Agda} 上的层化良基性 `Reading.WellFounded♯`{.Agda}。累积层级一章对它自己的成员关系证明了这一点 (`foundationV`{.Agda})，而两个关系有相同的证明。对可及性作归纳 (`Hierarchy.ElimProp.elim`{.Agda})，就把一个关系的可及性证明变成另一个关系的：稳定的前驱经 `Stable.∈→`{.Agda} 成为前驱，粘合被送到粘合。
<!--ja-->
**補題** (`foundationZ`{.Agda}) 基礎の公理は、安定な帰属のレベル `ℓ`{.Agda} での層化された整礎性 `Reading.WellFounded♯`{.Agda} を求める。累積階層の章は自分の帰属についてそれを証明しており (`foundationV`{.Agda})、二つの関係は同じ証明をもつ。到達可能性についての帰納法 (`Hierarchy.ElimProp.elim`{.Agda}) で、一方の関係の到達可能性の証明を他方のものに変える。安定な先行者は `Stable.∈→`{.Agda} によって先行者となり、貼り合わせは貼り合わせへ送られる。
<!--/-->

```agda
foundationZ : Foundation
foundationZ x = Hierarchy.ElimProp.elim {Z = λ {y} _ → Reading.Acc♯ y} (λ _ → Reading.isPropAcc♯)
  (λ f ih → Reading.acc λ y r → ih y (Stable.∈→ r))
  (λ P d h ih → Reading.glue P d ih)
  (foundationV x)
```

<!--en-->
The two instances of `Sheafified`{.Agda} are `Hierarchy`{.Agda}, for the membership of the hierarchy chapter, and `Reading`{.Agda}, for the stable membership of this chapter.
<!--zh-->
`Sheafified`{.Agda} 的两个实例是：针对累积层级一章成员关系的 `Hierarchy`{.Agda}，以及针对本章稳定成员关系的 `Reading`{.Agda}。
<!--ja-->
`Sheafified`{.Agda} の二つの実例は、累積階層の章の帰属についての `Hierarchy`{.Agda} と、本章の安定な帰属についての `Reading`{.Agda} である。
<!--/-->

```agda
  where
  module Hierarchy = Sheafified _∈ᵗ_ ℓ
  module Reading = Sheafified (λ y z → ⟨ y ∈ˢ z ⟩♯) ℓ
```

<!--en-->
**Lemma** (`realize`{.Agda}) Every axiom of the chapter says that the set of elements satisfying a condition `Q`{.Agda} exists and is unique, and the proofs follow one pattern. Given a candidate `b`{.Agda}, a function `to`{.Agda} from membership in `b`{.Agda} to `Q`{.Agda} and a function `from`{.Agda} in the other direction, `Ω♯≡`{.Agda} identifies the truth values `x ∈ˢ b`{.Agda} and `Q x`{.Agda}. The two functions use the membership `x ∈ᵗ b`{.Agda} of the hierarchy chapter, which the read lemmas of the stable membership convert. Then `setOf-unique`{.Agda}, with `extensionalZ`{.Agda}, shows that `SetOf Q`{.Agda} is contractible.
<!--zh-->
**引理** (`realize`{.Agda}) 本章每条公理都说：满足条件 `Q`{.Agda} 的元素所成的集合存在且唯一，证明遵循同一个模式。给定候选集合 `b`{.Agda}、从属于 `b`{.Agda} 到 `Q`{.Agda} 的函数 `to`{.Agda}，以及反方向的函数 `from`{.Agda}，`Ω♯≡`{.Agda} 把真值 `x ∈ˢ b`{.Agda} 与 `Q x`{.Agda} 等同起来。这两个函数使用累积层级一章的成员关系 `x ∈ᵗ b`{.Agda}，稳定成员关系的读取引理负责转换。再由 `setOf-unique`{.Agda} 和 `extensionalZ`{.Agda}，`SetOf Q`{.Agda} 是可缩的。
<!--ja-->
**補題** (`realize`{.Agda}) この章のどの公理も、条件 `Q`{.Agda} を満たす要素からなる集合が存在し一意であることを述べ、証明は一つの型に従う。候補の集合 `b`{.Agda}、`b`{.Agda} への帰属から `Q`{.Agda} への関数 `to`{.Agda}、逆向きの関数 `from`{.Agda} が与えられたとき、`Ω♯≡`{.Agda} が真理値 `x ∈ˢ b`{.Agda} と `Q x`{.Agda} を同一視する。二つの関数は累積階層の章の帰属 `x ∈ᵗ b`{.Agda} を使い、安定な帰属の読み取りの補題がそれを変換する。すると `setOf-unique`{.Agda} と `extensionalZ`{.Agda} により、`SetOf Q`{.Agda} は可縮である。
<!--/-->

```agda
realize : (Q : S → Ω♯ (ℓ-suc ℓ)) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalZ Q
  (b , λ x → Ω♯≡ (λ m → to x (Stable.∈→ m)) (λ q → Stable.∈← (from x q)))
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
**Lemma** (`emptyZ`{.Agda}) The empty set realizes the false condition `T.⊥`{.Agda}. A member of `∅`{.Agda} is a sheaf existential over a fibre whose index lies in the empty type, so `absurd♯`{.Agda} turns it into a contradiction, with `⊥*-rec`{.Agda} refuting the index. In the other direction nothing satisfies `T.⊥`{.Agda}, which the absurd pattern records.
<!--zh-->
**引理** (`emptyZ`{.Agda}) 空集实现假条件 `T.⊥`{.Agda}。`∅`{.Agda} 的元素是纤维上的层化存在量化，而纤维的索引位于空类型中，所以 `absurd♯`{.Agda} 把它变成矛盾，`⊥*-rec`{.Agda} 反驳这个索引。另一方向上，没有东西满足 `T.⊥`{.Agda}，这由荒谬模式记录。
<!--ja-->
**補題** (`emptyZ`{.Agda}) 空集合は偽の条件 `T.⊥`{.Agda} を実現する。`∅`{.Agda} の要素は、添字が空型にあるファイバー上の層化存在量化なので、`absurd♯`{.Agda} がそれを矛盾に変え、`⊥*-rec`{.Agda} が添字を反駁する。逆向きでは `T.⊥`{.Agda} を満たすものはなく、それを不合理パターンが記録する。
<!--/-->

```agda
emptyZ : EmptySet
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()
```

<!--en-->
**Lemma** (`pairZ`{.Agda}) The pair `⁅ a , b ⁆`{.Agda} realizes the condition `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}, the disjunction of the stable reading, which is the double negation of a sum. A member of the pair is a sheaf existential over a fibre: `map♯ which`{.Agda} sorts the index of a point of the fibre into an alternative, and `∥∥♯→¬¬`{.Agda} passes from the sheaf existential to the double negation. Conversely, membership is stable (`Stable.stable∈`{.Agda}), so it suffices to refute a refutation `k`{.Agda} of the membership: under the double negation an alternative may be assumed, and `back`{.Agda} turns it into a point of the fibre, against `k`{.Agda}.
<!--zh-->
**引理** (`pairZ`{.Agda}) 对 `⁅ a , b ⁆`{.Agda} 实现条件 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}，即稳定读法的析取，也就是一个和类型的双重否定。对的元素是纤维上的层化存在量化：`map♯ which`{.Agda} 把纤维中一点的索引分到某一个选项，`∥∥♯→¬¬`{.Agda} 再从层化存在量化过渡到双重否定。反过来，成员关系是稳定的 (`Stable.stable∈`{.Agda})，所以只需反驳成员关系的一个反驳 `k`{.Agda}：在双重否定之下可以假设某个选项成立，`back`{.Agda} 把它变成纤维中的一点，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`pairZ`{.Agda}) 対 `⁅ a , b ⁆`{.Agda} は条件 `(x ≈ˢ a) T.∨ (x ≈ˢ b)`{.Agda}、すなわち安定な読み方の選言を実現する。これは直和型の二重否定である。対の要素はファイバー上の層化存在量化である。`map♯ which`{.Agda} がファイバーの点の添字をどちらかの選択肢に振り分け、`∥∥♯→¬¬`{.Agda} が層化存在量化から二重否定へ移る。逆に、帰属は安定である (`Stable.stable∈`{.Agda}) ので、帰属の反駁 `k`{.Agda} を反駁すればよい。二重否定のもとでは選択肢の一方を仮定してよく、`back`{.Agda} がそれをファイバーの点に変えて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
pairZ : Pairing
pairZ a b = realize _ ⁅ a , b ⁆
  (λ x m → ∥∥♯→¬¬ (map♯ which m))
  (λ x nn → Stable.stable∈ x ⁅ a , b ⁆ λ k → nn (rec₁ isProp⊥ λ s → k ∣ back s ∣♯))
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
The index `inl _`{.Agda} gives the left alternative and the index `inr _`{.Agda} the right one, each with the path of the fibre reversed and read as a stable equality by `Stable.≈←`{.Agda}.
<!--zh-->
索引 `inl _`{.Agda} 给出左边的选项，索引 `inr _`{.Agda} 给出右边的选项；两者都把纤维的路径反向，再由 `Stable.≈←`{.Agda} 读作稳定的相等。
<!--ja-->
添字 `inl _`{.Agda} は左の選択肢を、添字 `inr _`{.Agda} は右の選択肢を与える。どちらもファイバーのパスを逆にし、`Stable.≈←`{.Agda} で安定な相等として読む。
<!--/-->

```agda
  which (inl _ , p) = inl (Stable.≈← (sym p))
  which (inr _ , p) = inr (Stable.≈← (sym p))
```

<!--en-->
The function `back`{.Agda} goes the other way: the left alternative uses the index `inl tt*`{.Agda} and the right alternative the index `inr tt*`{.Agda}, with the path read off the stable equality by `Stable.≈→`{.Agda}.
<!--zh-->
函数 `back`{.Agda} 走反方向：左边的选项用索引 `inl tt*`{.Agda}，右边的选项用索引 `inr tt*`{.Agda}，路径则由 `Stable.≈→`{.Agda} 从稳定的相等读出。
<!--ja-->
関数 `back`{.Agda} は逆向きに進む。左の選択肢は添字 `inl tt*`{.Agda} を、右の選択肢は添字 `inr tt*`{.Agda} を使い、パスは `Stable.≈→`{.Agda} で安定な相等から読み取る。
<!--/-->

```agda
  back : {x : S} → ⟨ x ≈ˢ a ⟩♯ ⊎ ⟨ x ≈ˢ b ⟩♯ → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym (Stable.≈→ p)
  back (inr p) = inr tt* , sym (Stable.≈→ p)
```

<!--en-->
**Lemma** (`numeral-zero`{.Agda}) Nothing belongs to the numeral `# 0`{.Agda}. Read through `Stable.∈→`{.Agda}, a membership has an index in the lift of `Fin 0`{.Agda}, which is empty, so `sett-out`{.Agda} applies with the absurd pattern `lift ()`{.Agda}. The target `⊥₀`{.Agda} is null, as in the chapter on set constructions.
<!--zh-->
**引理** (`numeral-zero`{.Agda}) 没有东西属于数码 `# 0`{.Agda}。经 `Stable.∈→`{.Agda} 读出后，成员关系有一个位于 `Fin 0`{.Agda} 的提升中的索引，而它是空的，所以 `sett-out`{.Agda} 配合荒谬模式 `lift ()`{.Agda} 适用。目标 `⊥₀`{.Agda} 是零化的，与集合构造一章相同。
<!--ja-->
**補題** (`numeral-zero`{.Agda}) 数項 `# 0`{.Agda} に属するものはない。`Stable.∈→`{.Agda} で読むと、帰属は `Fin 0`{.Agda} の持ち上げの中に添字をもつが、それは空であるから、`sett-out`{.Agda} が不合理パターン `lift ()`{.Agda} とともに適用できる。目標 `⊥₀`{.Agda} は、集合の構成の章と同じく零化的である。
<!--/-->

```agda
numeral-zero : NumeralZero #_
numeral-zero z m = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) (λ { (lift ()) }) (Stable.∈→ m)
```

<!--en-->
**Lemma** (`numeral-suc→`{.Agda}) A stable member of `# (suc n)`{.Agda} belongs to `# n`{.Agda} or equals `# n`{.Agda}, in the disjunction of the stable reading. Read through `Stable.∈→`{.Agda}, the membership is a sheaf existential over a fibre; `which`{.Agda} sorts the index of its point, and `∥∥♯→¬¬`{.Agda} passes to the double negation.
<!--zh-->
**引理** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} 的稳定元素属于 `# n`{.Agda} 或等于 `# n`{.Agda}，这是在稳定读法的析取意义下说的。经 `Stable.∈→`{.Agda} 读出后，成员关系是纤维上的层化存在量化；`which`{.Agda} 对其中一点的索引分情形，`∥∥♯→¬¬`{.Agda} 再过渡到双重否定。
<!--ja-->
**補題** (`numeral-suc→`{.Agda}) `# (suc n)`{.Agda} の安定な要素は、安定な読み方の選言の意味で、`# n`{.Agda} に属するか `# n`{.Agda} に等しい。`Stable.∈→`{.Agda} で読むと帰属はファイバー上の層化存在量化であり、`which`{.Agda} がその点の添字で場合分けし、`∥∥♯→¬¬`{.Agda} が二重否定へ移る。
<!--/-->

```agda
numeral-suc→ : (n : ℕ) (z : S) → ⟨ z ∈ˢ # (suc n) ⟩♯ → ⟨ ¬¬♯ (⟨ z ∈ˢ # n ⟩♯ ⊎ ⟨ z ≈ˢ # n ⟩♯) ⟩♯
numeral-suc→ n z m = ∥∥♯→¬¬ (map♯ which (Stable.∈→ m))
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → ⟨ z ∈ˢ # n ⟩♯ ⊎ ⟨ z ≈ˢ # n ⟩♯
```

<!--en-->
The index `lift zero`{.Agda} is the numeral `# n`{.Agda} itself, which gives the stable equality after the path is reversed. An index `lift (suc i)`{.Agda} is the index `lift i`{.Agda} of a member of `# n`{.Agda}, with the same path, and `Stable.∈←`{.Agda} makes that membership stable.
<!--zh-->
索引 `lift zero`{.Agda} 就是数码 `# n`{.Agda} 本身，把路径反向后给出稳定的相等。索引 `lift (suc i)`{.Agda} 是 `# n`{.Agda} 的元素的索引 `lift i`{.Agda}，路径不变，`Stable.∈←`{.Agda} 把这个成员关系变成稳定的。
<!--ja-->
添字 `lift zero`{.Agda} は数項 `# n`{.Agda} そのものであり、パスを逆にすると安定な相等を与える。添字 `lift (suc i)`{.Agda} は `# n`{.Agda} の要素の添字 `lift i`{.Agda} であってパスは同じであり、`Stable.∈←`{.Agda} がその帰属を安定なものにする。
<!--/-->

```agda
  which (lift zero    , p) = inr (Stable.≈← (sym p))
  which (lift (suc i) , p) = inl (Stable.∈← ∣ lift i , p ∣♯)
```

<!--en-->
**Lemma** (`numeral-suc←`{.Agda}) Conversely, each alternative gives a stable member of `# (suc n)`{.Agda}. Membership is stable, so the double negation of the alternatives suffices: under a refutation `k`{.Agda} of the membership an alternative may be assumed, and `back`{.Agda} turns it into a membership, against `k`{.Agda}.
<!--zh-->
**引理** (`numeral-suc←`{.Agda}) 反过来，每个选项都给出 `# (suc n)`{.Agda} 的一个稳定元素。成员关系是稳定的，所以选项的双重否定就足够了：在成员关系的反驳 `k`{.Agda} 之下可以假设某个选项成立，`back`{.Agda} 把它变成成员关系，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`numeral-suc←`{.Agda}) 逆に、各選択肢は `# (suc n)`{.Agda} の安定な要素を与える。帰属は安定なので、選択肢の二重否定で足りる。帰属の反駁 `k`{.Agda} のもとで選択肢の一方を仮定してよく、`back`{.Agda} がそれを帰属に変えて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
numeral-suc← : (n : ℕ) (z : S) → ⟨ ¬¬♯ (⟨ z ∈ˢ # n ⟩♯ ⊎ ⟨ z ≈ˢ # n ⟩♯) ⟩♯ → ⟨ z ∈ˢ # (suc n) ⟩♯
numeral-suc← n z nn = Stable.∈← (Stable.stable∈ z (# (suc n)) λ k → nn (rec₁ isProp⊥ λ s → k (back s)))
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
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) (Stable.∈→ m)
  back (inr p) = ∣ lift zero , sym (Stable.≈→ p) ∣♯
```

<!--en-->
**Lemma** (`infinityZ`{.Agda}) The set `ω`{.Agda} realizes the condition that `x`{.Agda} equals some numeral, stated as the existence of the stable reading over the lift of `ℕ`{.Agda} to level `ℓ-suc ℓ`{.Agda}. Both directions only change the level of the lifted index, with the path reversed; the passage from the sheaf existential to the double negation is `∥∥♯→¬¬`{.Agda}, and the way back uses the stability of membership.
<!--zh-->
**引理** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} 实现「`x`{.Agda} 等于某个数码」这一条件，它陈述为稳定读法在 `ℕ`{.Agda} 提升到等级 `ℓ-suc ℓ`{.Agda} 后的类型上的存在。两个方向都只改变提升后索引的等级，并把路径反向；从层化存在量化到双重否定的过渡是 `∥∥♯→¬¬`{.Agda}，回来的方向用成员关系的稳定性。
<!--ja-->
**補題** (`infinityZ`{.Agda}) 集合 `ω`{.Agda} は「`x`{.Agda} がある数項に等しい」という条件を実現する。この条件は、`ℕ`{.Agda} をレベル `ℓ-suc ℓ`{.Agda} へ持ち上げた型の上での安定な読み方の存在として述べられる。どちらの向きも、持ち上げた添字のレベルを変えてパスを逆にするだけである。層化存在量化から二重否定への移行は `∥∥♯→¬¬`{.Agda} であり、戻る向きは帰属の安定性を使う。
<!--/-->

```agda
infinityZ : Infinity #_
infinityZ = realize _ ω
  (λ x m → ∥∥♯→¬¬ (map♯ (λ u → lift (lower (u .fst)) , Stable.≈← (sym (u .snd))) m))
  (λ x nn → Stable.stable∈ x ω λ k → nn (rec₁ isProp⊥ λ u →
     k ∣ lift (lower (u .fst)) , sym (Stable.≈→ (u .snd)) ∣♯))
```

<!--en-->
**Theorem** (`separationZ₀`{.Agda}) Separation by a condition valued in the small truth values `Ω♯ ℓ`{.Agda}, read in `Ω♯ (ℓ-suc ℓ)`{.Agda} through the lift `liftΩ♯`{.Agda} of the chapter on resizing, holds with no assumption. The separated set is `separate₀`{.Agda} of the hierarchy chapter, and a proof of the condition is wrapped in `lift`{.Agda}. The theorem is not a field of the weak model: the axioms of `FOL.ZFModel`{.Agda} are stated for any truth values, and a small condition is a notion of this particular reading.
<!--zh-->
**定理** (`separationZ₀`{.Agda}) 按取值于小真值 `Ω♯ ℓ`{.Agda} 的条件分离 (经降级一章的提升 `liftΩ♯`{.Agda} 在 `Ω♯ (ℓ-suc ℓ)`{.Agda} 中读出) 无需任何假设地成立。分离所得的集合是累积层级一章的 `separate₀`{.Agda}，条件的证明则用 `lift`{.Agda} 包装。这条定理不是弱模型的字段：`FOL.ZFModel`{.Agda} 的公理对任意真值陈述，而小条件是这一种读法特有的概念。
<!--ja-->
**定理** (`separationZ₀`{.Agda}) 小さな真理値 `Ω♯ ℓ`{.Agda} に値をとる条件による分出は、リサイズの章の持ち上げ `liftΩ♯`{.Agda} を通して `Ω♯ (ℓ-suc ℓ)`{.Agda} で読むとき、仮定なしに成り立つ。分出された集合は累積階層の章の `separate₀`{.Agda} であり、条件の証明は `lift`{.Agda} で包む。この定理は弱いモデルのフィールドではない。`FOL.ZFModel`{.Agda} の公理は任意の真理値について述べられ、小さな条件はこの読み方に固有の概念だからである。
<!--/-->

```agda
separationZ₀ : (a : S) (Q : S → Ω♯ ℓ) → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ liftΩ♯ (Q x)))
separationZ₀ a Q = realize _ (separate₀ Q a)
  (λ x m → Stable.∈← (separate₀→ Q x a m .fst) , lift (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (Stable.∈→ (h .fst)) (lower (h .snd)))
```

<!--en-->
## Bounded formulas

Separation by a `Δ₀`{.Agda} formula needs a small copy of its truth value in the stable reading. We obtain the copies in the sheaf reading first: the structure `𝒮ᵥ`{.Agda} of the hierarchy chapter reads formulas in the null propositions `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} through `sheafTruth`{.Agda}, and its `Δ₀`{.Agda} formulas have small copies (`Δ₀-small`{.Agda}). A null proposition with a small copy is stable, so on `Δ₀`{.Agda} formulas the sheaf reading and the stable reading imply each other (`agreeΔ₀`{.Agda}), and the copies pass to the stable reading. Both lemmas are proved inside the private module `SheafReading`{.Agda}, which opens the semantics of the two readings at an arbitrary interpretation `ι`{.Agda} of constants, so that later chapters can apply them to formulas with constants of their own.
<!--zh-->
## 有界公式

按 `Δ₀`{.Agda} 公式分离需要其真值在稳定读法中的小副本。我们先在层读法中得到副本：累积层级一章的结构 `𝒮ᵥ`{.Agda} 经 `sheafTruth`{.Agda} 在零化命题 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 中读公式，它的 `Δ₀`{.Agda} 公式有小副本 (`Δ₀-small`{.Agda})。有小副本的零化命题是稳定的，所以在 `Δ₀`{.Agda} 公式上层读法与稳定读法互相蕴涵 (`agreeΔ₀`{.Agda})，副本便传到稳定读法。两个引理都在私有模块 `SheafReading`{.Agda} 中证明；它在常元的任意解释 `ι`{.Agda} 下打开两种读法的语义，使后面的章节能把它们用于带有自己常元的公式。
<!--ja-->
## 有界な論理式

`Δ₀`{.Agda} の論理式による分出には、安定な読み方でのその真理値の小さな複製が要る。複製はまず層の読み方で得る。累積階層の章の構造 `𝒮ᵥ`{.Agda} は `sheafTruth`{.Agda} を通して零化命題 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} で論理式を読み、その `Δ₀`{.Agda} の論理式は小さな複製をもつ (`Δ₀-small`{.Agda})。小さな複製をもつ零化命題は安定なので、`Δ₀`{.Agda} の論理式では層の読み方と安定な読み方は互いに導き合い (`agreeΔ₀`{.Agda})、複製は安定な読み方へ移る。二つの補題は private モジュール `SheafReading`{.Agda} の中で証明する。このモジュールは定数の任意の解釈 `ι`{.Agda} のもとで二つの読み方の意味論を開くので、後の章は自分の定数をもつ論理式にもそれらを適用できる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module SheafReading {ℓk} {K : Type ℓk} (ι : K → V♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Formulas are interpreted at the structure `𝒮ᵥ`{.Agda} with the truth values `sheafTruth V♯`{.Agda}, at the interpretation `ι`{.Agda} of constants. The connectives of the null propositions come from `Connectives`{.Agda}: disjunction and existence are sheaf existentials.
<!--zh-->
公式在结构 `𝒮ᵥ`{.Agda} 处以真值 `sheafTruth V♯`{.Agda} 解释，常元取解释 `ι`{.Agda}。零化命题的联结词来自 `Connectives`{.Agda}：析取与存在都是层化存在量化。
<!--ja-->
論理式は構造 `𝒮ᵥ`{.Agda} で真理値 `sheafTruth V♯`{.Agda} により解釈され、定数は解釈 `ι`{.Agda} をとる。零化命題の結合子は `Connectives`{.Agda} から来る。選言と存在は層化存在量化である。
<!--/-->

```agda
  open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
  open At K ι using ( _⊨_; ⟦_⟧ )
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
The module `Bounded`{.Agda} handles a set `v`{.Agda} that is given as `sett X ix`{.Agda} by a path `pv`{.Agda}. Quantifying over the members of `v`{.Agda} is then quantifying over the small index type `X`{.Agda}. The module also fixes a truth value `B`{.Agda} depending on a set, and a small copy `Q`{.Agda} of `B`{.Agda} at every set. It shows that the bounded universal and existential quantifications of `B`{.Agda} over `v`{.Agda} have small copies.
<!--zh-->
模块 `Bounded`{.Agda} 处理由路径 `pv`{.Agda} 呈现为 `sett X ix`{.Agda} 的集合 `v`{.Agda}。此时对 `v`{.Agda} 的成员量化就是对小索引类型 `X`{.Agda} 量化。该模块还固定一个依赖于集合的真值 `B`{.Agda}，以及 `B`{.Agda} 在每个集合处的小副本 `Q`{.Agda}。它证明 `B`{.Agda} 在 `v`{.Agda} 上的有界全称量化与有界存在量化都有小副本。
<!--ja-->
モジュール `Bounded`{.Agda} は、パス `pv`{.Agda} によって `v`{.Agda} が `sett X ix`{.Agda} として与えられている場合を扱う。このとき `v`{.Agda} の成員についての量化は、小さな添字型 `X`{.Agda} についての量化である。モジュールはさらに、集合に依存する真理値 `B`{.Agda} と、各集合での `B`{.Agda} の小さな複製 `Q`{.Agda} を固定する。そして `v`{.Agda} 上の `B`{.Agda} の有界全称量化と有界存在量化が小さな複製をもつことを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Bounded (v : V♯) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v) (B : S → hProp♯ ℓ (ℓ-suc ℓ)) (Q : (x : S) → hasSize ℓ (B x .fst)) where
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
    all-small = sizeBy (∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) (∀[ x ∶ X ] Q (ix x) .fst)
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
**Proof** The small copy is the double negation `¬ ¬ W`{.Agda} of the mere existence `W`{.Agda} of an index at which the small copy of `B`{.Agda} holds. In one direction, a witness `z`{.Agda} in `v`{.Agda} is merely an index by `out`{.Agda}. If `W`{.Agda} were refuted, that index would give a contradiction, which `absurd♯`{.Agda} derives under the sheaf existential.
<!--zh-->
**证明** 小副本是 `W`{.Agda} 的双重否定 `¬ ¬ W`{.Agda}，其中 `W`{.Agda} 是「存在某个索引使 `B`{.Agda} 的小副本成立」这一仅仅存在。一个方向上，`v`{.Agda} 中的见证 `z`{.Agda} 由 `out`{.Agda} 仅仅是某个索引。若 `W`{.Agda} 被反驳，这个索引就给出矛盾，`absurd♯`{.Agda} 在层化存在量化之下推出这一点。
<!--ja-->
**証明** 小さな複製は、`W`{.Agda} の二重否定 `¬ ¬ W`{.Agda} である。ここで `W`{.Agda} は「`B`{.Agda} の小さな複製が成り立つ添字が存在する」という単なる存在である。一方の向きでは、`v`{.Agda} の中の証人 `z`{.Agda} は `out`{.Agda} により単にある添字である。`W`{.Agda} が反駁されるとすれば、その添字が矛盾を与え、`absurd♯`{.Agda} が層化存在量化の下でそれを導く。
<!--/-->

```agda
    some-small = sizeBy (∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) (¬ ¬ W)
      (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u k →
         absurd♯ (λ w → k ∣ w .fst , equivFun (Q (ix (w .fst)) .snd)
                           (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd)) ∣₁)
           (out (u .fst) (u .snd .fst)))
```

<!--en-->
In the other direction, `¬¬→∥∥♯₀`{.Agda} turns the double negation into a sheaf existential over indices, and `map♯`{.Agda} sends the index `x`{.Agda} to the member `ix x`{.Agda} of `v`{.Agda}.
<!--zh-->
另一个方向上，`¬¬→∥∥♯₀`{.Agda} 把双重否定变成对索引的层化存在量化，`map♯`{.Agda} 再把索引 `x`{.Agda} 送到 `v`{.Agda} 的成员 `ix x`{.Agda}。
<!--ja-->
他方の向きでは、`¬¬→∥∥♯₀`{.Agda} が二重否定を添字についての層化存在量化に変え、`map♯`{.Agda} が添字 `x`{.Agda} を `v`{.Agda} の成員 `ix x`{.Agda} へ送る。
<!--/-->

```agda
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
  Δ₀-small : ∀ {n} {φ : Formula K n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)
  Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
  Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧ γ) (⟦ u ⟧ γ)
```

<!--en-->
The connectives preserve small copies, by `∧̃-small`{.Agda}, `∨̃-small`{.Agda} and `⇒̃-small`{.Agda}, applied to the small copies of the two parts that the induction hypotheses give. The false formula has the false proposition `⊥`{.Agda} as its small copy, by `sizeBy`{.Agda}, and both directions are `⊥*-rec`{.Agda}.
<!--zh-->
联结词由 `∧̃-small`{.Agda}、`∨̃-small`{.Agda} 与 `⇒̃-small`{.Agda} 保持小副本，它们作用于归纳假设给出的两部分的小副本。假公式以假命题 `⊥`{.Agda} 为小副本，这由 `sizeBy`{.Agda} 得到，两个方向都是 `⊥*-rec`{.Agda}。
<!--ja-->
結合子は `∧̃-small`{.Agda}、`∨̃-small`{.Agda}、`⇒̃-small`{.Agda} により小さな複製を保つ。これらは帰納法の仮定が与える二つの部分の小さな複製に適用する。偽の論理式は `sizeBy`{.Agda} により偽の命題 `⊥`{.Agda} を小さな複製とし、どちらの向きも `⊥*-rec`{.Agda} である。
<!--/-->

```agda
  Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = ∧̃-small (γ ⊨ φ) (γ ⊨ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = ∨̃-small (γ ⊨ φ) (γ ⊨ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = ⇒̃-small (γ ⊨ φ) (γ ⊨ ψ) (Δ₀-small dφ γ) (Δ₀-small dψ γ)
  Δ₀-small δ-⊥ γ = sizeBy ⊥̃ ⊥ (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
```

<!--en-->
A bounded universal quantifier `∀̇∈ t φ`{.Agda} ranges over the members of the set `⟦ t ⟧ γ`{.Agda}. Having a small copy is a null proposition (`nullHasSize`{.Agda}), and the set is merely presented as `sett X ix`{.Agda} (`presented`{.Agda}). We therefore eliminate that presentation with `rec♯`{.Agda} and apply `Bounded.all-small`{.Agda} to the body `φ`{.Agda} in the extended environment, whose small copies come from the induction hypothesis.
<!--zh-->
有界全称量词 `∀̇∈ t φ`{.Agda} 的范围是集合 `⟦ t ⟧ γ`{.Agda} 的成员。拥有小副本是零化命题 (`nullHasSize`{.Agda})，而该集合仅仅被呈现为 `sett X ix`{.Agda} (`presented`{.Agda})。因此我们用 `rec♯`{.Agda} 消去这个呈现，并把 `Bounded.all-small`{.Agda} 作用于扩张环境中的公式体 `φ`{.Agda}，它的小副本来自归纳假设。
<!--ja-->
有界全称量化子 `∀̇∈ t φ`{.Agda} は集合 `⟦ t ⟧ γ`{.Agda} の成員を範囲とする。小さな複製をもつことは零化命題であり (`nullHasSize`{.Agda})、この集合は単に `sett X ix`{.Agda} として提示されている (`presented`{.Agda})。そこで `rec♯`{.Agda} でその提示を除去し、拡張した環境での本体 `φ`{.Agda} に `Bounded.all-small`{.Agda} を適用する。その小さな複製は帰納法の仮定から来る。
<!--/-->

```agda
  Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ =
    rec♯ (Small ((γ ⊨ ∀̇∈ t φ) .fst)) (nullHasSize ((γ ⊨ ∀̇∈ t φ) .fst) ((γ ⊨ ∀̇∈ t φ) .snd))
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
    rec♯ (Small ((γ ⊨ ∃̇∈ t φ) .fst)) (nullHasSize ((γ ⊨ ∃̇∈ t φ) .fst) ((γ ⊨ ∃̇∈ t φ) .snd))
      (λ pr → Bounded.some-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
                (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
      (presented (⟦ t ⟧ γ))
```

<!--en-->
The stable reading interprets the same formulas at the structure `Stable.𝒮ᵥ`{.Agda} with the truth values `stableTruth V♯`{.Agda}, at the same interpretation of constants. A term has the same value in the two readings (`sameValue`{.Agda}): constants and variables are evaluated alike, and the two evaluations differ only in the structure that indexes them.
<!--zh-->
稳定读法在结构 `Stable.𝒮ᵥ`{.Agda} 处以真值 `stableTruth V♯`{.Agda} 解释同样的公式，常元的解释也相同。词项在两种读法中取值相同 (`sameValue`{.Agda})：常元与变元的求值方式一样，两种求值只在为它们编索引的结构上不同。
<!--ja-->
安定な読み方は、同じ論理式を構造 `Stable.𝒮ᵥ`{.Agda} で真理値 `stableTruth V♯`{.Agda} により、同じ定数の解釈で読む。項は二つの読み方で同じ値をとる (`sameValue`{.Agda})。定数と変数は同じように評価され、二つの評価はそれらを添字づける構造だけが異なる。
<!--/-->

```agda
  private module St = FOL.Semantics.At Stable.𝒮ᵥ (stableTruth V♯) K ι
  sameValue : ∀ {n} (t : Term K n) (γ : Vec S n) → ⟦ t ⟧ γ ≡ St.⟦ t ⟧ γ
  sameValue (con c) γ = refl
  sameValue (var i) γ = refl
```

<!--en-->
**Lemma** (`agreeΔ₀`{.Agda}) The sheaf reading and the stable reading of a `Δ₀`{.Agda} formula imply each other, without any assumption.
<!--zh-->
**引理** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} 公式的层读法与稳定读法互相蕴涵，无需任何假设。
<!--ja-->
**補題** (`agreeΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式の層の読み方と安定な読み方は、仮定なしに互いに導き合う。
<!--/-->

```agda
  agreeΔ₀ : ∀ {n} {φ : Formula K n} → Δ₀ φ → (γ : Vec S n)
          → (⟨ γ ⊨ φ ⟩♯ → ⟨ γ St.⊨ φ ⟩♯) × (⟨ γ St.⊨ φ ⟩♯ → ⟨ γ ⊨ φ ⟩♯)
```

<!--en-->
**Proof** By induction on the derivation of `Δ₀ φ`{.Agda}. Membership and equality are converted by the maps of the sealed stable relations, along `sameValue`{.Agda}.
<!--zh-->
**证明** 对 `Δ₀ φ`{.Agda} 的推导归纳。成员关系与相等由封装的稳定关系的映射沿 `sameValue`{.Agda} 转换。
<!--ja-->
**証明** `Δ₀ φ`{.Agda} の導出についての帰納による。帰属と相等は、封じた安定な関係の写像により `sameValue`{.Agda} に沿って変換する。
<!--/-->

```agda
  agreeΔ₀ (δ-∈ {t = t} {u}) γ =
      (λ m → Stable.∈← (subst2 _∈ᵗ_ (sameValue t γ) (sameValue u γ) m))
    , (λ m → subst2 _∈ᵗ_ (sym (sameValue t γ)) (sym (sameValue u γ)) (Stable.∈→ m))
```

<!--en-->
Equality is read in the same way, with `Stable.≈←`{.Agda} and `Stable.≈→`{.Agda}.
<!--zh-->
等词以同样方式用 `Stable.≈←`{.Agda} 与 `Stable.≈→`{.Agda} 来读。
<!--ja-->
等号も同じように `Stable.≈←`{.Agda} と `Stable.≈→`{.Agda} で読む。
<!--/-->

```agda
  agreeΔ₀ (δ-≐ {t = t} {u}) γ =
      (λ p → Stable.≈← (sym (sameValue t γ) ∙ p ∙ sameValue u γ))
    , (λ p → sameValue t γ ∙ Stable.≈→ p ∙ sym (sameValue u γ))
```

<!--en-->
Conjunction is the same type former in both readings, so the induction hypotheses convert its parts.
<!--zh-->
合取在两种读法中是相同的类型构造，所以归纳假设逐部分转换。
<!--ja-->
連言は二つの読み方で同じ型の構成なので、帰納法の仮定が各部分を変換する。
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
Falsity is empty in both readings, and the bounded universal quantifier is a function in both, with the membership in its bound converted along `sameValue`{.Agda}.
<!--zh-->
假在两种读法中都是空的；有界全称量词在两种读法中都是函数，界中的成员关系沿 `sameValue`{.Agda} 转换。
<!--ja-->
偽はどちらの読み方でも空であり、有界全称量化子はどちらでも関数である。上界への帰属は `sameValue`{.Agda} に沿って変換する。
<!--/-->

```agda
  agreeΔ₀ δ-⊥ γ = (λ b → ⊥*-rec b) , (λ b → ⊥*-rec b)
  agreeΔ₀ (δ-∀∈ {t = t} dφ) γ =
      (λ h x m → agreeΔ₀ dφ (x ∷ γ) .fst (h x (subst (x ∈ᵗ_) (sym (sameValue t γ)) (Stable.∈→ m))))
    , (λ h x m → agreeΔ₀ dφ (x ∷ γ) .snd (h x (Stable.∈← (subst (x ∈ᵗ_) (sameValue t γ) m))))
```

<!--en-->
Disjunction and the bounded existential quantifier are sheaf existentials in one reading and double negations in the other. A sheaf existential gives the double negation (`∥∥♯→¬¬`{.Agda}). Conversely, a sheaf truth value of a `Δ₀`{.Agda} formula is null and has a small copy, so it is stable (`null→stableˢ`{.Agda}), and the double negation suffices.
<!--zh-->
析取与有界存在量词在一种读法中是层化存在量化，在另一种读法中是双重否定。层化存在量化给出双重否定 (`∥∥♯→¬¬`{.Agda})。反过来，`Δ₀`{.Agda} 公式在层读法中的真值是零化的并且有小副本，所以它是稳定的 (`null→stableˢ`{.Agda})，有双重否定就够了。
<!--ja-->
選言と有界存在量化子は、一方の読み方では層化存在量化であり、他方では二重否定である。層化存在量化は二重否定を与える (`∥∥♯→¬¬`{.Agda})。逆に、`Δ₀`{.Agda} の論理式の層の読み方での真理値は零化的で小さな複製をもつので安定であり (`null→stableˢ`{.Agda})、二重否定で足りる。
<!--/-->

```agda
  agreeΔ₀ (δ-∨ {φ = φ} {ψ} dφ dψ) γ =
      (λ s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ a → inl (agreeΔ₀ dφ γ .fst a)) (λ b → inr (agreeΔ₀ dψ γ .fst b))) s))
    , (λ nn → null→stableˢ ((γ ⊨ φ ∨̇ ψ) .fst) (Δ₀-small (δ-∨ dφ dψ) γ) ((γ ⊨ φ ∨̇ ψ) .snd) λ k →
        nn (rec₁ isProp⊥ λ s → k ∣ ⊎-rec (λ a → inl (agreeΔ₀ dφ γ .snd a)) (λ b → inr (agreeΔ₀ dψ γ .snd b)) s ∣♯))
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
      (λ s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , Stable.∈← (subst (x ∈ᵗ_) (sameValue t γ) m) , agreeΔ₀ dφ (x ∷ γ) .fst h) s))
    , (λ nn → null→stableˢ ((γ ⊨ ∃̇∈ t φ) .fst) (Δ₀-small (δ-∃∈ {t = t} dφ) γ) ((γ ⊨ ∃̇∈ t φ) .snd) λ k →
        nn (rec₁ isProp⊥ λ (x , m , h) →
          k ∣ x , subst (x ∈ᵗ_) (sym (sameValue t γ)) (Stable.∈→ m) , agreeΔ₀ dφ (x ∷ γ) .snd h ∣♯))
```

</div>
</details>

<!--en-->
The two lemmas leave the private module under their own names, so that the chapters on the constructible universe can import them from this one.
<!--zh-->
这两个引理以自己的名字离开私有模块，因此关于可构造宇宙的各章可以从本章导入它们。
<!--ja-->
二つの補題は自分の名前で private モジュールの外へ出される。そのため構成可能宇宙についての章は、本章からそれらを取り込める。
<!--/-->

```agda
open SheafReading public using ( Δ₀-small; agreeΔ₀ )
```

<!--en-->
From here on, formulas are read in the model: the semantics of `FOL.Semantics`{.Agda} at the structure `Stable.𝒮ᵥ`{.Agda}, with the truth values `stableTruth V♯`{.Agda} and the identity interpretation of constants.
<!--zh-->
从这里开始，公式在模型中读出：即 `FOL.Semantics`{.Agda} 在结构 `Stable.𝒮ᵥ`{.Agda} 处的语义，真值为 `stableTruth V♯`{.Agda}，常元取恒等解释。
<!--ja-->
ここからは論理式をモデルの中で読む。すなわち、構造 `Stable.𝒮ᵥ`{.Agda} での `FOL.Semantics`{.Agda} の意味論であり、真理値は `stableTruth V♯`{.Agda}、定数は恒等解釈である。
<!--/-->

```agda
open FOL.Semantics Stable.𝒮ᵥ (stableTruth V♯) using ( module At )
open At S (λ x → x) using ( _⊨_ )
```

<!--en-->
A small copy of a truth value of `Ω♯ (ℓ-suc ℓ)`{.Agda} is a small truth value (`code♯`{.Agda}). The truth value is null at its own level, hence at level `ℓ`{.Agda} by `lowerNull`{.Agda}, and nullness passes along the equivalence to the copy. Separation by a formula is then separation by the code of its truth value.
<!--zh-->
`Ω♯ (ℓ-suc ℓ)`{.Agda} 的真值的小副本是一个小真值 (`code♯`{.Agda})。该真值在自身等级上是零化的，由 `lowerNull`{.Agda} 在等级 `ℓ`{.Agda} 上也是零化的，而零化性沿等价传到副本。于是按公式分离就是按其真值的编码分离。
<!--ja-->
`Ω♯ (ℓ-suc ℓ)`{.Agda} の真理値の小さな複製は小さな真理値である (`code♯`{.Agda})。その真理値は自分のレベルで零化的であり、`lowerNull`{.Agda} によりレベル `ℓ`{.Agda} でも零化的であって、零化性は同値に沿って複製へ移る。すると論理式による分出は、その真理値の符号による分出である。
<!--/-->

```agda
code♯ : (A : Ω♯ (ℓ-suc ℓ)) → hasSize ℓ (A .fst) → Ω♯ ℓ
code♯ A (Q , e) = Q , λ P d f → equivFun e (lowerNull (A .fst) (A .snd) P d λ p → invEq e (f p))
```

<!--en-->
**Lemma** (`separationBy`{.Agda}) If the truth value of a formula `φ`{.Agda} has a small copy at every set `x`{.Agda}, then the elements of `a`{.Agda} satisfying `φ`{.Agda} form a set. The set is the separation `separate₀ Q a`{.Agda} by the small truth value `Q x`{.Agda}. The two directions given to `realize`{.Agda} convert between `Q x`{.Agda} and the truth value of `φ`{.Agda} by the equivalence `sm x .snd`{.Agda}, and the membership in `a`{.Agda} by the read lemmas.
<!--zh-->
**引理** (`separationBy`{.Agda}) 若公式 `φ`{.Agda} 的真值在每个集合 `x`{.Agda} 处都有小副本，则 `a`{.Agda} 中满足 `φ`{.Agda} 的元素构成一个集合。这个集合是按小真值 `Q x`{.Agda} 的分离 `separate₀ Q a`{.Agda}。交给 `realize`{.Agda} 的两个方向，用等价 `sm x .snd`{.Agda} 在 `Q x`{.Agda} 与 `φ`{.Agda} 的真值之间转换，并用读取引理转换在 `a`{.Agda} 中的成员关系。
<!--ja-->
**補題** (`separationBy`{.Agda}) 論理式 `φ`{.Agda} の真理値がすべての集合 `x`{.Agda} で小さな複製をもつなら、`φ`{.Agda} を満たす `a`{.Agda} の要素は集合をなす。その集合は、小さな真理値 `Q x`{.Agda} による分出 `separate₀ Q a`{.Agda} である。`realize`{.Agda} に渡す二つの向きは、同値 `sm x .snd`{.Agda} によって `Q x`{.Agda} と `φ`{.Agda} の真理値の間を変換し、`a`{.Agda} への帰属を読み取りの補題で変換する。
<!--/-->

```agda
separationBy : (a : S) (φ : Formula S 1) → ((x : S) → hasSize ℓ (((x ∷ []) ⊨ φ) .fst))
             → isContr (SetOf (λ x → (x ∈ˢ a) T.∧ ((x ∷ []) ⊨ φ)))
separationBy a φ sm = realize _ (separate₀ Q a)
  (λ x m → Stable.∈← (separate₀→ Q x a m .fst) , invEq (sm x .snd) (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (Stable.∈→ (h .fst)) (equivFun (sm x .snd) (h .snd)))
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
**Lemma** (`separationΔ₀`{.Agda}) Separation by a `Δ₀`{.Agda} formula is the special case in which the small copies come from `Δ₀-small`{.Agda} at the identity interpretation, carried to the stable reading by `agreeΔ₀`{.Agda}.
<!--zh-->
**引理** (`separationΔ₀`{.Agda}) 按 `Δ₀`{.Agda} 公式的分离是这样的特例：小副本来自恒等解释下的 `Δ₀-small`{.Agda}，并由 `agreeΔ₀`{.Agda} 带到稳定读法。
<!--ja-->
**補題** (`separationΔ₀`{.Agda}) `Δ₀`{.Agda} の論理式による分出は、小さな複製が恒等解釈での `Δ₀-small`{.Agda} から来て、`agreeΔ₀`{.Agda} により安定な読み方へ運ばれる特別な場合である。
<!--/-->

```agda
separationΔ₀ : SeparationΔ₀
separationΔ₀ a φ dφ = separationBy a φ λ x → let s = Δ₀-small (λ y → y) dφ (x ∷ []) ; e = agreeΔ₀ (λ y → y) dφ (x ∷ []) in
  s .fst , propBiimpl→Equiv ⟨ ((x ∷ []) ⊨ φ) .fst ⟩isProp ⟨ s .fst ⟩isProp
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

并与幂集需要对每个集合都有一个从其元素出发的函数，而这正是前几章的呈现所提供的。它们只取自 Ω♯ 降级。
<!--ja-->
## 持ち上げ

和集合と冪集合は、すべての集合についてその要素からの関数を必要とし、それを与えるのが前の諸章の提示である。これらは Ω♯ リサイズだけから得られる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lift₀ (Ω♯r : Ω♯Resizing ℓ) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The chapter on set constructions provides the union `⋃_`{.Agda} and the power set `𝒫V`{.Agda}, with their membership laws stated for the membership `_∈ᵗ_`{.Agda} of the hierarchy chapter.
<!--zh-->
集合构造一章提供并 `⋃_`{.Agda} 与幂集 `𝒫V`{.Agda}，其成员关系规律对累积层级一章的成员关系 `_∈ᵗ_`{.Agda} 陈述。
<!--ja-->
集合の構成の章は、和集合 `⋃_`{.Agda} と冪集合 `𝒫V`{.Agda} を与え、その帰属の法則は累積階層の章の帰属 `_∈ᵗ_`{.Agda} について述べられている。
<!--/-->

```agda
  open import V.Constructions {ℓ} Ω♯r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )
```

<!--en-->
**Lemma** (`unionZ`{.Agda}) The union `⋃ a`{.Agda} realizes the condition that some member of `a`{.Agda} contains `x`{.Agda}, in the existence of the stable reading. A member of the union lies, by `⋃→`{.Agda}, in some member of `a`{.Agda} in the sense of the sheaf existential; its two memberships become stable by `Stable.∈←`{.Agda}, and `∥∥♯→¬¬`{.Agda} passes to the double negation. Conversely, membership in the union is stable, so under a refutation `k`{.Agda} of it a member of `a`{.Agda} containing `x`{.Agda} may be assumed, and `⋃←`{.Agda} puts `x`{.Agda} in the union, against `k`{.Agda}.
<!--zh-->
**引理** (`unionZ`{.Agda}) 并 `⋃ a`{.Agda} 实现「`a`{.Agda} 的某个元素包含 `x`{.Agda}」这一条件，存在取稳定读法的意义。由 `⋃→`{.Agda}，并的元素在层化存在量化的意义下位于 `a`{.Agda} 的某个元素中；它的两个成员关系由 `Stable.∈←`{.Agda} 变成稳定的，`∥∥♯→¬¬`{.Agda} 再过渡到双重否定。反过来，属于并的成员关系是稳定的，所以在它的反驳 `k`{.Agda} 之下，可以假设 `a`{.Agda} 有包含 `x`{.Agda} 的元素，而 `⋃←`{.Agda} 把 `x`{.Agda} 放进并中，与 `k`{.Agda} 矛盾。
<!--ja-->
**補題** (`unionZ`{.Agda}) 和集合 `⋃ a`{.Agda} は、安定な読み方の存在の意味で「`a`{.Agda} のある要素が `x`{.Agda} を含む」という条件を実現する。和集合の要素は、`⋃→`{.Agda} により層化存在量化の意味で `a`{.Agda} のある要素に属する。その二つの帰属は `Stable.∈←`{.Agda} で安定になり、`∥∥♯→¬¬`{.Agda} が二重否定へ移る。逆に、和集合への帰属は安定なので、その反駁 `k`{.Agda} のもとで `x`{.Agda} を含む `a`{.Agda} の要素を仮定してよく、`⋃←`{.Agda} が `x`{.Agda} を和集合に入れて `k`{.Agda} と矛盾させる。
<!--/-->

```agda
  unionZ : Union
  unionZ a = realize _ (⋃ a)
    (λ x m → ∥∥♯→¬¬ (map♯ (λ u → u .fst , Stable.∈← (u .snd .fst) , Stable.∈← (u .snd .snd)) (⋃→ m)))
    (λ x nn → Stable.stable∈ x (⋃ a) λ k → nn (rec₁ isProp⊥ λ u →
       k (⋃← ∣ u .fst , Stable.∈→ (u .snd .fst) , Stable.∈→ (u .snd .snd) ∣♯)))
```

<!--en-->
**Lemma** (`powerZ`{.Agda}) The set `𝒫V a`{.Agda} realizes the condition of being included in `a`{.Agda} in the stable reading (`Model._⊆ˢ_`{.Agda}), a function between stable memberships. The laws `power→`{.Agda} and `power←`{.Agda} relate membership in `𝒫V a`{.Agda} to the inclusion of membership types, and the read lemmas convert each membership.
<!--zh-->
**引理** (`powerZ`{.Agda}) 集合 `𝒫V a`{.Agda} 实现稳定读法中「包含于 `a`{.Agda}」这一条件 (`Model._⊆ˢ_`{.Agda})，即稳定成员关系之间的函数。规律 `power→`{.Agda} 与 `power←`{.Agda} 把属于 `𝒫V a`{.Agda} 的成员关系与成员关系类型之间的包含联系起来，读取引理转换每一个成员关系。
<!--ja-->
**補題** (`powerZ`{.Agda}) 集合 `𝒫V a`{.Agda} は、安定な読み方で `a`{.Agda} に含まれるという条件 (`Model._⊆ˢ_`{.Agda})、すなわち安定な帰属の間の関数を実現する。法則 `power→`{.Agda} と `power←`{.Agda} は `𝒫V a`{.Agda} への帰属を帰属の型の包含に結びつけ、読み取りの補題が各帰属を変換する。
<!--/-->

```agda
  powerZ : PowerSet
  powerZ a = realize _ (𝒫V a)
    (λ x m z k → Stable.∈← (power→ m z (Stable.∈→ k)))
    (λ x h → power← λ z k → Stable.∈→ (h z (Stable.∈← k)))
```

</div>
</details>

<!--en-->
Separation for an arbitrary formula needs a small copy of a truth value with unbounded quantifiers. That truth value is a stable proposition at level `ℓ-suc ℓ`{.Agda}, and stable resizing supplies the copy (`separationStableResizing`{.Agda}). No presentation is used.
<!--zh-->
对任意公式的分离需要带无界量词的真值的小副本。这样的真值是等级 `ℓ-suc ℓ`{.Agda} 上的稳定命题，稳定命题降级提供这个副本 (`separationStableResizing`{.Agda})。过程中不用任何呈现。
<!--ja-->
任意の論理式による分出には、有界でない量化子を含む真理値の小さな複製が必要である。その真理値はレベル `ℓ-suc ℓ`{.Agda} の安定な命題であり、安定命題リサイズが複製を与える (`separationStableResizing`{.Agda})。提示はまったく使わない。
<!--/-->

```agda
separationStableResizing : StableResizing ℓ → Separation
separationStableResizing sr a φ = separationBy a φ λ x → sr (((x ∷ []) ⊨ φ) .fst) (((x ∷ []) ⊨ φ) .snd)
```

<!--en-->
Replacement states its hypothesis in the truth values: every member of `a`{.Agda} has exactly one value, a unique existence of the stable reading. The proof has two steps. With the values given as data, the image exists with no assumption (`replacementZ`{.Agda} below). Turning the hypothesis into such data is extraction of a uniquely described set, which is the description principle.

The image will be built by `elimProp`{.Agda} on the domain, and the gluing case needs that the existence of a realization is null at level `ℓ`{.Agda} (`nullSetOf`{.Agda}).
<!--zh-->
替换在真值中陈述它的前提：`a`{.Agda} 的每个元素恰有一个值，这是稳定读法中的唯一存在。证明分两步。当值作为数据给出时，像无需任何假设就存在 (下面的 `replacementZ`{.Agda})。把前提变成这样的数据，就是提取一个被唯一刻画的集合，这正是描述原理。

像将由对定义域的 `elimProp`{.Agda} 构造，而粘合的情形需要：实现的存在在等级 `ℓ`{.Agda} 上是零化的 (`nullSetOf`{.Agda})。
<!--ja-->
置換は仮定を真理値で述べる。`a`{.Agda} の各要素はちょうど一つの値をもつ、という安定な読み方の一意存在である。証明は二段階からなる。値がデータとして与えられれば、像は仮定なしに存在する (下の `replacementZ`{.Agda})。仮定をそのようなデータに変えることは、一意に記述される集合を取り出すことであり、それが記述原理である。

像は定義域についての `elimProp`{.Agda} で作られ、貼り合わせの場合には、実現が存在することがレベル `ℓ`{.Agda} で零化的であること (`nullSetOf`{.Agda}) が要る。
<!--/-->

```agda
nullSetOf : (Q : S → Ω♯ (ℓ-suc ℓ)) → isNull ℓ (SetOf Q , λ u v → setOf-unique extensionalZ Q u .snd v)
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
These sets are glued along the irrefutable proposition `P`{.Agda}, since the hierarchy is a sheaf at level `ℓ`{.Agda} (`isSheafV♯`{.Agda}).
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
For each `p`{.Agda}, the glued set agrees with `g p`{.Agda} by `glueSheaf-β`{.Agda}, and `g p`{.Agda} realizes `Q`{.Agda} by the realization `f p`{.Agda}; so the truth values `x ∈ˢ v`{.Agda} and `Q x`{.Agda} agree under each proof of `P`{.Agda}.
<!--zh-->
对每个 `p`{.Agda}，粘合所得的集合由 `glueSheaf-β`{.Agda} 与 `g p`{.Agda} 一致，而 `g p`{.Agda} 由实现 `f p`{.Agda} 实现 `Q`{.Agda}；所以在 `P`{.Agda} 的每个证明之下，真值 `x ∈ˢ v`{.Agda} 与 `Q x`{.Agda} 一致。
<!--ja-->
各 `p`{.Agda} について、貼り合わせた集合は `glueSheaf-β`{.Agda} により `g p`{.Agda} と一致し、`g p`{.Agda} は実現 `f p`{.Agda} によって `Q`{.Agda} を実現する。したがって `P`{.Agda} の各証明のもとで、真理値 `x ∈ˢ v`{.Agda} と `Q x`{.Agda} は一致する。
<!--/-->

```agda
  path : (x : S) (p : ⟨ P ⟩) → (x ∈ˢ v) ≡ Q x
  path x p = cong (x ∈ˢ_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x
```

<!--en-->
The specification follows by separating truth values along `P`{.Agda}. Both truth values are stable, hence null at level `ℓ`{.Agda} by `lowerNull`{.Agda}, so each direction holds as soon as it holds under every proof of `P`{.Agda}, where the path transports it.
<!--zh-->
规格由沿 `P`{.Agda} 分离真值得到。两个真值都是稳定的，由 `lowerNull`{.Agda} 在等级 `ℓ`{.Agda} 上是零化的，所以只要每个方向在 `P`{.Agda} 的每个证明之下成立，它就成立，而在那里路径负责传输。
<!--ja-->
仕様は `P`{.Agda} に沿って真理値を分離することで得られる。二つの真理値はどちらも安定なので、`lowerNull`{.Agda} によりレベル `ℓ`{.Agda} で零化的である。したがって各向きは、`P`{.Agda} の各証明のもとで成り立てば成り立ち、そこではパスが輸送を担う。
<!--/-->

```agda
  spec : (x : S) → (x ∈ˢ v) ≡ Q x
  spec x = Ω♯≡ (λ m → lowerNull (Q x .fst) (Q x .snd) P d λ p → subst ⟨_⟩♯ (path x p) m)
               (λ q → lowerNull ((x ∈ˢ v) .fst) ((x ∈ˢ v) .snd) P d λ p → subst ⟨_⟩♯ (sym (path x p)) q)
```

<!--en-->
The statement of replacement fixes a formula `φ`{.Agda} with two free variables, `y`{.Agda} for the value and `x`{.Agda} for the argument. If `φ`{.Agda} defines a function on the members of a set `a`{.Agda}, the image is the set of its values. The proof is by `elimProp`{.Agda} on `a`{.Agda}: the conclusion is null, so `a`{.Agda} may be taken to be `sett X ix`{.Agda} or a gluing. The module fixes `φ`{.Agda}.
<!--zh-->
替换的陈述固定一个带两个自由变元的公式 `φ`{.Agda}，其中 `y`{.Agda} 表示值，`x`{.Agda} 表示自变量。若 `φ`{.Agda} 在集合 `a`{.Agda} 的元素上定义了一个函数，则像就是它的值所成的集合。证明对 `a`{.Agda} 用 `elimProp`{.Agda}：结论是零化命题，所以可以把 `a`{.Agda} 取成 `sett X ix`{.Agda} 或一个粘合。该模块固定 `φ`{.Agda}。
<!--ja-->
置換の主張は、二つの自由変数をもつ論理式 `φ`{.Agda} を固定する。`y`{.Agda} は値、`x`{.Agda} は引数である。`φ`{.Agda} が集合 `a`{.Agda} の要素の上の関数を定めるなら、像はその値の集合である。証明は `a`{.Agda} についての `elimProp`{.Agda} による。結論は零化命題なので、`a`{.Agda} は `sett X ix`{.Agda} または貼り合わせにとってよい。このモジュールは `φ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : Formula S 2) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The condition on `y`{.Agda} is that some member `x`{.Agda} of `a`{.Agda} satisfies `φ`{.Agda} at the pair `y`{.Agda}, `x`{.Agda}, in the existence of the stable reading. We call it `Img a y`{.Agda}; it is the condition in the conclusion of the axiom.
<!--zh-->
关于 `y`{.Agda} 的条件是：在稳定读法的存在意义下，`a`{.Agda} 的某个元素 `x`{.Agda} 使 `φ`{.Agda} 在序对 `y`{.Agda}、`x`{.Agda} 处成立。我们把它记作 `Img a y`{.Agda}；它就是公理结论中的条件。
<!--ja-->
`y`{.Agda} に対する条件は、安定な読み方の存在の意味で、`a`{.Agda} のある要素 `x`{.Agda} について `φ`{.Agda} が対 `y`{.Agda}、`x`{.Agda} で成り立つことである。これを `Img a y`{.Agda} と書く。公理の結論に現れる条件である。
<!--/-->

```agda
  private
    Img : S → S → Ω♯ (ℓ-suc ℓ)
    Img a y = T.∃[ (λ x → (x ∈ˢ a) T.∧ ((y ∷ x ∷ []) ⊨ φ)) ]
```

<!--en-->
The data form of the hypothesis says that `φ`{.Agda} is functional on `a`{.Agda}: each stable member `x`{.Agda} has a contractible type of values `y`{.Agda} with `φ`{.Agda}. We call this type `Fun a`{.Agda}.
<!--zh-->
前提的数据形式说 `φ`{.Agda} 在 `a`{.Agda} 上是函数式的：每个稳定元素 `x`{.Agda} 都有由使 `φ`{.Agda} 成立的值 `y`{.Agda} 所成的可缩类型。我们把这个类型记作 `Fun a`{.Agda}。
<!--ja-->
仮定のデータの形は、`φ`{.Agda} が `a`{.Agda} の上で関数的であること、すなわち各安定な要素 `x`{.Agda} について `φ`{.Agda} を満たす値 `y`{.Agda} の型が可縮であることを述べる。この型を `Fun a`{.Agda} と書く。
<!--/-->

```agda
    Fun : S → Type (ℓ-suc ℓ)
    Fun a = (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)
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
The value `F x`{.Agda} is the center of the contractible type of values that `fc`{.Agda} gives at the stable member `ix x`{.Agda}.
<!--zh-->
值 `F x`{.Agda} 是 `fc`{.Agda} 在稳定元素 `ix x`{.Agda} 处给出的可缩值类型的中心。
<!--ja-->
値 `F x`{.Agda} は、`fc`{.Agda} が安定な要素 `ix x`{.Agda} で与える可縮な値の型の中心である。
<!--/-->

```agda
      F : X → S
      F x = fc (ix x) (Stable.∈← ∣ x , refl ∣♯) .fst .fst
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
**Lemma** (`out`{.Agda}) A member of the image satisfies `Img a y`{.Agda}. Its index `x`{.Agda} gives the witness `ix x`{.Agda}, a stable member of `a`{.Agda}, and `φ`{.Agda} holds at the value `F x`{.Agda} by the choice of `F`{.Agda}, after transport along the path of the index. The sheaf existential of the index becomes a double negation by `∥∥♯→¬¬`{.Agda}.
<!--zh-->
**引理** (`out`{.Agda}) 像的元素满足 `Img a y`{.Agda}。它的索引 `x`{.Agda} 给出见证 `ix x`{.Agda}，它是 `a`{.Agda} 的稳定元素；而由 `F`{.Agda} 的选取，`φ`{.Agda} 在值 `F x`{.Agda} 处成立，再沿索引的路径传输。索引的层化存在量化由 `∥∥♯→¬¬`{.Agda} 变成双重否定。
<!--ja-->
**補題** (`out`{.Agda}) 像の要素は `Img a y`{.Agda} を満たす。その添字 `x`{.Agda} は `a`{.Agda} の安定な要素である証人 `ix x`{.Agda} を与え、`F`{.Agda} の選び方により `φ`{.Agda} は値 `F x`{.Agda} で成り立ち、添字のパスに沿って輸送する。添字の層化存在量化は `∥∥♯→¬¬`{.Agda} によって二重否定になる。
<!--/-->

```agda
      out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
      out y m = ∥∥♯→¬¬ (map♯ (λ u → ix (u .fst) , Stable.∈← ∣ u .fst , refl ∣♯
        , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                (fc (ix (u .fst)) (Stable.∈← ∣ u .fst , refl ∣♯) .fst .snd)) m)
```

<!--en-->
**Lemma** (`inn`{.Agda}) Conversely, suppose that `y`{.Agda} satisfies `Img a y`{.Agda}. Membership in the image is stable, so it suffices to refute a refutation `k`{.Agda} of it. Under the double negation a witness `w`{.Agda} may be assumed: a stable member of `a`{.Agda} with `φ`{.Agda} at `y`{.Agda}. Its membership in `sett X ix`{.Agda}, read by `Stable.∈→`{.Agda}, is a sheaf existential of an index, which `absurd♯`{.Agda} eliminates into the contradiction.
<!--zh-->
**引理** (`inn`{.Agda}) 反过来，设 `y`{.Agda} 满足 `Img a y`{.Agda}。属于像的成员关系是稳定的，所以只需反驳它的一个反驳 `k`{.Agda}。在双重否定之下可以假设有见证 `w`{.Agda}：`a`{.Agda} 的一个稳定元素，使 `φ`{.Agda} 在 `y`{.Agda} 处成立。经 `Stable.∈→`{.Agda} 读出后，它属于 `sett X ix`{.Agda} 的成员关系是某个索引的层化存在量化，`absurd♯`{.Agda} 把它消去到矛盾。
<!--ja-->
**補題** (`inn`{.Agda}) 逆に、`y`{.Agda} が `Img a y`{.Agda} を満たすとする。像への帰属は安定なので、その反駁 `k`{.Agda} を反駁すればよい。二重否定のもとで証人 `w`{.Agda}、すなわち `y`{.Agda} で `φ`{.Agda} を成り立たせる `a`{.Agda} の安定な要素を仮定してよい。その `sett X ix`{.Agda} への帰属は、`Stable.∈→`{.Agda} で読むと添字の層化存在量化であり、`absurd♯`{.Agda} がそれを矛盾へ除去する。
<!--/-->

```agda
      inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
      inn y nn = Stable.stable∈ y image λ k → nn (rec₁ isProp⊥ λ w → absurd♯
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
                   (fc (ix (u .fst)) (Stable.∈← ∣ u .fst , refl ∣♯) .snd
                     (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
```

<!--en-->
The index comes from the stable membership of the witness in `a`{.Agda}.
<!--zh-->
索引来自见证属于 `a`{.Agda} 的稳定成员关系。
<!--ja-->
添字は、証人の `a`{.Agda} への安定な帰属から得られる。
<!--/-->

```agda
          (Stable.∈→ (w .snd .fst)))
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
A stable member of `h p`{.Agda} is a stable member of the glued set by the gluing law, so `φ`{.Agda} is functional on `h p`{.Agda}, and the induction hypothesis gives a realization of its image. These realizations, transported along the gluing laws, glue along `P`{.Agda} by `nullSetOf`{.Agda}, and `setOf-unique`{.Agda} shows that the result is unique.
<!--zh-->
由粘合律，`h p`{.Agda} 的稳定元素是粘合集合的稳定元素，所以 `φ`{.Agda} 在 `h p`{.Agda} 上是函数式的，归纳假设给出它的像的一个实现。这些实现沿粘合律传输后，由 `nullSetOf`{.Agda} 沿 `P`{.Agda} 粘合，而 `setOf-unique`{.Agda} 说明结果是唯一的。
<!--ja-->
貼り合わせの法則により `h p`{.Agda} の安定な要素は貼り合わせた集合の安定な要素なので、`φ`{.Agda} は `h p`{.Agda} の上で関数的であり、帰納法の仮定がその像の実現を与える。これらの実現を貼り合わせの法則に沿って輸送すると、`nullSetOf`{.Agda} により `P`{.Agda} に沿って貼り合わされ、`setOf-unique`{.Agda} が結果の一意性を示す。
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
**引理** (`replacementZ`{.Agda}) 值作为数据给出的替换对每个集合 `a`{.Agda} 成立，无需任何假设。命题 `Goal a`{.Agda} 是命题，所以 `elimProp`{.Agda} 把它化归为 `settCase`{.Agda} 与 `glueCase`{.Agda} 两种情形。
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
Replacement takes the description principle `ds`{.Agda}. The lemma `replacement-from-data`{.Agda} of `FOL.ZFModel`{.Agda} turns the data form `replacementZ`{.Agda} into the axiom, given that the truth values extract unique witnesses, which is `describe ds`{.Agda}, and that a stable equality gives a path, which is `Stable.≈→`{.Agda}.
<!--zh-->
替换取描述原理 `ds`{.Agda}。`FOL.ZFModel`{.Agda} 的引理 `replacement-from-data`{.Agda} 把数据形式 `replacementZ`{.Agda} 变成公理，条件是真值能提取唯一的见证，这就是 `describe ds`{.Agda}，以及稳定的相等给出路径，这就是 `Stable.≈→`{.Agda}。
<!--ja-->
置換は記述原理 `ds`{.Agda} をとる。`FOL.ZFModel`{.Agda} の補題 `replacement-from-data`{.Agda} は、真理値が一意な証人を取り出せること (`describe ds`{.Agda}) と、安定な相等がパスを与えること (`Stable.≈→`{.Agda}) のもとで、データの形 `replacementZ`{.Agda} を公理に変える。
<!--/-->

```agda
  ; hasReplacement = replacement-from-data (describe ds) Stable.≈→ (λ a φ → replacementZ φ a)
  ; hasPower       = Lift₀.powerZ Ω♯r }
```

<!--en-->
**Theorem** (`V⊨ZF`{.Agda}) Under the description principle and Ω♯-resizing, the cumulative hierarchy is a model of ZF: the weak model assembled with its lift, where stable resizing comes from the description principle (`Description→StableResizing`{.Agda}).
<!--zh-->
**定理** (`V⊨ZF`{.Agda}) 在描述原理与 Ω♯ 降级之下，累积层级是 ZF 的模型：弱模型与它的提升合成，其中稳定命题降级来自描述原理 (`Description→StableResizing`{.Agda})。
<!--ja-->
**定理** (`V⊨ZF`{.Agda}) 記述原理と Ω♯ リサイズのもとで、累積階層は ZF のモデルである。弱いモデルとその持ち上げを組み上げたものであり、安定命題リサイズは記述原理から得る (`Description→StableResizing`{.Agda})。
<!--/-->

```agda
V⊨ZF : Description ℓ → Ω♯Resizing ℓ → isZFModel
V⊨ZF ds Ω♯r = assemble V⊨ZF₀ (liftV ds (Description→StableResizing ds) Ω♯r)
```

<!--en-->
The ledger of the theorem, read off the two records:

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

Two statements consume nothing and stand beside the records rather than in the ledger: separation by small conditions, `separationZ₀`{.Agda}, because the records state their axioms for any truth values, and replacement with the values given as data, `replacementZ`{.Agda}, because the axiom states its hypothesis in the truth values. Stable resizing is not a separate assumption of `V⊨ZF`{.Agda}, since the description principle implies it.
<!--zh-->
从两个 record 读出的该定理的账目：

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

有两个陈述什么也不消耗，它们位于两个 record 之外，而不是账目中的行：按小条件的分离 `separationZ₀`{.Agda}，因为 record 对任意真值陈述它们的公理；以及值作为数据给出的替换 `replacementZ`{.Agda}，因为公理在真值中陈述它的前提。稳定命题降级不是 `V⊨ZF`{.Agda} 的单独假设，因为描述原理蕴涵它。
<!--ja-->
二つの record から読み取れる、この定理の帳簿は次のとおりである。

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

二つの言明は何も消費せず、帳簿の行ではなく record とは別に立つ。小さな条件による分出 `separationZ₀`{.Agda} は、record が公理を任意の真理値について述べるからであり、値をデータとして与える置換 `replacementZ`{.Agda} は、公理が仮定を真理値で述べるからである。安定命題リサイズは `V⊨ZF`{.Agda} の独立した仮定ではない。記述原理がそれを導くからである。
<!--/-->

<!--en-->
## The presentation theorem

Ω♯-resizing is not merely sufficient for presentations; it is what they say. The two-element set with members `∅`{.Agda} and `{∅}`{.Agda} already has a type of members equivalent to `Ω♯ ℓ`{.Agda}: a small truth value `Q`{.Agda} gives the member glued along the decision of `Q`{.Agda}, which is `{∅}`{.Agda} where `Q`{.Agda} holds and `∅`{.Agda} where it is refuted, and a member `z`{.Agda} gives the small truth value of `∅ ∈ z`{.Agda}.
<!--zh-->
## 呈现定理

Ω♯ 降级对呈现而言不只是充分的；它正是呈现所说的内容。以 `∅`{.Agda} 与 `{∅}`{.Agda} 为成员的二元集合，其成员类型就已经等价于 `Ω♯ ℓ`{.Agda}：小真值 `Q`{.Agda} 给出沿 `Q`{.Agda} 的判定粘合而得的成员，它在 `Q`{.Agda} 成立处是 `{∅}`{.Agda}，在被反驳处是 `∅`{.Agda}；成员 `z`{.Agda} 则给出 `∅ ∈ z`{.Agda} 的小真值。
<!--ja-->
## 提示定理

Ω♯ リサイズは、提示にとって十分であるだけではない。それは提示が述べることそのものである。`∅`{.Agda} と `{∅}`{.Agda} を成員とする二元集合の成員の型はすでに `Ω♯ ℓ`{.Agda} と同値である。小さな真理値 `Q`{.Agda} は、`Q`{.Agda} の判定に沿って貼り合わせた成員を与え、それは `Q`{.Agda} が成り立つところでは `{∅}`{.Agda}、反駁されるところでは `∅`{.Agda} である。成員 `z`{.Agda} は `∅ ∈ z`{.Agda} の小さな真理値を与える。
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
**Lemma** (`ΨΦ`{.Agda}) Reading off the truth value of `sub T`{.Agda} returns `T`{.Agda}. By `Ω♯≡`{.Agda} it suffices to give implications in both directions. Suppose that `∅`{.Agda} belongs to `sub T`{.Agda}. If `T`{.Agda} were refuted by `nq`{.Agda}, the membership at the decision `inr nq`{.Agda} would put `∅`{.Agda} in `∅`{.Agda}, which `∅∉∅`{.Agda} forbids. Since `T`{.Agda} is null, its nullness applied to `T`{.Agda} itself, whose double negation we now have, with the identity as the map, turns this double negation into a proof of `T`{.Agda}.
<!--zh-->
**引理** (`ΨΦ`{.Agda}) 读出 `sub T`{.Agda} 的真值，得回 `T`{.Agda}。由 `Ω♯≡`{.Agda}，只需给出两个方向的蕴涵。设 `∅`{.Agda} 属于 `sub T`{.Agda}。若 `T`{.Agda} 被 `nq`{.Agda} 反驳，则在判定 `inr nq`{.Agda} 处的成员关系会把 `∅`{.Agda} 放进 `∅`{.Agda}，这被 `∅∉∅`{.Agda} 禁止。因为 `T`{.Agda} 是零化命题，把它的零化性质用在 `T`{.Agda} 自身上 (其双重否定刚刚得到)，并取恒等映射，就把这个双重否定变成 `T`{.Agda} 的证明。
<!--ja-->
**補題** (`ΨΦ`{.Agda}) `sub T`{.Agda} の真理値を読み取ると `T`{.Agda} に戻る。`Ω♯≡`{.Agda} により、両方向の含意を与えれば十分である。`∅`{.Agda} が `sub T`{.Agda} に属するとする。`T`{.Agda} が `nq`{.Agda} で反駁されるとすれば、判定 `inr nq`{.Agda} での帰属関係が `∅`{.Agda} を `∅`{.Agda} に属させるが、`∅∉∅`{.Agda} がこれを禁じる。`T`{.Agda} は零化命題なので、その零化性を `T`{.Agda} 自身 (その二重否定はいま得られている) に恒等写像とともに適用すると、この二重否定が `T`{.Agda} の証明に変わる。
<!--/-->

```agda
  ΨΦ : (T : Ω♯ ℓ) → Ψ (Φ T) ≡ T
  ΨΦ T = Ω♯≡ (λ h → T .snd (T .fst) (λ nq → ∅∉∅ (invEq (∈-small ∅ (sub T) .snd) h (inr nq))) λ t → t)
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
**Theorem** (`presentation`{.Agda}) Every set of the hierarchy has an essentially small type of members exactly when Ω♯-resizing holds. One direction is [small](V.Presentation.html#small){.Agda} of the presentation chapter; the other reads a small copy of `Ω♯ ℓ`{.Agda} off the members of `two`{.Agda}.
<!--zh-->
**定理** (`presentation`{.Agda}) [层级]{.term-ref #hierarchy}中每个集合都有本质上小的成员类型，当且仅当 Ω♯ 降级成立。一个方向是呈现一章的 [small](V.Presentation.html#small){.Agda}；另一个方向从 `two`{.Agda} 的成员读出 `Ω♯ ℓ`{.Agda} 的小副本。
<!--ja-->
**定理** (`presentation`{.Agda}) 階層のすべての集合が本質的に小さな成員の型をもつのは、Ω♯ リサイズが成り立つときであり、そのときに限る。一方の向きは提示の章の [small](V.Presentation.html#small){.Agda} であり、他方は `two`{.Agda} の成員から `Ω♯ ℓ`{.Agda} の小さな複製を読み取る。
<!--/-->

```agda
presentation : (Ω♯Resizing ℓ → (v : V♯) → isEssSmall (Mem v))
             × (((v : V♯) → isEssSmall (Mem v)) → Ω♯Resizing ℓ)
presentation = (λ Ω♯r → V.Presentation.small Ω♯r)
             , λ sm → sm TwoElement.two .fst , compEquiv (sm TwoElement.two .snd) TwoElement.Mem-two≃Ω♯
```
