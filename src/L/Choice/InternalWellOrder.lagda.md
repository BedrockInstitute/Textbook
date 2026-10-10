```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The internal stage-order relation
<!--zh-->
# 内部层序关系
<!--ja-->
# 内部の段階順序関係
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter combines the preceding descriptions into a formula for one step of the stage orders (`Stp`{.Agda}), proves it correct, and obtains for every constructible set a bounding ordinal together with a set of the constructible universe that represents the canonical well-ordering of its stage (`orderL`{.Agda}). The canonical well-ordering is thereby available to formulas interpreted in the constructible universe. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章把前面各章的描述合并为描述[层]{.term-ref #stage}序单步的公式 (`Stp`{.Agda})，证明它正确，并对每个可构造集合得到一个上界序数，以及可构造宇宙中表示该序数所对应[层]{.term-ref #stage}的典范良序的集合 (`orderL`{.Agda})。这样，在可构造宇宙中解释的公式便可使用这条典范良序。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、これまでの章の記述を、段階順序の一段階を表す論理式 (`Stp`{.Agda}) にまとめ、その正しさを証明し、各構成可能集合に対して、上界順序数と、その順序数に対応する段階の正準整列順序を表す構成可能宇宙の集合 (`orderL`{.Agda}) を得る。これにより、構成可能宇宙で解釈される論理式が、この正準整列順序を使えるようになる。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.InternalWellOrder {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫ )
open import V.Constructions {ℓ} Ω♯r using ( sucV )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans; Lset; Lset→isL; IsOrd; 𝒟ₒ )
open import L.Ordinal {ℓ} Ω♯r using ( suc-ord )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; ∅ʟ; Lset-suc )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( stageBound )
open import L.Choice.StageOrders {ℓ} Ω♯r
  using ( Mem; New; relOf; carry; orderAt; Under; stepAt-fill; stepAt-read; IsLeastName; leastNameOf )
open import L.Choice.CanonicalNames {ℓ} Ω♯r using ( module Naming )
open import L.Choice.NameComparison {ℓ} nr Ω♯r using ( StepAt )
open import L.Choice.OrderTable {ℓ} nr Ω♯r using ( IsRel; ixRel-fill; ixRel-rep )
open import L.Choice.StageOrderAdequacy {ℓ} nr Ω♯r
  using ( CodesAt; CodesAt-in; CodesAt-out; stepOrder; module Ordered
        ; towerS; towerS-fst; powS; powS-fst; StpOut; StpIn )
open import L.Choice.NameComparisonAdequacy {ℓ} nr Ω♯r using ( module At )
open import L.Choice.EarliestDisagreement {ℓ} nr Ω♯r using ( codeOrder; codeOrder-fill; codeOrder-rep )
open import L.Coding.HierarchySequence {ℓ} nr Ω♯r using ( LsetGraphAt )
open import L.Coding.DefinablePowerSet {ℓ} nr Ω♯r using ( DefAt; DefAt-stage )
open import L.Coding.Model {ℓ} Ω♯r using ( appAt; appAt-adequate )
open import L.Coding.CodeSet {ℓ} nr Ω♯r using ( AllCodes )
open import L.Hierarchy {ℓ} nr Ω♯r using ( Lset-only; Lset-defines )
open import L.WellOrder.Base {ℓ} using ( SWO♯ )
open import L.Coding.Expressions {ℓ} Ω♯r using ( sh2; sh3; sh6 )
```

<!--en-->
## The setting

Everything here takes place in the constructible universe. We read formulas in the structure `𝒮ʟ`{.Agda}, whose carrier `S`{.Agda} consists of the sets of `V♯`{.Agda} paired with a proof that they are constructible, and whose membership `_∈ˢ_`{.Agda} takes null propositions as truth values. Membership between plain sets of `V♯`{.Agda} is the type `_∈ᵗ_`{.Agda}. The satisfaction `γ ⊨ φ`{.Agda} of a formula `φ`{.Agda} in an environment `γ`{.Agda} of constructible sets is provided by the absoluteness module for the transitive class `isL`{.Agda}.
<!--zh-->
## 设定

本章的一切都发生在可构造宇宙之中。公式在结构 `𝒮ʟ`{.Agda} 中解释，其载体 `S`{.Agda} 由 `V♯`{.Agda} 的集合连同「其可构造」的证明组成，其成员关系 `_∈ˢ_`{.Agda} 的真值是零化命题。`V♯`{.Agda} 的普通集合之间的成员关系是类型 `_∈ᵗ_`{.Agda}。公式 `φ`{.Agda} 在可构造集合的环境 `γ`{.Agda} 处的满足关系 `γ ⊨ φ`{.Agda}，由传递类 `isL`{.Agda} 的绝对性模块提供。
<!--ja-->
## 設定

本章のすべては構成可能宇宙の中で行われる。論理式は構造 `𝒮ʟ`{.Agda} で解釈する。その台 `S`{.Agda} は `V♯`{.Agda} の集合に「構成可能である」という証明を添えたものからなり、その帰属 `_∈ˢ_`{.Agda} の真理値は零化命題である。`V♯`{.Agda} の普通の集合の間の帰属は型 `_∈ᵗ_`{.Agda} である。論理式 `φ`{.Agda} の、構成可能集合の環境 `γ`{.Agda} における充足関係 `γ ⊨ φ`{.Agda} は、推移的クラス `isL`{.Agda} の絶対性のモジュールが与える。
<!--/-->

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

<!--en-->
## One step of the stage order as a formula

The order `orderAt`{.Agda} of a stage belongs to the metatheory. It is a relation on the type of members of `Lset α`{.Agda}, not a set of the constructible universe, so a formula interpreted there cannot quantify over it. To make the canonical well-ordering available, the earlier chapters represent it by a set whose members are the ordered pairs of related elements, and they reduce the construction of that set to one missing ingredient: a formula `Stp d f u v`{.Agda} saying, inside the constructible universe, that `u`{.Agda} precedes `v`{.Agda} among the sets born at the stage `d`{.Agda}. Here `f`{.Agda} holds the table of the orders of the earlier stages. Two sets born at the same stage are compared by their least names over it, so the formula must unfold this comparison. We write it down and then prove it adequate for the two conditions `StpOut`{.Agda} and `StpIn`{.Agda}.

The formula binds six witnesses one after the other, so its innermost part sees an environment of the shape `c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ`{.Agda}. The final name comparison refers to five of the six positions, and we name them by their roles. The first three are the tower `iTow`{.Agda}, which will be the stage itself, the relation `iRel`{.Agda} recorded in the table, and the set `iCod`{.Agda} of codes over the tower.
<!--zh-->
## 作为公式的[层]{.term-ref #stage}序一步

[层]{.term-ref #stage}的序 `orderAt`{.Agda} 属于元理论。它是 `Lset α`{.Agda} 的成员类型上的关系，而不是可构造宇宙中的集合，所以在宇宙中解释的公式不能量化它。为了让典范良序可以使用，前面各章用一个集合来表示它，该集合的元素是相关元素的有序对，并把这个集合的构造归结为一个尚缺的环节：一条公式 `Stp d f u v`{.Agda}，它在可构造宇宙内部说，在 `d`{.Agda} 处的[层]{.term-ref #stage}诞生的集合中，`u`{.Agda} 先于 `v`{.Agda}。这里 `f`{.Agda} 持有较早各[层]{.term-ref #stage}的序所成的表。在同一[层]{.term-ref #stage}诞生的两个集合，按它们在该[层]{.term-ref #stage}上的最小名字比较，所以公式必须把这一比较展开。我们先写出这条公式，再证明它对 `StpOut`{.Agda} 与 `StpIn`{.Agda} 这两个条件是充分的。

公式依次约束六个见证，因此它最内层看到的环境形如 `c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ`{.Agda}。最后的名字比较要用到六个位置中的五个，我们按角色给它们命名。前三个是塔 `iTow`{.Agda}，它将是[层]{.term-ref #stage}本身；表中记录的关系 `iRel`{.Agda}；以及塔上全体码的集合 `iCod`{.Agda}。
<!--ja-->
## 論理式としての段階順序の一歩

段階の順序 `orderAt`{.Agda} はメタ理論に属する。それは `Lset α`{.Agda} の成員の型上の関係であって構成可能宇宙の集合ではないので、そこで解釈される論理式はそれを量化できない。正準整列順序を使えるようにするために、前の諸章はそれを、関係にある要素の順序対を要素とする集合で表し、その集合の構成を一つの欠けた材料に帰着させた。それは論理式 `Stp d f u v`{.Agda} であり、構成可能宇宙の内部で、`d`{.Agda} の段階で誕生する集合のうち `u`{.Agda} が `v`{.Agda} に先行することを述べる。ここで `f`{.Agda} は、より早い段階の順序の表を保持する。同じ段階で誕生した二つの集合は、その段階の上での最小の名前で比較されるので、論理式はこの比較を展開しなければならない。まずそれを書き下し、次に `StpOut`{.Agda} と `StpIn`{.Agda} の二つの条件に対して妥当であることを証明する。

論理式は六つの証人を順に束縛するので、その最も内側は `c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ`{.Agda} の形の環境を見ている。最後の名前の比較は六つの位置のうち五つを参照するので、それらを役割によって名づける。最初の三つは、段階そのものとなる塔 `iTow`{.Agda}、表に記録された関係 `iRel`{.Agda}、塔の上の符号全体の集合 `iCod`{.Agda} である。
<!--/-->

```agda
private

  iTow iRel iCod iOrd iNil : ∀ {n} → Fin (suc (suc (suc (suc (suc (suc n))))))
  iTow = suc (suc (suc (suc (suc zero))))
  iRel = suc (suc (suc zero))
  iCod = suc (suc zero)
```

<!--en-->
The remaining two are the nearest positions. The position `iOrd`{.Agda} holds the order of codes, and `iNil`{.Agda}, the innermost witness, holds the set of codes over the empty set, which is where the codes of parameter-free formulas live. The definable power set `pw`{.Agda} is not passed on, because only the membership clauses around the comparison use it.
<!--zh-->
其余两个是最靠内的位置。位置 `iOrd`{.Agda} 持有码的序，最内层的见证 `iNil`{.Agda} 持有空集上全体码的集合，无参公式的码就在其中。可定义幂集 `pw`{.Agda} 不往后传，因为只有比较两侧的成员关系子句用到它。
<!--ja-->
残りの二つは最も近い位置である。位置 `iOrd`{.Agda} は符号の順序を保持し、最も内側の証人 `iNil`{.Agda} は空集合の上の符号全体の集合を保持する。パラメータをもたない論理式の符号はそこにある。定義可能冪集合 `pw`{.Agda} は先に渡さない。比較の前後の帰属の節だけがそれを使うからである。
<!--/-->

```agda
  iOrd = suc zero
  iNil = zero
```

<!--en-->
**Definition** (`Stp`{.Agda}) The comparison has six existential witnesses followed by the name comparison `StepAt`{.Agda}. The definition is `opaque`{.Agda}, so only proofs that name it in `unfolding`{.Agda} look inside. The first witness `tw`{.Agda} is the stage `Lset δ`{.Agda} of the ordinal `δ`{.Agda} at position `d`{.Agda}: the formula `LsetGraphAt zero (suc d)`{.Agda} says that the set at the new binder is the stage of the ordinal at `d`{.Agda}, moved under that binder.
<!--zh-->
**定义** (`Stp`{.Agda}) 这个比较有六个存在见证，其后是名字比较 `StepAt`{.Agda}。定义是 `opaque`{.Agda} 的，只有在 `unfolding`{.Agda} 中点名它的证明才能看到内部。第一个见证 `tw`{.Agda} 是 `d`{.Agda} 处序数 `δ`{.Agda} 的[层]{.term-ref #stage} `Lset δ`{.Agda}：公式 `LsetGraphAt zero (suc d)`{.Agda} 说，新约束处的集合是 `d`{.Agda} 处序数的[层]{.term-ref #stage}，而 `d`{.Agda} 已移到该约束之下。
<!--ja-->
**定義** (`Stp`{.Agda}) この比較は六つの存在の証人と、それに続く名前の比較 `StepAt`{.Agda} からなる。定義は `opaque`{.Agda} であり、`unfolding`{.Agda} で名指しする証明だけが中身を見られる。最初の証人 `tw`{.Agda} は、位置 `d`{.Agda} にある順序数 `δ`{.Agda} の段階 `Lset δ`{.Agda} である。論理式 `LsetGraphAt zero (suc d)`{.Agda} は、新しい束縛の集合が、その束縛の下に移した `d`{.Agda} の順序数の段階であることを述べる。
<!--/-->

```agda
opaque
  Stp : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
  Stp d f u v =
    ∃̇ ( LsetGraphAt zero (suc d)
```

<!--en-->
The second witness `pw`{.Agda} is the definable power set of the stage, as `DefAt zero (suc zero)`{.Agda} says. A set belongs to it exactly when it belongs to the next stage, which is how both compared sets, moved under two binders by `sh2`{.Agda}, are placed in `Lset (sucV δ)`{.Agda}.
<!--zh-->
第二个见证 `pw`{.Agda} 是这一[层]{.term-ref #stage}的可定义幂集，正如 `DefAt zero (suc zero)`{.Agda} 所说。集合属于它，当且仅当它属于下一[层]{.term-ref #stage}；两个被比较的集合用 `sh2`{.Agda} 移到两个约束之下，就这样被放进 `Lset (sucV δ)`{.Agda}。
<!--ja-->
第二の証人 `pw`{.Agda} は、`DefAt zero (suc zero)`{.Agda} が述べるとおり、この段階の定義可能冪集合である。集合がそれに属するのは、次の段階に属するときに限る。比較される二つの集合は `sh2`{.Agda} で二つの束縛の下に移され、こうして `Lset (sucV δ)`{.Agda} に置かれる。
<!--/-->

```agda
      ∧̇ ∃̇ ( DefAt zero (suc zero)
           ∧̇ ( (var (sh2 u) ∈̇ var zero)
             ∧̇ ( (var (sh2 v) ∈̇ var zero)
```

<!--en-->
The third witness `rl`{.Agda} is the entry of the table `f`{.Agda} at `δ`{.Agda}: the formula `appAt (sh3 f) (sh3 d) zero`{.Agda} says that the pair of `δ`{.Agda} and `rl`{.Agda} is recorded in the table. When the table is correct, this set is the representation, by ordered pairs, of the order of the stage `Lset δ`{.Agda}.
<!--zh-->
第三个见证 `rl`{.Agda} 是表 `f`{.Agda} 在 `δ`{.Agda} 处的项：公式 `appAt (sh3 f) (sh3 d) zero`{.Agda} 说，`δ`{.Agda} 与 `rl`{.Agda} 的有序对记录在表中。表正确时，这个集合就是用有序对对[层]{.term-ref #stage} `Lset δ`{.Agda} 的序所作的表示。
<!--ja-->
第三の証人 `rl`{.Agda} は表 `f`{.Agda} の `δ`{.Agda} における項である。論理式 `appAt (sh3 f) (sh3 d) zero`{.Agda} は、`δ`{.Agda} と `rl`{.Agda} の順序対が表に記録されていることを述べる。表が正しいとき、この集合は段階 `Lset δ`{.Agda} の順序を順序対で表したものである。
<!--/-->

```agda
               ∧̇ ∃̇ ( appAt (sh3 f) (sh3 d) zero
```

<!--en-->
The fourth witness `cs`{.Agda} is the set of codes over the tower, described by `CodesAt zero (sh3 zero)`{.Agda}, where `sh3 zero`{.Agda} points back at `tw`{.Agda}. These are the codes of the formulas that may use parameters from the stage.
<!--zh-->
第四个见证 `cs`{.Agda} 是塔上全体码的集合，由 `CodesAt zero (sh3 zero)`{.Agda} 描述，其中 `sh3 zero`{.Agda} 指回 `tw`{.Agda}。它们是可以使用该[层]{.term-ref #stage}中参数的公式的码。
<!--ja-->
第四の証人 `cs`{.Agda} は塔の上の符号全体の集合で、`CodesAt zero (sh3 zero)`{.Agda} が記述する。ここで `sh3 zero`{.Agda} は `tw`{.Agda} を指す。これは、その段階のパラメータを使ってよい論理式の符号である。
<!--/-->

```agda
                    ∧̇ ∃̇ ( CodesAt zero (sh3 zero)
```

<!--en-->
The last two witnesses are pinned down to constants by equations of the form `var zero ≐ con c`{.Agda}. The witness `ro`{.Agda} is the order `codeOrder`{.Agda} of codes, and `c0`{.Agda} is the set `AllCodes ∅ʟ`{.Agda} of codes over the empty set. The code set over the stage varies with the ordinal, whereas these two do not.
<!--zh-->
最后两个见证由形如 `var zero ≐ con c`{.Agda} 的等式固定为常元。见证 `ro`{.Agda} 是码的序 `codeOrder`{.Agda}，`c0`{.Agda} 是空集上全体码的集合 `AllCodes ∅ʟ`{.Agda}。[层]{.term-ref #stage}上的码集随序数而变，这两个则不变。
<!--ja-->
最後の二つの証人は、`var zero ≐ con c`{.Agda} の形の等式によって定数に固定される。証人 `ro`{.Agda} は符号の順序 `codeOrder`{.Agda}、`c0`{.Agda} は空集合の上の符号全体の集合 `AllCodes ∅ʟ`{.Agda} である。段階の上の符号の集合は順序数とともに変わるが、この二つは変わらない。
<!--/-->

```agda
                         ∧̇ ∃̇ ( (var zero ≐ con codeOrder)
                              ∧̇ ∃̇ ( (var zero ≐ con (AllCodes ∅ʟ))
```

<!--en-->
Inside all six binders the formula `StepAt`{.Agda} compares the two sets. A name of a set consists of the code of a formula, its arity and parameters from the tower. Names are compared first by code through `ro`{.Agda}, then by arity, and finally by their parameters through `rl`{.Agda}. The formula `StepAt iOrd iRel iTow iCod iNil u v`{.Agda} says that some least name of `u`{.Agda} is below some least name of `v`{.Agda}, where `sh6`{.Agda} moves `u`{.Agda} and `v`{.Agda} under the six binders.
<!--zh-->
在六个约束之内，公式 `StepAt`{.Agda} 比较这两个集合。集合的名字由公式的码、元数和塔中的参数组成。名字先按码经 `ro`{.Agda} 比较，再按元数比较，最后按参数经 `rl`{.Agda} 比较。公式 `StepAt iOrd iRel iTow iCod iNil u v`{.Agda} 说，`u`{.Agda} 的某个最小名字低于 `v`{.Agda} 的某个最小名字，其中 `sh6`{.Agda} 把 `u`{.Agda} 与 `v`{.Agda} 移到六个约束之下。
<!--ja-->
六つの束縛の内側で、論理式 `StepAt`{.Agda} が二つの集合を比較する。集合の名前は、論理式の符号、アリティ、塔のパラメータからなる。名前はまず符号を `ro`{.Agda} によって、次にアリティによって、最後にパラメータを `rl`{.Agda} によって比較する。論理式 `StepAt iOrd iRel iTow iCod iNil u v`{.Agda} は、`u`{.Agda} のある最小の名前が `v`{.Agda} のある最小の名前より下にあることを述べる。ここで `sh6`{.Agda} は `u`{.Agda} と `v`{.Agda} を六つの束縛の下に移す。
<!--/-->

```agda
                                   ∧̇ StepAt iOrd iRel iTow iCod iNil (sh6 u) (sh6 v) ) ) ) ) ) ) ) )
```

<!--en-->
## Reading and filling the formula

The formula `Stp`{.Agda} is adequate when satisfying it and being related in the step order imply each other. The two directions are not symmetric. A satisfied formula is a nested statement with six sheaf existentials, so its witnesses are only merely present, and reading it can conclude only a sheaf existential of the comparison. In the other direction we start from an actual comparison, supply the canonical witnesses ourselves, and obtain satisfaction outright. The module `Reading`{.Agda} proves both directions, because they use the same abbreviations.
<!--zh-->
## 读出与填入

当满足这条公式与在一步序中相关能互相推出时，公式 `Stp`{.Agda} 就是充分的。两个方向并不对称。被满足的公式是带有六个层化存在量化的嵌套陈述，所以它的见证只是「仅仅存在」，读出它只能得到比较的层化存在量化。反方向则从一个实际的比较出发，由我们自己给出典范的见证，直接得到满足。两个方向用到相同的缩写，所以模块 `Reading`{.Agda} 一并证明它们。
<!--ja-->
## 読み出しと埋め込み

論理式 `Stp`{.Agda} が妥当であるとは、それを満たすことと一歩の順序で関係することが互いに導き合うことである。二つの方向は対称ではない。満たされた論理式は六つの層化存在量化をもつ入れ子の主張なので、その証人は単に存在するだけであり、読み出して得られるのは比較の層化存在量化にとどまる。逆の方向では、実際の比較から出発して、典型的な証人を自分で与え、満たすことをそのまま得る。二つの方向は同じ略記を使うので、モジュール `Reading`{.Agda} がまとめて証明する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Reading {n : ℕ} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Fix positions `d`{.Agda}, `f`{.Agda}, `u`{.Agda} and `v`{.Agda} in an environment `γ`{.Agda} whose entry at `d`{.Agda} is an ordinal, with certificate `od`{.Agda}. Write `δ`{.Agda} for that ordinal, and `ordW`{.Agda} for the order of the stage `Lset δ`{.Agda} carried to its small presentation, which is the form in which names compare their parameters.
<!--zh-->
在环境 `γ`{.Agda} 中固定位置 `d`{.Agda}、`f`{.Agda}、`u`{.Agda}、`v`{.Agda}，设 `d`{.Agda} 处的元素是序数，其证书为 `od`{.Agda}。记该序数为 `δ`{.Agda}，并记[层]{.term-ref #stage} `Lset δ`{.Agda} 的序搬到其小呈现上的结果为 `ordW`{.Agda}；名字就是以这种形式比较各自的参数的。
<!--ja-->
環境 `γ`{.Agda} の中で位置 `d`{.Agda}、`f`{.Agda}、`u`{.Agda}、`v`{.Agda} を固定し、`d`{.Agda} の要素は順序数で、その証明書を `od`{.Agda} とする。その順序数を `δ`{.Agda} と書き、段階 `Lset δ`{.Agda} の順序を小さな提示へ運んだものを `ordW`{.Agda} と書く。名前がパラメータを比較するのは、この形においてである。
<!--/-->

```agda
  private
    δ : V♯
    δ = (lookup d γ) .fst

    ordW : SWO♯ ⟪ Lset δ ⟫
    ordW = carry (Lset δ) (orderAt δ od)
```

<!--en-->
The module `NM`{.Agda} collects the names over the stage with this order. The goal of the reading direction is the comparison in the step order, `Under δ (stepOrder δ od) u v`{.Agda}, under a sheaf existential, because a satisfied formula provides it only in that weak sense.
<!--zh-->
模块 `NM`{.Agda} 汇集这一[层]{.term-ref #stage}上带此序的名字。读出方向的目标是一步序中的比较 `Under δ (stepOrder δ od) u v`{.Agda}，并且位于层化存在量化之下，因为被满足的公式只在这种弱的意义上提供它。
<!--ja-->
モジュール `NM`{.Agda} は、この順序をもつ段階の上の名前を集める。読み出しの方向の目標は、一歩の順序での比較 `Under δ (stepOrder δ od) u v`{.Agda} であり、それは層化存在量化の下にある。満たされた論理式がそれを与えるのは、その弱い意味においてだからである。
<!--/-->

```agda
    module NM = Naming (Lset δ) ordW

    Goal : Type (ℓ-suc ℓ)
    Goal = ∥ Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
Once all six witnesses are bound, the final comparison is the satisfaction `StepHolds`{.Agda} of `StepAt`{.Agda} in the extended environment. It is `opaque`{.Agda}, so that the type checker does not unfold the formula when it only needs the name.
<!--zh-->
六个见证全部约束之后，最后的比较就是 `StepAt`{.Agda} 在扩张后的环境中的满足 `StepHolds`{.Agda}。它是 `opaque`{.Agda} 的，这样类型检查器在只需要它的名字时就不会展开这条公式。
<!--ja-->
六つの証人がすべて束縛されると、最後の比較は、拡張された環境での `StepAt`{.Agda} の充足 `StepHolds`{.Agda} である。それは `opaque`{.Agda} であり、型検査器が名前だけを必要とするときに論理式を展開しないようにしている。
<!--/-->

```agda
    opaque
      StepHolds : (tw pw rl cs ro c0 : S) → Type (ℓ-suc ℓ)
      StepHolds tw pw rl cs ro c0 =
        ⟨ (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ StepAt iOrd iRel iTow iCod iNil (sh6 u) (sh6 v) ⟩♯
```

<!--en-->
Satisfying an existential quantifier in the constructible universe is a sheaf existential, and satisfying a conjunction is a product. Unfolding `Stp`{.Agda} clause by clause therefore gives a nested statement, and we name its layers from the inside. The innermost layer `Six`{.Agda} says that the last witness `c0`{.Agda} equals the constant `AllCodes ∅ʟ`{.Agda} and that the final comparison holds.
<!--zh-->
在可构造宇宙中，满足存在量词是层化存在量化，满足合取是积。因此逐个子句展开 `Stp`{.Agda} 得到一个嵌套的陈述，我们从内向外给它的各层命名。最内层 `Six`{.Agda} 说，最后一个见证 `c0`{.Agda} 等于常元 `AllCodes ∅ʟ`{.Agda}，并且最后的比较成立。
<!--ja-->
構成可能宇宙で存在量化子を満たすことは層化存在量化であり、連言を満たすことは積である。したがって `Stp`{.Agda} を節ごとに展開すると入れ子の主張が得られる。その層に内側から名前をつける。最も内側の層 `Six`{.Agda} は、最後の証人 `c0`{.Agda} が定数 `AllCodes ∅ʟ`{.Agda} に等しく、最後の比較が成り立つことを述べる。
<!--/-->

```agda
    Six : (tw pw rl cs ro c0 : S) → Type (ℓ-suc ℓ)
    Six tw pw rl cs ro c0 =
        ⟨ (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ (var zero ≐ con (AllCodes ∅ʟ)) ⟩♯
      × StepHolds tw pw rl cs ro c0
```

<!--en-->
The layer `Five`{.Agda} adds the equation that fixes `ro`{.Agda} to `codeOrder`{.Agda}, and a sheaf existential over the witness `c0`{.Agda} of the layer inside.
<!--zh-->
`Five`{.Agda} 层添加固定 `ro`{.Agda} 为 `codeOrder`{.Agda} 的等式，以及对内一层的见证 `c0`{.Agda} 的层化存在量化。
<!--ja-->
層 `Five`{.Agda} は、`ro`{.Agda} を `codeOrder`{.Agda} に固定する等式と、内側の層の証人 `c0`{.Agda} に対する層化存在量化を加える。
<!--/-->

```agda
    Five : (tw pw rl cs ro : S) → Type (ℓ-suc ℓ)
    Five tw pw rl cs ro =
        ⟨ (ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ (var zero ≐ con codeOrder) ⟩♯
      × ∥ Σ[ c0 ∶ S ] Six tw pw rl cs ro c0 ∥♯[ ℓ ]
```

<!--en-->
The layer `Four`{.Agda} adds the clause `CodesAt`{.Agda} for the set of codes `cs`{.Agda} and quantifies over `ro`{.Agda}.
<!--zh-->
`Four`{.Agda} 层添加码集 `cs`{.Agda} 的子句 `CodesAt`{.Agda}，并对 `ro`{.Agda} 量化。
<!--ja-->
層 `Four`{.Agda} は、符号の集合 `cs`{.Agda} についての節 `CodesAt`{.Agda} を加え、`ro`{.Agda} について量化する。
<!--/-->

```agda
    Four : (tw pw rl cs : S) → Type (ℓ-suc ℓ)
    Four tw pw rl cs =
        ⟨ (cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
      × ∥ Σ[ ro ∶ S ] Five tw pw rl cs ro ∥♯[ ℓ ]
```

<!--en-->
The layer `Three`{.Agda} adds the table clause `appAt`{.Agda} for the entry `rl`{.Agda} and quantifies over `cs`{.Agda}.
<!--zh-->
`Three`{.Agda} 层添加针对表项 `rl`{.Agda} 的表子句 `appAt`{.Agda}，并对 `cs`{.Agda} 量化。
<!--ja-->
層 `Three`{.Agda} は、表の項 `rl`{.Agda} についての節 `appAt`{.Agda} を加え、`cs`{.Agda} について量化する。
<!--/-->

```agda
    Three : (tw pw rl : S) → Type (ℓ-suc ℓ)
    Three tw pw rl =
        ⟨ (rl ∷ pw ∷ tw ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
      × ∥ Σ[ cs ∶ S ] Four tw pw rl cs ∥♯[ ℓ ]
```

<!--en-->
The layer `Two`{.Agda} concerns the definable power set `pw`{.Agda}. It begins with the clause `DefAt`{.Agda} for `pw`{.Agda}.
<!--zh-->
`Two`{.Agda} 层涉及可定义幂集 `pw`{.Agda}。它以 `pw`{.Agda} 的子句 `DefAt`{.Agda} 开头。
<!--ja-->
層 `Two`{.Agda} は定義可能冪集合 `pw`{.Agda} に関わる。それは `pw`{.Agda} についての節 `DefAt`{.Agda} から始まる。
<!--/-->

```agda
    Two : (tw pw : S) → Type (ℓ-suc ℓ)
    Two tw pw =
        ⟨ (pw ∷ tw ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
```

<!--en-->
It continues with the memberships of the two compared sets in `pw`{.Agda}, and quantifies over `rl`{.Agda}.
<!--zh-->
接着是两个被比较的集合属于 `pw`{.Agda} 的成员关系，并对 `rl`{.Agda} 量化。
<!--ja-->
続いて、比較される二つの集合が `pw`{.Agda} に属することを述べ、`rl`{.Agda} について量化する。
<!--/-->

```agda
      × ( ((lookup u γ) .fst ∈ᵗ pw .fst)
        × ( ((lookup v γ) .fst ∈ᵗ pw .fst)
          × ∥ Σ[ rl ∶ S ] Three tw pw rl ∥♯[ ℓ ] ) )
```

<!--en-->
The outermost layer `One`{.Agda} is the clause `LsetGraphAt`{.Agda} for the tower `tw`{.Agda}, together with a sheaf existential over `pw`{.Agda}. A satisfied `Stp`{.Agda} is then a sheaf existential over `tw`{.Agda} of `One tw`{.Agda}.
<!--zh-->
最外层 `One`{.Agda} 是塔 `tw`{.Agda} 的子句 `LsetGraphAt`{.Agda}，连同对 `pw`{.Agda} 的层化存在量化。被满足的 `Stp`{.Agda} 就是对 `tw`{.Agda} 的、`One tw`{.Agda} 的层化存在量化。
<!--ja-->
最も外側の層 `One`{.Agda} は、塔 `tw`{.Agda} についての節 `LsetGraphAt`{.Agda} と、`pw`{.Agda} に対する層化存在量化からなる。満たされた `Stp`{.Agda} は、`tw`{.Agda} についての `One tw`{.Agda} の層化存在量化である。
<!--/-->

```agda
    One : (tw : S) → Type (ℓ-suc ℓ)
    One tw = ⟨ (tw ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯ × ∥ Σ[ pw ∶ S ] Two tw pw ∥♯[ ℓ ]
```

<!--en-->
The central step identifies the six witnesses of a satisfied formula with the intended sets and reads the final comparison in the host. This is the content of the submodule `Slots`{.Agda}, whose five hypotheses say that the witnesses are the intended ones.
<!--zh-->
核心的一步是把被满足的公式的六个见证与预期的集合等同起来，并在宿主中读出最后的比较。这就是子模块 `Slots`{.Agda} 的内容，它的五个假设说明见证就是预期的那些集合。
<!--ja-->
中心となる段階は、満たされた論理式の六つの証人を意図した集合と同一視し、最後の比較をホストで読むことである。これが部分モジュール `Slots`{.Agda} の内容であり、その五つの仮定は、証人が意図したものであることを述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Slots (tw pw rl cs ro c0 : S)
               (qtw : tw .fst ≡ Lset δ)
               (hrel : IsRel δ rl)
               (qcs : cs .fst ≡ (AllCodes (LsetS δ od)) .fst)
               (qro : ro .fst ≡ codeOrder .fst)
               (qc0 : c0 .fst ≡ (AllCodes ∅ʟ) .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The tower `tw`{.Agda} is the stage `Lset δ`{.Agda}, the entry `rl`{.Agda} realizes the order of that stage (`IsRel δ rl`{.Agda}), and the set `cs`{.Agda} is the set of codes over the stage. The last two hypotheses fix `ro`{.Agda} and `c0`{.Agda} to the two constants. Under them, the adequacy of name comparison from the preceding chapter applies. The first line below fixes the stage and its order, the second supplies the two relations that the comparison consumes, the code order `codeOrder`{.Agda} and the relation `rl`{.Agda}, each with its two readings, and the third instantiates the step formula in the extended environment.
<!--zh-->
塔 `tw`{.Agda} 是[层]{.term-ref #stage} `Lset δ`{.Agda}，表项 `rl`{.Agda} 实现这一[层]{.term-ref #stage}的序 (`IsRel δ rl`{.Agda})，集合 `cs`{.Agda} 是这一[层]{.term-ref #stage}上全体码的集合。最后两个假设把 `ro`{.Agda} 与 `c0`{.Agda} 固定为那两个常元。在这些假设之下，上一章名字比较的充分性便可应用。下面第一行固定[层]{.term-ref #stage}及其序，第二行给出比较所消耗的两个关系，即码的序 `codeOrder`{.Agda} 与关系 `rl`{.Agda}，各自带着它的两个读法，第三行在扩张后的环境中实例化一步公式。
<!--ja-->
塔 `tw`{.Agda} は段階 `Lset δ`{.Agda} であり、項 `rl`{.Agda} はこの段階の順序を実現し (`IsRel δ rl`{.Agda})、集合 `cs`{.Agda} はこの段階の上の符号全体の集合である。最後の二つの仮定は `ro`{.Agda} と `c0`{.Agda} を二つの定数に固定する。これらのもとで、前の章の名前の比較の妥当性が適用できる。次の一行目は段階とその順序を固定し、二行目は比較が使う二つの関係、すなわち符号の順序 `codeOrder`{.Agda} と関係 `rl`{.Agda} を、それぞれの二つの読み方とともに与え、三行目は一歩の論理式を拡張された環境で具体化する。
<!--/-->

```agda
    private module A6 = At (Lset δ) ((LsetS δ od) .snd) ordW
    private module L6 = A6.Least codeOrder rl codeOrder-rep codeOrder-fill
                          (ixRel-rep δ od rl hrel) (ixRel-fill δ od rl hrel)
    private module St = L6.Step iOrd iRel iTow iCod iNil (sh6 u) (sh6 v)
              (c0 ∷ ro ∷ cs ∷ rl ∷ pw ∷ tw ∷ γ) qro refl (Σ≡Prop (λ x → (isL x) .snd) qtw) qcs qc0
```

<!--en-->
For each of the two compared sets, the instance provides `LeastOf`{.Agda}, the statement in the language of the formula that a name is least. The host states leastness by `IsLeastName`{.Agda}. The two statements agree except that they read the equation between the set and the denotation of the name in opposite directions.
<!--zh-->
对两个被比较的集合各自，这个实例提供 `LeastOf`{.Agda}，即用公式的语言陈述「某个名字是最小的」。宿主则用 `IsLeastName`{.Agda} 陈述最小性。两种陈述一致，只是对集合与名字指称之间的等式，读取的方向相反。
<!--ja-->
比較される二つの集合のそれぞれについて、この具体化は `LeastOf`{.Agda} を与える。これは、名前が最小であることを論理式の言葉で述べたものである。ホストは最小性を `IsLeastName`{.Agda} で述べる。二つの主張は、集合と名前の表示の間の等式を逆向きに読む点を除いて一致する。
<!--/-->

```agda
    LeastFst : NM.Name → Type (ℓ-suc ℓ)
    LeastFst = St.LeastOf (sh6 u)

    LeastSnd : NM.Name → Type (ℓ-suc ℓ)
    LeastSnd = St.LeastOf (sh6 v)
```

<!--en-->
Reversing the equation converts the host statement into the formula statement, and the minimality clause is converted by reversing each competing equation in the same way. This gives `leastFst-in`{.Agda} and `leastSnd-in`{.Agda}.
<!--zh-->
把等式反过来，就把宿主的陈述转换成公式的陈述；最小性子句则同样地把每个竞争者的等式反过来来转换。这给出 `leastFst-in`{.Agda} 与 `leastSnd-in`{.Agda}。
<!--ja-->
等式を反転すると、ホストの主張が論理式の主張に変わる。最小性の節も、競合する各等式を同じように反転して変換する。これが `leastFst-in`{.Agda} と `leastSnd-in`{.Agda} を与える。
<!--/-->

```agda
    leastFst-in : (t : NM.Name) → IsLeastName δ ordW t ((lookup u γ) .fst) → LeastFst t
    leastFst-in t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    leastSnd-in : (t : NM.Name) → IsLeastName δ ordW t ((lookup v γ) .fst) → LeastSnd t
    leastSnd-in t (q , mn) = sym q , λ t' q' → mn t' (sym q')
```

<!--en-->
The same reversal gives the converse conversions `leastFst-out`{.Agda} and `leastSnd-out`{.Agda}. Since reversing a path twice returns the original path, no information is lost.
<!--zh-->
同样的反转给出反向的转换 `leastFst-out`{.Agda} 与 `leastSnd-out`{.Agda}。路径反转两次得回原来的路径，所以不丢失任何信息。
<!--ja-->
同じ反転が逆向きの変換 `leastFst-out`{.Agda} と `leastSnd-out`{.Agda} を与える。パスを二度反転すれば元のパスに戻るので、情報は失われない。
<!--/-->

```agda
    leastFst-out : (t : NM.Name) → LeastFst t → IsLeastName δ ordW t ((lookup u γ) .fst)
    leastFst-out t (q , mn) = sym q , λ t' q' → mn t' (sym q')

    leastSnd-out : (t : NM.Name) → LeastSnd t → IsLeastName δ ordW t ((lookup v γ) .fst)
    leastSnd-out t (q , mn) = sym q , λ t' q' → mn t' (sym q')
```

<!--en-->
Two least names `t₁`{.Agda} and `t₂`{.Agda} of the two sets with `t₁ ≺ₙ t₂`{.Agda} suffice for the final comparison (`holds-in`{.Agda}). This is the filling theorem of name comparison. Both directions sit in an `opaque`{.Agda} block that unfolds `StepHolds`{.Agda}.
<!--zh-->
两个集合的最小名字 `t₁`{.Agda} 与 `t₂`{.Agda}，只要 `t₁ ≺ₙ t₂`{.Agda}，就足以推出最后的比较 (`holds-in`{.Agda})。这就是名字比较的填入定理。两个方向都在一个展开 `StepHolds`{.Agda} 的 `opaque`{.Agda} 块中。
<!--ja-->
二つの集合の最小の名前 `t₁`{.Agda} と `t₂`{.Agda} が `t₁ ≺ₙ t₂`{.Agda} を満たせば、最後の比較が従う (`holds-in`{.Agda})。これは名前の比較の埋め込み定理である。どちらの方向も、`StepHolds`{.Agda} を展開する `opaque`{.Agda} のブロックの中にある。
<!--/-->

```agda
    opaque
      unfolding StepHolds
      holds-in : (t₁ t₂ : NM.Name) → LeastFst t₁ → LeastSnd t₂ → t₁ NM.≺ₙ t₂
               → StepHolds tw pw rl cs ro c0
      holds-in = St.StepAt-fill
```

<!--en-->
Conversely, the final comparison yields two least names and their comparison, but only as a sheaf existential (`holds-out`{.Agda}). This is the reading theorem of name comparison. The result stays under the sheaf existential, so no pair of names is chosen outside of it.
<!--zh-->
反过来，最后的比较给出两个最小名字及其比较，但只是作为层化存在量化 (`holds-out`{.Agda})。这就是名字比较的读出定理。结果保留在层化存在量化之下，因此没有在它之外选定任何名字对。
<!--ja-->
逆に、最後の比較は二つの最小の名前とその比較を与えるが、それは層化存在量化としてだけである (`holds-out`{.Agda})。これが名前の比較の読み出し定理である。結果は層化存在量化の下にとどまるので、その外側で名前の対が選ばれることはない。
<!--/-->

```agda
      holds-out : StepHolds tw pw rl cs ro c0
                → ∥ Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ] (LeastFst t₁ × (LeastSnd t₂ × (t₁ NM.≺ₙ t₂))) ∥♯[ ℓ ]
      holds-out = St.StepAt-read
```

</div>
</details>

<!--en-->
With the identifications packaged, we can read a complete tuple of witnesses. The lemma `atAll`{.Agda} takes the six witnesses together with the clauses they satisfy, in the order of the layers. The first two clauses identify the tower and the definable power set.
<!--zh-->
把这些等同打包之后，就可以读出一整组见证。引理 `atAll`{.Agda} 取六个见证，连同它们按各层的顺序所满足的子句。前两条子句等同出塔与可定义幂集。
<!--ja-->
この同一視をまとめたので、証人の組全体を読み出せる。補題 `atAll`{.Agda} は六つの証人と、それらが各層の順に満たす節を引数にとる。最初の二つの節が、塔と定義可能冪集合を同定する。
<!--/-->

```agda
  private
    atAll : (tw pw rl cs ro c0 : S)
          → ⟨ (tw ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯
          → ⟨ (pw ∷ tw ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
```

<!--en-->
Next come the memberships of the two compared sets in `pw`{.Agda}, the table clause `appAt`{.Agda} and the clause `CodesAt`{.Agda}.
<!--zh-->
接着是两个被比较的集合属于 `pw`{.Agda}、表的子句 `appAt`{.Agda} 和子句 `CodesAt`{.Agda}。
<!--ja-->
次に、比較される二つの集合が `pw`{.Agda} に属すること、表の節 `appAt`{.Agda}、節 `CodesAt`{.Agda} が来る。
<!--/-->

```agda
          → (lookup u γ) .fst ∈ᵗ pw .fst
          → (lookup v γ) .fst ∈ᵗ pw .fst
          → ⟨ (rl ∷ pw ∷ tw ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
          → ⟨ (cs ∷ rl ∷ pw ∷ tw ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
```

<!--en-->
The table is assumed correct in the sense that every set recorded at `δ`{.Agda} realizes the order. The hypothesis ranges over all recorded sets, because a satisfied formula binds some recorded `rl`{.Agda} without saying which. The last hypotheses are the two equations for the constants, and the final comparison. The conclusion is the goal of the reading direction.
<!--zh-->
假定表是正确的，即凡是记录在 `δ`{.Agda} 处的集合都实现这一[层]{.term-ref #stage}的序。这个假设要遍历所有被记录的集合，因为被满足的公式约束了某个被记录的 `rl`{.Agda}，却没有说是哪一个。最后的假设是两个常元的等式以及最后的比较，结论则是读出方向的目标。
<!--ja-->
表は正しいと仮定する。すなわち、`δ`{.Agda} に記録されたどの集合もこの段階の順序を実現する。満たされた論理式は、記録されたある `rl`{.Agda} を束縛するが、どれかは述べないので、この仮定は記録されたすべての集合にわたる。最後の仮定は二つの定数についての等式と最後の比較であり、結論は読み出しの方向の目標である。
<!--/-->

```agda
          → ((r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r)
          → ro .fst ≡ codeOrder .fst
          → c0 .fst ≡ (AllCodes ∅ʟ) .fst
          → StepHolds tw pw rl cs ro c0 → Goal
```

<!--en-->
Once the witnesses are identified, the final comparison is read by `holds-out`{.Agda} of the module `K`{.Agda} defined below, and the resulting least names are turned into the goal by `map♯`{.Agda}.
<!--zh-->
见证被等同之后，最后的比较由下面定义的模块 `K`{.Agda} 中的 `holds-out`{.Agda} 读出，所得的最小名字再由 `map♯`{.Agda} 变成目标。
<!--ja-->
証人が同定されたので、最後の比較は下で定義するモジュール `K`{.Agda} の `holds-out`{.Agda} によって読み出され、得られた最小の名前は `map♯`{.Agda} によって目標に変えられる。
<!--/-->

```agda
    atAll tw pw rl cs ro c0 hg hdef hu hv happ hcs vals qro qc0 hstep = map♯ atNames (K.holds-out hstep)
      where
```

<!--en-->
The graph clause determines the tower. Since `δ`{.Agda} is an ordinal, `Lset-only`{.Agda} gives `tw .fst ≡ Lset δ`{.Agda}.
<!--zh-->
图子句决定了塔。由于 `δ`{.Agda} 是序数，`Lset-only`{.Agda} 给出 `tw .fst ≡ Lset δ`{.Agda}。
<!--ja-->
グラフの節が塔を決定する。`δ`{.Agda} は順序数なので、`Lset-only`{.Agda} が `tw .fst ≡ Lset δ`{.Agda} を与える。
<!--/-->

```agda
      qtw : tw .fst ≡ Lset δ
      qtw = Lset-only zero (suc d) (tw ∷ γ) hg od
```

<!--en-->
The clause `DefAt`{.Agda} then says that `pw`{.Agda} is the definable power set of that stage, by `DefAt-stage`{.Agda} transported along the equation for the tower.
<!--zh-->
子句 `DefAt`{.Agda} 于是说明 `pw`{.Agda} 是该[层]{.term-ref #stage}的可定义幂集，这由 `DefAt-stage`{.Agda} 沿塔的等式传输而得。
<!--ja-->
節 `DefAt`{.Agda} は、塔の等式に沿って輸送した `DefAt-stage`{.Agda} により、`pw`{.Agda} がその段階の定義可能冪集合であることを述べる。
<!--/-->

```agda
      qpw : pw .fst ≡ 𝒟ₒ (Lset δ)
      qpw = subst ⟨_⟩♯ (DefAt-stage δ od zero (suc zero) (pw ∷ tw ∷ γ) qtw) hdef
```

<!--en-->
The definable power set of a stage is the next stage (`Lset-suc`{.Agda}), so every element of `pw`{.Agda} belongs to `Lset (sucV δ)`{.Agda}.
<!--zh-->
一个[层]{.term-ref #stage}的可定义幂集就是下一[层]{.term-ref #stage} (`Lset-suc`{.Agda})，所以 `pw`{.Agda} 的每个元素都属于 `Lset (sucV δ)`{.Agda}。
<!--ja-->
段階の定義可能冪集合は次の段階である (`Lset-suc`{.Agda})。したがって `pw`{.Agda} のどの要素も `Lset (sucV δ)`{.Agda} に属する。
<!--/-->

```agda
      inSuc : (x : V♯) → x ∈ᵗ pw .fst → x ∈ᵗ Lset (sucV δ)
      inSuc x h = subst (x ∈ᵗ_) (sym (Lset-suc δ)) (subst (x ∈ᵗ_) qpw h)
```

<!--en-->
The two compared sets are therefore new members `a`{.Agda} and `b`{.Agda} of the stage `Lset (sucV δ)`{.Agda}, the type `New δ`{.Agda}.
<!--zh-->
于是两个被比较的集合就是[层]{.term-ref #stage} `Lset (sucV δ)`{.Agda} 的新成员 `a`{.Agda} 与 `b`{.Agda}，属于类型 `New δ`{.Agda}。
<!--ja-->
したがって、比較される二つの集合は段階 `Lset (sucV δ)`{.Agda} の新しい成員 `a`{.Agda} と `b`{.Agda}、すなわち型 `New δ`{.Agda} の要素である。
<!--/-->

```agda
      a : New δ
      a = (lookup u γ) .fst , inSuc ((lookup u γ) .fst) hu
      b : New δ
      b = (lookup v γ) .fst , inSuc ((lookup v γ) .fst) hv
```

<!--en-->
The table clause says, by `appAt-adequate`{.Agda}, that the pair of `δ`{.Agda} and `rl`{.Agda} is recorded in the table. The correctness hypothesis `vals`{.Agda} then gives `IsRel δ rl`{.Agda}.
<!--zh-->
表的子句由 `appAt-adequate`{.Agda} 说明 `δ`{.Agda} 与 `rl`{.Agda} 的有序对记录在表中。正确性假设 `vals`{.Agda} 随即给出 `IsRel δ rl`{.Agda}。
<!--ja-->
表の節は、`appAt-adequate`{.Agda} により、`δ`{.Agda} と `rl`{.Agda} の順序対が表に記録されていることを述べる。すると正しさの仮定 `vals`{.Agda} が `IsRel δ rl`{.Agda} を与える。
<!--/-->

```agda
      hrel : IsRel δ rl
      hrel = vals rl (subst ⟨_⟩♯ (appAt-adequate (sh3 f) (sh3 d) zero (rl ∷ pw ∷ tw ∷ γ)) happ)
```

<!--en-->
The clause `CodesAt`{.Agda} identifies `cs`{.Agda} with the set of codes over the stage `Lset δ`{.Agda}, by `CodesAt-out`{.Agda}. The two compared sets live in the next stage, but their names are written over the stage `Lset δ`{.Agda}, so this set of codes is indexed by `δ`{.Agda} and not by `sucV δ`{.Agda}.
<!--zh-->
子句 `CodesAt`{.Agda} 由 `CodesAt-out`{.Agda} 把 `cs`{.Agda} 等同于[层]{.term-ref #stage} `Lset δ`{.Agda} 上全体码的集合。两个被比较的集合住在下一[层]{.term-ref #stage}，但它们的名字写在[层]{.term-ref #stage} `Lset δ`{.Agda} 之上，所以这个码集的下标是 `δ`{.Agda} 而不是 `sucV δ`{.Agda}。
<!--ja-->
節 `CodesAt`{.Agda} は、`CodesAt-out`{.Agda} により、`cs`{.Agda} を段階 `Lset δ`{.Agda} の上の符号全体の集合と同一視する。比較される二つの集合は次の段階に住むが、それらの名前は段階 `Lset δ`{.Agda} の上に書かれるので、この符号の集合の添字は `sucV δ`{.Agda} ではなく `δ`{.Agda} である。
<!--/-->

```agda
      qcs : cs .fst ≡ (AllCodes (LsetS δ od)) .fst
      qcs = cong (λ p → p .fst) (CodesAt-out (LsetS δ od) zero (sh3 zero) (cs ∷ rl ∷ pw ∷ tw ∷ γ) qtw hcs)
```

<!--en-->
All five hypotheses of `Slots`{.Agda} now hold, and we apply the module.
<!--zh-->
`Slots`{.Agda} 的五个假设现在都成立，于是我们应用这个模块。
<!--ja-->
`Slots`{.Agda} の五つの仮定がすべて成り立つので、このモジュールを適用する。
<!--/-->

```agda
      module K = Slots tw pw rl cs ro c0 qtw hrel qcs qro qc0
```

<!--en-->
Suppose the least names `t₁`{.Agda} and `t₂`{.Agda} of the two sets are in the relation `t₁ ≺ₙ t₂`{.Agda}. Converting their leastness to `IsLeastName`{.Agda} and applying `stepAt-fill`{.Agda} puts `a`{.Agda} below `b`{.Agda} in the step order. The two memberships in the next stage complete the comparison `Under`{.Agda}.
<!--zh-->
设两个集合的最小名字 `t₁`{.Agda} 与 `t₂`{.Agda} 满足 `t₁ ≺ₙ t₂`{.Agda}。把它们的最小性转换为 `IsLeastName`{.Agda}，再应用 `stepAt-fill`{.Agda}，就得到在一步序中 `a`{.Agda} 低于 `b`{.Agda}。再加上两个属于下一[层]{.term-ref #stage}的成员关系，比较 `Under`{.Agda} 便完成了。
<!--ja-->
二つの集合の最小の名前 `t₁`{.Agda} と `t₂`{.Agda} が `t₁ ≺ₙ t₂`{.Agda} の関係にあるとする。それらの最小性を `IsLeastName`{.Agda} に変換して `stepAt-fill`{.Agda} を適用すれば、一歩の順序で `a`{.Agda} が `b`{.Agda} より下にある。次の段階への二つの帰属を加えると、比較 `Under`{.Agda} が完成する。
<!--/-->

```agda
      atNames : Σ[ t₁ ∶ NM.Name ] Σ[ t₂ ∶ NM.Name ] (K.LeastFst t₁ × (K.LeastSnd t₂ × (t₁ NM.≺ₙ t₂)))
              → Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst)
      atNames (t₁ , (t₂ , (l₁ , (l₂ , lt)))) =
        a .snd , (b .snd , stepAt-fill δ ordW a b t₁ t₂ (K.leastFst-out t₁ l₁) (K.leastSnd-out t₂ l₂) lt)
```

<!--en-->
For the converse direction we fix an actual entry `rl`{.Agda} that the table records at `δ`{.Agda} and that realizes the order of the stage, together with the memberships of the two compared sets in the next stage. We supply the six witnesses ourselves, and none of them is merely present.
<!--zh-->
反方向则固定一个实际的表项 `rl`{.Agda}，它由表记录在 `δ`{.Agda} 处并且实现这一[层]{.term-ref #stage}的序，同时固定两个被比较的集合属于下一[层]{.term-ref #stage}的成员关系。六个见证由我们自己给出，其中没有一个只是「仅仅存在」。
<!--ja-->
逆の方向では、表が `δ`{.Agda} に記録しており段階の順序を実現する実際の項 `rl`{.Agda} と、比較される二つの集合が次の段階に属することを固定する。六つの証人は自分で与え、そのどれも単に存在するだけのものではない。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Pack (rl : S) (hpr : pr δ (rl .fst) ∈ᵗ (lookup f γ) .fst)
              (hrel : IsRel δ rl)
              (hx : (lookup u γ) .fst ∈ᵗ Lset (sucV δ))
              (hy : (lookup v γ) .fst ∈ᵗ Lset (sucV δ)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The witnesses are the tower `towerS δ od`{.Agda}, the definable power set `powS δ od`{.Agda}, the entry `rl`{.Agda}, the set `AllCodes (LsetS δ od)`{.Agda} of codes over the stage, and the two constants. With them, `Slots`{.Agda} applies in the same way as before.
<!--zh-->
这些见证是塔 `towerS δ od`{.Agda}、可定义幂集 `powS δ od`{.Agda}、表项 `rl`{.Agda}、[层]{.term-ref #stage}上全体码的集合 `AllCodes (LsetS δ od)`{.Agda}，以及两个常元。有了它们，`Slots`{.Agda} 的应用方式与前面相同。
<!--ja-->
証人は、塔 `towerS δ od`{.Agda}、定義可能冪集合 `powS δ od`{.Agda}、項 `rl`{.Agda}、段階の上の符号全体の集合 `AllCodes (LsetS δ od)`{.Agda}、そして二つの定数である。これらがあれば、`Slots`{.Agda} は先と同じように適用できる。
<!--/-->

```agda
    private module K = Slots (towerS δ od) (powS δ od) rl (AllCodes (LsetS δ od))
                         codeOrder (AllCodes ∅ʟ) (towerS-fst δ od) hrel refl refl refl
```

<!--en-->
The two compared sets are new members of the next stage.
<!--zh-->
两个被比较的集合是下一[层]{.term-ref #stage}的新成员。
<!--ja-->
比較される二つの集合は次の段階の新しい成員である。
<!--/-->

```agda
    private
      a : New δ
      a = (lookup u γ) .fst , hx
      b : New δ
      b = (lookup v γ) .fst , hy
```

<!--en-->
The first clause says that the tower satisfies the graph of the stage, which is `Lset-defines`{.Agda} at the equation `towerS-fst`{.Agda}.
<!--zh-->
第一条子句说塔满足这一[层]{.term-ref #stage}的图，这是 `Lset-defines`{.Agda} 在等式 `towerS-fst`{.Agda} 处的实例。
<!--ja-->
最初の節は、塔が段階のグラフを満たすことを述べる。これは等式 `towerS-fst`{.Agda} における `Lset-defines`{.Agda} である。
<!--/-->

```agda
      hg : ⟨ (towerS δ od ∷ γ) ⊨ LsetGraphAt zero (suc d) ⟩♯
      hg = Lset-defines zero (suc d) (towerS δ od ∷ γ) od (towerS-fst δ od)
```

<!--en-->
The second says that the power set satisfies `DefAt`{.Agda}. The adequacy `DefAt-stage`{.Agda} turns the satisfaction into an equation with the definable power set of the stage, and that equation is `powS-fst`{.Agda}.
<!--zh-->
第二条说幂集满足 `DefAt`{.Agda}。充分性 `DefAt-stage`{.Agda} 把满足关系变成与该[层]{.term-ref #stage}可定义幂集的等式，而这个等式就是 `powS-fst`{.Agda}。
<!--ja-->
二つ目は、冪集合が `DefAt`{.Agda} を満たすことを述べる。妥当性 `DefAt-stage`{.Agda} は充足を段階の定義可能冪集合との等式に変え、その等式が `powS-fst`{.Agda} である。
<!--/-->

```agda
      hdef : ⟨ (powS δ od ∷ towerS δ od ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
      hdef = subst ⟨_⟩♯ (sym (DefAt-stage δ od zero (suc zero) (powS δ od ∷ towerS δ od ∷ γ) (towerS-fst δ od)))
        (powS-fst δ od)
```

<!--en-->
Since the definable power set is the next stage, a member of the next stage is a member of `powS δ od`{.Agda}.
<!--zh-->
由于可定义幂集就是下一[层]{.term-ref #stage}，下一[层]{.term-ref #stage}的成员也是 `powS δ od`{.Agda} 的成员。
<!--ja-->
定義可能冪集合は次の段階なので、次の段階の成員は `powS δ od`{.Agda} の成員である。
<!--/-->

```agda
      inPow : (x : V♯) → x ∈ᵗ Lset (sucV δ) → x ∈ᵗ (powS δ od) .fst
      inPow x h = subst (x ∈ᵗ_) (sym (powS-fst δ od)) (subst (x ∈ᵗ_) (Lset-suc δ) h)
```

<!--en-->
The table clause is the membership of the pair of `δ`{.Agda} and `rl`{.Agda} in the table, moved into satisfaction by `appAt-adequate`{.Agda}.
<!--zh-->
表的子句是 `δ`{.Agda} 与 `rl`{.Agda} 的有序对属于表，它由 `appAt-adequate`{.Agda} 移入满足关系。
<!--ja-->
表の節は、`δ`{.Agda} と `rl`{.Agda} の順序対が表に属することであり、`appAt-adequate`{.Agda} により充足へ移される。
<!--/-->

```agda
      happ : ⟨ (rl ∷ powS δ od ∷ towerS δ od ∷ γ) ⊨ appAt (sh3 f) (sh3 d) zero ⟩♯
      happ = subst ⟨_⟩♯ (sym (appAt-adequate (sh3 f) (sh3 d) zero (rl ∷ powS δ od ∷ towerS δ od ∷ γ))) hpr
```

<!--en-->
The clause for the codes is `CodesAt-in`{.Agda} at the code set of the stage.
<!--zh-->
码的子句是 `CodesAt-in`{.Agda} 在该[层]{.term-ref #stage}的码集处的实例。
<!--ja-->
符号の節は、段階の符号の集合における `CodesAt-in`{.Agda} である。
<!--/-->

```agda
      hcs : ⟨ (AllCodes (LsetS δ od) ∷ rl ∷ powS δ od ∷ towerS δ od ∷ γ) ⊨ CodesAt zero (sh3 zero) ⟩♯
      hcs = CodesAt-in (LsetS δ od) zero (sh3 zero)
        (AllCodes (LsetS δ od) ∷ rl ∷ powS δ od ∷ towerS δ od ∷ γ) (towerS-fst δ od) refl
```

<!--en-->
We abbreviate by `Holds`{.Agda} the final comparison at these witnesses. A comparison in the step order must now produce it, but only under a sheaf existential: the least names of the two sets are merely present.
<!--zh-->
我们把这些见证处的最后比较缩写为 `Holds`{.Agda}。一步序中的比较现在必须产出它，但只能在层化存在量化之下，因为两个集合的最小名字只是「仅仅存在」。
<!--ja-->
これらの証人での最後の比較を `Holds`{.Agda} と略記する。一歩の順序での比較は今これを作らなければならないが、層化存在量化の下でだけである。二つの集合の最小の名前は単に存在するだけだからである。
<!--/-->

```agda
      Holds : Type (ℓ-suc ℓ)
      Holds = StepHolds (towerS δ od) (powS δ od) rl (AllCodes (LsetS δ od)) codeOrder (AllCodes ∅ʟ)

      hstep : ⟨ stepOrder δ od .fst a b ⟩♯ → ∥ Holds ∥♯[ ℓ ]
```

<!--en-->
The goal `∥ Holds ∥♯[ ℓ ]`{.Agda} is a null proposition, so `rec♯`{.Agda} opens the sheaf existentials of the least names of `b`{.Agda} and of `a`{.Agda}, which `leastNameOf`{.Agda} supplies.
<!--zh-->
目标 `∥ Holds ∥♯[ ℓ ]`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 可以打开 `b`{.Agda} 与 `a`{.Agda} 的最小名字的层化存在量化，它们由 `leastNameOf`{.Agda} 提供。
<!--ja-->
目標 `∥ Holds ∥♯[ ℓ ]`{.Agda} は零化命題なので、`rec♯`{.Agda} は `b`{.Agda} と `a`{.Agda} の最小の名前の層化存在量化を開ける。それらは `leastNameOf`{.Agda} が与える。
<!--/-->

```agda
      hstep cmp =
        rec♯ ∥ Holds ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ n₁ →
        rec♯ ∥ Holds ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ n₂ →
```

<!--en-->
Inside, `stepAt-read`{.Agda} turns the comparison in the step order into the comparison `lt`{.Agda} of the two chosen least names, again under a sheaf existential, and `holds-in`{.Agda} concludes after converting the leastness.
<!--zh-->
在其内部，`stepAt-read`{.Agda} 把一步序中的比较变成所选两个最小名字的比较 `lt`{.Agda}，同样在层化存在量化之下，随后 `holds-in`{.Agda} 在转换最小性之后得出结论。
<!--ja-->
その内側で、`stepAt-read`{.Agda} は一歩の順序での比較を、選んだ二つの最小の名前の比較 `lt`{.Agda} に変える。これも層化存在量化の下にある。最小性を変換したあと `holds-in`{.Agda} が結論を出す。
<!--/-->

```agda
          map♯ (λ lt → K.holds-in (n₁ .fst) (n₂ .fst) (K.leastFst-in (n₁ .fst) (n₁ .snd))
                                    (K.leastSnd-in (n₂ .fst) (n₂ .snd)) lt)
               (stepAt-read δ ordW a b (n₁ .fst) (n₂ .fst) (n₁ .snd) (n₂ .snd) cmp))
```

<!--en-->
The two remaining lines are the arguments of the eliminations, the least names of `b`{.Agda} and `a`{.Agda}.
<!--zh-->
其余两行是两次消去的参数，即 `b`{.Agda} 与 `a`{.Agda} 的最小名字。
<!--ja-->
残りの二行は二つの除去の引数、すなわち `b`{.Agda} と `a`{.Agda} の最小の名前である。
<!--/-->

```agda
        (leastNameOf δ ordW b))
        (leastNameOf δ ordW a)
```

<!--en-->
Packing assembles the nested tuple of the six layers. The first components are the tower with the graph clause.
<!--zh-->
打包把六层的嵌套元组装配起来。最先的分量是塔及其图子句。
<!--ja-->
パッキングは六つの層の入れ子の組を組み立てる。最初の成分は塔とそのグラフの節である。
<!--/-->

```agda
    packAll : ⟨ stepOrder δ od .fst a b ⟩♯ → ∥ Σ[ tw ∶ S ] One tw ∥♯[ ℓ ]
    packAll cmp = map♯ (λ h →
        towerS δ od
      , ( hg
```

<!--en-->
Next come the power set, its clause, and the memberships of the two compared sets.
<!--zh-->
接着是幂集、它的子句，以及两个被比较的集合的成员关系。
<!--ja-->
次に冪集合、その節、比較される二つの集合の帰属が来る。
<!--/-->

```agda
        , ∣ powS δ od
          , ( hdef
            , ( inPow ((lookup u γ) .fst) hx
              , ( inPow ((lookup v γ) .fst) hy
```

<!--en-->
Then the entry `rl`{.Agda} with the table clause, and the set of codes over the stage.
<!--zh-->
然后是表项 `rl`{.Agda} 及表的子句，以及[层]{.term-ref #stage}上的码集。
<!--ja-->
続いて、項 `rl`{.Agda} と表の節、段階の上の符号の集合が来る。
<!--/-->

```agda
                , ∣ rl
                  , ( happ
                    , ∣ AllCodes (LsetS δ od)
```

<!--en-->
The code order and the code set over the empty set are constants, so their equations are `refl`{.Agda}.
<!--zh-->
码的序与空集上的码集都是常元，所以它们的等式是 `refl`{.Agda}。
<!--ja-->
符号の順序と空集合の上の符号の集合は定数なので、その等式は `refl`{.Agda} である。
<!--/-->

```agda
                      , ( hcs
                        , ∣ codeOrder
                          , ( refl
```

<!--en-->
The innermost component is the final comparison `h`{.Agda}, which `hstep`{.Agda} provides under the sheaf existential that `map♯`{.Agda} passes over.
<!--zh-->
最内层的分量是最后的比较 `h`{.Agda}，它由 `hstep`{.Agda} 在层化存在量化之下提供，`map♯`{.Agda} 把它传了进来。
<!--ja-->
最も内側の成分は最後の比較 `h`{.Agda} であり、`hstep`{.Agda} が層化存在量化の下で与え、`map♯`{.Agda} がそれを受け渡す。
<!--/-->

```agda
                            , ∣ AllCodes ∅ʟ , ( refl , h ) ∣♯ ) ∣♯ ) ∣♯ ) ∣♯ ) ) ) ∣♯ ))
      (hstep cmp)
```

</div>
</details>

<!--en-->
`-- perf:` `read`{.Agda} eliminates the six binders through named continuations `k₁`{.Agda} to `k₆`{.Agda} typed by `One`{.Agda} to `Six`{.Agda}; with inferred payloads it took 4.05 s, named it takes under 0.1 s.
<!--zh-->
`-- perf:` `read`{.Agda} 通过带名字的续延 `k₁`{.Agda} 到 `k₆`{.Agda} 消去六个约束，续延的类型由 `One`{.Agda} 到 `Six`{.Agda} 给出；让载荷由推断得出时耗时 4.05 秒，给它们命名后不到 0.1 秒。
<!--ja-->
`-- perf:` `read`{.Agda} は六つの束縛を名前つきの継続 `k₁`{.Agda} から `k₆`{.Agda} で除去し、継続の型は `One`{.Agda} から `Six`{.Agda} で与える。載荷を推論に任せると 4.05 秒かかったが、名前をつけると 0.1 秒未満である。
<!--/-->

<!--en-->
**Lemma** (`read`{.Agda}) Given the correctness of the table at `δ`{.Agda}, a satisfied `Stp d f u v`{.Agda} yields the comparison of `u`{.Agda} and `v`{.Agda} in the step order, under a sheaf existential. The definition unfolds `Stp`{.Agda} and `StepHolds`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} opens the outermost sheaf existential, and the continuation `k₁`{.Agda} handles the witness it provides.
<!--zh-->
**引理** (`read`{.Agda}) 给定表在 `δ`{.Agda} 处的正确性，被满足的 `Stp d f u v`{.Agda} 在层化存在量化之下给出 `u`{.Agda} 与 `v`{.Agda} 在一步序中的比较。定义展开 `Stp`{.Agda} 与 `StepHolds`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 打开最外层的层化存在量化，续延 `k₁`{.Agda} 处理它所给出的见证。
<!--ja-->
**補題** (`read`{.Agda}) 表が `δ`{.Agda} で正しいとき、満たされた `Stp d f u v`{.Agda} は、`u`{.Agda} と `v`{.Agda} の一歩の順序での比較を層化存在量化の下で与える。定義は `Stp`{.Agda} と `StepHolds`{.Agda} を展開する。目標は零化命題なので、`rec♯`{.Agda} が最も外側の層化存在量化を開き、継続 `k₁`{.Agda} がそれが与える証人を扱う。
<!--/-->

```agda
  opaque
    unfolding Stp StepHolds
    read : ((r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r) → ⟨ γ ⊨ Stp d f u v ⟩♯ → Goal
    read vals h = rec♯ GoalP nGoal k₁ h
      where
```

<!--en-->
The goal and its nullness are named once. The statement `nGoal`{.Agda} is the fact that `∥ Under … ∥♯[ ℓ ]`{.Agda} is a null proposition.
<!--zh-->
目标及其零化性各命名一次。陈述 `nGoal`{.Agda} 说明 `∥ Under … ∥♯[ ℓ ]`{.Agda} 是零化命题。
<!--ja-->
目標とその零化性にそれぞれ一度だけ名前をつける。主張 `nGoal`{.Agda} は、`∥ Under … ∥♯[ ℓ ]`{.Agda} が零化命題であることである。
<!--/-->

```agda
      GoalP : hProp (ℓ-suc ℓ)
      GoalP = ∥ Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯ₚ[ ℓ ]

      nGoal : isNull ℓ GoalP
      nGoal = null∥∥♯ _
```

<!--en-->
The type `T₁`{.Agda} is a witness `tw`{.Agda} with a proof of `One tw`{.Agda}, and each next type extends the tuple of earlier witnesses by one more layer.
<!--zh-->
类型 `T₁`{.Agda} 是见证 `tw`{.Agda} 连同 `One tw`{.Agda} 的证明，之后每个类型都把前面各见证的元组再延长一层。
<!--ja-->
型 `T₁`{.Agda} は証人 `tw`{.Agda} と `One tw`{.Agda} の証明であり、以後の各型は、それまでの証人の組をもう一層延ばす。
<!--/-->

```agda
      T₁ : Type (ℓ-suc ℓ)
      T₁ = Σ[ tw ∶ S ] One tw

      T₂ : T₁ → Type (ℓ-suc ℓ)
      T₂ s₁ = Σ[ pw ∶ S ] Two (s₁ .fst) pw
```

<!--en-->
The types `T₃`{.Agda} and `T₄`{.Agda} add the entry `rl`{.Agda} with its layer, and the set of codes `cs`{.Agda} with its layer.
<!--zh-->
类型 `T₃`{.Agda} 与 `T₄`{.Agda} 分别添加表项 `rl`{.Agda} 及其层，以及码集 `cs`{.Agda} 及其层。
<!--ja-->
型 `T₃`{.Agda} と `T₄`{.Agda} は、項 `rl`{.Agda} とその層、符号の集合 `cs`{.Agda} とその層を加える。
<!--/-->

```agda
      T₃ : (s₁ : T₁) → T₂ s₁ → Type (ℓ-suc ℓ)
      T₃ s₁ s₂ = Σ[ rl ∶ S ] Three (s₁ .fst) (s₂ .fst) rl

      T₄ : (s₁ : T₁) (s₂ : T₂ s₁) → T₃ s₁ s₂ → Type (ℓ-suc ℓ)
      T₄ s₁ s₂ s₃ = Σ[ cs ∶ S ] Four (s₁ .fst) (s₂ .fst) (s₃ .fst) cs
```

<!--en-->
The types `T₅`{.Agda} and `T₆`{.Agda} add the constants `ro`{.Agda} and `c0`{.Agda}.
<!--zh-->
类型 `T₅`{.Agda} 与 `T₆`{.Agda} 添加常元 `ro`{.Agda} 与 `c0`{.Agda}。
<!--ja-->
型 `T₅`{.Agda} と `T₆`{.Agda} は定数 `ro`{.Agda} と `c0`{.Agda} を加える。
<!--/-->

```agda
      T₅ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) → T₄ s₁ s₂ s₃ → Type (ℓ-suc ℓ)
      T₅ s₁ s₂ s₃ s₄ = Σ[ ro ∶ S ] Five (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) ro

      T₆ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) → T₅ s₁ s₂ s₃ s₄ → Type (ℓ-suc ℓ)
      T₆ s₁ s₂ s₃ s₄ s₅ = Σ[ c0 ∶ S ] Six (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) (s₅ .fst) c0
```

<!--en-->
The innermost continuation `k₆`{.Agda} receives all six witnesses, each with the clauses of its layer, and its goal is the goal of the reading direction.
<!--zh-->
最内层的续延 `k₆`{.Agda} 接收全部六个见证，每个都带着它那一层的子句，它的目标就是读出方向的目标。
<!--ja-->
最も内側の継続 `k₆`{.Agda} は六つの証人を、それぞれの層の節とともに受け取り、その目標は読み出しの方向の目標である。
<!--/-->

```agda
      k₆ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) (s₅ : T₅ s₁ s₂ s₃ s₄)
         → T₆ s₁ s₂ s₃ s₄ s₅ → Goal
```

<!--en-->
It hands the witnesses to `atAll`{.Agda}, and the projections select, in order, the clauses of the layers.
<!--zh-->
它把这些见证交给 `atAll`{.Agda}，各投影依次选出各层的子句。
<!--ja-->
それは証人を `atAll`{.Agda} に渡し、射影が各層の節を順に選び出す。
<!--/-->

```agda
      k₆ s₁ s₂ s₃ s₄ s₅ s₆ =
        atAll (s₁ .fst) (s₂ .fst) (s₃ .fst) (s₄ .fst) (s₅ .fst) (s₆ .fst)
          (s₁ .snd .fst) (s₂ .snd .fst) (s₂ .snd .snd .fst) (s₂ .snd .snd .snd .fst)
          (s₃ .snd .fst) (s₄ .snd .fst) vals (s₅ .snd .fst) (s₆ .snd .fst) (s₆ .snd .snd)
```

<!--en-->
Each of the other continuations opens one more sheaf existential, with `rec♯`{.Agda}, and passes the new witness inward. The continuation `k₅`{.Agda} opens the layer for `c0`{.Agda}, and `k₄`{.Agda} opens the layer for `ro`{.Agda}.
<!--zh-->
其余每个续延都用 `rec♯`{.Agda} 再打开一层层化存在量化，并把新的见证向内传递。续延 `k₅`{.Agda} 打开 `c0`{.Agda} 的层，`k₄`{.Agda} 打开 `ro`{.Agda} 的层。
<!--ja-->
他の各継続は `rec♯`{.Agda} でもう一つの層化存在量化を開き、新しい証人を内側へ渡す。継続 `k₅`{.Agda} は `c0`{.Agda} の層を、`k₄`{.Agda} は `ro`{.Agda} の層を開く。
<!--/-->

```agda
      k₅ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) (s₄ : T₄ s₁ s₂ s₃) → T₅ s₁ s₂ s₃ s₄ → Goal
      k₅ s₁ s₂ s₃ s₄ s₅ = rec♯ GoalP nGoal (k₆ s₁ s₂ s₃ s₄ s₅) (s₅ .snd .snd)

      k₄ : (s₁ : T₁) (s₂ : T₂ s₁) (s₃ : T₃ s₁ s₂) → T₄ s₁ s₂ s₃ → Goal
      k₄ s₁ s₂ s₃ s₄ = rec♯ GoalP nGoal (k₅ s₁ s₂ s₃ s₄) (s₄ .snd .snd)
```

<!--en-->
The continuations `k₃`{.Agda} and `k₂`{.Agda} open the layers for `cs`{.Agda} and `rl`{.Agda}.
<!--zh-->
续延 `k₃`{.Agda} 与 `k₂`{.Agda} 打开 `cs`{.Agda} 与 `rl`{.Agda} 的层。
<!--ja-->
継続 `k₃`{.Agda} と `k₂`{.Agda} は `cs`{.Agda} と `rl`{.Agda} の層を開く。
<!--/-->

```agda
      k₃ : (s₁ : T₁) (s₂ : T₂ s₁) → T₃ s₁ s₂ → Goal
      k₃ s₁ s₂ s₃ = rec♯ GoalP nGoal (k₄ s₁ s₂ s₃) (s₃ .snd .snd)

      k₂ : (s₁ : T₁) → T₂ s₁ → Goal
      k₂ s₁ s₂ = rec♯ GoalP nGoal (k₃ s₁ s₂) (s₂ .snd .snd .snd .snd)
```

<!--en-->
The continuation `k₁`{.Agda} opens the layer for `pw`{.Agda}, which completes the reading direction.
<!--zh-->
续延 `k₁`{.Agda} 打开 `pw`{.Agda} 的层，读出方向到此完成。
<!--ja-->
継続 `k₁`{.Agda} は `pw`{.Agda} の層を開き、読み出しの方向が完成する。
<!--/-->

```agda
      k₁ : T₁ → Goal
      k₁ s₁ = rec♯ GoalP nGoal (k₂ s₁) (s₁ .snd .snd)
```

<!--en-->
**Lemma** (`fill`{.Agda}) Conversely, let an entry `rl`{.Agda} be recorded at `δ`{.Agda} and realize the order of the stage. A comparison of `u`{.Agda} and `v`{.Agda} in the step order, which carries the memberships in the next stage, yields a satisfied `Stp d f u v`{.Agda}. The proof is `packAll`{.Agda}.
<!--zh-->
**引理** (`fill`{.Agda}) 反过来，设表项 `rl`{.Agda} 记录在 `δ`{.Agda} 处并实现这一[层]{.term-ref #stage}的序。`u`{.Agda} 与 `v`{.Agda} 在一步序中的比较带着它们属于下一[层]{.term-ref #stage}的成员关系，它给出被满足的 `Stp d f u v`{.Agda}。证明就是 `packAll`{.Agda}。
<!--ja-->
**補題** (`fill`{.Agda}) 逆に、項 `rl`{.Agda} が `δ`{.Agda} に記録され、段階の順序を実現するとする。`u`{.Agda} と `v`{.Agda} の一歩の順序での比較は、次の段階への帰属を伴っており、満たされた `Stp d f u v`{.Agda} を与える。証明は `packAll`{.Agda} である。
<!--/-->

```agda
    fill : (r : S) → pr δ (r .fst) ∈ᵗ (lookup f γ) .fst → IsRel δ r
         → Under δ (stepOrder δ od) ((lookup u γ) .fst) ((lookup v γ) .fst)
         → ⟨ γ ⊨ Stp d f u v ⟩♯
    fill r hpr hrel (hx , (hy , cmp)) = Pack.packAll r hpr hrel hx hy cmp
```

</div>
</details>

<!--en-->
## The relation set of an ordinal

The two directions are exactly the two conditions that the parameter `Stp`{.Agda} of `Ordered`{.Agda} must satisfy, and the module `Reading`{.Agda} proves them for our formula.

**Construction** (`stp-out`{.Agda} `stp-in`{.Agda})

- `stp-out`{.Agda} A satisfied `Stp d f u v`{.Agda} yields the comparison in the step order, under a sheaf existential, for every correct table.
- `stp-in`{.Agda} A comparison in the step order yields a satisfied `Stp d f u v`{.Agda}.
<!--zh-->
## 序数的关系集合

这两个方向恰好是 `Ordered`{.Agda} 的参数 `Stp`{.Agda} 必须满足的两个条件，而模块 `Reading`{.Agda} 对我们的公式证明了它们。

**构造** (`stp-out`{.Agda} `stp-in`{.Agda})

- `stp-out`{.Agda} 对每个正确的表，被满足的 `Stp d f u v`{.Agda} 在层化存在量化之下给出一步序中的比较。
- `stp-in`{.Agda} 一步序中的比较给出被满足的 `Stp d f u v`{.Agda}。
<!--ja-->
## 順序数の関係集合

この二つの方向は、`Ordered`{.Agda} の引数 `Stp`{.Agda} が満たすべき二つの条件にほかならず、モジュール `Reading`{.Agda} が私たちの論理式についてそれらを証明した。

**構成** (`stp-out`{.Agda} `stp-in`{.Agda})

- `stp-out`{.Agda} 正しい表に対して、満たされた `Stp d f u v`{.Agda} は、一歩の順序での比較を層化存在量化の下で与える。
- `stp-in`{.Agda} 一歩の順序での比較は、満たされた `Stp d f u v`{.Agda} を与える。
<!--/-->

```agda
stp-out : StpOut Stp
stp-out = Reading.read

stp-in : StpIn Stp
stp-in = Reading.fill
```

<!--en-->
Applying `Ordered`{.Agda} to the formula and its two conditions yields everything that the preceding chapters prove for an adequate comparison, in particular the relation set `relL`{.Agda} of an ordinal `α`{.Agda}, with its two readings `relL-fill`{.Agda} and `relL-rep`{.Agda}. The set `relL`{.Agda} contains the ordered pair of two members of `Lset α`{.Agda} exactly when the order `orderAt`{.Agda} of the stage compares them. We re-export these.
<!--zh-->
把 `Ordered`{.Agda} 应用于这条公式及其两个条件，就得到前面各章对充分的比较所证明的一切，特别是序数 `α`{.Agda} 的关系集合 `relL`{.Agda}，以及它的两个读法 `relL-fill`{.Agda} 与 `relL-rep`{.Agda}。集合 `relL`{.Agda} 含有 `Lset α`{.Agda} 的两个成员的有序对，当且仅当[层]{.term-ref #stage}的序 `orderAt`{.Agda} 比较它们。我们把这些再导出。
<!--ja-->
`Ordered`{.Agda} をこの論理式とその二つの条件に適用すると、前の諸章が妥当な比較について証明したことがすべて得られる。特に、順序数 `α`{.Agda} の関係集合 `relL`{.Agda} と、その二つの読み方 `relL-fill`{.Agda} および `relL-rep`{.Agda} が得られる。集合 `relL`{.Agda} が `Lset α`{.Agda} の二つの成員の順序対を含むのは、段階の順序 `orderAt`{.Agda} がそれらを比較するときに限る。これらを再エクスポートする。
<!--/-->

```agda
open Ordered Stp stp-out stp-in public
```

<!--en-->
## A bounding stage for a set

The canonical well-ordering of a single stage is not yet what a set of the constructible universe needs. Given a constructible set `a`{.Agda}, we choose one ordinal whose stage contains `a`{.Agda}, its members and their members, so that every element that matters for `a`{.Agda} is compared in one common order. The module `Bound`{.Agda} fixes `a`{.Agda} and a proof that it is constructible.
<!--zh-->
## 集合的上界[层]{.term-ref #stage}

单个[层]{.term-ref #stage}的典范良序，还不是可构造宇宙中的集合所需要的。对于可构造集合 `a`{.Agda}，我们选取一个序数，使它的[层]{.term-ref #stage}含有 `a`{.Agda}、`a`{.Agda} 的元素以及这些元素的元素，这样与 `a`{.Agda} 有关的所有元素就都在同一个序中比较。模块 `Bound`{.Agda} 固定 `a`{.Agda} 及其可构造性的证明。
<!--ja-->
## 集合の上界となる段階

一つの段階の正準整列順序は、構成可能宇宙の集合が必要とするものとしてはまだ十分でない。構成可能集合 `a`{.Agda} に対して、`a`{.Agda}、その要素、その要素の要素を含む段階をもつ順序数を一つ選び、`a`{.Agda} に関わるすべての要素が一つの共通の順序で比較されるようにする。モジュール `Bound`{.Agda} は `a`{.Agda} とその構成可能性の証明を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (a : V♯) (p : ⟨ isL a ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`boundOrd`{.Agda} `boundOrd-ord`{.Agda})

- `boundOrd`{.Agda} The bounding ordinal given by `stageBound`{.Agda}. It lies above `ω`{.Agda} and above the stage index of `a`{.Agda}.
- `boundOrd-ord`{.Agda} It is an ordinal.
<!--zh-->
**构造** (`boundOrd`{.Agda} `boundOrd-ord`{.Agda})

- `boundOrd`{.Agda} 由 `stageBound`{.Agda} 给出的上界序数，它大于 `ω`{.Agda}，也大于 `a`{.Agda} 的[层]{.term-ref #stage}索引。
- `boundOrd-ord`{.Agda} 它是序数。
<!--ja-->
**構成** (`boundOrd`{.Agda} `boundOrd-ord`{.Agda})

- `boundOrd`{.Agda} `stageBound`{.Agda} が与える上界順序数で、`ω`{.Agda} と `a`{.Agda} の段階の添字の上にある。
- `boundOrd-ord`{.Agda} それは順序数である。
<!--/-->

```agda
  boundOrd : V♯
  boundOrd = stageBound a p .fst

  boundOrd-ord : IsOrd boundOrd
  boundOrd-ord = stageBound a p .snd .fst
```

<!--en-->
**Lemma** (`boundOrd-isL`{.Agda}) The bounding ordinal is constructible. It is a member of the stage of its successor, which is an ordinal by `suc-ord`{.Agda}, and a member of a stage of an ordinal is constructible by `Lset→isL`{.Agda}.
<!--zh-->
**引理** (`boundOrd-isL`{.Agda}) 上界序数是可构造的。它是其后继的[层]{.term-ref #stage}的成员，该后继由 `suc-ord`{.Agda} 是序数，而序数的[层]{.term-ref #stage}的成员由 `Lset→isL`{.Agda} 是可构造的。
<!--ja-->
**補題** (`boundOrd-isL`{.Agda}) 上界順序数は構成可能である。それは後者の段階の成員であり、その後者は `suc-ord`{.Agda} により順序数であり、順序数の段階の成員は `Lset→isL`{.Agda} により構成可能である。
<!--/-->

```agda
  boundOrd-isL : ⟨ isL boundOrd ⟩
  boundOrd-isL = Lset→isL (sucV boundOrd) (suc-ord boundOrd-ord) boundOrd (ord∈Lset-suc boundOrd boundOrd-ord)
```

<!--en-->
**Construction** (`boundOrder`{.Agda}) The order of the stage `Lset boundOrd`{.Agda} is the order `orderAt`{.Agda} of the stage at the bounding ordinal.
<!--zh-->
**构造** (`boundOrder`{.Agda}) [层]{.term-ref #stage} `Lset boundOrd`{.Agda} 的序，就是上界序数处的[层]{.term-ref #stage}的序 `orderAt`{.Agda}。
<!--ja-->
**構成** (`boundOrder`{.Agda}) 段階 `Lset boundOrd`{.Agda} の順序は、上界順序数における段階の順序 `orderAt`{.Agda} である。
<!--/-->

```agda
  boundOrder : SWO♯ (Mem (Lset boundOrd))
  boundOrder = orderAt boundOrd boundOrd-ord
```

<!--en-->
**Construction** (`orderL`{.Agda}) Its representation inside the constructible universe is the relation set `relL`{.Agda} of the bounding ordinal. The constructibility of the ordinal and its certificate, which `relL`{.Agda} requires, are the two lemmas above.
<!--zh-->
**构造** (`orderL`{.Agda}) 它在可构造宇宙内部的表示，是上界序数的关系集合 `relL`{.Agda}。`relL`{.Agda} 所要求的序数的可构造性及其证书，就是上面的两条引理。
<!--ja-->
**構成** (`orderL`{.Agda}) 構成可能宇宙の内部でのその表現は、上界順序数の関係集合 `relL`{.Agda} である。`relL`{.Agda} が要求する順序数の構成可能性とその証明書は、上の二つの補題である。
<!--/-->

```agda
  orderL : S
  orderL = relL boundOrd boundOrd-isL boundOrd-ord
```

<!--en-->
**Lemma** (`orderL-fill`{.Agda}) If the order of the stage compares two of its members, then the set `orderL`{.Agda} contains their ordered pair. This is `relL-fill`{.Agda} at the bounding ordinal.
<!--zh-->
**引理** (`orderL-fill`{.Agda}) 若[层]{.term-ref #stage}的序比较了它的两个成员，则集合 `orderL`{.Agda} 含有它们的有序对。这是 `relL-fill`{.Agda} 在上界序数处的实例。
<!--ja-->
**補題** (`orderL-fill`{.Agda}) 段階の順序がその二つの成員を比較するなら、集合 `orderL`{.Agda} はそれらの順序対を含む。これは上界順序数での `relL-fill`{.Agda} である。
<!--/-->

```agda
  orderL-fill : (x y : Mem (Lset boundOrd)) → relOf boundOrder x y → pr (x .fst) (y .fst) ∈ᵗ orderL .fst
  orderL-fill = relL-fill boundOrd boundOrd-isL boundOrd-ord
```

<!--en-->
**Lemma** (`orderL-rep`{.Agda}) Conversely, if the ordered pair of two members belongs to `orderL`{.Agda}, then the order of the stage compares them. This is `relL-rep`{.Agda}.
<!--zh-->
**引理** (`orderL-rep`{.Agda}) 反过来，若两个成员的有序对属于 `orderL`{.Agda}，则[层]{.term-ref #stage}的序比较了它们。这是 `relL-rep`{.Agda}。
<!--ja-->
**補題** (`orderL-rep`{.Agda}) 逆に、二つの成員の順序対が `orderL`{.Agda} に属するなら、段階の順序がそれらを比較する。これは `relL-rep`{.Agda} である。
<!--/-->

```agda
  orderL-rep : (x y : Mem (Lset boundOrd)) → pr (x .fst) (y .fst) ∈ᵗ orderL .fst → relOf boundOrder x y
  orderL-rep = relL-rep boundOrd boundOrd-isL boundOrd-ord
```

</div>
</details>

<!--en-->
## Recap

The order `orderAt`{.Agda} of a stage compares members by their birth stages and, for equal births, by least names. To let formulas of the constructible universe use it, we wrote the step comparison as the formula `Stp`{.Agda} with six witnesses, namely the tower, the definable power set, the table entry, the codes over the stage, the order of codes and the codes over the empty set, followed by the name comparison `StepAt`{.Agda}. The module `Reading`{.Agda} proved it adequate in both directions (`stp-out`{.Agda}, `stp-in`{.Agda}). A satisfied formula yields the comparison only under a sheaf existential, since the witnesses are merely present, whereas a comparison fills the formula with canonical witnesses. Instantiating `Ordered`{.Agda} then gave the relation set `relL`{.Agda}. For a constructible set `a`{.Agda}, the module `Bound`{.Agda} chose a bounding ordinal whose stage contains the set, its members and their members, and the set `orderL`{.Agda} represents the well-ordering of that stage inside the constructible universe. Thus the canonical well-ordering is available to formulas, as the question at the opening of the chapter asked. The next chapter uses `orderL`{.Agda} to pick one element from each member of a family.
<!--zh-->
## 小结

[层]{.term-ref #stage}的序 `orderAt`{.Agda} 先按诞生层比较成员，诞生层相同时按最小名字比较。为了让可构造宇宙的公式使用它，我们把一步比较写成公式 `Stp`{.Agda}：六个见证分别是塔、可定义幂集、表项、[层]{.term-ref #stage}上的码、码的序和空集上的码，其后是名字比较 `StepAt`{.Agda}。模块 `Reading`{.Agda} 证明了它在两个方向上都是充分的 (`stp-out`{.Agda}，`stp-in`{.Agda})。被满足的公式只在层化存在量化之下给出比较，因为见证只是「仅仅存在」；而一个比较则用典范的见证填满公式。实例化 `Ordered`{.Agda} 随后给出关系集合 `relL`{.Agda}。对于可构造集合 `a`{.Agda}，模块 `Bound`{.Agda} 选取了一个上界序数，它的[层]{.term-ref #stage}含有该集合、它的元素及元素的元素，而集合 `orderL`{.Agda} 在可构造宇宙内部表示这一[层]{.term-ref #stage}的良序。于是典范良序可供公式使用，这正是本章开头所问的。下一章用 `orderL`{.Agda} 从一族集合的每个元素中各取出一个元素。
<!--ja-->
## まとめ

段階の順序 `orderAt`{.Agda} は、成員をまず誕生段階で、誕生段階が等しいときは最小の名前で比較する。構成可能宇宙の論理式がそれを使えるように、一歩の比較を論理式 `Stp`{.Agda} として書いた。六つの証人は塔、定義可能冪集合、表の項、段階の上の符号、符号の順序、空集合の上の符号であり、その後に名前の比較 `StepAt`{.Agda} が続く。モジュール `Reading`{.Agda} は、それが二つの方向で妥当であることを証明した (`stp-out`{.Agda}、`stp-in`{.Agda})。満たされた論理式が比較を与えるのは層化存在量化の下でだけである。証人が単に存在するだけだからである。一方、比較は論理式を典型的な証人で満たす。続いて `Ordered`{.Agda} を具体化して関係集合 `relL`{.Agda} が得られた。構成可能集合 `a`{.Agda} に対して、モジュール `Bound`{.Agda} は、その集合、その要素、その要素の要素を段階に含む上界順序数を選び、集合 `orderL`{.Agda} が構成可能宇宙の内部でこの段階の整列順序を表す。こうして正準整列順序が論理式に使えるようになった。これが本章の冒頭の問いであった。次の章は `orderL`{.Agda} を使い、集合の族の各要素から一つの要素を選ぶ。
<!--/-->
