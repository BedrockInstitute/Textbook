```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Adequacy of the stage-order description
<!--zh-->
# 层序描述的充分性
<!--ja-->
# 段階順序の記述の妥当性
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
The preceding chapter represents the stage orders by sets of the constructible universe, provided that a formula describes one step of the recursion correctly. This chapter turns the stage orders into formulas of the language of sets. Two members of a stage are compared first by their birth stages, the ordinals at which they are born, and, when these agree, by the order of the new sets of that stage. We describe the birth stage of a set by a formula (`BirthAt`{.Agda}) and the set of all codes over a carrier by another (`CodesAt`{.Agda}). We assemble the comparison rule of the stage order from the birth description and a description of the comparison inside one birth stage, and we prove that each description is adequate for its meaning in the host language. The comparison inside a single birth stage is left as a parameter of the module `Ordered`{.Agda}. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
上一章在一条公式正确描述递归一步的前提下，用可构造宇宙的集合表示[层]{.term-ref #stage}序。本章把[层]{.term-ref #stage}序翻译成集合论语言的公式。[层]{.term-ref #stage}的两个元素的比较，先看它们的诞生层，即它们诞生时所在的序数；诞生层相同时，再看该[层]{.term-ref #stage}新出现的集合之间的序。我们用一条公式描述集合的诞生层 (`BirthAt`{.Agda})，用另一条公式描述随载体变化的全体码之集 (`CodesAt`{.Agda})；由诞生层的描述和固定诞生层内部比较的描述，组装出[层]{.term-ref #stage}序的比较规则；并证明每条描述对于其在宿主语言中的含义都是充分的。固定诞生层内部的比较留作模块 `Ordered`{.Agda} 的参数。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
前章は、再帰の一ステップを論理式が正しく記述するという前提のもとで、段階順序を構成可能宇宙の集合で表した。本章は段階順序を集合論の言語の論理式に翻訳する。段階の二つの要素は、まず誕生段階、すなわちそれらが誕生する順序数で比較され、これが一致するときは、その段階で新しく現れる集合の間の順序で比較される。集合の誕生段階を論理式で記述し (`BirthAt`{.Agda})、台の上のすべての符号の集合をもう一つの論理式で記述する (`CodesAt`{.Agda})。誕生段階の記述と、固定された誕生段階の内部での比較の記述から段階順序の比較の規則を組み立て、各記述がホスト言語での意味に対して妥当であることを証明する。固定された誕生段階の内部での比較は、モジュール `Ordered`{.Agda} の引数として残される。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Choice.StageOrderAdequacy {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; hProp♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫ )
open import V.Constructions {ℓ} Ω♯r using ( sucV; #_; ∈sucV→ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; isL-trans; Lset; IsOrd; isPropIsOrd; Lset-mono; Lset→isL; 𝒟ₒ; _⊨_; ⟦_⟧ )
open import L.Ordinal {ℓ} Ω♯r using ( suc-ord; mem-ord )
open import L.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( suc∈or≡ )
open import L.Axioms.Basic {ℓ} Ω♯r using ( Lset-suc; LsetS; 𝒟ₒS; extensionalL )
open import L.Stage {ℓ} Ω♯r using ( stage; stage-ord; stage-mem; stage-earliest )
open import L.Choice.FirstIntersectionStage {ℓ} Ω♯r using ( ord-suc-inj )
open import L.Choice.StageOrders {ℓ} Ω♯r
  using ( birth; birth-ord; birth-suc; birth-mem; birth-stage; birth-proof
        ; Mem; New; relOf; carry; Under; stepAt; OrderData
        ; orderData; orderData-step; famStep-rel; orderAt; module Family )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prAtL-adequate )
open import L.Coding.Expressions {ℓ} Ω♯r using ( extAt; extAt-in; extAt-out; extAt-in-both; sh2; sh3; sh4 )
open import L.Coding.HierarchySequence {ℓ} ds Ω♯r using ( LsetGraphAt )
open import L.Coding.DefinablePowerSet {ℓ} ds Ω♯r using ( DefAt; DefAt-stage )
open import L.Coding.CodeSet {ℓ} ds Ω♯r
  using ( arityNumAtL; arityNumAtL-in; arityNumAtL-out; hasWitnessAt
        ; witnessAt-in; witnessAt-out; keyS; codeS
        ; AllCodes; AllCodes-in; AllCodes-out; IsKeyOverAny )
open import L.Hierarchy {ℓ} ds Ω♯r using ( Lset-only; Lset-defines )
open import L.Choice.OrderTable {ℓ} ds Ω♯r
  using ( Ordering; strict; Related; IsRel; Values; Entries
        ; related-in; related-elim; module Described )
```

<!--en-->
## Satisfaction in the constructible universe

Formulas of the language of sets are judged at environments of constructible sets. An element of the carrier `S`{.Agda} of the constructible structure `𝒮ʟ`{.Agda} is a set of the hierarchy together with a proof that it is constructible; `x ∈ˢ y`{.Agda} is the membership truth value between two such elements, and `x ∈ᵗ y`{.Agda} is the type of proofs of membership between plain sets.
<!--zh-->
## 可构造宇宙中的满足关系

集合论语言的公式在可构造集合的环境处判定。可构造结构 `𝒮ʟ`{.Agda} 的载体 `S`{.Agda} 的元素是[层级]{.term-ref #hierarchy}中的集合连同「其可构造」的证明；`x ∈ˢ y`{.Agda} 是两个这样的元素之间的成员关系真值，而 `x ∈ᵗ y`{.Agda} 是普通集合之间成员关系证明的类型。
<!--ja-->
## 構成可能宇宙での充足関係

集合論の言語の論理式は、構成可能集合の環境で判定される。構成可能な構造 `𝒮ʟ`{.Agda} の台 `S`{.Agda} の要素は、階層の集合に構成可能であることの証明を添えたものである。`x ∈ˢ y`{.Agda} はそのような二つの要素の間の所属の真理値であり、`x ∈ᵗ y`{.Agda} はふつうの集合の間の所属の証明の型である。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Satisfaction `γ ⊨ φ`{.Agda} of a formula `φ`{.Agda} at an environment `γ`{.Agda} of elements of `S`{.Agda} is the relation that `L.Constructible`{.Agda} obtains once from the structure `𝒮ᵥ`{.Agda} of the hierarchy and the transitive class `isL`{.Agda} and shares with every later chapter, and `⟨ γ ⊨ φ ⟩♯`{.Agda} is the type of proofs that `φ`{.Agda} holds at `γ`{.Agda}. Terms are evaluated by `⟦ t ⟧`{.Agda}, which `L.Constructible`{.Agda} provides with it. An adequacy theorem for a formula equates such a satisfaction with a statement of the host language.
<!--zh-->
公式 `φ`{.Agda} 在 `S`{.Agda} 的元素所成的环境 `γ`{.Agda} 处的满足关系 `γ ⊨ φ`{.Agda}，由 `L.Constructible`{.Agda} 从[层级]{.term-ref #hierarchy}的结构 `𝒮ᵥ`{.Agda} 与传递类 `isL`{.Agda} 一次性得到，并为后续各章共用；`⟨ γ ⊨ φ ⟩♯`{.Agda} 是「`φ`{.Agda} 在 `γ`{.Agda} 处成立」的证明所构成的类型。项由同样来自 `L.Constructible`{.Agda} 的 `⟦ t ⟧`{.Agda} 求值。公式的充分性定理，是把这样的满足关系等同于宿主语言中的一个陈述。
<!--ja-->
論理式 `φ`{.Agda} の `S`{.Agda} の要素からなる環境 `γ`{.Agda} での充足関係 `γ ⊨ φ`{.Agda} は、`L.Constructible`{.Agda} が階層の構造 `𝒮ᵥ`{.Agda} と推移的クラス `isL`{.Agda} から一度だけ作り、後の章と共有するものである。`⟨ γ ⊨ φ ⟩♯`{.Agda} は、`φ`{.Agda} が `γ`{.Agda} で成り立つことの証明の型である。項は、同じく `L.Constructible`{.Agda} が与える `⟦ t ⟧`{.Agda} で評価される。論理式の妥当性定理とは、そのような充足を、ホスト言語の主張に等しいと示すことである。
<!--/-->

<!--en-->
## Terms under binders, and stages as elements

The formulas below bind several variables around a given environment, so a term that was written for the outer environment has to be moved under those binders. The function `tm4`{.Agda} does this for four binders: a constant stays, and a variable is shifted by `sh4`{.Agda}.
<!--zh-->
## 约束子之下的项，以及作为元素的[层]{.term-ref #stage}

下面的公式在给定的环境外面约束了若干变元，所以原本针对外层环境写出的项，必须移到这些约束子之下。函数 `tm4`{.Agda} 对四个约束子做这件事：常元保持不变，变元由 `sh4`{.Agda} 位移。
<!--ja-->
## 束縛子の下の項と、要素としての段階

以下の論理式は与えられた環境の外側にいくつかの変数を束縛するので、外側の環境のために書かれた項は、それらの束縛子の下へ移さなければならない。関数 `tm4`{.Agda} は四つの束縛子についてこれを行う。定数はそのままで、変数は `sh4`{.Agda} でずらされる。
<!--/-->

```agda
private

  tm4 : ∀ {n} → Term S n → Term S (suc (suc (suc (suc n))))
  tm4 (con k) = con k
  tm4 (var i) = var (sh4 i)
```

<!--en-->
**Lemma** (`tm4-val`{.Agda}) The shift does not change the value of a term: evaluating `tm4 t`{.Agda} at an environment extended by four elements is the same as evaluating `t`{.Agda} at the original environment. Both clauses are `refl`{.Agda}, because a constant is unchanged and a shifted variable reads the same entry.
<!--zh-->
**引理** (`tm4-val`{.Agda}) 位移不改变项的值：在扩张了四个元素的环境处对 `tm4 t`{.Agda} 求值，与在原环境处对 `t`{.Agda} 求值相同。两个子句都是 `refl`{.Agda}，因为常元不变，而位移后的变元读取的是同一项。
<!--ja-->
**補題** (`tm4-val`{.Agda}) ずらしは項の値を変えない。四つの要素で拡張された環境で `tm4 t`{.Agda} を評価することは、元の環境で `t`{.Agda} を評価することと同じである。どちらの節も `refl`{.Agda} である。定数は変わらず、ずらされた変数は同じ項目を読むからである。
<!--/-->

```agda
  tm4-val : ∀ {n} (t : Term S n) (a b c d : S) (γ : Vec S n)
          → ⟦ tm4 t ⟧ (d ∷ c ∷ b ∷ a ∷ γ) ≡ ⟦ t ⟧ γ
  tm4-val (con k) a b c d γ = refl
  tm4-val (var i) a b c d γ = refl
```

<!--en-->
A formula can only mention elements of `S`{.Agda}, so two sets are needed in that form: the stage `Lset β`{.Agda} of an ordinal `β`{.Agda} and its definable power set `𝒟ₒ (Lset β)`{.Agda}, which is the next stage. They are packaged with their constructibility proofs by `LsetS`{.Agda} and `𝒟ₒS`{.Agda}. The two packagings are opaque, so later conversions cannot unfold them, and their underlying sets are read back by lemmas that hold by `refl`{.Agda} inside the block.

**Construction** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} The stage `Lset β`{.Agda} of an ordinal `β`{.Agda}, as an element of `S`{.Agda}.
- `towerS-fst`{.Agda} Its underlying set is `Lset β`{.Agda}.
<!--zh-->
公式只能提到 `S`{.Agda} 的元素，所以有两个集合需要以这种形式给出：序数 `β`{.Agda} 的[层]{.term-ref #stage} `Lset β`{.Agda}，以及它的可定义幂集 `𝒟ₒ (Lset β)`{.Agda}，后者就是下一[层]{.term-ref #stage}。它们由 `LsetS`{.Agda} 与 `𝒟ₒS`{.Agda} 连同可构造性证明一起打包。这两个打包是不透明的，所以后面的转换无法展开它们；它们的[底层]{.gloss}集合由在块内成立于 `refl`{.Agda} 的引理读回。

**构造** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} 序数 `β`{.Agda} 的[层]{.term-ref #stage} `Lset β`{.Agda}，作为 `S`{.Agda} 的元素。
- `towerS-fst`{.Agda} 它的[底层]{.gloss}集合是 `Lset β`{.Agda}。
<!--ja-->
論理式が言及できるのは `S`{.Agda} の要素だけなので、二つの集合をその形で用意する必要がある。順序数 `β`{.Agda} の段階 `Lset β`{.Agda} と、その定義可能な冪集合 `𝒟ₒ (Lset β)`{.Agda} であり、この冪集合が次の段階である。これらは `LsetS`{.Agda} と `𝒟ₒS`{.Agda} によって、構成可能であることの証明とともにまとめられる。この二つのまとめは opaque であり、後の変換がそれらを展開することはない。基礎の集合はブロックの内部で `refl`{.Agda} により成り立つ補題で読み戻される。

**構成** (`towerS`{.Agda} `towerS-fst`{.Agda})

- `towerS`{.Agda} 順序数 `β`{.Agda} の段階 `Lset β`{.Agda} を `S`{.Agda} の要素としたもの。
- `towerS-fst`{.Agda} その基礎の集合は `Lset β`{.Agda} である。
<!--/-->

```agda
opaque
  towerS : (β : V♯) → IsOrd β → S
  towerS β ob = LsetS β ob

  towerS-fst : (β : V♯) (ob : IsOrd β) → (towerS β ob) .fst ≡ Lset β
  towerS-fst β ob = refl
```

<!--en-->
**Construction** (`powS`{.Agda} `powS-fst`{.Agda})

- `powS`{.Agda} The definable power set `𝒟ₒ (Lset β)`{.Agda}, as an element of `S`{.Agda}.
- `powS-fst`{.Agda} Its underlying set is `𝒟ₒ (Lset β)`{.Agda}.
<!--zh-->
**构造** (`powS`{.Agda} `powS-fst`{.Agda})

- `powS`{.Agda} 可定义幂集 `𝒟ₒ (Lset β)`{.Agda}，作为 `S`{.Agda} 的元素。
- `powS-fst`{.Agda} 它的[底层]{.gloss}集合是 `𝒟ₒ (Lset β)`{.Agda}。
<!--ja-->
**構成** (`powS`{.Agda} `powS-fst`{.Agda})

- `powS`{.Agda} 定義可能な冪集合 `𝒟ₒ (Lset β)`{.Agda} を `S`{.Agda} の要素としたもの。
- `powS-fst`{.Agda} その基礎の集合は `𝒟ₒ (Lset β)`{.Agda} である。
<!--/-->

```agda
  powS : (β : V♯) → IsOrd β → S
  powS β ob = 𝒟ₒS β ob

  powS-fst : (β : V♯) (ob : IsOrd β) → (powS β ob) .fst ≡ 𝒟ₒ (Lset β)
  powS-fst β ob = refl
```

<!--en-->
## The birth stage as a formula

A set `x`{.Agda} of the constructible universe is born at an ordinal `β`{.Agda} when it belongs to the stage `Lset (sucV β)`{.Agda} but not to `Lset β`{.Agda}. This ordinal is the birth stage `birth x p`{.Agda}, and the stage order compares sets first by it. To speak of it in the language of sets, we need a formula that says of an ordinal and a set that the ordinal is the birth stage of the set. The formula describes the two stages that bracket the set: there is a set `c`{.Agda} that is the stage at the ordinal, the set does not belong to `c`{.Agda}, and there is a set `d`{.Agda}, the definable power set of `c`{.Agda}, to which the set belongs. The stage `Lset (sucV β)`{.Agda} is the definable power set of `Lset β`{.Agda} (`Lset-suc`{.Agda}), so `d`{.Agda} is the next stage.

**Definition** (`BirthAt`{.Agda}) The formula `BirthAt b x`{.Agda} says that the ordinal at position `b`{.Agda} is the birth stage of the set at position `x`{.Agda}.
<!--zh-->
## 作为公式的诞生层

可构造宇宙的集合 `x`{.Agda} 在序数 `β`{.Agda} 处诞生，是指它属于[层]{.term-ref #stage} `Lset (sucV β)`{.Agda} 而不属于 `Lset β`{.Agda}。这个序数就是诞生层 `birth x p`{.Agda}，[层]{.term-ref #stage}序先按它来比较集合。要在集合论语言中谈论它，需要一条公式，对一个序数和一个集合说：这个序数是该集合的诞生层。公式描述把这个集合夹在中间的两[层]{.term-ref #stage}：存在集合 `c`{.Agda}，它是该序数处的[层]{.term-ref #stage}；这个集合不属于 `c`{.Agda}；并且存在集合 `d`{.Agda}，它是 `c`{.Agda} 的可定义幂集，这个集合属于 `d`{.Agda}。[层]{.term-ref #stage} `Lset (sucV β)`{.Agda} 是 `Lset β`{.Agda} 的可定义幂集 (`Lset-suc`{.Agda})，所以 `d`{.Agda} 就是下一[层]{.term-ref #stage}。

**定义** (`BirthAt`{.Agda}) 公式 `BirthAt b x`{.Agda} 说：位置 `b`{.Agda} 处的序数是位置 `x`{.Agda} 处集合的诞生层。
<!--ja-->
## 論理式としての誕生段階

構成可能宇宙の集合 `x`{.Agda} が順序数 `β`{.Agda} で誕生するとは、`x`{.Agda} が段階 `Lset (sucV β)`{.Agda} に属し、`Lset β`{.Agda} には属さないことをいう。この順序数が誕生段階 `birth x p`{.Agda} であり、段階順序はまずこれで集合を比較する。これを集合論の言語で語るには、順序数と集合について、その順序数がその集合の誕生段階であることを述べる論理式が要る。論理式は、集合を挟む二つの段階を記述する。その順序数での段階である集合 `c`{.Agda} が存在し、この集合は `c`{.Agda} に属さず、さらに `c`{.Agda} の定義可能な冪集合である集合 `d`{.Agda} が存在して、この集合は `d`{.Agda} に属する。段階 `Lset (sucV β)`{.Agda} は `Lset β`{.Agda} の定義可能な冪集合なので (`Lset-suc`{.Agda})、`d`{.Agda} は次の段階である。

**定義** (`BirthAt`{.Agda}) 論理式 `BirthAt b x`{.Agda} は、位置 `b`{.Agda} の順序数が位置 `x`{.Agda} の集合の誕生段階であることを述べる。
<!--/-->

```agda
BirthAt : ∀ {n} → Fin n → Fin n → Formula S n
```

<!--en-->
The outer existential quantifier binds the stage `c`{.Agda}, which `LsetGraphAt`{.Agda} describes at the ordinal. The inner one binds its definable power set, which `DefAt`{.Agda} describes. Under the binders the positions `b`{.Agda} and `x`{.Agda} are shifted past the new variables: by `suc`{.Agda} under one binder and by `sh2`{.Agda} under two.
<!--zh-->
外层的存在量词约束[层]{.term-ref #stage} `c`{.Agda}，`LsetGraphAt`{.Agda} 描述它是该序数处的[层]{.term-ref #stage}；内层的存在量词约束它的可定义幂集，由 `DefAt`{.Agda} 描述。在约束子之下，位置 `b`{.Agda} 与 `x`{.Agda} 要移过新的变元：一个约束子之下用 `suc`{.Agda}，两个约束子之下用 `sh2`{.Agda}。
<!--ja-->
外側の存在量化子は段階 `c`{.Agda} を束縛し、`LsetGraphAt`{.Agda} がそれをその順序数での段階として記述する。内側のものはその定義可能な冪集合を束縛し、`DefAt`{.Agda} がそれを記述する。束縛子の下では位置 `b`{.Agda} と `x`{.Agda} は新しい変数の分だけずらされる。束縛子一つの下では `suc`{.Agda}、二つの下では `sh2`{.Agda} である。
<!--/-->

```agda
BirthAt b x =
  ∃̇ ( LsetGraphAt zero (suc b)
    ∧̇ ( ¬̇ (var (suc x) ∈̇ var zero)
      ∧̇ ∃̇ ( DefAt zero (suc zero) ∧̇ (var (sh2 x) ∈̇ var zero) ) ) )
```

<!--en-->
Both halves of the adequacy of `BirthAt`{.Agda} are stated for an environment `γ`{.Agda} and positions `b`{.Agda}, `x`{.Agda}. Write `β`{.Agda} for the set at `b`{.Agda} and `z`{.Agda} for the element at `x`{.Agda}. If `β`{.Agda} is an ordinal, then `γ`{.Agda} satisfies `BirthAt b x`{.Agda} exactly when `β`{.Agda} equals the birth stage of `z`{.Agda}. The proof rests on a fact about the stages alone, `decideBirth`{.Agda}, which is shown first.
<!--zh-->
`BirthAt`{.Agda} 的充分性的两半，都是对环境 `γ`{.Agda} 与位置 `b`{.Agda}、`x`{.Agda} 陈述的。记 `b`{.Agda} 处的集合为 `β`{.Agda}，`x`{.Agda} 处的元素为 `z`{.Agda}。若 `β`{.Agda} 是序数，则 `γ`{.Agda} 满足 `BirthAt b x`{.Agda}，当且仅当 `β`{.Agda} 等于 `z`{.Agda} 的诞生层。证明依赖一个只关于各[层]{.term-ref #stage}的事实 `decideBirth`{.Agda}，它先行给出。
<!--ja-->
`BirthAt`{.Agda} の妥当性の二つの半分は、環境 `γ`{.Agda} と位置 `b`{.Agda}、`x`{.Agda} について述べられる。`b`{.Agda} の集合を `β`{.Agda}、`x`{.Agda} の要素を `z`{.Agda} と書く。`β`{.Agda} が順序数なら、`γ`{.Agda} が `BirthAt b x`{.Agda} を満たすのは、`β`{.Agda} が `z`{.Agda} の誕生段階に等しいときに限る。証明は段階だけについての事実 `decideBirth`{.Agda} に基づき、これを先に示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (b x : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Fix the notation: `β`{.Agda} is the ordinal and `z`{.Agda} is the element whose birth stage is in question.
<!--zh-->
先固定记号：`β`{.Agda} 是序数，`z`{.Agda} 是其诞生层成为问题的元素。
<!--ja-->
記法を固定する。`β`{.Agda} は順序数であり、`z`{.Agda} は誕生段階が問題になっている要素である。
<!--/-->

```agda
  private
    β : V♯
    β = (lookup b γ) .fst

    z : S
    z = lookup x γ
```

<!--en-->
Two types spell out what a witness for `BirthAt`{.Agda} consists of, for use in the proofs. For a candidate `c`{.Agda} of the stage, `Inner c`{.Agda} is the data of the inner quantifier: an element `d`{.Agda} that satisfies `DefAt`{.Agda} and contains `z`{.Agda}.
<!--zh-->
两个类型写明 `BirthAt`{.Agda} 的见证由什么组成，供证明使用。对[层]{.term-ref #stage}的候选 `c`{.Agda}，`Inner c`{.Agda} 是内层量词的数据：一个满足 `DefAt`{.Agda} 且包含 `z`{.Agda} 的元素 `d`{.Agda}。
<!--ja-->
二つの型は、`BirthAt`{.Agda} の証人が何からなるかを、証明で使うために書き下す。段階の候補 `c`{.Agda} に対し、`Inner c`{.Agda} は内側の量化子のデータであり、`DefAt`{.Agda} を満たし `z`{.Agda} を含む要素 `d`{.Agda} である。
<!--/-->

```agda
    Inner : S → Type (ℓ-suc ℓ)
    Inner c = Σ[ d ∶ S ]
      ( ⟨ (d ∷ c ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯ × z .fst ∈ᵗ d .fst )
```

<!--en-->
`Outer c`{.Agda} is the data of the outer quantifier: `c`{.Agda} satisfies the graph formula `LsetGraphAt`{.Agda}, the element `z`{.Agda} does not belong to `c`{.Agda} (a negation, lifted to the larger universe), and an inner witness merely exists, in the sense of the sheaf existential.
<!--zh-->
`Outer c`{.Agda} 是外层量词的数据：`c`{.Agda} 满足图公式 `LsetGraphAt`{.Agda}，元素 `z`{.Agda} 不属于 `c`{.Agda} (这是一个否定，提升到较大的宇宙)，并且内层见证仅仅存在，取层化存在量化的意义。
<!--ja-->
`Outer c`{.Agda} は外側の量化子のデータである。`c`{.Agda} はグラフの論理式 `LsetGraphAt`{.Agda} を満たし、要素 `z`{.Agda} は `c`{.Agda} に属さず (これは否定であり、より大きな宇宙へ持ち上げられている)、内側の証人は層化存在量化の意味で単に存在する。
<!--/-->

```agda
    Outer : S → Type (ℓ-suc ℓ)
    Outer c = ⟨ (c ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
            × ( (z .fst ∈ᵗ c .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × ∥ Inner c ∥♯[ ℓ ] )
```

<!--en-->
**Lemma** (`decideBirth`{.Agda}) Suppose that `β`{.Agda} is an ordinal, that `z`{.Agda} belongs to the definable power set of the stage `Lset β`{.Agda}, and that `z`{.Agda} does not belong to `Lset β`{.Agda}. Then `β`{.Agda} is the birth stage of `z`{.Agda}.
<!--zh-->
**引理** (`decideBirth`{.Agda}) 设 `β`{.Agda} 是序数，`z`{.Agda} 属于[层]{.term-ref #stage} `Lset β`{.Agda} 的可定义幂集，且 `z`{.Agda} 不属于 `Lset β`{.Agda}。则 `β`{.Agda} 是 `z`{.Agda} 的诞生层。
<!--ja-->
**補題** (`decideBirth`{.Agda}) `β`{.Agda} を順序数とし、`z`{.Agda} が段階 `Lset β`{.Agda} の定義可能な冪集合に属し、`Lset β`{.Agda} には属さないとする。このとき `β`{.Agda} は `z`{.Agda} の誕生段階である。
<!--/-->

```agda
    decideBirth : IsOrd β → z .fst ∈ᵗ 𝒟ₒ (Lset β)
                → (z .fst ∈ᵗ Lset β → ⊥₀)
                → β ≡ birth (z .fst) (z .snd)
```

<!--en-->
**Proof** The goal is a path between two ordinals, which is a null proposition, so `rec♯`{.Agda} may eliminate a sheaf existential into it, with `nullPath`{.Agda} as the proof of nullness. The case function is `go`{.Agda}.
<!--zh-->
**证明** 目标是两个序数之间的路径，这是零化命题，所以 `rec♯`{.Agda} 可以把层化存在量化消去到其中，零化性的证明由 `nullPath`{.Agda} 给出。分情形的函数是 `go`{.Agda}。
<!--ja-->
**証明** 目標は二つの順序数の間の経路であり、これは零化命題なので、`rec♯`{.Agda} は層化存在量化をその中へ除去できる。零化性の証明は `nullPath`{.Agda} が与える。場合分けの関数は `go`{.Agda} である。
<!--/-->

```agda
    decideBirth ob hin hout = rec♯ (Path♯ β (birth (z .fst) (z .snd)))
      (nullPath β (birth (z .fst) (z .snd))) go
```

<!--en-->
The sheaf existential that we eliminate is the trichotomy of ordinals (`ord-tri`{.Agda}), applied to the successor `sucV β`{.Agda} and to the least stage `stage (z .fst) (z .snd)`{.Agda} that contains `z`{.Agda}. The latter is an ordinal by `stage-ord`{.Agda}.
<!--zh-->
被消去的层化存在量化，是序数的三分律 (`ord-tri`{.Agda})，它作用于后继 `sucV β`{.Agda} 与包含 `z`{.Agda} 的最早[层]{.term-ref #stage} `stage (z .fst) (z .snd)`{.Agda}。后者由 `stage-ord`{.Agda} 是序数。
<!--ja-->
除去する層化存在量化は、順序数の三分律 (`ord-tri`{.Agda}) である。これは後者 `sucV β`{.Agda} と、`z`{.Agda} を含む最初の段階 `stage (z .fst) (z .snd)`{.Agda} に適用される。`stage (z .fst) (z .snd)`{.Agda} は `stage-ord`{.Agda} により順序数である。
<!--/-->

```agda
      (ord-tri (sucV β) (suc-ord ob)
               (stage (z .fst) (z .snd))
               (stage-ord (z .fst) (z .snd)))
      where
```

<!--en-->
The element `z`{.Agda} belongs to the definable power set of `Lset β`{.Agda}, which is the stage `Lset (sucV β)`{.Agda}; so `mem`{.Agda} records that `z`{.Agda} already belongs to `Lset (sucV β)`{.Agda}.
<!--zh-->
元素 `z`{.Agda} 属于 `Lset β`{.Agda} 的可定义幂集，这就是[层]{.term-ref #stage} `Lset (sucV β)`{.Agda}；所以 `mem`{.Agda} 记录了 `z`{.Agda} 已经属于 `Lset (sucV β)`{.Agda}。
<!--ja-->
要素 `z`{.Agda} は `Lset β`{.Agda} の定義可能な冪集合、すなわち段階 `Lset (sucV β)`{.Agda} に属する。そこで `mem`{.Agda} は、`z`{.Agda} がすでに `Lset (sucV β)`{.Agda} に属することを記録する。
<!--/-->

```agda
      mem : z .fst ∈ᵗ Lset (sucV β)
      mem = subst (λ u → z .fst ∈ᵗ u) (sym (Lset-suc β)) hin
```

<!--en-->
The last case of the trichotomy needs the lemma `early`{.Agda}: the least stage of `z`{.Agda} cannot lie below `sucV β`{.Agda}. A member of `sucV β`{.Agda} is a member of `β`{.Agda} or equal to `β`{.Agda}, which `∈sucV→`{.Agda} gives as a sheaf existential of a sum. Since the target is the empty type, a null proposition, we eliminate this existential and then the sum, with the two cases `below`{.Agda} and `same`{.Agda}.
<!--zh-->
三分律的最后一种情形需要引理 `early`{.Agda}：`z`{.Agda} 的最早[层]{.term-ref #stage}不可能低于 `sucV β`{.Agda}。`sucV β`{.Agda} 的元素或者是 `β`{.Agda} 的元素，或者等于 `β`{.Agda}，`∈sucV→`{.Agda} 把它作为一个和的层化存在量化给出。目标是空类型，即零化命题，所以我们先消去这个存在量化，再消去和，得到 `below`{.Agda} 与 `same`{.Agda} 两种情形。
<!--ja-->
三分律の最後の場合には補題 `early`{.Agda} が要る。`z`{.Agda} の最初の段階が `sucV β`{.Agda} より下にあることはない。`sucV β`{.Agda} の要素は `β`{.Agda} の要素か `β`{.Agda} に等しく、`∈sucV→`{.Agda} がこれを和の層化存在量化として与える。目標は空型、すなわち零化命題なので、この存在量化を除去し、続いて和を除去して、`below`{.Agda} と `same`{.Agda} の二つの場合を得る。
<!--/-->

```agda
      early : stage (z .fst) (z .snd) ∈ᵗ sucV β → ⊥₀
      early h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (⊎-rec below same t)) (∈sucV→ h) .lower
        where
```

<!--en-->
If the least stage of `z`{.Agda} is a member of `β`{.Agda}, then `z`{.Agda} belongs to that stage (`stage-mem`{.Agda}) and, by monotonicity of the stages (`Lset-mono`{.Agda}), to `Lset β`{.Agda}. This contradicts the hypothesis `hout`{.Agda}.
<!--zh-->
若 `z`{.Agda} 的最早[层]{.term-ref #stage}是 `β`{.Agda} 的元素，则 `z`{.Agda} 属于那一[层]{.term-ref #stage} (`stage-mem`{.Agda})，再由[层]{.term-ref #stage}的单调性 (`Lset-mono`{.Agda}) 属于 `Lset β`{.Agda}，这与假设 `hout`{.Agda} 矛盾。
<!--ja-->
`z`{.Agda} の最初の段階が `β`{.Agda} の要素なら、`z`{.Agda} はその段階に属し (`stage-mem`{.Agda})、段階の単調性 (`Lset-mono`{.Agda}) により `Lset β`{.Agda} に属する。これは仮定 `hout`{.Agda} に反する。
<!--/-->

```agda
        below : stage (z .fst) (z .snd) ∈ᵗ β → ⊥₀
        below k = hout
          (Lset-mono {α = β} {β = stage (z .fst) (z .snd)} k
            {x = z .fst} (stage-mem (z .fst) (z .snd)))
```

<!--en-->
If the least stage of `z`{.Agda} equals `β`{.Agda}, then `z`{.Agda} belongs to `Lset β`{.Agda} directly, which again contradicts `hout`{.Agda}.
<!--zh-->
若 `z`{.Agda} 的最早[层]{.term-ref #stage}等于 `β`{.Agda}，则 `z`{.Agda} 直接属于 `Lset β`{.Agda}，这同样与 `hout`{.Agda} 矛盾。
<!--ja-->
`z`{.Agda} の最初の段階が `β`{.Agda} に等しいなら、`z`{.Agda} は直接 `Lset β`{.Agda} に属し、これもまた `hout`{.Agda} に反する。
<!--/-->

```agda
        same : stage (z .fst) (z .snd) ≡ β → ⊥₀
        same e = hout (subst (λ u → z .fst ∈ᵗ Lset u) e
          (stage-mem (z .fst) (z .snd)))
```

<!--en-->
The function `go`{.Agda} receives the three alternatives of the trichotomy: `sucV β`{.Agda} is a member of the least stage of `z`{.Agda}, equal to it, or a member of it the other way round, namely the least stage is a member of `sucV β`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 接收三分律的三种可能：`sucV β`{.Agda} 是 `z`{.Agda} 的最早[层]{.term-ref #stage}的元素，或者等于它，或者反过来，最早[层]{.term-ref #stage}是 `sucV β`{.Agda} 的元素。
<!--ja-->
関数 `go`{.Agda} は三分律の三つの場合を受け取る。`sucV β`{.Agda} が `z`{.Agda} の最初の段階の要素である場合、それに等しい場合、逆にその最初の段階が `sucV β`{.Agda} の要素である場合である。
<!--/-->

```agda
      go : (sucV β ∈ᵗ stage (z .fst) (z .snd))
         ⊎ ((sucV β ≡ stage (z .fst) (z .snd)) ⊎ (stage (z .fst) (z .snd) ∈ᵗ sucV β))
         → β ≡ birth (z .fst) (z .snd)
```

<!--en-->
In the first case `z`{.Agda} already belongs to the earlier stage `Lset (sucV β)`{.Agda}, by `mem`{.Agda}. This contradicts that the least stage of `z`{.Agda} is earliest (`stage-earliest`{.Agda}), so the case is impossible.
<!--zh-->
在第一种情形，由 `mem`{.Agda}，`z`{.Agda} 已经属于更早的[层]{.term-ref #stage} `Lset (sucV β)`{.Agda}。这与 `z`{.Agda} 的最早[层]{.term-ref #stage}最早 (`stage-earliest`{.Agda}) 矛盾，所以这种情形不可能。
<!--ja-->
最初の場合、`mem`{.Agda} により `z`{.Agda} はすでにより前の段階 `Lset (sucV β)`{.Agda} に属する。これは `z`{.Agda} の最初の段階が最初であること (`stage-earliest`{.Agda}) に反するので、この場合は起こらない。
<!--/-->

```agda
      go (inl h) = ⊥₀-rec
        (stage-earliest (z .fst) (z .snd) (sucV β) (suc-ord ob) mem h)
```

<!--en-->
In the second case `sucV β`{.Agda} equals the least stage, which is also the successor of the birth stage of `z`{.Agda} (`birth-suc`{.Agda}). The successor is injective on ordinals (`ord-suc-inj`{.Agda}), so `β`{.Agda} is the birth stage, as claimed.
<!--zh-->
在第二种情形，`sucV β`{.Agda} 等于最早[层]{.term-ref #stage}，而最早[层]{.term-ref #stage}也是 `z`{.Agda} 的诞生层的后继 (`birth-suc`{.Agda})。后继在序数上是单射 (`ord-suc-inj`{.Agda})，所以 `β`{.Agda} 就是诞生层，正如所要证明的。
<!--ja-->
二番目の場合、`sucV β`{.Agda} は最初の段階に等しく、それは `z`{.Agda} の誕生段階の後者でもある (`birth-suc`{.Agda})。後者は順序数上で単射なので (`ord-suc-inj`{.Agda})、`β`{.Agda} が誕生段階であり、主張が示された。
<!--/-->

```agda
      go (inr (inl e)) = ord-suc-inj β (birth (z .fst) (z .snd)) ob
        (e ∙ sym (birth-suc (z .fst) (z .snd)))
```

<!--en-->
The third case is excluded by `early`{.Agda}.
<!--zh-->
第三种情形被 `early`{.Agda} 排除。
<!--ja-->
三番目の場合は `early`{.Agda} により除かれる。
<!--/-->

```agda
      go (inr (inr h)) = ⊥₀-rec (early h)
```

<!--en-->
**Lemma** (`BirthAt-out`{.Agda}) If `γ`{.Agda} satisfies `BirthAt b x`{.Agda} and the set at `b`{.Agda} is an ordinal, then that set is the birth stage of the element at `x`{.Agda}.
<!--zh-->
**引理** (`BirthAt-out`{.Agda}) 若 `γ`{.Agda} 满足 `BirthAt b x`{.Agda}，且 `b`{.Agda} 处的集合是序数，则该集合是 `x`{.Agda} 处元素的诞生层。
<!--ja-->
**補題** (`BirthAt-out`{.Agda}) `γ`{.Agda} が `BirthAt b x`{.Agda} を満たし、`b`{.Agda} の集合が順序数であるなら、その集合は `x`{.Agda} の要素の誕生段階である。
<!--/-->

```agda
  BirthAt-out : ⟨ γ ⊨ BirthAt b x ⟩♯ → IsOrd β → β ≡ birth (z .fst) (z .snd)
```

<!--en-->
**Proof** The conclusion is a path between ordinals, hence null, so the sheaf existentials in the hypothesis can be eliminated one after the other: first the stage `c`{.Agda}, which `atCarrier`{.Agda} treats, and inside it the power set `d`{.Agda}, which `atInner`{.Agda} treats.
<!--zh-->
**证明** 结论是序数之间的路径，因而是零化命题，所以假设中的层化存在量化可以逐个消去：先是[层]{.term-ref #stage} `c`{.Agda}，由 `atCarrier`{.Agda} 处理；在它之内是幂集 `d`{.Agda}，由 `atInner`{.Agda} 处理。
<!--ja-->
**証明** 結論は順序数の間の経路であり、したがって零化命題なので、仮定の中の層化存在量化は一つずつ除去できる。まず段階 `c`{.Agda} を `atCarrier`{.Agda} が扱い、その内側の冪集合 `d`{.Agda} を `atInner`{.Agda} が扱う。
<!--/-->

```agda
  BirthAt-out h ob =
    rec♯ (Path♯ β (birth (z .fst) (z .snd))) (nullPath β (birth (z .fst) (z .snd)))
      atCarrier h
    where
```

<!--en-->
The case `atInner`{.Agda} receives a candidate `c`{.Agda} for the stage that satisfies the graph formula, the fact that `z`{.Agda} does not belong to `c`{.Agda}, and the inner witness.
<!--zh-->
情形 `atInner`{.Agda} 接收[层]{.term-ref #stage}的候选 `c`{.Agda} (满足图公式)、`z`{.Agda} 不属于 `c`{.Agda} 这一事实，以及内层见证。
<!--ja-->
場合 `atInner`{.Agda} は、グラフの論理式を満たす段階の候補 `c`{.Agda}、`z`{.Agda} が `c`{.Agda} に属さないという事実、そして内側の証人を受け取る。
<!--/-->

```agda
    atInner : (c : S) → ⟨ (c ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
            → (z .fst ∈ᵗ c .fst → ⊥₀)
            → Inner c → β ≡ birth (z .fst) (z .snd)
```

<!--en-->
It reduces the claim to `decideBirth`{.Agda}. Membership of `z`{.Agda} in `d`{.Agda} is rewritten along the equation `qd`{.Agda} to membership in the definable power set of `Lset β`{.Agda}, and non-membership in `c`{.Agda} is rewritten along `qc`{.Agda} to non-membership in `Lset β`{.Agda}.
<!--zh-->
它把断言化归为 `decideBirth`{.Agda}。`z`{.Agda} 属于 `d`{.Agda}，沿等式 `qd`{.Agda} 改写为属于 `Lset β`{.Agda} 的可定义幂集；不属于 `c`{.Agda}，沿 `qc`{.Agda} 改写为不属于 `Lset β`{.Agda}。
<!--ja-->
これは主張を `decideBirth`{.Agda} に帰着させる。`z`{.Agda} の `d`{.Agda} への所属は等式 `qd`{.Agda} に沿って `Lset β`{.Agda} の定義可能な冪集合への所属に書き換えられ、`c`{.Agda} への非所属は `qc`{.Agda} に沿って `Lset β`{.Agda} への非所属に書き換えられる。
<!--/-->

```agda
    atInner c hg hn (d , (hd , hm)) = decideBirth ob
      (subst (λ u → z .fst ∈ᵗ u) qd hm)
      (λ k → hn (subst (λ u → z .fst ∈ᵗ u) (sym qc) k))
      where
```

<!--en-->
The equation `qc`{.Agda} says that `c`{.Agda} is the stage `Lset β`{.Agda}. It is the reading `Lset-only`{.Agda} of the graph formula, which needs that `β`{.Agda} is an ordinal.
<!--zh-->
等式 `qc`{.Agda} 说 `c`{.Agda} 就是[层]{.term-ref #stage} `Lset β`{.Agda}。它是图公式的读法 `Lset-only`{.Agda}，这需要 `β`{.Agda} 是序数。
<!--ja-->
等式 `qc`{.Agda} は、`c`{.Agda} が段階 `Lset β`{.Agda} であることを述べる。これはグラフの論理式の読み `Lset-only`{.Agda} であり、`β`{.Agda} が順序数であることを必要とする。
<!--/-->

```agda
      qc : c .fst ≡ Lset β
      qc = Lset-only zero (suc b) (c ∷ γ) hg ob
```

<!--en-->
The equation `qd`{.Agda} says that `d`{.Agda} is the definable power set of that stage. The adequacy of `DefAt`{.Agda} at a stage (`DefAt-stage`{.Agda}), applied with `qc`{.Agda}, turns the satisfaction of `DefAt`{.Agda} into this equation.
<!--zh-->
等式 `qd`{.Agda} 说 `d`{.Agda} 是那一[层]{.term-ref #stage}的可定义幂集。`DefAt`{.Agda} 在[层]{.term-ref #stage}处的充分性 (`DefAt-stage`{.Agda})，配合 `qc`{.Agda}，把 `DefAt`{.Agda} 的满足变成这个等式。
<!--ja-->
等式 `qd`{.Agda} は、`d`{.Agda} がその段階の定義可能な冪集合であることを述べる。`DefAt`{.Agda} の段階での妥当性 (`DefAt-stage`{.Agda}) を `qc`{.Agda} とともに適用すると、`DefAt`{.Agda} の充足がこの等式になる。
<!--/-->

```agda
      qd : d .fst ≡ 𝒟ₒ (Lset β)
      qd = subst ⟨_⟩♯ (DefAt-stage β ob zero (suc zero) (d ∷ c ∷ γ) qc) hd
```

<!--en-->
The case `atCarrier`{.Agda} receives the outer witness: a stage candidate `c`{.Agda} with the data `Outer c`{.Agda}.
<!--zh-->
情形 `atCarrier`{.Agda} 接收外层见证：[层]{.term-ref #stage}的候选 `c`{.Agda} 以及数据 `Outer c`{.Agda}。
<!--ja-->
場合 `atCarrier`{.Agda} は外側の証人、すなわち段階の候補 `c`{.Agda} とデータ `Outer c`{.Agda} を受け取る。
<!--/-->

```agda
    atCarrier : Σ[ c ∶ S ] Outer c → β ≡ birth (z .fst) (z .snd)
```

<!--en-->
After the inner sheaf existential is eliminated, `atInner`{.Agda} applies. The negation of membership is unwrapped from its lift to the larger universe by `lower`{.Agda}.
<!--zh-->
消去内层的层化存在量化之后，`atInner`{.Agda} 适用。成员关系的否定由 `lower`{.Agda} 从提升到较大宇宙的形式中取出。
<!--ja-->
内側の層化存在量化を除去したあと、`atInner`{.Agda} を適用する。所属の否定は、より大きな宇宙への持ち上げから `lower`{.Agda} で取り出される。
<!--/-->

```agda
    atCarrier s =
      rec♯ (Path♯ β (birth (z .fst) (z .snd))) (nullPath β (birth (z .fst) (z .snd)))
        (atInner (s .fst) (s .snd .fst) (λ k → lower (s .snd .snd .fst k)))
        (s .snd .snd .snd)
```

<!--en-->
**Lemma** (`BirthAt-in`{.Agda}) Conversely, if the set at `b`{.Agda} is an ordinal and equals the birth stage of the element at `x`{.Agda}, then `γ`{.Agda} satisfies `BirthAt b x`{.Agda}.
<!--zh-->
**引理** (`BirthAt-in`{.Agda}) 反过来，若 `b`{.Agda} 处的集合是序数，且等于 `x`{.Agda} 处元素的诞生层，则 `γ`{.Agda} 满足 `BirthAt b x`{.Agda}。
<!--ja-->
**補題** (`BirthAt-in`{.Agda}) 逆に、`b`{.Agda} の集合が順序数であり、`x`{.Agda} の要素の誕生段階に等しいなら、`γ`{.Agda} は `BirthAt b x`{.Agda} を満たす。
<!--/-->

```agda
  BirthAt-in : IsOrd β → β ≡ birth (z .fst) (z .snd) → ⟨ γ ⊨ BirthAt b x ⟩♯
```

<!--en-->
**Proof** We supply the witnesses: the stage `towerS β ob`{.Agda} for the outer quantifier and its definable power set `powS β ob`{.Agda} for the inner one, together with four facts `hg`{.Agda}, `hn`{.Agda}, `hd`{.Agda}, `hm`{.Agda} that the formula asks for.
<!--zh-->
**证明** 我们给出见证：外层量词取[层]{.term-ref #stage} `towerS β ob`{.Agda}，内层量词取它的可定义幂集 `powS β ob`{.Agda}，并给出公式所要求的四个事实 `hg`{.Agda}、`hn`{.Agda}、`hd`{.Agda}、`hm`{.Agda}。
<!--ja-->
**証明** 証人を与える。外側の量化子には段階 `towerS β ob`{.Agda}、内側にはその定義可能な冪集合 `powS β ob`{.Agda} をとり、論理式が求める四つの事実 `hg`{.Agda}、`hn`{.Agda}、`hd`{.Agda}、`hm`{.Agda} を添える。
<!--/-->

```agda
  BirthAt-in ob e = ∣ towerS β ob
    , (hg , (hn , ∣ powS β ob , (hd , hm) ∣♯)) ∣♯
    where
```

<!--en-->
The first fact is that the stage satisfies the graph formula at the ordinal. This is `Lset-defines`{.Agda}, the converse of `Lset-only`{.Agda}.
<!--zh-->
第一个事实是：该[层]{.term-ref #stage}在这个序数处满足图公式。这就是 `Lset-defines`{.Agda}，即 `Lset-only`{.Agda} 的逆。
<!--ja-->
第一の事実は、この段階がその順序数でグラフの論理式を満たすことである。これは `Lset-only`{.Agda} の逆である `Lset-defines`{.Agda} である。
<!--/-->

```agda
    hg : ⟨ (towerS β ob ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
    hg = Lset-defines zero (suc b) (towerS β ob ∷ γ) ob (towerS-fst β ob)
```

<!--en-->
The second fact is that `z`{.Agda} does not belong to the stage. If it did, this would contradict the minimality of the least stage of `z`{.Agda} (`stage-earliest`{.Agda}), because `β`{.Agda}, being the birth stage, is a member of that least stage (`birth-stage`{.Agda}, rewritten along `e`{.Agda}).
<!--zh-->
第二个事实是：`z`{.Agda} 不属于该[层]{.term-ref #stage}。若属于，就与 `z`{.Agda} 的最早[层]{.term-ref #stage}的最小性 (`stage-earliest`{.Agda}) 矛盾，因为 `β`{.Agda} 作为诞生层，是那个最早[层]{.term-ref #stage}的元素 (`birth-stage`{.Agda}，沿 `e`{.Agda} 改写)。
<!--ja-->
第二の事実は、`z`{.Agda} がこの段階に属さないことである。属するなら、`z`{.Agda} の最初の段階の最小性 (`stage-earliest`{.Agda}) に反する。`β`{.Agda} は誕生段階として、その最初の段階の要素だからである (`birth-stage`{.Agda}、`e`{.Agda} に沿って書き換える)。
<!--/-->

```agda
    hn : z .fst ∈ᵗ (towerS β ob) .fst → Lift {j = ℓ-suc ℓ} ⊥₀
    hn k = lift (stage-earliest (z .fst) (z .snd) β ob
      (subst (λ u → z .fst ∈ᵗ u) (towerS-fst β ob) k)
      (subst (λ u → u ∈ᵗ stage (z .fst) (z .snd)) (sym e)
        (birth-stage (z .fst) (z .snd))))
```

<!--en-->
The third fact is that the power set satisfies `DefAt`{.Agda}. The adequacy `DefAt-stage`{.Agda} turns satisfaction into an equation with the definable power set of the stage, which is `powS-fst`{.Agda}.
<!--zh-->
第三个事实是：幂集满足 `DefAt`{.Agda}。充分性 `DefAt-stage`{.Agda} 把满足变成与该[层]{.term-ref #stage}可定义幂集的等式，这就是 `powS-fst`{.Agda}。
<!--ja-->
第三の事実は、冪集合が `DefAt`{.Agda} を満たすことである。妥当性 `DefAt-stage`{.Agda} が充足をその段階の定義可能な冪集合との等式に変え、それが `powS-fst`{.Agda} である。
<!--/-->

```agda
    hd : ⟨ (powS β ob ∷ towerS β ob ∷ γ) ⊨ DefAt zero (suc zero) ⟩♯
    hd = subst ⟨_⟩♯
      (sym (DefAt-stage β ob zero (suc zero)
              (powS β ob ∷ towerS β ob ∷ γ) (towerS-fst β ob)))
      (powS-fst β ob)
```

<!--en-->
The last fact is that `z`{.Agda} belongs to the power set. The birth stage places `z`{.Agda} in `Lset (sucV β)`{.Agda} (`birth-mem`{.Agda}, rewritten along `e`{.Agda}), and `Lset (sucV β)`{.Agda} is the definable power set of `Lset β`{.Agda} (`Lset-suc`{.Agda}).
<!--zh-->
最后一个事实是：`z`{.Agda} 属于幂集。诞生层把 `z`{.Agda} 放进 `Lset (sucV β)`{.Agda} (`birth-mem`{.Agda}，沿 `e`{.Agda} 改写)，而 `Lset (sucV β)`{.Agda} 是 `Lset β`{.Agda} 的可定义幂集 (`Lset-suc`{.Agda})。
<!--ja-->
最後の事実は、`z`{.Agda} が冪集合に属することである。誕生段階が `z`{.Agda} を `Lset (sucV β)`{.Agda} に置き (`birth-mem`{.Agda}、`e`{.Agda} に沿って書き換える)、`Lset (sucV β)`{.Agda} は `Lset β`{.Agda} の定義可能な冪集合である (`Lset-suc`{.Agda})。
<!--/-->

```agda
    hm : z .fst ∈ᵗ (powS β ob) .fst
    hm = subst (λ u → z .fst ∈ᵗ u) (sym (powS-fst β ob))
      (subst (λ u → z .fst ∈ᵗ u) (Lset-suc β)
        (subst (λ u → z .fst ∈ᵗ Lset (sucV u)) (sym e)
          (birth-mem (z .fst) (z .snd))))
```

</div>
</details>

<!--en-->
## The set of all codes as a formula

A definable subset of a stage is cut out by a formula, and a formula, seen from inside the language of sets, is a set: its code. The set `AllCodes A`{.Agda} collects the keys of all formulas over a set `A`{.Agda} at every arity, where the key of a formula pairs the numeral of its arity with its code. To use this set inside a formula we describe it, in two steps. First, a formula says of an entry that it is such a key over a given alphabet.

**Definition** (`isCodeAnyAt`{.Agda}) The formula `isCodeAnyAt c w`{.Agda} says that the entry at position `c`{.Agda} is a key over the alphabet at position `w`{.Agda}. Its first conjunct `arityNumAtL c`{.Agda} says that the entry is a pair whose first coordinate is an arity numeral. Its second conjunct `hasWitnessAt w c`{.Agda} says that the entry carries a witness, a set that contains the entry and is closed and shaped over the alphabet, as the subformula closure of a formula is; this makes the second coordinate the code of a formula over the alphabet.
<!--zh-->
## 作为公式的全体码之集

可定义子集由公式截出，而公式从集合论语言的内部看是一个集合：它的码。集合 `AllCodes A`{.Agda} 收集集合 `A`{.Agda} 上所有元数下所有公式的键，公式的键把它的元数的数码与它的码配成对。要在公式里使用这个集合，我们分两步描述它。第一步，用一条公式说一个条目是给定字母表上的这样一个键。

**定义** (`isCodeAnyAt`{.Agda}) 公式 `isCodeAnyAt c w`{.Agda} 说：位置 `c`{.Agda} 处的条目是位置 `w`{.Agda} 处字母表上的键。它的第一个合取项 `arityNumAtL c`{.Agda} 说该条目是一个对，其第一坐标是元数的数码。第二个合取项 `hasWitnessAt w c`{.Agda} 说该条目带有一个见证，也就是一个包含该条目、在字母表上封闭且具有相应形状的集合，公式的子公式闭包就是这样的集合；这使第二坐标成为字母表上某条公式的码。
<!--ja-->
## 論理式としてのすべての符号の集合

定義可能な部分集合は論理式で切り出され、論理式は集合論の言語の内側から見れば集合、すなわちその符号である。集合 `AllCodes A`{.Agda} は、集合 `A`{.Agda} 上のすべてのアリティのすべての論理式の鍵を集める。論理式の鍵は、そのアリティの数項とその符号の対である。この集合を論理式の中で使うために、二段階でそれを記述する。第一に、項目がある与えられたアルファベット上のそのような鍵であることを、論理式で述べる。

**定義** (`isCodeAnyAt`{.Agda}) 論理式 `isCodeAnyAt c w`{.Agda} は、位置 `c`{.Agda} の項目が位置 `w`{.Agda} のアルファベット上の鍵であることを述べる。第一の連言成分 `arityNumAtL c`{.Agda} は、項目が対であり、その第一座標がアリティの数項であることを述べる。第二の連言成分 `hasWitnessAt w c`{.Agda} は、項目が証人、すなわち項目を含み、アルファベット上で閉じて適切な形をもつ集合をもつことを述べる。論理式の部分論理式閉包はそのような集合であり、これにより第二座標がアルファベット上のある論理式の符号になる。
<!--/-->

```agda
isCodeAnyAt : ∀ {n} → Fin n → Fin n → Formula S n
isCodeAnyAt c w = arityNumAtL c ∧̇ hasWitnessAt w c
```

<!--en-->
The adequacy of this formula is stated for a fixed constructible set `A`{.Agda} as alphabet. A key of a formula satisfies the formula, and a satisfying entry is a key, although only in the weak sense that a suitable formula merely exists.
<!--zh-->
这条公式的充分性是对固定的可构造集合 `A`{.Agda} 作为字母表而陈述的。公式的键满足这条公式；反过来，满足它的条目是键，但只是在适当的公式仅仅存在的弱意义上。
<!--ja-->
この論理式の妥当性は、固定された構成可能集合 `A`{.Agda} をアルファベットとして述べられる。論理式の鍵はこの論理式を満たす。逆に、これを満たす項目は鍵であるが、適当な論理式が単に存在するという弱い意味においてである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`codeAnyAt-in`{.Agda}) Suppose that the set at position `w`{.Agda} is `A`{.Agda} and that the entry at position `c`{.Agda} is the key of a formula `ψ`{.Agda} over `A`{.Agda}. Then `γ`{.Agda} satisfies `isCodeAnyAt c w`{.Agda}.
<!--zh-->
**引理** (`codeAnyAt-in`{.Agda}) 设位置 `w`{.Agda} 处的集合是 `A`{.Agda}，位置 `c`{.Agda} 处的条目是 `A`{.Agda} 上某条公式 `ψ`{.Agda} 的键。则 `γ`{.Agda} 满足 `isCodeAnyAt c w`{.Agda}。
<!--ja-->
**補題** (`codeAnyAt-in`{.Agda}) 位置 `w`{.Agda} の集合が `A`{.Agda} であり、位置 `c`{.Agda} の項目が `A`{.Agda} 上の論理式 `ψ`{.Agda} の鍵であるとする。このとき `γ`{.Agda} は `isCodeAnyAt c w`{.Agda} を満たす。
<!--/-->

```agda
  codeAnyAt-in : ∀ {n k} (c w : Fin n) (γ : Vec S n)
               → (lookup w γ) .fst ≡ A .fst
               → (ψ : Formula ⟪ A .fst ⟫ k) → (lookup c γ) .fst ≡ (keyS A ψ) .fst
               → ⟨ γ ⊨ isCodeAnyAt c w ⟩♯
```

<!--en-->
**Proof** The two conjuncts are given by the introduction lemmas `arityNumAtL-in`{.Agda} and `witnessAt-in`{.Agda}.
<!--zh-->
**证明** 两个合取项分别由引入引理 `arityNumAtL-in`{.Agda} 与 `witnessAt-in`{.Agda} 给出。
<!--ja-->
**証明** 二つの連言成分は、導入の補題 `arityNumAtL-in`{.Agda} と `witnessAt-in`{.Agda} が与える。
<!--/-->

```agda
  codeAnyAt-in {k = k} c w γ qw ψ qc =
    arityNumAtL-in c γ k (codeS A ψ) qc , witnessAt-in A w c γ ψ qw qc
```

<!--en-->
**Lemma** (`codeAnyAt-out`{.Agda}) Conversely, suppose that the set at position `w`{.Agda} is `A`{.Agda} and that `γ`{.Agda} satisfies `isCodeAnyAt c w`{.Agda}. Then the entry at `c`{.Agda} satisfies the null proposition `IsKeyOverAny A`{.Agda}: it is merely the key of some formula over `A`{.Agda} at some arity.
<!--zh-->
**引理** (`codeAnyAt-out`{.Agda}) 反过来，设位置 `w`{.Agda} 处的集合是 `A`{.Agda}，且 `γ`{.Agda} 满足 `isCodeAnyAt c w`{.Agda}。则 `c`{.Agda} 处的条目满足零化命题 `IsKeyOverAny A`{.Agda}：它仅仅是 `A`{.Agda} 上某个元数下某条公式的键。
<!--ja-->
**補題** (`codeAnyAt-out`{.Agda}) 逆に、位置 `w`{.Agda} の集合が `A`{.Agda} であり、`γ`{.Agda} が `isCodeAnyAt c w`{.Agda} を満たすとする。このとき `c`{.Agda} の項目は零化命題 `IsKeyOverAny A`{.Agda} を満たす。それは、あるアリティでの `A`{.Agda} 上のある論理式の鍵に、単になっている。
<!--/-->

```agda
  codeAnyAt-out : ∀ {n} (c w : Fin n) (γ : Vec S n)
                → (lookup w γ) .fst ≡ A .fst
                → ⟨ γ ⊨ isCodeAnyAt c w ⟩♯
                → ⟨ IsKeyOverAny A (lookup c γ) ⟩♯
```

<!--en-->
**Proof** The goal is null, so we may eliminate the sheaf existential that `arityNumAtL-out`{.Agda} extracts from the first conjunct. It provides a number `m`{.Agda} and a set `z`{.Agda} such that the entry is the pair of the numeral `# m`{.Agda} with `z`{.Agda}. The case `step`{.Agda} treats them.
<!--zh-->
**证明** 目标是零化命题，所以可以消去 `arityNumAtL-out`{.Agda} 从第一个合取项取出的层化存在量化。它提供一个数 `m`{.Agda} 和一个集合 `z`{.Agda}，使该条目是数码 `# m`{.Agda} 与 `z`{.Agda} 的对。情形 `step`{.Agda} 处理它们。
<!--ja-->
**証明** 目標は零化命題なので、`arityNumAtL-out`{.Agda} が第一の連言成分から取り出す層化存在量化を除去できる。それは自然数 `m`{.Agda} と集合 `z`{.Agda} を与え、項目は数項 `# m`{.Agda} と `z`{.Agda} の対になる。場合 `step`{.Agda} がそれらを扱う。
<!--/-->

```agda
  codeAnyAt-out c w γ qw (hk , hw) =
    recΩ (IsKeyOverAny A (lookup c γ)) step (arityNumAtL-out c γ hk)
    where
```

<!--en-->
The case `step`{.Agda} receives the arity as a number `m`{.Agda}, and the second coordinate.
<!--zh-->
情形 `step`{.Agda} 接收作为数的元数 `m`{.Agda}，以及第二坐标。
<!--ja-->
場合 `step`{.Agda} は、自然数としてのアリティ `m`{.Agda} と第二座標を受け取る。
<!--/-->

```agda
    step : Σ[ m ∶ ℕ ] Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# m) (z .fst))
         → ⟨ IsKeyOverAny A (lookup c γ) ⟩♯
```

<!--en-->
The formula over `A`{.Agda} comes from `witnessAt-out`{.Agda}, which asks for the arity from outside, because the decoding of a code takes the arity as an argument. The sheaf existential that it returns is mapped to the goal by `map♯`{.Agda}, which adds the arity.
<!--zh-->
`A`{.Agda} 上的公式来自 `witnessAt-out`{.Agda}，它要求从外部给出元数，因为码的解码把元数作为参数。它返回的层化存在量化由 `map♯`{.Agda} 映到目标，并补上元数。
<!--ja-->
`A`{.Agda} 上の論理式は `witnessAt-out`{.Agda} から来る。これはアリティを外から求める。符号の復号がアリティを引数にとるからである。それが返す層化存在量化は `map♯`{.Agda} で目標へ写され、アリティが補われる。
<!--/-->

```agda
    step s = map♯ (λ t → s .fst , (t .fst , t .snd))
      (witnessAt-out A w c γ qw hw (s .fst) (s .snd .fst) (s .snd .snd))
```

</div>
</details>

<!--en-->
Second, the description of the whole set of codes. We say that the set at one position consists exactly of the entries that satisfy `isCodeAnyAt`{.Agda} over the alphabet at another.

**Definition** (`CodesAt`{.Agda}) The formula `CodesAt c w`{.Agda} says that the set at position `c`{.Agda} has exactly the members that satisfy `isCodeAnyAt`{.Agda} over the alphabet at `w`{.Agda}. It is `extAt`{.Agda} applied to that formula: the candidate member sits at position `zero`{.Agda}, so the alphabet is at `suc w`{.Agda}. The definition is opaque, so satisfying the formula at a concrete environment does not evaluate its body; only the readings below unfold it.
<!--zh-->
第二步，描述全体码之集。我们说一个位置处的集合恰由满足 `isCodeAnyAt`{.Agda} 的条目组成，其字母表在另一个位置。

**定义** (`CodesAt`{.Agda}) 公式 `CodesAt c w`{.Agda} 说：位置 `c`{.Agda} 处的集合恰以满足 `w`{.Agda} 处字母表上 `isCodeAnyAt`{.Agda} 的元素为元素。它是把 `extAt`{.Agda} 作用于该公式：候选元素在位置 `zero`{.Agda}，所以字母表在 `suc w`{.Agda}。该定义是不透明的，所以在具体环境中满足这条公式时不会求值其主体；只有下面的读法展开它。
<!--ja-->
第二に、符号全体の集合を記述する。ある位置の集合が、別の位置のアルファベット上で `isCodeAnyAt`{.Agda} を満たす項目からちょうどなる、と述べる。

**定義** (`CodesAt`{.Agda}) 論理式 `CodesAt c w`{.Agda} は、位置 `c`{.Agda} の集合が、`w`{.Agda} のアルファベット上で `isCodeAnyAt`{.Agda} を満たす要素をちょうど要素にもつことを述べる。これはその論理式に `extAt`{.Agda} を適用したものであり、候補の要素は位置 `zero`{.Agda} にあるので、アルファベットは `suc w`{.Agda} にある。この定義は不透明なので、具体的な環境で論理式を充足するときに本体は評価されない。それを展開するのは以下の読み方だけである。
<!--/-->

```agda
opaque
  CodesAt : ∀ {n} → Fin n → Fin n → Formula S n
  CodesAt c w = extAt c (isCodeAnyAt zero (suc w))
```

<!--en-->
Its adequacy holds for an environment `γ`{.Agda} whose position `w`{.Agda} holds the alphabet `A`{.Agda}, with `qw`{.Agda} the equation that says so: the formula holds exactly when the set at `c`{.Agda} is `AllCodes A`{.Agda}.
<!--zh-->
它的充分性对这样的环境 `γ`{.Agda} 成立：其位置 `w`{.Agda} 保存字母表 `A`{.Agda}，等式 `qw`{.Agda} 这样说。于是公式成立，当且仅当 `c`{.Agda} 处的集合是 `AllCodes A`{.Agda}。
<!--ja-->
その妥当性は、位置 `w`{.Agda} がアルファベット `A`{.Agda} を保持する環境 `γ`{.Agda} について成り立つ。そのことは等式 `qw`{.Agda} が述べる。論理式が成り立つのは、`c`{.Agda} の集合が `AllCodes A`{.Agda} であるときに限る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) {n : ℕ} (c w : Fin n) (γ : Vec S n)
         (qw : (lookup w γ) .fst ≡ A .fst) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The readings below unfold the opaque definition of `CodesAt`{.Agda}.
<!--zh-->
下面的读法展开 `CodesAt`{.Agda} 的不透明定义。
<!--ja-->
以下の読み方は `CodesAt`{.Agda} の不透明な定義を展開する。
<!--/-->

```agda
  opaque
    unfolding CodesAt
```

<!--en-->
**Lemma** (`CodesAt-out`{.Agda}) If `γ`{.Agda} satisfies `CodesAt c w`{.Agda}, then the set at `c`{.Agda} is `AllCodes A`{.Agda}.
<!--zh-->
**引理** (`CodesAt-out`{.Agda}) 若 `γ`{.Agda} 满足 `CodesAt c w`{.Agda}，则 `c`{.Agda} 处的集合是 `AllCodes A`{.Agda}。
<!--ja-->
**補題** (`CodesAt-out`{.Agda}) `γ`{.Agda} が `CodesAt c w`{.Agda} を満たすなら、`c`{.Agda} の集合は `AllCodes A`{.Agda} である。
<!--/-->

```agda
    CodesAt-out : ⟨ γ ⊨ CodesAt c w ⟩♯ → lookup c γ ≡ AllCodes A
```

<!--en-->
**Proof** By extensionality of the constructible universe (`extensionalL`{.Agda}) it suffices to show that the two sets have the same members, which `step`{.Agda} does for each element. A helper `toCode`{.Agda} is needed on the way.
<!--zh-->
**证明** 由可构造宇宙的外延性 (`extensionalL`{.Agda})，只需证明两个集合有相同的元素，`step`{.Agda} 对每个元素这样做。途中需要辅助函数 `toCode`{.Agda}。
<!--ja-->
**証明** 構成可能宇宙の外延性 (`extensionalL`{.Agda}) により、二つの集合が同じ要素をもつことを示せば十分であり、`step`{.Agda} が各要素についてそれを行う。途中で補助関数 `toCode`{.Agda} が必要になる。
<!--/-->

```agda
    CodesAt-out h = extensionalL step
      where
```

<!--en-->
The helper `toCode`{.Agda} shows that a key satisfies the code formula. The null proposition `IsKeyOverAny A x`{.Agda} is a sheaf existential of an arity and a formula, so `recΩ`{.Agda} eliminates it into the null goal, and `codeAnyAt-in`{.Agda} gives the satisfaction in each case.
<!--zh-->
辅助函数 `toCode`{.Agda} 表明键满足码公式。零化命题 `IsKeyOverAny A x`{.Agda} 是关于元数与公式的层化存在量化，所以 `recΩ`{.Agda} 把它消去到零化的目标中，而 `codeAnyAt-in`{.Agda} 在每种情形给出满足。
<!--ja-->
補助関数 `toCode`{.Agda} は、鍵が符号の論理式を満たすことを示す。零化命題 `IsKeyOverAny A x`{.Agda} はアリティと論理式についての層化存在量化なので、`recΩ`{.Agda} がそれを零化的な目標へ除去し、各場合に `codeAnyAt-in`{.Agda} が充足を与える。
<!--/-->

```agda
      toCode : (x : S) → ⟨ IsKeyOverAny A x ⟩♯
             → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
      toCode x = recΩ ((x ∷ γ) ⊨ isCodeAnyAt zero (suc w))
        (λ s → codeAnyAt-in A {k = s .fst} zero (suc w) (x ∷ γ) qw (s .snd .fst) (s .snd .snd))
```

<!--en-->
For one element `x`{.Agda}, the claim is an equation between two truth values, so `hProp♯≡`{.Agda} reduces it to two implications.
<!--zh-->
对一个元素 `x`{.Agda}，断言是两个真值之间的等式，所以 `hProp♯≡`{.Agda} 把它化归为两个蕴涵。
<!--ja-->
一つの要素 `x`{.Agda} について、主張は二つの真理値の間の等式なので、`hProp♯≡`{.Agda} がそれを二つの含意に帰着させる。
<!--/-->

```agda
      step : (x : S) → (x ∈ˢ lookup c γ) ≡ (x ∈ˢ AllCodes A)
      step x = hProp♯≡
```

<!--en-->
From membership in the set at `c`{.Agda}, `extAt-out`{.Agda} gives satisfaction of the code formula, `codeAnyAt-out`{.Agda} reads it as a key, and `AllCodes-in`{.Agda} places that key in `AllCodes A`{.Agda}.
<!--zh-->
从属于 `c`{.Agda} 处的集合，`extAt-out`{.Agda} 给出码公式的满足，`codeAnyAt-out`{.Agda} 把它读作键，`AllCodes-in`{.Agda} 把这个键放进 `AllCodes A`{.Agda}。
<!--ja-->
`c`{.Agda} の集合への所属から、`extAt-out`{.Agda} が符号の論理式の充足を与え、`codeAnyAt-out`{.Agda} がそれを鍵として読み、`AllCodes-in`{.Agda} がその鍵を `AllCodes A`{.Agda} に入れる。
<!--/-->

```agda
        (λ hx → AllCodes-in A x
          (codeAnyAt-out A zero (suc w) (x ∷ γ) qw
            (extAt-out c (isCodeAnyAt zero (suc w)) γ h x hx)))
```

<!--en-->
From membership in `AllCodes A`{.Agda}, `AllCodes-out`{.Agda} gives a key, `toCode`{.Agda} gives satisfaction, and `extAt-in`{.Agda} places the element in the set at `c`{.Agda}.
<!--zh-->
从属于 `AllCodes A`{.Agda}，`AllCodes-out`{.Agda} 给出键，`toCode`{.Agda} 给出满足，`extAt-in`{.Agda} 把元素放进 `c`{.Agda} 处的集合。
<!--ja-->
`AllCodes A`{.Agda} への所属から、`AllCodes-out`{.Agda} が鍵を与え、`toCode`{.Agda} が充足を与え、`extAt-in`{.Agda} が要素を `c`{.Agda} の集合に入れる。
<!--/-->

```agda
        (λ hx → extAt-in c (isCodeAnyAt zero (suc w)) γ h x
          (toCode x (AllCodes-out A x hx)))
```

<!--en-->
**Lemma** (`CodesAt-in`{.Agda}) Conversely, if the set at `c`{.Agda} is `AllCodes A`{.Agda}, then `γ`{.Agda} satisfies `CodesAt c w`{.Agda}.
<!--zh-->
**引理** (`CodesAt-in`{.Agda}) 反过来，若 `c`{.Agda} 处的集合是 `AllCodes A`{.Agda}，则 `γ`{.Agda} 满足 `CodesAt c w`{.Agda}。
<!--ja-->
**補題** (`CodesAt-in`{.Agda}) 逆に、`c`{.Agda} の集合が `AllCodes A`{.Agda} なら、`γ`{.Agda} は `CodesAt c w`{.Agda} を満たす。
<!--/-->

```agda
    CodesAt-in : lookup c γ ≡ AllCodes A → ⟨ γ ⊨ CodesAt c w ⟩♯
```

<!--en-->
**Proof** The formula consists of two implications, and `extAt-in-both`{.Agda} packages them from the functions `into`{.Agda} and `back`{.Agda}.
<!--zh-->
**证明** 公式由两个蕴涵组成，`extAt-in-both`{.Agda} 由函数 `into`{.Agda} 与 `back`{.Agda} 把它们打包。
<!--ja-->
**証明** 論理式は二つの含意からなり、`extAt-in-both`{.Agda} が関数 `into`{.Agda} と `back`{.Agda} からそれらをまとめる。
<!--/-->

```agda
    CodesAt-in q = extAt-in-both c (isCodeAnyAt zero (suc w)) γ into back
      where
```

<!--en-->
The function `into`{.Agda} sends membership in the set at `c`{.Agda} to satisfaction of the code formula. Membership in `AllCodes A`{.Agda}, obtained through the equation `q`{.Agda}, gives a key by `AllCodes-out`{.Agda}, and, after `recΩ`{.Agda} has eliminated the existential, `codeAnyAt-in`{.Agda} gives satisfaction.
<!--zh-->
函数 `into`{.Agda} 把属于 `c`{.Agda} 处的集合送到码公式的满足。经由等式 `q`{.Agda} 得到的属于 `AllCodes A`{.Agda}，由 `AllCodes-out`{.Agda} 给出键，再经消去用的 `recΩ`{.Agda}，由 `codeAnyAt-in`{.Agda} 给出满足。
<!--ja-->
関数 `into`{.Agda} は、`c`{.Agda} の集合への所属を符号の論理式の充足に送る。等式 `q`{.Agda} を通して得られる `AllCodes A`{.Agda} への所属は、`AllCodes-out`{.Agda} により鍵を与え、除去のための `recΩ`{.Agda} のあと、`codeAnyAt-in`{.Agda} が充足を与える。
<!--/-->

```agda
      into : (x : S) → x .fst ∈ᵗ (lookup c γ) .fst
           → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
      into x hx = recΩ ((x ∷ γ) ⊨ isCodeAnyAt zero (suc w))
        (λ s → codeAnyAt-in A {k = s .fst} zero (suc w) (x ∷ γ) qw (s .snd .fst) (s .snd .snd))
        (AllCodes-out A x (subst (λ u → x .fst ∈ᵗ u .fst) q hx))
```

<!--en-->
The function `back`{.Agda} sends satisfaction to membership. `codeAnyAt-out`{.Agda} reads the satisfaction as a key, `AllCodes-in`{.Agda} places it in `AllCodes A`{.Agda}, and the equation `q`{.Agda} moves the membership to the set at `c`{.Agda}.
<!--zh-->
函数 `back`{.Agda} 把满足送到成员关系。`codeAnyAt-out`{.Agda} 把满足读作键，`AllCodes-in`{.Agda} 把它放进 `AllCodes A`{.Agda}，等式 `q`{.Agda} 再把成员关系移到 `c`{.Agda} 处的集合。
<!--ja-->
関数 `back`{.Agda} は充足を所属に送る。`codeAnyAt-out`{.Agda} が充足を鍵として読み、`AllCodes-in`{.Agda} がそれを `AllCodes A`{.Agda} に入れ、等式 `q`{.Agda} が所属を `c`{.Agda} の集合へ移す。
<!--/-->

```agda
      back : (x : S) → ⟨ (x ∷ γ) ⊨ isCodeAnyAt zero (suc w) ⟩♯
           → x .fst ∈ᵗ (lookup c γ) .fst
      back x hx = subst (λ u → x .fst ∈ᵗ u .fst) (sym q)
        (AllCodes-in A x (codeAnyAt-out A zero (suc w) (x ∷ γ) qw hx))
```

</div>
</details>

<!--en-->
## Unfolding the stage order

The order of the stage `Lset α`{.Agda} is defined by recursion on `α`{.Agda}, so a formula cannot refer to it directly. What a formula can express is its unfolded description: two members of the stage are compared by their birth stages and, when these agree, by the order of the sets born at that stage. The next definitions make this precise.

**Definition** (`stepOrder`{.Agda}) For an ordinal `δ`{.Agda}, the step order is the order of the sets born at `δ`{.Agda}, that is, of the new members of `Lset (sucV δ)`{.Agda}. It is the step `stepAt`{.Agda} applied to the order of `Lset δ`{.Agda} carried to its small presentation: the new sets are compared by their least names over `Lset δ`{.Agda}.
<!--zh-->
## 展开[层]{.term-ref #stage}序

[层]{.term-ref #stage} `Lset α`{.Agda} 的序是对 `α`{.Agda} 递归定义的，所以公式不能直接指称它。公式能表达的是它的展开描述：[层]{.term-ref #stage}的两个元素先按诞生层比较，诞生层相同时，再按在该[层]{.term-ref #stage}诞生的集合之间的序比较。下面的定义把这一点精确化。

**定义** (`stepOrder`{.Agda}) 对序数 `δ`{.Agda}，步进序是在 `δ`{.Agda} 处诞生的集合之间的序，也就是 `Lset (sucV δ)`{.Agda} 的新元素之间的序。它是步进 `stepAt`{.Agda} 作用于传送到小呈现的 `Lset δ`{.Agda} 的序：新集合按它们在 `Lset δ`{.Agda} 之上的最小名字比较。
<!--ja-->
## 段階順序の展開

段階 `Lset α`{.Agda} の順序は `α`{.Agda} に関する再帰で定義されるので、論理式はそれを直接参照できない。論理式が表現できるのは展開された記述である。段階の二つの要素は、まず誕生段階で比較され、それが一致するときは、その段階で誕生した集合の間の順序で比較される。以下の定義がこれを正確にする。

**定義** (`stepOrder`{.Agda}) 順序数 `δ`{.Agda} に対して、ステップ順序は `δ`{.Agda} で誕生した集合、すなわち `Lset (sucV δ)`{.Agda} の新しい要素の間の順序である。これは、小さな提示へ運ばれた `Lset δ`{.Agda} の順序にステップ `stepAt`{.Agda} を適用したものであり、新しい集合は `Lset δ`{.Agda} の上での最小の名前で比較される。
<!--/-->

```agda
stepOrder : (δ : V♯) → IsOrd δ → OrderData (New δ)
stepOrder δ oδ = stepAt δ (carry (Lset δ) (orderAt δ oδ))
```

<!--en-->
**Lemma** (`stepMoved`{.Agda}) The step order depends on the ordinal only up to equality. If `δ`{.Agda} equals `δ'`{.Agda}, with certificates `o`{.Agda} and `o'`{.Agda}, then a comparison of `x`{.Agda} and `y`{.Agda} in the step order at `δ`{.Agda} is a comparison in the step order at `δ'`{.Agda}.
<!--zh-->
**引理** (`stepMoved`{.Agda}) 步进序对序数的依赖只到相等为止。若 `δ`{.Agda} 等于 `δ'`{.Agda}，证书分别为 `o`{.Agda} 与 `o'`{.Agda}，则 `x`{.Agda} 与 `y`{.Agda} 在 `δ`{.Agda} 处步进序中的比较，也是在 `δ'`{.Agda} 处步进序中的比较。
<!--ja-->
**補題** (`stepMoved`{.Agda}) ステップ順序が順序数に依存するのは、等しさを除いてだけである。`δ`{.Agda} が `δ'`{.Agda} に等しく、証明書がそれぞれ `o`{.Agda} と `o'`{.Agda} であれば、`δ`{.Agda} でのステップ順序での `x`{.Agda} と `y`{.Agda} の比較は、`δ'`{.Agda} でのステップ順序での比較である。
<!--/-->

```agda
stepMoved : (δ δ' : V♯) (e : δ ≡ δ') (o : IsOrd δ) (o' : IsOrd δ') (x y : V♯)
          → Under δ (stepOrder δ o) x y → Under δ' (stepOrder δ' o') x y
```

<!--en-->
**Proof** An ordinal together with its certificate is determined by the ordinal, since being an ordinal is a proposition (`isPropIsOrd`{.Agda}). So the equation `e`{.Agda} gives an equation of such pairs through `Σ≡Prop`{.Agda}, and transport along it moves the comparison.
<!--zh-->
**证明** 序数连同它的证书由序数本身决定，因为是序数是命题 (`isPropIsOrd`{.Agda})。所以等式 `e`{.Agda} 经 `Σ≡Prop`{.Agda} 给出这种对之间的等式，沿它传输就移动了比较。
<!--ja-->
**証明** 順序数が命題であることから (`isPropIsOrd`{.Agda})、順序数と証明書の組は順序数だけで定まる。したがって等式 `e`{.Agda} は `Σ≡Prop`{.Agda} によってそのような組の間の等式を与え、それに沿った輸送が比較を移す。
<!--/-->

```agda
stepMoved δ δ' e o o' x y =
  subst (λ p → Under (p .fst) (stepOrder (p .fst) (p .snd)) x y)
    (Σ≡Prop isPropIsOrd {u = δ , o} {v = δ' , o'} e)
```

<!--en-->
**Lemma** (`bornIn`{.Agda}) A set whose birth stage is a member of an ordinal `α`{.Agda} belongs to the stage `Lset α`{.Agda}.
<!--zh-->
**引理** (`bornIn`{.Agda}) 若集合的诞生层是序数 `α`{.Agda} 的元素，则它属于[层]{.term-ref #stage} `Lset α`{.Agda}。
<!--ja-->
**補題** (`bornIn`{.Agda}) 誕生段階が順序数 `α`{.Agda} の要素である集合は、段階 `Lset α`{.Agda} に属する。
<!--/-->

```agda
bornIn : (α : V♯) → IsOrd α → (x : V♯) (p : ⟨ isL x ⟩)
       → birth x p ∈ᵗ α → x ∈ᵗ Lset α
```

<!--en-->
**Proof** Since the birth stage is a member of `α`{.Agda}, its successor is a member of `α`{.Agda} or equal to `α`{.Agda} (`suc∈or≡`{.Agda}), a sheaf existential of a sum. The goal is a membership truth value, hence null, so we eliminate it, and the case function `reach`{.Agda} treats the two alternatives.
<!--zh-->
**证明** 因为诞生层是 `α`{.Agda} 的元素，它的后继或者是 `α`{.Agda} 的元素，或者等于 `α`{.Agda} (`suc∈or≡`{.Agda})，这是一个和的层化存在量化。目标是成员关系的真值，因而是零化命题，所以我们消去它，分情形的函数 `reach`{.Agda} 处理两种可能。
<!--ja-->
**証明** 誕生段階が `α`{.Agda} の要素なので、その後者は `α`{.Agda} の要素であるか `α`{.Agda} に等しい (`suc∈or≡`{.Agda})。これは和の層化存在量化である。目標は所属の真理値で零化命題なので、それを除去し、場合分けの関数 `reach`{.Agda} が二つの場合を扱う。
<!--/-->

```agda
bornIn α oα x p h = recΩ (x ∈ Lset α) reach
  (suc∈or≡ (birth x p) α (birth-ord x p) oα h)
  where
```

<!--en-->
Both alternatives start from `birth-mem`{.Agda}, which places `x`{.Agda} in the stage at the successor of its birth stage.
<!--zh-->
两种可能都从 `birth-mem`{.Agda} 出发，它把 `x`{.Agda} 放进其诞生层的后继处的[层]{.term-ref #stage}。
<!--ja-->
どちらの場合も `birth-mem`{.Agda} から出発する。これは `x`{.Agda} を、その誕生段階の後者での段階に置く。
<!--/-->

```agda
  reach : (sucV (birth x p) ∈ᵗ α) ⊎ (sucV (birth x p) ≡ α) → x ∈ᵗ Lset α
```

<!--en-->
If the successor is a member of `α`{.Agda}, monotonicity of the stages (`Lset-mono`{.Agda}) carries the membership up to `Lset α`{.Agda}.
<!--zh-->
若后继是 `α`{.Agda} 的元素，[层]{.term-ref #stage}的单调性 (`Lset-mono`{.Agda}) 把成员关系带到 `Lset α`{.Agda}。
<!--ja-->
その後者が `α`{.Agda} の要素なら、段階の単調性 (`Lset-mono`{.Agda}) が所属を `Lset α`{.Agda} まで運ぶ。
<!--/-->

```agda
  reach (inl k) = Lset-mono {α = α} {β = sucV (birth x p)} k
    {x = x} (birth-mem x p)
```

<!--en-->
If the successor equals `α`{.Agda}, we rewrite along the equation.
<!--zh-->
若后继等于 `α`{.Agda}，沿等式改写即可。
<!--ja-->
その後者が `α`{.Agda} に等しいなら、その等式に沿って書き換える。
<!--/-->

```agda
  reach (inr e) = subst (λ w → x ∈ᵗ Lset w) e (birth-mem x p)
```

<!--en-->
The unfolding itself is stated for a fixed ordinal `α`{.Agda} with its certificate `oα`{.Agda}. The recursion that defines the orders of all stages at once is organized by the module `Family`{.Agda} of the chapter on stage orders. Here we instantiate it with the orders already constructed at smaller ordinals, which is `orderData`{.Agda} itself.
<!--zh-->
展开本身是对固定的序数 `α`{.Agda} 及其证书 `oα`{.Agda} 陈述的。同时定义所有[层]{.term-ref #stage}的序的递归，由[层]{.term-ref #stage}序一章的模块 `Family`{.Agda} 组织。这里我们用更小序数处已经构造出的序来实例化它，也就是 `orderData`{.Agda} 本身。
<!--ja-->
展開そのものは、固定された順序数 `α`{.Agda} とその証明書 `oα`{.Agda} について述べられる。すべての段階の順序を一度に定義する再帰は、段階順序の章のモジュール `Family`{.Agda} によって組織される。ここでは、それをより小さな順序数ですでに構成された順序、すなわち `orderData`{.Agda} 自身で具体化する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (α : V♯) (oα : IsOrd α) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The instance of the family at `α`{.Agda} is `Fam`{.Agda}.
<!--zh-->
`α`{.Agda} 处的族的实例是 `Fam`{.Agda}。
<!--ja-->
`α`{.Agda} での族の具体化が `Fam`{.Agda} である。
<!--/-->

```agda
  private module Fam = Family α (λ δ _ → orderData δ) oα
```

<!--en-->
A member of the stage is constructible, because `α`{.Agda} is an ordinal.
<!--zh-->
[层]{.term-ref #stage}的元素是可构造的，因为 `α`{.Agda} 是序数。
<!--ja-->
`α`{.Agda} が順序数なので、段階の要素は構成可能である。
<!--/-->

```agda
  memberL : (a : Mem (Lset α)) → ⟨ isL (a .fst) ⟩
  memberL a = Lset→isL α oα (a .fst) (a .snd)
```

<!--en-->
The birth stage of a member `a`{.Agda} is `bornOf a`{.Agda}.
<!--zh-->
元素 `a`{.Agda} 的诞生层是 `bornOf a`{.Agda}。
<!--ja-->
要素 `a`{.Agda} の誕生段階は `bornOf a`{.Agda} である。
<!--/-->

```agda
  bornOf : (a : Mem (Lset α)) → V♯
  bornOf a = birth (a .fst) (memberL a)
```

<!--en-->
It is a member of `α`{.Agda}, as the family records in `Family.bornAt`{.Agda}.
<!--zh-->
它是 `α`{.Agda} 的元素，族在 `Family.bornAt`{.Agda} 中记录了这一点。
<!--ja-->
それは `α`{.Agda} の要素であり、族は `Family.bornAt`{.Agda} でこれを記録している。
<!--/-->

```agda
  bornMem : (a : Mem (Lset α)) → bornOf a ∈ᵗ α
  bornMem a = Fam.bornAt a .snd
```

<!--en-->
**Lemma** (`order-unfold`{.Agda}) For members `a`{.Agda} and `b`{.Agda} of the stage, the truth value `Ordering α oα a b`{.Agda} equals the sheaf existential of a sum with two alternatives. In the first, the birth stage of `a`{.Agda} is a member of the birth stage of `b`{.Agda}. In the second, the two birth stages are equal and `a`{.Agda} precedes `b`{.Agda} in the step order at that birth stage.
<!--zh-->
**引理** (`order-unfold`{.Agda}) 对[层]{.term-ref #stage}的元素 `a`{.Agda} 与 `b`{.Agda}，真值 `Ordering α oα a b`{.Agda} 等于一个两种可能的和的层化存在量化。第一种，`a`{.Agda} 的诞生层是 `b`{.Agda} 的诞生层的元素；第二种，两个诞生层相等，且 `a`{.Agda} 在该诞生层处的步进序中先于 `b`{.Agda}。
<!--ja-->
**補題** (`order-unfold`{.Agda}) 段階の要素 `a`{.Agda} と `b`{.Agda} に対して、真理値 `Ordering α oα a b`{.Agda} は、二つの場合をもつ和の層化存在量化に等しい。一つ目は、`a`{.Agda} の誕生段階が `b`{.Agda} の誕生段階の要素である場合である。二つ目は、二つの誕生段階が等しく、`a`{.Agda} がその誕生段階でのステップ順序で `b`{.Agda} に先行する場合である。
<!--/-->

```agda
  order-unfold : (a b : Mem (Lset α))
               → ⟨ Ordering α oα a b ⟩♯
```

<!--en-->
The right-hand side is the sheaf existential of this sum. In the second alternative, the comparison in the step order is taken at the birth stage of `a`{.Agda}, whose ordinal certificate comes from `mem-ord`{.Agda}.
<!--zh-->
右边是这个和的层化存在量化。在第二种可能中，步进序中的比较取在 `a`{.Agda} 的诞生层处，其序数证书来自 `mem-ord`{.Agda}。
<!--ja-->
右辺はこの和の層化存在量化である。二つ目の場合には、ステップ順序での比較は `a`{.Agda} の誕生段階で行われ、その順序数の証明書は `mem-ord`{.Agda} から来る。
<!--/-->

```agda
               ≡ ∥ ( (bornOf a ∈ᵗ bornOf b)
                   ⊎ ( (bornOf b ≡ bornOf a)
                     × Under (bornOf a) (stepOrder (bornOf a)
                         (mem-ord {A = α} oα (bornOf a) (bornMem a)))
                         (a .fst) (b .fst) ) ) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The proof is a chain of two equations. The first unfolds the recursion that defines the order at `α`{.Agda} (`orderData-step`{.Agda}).
<!--zh-->
**证明** 证明是由两个等式组成的链。第一个展开定义 `α`{.Agda} 处的序的递归 (`orderData-step`{.Agda})。
<!--ja-->
**証明** 証明は二つの等式の連鎖である。一つ目は、`α`{.Agda} での順序を定義する再帰を展開する (`orderData-step`{.Agda})。
<!--/-->

```agda
  order-unfold a b = cong (λ z → ⟨ z oα .fst a b ⟩♯) (orderData-step α)
```

<!--en-->
The second identifies the relation of the family step with the sum above (`famStep-rel`{.Agda}).
<!--zh-->
第二个把族的步进的关系等同于上面的和 (`famStep-rel`{.Agda})。
<!--ja-->
二つ目は、族のステップの関係を上の和と同一視する (`famStep-rel`{.Agda})。
<!--/-->

```agda
    ∙ cong (λ R → ⟨ R a b ⟩♯) (famStep-rel α (λ δ _ → orderData δ) oα)
```

</div>
</details>

<!--en-->
The formula will speak about elements of `S`{.Agda}, while the members of a stage are plain sets. Two packagings move them over. The function `memS`{.Agda} sends a member of `Lset α`{.Agda} to an element of `S`{.Agda}, using that a member of the stage of an ordinal is constructible. The packaging is opaque, and `memS-fst`{.Agda} reads back the underlying set.

**Construction** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} The member `a`{.Agda} of `Lset α`{.Agda}, as an element of `S`{.Agda}.
- `memS-fst`{.Agda} Its underlying set is `a .fst`{.Agda}.
<!--zh-->
公式将谈论 `S`{.Agda} 的元素，而[层]{.term-ref #stage}的元素却是普通集合。有两个打包把它们搬过来。函数 `memS`{.Agda} 把 `Lset α`{.Agda} 的元素送到 `S`{.Agda} 的元素，这用到序数的[层]{.term-ref #stage}的元素是可构造的。这个打包是不透明的，`memS-fst`{.Agda} 读回[底层]{.gloss}集合。

**构造** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} `Lset α`{.Agda} 的元素 `a`{.Agda}，作为 `S`{.Agda} 的元素。
- `memS-fst`{.Agda} 它的[底层]{.gloss}集合是 `a .fst`{.Agda}。
<!--ja-->
論理式は `S`{.Agda} の要素について語るが、段階の要素はふつうの集合である。二つのまとめ方がそれらを移す。関数 `memS`{.Agda} は `Lset α`{.Agda} の要素を `S`{.Agda} の要素に送る。これには、順序数の段階の要素が構成可能であることを使う。このまとめは opaque で、`memS-fst`{.Agda} が基礎の集合を読み戻す。

**構成** (`memS`{.Agda} `memS-fst`{.Agda})

- `memS`{.Agda} `Lset α`{.Agda} の要素 `a`{.Agda} を `S`{.Agda} の要素としたもの。
- `memS-fst`{.Agda} その基礎の集合は `a .fst`{.Agda} である。
<!--/-->

```agda
opaque
  memS : (α : V♯) (oα : IsOrd α) → Mem (Lset α) → S
  memS α oα a = a .fst , memberL α oα a
```

<!--en-->
The read lemma `memS-fst`{.Agda} holds by `refl`{.Agda} inside the block.
<!--zh-->
读回引理 `memS-fst`{.Agda} 在块内成立于 `refl`{.Agda}。
<!--ja-->
読み戻しの補題 `memS-fst`{.Agda} は、ブロックの内部で `refl`{.Agda} により成り立つ。
<!--/-->

```agda
  memS-fst : (α : V♯) (oα : IsOrd α) (a : Mem (Lset α))
           → (memS α oα a) .fst ≡ a .fst
  memS-fst α oα a = refl
```

<!--en-->
**Construction** (`bornS`{.Agda} `bornS-fst`{.Agda} `bornS-birth`{.Agda})

- `bornS`{.Agda} The birth stage of a member `a`{.Agda}, as an element of `S`{.Agda}. This needs that `α`{.Agda} is constructible: the birth stage is a member of `α`{.Agda}, and constructible sets are transitive (`isL-trans`{.Agda}).
- `bornS-fst`{.Agda} Its underlying set is the birth stage `bornOf α oα a`{.Agda}.
- `bornS-birth`{.Agda} It is the birth stage of the packaged member `memS α oα a`{.Agda}.
<!--zh-->
**构造** (`bornS`{.Agda} `bornS-fst`{.Agda} `bornS-birth`{.Agda})

- `bornS`{.Agda} 元素 `a`{.Agda} 的诞生层，作为 `S`{.Agda} 的元素。这需要 `α`{.Agda} 是可构造的：诞生层是 `α`{.Agda} 的元素，而可构造集合是传递的 (`isL-trans`{.Agda})。
- `bornS-fst`{.Agda} 它的[底层]{.gloss}集合是诞生层 `bornOf α oα a`{.Agda}。
- `bornS-birth`{.Agda} 它是打包后的元素 `memS α oα a`{.Agda} 的诞生层。
<!--ja-->
**構成** (`bornS`{.Agda} `bornS-fst`{.Agda} `bornS-birth`{.Agda})

- `bornS`{.Agda} 要素 `a`{.Agda} の誕生段階を `S`{.Agda} の要素としたもの。これには `α`{.Agda} が構成可能であることが要る。誕生段階は `α`{.Agda} の要素であり、構成可能集合は推移的だからである (`isL-trans`{.Agda})。
- `bornS-fst`{.Agda} その基礎の集合は誕生段階 `bornOf α oα a`{.Agda} である。
- `bornS-birth`{.Agda} それはまとめられた要素 `memS α oα a`{.Agda} の誕生段階である。
<!--/-->

```agda
  bornS : (α : V♯) (oα : IsOrd α) → ⟨ isL α ⟩ → Mem (Lset α) → S
  bornS α oα pα a = bornOf α oα a
                  , isL-trans {x = α} {y = bornOf α oα a} (bornMem α oα a) pα
```

<!--en-->
The read lemma for the packaged birth stage is again `refl`{.Agda}.
<!--zh-->
打包后的诞生层的读回引理同样是 `refl`{.Agda}。
<!--ja-->
まとめられた誕生段階の読み戻しの補題も `refl`{.Agda} である。
<!--/-->

```agda
  bornS-fst : (α : V♯) (oα : IsOrd α) (pα : ⟨ isL α ⟩) (a : Mem (Lset α))
            → (bornS α oα pα a) .fst ≡ bornOf α oα a
  bornS-fst α oα pα a = refl
```

<!--en-->
The packaged birth stage is the birth stage of the packaged member, also by `refl`{.Agda}.
<!--zh-->
打包后的诞生层就是打包后的元素的诞生层，这同样是 `refl`{.Agda}。
<!--ja-->
まとめられた誕生段階はまとめられた要素の誕生段階であり、これも `refl`{.Agda} である。
<!--/-->

```agda
  bornS-birth : (α : V♯) (oα : IsOrd α) (pα : ⟨ isL α ⟩) (a : Mem (Lset α))
              → (bornS α oα pα a) .fst
              ≡ birth ((memS α oα a) .fst) ((memS α oα a) .snd)
  bornS-birth α oα pα a = refl
```

<!--en-->
## The comparison inside one birth stage, as a parameter

Two members with the same birth stage `δ`{.Agda} are compared in the step order at `δ`{.Agda}, the order of the new sets by their least names. A formula for this comparison must be able to use the order of the earlier stage `Lset δ`{.Agda}, from which the step order is built. It gets it from the table of the preceding chapter, in which every recorded pair of `δ`{.Agda} with a set `r`{.Agda} has `r`{.Agda} realizing that order. This chapter does not construct such a formula. It takes it as a parameter.

**Definition** (`StpFo`{.Agda}) A candidate for the comparison is a family of formulas `Stp d f u v`{.Agda}, in an environment of any size, with four positions: the birth stage `d`{.Agda}, the table `f`{.Agda}, and the two sets `u`{.Agda} and `v`{.Agda} to be compared.
<!--zh-->
## 固定诞生层内部的比较，作为参数

诞生层同为 `δ`{.Agda} 的两个元素，按 `δ`{.Agda} 处的步进序比较，这是新集合按其最小名字所成的序。描述这一比较的公式必须能使用更早的[层]{.term-ref #stage} `Lset δ`{.Agda} 的序，步进序正是由它构造的。公式从上一章的表得到这条序：表中每个记录的 `δ`{.Agda} 与集合 `r`{.Agda} 的对，都有 `r`{.Agda} 实现这条序。本章并不构造这样的公式，而是把它当作参数。

**定义** (`StpFo`{.Agda}) 比较的候选是一族公式 `Stp d f u v`{.Agda}，处在任意大小的环境中，带有四个位置：诞生层 `d`{.Agda}、表 `f`{.Agda}，以及要比较的两个集合 `u`{.Agda} 与 `v`{.Agda}。
<!--ja-->
## 固定された誕生段階の内部での比較を引数として

誕生段階が同じ `δ`{.Agda} である二つの要素は、`δ`{.Agda} でのステップ順序、すなわち新しい集合を最小の名前で並べた順序で比較される。この比較を記述する論理式は、より前の段階 `Lset δ`{.Agda} の順序を使えなければならない。ステップ順序はそれから作られるからである。論理式はその順序を前章の表から得る。表に記録された `δ`{.Agda} と集合 `r`{.Agda} の対はどれも、`r`{.Agda} がその順序を実現している。本章はそのような論理式を構成せず、引数としてとる。

**定義** (`StpFo`{.Agda}) 比較の候補とは、任意の大きさの環境の中の論理式の族 `Stp d f u v`{.Agda} であり、四つの位置をもつ。誕生段階 `d`{.Agda}、表 `f`{.Agda}、そして比較される二つの集合 `u`{.Agda} と `v`{.Agda} である。
<!--/-->

```agda
StpFo : Type (ℓ-suc ℓ)
StpFo = ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
```

<!--en-->
**Construction** (`StpOut`{.Agda} `StpIn`{.Agda}) The two conditions that make a candidate `Stp`{.Agda} adequate, for reading and for filling.

- `StpOut`{.Agda} A satisfied `Stp d f u v`{.Agda} yields the comparison in the step order.
- `StpIn`{.Agda} A comparison in the step order yields a satisfied `Stp d f u v`{.Agda}.
<!--zh-->
**构造** (`StpOut`{.Agda} `StpIn`{.Agda}) 使候选 `Stp`{.Agda} 充分的两个条件，一个用于读取，一个用于填入。

- `StpOut`{.Agda} 满足的 `Stp d f u v`{.Agda} 给出步进序中的比较。
- `StpIn`{.Agda} 步进序中的比较给出满足的 `Stp d f u v`{.Agda}。
<!--ja-->
**構成** (`StpOut`{.Agda} `StpIn`{.Agda}) 候補 `Stp`{.Agda} を妥当にする二つの条件であり、読み取り用と充填用である。

- `StpOut`{.Agda} 満たされた `Stp d f u v`{.Agda} は、ステップ順序での比較を与える。
- `StpIn`{.Agda} ステップ順序での比較は、満たされた `Stp d f u v`{.Agda} を与える。
<!--/-->

```agda
StpOut StpIn : StpFo → Type (ℓ-suc ℓ)
```

<!--en-->
The reading condition is stated for positions `d`{.Agda}, `f`{.Agda}, `u`{.Agda}, `v`{.Agda} of an environment `γ`{.Agda} in which `d`{.Agda} holds an ordinal `od`{.Agda}. It assumes that the table at `f`{.Agda} is correct at that ordinal: whenever the pair of the ordinal with a set `r`{.Agda} is recorded in the table, `r`{.Agda} realizes the order there.
<!--zh-->
读取条件对环境 `γ`{.Agda} 的位置 `d`{.Agda}、`f`{.Agda}、`u`{.Agda}、`v`{.Agda} 陈述，其中 `d`{.Agda} 保存序数 `od`{.Agda}。它假设 `f`{.Agda} 处的表在该序数处正确：只要该序数与集合 `r`{.Agda} 的对记录在表中，`r`{.Agda} 就在那里实现这条序。
<!--ja-->
読み取りの条件は、環境 `γ`{.Agda} の位置 `d`{.Agda}、`f`{.Agda}、`u`{.Agda}、`v`{.Agda} について述べられ、`d`{.Agda} は順序数 `od`{.Agda} を保持する。`f`{.Agda} の表がその順序数で正しいと仮定する。その順序数と集合 `r`{.Agda} の対が表に記録されているなら、`r`{.Agda} がそこで順序を実現する。
<!--/-->

```agda
StpOut Stp = ∀ {n} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst))
           → ((r : S) → pr ((lookup d γ) .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
              → IsRel ((lookup d γ) .fst) r)
```

<!--en-->
If `γ`{.Agda} satisfies `Stp d f u v`{.Agda}, then `u`{.Agda} precedes `v`{.Agda} in the step order at the ordinal in `d`{.Agda}. The conclusion is a sheaf existential, because a satisfied formula provides this fact only in the weak sense of the sheaf existential.
<!--zh-->
若 `γ`{.Agda} 满足 `Stp d f u v`{.Agda}，则 `u`{.Agda} 在 `d`{.Agda} 处序数的步进序中先于 `v`{.Agda}。结论是层化存在量化，因为满足的公式只在层化存在量化的弱意义上提供这一事实。
<!--ja-->
`γ`{.Agda} が `Stp d f u v`{.Agda} を満たすなら、`u`{.Agda} は `d`{.Agda} の順序数でのステップ順序で `v`{.Agda} に先行する。結論は層化存在量化である。満たされた論理式がこの事実を与えるのは、層化存在量化という弱い意味においてだけだからである。
<!--/-->

```agda
           → ⟨ γ ⊨ Stp d f u v ⟩♯
           → ∥ Under ((lookup d γ) .fst) (stepOrder ((lookup d γ) .fst) od)
                 ((lookup u γ) .fst) ((lookup v γ) .fst) ∥♯[ ℓ ]
```

<!--en-->
The filling condition has the same shape. For a pair of the ordinal at `d`{.Agda} with a set `r`{.Agda} that is recorded in the table, and for which `r`{.Agda} realizes the order,
<!--zh-->
填入条件有同样的形状。对表中记录的、序数在 `d`{.Agda} 处的对，其集合 `r`{.Agda} 实现这条序，
<!--ja-->
充填の条件も同じ形をしている。`d`{.Agda} の順序数と集合 `r`{.Agda} の対が表に記録され、`r`{.Agda} が順序を実現しているとき、
<!--/-->

```agda
StpIn Stp = ∀ {n} (d f u v : Fin n) (γ : Vec S n) (od : IsOrd ((lookup d γ) .fst))
          → (r : S) → pr ((lookup d γ) .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
          → IsRel ((lookup d γ) .fst) r
```

<!--en-->
a comparison of `u`{.Agda} and `v`{.Agda} in the step order at the ordinal in `d`{.Agda} gives satisfaction of `Stp d f u v`{.Agda}.
<!--zh-->
`u`{.Agda} 与 `v`{.Agda} 在 `d`{.Agda} 处序数的步进序中的比较，就给出 `Stp d f u v`{.Agda} 的满足。
<!--ja-->
`u`{.Agda} と `v`{.Agda} の `d`{.Agda} の順序数でのステップ順序での比較は、`Stp d f u v`{.Agda} の充足を与える。
<!--/-->

```agda
          → Under ((lookup d γ) .fst) (stepOrder ((lookup d γ) .fst) od)
              ((lookup u γ) .fst) ((lookup v γ) .fst)
          → ⟨ γ ⊨ Stp d f u v ⟩♯
```

<!--en-->
## The formula for one step of the stage orders

Now the formula that the preceding chapter assumed can be written. By `order-unfold`{.Agda}, a member `a`{.Agda} of a stage precedes a member `b`{.Agda} when the birth stage of `a`{.Agda} is a member of that of `b`{.Agda}, or when the two birth stages are equal and `a`{.Agda} precedes `b`{.Agda} in the step order. The class to be described consists of the Kuratowski pairs of such `a`{.Agda} and `b`{.Agda}. So a formula for it says of an element `z`{.Agda} that there are sets `u`{.Agda} and `v`{.Agda} with `z`{.Agda} their pair, and birth stages `du`{.Agda} and `dv`{.Agda} of them, both below the given bound, such that `du`{.Agda} is a member of `dv`{.Agda}, or `du`{.Agda} equals `dv`{.Agda} and the parameter `Stp`{.Agda} holds. The module `Ordered`{.Agda} builds this formula from the parameter `Stp`{.Agda} and its two conditions, and proves it adequate in the sense that the module `Described`{.Agda} requires. It ends by instantiating `Described`{.Agda}, so that the set `relL`{.Agda} of the preceding chapter is available for every adequate `Stp`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}序一步的公式

现在可以写出上一章所假设的公式了。由 `order-unfold`{.Agda}，[层]{.term-ref #stage}的元素 `a`{.Agda} 先于元素 `b`{.Agda}，当且仅当 `a`{.Agda} 的诞生层是 `b`{.Agda} 的诞生层的元素，或者两个诞生层相等且 `a`{.Agda} 在步进序中先于 `b`{.Agda}。要描述的类由这样的 `a`{.Agda} 与 `b`{.Agda} 的 Kuratowski 有序对组成。所以描述它的公式对元素 `z`{.Agda} 说：存在集合 `u`{.Agda} 与 `v`{.Agda}，使 `z`{.Agda} 是它们的对；存在它们的诞生层 `du`{.Agda} 与 `dv`{.Agda}，二者都低于给定的界集；并且 `du`{.Agda} 是 `dv`{.Agda} 的元素，或者 `du`{.Agda} 等于 `dv`{.Agda} 且参数 `Stp`{.Agda} 成立。模块 `Ordered`{.Agda} 由参数 `Stp`{.Agda} 及其两个条件构造这条公式，并在模块 `Described`{.Agda} 所要求的意义上证明它充分。它最后实例化 `Described`{.Agda}，使上一章的集合 `relL`{.Agda} 对每个充分的 `Stp`{.Agda} 都可用。
<!--ja-->
## 段階順序の一ステップの論理式

前章が仮定した論理式を、ここで書き下せる。`order-unfold`{.Agda} により、段階の要素 `a`{.Agda} が要素 `b`{.Agda} に先行するのは、`a`{.Agda} の誕生段階が `b`{.Agda} の誕生段階の要素であるか、二つの誕生段階が等しく `a`{.Agda} がステップ順序で `b`{.Agda} に先行するときである。記述すべきクラスは、そのような `a`{.Agda} と `b`{.Agda} の Kuratowski 順序対からなる。したがってその論理式は、要素 `z`{.Agda} について次のことを述べる。集合 `u`{.Agda} と `v`{.Agda} が存在して `z`{.Agda} はそれらの対であり、それらの誕生段階 `du`{.Agda} と `dv`{.Agda} が存在してどちらも与えられた界集合の下にあり、`du`{.Agda} が `dv`{.Agda} の要素であるか、`du`{.Agda} が `dv`{.Agda} に等しく引数 `Stp`{.Agda} が成り立つ。モジュール `Ordered`{.Agda} は、この論理式を引数 `Stp`{.Agda} とその二つの条件から作り、モジュール `Described`{.Agda} が要求する意味でそれが妥当であることを証明する。最後に `Described`{.Agda} を具体化し、前章の集合 `relL`{.Agda} が、妥当な `Stp`{.Agda} のすべてに対して使えるようにする。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ordered (Stp : StpFo) (stp-out : StpOut Stp) (stp-in : StpIn Stp) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`OrdBody`{.Agda}) The body of the formula lives under four binders, for the sets `u`{.Agda}, `v`{.Agda} and their birth stages `du`{.Agda}, `dv`{.Agda}, so that its environment is `dv ∷ du ∷ v ∷ u ∷ γ`{.Agda} with the innermost variable first. It takes a term `tb`{.Agda} for the bound and the position `f`{.Agda} of the table in the outer environment.
<!--zh-->
**定义** (`OrdBody`{.Agda}) 公式的主体处在四个约束子之下，分别对应集合 `u`{.Agda}、`v`{.Agda} 及其诞生层 `du`{.Agda}、`dv`{.Agda}，所以它的环境是 `dv ∷ du ∷ v ∷ u ∷ γ`{.Agda}，最内层的变元在最前。它取界集的项 `tb`{.Agda} 和表在外层环境中的位置 `f`{.Agda}。
<!--ja-->
**定義** (`OrdBody`{.Agda}) 論理式の本体は四つの束縛子の下にあり、集合 `u`{.Agda}、`v`{.Agda} とそれらの誕生段階 `du`{.Agda}、`dv`{.Agda} に対応する。したがってその環境は、最も内側の変数を先頭にして `dv ∷ du ∷ v ∷ u ∷ γ`{.Agda} である。本体は、界集合の項 `tb`{.Agda} と、外側の環境での表の位置 `f`{.Agda} をとる。
<!--/-->

```agda
  OrdBody : ∀ {n} → Term S n → Fin n → Formula S (suc (suc (suc (suc n))))
```

<!--en-->
First, `du`{.Agda} and `dv`{.Agda} are the birth stages of `u`{.Agda} and `v`{.Agda}, described by `BirthAt`{.Agda}. Position `suc zero`{.Agda} holds `du`{.Agda}, position `zero`{.Agda} holds `dv`{.Agda}, and `sh3 zero`{.Agda} and `sh2 zero`{.Agda} hold `u`{.Agda} and `v`{.Agda}.
<!--zh-->
首先，`du`{.Agda} 与 `dv`{.Agda} 是 `u`{.Agda} 与 `v`{.Agda} 的诞生层，由 `BirthAt`{.Agda} 描述。位置 `suc zero`{.Agda} 保存 `du`{.Agda}，位置 `zero`{.Agda} 保存 `dv`{.Agda}，而 `sh3 zero`{.Agda} 与 `sh2 zero`{.Agda} 保存 `u`{.Agda} 与 `v`{.Agda}。
<!--ja-->
第一に、`du`{.Agda} と `dv`{.Agda} は `u`{.Agda} と `v`{.Agda} の誕生段階であり、`BirthAt`{.Agda} で記述される。位置 `suc zero`{.Agda} は `du`{.Agda}、位置 `zero`{.Agda} は `dv`{.Agda} を保持し、`sh3 zero`{.Agda} と `sh2 zero`{.Agda} が `u`{.Agda} と `v`{.Agda} を保持する。
<!--/-->

```agda
  OrdBody tb f =
      BirthAt (suc zero) (sh3 zero)
    ∧̇ ( BirthAt zero (sh2 zero)
```

<!--en-->
Second, both birth stages lie below the bound: `du`{.Agda} and `dv`{.Agda} are members of the term `tb`{.Agda}, moved under the four binders by `tm4`{.Agda}.
<!--zh-->
其次，两个诞生层都低于界集：`du`{.Agda} 与 `dv`{.Agda} 是项 `tb`{.Agda} 的元素，而 `tb`{.Agda} 由 `tm4`{.Agda} 移到四个约束子之下。
<!--ja-->
第二に、どちらの誕生段階も界集合の下にある。`du`{.Agda} と `dv`{.Agda} は項 `tb`{.Agda} の要素であり、`tb`{.Agda} は `tm4`{.Agda} で四つの束縛子の下へ移される。
<!--/-->

```agda
      ∧̇ ( (var (suc zero) ∈̇ tm4 tb)
        ∧̇ ( (var zero ∈̇ tm4 tb)
```

<!--en-->
Third, the comparison: `du`{.Agda} is a member of `dv`{.Agda}, or the two are equal and `Stp`{.Agda} holds of the common birth stage `du`{.Agda}, the table `f`{.Agda} moved under four binders by `sh4`{.Agda}, and the sets `u`{.Agda} and `v`{.Agda}.
<!--zh-->
最后是比较：`du`{.Agda} 是 `dv`{.Agda} 的元素，或者二者相等，且 `Stp`{.Agda} 对共同的诞生层 `du`{.Agda}、由 `sh4`{.Agda} 移到四个约束子之下的表 `f`{.Agda}，以及集合 `u`{.Agda} 与 `v`{.Agda} 成立。
<!--ja-->
第三に比較である。`du`{.Agda} が `dv`{.Agda} の要素であるか、二つが等しく、共通の誕生段階 `du`{.Agda}、`sh4`{.Agda} で四つの束縛子の下へ移された表 `f`{.Agda}、集合 `u`{.Agda} と `v`{.Agda} について `Stp`{.Agda} が成り立つ。
<!--/-->

```agda
          ∧̇ ( (var (suc zero) ∈̇ var zero)
            ∨̇ ( (var zero ≐ var (suc zero))
              ∧̇ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ) ) ) ) )
```

<!--en-->
**Definition** (`CondCore`{.Agda}) The core of the step formula, for the element at position `z`{.Agda}, a term `tb`{.Agda} for the bound, and the table at `f`{.Agda}. It says that there are sets `u`{.Agda} and `v`{.Agda} such that the element at `z`{.Agda} is their pair (`prAtL`{.Agda}), and that there are `du`{.Agda} and `dv`{.Agda} satisfying `OrdBody tb f`{.Agda}. The definition is opaque, so that only the proofs that name it in `unfolding`{.Agda} see through it.
<!--zh-->
**定义** (`CondCore`{.Agda}) 步进公式的核心，针对位置 `z`{.Agda} 处的元素、界集的项 `tb`{.Agda} 和 `f`{.Agda} 处的表。它说：存在集合 `u`{.Agda} 与 `v`{.Agda}，使 `z`{.Agda} 处的元素是它们的对 (`prAtL`{.Agda})；并且存在满足 `OrdBody tb f`{.Agda} 的 `du`{.Agda} 与 `dv`{.Agda}。这个定义是不透明的，只有在 `unfolding`{.Agda} 中点名它的证明才能看穿它。
<!--ja-->
**定義** (`CondCore`{.Agda}) ステップの論理式の核であり、位置 `z`{.Agda} の要素、界集合の項 `tb`{.Agda}、`f`{.Agda} の表について与えられる。これは、集合 `u`{.Agda} と `v`{.Agda} が存在して `z`{.Agda} の要素がそれらの対であり (`prAtL`{.Agda})、`OrdBody tb f`{.Agda} を満たす `du`{.Agda} と `dv`{.Agda} が存在することを述べる。この定義は opaque であり、`unfolding`{.Agda} でそれを名指す証明だけがそれを見通せる。
<!--/-->

```agda
  opaque
    CondCore : ∀ {n} → Fin n → Term S n → Fin n → Formula S n
    CondCore z tb f =
      ∃̇ ( ∃̇ ( prAtL (sh2 z) (suc zero) zero ∧̇ ∃̇ (∃̇ (OrdBody tb f)) ) )
```

<!--en-->
The adequacy of `CondCore`{.Agda} is stated for positions `z`{.Agda} and `f`{.Agda}, a term `tb`{.Agda}, and an environment `γ`{.Agda} in which `tb`{.Agda} evaluates to an ordinal `α`{.Agda} and the table at `f`{.Agda} is correct and complete below it. Then satisfaction of `CondCore z tb f`{.Agda} equals relatedness of the element at `z`{.Agda} at `α`{.Agda}. The proof has two directions, and each reads the table through the same small helper.
<!--zh-->
`CondCore`{.Agda} 的充分性对位置 `z`{.Agda} 与 `f`{.Agda}、项 `tb`{.Agda} 以及环境 `γ`{.Agda} 陈述，其中 `tb`{.Agda} 求值为序数 `α`{.Agda}，`f`{.Agda} 处的表在它之下正确而完备。于是 `CondCore z tb f`{.Agda} 的满足等于 `z`{.Agda} 处元素在 `α`{.Agda} 处的相关性。证明有两个方向，每个方向都通过同一个小辅助函数读取表。
<!--ja-->
`CondCore`{.Agda} の妥当性は、位置 `z`{.Agda} と `f`{.Agda}、項 `tb`{.Agda}、環境 `γ`{.Agda} について述べられる。ここで `tb`{.Agda} は順序数 `α`{.Agda} に評価され、`f`{.Agda} の表はその下で正しく完備である。このとき `CondCore z tb f`{.Agda} の充足は、`z`{.Agda} の要素の `α`{.Agda} での関係に等しい。証明には二つの向きがあり、どちらも同じ小さな補助関数を通して表を読む。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (z : Fin n) (tb : Term S n) (f : Fin n) (γ : Vec S n)
           (oα : IsOrd ((⟦ tb ⟧ γ) .fst))
           (vals : Values (lookup f γ) ((⟦ tb ⟧ γ) .fst))
           (ents : Entries (lookup f γ) ((⟦ tb ⟧ γ) .fst)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The bound is the ordinal `α`{.Agda}, the value of the term `tb`{.Agda}.
<!--zh-->
界集是序数 `α`{.Agda}，即项 `tb`{.Agda} 的值。
<!--ja-->
界集合は順序数 `α`{.Agda}、すなわち項 `tb`{.Agda} の値である。
<!--/-->

```agda
    private
      α : V♯
      α = (⟦ tb ⟧ γ) .fst
```

<!--en-->
The shifted term `tm4 tb`{.Agda}, evaluated under four more elements, has the same value as `tb`{.Agda} (`tm4-val`{.Agda}).
<!--zh-->
位移后的项 `tm4 tb`{.Agda} 在多四个元素的环境下求值，与 `tb`{.Agda} 的值相同 (`tm4-val`{.Agda})。
<!--ja-->
ずらした項 `tm4 tb`{.Agda} を四つ多い要素の下で評価しても、`tb`{.Agda} と同じ値になる (`tm4-val`{.Agda})。
<!--/-->

```agda
      shift : (u v du dv : S) → ⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ) ≡ ⟦ tb ⟧ γ
      shift u v du dv = tm4-val tb u v du dv γ
```

<!--en-->
To use the table at an index `d`{.Agda} below `α`{.Agda}, the function `value`{.Agda} reads off a recorded pair. By completeness there merely exists a set `r`{.Agda} whose pair with `d`{.Agda} is recorded, and by correctness `r`{.Agda} realizes the order at `d`{.Agda}. For a null goal `G`{.Agda}, whatever follows from such an `r`{.Agda} follows outright.
<!--zh-->
为了使用表在 `α`{.Agda} 之下的下标 `d`{.Agda} 处的内容，函数 `value`{.Agda} 读出一个被记录的对。由完备性，仅仅存在一个集合 `r`{.Agda}，使它与 `d`{.Agda} 的对被记录；由正确性，`r`{.Agda} 在 `d`{.Agda} 处实现这条序。对零化的目标 `G`{.Agda}，凡是能从这样的 `r`{.Agda} 推出的，就直接成立。
<!--ja-->
表を `α`{.Agda} の下の添字 `d`{.Agda} で使うために、関数 `value`{.Agda} は記録された対を読み出す。完備さにより、`d`{.Agda} との対が記録されている集合 `r`{.Agda} が単に存在し、正しさにより、`r`{.Agda} は `d`{.Agda} で順序を実現する。零化的な目標 `G`{.Agda} については、そのような `r`{.Agda} から従うことは無条件に従う。
<!--/-->

```agda
      value : (d : S) → d .fst ∈ᵗ α → (G : hProp♯ ℓ (ℓ-suc ℓ))
            → ((r : S) → pr (d .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
               → IsRel (d .fst) r → ⟨ G ⟩♯)
            → ⟨ G ⟩♯
```

<!--en-->
The proof eliminates the sheaf existential given by `ents`{.Agda}, and `vals`{.Agda} supplies the realization for the set that appears.
<!--zh-->
证明消去 `ents`{.Agda} 给出的层化存在量化，而 `vals`{.Agda} 为出现的集合提供实现性。
<!--ja-->
証明は `ents`{.Agda} が与える層化存在量化を除去し、現れる集合について `vals`{.Agda} が実現を与える。
<!--/-->

```agda
      value d hd G k = recΩ G
        (λ s → k (s .fst) (s .snd) (vals d (s .fst) hd (s .snd))) (ents d hd)
```

<!--en-->
The type `Deep u v du dv`{.Agda} abbreviates the proofs that the body holds at the environment extended by the four elements.
<!--zh-->
类型 `Deep u v du dv`{.Agda} 缩写主体在扩张了四个元素的环境处成立的证明。
<!--ja-->
型 `Deep u v du dv`{.Agda} は、本体が四つの要素で拡張された環境で成り立つことの証明を略記する。
<!--/-->

```agda
      Deep : (u v du : S) → S → Type (ℓ-suc ℓ)
      Deep u v du dv = ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ OrdBody tb f ⟩♯
```

<!--en-->
**Lemma** (`CondCore-out`{.Agda}) If `γ`{.Agda} satisfies `CondCore z tb f`{.Agda}, then the element at `z`{.Agda} is related at `α`{.Agda}. The proof must unfold the definition, so it sits in an `opaque`{.Agda} block that names `CondCore`{.Agda} in `unfolding`{.Agda}.
<!--zh-->
**引理** (`CondCore-out`{.Agda}) 若 `γ`{.Agda} 满足 `CondCore z tb f`{.Agda}，则 `z`{.Agda} 处的元素在 `α`{.Agda} 处相关。证明必须展开定义，所以它放在一个在 `unfolding`{.Agda} 中点名 `CondCore`{.Agda} 的 `opaque`{.Agda} 块里。
<!--ja-->
**補題** (`CondCore-out`{.Agda}) `γ`{.Agda} が `CondCore z tb f`{.Agda} を満たすなら、`z`{.Agda} の要素は `α`{.Agda} で関係にある。証明は定義を展開しなければならないので、`unfolding`{.Agda} で `CondCore`{.Agda} を名指す `opaque`{.Agda} ブロックに置かれる。
<!--/-->

```agda
    opaque
      unfolding CondCore

      CondCore-out : ⟨ γ ⊨ CondCore z tb f ⟩♯ → ⟨ Related α ((lookup z γ) .fst) ⟩♯
```

<!--en-->
**Proof** The goal `Related`{.Agda} is a truth value, hence null, so `recΩ`{.Agda} eliminates the four nested sheaf existentials in turn: the sets `u`{.Agda} and `v`{.Agda}, then the birth stages `du`{.Agda} and `dv`{.Agda}. The case `atDeep`{.Agda} receives the witnesses, the equation of the pair, and the body.
<!--zh-->
**证明** 目标 `Related`{.Agda} 是真值，因而是零化命题，所以 `recΩ`{.Agda} 依次消去四重嵌套的层化存在量化：先是集合 `u`{.Agda} 与 `v`{.Agda}，再是诞生层 `du`{.Agda} 与 `dv`{.Agda}。情形 `atDeep`{.Agda} 接收这些见证、对的等式以及主体。
<!--ja-->
**証明** 目標 `Related`{.Agda} は真理値で零化命題なので、`recΩ`{.Agda} が四重の層化存在量化を順に除去する。まず集合 `u`{.Agda} と `v`{.Agda}、続いて誕生段階 `du`{.Agda} と `dv`{.Agda} である。場合 `atDeep`{.Agda} は、これらの証人、対の等式、本体を受け取る。
<!--/-->

```agda
      CondCore-out = recΩ Goal λ s →
        recΩ Goal (λ t → recΩ Goal (λ w →
          recΩ Goal (λ x → atDeep (s .fst) (t .fst) (w .fst) (x .fst) (t .snd .fst) (x .snd))
            (w .snd)) (t .snd .snd)) (s .snd)
        where
```

<!--en-->
We name the goal.
<!--zh-->
我们给目标起名。
<!--ja-->
目標に名前を付ける。
<!--/-->

```agda
        Goal : hProp♯ ℓ (ℓ-suc ℓ)
        Goal = Related α ((lookup z γ) .fst)
```

<!--en-->
The case `atDeep`{.Agda} takes the four sets, the proof `hp`{.Agda} that the element at `z`{.Agda} is the pair of `u`{.Agda} and `v`{.Agda}, and the body.
<!--zh-->
情形 `atDeep`{.Agda} 取四个集合、证明 `hp`{.Agda} (`z`{.Agda} 处的元素是 `u`{.Agda} 与 `v`{.Agda} 的对) 以及主体。
<!--ja-->
場合 `atDeep`{.Agda} は、四つの集合、`z`{.Agda} の要素が `u`{.Agda} と `v`{.Agda} の対であることの証明 `hp`{.Agda}、そして本体をとる。
<!--/-->

```agda
        atDeep : (u v du dv : S)
               → ⟨ (v ∷ u ∷ γ) ⊨ prAtL (sh2 z) (suc zero) zero ⟩♯
               → Deep u v du dv → ⟨ Goal ⟩♯
```

<!--en-->
The body is taken apart into its five conjuncts. The first two, `hbu`{.Agda} and `hbv`{.Agda}, say that `du`{.Agda} and `dv`{.Agda} are the birth stages. The next two, `hmu₀`{.Agda} and `hmv₀`{.Agda}, say that they lie below the bound, and `hcmp`{.Agda} is the comparison. The goal is rewritten along the equation of the element at `z`{.Agda} with the pair, and then the comparison is eliminated by `atCase`{.Agda}.
<!--zh-->
主体被拆成五个合取项。前两个 `hbu`{.Agda} 与 `hbv`{.Agda} 说 `du`{.Agda} 与 `dv`{.Agda} 是诞生层；接着的 `hmu₀`{.Agda} 与 `hmv₀`{.Agda} 说它们低于界集；`hcmp`{.Agda} 是比较。目标沿 `z`{.Agda} 处元素与对的等式改写，然后由 `atCase`{.Agda} 消去比较。
<!--ja-->
本体は五つの連言成分に分解される。最初の二つ `hbu`{.Agda} と `hbv`{.Agda} は、`du`{.Agda} と `dv`{.Agda} が誕生段階であることを述べる。次の二つ `hmu₀`{.Agda} と `hmv₀`{.Agda} は、それらが界集合の下にあることを述べ、`hcmp`{.Agda} が比較である。目標は `z`{.Agda} の要素と対の等式に沿って書き換えられ、続いて比較が `atCase`{.Agda} で除去される。
<!--/-->

```agda
        atDeep u v du dv hp (hbu , (hbv , (hmu₀ , (hmv₀ , hcmp)))) =
          subst (λ w → ⟨ Related α w ⟩♯) (sym qz)
            (recΩ (Related α (pr (u .fst) (v .fst))) atCase hcmp)
          where
```

<!--en-->
The equation `qz`{.Agda} identifies the element at `z`{.Agda} with the pair of `u`{.Agda} and `v`{.Agda}, by the adequacy `prAtL-adequate`{.Agda} of the pair formula.
<!--zh-->
等式 `qz`{.Agda} 由对公式的充分性 `prAtL-adequate`{.Agda}，把 `z`{.Agda} 处的元素等同于 `u`{.Agda} 与 `v`{.Agda} 的对。
<!--ja-->
等式 `qz`{.Agda} は、対の論理式の妥当性 `prAtL-adequate`{.Agda} により、`z`{.Agda} の要素を `u`{.Agda} と `v`{.Agda} の対と同一視する。
<!--/-->

```agda
          qz : (lookup z γ) .fst ≡ pr (u .fst) (v .fst)
          qz = subst ⟨_⟩♯ (prAtL-adequate (sh2 z) (suc zero) zero (v ∷ u ∷ γ)) hp
```

<!--en-->
The bound conditions are stated for the shifted term `tm4 tb`{.Agda}; `shift`{.Agda} moves them back to `α`{.Agda}. This gives `hmu`{.Agda} for `du`{.Agda} and `hmv`{.Agda} for `dv`{.Agda}.
<!--zh-->
界集条件是针对位移后的项 `tm4 tb`{.Agda} 陈述的，`shift`{.Agda} 把它们移回 `α`{.Agda}。这给出针对 `du`{.Agda} 的 `hmu`{.Agda} 和针对 `dv`{.Agda} 的 `hmv`{.Agda}。
<!--ja-->
界集合の条件はずらした項 `tm4 tb`{.Agda} について述べられており、`shift`{.Agda} がそれらを `α`{.Agda} に戻す。これにより `du`{.Agda} について `hmu`{.Agda}、`dv`{.Agda} について `hmv`{.Agda} が得られる。
<!--/-->

```agda
          hmu : du .fst ∈ᵗ α
          hmu = subst (λ w → du .fst ∈ᵗ w .fst) (shift u v du dv) hmu₀

          hmv : dv .fst ∈ᵗ α
          hmv = subst (λ w → dv .fst ∈ᵗ w .fst) (shift u v du dv) hmv₀
```

<!--en-->
Members of an ordinal are ordinals (`mem-ord`{.Agda}), so the two birth stages are ordinals.
<!--zh-->
序数的元素是序数 (`mem-ord`{.Agda})，所以两个诞生层都是序数。
<!--ja-->
順序数の要素は順序数なので (`mem-ord`{.Agda})、二つの誕生段階は順序数である。
<!--/-->

```agda
          odu : IsOrd (du .fst)
          odu = mem-ord {A = α} oα (du .fst) hmu

          odv : IsOrd (dv .fst)
          odv = mem-ord {A = α} oα (dv .fst) hmv
```

<!--en-->
Since they are ordinals, `BirthAt-out`{.Agda} turns the birth statements into equations: `du`{.Agda} is the birth stage of `u`{.Agda}, and `dv`{.Agda} is the birth stage of `v`{.Agda}.
<!--zh-->
因为它们是序数，`BirthAt-out`{.Agda} 把诞生层的陈述变成等式：`du`{.Agda} 是 `u`{.Agda} 的诞生层，`dv`{.Agda} 是 `v`{.Agda} 的诞生层。
<!--ja-->
これらは順序数なので、`BirthAt-out`{.Agda} が誕生段階の主張を等式に変える。`du`{.Agda} は `u`{.Agda} の誕生段階であり、`dv`{.Agda} は `v`{.Agda} の誕生段階である。
<!--/-->

```agda
          qu : du .fst ≡ birth (u .fst) (u .snd)
          qu = BirthAt-out (suc zero) (sh3 zero) ((dv ∷ du ∷ v ∷ u ∷ γ)) hbu odu

          qv : dv .fst ≡ birth (v .fst) (v .snd)
          qv = BirthAt-out zero (sh2 zero) ((dv ∷ du ∷ v ∷ u ∷ γ)) hbv odv
```

<!--en-->
The set `u`{.Agda} is a member of the stage `Lset α`{.Agda}: its birth stage `du`{.Agda} is a member of `α`{.Agda}, and `bornIn`{.Agda} gives the membership. The pair `a`{.Agda} packages `u`{.Agda} with this proof.
<!--zh-->
集合 `u`{.Agda} 是[层]{.term-ref #stage} `Lset α`{.Agda} 的元素：它的诞生层 `du`{.Agda} 是 `α`{.Agda} 的元素，`bornIn`{.Agda} 给出成员关系。对 `a`{.Agda} 把 `u`{.Agda} 与这个证明打包在一起。
<!--ja-->
集合 `u`{.Agda} は段階 `Lset α`{.Agda} の要素である。その誕生段階 `du`{.Agda} が `α`{.Agda} の要素であり、`bornIn`{.Agda} が所属を与える。組 `a`{.Agda} は `u`{.Agda} をこの証明とまとめる。
<!--/-->

```agda
          a : Mem (Lset α)
          a = u .fst , bornIn α oα (u .fst) (u .snd)
                (subst (λ w → w ∈ᵗ α) qu hmu)
```

<!--en-->
The same holds for `v`{.Agda}, which gives the member `c`{.Agda}.
<!--zh-->
`v`{.Agda} 同样如此，由此得到元素 `c`{.Agda}。
<!--ja-->
`v`{.Agda} についても同様で、要素 `c`{.Agda} が得られる。
<!--/-->

```agda
          c : Mem (Lset α)
          c = v .fst , bornIn α oα (v .fst) (v .snd)
                (subst (λ w → w ∈ᵗ α) qv hmv)
```

<!--en-->
The birth stage of the packaged member, computed with its own constructibility proof, agrees with the stored one. The birth stage does not depend on the proof of constructibility (`birth-proof`{.Agda}), and `qu`{.Agda} and `qv`{.Agda} supply the rest. So `bornOf α oα a`{.Agda} equals `du`{.Agda} and `bornOf α oα c`{.Agda} equals `dv`{.Agda}.
<!--zh-->
打包后的元素的诞生层，用它自己的可构造性证明算出，与所存储的诞生层一致。诞生层不依赖于可构造性的证明 (`birth-proof`{.Agda})，其余由 `qu`{.Agda} 与 `qv`{.Agda} 给出。所以 `bornOf α oα a`{.Agda} 等于 `du`{.Agda}，`bornOf α oα c`{.Agda} 等于 `dv`{.Agda}。
<!--ja-->
まとめられた要素の誕生段階を、それ自身の構成可能性の証明で計算すると、保存されているものと一致する。誕生段階は構成可能性の証明に依存せず (`birth-proof`{.Agda})、残りは `qu`{.Agda} と `qv`{.Agda} が与える。したがって `bornOf α oα a`{.Agda} は `du`{.Agda} に等しく、`bornOf α oα c`{.Agda} は `dv`{.Agda} に等しい。
<!--/-->

```agda
          qa : bornOf α oα a ≡ du .fst
          qa = birth-proof (u .fst) (memberL α oα a) (u .snd) ∙ sym qu

          qc : bornOf α oα c ≡ dv .fst
          qc = birth-proof (v .fst) (memberL α oα c) (v .snd) ∙ sym qv
```

<!--en-->
By `related-in`{.Agda}, a comparison of `a`{.Agda} and `c`{.Agda} in the order of the stage gives relatedness of their pair.
<!--zh-->
由 `related-in`{.Agda}，`a`{.Agda} 与 `c`{.Agda} 在该[层]{.term-ref #stage}的序中的比较，给出它们的对的相关性。
<!--ja-->
`related-in`{.Agda} により、段階の順序での `a`{.Agda} と `c`{.Agda} の比較は、それらの対の関係を与える。
<!--/-->

```agda
          fill : relOf (orderAt α oα) a c → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
          fill = related-in α oα a c
```

<!--en-->
It remains to produce such a comparison from the comparison part of the body, by cases on its disjunction.
<!--zh-->
剩下要由主体的比较部分，通过对其析取分情形，造出这样的比较。
<!--ja-->
残るのは、本体の比較の部分から、その選言による場合分けでそのような比較を作ることである。
<!--/-->

```agda
          atCase : (du .fst ∈ᵗ dv .fst)
                 ⊎ ( (dv .fst ≡ du .fst)
                   × ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ⟩♯ )
                 → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
```

<!--en-->
In the first case `du`{.Agda} is a member of `dv`{.Agda}. Rewriting along `qa`{.Agda} and `qc`{.Agda}, the birth stage of `a`{.Agda} is a member of that of `c`{.Agda}. This is the first alternative of `order-unfold`{.Agda}; reading the equation backwards turns it into the comparison, and `fill`{.Agda} finishes.
<!--zh-->
在第一种情形，`du`{.Agda} 是 `dv`{.Agda} 的元素。沿 `qa`{.Agda} 与 `qc`{.Agda} 改写，`a`{.Agda} 的诞生层是 `c`{.Agda} 的诞生层的元素。这是 `order-unfold`{.Agda} 的第一种可能；把等式反过来读，它就变成比较，`fill`{.Agda} 收尾。
<!--ja-->
最初の場合、`du`{.Agda} は `dv`{.Agda} の要素である。`qa`{.Agda} と `qc`{.Agda} に沿って書き換えると、`a`{.Agda} の誕生段階は `c`{.Agda} の誕生段階の要素になる。これは `order-unfold`{.Agda} の一つ目の場合であり、等式を逆向きに読めばそれが比較になって、`fill`{.Agda} が仕上げる。
<!--/-->

```agda
          atCase (inl h) = fill (transport (sym (order-unfold α oα a c))
            ∣ inl (subst2 (λ p q → p ∈ᵗ q) (sym qa) (sym qc) h) ∣♯)
```

<!--en-->
In the second case `dv`{.Agda} equals `du`{.Agda} and `Stp`{.Agda} holds. The reading condition `stp-out`{.Agda} applies at the ordinal `du`{.Agda}, with the correctness of the table at `du`{.Agda} supplied by `vals`{.Agda}. It yields, as a sheaf existential, that `u`{.Agda} precedes `v`{.Agda} in the step order, and `atUnder`{.Agda} uses this.
<!--zh-->
在第二种情形，`dv`{.Agda} 等于 `du`{.Agda}，且 `Stp`{.Agda} 成立。读取条件 `stp-out`{.Agda} 在序数 `du`{.Agda} 处适用，表在 `du`{.Agda} 处的正确性由 `vals`{.Agda} 提供。它以层化存在量化的形式给出 `u`{.Agda} 在步进序中先于 `v`{.Agda}，`atUnder`{.Agda} 使用这一点。
<!--ja-->
二番目の場合、`dv`{.Agda} は `du`{.Agda} に等しく、`Stp`{.Agda} が成り立つ。読み取りの条件 `stp-out`{.Agda} が順序数 `du`{.Agda} で適用され、`du`{.Agda} での表の正しさは `vals`{.Agda} が与える。これは、`u`{.Agda} が `v`{.Agda} にステップ順序で先行することを層化存在量化の形で与え、`atUnder`{.Agda} がそれを使う。
<!--/-->

```agda
          atCase (inr (e , hs)) = recΩ (Related α (pr (u .fst) (v .fst))) atUnder
            (stp-out (suc zero) (sh4 f) (sh3 zero) (sh2 zero)
              ((dv ∷ du ∷ v ∷ u ∷ γ)) odu (λ r hr → vals du r hmu hr) hs)
            where
```

<!--en-->
The case `atUnder`{.Agda} receives the comparison in the step order at `du`{.Agda}.
<!--zh-->
情形 `atUnder`{.Agda} 接收 `du`{.Agda} 处步进序中的比较。
<!--ja-->
場合 `atUnder`{.Agda} は `du`{.Agda} でのステップ順序での比較を受け取る。
<!--/-->

```agda
            atUnder : Under (du .fst) (stepOrder (du .fst) odu) (u .fst) (v .fst)
                    → ⟨ Related α (pr (u .fst) (v .fst)) ⟩♯
```

<!--en-->
The second alternative of `order-unfold`{.Agda} asks for the equality of the birth stages, which is `qc ∙ e ∙ sym qa`{.Agda}, and for the comparison in the step order at the birth stage of `a`{.Agda}. The lemma `stepMoved`{.Agda} moves the given comparison along `qa`{.Agda}, with the certificate for the ordinal supplied by `mem-ord`{.Agda}.
<!--zh-->
`order-unfold`{.Agda} 的第二种可能要求诞生层相等，这就是 `qc ∙ e ∙ sym qa`{.Agda}；还要求 `a`{.Agda} 的诞生层处步进序中的比较。引理 `stepMoved`{.Agda} 沿 `qa`{.Agda} 移动给定的比较，序数的证书由 `mem-ord`{.Agda} 提供。
<!--ja-->
`order-unfold`{.Agda} の二つ目の場合は、誕生段階の等しさ、すなわち `qc ∙ e ∙ sym qa`{.Agda} と、`a`{.Agda} の誕生段階でのステップ順序での比較を求める。補題 `stepMoved`{.Agda} が与えられた比較を `qa`{.Agda} に沿って移し、順序数の証明書は `mem-ord`{.Agda} が与える。
<!--/-->

```agda
            atUnder und = fill (transport (sym (order-unfold α oα a c))
              ∣ inr (qc ∙ e ∙ sym qa
                , stepMoved (du .fst) (bornOf α oα a) (sym qa) odu
                    (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a))
                    (u .fst) (v .fst) und) ∣♯)
```

<!--en-->
**Lemma** (`CondCore-in`{.Agda}) Conversely, relatedness of the element at `z`{.Agda} at `α`{.Agda} gives satisfaction of `CondCore z tb f`{.Agda}.
<!--zh-->
**引理** (`CondCore-in`{.Agda}) 反过来，`z`{.Agda} 处元素在 `α`{.Agda} 处的相关性，给出 `CondCore z tb f`{.Agda} 的满足。
<!--ja-->
**補題** (`CondCore-in`{.Agda}) 逆に、`z`{.Agda} の要素の `α`{.Agda} での関係は、`CondCore z tb f`{.Agda} の充足を与える。
<!--/-->

```agda
      CondCore-in : ⟨ Related α ((lookup z γ) .fst) ⟩♯ → ⟨ γ ⊨ CondCore z tb f ⟩♯
```

<!--en-->
**Proof** Relatedness is taken apart by `related-elim`{.Agda}, into the null goal of satisfying `CondCore z tb f`{.Agda}. The case `atRel`{.Agda} receives the certificate `o`{.Agda}, the members `a`{.Agda} and `c`{.Agda} of the stage, the equation `q`{.Agda} of the element at `z`{.Agda} with their pair, and the comparison `hord`{.Agda}. We must exhibit the four witnesses of the formula.
<!--zh-->
**证明** 相关性由 `related-elim`{.Agda} 拆开，目标是满足 `CondCore z tb f`{.Agda}，这是零化命题。情形 `atRel`{.Agda} 接收证书 `o`{.Agda}、[层]{.term-ref #stage}的元素 `a`{.Agda} 与 `c`{.Agda}、`z`{.Agda} 处元素与它们的对的等式 `q`{.Agda}，以及比较 `hord`{.Agda}。我们必须给出公式的四个见证。
<!--ja-->
**証明** 関係は `related-elim`{.Agda} で分解され、目標 `CondCore z tb f`{.Agda} の充足は零化命題である。場合 `atRel`{.Agda} は、証明書 `o`{.Agda}、段階の要素 `a`{.Agda} と `c`{.Agda}、`z`{.Agda} の要素とそれらの対の等式 `q`{.Agda}、そして比較 `hord`{.Agda} を受け取る。論理式の四つの証人を示さなければならない。
<!--/-->

```agda
      CondCore-in = related-elim α ((lookup z γ) .fst) (γ ⊨ CondCore z tb f) atRel
        where
```

<!--en-->
The case receives these data.
<!--zh-->
该情形接收这些数据。
<!--ja-->
この場合はこれらのデータを受け取る。
<!--/-->

```agda
        atRel : (o : IsOrd α) (a c : Mem (Lset α))
              → (lookup z γ) .fst ≡ pr (a .fst) (c .fst)
              → ⟨ Ordering α o a c ⟩♯ → ⟨ γ ⊨ CondCore z tb f ⟩♯
```

<!--en-->
We read the table at the birth stage of `a`{.Agda} with `value`{.Agda}. It provides a set `r`{.Agda} recorded at that stage that realizes the order there, which is what `Stp`{.Agda} will need. The function `atValue`{.Agda} then assembles the witnesses.
<!--zh-->
我们用 `value`{.Agda} 在 `a`{.Agda} 的诞生层处读取表。它提供一个在该[层]{.term-ref #stage}处被记录、并在那里实现这条序的集合 `r`{.Agda}，这正是 `Stp`{.Agda} 所需要的。函数 `atValue`{.Agda} 随后组装见证。
<!--ja-->
`value`{.Agda} で表を `a`{.Agda} の誕生段階で読む。それは、その段階で記録され、そこで順序を実現する集合 `r`{.Agda} を与え、これが `Stp`{.Agda} の必要とするものである。続いて関数 `atValue`{.Agda} が証人を組み立てる。
<!--/-->

```agda
        atRel o a c q hord =
          value (bornS α oα pα a) hmu (γ ⊨ CondCore z tb f) atValue
          where
```

<!--en-->
Constructibility of `α`{.Agda} is part of the value of the bound term.
<!--zh-->
`α`{.Agda} 的可构造性是界集的项的值的一部分。
<!--ja-->
`α`{.Agda} の構成可能性は、界集合の項の値の一部である。
<!--/-->

```agda
          pα : ⟨ isL α ⟩
          pα = (⟦ tb ⟧ γ) .snd
```

<!--en-->
The witnesses are the packaged members `u`{.Agda} and `v`{.Agda}, and their packaged birth stages `du`{.Agda} and `dv`{.Agda}.
<!--zh-->
见证是打包后的元素 `u`{.Agda} 与 `v`{.Agda}，以及它们打包后的诞生层 `du`{.Agda} 与 `dv`{.Agda}。
<!--ja-->
証人は、まとめられた要素 `u`{.Agda} と `v`{.Agda}、およびそれらのまとめられた誕生段階 `du`{.Agda} と `dv`{.Agda} である。
<!--/-->

```agda
          u v du dv : S
          u = memS α oα a
          v = memS α oα c
          du = bornS α oα pα a
          dv = bornS α oα pα c
```

<!--en-->
The birth stage of `a`{.Agda} is a member of `α`{.Agda} (`bornMem`{.Agda}). The equation `bornS-fst`{.Agda} moves between the packaged and the plain set.
<!--zh-->
`a`{.Agda} 的诞生层是 `α`{.Agda} 的元素 (`bornMem`{.Agda})。等式 `bornS-fst`{.Agda} 在打包后的集合与普通集合之间转换。
<!--ja-->
`a`{.Agda} の誕生段階は `α`{.Agda} の要素である (`bornMem`{.Agda})。等式 `bornS-fst`{.Agda} が、まとめられた集合とふつうの集合の間を移す。
<!--/-->

```agda
          hmu : du .fst ∈ᵗ α
          hmu = subst (λ w → w ∈ᵗ α) (sym (bornS-fst α oα pα a))
            (bornMem α oα a)
```

<!--en-->
The same holds for the birth stage of `c`{.Agda}.
<!--zh-->
`c`{.Agda} 的诞生层同样如此。
<!--ja-->
`c`{.Agda} の誕生段階についても同様である。
<!--/-->

```agda
          hmv : dv .fst ∈ᵗ α
          hmv = subst (λ w → w ∈ᵗ α) (sym (bornS-fst α oα pα c))
            (bornMem α oα c)
```

<!--en-->
Members of an ordinal are ordinals, so the two packaged birth stages are ordinals, as in the other direction.
<!--zh-->
序数的元素是序数，所以两个打包后的诞生层是序数，与另一个方向相同。
<!--ja-->
順序数の要素は順序数なので、二つのまとめられた誕生段階は、逆向きの場合と同様に順序数である。
<!--/-->

```agda
          odu : IsOrd (du .fst)
          odu = mem-ord {A = α} oα (du .fst) hmu

          odv : IsOrd (dv .fst)
          odv = mem-ord {A = α} oα (dv .fst) hmv
```

<!--en-->
From the comparison `hord`{.Agda}, the unfolding gives the comparison in its unfolded form `cmp`{.Agda}. First the certificate `o`{.Agda} is replaced by `oα`{.Agda}, because being an ordinal is a proposition, and `strict`{.Agda} reads the comparison. The unfolding `order-unfold`{.Agda} then turns it into the sheaf existential of the sum.
<!--zh-->
由比较 `hord`{.Agda}，展开给出其展开形式 `cmp`{.Agda}。首先把证书 `o`{.Agda} 换成 `oα`{.Agda}，因为是序数是命题，`strict`{.Agda} 读出比较；然后展开 `order-unfold`{.Agda} 把它变成和的层化存在量化。
<!--ja-->
比較 `hord`{.Agda} から、展開は展開された形の比較 `cmp`{.Agda} を与える。まず、順序数であることが命題なので証明書 `o`{.Agda} を `oα`{.Agda} に置き換え、`strict`{.Agda} が比較を読む。続いて展開 `order-unfold`{.Agda} がそれを和の層化存在量化に変える。
<!--/-->

```agda
          cmp : ∥ ( (bornOf α oα a ∈ᵗ bornOf α oα c)
                  ⊎ ( (bornOf α oα c ≡ bornOf α oα a)
                    × Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                        (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                        (a .fst) (c .fst) ) ) ∥♯[ ℓ ]
```

<!--en-->
The proof transports `strict`{.Agda} of `hord`{.Agda} along the unfolding, after replacing `o`{.Agda} by `oα`{.Agda} by propositionality of the ordinal certificate.
<!--zh-->
证明沿展开传输 `hord`{.Agda} 的 `strict`{.Agda}，之前先用序数证书的命题性把 `o`{.Agda} 换成 `oα`{.Agda}。
<!--ja-->
証明は、順序数の証明書の命題性で `o`{.Agda} を `oα`{.Agda} に置き換えたうえで、`hord`{.Agda} の `strict`{.Agda} を展開に沿って輸送する。
<!--/-->

```agda
          cmp = transport (order-unfold α oα a c)
            (strict α oα a c (subst (λ o' → ⟨ Ordering α o' a c ⟩♯)
              (isPropIsOrd α o oα) hord))
```

<!--en-->
The first conjunct of the body is the pair equation. By `prAtL-adequate`{.Agda} it is the equation `q`{.Agda}, with the underlying sets of the packaged members identified with those of `a`{.Agda} and `c`{.Agda} through `memS-fst`{.Agda}.
<!--zh-->
主体的第一个合取项是对的等式。由 `prAtL-adequate`{.Agda}，它就是等式 `q`{.Agda}，打包后的元素的[底层]{.gloss}集合经 `memS-fst`{.Agda} 与 `a`{.Agda}、`c`{.Agda} 的[底层]{.gloss}集合等同。
<!--ja-->
本体の第一の連言成分は対の等式である。`prAtL-adequate`{.Agda} により、それは等式 `q`{.Agda} であり、まとめられた要素の基礎の集合は `memS-fst`{.Agda} を通して `a`{.Agda} と `c`{.Agda} のものと同一視される。
<!--/-->

```agda
          hp : ⟨ (v ∷ u ∷ γ) ⊨ prAtL (sh2 z) (suc zero) zero ⟩♯
          hp = subst ⟨_⟩♯
            (sym (prAtL-adequate (sh2 z) (suc zero) zero (v ∷ u ∷ γ)))
            (q ∙ cong₂ pr (sym (memS-fst α oα a)) (sym (memS-fst α oα c)))
```

<!--en-->
The birth statements for the packaged members follow from `BirthAt-in`{.Agda}. The packaged birth stage is the birth stage of the packaged member (`bornS-birth`{.Agda}), and `odu`{.Agda} is its ordinal certificate. This is the statement for `u`{.Agda}.
<!--zh-->
打包后的元素的诞生层陈述由 `BirthAt-in`{.Agda} 给出。打包后的诞生层就是打包后的元素的诞生层 (`bornS-birth`{.Agda})，`odu`{.Agda} 是它的序数证书。这是针对 `u`{.Agda} 的陈述。
<!--ja-->
まとめられた要素の誕生段階の主張は `BirthAt-in`{.Agda} から従う。まとめられた誕生段階はまとめられた要素の誕生段階であり (`bornS-birth`{.Agda})、`odu`{.Agda} がその順序数の証明書である。これは `u`{.Agda} についての主張である。
<!--/-->

```agda
          hbu : ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ BirthAt (suc zero) (sh3 zero) ⟩♯
          hbu = BirthAt-in (suc zero) (sh3 zero) (dv ∷ du ∷ v ∷ u ∷ γ) odu
            (bornS-birth α oα pα a)
```

<!--en-->
The statement for `v`{.Agda} is the same, with `odv`{.Agda}.
<!--zh-->
针对 `v`{.Agda} 的陈述相同，用 `odv`{.Agda}。
<!--ja-->
`v`{.Agda} についての主張も同じで、`odv`{.Agda} を使う。
<!--/-->

```agda
          hbv : ⟨ (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ BirthAt zero (sh2 zero) ⟩♯
          hbv = BirthAt-in zero (sh2 zero) (dv ∷ du ∷ v ∷ u ∷ γ) odv
            (bornS-birth α oα pα c)
```

<!--en-->
The comparison in `cmp`{.Agda} is in the step order at the plain birth stage of `a`{.Agda}, between the plain sets. The body needs it at `du`{.Agda}, between `u`{.Agda} and `v`{.Agda}. The function `moved`{.Agda} transports it, by `stepMoved`{.Agda} along the equation `bornS-fst`{.Agda}, and by rewriting the endpoints along `memS-fst`{.Agda}.
<!--zh-->
`cmp`{.Agda} 中的比较，是在 `a`{.Agda} 的普通诞生层处、普通集合之间的步进序中。主体则需要它在 `du`{.Agda} 处、在 `u`{.Agda} 与 `v`{.Agda} 之间。函数 `moved`{.Agda} 来传输它：沿等式 `bornS-fst`{.Agda} 用 `stepMoved`{.Agda}，并沿 `memS-fst`{.Agda} 改写端点。
<!--ja-->
`cmp`{.Agda} の比較は、`a`{.Agda} のふつうの誕生段階でのステップ順序での、ふつうの集合の間の比較である。本体はそれを `du`{.Agda} で、`u`{.Agda} と `v`{.Agda} の間について必要とする。関数 `moved`{.Agda} は、等式 `bornS-fst`{.Agda} に沿って `stepMoved`{.Agda} を使い、端点を `memS-fst`{.Agda} に沿って書き換えることで、それを輸送する。
<!--/-->

```agda
          moved : Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                    (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                    (a .fst) (c .fst)
                → Under (du .fst) (stepOrder (du .fst) odu) (u .fst) (v .fst)
```

<!--en-->
The transport first applies `stepMoved`{.Agda} to the birth stages, with the equation `bornS-fst`{.Agda}, and then rewrites the endpoints.
<!--zh-->
传输先对诞生层用 `stepMoved`{.Agda}，配合等式 `bornS-fst`{.Agda}，再改写端点。
<!--ja-->
輸送は、まず誕生段階に等式 `bornS-fst`{.Agda} とともに `stepMoved`{.Agda} を適用し、続いて端点を書き換える。
<!--/-->

```agda
          moved und = subst2 (λ p r → Under (du .fst) (stepOrder (du .fst) odu) p r)
            (sym (memS-fst α oα a)) (sym (memS-fst α oα c))
            (stepMoved (bornOf α oα a) (du .fst) (sym (bornS-fst α oα pα a))
              (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)) odu
              (a .fst) (c .fst) und)
```

<!--en-->
The function `atValue`{.Agda} is given the set `r`{.Agda} found by `value`{.Agda}: its pair with the birth stage of `a`{.Agda} is recorded in the table, and it realizes the order there.
<!--zh-->
函数 `atValue`{.Agda} 得到 `value`{.Agda} 找到的集合 `r`{.Agda}：它与 `a`{.Agda} 的诞生层的对记录在表中，并在那里实现这条序。
<!--ja-->
関数 `atValue`{.Agda} は、`value`{.Agda} が見つけた集合 `r`{.Agda} を受け取る。それと `a`{.Agda} の誕生段階の対は表に記録されており、そこで順序を実現する。
<!--/-->

```agda
          atValue : (r : S) → pr (du .fst) (r .fst) ∈ᵗ (lookup f γ) .fst
                  → IsRel (du .fst) r → ⟨ γ ⊨ CondCore z tb f ⟩♯
```

<!--en-->
The witnesses are `u`{.Agda}, `v`{.Agda}, `du`{.Agda}, `dv`{.Agda}, and the proofs `hp`{.Agda}, `hbu`{.Agda}, `hbv`{.Agda}, the two bound conditions, and the comparison `side`{.Agda}.
<!--zh-->
见证是 `u`{.Agda}、`v`{.Agda}、`du`{.Agda}、`dv`{.Agda}，以及证明 `hp`{.Agda}、`hbu`{.Agda}、`hbv`{.Agda}、两个界集条件和比较 `side`{.Agda}。
<!--ja-->
証人は `u`{.Agda}、`v`{.Agda}、`du`{.Agda}、`dv`{.Agda} であり、証明 `hp`{.Agda}、`hbu`{.Agda}、`hbv`{.Agda}、二つの界集合の条件、そして比較 `side`{.Agda} が添えられる。
<!--/-->

```agda
          atValue r hr hrel = ∣ u , ∣ v , (hp , ∣ du , ∣ dv
            , (hbu , (hbv , (hmu₀ , (hmv₀ , side)))) ∣♯ ∣♯) ∣♯ ∣♯
            where
```

<!--en-->
The bound conditions are stated for the shifted term, so `shift`{.Agda} moves them in the direction opposite to the one used in `CondCore-out`{.Agda}.
<!--zh-->
界集条件是针对位移后的项陈述的，所以 `shift`{.Agda} 把它们朝与 `CondCore-out`{.Agda} 中相反的方向移动。
<!--ja-->
界集合の条件はずらした項について述べられるので、`shift`{.Agda} は、`CondCore-out`{.Agda} で使った向きとは逆向きにそれらを移す。
<!--/-->

```agda
            hmu₀ : du .fst ∈ᵗ (⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ)) .fst
            hmu₀ = subst (λ w → du .fst ∈ᵗ w .fst) (sym (shift u v du dv)) hmu

            hmv₀ : dv .fst ∈ᵗ (⟦ tm4 tb ⟧ (dv ∷ du ∷ v ∷ u ∷ γ)) .fst
            hmv₀ = subst (λ w → dv .fst ∈ᵗ w .fst) (sym (shift u v du dv)) hmv
```

<!--en-->
The comparison part of the body, at the extended environment, is abbreviated `Cmp`{.Agda}.
<!--zh-->
主体的比较部分在扩张后的环境处，缩写为 `Cmp`{.Agda}。
<!--ja-->
拡張された環境での本体の比較の部分を `Cmp`{.Agda} と略記する。
<!--/-->

```agda
            Cmp : hProp♯ ℓ (ℓ-suc ℓ)
            Cmp = (dv ∷ du ∷ v ∷ u ∷ γ) ⊨ ( (var (suc zero) ∈̇ var zero)
                     ∨̇ ( (var zero ≐ var (suc zero))
                       ∧̇ Stp (suc zero) (sh4 f) (sh3 zero) (sh2 zero) ) )
```

<!--en-->
We prove `Cmp`{.Agda} from the unfolded comparison `cmp`{.Agda}, which is a sum. The assumption is one of the two alternatives.
<!--zh-->
我们由展开后的比较 `cmp`{.Agda} 证明 `Cmp`{.Agda}，它是一个和。假设是两种可能之一。
<!--ja-->
展開された比較 `cmp`{.Agda} から `Cmp`{.Agda} を証明する。これは和であり、仮定は二つの場合のどちらかである。
<!--/-->

```agda
            atCmp : ( (bornOf α oα a ∈ᵗ bornOf α oα c)
                    ⊎ ( (bornOf α oα c ≡ bornOf α oα a)
                      × Under (bornOf α oα a) (stepOrder (bornOf α oα a)
                          (mem-ord {A = α} oα (bornOf α oα a) (bornMem α oα a)))
                          (a .fst) (c .fst) ) )
```

<!--en-->
The goal is `Cmp`{.Agda}.
<!--zh-->
目标是 `Cmp`{.Agda}。
<!--ja-->
目標は `Cmp`{.Agda} である。
<!--/-->

```agda
                  → ⟨ Cmp ⟩♯
```

<!--en-->
In the first alternative the birth stage of `a`{.Agda} is a member of that of `c`{.Agda}. We move this to the packaged birth stages by `bornS-fst`{.Agda}, which gives the first disjunct of `Cmp`{.Agda}.
<!--zh-->
在第一种可能中，`a`{.Agda} 的诞生层是 `c`{.Agda} 的诞生层的元素。我们用 `bornS-fst`{.Agda} 把它移到打包后的诞生层，这给出 `Cmp`{.Agda} 的第一个析取项。
<!--ja-->
一つ目の場合、`a`{.Agda} の誕生段階は `c`{.Agda} の誕生段階の要素である。これを `bornS-fst`{.Agda} でまとめられた誕生段階へ移すと、`Cmp`{.Agda} の第一の選言成分が得られる。
<!--/-->

```agda
            atCmp (inl h) = ∣ inl (subst2 (λ p q → p ∈ᵗ q)
              (sym (bornS-fst α oα pα a)) (sym (bornS-fst α oα pα c)) h) ∣♯
```

<!--en-->
In the second alternative the birth stages are equal, which gives the equation of the second disjunct. The filling condition `stp-in`{.Agda} then applies at the birth stage `du`{.Agda}, with the recorded pair and the realization `hr`{.Agda}, `hrel`{.Agda} found by `value`{.Agda}, and the moved comparison `moved und`{.Agda}. It gives satisfaction of `Stp`{.Agda}.
<!--zh-->
在第二种可能中，诞生层相等，这给出第二个析取项中的等式。填入条件 `stp-in`{.Agda} 随后在诞生层 `du`{.Agda} 处适用，所用的是 `value`{.Agda} 找到的被记录的对和实现性 `hr`{.Agda}、`hrel`{.Agda}，以及移动后的比较 `moved und`{.Agda}。它给出 `Stp`{.Agda} 的满足。
<!--ja-->
二つ目の場合、誕生段階は等しく、これが第二の選言成分の等式を与える。続いて充填の条件 `stp-in`{.Agda} が誕生段階 `du`{.Agda} で適用される。用いるのは、`value`{.Agda} が見つけた記録された対と実現 `hr`{.Agda}、`hrel`{.Agda}、そして移された比較 `moved und`{.Agda} であり、`Stp`{.Agda} の充足を与える。
<!--/-->

```agda
            atCmp (inr (e , und)) = ∣ inr
              ( bornS-fst α oα pα c ∙ e ∙ sym (bornS-fst α oα pα a)
              , stp-in (suc zero) (sh4 f) (sh3 zero) (sh2 zero)
                  (dv ∷ du ∷ v ∷ u ∷ γ) odu r hr hrel (moved und) ) ∣♯
```

<!--en-->
Eliminating `cmp`{.Agda} with `atCmp`{.Agda} is legitimate because `Cmp`{.Agda} is a truth value, hence null. This gives the comparison part of the body.
<!--zh-->
用 `atCmp`{.Agda} 消去 `cmp`{.Agda} 是合法的，因为 `Cmp`{.Agda} 是真值，因而是零化命题。这给出主体的比较部分。
<!--ja-->
`Cmp`{.Agda} が真理値で零化命題なので、`cmp`{.Agda} を `atCmp`{.Agda} で除去することは正当である。これが本体の比較の部分を与える。
<!--/-->

```agda
            side : ⟨ Cmp ⟩♯
            side = recΩ Cmp atCmp cmp
```

<!--en-->
**Theorem** (`CondCore-spec`{.Agda}) Satisfaction of `CondCore z tb f`{.Agda} equals relatedness of the element at `z`{.Agda} at `α`{.Agda}. The two truth values imply each other, by `CondCore-out`{.Agda} and `CondCore-in`{.Agda}, which is what `hProp♯≡`{.Agda} asks for.
<!--zh-->
**定理** (`CondCore-spec`{.Agda}) `CondCore z tb f`{.Agda} 的满足等于 `z`{.Agda} 处元素在 `α`{.Agda} 处的相关性。由 `CondCore-out`{.Agda} 与 `CondCore-in`{.Agda}，两个真值互相蕴涵，这正是 `hProp♯≡`{.Agda} 所要求的。
<!--ja-->
**定理** (`CondCore-spec`{.Agda}) `CondCore z tb f`{.Agda} の充足は、`z`{.Agda} の要素の `α`{.Agda} での関係に等しい。`CondCore-out`{.Agda} と `CondCore-in`{.Agda} により二つの真理値は互いを含意し、これが `hProp♯≡`{.Agda} の求めるものである。
<!--/-->

```agda
      CondCore-spec : (γ ⊨ CondCore z tb f) ≡ Related α ((lookup z γ) .fst)
      CondCore-spec = hProp♯≡ CondCore-out CondCore-in
```

</div>
</details>

<!--en-->
**Definition** (`Cond`{.Agda}) The variable form of the step formula. The candidate sits at position `zero`{.Agda}, so the bound, a variable at `b`{.Agda} of the outer environment, is the term `var (suc b)`{.Agda}, and the table sits at `suc f`{.Agda}.
<!--zh-->
**定义** (`Cond`{.Agda}) 步进公式的变元形式。候选元素在位置 `zero`{.Agda}，所以界集，即外层环境中位置 `b`{.Agda} 的变元，是项 `var (suc b)`{.Agda}，表在 `suc f`{.Agda}。
<!--ja-->
**定義** (`Cond`{.Agda}) ステップの論理式の変数の形。候補の要素は位置 `zero`{.Agda} にあるので、界集合、すなわち外側の環境の位置 `b`{.Agda} の変数は項 `var (suc b)`{.Agda} になり、表は `suc f`{.Agda} にある。
<!--/-->

```agda
  Cond : ∀ {n} → Fin n → Fin n → Formula S (suc n)
  Cond b f = CondCore zero (var (suc b)) (suc f)
```

<!--en-->
**Definition** (`Cond₀`{.Agda}) The constant form, with the candidate as its only free variable. The core expects the table at a position, not as a constant, so a new variable is bound and equated with the constant `F`{.Agda}; the bound is the constant `B`{.Agda}.
<!--zh-->
**定义** (`Cond₀`{.Agda}) 常元形式，候选元素是唯一的自由变元。核心公式要求表在一个位置上，而不是常元，所以约束一个新变元，并令它等于常元 `F`{.Agda}；界集是常元 `B`{.Agda}。
<!--ja-->
**定義** (`Cond₀`{.Agda}) 定数の形であり、候補の要素が唯一の自由変数である。核は表を定数ではなく位置で受け取るので、新しい変数を束縛して定数 `F`{.Agda} に等しいとする。界集合は定数 `B`{.Agda} である。
<!--/-->

```agda
  Cond₀ : S → S → Formula S 1
  Cond₀ B F =
    ∃̇ ( (var zero ≐ con F) ∧̇ CondCore (suc zero) (con B) zero )
```

<!--en-->
**Lemma** (`cond-spec`{.Agda}) The first adequacy hypothesis of `Described`{.Agda} holds for the variable form: for an ordinal at `b`{.Agda} and a correct and complete table at `f`{.Agda}, satisfaction of `Cond b f`{.Agda} at `z ∷ γ`{.Agda} equals relatedness of `z`{.Agda}.
<!--zh-->
**引理** (`cond-spec`{.Agda}) `Described`{.Agda} 的第一条充分性假设对变元形式成立：对 `b`{.Agda} 处的序数和 `f`{.Agda} 处正确而完备的表，`Cond b f`{.Agda} 在 `z ∷ γ`{.Agda} 处的满足等于 `z`{.Agda} 的相关性。
<!--ja-->
**補題** (`cond-spec`{.Agda}) `Described`{.Agda} の第一の妥当性の仮定が、変数の形について成り立つ。`b`{.Agda} の順序数と `f`{.Agda} の正しく完備な表に対し、`Cond b f`{.Agda} の `z ∷ γ`{.Agda} での充足は `z`{.Agda} の関係に等しい。
<!--/-->

```agda
  cond-spec : ∀ {n} (b f : Fin n) (γ : Vec S n) → IsOrd ((lookup b γ) .fst)
            → Values (lookup f γ) ((lookup b γ) .fst)
            → Entries (lookup f γ) ((lookup b γ) .fst)
            → (z : S) → ((z ∷ γ) ⊨ Cond b f) ≡ Related ((lookup b γ) .fst) (z .fst)
```

<!--en-->
**Proof** This is `CondCore-spec`{.Agda} at the environment `z ∷ γ`{.Agda}, where the bound `var (suc b)`{.Agda} evaluates to the ordinal at `b`{.Agda}.
<!--zh-->
**证明** 这就是 `CondCore-spec`{.Agda} 在环境 `z ∷ γ`{.Agda} 处的情形，其中界集 `var (suc b)`{.Agda} 求值为 `b`{.Agda} 处的序数。
<!--ja-->
**証明** これは環境 `z ∷ γ`{.Agda} での `CondCore-spec`{.Agda} であり、界集合 `var (suc b)`{.Agda} は `b`{.Agda} の順序数に評価される。
<!--/-->

```agda
  cond-spec b f γ ob vals ents z =
    CondCore-spec zero (var (suc b)) (suc f) (z ∷ γ) ob vals ents
```

<!--en-->
For the constant form, fix an ordinal `B`{.Agda}, a correct and complete table `F`{.Agda} below it, and an element `z`{.Agda}. Satisfaction of `Cond₀ B F`{.Agda} at `z`{.Agda} unfolds to the existence of a set `c`{.Agda} equal to `F`{.Agda} that satisfies the core formula. The type `Held c`{.Agda} collects the data of that witness.
<!--zh-->
对常元形式，固定序数 `B`{.Agda}、它之下正确而完备的表 `F`{.Agda}，以及元素 `z`{.Agda}。`Cond₀ B F`{.Agda} 在 `z`{.Agda} 处的满足展开为：存在等于 `F`{.Agda} 的集合 `c`{.Agda}，它满足核心公式。类型 `Held c`{.Agda} 收集这个见证的数据。
<!--ja-->
定数の形では、順序数 `B`{.Agda}、その下の正しく完備な表 `F`{.Agda}、要素 `z`{.Agda} を固定する。`Cond₀ B F`{.Agda} の `z`{.Agda} での充足は、`F`{.Agda} に等しく核の論理式を満たす集合 `c`{.Agda} が存在することに展開される。型 `Held c`{.Agda} はその証人のデータを集める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (B F : S) (oB : IsOrd (B .fst))
           (vals : Values F (B .fst)) (ents : Entries F (B .fst)) (z : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The witness `c`{.Agda} has the same underlying set as `F`{.Agda}, and it satisfies the core formula.
<!--zh-->
见证 `c`{.Agda} 的[底层]{.gloss}集合与 `F`{.Agda} 相同，并且它满足核心公式。
<!--ja-->
証人 `c`{.Agda} は `F`{.Agda} と同じ基礎の集合をもち、核の論理式を満たす。
<!--/-->

```agda
    private
      Held : S → Type (ℓ-suc ℓ)
      Held c = (c .fst ≡ F .fst)
             × ⟨ (c ∷ z ∷ []) ⊨ CondCore (suc zero) (con B) zero ⟩♯
```

<!--en-->
**Lemma** (`cond₀-out`{.Agda}) If the constant form is satisfied at `z`{.Agda}, then `z`{.Agda} is related at `B`{.Agda}.
<!--zh-->
**引理** (`cond₀-out`{.Agda}) 若常元形式在 `z`{.Agda} 处满足，则 `z`{.Agda} 在 `B`{.Agda} 处相关。
<!--ja-->
**補題** (`cond₀-out`{.Agda}) 定数の形が `z`{.Agda} で満たされるなら、`z`{.Agda} は `B`{.Agda} で関係にある。
<!--/-->

```agda
    cond₀-out : ⟨ (z ∷ []) ⊨ Cond₀ B F ⟩♯ → ⟨ Related (B .fst) (z .fst) ⟩♯
```

<!--en-->
**Proof** The goal is a truth value, hence null, so `recΩ`{.Agda} eliminates the existential, and `atHeld`{.Agda} treats the witness.
<!--zh-->
**证明** 目标是真值，因而是零化命题，所以 `recΩ`{.Agda} 消去存在量化，而 `atHeld`{.Agda} 处理见证。
<!--ja-->
**証明** 目標は真理値で零化命題なので、`recΩ`{.Agda} が存在量化を除去し、`atHeld`{.Agda} が証人を扱う。
<!--/-->

```agda
    cond₀-out = recΩ (Related (B .fst) (z .fst)) atHeld
      where
      atHeld : Σ[ c ∶ S ] Held c → ⟨ Related (B .fst) (z .fst) ⟩♯
```

<!--en-->
The case applies `CondCore-out`{.Agda} at the environment `c ∷ z ∷ []`{.Agda}, with the bound the constant `B`{.Agda} and the ordinal certificate `oB`{.Agda}.
<!--zh-->
该情形把 `CondCore-out`{.Agda} 用在环境 `c ∷ z ∷ []`{.Agda} 处，界集是常元 `B`{.Agda}，序数证书是 `oB`{.Agda}。
<!--ja-->
この場合は `CondCore-out`{.Agda} を環境 `c ∷ z ∷ []`{.Agda} で適用する。界集合は定数 `B`{.Agda}、順序数の証明書は `oB`{.Agda} である。
<!--/-->

```agda
      atHeld s =
        CondCore-out (suc zero) (con B) zero (s .fst ∷ z ∷ []) oB
```

<!--en-->
The table at position `zero` is now `c`{.Agda}, not `F`{.Agda} itself. Correctness of `F`{.Agda} transfers along the equation of their underlying sets, so `vals`{.Agda} gives correctness for `c`{.Agda}.
<!--zh-->
位置 `zero` 处的表现在是 `c`{.Agda}，而不是 `F`{.Agda} 本身。`F`{.Agda} 的正确性沿二者[底层]{.gloss}集合的等式转移，所以 `vals`{.Agda} 给出 `c`{.Agda} 的正确性。
<!--ja-->
位置 `zero` の表は今や `F`{.Agda} 自身ではなく `c`{.Agda} である。`F`{.Agda} の正しさは基礎の集合の等式に沿って移るので、`vals`{.Agda} が `c`{.Agda} の正しさを与える。
<!--/-->

```agda
          (λ x r hx hp → vals x r hx
            (subst (λ w → pr (x .fst) (r .fst) ∈ᵗ w) (s .snd .fst) hp))
```

<!--en-->
Completeness transfers in the same way: an entry recorded in `F`{.Agda} is recorded in `c`{.Agda}, and `map♯`{.Agda} carries this through the sheaf existential of `ents`{.Agda}.
<!--zh-->
完备性以同样的方式转移：记录在 `F`{.Agda} 中的条目也记录在 `c`{.Agda} 中，`map♯`{.Agda} 把这一点带过 `ents`{.Agda} 的层化存在量化。
<!--ja-->
完備さも同じように移る。`F`{.Agda} に記録された項目は `c`{.Agda} にも記録されており、`map♯`{.Agda} がこれを `ents`{.Agda} の層化存在量化を通して運ぶ。
<!--/-->

```agda
          (λ x hx → map♯ (λ t → t .fst
              , subst (λ w → pr (x .fst) (t .fst .fst) ∈ᵗ w) (sym (s .snd .fst)) (t .snd))
            (ents x hx))
```

<!--en-->
The last argument is the satisfaction of the core formula that the witness carries.
<!--zh-->
最后一个参数是见证所带的核心公式的满足。
<!--ja-->
最後の引数は、証人が運ぶ核の論理式の充足である。
<!--/-->

```agda
          (s .snd .snd)
```

<!--en-->
**Lemma** (`cond₀-in`{.Agda}) Conversely, relatedness of `z`{.Agda} at `B`{.Agda} gives satisfaction of the constant form. The witness is `F`{.Agda} itself, with the reflexive equation, and `CondCore-in`{.Agda} supplies the core formula.
<!--zh-->
**引理** (`cond₀-in`{.Agda}) 反过来，`z`{.Agda} 在 `B`{.Agda} 处的相关性给出常元形式的满足。见证是 `F`{.Agda} 本身，配以自反的等式，核心公式由 `CondCore-in`{.Agda} 提供。
<!--ja-->
**補題** (`cond₀-in`{.Agda}) 逆に、`z`{.Agda} の `B`{.Agda} での関係は、定数の形の充足を与える。証人は `F`{.Agda} 自身で、反射的な等式が添えられ、核の論理式は `CondCore-in`{.Agda} が与える。
<!--/-->

```agda
    cond₀-in : ⟨ Related (B .fst) (z .fst) ⟩♯ → ⟨ (z ∷ []) ⊨ Cond₀ B F ⟩♯
    cond₀-in h = ∣ F , (refl
      , CondCore-in (suc zero) (con B) zero (F ∷ z ∷ []) oB vals ents h) ∣♯
```

</div>
</details>

<!--en-->
**Lemma** (`cond₀-spec`{.Agda}) The second adequacy hypothesis of `Described`{.Agda} holds for the constant form: for an ordinal `B`{.Agda} and a correct and complete table `F`{.Agda}, satisfaction of `Cond₀ B F`{.Agda} at `z`{.Agda} equals relatedness of `z`{.Agda} at `B`{.Agda}.
<!--zh-->
**引理** (`cond₀-spec`{.Agda}) `Described`{.Agda} 的第二条充分性假设对常元形式成立：对序数 `B`{.Agda} 和正确而完备的表 `F`{.Agda}，`Cond₀ B F`{.Agda} 在 `z`{.Agda} 处的满足等于 `z`{.Agda} 在 `B`{.Agda} 处的相关性。
<!--ja-->
**補題** (`cond₀-spec`{.Agda}) `Described`{.Agda} の第二の妥当性の仮定が、定数の形について成り立つ。順序数 `B`{.Agda} と正しく完備な表 `F`{.Agda} に対し、`Cond₀ B F`{.Agda} の `z`{.Agda} での充足は、`z`{.Agda} の `B`{.Agda} での関係に等しい。
<!--/-->

```agda
  cond₀-spec : (B F : S) → IsOrd (B .fst)
             → Values F (B .fst) → Entries F (B .fst)
             → (z : S) → ((z ∷ []) ⊨ Cond₀ B F) ≡ Related (B .fst) (z .fst)
```

<!--en-->
**Proof** The two truth values imply each other, by `cond₀-out`{.Agda} and `cond₀-in`{.Agda}.
<!--zh-->
**证明** 由 `cond₀-out`{.Agda} 与 `cond₀-in`{.Agda}，两个真值互相蕴涵。
<!--ja-->
**証明** `cond₀-out`{.Agda} と `cond₀-in`{.Agda} により、二つの真理値は互いを含意する。
<!--/-->

```agda
  cond₀-spec B F oB vals ents z =
    hProp♯≡ (cond₀-out B F oB vals ents z) (cond₀-in B F oB vals ents z)
```

<!--en-->
Both hypotheses of `Described`{.Agda} are now proved, so we open it with `Cond`{.Agda}, `Cond₀`{.Agda} and their specifications, and re-export it. Everything of the preceding chapter, including the set `relL`{.Agda} with its specification, is thus available for any parameter `Stp`{.Agda} that satisfies `stp-out`{.Agda} and `stp-in`{.Agda}.
<!--zh-->
`Described`{.Agda} 的两条假设现在都已证明，所以我们用 `Cond`{.Agda}、`Cond₀`{.Agda} 及其规格打开它，并重新导出。上一章的一切，包括集合 `relL`{.Agda} 及其规格，就对满足 `stp-out`{.Agda} 与 `stp-in`{.Agda} 的任何参数 `Stp`{.Agda} 可用了。
<!--ja-->
`Described`{.Agda} の二つの仮定が証明されたので、`Cond`{.Agda}、`Cond₀`{.Agda} とそれらの仕様でそれを開き、再公開する。これにより、前章のすべて、すなわち集合 `relL`{.Agda} とその仕様も、`stp-out`{.Agda} と `stp-in`{.Agda} を満たす任意の引数 `Stp`{.Agda} に対して使える。
<!--/-->

```agda
  open Described Cond Cond₀ cond-spec cond₀-spec public
```

</div>
</details>

<!--en-->
## Recap

The birth stage of a set is described by a formula (`BirthAt`{.Agda}) and so is the set of all codes over a carrier (`CodesAt`{.Agda}), and both descriptions are adequate (`BirthAt-out`{.Agda}, `BirthAt-in`{.Agda}, `CodesAt-out`{.Agda}, `CodesAt-in`{.Agda}). The order of a stage unfolds into birth stages and the step order (`order-unfold`{.Agda}). The comparison inside one birth stage is a parameter (`StpFo`{.Agda}) with a reading and a filling condition (`StpOut`{.Agda}, `StpIn`{.Agda}). From these the module `Ordered`{.Agda} writes the formula `CondCore`{.Agda}, proves it adequate (`CondCore-out`{.Agda}, `CondCore-in`{.Agda}, `CondCore-spec`{.Agda}), and derives its variable and constant forms with their specifications (`Cond`{.Agda}, `Cond₀`{.Agda}, `cond-spec`{.Agda}, `cond₀-spec`{.Agda}). Thus it instantiates `Described`{.Agda}. The comparison inside one birth stage compares sets by their least names, so the next chapter proves adequate the formulas that compare names.
<!--zh-->
## 小结

集合的诞生层由一条公式描述 (`BirthAt`{.Agda})，随载体变化的全体码之集也是 (`CodesAt`{.Agda})，两个描述都是充分的 (`BirthAt-out`{.Agda}、`BirthAt-in`{.Agda}、`CodesAt-out`{.Agda}、`CodesAt-in`{.Agda})。[层]{.term-ref #stage}的序展开为诞生层与步进序 (`order-unfold`{.Agda})。固定诞生层内部的比较是参数 (`StpFo`{.Agda})，带有读取条件与填入条件 (`StpOut`{.Agda}、`StpIn`{.Agda})。由这些，模块 `Ordered`{.Agda} 写出公式 `CondCore`{.Agda}，证明它充分 (`CondCore-out`{.Agda}、`CondCore-in`{.Agda}、`CondCore-spec`{.Agda})，并导出它的变元形式与常元形式及其规格 (`Cond`{.Agda}、`Cond₀`{.Agda}、`cond-spec`{.Agda}、`cond₀-spec`{.Agda})。于是它实例化了 `Described`{.Agda}。固定诞生层内部的比较按最小名字比较集合，所以下一章证明比较名字的公式是充分的。
<!--ja-->
## まとめ

集合の誕生段階は論理式で記述され (`BirthAt`{.Agda})、台の上のすべての符号の集合もそうであり (`CodesAt`{.Agda})、どちらの記述も妥当である (`BirthAt-out`{.Agda}、`BirthAt-in`{.Agda}、`CodesAt-out`{.Agda}、`CodesAt-in`{.Agda})。段階の順序は誕生段階とステップ順序に展開される (`order-unfold`{.Agda})。固定された誕生段階の内部での比較は引数であり (`StpFo`{.Agda})、読み取りと充填の条件を伴う (`StpOut`{.Agda}、`StpIn`{.Agda})。これらからモジュール `Ordered`{.Agda} は論理式 `CondCore`{.Agda} を書き、その妥当性を証明し (`CondCore-out`{.Agda}、`CondCore-in`{.Agda}、`CondCore-spec`{.Agda})、変数の形と定数の形をそれらの仕様とともに導く (`Cond`{.Agda}、`Cond₀`{.Agda}、`cond-spec`{.Agda}、`cond₀-spec`{.Agda})。こうして `Described`{.Agda} が具体化される。固定された誕生段階の内部での比較は集合を最小の名前で比較するので、次の章は名前を比較する論理式の妥当性を証明する。
<!--/-->
