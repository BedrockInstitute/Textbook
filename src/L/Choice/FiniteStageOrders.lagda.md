```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Well-orders on finite stages
<!--zh-->
# 有限层上的良序
<!--ja-->
# 有限段階上の整列順序
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
```

<!--en-->
A well-order of the sets of the constructible universe selects a least member of every inhabited property, without a choice principle. This chapter proves that every stage indexed by a numeral is finite, in the sense that it comes with a finite list of sets containing all its members, and equips each such stage with a well-order that compares two sets at their earliest disagreement (`stageOrder`{.Agda}). It then combines the stage number with this local order into a well-order on the [limit stage]{.term-intro #limit-stage} (`limitOrder`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯r`{.Agda}, an instance of Ω♯-resizing, one of the two principles the development assumes beyond Cubical Agda; the other, null resizing, is not needed here.
<!--zh-->
可构造宇宙中集合上的良序，能为每个有居的性质选出一个最小的成员，而不需要选择原理。本章证明每个以数码为索引的[层]{.term-ref #stage}都是有限的，即它附带一个包含其全部元素的有限列表，并在每个这样的[层]{.term-ref #stage}上给出一个良序，按两个集合最早出现分歧之处比较它们 (`stageOrder`{.Agda})。随后把[层]{.term-ref #stage}的编号与这条局部的序合成[极限层]{.term-intro #limit-stage}上的良序 (`limitOrder`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外假设的两条原理之一，另一条零化命题降级在这里用不到。
<!--ja-->
構成可能宇宙の集合上の整列順序は、居住されたすべての性質について最小の要素を、選択原理なしに選び出す。本章は、数項で添字づけられた各段階が有限であること、すなわちその全要素を含む集合の有限な一覧をもつことを示し、各段階に、二つの集合を最初に相違する箇所で比較する整列順序を与える (`stageOrder`{.Agda})。続いて、段階の番号とこの局所的な順序を組み合わせ、[極限段階]{.term-intro #limit-stage}上の整列順序を得る (`limitOrder`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する二つの原理の一つであり、もう一つの零化命題リサイズはここでは必要ない。
<!--/-->

```agda
module L.Choice.FiniteStageOrders {ℓ : Level} (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; bind♯; absurd♯ )
open import Base.InternalLEM using ( hasSize; byCasesˢ; null→stableˢ; excluded-middleˢ; ∥∥♯-small; decided-small )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality; ∈-small )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; ∃∈-small )
open import V.Constructions {ℓ} Ω♯r using ( ∅-empty; #_; ω; ω→ )
open import L.Constructible {ℓ} Ω♯r using ( IsOrd; Lset; Lset-out; 𝒟ₒ; 𝒟ₒ∋⊆ )
open import L.Ordinal {ℓ} Ω♯r using ( numeral-ord )
open import L.Axioms.Basic {ℓ} Ω♯r using ( finSet; finSet-in; finSet-out; Lset-suc; module FinOf )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; triDec; SWO♯; module SWO♯; IsLeast; Smaller; leastExistsBy; natOrder )
```

<!--en-->
## Sets, membership and classical reasoning

The sets of this chapter are elements of the carrier `S`{.Agda} of the structure `𝒮ᵥ`{.Agda} of the cumulative hierarchy. Opening that structure brings `S`{.Agda} into scope, and `x ∈ᵗ y`{.Agda} is the underlying type of the membership truth value of `x`{.Agda} and `y`{.Agda}, a [null proposition]{.term-ref #null-proposition}. The metatheory has no excluded middle, and yet this chapter needs no resizing for its classical reasoning: every proposition it decides has a small copy, a proposition at level `ℓ`{.Agda} equivalent to it, and for such propositions classical reasoning is free. Membership has small copies by `∈-small`{.Agda}. For a proposition with a small copy, `excluded-middleˢ`{.Agda} decides it inside a [sheaf existential]{.term-ref #sheaf-existential}, `byCasesˢ`{.Agda} uses such a decision to prove a null goal, and `null→stableˢ`{.Agda} removes a double negation from it when it is null. New small copies come from three sources: `decided-small`{.Agda} for a null proposition that is decided in the sheaf existential, `∥∥♯-small`{.Agda} for the sheaf existential of a type that has maps to and from a small type, and `∃∈-small`{.Agda} for a sheaf existential bounded by the members of a set. In every use below the goal is a null proposition, which is why a decision that exists only in the sheaf existential suffices.
<!--zh-->
## 集合、成员关系与经典推理

本章的集合都是累积层级的结构 `𝒮ᵥ`{.Agda} 的载体 `S`{.Agda} 的元素。打开这个结构，`S`{.Agda} 便进入作用域，而 `x ∈ᵗ y`{.Agda} 是 `x`{.Agda} 与 `y`{.Agda} 的成员关系真值的底层类型，是一个[零化命题]{.term-ref #null-proposition}。元理论中没有排中律，但本章的经典推理无需任何降级：本章所判定的每个命题都有小副本，即等级 `ℓ`{.Agda} 上与之等价的命题，而对这样的命题，经典推理是免费的。成员关系由 `∈-small`{.Agda} 有小副本。对有小副本的命题，`excluded-middleˢ`{.Agda} 在[层化存在量化]{.term-ref #sheaf-existential}之中判定它，`byCasesˢ`{.Agda} 用这样的判定证明零化的目标，`null→stableˢ`{.Agda} 则在它是零化命题时消去其双重否定。新的小副本有三个来源：`decided-small`{.Agda} 用于在层化存在量化中被判定的零化命题，`∥∥♯-small`{.Agda} 用于与某个小类型之间有来回映射的类型的层化存在量化，`∃∈-small`{.Agda} 用于以某个集合的成员为界的层化存在量化。下文的每一次使用，目标都是零化命题，这正是只存在于层化存在量化之中的判定已经足够的原因。
<!--ja-->
## 集合、所属と古典的推論

本章の集合は、累積階層の構造 `𝒮ᵥ`{.Agda} の台 `S`{.Agda} の元である。この構造を開くと `S`{.Agda} が使えるようになり、`x ∈ᵗ y`{.Agda} は `x`{.Agda} と `y`{.Agda} の所属の真理値の基礎型、すなわち[零化命題]{.term-ref #null-proposition}である。メタ理論には排中律がないが、本章の古典的推論にはリサイズがまったく要らない。本章が判定する命題はどれも小さな複製、すなわちそれと同値なレベル `ℓ`{.Agda} の命題をもち、そのような命題については古典的推論が無償で使えるからである。所属は `∈-small`{.Agda} により小さな複製をもつ。小さな複製をもつ命題について、`excluded-middleˢ`{.Agda} はそれを[層化存在量化]{.term-ref #sheaf-existential}の中で判定し、`byCasesˢ`{.Agda} はその判定を用いて零化命題であるゴールを証明し、`null→stableˢ`{.Agda} はそれが零化命題であるときに二重否定を除去する。新しい小さな複製は三通りに得られる。`decided-small`{.Agda} は層化存在量化の中で判定される零化命題に、`∥∥♯-small`{.Agda} は小さな型との間に往復の写像をもつ型の層化存在量化に、`∃∈-small`{.Agda} はある集合の要素で有界な層化存在量化に、それぞれ小さな複製を与える。以下のどの使用でもゴールは零化命題であり、層化存在量化の中にしか存在しない判定で足りるのはこのためである。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Two small facts about Booleans and natural numbers complete the setting. The Booleans `true` and `false` are different (`false≢true`{.Agda}), so a bit can record a decision. The strict order `_<_`{.Agda} on `ℕ` is transitive (`<-trans`{.Agda}), irreflexive (`¬m<m`{.Agda}), well-founded (`<-wellfounded`{.Agda}), and any two numbers are compared by `_≟_`{.Agda}. The non-strict order `_≤_`{.Agda} is reflexive (`≤-refl`{.Agda}), has `0`{.Agda} at the bottom (`zero-≤`{.Agda}), and is compatible with addition and with the strict order: `≤-+-≤`{.Agda} and `<-+-≤`{.Agda} add two comparisons, `≤-+k`{.Agda} and `<-k+`{.Agda} add a constant on one side, `≤<-trans`{.Agda} and `<≤-trans`{.Agda} chain mixed comparisons, `pred-≤-pred`{.Agda} removes a successor from both sides, and `¬-<-zero`{.Agda} says that nothing is below `0`{.Agda}. These facts serve the counting argument for well-foundedness below.
<!--zh-->
关于布尔值和自然数的两个小事实补全了这里的设定。布尔值 `true` 与 `false` 不同 (`false≢true`{.Agda})，所以一个比特可以记录一次判定。`ℕ` 上的严格序 `_<_`{.Agda} 是传递的 (`<-trans`{.Agda})、非自反的 (`¬m<m`{.Agda})、良基的 (`<-wellfounded`{.Agda})，而任意两个数由 `_≟_`{.Agda} 比较。非严格序 `_≤_`{.Agda} 是自反的 (`≤-refl`{.Agda})，以 `0`{.Agda} 为最小 (`zero-≤`{.Agda})，并与加法和严格序相容：`≤-+-≤`{.Agda} 与 `<-+-≤`{.Agda} 把两个比较相加，`≤-+k`{.Agda} 与 `<-k+`{.Agda} 在一侧加上常数，`≤<-trans`{.Agda} 与 `<≤-trans`{.Agda} 串联混合的比较，`pred-≤-pred`{.Agda} 从两边去掉一个后继，`¬-<-zero`{.Agda} 说没有数小于 `0`{.Agda}。这些事实服务于下文良基性的计数论证。
<!--ja-->
ブール値と自然数についての二つの小さな事実で設定が整う。ブール値 `true` と `false` は `false≢true`{.Agda} により異なるので、ビットは判定を記録できる。`ℕ` 上の狭義順序 `_<_`{.Agda} は推移的 (`<-trans`{.Agda})、非反射的 (`¬m<m`{.Agda})、整礎 (`<-wellfounded`{.Agda}) であり、任意の二つの数は `_≟_`{.Agda} で比較される。非狭義の順序 `_≤_`{.Agda} は反射的であり (`≤-refl`{.Agda})、`0`{.Agda} を最小とし (`zero-≤`{.Agda})、加法と狭義順序に整合する。`≤-+-≤`{.Agda} と `<-+-≤`{.Agda} は二つの比較を足し合わせ、`≤-+k`{.Agda} と `<-k+`{.Agda} は片側に定数を足し、`≤<-trans`{.Agda} と `<≤-trans`{.Agda} は混合した比較をつなぎ、`pred-≤-pred`{.Agda} は両辺から後者を一つ外し、`¬-<-zero`{.Agda} は `0`{.Agda} より小さい数がないことを述べる。これらの事実は、後で整礎性を示す計数の議論に使う。
<!--/-->

```agda
open import Cubical.Data.Bool using ( false≢true )
open import Cubical.Data.Nat.Order
  using ( _<_; _≤_; <-trans; ¬m<m; <-wellfounded; _≟_; ≤-refl; zero-≤; ≤-+-≤; <-+-≤; ≤-+k; <-k+
        ; ≤<-trans; <≤-trans; pred-≤-pred; ¬-<-zero )
```

<!--en-->
The module `WFI`{.Agda} turns well-foundedness into an induction principle, and `NatOrder.Trichotomy`{.Agda} is the type of the three outcomes of the comparison. Finally, `invEquiv`{.Agda}, `secEq`{.Agda} and `LiftEquiv`{.Agda} invert an equivalence, rewrite along its section, and identify a type with its lift; they transport indices along small presentations.
<!--zh-->
模块 `WFI`{.Agda} 把良基性变成归纳原理，`NatOrder.Trichotomy`{.Agda} 是这次比较的三种结果所构成的类型。最后，`invEquiv`{.Agda}、`secEq`{.Agda} 与 `LiftEquiv`{.Agda} 分别求等价的逆、沿等价的截面改写、把类型与它的提升等同起来；它们用于沿小呈现搬运索引。
<!--ja-->
モジュール `WFI`{.Agda} は整礎性を帰納法の原理に変え、`NatOrder.Trichotomy`{.Agda} はこの比較の三つの結果からなる型である。最後に、`invEquiv`{.Agda}、`secEq`{.Agda}、`LiftEquiv`{.Agda} は、同値の逆をとり、同値の切断に沿って書き換え、型をその持ち上げと同一視する。これらは小さな提示に沿って添字を運ぶのに使う。
<!--/-->

```agda
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Foundations.Equiv using ( invEquiv; LiftEquiv; secEq )
open import Cubical.Induction.WellFounded using ( module WFI )
```

<!--en-->
## Tallies

A stage is finite here when all its members can be listed in a finite sequence, possibly with repetitions. We call such a list a tally. Repetitions are harmless, and the definition asks neither that the listed sets be distinct nor that equality of sets be decidable. This weak notion is all the chapter needs, and it is stable under the passage from a stage to the next.

**Definition** (`Tally`{.Agda}) A tally of a set `A`{.Agda} is a record type. Its field `size`{.Agda} is the length of the list, and `item`{.Agda} assigns to each position `i : Fin size`{.Agda} a set `item i`{.Agda}.
<!--zh-->
## 清单

当一个[层]{.term-ref #stage}的全部元素都可以列入一个有限序列 (允许重复) 时，我们说这个[层]{.term-ref #stage}在此是有限的。这样的列表称为清单 (tally)。重复无妨，定义既不要求所列的集合互异，也不要求集合的相等可判定。这一较弱的概念就是本章所需要的全部，并且它在由一个[层]{.term-ref #stage}过渡到下一[层]{.term-ref #stage}时保持不变。

**定义** (`Tally`{.Agda}) 集合 `A`{.Agda} 的清单是一个记录类型。字段 `size`{.Agda} 是清单的长度，`item`{.Agda} 给每个位置 `i : Fin size`{.Agda} 指定一个集合 `item i`{.Agda}。
<!--ja-->
## 一覧

段階の全要素を有限列に並べて挙げられるとき (重複は許す)、その段階はここで有限であるという。このような一覧を tally と呼ぶ。重複は問題にならず、定義は挙げた集合が互いに異なることも、集合の等しさが決定可能であることも要求しない。この弱い概念が本章に必要なすべてであり、一つの段階から次の段階へ移っても保たれる。

**定義** (`Tally`{.Agda}) 集合 `A`{.Agda} の tally はレコード型である。フィールド `size`{.Agda} は一覧の長さであり、`item`{.Agda} は各位置 `i : Fin size`{.Agda} に集合 `item i`{.Agda} を割り当てる。
<!--/-->

```agda
record Tally (A : S) : Type (ℓ-suc ℓ) where
  field
    size   : ℕ
    item   : Fin size → S
```

<!--en-->
The field `inside`{.Agda} certifies that every listed set belongs to `A`{.Agda}, so the list contains only members of `A`{.Agda}. The field `onto`{.Agda} is the covering condition: every member `x`{.Agda} of `A`{.Agda} equals some listed item, in the sense of a sheaf existential, so that no position is singled out. A proof can use this covering witness only to reach a null goal.
<!--zh-->
字段 `inside`{.Agda} 证明所列的每个集合都属于 `A`{.Agda}，所以清单中只有 `A`{.Agda} 的元素。字段 `onto`{.Agda} 是覆盖条件：`A`{.Agda} 的每个元素 `x`{.Agda} 都在层化存在量化的意义下等于某个所列条目，因而不会指定某个位置。证明只能用这个覆盖见证去达到零化的目标。
<!--ja-->
フィールド `inside`{.Agda} は、挙げたすべての集合が `A`{.Agda} に属することを保証するので、一覧には `A`{.Agda} の要素しか入らない。フィールド `onto`{.Agda} は被覆の条件であり、`A`{.Agda} のすべての要素 `x`{.Agda} が、層化存在量化の意味で、挙げた項目のどれかに等しい。位置は一つに特定されない。この被覆の証人は、零化命題であるゴールに到達するためにだけ使える。
<!--/-->

```agda
    inside : (i : Fin size) → item i ∈ᵗ A
    onto   : (x : S) → x ∈ᵗ A → ∥ Σ[ i ∶ Fin size ] (item i ≡ x) ∥♯[ ℓ ]
```

<!--en-->
## Splitting a finite index

The subsets of a list of length `n` will be enumerated by Boolean vectors of length `n`, and there are twice as many vectors of length `suc n`{.Agda} as of length `n`. Counting them requires one piece of index arithmetic: an index below `a + b`{.Agda} is either an index below `a`{.Agda} or an index below `b`{.Agda}, and conversely. The maps `joinFin`{.Agda} and `splitFin`{.Agda} translate between the two views, and `bumpLeft`{.Agda} is the shift that makes the recursion on `a`{.Agda} typecheck.

**Definition** (`bumpLeft`{.Agda}) The shift sends a left index `i`{.Agda} to `suc i`{.Agda}, one place further into the larger left summand `Fin (suc a)`{.Agda}, and leaves a right index unchanged.
<!--zh-->
## 拆分有限索引

长度为 `n` 的清单的子集将由长度为 `n` 的布尔向量来枚举，而长度为 `suc n`{.Agda} 的向量恰是长度为 `n` 的向量的两倍。要数清它们，需要一点索引算术：小于 `a + b`{.Agda} 的索引，要么是小于 `a`{.Agda} 的索引，要么是小于 `b`{.Agda} 的索引，反之亦然。映射 `joinFin`{.Agda} 与 `splitFin`{.Agda} 在这两种看法之间转换，而 `bumpLeft`{.Agda} 是使沿 `a`{.Agda} 的递归通过类型检查的移位。

**定义** (`bumpLeft`{.Agda}) 这个移位把左索引 `i`{.Agda} 送到 `suc i`{.Agda}，即更大的左加数 `Fin (suc a)`{.Agda} 中后移一位的位置，而右索引保持不变。
<!--ja-->
## 有限な添字の分割

長さ `n` の一覧の部分集合は長さ `n` のブール値のベクトルで列挙するが、長さ `suc n`{.Agda} のベクトルは長さ `n` のベクトルのちょうど二倍ある。それを数えるには、添字の算術が一つ必要になる。`a + b`{.Agda} より小さい添字は、`a`{.Agda} より小さい添字か `b`{.Agda} より小さい添字のどちらかであり、逆も成り立つ。写像 `joinFin`{.Agda} と `splitFin`{.Agda} がこの二つの見方を行き来し、`bumpLeft`{.Agda} は `a`{.Agda} についての再帰を型検査に通すための移動である。

**定義** (`bumpLeft`{.Agda}) この移動は左の添字 `i`{.Agda} を、より大きな左の加数 `Fin (suc a)`{.Agda} の一つ先の位置 `suc i`{.Agda} へ送り、右の添字は変えない。
<!--/-->

```agda
bumpLeft : {a b : ℕ} → Fin a ⊎ Fin b → Fin (suc a) ⊎ Fin b
bumpLeft (inl i) = inl (suc i)
bumpLeft (inr j) = inr j
```

<!--en-->
**Definition** (`joinFin`{.Agda}) The map `joinFin`{.Agda} places a left index at its own position and a right index `j`{.Agda} after all the left positions. It recurses on the explicit length `a`{.Agda}. For `a = 0` there is no left index, and a right index is already an index below `b`{.Agda}. For a successor, `zero`{.Agda} stays `zero`{.Agda} and every other index moves one place to the right.
<!--zh-->
**定义** (`joinFin`{.Agda}) 映射 `joinFin`{.Agda} 把左索引放在它自己的位置上，把右索引 `j`{.Agda} 放在全部左位置之后。它对显式给出的长度 `a`{.Agda} 递归。当 `a = 0` 时没有左索引，右索引本身已经是小于 `b`{.Agda} 的索引。对后继，`zero`{.Agda} 仍是 `zero`{.Agda}，其余每个索引都右移一位。
<!--ja-->
**定義** (`joinFin`{.Agda}) 写像 `joinFin`{.Agda} は、左の添字をそれ自身の位置に置き、右の添字 `j`{.Agda} をすべての左の位置の後に置く。明示された長さ `a`{.Agda} について再帰する。`a = 0` では左の添字はなく、右の添字はそのまま `b`{.Agda} より小さい添字である。後者では `zero`{.Agda} は `zero`{.Agda} のままで、他の添字はすべて一つ右へ動く。
<!--/-->

```agda
joinFin : (a : ℕ) {b : ℕ} → Fin a ⊎ Fin b → Fin (a + b)
joinFin 0    (inr j)       = j

joinFin (suc a) (inl zero)    = zero
joinFin (suc a) (inl (suc i)) = suc (joinFin a (inl i))
joinFin (suc a) (inr j)       = suc (joinFin a (inr j))
```

<!--en-->
**Definition** (`splitFin`{.Agda}) The map `splitFin`{.Agda} runs the same recursion backwards. For `a = 0` the index is a right index. For a successor, `zero`{.Agda} is the first left position, and `suc i`{.Agda} is classified by splitting `i`{.Agda} below `a + b`{.Agda}, after which `bumpLeft`{.Agda} restores the type of a left answer.
<!--zh-->
**定义** (`splitFin`{.Agda}) 映射 `splitFin`{.Agda} 把同一个递归反过来进行。当 `a = 0` 时，索引是右索引。对后继，`zero`{.Agda} 是第一个左位置，而 `suc i`{.Agda} 通过拆分小于 `a + b`{.Agda} 的 `i`{.Agda} 来分类，之后由 `bumpLeft`{.Agda} 恢复左边答案的类型。
<!--ja-->
**定義** (`splitFin`{.Agda}) 写像 `splitFin`{.Agda} は同じ再帰を逆向きに進める。`a = 0` では添字は右の添字である。後者では `zero`{.Agda} が最初の左の位置であり、`suc i`{.Agda} は `a + b`{.Agda} より小さい `i`{.Agda} を分割して分類し、その後 `bumpLeft`{.Agda} が左の答えの型を戻す。
<!--/-->

```agda
splitFin : (a : ℕ) {b : ℕ} → Fin (a + b) → Fin a ⊎ Fin b
splitFin 0    j       = inr j

splitFin (suc a) zero    = inl zero
splitFin (suc a) (suc i) = bumpLeft (splitFin a i)
```

<!--en-->
**Lemma** (`split-join`{.Agda}) Splitting a joined index returns the summand index we started with. The base clause and the clause for `inl zero`{.Agda} hold by `refl`{.Agda}. In the two remaining clauses, `splitFin`{.Agda} of the joined index reduces to `bumpLeft`{.Agda} applied to the recursive answer, so `cong bumpLeft`{.Agda} carries the induction hypothesis through the shift. Only this round trip is used later, so the other is not proved.
<!--zh-->
**引理** (`split-join`{.Agda}) 拆分一个合并后的索引，得到出发时的那个加数索引。基础子句和 `inl zero`{.Agda} 的子句由 `refl`{.Agda} 成立。其余两个子句中，合并后索引的 `splitFin`{.Agda} 归约为 `bumpLeft`{.Agda} 作用于递归的答案，所以 `cong bumpLeft`{.Agda} 把归纳假设带过这个移位。后文只用到这一个往返律，所以另一个不予证明。
<!--ja-->
**補題** (`split-join`{.Agda}) 合成した添字を分割すると、出発点の加数の添字に戻る。基底の節と `inl zero`{.Agda} の節は `refl`{.Agda} で成り立つ。残る二つの節では、合成した添字の `splitFin`{.Agda} が再帰の答えに `bumpLeft`{.Agda} を適用したものに簡約されるので、`cong bumpLeft`{.Agda} が帰納法の仮定をこの移動の下へ運ぶ。後で使うのはこの往復だけなので、もう一方は証明しない。
<!--/-->

```agda
split-join : (a : ℕ) {b : ℕ} (x : Fin a ⊎ Fin b) → splitFin a (joinFin a x) ≡ x
split-join 0    (inr j)       = refl
split-join (suc a) (inl zero)    = refl

split-join (suc a) (inl (suc i)) = cong bumpLeft (split-join a (inl i))
split-join (suc a) (inr j)       = cong bumpLeft (split-join a (inr j))
```

<!--en-->
## Masks

A **mask** of length `n` is a vector `Vec Bool n`{.Agda}. It says which entries of a list of length `n` are kept. We count the masks by iterated doubling, enumerate them by an index, and prove that the enumeration reaches every mask. This covering property is the only one the later arguments use, and injectivity of the enumeration is never needed.

**Definition** (`maskCount`{.Agda}) There is one mask of length zero, and a mask of length `suc n`{.Agda} is a first bit together with a mask of length `n`{.Agda}. Hence the count doubles. This is the number of Boolean vectors of length `n`, written as the sum `maskCount n + maskCount n`{.Agda} so that it has the shape that `splitFin`{.Agda} expects.
<!--zh-->
## 掩码

长度为 `n` 的**掩码**是一个向量 `Vec Bool n`{.Agda}，它指明长度为 `n` 的清单中保留哪些条目。我们用反复加倍来计数掩码，用索引来枚举它们，并证明这个枚举到达每一个掩码。后文的论证只用到这一条覆盖性质，从不需要枚举是单射的。

**定义** (`maskCount`{.Agda}) 长度为零的掩码恰有一个，长度为 `suc n`{.Agda} 的掩码是一个首位加上一个长度为 `n`{.Agda} 的掩码，所以个数翻倍。这就是长度为 `n` 的布尔向量的个数，写成和 `maskCount n + maskCount n`{.Agda}，是为了使它具有 `splitFin`{.Agda} 所期待的形状。
<!--ja-->
## マスク

長さ `n` の**マスク**とはベクトル `Vec Bool n`{.Agda} であり、長さ `n` の一覧のどの項目を残すかを指示する。マスクの個数は繰り返しの二倍で数え、添字で列挙し、その列挙がすべてのマスクに届くことを証明する。後の議論が使うのはこの被覆の性質だけであり、列挙の単射性は必要にならない。

**定義** (`maskCount`{.Agda}) 長さ零のマスクはちょうど一つであり、長さ `suc n`{.Agda} のマスクは先頭ビットと長さ `n`{.Agda} のマスクの組である。したがって個数は倍になる。これは長さ `n` のブール値のベクトルの個数であり、`splitFin`{.Agda} の期待する形になるように和 `maskCount n + maskCount n`{.Agda} として書く。
<!--/-->

```agda
maskCount : ℕ → ℕ
maskCount 0    = 1
maskCount (suc n) = maskCount n + maskCount n
```

<!--en-->
**Definition** (`maskCons`{.Agda}) The function `maskCons`{.Agda} builds a mask of length `suc n`{.Agda} from an enumeration `r`{.Agda} of the masks of length `n`{.Agda} and an index that has been split into two halves. An index in the left half gives the first bit `false`{.Agda}, one in the right half gives `true`{.Agda}, and the position inside the half selects the tail through `r`{.Agda}.
<!--zh-->
**定义** (`maskCons`{.Agda}) 函数 `maskCons`{.Agda} 由长度为 `n`{.Agda} 的掩码的一个枚举 `r`{.Agda} 和一个已拆成两半的索引，构造长度为 `suc n`{.Agda} 的掩码。落在左半的索引给出首位 `false`{.Agda}，落在右半的给出 `true`{.Agda}，而半区内部的位置通过 `r`{.Agda} 选出尾部。
<!--ja-->
**定義** (`maskCons`{.Agda}) 関数 `maskCons`{.Agda} は、長さ `n`{.Agda} のマスクの列挙 `r`{.Agda} と、二つの半分に分けた添字から、長さ `suc n`{.Agda} のマスクを作る。左の半分にある添字は先頭ビット `false`{.Agda} を、右の半分にある添字は `true`{.Agda} を与え、半分の内部の位置が `r`{.Agda} を通して尾を選ぶ。
<!--/-->

```agda
maskCons : (n : ℕ) → (Fin (maskCount n) → Vec Bool n)
         → Fin (maskCount n) ⊎ Fin (maskCount n) → Vec Bool (suc n)

maskCons n r (inl j) = false ∷ r j
maskCons n r (inr j) = true  ∷ r j
```

<!--en-->
**Definition** (`maskAt`{.Agda}) The enumeration `maskAt`{.Agda} reads an index as a mask. At length zero the only mask is the empty vector. At length `suc n`{.Agda}, the index below `maskCount n + maskCount n`{.Agda} is split by `splitFin`{.Agda}, and `maskCons`{.Agda} applies the enumeration at length `n`{.Agda} to the part that remains. The reading is a definition that computes, not a theorem.
<!--zh-->
**定义** (`maskAt`{.Agda}) 枚举 `maskAt`{.Agda} 把索引读成掩码。长度为零时，唯一的掩码是空向量。长度为 `suc n`{.Agda} 时，小于 `maskCount n + maskCount n`{.Agda} 的索引由 `splitFin`{.Agda} 拆分，再由 `maskCons`{.Agda} 把长度为 `n`{.Agda} 处的枚举作用于剩下的部分。这个读法是一个会计算的定义，而不是定理。
<!--ja-->
**定義** (`maskAt`{.Agda}) 列挙 `maskAt`{.Agda} は添字をマスクとして読む。長さ零では唯一のマスクは空ベクトルである。長さ `suc n`{.Agda} では、`maskCount n + maskCount n`{.Agda} より小さい添字を `splitFin`{.Agda} で分割し、`maskCons`{.Agda} が残りの部分に長さ `n`{.Agda} での列挙を適用する。この読みは定理ではなく、計算される定義である。
<!--/-->

```agda
maskAt : (n : ℕ) → Fin (maskCount n) → Vec Bool n
maskAt 0    j = []
maskAt (suc n) j = maskCons n (maskAt n) (splitFin (maskCount n) j)
```

<!--en-->
**Lemma** (`mask-onto`{.Agda}) Every mask is read off some index, and the index is produced explicitly, with a path from the mask it reads to the given vector. The recursion follows the vector itself. For the empty vector the index is `zero`{.Agda}.
<!--zh-->
**引理** (`mask-onto`{.Agda}) 每个掩码都是从某个索引读出的，而且这个索引是显式给出的，并附有一条从它所读出的掩码到给定向量的路径。递归沿着向量本身进行。对空向量，索引是 `zero`{.Agda}。
<!--ja-->
**補題** (`mask-onto`{.Agda}) すべてのマスクは何らかの添字から読み出され、その添字は、読み出されるマスクから与えられたベクトルへのパスとともに、明示的に与えられる。再帰はベクトルそのものに沿って進む。空ベクトルに対する添字は `zero`{.Agda} である。
<!--/-->

```agda
mask-onto : (n : ℕ) (v : Vec Bool n) → Σ[ j ∶ Fin (maskCount n) ] (maskAt n j ≡ v)
mask-onto 0    []          = zero , refl
```

<!--en-->
**Proof** Let the vector be `false ∷ v`{.Agda}. The recursive call gives an index for `v`{.Agda}, which `joinFin`{.Agda} places in the left half. The path then has two steps. By `split-join`{.Agda}, splitting the joined index recovers the left half, so `maskCons`{.Agda} reads the first bit `false`{.Agda} and the recursive mask. The recursive path, carried under the first bit by `cong (false ∷_)`{.Agda}, reaches `false ∷ v`{.Agda}.
<!--zh-->
**证明** 设向量为 `false ∷ v`{.Agda}。递归调用给出 `v`{.Agda} 的一个索引，由 `joinFin`{.Agda} 把它放进左半。路径分两步。由 `split-join`{.Agda}，拆分合并后的索引恢复出左半，所以 `maskCons`{.Agda} 读出首位 `false`{.Agda} 与递归得到的掩码。递归的路径经 `cong (false ∷_)`{.Agda} 带到首位之下，到达 `false ∷ v`{.Agda}。
<!--ja-->
**証明** ベクトルを `false ∷ v`{.Agda} とする。再帰呼び出しが `v`{.Agda} の添字を与え、`joinFin`{.Agda} がそれを左の半分に置く。パスは二歩で組み立てる。`split-join`{.Agda} により、合成した添字を分割すると左の半分が復元されるので、`maskCons`{.Agda} は先頭ビット `false`{.Agda} と再帰で得たマスクを読む。再帰のパスを `cong (false ∷_)`{.Agda} で先頭ビットの下へ運ぶと、`false ∷ v`{.Agda} に届く。
<!--/-->

```agda
mask-onto (suc n) (false ∷ v) =
  joinFin (maskCount n) (inl (mask-onto n v .fst))
  , (cong (maskCons n (maskAt n)) (split-join (maskCount n) (inl (mask-onto n v .fst)))

     ∙ cong (false ∷_) (mask-onto n v .snd))
```

<!--en-->
The case `true ∷ v`{.Agda} is the same argument with the right half in place of the left. Together with the count, this says that the masks of a list of length `size`{.Agda} are covered by the indices `Fin (maskCount size)`{.Agda}.
<!--zh-->
情形 `true ∷ v`{.Agda} 是同一个论证，只是用右半代替左半。结合个数，这说明长度为 `size`{.Agda} 的清单的掩码被索引 `Fin (maskCount size)`{.Agda} 所覆盖。
<!--ja-->
`true ∷ v`{.Agda} の場合は、左の半分を右の半分に替えるだけで同じ議論になる。個数と合わせて、長さ `size`{.Agda} の一覧のマスクが添字 `Fin (maskCount size)`{.Agda} によって被覆されることがわかる。
<!--/-->

```agda
mask-onto (suc n) (true ∷ v)  =
  joinFin (maskCount n) (inr (mask-onto n v .fst))
  , (cong (maskCons n (maskAt n)) (split-join (maskCount n) (inr (mask-onto n v .fst)))
     ∙ cong (true ∷_) (mask-onto n v .snd))
```

<!--en-->
## Selecting entries by a mask

A mask turns a list `f : Fin n → X`{.Agda} into the sublist of the entries whose bit is `true`{.Agda}. The length of the sublist depends on the mask, so the selection returns it together with the entries, as a dependent pair `Σ[ k ∶ ℕ ] (Fin k → X)`{.Agda}. The length is produced by the recursion and is not counted separately. Two lemmas then say what the sublist contains: every selected entry comes from a position marked `true`{.Agda}, and every marked position is selected. Both lemmas return explicit data.

**Definition** (`selectStep`{.Agda}) Putting an entry `x`{.Agda} in front of a sublist `(k , g)`{.Agda} gives a sublist of length `suc k`{.Agda}.
<!--zh-->
## 按掩码选取条目

掩码把清单 `f : Fin n → X`{.Agda} 变成由比特为 `true`{.Agda} 的条目所组成的子清单。子清单的长度取决于掩码，所以选取运算把长度与条目一起作为依值对 `Σ[ k ∶ ℕ ] (Fin k → X)`{.Agda} 返回。长度由递归产生，不必另行计数。随后两条引理说明子清单里有什么：每个被选中的条目都来自标记为 `true`{.Agda} 的位置，而每个被标记的位置都被选中。两条引理都返回显式的数据。

**定义** (`selectStep`{.Agda}) 把条目 `x`{.Agda} 放在子清单 `(k , g)`{.Agda} 之前，得到长度为 `suc k`{.Agda} 的子清单。
<!--ja-->
## マスクによる項目の選択

マスクは、一覧 `f : Fin n → X`{.Agda} を、ビットが `true`{.Agda} である項目からなる部分一覧に変える。部分一覧の長さはマスクに依存するので、選択は長さを項目とともに依存対 `Σ[ k ∶ ℕ ] (Fin k → X)`{.Agda} として返す。長さは再帰が生み出すもので、別に数えることはしない。続く二つの補題が部分一覧の中身を述べる。選ばれた項目はどれも `true`{.Agda} と印の付いた位置から来ており、印の付いた位置はどれも選ばれている。どちらの補題も明示的なデータを返す。

**定義** (`selectStep`{.Agda}) 項目 `x`{.Agda} を部分一覧 `(k , g)`{.Agda} の前に置くと、長さ `suc k`{.Agda} の部分一覧が得られる。
<!--/-->

```agda
selectStep : {ℓ' : Level} {X : Type ℓ'} → X → Σ[ k ∶ ℕ ] (Fin k → X)
           → Σ[ k ∶ ℕ ] (Fin k → X)
selectStep {X = X} x (k , g) = suc k , h
  where
```

<!--en-->
The new entries `h`{.Agda} read `x`{.Agda} at `zero`{.Agda} and `g i`{.Agda} at `suc i`{.Agda}.
<!--zh-->
新的条目族 `h`{.Agda} 在 `zero`{.Agda} 处读出 `x`{.Agda}，在 `suc i`{.Agda} 处读出 `g i`{.Agda}。
<!--ja-->
新しい項目の族 `h`{.Agda} は、`zero`{.Agda} で `x`{.Agda} を、`suc i`{.Agda} で `g i`{.Agda} を読む。
<!--/-->

```agda
  h : Fin (suc k) → X

  h zero    = x
  h (suc i) = g i
```

<!--en-->
**Definition** (`select`{.Agda}) The selection recurses on the mask. The empty mask selects nothing, and the absurd pattern `λ ()`{.Agda} is the empty family. A leading `false`{.Agda} drops the head and selects from the shifted family `λ i → f (suc i)`{.Agda}. A leading `true`{.Agda} keeps the head, using `selectStep`{.Agda} on the selection from the shifted family.
<!--zh-->
**定义** (`select`{.Agda}) 选取运算对掩码递归。空掩码什么也不选，荒谬模式 `λ ()`{.Agda} 即空族。首位为 `false`{.Agda} 时舍弃头部，从移位后的族 `λ i → f (suc i)`{.Agda} 中选取。首位为 `true`{.Agda} 时保留头部，对移位后的族的选取结果使用 `selectStep`{.Agda}。
<!--ja-->
**定義** (`select`{.Agda}) 選択はマスクについて再帰する。空のマスクは何も選ばず、不条理パターン `λ ()`{.Agda} が空の族である。先頭が `false`{.Agda} なら先頭を捨てて、ずらした族 `λ i → f (suc i)`{.Agda} から選ぶ。先頭が `true`{.Agda} なら先頭を残し、ずらした族からの選択結果に `selectStep`{.Agda} を使う。
<!--/-->

```agda
select : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) → (Fin n → X) → Vec Bool n
       → Σ[ k ∶ ℕ ] (Fin k → X)
select 0    f v           = zero , λ ()

select (suc n) f (false ∷ v) = select n (λ i → f (suc i)) v
select (suc n) f (true ∷ v)  = selectStep (f zero) (select n (λ i → f (suc i)) v)
```

<!--en-->
**Lemma** (`select-out`{.Agda}) Every position `j`{.Agda} of the selection comes from a position `i`{.Agda} of the original list whose bit is `true`{.Agda}, and the selected entry at `j`{.Agda} is the entry `f i`{.Agda}. The statement is data: the position `i`{.Agda} is given, together with both facts. In the empty case there is no position `j`{.Agda}.
<!--zh-->
**引理** (`select-out`{.Agda}) 选取结果的每个位置 `j`{.Agda} 都来自原清单中比特为 `true`{.Agda} 的某个位置 `i`{.Agda}，并且 `j`{.Agda} 处被选中的条目就是条目 `f i`{.Agda}。这个陈述是数据：位置 `i`{.Agda} 连同两条事实一并给出。在空的情形中，不存在位置 `j`{.Agda}。
<!--ja-->
**補題** (`select-out`{.Agda}) 選択結果のどの位置 `j`{.Agda} も、元の一覧の、ビットが `true`{.Agda} である位置 `i`{.Agda} から来ており、`j`{.Agda} で選ばれた項目は項目 `f i`{.Agda} である。この主張はデータであり、位置 `i`{.Agda} が二つの事実とともに与えられる。空の場合には位置 `j`{.Agda} は存在しない。
<!--/-->

```agda
select-out : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (v : Vec Bool n)
             (j : Fin (select n f v .fst))
           → Σ[ i ∶ Fin n ] ((lookup i v ≡ true) × (select n f v .snd j ≡ f i))

select-out 0    f []          ()
```

<!--en-->
**Proof** The proof follows the recursion of `select`{.Agda}. If the first bit is `false`{.Agda}, the head was dropped, so the recursive answer for the shifted family is moved from position `i`{.Agda} to position `suc i`{.Agda} of the full list.
<!--zh-->
**证明** 证明沿着 `select`{.Agda} 的递归进行。若首位是 `false`{.Agda}，头部已被舍弃，所以移位后的族的递归答案要从位置 `i`{.Agda} 移到完整清单的位置 `suc i`{.Agda}。
<!--ja-->
**証明** 証明は `select`{.Agda} の再帰に沿って進む。先頭ビットが `false`{.Agda} なら先頭は捨てられているので、ずらした族に対する再帰の答えを、位置 `i`{.Agda} から完全な一覧の位置 `suc i`{.Agda} へ移す。
<!--/-->

```agda
select-out (suc n) f (false ∷ v) j       = step (select-out n (λ i → f (suc i)) v j)
  where
```

<!--en-->
The local function `step`{.Agda} performs this relocation on the triple of data.
<!--zh-->
局部函数 `step`{.Agda} 对这个三元数据作此重定位。
<!--ja-->
局所関数 `step`{.Agda} は、この三つ組のデータに対してこの移動を行う。
<!--/-->

```agda
  step : Σ[ i ∶ Fin n ] ((lookup i v ≡ true)
           × (select n (λ i → f (suc i)) v .snd j ≡ f (suc i)))

       → Σ[ i ∶ Fin (suc n) ] ((lookup i (false ∷ v) ≡ true)
           × (select (suc n) f (false ∷ v) .snd j ≡ f i))
  step (i , e , q) = suc i , (e , q)
```

<!--en-->
If the first bit is `true`{.Agda}, the position `zero`{.Agda} of the selection is the head itself, and both equations hold by `refl`{.Agda}. A position `suc j`{.Agda} lies in the selection from the tail and is answered there and relocated as before.
<!--zh-->
若首位是 `true`{.Agda}，选取结果的位置 `zero`{.Agda} 就是头部本身，两个等式都由 `refl`{.Agda} 成立。位置 `suc j`{.Agda} 属于从尾部作出的选取，在那里得到回答，再像前面一样重定位。
<!--ja-->
先頭ビットが `true`{.Agda} なら、選択結果の位置 `zero`{.Agda} は先頭そのものであり、二つの等式はどちらも `refl`{.Agda} で成り立つ。位置 `suc j`{.Agda} は尾からの選択に属し、そこで答えを得て、先ほどと同じように移される。
<!--/-->

```agda
select-out (suc n) f (true ∷ v)  zero    = zero , (refl , refl)
select-out (suc n) f (true ∷ v)  (suc j) = step (select-out n (λ i → f (suc i)) v j)

  where
```

<!--en-->
In this case the relocation has the head present, so it is stated for `true ∷ v`{.Agda}; apart from that it is the same.
<!--zh-->
在这个情形里重定位时头部在场，所以它针对 `true ∷ v`{.Agda} 陈述；除此以外与前面相同。
<!--ja-->
この場合は移動の際に先頭が存在するので、`true ∷ v`{.Agda} について述べる。それ以外は同じである。
<!--/-->

```agda
  step : Σ[ i ∶ Fin n ] ((lookup i v ≡ true)
           × (select n (λ i → f (suc i)) v .snd j ≡ f (suc i)))
       → Σ[ i ∶ Fin (suc n) ] ((lookup i (true ∷ v) ≡ true)
           × (select (suc n) f (true ∷ v) .snd (suc j) ≡ f i))

  step (i , e , q) = suc i , (e , q)
```

<!--en-->
**Lemma** (`select-in`{.Agda}) Conversely, if the bit at position `i`{.Agda} is `true`{.Agda}, then the selection contains the entry `f i`{.Agda}: some position `j`{.Agda} of the selection holds it. Again the position is returned as data. A position in an empty list is absurd.
<!--zh-->
**引理** (`select-in`{.Agda}) 反过来，若位置 `i`{.Agda} 的比特是 `true`{.Agda}，则选取结果包含条目 `f i`{.Agda}：选取结果的某个位置 `j`{.Agda} 持有它。位置同样作为数据返回。空清单中的位置是荒谬的。
<!--ja-->
**補題** (`select-in`{.Agda}) 逆に、位置 `i`{.Agda} のビットが `true`{.Agda} なら、選択結果は項目 `f i`{.Agda} を含む。つまり選択結果のある位置 `j`{.Agda} がそれを保持する。ここでも位置はデータとして返される。空の一覧の位置は不条理である。
<!--/-->

```agda
select-in : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (v : Vec Bool n)
            (i : Fin n) → lookup i v ≡ true
          → Σ[ j ∶ Fin (select n f v .fst) ] (select n f v .snd j ≡ f i)
select-in 0    f []          ()      e
```

<!--en-->
**Proof** If the first bit is `false`{.Agda} and the position is `zero`{.Agda}, the hypothesis `e`{.Agda} says that `false`{.Agda} equals `true`{.Agda}, which `false≢true`{.Agda} refutes. A shifted position recurses on the tail. If the first bit is `true`{.Agda}, the head is selected at `zero`{.Agda}, and a position `suc i`{.Agda} is found in the tail and moved one place to the right by `step`{.Agda}.
<!--zh-->
**证明** 若首位是 `false`{.Agda} 而位置是 `zero`{.Agda}，则假设 `e`{.Agda} 说 `false`{.Agda} 等于 `true`{.Agda}，这被 `false≢true`{.Agda} 反驳。移位后的位置对尾部递归。若首位是 `true`{.Agda}，头部在 `zero`{.Agda} 处被选中，而位置 `suc i`{.Agda} 在尾部中找到，并由 `step`{.Agda} 右移一位。
<!--ja-->
**証明** 先頭ビットが `false`{.Agda} で位置が `zero`{.Agda} なら、仮定 `e`{.Agda} は `false`{.Agda} が `true`{.Agda} に等しいと述べるが、`false≢true`{.Agda} がこれを反駁する。ずれた位置は尾について再帰する。先頭ビットが `true`{.Agda} なら先頭は `zero`{.Agda} で選ばれ、位置 `suc i`{.Agda} は尾の中で見つかって `step`{.Agda} により一つ右へ移される。
<!--/-->

```agda
select-in (suc n) f (false ∷ v) zero    e = ⊥₀-rec (false≢true e)
select-in (suc n) f (false ∷ v) (suc i) e = select-in n (λ i → f (suc i)) v i e
select-in (suc n) f (true ∷ v)  zero    e = zero , refl
select-in (suc n) f (true ∷ v)  (suc i) e = step (select-in n (λ i → f (suc i)) v i e)
  where
```

<!--en-->
The function `step`{.Agda} adds one to the selected position found in the tail, because the selection now starts with the head.
<!--zh-->
函数 `step`{.Agda} 把在尾部中找到的被选位置加一，因为选取结果现在以头部开头。
<!--ja-->
関数 `step`{.Agda} は、尾の中で見つかった選択位置に一を足す。選択結果が先頭から始まるようになったからである。
<!--/-->

```agda
  step : Σ[ j ∶ Fin (select n (λ i → f (suc i)) v .fst) ]
           (select n (λ i → f (suc i)) v .snd j ≡ f (suc i))
       → Σ[ j ∶ Fin (select (suc n) f (true ∷ v) .fst) ]
           (select (suc n) f (true ∷ v) .snd j ≡ f (suc i))
  step (j , q) = suc j , q
```

<!--en-->
**Definition** (`marks`{.Agda}) The function `marks`{.Agda} runs the selection backwards. A verdict `d : X → Bool`{.Agda} on the entries of a list is recorded as a mask, one bit per position: the head gets the verdict on the head, and the recursion handles the shifted family.
<!--zh-->
**定义** (`marks`{.Agda}) 函数 `marks`{.Agda} 把选取运算倒过来进行。对清单条目的判定 `d : X → Bool`{.Agda} 被记录成一个掩码，每个位置一位：头部得到对头部的判定，递归处理移位后的族。
<!--ja-->
**定義** (`marks`{.Agda}) 関数 `marks`{.Agda} は選択を逆向きに行う。一覧の項目についての判定 `d : X → Bool`{.Agda} を、各位置に一ビットのマスクとして記録する。先頭には先頭に対する判定が入り、再帰がずらした族を処理する。
<!--/-->

```agda
marks : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) → (Fin n → X) → (X → Bool) → Vec Bool n
marks 0    f d = []
marks (suc n) f d = d (f zero) ∷ marks n (λ i → f (suc i)) d
```

<!--en-->
**Lemma** (`marks-lookup`{.Agda}) The mask answers the verdict at every position: bit `i`{.Agda} of `marks n f d`{.Agda} is `d (f i)`{.Agda}. The head is `refl`{.Agda}, and deeper positions recurse on the shifted family.
<!--zh-->
**引理** (`marks-lookup`{.Agda}) 这个掩码在每个位置上都回答了判定：`marks n f d`{.Agda} 的第 `i`{.Agda} 位是 `d (f i)`{.Agda}。头部由 `refl`{.Agda} 成立，更深的位置对移位后的族递归。
<!--ja-->
**補題** (`marks-lookup`{.Agda}) このマスクはすべての位置で判定に答えている。`marks n f d`{.Agda} の第 `i`{.Agda} ビットは `d (f i)`{.Agda} である。先頭は `refl`{.Agda} で、より深い位置はずらした族について再帰する。
<!--/-->

```agda
marks-lookup : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (d : X → Bool)
               (i : Fin n) → lookup i (marks n f d) ≡ d (f i)

marks-lookup (suc n) f d zero    = refl
marks-lookup (suc n) f d (suc i) = marks-lookup n (λ i → f (suc i)) d i
```

<!--en-->
## Deciding finitely many propositions

A mask is made of bits, but the logic delivers decisions only inside the sheaf existential: `excluded-middle Q`{.Agda} is an element of `∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]`{.Agda}. This section turns finitely many such decisions into one decision of a whole vector, still inside a single sheaf existential. The type `Dec′ X`{.Agda} is the plain sum of a proof and a refutation, with no truncation, so a decision in hand is data, and the sheaf existential asserts only that the data exists.

**Construction** (`Dec′`{.Agda} `toBool`{.Agda})

- `Dec′`{.Agda} is an explicit decision of a type: a proof, or a refutation.
- `toBool`{.Agda} forgets the evidence and records `true`{.Agda} for a proof and `false`{.Agda} for a refutation.
<!--zh-->
## 判定有限多个命题

掩码由比特组成，但逻辑只在层化存在量化之内给出判定：`excluded-middle Q`{.Agda} 是 `∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]`{.Agda} 的一个元素。本节把有限多个这样的判定变成对整个向量的一个判定，并且仍然落在同一个层化存在量化之内。类型 `Dec′ X`{.Agda} 是证明与反驳的朴素和，不含截断，所以拿在手里的判定是数据，而层化存在量化只断言这份数据存在。

**构造** (`Dec′`{.Agda} `toBool`{.Agda})

- `Dec′`{.Agda} 是一个类型的显式判定：一个证明，或一个反驳。
- `toBool`{.Agda} 丢弃证据，对证明记录 `true`{.Agda}，对反驳记录 `false`{.Agda}。
<!--ja-->
## 有限個の命題の判定

マスクはビットからなるが、論理が判定を与えるのは層化存在量化の内部だけである。`excluded-middle Q`{.Agda} は `∥ ⟨ Q ⟩ ⊎ ⟨ ¬ Q ⟩ ∥♯[ ℓ ]`{.Agda} の元である。この節は、そのような判定を有限個まとめて、ベクトル全体についての一つの判定にする。それも一つの層化存在量化の内部にとどまる。型 `Dec′ X`{.Agda} は証明と反駁の素朴な直和で、切り詰めを含まない。したがって手元の判定はデータであり、層化存在量化はそのデータが存在することだけを主張する。

**構成** (`Dec′`{.Agda} `toBool`{.Agda})

- `Dec′`{.Agda} は型の明示的な判定、すなわち証明か反駁である。
- `toBool`{.Agda} は証拠を捨て、証明には `true`{.Agda} を、反駁には `false`{.Agda} を記録する。
<!--/-->

```agda
Dec′ : ∀ {ℓx} → Type ℓx → Type ℓx
Dec′ X = X ⊎ (X → ⊥₀)

toBool : ∀ {ℓx} {X : Type ℓx} → Dec′ X → Bool
toBool (inl _) = true
toBool (inr _) = false
```

<!--en-->
**Lemma** (`toBool-sound`{.Agda}) If the bit of a decision is `true`{.Agda}, the decision was a proof, and we recover an element of the type. The refutation case is impossible, because the hypothesis would say that `false`{.Agda} equals `true`{.Agda}.
<!--zh-->
**引理** (`toBool-sound`{.Agda}) 若一个判定的比特是 `true`{.Agda}，则该判定是一个证明，于是我们取回该类型的一个元素。反驳的情形不可能出现，因为假设会说 `false`{.Agda} 等于 `true`{.Agda}。
<!--ja-->
**補題** (`toBool-sound`{.Agda}) 判定のビットが `true`{.Agda} なら、その判定は証明であり、型の元を取り出せる。反駁の場合は起こり得ない。仮定が `false`{.Agda} と `true`{.Agda} が等しいと述べることになるからである。
<!--/-->

```agda
toBool-sound : ∀ {ℓx} {X : Type ℓx} (d : Dec′ X) → toBool d ≡ true → X
toBool-sound (inl x) _ = x
toBool-sound (inr _) e = ⊥₀-rec (false≢true e)
```

<!--en-->
**Lemma** (`toBool-true`{.Agda}) Conversely, a proof of the type forces the bit to be `true`{.Agda}. In the refutation case, the refutation applied to the proof gives the empty type.
<!--zh-->
**引理** (`toBool-true`{.Agda}) 反过来，该类型的一个证明迫使比特为 `true`{.Agda}。在反驳的情形，把反驳作用于证明就得到空类型。
<!--ja-->
**補題** (`toBool-true`{.Agda}) 逆に、その型の証明があればビットは `true`{.Agda} になる。反駁の場合は、反駁を証明に適用すると空型が得られる。
<!--/-->

```agda
toBool-true : ∀ {ℓx} {X : Type ℓx} (d : Dec′ X) → X → toBool d ≡ true
toBool-true (inl _) _ = refl
toBool-true (inr n) x = ⊥₀-rec (n x)
```

<!--en-->
**Lemma** (`toBool-false`{.Agda}) Dually, a refutation of the type forces the bit to be `false`{.Agda}. In the proof case, the refutation applied to the proof gives the empty type.
<!--zh-->
**引理** (`toBool-false`{.Agda}) 对偶地，该类型的一个反驳迫使比特为 `false`{.Agda}。在证明的情形，把反驳作用于证明就得到空类型。
<!--ja-->
**補題** (`toBool-false`{.Agda}) 双対的に、その型の反駁があればビットは `false`{.Agda} になる。証明の場合は、反駁を証明に適用すると空型が得られる。
<!--/-->

```agda
toBool-false : ∀ {ℓx} {X : Type ℓx} (d : Dec′ X) → (X → ⊥₀) → toBool d ≡ false
toBool-false (inl x) n = ⊥₀-rec (n x)
toBool-false (inr _) n = refl
```

<!--en-->
A row of bits can also be measured by a number. This measure is used below to prove a well-foundedness by induction on natural numbers.

**Definition** (`b2n`{.Agda}) A bit is read as a number: `false`{.Agda} as `0`{.Agda} and `true`{.Agda} as `1`{.Agda}.
<!--zh-->
一行比特也可以用一个数来度量。下文用这个度量，借自然数上的归纳来证明一个良基性。

**定义** (`b2n`{.Agda}) 把比特读成数：`false`{.Agda} 读成 `0`{.Agda}，`true`{.Agda} 读成 `1`{.Agda}。
<!--ja-->
ビットの列は数で測ることもできる。この尺度は後で、自然数についての帰納法によってある整礎性を示すのに使う。

**定義** (`b2n`{.Agda}) ビットを数として読む。`false`{.Agda} は `0`{.Agda}、`true`{.Agda} は `1`{.Agda} である。
<!--/-->

```agda
b2n : Bool → ℕ
b2n false = 0
b2n true  = 1
```

<!--en-->
**Definition** (`count`{.Agda}) The count of a row of bits `u : Fin n → Bool`{.Agda} is the sum of its bits, that is, the number of positions at which `u`{.Agda} is `true`{.Agda}.
<!--zh-->
**定义** (`count`{.Agda}) 一行比特 `u : Fin n → Bool`{.Agda} 的计数是它各比特之和，即 `u`{.Agda} 取 `true`{.Agda} 的位置的个数。
<!--ja-->
**定義** (`count`{.Agda}) ビットの列 `u : Fin n → Bool`{.Agda} の計数はそのビットの和、すなわち `u`{.Agda} が `true`{.Agda} となる位置の個数である。
<!--/-->

```agda
count : (n : ℕ) → (Fin n → Bool) → ℕ
count zero    u = 0
count (suc n) u = b2n (u zero) + count n (λ k → u (suc k))
```

<!--en-->
**Lemma** (`b2n-≤`{.Agda}) If `b`{.Agda} being `true`{.Agda} forces `c`{.Agda} to be `true`{.Agda}, then `b2n b ≤ b2n c`{.Agda}. For `b = false`{.Agda} the left side is `0`{.Agda}. For `b = true`{.Agda} the hypothesis makes `c`{.Agda} equal to `true`{.Agda}, and both sides are `1`{.Agda}.
<!--zh-->
**引理** (`b2n-≤`{.Agda}) 若 `b`{.Agda} 为 `true`{.Agda} 迫使 `c`{.Agda} 为 `true`{.Agda}，则 `b2n b ≤ b2n c`{.Agda}。当 `b = false`{.Agda} 时左边是 `0`{.Agda}。当 `b = true`{.Agda} 时，假设使 `c`{.Agda} 等于 `true`{.Agda}，两边都是 `1`{.Agda}。
<!--ja-->
**補題** (`b2n-≤`{.Agda}) `b`{.Agda} が `true`{.Agda} であることから `c`{.Agda} が `true`{.Agda} であることが従うなら、`b2n b ≤ b2n c`{.Agda} である。`b = false`{.Agda} なら左辺は `0`{.Agda} である。`b = true`{.Agda} なら仮定により `c`{.Agda} は `true`{.Agda} に等しく、両辺とも `1`{.Agda} である。
<!--/-->

```agda
b2n-≤ : (b c : Bool) → (b ≡ true → c ≡ true) → b2n b ≤ b2n c
b2n-≤ false c h = zero-≤
b2n-≤ true  c h = subst (λ x → 1 ≤ b2n x) (sym (h refl)) ≤-refl
```

<!--en-->
**Lemma** (`count-≤`{.Agda}) Counting is monotone: if every position at which `u`{.Agda} is `true`{.Agda} is also one at which `v`{.Agda} is `true`{.Agda}, then `count n u ≤ count n v`{.Agda}. By induction on `n`{.Agda}, `≤-+-≤`{.Agda} adds the comparison `b2n-≤`{.Agda} of the first bits to the comparison of the rest.
<!--zh-->
**引理** (`count-≤`{.Agda}) 计数是单调的：若 `u`{.Agda} 取 `true`{.Agda} 的每个位置也是 `v`{.Agda} 取 `true`{.Agda} 的位置，则 `count n u ≤ count n v`{.Agda}。对 `n`{.Agda} 归纳，`≤-+-≤`{.Agda} 把首位比特的比较 `b2n-≤`{.Agda} 与其余部分的比较相加。
<!--ja-->
**補題** (`count-≤`{.Agda}) 計数は単調である。`u`{.Agda} が `true`{.Agda} となる位置がどれも `v`{.Agda} が `true`{.Agda} となる位置でもあるなら、`count n u ≤ count n v`{.Agda} である。`n`{.Agda} についての帰納法で、`≤-+-≤`{.Agda} が先頭のビットの比較 `b2n-≤`{.Agda} を残りの比較に足し合わせる。
<!--/-->

```agda
count-≤ : (n : ℕ) (u v : Fin n → Bool) → ((k : Fin n) → u k ≡ true → v k ≡ true)
        → count n u ≤ count n v
count-≤ zero    u v h = ≤-refl
count-≤ (suc n) u v h = ≤-+-≤ (b2n-≤ (u zero) (v zero) (h zero))
  (count-≤ n (λ k → u (suc k)) (λ k → v (suc k)) (λ k → h (suc k)))
```

<!--en-->
**Lemma** (`count-<`{.Agda}) Counting is strictly monotone as soon as, in addition, some position `j`{.Agda} is `false`{.Agda} in `u`{.Agda} and `true`{.Agda} in `v`{.Agda}: then `count n u < count n v`{.Agda}. The proof is by induction on `j`{.Agda}. If `j`{.Agda} is the first position, the first bits are `0`{.Agda} and `1`{.Agda}, so the first summand is strictly smaller (`head`{.Agda}), and `<-+-≤`{.Agda} adds the comparison `count-≤`{.Agda} of the rest.
<!--zh-->
**引理** (`count-<`{.Agda}) 若此外还有某个位置 `j`{.Agda} 在 `u`{.Agda} 中为 `false`{.Agda}、在 `v`{.Agda} 中为 `true`{.Agda}，则计数严格单调：`count n u < count n v`{.Agda}。证明对 `j`{.Agda} 归纳。若 `j`{.Agda} 是首位，则首位比特分别是 `0`{.Agda} 与 `1`{.Agda}，所以首项严格更小 (`head`{.Agda})，再由 `<-+-≤`{.Agda} 加上其余部分的比较 `count-≤`{.Agda}。
<!--ja-->
**補題** (`count-<`{.Agda}) さらにある位置 `j`{.Agda} が `u`{.Agda} では `false`{.Agda}、`v`{.Agda} では `true`{.Agda} であれば、計数は真に単調である。すなわち `count n u < count n v`{.Agda} である。証明は `j`{.Agda} についての帰納法による。`j`{.Agda} が先頭の位置なら、先頭のビットは `0`{.Agda} と `1`{.Agda} なので先頭の項は真に小さく (`head`{.Agda})、`<-+-≤`{.Agda} が残りの比較 `count-≤`{.Agda} を足し合わせる。
<!--/-->

```agda
count-< : (n : ℕ) (u v : Fin n → Bool) → ((k : Fin n) → u k ≡ true → v k ≡ true)
        → (j : Fin n) → u j ≡ false → v j ≡ true → count n u < count n v
count-< (suc n) u v h zero    uj vj = <-+-≤ head
  (count-≤ n (λ k → u (suc k)) (λ k → v (suc k)) (λ k → h (suc k)))
  where
```

<!--en-->
The comparison `head`{.Agda} of the first summands rewrites the two first bits along `uj`{.Agda} and `vj`{.Agda} to `false`{.Agda} and `true`{.Agda}, where `0 < 1`{.Agda} holds by `≤-refl`{.Agda}.
<!--zh-->
首项的比较 `head`{.Agda} 沿 `uj`{.Agda} 与 `vj`{.Agda} 把两个首位比特改写为 `false`{.Agda} 与 `true`{.Agda}，此时 `0 < 1`{.Agda} 由 `≤-refl`{.Agda} 成立。
<!--ja-->
先頭の項の比較 `head`{.Agda} は、二つの先頭ビットを `uj`{.Agda} と `vj`{.Agda} に沿って `false`{.Agda} と `true`{.Agda} に書き換える。そこでは `0 < 1`{.Agda} が `≤-refl`{.Agda} で成り立つ。
<!--/-->

```agda
  head : b2n (u zero) < b2n (v zero)
  head = subst2 (λ x y → b2n x < b2n y) (sym uj) (sym vj) ≤-refl
```

<!--en-->
Otherwise the first bits are compared by `b2n-≤`{.Agda}, and the remaining bits strictly, by the induction hypothesis at the position `j`{.Agda} of the shorter row. `≤-+k`{.Agda} and `<-k+`{.Agda} add the other summand to each comparison, and `≤<-trans`{.Agda} chains them.
<!--zh-->
否则，首位比特由 `b2n-≤`{.Agda} 比较，其余比特则由较短一行在位置 `j`{.Agda} 处的归纳假设严格比较。`≤-+k`{.Agda} 与 `<-k+`{.Agda} 给每个比较加上另一项，`≤<-trans`{.Agda} 把它们串联起来。
<!--ja-->
そうでなければ、先頭のビットは `b2n-≤`{.Agda} で比べ、残りのビットは短い方の列の位置 `j`{.Agda} での帰納法の仮定により真に比べる。`≤-+k`{.Agda} と `<-k+`{.Agda} がそれぞれの比較にもう一方の項を足し、`≤<-trans`{.Agda} がそれらをつなぐ。
<!--/-->

```agda
count-< (suc n) u v h (suc j) uj vj = ≤<-trans (≤-+k (b2n-≤ (u zero) (v zero) (h zero)))
  (<-k+ (count-< n (λ k → u (suc k)) (λ k → v (suc k)) (λ k → h (suc k)) j uj vj))
```

<!--en-->
**Lemma** (`finChoice`{.Agda}) Finite choice for the sheaf existential: if each of finitely many types `B i`{.Agda} has an element in the sense of `∥ B i ∥♯[ ℓ ]`{.Agda}, then the dependent function type `(i : Fin n) → B i`{.Agda} has an element in the same sense. The proof is by induction on `n`{.Agda}, and for `n = zero`{.Agda} the empty function is the witness.
<!--zh-->
**引理** (`finChoice`{.Agda}) 层化存在量化的有限选择：若有限多个类型 `B i`{.Agda} 中的每一个在 `∥ B i ∥♯[ ℓ ]`{.Agda} 的意义下都有元素，则依值函数类型 `(i : Fin n) → B i`{.Agda} 在同一意义下有元素。证明对 `n`{.Agda} 归纳，当 `n = zero`{.Agda} 时，空函数就是见证。
<!--ja-->
**補題** (`finChoice`{.Agda}) 層化存在量化に関する有限選択。有限個の型 `B i`{.Agda} のそれぞれが `∥ B i ∥♯[ ℓ ]`{.Agda} の意味で元をもつなら、依存関数型 `(i : Fin n) → B i`{.Agda} も同じ意味で元をもつ。証明は `n`{.Agda} についての帰納法で、`n = zero`{.Agda} では空関数が証人である。
<!--/-->

```agda
finChoice : ∀ {ℓb} (n : ℕ) (B : Fin n → Type ℓb)
          → ((i : Fin n) → ∥ B i ∥♯[ ℓ ]) → ∥ ((i : Fin n) → B i) ∥♯[ ℓ ]
finChoice zero    B h = ∣ (λ ()) ∣♯
```

<!--en-->
**Proof** For a successor, use `bind♯`{.Agda} to obtain an element `b₀`{.Agda} of `B zero`{.Agda}. The induction hypothesis, applied to the tail, gives a function on the later positions in the sheaf existential, and `map♯`{.Agda} prepends `b₀`{.Agda} to it. Both steps stay inside the sheaf existential, so no element is ever extracted from it.
<!--zh-->
**证明** 对后继，用 `bind♯`{.Agda} 取得 `B zero`{.Agda} 的一个元素 `b₀`{.Agda}。把归纳假设用于尾部，得到层化存在量化中关于后面各位置的函数，再用 `map♯`{.Agda} 把 `b₀`{.Agda} 接在它前面。两步都停留在层化存在量化之内，所以从不从中取出元素。
<!--ja-->
**証明** 後者の場合、`bind♯`{.Agda} で `B zero`{.Agda} の元 `b₀`{.Agda} を得る。尾に帰納法の仮定を適用すると、後ろの位置についての関数が層化存在量化の中で得られ、`map♯`{.Agda} がその先頭に `b₀`{.Agda} を付ける。二つの歩みはどちらも層化存在量化の内部にとどまるので、そこから元を取り出すことはない。
<!--/-->

```agda
finChoice (suc n) B h =
  bind♯ (h zero) λ b₀ → map♯ (λ g → cons b₀ g) (finChoice n (λ i → B (suc i)) (λ i → h (suc i)))
  where
```

<!--en-->
The helper `cons`{.Agda} extends a function on the tail positions by the value `b₀`{.Agda} at `zero`{.Agda}.
<!--zh-->
辅助函数 `cons`{.Agda} 把尾部各位置上的函数扩张为在 `zero`{.Agda} 处取值 `b₀`{.Agda} 的函数。
<!--ja-->
補助関数 `cons`{.Agda} は、尾の位置上の関数を、`zero`{.Agda} で値 `b₀`{.Agda} をとるように拡張する。
<!--/-->

```agda
  cons : B zero → ((i : Fin n) → B (suc i)) → (i : Fin (suc n)) → B i
  cons b₀ g zero    = b₀
  cons b₀ g (suc i) = g i
```

<!--en-->
**Lemma** (`decisions`{.Agda}) For a family `Q`{.Agda} of propositions at level `ℓ-suc ℓ`{.Agda} indexed by `Fin n`{.Agda}, each with a small copy `sQ i`{.Agda}, there is, in the sheaf existential, an explicit decision `Dec′ ⟨ Q i ⟩`{.Agda} at every position. This is `finChoice`{.Agda} applied to the free excluded middle `excluded-middleˢ`{.Agda} at each position. It is the point where classical reasoning enters the construction of masks, and every consumer must have a null goal.
<!--zh-->
**引理** (`decisions`{.Agda}) 对以 `Fin n`{.Agda} 为指标、等级为 `ℓ-suc ℓ`{.Agda} 且各自带有小副本 `sQ i`{.Agda} 的命题族 `Q`{.Agda}，在层化存在量化之中，每个位置上都有一个显式判定 `Dec′ ⟨ Q i ⟩`{.Agda}。这是把 `finChoice`{.Agda} 用于每个位置上免费的排中律 `excluded-middleˢ`{.Agda}。经典推理正是在这里进入掩码的构造，因此每个使用者的目标都必须是零化命题。
<!--ja-->
**補題** (`decisions`{.Agda}) `Fin n`{.Agda} で添字づけられた、レベル `ℓ-suc ℓ`{.Agda} の命題の族 `Q`{.Agda} で、各命題が小さな複製 `sQ i`{.Agda} をもつものに対し、層化存在量化の中で、すべての位置に明示的な判定 `Dec′ ⟨ Q i ⟩`{.Agda} が存在する。これは各位置の無償の排中律 `excluded-middleˢ`{.Agda} に `finChoice`{.Agda} を適用したものである。古典的推論がマスクの構成に入るのはここであり、利用する側のゴールは必ず零化命題でなければならない。
<!--/-->

```agda
decisions : (n : ℕ) (Q : Fin n → hProp (ℓ-suc ℓ)) → ((i : Fin n) → hasSize ℓ (Q i))
          → ∥ ((i : Fin n) → Dec′ ⟨ Q i ⟩) ∥♯[ ℓ ]
decisions n Q sQ = finChoice n (λ i → Dec′ ⟨ Q i ⟩) (λ i → excluded-middleˢ (Q i) (sQ i))
```

<!--en-->
The same free excluded middle gives least witnesses for any strict well-order `w`{.Agda} whose carrier has a small presentation. The search `leastExistsBy`{.Agda} of the chapter on well-orders needs, at each element `a`{.Agda}, a decision whether a smaller witness exists, `Smaller w P a`{.Agda}. That proposition lives at a large level, but it has a small copy once the order and the property have small copies. The submodule below fixes `w`{.Agda}.
<!--zh-->
同样免费的排中律，为载体有小呈现的任意严格良序 `w`{.Agda} 给出极小见证。良序一章的搜索 `leastExistsBy`{.Agda} 需要在每个元素 `a`{.Agda} 处判定是否存在更小的见证，即 `Smaller w P a`{.Agda}。这个命题位于大的等级，但只要序与性质都有小副本，它就有小副本。下面的子模块固定 `w`{.Agda}。
<!--ja-->
同じ無償の排中律は、台が小さな提示をもつ任意の狭義整列順序 `w`{.Agda} について最小の証人を与える。整列順序の章の探索 `leastExistsBy`{.Agda} は、各要素 `a`{.Agda} で、より小さい証人が存在するか、すなわち `Smaller w P a`{.Agda} の判定を必要とする。この命題は大きなレベルにあるが、順序と性質が小さな複製をもてば小さな複製をもつ。以下の部分モジュールは `w`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {ℓc : Level} {A : Type ℓc} (w : SWO♯ {ℓc} A) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside the submodule the fields of `w`{.Agda} are in scope: the relation `_<∙_`{.Agda}, its trichotomy `tri∙`{.Agda}, irreflexivity `irr∙`{.Agda} and transitivity `trans∙`{.Agda}.
<!--zh-->
在子模块内部，`w`{.Agda} 的字段都在作用域中：关系 `_<∙_`{.Agda}、三分律 `tri∙`{.Agda}、非自反性 `irr∙`{.Agda} 与传递性 `trans∙`{.Agda}。
<!--ja-->
部分モジュールの内部では `w`{.Agda} のフィールドが使える。関係 `_<∙_`{.Agda}、三分律 `tri∙`{.Agda}、非反射性 `irr∙`{.Agda}、推移性 `trans∙`{.Agda} である。
<!--/-->

```agda
  open SWO♯ w
```

<!--en-->
**Lemma** (`lt-small`{.Agda}) The sheaf existential of the relation, `∥ a <∙ b ∥♯ₚ[ ℓ ]`{.Agda}, has a small copy. Trichotomy compares `a`{.Agda} and `b`{.Agda} in the sheaf existential, and `triDec`{.Agda} turns the outcome into a decision of `a <∙ b`{.Agda}: a proof in the `lt` case and a refutation in the other two. This decides the sheaf existential itself, which is null, so `decided-small`{.Agda} produces the copy. The lemma is sealed with `opaque`{.Agda}, because consumers use only its type.
<!--zh-->
**引理** (`lt-small`{.Agda}) 关系的层化存在量化 `∥ a <∙ b ∥♯ₚ[ ℓ ]`{.Agda} 有小副本。三分律在层化存在量化之中比较 `a`{.Agda} 与 `b`{.Agda}，`triDec`{.Agda} 把比较结果变成 `a <∙ b`{.Agda} 的判定：`lt` 情形给出证明，另外两种情形给出反驳。这就判定了零化的层化存在量化本身，于是 `decided-small`{.Agda} 给出副本。这个引理用 `opaque`{.Agda} 封装，因为使用者只用到它的类型。
<!--ja-->
**補題** (`lt-small`{.Agda}) 関係の層化存在量化 `∥ a <∙ b ∥♯ₚ[ ℓ ]`{.Agda} は小さな複製をもつ。三分律が層化存在量化の中で `a`{.Agda} と `b`{.Agda} を比べ、`triDec`{.Agda} がその結果を `a <∙ b`{.Agda} の判定に変える。`lt` の場合は証明、他の二つの場合は反駁である。これにより零化命題である層化存在量化そのものが判定されるので、`decided-small`{.Agda} が複製を与える。利用する側は型しか使わないので、この補題は `opaque`{.Agda} で不透明にする。
<!--/-->

```agda
  opaque
    lt-small : (a b : A) → hasSize ℓ ∥ a <∙ b ∥♯ₚ[ ℓ ]
    lt-small a b = decided-small ∥ a <∙ b ∥♯ₚ[ ℓ ] (null∥∥♯ _) (map♯ (λ t →
      ⊎-rec (λ h → inl ∣ h ∣♯) (λ n → inr (absurd♯ n)) (triDec _<∙_ irr∙ trans∙ a b t)) (tri∙ a b))
```

<!--en-->
**Theorem** (`leastExistsˢ`{.Agda}) Let the carrier `A`{.Agda} have a small presentation `e : J ≃ A`{.Agda} with `J : Type ℓ`{.Agda}, and let the property `P`{.Agda} have small copies `sP`{.Agda}. If `P`{.Agda} holds somewhere, in the sheaf existential, then it has a least witness, in the sheaf existential, with no assumption. The search `leastExistsBy`{.Agda} runs with the decision `excluded-middleˢ`{.Agda} of `Smaller w P a`{.Agda}, whose small copy `∥∥♯-small`{.Agda} builds from the small type `Below a`{.Agda} and maps `to a`{.Agda} and `from a`{.Agda} in both directions.
<!--zh-->
**定理** (`leastExistsˢ`{.Agda}) 设载体 `A`{.Agda} 有小呈现 `e : J ≃ A`{.Agda}，其中 `J : Type ℓ`{.Agda}，并设性质 `P`{.Agda} 有小副本 `sP`{.Agda}。若 `P`{.Agda} 在层化存在量化之中在某处成立，则它在层化存在量化之中有极小见证，且无需任何假设。搜索 `leastExistsBy`{.Agda} 使用 `Smaller w P a`{.Agda} 的判定 `excluded-middleˢ`{.Agda}，而这个命题的小副本由 `∥∥♯-small`{.Agda} 借小类型 `Below a`{.Agda} 以及两个方向的映射 `to a`{.Agda} 与 `from a`{.Agda} 构造。
<!--ja-->
**定理** (`leastExistsˢ`{.Agda}) 台 `A`{.Agda} が `J : Type ℓ`{.Agda} による小さな提示 `e : J ≃ A`{.Agda} をもち、性質 `P`{.Agda} が小さな複製 `sP`{.Agda} をもつとする。`P`{.Agda} が層化存在量化の中でどこかで成り立つなら、仮定なしに、層化存在量化の中で最小の証人をもつ。探索 `leastExistsBy`{.Agda} は `Smaller w P a`{.Agda} の判定 `excluded-middleˢ`{.Agda} で走り、その小さな複製は `∥∥♯-small`{.Agda} が小さな型 `Below a`{.Agda} と両方向の写像 `to a`{.Agda}、`from a`{.Agda} から作る。
<!--/-->

```agda
  leastExistsˢ : {J : Type ℓ} → J ≃ A → (P : A → Ω♯⁺ ℓ) → ((a : A) → hasSize ℓ (P a .fst))
               → ∥ Σ[ a ∶ A ] ⟨ P a ⟩♯ ∥♯[ ℓ ] → ∥ Σ[ a ∶ A ] IsLeast w P a ∥♯[ ℓ ]
  leastExistsˢ {J} e P sP = leastExistsBy w P λ a →
    excluded-middleˢ (Smaller w P a) (∥∥♯-small (Below a) (to a) (from a))
    where
```

<!--en-->
The small type `Below a`{.Agda} indexes candidates by the small presentation `J`{.Agda} and replaces both conditions by their small copies. The map `to a`{.Agda} sends a smaller witness `b`{.Agda} to its index `invEq e b`{.Agda}, transporting the two conditions along `secEq e b`{.Agda}; the map `from a`{.Agda} reads an index back through `e`{.Agda} and the equivalences of the copies.
<!--zh-->
小类型 `Below a`{.Agda} 用小呈现 `J`{.Agda} 为候选者编号，并把两个条件都换成它们的小副本。映射 `to a`{.Agda} 把更小的见证 `b`{.Agda} 送到它的编号 `invEq e b`{.Agda}，并沿 `secEq e b`{.Agda} 搬运两个条件；映射 `from a`{.Agda} 经由 `e`{.Agda} 与各副本的等价把编号读回。
<!--ja-->
小さな型 `Below a`{.Agda} は候補を小さな提示 `J`{.Agda} で番号づけ、二つの条件をそれぞれ小さな複製に置き換える。写像 `to a`{.Agda} はより小さい証人 `b`{.Agda} をその番号 `invEq e b`{.Agda} に送り、二つの条件を `secEq e b`{.Agda} に沿って運ぶ。写像 `from a`{.Agda} は `e`{.Agda} と複製の同値を通して番号を読み戻す。
<!--/-->

```agda
    Below : A → Type ℓ
    Below a = Σ[ j ∶ J ] (⟨ lt-small (equivFun e j) a .fst ⟩ × ⟨ sP (equivFun e j) .fst ⟩)
```

<!--en-->
The two maps relate `Below a`{.Agda} to the smaller witnesses, which is all that `∥∥♯-small`{.Agda} needs.
<!--zh-->
这两个映射把 `Below a`{.Agda} 与更小的见证联系起来，这正是 `∥∥♯-small`{.Agda} 所需要的。
<!--ja-->
二つの写像は `Below a`{.Agda} をより小さい証人と結びつける。`∥∥♯-small`{.Agda} が必要とするのはそれだけである。
<!--/-->

```agda
    to : (a : A) → Σ[ b ∶ A ] (∥ b <∙ a ∥♯[ ℓ ] × ⟨ P b ⟩♯) → Below a
    to a (b , h , p) = invEq e b , subst (λ c → ⟨ lt-small c a .fst ⟩ × ⟨ sP c .fst ⟩) (sym (secEq e b))
                                     (equivFun (lt-small b a .snd) h , equivFun (sP b .snd) p)
    from : (a : A) → Below a → Σ[ b ∶ A ] (∥ b <∙ a ∥♯[ ℓ ] × ⟨ P b ⟩♯)
    from a (j , h , p) = equivFun e j , invEq (lt-small (equivFun e j) a .snd) h , invEq (sP (equivFun e j) .snd) p
```

</div>
</details>

<!--en-->
The stage after `σ`{.Agda} is the set `𝒟ₒ (Lset σ)`{.Agda} of definable subsets of the stage `Lset σ`{.Agda}, by `Lset-suc`{.Agda}. If `Lset σ`{.Agda} has a tally, so does this set. A definable subset of a stage is a subset of it, and a subset of a listed set is determined by which listed items it contains, that is, by a mask. Conversely, the finite set spanned by the items that a mask keeps is a definable subset of the stage. The submodule `PowerStep`{.Agda} fixes an ordinal `σ`{.Agda} and a tally `t`{.Agda} of `Lset σ`{.Agda} and carries out this step.
<!--zh-->
由 `Lset-suc`{.Agda}，`σ`{.Agda} 的下一[层]{.term-ref #stage}就是[层]{.term-ref #stage} `Lset σ`{.Agda} 的可定义子集的集合 `𝒟ₒ (Lset σ)`{.Agda}。若 `Lset σ`{.Agda} 有清单，则这个集合也有。[层]{.term-ref #stage}的可定义子集是该[层]{.term-ref #stage}的子集，而所列集合的子集由它含有哪些所列条目决定，也就是由一个掩码决定。反过来，一个掩码保留的条目所张成的有限集是该[层]{.term-ref #stage}的可定义子集。子模块 `PowerStep`{.Agda} 固定序数 `σ`{.Agda} 和 `Lset σ`{.Agda} 的清单 `t`{.Agda}，并完成这一步。
<!--ja-->
`Lset-suc`{.Agda} により、`σ`{.Agda} の次の段階は段階 `Lset σ`{.Agda} の定義可能部分集合の集合 `𝒟ₒ (Lset σ)`{.Agda} である。`Lset σ`{.Agda} が tally をもつなら、この集合ももつ。段階の定義可能部分集合はその段階の部分集合であり、挙げた集合の部分集合は、挙げた項目のどれを含むか、すなわちマスクで決まる。逆に、マスクが残す項目の張る有限集合は、その段階の定義可能部分集合である。部分モジュール `PowerStep`{.Agda} は順序数 `σ`{.Agda} と `Lset σ`{.Agda} の tally `t`{.Agda} を固定し、この歩みを実行する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PowerStep (σ : S) (oσ : IsOrd σ) (t : Tally (Lset σ)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Inside the module, the fields of the tally `t`{.Agda} are in scope. The lemma `finSet∈𝒟ₒ`{.Agda} says that the finite set spanned by a family of names of members of the stage is a definable subset of that stage. The set `finSet n h`{.Agda} is the set whose members are the `h i`{.Agda}, and a name is an index in the small presentation `⟪ Lset σ ⟫`{.Agda} of the stage, which `⟪ Lset σ ⟫↪`{.Agda} reads back as a set.
<!--zh-->
在模块内部，清单 `t`{.Agda} 的字段都在作用域中。引理 `finSet∈𝒟ₒ`{.Agda} 说，由该[层]{.term-ref #stage}成员的名字族所张成的有限集是该[层]{.term-ref #stage}的可定义子集。集合 `finSet n h`{.Agda} 的元素恰是各个 `h i`{.Agda}，而名字是该[层]{.term-ref #stage}的小呈现 `⟪ Lset σ ⟫`{.Agda} 中的索引，`⟪ Lset σ ⟫↪`{.Agda} 把它读回成一个集合。
<!--ja-->
モジュールの内部では、tally `t`{.Agda} のフィールドが使える。補題 `finSet∈𝒟ₒ`{.Agda} は、段階の元の名前の族が張る有限集合がその段階の定義可能部分集合であることを述べる。集合 `finSet n h`{.Agda} の要素はちょうど各 `h i`{.Agda} であり、名前とは段階の小さな提示 `⟪ Lset σ ⟫`{.Agda} の添字で、`⟪ Lset σ ⟫↪`{.Agda} がそれを集合として読み戻す。
<!--/-->

```agda
  open Tally t
  open FinOf σ oσ using ( finSet∈𝒟ₒ )
```

<!--en-->
**Construction** (`index`{.Agda} `index-eq`{.Agda})

- `index`{.Agda} is the name of the listed item `item i`{.Agda} in the presentation of the stage. It is obtained from the certificate `inside i`{.Agda} by `∈-asFiber`{.Agda}, which turns a membership proof into a name together with a path.
- `index-eq`{.Agda} is that path, from the set that the name reads back to `item i`{.Agda}. The identification is a path and not a judgmental equality, so later steps transport along it.
<!--zh-->
**构造** (`index`{.Agda} `index-eq`{.Agda})

- `index`{.Agda} 是所列条目 `item i`{.Agda} 在该[层]{.term-ref #stage}呈现中的名字。它由证书 `inside i`{.Agda} 经 `∈-asFiber`{.Agda} 得到，后者把一个成员关系证明变成一个名字连同一条路径。
- `index-eq`{.Agda} 就是这条路径，从名字读回的集合通向 `item i`{.Agda}。这个等同是路径而不是判断相等，所以后面的步骤要沿着它传输。
<!--ja-->
**構成** (`index`{.Agda} `index-eq`{.Agda})

- `index`{.Agda} は、挙げた項目 `item i`{.Agda} の、その段階の提示における名前である。証明書 `inside i`{.Agda} から `∈-asFiber`{.Agda} によって得られ、`∈-asFiber`{.Agda} は所属の証明を名前とパスの組に変える。
- `index-eq`{.Agda} はそのパスであり、名前の読み戻す集合から `item i`{.Agda} へ向かう。この同一視はパスであって判断的等しさではないので、後の歩みはこれに沿って輸送する。
<!--/-->

```agda
  index : Fin size → ⟪ Lset σ ⟫
  index i = ∈-asFiber (inside i) .fst

  index-eq : (i : Fin size) → ⟪ Lset σ ⟫↪ (index i) ≡ item i
  index-eq i = ∈-asFiber (inside i) .snd
```

<!--en-->
**Construction** (`chosen`{.Agda} `part`{.Agda})

- `chosen`{.Agda} applies `select`{.Agda} to the names: for a mask `v`{.Agda} it gives the length and the names of the items that `v`{.Agda} keeps.
- `part`{.Agda} is the finite set spanned by the kept names, the set whose members are the sets that the kept names read back.
<!--zh-->
**构造** (`chosen`{.Agda} `part`{.Agda})

- `chosen`{.Agda} 把 `select`{.Agda} 作用于名字：对掩码 `v`{.Agda}，它给出 `v`{.Agda} 保留的条目的个数及其名字。
- `part`{.Agda} 是由被保留的名字所张成的有限集，它的元素是被保留的名字所读回的那些集合。
<!--ja-->
**構成** (`chosen`{.Agda} `part`{.Agda})

- `chosen`{.Agda} は名前に `select`{.Agda} を適用する。マスク `v`{.Agda} に対し、`v`{.Agda} が残す項目の個数と名前を与える。
- `part`{.Agda} は残された名前の張る有限集合であり、その要素は残された名前が読み戻す集合である。
<!--/-->

```agda
  chosen : Vec Bool size → Σ[ k ∶ ℕ ] (Fin k → ⟪ Lset σ ⟫)
  chosen v = select size index v

  part : Vec Bool size → S
  part v = finSet (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j))
```

<!--en-->
**Lemma** (`part-def`{.Agda}) Every set spanned by a mask is a definable subset of the stage. This is `finSet∈𝒟ₒ`{.Agda} applied to the kept names, and it supplies the field `inside`{.Agda} of the tally we are building.
<!--zh-->
**引理** (`part-def`{.Agda}) 每个由掩码张成的集合都是该[层]{.term-ref #stage}的可定义子集。这就是把 `finSet∈𝒟ₒ`{.Agda} 用于被保留的名字，它给出我们正在构造的清单的字段 `inside`{.Agda}。
<!--ja-->
**補題** (`part-def`{.Agda}) マスクの張るすべての集合は、その段階の定義可能部分集合である。これは残された名前に `finSet∈𝒟ₒ`{.Agda} を適用したもので、作ろうとしている tally のフィールド `inside`{.Agda} を与える。
<!--/-->

```agda
  part-def : (v : Vec Bool size) → part v ∈ᵗ 𝒟ₒ (Lset σ)
  part-def v = finSet∈𝒟ₒ (chosen v .fst) (chosen v .snd)
```

<!--en-->
**Lemma** (`part-out`{.Agda}) Membership in `part v`{.Agda} is accounted for by the list: if `y`{.Agda} belongs to `part v`{.Agda}, then in the sheaf existential there is a position `i`{.Agda} whose bit in `v`{.Agda} is `true`{.Agda} and whose item is `y`{.Agda}.
<!--zh-->
**引理** (`part-out`{.Agda}) `part v`{.Agda} 的成员由清单说明：若 `y`{.Agda} 属于 `part v`{.Agda}，则在层化存在量化之中存在一个位置 `i`{.Agda}，它在 `v`{.Agda} 中的比特是 `true`{.Agda}，而它的条目是 `y`{.Agda}。
<!--ja-->
**補題** (`part-out`{.Agda}) `part v`{.Agda} への所属は一覧によって説明される。`y`{.Agda} が `part v`{.Agda} に属するなら、層化存在量化の中に、`v`{.Agda} でのビットが `true`{.Agda} で項目が `y`{.Agda} である位置 `i`{.Agda} が存在する。
<!--/-->

```agda
  part-out : (v : Vec Bool size) (y : S) → y ∈ᵗ part v
           → ∥ Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (item i ≡ y)) ∥♯[ ℓ ]
  part-out v y y∈ = map♯ step
    (finSet-out (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j)) y y∈)
    where
```

<!--en-->
**Proof** Two lemmas are composed under `map♯`{.Agda}. First `finSet-out`{.Agda} unwraps membership in the spanned set into a position `j`{.Agda} of the selection whose name reads back as `y`{.Agda}. Then `select-out`{.Agda} traces `j`{.Agda} back to a position `i`{.Agda} of the full list with bit `true`{.Agda}. The local function `step`{.Agda} takes the position `j`{.Agda} and the path `q`{.Agda} and returns `i`{.Agda} and the bit, with the equation `item i ≡ y`{.Agda} assembled from three paths: `sym (index-eq i)`{.Agda} leads from the item to its name, the agreement from `select-out`{.Agda} leads to the selected name, and `q`{.Agda} leads to `y`{.Agda}.
<!--zh-->
**证明** 两条引理在 `map♯`{.Agda} 之下复合。先由 `finSet-out`{.Agda} 把张成集合中的成员关系展开为选取结果的一个位置 `j`{.Agda}，其名字读回的集合是 `y`{.Agda}。再由 `select-out`{.Agda} 把 `j`{.Agda} 追溯到完整清单中比特为 `true`{.Agda} 的位置 `i`{.Agda}。局部函数 `step`{.Agda} 接受位置 `j`{.Agda} 与路径 `q`{.Agda}，返回 `i`{.Agda} 与该比特，等式 `item i ≡ y`{.Agda} 由三条路径拼成：`sym (index-eq i)`{.Agda} 从条目通向它的名字，`select-out`{.Agda} 给出的一致性通向被选中的名字，`q`{.Agda} 通向 `y`{.Agda}。
<!--ja-->
**証明** 二つの補題を `map♯`{.Agda} の下で合成する。まず `finSet-out`{.Agda} が、張られた集合への所属を、名前が `y`{.Agda} を読み戻す選択結果の位置 `j`{.Agda} へ展開する。次に `select-out`{.Agda} が `j`{.Agda} を、完全な一覧のビットが `true`{.Agda} である位置 `i`{.Agda} へ遡る。局所関数 `step`{.Agda} は位置 `j`{.Agda} とパス `q`{.Agda} を受け取り、`i`{.Agda} とそのビットを返す。等式 `item i ≡ y`{.Agda} は三つのパスで組み立てられる。`sym (index-eq i)`{.Agda} は項目からその名前へ、`select-out`{.Agda} の与える一致は選ばれた名前へ、`q`{.Agda} は `y`{.Agda} へ導く。
<!--/-->

```agda
    step : Σ[ j ∶ Fin (chosen v .fst) ] (⟪ Lset σ ⟫↪ (chosen v .snd j) ≡ y)
         → Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (item i ≡ y))
    step (j , q) = out .fst
                 , ( out .snd .fst
                   , (sym (index-eq (out .fst)) ∙ cong ⟪ Lset σ ⟫↪ (sym (out .snd .snd)) ∙ q) )
```

<!--en-->
The local result `out`{.Agda} is the output of `select-out`{.Agda} for the position `j`{.Agda}.
<!--zh-->
局部结果 `out`{.Agda} 是 `select-out`{.Agda} 对位置 `j`{.Agda} 的输出。
<!--ja-->
局所的な結果 `out`{.Agda} は、位置 `j`{.Agda} に対する `select-out`{.Agda} の出力である。
<!--/-->

```agda
      where
      out : Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (chosen v .snd j ≡ index i))
      out = select-out size index v j
```

<!--en-->
**Lemma** (`part-mem`{.Agda}) Conversely, if the bit at the position `i`{.Agda} is `true`{.Agda}, then the item `item i`{.Agda} belongs to `part v`{.Agda}.
<!--zh-->
**引理** (`part-mem`{.Agda}) 反过来，若位置 `i`{.Agda} 的比特是 `true`{.Agda}，则条目 `item i`{.Agda} 属于 `part v`{.Agda}。
<!--ja-->
**補題** (`part-mem`{.Agda}) 逆に、位置 `i`{.Agda} のビットが `true`{.Agda} なら、項目 `item i`{.Agda} は `part v`{.Agda} に属する。
<!--/-->

```agda
  part-mem : (v : Vec Bool size) (i : Fin size) → lookup i v ≡ true → item i ∈ᵗ part v
  part-mem v i e = subst (_∈ᵗ part v) path
    (finSet-in (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j))
      (⟪ Lset σ ⟫↪ (chosen v .snd (ins .fst))) ∣ ins .fst , refl ∣♯)
    where
```

<!--en-->
**Proof** The lemma `select-in`{.Agda} finds a slot `ins`{.Agda} of the selection that holds the name `index i`{.Agda}, and `finSet-in`{.Agda} shows that the set read back from this slot belongs to the spanned set. The path `path`{.Agda} joins the slot's equation with `index-eq i`{.Agda}, and `subst`{.Agda} transports membership along it, from the set read back from the slot to `item i`{.Agda}.
<!--zh-->
**证明** 引理 `select-in`{.Agda} 找到选取结果中持有名字 `index i`{.Agda} 的槽位 `ins`{.Agda}，`finSet-in`{.Agda} 说明从这个槽位读回的集合属于张成的集合。路径 `path`{.Agda} 把槽位的等式与 `index-eq i`{.Agda} 接起来，`subst`{.Agda} 沿它传输成员关系，从槽位读回的集合传到 `item i`{.Agda}。
<!--ja-->
**証明** 補題 `select-in`{.Agda} が選択結果の中で名前 `index i`{.Agda} を保持する枠 `ins`{.Agda} を見つけ、`finSet-in`{.Agda} がこの枠から読み戻した集合が張られた集合に属することを示す。パス `path`{.Agda} は枠の等式と `index-eq i`{.Agda} をつなぎ、`subst`{.Agda} がそれに沿って所属を、枠から読み戻した集合から `item i`{.Agda} へ輸送する。
<!--/-->

```agda
    ins : Σ[ j ∶ Fin (chosen v .fst) ] (chosen v .snd j ≡ index i)
    ins = select-in size index v i e
    path : ⟪ Lset σ ⟫↪ (chosen v .snd (ins .fst)) ≡ item i
    path = cong ⟪ Lset σ ⟫↪ (ins .snd) ∙ index-eq i
```

<!--en-->
It remains to recover a given definable subset from its mask. Fix a set `x`{.Agda}, together with a decision `d`{.Agda} for each position whether the listed item belongs to `x`{.Agda}. The decisions are not computed here, they are assumed in a submodule and supplied later by `decisions`{.Agda}.
<!--zh-->
接下来要从掩码恢复一个给定的可定义子集。固定集合 `x`{.Agda}，以及对每个位置判定所列条目是否属于 `x`{.Agda} 的 `d`{.Agda}。这些判定不在此处计算，它们在子模块中作为假设给出，之后由 `decisions`{.Agda} 提供。
<!--ja-->
残るのは、与えられた定義可能部分集合をそのマスクから回復することである。集合 `x`{.Agda} と、各位置について挙げた項目が `x`{.Agda} に属するかの判定 `d`{.Agda} を固定する。判定はここでは計算せず、部分モジュールの仮定として置いておき、後で `decisions`{.Agda} が供給する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (x : S) (d : (i : Fin size) → Dec′ (item i ∈ᵗ x)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`maskOf`{.Agda} `mask-lookup`{.Agda})

- `maskOf`{.Agda} is the mask of the decisions: its bit at the position `i`{.Agda} is `toBool (d i)`{.Agda}.
- `mask-lookup`{.Agda} is `marks-lookup`{.Agda} for this mask, and says that bit `i`{.Agda} of `maskOf`{.Agda} is `toBool (d i)`{.Agda}.
<!--zh-->
**构造** (`maskOf`{.Agda} `mask-lookup`{.Agda})

- `maskOf`{.Agda} 是各个判定所成的掩码：它在位置 `i`{.Agda} 处的比特是 `toBool (d i)`{.Agda}。
- `mask-lookup`{.Agda} 是对这个掩码的 `marks-lookup`{.Agda}，说明 `maskOf`{.Agda} 的第 `i`{.Agda} 位是 `toBool (d i)`{.Agda}。
<!--ja-->
**構成** (`maskOf`{.Agda} `mask-lookup`{.Agda})

- `maskOf`{.Agda} は判定のマスクであり、位置 `i`{.Agda} でのビットは `toBool (d i)`{.Agda} である。
- `mask-lookup`{.Agda} はこのマスクに対する `marks-lookup`{.Agda} であり、`maskOf`{.Agda} の第 `i`{.Agda} ビットが `toBool (d i)`{.Agda} であることを述べる。
<!--/-->

```agda
    maskOf : Vec Bool size
    maskOf = marks size (λ i → i) (λ i → toBool (d i))

    mask-lookup : (i : Fin size) → lookup i maskOf ≡ toBool (d i)
    mask-lookup = marks-lookup size (λ i → i) (λ i → toBool (d i))
```

<!--en-->
**Lemma** (`part-mask`{.Agda}) If `x`{.Agda} is a definable subset of the stage, the set spanned by the mask of the decisions is `x`{.Agda} itself. By extensionality it suffices to compare members, and the two inclusions are proved separately.
<!--zh-->
**引理** (`part-mask`{.Agda}) 若 `x`{.Agda} 是该[层]{.term-ref #stage}的可定义子集，则由各判定所成的掩码张成的集合就是 `x`{.Agda} 本身。由外延性，只需比较成员，两个包含关系分别证明。
<!--ja-->
**補題** (`part-mask`{.Agda}) `x`{.Agda} がその段階の定義可能部分集合なら、判定のマスクが張る集合は `x`{.Agda} 自身である。外延性により要素を比べればよく、二つの包含を別々に証明する。
<!--/-->

```agda
    part-mask : x ∈ᵗ 𝒟ₒ (Lset σ) → part maskOf ≡ x
    part-mask x∈ = extensionality (part maskOf) x fwd bwd
      where
```

<!--en-->
**Proof** Suppose `y`{.Agda} belongs to the spanned set. By `part-out`{.Agda}, in the sheaf existential there is a position `i`{.Agda} whose bit is `true`{.Agda} and whose item is `y`{.Agda}. The goal `y ∈ᵗ x`{.Agda} is null, so `rec♯`{.Agda} eliminates this witness. The bit was `toBool (d i)`{.Agda}, so `toBool-sound`{.Agda} extracts the proof that `item i`{.Agda} belongs to `x`{.Agda}, and the equation `item i ≡ y`{.Agda} transports it to `y`{.Agda}.
<!--zh-->
**证明** 设 `y`{.Agda} 属于张成的集合。由 `part-out`{.Agda}，在层化存在量化之中有一个位置 `i`{.Agda}，其比特为 `true`{.Agda}，条目为 `y`{.Agda}。目标 `y ∈ᵗ x`{.Agda} 是零化的，所以 `rec♯`{.Agda} 可以消去这个见证。该比特就是 `toBool (d i)`{.Agda}，因此 `toBool-sound`{.Agda} 取出 `item i`{.Agda} 属于 `x`{.Agda} 的证明，再由等式 `item i ≡ y`{.Agda} 把它传输到 `y`{.Agda}。
<!--ja-->
**証明** `y`{.Agda} が張られた集合に属するとする。`part-out`{.Agda} により、層化存在量化の中に、ビットが `true`{.Agda} で項目が `y`{.Agda} である位置 `i`{.Agda} がある。ゴール `y ∈ᵗ x`{.Agda} は零化命題なので、`rec♯`{.Agda} でこの証人を除去できる。そのビットは `toBool (d i)`{.Agda} だったので、`toBool-sound`{.Agda} が `item i`{.Agda} が `x`{.Agda} に属する証明を取り出し、等式 `item i ≡ y`{.Agda} がそれを `y`{.Agda} へ輸送する。
<!--/-->

```agda
      fwd : (y : S) → y ∈ᵗ part maskOf → y ∈ᵗ x
      fwd y y∈ = rec♯ ((y ∈ x) .fst) ((y ∈ x) .snd)
        (λ t → subst (_∈ᵗ x) (t .snd .snd)
                 (toBool-sound (d (t .fst)) (sym (mask-lookup (t .fst)) ∙ t .snd .fst)))
        (part-out maskOf y y∈)
```

<!--en-->
For the converse, suppose that `y`{.Agda} belongs to `x`{.Agda}.
<!--zh-->
反过来，设 `y`{.Agda} 属于 `x`{.Agda}。
<!--ja-->
逆向きには、`y`{.Agda} が `x`{.Agda} に属するとする。
<!--/-->

```agda
      bwd : (y : S) → y ∈ᵗ x → y ∈ᵗ part maskOf
```

<!--en-->
Since `x`{.Agda} is a definable subset of the stage, `𝒟ₒ∋⊆`{.Agda} puts `y`{.Agda} in the stage, and the covering field `onto`{.Agda} gives, in the sheaf existential, a position `i`{.Agda} with `item i ≡ y`{.Agda}. The goal is again null, so `rec♯`{.Agda} applies. The item `item i`{.Agda} belongs to `x`{.Agda} by transport, hence `toBool-true`{.Agda} makes the bit at `i`{.Agda} equal to `true`{.Agda}, `part-mem`{.Agda} puts `item i`{.Agda} in the spanned set, and a last transport along `item i ≡ y`{.Agda} reaches `y`{.Agda}.
<!--zh-->
因为 `x`{.Agda} 是该[层]{.term-ref #stage}的可定义子集，`𝒟ₒ∋⊆`{.Agda} 使 `y`{.Agda} 属于该[层]{.term-ref #stage}，覆盖字段 `onto`{.Agda} 便在层化存在量化之中给出位置 `i`{.Agda}，满足 `item i ≡ y`{.Agda}。目标仍是零化的，所以 `rec♯`{.Agda} 适用。经传输可知 `item i`{.Agda} 属于 `x`{.Agda}，于是 `toBool-true`{.Agda} 使位置 `i`{.Agda} 的比特等于 `true`{.Agda}，`part-mem`{.Agda} 把 `item i`{.Agda} 放进张成的集合，最后沿 `item i ≡ y`{.Agda} 传输到 `y`{.Agda}。
<!--ja-->
`x`{.Agda} はその段階の定義可能部分集合なので、`𝒟ₒ∋⊆`{.Agda} が `y`{.Agda} をその段階に入れ、被覆のフィールド `onto`{.Agda} が層化存在量化の中に `item i ≡ y`{.Agda} となる位置 `i`{.Agda} を与える。ゴールはここでも零化命題なので `rec♯`{.Agda} が使える。輸送により `item i`{.Agda} は `x`{.Agda} に属し、よって `toBool-true`{.Agda} が位置 `i`{.Agda} のビットを `true`{.Agda} にし、`part-mem`{.Agda} が `item i`{.Agda} を張られた集合に入れ、最後に `item i ≡ y`{.Agda} に沿って輸送すると `y`{.Agda} に届く。
<!--/-->

```agda
      bwd y y∈x = rec♯ ((y ∈ part maskOf) .fst) ((y ∈ part maskOf) .snd)
        (λ t → subst (_∈ᵗ part maskOf) (t .snd)
                 (part-mem maskOf (t .fst)
                   (mask-lookup (t .fst) ∙ toBool-true (d (t .fst)) (subst (_∈ᵗ x) (sym (t .snd)) y∈x))))
        (onto y (𝒟ₒ∋⊆ (Lset σ) x x∈ y y∈x))
```

</div>
</details>

<!--en-->
**Construction** (`powerTally`{.Agda}) The tally of the definable subsets of the stage has one entry for each mask: its size is `maskCount size`{.Agda}, and its entry at the index `j`{.Agda} is the set `part (maskAt size j)`{.Agda} spanned by the mask that `j`{.Agda} reads.
<!--zh-->
**构造** (`powerTally`{.Agda}) 该[层]{.term-ref #stage}的可定义子集的清单，对每个掩码有一个条目：它的长度是 `maskCount size`{.Agda}，它在索引 `j`{.Agda} 处的条目是由 `j`{.Agda} 读出的掩码所张成的集合 `part (maskAt size j)`{.Agda}。
<!--ja-->
**構成** (`powerTally`{.Agda}) その段階の定義可能部分集合の tally は、マスクごとに一つの項目をもつ。長さは `maskCount size`{.Agda} であり、添字 `j`{.Agda} での項目は、`j`{.Agda} が読むマスクの張る集合 `part (maskAt size j)`{.Agda} である。
<!--/-->

```agda
  powerTally : Tally (𝒟ₒ (Lset σ))
```

<!--en-->
The field `inside`{.Agda} is `part-def`{.Agda} at the mask that `j`{.Agda} reads, and the covering field `onto`{.Agda} is the function `cover`{.Agda} defined next.
<!--zh-->
字段 `inside`{.Agda} 是在 `j`{.Agda} 读出的掩码处的 `part-def`{.Agda}，覆盖字段 `onto`{.Agda} 是接下来定义的函数 `cover`{.Agda}。
<!--ja-->
フィールド `inside`{.Agda} は `j`{.Agda} が読むマスクでの `part-def`{.Agda} であり、被覆のフィールド `onto`{.Agda} は次に定義する関数 `cover`{.Agda} である。
<!--/-->

```agda
  powerTally = record
    { size   = maskCount size
    ; item   = λ j → part (maskAt size j)
    ; inside = λ j → part-def (maskAt size j)
    ; onto   = cover }
```

<!--en-->
**Proof** To cover a definable subset `x`{.Agda}, we need an index `j`{.Agda} in the sheaf existential whose entry is `x`{.Agda}. The decisions whether each listed item belongs to `x`{.Agda} exist in the sheaf existential, by `decisions`{.Agda}, whose small copies are those of membership, `∈-small`{.Agda}, and `map♯`{.Agda} works under that existential.
<!--zh-->
**证明** 为了覆盖一个可定义子集 `x`{.Agda}，我们需要在层化存在量化之中有一个索引 `j`{.Agda}，使它的条目是 `x`{.Agda}。由 `decisions`{.Agda}，关于每个所列条目是否属于 `x`{.Agda} 的判定在层化存在量化之中存在，所需的小副本就是成员关系的小副本 `∈-small`{.Agda}，而 `map♯`{.Agda} 在这个存在量化之下工作。
<!--ja-->
**証明** 定義可能部分集合 `x`{.Agda} を覆うには、層化存在量化の中に、項目が `x`{.Agda} であるような添字 `j`{.Agda} が必要である。挙げた各項目が `x`{.Agda} に属するかの判定は、`decisions`{.Agda} により層化存在量化の中に存在する。必要な小さな複製は所属の小さな複製 `∈-small`{.Agda} であり、`map♯`{.Agda} はこの存在量化の下で働く。
<!--/-->

```agda
    where
    cover : (x : S) → x ∈ᵗ 𝒟ₒ (Lset σ)
          → ∥ Σ[ j ∶ Fin (maskCount size) ] (part (maskAt size j) ≡ x) ∥♯[ ℓ ]
```

<!--en-->
Given the decisions `d`{.Agda}, `mask-onto`{.Agda} supplies an index whose mask is `maskOf x d`{.Agda}, and `part-mask`{.Agda} identifies the set spanned by that mask with `x`{.Agda}. Classical reasoning is used only for the decisions, where it is free, and everything else in this module is constructive.
<!--zh-->
给定判定 `d`{.Agda}，`mask-onto`{.Agda} 提供一个索引，其掩码是 `maskOf x d`{.Agda}，而 `part-mask`{.Agda} 把该掩码张成的集合与 `x`{.Agda} 等同。经典推理只用于这些判定，而且在那里是免费的，本模块的其余部分都是构造性的。
<!--ja-->
判定 `d`{.Agda} が与えられれば、`mask-onto`{.Agda} がマスクが `maskOf x d`{.Agda} となる添字を供給し、`part-mask`{.Agda} がそのマスクの張る集合を `x`{.Agda} と同一視する。古典的推論は判定にだけ使われ、そこでは無償であり、このモジュールの残りは構成的である。
<!--/-->

```agda
    cover x x∈ = map♯
      (λ d → mask-onto size (maskOf x d) .fst
           , (cong part (mask-onto size (maskOf x d) .snd) ∙ part-mask x d x∈))
      (decisions size (λ i → (item i ∈ x) .fst) (λ i → ∈-small (item i) x))
```

</div>
</details>

<!--en-->
## Least elements by finite search

Let `A`{.Agda} be a type with a relation `≺`{.Agda} that is trichotomous in the sheaf existential, irreflexive and transitive, and suppose that a finite list covers `A`{.Agda}. Then `≺`{.Agda} is well-founded. Trichotomy, irreflexivity and transitivity are everything a strict well-order requires except well-foundedness, and the finite list supplies the remaining law. The proof has three steps. The function `scan`{.Agda} finds the least satisfier of a property among the entries of a list, provided every entry comes with a decision. The function `least`{.Agda} lifts this to all of `A`{.Agda} by means of the covering. Finally `wellFounded`{.Agda} takes a least non-accessible element and derives a contradiction. The submodule `Search`{.Agda} fixes the relation together with its three laws, and its submodule `Over`{.Agda} adds the list.
<!--zh-->
## 有限搜索求最小元

设 `A`{.Agda} 是一个类型，带有关系 `≺`{.Agda}，它在层化存在量化中是三歧的，并且是非自反、传递的，再设一个有限清单覆盖 `A`{.Agda}。那么 `≺`{.Agda} 是良基的。三分律、非自反性与传递性是严格良序所要求的一切，只差良基性，而有限清单提供了余下的这条定律。证明分三步。函数 `scan`{.Agda} 在每个条目都附有判定的前提下，在清单的条目中找出某个性质的最小满足者。函数 `least`{.Agda} 借助覆盖性把它提升到整个 `A`{.Agda}。最后 `wellFounded`{.Agda} 取一个最小的不可及元素并导出矛盾。子模块 `Search`{.Agda} 固定这个关系及其三条定律，它的子模块 `Over`{.Agda} 再加上清单。
<!--ja-->
## 有限探索による最小要素

型 `A`{.Agda} に関係 `≺`{.Agda} があり、`≺`{.Agda} は層化存在量化の中で三分的、非反射的、推移的であるとし、有限の一覧が `A`{.Agda} を覆うとする。このとき `≺`{.Agda} は整礎である。三分律、非反射性、推移性は、整礎性を除いた狭義整列順序の要請のすべてであり、残りの法則は有限の一覧が供給する。証明は三段階である。関数 `scan`{.Agda} は、各項目に判定が付いているとき、一覧の項目の中から性質を満たす最小のものを見つける。関数 `least`{.Agda} は被覆を使ってこれを `A`{.Agda} 全体へ持ち上げる。最後に `wellFounded`{.Agda} が到達不能な最小要素を取り、矛盾を導く。部分モジュール `Search`{.Agda} は関係とその三つの法則を固定し、その部分モジュール `Over`{.Agda} が一覧を加える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Search {A : Type (ℓ-suc ℓ)} (_≺_ : A → A → Type (ℓ-suc ℓ))
              (tri : (a b : A) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ])
              (irr : (a : A) → a ≺ a → ⊥₀)
              (trans : (a b c : A) → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Definition** (`Least`{.Agda}) For a property `P`{.Agda}, an element `m`{.Agda} is least when it satisfies `P`{.Agda} and no element below `m`{.Agda} satisfies `P`{.Agda}. The property takes values in propositions at level `ℓ-suc ℓ`{.Agda}, the level at which the classical decisions are available.
<!--zh-->
**定义** (`Least`{.Agda}) 对性质 `P`{.Agda}，元素 `m`{.Agda} 称为最小的，若它满足 `P`{.Agda}，而且 `m`{.Agda} 之下的元素都不满足 `P`{.Agda}。性质取值于等级 `ℓ-suc ℓ`{.Agda} 的命题，这正是经典判定可用的等级。
<!--ja-->
**定義** (`Least`{.Agda}) 性質 `P`{.Agda} に対し、要素 `m`{.Agda} が最小であるとは、`m`{.Agda} が `P`{.Agda} を満たし、`m`{.Agda} より下のどの要素も `P`{.Agda} を満たさないことをいう。性質はレベル `ℓ-suc ℓ`{.Agda} の命題に値をとり、これは古典的な判定が使えるレベルである。
<!--/-->

```agda
  Least : (P : A → hProp (ℓ-suc ℓ)) → A → Type (ℓ-suc ℓ)
  Least P m = ⟨ P m ⟩ × ((b : A) → ⟨ P b ⟩ → b ≺ m → ⊥₀)
```

<!--en-->
**Definition** (`Found`{.Agda}) The outcome of scanning the first `n`{.Agda} entries of a list `f`{.Agda} is one of two explicit alternatives. In the first, some position `i`{.Agda} holds an entry that satisfies `P`{.Agda}, and no entry of the list that satisfies `P`{.Agda} lies below it. In the second, no entry satisfies `P`{.Agda}. Both alternatives are data, not truncated statements, so that the later constructions return actual elements.
<!--zh-->
**定义** (`Found`{.Agda}) 扫描清单 `f`{.Agda} 的前 `n`{.Agda} 个条目的结果是两种显式情形之一。在第一种情形中，某个位置 `i`{.Agda} 的条目满足 `P`{.Agda}，并且清单中满足 `P`{.Agda} 的条目都不在它之下。在第二种情形中，没有条目满足 `P`{.Agda}。两种情形都是数据，而不是截断的陈述，这样后面的构造才能返回真正的元素。
<!--ja-->
**定義** (`Found`{.Agda}) 一覧 `f`{.Agda} の最初の `n`{.Agda} 個の項目を走査した結果は、明示的な二つの場合のどちらかである。第一の場合は、ある位置 `i`{.Agda} の項目が `P`{.Agda} を満たし、一覧の中で `P`{.Agda} を満たす項目がそれより下にはない。第二の場合は、どの項目も `P`{.Agda} を満たさない。どちらの場合も切り詰めた主張ではなくデータであり、後の構成が実際の要素を返せるようになっている。
<!--/-->

```agda
  Found : (P : A → hProp (ℓ-suc ℓ)) (n : ℕ) (f : Fin n → A) → Type (ℓ-suc ℓ)
  Found P n f =
    (Σ[ i ∶ Fin n ] (⟨ P (f i) ⟩ × ((j : Fin n) → ⟨ P (f j) ⟩ → f j ≺ f i → ⊥₀)))
    ⊎ ((i : Fin n) → ⟨ P (f i) ⟩ → ⊥₀)
```

<!--en-->
**Construction** (`scan`{.Agda}) Given a decision `Dec′ ⟨ P (f i) ⟩`{.Agda} at every entry, the function `scan`{.Agda} finds the outcome in the sheaf existential. It is a recursion on the length. For the empty list, no entry satisfies `P`{.Agda}.
<!--zh-->
**构造** (`scan`{.Agda}) 给定每个条目处的判定 `Dec′ ⟨ P (f i) ⟩`{.Agda}，函数 `scan`{.Agda} 在层化存在量化之中找出结果。它是对长度的递归。对空清单，没有条目满足 `P`{.Agda}。
<!--ja-->
**構成** (`scan`{.Agda}) 各項目での判定 `Dec′ ⟨ P (f i) ⟩`{.Agda} が与えられたとき、関数 `scan`{.Agda} は層化存在量化の中で結果を見つける。これは長さについての再帰である。空の一覧では、どの項目も `P`{.Agda} を満たさない。
<!--/-->

```agda
  scan : (P : A → hProp (ℓ-suc ℓ)) (n : ℕ) (f : Fin n → A)
       → ((i : Fin n) → Dec′ ⟨ P (f i) ⟩) → ∥ Found P n f ∥♯[ ℓ ]
  scan P 0       f dec = ∣ inr (λ ()) ∣♯
```

<!--en-->
For a list with a head, `scan`{.Agda} first scans the shifted tail and then hands the outcome and the decision at the head to `combine`{.Agda}. The recursive outcome is a sheaf existential, so `combine`{.Agda} is attached as its continuation with `bind♯`{.Agda}.
<!--zh-->
对带头部的清单，`scan`{.Agda} 先扫描移位后的尾部，再把结果与头部处的判定交给 `combine`{.Agda}。递归得到的结果是层化存在量化，所以 `combine`{.Agda} 用 `bind♯`{.Agda} 作为它的后续接上。
<!--ja-->
先頭のある一覧では、`scan`{.Agda} はまずずらした尾を走査し、その結果と先頭での判定を `combine`{.Agda} に渡す。再帰の結果は層化存在量化なので、`combine`{.Agda} をその続きとして `bind♯`{.Agda} で付ける。
<!--/-->

```agda
  scan P (suc n) f dec =
    bind♯ (scan P n (λ i → f (suc i)) (λ i → dec (suc i))) λ fd → combine fd (dec zero)
    where
```

<!--en-->
The function `combine`{.Agda} has four cases, according to the outcome for the tail and the decision at the head. In the first case the tail has a least satisfier `f (suc i)`{.Agda} and the head satisfies `P`{.Agda} as well, so the two compete and trichotomy of `≺`{.Agda} decides which is smaller. The comparison is a sheaf existential, so `map♯`{.Agda} applies the local function `decide`{.Agda} to its outcome.
<!--zh-->
函数 `combine`{.Agda} 按尾部的结果和头部处的判定分四种情形。第一种情形中，尾部有最小满足者 `f (suc i)`{.Agda}，头部也满足 `P`{.Agda}，二者竞争，由 `≺`{.Agda} 的三分律决定哪个更小。这个比较是层化存在量化，所以 `map♯`{.Agda} 把局部函数 `decide`{.Agda} 作用于它的结果。
<!--ja-->
関数 `combine`{.Agda} は、尾の結果と先頭での判定に応じて四つの場合に分かれる。第一の場合は、尾に最小の充足者 `f (suc i)`{.Agda} があり、先頭も `P`{.Agda} を満たすので、二つが競い、どちらが小さいかを `≺`{.Agda} の三分律が決める。この比較は層化存在量化なので、`map♯`{.Agda} が局所関数 `decide`{.Agda} をその結果に適用する。
<!--/-->

```agda
    combine : Found P n (λ i → f (suc i)) → Dec′ ⟨ P (f zero) ⟩ → ∥ Found P (suc n) f ∥♯[ ℓ ]
    combine (inl (i , pi , mi)) (inl p₀) = map♯ decide (tri (f zero) (f (suc i)))
      where
```

<!--en-->
The function `decide`{.Agda} analyses the three outcomes of the comparison between the head and the tail's least satisfier.
<!--zh-->
函数 `decide`{.Agda} 分析头部与尾部最小满足者比较的三种结果。
<!--ja-->
関数 `decide`{.Agda} は、先頭と尾の最小の充足者との比較の三つの結果を分析する。
<!--/-->

```agda
      decide : Tri (f zero ≺ f (suc i)) (f zero ≡ f (suc i)) (f (suc i) ≺ f zero)
             → Found P (suc n) f
```

<!--en-->
If the head is below the tail's least satisfier, the head becomes the least satisfier. Minimality is checked position by position. At the head, `f zero ≺ f zero`{.Agda} is refuted by irreflexivity. At a tail position `j`{.Agda}, if `f j`{.Agda} is below the head, then transitivity places it below the old least satisfier, which the old minimality `mi`{.Agda} refutes.
<!--zh-->
若头部在尾部的最小满足者之下，则头部成为最小满足者。最小性逐位置检验。在头部处，`f zero ≺ f zero`{.Agda} 被非自反性反驳。在尾部的位置 `j`{.Agda}，若 `f j`{.Agda} 在头部之下，则由传递性它在旧的最小满足者之下，而旧的最小性 `mi`{.Agda} 反驳了这一点。
<!--ja-->
先頭が尾の最小の充足者より下なら、先頭が新しい最小の充足者になる。最小性は位置ごとに確かめる。先頭では、`f zero ≺ f zero`{.Agda} が非反射性で反駁される。尾の位置 `j`{.Agda} では、`f j`{.Agda} が先頭より下なら推移性によって古い最小の充足者より下になり、古い最小性 `mi`{.Agda} がそれを反駁する。
<!--/-->

```agda
      decide (lt h) = inl (zero , (p₀ , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f zero → ⊥₀
        minAt zero    pj hj = irr (f zero) hj
        minAt (suc j) pj hj = mi j pj (trans (f (suc j)) (f zero) (f (suc i)) hj h)
```

<!--en-->
If the head equals the tail's least satisfier, that satisfier stays. At the head position, a claim that `f zero`{.Agda} is below the satisfier is transported along the equation into a claim that the satisfier is below itself, which irreflexivity refutes. The tail positions are handled by `mi`{.Agda}.
<!--zh-->
若头部等于尾部的最小满足者，则该满足者保持不变。在头部位置，「`f zero`{.Agda} 在该满足者之下」的断言沿等式传输成「该满足者在自身之下」，被非自反性反驳。尾部各位置由 `mi`{.Agda} 处理。
<!--ja-->
先頭が尾の最小の充足者に等しいなら、その充足者がそのまま残る。先頭の位置では、`f zero`{.Agda} がその充足者より下だという主張を等式に沿って輸送すると、充足者が自分自身より下だという主張になり、非反射性が反駁する。尾の位置は `mi`{.Agda} が処理する。
<!--/-->

```agda
      decide (eq h) = inl (suc i , (pi , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
        minAt zero    pj hj = irr (f (suc i)) (subst (λ w → w ≺ f (suc i)) h hj)
        minAt (suc j) pj hj = mi j pj hj
```

<!--en-->
If the tail's least satisfier is below the head, it stays. A claim that the head is below it would give, with the hypothesis, the satisfier below the head and the head below the satisfier, hence by transitivity the satisfier below itself, which irreflexivity refutes. The tail positions are again handled by `mi`{.Agda}.
<!--zh-->
若尾部的最小满足者在头部之下，则它保持不变。若断言头部在它之下，则连同假设，满足者在头部之下且头部在满足者之下，由传递性得满足者在自身之下，被非自反性反驳。尾部各位置同样由 `mi`{.Agda} 处理。
<!--ja-->
尾の最小の充足者が先頭より下なら、それが残る。先頭がそれより下だという主張があれば、仮定と合わせて、充足者が先頭より下で先頭が充足者より下となり、推移性により充足者が自分自身より下となって、非反射性が反駁する。尾の位置はここでも `mi`{.Agda} が処理する。
<!--/-->

```agda
      decide (gt h) = inl (suc i , (pi , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
        minAt zero    pj hj = irr (f (suc i)) (trans (f (suc i)) (f zero) (f (suc i)) h hj)
        minAt (suc j) pj hj = mi j pj hj
```

<!--en-->
In the second case the tail has a least satisfier but the head fails `P`{.Agda}. No comparison is needed, because the head cannot compete: a claim at the head position is refuted by the refutation `n₀`{.Agda}, and the tail positions are handled by `mi`{.Agda}.
<!--zh-->
第二种情形中，尾部有最小满足者而头部不满足 `P`{.Agda}。不需要比较，因为头部无法参与竞争：头部位置上的断言被反驳 `n₀`{.Agda} 反驳，尾部各位置由 `mi`{.Agda} 处理。
<!--ja-->
第二の場合は、尾に最小の充足者があり、先頭は `P`{.Agda} を満たさない。先頭は競争に加われないので比較は要らない。先頭の位置での主張は反駁 `n₀`{.Agda} が反駁し、尾の位置は `mi`{.Agda} が処理する。
<!--/-->

```agda
    combine (inl (i , pi , mi)) (inr n₀) = ∣ inl (suc i , (pi , minAt)) ∣♯
      where
      minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
      minAt zero    pj hj = ⊥₀-rec (n₀ pj)
      minAt (suc j) pj hj = mi j pj hj
```

<!--en-->
In the third case the tail has no satisfier and the head satisfies `P`{.Agda}, so the head is the least satisfier. At the head, minimality is irreflexivity again. A tail position satisfying `P`{.Agda} would contradict the refutation `none`{.Agda} of the tail.
<!--zh-->
第三种情形中，尾部没有满足者而头部满足 `P`{.Agda}，所以头部是最小满足者。在头部处，最小性又是非自反性。尾部中满足 `P`{.Agda} 的位置会与尾部的反驳 `none`{.Agda} 相矛盾。
<!--ja-->
第三の場合は、尾に充足者がなく先頭が `P`{.Agda} を満たすので、先頭が最小の充足者である。先頭での最小性はここでも非反射性である。`P`{.Agda} を満たす尾の位置があれば、尾についての反駁 `none`{.Agda} に矛盾する。
<!--/-->

```agda
    combine (inr none) (inl p₀) = ∣ inl (zero , (p₀ , minAt)) ∣♯
      where
      minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f zero → ⊥₀
      minAt zero    pj hj = irr (f zero) hj
      minAt (suc j) pj hj = ⊥₀-rec (none j pj)
```

<!--en-->
In the fourth case neither the tail nor the head has a satisfier, so the whole list has none. The refutation is assembled position by position: the head goes to `n₀`{.Agda} and every tail position to `none`{.Agda}.
<!--zh-->
第四种情形中，尾部与头部都没有满足者，所以整个清单没有。反驳逐位置拼成：头部交给 `n₀`{.Agda}，尾部每个位置交给 `none`{.Agda}。
<!--ja-->
第四の場合は、尾にも先頭にも充足者がないので、一覧全体にもない。反駁は位置ごとに組み立てる。先頭は `n₀`{.Agda} に、尾の各位置は `none`{.Agda} に渡す。
<!--/-->

```agda
    combine (inr none) (inr n₀) = ∣ inr atAll ∣♯
      where
      atAll : (i : Fin (suc n)) → ⟨ P (f i) ⟩ → ⊥₀
      atAll zero    p = n₀ p
      atAll (suc i) p = none i p
```

<!--en-->
The submodule `Over`{.Agda} adds a list `f`{.Agda} that covers `A`{.Agda}, in the sense of the sheaf existential, and under this premise `scan`{.Agda} can be upgraded to a least element of the whole type.
<!--zh-->
子模块 `Over`{.Agda} 加入一个在层化存在量化的意义下覆盖 `A`{.Agda} 的清单 `f`{.Agda}，在这个前提下，`scan`{.Agda} 可以升级为整个类型的最小元。
<!--ja-->
部分モジュール `Over`{.Agda} は、層化存在量化の意味で `A`{.Agda} を覆う一覧 `f`{.Agda} を加える。この前提のもとで、`scan`{.Agda} は型全体の最小要素へ格上げできる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Over (n : ℕ) (f : Fin n → A)
              (cov : (a : A) → ∥ Σ[ i ∶ Fin n ] (f i ≡ a) ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`least`{.Agda}) If a property `P`{.Agda} with small copies `sP`{.Agda} is inhabited in the sense of the sheaf existential, then there is, in the sheaf existential, a least element of `A`{.Agda} for `P`{.Agda}. First `decisions`{.Agda} supplies a decision of `P`{.Agda} at every entry of the list, using the small copies at the entries, then `scan`{.Agda} finds the outcome for the whole list, and the local function `decide`{.Agda} turns the outcome into an element. Each step continues under `bind♯`{.Agda}.
<!--zh-->
**构造** (`least`{.Agda}) 若带有小副本 `sP`{.Agda} 的性质 `P`{.Agda} 在层化存在量化的意义下是有居的，则在层化存在量化之中，存在 `A`{.Agda} 中关于 `P`{.Agda} 的最小元。先由 `decisions`{.Agda} 借各条目处的小副本给出清单每个条目处对 `P`{.Agda} 的判定，再由 `scan`{.Agda} 找出整个清单的结果，局部函数 `decide`{.Agda} 把结果变成一个元素。每一步都在 `bind♯`{.Agda} 之下继续。
<!--ja-->
**構成** (`least`{.Agda}) 小さな複製 `sP`{.Agda} をもつ性質 `P`{.Agda} が層化存在量化の意味で居住されているなら、層化存在量化の中に、`P`{.Agda} についての `A`{.Agda} の最小要素が存在する。まず `decisions`{.Agda} が各項目での小さな複製を使って一覧の各項目での `P`{.Agda} の判定を供給し、次に `scan`{.Agda} が一覧全体の結果を見つけ、局所関数 `decide`{.Agda} がその結果を要素に変える。どの段階も `bind♯`{.Agda} の下で続く。
<!--/-->

```agda
    least : (P : A → hProp (ℓ-suc ℓ)) → ((a : A) → hasSize ℓ (P a)) → ∥ Σ[ a ∶ A ] ⟨ P a ⟩ ∥♯[ ℓ ]
          → ∥ Σ[ m ∶ A ] Least P m ∥♯[ ℓ ]
    least P sP h = bind♯ (decisions n (λ i → P (f i)) (λ i → sP (f i))) λ dec →
      bind♯ (scan P n f dec) λ fd → ∣ decide fd ∣♯
      where
```

<!--en-->
If no entry satisfies `P`{.Agda}, the local function `nowhere`{.Agda} derives a contradiction from the inhabitation `h`{.Agda}. The goal is the empty type, so `absurd♯`{.Agda} lets us refute the sheaf existential by refuting its witnesses. A witness `a`{.Agda} is covered by some entry, again under `absurd♯`{.Agda}, and transporting `⟨ P a ⟩`{.Agda} to that entry contradicts the assumption `none`{.Agda}.
<!--zh-->
若没有条目满足 `P`{.Agda}，局部函数 `nowhere`{.Agda} 由居住性 `h`{.Agda} 导出矛盾。目标是空类型，所以 `absurd♯`{.Agda} 允许我们通过反驳见证来反驳层化存在量化。见证 `a`{.Agda} 被某个条目覆盖，这里同样在 `absurd♯`{.Agda} 之下，把 `⟨ P a ⟩`{.Agda} 传输到该条目上，就与假设 `none`{.Agda} 矛盾。
<!--ja-->
どの項目も `P`{.Agda} を満たさないなら、局所関数 `nowhere`{.Agda} が居住性 `h`{.Agda} から矛盾を導く。ゴールは空型なので、`absurd♯`{.Agda} により、層化存在量化は証人を反駁することで反駁できる。証人 `a`{.Agda} はある項目に覆われ、これもまた `absurd♯`{.Agda} の下で行い、`⟨ P a ⟩`{.Agda} をその項目へ輸送すると仮定 `none`{.Agda} に矛盾する。
<!--/-->

```agda
      nowhere : ((i : Fin n) → ⟨ P (f i) ⟩ → ⊥₀) → ⊥₀
      nowhere none = absurd♯ (λ a → absurd♯ (λ t → none (t .fst) (subst (λ w → ⟨ P w ⟩) (sym (t .snd)) (a .snd)))
                                            (cov (a .fst))) h
```

<!--en-->
The function `decide`{.Agda} turns the outcome of the scan into an element. If the scan found a least satisfier among the entries, namely `f i`{.Agda}, the element is `f i`{.Agda}, and what remains is to show that it is least among all elements of `A`{.Agda} and not only among the entries.
<!--zh-->
函数 `decide`{.Agda} 把扫描的结果变成一个元素。若扫描在条目中找到了最小满足者，即 `f i`{.Agda}，则该元素就是 `f i`{.Agda}，余下要证明的是它在 `A`{.Agda} 的所有元素中最小，而不仅仅在条目中最小。
<!--ja-->
関数 `decide`{.Agda} は走査の結果を要素に変える。走査が項目の中に最小の充足者 `f i`{.Agda} を見つけたなら、要素は `f i`{.Agda} であり、残るのはそれが項目の中だけでなく `A`{.Agda} のすべての要素の中で最小であることの証明である。
<!--/-->

```agda
      decide : Found P n f → Σ[ m ∶ A ] Least P m
      decide (inl (i , pi , mi)) = f i , (pi , everywhere)
        where
```

<!--en-->
Let `b`{.Agda} satisfy `P`{.Agda} and lie below `f i`{.Agda}. By the covering `cov`{.Agda}, in the sheaf existential, `b`{.Agda} equals some entry `f j`{.Agda}. Under `absurd♯`{.Agda}, both the satisfaction of `P`{.Agda} and the comparison are transported backwards along this equation, and the minimality `mi`{.Agda} of the scan refutes them together.
<!--zh-->
设 `b`{.Agda} 满足 `P`{.Agda} 且在 `f i`{.Agda} 之下。由覆盖性 `cov`{.Agda}，在层化存在量化之中，`b`{.Agda} 等于某个条目 `f j`{.Agda}。在 `absurd♯`{.Agda} 之下，对 `P`{.Agda} 的满足与这个比较都沿此等式反向传输，扫描的最小性 `mi`{.Agda} 同时反驳了二者。
<!--ja-->
`b`{.Agda} が `P`{.Agda} を満たし `f i`{.Agda} より下にあるとする。被覆 `cov`{.Agda} により、層化存在量化の中で `b`{.Agda} はある項目 `f j`{.Agda} に等しい。`absurd♯`{.Agda} の下で、`P`{.Agda} の充足と比較の両方をこの等式に沿って逆向きに輸送すると、走査の最小性 `mi`{.Agda} が二つをまとめて反駁する。
<!--/-->

```agda
        everywhere : (b : A) → ⟨ P b ⟩ → b ≺ f i → ⊥₀
        everywhere b pb hb = absurd♯
          (λ t → mi (t .fst) (subst (λ w → ⟨ P w ⟩) (sym (t .snd)) pb) (subst (λ w → w ≺ f i) (sym (t .snd)) hb))
          (cov b)
```

<!--en-->
If the scan found no satisfier among the entries, `nowhere`{.Agda} refutes this outcome, since `P`{.Agda} was assumed to be inhabited.
<!--zh-->
若扫描在条目中没有找到满足者，则 `nowhere`{.Agda} 反驳这个结果，因为假定了 `P`{.Agda} 是有居的。
<!--ja-->
走査が項目の中に充足者を見つけなかったなら、`P`{.Agda} は居住されていると仮定したので、`nowhere`{.Agda} がこの結果を反駁する。
<!--/-->

```agda
      decide (inr none) = ⊥₀-rec (nowhere none)
```

<!--en-->
Well-foundedness is stated with the sheafified accessibility predicate. For the relation `≺`{.Agda}, the type `W.Acc♯ a`{.Agda} holds evidence that `a`{.Agda} is accessible: evidence for every predecessor gives evidence for `a`{.Agda} by `W.acc`{.Agda}, and the evidence may be glued along irrefutable propositions. This type is a proposition, by `W.isPropAcc♯`{.Agda}, and null, by `W.nullAcc♯`{.Agda}. Being null, it is a legitimate goal for `rec♯`{.Agda}, which is the property used next: the proof below eliminates sheaf existentials into it. The proof is a counting argument and needs no excluded middle. From a table of decisions of the relation between entries, each entry gets a rank, the number of entries below it; ranks increase strictly along `≺`{.Agda}, and accessibility follows by induction on the rank.
<!--zh-->
良基性用层化的可及性谓词来陈述。对关系 `≺`{.Agda}，类型 `W.Acc♯ a`{.Agda} 持有 `a`{.Agda} 可及的证据：每个前驱的证据经 `W.acc`{.Agda} 给出 `a`{.Agda} 的证据，而且证据可以沿不可反驳命题粘合。这个类型是命题 (`W.isPropAcc♯`{.Agda})，并且是零化的 (`W.nullAcc♯`{.Agda})。因为是零化的，它可以作为 `rec♯`{.Agda} 的目标，这正是接下来要用的性质：下面的证明把层化存在量化消去到其中。证明是一个计数论证，不需要排中律。由条目之间关系的判定表，每个条目得到一个秩，即在它之下的条目个数；秩沿 `≺`{.Agda} 严格递增，于是可及性由对秩的归纳得出。
<!--ja-->
整礎性は層化された到達可能性の述語で述べる。関係 `≺`{.Agda} について、型 `W.Acc♯ a`{.Agda} は `a`{.Agda} が到達可能であることの証拠をもつ。すべての前者の証拠から `W.acc`{.Agda} によって `a`{.Agda} の証拠が得られ、証拠は反論不能な命題に沿って貼り合わせられる。この型は命題 (`W.isPropAcc♯`{.Agda}) であり、零化命題 (`W.nullAcc♯`{.Agda}) である。零化命題であるから `rec♯`{.Agda} のゴールにでき、これが次に使う性質である。以下の証明は層化存在量化をこの型へ除去する。証明は計数による議論であり、排中律を必要としない。項目間の関係の判定表から各項目にランク、すなわちその下にある項目の個数を与える。ランクは `≺`{.Agda} に沿って真に増加し、到達可能性はランクについての帰納法から従う。
<!--/-->

```agda
    private module W = Sheafified _≺_ ℓ
```

<!--en-->
**Definition** (`Table`{.Agda}) A table records, for every pair of entries `k`{.Agda} and `i`{.Agda}, a decision whether `f k ≺ f i`{.Agda}. The definitions of the counting argument are private to the submodule.
<!--zh-->
**定义** (`Table`{.Agda}) 判定表对每一对条目 `k`{.Agda} 与 `i`{.Agda} 记录 `f k ≺ f i`{.Agda} 是否成立的判定。计数论证中的定义都是该子模块私有的。
<!--ja-->
**定義** (`Table`{.Agda}) 判定表は、項目の各組 `k`{.Agda}、`i`{.Agda} について `f k ≺ f i`{.Agda} かどうかの判定を記録する。計数の議論の定義はこの部分モジュールの中だけで使う。
<!--/-->

```agda
    private
      Table : Type (ℓ-suc ℓ)
      Table = (k i : Fin n) → Dec′ (f k ≺ f i)
```

<!--en-->
**Lemma** (`table`{.Agda}) A table exists in the sheaf existential. Trichotomy compares two entries in the sheaf existential, `triDec`{.Agda} turns the outcome into a decision of `f k ≺ f i`{.Agda}, and `finChoice`{.Agda}, applied twice, collects the decisions for all pairs.
<!--zh-->
**引理** (`table`{.Agda}) 判定表在层化存在量化之中存在。三分律在层化存在量化之中比较两个条目，`triDec`{.Agda} 把结果变成 `f k ≺ f i`{.Agda} 的判定，两次应用 `finChoice`{.Agda} 收集所有条目对上的判定。
<!--ja-->
**補題** (`table`{.Agda}) 判定表は層化存在量化の中に存在する。三分律が二つの項目を層化存在量化の中で比べ、`triDec`{.Agda} がその結果を `f k ≺ f i`{.Agda} の判定に変え、`finChoice`{.Agda} を二度適用してすべての組の判定を集める。
<!--/-->

```agda
      table : ∥ Table ∥♯[ ℓ ]
      table = finChoice n (λ k → (i : Fin n) → Dec′ (f k ≺ f i))
        (λ k → finChoice n (λ i → Dec′ (f k ≺ f i)) (λ i → map♯ (triDec _≺_ irr trans (f k) (f i)) (tri (f k) (f i))))
```

<!--en-->
**Definition** (`rank`{.Agda}) Given a table `T`{.Agda}, the rank of the entry `i`{.Agda} is the count of its column: the number of entries `k`{.Agda} with `f k ≺ f i`{.Agda}.
<!--zh-->
**定义** (`rank`{.Agda}) 给定判定表 `T`{.Agda}，条目 `i`{.Agda} 的秩是它那一列的计数，即满足 `f k ≺ f i`{.Agda} 的条目 `k`{.Agda} 的个数。
<!--ja-->
**定義** (`rank`{.Agda}) 判定表 `T`{.Agda} が与えられたとき、項目 `i`{.Agda} のランクはその列の計数、すなわち `f k ≺ f i`{.Agda} となる項目 `k`{.Agda} の個数である。
<!--/-->

```agda
      rank : Table → Fin n → ℕ
      rank T i = count n (λ k → toBool (T k i))
```

<!--en-->
**Lemma** (`rank-<`{.Agda}) Ranks increase strictly along the relation: if `f j ≺ f i`{.Agda}, then `rank T j < rank T i`{.Agda}. Every entry below `f j`{.Agda} is below `f i`{.Agda} by transitivity, which `toBool-sound`{.Agda} and `toBool-true`{.Agda} translate between bits and proofs. The entry `j`{.Agda} itself is below `f i`{.Agda} but not below itself, by irreflexivity and `toBool-false`{.Agda}. So `count-<`{.Agda} applies at the position `j`{.Agda}.
<!--zh-->
**引理** (`rank-<`{.Agda}) 秩沿关系严格递增：若 `f j ≺ f i`{.Agda}，则 `rank T j < rank T i`{.Agda}。由传递性，`f j`{.Agda} 之下的每个条目都在 `f i`{.Agda} 之下，`toBool-sound`{.Agda} 与 `toBool-true`{.Agda} 在比特与证明之间翻译。条目 `j`{.Agda} 本身在 `f i`{.Agda} 之下，但由非自反性与 `toBool-false`{.Agda}，它不在自身之下。于是 `count-<`{.Agda} 在位置 `j`{.Agda} 处适用。
<!--ja-->
**補題** (`rank-<`{.Agda}) ランクは関係に沿って真に増加する。`f j ≺ f i`{.Agda} なら `rank T j < rank T i`{.Agda} である。推移性により `f j`{.Agda} より下の項目はすべて `f i`{.Agda} より下にあり、`toBool-sound`{.Agda} と `toBool-true`{.Agda} がビットと証明の間を翻訳する。項目 `j`{.Agda} 自身は `f i`{.Agda} より下にあるが、非反射性と `toBool-false`{.Agda} により自分自身より下にはない。したがって位置 `j`{.Agda} で `count-<`{.Agda} が使える。
<!--/-->

```agda
      rank-< : (T : Table) (j i : Fin n) → f j ≺ f i → rank T j < rank T i
      rank-< T j i h = count-< n (λ k → toBool (T k j)) (λ k → toBool (T k i))
        (λ k e → toBool-true (T k i) (trans (f k) (f j) (f i) (toBool-sound (T k j) e) h))
        j (toBool-false (T j j) (irr (f j))) (toBool-true (T j i) h)
```

<!--en-->
**Lemma** (`accBy`{.Agda}) An entry whose rank is below a bound `m`{.Agda} is accessible. The proof is by induction on `m`{.Agda}. No rank is below `0`{.Agda}, by `¬-<-zero`{.Agda}.
<!--zh-->
**引理** (`accBy`{.Agda}) 秩低于界 `m`{.Agda} 的条目是可及的。证明对 `m`{.Agda} 归纳。由 `¬-<-zero`{.Agda}，没有秩低于 `0`{.Agda}。
<!--ja-->
**補題** (`accBy`{.Agda}) ランクが上界 `m`{.Agda} より小さい項目は到達可能である。証明は `m`{.Agda} についての帰納法による。`¬-<-zero`{.Agda} により、`0`{.Agda} より小さいランクはない。
<!--/-->

```agda
      accBy : (T : Table) (m : ℕ) (i : Fin n) → rank T i < m → W.Acc♯ (f i)
      accBy T zero    i r = ⊥₀-rec (¬-<-zero r)
```

<!--en-->
For the bound `suc m`{.Agda}, `W.acc`{.Agda} reduces the accessibility of `f i`{.Agda} to that of every predecessor `b`{.Agda}, in the local function `down`{.Agda}. The goal `W.Acc♯ b`{.Agda} is null, so `rec♯`{.Agda} eliminates the covering `cov b`{.Agda} into it.
<!--zh-->
对界 `suc m`{.Agda}，`W.acc`{.Agda} 在局部函数 `down`{.Agda} 中把 `f i`{.Agda} 的可及性归结为每个前驱 `b`{.Agda} 的可及性。目标 `W.Acc♯ b`{.Agda} 是零化的，所以 `rec♯`{.Agda} 把覆盖 `cov b`{.Agda} 消去到其中。
<!--ja-->
上界が `suc m`{.Agda} のとき、`W.acc`{.Agda} は局所関数 `down`{.Agda} の中で `f i`{.Agda} の到達可能性を各前者 `b`{.Agda} の到達可能性に帰着させる。ゴール `W.Acc♯ b`{.Agda} は零化命題なので、`rec♯`{.Agda} が被覆 `cov b`{.Agda} をそこへ除去する。
<!--/-->

```agda
      accBy T (suc m) i r = W.acc down
        where
        down : (b : A) → b ≺ f i → W.Acc♯ b
        down b hb = rec♯ (W.Acc♯ b , W.isPropAcc♯) (W.nullAcc♯ b) at (cov b)
          where
```

<!--en-->
The covering gives an entry `f j`{.Agda} equal to `b`{.Agda}. Its rank is below that of `i`{.Agda} by `rank-<`{.Agda}, hence below `m`{.Agda} by `<≤-trans`{.Agda} and `pred-≤-pred`{.Agda}, and the induction hypothesis, transported along the equation, gives the accessibility of `b`{.Agda}.
<!--zh-->
覆盖给出一个等于 `b`{.Agda} 的条目 `f j`{.Agda}。由 `rank-<`{.Agda}，它的秩低于 `i`{.Agda} 的秩，于是由 `<≤-trans`{.Agda} 与 `pred-≤-pred`{.Agda} 低于 `m`{.Agda}；归纳假设沿等式搬运后给出 `b`{.Agda} 的可及性。
<!--ja-->
被覆は `b`{.Agda} に等しい項目 `f j`{.Agda} を与える。そのランクは `rank-<`{.Agda} により `i`{.Agda} のランクより小さく、したがって `<≤-trans`{.Agda} と `pred-≤-pred`{.Agda} により `m`{.Agda} より小さい。帰納法の仮定を等式に沿って運ぶと、`b`{.Agda} の到達可能性が得られる。
<!--/-->

```agda
          at : Σ[ j ∶ Fin n ] (f j ≡ b) → W.Acc♯ b
          at (j , q) = subst W.Acc♯ q
            (accBy T m j (<≤-trans (rank-< T j i (subst (_≺ f i) (sym q) hb)) (pred-≤-pred r)))
```

<!--en-->
**Theorem** (`wellFounded`{.Agda}) The relation `≺`{.Agda} is well-founded in the sheafified sense. The goal `W.Acc♯ a`{.Agda} is null, so `rec♯`{.Agda} eliminates the sheaf existential of a table, and the local function `withTable`{.Agda} proves the accessibility of `a`{.Agda} from a table.
<!--zh-->
**定理** (`wellFounded`{.Agda}) 关系 `≺`{.Agda} 在层化的意义下是良基的。目标 `W.Acc♯ a`{.Agda} 是零化的，所以 `rec♯`{.Agda} 消去判定表的层化存在量化，局部函数 `withTable`{.Agda} 由判定表证明 `a`{.Agda} 的可及性。
<!--ja-->
**定理** (`wellFounded`{.Agda}) 関係 `≺`{.Agda} は層化された意味で整礎である。ゴール `W.Acc♯ a`{.Agda} は零化命題なので、`rec♯`{.Agda} が判定表の層化存在量化を除去し、局所関数 `withTable`{.Agda} が判定表から `a`{.Agda} の到達可能性を示す。
<!--/-->

```agda
    wellFounded : W.WellFounded♯
    wellFounded a = rec♯ (W.Acc♯ a , W.isPropAcc♯) (W.nullAcc♯ a) withTable table
```

<!--en-->
**Proof** Given a table `T`{.Agda}, the element `a`{.Agda} is covered by some entry, again in the sheaf existential, and `rec♯`{.Agda} eliminates the covering into the null goal.
<!--zh-->
**证明** 给定判定表 `T`{.Agda}，元素 `a`{.Agda} 被某个条目覆盖，这同样在层化存在量化之中，`rec♯`{.Agda} 把这个覆盖消去到零化的目标中。
<!--ja-->
**証明** 判定表 `T`{.Agda} が与えられたとき、要素 `a`{.Agda} はある項目に覆われる。これもまた層化存在量化の中であり、`rec♯`{.Agda} がこの被覆を零化命題であるゴールへ除去する。
<!--/-->

```agda
      where
      withTable : Table → W.Acc♯ a
      withTable T = rec♯ (W.Acc♯ a , W.isPropAcc♯) (W.nullAcc♯ a) at (cov a)
```

<!--en-->
If `a`{.Agda} is the entry `f i`{.Agda}, then `accBy`{.Agda} with the bound `suc (rank T i)`{.Agda}, which exceeds the rank by `≤-refl`{.Agda}, gives the accessibility of `f i`{.Agda}, transported along the equation to `a`{.Agda}. No infinite descending sequence is constructed, and no least non-accessible element is needed: the ranks give a direct induction.
<!--zh-->
若 `a`{.Agda} 就是条目 `f i`{.Agda}，则以 `suc (rank T i)`{.Agda} 为界的 `accBy`{.Agda} 给出 `f i`{.Agda} 的可及性 (由 `≤-refl`{.Agda}，这个界大于秩)，再沿等式搬运到 `a`{.Agda}。这里既没有构造任何无穷下降序列，也不需要最小的不可及元素：秩直接给出归纳。
<!--ja-->
`a`{.Agda} が項目 `f i`{.Agda} であるとき、上界を `suc (rank T i)`{.Agda} とした `accBy`{.Agda} が `f i`{.Agda} の到達可能性を与え (`≤-refl`{.Agda} によりこの上界はランクより大きい)、それを等式に沿って `a`{.Agda} へ運ぶ。無限下降列は構成されず、到達不能な最小要素も必要ない。ランクが直接の帰納法を与える。
<!--/-->

```agda
        where
        at : Σ[ i ∶ Fin n ] (f i ≡ a) → W.Acc♯ a
        at (i , q) = subst W.Acc♯ q (accBy T (suc (rank T i)) i ≤-refl)
```

</div>
</details>

</div>
</details>

<!--en-->
## The earliest disagreement

Fix a set `A`{.Agda} and a relation `R`{.Agda} on sets, to be read as an order on the members of `A`{.Agda}. Two sets are compared by looking at where they differ inside `A`{.Agda}. A set `x`{.Agda} precedes `y`{.Agda} when, at the `R`-earliest point `z`{.Agda} where they disagree, the point `z`{.Agda} belongs to `y`{.Agda}. So `y`{.Agda} is the larger set, because it contains the first point of difference.

On subsets of the natural numbers with their usual order, this comparison has an infinite descent: the set of all numbers is above the set of all numbers from one on, which is above the set of all numbers from two on, and so forth, since each set deletes the earliest remaining point. The comparison alone does not forbid this. Over a finite `A`{.Agda} there are only finitely many subsets, and the finite search of the previous section applies. This section proves the laws that hold for every `A`{.Agda}, and well-foundedness is obtained later from the finite search.

**Definition** (`Agrees`{.Agda}) The sets `x`{.Agda} and `y`{.Agda} agree below `z`{.Agda} when every member `w`{.Agda} of `A`{.Agda} that `R`{.Agda} places before `z`{.Agda} belongs to `x`{.Agda} exactly when it belongs to `y`{.Agda}, in both directions.
<!--zh-->
## 最早分歧

固定集合 `A`{.Agda} 和集合上的关系 `R`{.Agda}，把它读作 `A`{.Agda} 的成员上的序。两个集合通过它们在 `A`{.Agda} 之内何处不同来比较。设在 `R` 意义下最早出现分歧的点是 `z`{.Agda}，若 `z`{.Agda} 属于 `y`{.Agda}，就称 `x`{.Agda} 先于 `y`{.Agda}。因此 `y`{.Agda} 是较大的集合，因为它含有第一个相异点。

对自然数的子集，取通常的序，这种比较有无穷下降：全体数的集合高于从一起的全体数的集合，后者又高于从二起的全体数的集合，依此类推，因为每个集合都删去了剩下的最早一点。仅凭这一比较并不能排除这种情形。当 `A`{.Agda} 有限时，子集只有有限多个，上一节的有限搜索就可以应用。本节证明对每个 `A`{.Agda} 都成立的定律，良基性则稍后由有限搜索得到。

**定义** (`Agrees`{.Agda}) 当 `A`{.Agda} 中每个被 `R`{.Agda} 置于 `z`{.Agda} 之前的成员 `w`{.Agda}，属于 `x`{.Agda} 当且仅当属于 `y`{.Agda} (双向) 时，称 `x`{.Agda} 与 `y`{.Agda} 在 `z`{.Agda} 之下一致。
<!--ja-->
## 最初の相違

集合 `A`{.Agda} と集合上の関係 `R`{.Agda} を固定し、`R`{.Agda} を `A`{.Agda} の要素の順序と読む。二つの集合は、`A`{.Agda} の中のどこで異なるかによって比べる。`R` に関して最初に食い違う点 `z`{.Agda} が `y`{.Agda} に属するとき、`x`{.Agda} は `y`{.Agda} に先行するという。したがって `y`{.Agda} は最初の相違を含むので大きいほうの集合である。

自然数の部分集合を通常の順序で見ると、この比較には無限降下がある。すべての数の集合は一以上のすべての数の集合より上にあり、それは二以上のすべての数の集合より上にあり、以下同様である。各集合が、残っている最初の点を削るからである。比較だけではこれを排除できない。`A`{.Agda} が有限なら部分集合は有限個しかなく、前の節の有限探索が使える。この節はすべての `A`{.Agda} について成り立つ法則を証明し、整礎性は後で有限探索から得る。

**定義** (`Agrees`{.Agda}) `A`{.Agda} の要素 `w`{.Agda} のうち `R`{.Agda} が `z`{.Agda} の前に置くものすべてについて、`w`{.Agda} が `x`{.Agda} に属することと `y`{.Agda} に属することが (双方向に) 同値であるとき、`x`{.Agda} と `y`{.Agda} は `z`{.Agda} の下で一致するという。
<!--/-->

```agda
Agrees : (R : S → S → hProp (ℓ-suc ℓ)) (A x y z : S) → Type (ℓ-suc ℓ)
Agrees R A x y z = (w : S) → w ∈ᵗ A → ⟨ R w z ⟩ → (w ∈ᵗ x → w ∈ᵗ y) × (w ∈ᵗ y → w ∈ᵗ x)
```

<!--en-->
**Definition** (`Witness`{.Agda}) A witness that `x`{.Agda} precedes `y`{.Agda} at `z`{.Agda} consists of four facts. The point `z`{.Agda} lies in `A`{.Agda}, it belongs to `y`{.Agda}, it does not belong to `x`{.Agda}, and `x`{.Agda} and `y`{.Agda} agree below `z`{.Agda}. Thus `z`{.Agda} is the earliest point of disagreement, and the set that contains it is the larger.
<!--zh-->
**定义** (`Witness`{.Agda}) `x`{.Agda} 在 `z`{.Agda} 处先于 `y`{.Agda} 的见证由四条事实组成：点 `z`{.Agda} 在 `A`{.Agda} 中，它属于 `y`{.Agda}，它不属于 `x`{.Agda}，并且 `x`{.Agda} 与 `y`{.Agda} 在 `z`{.Agda} 之下一致。于是 `z`{.Agda} 是最早的分歧点，含有它的集合较大。
<!--ja-->
**定義** (`Witness`{.Agda}) `x`{.Agda} が `z`{.Agda} で `y`{.Agda} に先行することの証人は四つの事実からなる。点 `z`{.Agda} は `A`{.Agda} にあり、`y`{.Agda} に属し、`x`{.Agda} に属さず、かつ `x`{.Agda} と `y`{.Agda} は `z`{.Agda} の下で一致する。したがって `z`{.Agda} は最初の相違であり、それを含む集合のほうが大きい。
<!--/-->

```agda
Witness : (R : S → S → hProp (ℓ-suc ℓ)) (A x y z : S) → Type (ℓ-suc ℓ)
Witness R A x y z = (z ∈ᵗ A) × (z ∈ᵗ y) × (z ∈ᵗ x → ⊥₀) × Agrees R A x y z
```

<!--en-->
**Definition** (`precedes`{.Agda}) The relation `precedes R A x y`{.Agda} says that a witness exists, as a sheaf existential packaged as a proposition. The witness is not chosen, and its existence is all that is asserted.
<!--zh-->
**定义** (`precedes`{.Agda}) 关系 `precedes R A x y`{.Agda} 说见证存在，这个存在是层化存在量化，包装成一个命题。见证并没有被选定，断言的只是它的存在。
<!--ja-->
**定義** (`precedes`{.Agda}) 関係 `precedes R A x y`{.Agda} は証人が存在することを述べる。この存在は層化存在量化であり、命題としてまとめられる。証人は選ばれず、主張されるのはその存在だけである。
<!--/-->

```agda
precedes : (R : S → S → hProp (ℓ-suc ℓ)) (A : S) → S → S → hProp (ℓ-suc ℓ)
precedes R A x y = ∥ Σ[ z ∶ S ] Witness R A x y z ∥♯ₚ[ ℓ ]
```

<!--en-->
**Fact** (`nullPrecedes`{.Agda}) The relation `precedes`{.Agda} is a null proposition, because every sheaf existential is. This lets later proofs eliminate it into any null goal.
<!--zh-->
**事实** (`nullPrecedes`{.Agda}) 关系 `precedes`{.Agda} 是零化命题，因为每个层化存在量化都是。这使得后面的证明可以把它消去到任何零化的目标中。
<!--ja-->
**事実** (`nullPrecedes`{.Agda}) 関係 `precedes`{.Agda} は零化命題である。すべての層化存在量化がそうだからである。これにより、後の証明はそれを任意の零化命題であるゴールへ除去できる。
<!--/-->

```agda
nullPrecedes : (R : S → S → hProp (ℓ-suc ℓ)) (A x y : S) → isNull ℓ (precedes R A x y)
nullPrecedes R A x y = null∥∥♯ _
```

<!--en-->
**Lemma** (`precedes-irrefl`{.Agda}) No set precedes itself. A witness for `x`{.Agda} against `x`{.Agda} would give a point `z`{.Agda} that belongs to `x`{.Agda} and does not belong to `x`{.Agda}. The goal is the empty type, which is null, so `rec♯`{.Agda} eliminates the sheaf existential, and the hypothesis on the base order is not needed.
<!--zh-->
**引理** (`precedes-irrefl`{.Agda}) 没有集合先于自身。`x`{.Agda} 对 `x`{.Agda} 的见证会给出一个点 `z`{.Agda}，它既属于 `x`{.Agda} 又不属于 `x`{.Agda}。目标是空类型，它是零化的，所以 `rec♯`{.Agda} 可以消去层化存在量化，而且不需要关于基序的任何假设。
<!--ja-->
**補題** (`precedes-irrefl`{.Agda}) どの集合も自分自身に先行しない。`x`{.Agda} の `x`{.Agda} に対する証人があれば、`x`{.Agda} に属しかつ属さない点 `z`{.Agda} が得られる。ゴールは空型で零化命題なので、`rec♯`{.Agda} が層化存在量化を除去でき、基底の順序についての仮定は要らない。
<!--/-->

```agda
precedes-irrefl : (R : S → S → hProp (ℓ-suc ℓ)) (A x : S) → ⟨ precedes R A x x ⟩ → ⊥₀
precedes-irrefl R A x h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (t .snd .snd .snd .fst (t .snd .snd .fst))) h .lower
```

<!--en-->
**Definition** (`Tri♯`{.Agda}) For two sets, `Tri♯ R x y`{.Agda} is the proposition that, in the sheaf existential, one of `R x y`{.Agda}, `x ≡ y`{.Agda} or `R y x`{.Agda} holds. It is trichotomy in the logic of null propositions. A null goal can be proved by cases on it, though no alternative is singled out.
<!--zh-->
**定义** (`Tri♯`{.Agda}) 对两个集合，`Tri♯ R x y`{.Agda} 是这样的命题：在层化存在量化之中，`R x y`{.Agda}、`x ≡ y`{.Agda}、`R y x`{.Agda} 三者之一成立。这就是零化命题逻辑中的三分律。零化的目标可以对它分情形证明，但并不指定是哪一种情形。
<!--ja-->
**定義** (`Tri♯`{.Agda}) 二つの集合に対し、`Tri♯ R x y`{.Agda} は、層化存在量化の中で `R x y`{.Agda}、`x ≡ y`{.Agda}、`R y x`{.Agda} のいずれかが成り立つという命題である。これは零化命題の論理における三分律である。零化命題であるゴールはこれについての場合分けで証明できるが、どれであるかは特定されない。
<!--/-->

```agda
Tri♯ : (R : S → S → hProp (ℓ-suc ℓ)) (x y : S) → hProp (ℓ-suc ℓ)
Tri♯ R x y = ∥ Tri ⟨ R x y ⟩ (x ≡ y) ⟨ R y x ⟩ ∥♯ₚ[ ℓ ]
```

<!--en-->
Transitivity and trichotomy of `precedes R A`{.Agda} do need assumptions on the base order `R`{.Agda}, and they need different ones. The submodule `Difference`{.Agda} takes three. The hypotheses `baseTri`{.Agda} and `baseTrans`{.Agda} say that `R`{.Agda} is trichotomous and transitive on the members of `A`{.Agda}. The hypothesis `baseLeast`{.Agda} is the least-element principle: from a property of members of `A`{.Agda} that has small copies and is inhabited in the sheaf existential, it returns, in the sheaf existential, a member satisfying it with no smaller member of `A`{.Agda} satisfying it. In the tower these hypotheses are supplied by the stage below.
<!--zh-->
`precedes R A`{.Agda} 的传递性与三分律确实需要对基序 `R`{.Agda} 作假设，而且二者需要的假设不同。子模块 `Difference`{.Agda} 取三条假设。假设 `baseTri`{.Agda} 与 `baseTrans`{.Agda} 说 `R`{.Agda} 在 `A`{.Agda} 的成员上是三歧、传递的。假设 `baseLeast`{.Agda} 是最小元原理：对于 `A`{.Agda} 的成员上一个有小副本且在层化存在量化中有居的性质，它在层化存在量化之中返回一个满足该性质的成员，使得 `A`{.Agda} 中没有更小的成员满足它。在塔中，这些假设由下一[层]{.term-ref #stage}提供。
<!--ja-->
`precedes R A`{.Agda} の推移性と三分律には、基底の順序 `R`{.Agda} についての仮定が実際に必要であり、必要な仮定は二つで異なる。部分モジュール `Difference`{.Agda} は三つの仮定を取る。仮定 `baseTri`{.Agda} と `baseTrans`{.Agda} は、`R`{.Agda} が `A`{.Agda} の要素上で三分的かつ推移的であることを述べる。仮定 `baseLeast`{.Agda} は最小要素の原理である。小さな複製をもち、層化存在量化の中で居住されている `A`{.Agda} の要素の性質に対し、層化存在量化の中で、それを満たし、それを満たすより小さい `A`{.Agda} の要素が存在しない要素を返す。塔では、これらの仮定は一つ下の段階が供給する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Difference (R : S → S → hProp (ℓ-suc ℓ)) (A : S)
  (baseTri : (a b : S) → a ∈ᵗ A → b ∈ᵗ A → ⟨ Tri♯ R a b ⟩)
  (baseTrans : (a b c : S) → ⟨ R a b ⟩ → ⟨ R b c ⟩ → ⟨ R a c ⟩)
  (baseLeast : (P : S → hProp (ℓ-suc ℓ)) → ((a : S) → hasSize ℓ (P a))
             → ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × ⟨ P a ⟩) ∥♯[ ℓ ]
             → ∥ Σ[ m ∶ S ] ((m ∈ᵗ A) × ⟨ P m ⟩ × ((b : S) → b ∈ᵗ A → ⟨ P b ⟩ → ⟨ R b m ⟩ → ⊥₀)) ∥♯[ ℓ ])
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`precedes-trans`{.Agda}) Transitivity compares two witnesses. If `x`{.Agda} precedes `y`{.Agda} at `p`{.Agda} and `y`{.Agda} precedes `z`{.Agda} at `q`{.Agda}, then `p`{.Agda} and `q`{.Agda} are different, since `p`{.Agda} belongs to `y`{.Agda} and `q`{.Agda} does not. Whichever of the two is smaller for `R`{.Agda} witnesses that `x`{.Agda} precedes `z`{.Agda}. The goal is a null proposition, so `rec♯`{.Agda} eliminates the two sheaf existentials in turn.
<!--zh-->
**引理** (`precedes-trans`{.Agda}) 传递性是对两个见证的比较。若 `x`{.Agda} 在 `p`{.Agda} 处先于 `y`{.Agda}，`y`{.Agda} 在 `q`{.Agda} 处先于 `z`{.Agda}，则 `p`{.Agda} 与 `q`{.Agda} 不同，因为 `p`{.Agda} 属于 `y`{.Agda} 而 `q`{.Agda} 不属于。二者中按 `R`{.Agda} 较小的那个见证 `x`{.Agda} 先于 `z`{.Agda}。目标是零化命题，所以 `rec♯`{.Agda} 依次消去两个层化存在量化。
<!--ja-->
**補題** (`precedes-trans`{.Agda}) 推移性は二つの証人の比較である。`x`{.Agda} が `p`{.Agda} で `y`{.Agda} に先行し、`y`{.Agda} が `q`{.Agda} で `z`{.Agda} に先行するなら、`p`{.Agda} は `y`{.Agda} に属し `q`{.Agda} は属さないので、`p`{.Agda} と `q`{.Agda} は異なる。二つのうち `R`{.Agda} で小さいほうが、`x`{.Agda} が `z`{.Agda} に先行することの証人になる。ゴールは零化命題なので、`rec♯`{.Agda} が二つの層化存在量化を順に除去する。
<!--/-->

```agda
  precedes-trans : (x y z : S) → ⟨ precedes R A x y ⟩ → ⟨ precedes R A y z ⟩ → ⟨ precedes R A x z ⟩
  precedes-trans x y z hxy hyz =
    rec♯ (precedes R A x z) (nullPrecedes R A x z)
      (λ wp → rec♯ (precedes R A x z) (nullPrecedes R A x z) (both wp) hyz) hxy
    where
```

<!--en-->
With both witnesses opened, the local function `both`{.Agda} receives all their data. The two points are compared by the base trichotomy `baseTri`{.Agda}, which is again a sheaf existential, and the function `decide`{.Agda} treats its three outcomes.
<!--zh-->
两个见证都展开后，局部函数 `both`{.Agda} 接收它们的全部数据。两个点由基序的三分律 `baseTri`{.Agda} 比较，它同样是层化存在量化，函数 `decide`{.Agda} 处理其三种结果。
<!--ja-->
二つの証人を開くと、局所関数 `both`{.Agda} がそれらのデータをすべて受け取る。二つの点は基底の三分律 `baseTri`{.Agda} で比較され、これもまた層化存在量化であり、関数 `decide`{.Agda} がその三つの結果を扱う。
<!--/-->

```agda
    both : Σ[ p ∶ S ] Witness R A x y p → Σ[ q ∶ S ] Witness R A y z q → ⟨ precedes R A x z ⟩
    both (p , p∈A , p∈y , p∉x , agp) (q , q∈A , q∈z , q∉y , agq) =
      rec♯ (precedes R A x z) (nullPrecedes R A x z) decide (baseTri p q p∈A q∈A)
      where
```

<!--en-->
If `p`{.Agda} is below `q`{.Agda}, then `p`{.Agda} witnesses that `x`{.Agda} precedes `z`{.Agda}. The point `p`{.Agda} lies in `A`{.Agda} and not in `x`{.Agda} by the first witness, and it belongs to `z`{.Agda} because the agreement `agq`{.Agda} of the second witness, read at the point `p`{.Agda} below `q`{.Agda}, carries membership in `y`{.Agda} to membership in `z`{.Agda}. What remains is the agreement of `x`{.Agda} and `z`{.Agda} below `p`{.Agda}.
<!--zh-->
若 `p`{.Agda} 在 `q`{.Agda} 之下，则 `p`{.Agda} 见证 `x`{.Agda} 先于 `z`{.Agda}。由第一个见证，点 `p`{.Agda} 在 `A`{.Agda} 中且不在 `x`{.Agda} 中；它属于 `z`{.Agda}，因为第二个见证的一致性 `agq`{.Agda} 在 `q`{.Agda} 之下的点 `p`{.Agda} 处读取，把属于 `y`{.Agda} 传到属于 `z`{.Agda}。余下的是 `x`{.Agda} 与 `z`{.Agda} 在 `p`{.Agda} 之下的一致性。
<!--ja-->
`p`{.Agda} が `q`{.Agda} より下なら、`p`{.Agda} が `x`{.Agda} が `z`{.Agda} に先行することの証人になる。第一の証人により点 `p`{.Agda} は `A`{.Agda} にあって `x`{.Agda} にない。また `p`{.Agda} は `z`{.Agda} に属する。第二の証人の一致 `agq`{.Agda} を `q`{.Agda} より下の点 `p`{.Agda} で読むと、`y`{.Agda} への所属が `z`{.Agda} への所属に運ばれるからである。残るのは `x`{.Agda} と `z`{.Agda} が `p`{.Agda} の下で一致することである。
<!--/-->

```agda
      decide : Tri ⟨ R p q ⟩ (p ≡ q) ⟨ R q p ⟩ → ⟨ precedes R A x z ⟩
      decide (lt h) = ∣ p , (p∈A , (agq p p∈A h .fst p∈y , (p∉x , ag))) ∣♯
        where
```

<!--en-->
Take a member `w`{.Agda} of `A`{.Agda} below `p`{.Agda}. By base transitivity `w`{.Agda} is also below `q`{.Agda}, so both agreements apply at `w`{.Agda}. Membership in `x`{.Agda} passes to `y`{.Agda} by `agp`{.Agda} and then to `z`{.Agda} by `agq`{.Agda}, and the reverse direction runs through the same two steps backwards.
<!--zh-->
取 `A`{.Agda} 的成员 `w`{.Agda} 且 `w`{.Agda} 在 `p`{.Agda} 之下。由基序的传递性，`w`{.Agda} 也在 `q`{.Agda} 之下，所以两个一致性都适用于 `w`{.Agda}。属于 `x`{.Agda} 经 `agp`{.Agda} 传到属于 `y`{.Agda}，再经 `agq`{.Agda} 传到属于 `z`{.Agda}，相反的方向则按这两步倒过来走。
<!--ja-->
`p`{.Agda} より下にある `A`{.Agda} の要素 `w`{.Agda} をとる。基底の推移性により `w`{.Agda} は `q`{.Agda} より下でもあるので、二つの一致がどちらも `w`{.Agda} で使える。`x`{.Agda} への所属は `agp`{.Agda} で `y`{.Agda} へ、続いて `agq`{.Agda} で `z`{.Agda} へ移り、逆向きは同じ二歩を逆にたどる。
<!--/-->

```agda
        ag : Agrees R A x z p
        ag w w∈A hw =
            (λ wx → agq w w∈A (baseTrans w p q hw h) .fst (agp w w∈A hw .fst wx))
          , (λ wz → agp w w∈A hw .snd (agq w w∈A (baseTrans w p q hw h) .snd wz))
```

<!--en-->
If `p`{.Agda} equals `q`{.Agda}, the case is impossible: `p`{.Agda} belongs to `y`{.Agda} and `q`{.Agda} does not, and transporting along the equation gives a contradiction. If `q`{.Agda} is below `p`{.Agda}, the roles are exchanged, and `q`{.Agda} witnesses that `x`{.Agda} precedes `z`{.Agda}. The point `q`{.Agda} is not in `x`{.Agda}, for otherwise `agp`{.Agda} read at `q`{.Agda} would put it in `y`{.Agda}, against the second witness.
<!--zh-->
若 `p`{.Agda} 等于 `q`{.Agda}，则情形不可能：`p`{.Agda} 属于 `y`{.Agda} 而 `q`{.Agda} 不属于，沿等式传输得到矛盾。若 `q`{.Agda} 在 `p`{.Agda} 之下，则角色互换，由 `q`{.Agda} 见证 `x`{.Agda} 先于 `z`{.Agda}。点 `q`{.Agda} 不在 `x`{.Agda} 中，否则在 `q`{.Agda} 处读取的 `agp`{.Agda} 会把它放进 `y`{.Agda}，这与第二个见证相违。
<!--ja-->
`p`{.Agda} が `q`{.Agda} に等しければ、この場合は起こり得ない。`p`{.Agda} は `y`{.Agda} に属し `q`{.Agda} は属さないので、等式に沿って輸送すると矛盾する。`q`{.Agda} が `p`{.Agda} より下なら役割が入れ替わり、`q`{.Agda} が `x`{.Agda} が `z`{.Agda} に先行することの証人になる。点 `q`{.Agda} は `x`{.Agda} にない。あれば `q`{.Agda} で読んだ `agp`{.Agda} がそれを `y`{.Agda} に入れ、第二の証人に反するからである。
<!--/-->

```agda
      decide (eq h) = ⊥₀-rec (q∉y (subst (_∈ᵗ y) h p∈y))
      decide (gt h) = ∣ q , (q∈A , (q∈z , (q∉x , ag))) ∣♯
        where
        q∉x : q ∈ᵗ x → ⊥₀
        q∉x qx = q∉y (agp q q∈A h .fst qx)
```

<!--en-->
The agreement of `x`{.Agda} and `z`{.Agda} below `q`{.Agda} is composed in the mirrored order. A member `w`{.Agda} below `q`{.Agda} is below `p`{.Agda} by base transitivity, so membership in `x`{.Agda} is pushed to `y`{.Agda} by `agp`{.Agda} and then to `z`{.Agda} by `agq`{.Agda}, and the reverse direction descends from `z`{.Agda} through `y`{.Agda} to `x`{.Agda}. All three outcomes are handled, which proves transitivity.
<!--zh-->
`x`{.Agda} 与 `z`{.Agda} 在 `q`{.Agda} 之下的一致性按镜像的次序复合。`q`{.Agda} 之下的成员 `w`{.Agda} 由基序的传递性也在 `p`{.Agda} 之下，所以属于 `x`{.Agda} 经 `agp`{.Agda} 推到 `y`{.Agda}，再经 `agq`{.Agda} 推到 `z`{.Agda}，相反的方向则从 `z`{.Agda} 经 `y`{.Agda} 下降到 `x`{.Agda}。三种结果都处理完毕，传递性得证。
<!--ja-->
`x`{.Agda} と `z`{.Agda} が `q`{.Agda} の下で一致することは、鏡像の順序で合成する。`q`{.Agda} より下の要素 `w`{.Agda} は基底の推移性により `p`{.Agda} より下でもあるので、`x`{.Agda} への所属は `agp`{.Agda} で `y`{.Agda} へ、続いて `agq`{.Agda} で `z`{.Agda} へ押し上げられ、逆向きは `z`{.Agda} から `y`{.Agda} を経て `x`{.Agda} へ下りる。三つの結果がすべて扱われ、推移性が示された。
<!--/-->

```agda
        ag : Agrees R A x z q
        ag w w∈A hw =
            (λ wx → agq w w∈A hw .fst (agp w w∈A (baseTrans w q p hw h) .fst wx))
          , (λ wz → agp w w∈A (baseTrans w q p hw h) .snd (agq w w∈A hw .snd wz))
```

<!--en-->
**Lemma** (`precedes-tri`{.Agda}) Two sets `x`{.Agda} and `y`{.Agda} whose members all lie in `A`{.Agda} are comparable, in the sheaf existential. The proof asks whether some member of `A`{.Agda} is apart, which means that it belongs to exactly one of the two sets. The question has a small copy, `someSmall`{.Agda}, so it is decided by cases with `byCasesˢ`{.Agda}, and the goal `Tri♯ (precedes R A) x y`{.Agda} is null.
<!--zh-->
**引理** (`precedes-tri`{.Agda}) 成员全都在 `A`{.Agda} 中的两个集合 `x`{.Agda} 与 `y`{.Agda}，在层化存在量化之中是可比较的。证明询问 `A`{.Agda} 中是否有某个成员是分离的，即恰好属于两个集合之一。这个问题有小副本 `someSmall`{.Agda}，所以用 `byCasesˢ`{.Agda} 分情形判定，目标 `Tri♯ (precedes R A) x y`{.Agda} 是零化的。
<!--ja-->
**補題** (`precedes-tri`{.Agda}) 要素がすべて `A`{.Agda} にある二つの集合 `x`{.Agda} と `y`{.Agda} は、層化存在量化の中で比較可能である。証明は、`A`{.Agda} の要素のうち二つの集合のちょうど一方にだけ属するもの、すなわち分離するものがあるかを問う。この問いは小さな複製 `someSmall`{.Agda} をもつので `byCasesˢ`{.Agda} による場合分けで決まり、ゴール `Tri♯ (precedes R A) x y`{.Agda} は零化命題である。
<!--/-->

```agda
  precedes-tri : (x y : S) → ((w : S) → w ∈ᵗ x → w ∈ᵗ A) → ((w : S) → w ∈ᵗ y → w ∈ᵗ A)
               → ⟨ Tri♯ (precedes R A) x y ⟩
  precedes-tri x y x⊆ y⊆ = byCasesˢ Some someSmall (Tri♯ (precedes R A) x y) (null∥∥♯ _) present absent
    where
```

<!--en-->
**Definition** (`Apart`{.Agda}) A point `w`{.Agda} is apart when it belongs to exactly one of `x`{.Agda} and `y`{.Agda}. This is stated as a sheaf existential of the two alternatives, a proposition at level `ℓ-suc ℓ`{.Agda}.
<!--zh-->
**定义** (`Apart`{.Agda}) 点 `w`{.Agda} 恰好属于 `x`{.Agda} 与 `y`{.Agda} 之一时，称它是分离的。这表述为两种可能的层化存在量化，是等级 `ℓ-suc ℓ`{.Agda} 上的命题。
<!--ja-->
**定義** (`Apart`{.Agda}) 点 `w`{.Agda} が `x`{.Agda} と `y`{.Agda} のちょうど一方に属するとき、それは分離するという。これは二つの場合の層化存在量化として述べられ、レベル `ℓ-suc ℓ`{.Agda} の命題である。
<!--/-->

```agda
    Apart : S → hProp (ℓ-suc ℓ)
    Apart w = ∥ ((w ∈ᵗ x) × (w ∈ᵗ y → ⊥₀)) ⊎ ((w ∈ᵗ x → ⊥₀) × (w ∈ᵗ y)) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`apartSmall`{.Agda}) Being apart has a small copy. Membership in `x`{.Agda} and in `y`{.Agda} is decided, in the sheaf existential, by `excluded-middleˢ`{.Agda} with the small copies `∈-small`{.Agda}. The local function `decide`{.Agda} turns the two decisions into a decision of `Apart w`{.Agda}: the point is apart exactly when the two decisions differ. Since `Apart w`{.Agda} is null, `decided-small`{.Agda} produces the copy.
<!--zh-->
**引理** (`apartSmall`{.Agda}) 分离性有小副本。借小副本 `∈-small`{.Agda}，`excluded-middleˢ`{.Agda} 在层化存在量化之中判定属于 `x`{.Agda} 与属于 `y`{.Agda}。局部函数 `decide`{.Agda} 把这两个判定变成 `Apart w`{.Agda} 的判定：两个判定不同时，该点恰是分离的。由于 `Apart w`{.Agda} 是零化的，`decided-small`{.Agda} 给出副本。
<!--ja-->
**補題** (`apartSmall`{.Agda}) 分離することは小さな複製をもつ。`x`{.Agda} への所属と `y`{.Agda} への所属は、小さな複製 `∈-small`{.Agda} を用いた `excluded-middleˢ`{.Agda} によって層化存在量化の中で判定される。局所関数 `decide`{.Agda} は二つの判定を `Apart w`{.Agda} の判定に変える。点が分離するのはちょうど二つの判定が異なるときである。`Apart w`{.Agda} は零化命題なので、`decided-small`{.Agda} が複製を与える。
<!--/-->

```agda
    apartSmall : (w : S) → hasSize ℓ (Apart w)
    apartSmall w = decided-small (Apart w) (null∥∥♯ _)
      (bind♯ (excluded-middleˢ ((w ∈ x) .fst) (∈-small w x)) λ dx →
        map♯ (decide dx) (excluded-middleˢ ((w ∈ y) .fst) (∈-small w y)))
      where
```

<!--en-->
The local function `decide`{.Agda} goes through the four combinations of the two decisions. If `w`{.Agda} belongs to both sets or to neither, both alternatives of `Apart w`{.Agda} are refuted under `absurd♯`{.Agda}. If it belongs to exactly one, the corresponding alternative holds.
<!--zh-->
局部函数 `decide`{.Agda} 逐一处理两个判定的四种组合。若 `w`{.Agda} 同时属于两个集合或都不属于，则在 `absurd♯`{.Agda} 之下 `Apart w`{.Agda} 的两种可能都被反驳。若它恰好属于其中一个，则相应的可能成立。
<!--ja-->
局所関数 `decide`{.Agda} は二つの判定の四つの組み合わせを順に扱う。`w`{.Agda} が両方の集合に属するか、どちらにも属さないなら、`absurd♯`{.Agda} の下で `Apart w`{.Agda} の二つの場合がともに反駁される。ちょうど一方に属するなら、対応する場合が成り立つ。
<!--/-->

```agda
      decide : Dec′ (w ∈ᵗ x) → Dec′ (w ∈ᵗ y) → Dec′ ⟨ Apart w ⟩
      decide (inl wx) (inl wy) = inr (absurd♯ (⊎-rec (λ u → u .snd wy) (λ u → u .fst wx)))
      decide (inl wx) (inr ny) = inl ∣ inl (wx , ny) ∣♯
      decide (inr nx) (inl wy) = inl ∣ inr (nx , wy) ∣♯
      decide (inr nx) (inr ny) = inr (absurd♯ (⊎-rec (λ u → nx (u .fst)) (λ u → ny (u .snd))))
```

<!--en-->
**Definition** (`Some`{.Agda}) The question of the proof says that some member of `A`{.Agda} is apart, again as a sheaf existential.
<!--zh-->
**定义** (`Some`{.Agda}) 证明所问的问题说 `A`{.Agda} 中有某个成员是分离的，同样表述为层化存在量化。
<!--ja-->
**定義** (`Some`{.Agda}) 証明が問う問いは、`A`{.Agda} のある要素が分離することを、これも層化存在量化として述べる。
<!--/-->

```agda
    Some : hProp (ℓ-suc ℓ)
    Some = ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × ⟨ Apart a ⟩) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`someSmall`{.Agda}) The question has a small copy, by `∃∈-small`{.Agda}: it is a sheaf existential bounded by the members of `A`{.Agda}, and the bounded property has the small copies `apartSmall`{.Agda}.
<!--zh-->
**引理** (`someSmall`{.Agda}) 由 `∃∈-small`{.Agda}，这个问题有小副本：它是以 `A`{.Agda} 的成员为界的层化存在量化，而受界的性质有小副本 `apartSmall`{.Agda}。
<!--ja-->
**補題** (`someSmall`{.Agda}) この問いは `∃∈-small`{.Agda} により小さな複製をもつ。これは `A`{.Agda} の要素で有界な層化存在量化であり、有界にされる性質は小さな複製 `apartSmall`{.Agda} をもつからである。
<!--/-->

```agda
    someSmall : hasSize ℓ Some
    someSmall = ∃∈-small A Apart apartSmall
```

<!--en-->
**Lemma** (`agree`{.Agda}) If no disagreement occurs at `w`{.Agda}, then `w`{.Agda} belongs to `x`{.Agda} exactly when it belongs to `y`{.Agda}. The step from a refutation of `Apart w`{.Agda} to a membership statement is double-negation elimination. It is available because a membership is a null proposition with a small copy, hence stable.
<!--zh-->
**引理** (`agree`{.Agda}) 若在 `w`{.Agda} 处没有分歧，则 `w`{.Agda} 属于 `x`{.Agda} 当且仅当属于 `y`{.Agda}。从 `Apart w`{.Agda} 的反驳到一个成员关系陈述，这一步是双重否定消去。它之所以可用，是因为成员关系是有小副本的零化命题，因而是稳定的。
<!--ja-->
**補題** (`agree`{.Agda}) `w`{.Agda} で相違が起こらないなら、`w`{.Agda} が `x`{.Agda} に属することと `y`{.Agda} に属することは同値である。`Apart w`{.Agda} の反駁から所属の主張へ進む歩みは二重否定除去である。所属は小さな複製をもつ零化命題であり、したがって安定なので、これが使える。
<!--/-->

```agda
    agree : (w : S) → (⟨ Apart w ⟩ → ⊥₀) → (w ∈ᵗ x → w ∈ᵗ y) × (w ∈ᵗ y → w ∈ᵗ x)
    agree w na = fwd , bwd
      where
```

<!--en-->
**Proof** For the forward direction, suppose that `w`{.Agda} belongs to `x`{.Agda}. By `null→stableˢ`{.Agda}, with the small copy `∈-small w y`{.Agda}, it suffices to refute that `w`{.Agda} does not belong to `y`{.Agda}; but then `w`{.Agda} would be apart, through the left alternative, against the hypothesis `na`{.Agda}. The backward direction is the mirror image, using the right alternative.
<!--zh-->
**证明** 对正向，设 `w`{.Agda} 属于 `x`{.Agda}。借小副本 `∈-small w y`{.Agda}，由 `null→stableˢ`{.Agda}，只需反驳「`w`{.Agda} 不属于 `y`{.Agda}」；但那样 `w`{.Agda} 就经左边的可能性成为分离的，与假设 `na`{.Agda} 相违。反向是镜像，用右边的可能性。
<!--ja-->
**証明** 順方向では、`w`{.Agda} が `x`{.Agda} に属するとする。小さな複製 `∈-small w y`{.Agda} を用いた `null→stableˢ`{.Agda} により、`w`{.Agda} が `y`{.Agda} に属さないことを反駁すれば足りる。しかしそうなれば `w`{.Agda} は左の場合によって分離することになり、仮定 `na`{.Agda} に反する。逆方向は鏡像であり、右の場合を使う。
<!--/-->

```agda
      fwd : w ∈ᵗ x → w ∈ᵗ y
      fwd wx = null→stableˢ ((w ∈ y) .fst) (∈-small w y) ((w ∈ y) .snd) λ nh → na ∣ inl (wx , nh) ∣♯
      bwd : w ∈ᵗ y → w ∈ᵗ x
      bwd wy = null→stableˢ ((w ∈ x) .fst) (∈-small w x) ((w ∈ x) .snd) λ nh → na ∣ inr (nh , wy) ∣♯
```

<!--en-->
Suppose that `Some`{.Agda} fails. Then no member of `A`{.Agda} is apart, and `nApart`{.Agda} packages this as a pointwise refutation of `Apart`{.Agda}. The sets `x`{.Agda} and `y`{.Agda} then have the same members by `agree`{.Agda}, so extensionality identifies them, and this is the `eq` outcome of the trichotomy. The sheaf existential is introduced by `∣_∣♯`{.Agda}.
<!--zh-->
设 `Some`{.Agda} 不成立。那么 `A`{.Agda} 中没有成员是分离的，`nApart`{.Agda} 把这一点包装成对 `Apart`{.Agda} 的逐点反驳。于是由 `agree`{.Agda}，集合 `x`{.Agda} 与 `y`{.Agda} 有相同的成员，外延性把它们等同起来，这就是三分律的 `eq` 结果。层化存在量化由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
`Some`{.Agda} が成り立たないとする。すると `A`{.Agda} のどの要素も分離せず、`nApart`{.Agda} がこれを `Apart`{.Agda} の点ごとの反駁としてまとめる。このとき `agree`{.Agda} により `x`{.Agda} と `y`{.Agda} は同じ要素をもち、外延性がそれらを同一視する。これが三分律の `eq` の結果である。層化存在量化は `∣_∣♯`{.Agda} で導入する。
<!--/-->

```agda
    absent : (⟨ Some ⟩ → ⊥₀) → ⟨ Tri♯ (precedes R A) x y ⟩
    absent ns = ∣ eq (extensionality x y (λ w → agree w (nApart w) .fst) (λ w → agree w (nApart w) .snd)) ∣♯
      where
```

<!--en-->
The local function `nApart`{.Agda} uses that an apart point is necessarily a member of `A`{.Agda}, in order to apply the refutation of `Some`{.Agda}.
<!--zh-->
局部函数 `nApart`{.Agda} 利用分离的点必然是 `A`{.Agda} 的成员，以便应用对 `Some`{.Agda} 的反驳。
<!--ja-->
局所関数 `nApart`{.Agda} は、分離する点が必ず `A`{.Agda} の要素であることを使って、`Some`{.Agda} の反駁を適用する。
<!--/-->

```agda
      nApart : (w : S) → ⟨ Apart w ⟩ → ⊥₀
      nApart w ha = ns ∣ w , (inA , ha) ∣♯
        where
```

<!--en-->
An apart point lies in `A`{.Agda}, provided both sets stay inside `A`{.Agda}. The sheaf existential `ha`{.Agda} is eliminated into the null proposition `w ∈ A`{.Agda}: in the left alternative `w`{.Agda} belongs to `x`{.Agda}, and in the right one to `y`{.Agda}, and the inclusions `x⊆`{.Agda} and `y⊆`{.Agda} move it into `A`{.Agda}.
<!--zh-->
若两个集合都留在 `A`{.Agda} 之内，则分离的点属于 `A`{.Agda}。层化存在量化 `ha`{.Agda} 被消去到零化命题 `w ∈ A`{.Agda} 之中：左边的可能性中 `w`{.Agda} 属于 `x`{.Agda}，右边的可能性中属于 `y`{.Agda}，包含关系 `x⊆`{.Agda} 与 `y⊆`{.Agda} 把它移进 `A`{.Agda}。
<!--ja-->
両方の集合が `A`{.Agda} の中にとどまるなら、分離する点は `A`{.Agda} にある。層化存在量化 `ha`{.Agda} は零化命題 `w ∈ A`{.Agda} へ除去される。左の場合は `w`{.Agda} が `x`{.Agda} に属し、右の場合は `y`{.Agda} に属して、包含 `x⊆`{.Agda} と `y⊆`{.Agda} がそれを `A`{.Agda} に入れる。
<!--/-->

```agda
        inA : w ∈ᵗ A
        inA = rec♯ ((w ∈ A) .fst) ((w ∈ A) .snd) (⊎-rec (λ u → x⊆ w (u .fst)) (λ u → y⊆ w (u .snd))) ha
```

<!--en-->
Now suppose that `Some`{.Agda} holds. The least-element principle `baseLeast`{.Agda}, applied to `Apart`{.Agda} and its small copies `apartSmall`{.Agda}, returns a point `m`{.Agda} of `A`{.Agda} that is apart, with nothing apart below it. Whether `m`{.Agda} belongs to `x`{.Agda} is decided by `byCasesˢ`{.Agda} once more, with the small copy of membership. If it does, the point `m`{.Agda} witnesses that `y`{.Agda} precedes `x`{.Agda}, the `gt` outcome, and if it does not, it witnesses that `x`{.Agda} precedes `y`{.Agda}, the `lt` outcome.
<!--zh-->
现在设 `Some`{.Agda} 成立。把最小元原理 `baseLeast`{.Agda} 用于 `Apart`{.Agda} 及其小副本 `apartSmall`{.Agda}，返回 `A`{.Agda} 中一个分离的点 `m`{.Agda}，它之下没有分离的点。`m`{.Agda} 是否属于 `x`{.Agda}，借成员关系的小副本再次由 `byCasesˢ`{.Agda} 判定。若属于，则点 `m`{.Agda} 见证 `y`{.Agda} 先于 `x`{.Agda}，即 `gt` 结果；若不属于，则它见证 `x`{.Agda} 先于 `y`{.Agda}，即 `lt` 结果。
<!--ja-->
次に `Some`{.Agda} が成り立つとする。最小要素の原理 `baseLeast`{.Agda} を `Apart`{.Agda} とその小さな複製 `apartSmall`{.Agda} に適用すると、分離する `A`{.Agda} の点 `m`{.Agda} で、その下に分離する点がないものが得られる。`m`{.Agda} が `x`{.Agda} に属するかは、所属の小さな複製を用いて、もう一度 `byCasesˢ`{.Agda} で決める。属するなら点 `m`{.Agda} は `y`{.Agda} が `x`{.Agda} に先行することの証人であり、これが `gt` の結果である。属さないなら `x`{.Agda} が `y`{.Agda} に先行することの証人であり、`lt` の結果である。
<!--/-->

```agda
    present : ⟨ Some ⟩ → ⟨ Tri♯ (precedes R A) x y ⟩
```

<!--en-->
The two outcomes are built in the same way, and the clause below shows the case analysis.
<!--zh-->
两种结果的构造方式相同，下面的子句给出这个分情形。
<!--ja-->
二つの結果は同じ方法で作られ、次の節がその場合分けを示す。
<!--/-->

```agda
    present hs = bind♯ (baseLeast Apart apartSmall hs) λ found →
      byCasesˢ ((found .fst ∈ x) .fst) (∈-small (found .fst) x) (Tri♯ (precedes R A) x y) (null∥∥♯ _)
        (λ mx → ∣ gt ∣ found .fst , (found .snd .fst , (mx , (m∉y found mx , agYX found))) ∣♯ ∣♯)
        (λ nmx → ∣ lt ∣ found .fst , (found .snd .fst , (my found nmx , (nmx , agXY found))) ∣♯ ∣♯)
      where
```

<!--en-->
**Construction** (`Found`{.Agda} `belowM`{.Agda})

- `Found`{.Agda} is the type of the data that `baseLeast`{.Agda} returns for `Apart`{.Agda}: a point `m`{.Agda} of `A`{.Agda} that is apart, with nothing apart below it.
- `belowM`{.Agda} reads the minimality in a convenient order: no point `w`{.Agda} of `A`{.Agda} below `m`{.Agda} is apart.
<!--zh-->
**构造** (`Found`{.Agda} `belowM`{.Agda})

- `Found`{.Agda} 是 `baseLeast`{.Agda} 对 `Apart`{.Agda} 返回的数据的类型：`A`{.Agda} 中一个分离的点 `m`{.Agda}，它之下没有分离的点。
- `belowM`{.Agda} 以方便的次序读出最小性：`A`{.Agda} 中 `m`{.Agda} 之下没有分离的点 `w`{.Agda}。
<!--ja-->
**構成** (`Found`{.Agda} `belowM`{.Agda})

- `Found`{.Agda} は `baseLeast`{.Agda} が `Apart`{.Agda} に対して返すデータの型であり、分離する `A`{.Agda} の点 `m`{.Agda} で、その下に分離する点がないものである。
- `belowM`{.Agda} は最小性を使いやすい順序で読む。`m`{.Agda} より下にある `A`{.Agda} の点 `w`{.Agda} は分離しない。
<!--/-->

```agda
      Found : Type (ℓ-suc ℓ)
      Found = Σ[ m ∶ S ] ((m ∈ᵗ A) × ⟨ Apart m ⟩ × ((b : S) → b ∈ᵗ A → ⟨ Apart b ⟩ → ⟨ R b m ⟩ → ⊥₀))
      belowM : (f : Found) (w : S) → w ∈ᵗ A → ⟨ R w (f .fst) ⟩ → ⟨ Apart w ⟩ → ⊥₀
      belowM f w w∈A hw ha = f .snd .snd .snd w w∈A ha hw
```

<!--en-->
**Fact** (`m∉y`{.Agda}) If `m`{.Agda} belongs to `x`{.Agda}, it does not belong to `y`{.Agda}. The apartness of `m`{.Agda} is a sheaf existential, and it is eliminated into the empty type, which is null. In the left alternative the refutation of `m ∈ y`{.Agda} is carried by the witness itself, and in the right alternative the refutation of `m ∈ x`{.Agda} clashes with the assumption.
<!--zh-->
**事实** (`m∉y`{.Agda}) 若 `m`{.Agda} 属于 `x`{.Agda}，则它不属于 `y`{.Agda}。`m`{.Agda} 的分离性是一个层化存在量化，它被消去到空类型中，空类型是零化的。在左边的可能性中，对 `m ∈ y`{.Agda} 的反驳由见证本身携带，在右边的可能性中，对 `m ∈ x`{.Agda} 的反驳与假设相冲突。
<!--ja-->
**事実** (`m∉y`{.Agda}) `m`{.Agda} が `x`{.Agda} に属するなら、`y`{.Agda} には属さない。`m`{.Agda} が分離することは層化存在量化であり、零化命題である空型へ除去される。左の場合は `m ∈ y`{.Agda} の反駁が証人自身に含まれ、右の場合は `m ∈ x`{.Agda} の反駁が仮定と衝突する。
<!--/-->

```agda
      m∉y : (f : Found) → f .fst ∈ᵗ x → f .fst ∈ᵗ y → ⊥₀
      m∉y f mx my = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ)
        (⊎-rec (λ u → lift (u .snd my)) (λ u → lift (u .fst mx))) (f .snd .snd .fst) .lower
```

<!--en-->
**Fact** (`my`{.Agda}) If `m`{.Agda} does not belong to `x`{.Agda}, it belongs to `y`{.Agda}. Eliminating the apartness into the null proposition `m ∈ y`{.Agda}, the left alternative would put `m`{.Agda} in `x`{.Agda}, against `nmx`{.Agda}, and the right alternative gives the membership directly.
<!--zh-->
**事实** (`my`{.Agda}) 若 `m`{.Agda} 不属于 `x`{.Agda}，则它属于 `y`{.Agda}。把分离性消去到零化命题 `m ∈ y`{.Agda} 之中，左边的可能性会使 `m`{.Agda} 属于 `x`{.Agda}，与 `nmx`{.Agda} 相违，右边的可能性则直接给出成员关系。
<!--ja-->
**事実** (`my`{.Agda}) `m`{.Agda} が `x`{.Agda} に属さないなら、`y`{.Agda} に属する。分離を零化命題 `m ∈ y`{.Agda} へ除去すると、左の場合は `m`{.Agda} を `x`{.Agda} に入れることになって `nmx`{.Agda} に反し、右の場合は所属が直接得られる。
<!--/-->

```agda
      my : (f : Found) → (f .fst ∈ᵗ x → ⊥₀) → f .fst ∈ᵗ y
      my f nmx = rec♯ ((f .fst ∈ y) .fst) ((f .fst ∈ y) .snd)
        (⊎-rec (λ u → ⊥₀-rec (nmx (u .fst))) (λ u → u .snd)) (f .snd .snd .fst)
```

<!--en-->
**Construction** (`agYX`{.Agda} `agXY`{.Agda})

- `agYX`{.Agda} is the agreement of `y`{.Agda} and `x`{.Agda} below `m`{.Agda}, with the roles of the two sets exchanged. It swaps the two implications that `agree`{.Agda} provides, which is what the `gt` outcome needs.
- `agXY`{.Agda} is the agreement of `x`{.Agda} and `y`{.Agda} below `m`{.Agda}. For a member `w`{.Agda} of `A`{.Agda} below `m`{.Agda}, the minimality `belowM`{.Agda} refutes `Apart w`{.Agda}, so `agree`{.Agda} applies directly.
<!--zh-->
**构造** (`agYX`{.Agda} `agXY`{.Agda})

- `agYX`{.Agda} 是 `y`{.Agda} 与 `x`{.Agda} 在 `m`{.Agda} 之下的一致性，两个集合的角色互换。它交换 `agree`{.Agda} 所给的两个蕴涵，这正是 `gt` 结果所需要的。
- `agXY`{.Agda} 是 `x`{.Agda} 与 `y`{.Agda} 在 `m`{.Agda} 之下的一致性。对 `A`{.Agda} 中 `m`{.Agda} 之下的成员 `w`{.Agda}，最小性 `belowM`{.Agda} 反驳了 `Apart w`{.Agda}，所以 `agree`{.Agda} 直接适用。
<!--ja-->
**構成** (`agYX`{.Agda} `agXY`{.Agda})

- `agYX`{.Agda} は `y`{.Agda} と `x`{.Agda} が `m`{.Agda} の下で一致することで、二つの集合の役割を入れ替えたものである。`agree`{.Agda} の与える二つの含意を入れ替えるもので、`gt` の結果に必要なのはこれである。
- `agXY`{.Agda} は `x`{.Agda} と `y`{.Agda} が `m`{.Agda} の下で一致することである。`m`{.Agda} より下の `A`{.Agda} の要素 `w`{.Agda} について、最小性 `belowM`{.Agda} が `Apart w`{.Agda} を反駁するので、`agree`{.Agda} がそのまま使える。
<!--/-->

```agda
      agYX : (f : Found) → Agrees R A y x (f .fst)
      agYX f w w∈A hw = agree w (belowM f w w∈A hw) .snd , agree w (belowM f w w∈A hw) .fst
      agXY : (f : Found) → Agrees R A x y (f .fst)
      agXY f w w∈A hw = agree w (belowM f w w∈A hw)
```

</div>
</details>

<!--en-->
## The [finite stages]{.term-intro #finite-stage}

The finite stages are the stages `Lset (# n)`{.Agda} indexed by numerals. We define the order `before n`{.Agda} on sets by recursion on `n`{.Agda}, and prove by the same recursion that it orders the stage `n`{.Agda}. The stage zero is empty, and nothing precedes anything there. The order of the stage `suc n`{.Agda} is the earliest disagreement over the stage `n`{.Agda}, with the order `before n`{.Agda} of the stage below as the base order. The recursion carries a tally, trichotomy and transitivity, and nothing else. Irreflexivity holds at every stage without induction, and well-foundedness is derived afresh at each stage from the finite search.

**Definition** (`Tri-map`{.Agda}) The helper `Tri-map`{.Agda} applies one function in each alternative of a three-way comparison. It will convert the trichotomy proved about two sets into the trichotomy about two points of a stage, which carry in addition a membership proof.
<!--zh-->
## [有限层]{.term-intro #finite-stage}

有限层是以数码为索引的[层]{.term-ref #stage} `Lset (# n)`{.Agda}。我们对 `n`{.Agda} 递归地在集合上定义序 `before n`{.Agda}，并用同一个递归证明它给[层]{.term-ref #stage} `n`{.Agda} 定序。零[层]{.term-ref #stage}是空的，其中没有什么先于什么。[层]{.term-ref #stage} `suc n`{.Agda} 的序是在[层]{.term-ref #stage} `n`{.Agda} 之上的最早分歧，以下一[层]{.term-ref #stage}的序 `before n`{.Agda} 作为基序。递归携带一份清单、三分律和传递性，不携带别的。非自反性在每一[层]{.term-ref #stage}都成立，无需归纳，良基性则在每一[层]{.term-ref #stage}由有限搜索重新导出。

**定义** (`Tri-map`{.Agda}) 辅助函数 `Tri-map`{.Agda} 在三向比较的每个可能性中各用一个函数。它将把关于两个集合证得的三分律转换成关于一个[层]{.term-ref #stage}的两个点的三分律，这两个点另外还带有成员关系证明。
<!--ja-->
## [有限段階]{.term-intro #finite-stage}

有限段階とは、数項で添字づけられた段階 `Lset (# n)`{.Agda} のことである。集合上の順序 `before n`{.Agda} を `n`{.Agda} についての再帰で定義し、同じ再帰でそれが段階 `n`{.Agda} を順序づけることを証明する。段階零は空で、そこでは何も何かに先行しない。段階 `suc n`{.Agda} の順序は、段階 `n`{.Agda} の上の最初の相違であり、基底の順序には一つ下の段階の順序 `before n`{.Agda} を用いる。再帰が運ぶのは tally と三分律と推移性だけである。非反射性は帰納法なしにどの段階でも成り立ち、整礎性は各段階で有限探索から改めて導く。

**定義** (`Tri-map`{.Agda}) 補助関数 `Tri-map`{.Agda} は三方向の比較の各場合に一つずつ関数を適用する。二つの集合について証明した三分律を、段階の二つの点についての三分律に変換するために使う。点は所属の証明を余分に備えている。
<!--/-->

```agda
Tri-map : {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ : Level}
          {A₁ : Type ℓ₁} {B₁ : Type ℓ₂} {C₁ : Type ℓ₃}
          {A₂ : Type ℓ₄} {B₂ : Type ℓ₅} {C₂ : Type ℓ₆}
        → (A₁ → A₂) → (B₁ → B₂) → (C₁ → C₂) → Tri A₁ B₁ C₁ → Tri A₂ B₂ C₂
```

<!--en-->
Each clause applies the function for its alternative to the data it carries.
<!--zh-->
每个子句把对应于其可能性的函数作用于它所携带的数据。
<!--ja-->
各節は、その場合に対応する関数を、それが運ぶデータに適用する。
<!--/-->

```agda
Tri-map f g h (lt a) = lt (f a)
Tri-map f g h (eq b) = eq (g b)
Tri-map f g h (gt c) = gt (h c)
```

<!--en-->
**Definition** (`finiteStage`{.Agda}) The finite stage with index `n`{.Agda} is the stage of the numeral `# n`{.Agda}.
<!--zh-->
**定义** (`finiteStage`{.Agda}) 指标为 `n`{.Agda} 的有限层，就是数码 `# n`{.Agda} 的[层]{.term-ref #stage}。
<!--ja-->
**定義** (`finiteStage`{.Agda}) 添字 `n`{.Agda} の有限段階とは、数項 `# n`{.Agda} の段階のことである。
<!--/-->

```agda
finiteStage : ℕ → S
finiteStage n = Lset (# n)
```

<!--en-->
**Definition** (`before`{.Agda}) The relation `before n`{.Agda} is defined by recursion on `n`{.Agda}. At zero it is falsity, so no pair of sets is related. At a successor it is `precedes`{.Agda} over the previous stage: the base set along which membership is compared is the stage `n`{.Agda} itself, and the base order along which the earliest disagreement is sought is `before n`{.Agda}, the relation constructed one step below.
<!--zh-->
**定义** (`before`{.Agda}) 关系 `before n`{.Agda} 对 `n`{.Agda} 递归定义。在零处它是假，所以没有任何一对集合相关。在后继处它是前一[层]{.term-ref #stage}之上的 `precedes`{.Agda}：比较成员关系所沿的基集是[层]{.term-ref #stage} `n`{.Agda} 本身，寻找最早分歧所沿的基序是 `before n`{.Agda}，即低一步所构造的关系。
<!--ja-->
**定義** (`before`{.Agda}) 関係 `before n`{.Agda} は `n`{.Agda} についての再帰で定義される。零では偽であり、どの集合の組も関係しない。後者では前の段階の上の `precedes`{.Agda} である。所属を比べる基底の集合は段階 `n`{.Agda} 自身であり、最初の相違を探す基底の順序は一つ下で構成した関係 `before n`{.Agda} である。
<!--/-->

```agda
before : ℕ → S → S → hProp (ℓ-suc ℓ)
before 0       x y = ⊥
before (suc n) = precedes (before n) (finiteStage n)
```

<!--en-->
**Fact** (`nullBefore`{.Agda}) The relation `before n`{.Agda} is a null proposition at every stage. At zero it is falsity, which is null by `null⊥`{.Agda}, and at a successor it is `precedes`{.Agda}, null by `nullPrecedes`{.Agda}.
<!--zh-->
**事实** (`nullBefore`{.Agda}) 关系 `before n`{.Agda} 在每一[层]{.term-ref #stage}都是零化命题。在零处它是假，由 `null⊥`{.Agda} 知为零化的；在后继处它是 `precedes`{.Agda}，由 `nullPrecedes`{.Agda} 知为零化的。
<!--ja-->
**事実** (`nullBefore`{.Agda}) 関係 `before n`{.Agda} はどの段階でも零化命題である。零では偽であり `null⊥`{.Agda} によって零化命題、後者では `precedes`{.Agda} であり `nullPrecedes`{.Agda} によって零化命題である。
<!--/-->

```agda
nullBefore : (n : ℕ) (x y : S) → isNull ℓ (before n x y)
nullBefore 0       x y = null⊥ ℓ
nullBefore (suc n) x y = nullPrecedes (before n) (finiteStage n) x y
```

<!--en-->
**Lemma** (`before-irrefl`{.Agda}) The relation `before n`{.Agda} is irreflexive at every stage, and the proof needs no induction. At zero the hypothesis is a proof of falsity, which `⊥*-rec`{.Agda} eliminates. At a successor it is exactly `precedes-irrefl`{.Agda}, which was proved without hypotheses on the base order.
<!--zh-->
**引理** (`before-irrefl`{.Agda}) 关系 `before n`{.Agda} 在每一[层]{.term-ref #stage}都是非自反的，证明不需要归纳。在零处，假设是假的一个证明，由 `⊥*-rec`{.Agda} 消去。在后继处，它恰是 `precedes-irrefl`{.Agda}，后者的证明没有对基序作任何假设。
<!--ja-->
**補題** (`before-irrefl`{.Agda}) 関係 `before n`{.Agda} はどの段階でも非反射的であり、証明に帰納法は要らない。零では仮定が偽の証明であり、`⊥*-rec`{.Agda} が除去する。後者ではちょうど `precedes-irrefl`{.Agda} であり、これは基底の順序への仮定なしに証明されている。
<!--/-->

```agda
before-irrefl : (n : ℕ) (x : S) → ⟨ before n x x ⟩ → ⊥₀
before-irrefl 0       x h = ⊥*-rec h
before-irrefl (suc n) x h = precedes-irrefl (before n) (finiteStage n) x h
```

<!--en-->
**Lemma** (`zero-empty`{.Agda}) The stage zero has no members. By `Lset-out`{.Agda}, a membership in `Lset (# zero)`{.Agda} gives, in the sheaf existential, a member of the numeral zero, which is impossible by `∅-empty`{.Agda}. The goal is the empty type, which is null, so the sheaf existential can be eliminated.
<!--zh-->
**引理** (`zero-empty`{.Agda}) 零[层]{.term-ref #stage}没有成员。由 `Lset-out`{.Agda}，`Lset (# zero)`{.Agda} 中的一个成员关系在层化存在量化之中给出数码零的一个成员，这由 `∅-empty`{.Agda} 知不可能。目标是空类型，它是零化的，所以可以消去层化存在量化。
<!--ja-->
**補題** (`zero-empty`{.Agda}) 段階零には要素がない。`Lset-out`{.Agda} により、`Lset (# zero)`{.Agda} への所属は層化存在量化の中で数項零の要素を与えるが、これは `∅-empty`{.Agda} によって不可能である。ゴールは空型で零化命題なので、層化存在量化を除去できる。
<!--/-->

```agda
zero-empty : (x : S) → x ∈ᵗ finiteStage zero → ⊥₀
zero-empty x h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (∅-empty (t .fst) (t .snd .fst)))
  (Lset-out (# zero) x h) .lower
```

<!--en-->
**Construction** (`Point`{.Agda} `Below`{.Agda})

- `Point`{.Agda} is the type of the points of a stage: a set together with a proof that it belongs to `finiteStage n`{.Agda}. The search machinery works over types, so it needs the points as a type.
- `Below`{.Agda} is the relation `before n`{.Agda} read at the underlying sets of two points.

Membership is a proposition, so two points with the same underlying set are equal. This one fact is what moves between statements about sets and statements about points.
<!--zh-->
**构造** (`Point`{.Agda} `Below`{.Agda})

- `Point`{.Agda} 是一个[层]{.term-ref #stage}的点所成的类型：一个集合连同它属于 `finiteStage n`{.Agda} 的证明。搜索机制在类型上工作，所以需要把点作成一个类型。
- `Below`{.Agda} 是在两个点的[底层]{.gloss}集合处读取的关系 `before n`{.Agda}。

成员关系是命题，所以[底层]{.gloss}集合相同的两个点相等。正是这一事实使我们能在关于集合的陈述与关于点的陈述之间往返。
<!--ja-->
**構成** (`Point`{.Agda} `Below`{.Agda})

- `Point`{.Agda} は段階の点の型であり、集合と、それが `finiteStage n`{.Agda} に属する証明の組である。探索の仕組みは型の上で働くので、点を型として用意する必要がある。
- `Below`{.Agda} は二つの点の基礎となる集合で読んだ関係 `before n`{.Agda} である。

所属は命題なので、基礎となる集合が同じ二つの点は等しい。集合についての主張と点についての主張を行き来できるのは、この一事による。
<!--/-->

```agda
Point : ℕ → Type (ℓ-suc ℓ)
Point n = Σ[ x ∶ S ] (x ∈ᵗ finiteStage n)

Below : (n : ℕ) → Point n → Point n → Type (ℓ-suc ℓ)
Below n a b = ⟨ before n (a .fst) (b .fst) ⟩
```

<!--en-->
**Definition** (`StageOrder`{.Agda}) The record `StageOrder n`{.Agda} holds exactly the facts that the recursion carries from the stage `n`{.Agda} to the next. The field `tally`{.Agda} is a tally of the stage. The field `tri`{.Agda} is trichotomy of `before n`{.Agda} for members of the stage. The field `trans`{.Agda} is transitivity of `before n`{.Agda}, for arbitrary sets. Irreflexivity is not carried, because it holds uniformly, and well-foundedness is recovered from the tally whenever the order is used.
<!--zh-->
**定义** (`StageOrder`{.Agda}) 记录 `StageOrder n`{.Agda} 恰好包含递归把[层]{.term-ref #stage} `n`{.Agda} 传到下一[层]{.term-ref #stage}所携带的那些事实。字段 `tally`{.Agda} 是该[层]{.term-ref #stage}的清单。字段 `tri`{.Agda} 是 `before n`{.Agda} 对该[层]{.term-ref #stage}成员的三分律。字段 `trans`{.Agda} 是 `before n`{.Agda} 对任意集合的传递性。非自反性不必携带，因为它一律成立；良基性则在使用这个序时由清单恢复。
<!--ja-->
**定義** (`StageOrder`{.Agda}) レコード `StageOrder n`{.Agda} は、再帰が段階 `n`{.Agda} から次の段階へ運ぶ事実だけを保持する。フィールド `tally`{.Agda} は段階の tally であり、`tri`{.Agda} は段階の要素についての `before n`{.Agda} の三分律、`trans`{.Agda} は任意の集合についての `before n`{.Agda} の推移性である。非反射性は一様に成り立つので運ばない。整礎性は、この順序を使うときに tally から回復する。
<!--/-->

```agda
record StageOrder (n : ℕ) : Type (ℓ-suc ℓ) where
  field
    tally : Tally (finiteStage n)
    tri   : (x y : S) → x ∈ᵗ finiteStage n → y ∈ᵗ finiteStage n → ⟨ Tri♯ (before n) x y ⟩
    trans : (x y z : S) → ⟨ before n x y ⟩ → ⟨ before n y z ⟩ → ⟨ before n x z ⟩
```

<!--en-->
The submodule `Ordered`{.Agda} consumes this data at one stage and derives its consequences: trichotomy and covering for points, then the least-element principle and well-foundedness from the finite search.
<!--zh-->
子模块 `Ordered`{.Agda} 在一个[层]{.term-ref #stage}上使用这份数据，并导出其推论：点的三分律与覆盖性，然后由有限搜索得到最小元原理和良基性。
<!--ja-->
部分モジュール `Ordered`{.Agda} は一つの段階でこのデータを用い、その帰結を導く。点についての三分律と被覆、続いて有限探索からの最小要素の原理と整礎性である。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ordered (n : ℕ) (r : StageOrder n) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening the data `r`{.Agda} makes its fields available and re-exports them, and opening the tally `tally`{.Agda} gives `size`{.Agda}, `item`{.Agda}, `inside`{.Agda} and `onto`{.Agda}.
<!--zh-->
打开数据 `r`{.Agda} 使它的字段可用并重新导出，打开清单 `tally`{.Agda} 则给出 `size`{.Agda}、`item`{.Agda}、`inside`{.Agda} 与 `onto`{.Agda}。
<!--ja-->
データ `r`{.Agda} を開くとそのフィールドが使えるようになり、再エクスポートされる。tally `tally`{.Agda} を開くと `size`{.Agda}、`item`{.Agda}、`inside`{.Agda}、`onto`{.Agda} が得られる。
<!--/-->

```agda
  open StageOrder r public
  open Tally tally
```

<!--en-->
**Lemma** (`triPoint`{.Agda}) The trichotomy of `before n`{.Agda} about sets gives trichotomy of `Below n`{.Agda} about points. The function `Tri-map`{.Agda} leaves the two relations alone, and in the middle alternative `Σ≡Prop`{.Agda} turns the equality of the underlying sets into an equality of points, because the second component is a membership proof. All of this takes place under `map♯`{.Agda}.
<!--zh-->
**引理** (`triPoint`{.Agda}) 关于集合的 `before n`{.Agda} 的三分律，给出关于点的 `Below n`{.Agda} 的三分律。函数 `Tri-map`{.Agda} 保持两个关系不变，在中间的可能性里，`Σ≡Prop`{.Agda} 把[底层]{.gloss}集合的相等变成点的相等，因为第二分量是成员关系证明。这一切都在 `map♯`{.Agda} 之下进行。
<!--ja-->
**補題** (`triPoint`{.Agda}) 集合についての `before n`{.Agda} の三分律から、点についての `Below n`{.Agda} の三分律が得られる。関数 `Tri-map`{.Agda} は二つの関係には手を付けず、中央の場合では `Σ≡Prop`{.Agda} が基礎となる集合の等しさを点の等しさに変える。第二成分は所属の証明だからである。これらはすべて `map♯`{.Agda} の下で行う。
<!--/-->

```agda
  triPoint : (a b : Point n) → ∥ Tri (Below n a b) (a ≡ b) (Below n b a) ∥♯[ ℓ ]
  triPoint a b = map♯ (Tri-map (λ h → h) (Σ≡Prop (λ z → (z ∈ finiteStage n) .fst .snd)) (λ h → h))
    (tri (a .fst) (b .fst) (a .snd) (b .snd))
```

<!--en-->
**Construction** (`points`{.Agda} `covers`{.Agda})

- `points`{.Agda} lifts the tally from sets to points by pairing each item with its membership certificate.
- `covers`{.Agda} lifts the covering field: given a point, `onto`{.Agda} gives, in the sheaf existential, a position whose item is the same set, and `Σ≡Prop`{.Agda} upgrades the equality of sets to an equality of points.
<!--zh-->
**构造** (`points`{.Agda} `covers`{.Agda})

- `points`{.Agda} 把每个条目与它的成员关系证书配对，从而把清单从集合提升到点。
- `covers`{.Agda} 提升覆盖字段：给定一个点，`onto`{.Agda} 在层化存在量化之中给出一个位置，其条目是同一个集合，`Σ≡Prop`{.Agda} 把集合的相等提升为点的相等。
<!--ja-->
**構成** (`points`{.Agda} `covers`{.Agda})

- `points`{.Agda} は各項目を所属の証明書と対にして、tally を集合から点へ持ち上げる。
- `covers`{.Agda} は被覆のフィールドを持ち上げる。点が与えられると、`onto`{.Agda} が層化存在量化の中で、項目が同じ集合である位置を与え、`Σ≡Prop`{.Agda} が集合の等しさを点の等しさに格上げする。
<!--/-->

```agda
  points : Fin size → Point n
  points i = item i , inside i

  covers : (a : Point n) → ∥ Σ[ i ∶ Fin size ] (points i ≡ a) ∥♯[ ℓ ]
  covers a = map♯ (λ t → t .fst , Σ≡Prop (λ z → (z ∈ finiteStage n) .fst .snd) (t .snd))
    (onto (a .fst) (a .snd))
```

<!--en-->
For the points of the stage we now have a trichotomous relation, irreflexivity and transitivity, together with a covering list. These are exactly the parameters of the module `Search`{.Agda}, so we open it at the relation `Below n`{.Agda}, and then open `Over`{.Agda} at the list `points`{.Agda} and its covering `covers`{.Agda}. The results `least`{.Agda} and `wellFounded`{.Agda} for the type of points are thereby available and re-exported.
<!--zh-->
对该[层]{.term-ref #stage}的点，我们现在有一个三歧的关系、非自反性与传递性，还有一份覆盖的清单。这恰是模块 `Search`{.Agda} 的参数，所以我们在关系 `Below n`{.Agda} 处打开它，再在清单 `points`{.Agda} 及其覆盖性 `covers`{.Agda} 处打开 `Over`{.Agda}。关于点的类型的 `least`{.Agda} 与 `wellFounded`{.Agda} 因而可用，并被重新导出。
<!--ja-->
段階の点について、三分的な関係、非反射性、推移性、そして被覆する一覧がそろった。これらはちょうどモジュール `Search`{.Agda} の引数なので、関係 `Below n`{.Agda} でそれを開き、次に一覧 `points`{.Agda} とその被覆 `covers`{.Agda} で `Over`{.Agda} を開く。これで点の型についての `least`{.Agda} と `wellFounded`{.Agda} が使え、再エクスポートされる。
<!--/-->

```agda
  open Search (Below n) triPoint (λ a → before-irrefl n (a .fst))
              (λ a b c → trans (a .fst) (b .fst) (c .fst)) public
  open Over size points covers public
```

<!--en-->
**Lemma** (`leastMem`{.Agda}) The least-element principle in the form the next stage needs, stated about sets. If a property `P`{.Agda} of sets with small copies `sP`{.Agda} is inhabited by a member of the stage, in the sheaf existential, then in the sheaf existential there is a member `m`{.Agda} of the stage that satisfies it, with no member of the stage below `m`{.Agda} for `before n`{.Agda} satisfying it.
<!--zh-->
**引理** (`leastMem`{.Agda}) 下一[层]{.term-ref #stage}所需形式的最小元原理，对集合陈述。若集合的带有小副本 `sP`{.Agda} 的性质 `P`{.Agda} 在层化存在量化之中被该[层]{.term-ref #stage}的某个成员居住，则在层化存在量化之中存在该[层]{.term-ref #stage}的一个成员 `m`{.Agda}，它满足 `P`{.Agda}，且该[层]{.term-ref #stage}中按 `before n`{.Agda} 在 `m`{.Agda} 之下的成员都不满足 `P`{.Agda}。
<!--ja-->
**補題** (`leastMem`{.Agda}) 次の段階が必要とする形での最小要素の原理で、集合について述べる。小さな複製 `sP`{.Agda} をもつ集合の性質 `P`{.Agda} が、層化存在量化の中で段階の要素によって居住されているなら、層化存在量化の中に、`P`{.Agda} を満たす段階の要素 `m`{.Agda} で、`before n`{.Agda} に関して `m`{.Agda} より下にある段階の要素が `P`{.Agda} を満たさないものが存在する。
<!--/-->

```agda
  leastMem : (P : S → hProp (ℓ-suc ℓ)) → ((a : S) → hasSize ℓ (P a))
           → ∥ Σ[ a ∶ S ] ((a ∈ᵗ finiteStage n) × ⟨ P a ⟩) ∥♯[ ℓ ]
           → ∥ Σ[ m ∶ S ] ((m ∈ᵗ finiteStage n) × ⟨ P m ⟩
               × ((b : S) → b ∈ᵗ finiteStage n → ⟨ P b ⟩ → ⟨ before n b m ⟩ → ⊥₀)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Apply `least`{.Agda} to the property of points that `P`{.Agda} defines on their underlying sets, with the small copies read at the underlying sets and the witness repackaged from a triple into a point and a proof. The output is a point `m`{.Agda} together with its leastness. The set-level statement is reassembled from the point and the certificate, and the leastness clause applies the certificate to the point `(b , b∈)`{.Agda}.
<!--zh-->
**证明** 把 `least`{.Agda} 用于 `P`{.Agda} 在点的[底层]{.gloss}集合上所定义的点的性质，小副本也在底层集合处读取，并把见证从三元组重新打包为一个点和一个证明。输出是一个点 `m`{.Agda} 连同它的最小性。集合层面的陈述由点和证书重新装配，最小性子句把证书作用于点 `(b , b∈)`{.Agda}。
<!--ja-->
**証明** `P`{.Agda} が点の基礎となる集合の上に定める点の性質に `least`{.Agda} を適用する。小さな複製も基礎となる集合で読む。このとき証人は三つ組から点と証明の組に詰め替える。出力は点 `m`{.Agda} とその最小性である。集合についての主張は点と証明書から組み立て直し、最小性の節では証明書を点 `(b , b∈)`{.Agda} に適用する。
<!--/-->

```agda
  leastMem P sP h = map♯ (λ found → found .fst .fst , (found .fst .snd , (found .snd .fst
                                , (λ b b∈ pb hb → found .snd .snd (b , b∈) pb hb))))
    (least (λ a → P (a .fst)) (λ a → sP (a .fst)) (map♯ (λ t → (t .fst , t .snd .fst) , t .snd .snd) h))
```

</div>
</details>

<!--en-->
**Construction** (`stageOrder`{.Agda}) Every finite stage carries the data of `StageOrder`{.Agda}. The proof is by recursion on `n`{.Agda}, and the case `zero`{.Agda} is assembled from three facts, defined in the `where` block.
<!--zh-->
**构造** (`stageOrder`{.Agda}) 每个有限层都带有 `StageOrder`{.Agda} 的数据。证明对 `n`{.Agda} 递归，情形 `zero`{.Agda} 由三个事实装配而成，它们定义在 `where` 块中。
<!--ja-->
**構成** (`stageOrder`{.Agda}) どの有限段階も `StageOrder`{.Agda} のデータをもつ。証明は `n`{.Agda} についての再帰で、場合 `zero`{.Agda} は三つの事実から組み立てる。それらは `where` ブロックで定義される。
<!--/-->

```agda
stageOrder : (n : ℕ) → StageOrder n
stageOrder 0 = record { tally = empty ; tri = triZero ; trans = transZero }
  where
```

<!--en-->
The tally `empty`{.Agda} of the empty stage has size zero.
<!--zh-->
空[层]{.term-ref #stage}的清单 `empty`{.Agda} 的长度为零。
<!--ja-->
空の段階の tally `empty`{.Agda} は長さ零である。
<!--/-->

```agda
  empty : Tally (finiteStage zero)
```

<!--en-->
The fields `item`{.Agda} and `inside`{.Agda} are given by absurd patterns, because `Fin zero`{.Agda} has no positions. The covering field is vacuous: a member of the stage zero is impossible by `zero-empty`{.Agda}, and from it any conclusion follows.
<!--zh-->
字段 `item`{.Agda} 与 `inside`{.Agda} 由荒谬模式给出，因为 `Fin zero`{.Agda} 没有位置。覆盖字段是空洞成立的：零[层]{.term-ref #stage}的成员由 `zero-empty`{.Agda} 知不可能，由它可以推出任何结论。
<!--ja-->
フィールド `item`{.Agda} と `inside`{.Agda} は不条理パターンで与えられる。`Fin zero`{.Agda} には位置がないからである。被覆のフィールドは空虚に成り立つ。段階零の要素は `zero-empty`{.Agda} によって不可能であり、そこからどんな結論も従う。
<!--/-->

```agda
  empty = record
    { size   = zero
    ; item   = λ ()
    ; inside = λ ()
    ; onto   = λ x x∈ → ⊥₀-rec (zero-empty x x∈) }
```

<!--en-->
The two order laws at stage zero are vacuous as well. Trichotomy receives a membership proof for `x`{.Agda} in the empty stage, which `zero-empty`{.Agda} refutes. Transitivity receives a hypothesis in `before zero`{.Agda}, which is falsity, and `⊥*-rec`{.Agda} eliminates it.
<!--zh-->
零[层]{.term-ref #stage}上的两条序定律同样是空洞的。三分律接收到 `x`{.Agda} 属于空[层]{.term-ref #stage}的成员关系证明，被 `zero-empty`{.Agda} 反驳。传递性接收到 `before zero`{.Agda} 中的一个假设，而它是假，由 `⊥*-rec`{.Agda} 消去。
<!--ja-->
段階零での二つの順序の法則も空虚である。三分律が受け取るのは空の段階への `x`{.Agda} の所属の証明であり、`zero-empty`{.Agda} がそれを反駁する。推移性が受け取るのは `before zero`{.Agda} の仮定で、これは偽であり、`⊥*-rec`{.Agda} が除去する。
<!--/-->

```agda
  triZero : (x y : S) → x ∈ᵗ finiteStage zero → y ∈ᵗ finiteStage zero → ⟨ Tri♯ (before zero) x y ⟩
  triZero x y x∈ y∈ = ⊥₀-rec (zero-empty x x∈)
  transZero : (x y z : S) → ⟨ before zero x y ⟩ → ⟨ before zero y z ⟩ → ⟨ before zero x z ⟩
  transZero x y z h k = ⊥*-rec h
```

<!--en-->
At a successor, the data are built from the stage below, using three modules in the `where` block.
<!--zh-->
在后继处，数据由下一[层]{.term-ref #stage}构造，用到 `where` 块中的三个模块。
<!--ja-->
後者では、データは一つ下の段階から作られ、`where` ブロックの三つのモジュールを使う。
<!--/-->

```agda
stageOrder (suc n) = record { tally = raised ; tri = triSuc ; trans = transSuc }
  where
```

<!--en-->
The module `Prev`{.Agda} applies `Ordered`{.Agda} to the data of the stage `n`{.Agda}. The module `Diff`{.Agda} is the earliest disagreement over the stage `n`{.Agda} with base order `before n`{.Agda}, and its three parameters are exactly what `Prev`{.Agda} provides: trichotomy, transitivity and the least-element principle. The module `Power`{.Agda} is the power step at the numeral `n`{.Agda}, applied to the tally of the stage `n`{.Agda}.
<!--zh-->
模块 `Prev`{.Agda} 把 `Ordered`{.Agda} 应用于[层]{.term-ref #stage} `n`{.Agda} 的数据。模块 `Diff`{.Agda} 是[层]{.term-ref #stage} `n`{.Agda} 之上以 `before n`{.Agda} 为基序的最早分歧，它的三个参数恰是 `Prev`{.Agda} 所提供的：三分律、传递性与最小元原理。模块 `Power`{.Agda} 是数码 `n`{.Agda} 处的幂集一步，作用于[层]{.term-ref #stage} `n`{.Agda} 的清单。
<!--ja-->
モジュール `Prev`{.Agda} は `Ordered`{.Agda} を段階 `n`{.Agda} のデータに適用する。モジュール `Diff`{.Agda} は段階 `n`{.Agda} の上の、基底の順序を `before n`{.Agda} とする最初の相違であり、その三つの引数は `Prev`{.Agda} が提供するもの、すなわち三分律、推移性、最小要素の原理にちょうど一致する。モジュール `Power`{.Agda} は数項 `n`{.Agda} での冪集合の一歩で、段階 `n`{.Agda} の tally に適用される。
<!--/-->

```agda
  module Prev = Ordered n (stageOrder n)
  module Diff = Difference (before n) (finiteStage n) Prev.tri Prev.trans Prev.leastMem
  module Power = PowerStep (# n) (numeral-ord n) Prev.tally
```

<!--en-->
The identification `step`{.Agda} is `Lset-suc`{.Agda}: the stage after `n`{.Agda} is the set of definable subsets of the stage `n`{.Agda}. It is used only to move membership certificates between the two descriptions of the same stage.
<!--zh-->
等同 `step`{.Agda} 就是 `Lset-suc`{.Agda}：`n`{.Agda} 的下一[层]{.term-ref #stage}是[层]{.term-ref #stage} `n`{.Agda} 的可定义子集的集合。它只用来在同一个[层]{.term-ref #stage}的两种描述之间移动成员关系证书。
<!--ja-->
同一視 `step`{.Agda} は `Lset-suc`{.Agda} であり、`n`{.Agda} の次の段階は段階 `n`{.Agda} の定義可能部分集合の集合である。これは同じ段階の二つの記述の間で所属の証明書を移すためにだけ使う。
<!--/-->

```agda
  step : finiteStage (suc n) ≡ 𝒟ₒ (finiteStage n)
  step = Lset-suc (# n)
```

<!--en-->
**Construction** (`raised`{.Agda}) The tally of the stage `suc n`{.Agda} keeps the size and the items of the power tally, so it lists the same definable subsets.
<!--zh-->
**构造** (`raised`{.Agda}) [层]{.term-ref #stage} `suc n`{.Agda} 的清单保持幂集清单的长度和条目，因此列出的是同一批可定义子集。
<!--ja-->
**構成** (`raised`{.Agda}) 段階 `suc n`{.Agda} の tally は冪集合の tally の長さと項目を保つので、同じ定義可能部分集合を挙げる。
<!--/-->

```agda
  raised : Tally (finiteStage (suc n))
```

<!--en-->
Only the places where membership is read change. The field `inside`{.Agda} transports each certificate along the reverse of `step`{.Agda}, and the field `onto`{.Agda} transports a membership in the stage forward along `step`{.Agda} before calling the covering of the power tally.
<!--zh-->
改变的只是读取成员关系的地方。字段 `inside`{.Agda} 沿 `step`{.Agda} 的逆传输每个证书，字段 `onto`{.Agda} 在调用幂集清单的覆盖性之前，先沿 `step`{.Agda} 把该[层]{.term-ref #stage}的成员关系向前传输。
<!--ja-->
変わるのは所属を読む場所だけである。フィールド `inside`{.Agda} は各証明書を `step`{.Agda} の逆に沿って輸送し、フィールド `onto`{.Agda} は、冪集合の tally の被覆を呼ぶ前に、段階への所属を `step`{.Agda} に沿って前向きに輸送する。
<!--/-->

```agda
  raised = record
    { size   = Tally.size Power.powerTally
    ; item   = Tally.item Power.powerTally
    ; inside = λ i → subst (Tally.item Power.powerTally i ∈ᵗ_) (sym step) (Tally.inside Power.powerTally i)
    ; onto   = λ x x∈ → Tally.onto Power.powerTally x (subst (x ∈ᵗ_) step x∈) }
```

<!--en-->
**Fact** (`members`{.Agda}) A member of the stage `suc n`{.Agda} is a definable subset of the stage `n`{.Agda}, hence a subset of it. This is `𝒟ₒ∋⊆`{.Agda}, after transporting the membership along `step`{.Agda}, and it gives the inclusion hypotheses that `precedes-tri`{.Agda} asks for.
<!--zh-->
**事实** (`members`{.Agda}) [层]{.term-ref #stage} `suc n`{.Agda} 的成员是[层]{.term-ref #stage} `n`{.Agda} 的可定义子集，因而是它的子集。这就是沿 `step`{.Agda} 传输成员关系之后的 `𝒟ₒ∋⊆`{.Agda}，它给出 `precedes-tri`{.Agda} 所要求的包含假设。
<!--ja-->
**事実** (`members`{.Agda}) 段階 `suc n`{.Agda} の要素は段階 `n`{.Agda} の定義可能部分集合であり、したがってその部分集合である。これは所属を `step`{.Agda} に沿って輸送した後の `𝒟ₒ∋⊆`{.Agda} であり、`precedes-tri`{.Agda} が求める包含の仮定を与える。
<!--/-->

```agda
  members : (x : S) → x ∈ᵗ finiteStage (suc n) → (w : S) → w ∈ᵗ x → w ∈ᵗ finiteStage n
  members x x∈ = 𝒟ₒ∋⊆ (finiteStage n) x (subst (x ∈ᵗ_) step x∈)
```

<!--en-->
**Construction** (`triSuc`{.Agda}) Trichotomy at the stage `suc n`{.Agda} is `precedes-tri`{.Agda} of the module `Diff`{.Agda}, with the two inclusions supplied by `members`{.Agda}. The relation `before (suc n)`{.Agda} is by definition `precedes (before n) (finiteStage n)`{.Agda}, so the types agree.
<!--zh-->
**构造** (`triSuc`{.Agda}) [层]{.term-ref #stage} `suc n`{.Agda} 上的三分律，就是模块 `Diff`{.Agda} 的 `precedes-tri`{.Agda}，两个包含关系由 `members`{.Agda} 提供。关系 `before (suc n)`{.Agda} 按定义是 `precedes (before n) (finiteStage n)`{.Agda}，所以类型吻合。
<!--ja-->
**構成** (`triSuc`{.Agda}) 段階 `suc n`{.Agda} での三分律は、モジュール `Diff`{.Agda} の `precedes-tri`{.Agda} に、`members`{.Agda} が供給する二つの包含を与えたものである。関係 `before (suc n)`{.Agda} は定義により `precedes (before n) (finiteStage n)`{.Agda} なので、型は一致する。
<!--/-->

```agda
  triSuc : (x y : S) → x ∈ᵗ finiteStage (suc n) → y ∈ᵗ finiteStage (suc n)
         → ⟨ Tri♯ (before (suc n)) x y ⟩
  triSuc x y x∈ y∈ = Diff.precedes-tri x y (members x x∈) (members y y∈)
```

<!--en-->
**Construction** (`transSuc`{.Agda}) Transitivity at the stage `suc n`{.Agda} is `precedes-trans`{.Agda} of the module `Diff`{.Agda}, whose hypotheses already have the right shape. The recursion closes: the order facts of each stage are those of the stage below, consumed by the theory of the earliest disagreement.
<!--zh-->
**构造** (`transSuc`{.Agda}) [层]{.term-ref #stage} `suc n`{.Agda} 上的传递性，就是模块 `Diff`{.Agda} 的 `precedes-trans`{.Agda}，它的假设已经具有恰当的形状。递归至此闭合：每一[层]{.term-ref #stage}的序事实都是下一[层]{.term-ref #stage}的序事实，由最早分歧的理论所使用。
<!--ja-->
**構成** (`transSuc`{.Agda}) 段階 `suc n`{.Agda} での推移性は、モジュール `Diff`{.Agda} の `precedes-trans`{.Agda} であり、その仮定はすでに適切な形をしている。再帰はこれで閉じる。各段階の順序の事実は一つ下の段階のものであり、最初の相違の理論がそれを用いる。
<!--/-->

```agda
  transSuc : (x y z : S) → ⟨ before (suc n) x y ⟩ → ⟨ before (suc n) y z ⟩ → ⟨ before (suc n) x z ⟩
  transSuc = Diff.precedes-trans
```

<!--en-->
## The limit stage

A member of the limit stage `Lset ω`{.Agda} belongs to some finite stage, and the least such [stage index]{.term-ref #stage-index} is its first-appearance stage. We compare two members by their first-appearance stages first, and then by the order of that finite stage. Two members with different first-appearance stages are compared by those alone, so no compatibility between the orders of different finite stages is needed or asserted. Well-foundedness is proved by two nested inductions, one on the first-appearance stage and one on accessibility inside a finite stage.

**Definition** (`Limit`{.Agda}) The members of the limit stage form a type: a set together with a proof that it belongs to `Lset ω`{.Agda}.
<!--zh-->
## 极限层

极限层 `Lset ω`{.Agda} 的成员属于某个有限层，使其属于的最小[层索引]{.term-ref #stage-index}就是它的[首现层]{.term-ref #first-appearance-stage}。我们先按[首现层]{.term-ref #first-appearance-stage}比较两个成员，再按该有限层的序比较。[首现层]{.term-ref #first-appearance-stage}不同的两个成员只按[首现层]{.term-ref #first-appearance-stage}比较，所以不同有限层的序之间既不需要也不断言任何相容性。良基性由两重嵌套的归纳证明，一重对[首现层]{.term-ref #first-appearance-stage}，另一重对有限层内部的可及性。

**定义** (`Limit`{.Agda}) 极限层的成员构成一个类型：一个集合连同它属于 `Lset ω`{.Agda} 的证明。
<!--ja-->
## 極限段階

極限段階 `Lset ω`{.Agda} の要素はある有限段階に属し、そのような[段階の添字]{.term-ref #stage-index}のうち最小のものがその要素の水準である。二つの要素は、まず水準で比べ、次にその水準での有限段階の順序で比べる。水準の異なる二つの要素は水準だけで比べるので、異なる有限段階の順序の間の整合性は必要でもなく、主張もされない。整礎性は二重の入れ子の帰納法で証明する。一つは水準についての帰納法、もう一つは有限段階の内部での到達可能性についての帰納法である。

**定義** (`Limit`{.Agda}) 極限段階の要素は型をなす。集合と、それが `Lset ω`{.Agda} に属することの証明の組である。
<!--/-->

```agda
Limit : Type (ℓ-suc ℓ)
Limit = Σ[ x ∶ S ] (x ∈ᵗ Lset ω)
```

<!--en-->
**Lemma** (`inSome`{.Agda}) Every member of `Lset ω`{.Agda} belongs, in the sheaf existential, to some finite stage. The goal is a sheaf existential, so the proof continues under `bind♯`{.Agda} from `Lset-out`{.Agda}, which reads a membership in `Lset ω`{.Agda} as a member `δ`{.Agda} of `ω`{.Agda} together with a definable subset of `Lset δ`{.Agda}.
<!--zh-->
**引理** (`inSome`{.Agda}) `Lset ω`{.Agda} 的每个成员，在层化存在量化之中，属于某个有限层。目标是层化存在量化，所以证明从 `Lset-out`{.Agda} 出发在 `bind♯`{.Agda} 之下继续，`Lset-out`{.Agda} 把 `Lset ω`{.Agda} 中的成员关系读作 `ω`{.Agda} 的一个成员 `δ`{.Agda} 连同 `Lset δ`{.Agda} 的一个可定义子集。
<!--ja-->
**補題** (`inSome`{.Agda}) `Lset ω`{.Agda} のどの要素も、層化存在量化の中で、ある有限段階に属する。ゴールは層化存在量化なので、証明は `Lset-out`{.Agda} から `bind♯`{.Agda} の下で続く。`Lset-out`{.Agda} は `Lset ω`{.Agda} への所属を、`ω`{.Agda} の要素 `δ`{.Agda} と `Lset δ`{.Agda} の定義可能部分集合の組として読む。
<!--/-->

```agda
inSome : (x : S) → x ∈ᵗ Lset ω → ∥ Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n) ∥♯[ ℓ ]
inSome x h = bind♯ (Lset-out ω x h) atStage
  where
```

<!--en-->
**Proof** In `atStage`{.Agda}, the member `δ`{.Agda} of `ω`{.Agda} is turned into a numeral by `ω→`{.Agda}, again under `map♯`{.Agda}.
<!--zh-->
**证明** 在 `atStage`{.Agda} 中，`ω`{.Agda} 的成员 `δ`{.Agda} 由 `ω→`{.Agda} 变成一个数码，这同样在 `map♯`{.Agda} 之下进行。
<!--ja-->
**証明** `atStage`{.Agda} では、`ω`{.Agda} の要素 `δ`{.Agda} を `ω→`{.Agda} によって数項に変える。これも `map♯`{.Agda} の下で行う。
<!--/-->

```agda
  atStage : Σ[ δ ∶ S ] ((δ ∈ᵗ ω) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → ∥ Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n) ∥♯[ ℓ ]
  atStage (δ , δ∈ω , x∈) = map♯ named (ω→ δ∈ω)
    where
```

<!--en-->
Let `δ`{.Agda} equal the numeral `# k`{.Agda}. Then `x`{.Agda} is a definable subset of `Lset (# k)`{.Agda}, and `Lset-suc`{.Agda} identifies `Lset (# (suc k))`{.Agda} with the definable subsets of `Lset (# k)`{.Agda}. So `x`{.Agda} belongs to the finite stage with index `suc k`{.Agda}: the index of the stage of appearance is one more than the numeral found inside `ω`{.Agda}.
<!--zh-->
设 `δ`{.Agda} 等于数码 `# k`{.Agda}。那么 `x`{.Agda} 是 `Lset (# k)`{.Agda} 的可定义子集，而 `Lset-suc`{.Agda} 把 `Lset (# (suc k))`{.Agda} 等同于 `Lset (# k)`{.Agda} 的可定义子集的集合。于是 `x`{.Agda} 属于指标为 `suc k`{.Agda} 的有限层：出现所在[层]{.term-ref #stage}的指标，比在 `ω`{.Agda} 之内找到的数码大一。
<!--ja-->
`δ`{.Agda} が数項 `# k`{.Agda} に等しいとする。すると `x`{.Agda} は `Lset (# k)`{.Agda} の定義可能部分集合であり、`Lset-suc`{.Agda} が `Lset (# (suc k))`{.Agda} を `Lset (# k)`{.Agda} の定義可能部分集合の集合と同一視する。したがって `x`{.Agda} は添字 `suc k`{.Agda} の有限段階に属する。現れる[段階の添字]{.term-ref #stage-index}は、`ω`{.Agda} の中で見つかった数項より一つ大きい。
<!--/-->

```agda
    named : Σ[ k ∶ ℕ ] (δ ≡ # k) → Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n)
    named (k , q) = suc k
      , subst (x ∈ᵗ_) (sym (Lset-suc (# k))) (subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) q x∈)
```

<!--en-->
**Definition** (`IsFirstStage`{.Agda}) A numeral `k`{.Agda} is the [first-appearance stage]{.term-intro #first-appearance-stage} of a member `a`{.Agda} when `a`{.Agda} belongs to `finiteStage k`{.Agda} and to no earlier finite stage. The first-appearance stage is the index of the first finite stage in which `a`{.Agda} appears.
<!--zh-->
**定义** (`IsFirstStage`{.Agda}) 当成员 `a`{.Agda} 属于 `finiteStage k`{.Agda} 而不属于任何更早的有限层时，称数码 `k`{.Agda} 是 `a`{.Agda} 的[首现层]{.term-intro #first-appearance-stage}。首现层是 `a`{.Agda} 首次出现的有限层的[层索引]{.term-ref #stage-index}。
<!--ja-->
**定義** (`IsFirstStage`{.Agda}) 数項 `k`{.Agda} が要素 `a`{.Agda} の[水準]{.term-intro #first-appearance-stage}であるとは、`a`{.Agda} が `finiteStage k`{.Agda} に属し、それより前のどの有限段階にも属さないことをいう。水準は `a`{.Agda} が最初に現れる有限[段階の添字]{.term-ref #stage-index}である。
<!--/-->

```agda
IsFirstStage : Limit → ℕ → Type (ℓ-suc ℓ)
IsFirstStage a k = (a .fst ∈ᵗ finiteStage k) × ((m : ℕ) → m < k → a .fst ∈ᵗ finiteStage m → ⊥₀)
```

<!--en-->
**Fact** (`isPropIsFirstStage`{.Agda}) Being the first-appearance stage is a proposition: the first component is a membership, which is a proposition, and the second is a function into the empty type. The packaged form `IsFirstStageₚ`{.Agda} below records this as a proposition of the right level.
<!--zh-->
**事实** (`isPropIsFirstStage`{.Agda}) 成为首现层是一个命题：第一分量是成员关系，它是命题，第二分量是到空类型的函数。下面的打包形式 `IsFirstStageₚ`{.Agda} 把它记录为恰当等级上的命题。
<!--ja-->
**事実** (`isPropIsFirstStage`{.Agda}) 水準であることは命題である。第一成分は所属で命題であり、第二成分は空型への関数だからである。次の包んだ形 `IsFirstStageₚ`{.Agda} は、これを適切なレベルの命題として記録する。
<!--/-->

```agda
isPropIsFirstStage : (a : Limit) (k : ℕ) → isProp (IsFirstStage a k)
isPropIsFirstStage a k = isProp× ((a .fst ∈ finiteStage k) .fst .snd)
  (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥)
```

<!--en-->
**Definition** (`IsFirstStageₚ`{.Agda}) The proposition `IsFirstStageₚ a k`{.Agda} is `IsFirstStage a k`{.Agda} paired with `isPropIsFirstStage a k`{.Agda}.
<!--zh-->
**定义** (`IsFirstStageₚ`{.Agda}) 命题 `IsFirstStageₚ a k`{.Agda} 是 `IsFirstStage a k`{.Agda} 与 `isPropIsFirstStage a k`{.Agda} 的配对。
<!--ja-->
**定義** (`IsFirstStageₚ`{.Agda}) 命題 `IsFirstStageₚ a k`{.Agda} は、`IsFirstStage a k`{.Agda} と `isPropIsFirstStage a k`{.Agda} の組である。
<!--/-->

```agda
IsFirstStageₚ : Limit → ℕ → hProp (ℓ-suc ℓ)
IsFirstStageₚ a k = IsFirstStage a k , isPropIsFirstStage a k
```

<!--en-->
**Lemma** (`firstStage-unique`{.Agda}) A member has at most one first-appearance stage. Compare the two candidates `k`{.Agda} and `k'`{.Agda} by the decidable comparison `_≟_`{.Agda}. If `k`{.Agda} is below `k'`{.Agda}, then the member belongs to the stage `k`{.Agda}, which the minimality of `k'`{.Agda} forbids.
<!--zh-->
**引理** (`firstStage-unique`{.Agda}) 一个成员至多有一个首现层。用可判定的比较 `_≟_`{.Agda} 比较两个候选 `k`{.Agda} 与 `k'`{.Agda}。若 `k`{.Agda} 小于 `k'`{.Agda}，则该成员属于[层]{.term-ref #stage} `k`{.Agda}，这被 `k'`{.Agda} 的最小性所禁止。
<!--ja-->
**補題** (`firstStage-unique`{.Agda}) 要素の水準は高々一つである。二つの候補 `k`{.Agda} と `k'`{.Agda} を決定可能な比較 `_≟_`{.Agda} で比べる。`k`{.Agda} が `k'`{.Agda} より小さければ、要素は段階 `k`{.Agda} に属するが、これは `k'`{.Agda} の最小性が禁じている。
<!--/-->

```agda
firstStage-unique : (a : Limit) {k k' : ℕ} → IsFirstStage a k → IsFirstStage a k' → k ≡ k'
firstStage-unique a {k} {k'} l l' = byNat (k ≟ k')
  where
```

<!--en-->
The case `k'`{.Agda} below `k`{.Agda} is symmetric, and the case of equality is the path itself.
<!--zh-->
`k'`{.Agda} 小于 `k`{.Agda} 的情形是对称的，相等的情形则就是这条路径本身。
<!--ja-->
`k'`{.Agda} が `k`{.Agda} より小さい場合は対称であり、等しい場合はそのパス自身である。
<!--/-->

```agda
  byNat : NatOrder.Trichotomy k k' → k ≡ k'
  byNat (NatOrder.lt h) = ⊥₀-rec (l' .snd k h (l .fst))
  byNat (NatOrder.eq p) = p
  byNat (NatOrder.gt h) = ⊥₀-rec (l .snd k' h (l' .fst))
```

<!--en-->
**Lemma** (`firstStageExists`{.Agda}) Every member has a first-appearance stage, in the sheaf existential. By `inSome`{.Agda}, the member belongs to some finite stage, so the property of a number `k`{.Agda} that the member belongs to the stage `k`{.Agda} is inhabited. The order `natOrder`{.Agda} on the natural numbers has the small presentation `invEquiv LiftEquiv`{.Agda} by the lifted numbers, and membership has small copies `∈-small`{.Agda}, so `leastExistsˢ`{.Agda} gives a least such number with no assumption. A least number is a first-appearance stage: `map♯`{.Agda} repackages its leastness, lifting the comparison `m<k`{.Agda} to the universe of `natOrder`{.Agda}.
<!--zh-->
**引理** (`firstStageExists`{.Agda}) 每个成员在层化存在量化之中都有首现层。由 `inSome`{.Agda}，该成员属于某个有限层，所以数 `k`{.Agda} 的性质「该成员属于[层]{.term-ref #stage} `k`{.Agda}」是有居的。自然数上的序 `natOrder`{.Agda} 借提升后的数有小呈现 `invEquiv LiftEquiv`{.Agda}，成员关系有小副本 `∈-small`{.Agda}，所以 `leastExistsˢ`{.Agda} 无需任何假设便给出最小的这样的数。最小的数就是首现层：`map♯`{.Agda} 重新打包它的最小性，并把比较 `m<k`{.Agda} 提升到 `natOrder`{.Agda} 所在的宇宙。
<!--ja-->
**補題** (`firstStageExists`{.Agda}) どの要素も、層化存在量化の中で水準をもつ。`inSome`{.Agda} により要素はある有限段階に属するので、数 `k`{.Agda} についての「要素が段階 `k`{.Agda} に属する」という性質は居住されている。自然数上の順序 `natOrder`{.Agda} は持ち上げた数による小さな提示 `invEquiv LiftEquiv`{.Agda} をもち、所属は小さな複製 `∈-small`{.Agda} をもつので、`leastExistsˢ`{.Agda} が仮定なしにそのような最小の数を与える。最小の数は水準である。`map♯`{.Agda} がその最小性を詰め替え、比較 `m<k`{.Agda} を `natOrder`{.Agda} の宇宙へ持ち上げる。
<!--/-->

```agda
firstStageExists : (a : Limit) → ∥ Σ[ k ∶ ℕ ] IsFirstStage a k ∥♯[ ℓ ]
firstStageExists a = map♯ (λ s → s .fst , s .snd .fst , λ m m<k m∈ → s .snd .snd m m∈ (lift m<k))
  (leastExistsˢ natOrder (invEquiv LiftEquiv) (λ k → a .fst ∈ finiteStage k)
    (λ k → ∈-small (a .fst) (finiteStage k)) (inSome (a .fst) (a .snd)))
```

<!--en-->
## The order on the limit stage

The order compares first-appearance stages first. A member `a`{.Agda} with first-appearance stage `ka`{.Agda} comes before a member `b`{.Agda} with first-appearance stage `kb`{.Agda} when `ka`{.Agda} is smaller than `kb`{.Agda}, or when the first-appearance stages are equal and `a`{.Agda} comes before `b`{.Agda} in the order of that finite stage. The relation holds in the sheaf existential, with the two first-appearance stages as witnesses, and the uniqueness of first-appearance stages shows that this does not depend on any choice.

**Definition** (`LimitLt`{.Agda}) The relation `LimitLt a b ka kb`{.Agda} is the comparison at the given first-appearance stages. The first alternative is the strict inequality `ka < kb`{.Agda}, lifted to the universe in which the second alternative lives. The second alternative says that the first-appearance stages are equal, in the direction `kb ≡ ka`{.Agda} that lets `b`{.Agda} be read at the stage of `a`{.Agda}, and that `before ka`{.Agda} relates the two sets.
<!--zh-->
## 极限层上的序

这个序首先比较首现层。首现层为 `ka`{.Agda} 的成员 `a`{.Agda} 先于首现层为 `kb`{.Agda} 的成员 `b`{.Agda}，当且仅当 `ka`{.Agda} 小于 `kb`{.Agda}，或者首现层相等而且在该有限层的序中 `a`{.Agda} 先于 `b`{.Agda}。这个关系在层化存在量化之中成立，以两个首现层为见证，而首现层的唯一性表明它并不依赖于任何选择。

**定义** (`LimitLt`{.Agda}) 关系 `LimitLt a b ka kb`{.Agda} 是在给定首现层处的比较。第一种可能是严格不等式 `ka < kb`{.Agda}，提升到第二种可能所在的宇宙。第二种可能说首现层相等 (取方向 `kb ≡ ka`{.Agda}，使 `b`{.Agda} 可以在 `a`{.Agda} 所在的[层]{.term-ref #stage}读取)，并且 `before ka`{.Agda} 使这两个集合相关。
<!--ja-->
## 極限段階の順序

この順序はまず水準を比べる。水準 `ka`{.Agda} の要素 `a`{.Agda} が水準 `kb`{.Agda} の要素 `b`{.Agda} に先行するのは、`ka`{.Agda} が `kb`{.Agda} より小さいとき、または水準が等しく、その有限段階の順序で `a`{.Agda} が `b`{.Agda} に先行するときである。この関係は二つの水準を証人として層化存在量化の中で成り立ち、水準の一意性により、それがいかなる選択にも依存しないことがわかる。

**定義** (`LimitLt`{.Agda}) 関係 `LimitLt a b ka kb`{.Agda} は、与えられた水準での比較である。第一の場合は狭義の不等式 `ka < kb`{.Agda} で、第二の場合の住む宇宙へ持ち上げてある。第二の場合は水準が等しいこと (向きは `kb ≡ ka`{.Agda} で、`b`{.Agda} を `a`{.Agda} の段階で読めるようにする) と、`before ka`{.Agda} が二つの集合を関係づけることを述べる。
<!--/-->

```agda
LimitLt : Limit → Limit → ℕ → ℕ → Type (ℓ-suc ℓ)
LimitLt a b ka kb = Lift {ℓ-zero} {ℓ-suc ℓ} (ka < kb) ⊎ ((kb ≡ ka) × ⟨ before ka (a .fst) (b .fst) ⟩)
```

<!--en-->
**Construction** (`_≺_`{.Agda} `≺ₚ`{.Agda})

- `_≺_`{.Agda} is the order on the limit stage: the sheaf existential of two first-appearance stages `ka`{.Agda} and `kb`{.Agda} of `a`{.Agda} and `b`{.Agda}, together with `LimitLt a b ka kb`{.Agda}.
- `≺ₚ`{.Agda} is the same statement packaged as a proposition, so that it can be the target of `rec♯`{.Agda}.
<!--zh-->
**构造** (`_≺_`{.Agda} `≺ₚ`{.Agda})

- `_≺_`{.Agda} 是极限层上的序：`a`{.Agda} 与 `b`{.Agda} 的两个首现层 `ka`{.Agda} 与 `kb`{.Agda} 连同 `LimitLt a b ka kb`{.Agda} 的层化存在量化。
- `≺ₚ`{.Agda} 是包装成命题的同一个陈述，使它可以作为 `rec♯`{.Agda} 的目标。
<!--ja-->
**構成** (`_≺_`{.Agda} `≺ₚ`{.Agda})

- `_≺_`{.Agda} は極限段階の順序であり、`a`{.Agda} と `b`{.Agda} の二つの水準 `ka`{.Agda}、`kb`{.Agda} と `LimitLt a b ka kb`{.Agda} の層化存在量化である。
- `≺ₚ`{.Agda} は同じ主張を命題としてまとめたもので、`rec♯`{.Agda} の対象にできる。
<!--/-->

```agda
_≺_ : Limit → Limit → Type (ℓ-suc ℓ)
a ≺ b = ∥ Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsFirstStage a ka × IsFirstStage b kb × LimitLt a b ka kb) ∥♯[ ℓ ]

≺ₚ : Limit → Limit → hProp (ℓ-suc ℓ)
≺ₚ a b = ∥ Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsFirstStage a ka × IsFirstStage b kb × LimitLt a b ka kb) ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`≺-at`{.Agda}) Once the first-appearance stages `ka`{.Agda} and `kb`{.Agda} of the two members are known, `a ≺ b`{.Agda} yields the comparison `LimitLt a b ka kb`{.Agda} at exactly those first-appearance stages, in the sheaf existential. The first-appearance stages recorded in the proof of `a ≺ b`{.Agda} agree with the known ones by `firstStage-unique`{.Agda}, and `subst2`{.Agda} moves the comparison along these two equations.
<!--zh-->
**引理** (`≺-at`{.Agda}) 一旦知道两个成员的首现层 `ka`{.Agda} 与 `kb`{.Agda}，`a ≺ b`{.Agda} 就在层化存在量化之中给出恰在这两个首现层处的比较 `LimitLt a b ka kb`{.Agda}。`a ≺ b`{.Agda} 的证明中记录的首现层由 `firstStage-unique`{.Agda} 与已知首现层一致，`subst2`{.Agda} 沿这两个等式移动比较。
<!--ja-->
**補題** (`≺-at`{.Agda}) 二つの要素の水準 `ka`{.Agda} と `kb`{.Agda} がわかっているとき、`a ≺ b`{.Agda} は層化存在量化の中でちょうどその水準での比較 `LimitLt a b ka kb`{.Agda} を与える。`a ≺ b`{.Agda} の証明に記録された水準は `firstStage-unique`{.Agda} によって既知の水準と一致し、`subst2`{.Agda} が比較をこの二つの等式に沿って動かす。
<!--/-->

```agda
≺-at : (a b : Limit) {ka kb : ℕ} → IsFirstStage a ka → IsFirstStage b kb → a ≺ b
     → ∥ LimitLt a b ka kb ∥♯[ ℓ ]
≺-at a b {ka} {kb} la lb = map♯ λ t →
  subst2 (LimitLt a b) (firstStage-unique a (t .snd .snd .fst) la) (firstStage-unique b (t .snd .snd .snd .fst) lb)
    (t .snd .snd .snd .snd)
```

<!--en-->
**Lemma** (`limit-irrefl`{.Agda}) No member comes before itself. The goal is the empty type, which is null, so `rec♯`{.Agda} unpacks the sheaf existential into two first-appearance stages and a comparison, and the local function `go`{.Agda} refutes the comparison.
<!--zh-->
**引理** (`limit-irrefl`{.Agda}) 没有成员先于自身。目标是空类型，它是零化的，所以 `rec♯`{.Agda} 把层化存在量化拆成两个首现层和一个比较，局部函数 `go`{.Agda} 反驳这个比较。
<!--ja-->
**補題** (`limit-irrefl`{.Agda}) どの要素も自分自身に先行しない。ゴールは空型で零化命題なので、`rec♯`{.Agda} が層化存在量化を二つの水準と一つの比較に開き、局所関数 `go`{.Agda} がその比較を反駁する。
<!--/-->

```agda
limit-irrefl : (a : Limit) → a ≺ a → ⊥₀
limit-irrefl a h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (go t)) h .lower
  where
```

<!--en-->
**Proof** In the first alternative the strict inequality is `ka < kb`{.Agda}, but the two first-appearance stages of `a`{.Agda} are equal by `firstStage-unique`{.Agda}, so `¬m<m`{.Agda} refutes it. In the second alternative the comparison is `before ka`{.Agda} of the member with itself, which `before-irrefl`{.Agda} refutes.
<!--zh-->
**证明** 第一种可能中，严格不等式是 `ka < kb`{.Agda}，但 `a`{.Agda} 的两个首现层由 `firstStage-unique`{.Agda} 相等，所以 `¬m<m`{.Agda} 反驳它。第二种可能中，比较是该成员对自身的 `before ka`{.Agda}，被 `before-irrefl`{.Agda} 反驳。
<!--ja-->
**証明** 第一の場合の狭義の不等式は `ka < kb`{.Agda} であるが、`a`{.Agda} の二つの水準は `firstStage-unique`{.Agda} によって等しいので、`¬m<m`{.Agda} がそれを反駁する。第二の場合の比較は、要素自身についての `before ka`{.Agda} であり、`before-irrefl`{.Agda} が反駁する。
<!--/-->

```agda
  go : Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsFirstStage a ka × IsFirstStage a kb × LimitLt a a ka kb) → ⊥₀
  go (ka , kb , la , lb , inl h) =
    ¬m<m (subst (ka <_) (sym (firstStage-unique a la lb)) (lower h))
  go (ka , kb , la , lb , inr (_ , h)) = before-irrefl ka (a .fst) h
```

<!--en-->
**Lemma** (`limit-trans`{.Agda}) The order is transitive. The goal is the null proposition `≺ₚ a c`{.Agda}, so `rec♯`{.Agda} unpacks the two hypotheses in turn, and the function `join`{.Agda} combines the two records of first-appearance stages into one.
<!--zh-->
**引理** (`limit-trans`{.Agda}) 这个序是传递的。目标是零化命题 `≺ₚ a c`{.Agda}，所以 `rec♯`{.Agda} 依次拆开两个假设，函数 `join`{.Agda} 把两条首现层记录合成一条。
<!--ja-->
**補題** (`limit-trans`{.Agda}) この順序は推移的である。ゴールは零化命題 `≺ₚ a c`{.Agda} なので、`rec♯`{.Agda} が二つの仮定を順に開き、関数 `join`{.Agda} が二つの水準の記録を一つにまとめる。
<!--/-->

```agda
limit-trans : (a b c : Limit) → a ≺ b → b ≺ c → a ≺ c
limit-trans a b c h k = rec♯ (≺ₚ a c) (null∥∥♯ _)
  (λ s → rec♯ (≺ₚ a c) (null∥∥♯ _) (λ t → ∣ join s t ∣♯) k) h
  where
```

<!--en-->
The type `Rec`{.Agda} is the data of the sheaf existential in `u ≺ v`{.Agda}: two numerals, the proofs that they are the first-appearance stages, and the comparison.
<!--zh-->
类型 `Rec`{.Agda} 是 `u ≺ v`{.Agda} 中层化存在量化的数据：两个首现层、它们是首现层的证明，以及比较。
<!--ja-->
型 `Rec`{.Agda} は `u ≺ v`{.Agda} の層化存在量化のデータであり、二つの水準、それらが水準であることの証明、そして比較からなる。
<!--/-->

```agda
  Rec : Limit → Limit → Type (ℓ-suc ℓ)
  Rec u v = Σ[ ku ∶ ℕ ] Σ[ kv ∶ ℕ ] (IsFirstStage u ku × IsFirstStage v kv × LimitLt u v ku kv)
```

<!--en-->
**Proof** The middle member `b`{.Agda} appears with a first-appearance stage in each record, and the two first-appearance stages agree by `firstStage-unique`{.Agda}. The second comparison is moved along this equation, and the local function `combine`{.Agda} joins the two comparisons at the first-appearance stages `ka`{.Agda}, `kb`{.Agda} and `kc`{.Agda}.
<!--zh-->
**证明** 中间的成员 `b`{.Agda} 在两条记录中各带一个首现层，这两个首现层由 `firstStage-unique`{.Agda} 相等。第二个比较沿这个等式移动，局部函数 `combine`{.Agda} 在首现层 `ka`{.Agda}、`kb`{.Agda}、`kc`{.Agda} 处把两个比较接起来。
<!--ja-->
**証明** 中間の要素 `b`{.Agda} は両方の記録でそれぞれ水準をもち、二つの水準は `firstStage-unique`{.Agda} によって等しい。二つ目の比較をこの等式に沿って動かし、局所関数 `combine`{.Agda} が水準 `ka`{.Agda}、`kb`{.Agda}、`kc`{.Agda} での二つの比較をつなぐ。
<!--/-->

```agda
  join : Rec a b → Rec b c → Rec a c
  join (ka , kb , la , lb , r) (kb' , kc , lb' , lc , r') =
    ka , kc , la , lc , combine r (subst (λ j → LimitLt b c j kc) (firstStage-unique b lb' lb) r')
    where
```

<!--en-->
There are four cases. Two strict inequalities compose by `<-trans`{.Agda}. If exactly one step has equal first-appearance stages, the equation moves the strict inequality of the other step to the correct endpoint, and the result is again the first alternative.
<!--zh-->
共有四种情形。两个严格不等式由 `<-trans`{.Agda} 复合。若恰有一步的首现层相等，则等式把另一步的严格不等式移到正确的端点，结果仍是第一种可能。
<!--ja-->
場合は四つある。二つの狭義の不等式は `<-trans`{.Agda} で合成される。ちょうど一方の歩みで水準が等しいなら、等式がもう一方の狭義の不等式を正しい端点へ動かし、結果はやはり第一の場合になる。
<!--/-->

```agda
    combine : LimitLt a b ka kb → LimitLt b c kb kc → LimitLt a c ka kc
    combine (inl h) (inl k) = inl (lift (<-trans (lower h) (lower k)))
    combine (inl h) (inr (q , _)) = inl (lift (subst (ka <_) (sym q) (lower h)))
    combine (inr (q , _)) (inl k) = inl (lift (subst (_< kc) q (lower k)))
```

<!--en-->
If both steps have equal first-appearance stages, write `q`{.Agda} for the equation from `a ≺ b`{.Agda} and `p`{.Agda} for the equation from `b ≺ c`{.Agda}. Their composite `p ∙ q`{.Agda} is the equation required for `a ≺ c`{.Agda}, and what remains is the comparison `before ka`{.Agda} of `a`{.Agda} and `c`{.Agda}.
<!--zh-->
若两步的首现层都相等，把 `a ≺ b`{.Agda} 给出的等式记作 `q`{.Agda}，`b ≺ c`{.Agda} 给出的等式记作 `p`{.Agda}。它们的复合 `p ∙ q`{.Agda} 就是 `a ≺ c`{.Agda} 所需的等式，剩下的是 `a`{.Agda} 与 `c`{.Agda} 的比较 `before ka`{.Agda}。
<!--ja-->
両方の歩みで水準が等しいなら、`a ≺ b`{.Agda} からの等式を `q`{.Agda}、`b ≺ c`{.Agda} からの等式を `p`{.Agda} と書く。その合成 `p ∙ q`{.Agda} が `a ≺ c`{.Agda} に必要な等式であり、残るのは `a`{.Agda} と `c`{.Agda} の比較 `before ka`{.Agda} である。
<!--/-->

```agda
    combine (inr (q , hab)) (inr (p , hbc)) = inr (p ∙ q , joined)
      where
```

<!--en-->
The comparison `hbc`{.Agda} of `b`{.Agda} and `c`{.Agda} is stated at the stage `kb`{.Agda}, and the transport along `q`{.Agda} moves it to the stage `ka`{.Agda}. Only the stage at which the `before` statement is made has changed.
<!--zh-->
`b`{.Agda} 与 `c`{.Agda} 的比较 `hbc`{.Agda} 是在[层]{.term-ref #stage} `kb`{.Agda} 上陈述的，沿 `q`{.Agda} 的传输把它移到[层]{.term-ref #stage} `ka`{.Agda}。变化的只是作出 `before` 陈述所在的[层]{.term-ref #stage}。
<!--ja-->
`b`{.Agda} と `c`{.Agda} の比較 `hbc`{.Agda} は段階 `kb`{.Agda} で述べられており、`q`{.Agda} に沿った輸送がそれを段階 `ka`{.Agda} へ動かす。変わるのは、`before` の主張がなされる段階だけである。
<!--/-->

```agda
      moved : ⟨ before ka (b .fst) (c .fst) ⟩
      moved = subst (λ j → ⟨ before j (b .fst) (c .fst) ⟩) q hbc
```

<!--en-->
At the stage `ka`{.Agda} both comparisons now live in one stage: `hab`{.Agda} says that the set of `a`{.Agda} precedes that of `b`{.Agda}, and `moved`{.Agda} says that the set of `b`{.Agda} precedes that of `c`{.Agda}. The transitivity field of `stageOrder ka`{.Agda} joins them.
<!--zh-->
在[层]{.term-ref #stage} `ka`{.Agda} 上，两个比较现在处于同一个[层]{.term-ref #stage}中：`hab`{.Agda} 说 `a`{.Agda} 的集合先于 `b`{.Agda} 的集合，`moved`{.Agda} 说 `b`{.Agda} 的集合先于 `c`{.Agda} 的集合。`stageOrder ka`{.Agda} 的传递性字段把它们接起来。
<!--ja-->
段階 `ka`{.Agda} では二つの比較が一つの段階にある。`hab`{.Agda} は `a`{.Agda} の集合が `b`{.Agda} の集合に先行すること、`moved`{.Agda} は `b`{.Agda} の集合が `c`{.Agda} の集合に先行することを述べる。`stageOrder ka`{.Agda} の推移性のフィールドがそれらをつなぐ。
<!--/-->

```agda
      joined : ⟨ before ka (a .fst) (c .fst) ⟩
      joined = StageOrder.trans (stageOrder ka) (a .fst) (b .fst) (c .fst) hab moved
```

<!--en-->
**Lemma** (`limit-tri`{.Agda}) Any two members are comparable, in the sheaf existential. Both members have first-appearance stages, by `firstStageExists`{.Agda}, and the first-appearance stages are compared by `_≟_`{.Agda}. The goal is a sheaf existential, so the two existentials are continued with `bind♯`{.Agda}, and the local function `byFirstStage`{.Agda} treats the three outcomes of the comparison of first-appearance stages.
<!--zh-->
**引理** (`limit-tri`{.Agda}) 任意两个成员在层化存在量化之中是可比较的。由 `firstStageExists`{.Agda}，两个成员都有首现层，首现层由 `_≟_`{.Agda} 比较。目标是层化存在量化，所以两个存在量化用 `bind♯`{.Agda} 接续，局部函数 `byFirstStage`{.Agda} 处理首现层比较的三种结果。
<!--ja-->
**補題** (`limit-tri`{.Agda}) 任意の二つの要素は、層化存在量化の中で比較可能である。`firstStageExists`{.Agda} により二つの要素は水準をもち、水準は `_≟_`{.Agda} で比べる。ゴールは層化存在量化なので、二つの存在量化を `bind♯`{.Agda} で続け、局所関数 `byFirstStage`{.Agda} が水準の比較の三つの結果を扱う。
<!--/-->

```agda
limit-tri : (a b : Limit) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
limit-tri a b = bind♯ (firstStageExists a) λ s → bind♯ (firstStageExists b) λ t →
  byFirstStage (s .fst) (t .fst) (s .snd) (t .snd) (s .fst ≟ t .fst)
  where
```

<!--en-->
If the first-appearance stage of `a`{.Agda} is smaller than that of `b`{.Agda}, then `a ≺ b`{.Agda}, with the strict inequality lifted into the first alternative. If it is larger, then `b ≺ a`{.Agda} in the same way. In both cases the two first-appearance stages and their proofs are the witness.
<!--zh-->
若 `a`{.Agda} 的首现层小于 `b`{.Agda} 的首现层，则 `a ≺ b`{.Agda}，严格不等式被提升到第一种可能之中。若它更大，则同理 `b ≺ a`{.Agda}。两种情形里，两个首现层及其证明就是见证。
<!--ja-->
`a`{.Agda} の水準が `b`{.Agda} の水準より小さければ、`a ≺ b`{.Agda} であり、狭義の不等式は第一の場合へ持ち上げられる。大きければ同様に `b ≺ a`{.Agda} である。どちらの場合も、二つの水準とその証明が証人である。
<!--/-->

```agda
  byFirstStage : (ka kb : ℕ) → IsFirstStage a ka → IsFirstStage b kb → NatOrder.Trichotomy ka kb
          → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
  byFirstStage ka kb la lb (NatOrder.lt h) = ∣ lt ∣ ka , kb , la , lb , inl (lift h) ∣♯ ∣♯
  byFirstStage ka kb la lb (NatOrder.gt h) = ∣ gt ∣ kb , ka , lb , la , inl (lift h) ∣♯ ∣♯
```

<!--en-->
If the first-appearance stages are equal, the two members lie in one finite stage and are compared by that stage's trichotomy `tri`{.Agda}. For this, the member `b`{.Agda} is transported along the equation of first-appearance stages into the stage of `a`{.Agda}.
<!--zh-->
若首现层相等，则两个成员位于同一个有限层，由该[层]{.term-ref #stage}的三分律 `tri`{.Agda} 比较。为此，成员 `b`{.Agda} 沿首现层的等式传输到 `a`{.Agda} 所在的[层]{.term-ref #stage}中。
<!--ja-->
水準が等しいなら、二つの要素は一つの有限段階にあり、その段階の三分律 `tri`{.Agda} で比べる。このために、要素 `b`{.Agda} を水準の等式に沿って `a`{.Agda} の段階へ輸送する。
<!--/-->

```agda
  byFirstStage ka kb la lb (NatOrder.eq p) = map♯ same
    (StageOrder.tri (stageOrder ka) (a .fst) (b .fst) (la .fst) b∈)
    where
```

<!--en-->
The transport of `b`{.Agda} gives its membership in the finite stage at which `a`{.Agda} first appears.
<!--zh-->
对 `b`{.Agda} 的传输给出它属于 `a`{.Agda} 首次出现的那个有限层。
<!--ja-->
`b`{.Agda} の輸送によって、`a`{.Agda} の水準の段階への所属が得られる。
<!--/-->

```agda
    b∈ : b .fst ∈ᵗ finiteStage ka
    b∈ = subst (λ j → b .fst ∈ᵗ finiteStage j) (sym p) (lb .fst)
```

<!--en-->
The local result of the stage is repackaged into the limit relation. The function `same`{.Agda} takes the three outcomes of the stage's comparison to the three outcomes of the comparison on the limit.
<!--zh-->
该[层]{.term-ref #stage}的局部结果被重新打包为极限层上的关系。函数 `same`{.Agda} 把该[层]{.term-ref #stage}比较的三种结果对应到极限层上比较的三种结果。
<!--ja-->
段階での局所的な結果は、極限段階の関係へ詰め替えられる。関数 `same`{.Agda} は、段階での比較の三つの結果を極限段階での比較の三つの結果に対応させる。
<!--/-->

```agda
    same : Tri ⟨ before ka (a .fst) (b .fst) ⟩ (a .fst ≡ b .fst) ⟨ before ka (b .fst) (a .fst) ⟩
         → Tri (a ≺ b) (a ≡ b) (b ≺ a)
```

<!--en-->
If the set of `a`{.Agda} precedes that of `b`{.Agda} in the stage, the result is the second alternative of `a ≺ b`{.Agda}, with the equation `sym p`{.Agda} in the direction that the definition asks for. If the two sets are equal, `Σ≡Prop`{.Agda} promotes the equality to an equality in `Limit`{.Agda}, because the second component of a point of the limit is a membership proof. If the set of `b`{.Agda} precedes that of `a`{.Agda}, the comparison is first transported along `p`{.Agda} from the stage `ka`{.Agda} to the stage `kb`{.Agda}, and the result is the second alternative of `b ≺ a`{.Agda}.
<!--zh-->
若在该[层]{.term-ref #stage}中 `a`{.Agda} 的集合先于 `b`{.Agda} 的集合，结果就是 `a ≺ b`{.Agda} 的第二种可能，等式 `sym p`{.Agda} 取定义所要求的方向。若两个集合相等，`Σ≡Prop`{.Agda} 把这个相等提升为 `Limit`{.Agda} 中的相等，因为极限层的点的第二分量是成员关系证明。若 `b`{.Agda} 的集合先于 `a`{.Agda} 的集合，则先沿 `p`{.Agda} 把比较从[层]{.term-ref #stage} `ka`{.Agda} 传输到[层]{.term-ref #stage} `kb`{.Agda}，结果是 `b ≺ a`{.Agda} 的第二种可能。
<!--ja-->
段階で `a`{.Agda} の集合が `b`{.Agda} の集合に先行するなら、結果は `a ≺ b`{.Agda} の第二の場合であり、等式 `sym p`{.Agda} は定義の求める向きで与えられる。二つの集合が等しければ、`Σ≡Prop`{.Agda} がその等しさを `Limit`{.Agda} の等しさに持ち上げる。極限の点の第二成分は所属の証明だからである。`b`{.Agda} の集合が `a`{.Agda} の集合に先行するなら、比較をまず `p`{.Agda} に沿って段階 `ka`{.Agda} から段階 `kb`{.Agda} へ輸送し、結果は `b ≺ a`{.Agda} の第二の場合になる。
<!--/-->

```agda
    same (lt h) = lt ∣ ka , kb , la , lb , inr (sym p , h) ∣♯
    same (eq q) = eq (Σ≡Prop (λ z → (z ∈ Lset ω) .fst .snd) q)
    same (gt h) = gt ∣ kb , ka , lb , la , inr (p , subst (λ j → ⟨ before j (b .fst) (a .fst) ⟩) p h) ∣♯
```

<!--en-->
## Well-foundedness of the limit order

The proof of well-foundedness has two nested inductions that are kept apart. The outer one is a strong induction on the first-appearance stage, and it hands down the accessibility of every member with an earlier first-appearance stage. The inner one is the accessibility, inside the finite stage `k`{.Agda}, of the set of the member under consideration, which is available because the stage is finite. A predecessor with an earlier first-appearance stage is handled by the outer hypothesis, and a predecessor with the same first-appearance stage is a predecessor in the stage `k`{.Agda} and is handled by the inner one. The two hypotheses are never compared, and no compatibility between the orders of different stages is used.

**Definition** (`WL`{.Agda}) The module `WL`{.Agda} is the sheafified accessibility for the order `_≺_`{.Agda}.
<!--zh-->
## 极限序的良基性

良基性的证明有两重嵌套的归纳，它们被分开处理。外层是对首现层的强归纳，它把首现层更早的每个成员的可及性传下来。内层是在有限层 `k`{.Agda} 之内，所考察成员的集合的可及性，它之所以可用，是因为该[层]{.term-ref #stage}是有限的。首现层更早的前驱由外层假设处理，首现层相同的前驱是[层]{.term-ref #stage} `k`{.Agda} 中的前驱，由内层处理。两个假设从不互相比较，也不用到不同[层]{.term-ref #stage}的序之间的任何相容性。

**定义** (`WL`{.Agda}) 模块 `WL`{.Agda} 是序 `_≺_`{.Agda} 的层化可及性。
<!--ja-->
## 極限順序の整礎性

整礎性の証明には、分けて扱う二重の入れ子の帰納法がある。外側は水準についての強い帰納法で、より低い水準のすべての要素の到達可能性を渡してくれる。内側は有限段階 `k`{.Agda} の内部での、考えている要素の集合の到達可能性であり、段階が有限だから使える。水準が低い前者は外側の仮定が扱い、水準が同じ前者は段階 `k`{.Agda} の前者であって内側が扱う。二つの仮定は互いに比べられず、異なる段階の順序の間の整合性も使われない。

**定義** (`WL`{.Agda}) モジュール `WL`{.Agda} は順序 `_≺_`{.Agda} の層化された到達可能性である。
<!--/-->

```agda
private module WL = Sheafified _≺_ ℓ
```

<!--en-->
**Lemma** (`accByFirstStage`{.Agda}) Every member with first-appearance stage `k`{.Agda} is accessible for `_≺_`{.Agda}. The proof is a strong induction on `k`{.Agda}, by `WFI.induction`{.Agda} with `<-wellfounded`{.Agda}, in which the step is the local function `outer`{.Agda}.
<!--zh-->
**引理** (`accByFirstStage`{.Agda}) 首现层为 `k`{.Agda} 的每个成员对 `_≺_`{.Agda} 都是可及的。证明是对 `k`{.Agda} 的强归纳，使用配合 `<-wellfounded`{.Agda} 的 `WFI.induction`{.Agda}，其归纳步是局部函数 `outer`{.Agda}。
<!--ja-->
**補題** (`accByFirstStage`{.Agda}) 水準 `k`{.Agda} のどの要素も `_≺_`{.Agda} について到達可能である。証明は `k`{.Agda} についての強い帰納法であり、`<-wellfounded`{.Agda} を伴う `WFI.induction`{.Agda} を用いる。帰納段階は局所関数 `outer`{.Agda} である。
<!--/-->

```agda
accByFirstStage : (k : ℕ) (b : Limit) → IsFirstStage b k → WL.Acc♯ b
accByFirstStage = WFI.induction <-wellfounded outer
  where
```

<!--en-->
**Proof** The motive `Motive k`{.Agda} says that every member with first-appearance stage `k`{.Agda} is accessible. The step receives the hypothesis `ih`{.Agda} for all earlier first-appearance stages, and for a member `b`{.Agda} with first-appearance stage `k`{.Agda} it applies the inner induction `inside`{.Agda} to the point of the stage `k`{.Agda} given by the set of `b`{.Agda}.
<!--zh-->
**证明** 动机 `Motive k`{.Agda} 说首现层为 `k`{.Agda} 的每个成员都是可及的。归纳步接收所有更早首现层的假设 `ih`{.Agda}，对首现层为 `k`{.Agda} 的成员 `b`{.Agda}，它把内层归纳 `inside`{.Agda} 用于由 `b`{.Agda} 的集合给出的[层]{.term-ref #stage} `k`{.Agda} 的点。
<!--ja-->
**証明** 動機 `Motive k`{.Agda} は、水準 `k`{.Agda} のすべての要素が到達可能であることを述べる。帰納段階はより低いすべての水準についての仮定 `ih`{.Agda} を受け取り、水準 `k`{.Agda} の要素 `b`{.Agda} に対しては、`b`{.Agda} の集合が与える段階 `k`{.Agda} の点に内側の帰納法 `inside`{.Agda} を適用する。
<!--/-->

```agda
  Motive : ℕ → Type (ℓ-suc ℓ)
  Motive k = (b : Limit) → IsFirstStage b k → WL.Acc♯ b
  outer : (k : ℕ) → ((m : ℕ) → m < k → Motive m) → Motive k
  outer k ih b lb = inside (b .fst , lb .fst) b lb refl
    where
```

<!--en-->
The module `Ok`{.Agda} collects the order data of the stage `k`{.Agda}, in particular the well-foundedness `Ok.wellFounded`{.Agda} of `Below k`{.Agda}, which comes from the finite search. The module `WP`{.Agda} names the sheafified accessibility for `Below k`{.Agda}.
<!--zh-->
模块 `Ok`{.Agda} 汇集[层]{.term-ref #stage} `k`{.Agda} 的序数据，特别是 `Below k`{.Agda} 的良基性 `Ok.wellFounded`{.Agda}，它来自有限搜索。模块 `WP`{.Agda} 命名 `Below k`{.Agda} 的层化可及性。
<!--ja-->
モジュール `Ok`{.Agda} は段階 `k`{.Agda} の順序のデータ、とくに有限探索から得られる `Below k`{.Agda} の整礎性 `Ok.wellFounded`{.Agda} をまとめる。モジュール `WP`{.Agda} は `Below k`{.Agda} の層化された到達可能性に名前を与える。
<!--/-->

```agda
    module Ok = Ordered k (stageOrder k)
    module WP = Sheafified (Below k) ℓ
```

<!--en-->
**Definition** (`Z`{.Agda}) The inner induction proves, for each point `u`{.Agda} of the stage `k`{.Agda}, the property `Z u`{.Agda}: every member `c`{.Agda} with first-appearance stage `k`{.Agda} whose set is the set of `u`{.Agda} is accessible. It is a proposition, because accessibility is.
<!--zh-->
**定义** (`Z`{.Agda}) 内层归纳对[层]{.term-ref #stage} `k`{.Agda} 的每个点 `u`{.Agda} 证明性质 `Z u`{.Agda}：首现层为 `k`{.Agda} 且集合就是 `u`{.Agda} 的集合的每个成员 `c`{.Agda} 都是可及的。它是命题，因为可及性是命题。
<!--ja-->
**定義** (`Z`{.Agda}) 内側の帰納法は、段階 `k`{.Agda} の各点 `u`{.Agda} について性質 `Z u`{.Agda} を証明する。すなわち、水準が `k`{.Agda} で集合が `u`{.Agda} の集合であるすべての要素 `c`{.Agda} が到達可能である。到達可能性が命題なので、これは命題である。
<!--/-->

```agda
    Z : Point k → hProp (ℓ-suc ℓ)
    Z u = ((c : Limit) → IsFirstStage c k → c .fst ≡ u .fst → WL.Acc♯ c)
        , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WL.isPropAcc♯
```

<!--en-->
**Fact** (`nZ`{.Agda}) The property `Z u`{.Agda} is null, which the sheafified induction requires. Given an irrefutable proposition and a proof of `Z u`{.Agda} under it, one applies the nullness `W.nullAcc♯`{.Agda} of accessibility at each member `c`{.Agda}.
<!--zh-->
**事实** (`nZ`{.Agda}) 性质 `Z u`{.Agda} 是零化的，这是层化归纳所要求的。给定一个不可反驳命题和它之下的 `Z u`{.Agda} 的证明，只需在每个成员 `c`{.Agda} 处应用可及性的零化性 `W.nullAcc♯`{.Agda}。
<!--ja-->
**事実** (`nZ`{.Agda}) 性質 `Z u`{.Agda} は零化命題であり、層化された帰納法がこれを要求する。反論不能な命題とその下での `Z u`{.Agda} の証明が与えられたとき、各要素 `c`{.Agda} で到達可能性の零化性 `W.nullAcc♯`{.Agda} を適用すればよい。
<!--/-->

```agda
    nZ : (u : Point k) → isNull ℓ (Z u)
    nZ u P d f c lc e = WL.nullAcc♯ c P d λ p → f p c lc e
```

<!--en-->
**Lemma** (`step`{.Agda}) The inductive step assumes `Z v`{.Agda} for every point `v`{.Agda} below `u`{.Agda}, and proves `Z u`{.Agda}.
<!--zh-->
**引理** (`step`{.Agda}) 归纳步假设对 `u`{.Agda} 之下的每个点 `v`{.Agda} 有 `Z v`{.Agda}，并证明 `Z u`{.Agda}。
<!--ja-->
**補題** (`step`{.Agda}) 帰納段階は、`u`{.Agda} より下のすべての点 `v`{.Agda} について `Z v`{.Agda} を仮定し、`Z u`{.Agda} を証明する。
<!--/-->

```agda
    step : (u : Point k) → ((v : Point k) → Below k v u → ⟨ Z v ⟩) → ⟨ Z u ⟩
```

<!--en-->
**Proof** Let `c`{.Agda} have first-appearance stage `k`{.Agda} and the set of `u`{.Agda}. To make `c`{.Agda} accessible by `W.acc`{.Agda}, take a predecessor `d`{.Agda} with `d ≺ c`{.Agda} and show that `d`{.Agda} is accessible. The goal `W.Acc♯ d`{.Agda} is null, so `rec♯`{.Agda} unpacks the sheaf existential `d ≺ c`{.Agda} into the first-appearance stage `kd`{.Agda} of `d`{.Agda} and a comparison. The first-appearance stage of `c`{.Agda} recorded there equals `k`{.Agda} by `firstStage-unique`{.Agda}, and `subst2`{.Agda} moves the comparison to the first-appearance stage `k`{.Agda}.
<!--zh-->
**证明** 设 `c`{.Agda} 的首现层为 `k`{.Agda}，集合是 `u`{.Agda} 的集合。要经 `W.acc`{.Agda} 使 `c`{.Agda} 可及，取前驱 `d`{.Agda} 满足 `d ≺ c`{.Agda}，并证明 `d`{.Agda} 可及。目标 `W.Acc♯ d`{.Agda} 是零化的，所以 `rec♯`{.Agda} 把层化存在量化 `d ≺ c`{.Agda} 拆成 `d`{.Agda} 的首现层 `kd`{.Agda} 和一个比较。那里记录的 `c`{.Agda} 的首现层由 `firstStage-unique`{.Agda} 等于 `k`{.Agda}，`subst2`{.Agda} 把比较移到首现层 `k`{.Agda} 处。
<!--ja-->
**証明** `c`{.Agda} の水準が `k`{.Agda} で、集合が `u`{.Agda} の集合であるとする。`W.acc`{.Agda} によって `c`{.Agda} を到達可能にするために、`d ≺ c`{.Agda} を満たす前者 `d`{.Agda} をとり、`d`{.Agda} が到達可能であることを示す。ゴール `W.Acc♯ d`{.Agda} は零化命題なので、`rec♯`{.Agda} が層化存在量化 `d ≺ c`{.Agda} を、`d`{.Agda} の水準 `kd`{.Agda} と比較に開く。そこに記録された `c`{.Agda} の水準は `firstStage-unique`{.Agda} によって `k`{.Agda} に等しく、`subst2`{.Agda} が比較を水準 `k`{.Agda} へ動かす。
<!--/-->

```agda
    step u ihu c lc e = WL.acc λ d d≺c → rec♯ (WL.Acc♯ d , WL.isPropAcc♯) (WL.nullAcc♯ d)
      (λ t → descend d (t .fst) (t .snd .snd .fst)
               (subst2 (LimitLt d c) refl (firstStage-unique c (t .snd .snd .snd .fst) lc) (t .snd .snd .snd .snd)))
      d≺c
      where
```

<!--en-->
The local function `descend`{.Agda} treats the two alternatives of the comparison. If the first-appearance stage `kd`{.Agda} of `d`{.Agda} is below `k`{.Agda}, the outer hypothesis `ih`{.Agda} gives the accessibility of `d`{.Agda} directly.
<!--zh-->
局部函数 `descend`{.Agda} 处理比较的两种可能。若 `d`{.Agda} 的首现层 `kd`{.Agda} 低于 `k`{.Agda}，则外层假设 `ih`{.Agda} 直接给出 `d`{.Agda} 的可及性。
<!--ja-->
局所関数 `descend`{.Agda} は比較の二つの場合を扱う。`d`{.Agda} の水準 `kd`{.Agda} が `k`{.Agda} より低ければ、外側の仮定 `ih`{.Agda} が `d`{.Agda} の到達可能性を直接与える。
<!--/-->

```agda
      descend : (d : Limit) (kd : ℕ) → IsFirstStage d kd → LimitLt d c kd k → WL.Acc♯ d
      descend d kd ld (inl h) = ih kd (lower h) d ld
```

<!--en-->
If the first-appearance stages are equal, then `d`{.Agda} lies in the stage `k`{.Agda}, and its set is below the set of `c`{.Agda} for `before k`{.Agda}. Since the set of `c`{.Agda} is the set of `u`{.Agda}, the point of `d`{.Agda} is below `u`{.Agda}, and the inner hypothesis `ihu`{.Agda} gives the accessibility of `d`{.Agda}. The equations only align the endpoints with the fixed stage `k`{.Agda}.
<!--zh-->
若首现层相等，则 `d`{.Agda} 位于[层]{.term-ref #stage} `k`{.Agda}，它的集合按 `before k`{.Agda} 在 `c`{.Agda} 的集合之下。因为 `c`{.Agda} 的集合就是 `u`{.Agda} 的集合，`d`{.Agda} 的点在 `u`{.Agda} 之下，内层假设 `ihu`{.Agda} 便给出 `d`{.Agda} 的可及性。这些等式只是把两个端点对齐到固定的[层]{.term-ref #stage} `k`{.Agda}。
<!--ja-->
水準が等しければ、`d`{.Agda} は段階 `k`{.Agda} にあり、その集合は `before k`{.Agda} に関して `c`{.Agda} の集合より下にある。`c`{.Agda} の集合は `u`{.Agda} の集合なので、`d`{.Agda} の点は `u`{.Agda} より下にあり、内側の仮定 `ihu`{.Agda} が `d`{.Agda} の到達可能性を与える。等式は、両端を固定した段階 `k`{.Agda} にそろえるだけである。
<!--/-->

```agda
      descend d kd ld (inr (q , h)) =
        ihu (d .fst , subst (λ j → d .fst ∈ᵗ finiteStage j) (sym q) (ld .fst))
            (subst (λ v → ⟨ before k (d .fst) v ⟩) e
              (subst (λ j → ⟨ before j (d .fst) (c .fst) ⟩) (sym q) h))
            d (subst (IsFirstStage d) (sym q) ld) refl
```

<!--en-->
The inner induction is the sheafified induction principle of the order `Below k`{.Agda}. Its inputs are the well-foundedness `Ok.wellFounded`{.Agda} of the stage, the property `Z`{.Agda} with its nullness `nZ`{.Agda}, and the step. It proves `Z u`{.Agda} for every point `u`{.Agda}, and in particular for the point of `b`{.Agda}.
<!--zh-->
内层归纳是序 `Below k`{.Agda} 的层化归纳原理。它的输入是该[层]{.term-ref #stage}的良基性 `Ok.wellFounded`{.Agda}、性质 `Z`{.Agda} 及其零化性 `nZ`{.Agda}，以及归纳步。它对每个点 `u`{.Agda} 证明 `Z u`{.Agda}，特别地，对 `b`{.Agda} 的点也成立。
<!--ja-->
内側の帰納法は、順序 `Below k`{.Agda} の層化された帰納法の原理である。入力は段階の整礎性 `Ok.wellFounded`{.Agda}、性質 `Z`{.Agda} とその零化性 `nZ`{.Agda}、そして帰納段階である。これはすべての点 `u`{.Agda} について、とくに `b`{.Agda} の点について `Z u`{.Agda} を証明する。
<!--/-->

```agda
    inside : (u : Point k) → ⟨ Z u ⟩
    inside = Sheafified.induction (Below k) ℓ Ok.wellFounded Z nZ step
```

<!--en-->
**Theorem** (`limit-wf`{.Agda}) The order `_≺_`{.Agda} is well-founded in the sheafified sense. Every member has a first-appearance stage, in the sheaf existential, by `firstStageExists`{.Agda}, and the goal `WL.Acc♯ a`{.Agda} is null, so `rec♯`{.Agda} eliminates the existential and `accByFirstStage`{.Agda} gives the accessibility.
<!--zh-->
**定理** (`limit-wf`{.Agda}) 序 `_≺_`{.Agda} 在层化的意义下是良基的。由 `firstStageExists`{.Agda}，每个成员在层化存在量化之中都有首现层，目标 `WL.Acc♯ a`{.Agda} 是零化的，所以 `rec♯`{.Agda} 消去这个存在量化，`accByFirstStage`{.Agda} 给出可及性。
<!--ja-->
**定理** (`limit-wf`{.Agda}) 順序 `_≺_`{.Agda} は層化された意味で整礎である。`firstStageExists`{.Agda} により、どの要素も層化存在量化の中で水準をもち、ゴール `WL.Acc♯ a`{.Agda} は零化命題なので、`rec♯`{.Agda} がその存在量化を除去し、`accByFirstStage`{.Agda} が到達可能性を与える。
<!--/-->

```agda
limit-wf : WL.WellFounded♯
limit-wf a = rec♯ (WL.Acc♯ a , WL.isPropAcc♯) (WL.nullAcc♯ a)
  (λ t → accByFirstStage (t .fst) a (t .snd)) (firstStageExists a)
```

<!--en-->
**Theorem** (`limitOrder`{.Agda}) The order `_≺_`{.Agda} is a strict well-order on the members of `Lset ω`{.Agda}, as a record `SWO♯`{.Agda}. The first fields are the relation and its trichotomy, which is `limit-tri`{.Agda}.
<!--zh-->
**定理** (`limitOrder`{.Agda}) 序 `_≺_`{.Agda} 是 `Lset ω`{.Agda} 的成员上的严格良序，作为记录 `SWO♯`{.Agda}。前两个字段是关系及其三分律，即 `limit-tri`{.Agda}。
<!--ja-->
**定理** (`limitOrder`{.Agda}) 順序 `_≺_`{.Agda} は `Lset ω`{.Agda} の要素上の狭義整列順序であり、レコード `SWO♯`{.Agda} として与えられる。最初のフィールドは関係とその三分律、すなわち `limit-tri`{.Agda} である。
<!--/-->

```agda
limitOrder : SWO♯ Limit
limitOrder = record
  { _<∙_   = _≺_
  ; tri∙   = limit-tri
```

<!--en-->
The remaining three fields are the order laws: irreflexivity is `limit-irrefl`{.Agda}, transitivity is `limit-trans`{.Agda}, and well-foundedness is `limit-wf`{.Agda}. First-appearance stages are the primary key, and elements with the same first-appearance stage are compared by the order of that finite stage. Since the record is a `SWO♯`{.Agda}, least elements of inhabited properties on the limit stage can be selected from it.
<!--zh-->
其余三个字段是序定律：非自反性是 `limit-irrefl`{.Agda}，传递性是 `limit-trans`{.Agda}，良基性是 `limit-wf`{.Agda}。首现层是主键，首现层相同的元素按该有限层的序比较。因为这个记录是 `SWO♯`{.Agda}，极限层上有居的性质的最小元可以由它选出。
<!--ja-->
残りの三つのフィールドは順序の法則であり、非反射性は `limit-irrefl`{.Agda}、推移性は `limit-trans`{.Agda}、整礎性は `limit-wf`{.Agda} である。水準が第一の鍵であり、水準が同じ要素は、その有限段階の順序で比べる。このレコードは `SWO♯`{.Agda} なので、極限段階上の居住された性質の最小要素をここから選べる。
<!--/-->

```agda
  ; irr∙   = limit-irrefl
  ; trans∙ = limit-trans
  ; wf∙    = limit-wf }
```

<!--en-->
## Recap

Tallies climb through the definable power sets, support the well-founded order of the earliest disagreement at every numeral stage, and culminate in `limitOrder`{.Agda} on `Lset ω`{.Agda}. The tally `Tally`{.Agda} is all the finiteness the chapter owns: a finite list that covers a stage, with no injectivity and no decidable equality. The function `powerTally`{.Agda} carries a tally from a stage to its definable power set, by enumerating the masks over the list, and `stageOrder`{.Agda} runs this step along the numerals, so every finite stage has a tally and an order.

The relation `precedes`{.Agda} compares two subsets at the earliest point of disagreement. It is irreflexive without hypotheses, transitive by comparing two witnesses, and trichotomous by classical case distinctions inside the sheaf existential, together with the least elements of the base order. Well-foundedness does not follow from the definition of the comparison alone, as the descending chain of subsets of the natural numbers shows. Here it comes from the tally, through the module `Search`{.Agda}. Classical reasoning entered only at null goals and only for propositions with small copies, in `decisions`{.Agda}, in `precedes-tri`{.Agda} and in `leastExistsˢ`{.Agda}, so it cost no assumption, and none of the statements mentions excluded middle. Well-foundedness on a finite stage is a counting argument.

Finally `limitOrder`{.Agda} is a strict well-order on the members of `Lset ω`{.Agda}. The first-appearance stage is the primary key, and the order of that finite stage is the secondary one.
<!--zh-->
## 小结

清单沿着可定义幂集向上攀升，在每个数码[层]{.term-ref #stage}上支撑最早分歧所定的良基序，最终在 `Lset ω`{.Agda} 上得到 `limitOrder`{.Agda}。清单 `Tally`{.Agda} 是本章拥有的全部有限性：一份覆盖某[层]{.term-ref #stage}的有限列表，不要求单射，也不要求相等可判定。函数 `powerTally`{.Agda} 通过枚举清单上的掩码，把清单从一个[层]{.term-ref #stage}带到它的可定义幂集，`stageOrder`{.Agda} 沿数码运行这一步，于是每个有限层都有清单和序。

关系 `precedes`{.Agda} 在最早的分歧点比较两个子集。它无需假设就是非自反的，通过比较两个见证而传递，通过层化存在量化之内的经典分情形，连同基序的最小元而三歧。良基性不能仅由比较的定义得出，自然数子集的下降链说明了这一点。在这里，它通过模块 `Search`{.Agda} 来自清单。经典推理只在零化的目标处、只对有小副本的命题进入，出现在 `decisions`{.Agda}、`precedes-tri`{.Agda} 和 `leastExistsˢ`{.Agda} 中，因此不花费任何假设，所有陈述都没有提到排中律。有限层上的良基性是一个计数论证。

最后，`limitOrder`{.Agda} 是 `Lset ω`{.Agda} 的成员上的严格良序。首现层是主键，该有限层的序是次键。
<!--ja-->
## まとめ

tally は可定義冪集合を通って上へ進み、各数項段階で最初の相違による整礎な順序を支え、`Lset ω`{.Agda} 上の `limitOrder`{.Agda} に至る。tally `Tally`{.Agda} は本章が持つ有限性のすべてであり、段階を覆う有限の一覧で、単射性も決定可能な等しさも要求しない。関数 `powerTally`{.Agda} は一覧の上のマスクを列挙して tally を段階からその可定義冪集合へ運び、`stageOrder`{.Agda} はこの歩みを数項に沿って走らせるので、どの有限段階も tally と順序をもつ。

関係 `precedes`{.Agda} は二つの部分集合を最初の相違で比べる。仮定なしに非反射的であり、二つの証人を比べることで推移的であり、層化存在量化の内部での古典的な場合分けと基底の順序の最小要素によって三分的である。整礎性は比較の定義だけからは従わず、自然数の部分集合の降下列がそれを示している。ここではモジュール `Search`{.Agda} を通じて tally から得られる。古典的推論が入ったのは零化命題であるゴールで、しかも小さな複製をもつ命題についてだけであり、`decisions`{.Agda}、`precedes-tri`{.Agda}、`leastExistsˢ`{.Agda} に現れる。したがって仮定は何も消費せず、どの主張も排中律に言及しない。有限段階上の整礎性は計数による議論である。

最後に、`limitOrder`{.Agda} は `Lset ω`{.Agda} の要素上の狭義整列順序である。水準が第一の鍵であり、その水準での有限段階の順序が第二の鍵である。
<!--/-->
