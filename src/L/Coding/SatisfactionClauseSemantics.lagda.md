```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Semantics of the satisfaction clauses
<!--zh-->
# 满足子句的语义
<!--ja-->
# 充足の各節の意味論
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
```

<!--en-->
This chapter reads each constructor clause of the satisfaction table as an exact extensional condition on a candidate value set, and proves a bridge for each constructor showing that the recursively defined set `Sat`{.Agda} meets that condition. These bridges turn the clauses into steps of the semantic recursion; they do not by themselves show that a whole table is a function. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章把满足关系表的每条构造子子句读作对候选取值集的精确外延条件，并对每种构造子证明一条桥接引理，说明递归定义的集合 `Sat`{.Agda} 满足该条件。这些桥接引理把各条子句变成语义递归中的一步；它们本身并不说明整张表是一个函数。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は、充足関係表の各構成子の節を、候補の値の集合に対する正確な外延的条件として読み、各構成子について、再帰的に定義された集合 `Sat`{.Agda} がその条件を満たすことを示す橋渡しを証明する。これらの橋渡しは節を意味論的再帰の一段階にするが、それだけでは表全体が関数であることは示されない。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SatisfactionClauseSemantics {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; Term; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ⊤̇; ⊥̇; ∃̇_; ∀̇_; ∃̇∈; ∀̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; PathΩ )
open import V.Constructions {ℓ} Ω♯r using ( #_; sucV )
open import V.Coding {ℓ} Ω♯r using ( pr; pr-inj; #-inj′ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; _⊨_ )
open import L.Coding.Environment {ℓ} Ω♯r using ( env; lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} ds Ω♯r using ( envSet )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; container )
open import L.Coding.Expressions {ℓ} Ω♯r using
  ( sucAtL; consAtL; i0; i1; i2; i3; i4; i5; i6; i8; i9; i11; sh )
open import L.Axioms.Basic {ℓ} Ω♯r using ( extensionalL )
open import L.Coding.Quantification {ℓ} Ω♯r using
  ( i12; i14; i16; i17; i19; pr-out; pr-in; down; sndS; suc-out; suc-in; sndEx; sndAll; bothEx; sndEx-out; sndAll-in; bothEx-out; bothAll-in; fillSnd; fillBoth; useSnd; useBoth )
open import L.Coding.CodeDomain {ℓ} Ω♯r using ( Tags )
open import L.Coding.CodeAlphabet {ℓ} Ω♯r using ( module Alphabet )
open import L.Coding.SatisfactionClauses {ℓ} Ω♯r
  using ( extB; fstAll; subAt; subSucAt; tmIs; module Rel; module Clause )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
open import L.Coding.Satisfaction {ℓ} ds Ω♯r using ( Sat; Sat-mem; cond )
open import L.Coding.SatisfactionBridge {ℓ} ds Ω♯r using ( asConst )
import L.Coding.SatisfactionBridge {ℓ} ds Ω♯r as Semantic
```

<!--en-->
## Reading satisfied formulas

The table formula of the chapter on describing the satisfaction table is a formula over the constructible carrier `S`{.Agda}, and a formula is useful only through what its satisfaction says about sets. Here that statement hides behind several layers of bounded quantifiers over pair containers. This chapter proves, for each piece of the formula, a pair of readers. An outward reader, named with the suffix `-out`, turns satisfaction of the piece into a statement about the underlying sets of the elements involved. An inward reader, named with `-in`, rebuilds satisfaction from such a statement. Satisfaction is a truth value of `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} and its underlying type is `⟨ δ ⊨ φ ⟩♯`{.Agda}, so a reader is a function between that type and a type about sets. The second half of the chapter uses the readers to show that the sets of the semantic recursion satisfy the extensional condition of each constructor clause.

Two facts about the natural numbers are needed to tell the tags 0 and 1 of term codes apart: `znots`{.Agda} and `snotz`{.Agda} say that zero is not a successor and a successor is not zero.
<!--zh-->
## 读取被满足的公式

描述满足关系表那一章的表公式是可构造载体 `S`{.Agda} 上的公式，而公式的用处只在于它的满足关系对集合说了什么。这里，这个陈述藏在若干重以有序对容器为对象的有界量词后面。本章对公式的每个部分证明一对读取引理。以 `-out` 为后缀的外向读取，把该部分的被满足转成关于所涉元素的[底层]{.gloss}集合的陈述；以 `-in` 为后缀的内向读取，则由这样的陈述重建被满足。满足关系是 `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} 的真值，它的底层类型是 `⟨ δ ⊨ φ ⟩♯`{.Agda}，所以读取引理是这个类型与一个关于集合的类型之间的函数。本章后半部分用这些读取引理证明：语义递归所给出的集合满足每条构造子子句的外延条件。

要区分词项码的标签 0 与 1，需要自然数的两条事实：`znots`{.Agda} 与 `snotz`{.Agda} 分别说零不是后继、后继不是零。
<!--ja-->
## 充足される論理式を読む

充足関係表を記述する章の表の論理式は構成可能な台 `S`{.Agda} 上の論理式であり、論理式が役に立つのは、その充足が集合について何を述べるかを通してだけである。ここではその主張が、対の容器を走る有界量化子の何重もの奥に隠れている。本章は論理式の各部分について一対の読み取り補題を証明する。接尾辞 `-out` をもつ外向きの読み取りは、その部分の充足を、関わる要素の基礎となる集合についての主張に変える。接尾辞 `-in` をもつ内向きの読み取りは、そのような主張から充足を作り直す。充足関係は `hProp♯ ℓ (ℓ-suc ℓ)`{.Agda} の真理値でその基礎型は `⟨ δ ⊨ φ ⟩♯`{.Agda} なので、読み取り補題はこの型と集合についての型との間の関数である。章の後半では、これらの読み取り補題を用いて、意味論的再帰の与える集合が各構成子の節の外延的条件を満たすことを示す。

項の符号のタグ 0 と 1 を区別するために、自然数についての二つの事実が必要である。`znots`{.Agda} と `snotz`{.Agda} は、零は後者でなく、後者は零でないことを述べる。
<!--/-->

```agda
open import Cubical.Data.Nat using ( znots; snotz )
```

<!--en-->
The elements of `S`{.Agda} are sets of the hierarchy with a proof of constructibility, and `x ∈ᵗ X`{.Agda} is the underlying type of membership in the hierarchy. A formula speaks of elements of `S`{.Agda}, whereas the facts it expresses are about their underlying sets `x .fst`{.Agda}, so every reader ends with a statement about projected sets.
<!--zh-->
`S`{.Agda} 的元素是[层级]{.term-ref #hierarchy}中的集合连同可构造性的证明，`x ∈ᵗ X`{.Agda} 是[层级]{.term-ref #hierarchy}中成员关系的底层类型。公式谈论 `S`{.Agda} 的元素，而它所表达的事实是关于元素的[底层]{.gloss}集合 `x .fst`{.Agda} 的，所以每个读取引理都以关于投影后集合的陈述结束。
<!--ja-->
`S`{.Agda} の要素は構成可能性の証明を伴う階層の集合であり、`x ∈ᵗ X`{.Agda} は階層での帰属関係の基礎型である。論理式は `S`{.Agda} の要素について語るが、それが表す事実は基礎となる集合 `x .fst`{.Agda} についてのものなので、どの読み取り補題も射影された集合についての主張で終わる。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<!--en-->
Satisfaction in the constructible universe is the generic semantics instantiated at the transitive class of constructible sets. Its judgment, written `_⊨_`{.Agda}, is the shared one, imported from `L.Constructible`{.Agda}. The connectives on truth values, such as `_∧̃_`{.Agda}, come from `Connectives`{.Agda}.
<!--zh-->
可构造宇宙中的满足关系，是在可构造集合的传递类上实例化的泛型语义。它的判断写作 `_⊨_`{.Agda}，是共用的那个，从 `L.Constructible`{.Agda} 导入。真值上的联结词，例如 `_∧̃_`{.Agda}，取自 `Connectives`{.Agda}。
<!--ja-->
構成可能宇宙での充足関係は、構成可能集合の推移的クラスで具体化した汎用の意味論である。その判断は `_⊨_`{.Agda} と書き、共有のものを `L.Constructible`{.Agda} から取り込む。真理値の上の結合子、たとえば `_∧̃_`{.Agda} は `Connectives`{.Agda} による。
<!--/-->

```agda
open Connectives {ℓ}
```

<!--en-->
Several readers continue one [sheaf existential]{.term-ref #sheaf-existential} into another. The private helper `rec∥`{.Agda} packages `bind♯`{.Agda} for this purpose: a function that produces a sheaf existential of `Y`{.Agda} from each `X`{.Agda} maps a sheaf existential of `X`{.Agda} to one of `Y`{.Agda}. The target need not be a truth value, because the result is again a sheaf existential.
<!--zh-->
有些读取引理要把一个[层化存在量化]{.term-ref #sheaf-existential}接续到另一个上。私有的辅助函数 `rec∥`{.Agda} 为此包装了 `bind♯`{.Agda}：若有一个函数从每个 `X`{.Agda} 产生 `Y`{.Agda} 的层化存在量化，它就把 `X`{.Agda} 的层化存在量化映成 `Y`{.Agda} 的层化存在量化。目标不必是真值，因为结果仍是层化存在量化。
<!--ja-->
いくつかの読み取り補題は、一つの[層化存在量化]{.term-ref #sheaf-existential}を別のものへ継続する。内部の補助関数 `rec∥`{.Agda} はこの目的で `bind♯`{.Agda} を包む。各 `X`{.Agda} から `Y`{.Agda} の層化存在量化を作る関数があれば、`X`{.Agda} の層化存在量化を `Y`{.Agda} のものへ写す。結果が再び層化存在量化なので、行き先が真理値である必要はない。
<!--/-->

```agda
private
  rec∥ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy}
       → (X → ∥ Y ∥♯[ ℓ ]) → ∥ X ∥♯[ ℓ ] → ∥ Y ∥♯[ ℓ ]
  rec∥ f t = bind♯ t f
```

<!--en-->
**Definition** (`ExtFact`{.Agda}) For sets `y`{.Agda} and `F`{.Agda} and a predicate `P`{.Agda} on `S`{.Agda}, the type `ExtFact y F P`{.Agda} says that `y`{.Agda} is the part of `F`{.Agda} cut out by `P`{.Agda}: every member of `y`{.Agda} lies in `F`{.Agda} and satisfies `P`{.Agda}, and every member of `F`{.Agda} that satisfies `P`{.Agda} lies in `y`{.Agda}. It is the statement about sets that corresponds to the formula `extB`{.Agda}.
<!--zh-->
**定义** (`ExtFact`{.Agda}) 对集合 `y`{.Agda} 与 `F`{.Agda} 以及 `S`{.Agda} 上的谓词 `P`{.Agda}，类型 `ExtFact y F P`{.Agda} 说 `y`{.Agda} 是 `F`{.Agda} 中由 `P`{.Agda} 截出的部分：`y`{.Agda} 的每个元素都属于 `F`{.Agda} 且满足 `P`{.Agda}，`F`{.Agda} 中每个满足 `P`{.Agda} 的元素都属于 `y`{.Agda}。它是与公式 `extB`{.Agda} 相对应的关于集合的陈述。
<!--ja-->
**定義** (`ExtFact`{.Agda}) 集合 `y`{.Agda}、`F`{.Agda} と `S`{.Agda} 上の述語 `P`{.Agda} に対し、型 `ExtFact y F P`{.Agda} は `y`{.Agda} がちょうど `F`{.Agda} のうち `P`{.Agda} で切り出される部分であることを述べる。すなわち、`y`{.Agda} のすべての要素は `F`{.Agda} に属して `P`{.Agda} を満たし、`F`{.Agda} の要素で `P`{.Agda} を満たすものはすべて `y`{.Agda} に属する。これは論理式 `extB`{.Agda} に対応する、集合についての主張である。
<!--/-->

```agda
ExtFact : (y F : V♯) (P : S → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
ExtFact y F P = ((z : S) → z .fst ∈ᵗ y → z .fst ∈ᵗ F × P z)
              × ((z : S) → z .fst ∈ᵗ F → P z → z .fst ∈ᵗ y)
```

<!--en-->
The formula `extB y F φ`{.Agda} is a conjunction of two bounded universal statements. Satisfaction of a conjunction is a pair, and satisfaction of a bounded universal statement is a function over the members of the bound, so satisfaction of `extB`{.Agda} is already an extensional fact, with `P z`{.Agda} the satisfaction of `φ`{.Agda} at `z ∷ δ`{.Agda}. The module below fixes the positions `y`{.Agda} and `F`{.Agda}, the formula `φ`{.Agda} and the environment `δ`{.Agda}.
<!--zh-->
公式 `extB y F φ`{.Agda} 是两个有界全称陈述的合取。合取的被满足是一个序对，有界全称陈述的被满足是定义在界集元素上的函数，所以 `extB`{.Agda} 的被满足本身就是外延事实，其中 `P z`{.Agda} 是 `φ`{.Agda} 在 `z ∷ δ`{.Agda} 处的被满足。下面的模块固定位置 `y`{.Agda} 与 `F`{.Agda}、公式 `φ`{.Agda} 和环境 `δ`{.Agda}。
<!--ja-->
論理式 `extB y F φ`{.Agda} は二つの有界全称的主張の連言である。連言の充足は対であり、有界全称的主張の充足は上限の要素の上の関数なので、`extB`{.Agda} の充足はそのまま外延的事実であり、`P z`{.Agda} は `φ`{.Agda} の `z ∷ δ`{.Agda} での充足である。次のモジュールは位置 `y`{.Agda} と `F`{.Agda}、論理式 `φ`{.Agda}、環境 `δ`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (y F : Fin j) (φ : Formula S (1 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`extB-out`{.Agda} `extB-in`{.Agda})

- `extB-out`{.Agda} Satisfaction of `extB y F φ`{.Agda} gives the extensional fact for the sets at the positions `y`{.Agda} and `F`{.Agda}.
- `extB-in`{.Agda} The extensional fact gives satisfaction of `extB y F φ`{.Agda}.

Both readers are the identity, since satisfaction unfolds definitionally to the fact.
<!--zh-->
**构造** (`extB-out`{.Agda} `extB-in`{.Agda})

- `extB-out`{.Agda} `extB y F φ`{.Agda} 的被满足给出位置 `y`{.Agda} 与 `F`{.Agda} 处集合的外延事实。
- `extB-in`{.Agda} 外延事实给出 `extB y F φ`{.Agda} 的被满足。

两个读取引理都是恒等函数，因为被满足按定义就展开为这个事实。
<!--ja-->
**構成** (`extB-out`{.Agda} `extB-in`{.Agda})

- `extB-out`{.Agda} `extB y F φ`{.Agda} の充足は、位置 `y`{.Agda} と `F`{.Agda} の集合についての外延的事実を与える。
- `extB-in`{.Agda} 外延的事実は `extB y F φ`{.Agda} の充足を与える。

どちらの読み取り補題も恒等関数である。充足が定義によってこの事実に展開されるからである。
<!--/-->

```agda
  extB-out : ⟨ δ ⊨ extB y F φ ⟩♯ → ExtFact ((lookup y δ) .fst) ((lookup F δ) .fst) (λ z → ⟨ (z ∷ δ) ⊨ φ ⟩♯)
  extB-out h = h
  extB-in : ExtFact ((lookup y δ) .fst) ((lookup F δ) .fst) (λ z → ⟨ (z ∷ δ) ⊨ φ ⟩♯) → ⟨ δ ⊨ extB y F φ ⟩♯
  extB-in h = h
```

</div>
</details>

<!--en-->
**Lemma** (`ext-unique`{.Agda}) Two elements of `S`{.Agda} that satisfy the same extensional fact over the same `F`{.Agda} and `P`{.Agda} have the same underlying set. This identifies a value computed by the semantic recursion with a value found in a table.
<!--zh-->
**引理** (`ext-unique`{.Agda}) 对同一个 `F`{.Agda} 与 `P`{.Agda} 满足同一外延事实的 `S`{.Agda} 的两个元素，具有相同的[底层]{.gloss}集合。这样，语义递归算出的值就与表中找到的值等同起来。
<!--ja-->
**補題** (`ext-unique`{.Agda}) 同じ `F`{.Agda} と `P`{.Agda} について同じ外延的事実を満たす `S`{.Agda} の二つの要素は、同じ基礎となる集合をもつ。こうして、意味論的再帰が計算する値は表で見つかる値と同一視される。
<!--/-->

```agda
ext-unique : (y y' F : S) (P : S → Type (ℓ-suc ℓ))
           → ExtFact (y .fst) (F .fst) P → ExtFact (y' .fst) (F .fst) P → y .fst ≡ y' .fst
```

<!--en-->
**Proof** By extensionality of the constructible universe, `extensionalL`{.Agda}, it suffices to show for each `z`{.Agda} that membership in `y`{.Agda} and in `y'`{.Agda} are equal truth values, and `hProp♯≡`{.Agda} reduces this to an implication in each direction. A member of `y`{.Agda} lies in `F`{.Agda} and satisfies `P`{.Agda} by the first half of the fact for `y`{.Agda}, and then lies in `y'`{.Agda} by the second half of the fact for `y'`{.Agda}. The other direction is the same with the roles exchanged. The equality of elements of `S`{.Agda} is finally projected to their underlying sets by `cong`{.Agda}.
<!--zh-->
**证明** 由可构造宇宙的外延性 `extensionalL`{.Agda}，只需对每个 `z`{.Agda} 证明属于 `y`{.Agda} 与属于 `y'`{.Agda} 是相等的真值，而 `hProp♯≡`{.Agda} 把这归结为两个方向上各一个蕴涵。`y`{.Agda} 的元素由关于 `y`{.Agda} 的事实的前一半属于 `F`{.Agda} 且满足 `P`{.Agda}，再由关于 `y'`{.Agda} 的事实的后一半属于 `y'`{.Agda}。另一个方向相同，只是两者的角色互换。最后用 `cong`{.Agda} 把 `S`{.Agda} 的元素的相等投影到它们的[底层]{.gloss}集合上。
<!--ja-->
**証明** 構成可能宇宙の外延性 `extensionalL`{.Agda} により、各 `z`{.Agda} について `y`{.Agda} への所属と `y'`{.Agda} への所属が等しい真理値であることを示せば足りる。`hProp♯≡`{.Agda} はこれを各向きの含意に帰着させる。`y`{.Agda} の要素は、`y`{.Agda} についての事実の前半によって `F`{.Agda} に属して `P`{.Agda} を満たし、`y'`{.Agda} についての事実の後半によって `y'`{.Agda} に属する。逆向きも役割を入れ替えて同様である。最後に `cong`{.Agda} で `S`{.Agda} の要素の等式を基礎となる集合の等式へ射影する。
<!--/-->

```agda
ext-unique y y' F P (o1 , i1') (o2 , i2') =
  cong (λ p → p .fst) (extensionalL {a = y} {b = y'} (λ z → hProp♯≡
    (λ hz → i2' z (o1 z hz .fst) (o1 z hz .snd))
    (λ hz → i1' z (o2 z hz .fst) (o2 z hz .snd))))
```

<!--en-->
## Reading the lookups

The lookups `subAt`{.Agda} and `subSucAt`{.Agda} read the value of a subformula from the table. Their readers have a common setting: a position `T`{.Agda} of the table, a position `ar`{.Agda} of the arity, a position `a`{.Agda} of the payload, a body, and an environment `δ`{.Agda}. The names follow the chapter on describing the satisfaction table: an entry `(c₁ , y₁)`{.Agda} has the key and the value of a subformula, the first one when there are two, a second subformula has the entry `(c₂ , y₂)`{.Agda}, and the unsubscripted `(c , y)`{.Agda} is the entry of the formula itself. The module below fixes these data for `subAt`{.Agda}, whose body has four new positions.
<!--zh-->
## 读取查找

查找 `subAt`{.Agda} 与 `subSucAt`{.Agda} 从表中读出子公式的值。它们的读取引理有共同的设定：表的位置 `T`{.Agda}、元数的位置 `ar`{.Agda}、载荷的位置 `a`{.Agda}、一个主体，以及一个环境 `δ`{.Agda}。名字沿用描述满足关系表一章：条目 `(c₁ , y₁)`{.Agda} 由子公式的键与值组成，有两个子公式时指第一个；第二个子公式的条目是 `(c₂ , y₂)`{.Agda}；不带下标的 `(c , y)`{.Agda} 是公式本身的条目。下面的模块为 `subAt`{.Agda} 固定这些数据，它的主体有四个新位置。
<!--ja-->
## 参照を読む

参照 `subAt`{.Agda} と `subSucAt`{.Agda} は、表から部分論理式の値を読み出す。それらの読み取り補題には共通の設定がある。表の位置 `T`{.Agda}、アリティの位置 `ar`{.Agda}、ペイロードの位置 `a`{.Agda}、本体、環境 `δ`{.Agda} である。名前は充足関係表を記述する章に従う。項目 `(c₁ , y₁)`{.Agda} は部分論理式の鍵と値からなり、部分論理式が二つあるときはその一つ目を指す。二つ目の部分論理式の項目は `(c₂ , y₂)`{.Agda} であり、添字のない `(c , y)`{.Agda} は論理式自身の項目である。次のモジュールはこれらのデータを `subAt`{.Agda} のために固定し、その本体は四つの新しい位置をもつ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (T ar a : Fin j) (body : Formula S (4 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Four abbreviations name what the statements refer to: `Tv`{.Agda} is the underlying set of the table, `TS`{.Agda} is the table as an element of `S`{.Agda}, and `A`{.Agda} and `Av`{.Agda} are the sets at the arity position and the payload position.
<!--zh-->
四个缩写给陈述所指的对象命名：`Tv`{.Agda} 是表的[底层]{.gloss}集合，`TS`{.Agda} 是作为 `S`{.Agda} 的元素的表，`A`{.Agda} 与 `Av`{.Agda} 是元数位置与载荷位置处的集合。
<!--ja-->
四つの略記が、主張の指すものに名前を付ける。`Tv`{.Agda} は表の基礎となる集合、`TS`{.Agda} は `S`{.Agda} の要素としての表、`A`{.Agda} と `Av`{.Agda} はアリティの位置とペイロードの位置にある集合である。
<!--/-->

```agda
  private
    Tv = (lookup T δ) .fst
    TS = lookup T δ
    A = (lookup ar δ) .fst
    Av = (lookup a δ) .fst
```

<!--en-->
**Lemma** (`subAt-out`{.Agda}) Suppose `subAt T ar a body`{.Agda} is satisfied. Let `(c₁ , y₁)`{.Agda} be an entry of the table, given by a proof `mem`{.Agda} of membership, and let its key satisfy `c₁ .fst ≡ pr A Av`{.Agda}. Then `body`{.Agda} is satisfied at the extension `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda}, where `e'`{.Agda} is the entry as an element of `S`{.Agda}, made from `mem`{.Agda} by `down`{.Agda}, and `s`{.Agda} is the container of its decomposition.
<!--zh-->
**引理** (`subAt-out`{.Agda}) 设 `subAt T ar a body`{.Agda} 被满足。设 `(c₁ , y₁)`{.Agda} 是表的一个条目，由成员关系的证明 `mem`{.Agda} 给出，并设它的键满足 `c₁ .fst ≡ pr A Av`{.Agda}。那么 `body`{.Agda} 在扩展环境 `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} 处被满足，其中 `e'`{.Agda} 是作为 `S`{.Agda} 的元素的条目，由 `mem`{.Agda} 经 `down`{.Agda} 得到，`s`{.Agda} 是它的拆分的容器。
<!--ja-->
**補題** (`subAt-out`{.Agda}) `subAt T ar a body`{.Agda} が充足されているとする。`(c₁ , y₁)`{.Agda} を所属の証明 `mem`{.Agda} で与えられた表の項目とし、その鍵が `c₁ .fst ≡ pr A Av`{.Agda} を満たすとする。すると `body`{.Agda} は拡張環境 `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} で充足される。ここで `e'`{.Agda} は `mem`{.Agda} から `down`{.Agda} で作った `S`{.Agda} の要素としての項目であり、`s`{.Agda} はその分解の容器である。
<!--/-->

```agda
  subAt-out : ⟨ δ ⊨ subAt T ar a body ⟩♯ → (c₁ y₁ : S) (mem : pr (c₁ .fst) (y₁ .fst) ∈ᵗ Tv)
            → c₁ .fst ≡ pr A Av
            → ⟨ (y₁ ∷ c₁ ∷ container (down TS (pr (c₁ .fst) (y₁ .fst)) mem) c₁ y₁ refl .fst
                 ∷ down TS (pr (c₁ .fst) (y₁ .fst)) mem ∷ δ) ⊨ body ⟩♯
```

<!--en-->
**Proof** The satisfied lookup is a function over the entries of the table, so it is applied to `e'`{.Agda}. The reader `useBoth`{.Agda} then opens the entry as the pair `(c₁ , y₁)`{.Agda}, supplies the container, and leaves the implication of the lookup.
<!--zh-->
**证明** 被满足的查找是定义在表的条目上的函数，所以把它作用于 `e'`{.Agda}。读取式 `useBoth`{.Agda} 随后把条目拆成有序对 `(c₁ , y₁)`{.Agda}，给出容器，留下查找中的蕴涵。
<!--ja-->
**証明** 充足された参照は表の項目の上の関数なので、これを `e'`{.Agda} に適用する。読み取り式 `useBoth`{.Agda} は項目を対 `(c₁ , y₁)`{.Agda} として開き、容器を与え、参照の含意を残す。
<!--/-->

```agda
  subAt-out h c₁ y₁ mem e =
    useBoth i0 (down TS (pr (c₁ .fst) (y₁ .fst)) mem ∷ δ) c₁ y₁ refl (prAtL i1 (sh 4 ar) (sh 4 a) ⇒̇ body)
      (h (down TS (pr (c₁ .fst) (y₁ .fst)) mem) mem)
```

<!--en-->
The antecedent of the implication is the pair condition on the key, which `pr-in`{.Agda} proves from the equation `c₁ .fst ≡ pr A Av`{.Agda}. It is read in the four-position extension by the value, the key, the container and the entry. What remains is the body at that extension.
<!--zh-->
蕴涵的前件是关于键的有序对条件，`pr-in`{.Agda} 由等式 `c₁ .fst ≡ pr A Av`{.Agda} 证明它。它在由值、键、容器和条目构成的四个位置的扩展中读出。余下的就是这个扩展处的主体。
<!--ja-->
含意の前件は鍵についての対の条件であり、`pr-in`{.Agda} が等式 `c₁ .fst ≡ pr A Av`{.Agda} からそれを証明する。これは値、鍵、容器、項目による四つの位置の拡張で読まれる。残るのはその拡張での本体である。
<!--/-->

```agda
      (pr-in i1 (sh 4 ar) (sh 4 a)
        (y₁ ∷ c₁ ∷ container (down TS (pr (c₁ .fst) (y₁ .fst)) mem) c₁ y₁ refl .fst
           ∷ down TS (pr (c₁ .fst) (y₁ .fst)) mem ∷ δ) e)
```

<!--en-->
**Lemma** (`subAt-in`{.Agda}) Conversely, suppose the body is satisfied at `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} for all elements `c₁`{.Agda}, `y₁`{.Agda}, `s`{.Agda} and `e'`{.Agda} such that `e'`{.Agda} is an entry of the table, `e'`{.Agda} is the pair of `c₁`{.Agda} and `y₁`{.Agda}, and `c₁`{.Agda} is the pair of `A`{.Agda} and `Av`{.Agda}. Then `subAt T ar a body`{.Agda} is satisfied.
<!--zh-->
**引理** (`subAt-in`{.Agda}) 反过来，设对所有元素 `c₁`{.Agda}、`y₁`{.Agda}、`s`{.Agda} 与 `e'`{.Agda}，只要 `e'`{.Agda} 是表的条目、`e'`{.Agda} 是 `c₁`{.Agda} 与 `y₁`{.Agda} 的有序对、`c₁`{.Agda} 是 `A`{.Agda} 与 `Av`{.Agda} 的有序对，主体就在 `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} 处被满足。那么 `subAt T ar a body`{.Agda} 被满足。
<!--ja-->
**補題** (`subAt-in`{.Agda}) 逆に、`e'`{.Agda} が表の項目であり、`e'`{.Agda} が `c₁`{.Agda} と `y₁`{.Agda} の対であり、`c₁`{.Agda} が `A`{.Agda} と `Av`{.Agda} の対であるようなすべての要素 `c₁`{.Agda}、`y₁`{.Agda}、`s`{.Agda}、`e'`{.Agda} について、本体が `y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} で充足されるとする。すると `subAt T ar a body`{.Agda} は充足される。
<!--/-->

```agda
  subAt-in : ((c₁ y₁ s e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (y₁ .fst) → c₁ .fst ≡ pr A Av
              → ⟨ (y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) ⊨ body ⟩♯)
           → ⟨ δ ⊨ subAt T ar a body ⟩♯
```

<!--en-->
**Proof** Satisfaction of the lookup is a function over entries of the table, so we are given an entry `e'`{.Agda} and its membership. The reader `bothAll-in`{.Agda} then supplies the container and the components `c₁`{.Agda} and `y₁`{.Agda} of its decomposition, together with a proof of the pair condition on the key, which `pr-out`{.Agda} converts into the equation on `c₁`{.Agda}. These are exactly the arguments of the hypothesis.
<!--zh-->
**证明** 查找的被满足是定义在表的条目上的函数，所以我们得到一个条目 `e'`{.Agda} 及其成员关系。读取式 `bothAll-in`{.Agda} 接着给出容器和它的拆分的分量 `c₁`{.Agda} 与 `y₁`{.Agda}，还有关于键的有序对条件的证明，`pr-out`{.Agda} 把它转成关于 `c₁`{.Agda} 的等式。这些恰是假设所需的全部参数。
<!--ja-->
**証明** 参照の充足は表の項目の上の関数なので、項目 `e'`{.Agda} とその所属が与えられる。読み取り式 `bothAll-in`{.Agda} は、その分解の容器と成分 `c₁`{.Agda}、`y₁`{.Agda} に加え、鍵についての対の条件の証明を与え、`pr-out`{.Agda} はそれを `c₁`{.Agda} についての等式に変える。これらがちょうど仮定の引数である。
<!--/-->

```agda
  subAt-in g e' e'∈ = bothAll-in i0 (prAtL i1 (sh 4 ar) (sh 4 a) ⇒̇ body) (e' ∷ δ)
    (λ c₁ y₁ s s∈ c₁∈ y₁∈ e hp → g c₁ y₁ s e' e'∈ e (pr-out i1 (sh 4 ar) (sh 4 a) (y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) hp))
```

</div>
</details>

<!--en-->
The second lookup, `subSucAt`{.Agda}, reads the value of a body at the successor arity, and its body has six new positions. We write `ar₊`{.Agda} for the successor arity, the arity `ar`{.Agda} with a subscript plus. The module below fixes the same data for it.
<!--zh-->
第二个查找 `subSucAt`{.Agda} 在后继元数处读出主体的值，它的主体有六个新位置。后继元数记作 `ar₊`{.Agda}，即给元数 `ar`{.Agda} 加上下标加号。下面的模块为它固定同样的数据。
<!--ja-->
二つ目の参照 `subSucAt`{.Agda} は本体の値を後者のアリティで読み、その本体は六つの新しい位置をもつ。後者のアリティを `ar₊`{.Agda} と書く。アリティ `ar`{.Agda} に下付きのプラス記号を付けたものである。次のモジュールは同じデータをそのために固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (T ar a : Fin j) (body : Formula S (6 + j)) (δ : Vec S j) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The same four abbreviations name the table, its underlying set and the sets at the arity and payload positions.
<!--zh-->
同样的四个缩写给表、它的[底层]{.gloss}集合，以及元数与载荷位置处的集合命名。
<!--ja-->
同じ四つの略記が、表、その基礎となる集合、アリティとペイロードの位置にある集合に名前を付ける。
<!--/-->

```agda
  private
    Tv = (lookup T δ) .fst
    TS = lookup T δ
    A = (lookup ar δ) .fst
    Av = (lookup a δ) .fst
```

<!--en-->
**Lemma** (`subSucAt-out`{.Agda}) Suppose `subSucAt T ar a body`{.Agda} is satisfied. Let `(c₁ , y₁)`{.Agda} be an entry of the table, given by a proof `mem`{.Agda}, whose key is the pair `c₁ .fst ≡ pr (ar₊ .fst) Av`{.Agda}, and let `ar₊`{.Agda} be the successor of `A`{.Agda}. Then `body`{.Agda} is satisfied at `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda}, where `s'`{.Agda} and `s`{.Agda} are the containers of the decompositions of the key and of the entry, and `e'`{.Agda} is the entry as an element of `S`{.Agda}.
<!--zh-->
**引理** (`subSucAt-out`{.Agda}) 设 `subSucAt T ar a body`{.Agda} 被满足。设 `(c₁ , y₁)`{.Agda} 是表的一个条目，由证明 `mem`{.Agda} 给出，它的键是有序对 `c₁ .fst ≡ pr (ar₊ .fst) Av`{.Agda}，并设 `ar₊`{.Agda} 是 `A`{.Agda} 的后继。那么 `body`{.Agda} 在 `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} 处被满足，其中 `s'`{.Agda} 与 `s`{.Agda} 是键的拆分与条目的拆分的容器，`e'`{.Agda} 是作为 `S`{.Agda} 的元素的条目。
<!--ja-->
**補題** (`subSucAt-out`{.Agda}) `subSucAt T ar a body`{.Agda} が充足されているとする。`(c₁ , y₁)`{.Agda} を証明 `mem`{.Agda} で与えられた表の項目とし、その鍵が対 `c₁ .fst ≡ pr (ar₊ .fst) Av`{.Agda} であるとし、`ar₊`{.Agda} を `A`{.Agda} の後者とする。すると `body`{.Agda} は `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} で充足される。ここで `s'`{.Agda} と `s`{.Agda} は鍵の分解と項目の分解の容器であり、`e'`{.Agda} は `S`{.Agda} の要素としての項目である。
<!--/-->

```agda
  subSucAt-out : ⟨ δ ⊨ subSucAt T ar a body ⟩♯ → (c₁ y₁ ar₊ : S) (mem : pr (c₁ .fst) (y₁ .fst) ∈ᵗ Tv)
               → (e : c₁ .fst ≡ pr (ar₊ .fst) Av) → ar₊ .fst ≡ sucV A
               → ⟨ (ar₊ ∷ container c₁ ar₊ (lookup a δ) e .fst ∷ y₁ ∷ c₁
                    ∷ container (down TS (pr (c₁ .fst) (y₁ .fst)) mem) c₁ y₁ refl .fst
                    ∷ down TS (pr (c₁ .fst) (y₁ .fst)) mem ∷ δ) ⊨ body ⟩♯
```

<!--en-->
**Proof** The proof reads the lookup in two stages. First, the satisfied lookup is applied to the entry and `useBoth`{.Agda} opens it as `(c₁ , y₁)`{.Agda}, which leaves the remaining statement `h4`{.Agda}, a satisfied `fstAll`{.Agda} at the environment `δ4`{.Agda}. Second, `h4`{.Agda} is applied to the container and the first component `ar₊`{.Agda} of the key, with `pr-in`{.Agda} proving that the key is the pair of `ar₊`{.Agda} and `Av`{.Agda}. The result is an implication whose antecedent says that `ar₊`{.Agda} is the successor of `A`{.Agda}, and `suc-in`{.Agda} proves it from the hypothesis. The conclusion is the body at the environment `δ6`{.Agda}. The where-block names the pieces.
<!--zh-->
**证明** 证明分两步读出查找。首先，把被满足的查找作用于条目，`useBoth`{.Agda} 把它拆成 `(c₁ , y₁)`{.Agda}，留下余下的陈述 `h4`{.Agda}，即在环境 `δ4`{.Agda} 处被满足的 `fstAll`{.Agda}。其次，把 `h4`{.Agda} 作用于键的容器与第一分量 `ar₊`{.Agda}，并由 `pr-in`{.Agda} 证明键是 `ar₊`{.Agda} 与 `Av`{.Agda} 的有序对。结果是一个蕴涵，它的前件说 `ar₊`{.Agda} 是 `A`{.Agda} 的后继，`suc-in`{.Agda} 由假设证明它。结论是环境 `δ6`{.Agda} 处的主体。where 块给各个部分命名。
<!--ja-->
**証明** 証明は参照を二段階で読む。まず、充足された参照を項目に適用し、`useBoth`{.Agda} がそれを `(c₁ , y₁)`{.Agda} として開くと、残りの主張 `h4`{.Agda}、すなわち環境 `δ4`{.Agda} で充足された `fstAll`{.Agda} が残る。次に、`h4`{.Agda} を鍵の容器と第一成分 `ar₊`{.Agda} に適用し、鍵が `ar₊`{.Agda} と `Av`{.Agda} の対であることを `pr-in`{.Agda} が証明する。結果は含意であり、その前件は `ar₊`{.Agda} が `A`{.Agda} の後者であることを述べ、`suc-in`{.Agda} が仮定からそれを証明する。結論は環境 `δ6`{.Agda} での本体である。where ブロックが各部分に名前を付ける。
<!--/-->

```agda
  subSucAt-out h c₁ y₁ ar₊ mem e es =
    (h4 (container c₁ ar₊ (lookup a δ) e .fst) (container c₁ ar₊ (lookup a δ) e .snd .fst)
        ar₊ (container c₁ ar₊ (lookup a δ) e .snd .snd .fst)
        (pr-in (sh 2 i1) i0 (sh 2 (sh 4 a)) δ6 e))
      (suc-in (sh 6 ar) i0 δ6 es)
```

<!--en-->
The entry as an element of `S`{.Agda} comes from its membership proof by `down`{.Agda}.
<!--zh-->
作为 `S`{.Agda} 的元素的条目，由它的成员关系证明经 `down`{.Agda} 得到。
<!--ja-->
`S`{.Agda} の要素としての項目は、その所属の証明から `down`{.Agda} で得られる。
<!--/-->

```agda
    where
    e'S = down TS (pr (c₁ .fst) (y₁ .fst)) mem
```

<!--en-->
The environment `δ4`{.Agda} puts `y₁`{.Agda}, `c₁`{.Agda}, the container of the entry and the entry itself in front of `δ`{.Agda}.
<!--zh-->
环境 `δ4`{.Agda} 把 `y₁`{.Agda}、`c₁`{.Agda}、条目的容器与条目本身放在 `δ`{.Agda} 之前。
<!--ja-->
環境 `δ4`{.Agda} は、`y₁`{.Agda}、`c₁`{.Agda}、項目の容器、項目自身を `δ`{.Agda} の前に置く。
<!--/-->

```agda
    δ4 : Vec S (4 + j)
    δ4 = y₁ ∷ c₁ ∷ container e'S c₁ y₁ refl .fst ∷ e'S ∷ δ
```

<!--en-->
The environment `δ6`{.Agda} adds the successor arity `ar₊`{.Agda} and the container of the key.
<!--zh-->
环境 `δ6`{.Agda} 再加上后继元数 `ar₊`{.Agda} 与键的容器。
<!--ja-->
環境 `δ6`{.Agda} はさらに後者のアリティ `ar₊`{.Agda} と鍵の容器を加える。
<!--/-->

```agda
    δ6 : Vec S (6 + j)
    δ6 = ar₊ ∷ container c₁ ar₊ (lookup a δ) e .fst ∷ δ4
```

<!--en-->
The statement `h4`{.Agda} is what remains of the lookup once `useBoth`{.Agda} has opened the entry.
<!--zh-->
陈述 `h4`{.Agda} 是 `useBoth`{.Agda} 拆开条目之后，查找所剩下的部分。
<!--ja-->
主張 `h4`{.Agda} は、`useBoth`{.Agda} が項目を開いた後に参照に残るものである。
<!--/-->

```agda
    h4 : ⟨ δ4 ⊨ fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body) ⟩♯
    h4 = useBoth i0 (e'S ∷ δ) c₁ y₁ refl (fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body)) (h e'S mem)
```

<!--en-->
**Lemma** (`subSucAt-in`{.Agda}) Conversely, suppose the body is satisfied at `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} whenever `e'`{.Agda} is an entry of the table that is the pair of `c₁`{.Agda} and `y₁`{.Agda}, the key `c₁`{.Agda} is the pair of `ar₊`{.Agda} and `Av`{.Agda}, and `ar₊`{.Agda} is the successor of `A`{.Agda}. Then `subSucAt T ar a body`{.Agda} is satisfied.
<!--zh-->
**引理** (`subSucAt-in`{.Agda}) 反过来，设只要 `e'`{.Agda} 是表的条目且是 `c₁`{.Agda} 与 `y₁`{.Agda} 的有序对、键 `c₁`{.Agda} 是 `ar₊`{.Agda} 与 `Av`{.Agda} 的有序对、`ar₊`{.Agda} 是 `A`{.Agda} 的后继，主体就在 `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} 处被满足。那么 `subSucAt T ar a body`{.Agda} 被满足。
<!--ja-->
**補題** (`subSucAt-in`{.Agda}) 逆に、`e'`{.Agda} が `c₁`{.Agda} と `y₁`{.Agda} の対である表の項目であり、鍵 `c₁`{.Agda} が `ar₊`{.Agda} と `Av`{.Agda} の対であり、`ar₊`{.Agda} が `A`{.Agda} の後者であるときはいつでも、本体が `ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ`{.Agda} で充足されるとする。すると `subSucAt T ar a body`{.Agda} は充足される。
<!--/-->

```agda
  subSucAt-in : ((c₁ y₁ ar₊ s s' e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (y₁ .fst)
                 → c₁ .fst ≡ pr (ar₊ .fst) Av → ar₊ .fst ≡ sucV A
                 → ⟨ (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) ⊨ body ⟩♯)
              → ⟨ δ ⊨ subSucAt T ar a body ⟩♯
```

<!--en-->
**Proof** The proof follows the shape of the formula. The universal over entries gives `e'`{.Agda} and its membership, `bothAll-in`{.Agda} opens the entry, and the reader of the first component supplies the container and the candidate `ar₊`{.Agda}, with proofs `hp`{.Agda} and `hs`{.Agda} of the two guards. The readers `pr-out`{.Agda} and `suc-out`{.Agda} turn these into the equations on the key and on `ar₊`{.Agda} that the hypothesis expects.
<!--zh-->
**证明** 证明沿着公式的形状进行。对条目的全称给出 `e'`{.Agda} 及其成员关系，`bothAll-in`{.Agda} 拆开条目，读取第一分量的引理则给出容器与候选 `ar₊`{.Agda}，以及两个前件的证明 `hp`{.Agda} 与 `hs`{.Agda}。读取式 `pr-out`{.Agda} 与 `suc-out`{.Agda} 把它们转成假设所要的、关于键和关于 `ar₊`{.Agda} 的等式。
<!--ja-->
**証明** 証明は論理式の形に従う。項目についての全称が `e'`{.Agda} とその所属を与え、`bothAll-in`{.Agda} が項目を開き、第一成分の読み取りが容器と候補 `ar₊`{.Agda}、および二つの前件の証明 `hp`{.Agda} と `hs`{.Agda} を与える。読み取り式 `pr-out`{.Agda} と `suc-out`{.Agda} は、これらを仮定が期待する、鍵と `ar₊`{.Agda} についての等式に変える。
<!--/-->

```agda
  subSucAt-in g e' e'∈ = bothAll-in i0 (fstAll i1 (sh 4 a) (sucAtL (sh 6 ar) i0 ⇒̇ body)) (e' ∷ δ)
    (λ c₁ y₁ s s∈ c₁∈ y₁∈ e s' s'∈ ar₊ ar₊∈ hp hs →
      g c₁ y₁ ar₊ s s' e' e'∈ e
        (pr-out (sh 2 i1) i0 (sh 2 (sh 4 a)) (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) hp)
        (suc-out (sh 6 ar) i0 (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) hs))
```

</div>
</details>

<!--en-->
## Reading term values

The formula `tmIs`{.Agda} says that a code is of one of two shapes. We state its content on sets.

**Definition** (`TmIsV`{.Agda}) The statement `TmIsV t z v`{.Agda} says, under a sheaf existential, that either `t`{.Agda} is the pair of the numeral 0 and `v`{.Agda}, so that `t`{.Agda} codes a constant with value `v`{.Agda}, or `t`{.Agda} is the pair of the numeral 1 and an index `i`{.Agda} such that the pair of `i`{.Agda} and `v`{.Agda} belongs to `z`{.Agda}, so that `t`{.Agda} codes a variable whose entry in the graph `z`{.Agda} is `v`{.Agda}.
<!--zh-->
## 读取词项的值

公式 `tmIs`{.Agda} 说一个码属于两种形状之一。我们把它的内容叙述为关于集合的陈述。

**定义** (`TmIsV`{.Agda}) 陈述 `TmIsV t z v`{.Agda} 在层化存在量化之下说：或者 `t`{.Agda} 是数码 0 与 `v`{.Agda} 的有序对，此时 `t`{.Agda} 编码一个值为 `v`{.Agda} 的常元；或者 `t`{.Agda} 是数码 1 与某个下标 `i`{.Agda} 的有序对，并且 `i`{.Agda} 与 `v`{.Agda} 的有序对属于 `z`{.Agda}，此时 `t`{.Agda} 编码一个变元，它在图 `z`{.Agda} 中的条目是 `v`{.Agda}。
<!--ja-->
## 項の値を読む

論理式 `tmIs`{.Agda} は、符号が二つの形のどちらかであることを述べる。その内容を集合についての主張として述べる。

**定義** (`TmIsV`{.Agda}) 主張 `TmIsV t z v`{.Agda} は、層化存在量化の下で次を述べる。`t`{.Agda} が数項 0 と `v`{.Agda} の対であり、`t`{.Agda} が値 `v`{.Agda} の定数を符号化している。あるいは、`t`{.Agda} が数項 1 とある添字 `i`{.Agda} の対であり、`i`{.Agda} と `v`{.Agda} の対が `z`{.Agda} に属し、`t`{.Agda} がグラフ `z`{.Agda} での項目が `v`{.Agda} である変数を符号化している。
<!--/-->

```agda
TmIsV : V♯ → V♯ → V♯ → Type (ℓ-suc ℓ)
TmIsV t z v = ∥ (t ≡ pr (# 0) v) ⊎ (Σ[ i ∶ V♯ ] ((t ≡ pr (# 1) i) × pr i v ∈ᵗ z)) ∥♯[ ℓ ]
```

<!--en-->
The readers of `tmIs`{.Agda} fix five positions of an environment `δ`{.Agda}: the code `t`{.Agda} of the term, the graph `z`{.Agda} of the environment, the proposed value `v`{.Agda}, and the two tag positions `N0`{.Agda} and `N1`{.Agda}. The hypotheses `q0`{.Agda} and `q1`{.Agda} say that the two tag positions hold the numerals 0 and 1, which is what connects the formula to `TmIsV`{.Agda}.
<!--zh-->
`tmIs`{.Agda} 的读取引理固定环境 `δ`{.Agda} 的五个位置：词项的码 `t`{.Agda}、环境的图 `z`{.Agda}、被提议的值 `v`{.Agda}，以及两个标签位置 `N0`{.Agda} 与 `N1`{.Agda}。假设 `q0`{.Agda} 与 `q1`{.Agda} 说两个标签位置存放数码 0 与 1，公式正是由此与 `TmIsV`{.Agda} 联系起来。
<!--ja-->
`tmIs`{.Agda} の読み取り補題は、環境 `δ`{.Agda} の五つの位置を固定する。項の符号 `t`{.Agda}、環境のグラフ `z`{.Agda}、提案された値 `v`{.Agda}、そして二つのタグ位置 `N0`{.Agda} と `N1`{.Agda} である。仮定 `q0`{.Agda} と `q1`{.Agda} は、二つのタグ位置が数項 0 と 1 を保持することを述べ、これが論理式を `TmIsV`{.Agda} に結びつける。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {j : ℕ} (t z v N0 N1 : Fin j) (δ : Vec S j)
  (q0 : (lookup N0 δ) .fst ≡ # 0) (q1 : (lookup N1 δ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Four abbreviations name the sets at these positions: the code `Tv`{.Agda}, the graph `Z`{.Agda}, the value `Vv`{.Agda} and the set `N1v`{.Agda} stored at the second tag position.
<!--zh-->
四个缩写给这些位置处的集合命名：码 `Tv`{.Agda}、图 `Z`{.Agda}、值 `Vv`{.Agda}，以及第二个标签位置处存放的集合 `N1v`{.Agda}。
<!--ja-->
四つの略記が、これらの位置にある集合に名前を付ける。符号 `Tv`{.Agda}、グラフ `Z`{.Agda}、値 `Vv`{.Agda}、そして二つ目のタグ位置に保持された集合 `N1v`{.Agda} である。
<!--/-->

```agda
  private
    Tv = (lookup t δ) .fst
    Z = (lookup z δ) .fst
    Vv = (lookup v δ) .fst
    N1v = (lookup N1 δ) .fst
```

<!--en-->
The variable branch of `tmIs`{.Agda} opens the code as a pair of the tag `N1`{.Agda} and an index, and then asks for an entry of the graph. The formula `inner`{.Agda} is the second part: some element of the graph is the pair of the index and `v`{.Agda}.
<!--zh-->
`tmIs`{.Agda} 的变元分支先把码拆成标签 `N1`{.Agda} 与某个下标的有序对，再要求图中有一个条目。公式 `inner`{.Agda} 就是后一部分：图中某个元素是下标与 `v`{.Agda} 的有序对。
<!--ja-->
`tmIs`{.Agda} の変数の枝は、符号をタグ `N1`{.Agda} と添字の対として開き、続いてグラフの項目を要求する。論理式 `inner`{.Agda} は後半部分であり、グラフのある要素が添字と `v`{.Agda} の対である、というものである。
<!--/-->

```agda
    inner : Formula S (2 + j)
    inner = ∃̇∈ (var (sh 2 z)) (prAtL i0 i1 (sh 3 v))
```

<!--en-->
The type `Inner i s`{.Agda} unfolds satisfaction of `inner`{.Agda} at the index `i`{.Agda} and the container `s`{.Agda}: under a sheaf existential, an element `pz`{.Agda} of the graph, with membership proof, together with satisfaction of the pair atom at `pz ∷ i ∷ s ∷ δ`{.Agda}.
<!--zh-->
类型 `Inner i s`{.Agda} 展开 `inner`{.Agda} 在下标 `i`{.Agda} 与容器 `s`{.Agda} 处的被满足：在层化存在量化之下，是图的一个元素 `pz`{.Agda} 及其成员关系证明，连同配对原子在 `pz ∷ i ∷ s ∷ δ`{.Agda} 处的被满足。
<!--ja-->
型 `Inner i s`{.Agda} は、添字 `i`{.Agda} と容器 `s`{.Agda} での `inner`{.Agda} の充足を展開したものである。層化存在量化の下で、グラフの要素 `pz`{.Agda} とその所属の証明、および対の原子の `pz ∷ i ∷ s ∷ δ`{.Agda} での充足から成る。
<!--/-->

```agda
    Inner : (i s : S) → Type (ℓ-suc ℓ)
    Inner i s = ∥ Σ[ pz ∶ S ] (pz .fst ∈ᵗ Z × ⟨ (pz ∷ i ∷ s ∷ δ) ⊨ prAtL i0 i1 (sh 3 v) ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
The type `Outer`{.Agda} unfolds the whole variable branch as `sndEx`{.Agda} reads it: under a sheaf existential, an index `i`{.Agda} and a container `s`{.Agda} with the equation that the code is the pair of `N1v`{.Agda} and `i`{.Agda}, together with satisfaction of `inner`{.Agda} at `i ∷ s ∷ δ`{.Agda}.
<!--zh-->
类型 `Outer`{.Agda} 展开整个变元分支，正如 `sndEx`{.Agda} 所读：在层化存在量化之下，是一个下标 `i`{.Agda} 与一个容器 `s`{.Agda}，连同「码是 `N1v`{.Agda} 与 `i`{.Agda} 的有序对」这一等式，以及 `inner`{.Agda} 在 `i ∷ s ∷ δ`{.Agda} 处的被满足。
<!--ja-->
型 `Outer`{.Agda} は、`sndEx`{.Agda} が読むとおりに変数の枝全体を展開したものである。層化存在量化の下で、添字 `i`{.Agda} と容器 `s`{.Agda}、符号が `N1v`{.Agda} と `i`{.Agda} の対であるという等式、そして `inner`{.Agda} の `i ∷ s ∷ δ`{.Agda} での充足から成る。
<!--/-->

```agda
    Outer : Type (ℓ-suc ℓ)
    Outer = ∥ Σ[ i ∶ S ] Σ[ s ∶ S ] ((Tv ≡ pr N1v (i .fst)) × ⟨ (i ∷ s ∷ δ) ⊨ inner ⟩♯) ∥♯[ ℓ ]
```

<!--en-->
From the index, the equation and a witness of `Inner`{.Agda}, `viaPz`{.Agda} builds the variable branch of `TmIsV`{.Agda}. The equation passes from the stored tag `N1v`{.Agda} to the numeral 1 by `q1`{.Agda}. The pair atom, read by `pr-out`{.Agda}, says that the graph element `pz`{.Agda} is the pair of `i`{.Agda} and `v`{.Agda}, so its membership in the graph becomes the required membership of that pair.
<!--zh-->
`viaPz`{.Agda} 由下标、等式和 `Inner`{.Agda} 的见证构造 `TmIsV`{.Agda} 的变元分支。等式借助 `q1`{.Agda} 从存放的标签 `N1v`{.Agda} 变为数码 1。配对原子经 `pr-out`{.Agda} 读出，说图的元素 `pz`{.Agda} 是 `i`{.Agda} 与 `v`{.Agda} 的有序对，所以它属于图，就成了所要求的该有序对属于图。
<!--ja-->
`viaPz`{.Agda} は、添字、等式、`Inner`{.Agda} の証人から `TmIsV`{.Agda} の変数の枝を作る。等式は `q1`{.Agda} によって、保持されたタグ `N1v`{.Agda} から数項 1 へ移る。対の原子を `pr-out`{.Agda} で読むと、グラフの要素 `pz`{.Agda} が `i`{.Agda} と `v`{.Agda} の対であると分かるので、そのグラフへの所属が、求められるその対の所属になる。
<!--/-->

```agda
    viaPz : (i s : S) → Tv ≡ pr N1v (i .fst) → Inner i s → TmIsV Tv Z Vv
    viaPz i s e = map♯
      (λ { (pz , (pz∈ , hp)) → inr (i .fst , ( e ∙ cong (λ a → pr a (i .fst)) q1
         , subst (λ u → u ∈ᵗ Z) (pr-out i0 i1 (sh 3 v) (pz ∷ i ∷ s ∷ δ) hp) pz∈ )) })
```

<!--en-->
The outer sheaf existential is eliminated into `TmIsV`{.Agda} by `rec∥`{.Agda}. This is allowed because `TmIsV`{.Agda} is itself a sheaf existential, so no choice of the index and the container is made.
<!--zh-->
外层的层化存在量化由 `rec∥`{.Agda} 消去到 `TmIsV`{.Agda} 中。这是允许的，因为 `TmIsV`{.Agda} 本身就是层化存在量化，所以并没有选定下标与容器。
<!--ja-->
外側の層化存在量化は `rec∥`{.Agda} によって `TmIsV`{.Agda} へ除去される。`TmIsV`{.Agda} 自身が層化存在量化なので、これは許され、添字と容器の選択は行われない。
<!--/-->

```agda
    viaI : Outer → TmIsV Tv Z Vv
    viaI = rec∥ (λ { (i , s , (e , hq)) → viaPz i s e hq })
```

<!--en-->
The disjunction in `tmIs`{.Agda} gives two cases. In the constant case `pr-out`{.Agda} reads the code as the pair of the first tag and `v`{.Agda}, and `q0`{.Agda} replaces the tag by the numeral 0. In the variable case `sndEx-out`{.Agda} supplies an element of `Outer`{.Agda}, which `viaI`{.Agda} converts.
<!--zh-->
`tmIs`{.Agda} 中的析取给出两种情形。在常元情形，`pr-out`{.Agda} 把码读成第一个标签与 `v`{.Agda} 的有序对，`q0`{.Agda} 把标签换成数码 0。在变元情形，`sndEx-out`{.Agda} 给出 `Outer`{.Agda} 的一个元素，由 `viaI`{.Agda} 转换。
<!--ja-->
`tmIs`{.Agda} の選言は二つの場合を与える。定数の場合は、`pr-out`{.Agda} が符号を最初のタグと `v`{.Agda} の対として読み、`q0`{.Agda} がタグを数項 0 に置き換える。変数の場合は、`sndEx-out`{.Agda} が `Outer`{.Agda} の要素を与え、`viaI`{.Agda} がそれを変換する。
<!--/-->

```agda
    cases : ⟨ δ ⊨ prAtL t N0 v ⟩♯ ⊎ ⟨ δ ⊨ sndEx t N1 inner ⟩♯ → TmIsV Tv Z Vv
    cases (inl h) = ∣ inl (pr-out t N0 v δ h ∙ cong (λ a → pr a Vv) q0) ∣♯
    cases (inr h) = viaI (sndEx-out t N1 inner δ h)
```

<!--en-->
**Lemma** (`tmIs-out`{.Agda}) Satisfaction of `tmIs t z v N0 N1`{.Agda} gives `TmIsV`{.Agda} for the sets at these positions. **Proof** Satisfaction of a disjunction is a sheaf existential of a sum, and `rec∥`{.Agda} applies `cases`{.Agda} to it. The conclusion concerns the one proposed value `v`{.Agda}. For an arbitrary graph `z`{.Agda}, which need not be single-valued, the same variable code can satisfy the formula at several values.
<!--zh-->
**引理** (`tmIs-out`{.Agda}) `tmIs t z v N0 N1`{.Agda} 的被满足给出这些位置处集合的 `TmIsV`{.Agda}。**证明** 析取的被满足是和类型的层化存在量化，`rec∥`{.Agda} 把 `cases`{.Agda} 作用于它。结论只涉及被提议的那一个值 `v`{.Agda}。对任意的图 `z`{.Agda}，它不必是单值的，所以同一个变元码可以在多个值处满足这条公式。
<!--ja-->
**補題** (`tmIs-out`{.Agda}) `tmIs t z v N0 N1`{.Agda} の充足は、これらの位置にある集合についての `TmIsV`{.Agda} を与える。**証明** 選言の充足は直和の層化存在量化であり、`rec∥`{.Agda} がそれに `cases`{.Agda} を適用する。結論は提案された一つの値 `v`{.Agda} だけに関わる。任意のグラフ `z`{.Agda} は一価であるとは限らないので、同じ変数の符号が複数の値でこの論理式を満たしうる。
<!--/-->

```agda
  tmIs-out : ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯ → TmIsV Tv Z Vv
  tmIs-out h = rec∥ cases h
```

<!--en-->
For the converse, the function `build`{.Agda} takes each concrete shape of `TmIsV`{.Agda} to satisfaction of `tmIs`{.Agda}.
<!--zh-->
反过来，函数 `build`{.Agda} 把 `TmIsV`{.Agda} 的每种具体形状变成 `tmIs`{.Agda} 的被满足。
<!--ja-->
逆向きについては、関数 `build`{.Agda} が `TmIsV`{.Agda} の各具体的な形を `tmIs`{.Agda} の充足に移す。
<!--/-->

```agda
  private
    build : (Tv ≡ pr (# 0) Vv) ⊎ (Σ[ i ∶ V♯ ] ((Tv ≡ pr (# 1) i) × pr i Vv ∈ᵗ Z))
          → ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯
```

<!--en-->
In the constant case, `pr-in`{.Agda} proves the pair atom, with the equation rewritten from the numeral 0 to the tag position by `q0`{.Agda}. In the variable case, `fillSnd`{.Agda} must be given the index and the graph entry as elements of `S`{.Agda}, together with the equation on the code, and the where-block constructs them.
<!--zh-->
在常元情形，`pr-in`{.Agda} 证明配对原子，其中等式借助 `q0`{.Agda} 从数码 0 改写到标签位置。在变元情形，`fillSnd`{.Agda} 需要把下标和图的条目作为 `S`{.Agda} 的元素给出，还要给出关于码的等式，where 块就构造这些东西。
<!--ja-->
定数の場合は、`pr-in`{.Agda} が対の原子を証明し、等式は `q0`{.Agda} によって数項 0 からタグ位置へ書き換えられる。変数の場合は、`fillSnd`{.Agda} に添字とグラフの項目を `S`{.Agda} の要素として、符号についての等式とともに与えなければならず、where ブロックがそれらを構成する。
<!--/-->

```agda
    build (inl e) = ∣ inl (pr-in t N0 v δ (e ∙ cong (λ a → pr a Vv) (sym q0))) ∣♯
    build (inr (i , (e , hp))) = ∣ inr (fillSnd t δ (lookup N1 δ) iS eN1 inner hq N1 refl) ∣♯
      where
```

<!--en-->
The index `i`{.Agda} becomes an element `iS`{.Agda} of `S`{.Agda}, as the second component of the pair equation for the code, by `sndS`{.Agda}.
<!--zh-->
下标 `i`{.Agda} 作为码的有序对等式的第二分量，经 `sndS`{.Agda} 变成 `S`{.Agda} 的元素 `iS`{.Agda}。
<!--ja-->
添字 `i`{.Agda} は、符号の対の等式の第二成分として、`sndS`{.Agda} によって `S`{.Agda} の要素 `iS`{.Agda} になる。
<!--/-->

```agda
      iS : S
      iS = sndS (lookup t δ) (# 1) i e
```

<!--en-->
The graph entry becomes an element `pzS`{.Agda} of `S`{.Agda}, made from its membership proof `hp`{.Agda} by `down`{.Agda}.
<!--zh-->
图的条目变成 `S`{.Agda} 的元素 `pzS`{.Agda}，由它的成员关系证明 `hp`{.Agda} 经 `down`{.Agda} 得到。
<!--ja-->
グラフの項目は、その所属の証明 `hp`{.Agda} から `down`{.Agda} で作られる `S`{.Agda} の要素 `pzS`{.Agda} になる。
<!--/-->

```agda
      pzS : S
      pzS = down (lookup z δ) (pr i Vv) hp
```

<!--en-->
The equation `eN1`{.Agda} restores the tag position `N1v`{.Agda} in place of the numeral 1, using `q1`{.Agda}, as `fillSnd`{.Agda} requires.
<!--zh-->
等式 `eN1`{.Agda} 借助 `q1`{.Agda}，把数码 1 换回标签位置 `N1v`{.Agda}，这正是 `fillSnd`{.Agda} 所要求的。
<!--ja-->
等式 `eN1`{.Agda} は、`fillSnd`{.Agda} の要求に従い、`q1`{.Agda} を用いて数項 1 の代わりにタグ位置 `N1v`{.Agda} を戻す。
<!--/-->

```agda
      eN1 : Tv ≡ pr N1v (iS .fst)
      eN1 = e ∙ cong (λ a → pr a i) (sym q1)
```

<!--en-->
The environment `δ3`{.Agda} puts the graph entry, the index and the container in front of `δ`{.Agda}.
<!--zh-->
环境 `δ3`{.Agda} 把图的条目、下标与容器放在 `δ`{.Agda} 之前。
<!--ja-->
環境 `δ3`{.Agda} は、グラフの項目、添字、容器を `δ`{.Agda} の前に置く。
<!--/-->

```agda
      δ3 : Vec S (3 + j)
      δ3 = pzS ∷ iS ∷ container (lookup t δ) (lookup N1 δ) iS eN1 .fst ∷ δ
```

<!--en-->
The statement `hq`{.Agda} is satisfaction of `inner`{.Agda}. Its witness is the graph entry `pzS`{.Agda}, with the membership `hp`{.Agda}, and the pair atom holds by `pr-in`{.Agda} and reflexivity, since the underlying set of `pzS`{.Agda} is the pair of `i`{.Agda} and `Vv`{.Agda}.
<!--zh-->
陈述 `hq`{.Agda} 是 `inner`{.Agda} 的被满足。它的见证是图的条目 `pzS`{.Agda}，成员关系是 `hp`{.Agda}，而配对原子由 `pr-in`{.Agda} 与自反性成立，因为 `pzS`{.Agda} 的[底层]{.gloss}集合就是 `i`{.Agda} 与 `Vv`{.Agda} 的有序对。
<!--ja-->
主張 `hq`{.Agda} は `inner`{.Agda} の充足である。その証人はグラフの項目 `pzS`{.Agda} で、所属は `hp`{.Agda} であり、対の原子は `pr-in`{.Agda} と反射律で成り立つ。`pzS`{.Agda} の基礎となる集合が `i`{.Agda} と `Vv`{.Agda} の対だからである。
<!--/-->

```agda
      hq : ⟨ (iS ∷ container (lookup t δ) (lookup N1 δ) iS eN1 .fst ∷ δ) ⊨ inner ⟩♯
      hq = ∣ pzS , (hp , pr-in i0 i1 (sh 3 v) δ3 refl) ∣♯
```

<!--en-->
**Lemma** (`tmIs-in`{.Agda}) Conversely, `TmIsV`{.Agda} for the sets at these positions gives satisfaction of `tmIs t z v N0 N1`{.Agda}. **Proof** The target is a truth value, so `recΩ`{.Agda} eliminates the sheaf existential in `TmIsV`{.Agda} and applies `build`{.Agda} to either shape.
<!--zh-->
**引理** (`tmIs-in`{.Agda}) 反过来，这些位置处集合的 `TmIsV`{.Agda} 给出 `tmIs t z v N0 N1`{.Agda} 的被满足。**证明** 目标是真值，所以 `recΩ`{.Agda} 消去 `TmIsV`{.Agda} 中的层化存在量化，并把 `build`{.Agda} 作用于任一形状。
<!--ja-->
**補題** (`tmIs-in`{.Agda}) 逆に、これらの位置にある集合についての `TmIsV`{.Agda} は `tmIs t z v N0 N1`{.Agda} の充足を与える。**証明** 行き先は真理値なので、`recΩ`{.Agda} が `TmIsV`{.Agda} の層化存在量化を除去し、どちらの形にも `build`{.Agda} を適用する。
<!--/-->

```agda
  tmIs-in : TmIsV Tv Z Vv → ⟨ δ ⊨ tmIs t z v N0 N1 ⟩♯
  tmIs-in = recΩ (δ ⊨ tmIs t z v N0 N1) build
```

</div>
</details>

<!--en-->
## Reading the table frame

The clause of a constructor peels a frame in four universal steps: an entry of the tower, a key over its arity, a tagged code, and an entry of the table. This section reads the clause in both directions. The module `Frame`{.Agda} fixes the table `T`{.Agda}, the bounding set `w`{.Agda}, the keys `C`{.Agda}, the tower `E`{.Agda}, the ten tag positions `N`{.Agda} and an environment `γ`{.Agda}. The hypothesis `tg : Tags γ N`{.Agda} says that the tag position `N k`{.Agda} holds the numeral `# (toℕ k)`{.Agda}, so that a clause chosen by `k : Fin 10`{.Agda} can be read as the relation of the tag `toℕ k`{.Agda}.
<!--zh-->
## 读取表的框架

构造子的子句分四个全称步骤拆开一个框架：塔的一个条目，其元数上的一个键，一个带标签的码，以及表的一个条目。本节在两个方向上读取子句。模块 `Frame`{.Agda} 固定表 `T`{.Agda}、界集 `w`{.Agda}、键的集合 `C`{.Agda}、塔 `E`{.Agda}、十个标签位置 `N`{.Agda} 和一个环境 `γ`{.Agda}。假设 `tg : Tags γ N`{.Agda} 说标签位置 `N k`{.Agda} 存放数码 `# (toℕ k)`{.Agda}，于是由 `k : Fin 10`{.Agda} 选出的子句可以读成标签 `toℕ k`{.Agda} 的关系。
<!--ja-->
## 表の枠を読む

構成子の節は、枠を四つの全称的な段階で剥がす。塔の項目、そのアリティの上の鍵、タグ付きの符号、表の項目である。本節は節を両方向に読む。モジュール `Frame`{.Agda} は、表 `T`{.Agda}、上限の集合 `w`{.Agda}、鍵の集合 `C`{.Agda}、塔 `E`{.Agda}、十個のタグ位置 `N`{.Agda}、環境 `γ`{.Agda} を固定する。仮定 `tg : Tags γ N`{.Agda} は、タグ位置 `N k`{.Agda} が数項 `# (toℕ k)`{.Agda} を保持することを述べ、これにより `k : Fin 10`{.Agda} で選ばれた節をタグ `toℕ k`{.Agda} の関係として読める。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Frame {m : ℕ} (T w C E : Fin m) (N : Fin 10 → Fin m) (γ : Vec S m) (tg : Tags γ N) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Three abbreviations name the underlying sets of the table, the keys and the tower.
<!--zh-->
三个缩写给表、键的集合与塔的[底层]{.gloss}集合命名。
<!--ja-->
三つの略記が、表、鍵の集合、塔の基礎となる集合に名前を付ける。
<!--/-->

```agda
  private
    Tv = (lookup T γ) .fst
    Cv = (lookup C γ) .fst
    Ev = (lookup E γ) .fst
```

<!--en-->
The modules `Cl`{.Agda} and `R`{.Agda} instantiate the clause formulas and the relations at the data of the frame.
<!--zh-->
模块 `Cl`{.Agda} 与 `R`{.Agda} 在这个框架的数据处实例化子句公式与各条关系。
<!--ja-->
モジュール `Cl`{.Agda} と `R`{.Agda} は、節の論理式と関係を、この枠のデータで具体化する。
<!--/-->

```agda
    module Cl = Clause T w C E N
    module R = Rel T w N
```

<!--en-->
The clause of a constructor `k`{.Agda} is the tower step followed by three more. We name what remains after each step, from the inside out, indexing by the number of positions added to the environment. The innermost, `inner9 k`{.Agda}, says that for every entry of the table, decomposed as `(c , y)`{.Agda} at the known key `c`{.Agda}, the relation of `k`{.Agda} holds.
<!--zh-->
构造子 `k`{.Agda} 的子句是塔这一步，加上三个后续步骤。我们由内向外给每一步之后所剩的部分命名，并以环境所添的位置数作下标。最内层的 `inner9 k`{.Agda} 说：对表的每个条目，只要它在已知的键 `c`{.Agda} 处拆成 `(c , y)`{.Agda}，`k`{.Agda} 的关系就成立。
<!--ja-->
構成子 `k`{.Agda} の節は、塔の段階とそれに続く三つの段階からなる。各段階の後に残るものを内側から順に名付け、環境に加えられた位置の数を添字とする。最も内側の `inner9 k`{.Agda} は、表のどの項目も、既知の鍵 `c`{.Agda} で `(c , y)`{.Agda} と分解されるならば、`k`{.Agda} の関係が成り立つ、と述べる。
<!--/-->

```agda
    inner9 : Fin 10 → Formula S (9 + m)
    inner9 k = ∀̇∈ (var (sh 9 T)) (sndAll i0 i5 (R.relN (toℕ k)))
```

<!--en-->
Outside it, `inner7 k`{.Agda} decomposes the code as the pair of the tag at `N k`{.Agda} and the payload.
<!--zh-->
在它外面，`inner7 k`{.Agda} 把码拆成 `N k`{.Agda} 处的标签与载荷的有序对。
<!--ja-->
その外側で、`inner7 k`{.Agda} は符号を `N k`{.Agda} のタグとペイロードの対に分解する。
<!--/-->

```agda
    inner7 : Fin 10 → Formula S (7 + m)
    inner7 k = sndAll i0 (sh 7 (N k)) (inner9 k)
```

<!--en-->
Outside that, `inner4 k`{.Agda} runs over the keys of `C`{.Agda} and decomposes each into its arity and its code.
<!--zh-->
再往外，`inner4 k`{.Agda} 取遍 `C`{.Agda} 的键，把每个键拆成它的元数与码。
<!--ja-->
さらにその外側で、`inner4 k`{.Agda} は `C`{.Agda} の鍵を走り、各鍵をそのアリティと符号に分解する。
<!--/-->

```agda
    inner4 : Fin 10 → Formula S (4 + m)
    inner4 k = ∀̇∈ (var (sh 4 C)) (sndAll i0 i2 (inner7 k))
```

<!--en-->
The module `At`{.Agda} collects the data of one instance of a clause. We are given elements `ar`{.Agda}, `F`{.Agda}, `c`{.Agda}, `p`{.Agda}, `r`{.Agda} and `y`{.Agda} of `S`{.Agda}, a tower entry `(ar , F)`{.Agda} with its membership `τ∈`{.Agda}, the equation `ec`{.Agda} saying that the key `c`{.Agda} is the pair of `ar`{.Agda} and `p`{.Agda}, the constructor `k`{.Agda}, the equation `ep`{.Agda} saying that the code `p`{.Agda} is the pair of the tag at `N k`{.Agda} and `r`{.Agda}, and the membership `e∈`{.Agda} of the table entry `(c , y)`{.Agda}. From them it builds the elements and the environments through which the clause is read.
<!--zh-->
模块 `At`{.Agda} 收集一条子句的一个实例的数据。我们得到 `S`{.Agda} 的元素 `ar`{.Agda}、`F`{.Agda}、`c`{.Agda}、`p`{.Agda}、`r`{.Agda} 与 `y`{.Agda}，塔的条目 `(ar , F)`{.Agda} 及其成员关系 `τ∈`{.Agda}，说键 `c`{.Agda} 是 `ar`{.Agda} 与 `p`{.Agda} 的有序对的等式 `ec`{.Agda}，构造子 `k`{.Agda}，说码 `p`{.Agda} 是 `N k`{.Agda} 处标签与 `r`{.Agda} 的有序对的等式 `ep`{.Agda}，以及表的条目 `(c , y)`{.Agda} 的成员关系 `e∈`{.Agda}。模块由这些数据构造读取子句时所经过的元素与环境。
<!--ja-->
モジュール `At`{.Agda} は、節の一つの事例のデータを集める。`S`{.Agda} の要素 `ar`{.Agda}、`F`{.Agda}、`c`{.Agda}、`p`{.Agda}、`r`{.Agda}、`y`{.Agda}、塔の項目 `(ar , F)`{.Agda} とその所属 `τ∈`{.Agda}、鍵 `c`{.Agda} が `ar`{.Agda} と `p`{.Agda} の対であるという等式 `ec`{.Agda}、構成子 `k`{.Agda}、符号 `p`{.Agda} が `N k`{.Agda} のタグと `r`{.Agda} の対であるという等式 `ep`{.Agda}、そして表の項目 `(c , y)`{.Agda} の所属 `e∈`{.Agda} が与えられる。モジュールはこれらから、節を読むときに通る要素と環境を作る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module At (ar F c p r y : S) (τ∈ : pr (ar .fst) (F .fst) ∈ᵗ Ev)
            (ec : c .fst ≡ pr (ar .fst) (p .fst)) (k : Fin 10)
            (ep : p .fst ≡ pr ((lookup (N k) γ) .fst) (r .fst))
            (e∈ : pr (c .fst) (y .fst) ∈ᵗ Tv) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The memberships `τ∈`{.Agda} and `e∈`{.Agda} concern pairs of the underlying sets. The function `down`{.Agda} makes elements of `S`{.Agda} from them, the tower entry `qS`{.Agda} and the table entry `eS`{.Agda}, and the pair readers apply to these elements.
<!--zh-->
成员关系 `τ∈`{.Agda} 与 `e∈`{.Agda} 涉及[底层]{.gloss}集合的有序对。函数 `down`{.Agda} 由它们造出 `S`{.Agda} 的元素，即塔的条目 `qS`{.Agda} 与表的条目 `eS`{.Agda}，有序对的读取引理就作用在这些元素上。
<!--ja-->
所属 `τ∈`{.Agda} と `e∈`{.Agda} は基礎となる集合の対に関わる。関数 `down`{.Agda} はそれらから `S`{.Agda} の要素、すなわち塔の項目 `qS`{.Agda} と表の項目 `eS`{.Agda} を作り、対の読み取り補題はこれらの要素に適用される。
<!--/-->

```agda
    qS eS : S
    qS = down (lookup E γ) (pr (ar .fst) (F .fst)) τ∈
    eS = down (lookup T γ) (pr (c .fst) (y .fst)) e∈
```

<!--en-->
The first environment `δ4`{.Agda} puts `F`{.Agda}, `ar`{.Agda}, the container of `qS`{.Agda} and `qS`{.Agda} itself in front of `γ`{.Agda}. It is the environment in which `inner4 k`{.Agda} is evaluated.
<!--zh-->
第一个环境 `δ4`{.Agda} 把 `F`{.Agda}、`ar`{.Agda}、`qS`{.Agda} 的容器与 `qS`{.Agda} 本身放在 `γ`{.Agda} 之前。`inner4 k`{.Agda} 就在这个环境中求值。
<!--ja-->
最初の環境 `δ4`{.Agda} は、`F`{.Agda}、`ar`{.Agda}、`qS`{.Agda} の容器、`qS`{.Agda} 自身を `γ`{.Agda} の前に置く。`inner4 k`{.Agda} はこの環境で評価される。
<!--/-->

```agda
    δ4 : Vec S (4 + m)
    δ4 = F ∷ ar ∷ container qS ar F refl .fst ∷ qS ∷ γ
```

<!--en-->
Next `δ7`{.Agda} adds the code `p`{.Agda}, the container of the key and the key `c`{.Agda}, which is the environment of `inner7 k`{.Agda}.
<!--zh-->
接着 `δ7`{.Agda} 再加上码 `p`{.Agda}、键的容器与键 `c`{.Agda}，这是 `inner7 k`{.Agda} 的环境。
<!--ja-->
次の `δ7`{.Agda} は、符号 `p`{.Agda}、鍵の容器、鍵 `c`{.Agda} を加え、これが `inner7 k`{.Agda} の環境である。
<!--/-->

```agda
    δ7 : Vec S (7 + m)
    δ7 = p ∷ container c ar p ec .fst ∷ c ∷ δ4
```

<!--en-->
Then `δ9`{.Agda} adds the payload `r`{.Agda} and the container of the code, which is the environment of `inner9 k`{.Agda}.
<!--zh-->
然后 `δ9`{.Agda} 加上载荷 `r`{.Agda} 与码的容器，这是 `inner9 k`{.Agda} 的环境。
<!--ja-->
続く `δ9`{.Agda} は、ペイロード `r`{.Agda} と符号の容器を加え、これが `inner9 k`{.Agda} の環境である。
<!--/-->

```agda
    δ9 : Vec S (9 + m)
    δ9 = r ∷ container p (lookup (N k) γ) r ep .fst ∷ δ7
```

<!--en-->
Finally `δ12`{.Agda} adds the value `y`{.Agda}, the container of the table entry and the entry `eS`{.Agda}. This is the frame of twelve positions in which the relation of the tag is read.
<!--zh-->
最后 `δ12`{.Agda} 加上值 `y`{.Agda}、表的条目的容器与条目 `eS`{.Agda}。这就是读取标签的关系时所用的十二个位置的框架。
<!--ja-->
最後に `δ12`{.Agda} は、値 `y`{.Agda}、表の項目の容器、項目 `eS`{.Agda} を加える。これがタグの関係を読むための十二個の位置の枠である。
<!--/-->

```agda
    δ12 : Vec S (12 + m)
    δ12 = y ∷ container eS c y refl .fst ∷ eS ∷ δ9
```

</div>
</details>

<!--en-->
**Lemma** (`clause-out`{.Agda}) Suppose the clause of `k`{.Agda} is satisfied. Let `(ar , F)`{.Agda} be an entry of the tower, `c`{.Agda} a key in `C`{.Agda} that is the pair of `ar`{.Agda} and `p`{.Agda}, the code `p`{.Agda} the pair of the numeral `# (toℕ k)`{.Agda} and `r`{.Agda}, and `(c , y)`{.Agda} an entry of the table. Then the relation `R.relN (toℕ k)`{.Agda} is satisfied at the frame `δ12`{.Agda} of `At`{.Agda}.
<!--zh-->
**引理** (`clause-out`{.Agda}) 设 `k`{.Agda} 的子句被满足。设 `(ar , F)`{.Agda} 是塔的一个条目，`c`{.Agda} 是 `C`{.Agda} 中是 `ar`{.Agda} 与 `p`{.Agda} 的有序对的键，码 `p`{.Agda} 是数码 `# (toℕ k)`{.Agda} 与 `r`{.Agda} 的有序对，`(c , y)`{.Agda} 是表的一个条目。那么关系 `R.relN (toℕ k)`{.Agda} 在 `At`{.Agda} 的框架 `δ12`{.Agda} 处被满足。
<!--ja-->
**補題** (`clause-out`{.Agda}) `k`{.Agda} の節が充足されているとする。`(ar , F)`{.Agda} を塔の項目、`c`{.Agda} を `ar`{.Agda} と `p`{.Agda} の対である `C`{.Agda} の鍵、符号 `p`{.Agda} を数項 `# (toℕ k)`{.Agda} と `r`{.Agda} の対、`(c , y)`{.Agda} を表の項目とする。すると関係 `R.relN (toℕ k)`{.Agda} は `At`{.Agda} の枠 `δ12`{.Agda} で充足される。
<!--/-->

```agda
  clause-out : (k : Fin 10) → ⟨ γ ⊨ Cl.clause k ⟩♯
             → (ar F c p r y : S) (τ∈ : pr (ar .fst) (F .fst) ∈ᵗ Ev) → c .fst ∈ᵗ Cv
             → (ec : c .fst ≡ pr (ar .fst) (p .fst)) → (ep : p .fst ≡ pr (# (toℕ k)) (r .fst))
             → (e∈ : pr (c .fst) (y .fst) ∈ᵗ Tv)
             → ⟨ At.δ12 ar F c p r y τ∈ ec k (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) e∈ ⊨ R.relN (toℕ k) ⟩♯
```

<!--en-->
**Proof** The clause is a function at each step, and the proof applies it to the data one step at a time. Write `A`{.Agda} for the instance of `At`{.Agda} at the given data, with the equation on `p`{.Agda} moved from the numeral to the tag position by `tg k`{.Agda}. The relation follows from the innermost statement `h9`{.Agda} by one more step: `useSnd`{.Agda} opens the table entry `eS`{.Agda} as `(c , y)`{.Agda} and gives the relation at the frame. The statements `h4`{.Agda}, `h7`{.Agda} and `h9`{.Agda} are defined in the where-block.
<!--zh-->
**证明** 子句在每一步都是函数，证明就逐步把它作用于这些数据。用 `A`{.Agda} 表示 `At`{.Agda} 在所给数据处的实例，其中关于 `p`{.Agda} 的等式经 `tg k`{.Agda} 由数码改成标签位置。关系由最内层的陈述 `h9`{.Agda} 再走一步得到：`useSnd`{.Agda} 把表的条目 `eS`{.Agda} 拆成 `(c , y)`{.Agda}，给出框架处的关系。陈述 `h4`{.Agda}、`h7`{.Agda} 与 `h9`{.Agda} 在 where 块中定义。
<!--ja-->
**証明** 節は各段階で関数であり、証明はそれをデータに一段階ずつ適用する。`A`{.Agda} を与えられたデータでの `At`{.Agda} の事例とし、`p`{.Agda} についての等式は `tg k`{.Agda} で数項からタグ位置へ移しておく。関係は最も内側の主張 `h9`{.Agda} からもう一段階で得られる。`useSnd`{.Agda} が表の項目 `eS`{.Agda} を `(c , y)`{.Agda} として開き、枠での関係を与える。主張 `h4`{.Agda}、`h7`{.Agda}、`h9`{.Agda} は where ブロックで定義される。
<!--/-->

```agda
  clause-out k h ar F c p r y τ∈ c∈ ec ep e∈ =
    useSnd i0 (A.eS ∷ A.δ9) c y refl (R.relN (toℕ k)) i5 refl (h9 A.eS e∈)
    where
```

<!--en-->
The module `A`{.Agda} is `At`{.Agda} at these data, with the equation on `p`{.Agda} in the form that `At`{.Agda} expects.
<!--zh-->
模块 `A`{.Agda} 是 `At`{.Agda} 在这些数据处的实例，关于 `p`{.Agda} 的等式取 `At`{.Agda} 所期待的形式。
<!--ja-->
モジュール `A`{.Agda} はこれらのデータでの `At`{.Agda} であり、`p`{.Agda} についての等式は `At`{.Agda} が期待する形である。
<!--/-->

```agda
    module A = At ar F c p r y τ∈ ec k (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) e∈
```

<!--en-->
First `h4`{.Agda}: the clause is applied to the tower entry `qS`{.Agda} and opened with `useBoth`{.Agda} as `(ar , F)`{.Agda}, which leaves `inner4 k`{.Agda} at `δ4`{.Agda}.
<!--zh-->
先看 `h4`{.Agda}：把子句作用于塔的条目 `qS`{.Agda}，并用 `useBoth`{.Agda} 把它拆成 `(ar , F)`{.Agda}，留下 `δ4`{.Agda} 处的 `inner4 k`{.Agda}。
<!--ja-->
まず `h4`{.Agda}。節を塔の項目 `qS`{.Agda} に適用し、`useBoth`{.Agda} で `(ar , F)`{.Agda} として開くと、`δ4`{.Agda} での `inner4 k`{.Agda} が残る。
<!--/-->

```agda
    h4 : ⟨ A.δ4 ⊨ inner4 k ⟩♯
    h4 = useBoth i0 (A.qS ∷ γ) ar F refl (inner4 k) (h A.qS τ∈)
```

<!--en-->
Then `h7`{.Agda}: `h4`{.Agda} is applied to the key `c`{.Agda} and its membership, and `useSnd`{.Agda} opens the key as `(ar , p)`{.Agda} by the equation `ec`{.Agda}, which leaves `inner7 k`{.Agda} at `δ7`{.Agda}.
<!--zh-->
再看 `h7`{.Agda}：把 `h4`{.Agda} 作用于键 `c`{.Agda} 及其成员关系，`useSnd`{.Agda} 依等式 `ec`{.Agda} 把键拆成 `(ar , p)`{.Agda}，留下 `δ7`{.Agda} 处的 `inner7 k`{.Agda}。
<!--ja-->
次に `h7`{.Agda}。`h4`{.Agda} を鍵 `c`{.Agda} とその所属に適用し、`useSnd`{.Agda} が等式 `ec`{.Agda} によって鍵を `(ar , p)`{.Agda} として開くと、`δ7`{.Agda} での `inner7 k`{.Agda} が残る。
<!--/-->

```agda
    h7 : ⟨ A.δ7 ⊨ inner7 k ⟩♯
    h7 = useSnd i0 (c ∷ A.δ4) ar p ec (inner7 k) i2 refl (h4 c c∈)
```

<!--en-->
Last `h9`{.Agda}: `useSnd`{.Agda} opens the code as `(N k , r)`{.Agda} by the equation `ep`{.Agda}, which leaves `inner9 k`{.Agda} at `δ9`{.Agda}.
<!--zh-->
最后是 `h9`{.Agda}：`useSnd`{.Agda} 依等式 `ep`{.Agda} 把码拆成 `(N k , r)`{.Agda}，留下 `δ9`{.Agda} 处的 `inner9 k`{.Agda}。
<!--ja-->
最後に `h9`{.Agda}。`useSnd`{.Agda} が等式 `ep`{.Agda} によって符号を `(N k , r)`{.Agda} として開くと、`δ9`{.Agda} での `inner9 k`{.Agda} が残る。
<!--/-->

```agda
    h9 : ⟨ A.δ9 ⊨ inner9 k ⟩♯
    h9 = useSnd i0 A.δ7 (lookup (N k) γ) r (ep ∙ cong (λ a → pr a (r .fst)) (sym (tg k))) (inner9 k) (sh 7 (N k)) refl h7
```

<!--en-->
**Lemma** (`clause-in`{.Agda}) Conversely, suppose the relation `R.relN (toℕ k)`{.Agda} is satisfied at the corresponding frame for every complete set of matching data: a tower entry `τ`{.Agda} that is the pair of `ar`{.Agda} and `F`{.Agda}, a key `c`{.Agda} in `C`{.Agda} that is the pair of `ar`{.Agda} and `p`{.Agda}, a code `p`{.Agda} that is the pair of `# (toℕ k)`{.Agda} and `r`{.Agda}, a table entry `e`{.Agda} that is the pair of `c`{.Agda} and `y`{.Agda}, and the four containers `sτ`{.Agda}, `sc`{.Agda}, `sp`{.Agda} and `se`{.Agda} of these decompositions. Then the clause of `k`{.Agda} is satisfied. Each container is named after the pair it opens: `sτ`{.Agda} for the tower entry `τ`{.Agda}, `sc`{.Agda} for the key `c`{.Agda}, `sp`{.Agda} for the code `p`{.Agda} and `se`{.Agda} for the table entry `e`{.Agda}; subscripts such as `s₁`{.Agda} stay reserved for the entries of subformulas.
<!--zh-->
**引理** (`clause-in`{.Agda}) 反过来，设对每一组完整的匹配数据，关系 `R.relN (toℕ k)`{.Agda} 都在相应的框架处被满足：塔的条目 `τ`{.Agda} 是 `ar`{.Agda} 与 `F`{.Agda} 的有序对，`C`{.Agda} 中的键 `c`{.Agda} 是 `ar`{.Agda} 与 `p`{.Agda} 的有序对，码 `p`{.Agda} 是 `# (toℕ k)`{.Agda} 与 `r`{.Agda} 的有序对，表的条目 `e`{.Agda} 是 `c`{.Agda} 与 `y`{.Agda} 的有序对，以及这些拆分的四个容器 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda} 与 `se`{.Agda}。那么 `k`{.Agda} 的子句被满足。每个容器以它所拆开的有序对命名：`sτ`{.Agda} 对应塔的条目 `τ`{.Agda}，`sc`{.Agda} 对应键 `c`{.Agda}，`sp`{.Agda} 对应码 `p`{.Agda}，`se`{.Agda} 对应表的条目 `e`{.Agda}；`s₁`{.Agda} 这样的下标留给子公式的条目。
<!--ja-->
**補題** (`clause-in`{.Agda}) 逆に、一致するデータの完全な組のすべてについて、関係 `R.relN (toℕ k)`{.Agda} が対応する枠で充足されるとする。すなわち、`ar`{.Agda} と `F`{.Agda} の対である塔の項目 `τ`{.Agda}、`ar`{.Agda} と `p`{.Agda} の対である `C`{.Agda} の鍵 `c`{.Agda}、`# (toℕ k)`{.Agda} と `r`{.Agda} の対である符号 `p`{.Agda}、`c`{.Agda} と `y`{.Agda} の対である表の項目 `e`{.Agda}、そしてこれらの分解の四つの容器 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda}、`se`{.Agda} である。すると `k`{.Agda} の節は充足される。各容器は、それが開く順序対にちなんで名付ける。`sτ`{.Agda} は塔の項目 `τ`{.Agda}、`sc`{.Agda} は鍵 `c`{.Agda}、`sp`{.Agda} は符号 `p`{.Agda}、`se`{.Agda} は表の項目 `e`{.Agda} に対応し、`s₁`{.Agda} のような添字は部分論理式の項目のために残しておく。
<!--/-->

```agda
  clause-in : (k : Fin 10)
            → ((τ ar F sτ c p sc r sp e y se : S) → τ .fst ∈ᵗ Ev → τ .fst ≡ pr (ar .fst) (F .fst)
               → c .fst ∈ᵗ Cv → c .fst ≡ pr (ar .fst) (p .fst) → p .fst ≡ pr (# (toℕ k)) (r .fst)
               → e .fst ∈ᵗ Tv → e .fst ≡ pr (c .fst) (y .fst)
```

<!--en-->
The frame at which the relation is read lists these twelve elements in the reverse of their binding order. Read from `γ`{.Agda} outwards, it holds the tower entry `τ`{.Agda} with its container `sτ`{.Agda} and its components `ar`{.Agda} and `F`{.Agda}; the key `c`{.Agda} with its container `sc`{.Agda} and its new component `p`{.Agda}; the code `p`{.Agda} with its container `sp`{.Agda} and its new component `r`{.Agda}; and the table entry `e`{.Agda} with its container `se`{.Agda} and its value `y`{.Agda}. A component that is already bound, such as `ar`{.Agda} in the key, is not bound again.
<!--zh-->
读出关系的框架把这十二个元素按约束次序的逆序排列。从 `γ`{.Agda} 向外读，它依次含有：塔的条目 `τ`{.Agda}，连同它的容器 `sτ`{.Agda} 与分量 `ar`{.Agda}、`F`{.Agda}；键 `c`{.Agda}，连同它的容器 `sc`{.Agda} 与新分量 `p`{.Agda}；码 `p`{.Agda}，连同它的容器 `sp`{.Agda} 与新分量 `r`{.Agda}；表的条目 `e`{.Agda}，连同它的容器 `se`{.Agda} 与值 `y`{.Agda}。已经约束过的分量，例如键中的 `ar`{.Agda}，不再重复约束。
<!--ja-->
関係を読む枠は、これら十二個の要素を束縛の順の逆に並べる。`γ`{.Agda} から外へ読むと、塔の項目 `τ`{.Agda} とその容器 `sτ`{.Agda}、成分 `ar`{.Agda} と `F`{.Agda}、次に鍵 `c`{.Agda} とその容器 `sc`{.Agda}、新しい成分 `p`{.Agda}、次に符号 `p`{.Agda} とその容器 `sp`{.Agda}、新しい成分 `r`{.Agda}、最後に表の項目 `e`{.Agda} とその容器 `se`{.Agda}、値 `y`{.Agda} がある。鍵の中の `ar`{.Agda} のようにすでに束縛された成分は、もう一度束縛されない。
<!--/-->

```agda
               → ⟨ (y ∷ se ∷ e ∷ r ∷ sp ∷ p ∷ sc ∷ c ∷ F ∷ ar ∷ sτ ∷ τ ∷ γ) ⊨ R.relN (toℕ k) ⟩♯)
            → ⟨ γ ⊨ Cl.clause k ⟩♯
```

<!--en-->
**Proof** The proof rebuilds the four nested universal statements from the outside in. The reader `bothAll-in`{.Agda} takes a tower entry and its decomposition, `sndAll-in`{.Agda} takes a key and its decomposition, a second `sndAll-in`{.Agda} takes the tag and the payload, and the last takes a table entry. Each introduction puts its new elements in front of the environment, and the containers it receives are the arguments `sτ`{.Agda}, `sc`{.Agda}, `sp`{.Agda} and `se`{.Agda} of the hypothesis. At the innermost step the hypothesis is applied, after the equation on `p`{.Agda} is moved from the tag position to the numeral by `tg k`{.Agda}.
<!--zh-->
**证明** 证明由外向内重建四个嵌套的全称陈述。读取式 `bothAll-in`{.Agda} 取塔的条目及其拆分，`sndAll-in`{.Agda} 取键及其拆分，第二个 `sndAll-in`{.Agda} 取标签与载荷，最后一个取表的条目。每次引入都把它的新元素放在环境之前，所得的容器就是假设的参数 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda} 与 `se`{.Agda}。在最内层应用假设，之前先用 `tg k`{.Agda} 把关于 `p`{.Agda} 的等式由标签位置改成数码。
<!--ja-->
**証明** 証明は四つの入れ子の全称的主張を外側から作り直す。読み取り式 `bothAll-in`{.Agda} は塔の項目とその分解を取り、`sndAll-in`{.Agda} は鍵とその分解を取り、二つ目の `sndAll-in`{.Agda} はタグとペイロードを取り、最後のものは表の項目を取る。各導入は新しい要素を環境の前に置き、受け取る容器は仮定の引数 `sτ`{.Agda}、`sc`{.Agda}、`sp`{.Agda}、`se`{.Agda} である。最も内側で仮定を適用するが、その前に `p`{.Agda} についての等式を `tg k`{.Agda} でタグ位置から数項へ移す。
<!--/-->

```agda
  clause-in k g τ τ∈ = bothAll-in i0 (inner4 k) (τ ∷ γ) (λ ar F sτ sτ∈ ar∈ F∈ eτ c c∈ →
    sndAll-in i0 i2 (inner7 k) (c ∷ F ∷ ar ∷ sτ ∷ τ ∷ γ) (λ p sc sc∈ p∈ ec →
      sndAll-in i0 (sh 7 (N k)) (inner9 k) (p ∷ sc ∷ c ∷ F ∷ ar ∷ sτ ∷ τ ∷ γ) (λ r sp sp∈ r∈ ep e e∈ →
        sndAll-in i0 i5 (R.relN (toℕ k)) (e ∷ r ∷ sp ∷ p ∷ sc ∷ c ∷ F ∷ ar ∷ sτ ∷ τ ∷ γ) (λ y se se∈ y∈ ee →
          g τ ar F sτ c p sc r sp e y se τ∈ eτ c∈ ec (ep ∙ cong (λ a → pr a (r .fst)) (tg k)) e∈ ee))))
```

<!--en-->
**Lemma** (`total-out`{.Agda}) If `Cl.total`{.Agda} is satisfied, then every key `c`{.Agda} in `C`{.Agda} has, under a sheaf existential, a value `y`{.Agda} such that the pair of `c`{.Agda} and `y`{.Agda} belongs to the table.
<!--zh-->
**引理** (`total-out`{.Agda}) 若 `Cl.total`{.Agda} 被满足，则 `C`{.Agda} 中的每个键 `c`{.Agda} 在层化存在量化之下都有一个值 `y`{.Agda}，使得 `c`{.Agda} 与 `y`{.Agda} 的有序对属于表。
<!--ja-->
**補題** (`total-out`{.Agda}) `Cl.total`{.Agda} が充足されているならば、`C`{.Agda} のすべての鍵 `c`{.Agda} について、層化存在量化の下で、`c`{.Agda} と `y`{.Agda} の対が表に属するような値 `y`{.Agda} がある。
<!--/-->

```agda
  total-out : ⟨ γ ⊨ Cl.total ⟩♯ → (c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ y ∶ S ] pr (c .fst) (y .fst) ∈ᵗ Tv ∥♯[ ℓ ]
```

<!--en-->
**Proof** For the key `c`{.Agda}, the totality statement is a sheaf existential of an entry `e`{.Agda} of the table with a decomposition. The reader `sndEx-out`{.Agda} opens that decomposition as `(c , y)`{.Agda}, so the membership of `e`{.Agda} in the table becomes the membership of the pair. The value `y`{.Agda} is found under a sheaf existential, and none is chosen.
<!--zh-->
**证明** 对键 `c`{.Agda}，全称性陈述是表的某个条目 `e`{.Agda} 连同一个拆分的层化存在量化。读取式 `sndEx-out`{.Agda} 把这个拆分展开成 `(c , y)`{.Agda}，于是 `e`{.Agda} 属于表就成了该有序对属于表。值 `y`{.Agda} 是在层化存在量化之下找到的，没有选定任何值。
<!--ja-->
**証明** 鍵 `c`{.Agda} について、全域性の主張は、分解を伴う表の項目 `e`{.Agda} の層化存在量化である。読み取り式 `sndEx-out`{.Agda} がその分解を `(c , y)`{.Agda} として開くので、`e`{.Agda} が表に属することは、その対が表に属することになる。値 `y`{.Agda} は層化存在量化の下で見つかり、選択は行われない。
<!--/-->

```agda
  total-out h c c∈ = rec∥
    (λ { (e , (e∈ , hs)) → map♯
      (λ { (y , s , (ee , _)) → y , subst (λ u → u ∈ᵗ Tv) ee e∈ })
      (sndEx-out i0 i1 ⊤̇ (e ∷ c ∷ γ) hs) })
    (h c c∈)
```

<!--en-->
**Lemma** (`total-in`{.Agda}) Conversely, if every key in `C`{.Agda} has, under a sheaf existential, a value whose pair with it belongs to the table, then `Cl.total`{.Agda} is satisfied.
<!--zh-->
**引理** (`total-in`{.Agda}) 反过来，若 `C`{.Agda} 中的每个键在层化存在量化之下都有一个值，使它与该键的有序对属于表，则 `Cl.total`{.Agda} 被满足。
<!--ja-->
**補題** (`total-in`{.Agda}) 逆に、`C`{.Agda} のすべての鍵について、層化存在量化の下で、その鍵との対が表に属する値があるならば、`Cl.total`{.Agda} は充足される。
<!--/-->

```agda
  total-in : ((c : S) → c .fst ∈ᵗ Cv → ∥ Σ[ y ∶ S ] pr (c .fst) (y .fst) ∈ᵗ Tv ∥♯[ ℓ ]) → ⟨ γ ⊨ Cl.total ⟩♯
```

<!--en-->
**Proof** For a key `c`{.Agda}, `map♯`{.Agda} transports the given value inside the sheaf existential. The entry is made an element of `S`{.Agda} from its membership by `down`{.Agda}, `fillSnd`{.Agda} supplies its decomposition as `(c , y)`{.Agda} with the container, and the remaining body is truth, which holds by the identity.
<!--zh-->
**证明** 对键 `c`{.Agda}，`map♯`{.Agda} 在层化存在量化内部传送所给的值。条目由它的成员关系经 `down`{.Agda} 成为 `S`{.Agda} 的元素，`fillSnd`{.Agda} 连同容器给出它拆成 `(c , y)`{.Agda} 的分解，余下的主体是真，由恒等函数成立。
<!--ja-->
**証明** 鍵 `c`{.Agda} について、`map♯`{.Agda} が与えられた値を層化存在量化の内側で運ぶ。項目はその所属から `down`{.Agda} で `S`{.Agda} の要素となり、`fillSnd`{.Agda} が容器とともにその `(c , y)`{.Agda} としての分解を与え、残る本体は真であり、恒等関数で成り立つ。
<!--/-->

```agda
  total-in g c c∈ = map♯
    (λ { (y , mem) → down (lookup T γ) (pr (c .fst) (y .fst)) mem
       , ( mem , fillSnd i0 (down (lookup T γ) (pr (c .fst) (y .fst)) mem ∷ c ∷ γ) c y refl ⊤̇ (λ b → b) i1 refl ) })
    (g c c∈)
```

<!--en-->
**Lemma** (`onC-out`{.Agda}) If `Cl.onC`{.Agda} is satisfied, then every entry `e`{.Agda} of the table decomposes, under a sheaf existential, as a pair of a key `c`{.Agda} in `C`{.Agda} and a value `y`{.Agda}.
<!--zh-->
**引理** (`onC-out`{.Agda}) 若 `Cl.onC`{.Agda} 被满足，则表的每个条目 `e`{.Agda} 在层化存在量化之下都拆成 `C`{.Agda} 中的键 `c`{.Agda} 与一个值 `y`{.Agda} 的有序对。
<!--ja-->
**補題** (`onC-out`{.Agda}) `Cl.onC`{.Agda} が充足されているならば、表のすべての項目 `e`{.Agda} は、層化存在量化の下で、`C`{.Agda} の鍵 `c`{.Agda} と値 `y`{.Agda} の対に分解される。
<!--/-->

```agda
  onC-out : ⟨ γ ⊨ Cl.onC ⟩♯ → (e : S) → e .fst ∈ᵗ Tv
          → ∥ Σ[ c ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (c .fst) (y .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ]
```

<!--en-->
**Proof** For the entry `e`{.Agda}, the condition is satisfaction of a `bothEx`{.Agda} statement. The reader `bothEx-out`{.Agda} opens it, and `map♯`{.Agda} drops the container and keeps the components, the equation and the membership of the key.
<!--zh-->
**证明** 对条目 `e`{.Agda}，这个条件是一条 `bothEx`{.Agda} 陈述的被满足。读取式 `bothEx-out`{.Agda} 把它展开，`map♯`{.Agda} 丢掉容器，保留分量、等式和键的成员关系。
<!--ja-->
**証明** 項目 `e`{.Agda} について、この条件は `bothEx`{.Agda} の主張の充足である。読み取り式 `bothEx-out`{.Agda} がそれを開き、`map♯`{.Agda} が容器を捨て、成分、等式、鍵の所属を残す。
<!--/-->

```agda
  onC-out h e e∈ = map♯ (λ { (c , y , s , (ee , c∈)) → c , y , (ee , c∈) })
    (bothEx-out i0 (var i1 ∈̇ var (sh 4 C)) (e ∷ γ) (h e e∈))
```

<!--en-->
**Lemma** (`onC-in`{.Agda}) Conversely, if every entry of the table decomposes, under a sheaf existential, as a pair of a key in `C`{.Agda} and a value, then `Cl.onC`{.Agda} is satisfied.
<!--zh-->
**引理** (`onC-in`{.Agda}) 反过来，若表的每个条目在层化存在量化之下都拆成 `C`{.Agda} 中的键与一个值的有序对，则 `Cl.onC`{.Agda} 被满足。
<!--ja-->
**補題** (`onC-in`{.Agda}) 逆に、表のすべての項目が、層化存在量化の下で、`C`{.Agda} の鍵と値の対に分解されるならば、`Cl.onC`{.Agda} は充足される。
<!--/-->

```agda
  onC-in : ((e : S) → e .fst ∈ᵗ Tv → ∥ Σ[ c ∶ S ] Σ[ y ∶ S ] ((e .fst ≡ pr (c .fst) (y .fst)) × c .fst ∈ᵗ Cv) ∥♯[ ℓ ])
         → ⟨ γ ⊨ Cl.onC ⟩♯
```

<!--en-->
**Proof** The statement to prove is a truth value, so `recΩ`{.Agda} eliminates the given sheaf existential, and `fillBoth`{.Agda} rebuilds the satisfaction of the `bothEx`{.Agda} statement from the key, the value, the equation and the membership of the key.
<!--zh-->
**证明** 要证的陈述是真值，所以 `recΩ`{.Agda} 消去所给的层化存在量化，`fillBoth`{.Agda} 再由键、值、等式和键的成员关系重建 `bothEx`{.Agda} 陈述的被满足。
<!--ja-->
**証明** 示すべき主張は真理値なので、`recΩ`{.Agda} が与えられた層化存在量化を除去し、`fillBoth`{.Agda} が鍵、値、等式、鍵の所属から `bothEx`{.Agda} の主張の充足を作り直す。
<!--/-->

```agda
  onC-in g e e∈ = recΩ ((e ∷ γ) ⊨ bothEx i0 (var i1 ∈̇ var (sh 4 C)))
    (λ { (c , y , (ee , c∈)) → fillBoth i0 (e ∷ γ) c y ee (var i1 ∈̇ var (sh 4 C)) c∈ })
    (g e e∈)
```

</div>
</details>

<!--en-->
## Reading the constructor relations

The relations of the module `Rel`{.Agda} are read in a frame of twelve positions. The module `RelRead`{.Agda} fixes the table `T`{.Agda}, the bounding set `w`{.Agda}, the tags `N`{.Agda}, and an environment `δ`{.Agda} that has twelve more positions than the `m`{.Agda} outer ones. In this frame the value `y`{.Agda} is at position 0, the payload `r`{.Agda} at position 3, the set `F`{.Agda} at position 8 and the arity `ar`{.Agda} at position 9. For each kind of constructor, one pair of readers says that the relation is satisfied exactly when, for every matching lookup of the values of subformulas, the value `y`{.Agda} is described extensionally by the body of that constructor.
<!--zh-->
## 读取构造子的关系

模块 `Rel`{.Agda} 的各条关系在一个十二个位置的框架中读取。模块 `RelRead`{.Agda} 固定表 `T`{.Agda}、界集 `w`{.Agda}、标签 `N`{.Agda}，以及一个比 `m`{.Agda} 个外层位置多十二个位置的环境 `δ`{.Agda}。在这个框架中，值 `y`{.Agda} 在位置 0，载荷 `r`{.Agda} 在位置 3，集合 `F`{.Agda} 在位置 8，元数 `ar`{.Agda} 在位置 9。对每一类构造子，有一对读取引理说：关系被满足，恰当对子公式的值的每一次匹配查找，值 `y`{.Agda} 都由该构造子的主体按外延描述。
<!--ja-->
## 構成子の関係を読む

モジュール `Rel`{.Agda} の関係は十二個の位置の枠で読まれる。モジュール `RelRead`{.Agda} は、表 `T`{.Agda}、上限の集合 `w`{.Agda}、タグ `N`{.Agda}、そして `m`{.Agda} 個の外側の位置より十二個多い位置をもつ環境 `δ`{.Agda} を固定する。この枠では、値 `y`{.Agda} が位置 0、ペイロード `r`{.Agda} が位置 3、集合 `F`{.Agda} が位置 8、アリティ `ar`{.Agda} が位置 9 にある。構成子の種類ごとに一対の読み取り補題があり、関係が充足されることは、部分論理式の値のあらゆる一致する参照について、値 `y`{.Agda} がその構成子の本体によって外延的に記述されることと同値である、と述べる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module RelRead {m : ℕ} (T w : Fin m) (N : Fin 10 → Fin m) (δ : Vec S (12 + m)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `R`{.Agda} again instantiates the relations at the table and the bounding set.
<!--zh-->
模块 `R`{.Agda} 再次在表和界集处实例化各条关系。
<!--ja-->
モジュール `R`{.Agda} は、表と上限の集合で関係を再び具体化する。
<!--/-->

```agda
  private module R = Rel T w N
```

<!--en-->
Four names pick out the elements at the positions the relations use: the value `y`{.Agda}, the payload `r`{.Agda}, the set `F`{.Agda} of environments and the arity `ar`{.Agda}.
<!--zh-->
四个名字取出关系所用位置处的元素：值 `y`{.Agda}、载荷 `r`{.Agda}、环境集合 `F`{.Agda} 与元数 `ar`{.Agda}。
<!--ja-->
四つの名前が、関係が使う位置にある要素を取り出す。値 `y`{.Agda}、ペイロード `r`{.Agda}、環境の集合 `F`{.Agda}、アリティ `ar`{.Agda} である。
<!--/-->

```agda
  private
    y = lookup i0 δ
    r = lookup i3 δ
    F = lookup i8 δ
    ar = lookup i9 δ
```

<!--en-->
Three more name the underlying sets of the table, the arity and the payload.
<!--zh-->
再有三个名字给表、元数与载荷的[底层]{.gloss}集合命名。
<!--ja-->
さらに三つの名前が、表、アリティ、ペイロードの基礎となる集合を名付ける。
<!--/-->

```agda
    Tv = (lookup (sh 12 T) δ) .fst
    A = ar .fst
    Rv = r .fst
```

<!--en-->
**Definition** (`Ext`{.Agda}) For an environment `env`{.Agda} and a formula `φ`{.Agda} with one more variable, `Ext env φ`{.Agda} is the extensional fact that the value `y`{.Agda} is the part of `F`{.Agda} cut out by satisfaction of `φ`{.Agda} at `z ∷ env`{.Agda}. It is what `extB-out`{.Agda} and `extB-in`{.Agda} produce and consume for the value at position 0.
<!--zh-->
**定义** (`Ext`{.Agda}) 对环境 `env`{.Agda} 与多含一个变元的公式 `φ`{.Agda}，`Ext env φ`{.Agda} 是这样的外延事实：值 `y`{.Agda} 是 `F`{.Agda} 中由 `φ`{.Agda} 在 `z ∷ env`{.Agda} 处的被满足所截出的部分。它正是 `extB-out`{.Agda} 与 `extB-in`{.Agda} 对位置 0 的值所产生与消耗的东西。
<!--ja-->
**定義** (`Ext`{.Agda}) 環境 `env`{.Agda} と変数が一つ多い論理式 `φ`{.Agda} に対し、`Ext env φ`{.Agda} は、値 `y`{.Agda} がちょうど `F`{.Agda} のうち `φ`{.Agda} の `z ∷ env`{.Agda} での充足で切り出される部分である、という外延的事実である。これは `extB-out`{.Agda} と `extB-in`{.Agda} が位置 0 の値について生み出し、消費するものである。
<!--/-->

```agda
  Ext : ∀ {k} (env : Vec S k) (φ : Formula S (1 + k)) → Type (ℓ-suc ℓ)
  Ext env φ = ExtFact (y .fst) (F .fst) (λ z → ⟨ (z ∷ env) ⊨ φ ⟩♯)
```

<!--en-->
**Lemma** (`bin-out`{.Agda}) Let `op`{.Agda} be a binary connective and suppose `R.binRel op`{.Agda} is satisfied. Let the payload be the pair of `a`{.Agda} and `b`{.Agda}, and let `(c₁ , y₁)`{.Agda} and `(c₂ , y₂)`{.Agda} be entries of the table whose keys are the pairs of the arity with `a`{.Agda} and with `b`{.Agda}. Then, under a sheaf existential, there are a container `s`{.Agda} of the payload, entries `e₁`{.Agda} and `e₂`{.Agda} of the table as elements of `S`{.Agda} with their containers `s₁`{.Agda} and `s₂`{.Agda}, such that `Ext`{.Agda} holds for the body `R.binBody op`{.Agda} at the extension by these eleven elements.
<!--zh-->
**引理** (`bin-out`{.Agda}) 设 `op`{.Agda} 是二元联结词，并设 `R.binRel op`{.Agda} 被满足。设载荷是 `a`{.Agda} 与 `b`{.Agda} 的有序对，`(c₁ , y₁)`{.Agda} 与 `(c₂ , y₂)`{.Agda} 是表的条目，其键分别是元数与 `a`{.Agda}、元数与 `b`{.Agda} 的有序对。那么在层化存在量化之下，存在载荷的容器 `s`{.Agda}、作为 `S`{.Agda} 的元素的表的条目 `e₁`{.Agda} 与 `e₂`{.Agda} 及其容器 `s₁`{.Agda} 与 `s₂`{.Agda}，使得 `Ext`{.Agda} 对主体 `R.binBody op`{.Agda} 在添上这十一个元素的扩展处成立。
<!--ja-->
**補題** (`bin-out`{.Agda}) `op`{.Agda} を二項結合子とし、`R.binRel op`{.Agda} が充足されているとする。ペイロードを `a`{.Agda} と `b`{.Agda} の対とし、`(c₁ , y₁)`{.Agda} と `(c₂ , y₂)`{.Agda} を、鍵がそれぞれアリティと `a`{.Agda}、アリティと `b`{.Agda} の対である表の項目とする。すると層化存在量化の下で、ペイロードの容器 `s`{.Agda}、`S`{.Agda} の要素としての表の項目 `e₁`{.Agda} と `e₂`{.Agda}、およびそれらの容器 `s₁`{.Agda} と `s₂`{.Agda} があって、これら十一個の要素による拡張において、本体 `R.binBody op`{.Agda} について `Ext`{.Agda} が成り立つ。
<!--/-->

```agda
  bin-out : (op : ∀ {j} → Formula S j → Formula S j → Formula S j) → ⟨ δ ⊨ R.binRel op ⟩♯
          → (a b c₁ y₁ c₂ y₂ : S) → Rv ≡ pr (a .fst) (b .fst)
          → pr (c₁ .fst) (y₁ .fst) ∈ᵗ Tv → c₁ .fst ≡ pr A (a .fst)
          → pr (c₂ .fst) (y₂ .fst) ∈ᵗ Tv → c₂ .fst ≡ pr A (b .fst)
```

<!--en-->
The conclusion binds eleven elements in the order of the formula: the container `s`{.Agda} of the payload and its components `a`{.Agda} and `b`{.Agda}, then for each lookup the entry, its container, its key and its value. The keys and values are given in the hypotheses; under the sheaf existential, the new data are the containers and the entries as elements of `S`{.Agda}.
<!--zh-->
结论按公式中的次序约束十一个元素：载荷的容器 `s`{.Agda} 及其分量 `a`{.Agda}、`b`{.Agda}，然后对每个查找依次是条目、它的容器、它的键和它的值。键与值在假设中已经给出；在层化存在量化之下，新的数据是各个容器，以及作为 `S`{.Agda} 的元素的各个条目。
<!--ja-->
結論は論理式の順に十一個の要素を束縛する。ペイロードの容器 `s`{.Agda} とその成分 `a`{.Agda}、`b`{.Agda}、続いて各参照について項目、その容器、その鍵、その値である。鍵と値は仮定で与えられている。層化存在量化の下で新しいデータとなるのは、各容器と `S`{.Agda} の要素としての各項目である。
<!--/-->

```agda
          → ∥ Σ[ s ∶ S ] Σ[ s₁ ∶ S ] Σ[ e₁ ∶ S ] Σ[ s₂ ∶ S ] Σ[ e₂ ∶ S ]
              Ext (y₂ ∷ c₂ ∷ s₂ ∷ e₂ ∷ y₁ ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ) (R.binBody op) ∥♯[ ℓ ]
```

<!--en-->
**Proof** All the witnesses are given explicitly and inserted by `∣_∣♯`{.Agda}: the container of the payload, the two entries made from their membership proofs, and the containers of their decompositions.
<!--zh-->
**证明** 所有见证都明确给出，并由 `∣_∣♯`{.Agda} 放入：载荷的容器、由成员关系证明造出的两个条目，以及它们的拆分的容器。
<!--ja-->
**証明** すべての証人は明示的に与えられ、`∣_∣♯`{.Agda} で挿入される。ペイロードの容器、所属の証明から作った二つの項目、それらの分解の容器である。
<!--/-->

```agda
  bin-out op h a b c₁ y₁ c₂ y₂ er mem₁ e₁ mem₂ e₂ =
    ∣ container r a b er .fst , container e₁S c₁ y₁ refl .fst , e₁S , container e₂S c₂ y₂ refl .fst , e₂S ,
```

<!--en-->
The extensional fact comes from the satisfied relation in three steps. The term writes them from the outside in, so the two applications of `subAt-out`{.Agda}, one for each lookup, enclose the first step.
<!--zh-->
外延事实分三步由被满足的关系得到。项把这三步由外向内写出，所以两次 `subAt-out`{.Agda} 的应用 (每个查找一次) 包住了第一步。
<!--ja-->
外延的事実は、充足された関係から三段階で得られる。項はそれらを外から内へ書くので、各参照に一度ずつの二つの `subAt-out`{.Agda} の適用が、第一段階を包む。
<!--/-->

```agda
      subAt-out (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)) δ19
        (subAt-out (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op))) δ15
```

<!--en-->
The first step is the reader `useBoth`{.Agda}, which opens the payload as `(a , b)`{.Agda} and leaves the first lookup. The inner `subAt-out`{.Agda}, applied to the entry for `a`{.Agda}, leaves the second lookup, and the outer one, applied to the entry for `b`{.Agda}, leaves the description by `extB`{.Agda}, which `Ext`{.Agda} states.
<!--zh-->
第一步是读取式 `useBoth`{.Agda}，它把载荷拆成 `(a , b)`{.Agda}，留下第一个查找。内层的 `subAt-out`{.Agda} 作用于 `a`{.Agda} 的条目，留下第二个查找；外层的作用于 `b`{.Agda} 的条目，留下 `extB`{.Agda} 的描述，这正是 `Ext`{.Agda} 所陈述的。
<!--ja-->
第一段階は読み取り式 `useBoth`{.Agda} で、ペイロードを `(a , b)`{.Agda} として開き、最初の参照を残す。内側の `subAt-out`{.Agda} を `a`{.Agda} の項目に適用すると二つ目の参照が残り、外側のものを `b`{.Agda} の項目に適用すると `extB`{.Agda} による記述が残る。これが `Ext`{.Agda} の述べるものである。
<!--/-->

```agda
          (useBoth i3 δ a b er (subAt (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)))) h)
          c₁ y₁ mem₁ e₁)
        c₂ y₂ mem₂ e₂ ∣♯
```

<!--en-->
The environment `δ15`{.Agda} puts the components `b`{.Agda} and `a`{.Agda} and the container of the payload in front of the frame.
<!--zh-->
环境 `δ15`{.Agda} 把分量 `b`{.Agda} 与 `a`{.Agda} 以及载荷的容器放在框架之前。
<!--ja-->
環境 `δ15`{.Agda} は、成分 `b`{.Agda} と `a`{.Agda} およびペイロードの容器を枠の前に置く。
<!--/-->

```agda
    where
    δ15 : Vec S (15 + m)
    δ15 = b ∷ a ∷ container r a b er .fst ∷ δ
```

<!--en-->
The first entry becomes an element `e₁S`{.Agda} of `S`{.Agda}, made by `down`{.Agda} from its membership proof at the shifted table position.
<!--zh-->
第一个条目成为 `S`{.Agda} 的元素 `e₁S`{.Agda}，由它在移位后的表位置处的成员关系证明经 `down`{.Agda} 造出。
<!--ja-->
最初の項目は、移動した表の位置での所属の証明から `down`{.Agda} で作られる `S`{.Agda} の要素 `e₁S`{.Agda} になる。
<!--/-->

```agda
    e₁S : S
    e₁S = down (lookup (sh 15 T) δ15) (pr (c₁ .fst) (y₁ .fst)) mem₁
```

<!--en-->
The environment `δ19`{.Agda} adds `y₁`{.Agda}, the key `c₁`{.Agda}, their container and the first entry.
<!--zh-->
环境 `δ19`{.Agda} 再加上 `y₁`{.Agda}、键 `c₁`{.Agda}、它们的容器与第一个条目。
<!--ja-->
環境 `δ19`{.Agda} は、`y₁`{.Agda}、鍵 `c₁`{.Agda}、それらの容器、最初の項目を加える。
<!--/-->

```agda
    δ19 : Vec S (19 + m)
    δ19 = y₁ ∷ c₁ ∷ container e₁S c₁ y₁ refl .fst ∷ e₁S ∷ δ15
```

<!--en-->
The second entry becomes the element `e₂S`{.Agda} in the same way, now at the table position of `δ19`{.Agda}.
<!--zh-->
第二个条目以同样的方式成为元素 `e₂S`{.Agda}，这次在 `δ19`{.Agda} 的表位置处。
<!--ja-->
二つ目の項目も同じ仕方で要素 `e₂S`{.Agda} になるが、今度は `δ19`{.Agda} の表の位置においてである。
<!--/-->

```agda
    e₂S : S
    e₂S = down (lookup (sh 19 T) δ19) (pr (c₂ .fst) (y₂ .fst)) mem₂
```

<!--en-->
**Lemma** (`bin-in`{.Agda}) Conversely, suppose that for every complete matching, namely the components `a`{.Agda} and `b`{.Agda} of the payload with the container, and the entries `(c₁ , y₁)`{.Agda} and `(c₂ , y₂)`{.Agda} with their containers and the equations on their keys, the fact `Ext`{.Agda} holds for the body `R.binBody op`{.Agda} at the corresponding extension. Then `R.binRel op`{.Agda} is satisfied.
<!--zh-->
**引理** (`bin-in`{.Agda}) 反过来，设对每一组完整的匹配，即载荷的分量 `a`{.Agda} 与 `b`{.Agda} 及其容器，以及条目 `(c₁ , y₁)`{.Agda} 与 `(c₂ , y₂)`{.Agda} 连同它们的容器和关于键的等式，事实 `Ext`{.Agda} 都对主体 `R.binBody op`{.Agda} 在相应的扩展处成立。那么 `R.binRel op`{.Agda} 被满足。
<!--ja-->
**補題** (`bin-in`{.Agda}) 逆に、一致するすべての完全な組、すなわちペイロードの成分 `a`{.Agda} と `b`{.Agda} とその容器、項目 `(c₁ , y₁)`{.Agda} と `(c₂ , y₂)`{.Agda} とそれらの容器および鍵についての等式について、対応する拡張で本体 `R.binBody op`{.Agda} に対する `Ext`{.Agda} が成り立つとする。すると `R.binRel op`{.Agda} は充足される。
<!--/-->

```agda
  bin-in : (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
         → ((a b s c₁ y₁ s₁ e₁ c₂ y₂ s₂ e₂ : S) → Rv ≡ pr (a .fst) (b .fst)
            → e₁ .fst ∈ᵗ Tv → e₁ .fst ≡ pr (c₁ .fst) (y₁ .fst) → c₁ .fst ≡ pr A (a .fst)
```

<!--en-->
The second lookup contributes the same three hypotheses for the entry `e₂`{.Agda} and its key `c₂`{.Agda}. The extension at which `Ext`{.Agda} is required is the same eleven-element environment as in `bin-out`{.Agda}, so the two lemmas meet at the same fact.
<!--zh-->
第二个查找为条目 `e₂`{.Agda} 及其键 `c₂`{.Agda} 提供同样的三个假设。要求 `Ext`{.Agda} 成立的扩展与 `bin-out`{.Agda} 中的是同一个十一元素环境，所以两个引理落在同一个事实上。
<!--ja-->
二つ目の参照は、項目 `e₂`{.Agda} とその鍵 `c₂`{.Agda} について同じ三つの仮定を与える。`Ext`{.Agda} が要求される拡張は `bin-out`{.Agda} と同じ十一個の要素の環境なので、二つの補題は同じ事実で出会う。
<!--/-->

```agda
            → e₂ .fst ∈ᵗ Tv → e₂ .fst ≡ pr (c₂ .fst) (y₂ .fst) → c₂ .fst ≡ pr A (b .fst)
            → Ext (y₂ ∷ c₂ ∷ s₂ ∷ e₂ ∷ y₁ ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ) (R.binBody op))
         → ⟨ δ ⊨ R.binRel op ⟩♯
```

<!--en-->
**Proof** The reader `bothAll-in`{.Agda} opens the payload: it supplies the components `a`{.Agda} and `b`{.Agda}, their container `s`{.Agda} with the memberships, and the equation `er`{.Agda} of the payload with their pair.
<!--zh-->
**证明** 读取式 `bothAll-in`{.Agda} 拆开载荷：它给出分量 `a`{.Agda}、`b`{.Agda}，它们的容器 `s`{.Agda} 及成员关系，以及载荷与它们的有序对相等的等式 `er`{.Agda}。
<!--ja-->
**証明** 読み取り式 `bothAll-in`{.Agda} がペイロードを開く。成分 `a`{.Agda} と `b`{.Agda}、それらの容器 `s`{.Agda} と所属、そしてペイロードがそれらの対に等しいという等式 `er`{.Agda} を与える。
<!--/-->

```agda
  bin-in op g = bothAll-in i3 (subAt (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)))) δ
    (λ a b s s∈ a∈ b∈ er →
```

<!--en-->
Then `subAt-in`{.Agda} is applied twice, once for each lookup, with the same nesting as in the formula. The first application handles the lookup for `a`{.Agda} and supplies the entry `e₁`{.Agda} with its key, its value, its container, its membership in the table and its two equations.
<!--zh-->
随后 `subAt-in`{.Agda} 应用两次，每个查找一次，嵌套的方式与公式中相同。第一次处理 `a`{.Agda} 的查找，给出条目 `e₁`{.Agda} 及其键、值、容器、属于表的证明和两个等式。
<!--ja-->
続いて `subAt-in`{.Agda} が各参照について一度ずつ、論理式と同じ入れ子で二度適用される。一度目は `a`{.Agda} の参照を扱い、項目 `e₁`{.Agda} とその鍵、値、容器、表への所属、二つの等式を与える。
<!--/-->

```agda
      subAt-in (sh 15 T) i12 i1 (subAt (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op))) (b ∷ a ∷ s ∷ δ)
        (λ c₁ y₁ s₁ e₁ e₁∈ ee₁ e₁' →
```

<!--en-->
The second application handles the lookup for `b`{.Agda} in the environment extended by the first entry. At the innermost step the hypothesis `g`{.Agda} receives all the data collected on the way, and its extensional fact closes the second lookup.
<!--zh-->
第二次在由第一个条目扩展的环境中处理 `b`{.Agda} 的查找。在最内层，假设 `g`{.Agda} 接收沿途收集到的全部数据，它的外延事实闭合第二个查找。
<!--ja-->
二度目は、最初の項目で拡張した環境で `b`{.Agda} の参照を扱う。最も内側で、仮定 `g`{.Agda} は途中で集めたすべてのデータを受け取り、その外延的事実が二つ目の参照を閉じる。
<!--/-->

```agda
          subAt-in (sh 19 T) i16 i4 (extB i11 i19 (R.binBody op)) (y₁ ∷ c₁ ∷ s₁ ∷ e₁ ∷ b ∷ a ∷ s ∷ δ)
            (λ c₂ y₂ s₂ e₂ e₂∈ ee₂ e₂' →
              g a b s c₁ y₁ s₁ e₁ c₂ y₂ s₂ e₂ er e₁∈ ee₁ e₁' e₂∈ ee₂ e₂')))
```

<!--en-->
**Lemma** (`qu-out`{.Agda}) Let `q`{.Agda} be an unbounded quantifier and suppose `R.quRel q`{.Agda} is satisfied. Let `(c₁ , y₁)`{.Agda} be an entry of the table whose key is the pair of `ar₊`{.Agda} and the payload, where `ar₊`{.Agda} is the successor of the arity. Then, under a sheaf existential, there are containers `s`{.Agda} and `s'`{.Agda} and an entry `e'`{.Agda} of the table such that `Ext`{.Agda} holds for the body `R.quBody q`{.Agda} at the extension of the frame by `ar₊`{.Agda}, `s'`{.Agda}, `y₁`{.Agda}, `c₁`{.Agda}, `s`{.Agda} and `e'`{.Agda}.
<!--zh-->
**引理** (`qu-out`{.Agda}) 设 `q`{.Agda} 是无界量词，并设 `R.quRel q`{.Agda} 被满足。设 `(c₁ , y₁)`{.Agda} 是表的条目，其键是 `ar₊`{.Agda} 与载荷的有序对，其中 `ar₊`{.Agda} 是元数的后继。那么在层化存在量化之下，存在容器 `s`{.Agda} 与 `s'`{.Agda} 以及表的条目 `e'`{.Agda}，使得 `Ext`{.Agda} 对主体 `R.quBody q`{.Agda} 在框架添上 `ar₊`{.Agda}、`s'`{.Agda}、`y₁`{.Agda}、`c₁`{.Agda}、`s`{.Agda} 与 `e'`{.Agda} 的扩展处成立。
<!--ja-->
**補題** (`qu-out`{.Agda}) `q`{.Agda} を非有界量化子とし、`R.quRel q`{.Agda} が充足されているとする。`(c₁ , y₁)`{.Agda} を、鍵が `ar₊`{.Agda} とペイロードの対であり、`ar₊`{.Agda} がアリティの後者である表の項目とする。すると層化存在量化の下で、容器 `s`{.Agda} と `s'`{.Agda}、および表の項目 `e'`{.Agda} があって、枠を `ar₊`{.Agda}、`s'`{.Agda}、`y₁`{.Agda}、`c₁`{.Agda}、`s`{.Agda}、`e'`{.Agda} で拡張したところで、本体 `R.quBody q`{.Agda} に対する `Ext`{.Agda} が成り立つ。
<!--/-->

```agda
  qu-out : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j) → ⟨ δ ⊨ R.quRel q ⟩♯
         → (c₁ y₁ ar₊ : S) → pr (c₁ .fst) (y₁ .fst) ∈ᵗ Tv → c₁ .fst ≡ pr (ar₊ .fst) Rv → ar₊ .fst ≡ sucV A
         → ∥ Σ[ s ∶ S ] Σ[ s' ∶ S ] Σ[ e' ∶ S ] Ext (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) (R.quBody q) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The payload of an unbounded quantifier is already the code of its body, so the satisfied relation is a `subSucAt`{.Agda} statement and `subSucAt-out`{.Agda} gives the extensional fact directly. The witnesses are the two containers and the entry, inserted by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 无界量词的载荷本来就是其主体的码，所以被满足的关系是一条 `subSucAt`{.Agda} 陈述，`subSucAt-out`{.Agda} 直接给出外延事实。见证是两个容器和条目，由 `∣_∣♯`{.Agda} 放入。
<!--ja-->
**証明** 非有界量化子のペイロードはそのまま本体の符号なので、充足された関係は `subSucAt`{.Agda} の主張であり、`subSucAt-out`{.Agda} が外延的事実を直接与える。証人は二つの容器と項目であり、`∣_∣♯`{.Agda} で挿入される。
<!--/-->

```agda
  qu-out q h c₁ y₁ ar₊ mem e es =
    ∣ container e'S c₁ y₁ refl .fst , container c₁ ar₊ r e .fst , e'S
    , subSucAt-out (sh 12 T) i9 i3 (extB i6 i14 (R.quBody q)) δ h c₁ y₁ ar₊ mem e es ∣♯
    where
```

<!--en-->
As before, the entry becomes an element `e'S`{.Agda} of `S`{.Agda} by `down`{.Agda}.
<!--zh-->
和前面一样，条目经 `down`{.Agda} 成为 `S`{.Agda} 的元素 `e'S`{.Agda}。
<!--ja-->
先と同じく、項目は `down`{.Agda} によって `S`{.Agda} の要素 `e'S`{.Agda} になる。
<!--/-->

```agda
    e'S : S
    e'S = down (lookup (sh 12 T) δ) (pr (c₁ .fst) (y₁ .fst)) mem
```

<!--en-->
**Lemma** (`qu-in`{.Agda}) Conversely, suppose `Ext`{.Agda} holds for the body `R.quBody q`{.Agda} at the extension by `ar₊`{.Agda}, `s'`{.Agda}, `y₁`{.Agda}, `c₁`{.Agda}, `s`{.Agda} and `e'`{.Agda}, for every entry `e'`{.Agda} of the table that is the pair of `c₁`{.Agda} and `y₁`{.Agda}, whose key is the pair of `ar₊`{.Agda} and the payload, with `ar₊`{.Agda} the successor of the arity. Then `R.quRel q`{.Agda} is satisfied.
<!--zh-->
**引理** (`qu-in`{.Agda}) 反过来，设对表的每个条目 `e'`{.Agda}，只要它是 `c₁`{.Agda} 与 `y₁`{.Agda} 的有序对，其键是 `ar₊`{.Agda} 与载荷的有序对，且 `ar₊`{.Agda} 是元数的后继，`Ext`{.Agda} 就对主体 `R.quBody q`{.Agda} 在添上 `ar₊`{.Agda}、`s'`{.Agda}、`y₁`{.Agda}、`c₁`{.Agda}、`s`{.Agda} 与 `e'`{.Agda} 的扩展处成立。那么 `R.quRel q`{.Agda} 被满足。
<!--ja-->
**補題** (`qu-in`{.Agda}) 逆に、`c₁`{.Agda} と `y₁`{.Agda} の対であり、鍵が `ar₊`{.Agda} とペイロードの対で、`ar₊`{.Agda} がアリティの後者であるような表の各項目 `e'`{.Agda} について、`ar₊`{.Agda}、`s'`{.Agda}、`y₁`{.Agda}、`c₁`{.Agda}、`s`{.Agda}、`e'`{.Agda} による拡張で本体 `R.quBody q`{.Agda} に対する `Ext`{.Agda} が成り立つとする。すると `R.quRel q`{.Agda} は充足される。
<!--/-->

```agda
  qu-in : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
        → ((c₁ y₁ ar₊ s s' e' : S) → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (y₁ .fst)
           → c₁ .fst ≡ pr (ar₊ .fst) Rv → ar₊ .fst ≡ sucV A
           → Ext (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s ∷ e' ∷ δ) (R.quBody q))
        → ⟨ δ ⊨ R.quRel q ⟩♯
```

<!--en-->
**Proof** Since the payload is the code of the body, the hypothesis is exactly what `subSucAt-in`{.Agda} expects.
<!--zh-->
**证明** 由于载荷就是主体的码，假设恰是 `subSucAt-in`{.Agda} 所期待的。
<!--ja-->
**証明** ペイロードが本体の符号なので、仮定はちょうど `subSucAt-in`{.Agda} が期待するものである。
<!--/-->

```agda
  qu-in q g = subSucAt-in (sh 12 T) i9 i3 (extB i6 i14 (R.quBody q)) δ g
```

<!--en-->
**Lemma** (`bq-out`{.Agda}) Let `q`{.Agda} and `op`{.Agda} be the quantifier and the connective of a bounded quantifier and suppose `R.bqRel q op`{.Agda} is satisfied. Let the payload be the pair of `t`{.Agda} and `a`{.Agda}, and let `(c₁ , y₁)`{.Agda} be an entry of the table whose key is the pair of `ar₊`{.Agda} and `a`{.Agda}, with `ar₊`{.Agda} the successor of the arity. Then, under a sheaf existential, there are containers `s`{.Agda}, `s₁`{.Agda} and `s'`{.Agda} and an entry `e'`{.Agda} of the table such that `Ext`{.Agda} holds for the body `R.bqBody q op`{.Agda} at the corresponding extension.
<!--zh-->
**引理** (`bq-out`{.Agda}) 设 `q`{.Agda} 与 `op`{.Agda} 是有界量词的量词与联结词，并设 `R.bqRel q op`{.Agda} 被满足。设载荷是 `t`{.Agda} 与 `a`{.Agda} 的有序对，`(c₁ , y₁)`{.Agda} 是表的条目，其键是 `ar₊`{.Agda} 与 `a`{.Agda} 的有序对，且 `ar₊`{.Agda} 是元数的后继。那么在层化存在量化之下，存在容器 `s`{.Agda}、`s₁`{.Agda} 与 `s'`{.Agda} 以及表的条目 `e'`{.Agda}，使得 `Ext`{.Agda} 对主体 `R.bqBody q op`{.Agda} 在相应的扩展处成立。
<!--ja-->
**補題** (`bq-out`{.Agda}) `q`{.Agda} と `op`{.Agda} を有界量化子の量化子と結合子とし、`R.bqRel q op`{.Agda} が充足されているとする。ペイロードを `t`{.Agda} と `a`{.Agda} の対とし、`(c₁ , y₁)`{.Agda} を、鍵が `ar₊`{.Agda} と `a`{.Agda} の対で、`ar₊`{.Agda} がアリティの後者である表の項目とする。すると層化存在量化の下で、容器 `s`{.Agda}、`s₁`{.Agda}、`s'`{.Agda} と表の項目 `e'`{.Agda} があって、対応する拡張で本体 `R.bqBody q op`{.Agda} に対する `Ext`{.Agda} が成り立つ。
<!--/-->

```agda
  bq-out : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
         → (op : ∀ {j} → Formula S j → Formula S j → Formula S j) → ⟨ δ ⊨ R.bqRel q op ⟩♯
         → (t a c₁ y₁ ar₊ : S) → Rv ≡ pr (t .fst) (a .fst)
         → pr (c₁ .fst) (y₁ .fst) ∈ᵗ Tv → c₁ .fst ≡ pr (ar₊ .fst) (a .fst) → ar₊ .fst ≡ sucV A
```

<!--en-->
In the conclusion, the extension follows the positions of the lookup `subSucAt`{.Agda}. After the container `s`{.Agda} and the components `t`{.Agda} and `a`{.Agda} of the payload come the entry `e'`{.Agda}, its container `s₁`{.Agda}, its key `c₁`{.Agda} and its value `y₁`{.Agda}, and last the container `s'`{.Agda} and the successor arity `ar₊`{.Agda}, which stands at index zero.
<!--zh-->
在结论中，扩展遵循查找 `subSucAt`{.Agda} 的位置。载荷的容器 `s`{.Agda} 与分量 `t`{.Agda}、`a`{.Agda} 之后，是条目 `e'`{.Agda}、它的容器 `s₁`{.Agda}、它的键 `c₁`{.Agda} 和值 `y₁`{.Agda}，最后是容器 `s'`{.Agda} 与位于索引零的后继元数 `ar₊`{.Agda}。
<!--ja-->
結論では、拡張は参照 `subSucAt`{.Agda} の位置に従う。ペイロードの容器 `s`{.Agda} と成分 `t`{.Agda}、`a`{.Agda} の後に、項目 `e'`{.Agda}、その容器 `s₁`{.Agda}、その鍵 `c₁`{.Agda}、値 `y₁`{.Agda} が続き、最後に容器 `s'`{.Agda} と、添字零にある後者のアリティ `ar₊`{.Agda} が来る。
<!--/-->

```agda
         → ∥ Σ[ s ∶ S ] Σ[ s₁ ∶ S ] Σ[ s' ∶ S ] Σ[ e' ∶ S ]
             Ext (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s₁ ∷ e' ∷ a ∷ t ∷ s ∷ δ) (R.bqBody q op) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The reader `useBoth`{.Agda} opens the payload as `(t , a)`{.Agda}, and `subSucAt-out`{.Agda} then reads the value of the body `a`{.Agda} at the successor arity. The term `t`{.Agda} is not looked up in the table: it stays inside the description for `tmIs`{.Agda} to evaluate. The four witnesses are the container of the payload, the container of the entry, the container of the key and the entry.
<!--zh-->
**证明** 读取式 `useBoth`{.Agda} 把载荷拆成 `(t , a)`{.Agda}，`subSucAt-out`{.Agda} 再在后继元数处读出主体 `a`{.Agda} 的值。词项 `t`{.Agda} 不在表中查找，它留在描述内部，由 `tmIs`{.Agda} 去求值。四个见证是载荷的容器、条目的容器、键的容器和条目。
<!--ja-->
**証明** 読み取り式 `useBoth`{.Agda} がペイロードを `(t , a)`{.Agda} として開き、`subSucAt-out`{.Agda} が本体 `a`{.Agda} の値を後者のアリティで読む。項 `t`{.Agda} は表では参照されず、記述の内部に残り、`tmIs`{.Agda} が評価する。四つの証人は、ペイロードの容器、項目の容器、鍵の容器、項目である。
<!--/-->

```agda
  bq-out q op h t a c₁ y₁ ar₊ er mem e es =
    ∣ container r t a er .fst , container e'S c₁ y₁ refl .fst , container c₁ ar₊ a e .fst , e'S ,
      subSucAt-out (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q op)) δ15
        (useBoth i3 δ t a er (subSucAt (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q op))) h)
        c₁ y₁ ar₊ mem e es ∣♯
```

<!--en-->
The environment `δ15`{.Agda} puts the components `a`{.Agda} and `t`{.Agda} and the container of the payload in front of the frame.
<!--zh-->
环境 `δ15`{.Agda} 把分量 `a`{.Agda} 与 `t`{.Agda} 以及载荷的容器放在框架之前。
<!--ja-->
環境 `δ15`{.Agda} は、成分 `a`{.Agda} と `t`{.Agda} およびペイロードの容器を枠の前に置く。
<!--/-->

```agda
    where
    δ15 : Vec S (15 + m)
    δ15 = a ∷ t ∷ container r t a er .fst ∷ δ
```

<!--en-->
The entry becomes an element `e'S`{.Agda} of `S`{.Agda} by `down`{.Agda}, at the shifted table position.
<!--zh-->
条目在移位后的表位置处经 `down`{.Agda} 成为 `S`{.Agda} 的元素 `e'S`{.Agda}。
<!--ja-->
項目は、移動した表の位置で `down`{.Agda} によって `S`{.Agda} の要素 `e'S`{.Agda} になる。
<!--/-->

```agda
    e'S : S
    e'S = down (lookup (sh 15 T) δ15) (pr (c₁ .fst) (y₁ .fst)) mem
```

<!--en-->
**Lemma** (`bq-in`{.Agda}) Conversely, suppose that for every complete matching, namely the components `t`{.Agda} and `a`{.Agda} of the payload with its container, the entry `e'`{.Agda} with the key `c₁`{.Agda}, the value `y₁`{.Agda} and the containers, and the equations saying that `c₁`{.Agda} is the pair of `ar₊`{.Agda} and `a`{.Agda} and that `ar₊`{.Agda} is the successor of the arity, the fact `Ext`{.Agda} holds for the body `R.bqBody q op`{.Agda} at the corresponding extension. Then `R.bqRel q op`{.Agda} is satisfied.
<!--zh-->
**引理** (`bq-in`{.Agda}) 反过来，设对每一组完整的匹配，即载荷的分量 `t`{.Agda} 与 `a`{.Agda} 及其容器、带有键 `c₁`{.Agda}、值 `y₁`{.Agda} 与各容器的条目 `e'`{.Agda}，以及说 `c₁`{.Agda} 是 `ar₊`{.Agda} 与 `a`{.Agda} 的有序对、`ar₊`{.Agda} 是元数的后继的等式，事实 `Ext`{.Agda} 都对主体 `R.bqBody q op`{.Agda} 在相应的扩展处成立。那么 `R.bqRel q op`{.Agda} 被满足。
<!--ja-->
**補題** (`bq-in`{.Agda}) 逆に、一致するすべての完全な組、すなわちペイロードの成分 `t`{.Agda} と `a`{.Agda} とその容器、鍵 `c₁`{.Agda}、値 `y₁`{.Agda}、容器を伴う項目 `e'`{.Agda}、そして `c₁`{.Agda} が `ar₊`{.Agda} と `a`{.Agda} の対であること、`ar₊`{.Agda} がアリティの後者であることを述べる等式について、対応する拡張で本体 `R.bqBody q op`{.Agda} に対する `Ext`{.Agda} が成り立つとする。すると `R.bqRel q op`{.Agda} は充足される。
<!--/-->

```agda
  bq-in : (q : ∀ {j} → Term S j → Formula S (suc j) → Formula S j)
        → (op : ∀ {j} → Formula S j → Formula S j → Formula S j)
        → ((t a s c₁ y₁ ar₊ s₁ s' e' : S) → Rv ≡ pr (t .fst) (a .fst)
           → e' .fst ∈ᵗ Tv → e' .fst ≡ pr (c₁ .fst) (y₁ .fst)
           → c₁ .fst ≡ pr (ar₊ .fst) (a .fst) → ar₊ .fst ≡ sucV A
```

<!--en-->
The fact `Ext`{.Agda} is required at the same extension as in the conclusion of `bq-out`{.Agda}, so the two lemmas describe the clause through one and the same fact.
<!--zh-->
要求 `Ext`{.Agda} 成立的扩展与 `bq-out`{.Agda} 结论中的相同，所以两个引理通过同一个事实描述这个子句。
<!--ja-->
`Ext`{.Agda} が要求される拡張は `bq-out`{.Agda} の結論と同じなので、二つの補題は同じ一つの事実を通してこの節を記述する。
<!--/-->

```agda
           → Ext (ar₊ ∷ s' ∷ y₁ ∷ c₁ ∷ s₁ ∷ e' ∷ a ∷ t ∷ s ∷ δ) (R.bqBody q op))
        → ⟨ δ ⊨ R.bqRel q op ⟩♯
```

<!--en-->
**Proof** The reader `bothAll-in`{.Agda} opens the payload, and `subSucAt-in`{.Agda} introduces the entry, the key and the successor arity with their equations. The hypothesis then supplies the extensional fact directly.
<!--zh-->
**证明** 读取式 `bothAll-in`{.Agda} 拆开载荷，`subSucAt-in`{.Agda} 引入条目、键与后继元数及其等式，随后假设直接给出外延事实。
<!--ja-->
**証明** 読み取り式 `bothAll-in`{.Agda} がペイロードを開き、`subSucAt-in`{.Agda} が項目、鍵、後者のアリティをそれらの等式とともに導入する。そのうえで仮定が外延的事実を直接与える。
<!--/-->

```agda
  bq-in q op g = bothAll-in i3 (subSucAt (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q op))) δ
    (λ t a s s∈ t∈ a∈ er →
      subSucAt-in (sh 15 T) i12 i0 (extB i9 i17 (R.bqBody q op)) (a ∷ t ∷ s ∷ δ)
        (λ c₁ y₁ ar₊ s₁ s' e' e'∈ ee e es → g t a s c₁ y₁ ar₊ s₁ s' e' er e'∈ ee e es))
```

<!--en-->
**Lemma** (`atom-out`{.Agda}) Let `rel`{.Agda} be a formula and suppose `R.atomRel rel`{.Agda} is satisfied. Let the payload be the pair of `t`{.Agda} and `u`{.Agda}. Then, under a sheaf existential, there is a container `s`{.Agda} of the payload such that `Ext`{.Agda} holds for the body `R.atomBody rel`{.Agda} at the extension by `u`{.Agda}, `t`{.Agda} and `s`{.Agda}.
<!--zh-->
**引理** (`atom-out`{.Agda}) 设 `rel`{.Agda} 是公式，并设 `R.atomRel rel`{.Agda} 被满足。设载荷是 `t`{.Agda} 与 `u`{.Agda} 的有序对。那么在层化存在量化之下，存在载荷的容器 `s`{.Agda}，使得 `Ext`{.Agda} 对主体 `R.atomBody rel`{.Agda} 在添上 `u`{.Agda}、`t`{.Agda} 与 `s`{.Agda} 的扩展处成立。
<!--ja-->
**補題** (`atom-out`{.Agda}) `rel`{.Agda} を論理式とし、`R.atomRel rel`{.Agda} が充足されているとする。ペイロードを `t`{.Agda} と `u`{.Agda} の対とする。すると層化存在量化の下で、ペイロードの容器 `s`{.Agda} があって、`u`{.Agda}、`t`{.Agda}、`s`{.Agda} による拡張で本体 `R.atomBody rel`{.Agda} に対する `Ext`{.Agda} が成り立つ。
<!--/-->

```agda
  atom-out : (rel : Formula S (18 + m)) → ⟨ δ ⊨ R.atomRel rel ⟩♯
           → (t u : S) → Rv ≡ pr (t .fst) (u .fst)
           → ∥ Σ[ s ∶ S ] Ext (u ∷ t ∷ s ∷ δ) (R.atomBody rel) ∥♯[ ℓ ]
```

<!--en-->
**Proof** There is nothing to look up, so `useBoth`{.Agda} opens the payload and the extensional fact is what remains.
<!--zh-->
**证明** 没有什么需要查找，所以 `useBoth`{.Agda} 拆开载荷，剩下的就是外延事实。
<!--ja-->
**証明** 参照するものがないので、`useBoth`{.Agda} がペイロードを開き、残るのが外延的事実である。
<!--/-->

```agda
  atom-out rel h t u er = ∣ container r t u er .fst , useBoth i3 δ t u er (extB i3 i11 (R.atomBody rel)) h ∣♯
```

<!--en-->
**Lemma** (`atom-in`{.Agda}) Conversely, suppose `Ext`{.Agda} holds for the body `R.atomBody rel`{.Agda} at the extension by `u`{.Agda}, `t`{.Agda} and `s`{.Agda}, for all `t`{.Agda}, `u`{.Agda} and `s`{.Agda} such that the payload is the pair of `t`{.Agda} and `u`{.Agda}. Then `R.atomRel rel`{.Agda} is satisfied.
<!--zh-->
**引理** (`atom-in`{.Agda}) 反过来，设对所有 `t`{.Agda}、`u`{.Agda} 与 `s`{.Agda}，只要载荷是 `t`{.Agda} 与 `u`{.Agda} 的有序对，`Ext`{.Agda} 就对主体 `R.atomBody rel`{.Agda} 在添上 `u`{.Agda}、`t`{.Agda} 与 `s`{.Agda} 的扩展处成立。那么 `R.atomRel rel`{.Agda} 被满足。
<!--ja-->
**補題** (`atom-in`{.Agda}) 逆に、ペイロードが `t`{.Agda} と `u`{.Agda} の対であるようなすべての `t`{.Agda}、`u`{.Agda}、`s`{.Agda} について、`u`{.Agda}、`t`{.Agda}、`s`{.Agda} による拡張で本体 `R.atomBody rel`{.Agda} に対する `Ext`{.Agda} が成り立つとする。すると `R.atomRel rel`{.Agda} は充足される。
<!--/-->

```agda
  atom-in : (rel : Formula S (18 + m))
          → ((t u s : S) → Rv ≡ pr (t .fst) (u .fst) → Ext (u ∷ t ∷ s ∷ δ) (R.atomBody rel))
          → ⟨ δ ⊨ R.atomRel rel ⟩♯
```

<!--en-->
**Proof** The reader `bothAll-in`{.Agda} opens the payload and passes its components and container to the hypothesis.
<!--zh-->
**证明** 读取式 `bothAll-in`{.Agda} 拆开载荷，把它的分量和容器交给假设。
<!--ja-->
**証明** 読み取り式 `bothAll-in`{.Agda} がペイロードを開き、その成分と容器を仮定に渡す。
<!--/-->

```agda
  atom-in rel g = bothAll-in i3 (extB i3 i11 (R.atomBody rel)) δ (λ t u s s∈ t∈ u∈ er → g t u s er)
```

</div>
</details>

<!--en-->
## Bridging the clauses to semantic satisfaction

The readers say what each clause demands of a value. It remains to show that the sets of the semantic recursion meet these demands. Fix a constructible set `W`{.Agda}. A formula `ψ`{.Agda} over the alphabet `Ab`{.Agda} of its members then has two meanings. One is `Meaning ψ ρ`{.Agda}, its satisfaction in the structure on the members of `W`{.Agda} at an inner environment `ρ`{.Agda}, a vector of members of `W`{.Agda} that is named `ρ`{.Agda} to keep it apart from the environments `δ`{.Agda} of elements of `S`{.Agda}. The other is membership in the constructible set `SatW ψ`{.Agda}, the satisfaction set of the relabeled formula. At an environment `z`{.Agda} whose underlying set is the graph of `ρ`{.Agda}, the two agree, by `Semantic.Sat-small-spec`{.Agda}. This section turns that agreement into extensional facts: for each constructor, the set `SatW`{.Agda} of the compound formula is exactly the part of the environment set cut out by the condition that the relation of the constructor demands, in terms of `SatW`{.Agda} of the subformulas. The module `Bridge`{.Agda} fixes `W : S`{.Agda}.
<!--zh-->
## 把子句桥接到语义满足

读取引理说明每条子句对值要求什么。接下来要证明，语义递归所给出的集合满足这些要求。固定一个可构造集合 `W`{.Agda}。这样，以 `W`{.Agda} 的元素为字母表 `Ab`{.Agda} 的公式 `ψ`{.Agda} 就有两种含义：一是 `Meaning ψ ρ`{.Agda}，即它在 `W`{.Agda} 的元素所成结构中、在内部环境 `ρ`{.Agda} 处的满足，内部环境是 `W`{.Agda} 的成员组成的向量，记作 `ρ`{.Agda} 以区别于由 `S`{.Agda} 的元素组成的环境 `δ`{.Agda}；二是属于可构造集合 `SatW ψ`{.Agda}，即重新标注后公式的满足集。在[底层]{.gloss}集合是 `ρ`{.Agda} 的图的环境 `z`{.Agda} 处，两者一致，这由 `Semantic.Sat-small-spec`{.Agda} 给出。本节把这种一致性变成外延事实：对每种构造子，复合公式的 `SatW`{.Agda} 恰是环境集合中由该构造子的关系所要求的条件截出的部分，这个条件用子公式的 `SatW`{.Agda} 来表达。模块 `Bridge`{.Agda} 固定 `W : S`{.Agda}。
<!--ja-->
## 節を意味論的充足へ橋渡しする

読み取り補題は、各節が値に何を要求するかを述べた。残るのは、意味論的再帰の与える集合がこれらの要求を満たすことを示すことである。構成可能集合 `W`{.Agda} を固定する。すると、その要素をアルファベット `Ab`{.Agda} とする論理式 `ψ`{.Agda} には二つの意味がある。一つは `Meaning ψ ρ`{.Agda} で、`W`{.Agda} の要素からなる構造での、内部の環境 `ρ`{.Agda} における充足である。内部の環境は `W`{.Agda} の要素のベクトルであり、`S`{.Agda} の要素からなる環境 `δ`{.Agda} と区別するために `ρ`{.Agda} と書く。もう一つは構成可能集合 `SatW ψ`{.Agda}、すなわち付け替えた論理式の充足集合への所属である。基礎となる集合が `ρ`{.Agda} のグラフである環境 `z`{.Agda} では、両者は `Semantic.Sat-small-spec`{.Agda} により一致する。本節はこの一致を外延的事実に変える。各構成子について、複合論理式の `SatW`{.Agda} は、その構成子の関係が要求する条件で環境集合から切り出される部分にちょうど等しく、その条件は部分論理式の `SatW`{.Agda} で表される。モジュール `Bridge`{.Agda} は `W : S`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bridge (W : S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### Two meanings of a formula

The module opens the alphabet of `W`{.Agda}, so that `Ab`{.Agda} names the members of `W`{.Agda}, `ι`{.Agda} denotes them, and `ct`{.Agda} and `cd`{.Agda} code terms and formulas over it.
<!--zh-->
### 公式的两种含义

模块打开 `W`{.Agda} 的字母表，于是 `Ab`{.Agda} 给 `W`{.Agda} 的元素取名，`ι`{.Agda} 指称它们，`ct`{.Agda} 与 `cd`{.Agda} 给其上的词项与公式编码。
<!--ja-->
### 論理式の二つの意味

モジュールは `W`{.Agda} のアルファベットを開くので、`Ab`{.Agda} は `W`{.Agda} の要素に名前を付け、`ι`{.Agda} はそれらを指し、`ct`{.Agda} と `cd`{.Agda} はその上の項と論理式を符号化する。
<!--/-->

```agda
  open Alphabet W
```

<!--en-->
Two private modules supply the inner side: `DB`{.Agda} is the structure on the members of `W`{.Agda}, with its carrier of members, and `Sem`{.Agda} is the first-order semantics over it.
<!--zh-->
两个私有模块提供内部一侧：`DB`{.Agda} 是 `W`{.Agda} 的元素所成的结构及其元素的载体，`Sem`{.Agda} 是其上的一阶语义。
<!--ja-->
二つの内部モジュールが内部の側を与える。`DB`{.Agda} は `W`{.Agda} の要素からなる構造とその要素の台であり、`Sem`{.Agda} はその上の一階の意味論である。
<!--/-->

```agda
  private module DB = Semantic.DB W
  private module Sem = Semantic.SemB W
```

<!--en-->
Satisfaction in the inner structure is renamed `_⊨ᴮ_`{.Agda} and term evaluation `⟦_⟧ᴮ`{.Agda}, to keep them apart from satisfaction in the constructible universe. The meaning of a formula `ψ`{.Agda} at an inner environment `ρ`{.Agda} is satisfaction of `ψ`{.Agda} with each constant name sent to the member it denotes.
<!--zh-->
内部结构中的满足关系改名为 `_⊨ᴮ_`{.Agda}，词项求值改名为 `⟦_⟧ᴮ`{.Agda}，以便与可构造宇宙中的满足关系区分开。公式 `ψ`{.Agda} 在内部环境 `ρ`{.Agda} 处的含义，是把每个常元名换成它所指的元素之后 `ψ`{.Agda} 的满足。
<!--ja-->
内部の構造での充足関係は `_⊨ᴮ_`{.Agda}、項の評価は `⟦_⟧ᴮ`{.Agda} と改名して、構成可能宇宙での充足関係と区別する。論理式 `ψ`{.Agda} の内部の環境 `ρ`{.Agda} での意味は、各定数名をそれが指す要素に送ったうえでの `ψ`{.Agda} の充足である。
<!--/-->

```agda
  private
    open Sem.At DB.SM id using () renaming ( _⊨_ to _⊨ᴮ_ ; ⟦_⟧ to ⟦_⟧ᴮ )
    Meaning : ∀ {n} → Formula Ab n → Vec DB.SM n → hProp♯ ℓ (ℓ-suc ℓ)
    Meaning ψ ρ = ρ ⊨ᴮ mapFo DB.ι ψ
```

<!--en-->
The underlying set `Wv`{.Agda} of `W`{.Agda} is the set over which the unbounded quantifiers of the bridge range.
<!--zh-->
`W`{.Agda} 的[底层]{.gloss}集合 `Wv`{.Agda} 是桥梁中无界量词所取遍的集合。
<!--ja-->
`W`{.Agda} の基礎となる集合 `Wv`{.Agda} は、橋の非有界量化子が走る集合である。
<!--/-->

```agda
  private
    Wv = W .fst
```

<!--en-->
**Construction** (`toS`{.Agda} `SatW`{.Agda})

- `toS`{.Agda} Relabels the constant names of a formula over `Ab`{.Agda} as elements of `S`{.Agda}, by `asConst W`{.Agda}.
- `SatW`{.Agda} The satisfaction set of the relabeled formula, an element of `S`{.Agda} whose members are the environments over `W`{.Agda} that satisfy it.
<!--zh-->
**构造** (`toS`{.Agda} `SatW`{.Agda})

- `toS`{.Agda} 借助 `asConst W`{.Agda}，把 `Ab`{.Agda} 上公式的常元名重新标注为 `S`{.Agda} 的元素。
- `SatW`{.Agda} 重新标注后公式的满足集，是 `S`{.Agda} 的一个元素，其元素是满足该公式的、取值于 `W`{.Agda} 的环境。
<!--ja-->
**構成** (`toS`{.Agda} `SatW`{.Agda})

- `toS`{.Agda} `Ab`{.Agda} 上の論理式の定数名を、`asConst W`{.Agda} によって `S`{.Agda} の要素として付け替える。
- `SatW`{.Agda} 付け替えた論理式の充足集合。`S`{.Agda} の要素であり、その要素はそれを充足する `W`{.Agda} 上の環境である。
<!--/-->

```agda
  toS : ∀ {n} → Formula Ab n → Formula S n
  toS = mapFo (asConst W)
  SatW : ∀ {n} → Formula Ab n → S
  SatW ψ = Sat W (toS ψ)
```

<!--en-->
**Lemma** (`Sat-out`{.Agda}) A member of `SatW ψ`{.Agda} lies in the environment set of the right length and satisfies the condition `cond W (toS ψ)`{.Agda}. This is the membership equation `Sat-mem`{.Agda}, read in one direction.
<!--zh-->
**引理** (`Sat-out`{.Agda}) `SatW ψ`{.Agda} 的元素属于相应长度的环境集合，并满足条件 `cond W (toS ψ)`{.Agda}。这是成员关系等式 `Sat-mem`{.Agda} 的一个方向。
<!--ja-->
**補題** (`Sat-out`{.Agda}) `SatW ψ`{.Agda} の要素は、適切な長さの環境集合に属し、条件 `cond W (toS ψ)`{.Agda} を満たす。これは所属の等式 `Sat-mem`{.Agda} を一方向に読んだものである。
<!--/-->

```agda
  Sat-out : ∀ {n} (ψ : Formula Ab n) (z : S) → z .fst ∈ᵗ (SatW ψ) .fst
          → z .fst ∈ᵗ (envSet W n) .fst × ⟨ (z ∷ []) ⊨ cond W (toS ψ) ⟩♯
  Sat-out ψ z h = subst ⟨_⟩♯ (Sat-mem W (toS ψ) z) h
```

<!--en-->
**Lemma** (`Sat-in`{.Agda}) Conversely, an environment of the right length that satisfies the condition is a member of `SatW ψ`{.Agda}, by `Sat-mem`{.Agda} read in the other direction.
<!--zh-->
**引理** (`Sat-in`{.Agda}) 反过来，相应长度的、满足该条件的环境是 `SatW ψ`{.Agda} 的元素，这是 `Sat-mem`{.Agda} 的另一个方向。
<!--ja-->
**補題** (`Sat-in`{.Agda}) 逆に、適切な長さで条件を満たす環境は `SatW ψ`{.Agda} の要素である。これは `Sat-mem`{.Agda} を他方向に読んだものである。
<!--/-->

```agda
  Sat-in : ∀ {n} (ψ : Formula Ab n) (z : S) → z .fst ∈ᵗ (envSet W n) .fst
         → ⟨ (z ∷ []) ⊨ cond W (toS ψ) ⟩♯ → z .fst ∈ᵗ (SatW ψ) .fst
  Sat-in ψ z hz hc = subst ⟨_⟩♯ (sym (Sat-mem W (toS ψ) z)) (hz , hc)
```

<!--en-->
### From a pointwise path to an extensional fact

The condition `cond W (toS ψ)`{.Agda} that defines `SatW ψ`{.Agda} is a formula about codes. To compare it with the demands of the relations, it is enough to relate its truth values pointwise.

**Lemma** (`extension-path`{.Agda}) Suppose that for every `z`{.Agda} the satisfaction of `cond W (toS ψ)`{.Agda} at `z ∷ []`{.Agda} equals `P z`{.Agda} as a truth value. Then `SatW ψ`{.Agda} is exactly the part of the environment set cut out by `P`{.Agda}.
<!--zh-->
### 从逐点的路径到外延事实

定义 `SatW ψ`{.Agda} 的条件 `cond W (toS ψ)`{.Agda} 是一条关于码的公式。要把它与各条关系的要求作比较，只需把它的真值逐点联系起来。

**引理** (`extension-path`{.Agda}) 设对每个 `z`{.Agda}，`cond W (toS ψ)`{.Agda} 在 `z ∷ []`{.Agda} 处的被满足，作为真值等于 `P z`{.Agda}。那么 `SatW ψ`{.Agda} 恰是环境集合中由 `P`{.Agda} 截出的部分。
<!--ja-->
### 点ごとのパスから外延的事実へ

`SatW ψ`{.Agda} を定義する条件 `cond W (toS ψ)`{.Agda} は、符号についての論理式である。それを関係の要求と比べるには、その真理値を点ごとに結びつければ足りる。

**補題** (`extension-path`{.Agda}) 各 `z`{.Agda} について、`cond W (toS ψ)`{.Agda} の `z ∷ []`{.Agda} での充足が真理値として `P z`{.Agda} に等しいとする。すると `SatW ψ`{.Agda} はちょうど環境集合のうち `P`{.Agda} で切り出される部分である。
<!--/-->

```agda
  private
    extension-path : ∀ {n} (ψ : Formula Ab n) (P : S → hProp♯ ℓ (ℓ-suc ℓ))
                   → ((z : S) → ((z ∷ []) ⊨ cond W (toS ψ)) ≡ P z)
                   → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ P z ⟩♯)
```

<!--en-->
**Proof** In the outward direction, `Sat-out`{.Agda} gives the membership in the environment set and the condition, and the condition is transported along the path to `P z`{.Agda}. In the inward direction, `P z`{.Agda} is transported back along the path, and `Sat-in`{.Agda} applies.
<!--zh-->
**证明** 在向外的方向上，`Sat-out`{.Agda} 给出属于环境集合与条件，条件沿路径传送成 `P z`{.Agda}。在向内的方向上，`P z`{.Agda} 沿路径传送回来，再用 `Sat-in`{.Agda}。
<!--ja-->
**証明** 外向きの方向では、`Sat-out`{.Agda} が環境集合への所属と条件を与え、条件はパスに沿って `P z`{.Agda} へ運ばれる。内向きの方向では、`P z`{.Agda} をパスに沿って戻し、`Sat-in`{.Agda} を適用する。
<!--/-->

```agda
    extension-path ψ P e =
        (λ z hz → Sat-out ψ z hz .fst , subst ⟨_⟩♯ (e z) (Sat-out ψ z hz .snd))
      , (λ z hz hp → Sat-in ψ z hz (subst ⟨_⟩♯ (sym (e z)) hp))
```

<!--en-->
### The propositional constructors

The propositional constructors need no decoding of environments. Falsity comes first.

**Lemma** (`botBridge`{.Agda}) The set `SatW ⊥̇`{.Agda} is the part of the environment set cut out by falsity, so it has no members. **Proof** The satisfaction of falsity does not depend on the environment, so `Sat-out`{.Agda} gives it as it stands for a member of `SatW ⊥̇`{.Agda}. Conversely, a proof of falsity gives any conclusion by `⊥*-rec`{.Agda}.
<!--zh-->
### 命题构造子

命题构造子不需要对环境解码。先看假。

**引理** (`botBridge`{.Agda}) 集合 `SatW ⊥̇`{.Agda} 是环境集合中由假截出的部分，所以它没有元素。**证明** 假的被满足不依赖于环境，所以对 `SatW ⊥̇`{.Agda} 的元素，`Sat-out`{.Agda} 原样给出它。反过来，假的证明由 `⊥*-rec`{.Agda} 给出任何结论。
<!--ja-->
### 命題的構成子

命題的な構成子では、環境を復号する必要がない。まず偽である。

**補題** (`botBridge`{.Agda}) 集合 `SatW ⊥̇`{.Agda} は環境集合のうち偽で切り出される部分であり、したがって要素をもたない。**証明** 偽の充足は環境に依存しないので、`SatW ⊥̇`{.Agda} の要素について `Sat-out`{.Agda} がそれをそのまま与える。逆に、偽の証明は `⊥*-rec`{.Agda} によって任意の結論を与える。
<!--/-->

```agda
  botBridge : (n : ℕ) {k : ℕ} (env : Vec S k)
            → ExtFact ((SatW (⊥̇ {n = n})) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ env) ⊨ ⊥̇ ⟩♯)
  botBridge n env = (λ z hz → Sat-out ⊥̇ z hz .fst , Sat-out ⊥̇ z hz .snd) , (λ z hz b → ⊥*-rec b)
```

<!--en-->
**Lemma** (`andBridge`{.Agda}) Let `a`{.Agda} and `b`{.Agda} be formulas and `env`{.Agda} an environment whose positions `y₁`{.Agda} and `y₂`{.Agda} hold the underlying sets of `SatW a`{.Agda} and `SatW b`{.Agda}. Then `SatW (a ∧̇ b)`{.Agda} is the part of the environment set cut out by the conjunction of the memberships of `z`{.Agda} in the sets at these two positions.
<!--zh-->
**引理** (`andBridge`{.Agda}) 设 `a`{.Agda} 与 `b`{.Agda} 是公式，`env`{.Agda} 是一个环境，其位置 `y₁`{.Agda} 与 `y₂`{.Agda} 存放 `SatW a`{.Agda} 与 `SatW b`{.Agda} 的[底层]{.gloss}集合。那么 `SatW (a ∧̇ b)`{.Agda} 是环境集合中由「`z`{.Agda} 同时属于这两个位置处的集合」截出的部分。
<!--ja-->
**補題** (`andBridge`{.Agda}) `a`{.Agda} と `b`{.Agda} を論理式とし、`env`{.Agda} を位置 `y₁`{.Agda} と `y₂`{.Agda} が `SatW a`{.Agda} と `SatW b`{.Agda} の基礎となる集合を保持する環境とする。すると `SatW (a ∧̇ b)`{.Agda} は、環境集合のうち、`z`{.Agda} がこの二つの位置の集合の両方に属するという条件で切り出される部分である。
<!--/-->

```agda
  andBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (y₁ y₂ : Fin k)
            → (lookup y₁ env) .fst ≡ (SatW a) .fst → (lookup y₂ env) .fst ≡ (SatW b) .fst
            → ExtFact ((SatW (a ∧̇ b)) .fst) ((envSet W n) .fst)
                (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ∧̇ (var i0 ∈̇ var (suc y₂)) ⟩♯)
```

<!--en-->
**Proof** By `extension-path`{.Agda} it suffices to compare truth values for each `z`{.Agda}. The condition of a conjunction says that `z`{.Agda} belongs to `SatW a`{.Agda} and to `SatW b`{.Agda}, and the target says that it belongs to the sets at the positions `y₁`{.Agda} and `y₂`{.Agda}. The equations `qa`{.Agda} and `qb`{.Agda} identify these sets, and the path applies them under `_∧̃_`{.Agda}.
<!--zh-->
**证明** 由 `extension-path`{.Agda}，只需对每个 `z`{.Agda} 比较真值。合取的条件说 `z`{.Agda} 属于 `SatW a`{.Agda} 且属于 `SatW b`{.Agda}，目标则说它属于位置 `y₁`{.Agda} 与 `y₂`{.Agda} 处的集合。等式 `qa`{.Agda} 与 `qb`{.Agda} 把这些集合等同起来，路径把它们作用在 `_∧̃_`{.Agda} 之下。
<!--ja-->
**証明** `extension-path`{.Agda} により、各 `z`{.Agda} について真理値を比べれば足りる。連言の条件は `z`{.Agda} が `SatW a`{.Agda} と `SatW b`{.Agda} に属することを述べ、目標は位置 `y₁`{.Agda} と `y₂`{.Agda} の集合に属することを述べる。等式 `qa`{.Agda} と `qb`{.Agda} がこれらの集合を同一視し、パスはそれらを `_∧̃_`{.Agda} の下に適用する。
<!--/-->

```agda
  andBridge a b env y₁ y₂ qa qb = extension-path (a ∧̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ∧̇ (var i0 ∈̇ var (suc y₂)))
    (λ z i → (z .fst ∈ sym qa i) ∧̃ (z .fst ∈ sym qb i))
```

<!--en-->
**Lemma** (`orBridge`{.Agda}) The same holds for disjunction: under the same assumptions, `SatW (a ∨̇ b)`{.Agda} is the part of the environment set cut out by the disjunction of the two memberships.
<!--zh-->
**引理** (`orBridge`{.Agda}) 析取同理：在同样的假设下，`SatW (a ∨̇ b)`{.Agda} 是环境集合中由两个成员关系的析取截出的部分。
<!--ja-->
**補題** (`orBridge`{.Agda}) 選言でも同様である。同じ仮定の下で、`SatW (a ∨̇ b)`{.Agda} は環境集合のうち二つの所属の選言で切り出される部分である。
<!--/-->

```agda
  orBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (y₁ y₂ : Fin k)
           → (lookup y₁ env) .fst ≡ (SatW a) .fst → (lookup y₂ env) .fst ≡ (SatW b) .fst
           → ExtFact ((SatW (a ∨̇ b)) .fst) ((envSet W n) .fst)
               (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ∨̇ (var i0 ∈̇ var (suc y₂)) ⟩♯)
```

<!--en-->
**Proof** The path is the same, taken under the disjunction `_∨̃_`{.Agda} of truth values.
<!--zh-->
**证明** 路径相同，只是取在真值的析取 `_∨̃_`{.Agda} 之下。
<!--ja-->
**証明** パスは同じで、真理値の選言 `_∨̃_`{.Agda} の下で取る。
<!--/-->

```agda
  orBridge a b env y₁ y₂ qa qb = extension-path (a ∨̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ∨̇ (var i0 ∈̇ var (suc y₂)))
    (λ z i → (z .fst ∈ sym qa i) ∨̃ (z .fst ∈ sym qb i))
```

<!--en-->
**Lemma** (`impBridge`{.Agda}) Likewise for implication: `SatW (a ⇒̇ b)`{.Agda} is the part of the environment set cut out by the implication from membership in the set at `y₁`{.Agda} to membership in the set at `y₂`{.Agda}.
<!--zh-->
**引理** (`impBridge`{.Agda}) 蕴涵同理：`SatW (a ⇒̇ b)`{.Agda} 是环境集合中由「属于 `y₁`{.Agda} 处的集合蕴涵属于 `y₂`{.Agda} 处的集合」截出的部分。
<!--ja-->
**補題** (`impBridge`{.Agda}) 含意でも同様である。`SatW (a ⇒̇ b)`{.Agda} は環境集合のうち、`y₁`{.Agda} の集合への所属から `y₂`{.Agda} の集合への所属への含意で切り出される部分である。
<!--/-->

```agda
  impBridge : ∀ {n} (a b : Formula Ab n) {k : ℕ} (env : Vec S k) (y₁ y₂ : Fin k)
            → (lookup y₁ env) .fst ≡ (SatW a) .fst → (lookup y₂ env) .fst ≡ (SatW b) .fst
            → ExtFact ((SatW (a ⇒̇ b)) .fst) ((envSet W n) .fst)
                (λ z → ⟨ (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ⇒̇ (var i0 ∈̇ var (suc y₂)) ⟩♯)
```

<!--en-->
**Proof** The path is the same, taken under the implication `_⇒̃_`{.Agda} of truth values.
<!--zh-->
**证明** 路径相同，只是取在真值的蕴涵 `_⇒̃_`{.Agda} 之下。
<!--ja-->
**証明** パスは同じで、真理値の含意 `_⇒̃_`{.Agda} の下で取る。
<!--/-->

```agda
  impBridge a b env y₁ y₂ qa qb = extension-path (a ⇒̇ b)
    (λ z → (z ∷ env) ⊨ (var i0 ∈̇ var (suc y₁)) ⇒̇ (var i0 ∈̇ var (suc y₂)))
    (λ z i → (z .fst ∈ sym qa i) ⇒̃ (z .fst ∈ sym qb i))
```

<!--en-->
### The unbounded quantifiers

The quantifier constructors need the environments of the sets to be decoded. The two formulas below describe the value of an unbounded quantifier over the set at the position `wi`{.Agda}, in terms of the set at the position `y₁i`{.Agda}.

**Construction** (`quEx`{.Agda} `quAll`{.Agda})

- `quEx`{.Agda} Some element `x`{.Agda} of the set at `wi`{.Agda} has the property that some member of the set at `y₁i`{.Agda} is the extension of `z`{.Agda} by `x`{.Agda}.
- `quAll`{.Agda} Every element `x`{.Agda} of the set at `wi`{.Agda} has this property.
<!--zh-->
### 无界量词

量词构造子需要对环境解码。下面两条公式描述无界量词在位置 `wi`{.Agda} 处集合上的值，用位置 `y₁i`{.Agda} 处的集合来表达。

**构造** (`quEx`{.Agda} `quAll`{.Agda})

- `quEx`{.Agda} 位置 `wi`{.Agda} 处集合的某个元素 `x`{.Agda} 具有如下性质：位置 `y₁i`{.Agda} 处集合的某个元素是 `z`{.Agda} 经 `x`{.Agda} 扩展所得。
- `quAll`{.Agda} 位置 `wi`{.Agda} 处集合的每个元素 `x`{.Agda} 都具有这个性质。
<!--ja-->
### 非有界量化子

量化子の構成子では、環境を復号する必要がある。次の二つの論理式は、非有界量化子の値を、位置 `wi`{.Agda} の集合の上で、位置 `y₁i`{.Agda} の集合を用いて記述する。

**構成** (`quEx`{.Agda} `quAll`{.Agda})

- `quEx`{.Agda} 位置 `wi`{.Agda} の集合のある要素 `x`{.Agda} が次の性質をもつ。位置 `y₁i`{.Agda} の集合のある要素が、`z`{.Agda} を `x`{.Agda} で拡張したものである。
- `quAll`{.Agda} 位置 `wi`{.Agda} の集合のすべての要素 `x`{.Agda} がこの性質をもつ。
<!--/-->

```agda
  quEx quAll : ∀ {k} → Fin k → Fin k → Formula S (1 + k)
  quEx wi y₁i = ∃̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc y₁i))) (consAtL i0 i1 i2))
  quAll wi y₁i = ∀̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc y₁i))) (consAtL i0 i1 i2))
```

<!--en-->
### Extensional facts from meaning

The quantifier bridges and the atomic bridge share one argument, which decodes the environment.

**Lemma** (`direct-extension`{.Agda}) Suppose that whenever `z`{.Agda} is the graph of an inner environment `ρ`{.Agda}, the meaning of `ψ`{.Agda} at `ρ`{.Agda} implies `P z`{.Agda} and `P z`{.Agda} implies it. Then `SatW ψ`{.Agda} is exactly the part of the environment set cut out by `P`{.Agda}.
<!--zh-->
### 由含义得到外延事实

量词桥与原子桥共用一个论证，它对环境解码。

**引理** (`direct-extension`{.Agda}) 设只要 `z`{.Agda} 是内部环境 `ρ`{.Agda} 的图，`ψ`{.Agda} 在 `ρ`{.Agda} 处的含义就蕴涵 `P z`{.Agda}，且 `P z`{.Agda} 蕴涵该含义。那么 `SatW ψ`{.Agda} 恰是环境集合中由 `P`{.Agda} 截出的部分。
<!--ja-->
### 意味から外延的事実へ

量化子の橋と原子の橋は、環境を復号する一つの議論を共有する。

**補題** (`direct-extension`{.Agda}) `z`{.Agda} が内部の環境 `ρ`{.Agda} のグラフであるときはいつでも、`ψ`{.Agda} の `ρ`{.Agda} での意味が `P z`{.Agda} を含意し、`P z`{.Agda} がその意味を含意するとする。すると `SatW ψ`{.Agda} はちょうど環境集合のうち `P`{.Agda} で切り出される部分である。
<!--/-->

```agda
  private
    direct-extension : ∀ {n} (ψ : Formula Ab n) (P : S → hProp♯ ℓ (ℓ-suc ℓ))
      → ((ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ → ⟨ Meaning ψ ρ ⟩♯ → ⟨ P z ⟩♯)
      → ((ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ → ⟨ P z ⟩♯ → ⟨ Meaning ψ ρ ⟩♯)
      → ExtFact ((SatW ψ) .fst) ((envSet W n) .fst) (λ z → ⟨ P z ⟩♯)
```

<!--en-->
**Proof** The proof pairs an outward half `out`{.Agda} and an inward half `inn`{.Agda}, both defined in the where-block.
<!--zh-->
**证明** 证明把向外的一半 `out`{.Agda} 与向内的一半 `inn`{.Agda} 配成对，两者都在 where 块中定义。
<!--ja-->
**証明** 証明は外向きの半分 `out`{.Agda} と内向きの半分 `inn`{.Agda} を対にし、どちらも where ブロックで定義される。
<!--/-->

```agda
    direct-extension {n} ψ P f b = out , inn
      where
```

<!--en-->
For the outward half, a member `z`{.Agda} of `SatW ψ`{.Agda} lies in the environment set by `Sat-out`{.Agda}. By `Semantic.envSet-vectors`{.Agda}, `z`{.Agda} is, under a sheaf existential, the graph of some inner environment `ρ`{.Agda}. The goal `P z`{.Agda} is a truth value, so `recΩ`{.Agda} opens the sheaf existential. Then `Semantic.Sat-small-spec`{.Agda} turns the membership into `Meaning ψ ρ`{.Agda}, and the forward hypothesis gives `P z`{.Agda}.
<!--zh-->
对向外的一半，`SatW ψ`{.Agda} 的元素 `z`{.Agda} 由 `Sat-out`{.Agda} 属于环境集合。由 `Semantic.envSet-vectors`{.Agda}，`z`{.Agda} 在层化存在量化之下是某个内部环境 `ρ`{.Agda} 的图。目标 `P z`{.Agda} 是真值，所以 `recΩ`{.Agda} 打开这个层化存在量化。随后 `Semantic.Sat-small-spec`{.Agda} 把属于关系变成 `Meaning ψ ρ`{.Agda}，前向的假设给出 `P z`{.Agda}。
<!--ja-->
外向きの半分では、`SatW ψ`{.Agda} の要素 `z`{.Agda} は `Sat-out`{.Agda} により環境集合に属する。`Semantic.envSet-vectors`{.Agda} により、`z`{.Agda} は層化存在量化の下である内部の環境 `ρ`{.Agda} のグラフである。目標 `P z`{.Agda} は真理値なので、`recΩ`{.Agda} がその層化存在量化を開く。続いて `Semantic.Sat-small-spec`{.Agda} が所属を `Meaning ψ ρ`{.Agda} に変え、順方向の仮定が `P z`{.Agda} を与える。
<!--/-->

```agda
      out : (z : S) → z .fst ∈ᵗ (SatW ψ) .fst → z .fst ∈ᵗ (envSet W n) .fst × ⟨ P z ⟩♯
      out z hz = Sat-out ψ z hz .fst , recΩ (P z)
        (λ { (ρ , qz) → f ρ z qz (subst ⟨_⟩♯ (Semantic.Sat-small-spec W ψ ρ z qz) hz) })
        (Semantic.envSet-vectors W z (Sat-out ψ z hz .fst))
```

<!--en-->
For the inward half, a member `z`{.Agda} of the environment set is again the graph of some `ρ`{.Agda} under a sheaf existential, and the goal, membership in `SatW ψ`{.Agda}, is a truth value. The backward hypothesis gives `Meaning ψ ρ`{.Agda} from `P z`{.Agda}, and `Semantic.Sat-small-spec`{.Agda} read backwards gives the membership. No decoding vector is chosen globally.
<!--zh-->
对向内的一半，环境集合的元素 `z`{.Agda} 同样在层化存在量化之下是某个 `ρ`{.Agda} 的图，而目标，即属于 `SatW ψ`{.Agda}，是真值。后向的假设由 `P z`{.Agda} 给出 `Meaning ψ ρ`{.Agda}，反方向读 `Semantic.Sat-small-spec`{.Agda} 就得到属于关系。没有整体选定任何解码向量。
<!--ja-->
内向きの半分では、環境集合の要素 `z`{.Agda} は、やはり層化存在量化の下である `ρ`{.Agda} のグラフであり、目標である `SatW ψ`{.Agda} への所属は真理値である。逆方向の仮定が `P z`{.Agda} から `Meaning ψ ρ`{.Agda} を与え、`Semantic.Sat-small-spec`{.Agda} を逆向きに読めば所属が得られる。復号するベクトルは大域的には選ばれない。
<!--/-->

```agda
      inn : (z : S) → z .fst ∈ᵗ (envSet W n) .fst → ⟨ P z ⟩♯ → z .fst ∈ᵗ (SatW ψ) .fst
      inn z hz hp = recΩ (z .fst ∈ (SatW ψ) .fst)
        (λ { (ρ , qz) → subst ⟨_⟩♯ (sym (Semantic.Sat-small-spec W ψ ρ z qz)) (b ρ z qz hp) })
        (Semantic.envSet-vectors W z hz)
```

<!--en-->
**Lemma** (`child`{.Agda}) The coded extension and the inner extension agree. Let `a`{.Agda} be a formula with one more variable, `ρ`{.Agda} an inner environment, `x`{.Agda} an inner element, and `γ`{.Agda} an environment whose position `zi`{.Agda} holds the graph of `ρ`{.Agda} and whose position `y₁i`{.Agda} holds the set `SatW a`{.Agda}. Then the statement that some member of the set at `y₁i`{.Agda} is the extension of the environment at `zi`{.Agda} by `x`{.Agda}, evaluated with `Semantic.intoL W x`{.Agda} in front of `γ`{.Agda}, equals `Meaning a (x ∷ ρ)`{.Agda} as a truth value.
<!--zh-->
**引理** (`child`{.Agda}) 编码的扩展与内部的扩展一致。设 `a`{.Agda} 是多含一个变元的公式，`ρ`{.Agda} 是内部环境，`x`{.Agda} 是内部元素，`γ`{.Agda} 是一个环境，其位置 `zi`{.Agda} 存放 `ρ`{.Agda} 的图，位置 `y₁i`{.Agda} 存放集合 `SatW a`{.Agda}。那么「位置 `y₁i`{.Agda} 处集合的某个元素是位置 `zi`{.Agda} 处环境经 `x`{.Agda} 扩展所得」这一陈述，在 `Semantic.intoL W x`{.Agda} 置于 `γ`{.Agda} 之前的环境中求值，作为真值等于 `Meaning a (x ∷ ρ)`{.Agda}。
<!--ja-->
**補題** (`child`{.Agda}) 符号化された拡張と内部の拡張は一致する。`a`{.Agda} を変数が一つ多い論理式、`ρ`{.Agda} を内部の環境、`x`{.Agda} を内部の要素、`γ`{.Agda} を位置 `zi`{.Agda} が `ρ`{.Agda} のグラフを、位置 `y₁i`{.Agda} が集合 `SatW a`{.Agda} を保持する環境とする。すると、位置 `y₁i`{.Agda} の集合のある要素が、位置 `zi`{.Agda} の環境を `x`{.Agda} で拡張したものである、という主張は、`Semantic.intoL W x`{.Agda} を `γ`{.Agda} の前に置いた環境で評価すると、真理値として `Meaning a (x ∷ ρ)`{.Agda} に等しい。
<!--/-->

```agda
    child : ∀ {n k} (a : Formula Ab (suc n)) (ρ : Vec DB.SM n) (x : DB.SM)
      (γ : Vec S k) (zi y₁i : Fin k) → (lookup zi γ) .fst ≡ Semantic.graph W ρ
      → (lookup y₁i γ) .fst ≡ (SatW a) .fst
      → ((Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc y₁i)) (consAtL i0 i1 (sh 2 zi)))
        ≡ Meaning a (x ∷ ρ)
```

<!--en-->
**Proof** An equation of truth values follows from an implication in each direction, by `hProp♯≡`{.Agda}. The two directions are named in the where-block.
<!--zh-->
**证明** 真值的等式由两个方向上各一个蕴涵得到，用的是 `hProp♯≡`{.Agda}。这两个方向在 where 块中命名。
<!--ja-->
**証明** 真理値の等式は、`hProp♯≡`{.Agda} により各向きの含意から得られる。二つの向きは where ブロックで名付けられる。
<!--/-->

```agda
    child a ρ x γ zi y₁i qz qa = hProp♯≡ out inn
      where
```

<!--en-->
The outward direction starts from the coded statement.
<!--zh-->
向外的方向从编码的陈述出发。
<!--ja-->
外向きの方向は符号化された主張から始まる。
<!--/-->

```agda
      out : ⟨ (Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc y₁i)) (consAtL i0 i1 (sh 2 zi)) ⟩♯
          → ⟨ Meaning a (x ∷ ρ) ⟩♯
```

<!--en-->
The statement is a sheaf existential of a member `e`{.Agda} of the set at `y₁i`{.Agda} with a proof that `e`{.Agda} is the extension, and the goal is a truth value, so `recΩ`{.Agda} opens it. The reader `Semantic.consAtL-out`{.Agda} identifies `e`{.Agda} with the graph of `x ∷ ρ`{.Agda}, using the equation for the graph of `ρ`{.Agda}. After `qa`{.Agda} turns the membership of `e`{.Agda} into membership in `SatW a`{.Agda}, `Semantic.Sat-small-spec`{.Agda} gives `Meaning a (x ∷ ρ)`{.Agda}.
<!--zh-->
这个陈述是 `y₁i`{.Agda} 处集合的某个元素 `e`{.Agda} 连同「`e`{.Agda} 是扩展」的证明的层化存在量化，目标是真值，所以 `recΩ`{.Agda} 打开它。读取式 `Semantic.consAtL-out`{.Agda} 借助关于 `ρ`{.Agda} 的图的等式，把 `e`{.Agda} 等同于 `x ∷ ρ`{.Agda} 的图。`qa`{.Agda} 把 `e`{.Agda} 的成员关系变成属于 `SatW a`{.Agda} 之后，`Semantic.Sat-small-spec`{.Agda} 给出 `Meaning a (x ∷ ρ)`{.Agda}。
<!--ja-->
この主張は、位置 `y₁i`{.Agda} の集合の要素 `e`{.Agda} と、`e`{.Agda} が拡張であることの証明の層化存在量化であり、目標は真理値なので、`recΩ`{.Agda} がそれを開く。読み取り式 `Semantic.consAtL-out`{.Agda} は、`ρ`{.Agda} のグラフについての等式を用いて、`e`{.Agda} を `x ∷ ρ`{.Agda} のグラフと同一視する。`qa`{.Agda} が `e`{.Agda} の所属を `SatW a`{.Agda} への所属に変えた後、`Semantic.Sat-small-spec`{.Agda} が `Meaning a (x ∷ ρ)`{.Agda} を与える。
<!--/-->

```agda
      out = recΩ (Meaning a (x ∷ ρ)) (λ { (e , he , hc) →
        subst ⟨_⟩♯ (Semantic.Sat-small-spec W a (x ∷ ρ) e
          (Semantic.consAtL-out W ρ x (e ∷ Semantic.intoL W x ∷ γ) i0 i1 (sh 2 zi) qz refl hc))
          (subst (λ X → e .fst ∈ᵗ X) qa he) })
```

<!--en-->
The inward direction starts from the meaning.
<!--zh-->
向内的方向从含义出发。
<!--ja-->
内向きの方向は意味から始まる。
<!--/-->

```agda
      inn : ⟨ Meaning a (x ∷ ρ) ⟩♯
          → ⟨ (Semantic.intoL W x ∷ γ) ⊨ ∃̇∈ (var (suc y₁i)) (consAtL i0 i1 (sh 2 zi)) ⟩♯
```

<!--en-->
The witness is the canonical environment `Semantic.envFor W (x ∷ ρ)`{.Agda}, inserted by `∣_∣♯`{.Agda}.
<!--zh-->
见证是典范环境 `Semantic.envFor W (x ∷ ρ)`{.Agda}，由 `∣_∣♯`{.Agda} 放入。
<!--ja-->
証人は正準な環境 `Semantic.envFor W (x ∷ ρ)`{.Agda} であり、`∣_∣♯`{.Agda} で挿入される。
<!--/-->

```agda
      inn h = ∣ Semantic.envFor W (x ∷ ρ)
```

<!--en-->
Reading `Semantic.Sat-small-spec`{.Agda} backwards, with `Semantic.envFor-graph`{.Agda}, turns the meaning into its membership in `SatW a`{.Agda}, and `qa`{.Agda} moves this to the set at `y₁i`{.Agda}.
<!--zh-->
借助 `Semantic.envFor-graph`{.Agda} 反方向读 `Semantic.Sat-small-spec`{.Agda}，含义就变成它属于 `SatW a`{.Agda}，`qa`{.Agda} 再把这一点移到 `y₁i`{.Agda} 处的集合。
<!--ja-->
`Semantic.envFor-graph`{.Agda} を伴って `Semantic.Sat-small-spec`{.Agda} を逆向きに読むと、意味はこの環境の `SatW a`{.Agda} への所属になり、`qa`{.Agda} がこれを位置 `y₁i`{.Agda} の集合へ移す。
<!--/-->

```agda
        , subst (λ X → (Semantic.envFor W (x ∷ ρ)) .fst ∈ᵗ X) (sym qa)
          (subst ⟨_⟩♯ (sym (Semantic.Sat-small-spec W a (x ∷ ρ) (Semantic.envFor W (x ∷ ρ))
            (Semantic.envFor-graph W (x ∷ ρ)))) h)
```

<!--en-->
The reader `Semantic.consAtL-in`{.Agda} shows that the same environment is the extension of the environment at `zi`{.Agda} by `x`{.Agda}.
<!--zh-->
读取式 `Semantic.consAtL-in`{.Agda} 说明同一个环境是 `zi`{.Agda} 处环境经 `x`{.Agda} 扩展所得。
<!--ja-->
読み取り式 `Semantic.consAtL-in`{.Agda} は、同じ環境が位置 `zi`{.Agda} の環境を `x`{.Agda} で拡張したものであることを示す。
<!--/-->

```agda
        , Semantic.consAtL-in W ρ x (Semantic.envFor W (x ∷ ρ) ∷ Semantic.intoL W x ∷ γ)
            i0 i1 (sh 2 zi) qz refl (Semantic.envFor-graph W (x ∷ ρ)) ∣♯
```

<!--en-->
### The existential and the universal

**Lemma** (`exBridge`{.Agda}) Let `a`{.Agda} be a formula with one more variable and `γ`{.Agda} an environment whose positions `wi`{.Agda} and `y₁i`{.Agda} hold `Wv`{.Agda} and the set `SatW a`{.Agda}. Then `SatW (∃̇ a)`{.Agda} is exactly the part of the environment set cut out by `quEx wi y₁i`{.Agda}.
<!--zh-->
### 存在与全称

**引理** (`exBridge`{.Agda}) 设 `a`{.Agda} 是多含一个变元的公式，`γ`{.Agda} 是一个环境，其位置 `wi`{.Agda} 与 `y₁i`{.Agda} 存放 `Wv`{.Agda} 与集合 `SatW a`{.Agda}。那么 `SatW (∃̇ a)`{.Agda} 恰是环境集合中由 `quEx wi y₁i`{.Agda} 截出的部分。
<!--ja-->
### 存在と全称

**補題** (`exBridge`{.Agda}) `a`{.Agda} を変数が一つ多い論理式、`γ`{.Agda} を位置 `wi`{.Agda} と `y₁i`{.Agda} が `Wv`{.Agda} と集合 `SatW a`{.Agda} を保持する環境とする。すると `SatW (∃̇ a)`{.Agda} はちょうど環境集合のうち `quEx wi y₁i`{.Agda} で切り出される部分である。
<!--/-->

```agda
  exBridge : ∀ {n} (a : Formula Ab (suc n)) {k : ℕ} (γ : Vec S k) (wi y₁i : Fin k)
           → (lookup wi γ) .fst ≡ Wv → (lookup y₁i γ) .fst ≡ (SatW a) .fst
           → ExtFact ((SatW (∃̇ a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ γ) ⊨ quEx wi y₁i ⟩♯)
```

<!--en-->
**Proof** By `direct-extension`{.Agda} two maps are needed, and each stays under a sheaf existential.
<!--zh-->
**证明** 由 `direct-extension`{.Agda} 需要两个映射，每个都停留在层化存在量化之下。
<!--ja-->
**証明** `direct-extension`{.Agda} により二つの写像が必要で、どちらも層化存在量化の下にとどまる。
<!--/-->

```agda
  exBridge a γ wi y₁i qw qa = direct-extension (∃̇ a) (λ z → (z ∷ γ) ⊨ quEx wi y₁i)
```

<!--en-->
The meaning of `∃̇ a`{.Agda} is a sheaf existential of an inner element `x`{.Agda} with `Meaning a (x ∷ ρ)`{.Agda}. From it `map♯`{.Agda} produces the witness of `quEx`{.Agda}: the element `Semantic.intoL W x`{.Agda} of `S`{.Agda}, its membership in the set at `wi`{.Agda}, and the coded extension, from `child`{.Agda} read backwards.
<!--zh-->
`∃̇ a`{.Agda} 的含义是内部元素 `x`{.Agda} 与 `Meaning a (x ∷ ρ)`{.Agda} 的层化存在量化。`map♯`{.Agda} 由它产生 `quEx`{.Agda} 的见证：`S`{.Agda} 的元素 `Semantic.intoL W x`{.Agda}，它属于 `wi`{.Agda} 处集合的证明，以及编码的扩展，后者来自反方向读 `child`{.Agda}。
<!--ja-->
`∃̇ a`{.Agda} の意味は、内部の要素 `x`{.Agda} と `Meaning a (x ∷ ρ)`{.Agda} の層化存在量化である。`map♯`{.Agda} がそこから `quEx`{.Agda} の証人を作る。すなわち `S`{.Agda} の要素 `Semantic.intoL W x`{.Agda}、それが位置 `wi`{.Agda} の集合に属する証明、そして `child`{.Agda} を逆向きに読んで得る符号化された拡張である。
<!--/-->

```agda
    (λ ρ z qz → map♯ (λ { (x , h) → Semantic.intoL W x
      , subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd)
      , subst ⟨_⟩♯ (sym (child a ρ x (z ∷ γ) i0 (suc y₁i) qz qa)) h }))
```

<!--en-->
Conversely, an element of the set at `wi`{.Agda} with a coded extension gives the inner element made of its underlying set and its membership in `Wv`{.Agda}, and `child`{.Agda} read forwards gives the meaning of `a`{.Agda}.
<!--zh-->
反过来，`wi`{.Agda} 处集合的一个元素连同编码的扩展，给出由它的[底层]{.gloss}集合及其属于 `Wv`{.Agda} 的证明构成的内部元素，正方向读 `child`{.Agda} 就得到 `a`{.Agda} 的含义。
<!--ja-->
逆に、位置 `wi`{.Agda} の集合の要素とその符号化された拡張からは、基礎となる集合と `Wv`{.Agda} への所属からなる内部の要素が得られ、`child`{.Agda} を順向きに読めば `a`{.Agda} の意味が得られる。
<!--/-->

```agda
    (λ ρ z qz → map♯ (λ { (x , hx , h) → (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
      , subst ⟨_⟩♯ (child a ρ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
        (z ∷ γ) i0 (suc y₁i) qz qa) h }))
```

<!--en-->
**Lemma** (`allBridge`{.Agda}) Under the same assumptions, `SatW (∀̇ a)`{.Agda} is exactly the part of the environment set cut out by `quAll wi y₁i`{.Agda}.
<!--zh-->
**引理** (`allBridge`{.Agda}) 在同样的假设下，`SatW (∀̇ a)`{.Agda} 恰是环境集合中由 `quAll wi y₁i`{.Agda} 截出的部分。
<!--ja-->
**補題** (`allBridge`{.Agda}) 同じ仮定の下で、`SatW (∀̇ a)`{.Agda} はちょうど環境集合のうち `quAll wi y₁i`{.Agda} で切り出される部分である。
<!--/-->

```agda
  allBridge : ∀ {n} (a : Formula Ab (suc n)) {k : ℕ} (γ : Vec S k) (wi y₁i : Fin k)
            → (lookup wi γ) .fst ≡ Wv → (lookup y₁i γ) .fst ≡ (SatW a) .fst
            → ExtFact ((SatW (∀̇ a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ γ) ⊨ quAll wi y₁i ⟩♯)
```

<!--en-->
**Proof** Again by `direct-extension`{.Agda}, with functions in place of sheaf existentials.
<!--zh-->
**证明** 仍用 `direct-extension`{.Agda}，只是用函数代替层化存在量化。
<!--ja-->
**証明** やはり `direct-extension`{.Agda} により、層化存在量化の代わりに関数を用いる。
<!--/-->

```agda
  allBridge a γ wi y₁i qw qa = direct-extension (∀̇ a) (λ z → (z ∷ γ) ⊨ quAll wi y₁i)
```

<!--en-->
Given the meaning of `∀̇ a`{.Agda}, a function over inner elements, and an element `x`{.Agda} of the set at `wi`{.Agda}, apply the meaning to the inner element made of `x`{.Agda} and its membership in `Wv`{.Agda}, and read `child`{.Agda} backwards.
<!--zh-->
给定 `∀̇ a`{.Agda} 的含义，即定义在内部元素上的函数，以及 `wi`{.Agda} 处集合的元素 `x`{.Agda}，把含义作用于由 `x`{.Agda} 及其属于 `Wv`{.Agda} 的证明构成的内部元素，再反方向读 `child`{.Agda}。
<!--ja-->
`∀̇ a`{.Agda} の意味、すなわち内部の要素の上の関数と、位置 `wi`{.Agda} の集合の要素 `x`{.Agda} が与えられたとき、意味を、`x`{.Agda} と `Wv`{.Agda} への所属からなる内部の要素に適用し、`child`{.Agda} を逆向きに読む。
<!--/-->

```agda
    (λ ρ z qz h x hx → subst ⟨_⟩♯
      (sym (child a ρ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx) (z ∷ γ) i0 (suc y₁i) qz qa))
      (h (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)))
```

<!--en-->
Given the coded statement and an inner element `x`{.Agda}, apply it to `Semantic.intoL W x`{.Agda} with its membership in the set at `wi`{.Agda}, and read `child`{.Agda} forwards.
<!--zh-->
给定编码的陈述和内部元素 `x`{.Agda}，把它作用于 `Semantic.intoL W x`{.Agda} 及其属于 `wi`{.Agda} 处集合的证明，再正方向读 `child`{.Agda}。
<!--ja-->
符号化された主張と内部の要素 `x`{.Agda} が与えられたときは、それを `Semantic.intoL W x`{.Agda} とそれが位置 `wi`{.Agda} の集合に属する証明に適用し、`child`{.Agda} を順向きに読む。
<!--/-->

```agda
    (λ ρ z qz h x → subst ⟨_⟩♯ (child a ρ x (z ∷ γ) i0 (suc y₁i) qz qa)
      (h (Semantic.intoL W x) (subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd))))
```

<!--en-->
### The bounded quantifiers

A bounded quantifier first evaluates its bounding term. The two formulas below add this step to `quAll`{.Agda} and `quEx`{.Agda}, using `tmIs`{.Agda} with the term code at the position `ti`{.Agda}.

**Construction** (`bqAll`{.Agda} `bqEx`{.Agda})

- `bqAll`{.Agda} For every `v`{.Agda} in the set at `wi`{.Agda} that is a value of the term coded at `ti`{.Agda}, every element `x`{.Agda} of the set at `wi`{.Agda} that belongs to `v`{.Agda} has a coded extension in the set at `y₁i`{.Agda}.
- `bqEx`{.Agda} Some `v`{.Agda} in the set at `wi`{.Agda} is a value of the term coded at `ti`{.Agda}, and some element `x`{.Agda} of the set at `wi`{.Agda} that belongs to `v`{.Agda} has a coded extension in the set at `y₁i`{.Agda}.
<!--zh-->
### 有界量词

有界量词先对它的界词项求值。下面两条公式把这一步加到 `quAll`{.Agda} 与 `quEx`{.Agda} 上，用的是 `tmIs`{.Agda}，词项的码在位置 `ti`{.Agda}。

**构造** (`bqAll`{.Agda} `bqEx`{.Agda})

- `bqAll`{.Agda} 对 `wi`{.Agda} 处集合中是位置 `ti`{.Agda} 所编码词项的值的每个 `v`{.Agda}，`wi`{.Agda} 处集合中属于 `v`{.Agda} 的每个元素 `x`{.Agda} 在 `y₁i`{.Agda} 处的集合中都有编码的扩展。
- `bqEx`{.Agda} `wi`{.Agda} 处集合中有一个 `v`{.Agda} 是位置 `ti`{.Agda} 所编码词项的值，并且 `wi`{.Agda} 处集合中属于 `v`{.Agda} 的某个元素 `x`{.Agda} 在 `y₁i`{.Agda} 处的集合中有编码的扩展。
<!--ja-->
### 有界量化子

有界量化子はまず上限の項を評価する。次の二つの論理式は、この段階を `quAll`{.Agda} と `quEx`{.Agda} に加えたもので、位置 `ti`{.Agda} の項の符号に `tmIs`{.Agda} を用いる。

**構成** (`bqAll`{.Agda} `bqEx`{.Agda})

- `bqAll`{.Agda} 位置 `ti`{.Agda} で符号化された項の値であるような位置 `wi`{.Agda} の集合のすべての `v`{.Agda} について、位置 `wi`{.Agda} の集合の要素で `v`{.Agda} に属するすべての `x`{.Agda} が、位置 `y₁i`{.Agda} の集合に符号化された拡張をもつ。
- `bqEx`{.Agda} 位置 `wi`{.Agda} の集合のある `v`{.Agda} が位置 `ti`{.Agda} で符号化された項の値であり、位置 `wi`{.Agda} の集合の要素で `v`{.Agda} に属するある `x`{.Agda} が、位置 `y₁i`{.Agda} の集合に符号化された拡張をもつ。
<!--/-->

```agda
  bqAll bqEx : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S (1 + k)
  bqAll wi ti y₁i N0i N1i =
    ∀̇∈ (var (suc wi)) (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i))
      ⇒̇ ∀̇∈ (var (suc (suc wi))) ((var i0 ∈̇ var i1) ⇒̇ ∃̇∈ (var (suc (suc (suc y₁i)))) (consAtL i0 i1 i3)))
```

<!--en-->
The existential version has the same shape, with conjunctions in place of the implications.
<!--zh-->
存在版本形状相同，用合取代替蕴涵。
<!--ja-->
存在版は同じ形で、含意の代わりに連言を用いる。
<!--/-->

```agda
  bqEx wi ti y₁i N0i N1i =
    ∃̇∈ (var (suc wi)) (tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i))
      ∧̇ ∃̇∈ (var (suc (suc wi))) ((var i0 ∈̇ var i1) ∧̇ ∃̇∈ (var (suc (suc (suc y₁i)))) (consAtL i0 i1 i3)))
```

<!--en-->
### Values of terms

The bounded quantifier and the atoms read terms through their codes, so we first relate `TmIsV`{.Agda} to the inner value of a term. The inner value `value t ρ`{.Agda} is the evaluation, in the inner structure, of the term whose constant names are sent to the members they denote.
<!--zh-->
### 词项的值

有界量词与原子公式通过词项的码来读取词项，所以我们先把 `TmIsV`{.Agda} 与词项的内部值联系起来。内部值 `value t ρ`{.Agda} 是把常元名换成它们所指的元素之后，词项在内部结构中的求值。
<!--ja-->
### 項の値

有界量化子と原子論理式は項をその符号を通して読むので、まず `TmIsV`{.Agda} を項の内部の値に結びつける。内部の値 `value t ρ`{.Agda} は、定数名をそれが指す要素に送った項を、内部の構造で評価したものである。
<!--/-->

```agda
  private
    value : ∀ {n} → Term Ab n → Vec DB.SM n → DB.SM
    value t ρ = ⟦ mapTm DB.ι t ⟧ᴮ ρ
```

<!--en-->
**Lemma** (`term-out`{.Agda}) Let `z`{.Agda} be an element of `S`{.Agda} whose underlying set is the graph of `ρ`{.Agda}. If `TmIsV`{.Agda} holds for the code `ct t`{.Agda}, the set `z .fst`{.Agda} and a value `v`{.Agda}, then `v`{.Agda} is the underlying set of the inner value of `t`{.Agda}.
<!--zh-->
**引理** (`term-out`{.Agda}) 设 `z`{.Agda} 是 `S`{.Agda} 的元素，其[底层]{.gloss}集合是 `ρ`{.Agda} 的图。若 `TmIsV`{.Agda} 对码 `ct t`{.Agda}、集合 `z .fst`{.Agda} 与值 `v`{.Agda} 成立，则 `v`{.Agda} 是 `t`{.Agda} 的内部值的[底层]{.gloss}集合。
<!--ja-->
**補題** (`term-out`{.Agda}) `z`{.Agda} を、基礎となる集合が `ρ`{.Agda} のグラフである `S`{.Agda} の要素とする。`TmIsV`{.Agda} が符号 `ct t`{.Agda}、集合 `z .fst`{.Agda}、値 `v`{.Agda} について成り立つならば、`v`{.Agda} は `t`{.Agda} の内部の値の基礎となる集合である。
<!--/-->

```agda
    term-out : ∀ {n} (t : Term Ab n) (ρ : Vec DB.SM n) (z v : S)
      → z .fst ≡ Semantic.graph W ρ → TmIsV (ct t) (z .fst) (v .fst)
      → v .fst ≡ (value t ρ) .fst
```

<!--en-->
**Proof** By cases on `t`{.Agda}. The target is a truth value, so `recΩ`{.Agda} opens the sheaf existential in `TmIsV`{.Agda}. For a constant, the code is the pair of the tag 0 and the denotation of the constant. In the first branch, injectivity of the pair `pr-inj`{.Agda} gives the equation. The second branch would equate the numerals 0 and 1, and `znots`{.Agda} refutes it.
<!--zh-->
**证明** 对 `t`{.Agda} 分情形。目标是真值，所以 `recΩ`{.Agda} 打开 `TmIsV`{.Agda} 中的层化存在量化。对常元，码是标签 0 与该常元所指之物的有序对。在第一个分支中，有序对的单射性 `pr-inj`{.Agda} 给出等式。第二个分支会使数码 0 与 1 相等，被 `znots`{.Agda} 否定。
<!--ja-->
**証明** `t`{.Agda} についての場合分けによる。目標は真理値なので、`recΩ`{.Agda} が `TmIsV`{.Agda} の層化存在量化を開く。定数の場合、符号はタグ 0 とその定数の指すものの対である。最初の枝では、対の単射性 `pr-inj`{.Agda} が等式を与える。二つ目の枝は数項 0 と 1 を等しくしてしまい、`znots`{.Agda} がそれを退ける。
<!--/-->

```agda
    term-out (con d) ρ z v qz = recΩ (PathΩ (v .fst) ((value (con d) ρ) .fst))
      (λ { (inl e) → sym (pr-inj e .snd)
         ; (inr (i , e , _)) → ⊥₀-rec (znots (#-inj′ {0} {1} (pr-inj e .fst))) })
```

<!--en-->
For a variable `i`{.Agda}, the code is the pair of the tag 1 and the numeral of `i`{.Agda}. The first branch would equate the numerals 1 and 0, and `snotz`{.Agda} refutes it. In the second branch, `pr-inj`{.Agda} identifies the stored index with the numeral of `i`{.Agda}, the equation `qz`{.Agda} moves the membership of the pair into the canonical graph of `ρ`{.Agda}, and `lookup-spec`{.Agda} says that `v`{.Agda} is then the `i`{.Agda}-th value of `ρ`{.Agda}.
<!--zh-->
对变元 `i`{.Agda}，码是标签 1 与 `i`{.Agda} 的数码的有序对。第一个分支会使数码 1 与 0 相等，被 `snotz`{.Agda} 否定。在第二个分支中，`pr-inj`{.Agda} 把存放的下标等同于 `i`{.Agda} 的数码，等式 `qz`{.Agda} 把该有序对的成员关系移到 `ρ`{.Agda} 的典范图中，`lookup-spec`{.Agda} 则说此时 `v`{.Agda} 就是 `ρ`{.Agda} 的第 `i`{.Agda} 个值。
<!--ja-->
変数 `i`{.Agda} の場合、符号はタグ 1 と `i`{.Agda} の数項の対である。最初の枝は数項 1 と 0 を等しくしてしまい、`snotz`{.Agda} がそれを退ける。二つ目の枝では、`pr-inj`{.Agda} が保持された添字を `i`{.Agda} の数項と同一視し、等式 `qz`{.Agda} がその対の所属を `ρ`{.Agda} の正準なグラフへ移し、`lookup-spec`{.Agda} は `v`{.Agda} がそのとき `ρ`{.Agda} の第 `i`{.Agda} 番目の値であることを述べる。
<!--/-->

```agda
    term-out (var i) ρ z v qz = recΩ (PathΩ (v .fst) ((value (var i) ρ) .fst))
      (λ { (inl e) → ⊥₀-rec (snotz (#-inj′ {1} {0} (pr-inj e .fst)))
         ; (inr (j , e , hp)) → subst ⟨_⟩♯ (lookup-spec (Semantic.values W ρ) i (v .fst))
             (subst2 (λ a E → pr a (v .fst) ∈ᵗ E) (sym (pr-inj e .snd)) qz hp) })
```

<!--en-->
**Lemma** (`term-in`{.Agda}) Conversely, if `v`{.Agda} is the underlying set of the inner value of `t`{.Agda}, then `TmIsV`{.Agda} holds for `ct t`{.Agda}, the set `z .fst`{.Agda} and `v`{.Agda}.
<!--zh-->
**引理** (`term-in`{.Agda}) 反过来，若 `v`{.Agda} 是 `t`{.Agda} 的内部值的[底层]{.gloss}集合，则 `TmIsV`{.Agda} 对 `ct t`{.Agda}、集合 `z .fst`{.Agda} 与 `v`{.Agda} 成立。
<!--ja-->
**補題** (`term-in`{.Agda}) 逆に、`v`{.Agda} が `t`{.Agda} の内部の値の基礎となる集合ならば、`TmIsV`{.Agda} は `ct t`{.Agda}、集合 `z .fst`{.Agda}、`v`{.Agda} について成り立つ。
<!--/-->

```agda
    term-in : ∀ {n} (t : Term Ab n) (ρ : Vec DB.SM n) (z v : S)
      → z .fst ≡ Semantic.graph W ρ → v .fst ≡ (value t ρ) .fst
      → TmIsV (ct t) (z .fst) (v .fst)
```

<!--en-->
**Proof** For a constant, the given equation is reversed and the first branch is formed with the tag 0. For a variable `i`{.Agda}, the second branch uses the numeral of `i`{.Agda} as the index. The reader `lookup-spec`{.Agda} turns the equation on `v`{.Agda} into membership of the pair in the canonical graph of `ρ`{.Agda}, and `qz`{.Agda} moves it into `z .fst`{.Agda}. Both results are inserted by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 对常元，把所给等式反转，并以标签 0 构成第一个分支。对变元 `i`{.Agda}，第二个分支用 `i`{.Agda} 的数码作下标。读取式 `lookup-spec`{.Agda} 把关于 `v`{.Agda} 的等式变成该有序对属于 `ρ`{.Agda} 的典范图，`qz`{.Agda} 再把它移到 `z .fst`{.Agda} 中。两种结果都由 `∣_∣♯`{.Agda} 放入。
<!--ja-->
**証明** 定数の場合は、与えられた等式を逆にし、タグ 0 で最初の枝を作る。変数 `i`{.Agda} の場合は、二つ目の枝が `i`{.Agda} の数項を添字として用いる。読み取り式 `lookup-spec`{.Agda} が `v`{.Agda} についての等式を、その対の `ρ`{.Agda} の正準なグラフへの所属に変え、`qz`{.Agda} がそれを `z .fst`{.Agda} へ移す。どちらの結果も `∣_∣♯`{.Agda} で挿入される。
<!--/-->

```agda
    term-in (con d) ρ z v qz e = ∣ inl (cong (pr (# 0)) (sym e)) ∣♯
    term-in (var i) ρ z v qz e = ∣ inr (# (toℕ i) , refl
      , subst (λ E → pr (# (toℕ i)) (v .fst) ∈ᵗ E) (sym qz)
          (subst ⟨_⟩♯ (sym (lookup-spec (Semantic.values W ρ) i (v .fst))) e)) ∣♯
```

<!--en-->
### The bounded quantifiers, semantically

The module `BqBridge`{.Agda} fixes a term `t`{.Agda}, a formula `a`{.Agda} with one more variable, and an environment `Γ`{.Agda} whose positions `wi`{.Agda}, `ti`{.Agda} and `y₁i`{.Agda} hold `Wv`{.Agda}, the code `ct t`{.Agda} and the set `SatW a`{.Agda}, and whose positions `N0i`{.Agda} and `N1i`{.Agda} hold the numerals 0 and 1. The equations `qw`{.Agda}, `qt`{.Agda}, `qa`{.Agda}, `q0`{.Agda} and `q1`{.Agda} record this.
<!--zh-->
### 有界量词的语义

模块 `BqBridge`{.Agda} 固定一个词项 `t`{.Agda}、一个多含一个变元的公式 `a`{.Agda}，以及一个环境 `Γ`{.Agda}：它的位置 `wi`{.Agda}、`ti`{.Agda} 与 `y₁i`{.Agda} 存放 `Wv`{.Agda}、码 `ct t`{.Agda} 与集合 `SatW a`{.Agda}，位置 `N0i`{.Agda} 与 `N1i`{.Agda} 存放数码 0 与 1。等式 `qw`{.Agda}、`qt`{.Agda}、`qa`{.Agda}、`q0`{.Agda} 与 `q1`{.Agda} 记录了这些。
<!--ja-->
### 有界量化子の意味論

モジュール `BqBridge`{.Agda} は、項 `t`{.Agda}、変数が一つ多い論理式 `a`{.Agda}、そして位置 `wi`{.Agda}、`ti`{.Agda}、`y₁i`{.Agda} が `Wv`{.Agda}、符号 `ct t`{.Agda}、集合 `SatW a`{.Agda} を保持し、位置 `N0i`{.Agda} と `N1i`{.Agda} が数項 0 と 1 を保持する環境 `Γ`{.Agda} を固定する。等式 `qw`{.Agda}、`qt`{.Agda}、`qa`{.Agda}、`q0`{.Agda}、`q1`{.Agda} がこれを記録する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module BqBridge {n : ℕ} (t : Term Ab n) (a : Formula Ab (suc n)) {k : ℕ} (Γ : Vec S k)
    (wi ti y₁i N0i N1i : Fin k)
    (qw : (lookup wi Γ) .fst ≡ Wv) (qt : (lookup ti Γ) .fst ≡ ct t) (qa : (lookup y₁i Γ) .fst ≡ (SatW a) .fst)
    (q0 : (lookup N0i Γ) .fst ≡ # 0) (q1 : (lookup N1i Γ) .fst ≡ # 1) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`tmOut`{.Agda}) The term clause of the formulas, at the shifted positions, is read by `tmIs-out`{.Agda}, and `qt`{.Agda} replaces the code at the position `ti`{.Agda} by `ct t`{.Agda}. The result is `TmIsV`{.Agda} for the code of `t`{.Agda}.
<!--zh-->
**构造** (`tmOut`{.Agda}) 公式中位置移动后的词项子句由 `tmIs-out`{.Agda} 读取，`qt`{.Agda} 把位置 `ti`{.Agda} 处的码换成 `ct t`{.Agda}，结果是关于 `t`{.Agda} 的码的 `TmIsV`{.Agda}。
<!--ja-->
**構成** (`tmOut`{.Agda}) 論理式の項の節は、移動した位置で `tmIs-out`{.Agda} によって読まれ、`qt`{.Agda} が位置 `ti`{.Agda} の符号を `ct t`{.Agda} に置き換える。結果は `t`{.Agda} の符号についての `TmIsV`{.Agda} である。
<!--/-->

```agda
    private
      tmOut : (z v : S) → ⟨ (v ∷ z ∷ Γ) ⊨ tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) ⟩♯
            → TmIsV (ct t) (z .fst) (v .fst)
      tmOut z v h = subst (λ u → TmIsV u (z .fst) (v .fst)) qt
        (tmIs-out (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) (v ∷ z ∷ Γ) q0 q1 h)
```

<!--en-->
**Construction** (`tmIn'`{.Agda}) In the other direction, `qt`{.Agda} is used backwards and `tmIs-in`{.Agda} rebuilds the term clause from `TmIsV`{.Agda}.
<!--zh-->
**构造** (`tmIn'`{.Agda}) 在另一个方向上，反着用 `qt`{.Agda}，`tmIs-in`{.Agda} 由 `TmIsV`{.Agda} 重建词项子句。
<!--ja-->
**構成** (`tmIn'`{.Agda}) 逆向きでは、`qt`{.Agda} を逆に使い、`tmIs-in`{.Agda} が `TmIsV`{.Agda} から項の節を作り直す。
<!--/-->

```agda
      tmIn' : (z v : S) → TmIsV (ct t) (z .fst) (v .fst)
            → ⟨ (v ∷ z ∷ Γ) ⊨ tmIs (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) ⟩♯
      tmIn' z v h = tmIs-in (suc (suc ti)) i1 i0 (suc (suc N0i)) (suc (suc N1i)) (v ∷ z ∷ Γ) q0 q1
        (subst (λ u → TmIsV u (z .fst) (v .fst)) (sym qt) h)
```

<!--en-->
**Construction** (`bound`{.Agda}) For an inner environment `ρ`{.Agda}, the bound is the inner value of the bounding term, embedded in `S`{.Agda} by `Semantic.intoL`{.Agda}. It will be the witness for the value `v`{.Agda} of the term in the coded quantifier.
<!--zh-->
**构造** (`bound`{.Agda}) 对内部环境 `ρ`{.Agda}，界是界词项的内部值，经 `Semantic.intoL`{.Agda} 嵌入 `S`{.Agda}。它将作为编码量词中词项的值 `v`{.Agda} 的见证。
<!--ja-->
**構成** (`bound`{.Agda}) 内部の環境 `ρ`{.Agda} に対し、上限は上限の項の内部の値を `Semantic.intoL`{.Agda} で `S`{.Agda} に埋め込んだものである。これは符号化された量化子における項の値 `v`{.Agda} の証人になる。
<!--/-->

```agda
      bound : Vec DB.SM n → S
      bound ρ = Semantic.intoL W (value t ρ)
```

<!--en-->
**Lemma** (`bound∈W`{.Agda}) The bound lies in the set at `wi`{.Agda}: the inner value of `t`{.Agda} is a member of `W`{.Agda}, and `qw`{.Agda} moves this to the set at the position `wi`{.Agda}.
<!--zh-->
**引理** (`bound∈W`{.Agda}) 界属于 `wi`{.Agda} 处的集合：`t`{.Agda} 的内部值是 `W`{.Agda} 的元素，`qw`{.Agda} 把这一点移到位置 `wi`{.Agda} 处的集合。
<!--ja-->
**補題** (`bound∈W`{.Agda}) 上限は位置 `wi`{.Agda} の集合に属する。`t`{.Agda} の内部の値は `W`{.Agda} の要素であり、`qw`{.Agda} がこれを位置 `wi`{.Agda} の集合へ移す。
<!--/-->

```agda
      bound∈W : (ρ : Vec DB.SM n) → (bound ρ) .fst ∈ᵗ (lookup wi Γ) .fst
      bound∈W ρ = subst (λ X → (value t ρ) .fst ∈ᵗ X)
        (sym qw) ((value t ρ) .snd)
```

<!--en-->
**Lemma** (`bound-term`{.Agda}) When `z`{.Agda} is the graph of `ρ`{.Agda}, the bound is a value of the term code at `z`{.Agda}: `term-in`{.Agda} applies with `refl`{.Agda}, because the underlying set of the bound is the inner value by definition.
<!--zh-->
**引理** (`bound-term`{.Agda}) 当 `z`{.Agda} 是 `ρ`{.Agda} 的图时，界是词项码在 `z`{.Agda} 处的一个值：`term-in`{.Agda} 配合 `refl`{.Agda} 成立，因为界的[底层]{.gloss}集合按定义就是内部值。
<!--ja-->
**補題** (`bound-term`{.Agda}) `z`{.Agda} が `ρ`{.Agda} のグラフであるとき、上限は項の符号の `z`{.Agda} での値である。上限の基礎となる集合が定義により内部の値なので、`term-in`{.Agda} が `refl`{.Agda} とともに適用できる。
<!--/-->

```agda
      bound-term : (ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ
                 → TmIsV (ct t) (z .fst) ((bound ρ) .fst)
      bound-term ρ z qz = term-in t ρ z (bound ρ) qz refl
```

<!--en-->
**Lemma** (`bound-read`{.Agda}) The bound satisfies the term clause of the formulas at the shifted positions, by `tmIn'`{.Agda} applied to `bound-term`{.Agda}.
<!--zh-->
**引理** (`bound-read`{.Agda}) 界在位置移动后满足公式中的词项子句，这由 `tmIn'`{.Agda} 作用于 `bound-term`{.Agda} 得到。
<!--ja-->
**補題** (`bound-read`{.Agda}) 上限は、移動した位置で論理式の項の節を満たす。これは `bound-term`{.Agda} に `tmIn'`{.Agda} を適用して得られる。
<!--/-->

```agda
      bound-read : (ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ
                 → ⟨ (bound ρ ∷ z ∷ Γ)
                     ⊨ tmIs (suc (suc ti)) i1 i0
                         (suc (suc N0i)) (suc (suc N1i)) ⟩♯
      bound-read ρ z qz = tmIn' z (bound ρ) (bound-term ρ z qz)
```

<!--en-->
**Lemma** (`allInBridge`{.Agda}) `SatW (∀̇∈ t a)`{.Agda} is exactly the part of the environment set cut out by `bqAll wi ti y₁i N0i N1i`{.Agda}.
<!--zh-->
**引理** (`allInBridge`{.Agda}) `SatW (∀̇∈ t a)`{.Agda} 恰是环境集合中由 `bqAll wi ti y₁i N0i N1i`{.Agda} 截出的部分。
<!--ja-->
**補題** (`allInBridge`{.Agda}) `SatW (∀̇∈ t a)`{.Agda} はちょうど環境集合のうち `bqAll wi ti y₁i N0i N1i`{.Agda} で切り出される部分である。
<!--/-->

```agda
    allInBridge : ExtFact ((SatW (∀̇∈ t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ bqAll wi ti y₁i N0i N1i ⟩♯)
```

<!--en-->
**Proof** By `direct-extension`{.Agda}, with functions in both directions.
<!--zh-->
**证明** 由 `direct-extension`{.Agda}，两个方向都用函数。
<!--ja-->
**証明** `direct-extension`{.Agda} により、どちらの向きも関数を用いる。
<!--/-->

```agda
    allInBridge = direct-extension (∀̇∈ t a) (λ z → (z ∷ Γ) ⊨ bqAll wi ti y₁i N0i N1i)
```

<!--en-->
Forward: we are given the meaning, a function over the inner elements in the value of `t`{.Agda}, a candidate value `v`{.Agda} satisfying the term clause, and an element `x`{.Agda} of the set at `wi`{.Agda} that belongs to `v`{.Agda}. By `term-out`{.Agda}, `v`{.Agda} is the inner value of `t`{.Agda}, so `x`{.Agda} belongs to it and the meaning gives `Meaning a (x ∷ ρ)`{.Agda}. Then `child`{.Agda} read backwards produces the coded extension.
<!--zh-->
向前：给定含义，即定义在 `t`{.Agda} 的值中的内部元素上的函数，给定满足词项子句的候选值 `v`{.Agda}，以及 `wi`{.Agda} 处集合中属于 `v`{.Agda} 的元素 `x`{.Agda}。由 `term-out`{.Agda}，`v`{.Agda} 是 `t`{.Agda} 的内部值，所以 `x`{.Agda} 属于它，含义给出 `Meaning a (x ∷ ρ)`{.Agda}；再反方向读 `child`{.Agda}，得到编码的扩展。
<!--ja-->
順方向。意味、すなわち `t`{.Agda} の値にある内部の要素の上の関数と、項の節を満たす候補の値 `v`{.Agda}、位置 `wi`{.Agda} の集合の要素で `v`{.Agda} に属する `x`{.Agda} が与えられる。`term-out`{.Agda} は `v`{.Agda} が `t`{.Agda} の内部の値であることを示すので、`x`{.Agda} はそれに属し、意味が `Meaning a (x ∷ ρ)`{.Agda} を与える。そして `child`{.Agda} を逆向きに読むと符号化された拡張が得られる。
<!--/-->

```agda
      (λ ρ z qz h v hv ht x hx hxv → subst ⟨_⟩♯
        (sym (child a ρ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
          (v ∷ z ∷ Γ) i1 (sh 2 y₁i) qz qa))
        (h (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
          (subst (λ V → x .fst ∈ᵗ V) (term-out t ρ z v qz (tmOut z v ht)) hxv)))
```

<!--en-->
Backward: given the coded statement and an inner element `x`{.Agda} in the value of `t`{.Agda}, apply the statement to the bound, with `bound∈W`{.Agda} and `bound-read`{.Agda}, and to `Semantic.intoL W x`{.Agda} with its membership, and read `child`{.Agda} forwards.
<!--zh-->
向后：给定编码的陈述和 `t`{.Agda} 的值中的内部元素 `x`{.Agda}，把陈述作用于界，并配以 `bound∈W`{.Agda} 与 `bound-read`{.Agda}，再作用于 `Semantic.intoL W x`{.Agda} 及其成员关系，最后正方向读 `child`{.Agda}。
<!--ja-->
逆方向。符号化された主張と `t`{.Agda} の値にある内部の要素 `x`{.Agda} が与えられたとき、主張を上限に、`bound∈W`{.Agda} と `bound-read`{.Agda} を添えて適用し、さらに `Semantic.intoL W x`{.Agda} とその所属に適用して、`child`{.Agda} を順向きに読む。
<!--/-->

```agda
      (λ ρ z qz h x hx → subst ⟨_⟩♯
        (child a ρ x (bound ρ ∷ z ∷ Γ) i1 (sh 2 y₁i) qz qa)
        (h (bound ρ) (bound∈W ρ) (bound-read ρ z qz)
          (Semantic.intoL W x) (subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd)) hx))
```

<!--en-->
**Lemma** (`exInBridge`{.Agda}) `SatW (∃̇∈ t a)`{.Agda} is exactly the part of the environment set cut out by `bqEx wi ti y₁i N0i N1i`{.Agda}.
<!--zh-->
**引理** (`exInBridge`{.Agda}) `SatW (∃̇∈ t a)`{.Agda} 恰是环境集合中由 `bqEx wi ti y₁i N0i N1i`{.Agda} 截出的部分。
<!--ja-->
**補題** (`exInBridge`{.Agda}) `SatW (∃̇∈ t a)`{.Agda} はちょうど環境集合のうち `bqEx wi ti y₁i N0i N1i`{.Agda} で切り出される部分である。
<!--/-->

```agda
    exInBridge : ExtFact ((SatW (∃̇∈ t a)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ bqEx wi ti y₁i N0i N1i ⟩♯)
```

<!--en-->
**Proof** By `direct-extension`{.Agda}, with sheaf existentials in both directions.
<!--zh-->
**证明** 由 `direct-extension`{.Agda}，两个方向都用层化存在量化。
<!--ja-->
**証明** `direct-extension`{.Agda} により、どちらの向きも層化存在量化を用いる。
<!--/-->

```agda
    exInBridge = direct-extension (∃̇∈ t a) (λ z → (z ∷ Γ) ⊨ bqEx wi ti y₁i N0i N1i)
```

<!--en-->
Forward: from an inner element `x`{.Agda} of the value of `t`{.Agda} with `Meaning a (x ∷ ρ)`{.Agda}, `map♯`{.Agda} produces the witness. Its outer part is the bound, with `bound∈W`{.Agda} and `bound-read`{.Agda}.
<!--zh-->
向前：由 `t`{.Agda} 的值中的内部元素 `x`{.Agda} 及 `Meaning a (x ∷ ρ)`{.Agda}，`map♯`{.Agda} 产生见证。它的外层是界，配以 `bound∈W`{.Agda} 与 `bound-read`{.Agda}。
<!--ja-->
順方向。`t`{.Agda} の値にある内部の要素 `x`{.Agda} と `Meaning a (x ∷ ρ)`{.Agda} から、`map♯`{.Agda} が証人を作る。その外側は上限であり、`bound∈W`{.Agda} と `bound-read`{.Agda} を伴う。
<!--/-->

```agda
      (λ ρ z qz → map♯ (λ { (x , hx , h) → bound ρ
        , bound∈W ρ
        , bound-read ρ z qz
```

<!--en-->
Its inner part is the element `Semantic.intoL W x`{.Agda}, with its membership in the set at `wi`{.Agda} and in the bound, and the coded extension from `child`{.Agda} read backwards.
<!--zh-->
它的内层是元素 `Semantic.intoL W x`{.Agda}，连同它属于 `wi`{.Agda} 处集合以及属于界的证明，以及反方向读 `child`{.Agda} 得到的编码扩展。
<!--ja-->
その内側は要素 `Semantic.intoL W x`{.Agda} であり、位置 `wi`{.Agda} の集合と上限への所属、そして `child`{.Agda} を逆向きに読んで得る符号化された拡張を伴う。
<!--/-->

```agda
        , ∣ Semantic.intoL W x , subst (λ X → x .fst ∈ᵗ X) (sym qw) (x .snd) , hx
            , subst ⟨_⟩♯ (sym (child a ρ x (bound ρ ∷ z ∷ Γ) i1 (sh 2 y₁i) qz qa)) h ∣♯ }))
```

<!--en-->
Backward: the outer witness is a candidate value `v`{.Agda} satisfying the term clause, and the inner one an element `x`{.Agda} of `v`{.Agda} with a coded extension.
<!--zh-->
向后：外层见证是满足词项子句的候选值 `v`{.Agda}，内层见证是 `v`{.Agda} 的元素 `x`{.Agda} 及编码的扩展。
<!--ja-->
逆方向。外側の証人は項の節を満たす候補の値 `v`{.Agda} であり、内側の証人は `v`{.Agda} の要素 `x`{.Agda} と符号化された拡張である。
<!--/-->

```agda
      (λ ρ z qz → rec∥ (λ { (v , hv , ht , h) → map♯
        (λ { (x , hx , hxv , hc) → (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
```

<!--en-->
By `term-out`{.Agda}, `v`{.Agda} is the inner value of `t`{.Agda}, so `x`{.Agda} belongs to it, and `child`{.Agda} read forwards gives the meaning of `a`{.Agda}.
<!--zh-->
由 `term-out`{.Agda}，`v`{.Agda} 是 `t`{.Agda} 的内部值，所以 `x`{.Agda} 属于它，正方向读 `child`{.Agda} 就给出 `a`{.Agda} 的含义。
<!--ja-->
`term-out`{.Agda} により `v`{.Agda} は `t`{.Agda} の内部の値なので `x`{.Agda} はそれに属し、`child`{.Agda} を順向きに読めば `a`{.Agda} の意味が得られる。
<!--/-->

```agda
          , subst (λ V → x .fst ∈ᵗ V) (term-out t ρ z v qz (tmOut z v ht)) hxv
          , subst ⟨_⟩♯ (child a ρ (x .fst , subst (λ X → x .fst ∈ᵗ X) qw hx)
              (v ∷ z ∷ Γ) i1 (sh 2 y₁i) qz qa) hc }) h }))
```

</div>
</details>

<!--en-->
### Atomic formulas

An atomic formula has two terms and a relation between their values.

**Definition** (`atomEx`{.Agda}) The formula `atomEx wi ti ui N0i N1i rel`{.Agda} is the instance of the atomic body in a general environment: some elements `v`{.Agda} and `x`{.Agda} of the set at `wi`{.Agda} are the values of the terms coded at `ti`{.Agda} and `ui`{.Agda}, by `tmIs`{.Agda}, and satisfy the formula `rel`{.Agda}, which is evaluated at `x ∷ v ∷ z ∷ Γ`{.Agda}.
<!--zh-->
### 原子公式

原子公式含两个词项，以及它们的值之间的一个关系。

**定义** (`atomEx`{.Agda}) 公式 `atomEx wi ti ui N0i N1i rel`{.Agda} 是原子主体在一般环境中的实例：`wi`{.Agda} 处集合的某两个元素 `v`{.Agda} 与 `x`{.Agda}，按 `tmIs`{.Agda} 是编码在 `ti`{.Agda} 与 `ui`{.Agda} 处的两个词项的值，并满足公式 `rel`{.Agda}，后者在 `x ∷ v ∷ z ∷ Γ`{.Agda} 处求值。
<!--ja-->
### 原子論理式

原子論理式は二つの項と、それらの値の間の関係をもつ。

**定義** (`atomEx`{.Agda}) 論理式 `atomEx wi ti ui N0i N1i rel`{.Agda} は、原子の本体を一般の環境で具体化したものである。位置 `wi`{.Agda} の集合のある要素 `v`{.Agda} と `x`{.Agda} が、`tmIs`{.Agda} により `ti`{.Agda} と `ui`{.Agda} で符号化された二つの項の値であり、論理式 `rel`{.Agda} を満たす。`rel`{.Agda} は `x ∷ v ∷ z ∷ Γ`{.Agda} で評価される。
<!--/-->

```agda
  atomEx : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S (3 + k) → Formula S (1 + k)
  atomEx wi ti ui N0i N1i rel =
    ∃̇∈ (var (suc wi)) (∃̇∈ (var (suc (suc wi)))
      (tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i)
        ∧̇ (tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ∧̇ rel)))
```

<!--en-->
The module `AtomBridge`{.Agda} proves the atomic bridge once for membership and for equality. It fixes the two terms `t`{.Agda} and `u`{.Agda}, the positions and equations as before, the atomic constructor `opA`{.Agda}, and a relation `R`{.Agda} between underlying sets. A formula `rel`{.Agda} represents `R`{.Agda}: the hypothesis `agree`{.Agda} says that, at the three newly added positions, `rel`{.Agda} is satisfied exactly when `R`{.Agda} holds of the two values. Finally `cnd-out`{.Agda} and `cnd-in`{.Agda} connect the meaning of `opA t u`{.Agda} with `R`{.Agda} of the inner values of the two terms.
<!--zh-->
模块 `AtomBridge`{.Agda} 对成员关系和相等一次性证明原子桥。它固定两个词项 `t`{.Agda} 与 `u`{.Agda}、和前面一样的位置与等式、原子构造子 `opA`{.Agda}，以及[底层]{.gloss}集合之间的一个关系 `R`{.Agda}。公式 `rel`{.Agda} 表示 `R`{.Agda}：假设 `agree`{.Agda} 说，在新添的三个位置处，`rel`{.Agda} 被满足恰当 `R`{.Agda} 对这两个值成立。最后，`cnd-out`{.Agda} 与 `cnd-in`{.Agda} 把 `opA t u`{.Agda} 的含义与两个词项的内部值之间的 `R`{.Agda} 联系起来。
<!--ja-->
モジュール `AtomBridge`{.Agda} は、原子の橋を帰属関係と等号について一度に証明する。二つの項 `t`{.Agda} と `u`{.Agda}、先と同じ位置と等式、原子論理式の構成子 `opA`{.Agda}、基礎となる集合の間の関係 `R`{.Agda} を固定する。論理式 `rel`{.Agda} が `R`{.Agda} を表す。仮定 `agree`{.Agda} は、新しく加わった三つの位置で、`rel`{.Agda} が充足されることと、二つの値に `R`{.Agda} が成り立つことが同値であると述べる。最後に `cnd-out`{.Agda} と `cnd-in`{.Agda} が、`opA t u`{.Agda} の意味と、二つの項の内部の値についての `R`{.Agda} を結びつける。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtomBridge {n : ℕ} (t u : Term Ab n) {k : ℕ} (Γ : Vec S k)
    (wi ti ui N0i N1i : Fin k)
    (qw : (lookup wi Γ) .fst ≡ Wv) (qt : (lookup ti Γ) .fst ≡ ct t) (qu : (lookup ui Γ) .fst ≡ ct u)
    (q0 : (lookup N0i Γ) .fst ≡ # 0) (q1 : (lookup N1i Γ) .fst ≡ # 1)
    (opA : ∀ {j} → Term Ab j → Term Ab j → Formula Ab j)
    (R : V♯ → V♯ → Type (ℓ-suc ℓ))
    (rel : Formula S (3 + k))
    (agree : (z v x : S) → (⟨ (x ∷ v ∷ z ∷ Γ) ⊨ rel ⟩♯ → R (v .fst) (x .fst))
                           × (R (v .fst) (x .fst) → ⟨ (x ∷ v ∷ z ∷ Γ) ⊨ rel ⟩♯))
    (cnd-out : (ρ : Vec DB.SM n) → ⟨ Meaning (opA t u) ρ ⟩♯ → R ((value t ρ) .fst) ((value u ρ) .fst))
    (cnd-in : (ρ : Vec DB.SM n) → R ((value t ρ) .fst) ((value u ρ) .fst) → ⟨ Meaning (opA t u) ρ ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The environment `δ3 z v x`{.Agda} puts the proposed value `x`{.Agda} of `u`{.Agda}, the proposed value `v`{.Agda} of `t`{.Agda} and the environment `z`{.Agda} in front of `Γ`{.Agda}. It is the environment in which `rel`{.Agda} and the two term clauses are read.
<!--zh-->
环境 `δ3 z v x`{.Agda} 把 `u`{.Agda} 的被提议的值 `x`{.Agda}、`t`{.Agda} 的被提议的值 `v`{.Agda} 与环境 `z`{.Agda} 放在 `Γ`{.Agda} 之前。`rel`{.Agda} 与两个词项子句就在这个环境中读取。
<!--ja-->
環境 `δ3 z v x`{.Agda} は、`u`{.Agda} の提案された値 `x`{.Agda}、`t`{.Agda} の提案された値 `v`{.Agda}、環境 `z`{.Agda} を `Γ`{.Agda} の前に置く。`rel`{.Agda} と二つの項の節はこの環境で読まれる。
<!--/-->

```agda
    private
      δ3 : (z v x : S) → Vec S (3 + k)
      δ3 z v x = x ∷ v ∷ z ∷ Γ
```

<!--en-->
The helper `tOut`{.Agda} reads the term clause of `t`{.Agda} in this environment as `TmIsV`{.Agda}, and `qt`{.Agda} changes the code to `ct t`{.Agda}.
<!--zh-->
辅助函数 `tOut`{.Agda} 把这个环境中 `t`{.Agda} 的词项子句读成 `TmIsV`{.Agda}，`qt`{.Agda} 把码换成 `ct t`{.Agda}。
<!--ja-->
補助関数 `tOut`{.Agda} は、この環境での `t`{.Agda} の項の節を `TmIsV`{.Agda} として読み、`qt`{.Agda} が符号を `ct t`{.Agda} に変える。
<!--/-->

```agda
      tOut : (z v x : S) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) ⟩♯ → TmIsV (ct t) (z .fst) (v .fst)
      tOut z v x h = subst (λ w → TmIsV w (z .fst) (v .fst)) qt
        (tmIs-out (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1 h)
```

<!--en-->
The helper `uOut`{.Agda} does the same for the term `u`{.Agda}, with `qu`{.Agda} and the value `x`{.Agda}.
<!--zh-->
辅助函数 `uOut`{.Agda} 对词项 `u`{.Agda} 做同样的事，用的是 `qu`{.Agda} 与值 `x`{.Agda}。
<!--ja-->
補助関数 `uOut`{.Agda} は項 `u`{.Agda} について同じことを行い、`qu`{.Agda} と値 `x`{.Agda} を用いる。
<!--/-->

```agda
      uOut : (z v x : S) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ⟩♯ → TmIsV (ct u) (z .fst) (x .fst)
      uOut z v x h = subst (λ w → TmIsV w (z .fst) (x .fst)) qu
        (tmIs-out (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1 h)
```

<!--en-->
The helpers `tIn`{.Agda} and `uIn`{.Agda} are the converses. Each uses `qt`{.Agda} or `qu`{.Agda} backwards and `tmIs-in`{.Agda} to rebuild the term clause from `TmIsV`{.Agda}. First `tIn`{.Agda}:
<!--zh-->
辅助函数 `tIn`{.Agda} 与 `uIn`{.Agda} 是逆方向的。每个都反着用 `qt`{.Agda} 或 `qu`{.Agda}，并用 `tmIs-in`{.Agda} 由 `TmIsV`{.Agda} 重建词项子句。先看 `tIn`{.Agda}：
<!--ja-->
補助関数 `tIn`{.Agda} と `uIn`{.Agda} は逆向きのものである。それぞれ `qt`{.Agda} または `qu`{.Agda} を逆に使い、`tmIs-in`{.Agda} で `TmIsV`{.Agda} から項の節を作り直す。まず `tIn`{.Agda} である。
<!--/-->

```agda
      tIn : (z v x : S) → TmIsV (ct t) (z .fst) (v .fst) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) ⟩♯
      tIn z v x h = tmIs-in (suc (suc (suc ti))) i2 i1 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1
        (subst (λ w → TmIsV w (z .fst) (v .fst)) (sym qt) h)
```

<!--en-->
And `uIn`{.Agda} for the second term.
<!--zh-->
再看第二个词项的 `uIn`{.Agda}。
<!--ja-->
そして二つ目の項についての `uIn`{.Agda} である。
<!--/-->

```agda
      uIn : (z v x : S) → TmIsV (ct u) (z .fst) (x .fst) → ⟨ δ3 z v x ⊨ tmIs (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) ⟩♯
      uIn z v x h = tmIs-in (suc (suc (suc ui))) i2 i0 (sh 3 N0i) (sh 3 N1i) (δ3 z v x) q0 q1
        (subst (λ w → TmIsV w (z .fst) (x .fst)) (sym qu) h)
```

<!--en-->
**Lemma** (`atomBridge`{.Agda}) `SatW (opA t u)`{.Agda} is exactly the part of the environment set cut out by `atomEx wi ti ui N0i N1i rel`{.Agda}.
<!--zh-->
**引理** (`atomBridge`{.Agda}) `SatW (opA t u)`{.Agda} 恰是环境集合中由 `atomEx wi ti ui N0i N1i rel`{.Agda} 截出的部分。
<!--ja-->
**補題** (`atomBridge`{.Agda}) `SatW (opA t u)`{.Agda} はちょうど環境集合のうち `atomEx wi ti ui N0i N1i rel`{.Agda} で切り出される部分である。
<!--/-->

```agda
    atomBridge : ExtFact ((SatW (opA t u)) .fst) ((envSet W n) .fst) (λ z → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯)
```

<!--en-->
**Proof** By `direct-extension`{.Agda}, with an outward map `out`{.Agda} and an inward map `inn`{.Agda} defined in the where-block.
<!--zh-->
**证明** 由 `direct-extension`{.Agda}，向外的映射 `out`{.Agda} 与向内的映射 `inn`{.Agda} 在 where 块中定义。
<!--ja-->
**証明** `direct-extension`{.Agda} により、外向きの写像 `out`{.Agda} と内向きの写像 `inn`{.Agda} を where ブロックで定義する。
<!--/-->

```agda
    atomBridge = direct-extension (opA t u) (λ z → (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel) out inn
      where
```

<!--en-->
The outward map starts from the meaning of the atom.
<!--zh-->
向外的映射从原子公式的含义出发。
<!--ja-->
外向きの写像は原子論理式の意味から始まる。
<!--/-->

```agda
      out : (ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ → ⟨ Meaning (opA t u) ρ ⟩♯
          → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯
```

<!--en-->
The witnesses are the actual values of `t`{.Agda} and `u`{.Agda}, embedded in `S`{.Agda}, and each lies in the set at `wi`{.Agda} because it is a member of `W`{.Agda}. The term clauses come from `term-in`{.Agda} followed by `tIn`{.Agda} and `uIn`{.Agda}. The formula `rel`{.Agda} comes from the backward half of `agree`{.Agda} applied to `cnd-out`{.Agda}. Both witnesses are inserted by `∣_∣♯`{.Agda}.
<!--zh-->
见证是 `t`{.Agda} 与 `u`{.Agda} 的实际值，嵌入 `S`{.Agda}，各自属于 `wi`{.Agda} 处的集合，因为它们是 `W`{.Agda} 的元素。词项子句来自 `term-in`{.Agda} 再接 `tIn`{.Agda} 与 `uIn`{.Agda}。公式 `rel`{.Agda} 来自 `agree`{.Agda} 的后一半作用于 `cnd-out`{.Agda}。两个见证都由 `∣_∣♯`{.Agda} 放入。
<!--ja-->
証人は `t`{.Agda} と `u`{.Agda} の実際の値を `S`{.Agda} に埋め込んだものであり、どちらも `W`{.Agda} の要素なので位置 `wi`{.Agda} の集合に属する。項の節は `term-in`{.Agda} に `tIn`{.Agda} と `uIn`{.Agda} を続けて得られる。論理式 `rel`{.Agda} は、`cnd-out`{.Agda} に `agree`{.Agda} の後半を適用して得られる。二つの証人はどちらも `∣_∣♯`{.Agda} で挿入される。
<!--/-->

```agda
      out ρ z qz h = ∣ v , subst (λ X → v .fst ∈ᵗ X) (sym qw) ((value t ρ) .snd)
        , ∣ x , subst (λ X → x .fst ∈ᵗ X) (sym qw) ((value u ρ) .snd)
          , tIn z v x (term-in t ρ z v qz refl)
          , uIn z v x (term-in u ρ z x qz refl)
          , agree z v x .snd (cnd-out ρ h) ∣♯ ∣♯
```

<!--en-->
The local names `v`{.Agda} and `x`{.Agda} are the embeddings in `S`{.Agda} of the inner values of `t`{.Agda} and `u`{.Agda}.
<!--zh-->
局部名字 `v`{.Agda} 与 `x`{.Agda} 是 `t`{.Agda} 与 `u`{.Agda} 的内部值在 `S`{.Agda} 中的嵌入。
<!--ja-->
局所的な名前 `v`{.Agda} と `x`{.Agda} は、`t`{.Agda} と `u`{.Agda} の内部の値の `S`{.Agda} への埋め込みである。
<!--/-->

```agda
        where
        v x : S
        v = Semantic.intoL W (value t ρ)
        x = Semantic.intoL W (value u ρ)
```

<!--en-->
The inward map starts from the coded statement.
<!--zh-->
向内的映射从编码的陈述出发。
<!--ja-->
内向きの写像は符号化された主張から始まる。
<!--/-->

```agda
      inn : (ρ : Vec DB.SM n) (z : S) → z .fst ≡ Semantic.graph W ρ
          → ⟨ (z ∷ Γ) ⊨ atomEx wi ti ui N0i N1i rel ⟩♯ → ⟨ Meaning (opA t u) ρ ⟩♯
```

<!--en-->
The goal is a truth value, so `recΩ`{.Agda} opens the two sheaf existentials in turn, giving the candidates `v`{.Agda} and `x`{.Agda}, the two term clauses and the formula `rel`{.Agda}. By `tOut`{.Agda}, `uOut`{.Agda} and `term-out`{.Agda}, the candidates are the inner values of `t`{.Agda} and `u`{.Agda}. The first half of `agree`{.Agda} turns `rel`{.Agda} into `R`{.Agda} of the candidates, `subst2`{.Agda} rewrites it to `R`{.Agda} of the inner values, and `cnd-in`{.Agda} gives the meaning of the atom.
<!--zh-->
目标是真值，所以 `recΩ`{.Agda} 依次打开两个层化存在量化，得到候选值 `v`{.Agda} 与 `x`{.Agda}、两个词项子句和公式 `rel`{.Agda}。由 `tOut`{.Agda}、`uOut`{.Agda} 与 `term-out`{.Agda}，候选值就是 `t`{.Agda} 与 `u`{.Agda} 的内部值。`agree`{.Agda} 的前一半把 `rel`{.Agda} 变成候选值上的 `R`{.Agda}，`subst2`{.Agda} 把它改写成内部值上的 `R`{.Agda}，`cnd-in`{.Agda} 给出原子公式的含义。
<!--ja-->
目標は真理値なので、`recΩ`{.Agda} が二つの層化存在量化を順に開き、候補の値 `v`{.Agda} と `x`{.Agda}、二つの項の節、論理式 `rel`{.Agda} を与える。`tOut`{.Agda}、`uOut`{.Agda}、`term-out`{.Agda} により、候補は `t`{.Agda} と `u`{.Agda} の内部の値である。`agree`{.Agda} の前半が `rel`{.Agda} を候補についての `R`{.Agda} に変え、`subst2`{.Agda} がそれを内部の値についての `R`{.Agda} に書き換え、`cnd-in`{.Agda} が原子論理式の意味を与える。
<!--/-->

```agda
      inn ρ z qz = recΩ (Meaning (opA t u) ρ) (λ { (v , hv , h) →
        recΩ (Meaning (opA t u) ρ) (λ { (x , hx , ht , hu , hr) →
          cnd-in ρ (subst2 R (term-out t ρ z v qz (tOut z v x ht))
            (term-out u ρ z x qz (uOut z v x hu)) (agree z v x .fst hr)) }) h })
```

</div>
</details>

</div>
</details>


<!--en-->
## Recap

Each piece of the table formula now has a pair of readers between its satisfaction and a statement about sets. The extensional description is read by `extB-out`{.Agda} and `extB-in`{.Agda}, the lookups of subformula values by `subAt-out`{.Agda}, `subAt-in`{.Agda}, `subSucAt-out`{.Agda} and `subSucAt-in`{.Agda}, the values of terms by `tmIs-out`{.Agda} and `tmIs-in`{.Agda}, the frame of a clause by `clause-out`{.Agda} and `clause-in`{.Agda}, and the two domain conditions by `total-out`{.Agda}, `total-in`{.Agda}, `onC-out`{.Agda} and `onC-in`{.Agda}. The relations of the four kinds of constructors are read by the lemmas of `RelRead`{.Agda}. In the module `Bridge`{.Agda}, the sets `SatW`{.Agda} of the compound formulas meet the extensional condition of each constructor: falsity and the propositional connectives directly, the quantifiers through the decoding of environments in `direct-extension`{.Agda}, and the atoms and bounded quantifiers through the values of terms. Two values that satisfy the same extensional fact have the same underlying set by `ext-unique`{.Agda}, which is what identifies a value found in a table with the corresponding `SatW`{.Agda}.
<!--zh-->
## 小结

表公式的每个部分现在都有一对读取引理，联系它的被满足与一个关于集合的陈述。外延描述由 `extB-out`{.Agda} 与 `extB-in`{.Agda} 读取，对子公式的值的查找由 `subAt-out`{.Agda}、`subAt-in`{.Agda}、`subSucAt-out`{.Agda} 与 `subSucAt-in`{.Agda} 读取，词项的值由 `tmIs-out`{.Agda} 与 `tmIs-in`{.Agda} 读取，子句的框架由 `clause-out`{.Agda} 与 `clause-in`{.Agda} 读取，两个定义域条件由 `total-out`{.Agda}、`total-in`{.Agda}、`onC-out`{.Agda} 与 `onC-in`{.Agda} 读取。四类构造子的关系由 `RelRead`{.Agda} 的引理读取。在模块 `Bridge`{.Agda} 中，复合公式的集合 `SatW`{.Agda} 满足每种构造子的外延条件：假与命题联结词是直接的，量词通过 `direct-extension`{.Agda} 中对环境的解码，原子公式与有界量词则通过词项的值。满足同一个外延事实的两个值，由 `ext-unique`{.Agda} 具有相同的[底层]{.gloss}集合，表中找到的值正是这样与相应的 `SatW`{.Agda} 等同起来。
<!--ja-->
## まとめ

表の論理式の各部分には、その充足と集合についての主張を結ぶ一対の読み取り補題が揃った。外延的記述は `extB-out`{.Agda} と `extB-in`{.Agda} で、部分論理式の値の参照は `subAt-out`{.Agda}、`subAt-in`{.Agda}、`subSucAt-out`{.Agda}、`subSucAt-in`{.Agda} で、項の値は `tmIs-out`{.Agda} と `tmIs-in`{.Agda} で、節の枠は `clause-out`{.Agda} と `clause-in`{.Agda} で、二つの定義域の条件は `total-out`{.Agda}、`total-in`{.Agda}、`onC-out`{.Agda}、`onC-in`{.Agda} で読まれる。四種類の構成子の関係は `RelRead`{.Agda} の補題で読まれる。モジュール `Bridge`{.Agda} では、複合論理式の集合 `SatW`{.Agda} が各構成子の外延的条件を満たす。偽と命題結合子は直接に、量化子は `direct-extension`{.Agda} での環境の復号を通して、原子論理式と有界量化子は項の値を通して満たす。同じ外延的事実を満たす二つの値は、`ext-unique`{.Agda} により同じ基礎となる集合をもち、表で見つかる値は、このようにして対応する `SatW`{.Agda} と同一視される。
<!--/-->
