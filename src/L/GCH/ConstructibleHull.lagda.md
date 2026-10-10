```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Locating the hull and its collapse inside L
<!--zh-->
# 在 L 中定位 Skolem 壳及其塌缩
<!--ja-->
# 包とその崩壊を L の内部に置く
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
Condensation turns the Mostowski collapse of an elementary Skolem hull into a stage of the constructible hierarchy, but only on the hypothesis that every element of the collapse is already known to be constructible. The counting of hulls that follows needs a second fact: the hull itself must be an element of the constructible universe, so that the process producing it can be counted from inside. Neither fact is immediate: the hull is defined in the ambient hierarchy from codes of witnesses of unbounded nesting depth, the collapse is defined by a recursion of the metatheory along membership, and neither definition is stated inside `L`. This chapter proves both facts. It describes the collapse of a constructible set by a formula and shows that every collapse value is constructible (`PiIn`{.Agda}). It presents the hull as the union of the iterates of a definable closure step through the natural numbers, which makes the hull a constructible set (`hullL`{.Agda}). Feeding these two results into condensation, it makes condensation applicable to hulls of constructible sets (`condenses′`{.Agda}).

The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing. No declaration of the chapter mentions either one; both are passed on to the imported chapters. Separation for every formula, internal recursion and the satisfaction table take both, whereas the chapters on presentations, constructibility and ordinals take `Ω♯r`{.Agda} alone.
<!--zh-->
凝聚把初等 Skolem 壳的 Mostowski 塌缩变成可构造层级的一个[层]{.term-ref #stage}，但前提是塌缩的每个元素已知是可构造的。随后对壳的计数还需要第二个事实：壳本身必须是可构造宇宙的元素，这样产生它的过程才能从内部计数。这两个事实都不是显然的：壳在外围层级中由嵌套深度没有上界的见证码定义，塌缩由元理论中沿成员关系的递归定义，这两个定义都没有在 `L` 内部陈述。本章证明这两个事实。我们用公式描述可构造集合的塌缩，并证明塌缩的每个值都是可构造的 (`PiIn`{.Agda})。我们把壳表示为一个可定义的闭包步骤经自然数的各次迭代的并，这使壳成为可构造集合 (`hullL`{.Agda})。把这两个结果交给凝聚，凝聚便适用于可构造集合的壳 (`condenses′`{.Agda})。

本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。本章自身的声明都没有提到这两者，它们只是传给所导入的各章。对任意公式的分离、内部递归与满足关系表需要两者，而关于呈现、可构造性与序数的各章只需要 `Ω♯r`{.Agda}。
<!--ja-->
凝縮は、初等的な Skolem 包の Mostowski 崩壊を構成可能階層の段階に変えるが、それは崩壊のすべての要素がすでに構成可能とわかっているという仮定の下でのことである。続く包の数え上げには第二の事実が要る。包そのものが構成可能宇宙の要素でなければならず、そうでなければそれを生む過程を内部から数えられない。どちらの事実も自明ではない。包は周囲の階層の中で、入れ子の深さに上限のない証人の符号から定義され、崩壊はメタ理論で所属に沿った再帰によって定義され、どちらの定義も `L` の内部では述べられていない。本章は二つの事実を証明する。構成可能集合の崩壊を論理式で記述し、崩壊のすべての値が構成可能であることを示す (`PiIn`{.Agda})。包を、定義可能な閉包の一ステップを自然数にわたって反復した結果の和集合として表し、包が構成可能集合であることを示す (`hullL`{.Agda})。この二つの結果を凝縮に渡すと、凝縮は構成可能集合の包に適用できる (`condenses′`{.Agda})。

本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。本章自身の宣言はどちらにも言及せず、二つとも導入した各章に渡されるだけである。任意の論理式に対する分出、内部の再帰、充足関係の表は両方を必要とし、提示、構成可能性、順序数の各章は `Ω♯r`{.Agda} だけを必要とする。
<!--/-->

```agda
module L.GCH.ConstructibleHull {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSheaf; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯
        ; bind♯; module Connectives; absurd♯; isSheafΣnull )
open import Base.InternalLEM using ( byCasesˢ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈; ⊥̇ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ}
  using ( V♯; _∈_; sep; trunc; 𝒮ᵥ; isSheafV♯; ∈-induction; extensionalV; nullPath )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ∈∈ₛ )
open import V.Coding {ℓ} Ω♯r using ( pr; module VCode )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ⁅_⁆s; ⁅_,_⁆; sucV; #_; ω; pair← )
open import V.Collapse {ℓ} Ω♯r using ( module Collapse )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-out; Lset→isL; Lset-trans; 𝒟ₒ; 𝒟ₒ∋⊆; L≡ )
open import L.Ordinal {ℓ} Ω♯r using ( mem-ord; #∈ω )
open import L.Ordinal.Stages {ℓ} Ω♯r using ( isL-ord )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS; ∅ʟ; extensionalL )
open import L.Axioms.Full {ℓ} nr Ω♯r using ( hasSeparationL )
open import L.Axioms.Infinity {ℓ} Ω♯r using ( ωʟ; ω-specL )
open import L.Axioms.Numerals {ℓ} Ω♯r using ( numeralL-fst )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} nr Ω♯r using () renaming ( module Graph to RecursionGraph )
open import L.Definability {ℓ} Ω♯r using ( module DefOf )
open import L.Coding.Model {ℓ} Ω♯r using ( prAtL; prAtL-adequate; envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ω♯r using ( numL; sucAtL; sucAtL-adequate; consAtL; consAtL-adequate; i0; i1; i2; i3; i4; i5; i6 )
open import L.Coding.Environment {ℓ} Ω♯r using ( env; cons )
open import L.Coding.EnvironmentSet {ℓ} nr Ω♯r using ( envS; Ix; envOver; module Recover )
open import L.Coding.SatisfactionBridge {ℓ} nr Ω♯r using ( graph; envFor; envFor-graph )
open import L.Coding.CodeSet {ℓ} nr Ω♯r using ( AllCodes; keyS; key∈AllCodes )
open import L.Coding.CodeConstructibility {ℓ} Ω♯r using ( cupʟ; cupʟ-inl; cupʟ-inr )
open import L.Coding.UniformSatisfaction {ℓ} nr Ω♯r using ( val-sat )
open import L.Choice.CanonicalNames {ℓ} Ω♯r using ( limitCode; numeral∈limit; pr∈limit )
open import L.Choice.NameComparison {ℓ} nr Ω♯r using ( freeCode-in; freeCode-out )
open import L.Choice.InternalWellOrder {ℓ} nr Ω♯r using ( relL; relL-fill; relL-rep )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( orderAt; relOf )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; IsLeast; isPropLeastOf )
  renaming ( Tri to Tri∙; lt to tri-lt; eq to tri-eq; gt to tri-gt )
open import L.GCH.CardinalSquareLaw {ℓ} nr Ω♯r using ( module Relation )
open import L.GCH.OrderType {ℓ} nr Ω♯r
  using ( Holds; Complete; Src; ValueIs; Correct; completeAt; complete-in; complete-out; valueAt
        ; value-in; value-out; correctAt; correct-in; correct-out )
open import L.GCH.OmegaRecursion {ℓ} nr Ω♯r using ( module Iterate )
open import L.GCH.SkolemHull {ℓ} Ω♯r using ( module HullStage; module Frame )
open import L.InjectionComposition {ℓ} nr Ω♯r using ( appC; appC-adequate )
open import L.GCH.AdequateStages {ℓ} nr Ω♯r using ( Superadequate )
open import L.Coding.SatisfactionGraphSet {ℓ} nr Ω♯r using ( module SatGraph )
open import L.GCH.CondensationTransfer {ℓ} nr Ω♯r using ( module Condense )
```

<!--en-->
## The hierarchy and its constructible part

Every set below is an element of the cumulative hierarchy `V♯`{.Agda}, and membership in the hierarchy is a null proposition. Opening the structure `𝒮ᵥ`{.Agda} brings its carrier `S`{.Agda} into scope. The underlying type `x ∈ᵗ y`{.Agda} of the truth value of membership is the form in which membership appears in hypotheses and conclusions, and the module `Connectives`{.Agda} supplies the logical operations on null propositions, among them the conjunction `_∧̃_`{.Agda}.
<!--zh-->
## 层级及其可构造部分

下面的每个集合都是累积层级 `V♯`{.Agda} 的元素，而层级中的成员关系是零化命题。打开结构 `𝒮ᵥ`{.Agda} 就得到它的载体 `S`{.Agda}。成员关系真值的底层类型 `x ∈ᵗ y`{.Agda} 是成员关系在假设与结论中出现的形式，模块 `Connectives`{.Agda} 提供零化命题上的逻辑运算，其中有合取 `_∧̃_`{.Agda}。
<!--ja-->
## 階層とその構成可能な部分

以下のすべての集合は累積階層 `V♯`{.Agda} の要素であり、階層での所属は零化命題である。構造 `𝒮ᵥ`{.Agda} を開くと、その台 `S`{.Agda} が使えるようになる。所属の真理値の基礎型 `x ∈ᵗ y`{.Agda} は、所属が仮定と結論に現れる形であり、モジュール `Connectives`{.Agda} は零化命題の論理演算を与え、その中に連言 `_∧̃_`{.Agda} がある。
<!--/-->

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
Three items of the Cubical library are needed. Path induction `J`{.Agda} transports a statement along an equation between two parameters. The maximum `max`{.Agda} of natural numbers, with its two inequalities `left-≤-max`{.Agda} and `right-≤-max`{.Agda} for the order `_≤_`{.Agda}, measures the nesting depth of a code in the iteration of the hull.
<!--zh-->
需要 Cubical 库中的三样东西。路径归纳 `J`{.Agda} 把一个陈述沿两个参数之间的等式传输。自然数的最大值 `max`{.Agda} 及其对序 `_≤_`{.Agda} 的两个不等式 `left-≤-max`{.Agda} 与 `right-≤-max`{.Agda}，则用来在壳的迭代中度量码的嵌套深度。
<!--ja-->
Cubical ライブラリから三つのものを使う。パスの帰納法 `J`{.Agda} は、主張を二つのパラメータの間の等式に沿って輸送する。自然数の最大値 `max`{.Agda} と、順序 `_≤_`{.Agda} についてのその二つの不等式 `left-≤-max`{.Agda}、`right-≤-max`{.Agda} は、包の反復における符号の入れ子の深さを測るのに使う。
<!--/-->

```agda
open import Cubical.Foundations.Prelude using ( J )
open import Cubical.Data.Nat.Properties using ( max )
open import Cubical.Data.Nat.Order using ( _≤_; left-≤-max; right-≤-max )
```

<!--en-->
Four aliases name the structures in which formulas are read. The structure `𝒮ʟ`{.Agda} of constructible sets has as carrier `CS.S`{.Agda} the sets of `V♯`{.Agda} paired with a proof of constructibility, and its membership is `_∈ˢ_`{.Agda}. The module `AbsL`{.Agda} gives the satisfaction `γ ⊨ φ`{.Agda} of a formula `φ`{.Agda} in the constructible sets: the environment `γ`{.Agda} lists elements of `CS.S`{.Agda}, so the quantifiers of `φ`{.Agda} range over constructible sets, and the truth value is a null proposition. The module `Ren`{.Agda} gives the renaming theorem `⊨-rename`{.Agda}: if an environment `δ`{.Agda} agrees with an environment `γ`{.Agda} along a renaming `ρ`{.Agda} of variable positions, in the sense of `Agrees`{.Agda}, then the renamed formula holds in `γ`{.Agda} exactly when the original formula holds in `δ`{.Agda}. Finally `SemV`{.Agda} is the satisfaction of the hierarchy `V♯`{.Agda} itself, whose module `At`{.Agda} reads formulas whose constant names come from an arbitrary type.
<!--zh-->
四个别名给出读取公式所用的结构。可构造集合的结构 `𝒮ʟ`{.Agda} 以 `V♯`{.Agda} 的集合配上可构造性的证明为载体 `CS.S`{.Agda}，其成员关系是 `_∈ˢ_`{.Agda}。模块 `AbsL`{.Agda} 给出公式 `φ`{.Agda} 在可构造集合中的满足关系 `γ ⊨ φ`{.Agda}：环境 `γ`{.Agda} 列出 `CS.S`{.Agda} 的元素，所以 `φ`{.Agda} 的量词取遍可构造集合，真值是零化命题。模块 `Ren`{.Agda} 给出改名定理 `⊨-rename`{.Agda}：若环境 `δ`{.Agda} 沿变元位置的改名 `ρ`{.Agda} 与环境 `γ`{.Agda} 相符，即满足 `Agrees`{.Agda}，则改名后的公式在 `γ`{.Agda} 中成立，当且仅当原公式在 `δ`{.Agda} 中成立。最后，`SemV`{.Agda} 是层级 `V♯`{.Agda} 自身的满足关系，其模块 `At`{.Agda} 读取常元名取自任意类型的公式。
<!--ja-->
四つの別名が、論理式を読む構造に名前を付ける。構成可能集合の構造 `𝒮ʟ`{.Agda} の台 `CS.S`{.Agda} は、`V♯`{.Agda} の集合に構成可能性の証明を添えたものであり、その所属は `_∈ˢ_`{.Agda} である。モジュール `AbsL`{.Agda} は、論理式 `φ`{.Agda} の構成可能集合での充足関係 `γ ⊨ φ`{.Agda} を与える。環境 `γ`{.Agda} は `CS.S`{.Agda} の要素を並べるので、`φ`{.Agda} の量化子は構成可能集合を走り、真理値は零化命題である。モジュール `Ren`{.Agda} は改名定理 `⊨-rename`{.Agda} を与える。環境 `δ`{.Agda} が変数位置の改名 `ρ`{.Agda} に沿って環境 `γ`{.Agda} と一致する、すなわち `Agrees`{.Agda} をみたすなら、改名された論理式が `γ`{.Agda} で成り立つことと、元の論理式が `δ`{.Agda} で成り立つことは同値である。最後に `SemV`{.Agda} は階層 `V♯`{.Agda} 自身の充足関係であり、そのモジュール `At`{.Agda} は、定数名が任意の型から来る論理式を読む。
<!--/-->

```agda
module CS = ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
```

<!--en-->
**Lemma** (`nullΣ`{.Agda}) A dependent pair of null propositions is null: if `A`{.Agda} is null and `B a`{.Agda} is null for every proof `a`{.Agda} of `A`{.Agda}, then so is the proposition of pairs of a proof of `A`{.Agda} and a proof of `B`{.Agda}. The statement is needed for the goodness of a set at a stage below, which pairs constructibility with a further condition, and an induction along stages can be applied only to null propositions. The declarations of this block are private.
<!--zh-->
**引理** (`nullΣ`{.Agda}) 零化命题的依值对是零化的：若 `A`{.Agda} 是零化命题，且对 `A`{.Agda} 的每个证明 `a`{.Agda}，`B a`{.Agda} 都是零化命题，则由 `A`{.Agda} 的证明与 `B`{.Agda} 的证明配成的对所构成的命题也是零化命题。下文某个集合在某一[层]{.term-ref #stage}处的良好性把可构造性与另一个条件配成对，需要这条引理，而沿[层]{.term-ref #stage}的归纳只能用于零化命题。这一块中的声明都是私有的。
<!--ja-->
**補題** (`nullΣ`{.Agda}) 零化命題の依存対は零化命題である。`A`{.Agda} が零化命題で、`A`{.Agda} のどの証明 `a`{.Agda} についても `B a`{.Agda} が零化命題なら、`A`{.Agda} の証明と `B`{.Agda} の証明の対からなる命題も零化命題である。以下で、集合が段階で良好であるという条件は構成可能性ともう一つの条件の対であり、この補題を必要とする。段階に沿った帰納法は零化命題にしか適用できないからである。この塊の宣言は非公開である。
<!--/-->

```agda
private

  nullΣ : {A : hProp (ℓ-suc ℓ)} {B : ⟨ A ⟩ → hProp (ℓ-suc ℓ)}
        → isNull ℓ A → ((a : ⟨ A ⟩) → isNull ℓ (B a))
        → isNull ℓ ((Σ[ a ∶ ⟨ A ⟩ ] ⟨ B a ⟩) , isPropΣ (A .snd) (λ a → B a .snd))
```

<!--en-->
**Proof** Let an irrefutable proposition `P`{.Agda} be given, with a function `f`{.Agda} that assigns a pair to each proof of `P`{.Agda}. Nullness of `A`{.Agda}, applied to the first components, gives an element `a`{.Agda}. Each second component lies over `f p .fst`{.Agda}, which equals `a`{.Agda} because `A`{.Agda} is a proposition, so after transporting along that equation nullness of `B a`{.Agda} supplies the second component of the result.
<!--zh-->
**证明** 给定不可反驳命题 `P`{.Agda}，以及给 `P`{.Agda} 的每个证明指派一个对的函数 `f`{.Agda}。把 `A`{.Agda} 的零化性用于各个第一分量，得到元素 `a`{.Agda}。每个第二分量位于 `f p .fst`{.Agda} 之上，而因为 `A`{.Agda} 是命题，它等于 `a`{.Agda}；沿这条等式传输之后，`B a`{.Agda} 的零化性给出结果的第二分量。
<!--ja-->
**証明** 反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各証明に対を割り当てる関数 `f`{.Agda} が与えられたとする。`A`{.Agda} の零化性を第一成分に適用すると、要素 `a`{.Agda} が得られる。各第二成分は `f p .fst`{.Agda} の上にあり、`A`{.Agda} が命題なのでそれは `a`{.Agda} に等しい。その等式に沿って輸送すれば、`B a`{.Agda} の零化性が結果の第二成分を与える。
<!--/-->

```agda
  nullΣ {A} {B} nA nB P d f = a , nB a P d (λ p → subst (λ x → ⟨ B x ⟩) (A .snd (f p .fst) a) (f p .snd))
    where
    a : ⟨ A ⟩
    a = nA P d (λ p → f p .fst)
```

<!--en-->
The formula `witFo`{.Agda}, defined later in the chapter, has two free variables: a candidate witness first and a set second. Two renamings of variable positions let it be used in environments of other shapes. **Construction** (`ρs`{.Agda}) The renaming `ρs`{.Agda} swaps the two positions. It serves where a variable bound by an existential quantifier takes position zero and the candidate moves to position one.
<!--zh-->
公式 `witFo`{.Agda} 在本章后文中定义，它有两个自由变元：先是候选见证，后是一个集合。两个变元位置的改名使它可以用在其他形状的环境中。**构造** (`ρs`{.Agda}) 改名 `ρs`{.Agda} 交换两个位置。当存在量词所约束的变元占据位置零、候选见证移到位置一时，用到它。
<!--ja-->
論理式 `witFo`{.Agda} は本章の後で定義され、二つの自由変数をもつ。最初が候補の証人で、次が集合である。変数位置の二つの改名により、これを別の形の環境で使えるようになる。**構成** (`ρs`{.Agda}) 改名 `ρs`{.Agda} は二つの位置を入れ替える。存在量化子に束縛された変数が位置 0 を占め、候補が位置 1 に移るときに使う。
<!--/-->

```agda
  ρs : Fin 2 → Fin 2
  ρs zero = suc zero
  ρs (suc zero) = zero
```

<!--en-->
**Construction** (`ρf`{.Agda}) The renaming `ρf`{.Agda} keeps position zero and sends position one to position two. It serves in an environment with one extra position between the candidate and the set.
<!--zh-->
**构造** (`ρf`{.Agda}) 改名 `ρf`{.Agda} 保持位置零，并把位置一送到位置二。当环境在候选见证与集合之间多出一个位置时，用到它。
<!--ja-->
**構成** (`ρf`{.Agda}) 改名 `ρf`{.Agda} は位置 0 を保ち、位置 1 を位置 2 に送る。候補と集合の間に位置が一つ余分にある環境で使う。
<!--/-->

```agda
  ρf : Fin 2 → Fin 3
  ρf zero = zero
  ρf (suc zero) = suc (suc zero)
```

<!--en-->
**Lemma** (`ags`{.Agda}) The environments `Z'' ∷ w ∷ []`{.Agda} and `w ∷ Z'' ∷ []`{.Agda} agree along `ρs`{.Agda}: the first environment at the image of a position holds the element that the second holds at that position. Both positions are checked by `refl`{.Agda}.
<!--zh-->
**引理** (`ags`{.Agda}) 环境 `Z'' ∷ w ∷ []`{.Agda} 与 `w ∷ Z'' ∷ []`{.Agda} 沿 `ρs`{.Agda} 相符：第一个环境在某个位置的像处所放的元素，就是第二个环境在该位置处所放的元素。两个位置都由 `refl`{.Agda} 检验。
<!--ja-->
**補題** (`ags`{.Agda}) 環境 `Z'' ∷ w ∷ []`{.Agda} と `w ∷ Z'' ∷ []`{.Agda} は `ρs`{.Agda} に沿って一致する。第一の環境が位置の像で保持する要素は、第二の環境がその位置で保持する要素に等しい。二つの位置はどちらも `refl`{.Agda} で確かめられる。
<!--/-->

```agda
  ags : (Z'' w : CS.S) → Ren.Agrees ρs (Z'' ∷ w ∷ []) (w ∷ Z'' ∷ [])
  ags Z'' w zero = refl
  ags Z'' w (suc zero) = refl
```

<!--en-->
**Lemma** (`agf`{.Agda}) In the same way, the environments `w ∷ Z' ∷ Z ∷ []`{.Agda} and `w ∷ Z ∷ []`{.Agda} agree along `ρf`{.Agda}, and again both positions hold by `refl`{.Agda}.
<!--zh-->
**引理** (`agf`{.Agda}) 同样，环境 `w ∷ Z' ∷ Z ∷ []`{.Agda} 与 `w ∷ Z ∷ []`{.Agda} 沿 `ρf`{.Agda} 相符，两个位置同样由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`agf`{.Agda}) 同様に、環境 `w ∷ Z' ∷ Z ∷ []`{.Agda} と `w ∷ Z ∷ []`{.Agda} は `ρf`{.Agda} に沿って一致し、二つの位置はやはり `refl`{.Agda} で成り立つ。
<!--/-->

```agda
  agf : (w Z' Z : CS.S) → Ren.Agrees ρf (w ∷ Z' ∷ Z ∷ []) (w ∷ Z ∷ [])
  agf w Z' Z zero = refl
  agf w Z' Z (suc zero) = refl
```

<!--en-->
## The collapse of a constructible set

Let `Mʟ`{.Agda} be a constructible set; in the application it is the hull. Its Mostowski collapse is the function `π`{.Agda} defined by recursion along membership: `π x`{.Agda} is the set of the values `π y`{.Agda} at those members `y`{.Agda} of `x`{.Agda} that lie in `M`{.Agda}, the underlying set of `Mʟ`{.Agda}. The recursion is carried out in the metatheory, and `M`{.Agda} need not be transitive, so nothing yet says that `π x`{.Agda} is a constructible set. We prove that it is, and hence that the collapse image `πX`{.Agda} is contained in `L`.

The collapse cannot be treated as an operation of `L`, so the proof describes it by a formula. The membership relation of `M`{.Agda} is coded as a set of ordered pairs. A table is a set of pairs that is correct for this relation, in the sense of the chapter on order types: each entry records exactly the values recorded at the predecessors. The formula `piFo`{.Agda} says that some correct table is complete at `x`{.Agda} and has the value `v`{.Agda} there. Two inductions follow. Induction along membership shows that `piFo`{.Agda} determines the collapse, so every `v`{.Agda} satisfying `piFo`{.Agda} at `x`{.Agda} is `π x`{.Agda}. Induction on the stage at which a set appears then shows, for every member `q`{.Agda} of `M`{.Agda}, that `π q`{.Agda} is constructible and satisfies `piFo`{.Agda} at `q`{.Agda}: at each stage, the collapse values of the members of `M`{.Agda} below it are gathered into one table by separation and replacement.
<!--zh-->
## 可构造集合的塌缩

设 `Mʟ`{.Agda} 是可构造集合，在应用中它就是壳。它的 Mostowski 塌缩是沿成员关系递归定义的函数 `π`{.Agda}：`π x`{.Agda} 是 `x`{.Agda} 的那些属于 `M`{.Agda} 的元素 `y`{.Agda} 处的值 `π y`{.Agda} 所成的集合，其中 `M`{.Agda} 是 `Mʟ`{.Agda} 的底层集合。这个递归是在元理论中进行的，而且 `M`{.Agda} 不必是传递的，所以目前没有任何东西说明 `π x`{.Agda} 是可构造集合。我们要证明它是，从而塌缩像 `πX`{.Agda} 含于 `L` 之中。

塌缩不能当作 `L` 的运算处理，所以证明用公式来描述它。`M`{.Agda} 的成员关系被编码成有序对的集合。表是对这个关系正确的有序对集合，正确的含义取自序型那一章：每个条目恰好记录各前驱处所记录的值。公式 `piFo`{.Agda} 说：存在一张在 `x`{.Agda} 处完整的正确表，它在 `x`{.Agda} 处的取值是 `v`{.Agda}。接着有两个归纳。沿成员关系的归纳表明 `piFo`{.Agda} 决定塌缩，即凡在 `x`{.Agda} 处满足 `piFo`{.Agda} 的 `v`{.Agda} 就是 `π x`{.Agda}。随后沿集合出现的[层]{.term-ref #stage}作归纳，对 `M`{.Agda} 的每个元素 `q`{.Agda} 证明 `π q`{.Agda} 是可构造的，并且在 `q`{.Agda} 处满足 `piFo`{.Agda}：在每一[层]{.term-ref #stage}，其下属于 `M`{.Agda} 的元素的塌缩值经分离与替换被收集到一张表中。
<!--ja-->
## 構成可能集合の崩壊

`Mʟ`{.Agda} を構成可能集合とする。応用では、これが包である。その Mostowski 崩壊は、所属に沿った再帰で定義される関数 `π`{.Agda} であり、`π x`{.Agda} は、`x`{.Agda} の要素 `y`{.Agda} のうち `M`{.Agda} に属するものでの値 `π y`{.Agda} の集合である。ここで `M`{.Agda} は `Mʟ`{.Agda} の基礎となる集合である。再帰はメタ理論で行われ、しかも `M`{.Agda} は推移的でなくてよいので、`π x`{.Agda} が構成可能集合であることは、まだ何からも従わない。これを証明し、したがって崩壊像 `πX`{.Agda} が `L` に含まれることを示す。

崩壊は `L` の演算としては扱えないので、証明はそれを論理式で記述する。`M`{.Agda} の所属関係を順序対の集合として符号化する。表とは、この関係に対して正しい順序対の集合であり、正しさの意味は順序型の章のとおり、各項目が前者で記録された値をちょうど記録することである。論理式 `piFo`{.Agda} は、`x`{.Agda} で完全な正しい表があって、その `x`{.Agda} での値が `v`{.Agda} であることを述べる。続いて二つの帰納法を行う。所属に沿った帰納法により、`piFo`{.Agda} が崩壊を決定すること、すなわち `x`{.Agda} で `piFo`{.Agda} をみたす `v`{.Agda} は `π x`{.Agda} であることを示す。次に、集合が現れる段階に沿った帰納法で、`M`{.Agda} の各要素 `q`{.Agda} について、`π q`{.Agda} が構成可能で、`q`{.Agda} で `piFo`{.Agda} をみたすことを示す。各段階で、その下にある `M`{.Agda} の要素の崩壊値が、分出と置換によって一つの表に集められる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PiIn (Mʟ : CS.S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The module `PiIn`{.Agda} fixes the constructible set `Mʟ`{.Agda}, an element of `CS.S`{.Agda}. Its underlying set of the hierarchy is `M`{.Agda}.
<!--zh-->
模块 `PiIn`{.Agda} 固定可构造集合 `Mʟ`{.Agda}，即 `CS.S`{.Agda} 的一个元素。它在层级中的底层集合记作 `M`{.Agda}。
<!--ja-->
モジュール `PiIn`{.Agda} は構成可能集合 `Mʟ`{.Agda}、すなわち `CS.S`{.Agda} の要素を固定する。その階層での基礎となる集合を `M`{.Agda} と書く。
<!--/-->

```agda
  M : S
  M = Mʟ .fst
```

<!--en-->
The collapse of `M`{.Agda} comes from the chapter that defines it. We use its index type `Fiber`{.Agda}, the function `π`{.Agda} with its recursion equation `π-compute`{.Agda}, the image `πX`{.Agda}, the description `πX-member`{.Agda} of the members of the image, and `π∈-fwd`{.Agda}, which says that `π y`{.Agda} belongs to `π x`{.Agda} whenever `y`{.Agda} belongs to `x`{.Agda} and to `M`{.Agda}.
<!--zh-->
`M`{.Agda} 的塌缩来自定义塌缩的那一章。我们用到它的索引类型 `Fiber`{.Agda}、函数 `π`{.Agda} 及其递归等式 `π-compute`{.Agda}、像 `πX`{.Agda}、对像的元素的描述 `πX-member`{.Agda}，以及 `π∈-fwd`{.Agda}：只要 `y`{.Agda} 属于 `x`{.Agda} 且属于 `M`{.Agda}，`π y`{.Agda} 就属于 `π x`{.Agda}。
<!--ja-->
`M`{.Agda} の崩壊は、それを定義した章から来る。その添字の型 `Fiber`{.Agda}、関数 `π`{.Agda} とその再帰の等式 `π-compute`{.Agda}、像 `πX`{.Agda}、像の要素の記述 `πX-member`{.Agda}、そして `π∈-fwd`{.Agda} を使う。`π∈-fwd`{.Agda} は、`y`{.Agda} が `x`{.Agda} と `M`{.Agda} に属するなら `π y`{.Agda} が `π x`{.Agda} に属することを述べる。
<!--/-->

```agda
  module C = Collapse M using ( Fiber; π; π-compute; πX; πX-member; π∈-fwd )
```

<!--en-->
**Lemma** (`memL`{.Agda}) Every element of `M`{.Agda} is constructible. The set `M`{.Agda} is constructible by assumption, and constructibility passes to members by the transitivity `isL-trans`{.Agda} of `L`.
<!--zh-->
**引理** (`memL`{.Agda}) `M`{.Agda} 的每个元素都是可构造的。`M`{.Agda} 按假设是可构造的，而可构造性由 `L` 的传递性 `isL-trans`{.Agda} 传给成员。
<!--ja-->
**補題** (`memL`{.Agda}) `M`{.Agda} のすべての要素は構成可能である。`M`{.Agda} は仮定により構成可能であり、構成可能性は `L` の推移性 `isL-trans`{.Agda} によって要素に受け継がれる。
<!--/-->

```agda
  memL : (y : S) → y ∈ᵗ M → ⟨ isL y ⟩
  memL y y∈M = isL-trans {x = M} {y = y} y∈M (Mʟ .snd)
```

<!--en-->
**Construction** (`up`{.Agda}) An element of `M`{.Agda}, together with its proof of membership, becomes an element of the constructible structure: `up y y∈M`{.Agda} pairs `y`{.Agda} with the proof of constructibility given by `memL`{.Agda}. The tables and relations below are sets of ordered pairs of elements of `CS.S`{.Agda}, and `up`{.Agda} is how a member of `M`{.Agda} enters them.
<!--zh-->
**构造** (`up`{.Agda}) `M`{.Agda} 的一个元素连同它属于 `M`{.Agda} 的证明，成为可构造结构的元素：`up y y∈M`{.Agda} 把 `y`{.Agda} 与 `memL`{.Agda} 给出的可构造性证明配成对。下文的表和关系是 `CS.S`{.Agda} 的元素的有序对所成的集合，`M`{.Agda} 的成员正是借 `up`{.Agda} 进入它们。
<!--ja-->
**構成** (`up`{.Agda}) `M`{.Agda} の要素は、それが `M`{.Agda} に属することの証明とともに、構成可能構造の要素になる。`up y y∈M`{.Agda} は `y`{.Agda} と、`memL`{.Agda} が与える構成可能性の証明を対にする。以下の表と関係は `CS.S`{.Agda} の要素の順序対の集合であり、`M`{.Agda} の要素は `up`{.Agda} を通ってそこに入る。
<!--/-->

```agda
  up : (y : S) → y ∈ᵗ M → CS.S
  up y y∈M = y , memL y y∈M
```

<!--en-->
### The members of a collapse value

By the recursion equation `π-compute`{.Agda}, the set `π x`{.Agda} is presented by the index type `Fiber x`{.Agda}, so a member of `π x`{.Agda} is the collapse of one of the members of `x`{.Agda} that lie in `M`{.Agda}. **Lemma** (`π-mem-out`{.Agda}) If `w`{.Agda} belongs to `π x`{.Agda}, then, in the sense of a sheaf existential, some member `y`{.Agda} of `x`{.Agda} lies in `M`{.Agda} and has the collapse `π y ≡ w`{.Agda}.
<!--zh-->
### 塌缩值的元素

由递归等式 `π-compute`{.Agda}，集合 `π x`{.Agda} 由索引类型 `Fiber x`{.Agda} 呈现，所以 `π x`{.Agda} 的元素是 `x`{.Agda} 的某个属于 `M`{.Agda} 的元素的塌缩。**引理** (`π-mem-out`{.Agda}) 若 `w`{.Agda} 属于 `π x`{.Agda}，则在层化存在量化的意义下，`x`{.Agda} 的某个元素 `y`{.Agda} 属于 `M`{.Agda}，并且塌缩满足 `π y ≡ w`{.Agda}。
<!--ja-->
### 崩壊値の要素

再帰の等式 `π-compute`{.Agda} により、集合 `π x`{.Agda} は添字の型 `Fiber x`{.Agda} で提示されるので、`π x`{.Agda} の要素は、`x`{.Agda} の要素のうち `M`{.Agda} に属するものの崩壊である。**補題** (`π-mem-out`{.Agda}) `w`{.Agda} が `π x`{.Agda} に属するなら、層化存在量化の意味で、`x`{.Agda} のある要素 `y`{.Agda} が `M`{.Agda} に属し、その崩壊は `π y ≡ w`{.Agda} をみたす。
<!--/-->

```agda
  π-mem-out : (x w : S) → w ∈ᵗ C.π x
            → ∥ Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** Rewriting the hypothesis along `π-compute x`{.Agda} turns it into membership in a presented set, which is a sheaf existential of an index. We transform the witness of that existential with `map♯`{.Agda}, by a function `mk`{.Agda} defined next.
<!--zh-->
**证明** 沿 `π-compute x`{.Agda} 改写假设，它就变成属于一个呈现集合的陈述，也就是索引的层化存在量化。我们用 `map♯`{.Agda} 以接下来定义的函数 `mk`{.Agda} 变换这个存在量化的见证。
<!--ja-->
**証明** 仮定を `π-compute x`{.Agda} に沿って書き換えると、提示された集合への所属、すなわち添字の層化存在量化になる。その存在量化の証人を、次に定義する関数 `mk`{.Agda} によって `map♯`{.Agda} で変換する。
<!--/-->

```agda
  π-mem-out x w w∈ = map♯ mk (subst (λ u → w ∈ᵗ u) (C.π-compute x) w∈)
    where
```

<!--en-->
The function `mk`{.Agda} takes an index `p`{.Agda} of `Fiber x`{.Agda}, together with the equation `π (⟪ x ⟫↪ (p .fst)) ≡ w`{.Agda} for the element that `p`{.Agda} names, to that element and the three facts required of it.
<!--zh-->
函数 `mk`{.Agda} 接收 `Fiber x`{.Agda} 的一个索引 `p`{.Agda}，以及索引 `p`{.Agda} 所命名的元素满足的等式 `π (⟪ x ⟫↪ (p .fst)) ≡ w`{.Agda}，并返回这个元素以及对它所要求的三条事实。
<!--ja-->
関数 `mk`{.Agda} は、`Fiber x`{.Agda} の添字 `p`{.Agda} と、`p`{.Agda} が名指す要素についての等式 `π (⟪ x ⟫↪ (p .fst)) ≡ w`{.Agda} を受け取り、その要素と、それに求められる三つの事実を返す。
<!--/-->

```agda
    mk : Σ[ p ∶ C.Fiber x ] (C.π (⟪ x ⟫↪ (p .fst)) ≡ w)
       → Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w))
```

<!--en-->
The element is the one named by the index. It belongs to `x`{.Agda} by `member x (p .fst)`{.Agda}. It belongs to `M`{.Agda} by `∈∈ₛ`{.Agda}, which converts the small membership recorded in the index into membership of the hierarchy. The collapse equation is `q`{.Agda} itself.
<!--zh-->
这个元素就是索引所命名的元素。由 `member x (p .fst)`{.Agda} 它属于 `x`{.Agda}。由 `∈∈ₛ`{.Agda} 它属于 `M`{.Agda}，后者把索引中记录的小成员关系转成层级的成员关系。塌缩等式就是 `q`{.Agda} 本身。
<!--ja-->
その要素は添字が名指すものである。`member x (p .fst)`{.Agda} により `x`{.Agda} に属する。`∈∈ₛ`{.Agda} により `M`{.Agda} に属し、これは添字に記録された小さな所属を階層の所属に変える。崩壊の等式は `q`{.Agda} そのものである。
<!--/-->

```agda
    mk (p , q) = ⟪ x ⟫↪ (p .fst)
               , ( member x (p .fst)
                 , ∈∈ₛ {a = ⟪ x ⟫↪ (p .fst)} {b = M} .snd (p .snd)
                 , q )
```

<!--en-->
### The membership relation of `M`{.Agda} as a set

The formula describing the collapse needs the relation of membership inside `M`{.Agda} as a constant, so that relation must itself be an element of `L`. The module `Relation`{.Agda}, from the chapter on coded injections, carves a set of ordered pairs out of a bound built from `Mʟ`{.Agda}, given three pieces of data: a formula with three free variables, a predicate on pairs with truth values in `Ω♯⁺ ℓ`{.Agda}, and the adequacy of the formula for the predicate in both directions. Here the formula says that its first coordinate and its second coordinate belong to `M`{.Agda}, and that the first belongs to the second. The predicate says the same in the hierarchy, using the conjunction of null propositions. The formula and the predicate agree literally, so both adequacy proofs are the identity. Separation for a formula of arbitrary complexity is used inside `Relation`{.Agda}, and with it null resizing.
<!--zh-->
### `M`{.Agda} 的成员关系作为集合

描述塌缩的公式需要把 `M`{.Agda} 内部的成员关系取作常元，所以这个关系本身必须是 `L` 的元素。模块 `Relation`{.Agda} 来自讲编码单射的那一章，它给定三项数据，就从一个由 `Mʟ`{.Agda} 构成的界中分离出一个有序对的集合：一条含三个自由变元的公式、一个作用于有序对且取值在 `Ω♯⁺ ℓ`{.Agda} 中的谓词，以及公式对该谓词的双向充分性。这里的公式说它的第一坐标与第二坐标都属于 `M`{.Agda}，并且第一个属于第二个。谓词在层级中说同样的话，用的是零化命题的合取。公式与谓词在字面上一致，所以两个充分性证明都是恒等。`Relation`{.Agda} 内部用到对任意复杂度公式的分离，因而用到零化命题降级。
<!--ja-->
### `M`{.Agda} の所属関係を集合として表す

崩壊を記述する論理式は、`M`{.Agda} の内部の所属関係を定数として必要とするので、この関係そのものが `L` の要素でなければならない。モジュール `Relation`{.Agda} は符号化された単射の章から来て、三つのデータが与えられると、`Mʟ`{.Agda} から作った上界から順序対の集合を切り出す。三つのデータとは、自由変数を三つもつ論理式、順序対についての述語で真理値が `Ω♯⁺ ℓ`{.Agda} にあるもの、そして論理式の述語に対する両方向の妥当性である。ここでは論理式は、第一座標と第二座標がともに `M`{.Agda} に属し、第一が第二に属することを述べる。述語は同じことを階層で、零化命題の連言を使って述べる。論理式と述語は文字どおり一致するので、二つの妥当性の証明はどちらも恒等である。`Relation`{.Agda} の内部では任意の複雑さの論理式に対する分出が使われ、したがって零化命題リサイズが使われる。
<!--/-->

```agda
  private module Membership = Relation Mʟ Mʟ
            ((var i1 ∈̇ con Mʟ) ∧̇ ((var i0 ∈̇ con Mʟ) ∧̇ (var i1 ∈̇ var i0)))
            (λ y x → (y .fst ∈ M) ∧̃ ((x .fst ∈ M) ∧̃ (y .fst ∈ x .fst)))
            (λ y x z h → h) (λ y x z h → h)
```

<!--en-->
**Construction** (`R`{.Agda}) The relation `R`{.Agda} is the resulting set: it contains the ordered pair `pr y x`{.Agda} of the underlying sets exactly when `y`{.Agda} and `x`{.Agda} belong to `M`{.Agda} and `y`{.Agda} belongs to `x`{.Agda}. It is an element of `CS.S`{.Agda}, so it can occur as a constant in formulas.
<!--zh-->
**构造** (`R`{.Agda}) 关系 `R`{.Agda} 就是所得的集合：当且仅当 `y`{.Agda} 与 `x`{.Agda} 属于 `M`{.Agda} 且 `y`{.Agda} 属于 `x`{.Agda} 时，它含有底层集合的有序对 `pr y x`{.Agda}。它是 `CS.S`{.Agda} 的元素，所以可以在公式中作为常元出现。
<!--ja-->
**構成** (`R`{.Agda}) 関係 `R`{.Agda} は得られた集合である。基礎となる集合の順序対 `pr y x`{.Agda} を含むのは、`y`{.Agda} と `x`{.Agda} が `M`{.Agda} に属し、`y`{.Agda} が `x`{.Agda} に属するとき、かつそのときに限る。これは `CS.S`{.Agda} の要素なので、論理式の中に定数として現れうる。
<!--/-->

```agda
  R : CS.S
  R = Membership.rel
```

<!--en-->
**Lemma** (`R-in`{.Agda}) If `y`{.Agda} and `x`{.Agda} belong to `M`{.Agda} and `y`{.Agda} belongs to `x`{.Agda}, then `Holds R y x`{.Agda}, that is, the ordered pair of the underlying sets of `y`{.Agda} and `x`{.Agda} belongs to `R`{.Agda}. This is the introduction rule `Membership.into`{.Agda} applied to the three facts.
<!--zh-->
**引理** (`R-in`{.Agda}) 若 `y`{.Agda} 与 `x`{.Agda} 属于 `M`{.Agda} 且 `y`{.Agda} 属于 `x`{.Agda}，则 `Holds R y x`{.Agda} 成立，也就是说 `y`{.Agda} 与 `x`{.Agda} 的底层集合的有序对属于 `R`{.Agda}。这就是把引入规则 `Membership.into`{.Agda} 用于这三条事实。
<!--ja-->
**補題** (`R-in`{.Agda}) `y`{.Agda} と `x`{.Agda} が `M`{.Agda} に属し、`y`{.Agda} が `x`{.Agda} に属するなら、`Holds R y x`{.Agda} が成り立つ。すなわち、`y`{.Agda} と `x`{.Agda} の基礎となる集合の順序対が `R`{.Agda} に属する。これは導入規則 `Membership.into`{.Agda} を三つの事実に適用したものである。
<!--/-->

```agda
  R-in : (y x : CS.S) → y .fst ∈ᵗ M → x .fst ∈ᵗ M → y .fst ∈ᵗ x .fst
       → Holds R y x
  R-in y x my mx yx = Membership.into y x my mx (my , mx , yx)
```

<!--en-->
**Lemma** (`R-out`{.Agda}) Conversely, if `R`{.Agda} holds of `y`{.Agda} and `x`{.Agda}, then `y`{.Agda} and `x`{.Agda} belong to `M`{.Agda} and `y`{.Agda} belongs to `x`{.Agda}. This is the elimination rule `Membership.pair-out`{.Agda}. The two lemmas say that `R`{.Agda} is exactly the membership relation of `M`{.Agda}.
<!--zh-->
**引理** (`R-out`{.Agda}) 反过来，若 `R`{.Agda} 对 `y`{.Agda} 与 `x`{.Agda} 成立，则 `y`{.Agda} 与 `x`{.Agda} 属于 `M`{.Agda}，并且 `y`{.Agda} 属于 `x`{.Agda}。这就是消去规则 `Membership.pair-out`{.Agda}。两条引理合起来说明 `R`{.Agda} 恰是 `M`{.Agda} 的成员关系。
<!--ja-->
**補題** (`R-out`{.Agda}) 逆に、`R`{.Agda} が `y`{.Agda} と `x`{.Agda} について成り立つなら、`y`{.Agda} と `x`{.Agda} は `M`{.Agda} に属し、`y`{.Agda} は `x`{.Agda} に属する。これは除去規則 `Membership.pair-out`{.Agda} である。二つの補題は、`R`{.Agda} がちょうど `M`{.Agda} の所属関係であることを述べる。
<!--/-->

```agda
  R-out : (y x : CS.S) → Holds R y x
        → (y .fst ∈ᵗ M) × (x .fst ∈ᵗ M) × (y .fst ∈ᵗ x .fst)
  R-out = Membership.pair-out
```

<!--en-->
### The collapse as a formula

The chapter on order types describes a collapse by a table: a set of pairs that is correct for a relation, complete at an argument, and whose value at the argument is the set of values recorded at the predecessors. Each of the three conditions is expressed by a formula, `correctAt`{.Agda}, `completeAt`{.Agda} and `valueAt`{.Agda}, with a reading lemma in each direction. **Construction** (`piFo`{.Agda}) The formula `piFo`{.Agda} has two free variables, a value `v`{.Agda} and an argument `p`{.Agda}. It says that some table is correct for `R`{.Agda}, complete at `p`{.Agda}, and has the value `v`{.Agda} at `p`{.Agda}. The formula and its two readings sit in an `opaque`{.Agda} block, so later proofs use the formula only through them.
<!--zh-->
### 塌缩的公式

序型那一章用表描述塌缩：表是一个有序对的集合，它对某个关系是正确的，在某个自变量处是完整的，并且在该自变量处的取值是各前驱处所记录取值的集合。三个条件各用一条公式表示，即 `correctAt`{.Agda}、`completeAt`{.Agda} 与 `valueAt`{.Agda}，每条公式在两个方向上各有一条读取引理。**构造** (`piFo`{.Agda}) 公式 `piFo`{.Agda} 有两个自由变元，值 `v`{.Agda} 与自变量 `p`{.Agda}。它说存在一张表，对 `R`{.Agda} 正确，在 `p`{.Agda} 处完整，并且在 `p`{.Agda} 处的取值是 `v`{.Agda}。公式及其两条读取引理位于一个 `opaque`{.Agda} 块中，所以后面的证明只通过它们使用这条公式。
<!--ja-->
### 崩壊の論理式

順序型の章は崩壊を表で記述した。表とは順序対の集合で、ある関係に対して正しく、ある引数で完全であり、その引数での値が前者で記録された値の集合であるものである。三つの条件はそれぞれ論理式 `correctAt`{.Agda}、`completeAt`{.Agda}、`valueAt`{.Agda} で表され、各論理式に両方向の読み取りの補題がある。**構成** (`piFo`{.Agda}) 論理式 `piFo`{.Agda} は自由変数を二つもち、値 `v`{.Agda} と引数 `p`{.Agda} である。これは、`R`{.Agda} に対して正しく、`p`{.Agda} で完全であり、`p`{.Agda} での値が `v`{.Agda} であるような表が存在することを述べる。論理式とその二つの読み取りは `opaque`{.Agda} ブロックにあり、以後の証明はそれらを通してだけこの論理式を使う。
<!--/-->

```agda
  opaque
    piFo : Formula CS.S 2
    piFo = ∃̇ ( correctAt i0 R
             ∧̇ ( completeAt i0 R i2 ∧̇ valueAt i0 R i2 i1 ) )
```

<!--en-->
**Lemma** (`piFo-out`{.Agda}) If the environment `v ∷ p ∷ []`{.Agda} satisfies `piFo`{.Agda}, then, in the sense of a sheaf existential, there is a table `F`{.Agda} that is correct for `R`{.Agda}, complete at `p`{.Agda} and has the value `v`{.Agda} at `p`{.Agda}.
<!--zh-->
**引理** (`piFo-out`{.Agda}) 若环境 `v ∷ p ∷ []`{.Agda} 满足 `piFo`{.Agda}，则在层化存在量化的意义下，存在一张表 `F`{.Agda}，它对 `R`{.Agda} 正确，在 `p`{.Agda} 处完整，并且在 `p`{.Agda} 处的取值是 `v`{.Agda}。
<!--ja-->
**補題** (`piFo-out`{.Agda}) 環境 `v ∷ p ∷ []`{.Agda} が `piFo`{.Agda} を充足するなら、層化存在量化の意味で、`R`{.Agda} に対して正しく、`p`{.Agda} で完全で、`p`{.Agda} での値が `v`{.Agda} であるような表 `F`{.Agda} が存在する。
<!--/-->

```agda
    piFo-out : (v p : CS.S) → ⟨ (v ∷ p ∷ []) ⊨ piFo ⟩♯
             → ∥ Σ[ F ∶ CS.S ] (Correct F R × (Complete F R p × ValueIs F R p v)) ∥♯[ ℓ ]
```

<!--en-->
**Proof** In the environment `F ∷ v ∷ p ∷ []`{.Agda} the positions `i0`{.Agda}, `i1`{.Agda} and `i2`{.Agda} select the table, the value and the argument. Under `map♯`{.Agda}, each of the three conjuncts is translated by the reading lemma of its formula, `correct-out`{.Agda}, `complete-out`{.Agda} and `value-out`{.Agda}.
<!--zh-->
**证明** 在环境 `F ∷ v ∷ p ∷ []`{.Agda} 中，位置 `i0`{.Agda}、`i1`{.Agda} 与 `i2`{.Agda} 分别选出表、值和自变量。在 `map♯`{.Agda} 之下，三个合取支各由其公式的读取引理翻译，即 `correct-out`{.Agda}、`complete-out`{.Agda} 与 `value-out`{.Agda}。
<!--ja-->
**証明** 環境 `F ∷ v ∷ p ∷ []`{.Agda} では、位置 `i0`{.Agda}、`i1`{.Agda}、`i2`{.Agda} がそれぞれ表、値、引数を選ぶ。`map♯`{.Agda} の下で、三つの連言肢はそれぞれの論理式の読み取りの補題 `correct-out`{.Agda}、`complete-out`{.Agda}、`value-out`{.Agda} によって翻訳される。
<!--/-->

```agda
    piFo-out v p = map♯ (λ { (F , (hc , (hm , hv))) → F
      , ( correct-out i0 R (F ∷ v ∷ p ∷ []) hc
        , ( complete-out i0 R i2 (F ∷ v ∷ p ∷ []) hm
          , value-out i0 R i2 i1 (F ∷ v ∷ p ∷ []) hv ) ) })
```

<!--en-->
**Lemma** (`piFo-in`{.Agda}) Conversely, a table `F`{.Agda} that is correct for `R`{.Agda}, complete at `p`{.Agda} and has the value `v`{.Agda} at `p`{.Agda} makes the environment `v ∷ p ∷ []`{.Agda} satisfy `piFo`{.Agda}.
<!--zh-->
**引理** (`piFo-in`{.Agda}) 反过来，若表 `F`{.Agda} 对 `R`{.Agda} 正确，在 `p`{.Agda} 处完整，并且在 `p`{.Agda} 处的取值是 `v`{.Agda}，则环境 `v ∷ p ∷ []`{.Agda} 满足 `piFo`{.Agda}。
<!--ja-->
**補題** (`piFo-in`{.Agda}) 逆に、表 `F`{.Agda} が `R`{.Agda} に対して正しく、`p`{.Agda} で完全で、`p`{.Agda} での値が `v`{.Agda} なら、環境 `v ∷ p ∷ []`{.Agda} は `piFo`{.Agda} を充足する。
<!--/-->

```agda
    piFo-in : (v p F : CS.S) → Correct F R → Complete F R p → ValueIs F R p v
            → ⟨ (v ∷ p ∷ []) ⊨ piFo ⟩♯
```

<!--en-->
**Proof** The table `F`{.Agda} itself is the witness of the existential quantifier, packaged by `∣_∣♯`{.Agda}, and the three conjuncts come from the reading lemmas `correct-in`{.Agda}, `complete-in`{.Agda} and `value-in`{.Agda} in the same environment.
<!--zh-->
**证明** 表 `F`{.Agda} 本身就是存在量词的见证，由 `∣_∣♯`{.Agda} 包装，三个合取支由同一环境中的读取引理 `correct-in`{.Agda}、`complete-in`{.Agda} 与 `value-in`{.Agda} 给出。
<!--ja-->
**証明** 表 `F`{.Agda} 自身が存在量化子の証人であり、`∣_∣♯`{.Agda} で包まれる。三つの連言肢は、同じ環境での読み取りの補題 `correct-in`{.Agda}、`complete-in`{.Agda}、`value-in`{.Agda} が与える。
<!--/-->

```agda
    piFo-in v p F hc hm hv = ∣ F
      , ( correct-in i0 R (F ∷ v ∷ p ∷ []) hc
        , ( complete-in i0 R i2 (F ∷ v ∷ p ∷ []) hm
          , value-in i0 R i2 i1 (F ∷ v ∷ p ∷ []) hv ) ) ∣♯
```

<!--en-->
### The formula determines the collapse

A correct table that is complete at `x`{.Agda} has the collapse `π x`{.Agda} as its value at `x`{.Agda}. The proof is an induction along membership, and the statement proved at `x`{.Agda} is the proposition `Pv F x`{.Agda}: for a proof `xL`{.Agda} that `x`{.Agda} is constructible, with `x`{.Agda} in `M`{.Agda}, every `v`{.Agda} such that `F`{.Agda} is complete at `x`{.Agda} and `v`{.Agda} is the value there has underlying set `π x`{.Agda}. The correctness of `F`{.Agda} is a fixed hypothesis and does not belong to the motive. The proposition is private, as is the proof `nullPv`{.Agda} that it is null. Its conclusion is an equation in `V♯`{.Agda}, and the path constructor `sep`{.Agda} of the hierarchy makes such an equation hold as soon as it holds under every proof of an irrefutable proposition.
<!--zh-->
### 公式决定塌缩

在 `x`{.Agda} 处完整的正确表，在 `x`{.Agda} 处的取值是塌缩 `π x`{.Agda}。证明是沿成员关系的归纳，在 `x`{.Agda} 处所证的陈述是命题 `Pv F x`{.Agda}：给定 `x`{.Agda} 可构造的证明 `xL`{.Agda}，且 `x`{.Agda} 属于 `M`{.Agda}，则只要 `F`{.Agda} 在 `x`{.Agda} 处完整，且 `v`{.Agda} 是 `F`{.Agda} 在 `x`{.Agda} 处的取值，`v`{.Agda} 的底层集合就是 `π x`{.Agda}。`F`{.Agda} 的正确性是固定的假设，不属于归纳的动机。该命题以及它是零化命题的证明 `nullPv`{.Agda} 都是私有的。它的结论是 `V♯`{.Agda} 中的等式，而层级的路径构造子 `sep`{.Agda} 保证，只要这样的等式在不可反驳命题的每个证明之下成立，它就成立。
<!--ja-->
### 論理式は崩壊を決定する

`x`{.Agda} で完全な正しい表は、`x`{.Agda} での値として崩壊 `π x`{.Agda} をもつ。証明は所属に沿った帰納法であり、`x`{.Agda} で証明する主張は命題 `Pv F x`{.Agda} である。すなわち、`x`{.Agda} が構成可能であることの証明 `xL`{.Agda} があり `x`{.Agda} が `M`{.Agda} に属するとき、`F`{.Agda} が `x`{.Agda} で完全で `v`{.Agda} がそこでの値であるような `v`{.Agda} は、すべて基礎となる集合が `π x`{.Agda} である。`F`{.Agda} の正しさは固定された仮定であり、帰納法の動機には含まれない。この命題は非公開で、それが零化命題であることの証明 `nullPv`{.Agda} も非公開である。その結論は `V♯`{.Agda} の等式であり、階層のパスの構成子 `sep`{.Agda} により、そのような等式は、反論不能な命題のどの証明の下でも成り立つなら成り立つ。
<!--/-->

```agda
  private
    Pv : CS.S → S → hProp (ℓ-suc ℓ)
    Pv F x = ((xL : ⟨ isL x ⟩) → x ∈ᵗ M → (v : CS.S)
             → Complete F R (x , xL) → ValueIs F R (x , xL) v → v .fst ≡ C.π x)
           , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ v → isPropΠ λ _ → isPropΠ λ _ → trunc (v .fst) (C.π x)
```

<!--en-->
**Lemma** (`nullPv`{.Agda}) The proposition `Pv F x`{.Agda} is null. Given an irrefutable proposition `P`{.Agda} and a function `f`{.Agda} that proves `Pv F x`{.Agda} from each proof of `P`{.Agda}, the arguments `xL`{.Agda}, `xM`{.Agda}, `v`{.Agda}, `cmp`{.Agda} and `val`{.Agda} are fixed, and `sep`{.Agda} turns the family of equations `f p xL xM v cmp val`{.Agda} into one equation.
<!--zh-->
**引理** (`nullPv`{.Agda}) 命题 `Pv F x`{.Agda} 是零化的。给定不可反驳命题 `P`{.Agda} 以及从 `P`{.Agda} 的每个证明得出 `Pv F x`{.Agda} 的函数 `f`{.Agda}，参数 `xL`{.Agda}、`xM`{.Agda}、`v`{.Agda}、`cmp`{.Agda} 与 `val`{.Agda} 保持固定，`sep`{.Agda} 把等式族 `f p xL xM v cmp val`{.Agda} 变成一条等式。
<!--ja-->
**補題** (`nullPv`{.Agda}) 命題 `Pv F x`{.Agda} は零化命題である。反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各証明から `Pv F x`{.Agda} を示す関数 `f`{.Agda} が与えられたとき、引数 `xL`{.Agda}、`xM`{.Agda}、`v`{.Agda}、`cmp`{.Agda}、`val`{.Agda} は固定され、`sep`{.Agda} が等式の族 `f p xL xM v cmp val`{.Agda} を一つの等式に変える。
<!--/-->

```agda
    nullPv : (F : CS.S) (x : S) → isNull ℓ (Pv F x)
    nullPv F x P d f xL xM v cmp val = sep P d (v .fst) (C.π x) (λ p → f p xL xM v cmp val)
```

<!--en-->
**Lemma** (`value-val′`{.Agda}) Let `F`{.Agda} be a correct table. Then `Pv F x`{.Agda} holds for every set `x`{.Agda}. **Proof** The induction principle `∈-induction`{.Agda} along membership applies, since the motive is null by `nullPv`{.Agda}. The step `go`{.Agda} is given next.
<!--zh-->
**引理** (`value-val′`{.Agda}) 设 `F`{.Agda} 是正确的表。则对每个集合 `x`{.Agda}，`Pv F x`{.Agda} 成立。**证明** 沿成员关系的归纳原理 `∈-induction`{.Agda} 适用，因为 `nullPv`{.Agda} 说明动机是零化命题。归纳步骤 `go`{.Agda} 在下面给出。
<!--ja-->
**補題** (`value-val′`{.Agda}) `F`{.Agda} を正しい表とする。このとき、すべての集合 `x`{.Agda} について `Pv F x`{.Agda} が成り立つ。**証明** 動機が `nullPv`{.Agda} により零化命題なので、所属に沿った帰納法の原理 `∈-induction`{.Agda} が適用できる。帰納段階 `go`{.Agda} は次に与える。
<!--/-->

```agda
  value-val′ : (F : CS.S) → Correct F R → (x : S) → ⟨ Pv F x ⟩
  value-val′ F hc = ∈-induction (Pv F) (nullPv F) go
    where
```

<!--en-->
Fix `x`{.Agda} with the induction hypothesis `IH`{.Agda} for its members, a proof `xL`{.Agda} that `x`{.Agda} is constructible, the membership `x∈M`{.Agda}, and a set `v`{.Agda} for which `cmp`{.Agda} says that `F`{.Agda} is complete at `x`{.Agda} and `val`{.Agda} says that `v`{.Agda} is the value there. Two sets of the hierarchy with the same members are equal, so `extensionalV`{.Agda} reduces the goal to showing, for every `w`{.Agda}, that `w`{.Agda} belongs to `v`{.Agda} exactly when it belongs to `π x`{.Agda}. The goal is an equation between truth values, and it is proved from the two implications `fwd`{.Agda} and `bwd`{.Agda} by `Ω♯⁺≡`{.Agda}.
<!--zh-->
固定 `x`{.Agda}，以及它的成员的归纳假设 `IH`{.Agda}、可构造性证明 `xL`{.Agda}、成员关系 `x∈M`{.Agda}，还有集合 `v`{.Agda}，其中 `cmp`{.Agda} 说 `F`{.Agda} 在 `x`{.Agda} 处完整，`val`{.Agda} 说 `v`{.Agda} 是那里的取值。层级中成员相同的两个集合相等，所以 `extensionalV`{.Agda} 把目标化为：对每个 `w`{.Agda}，证明 `w`{.Agda} 属于 `v`{.Agda} 当且仅当它属于 `π x`{.Agda}。目标是两个真值之间的等式，由 `Ω♯⁺≡`{.Agda} 从两个蕴涵 `fwd`{.Agda} 与 `bwd`{.Agda} 得出。
<!--ja-->
`x`{.Agda} を、その要素についての帰納法の仮定 `IH`{.Agda}、構成可能性の証明 `xL`{.Agda}、所属 `x∈M`{.Agda}、そして集合 `v`{.Agda} とともに固定する。`cmp`{.Agda} は `F`{.Agda} が `x`{.Agda} で完全であることを述べ、`val`{.Agda} は `v`{.Agda} がそこでの値であることを述べる。階層で要素が同じ二つの集合は等しいので、`extensionalV`{.Agda} により、目標は、すべての `w`{.Agda} について `w`{.Agda} が `v`{.Agda} に属することと `π x`{.Agda} に属することが同値であることを示す問題に帰着する。目標は二つの真理値の間の等式であり、`Ω♯⁺≡`{.Agda} によって二つの含意 `fwd`{.Agda} と `bwd`{.Agda} から得られる。
<!--/-->

```agda
    go : (x : S) → ((y : S) → y ∈ᵗ x → ⟨ Pv F y ⟩) → ⟨ Pv F x ⟩
    go x IH xL x∈M v cmp val =
      extensionalV {a = v .fst} {b = C.π x} (λ w → Ω♯⁺≡ (fwd w) (bwd w))
```

<!--en-->
We write `xS`{.Agda} for `x`{.Agda} paired with its proof `xL`{.Agda} of constructibility, an element of `CS.S`{.Agda}.
<!--zh-->
我们把 `x`{.Agda} 与它的可构造性证明 `xL`{.Agda} 配成的对记作 `xS`{.Agda}，它是 `CS.S`{.Agda} 的元素。
<!--ja-->
`x`{.Agda} と構成可能性の証明 `xL`{.Agda} の対を `xS`{.Agda} と書く。これは `CS.S`{.Agda} の要素である。
<!--/-->

```agda
      where
      xS : CS.S
      xS = x , xL
```

<!--en-->
For `fwd`{.Agda}, let `w`{.Agda} belong to `v`{.Agda}. The set `w`{.Agda} is constructible, being a member of the constructible set `v`{.Agda}, which gives `wS`{.Agda}. By `val`{.Agda}, `w`{.Agda} is a source value at `x`{.Agda}: in the sense of a sheaf existential, some predecessor `y`{.Agda} of `x`{.Agda} under `R`{.Agda} has the entry `w`{.Agda} in the table `F`{.Agda}. The goal is a membership, hence a null proposition, so `rec♯`{.Agda} unwraps the existential into the function `read`{.Agda}.
<!--zh-->
先看 `fwd`{.Agda}，设 `w`{.Agda} 属于 `v`{.Agda}。`w`{.Agda} 作为可构造集合 `v`{.Agda} 的成员是可构造的，由此得到 `wS`{.Agda}。由 `val`{.Agda}，`w`{.Agda} 是 `x`{.Agda} 处的源值：在层化存在量化的意义下，`x`{.Agda} 在 `R`{.Agda} 下的某个前驱 `y`{.Agda} 在表 `F`{.Agda} 中有条目 `w`{.Agda}。目标是一个成员关系，因而是零化命题，所以 `rec♯`{.Agda} 把这个存在量化拆开，交给函数 `read`{.Agda}。
<!--ja-->
`fwd`{.Agda} では、`w`{.Agda} が `v`{.Agda} に属するとする。`w`{.Agda} は構成可能集合 `v`{.Agda} の要素なので構成可能であり、これが `wS`{.Agda} を与える。`val`{.Agda} により `w`{.Agda} は `x`{.Agda} での源の値である。層化存在量化の意味で、`x`{.Agda} の `R`{.Agda} に関するある前者 `y`{.Agda} が、表 `F`{.Agda} に項目 `w`{.Agda} をもつ。目標は所属であり零化命題なので、`rec♯`{.Agda} がこの存在量化を開いて関数 `read`{.Agda} に渡す。
<!--/-->

```agda
      fwd : (w : S) → w ∈ᵗ v .fst → w ∈ᵗ C.π x
      fwd w w∈ = rec♯ ((w ∈ C.π x) .fst) ((w ∈ C.π x) .snd) read (val wS .fst w∈)
        where
        wS : CS.S
        wS = w , isL-trans {x = v .fst} {y = w} w∈ (v .snd)
```

<!--en-->
Given a predecessor `y`{.Agda} with `ry`{.Agda}, the fact that `R`{.Agda} holds of `y`{.Agda} and `xS`{.Agda}, and `fy`{.Agda}, the fact that `F`{.Agda} holds of `y`{.Agda} and `wS`{.Agda}, the target is `w ∈ π x`{.Agda}. Since `π y`{.Agda} belongs to `π x`{.Agda} by `π∈-fwd`{.Agda}, it is enough to identify `w`{.Agda} with `π y`{.Agda}.
<!--zh-->
给定前驱 `y`{.Agda}，以及两条事实：`ry`{.Agda} 说 `R`{.Agda} 对 `y`{.Agda} 与 `xS`{.Agda} 成立，`fy`{.Agda} 说 `F`{.Agda} 对 `y`{.Agda} 与 `wS`{.Agda} 成立。目标是 `w ∈ π x`{.Agda}。由 `π∈-fwd`{.Agda}，`π y`{.Agda} 属于 `π x`{.Agda}，所以只需把 `w`{.Agda} 与 `π y`{.Agda} 等同。
<!--ja-->
前者 `y`{.Agda} と、`R`{.Agda} が `y`{.Agda} と `xS`{.Agda} について成り立つという `ry`{.Agda}、`F`{.Agda} が `y`{.Agda} と `wS`{.Agda} について成り立つという `fy`{.Agda} が与えられたとき、目標は `w ∈ π x`{.Agda} である。`π∈-fwd`{.Agda} により `π y`{.Agda} は `π x`{.Agda} に属するので、`w`{.Agda} を `π y`{.Agda} と同一視すれば十分である。
<!--/-->

```agda
        read : Σ[ y ∶ CS.S ] (Holds R y xS × Holds F y wS) → w ∈ᵗ C.π x
        read (y , (ry , fy)) =
          subst (λ t → t ∈ᵗ C.π x) e (C.π∈-fwd x (y .fst) y∈x y∈M)
          where
```

<!--en-->
The relation fact `ry`{.Agda} is read by `R-out`{.Agda}: it gives `y∈M`{.Agda} and `y∈x`{.Agda}, the two facts that `π∈-fwd`{.Agda} requires.
<!--zh-->
关系事实 `ry`{.Agda} 由 `R-out`{.Agda} 读出：它给出 `y∈M`{.Agda} 与 `y∈x`{.Agda}，正是 `π∈-fwd`{.Agda} 所需的两条事实。
<!--ja-->
関係の事実 `ry`{.Agda} は `R-out`{.Agda} で読まれ、`y∈M`{.Agda} と `y∈x`{.Agda} を与える。これは `π∈-fwd`{.Agda} が求める二つの事実である。
<!--/-->

```agda
          y∈M : y .fst ∈ᵗ M
          y∈M = R-out y xS ry .fst
          y∈x : y .fst ∈ᵗ x
          y∈x = R-out y xS ry .snd .snd
```

<!--en-->
The equation `e`{.Agda} comes from the induction hypothesis at `y`{.Agda}, a member of `x`{.Agda}. The table is correct, so its entry `fy`{.Agda} at `y`{.Agda} is complete and has the value `w`{.Agda}, and the hypothesis then says that this value is `π y`{.Agda}.
<!--zh-->
等式 `e`{.Agda} 来自 `x`{.Agda} 的成员 `y`{.Agda} 处的归纳假设。表是正确的，所以它在 `y`{.Agda} 处的条目 `fy`{.Agda} 是完整的，取值为 `w`{.Agda}，而归纳假设说这个取值就是 `π y`{.Agda}。
<!--ja-->
等式 `e`{.Agda} は、`x`{.Agda} の要素 `y`{.Agda} での帰納法の仮定から来る。表は正しいので、`y`{.Agda} での項目 `fy`{.Agda} は完全で、値は `w`{.Agda} であり、帰納法の仮定はこの値が `π y`{.Agda} であることを述べる。
<!--/-->

```agda
          e : C.π (y .fst) ≡ w
          e = sym (IH (y .fst) y∈x (y .snd) y∈M wS (hc y wS fy .fst) (hc y wS fy .snd))
```

<!--en-->
For `bwd`{.Agda}, let `w`{.Agda} belong to `π x`{.Agda}. By `π-mem-out`{.Agda}, in the sense of a sheaf existential, there is a member `y`{.Agda} of `x`{.Agda} in `M`{.Agda} with `π y ≡ w`{.Agda}, and `rec♯`{.Agda} hands it to `read`{.Agda}.
<!--zh-->
再看 `bwd`{.Agda}，设 `w`{.Agda} 属于 `π x`{.Agda}。由 `π-mem-out`{.Agda}，在层化存在量化的意义下，`x`{.Agda} 有一个属于 `M`{.Agda} 的元素 `y`{.Agda}，使 `π y ≡ w`{.Agda}，`rec♯`{.Agda} 把它交给 `read`{.Agda}。
<!--ja-->
`bwd`{.Agda} では、`w`{.Agda} が `π x`{.Agda} に属するとする。`π-mem-out`{.Agda} により、層化存在量化の意味で、`x`{.Agda} の要素 `y`{.Agda} で `M`{.Agda} に属し `π y ≡ w`{.Agda} をみたすものがあり、`rec♯`{.Agda} がそれを `read`{.Agda} に渡す。
<!--/-->

```agda
      bwd : (w : S) → w ∈ᵗ C.π x → w ∈ᵗ v .fst
      bwd w w∈ = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) read (π-mem-out x w w∈)
        where
```

<!--en-->
Completeness `cmp`{.Agda} of the table at `x`{.Agda}, applied to the predecessor `yS`{.Agda} of `x`{.Agda}, gives an entry for `yS`{.Agda}. The element `yS`{.Agda} is `y`{.Agda} as an element of `CS.S`{.Agda}, and `ry`{.Agda} says that `R`{.Agda} holds of `yS`{.Agda} and `xS`{.Agda}, by `R-in`{.Agda}.
<!--zh-->
表在 `x`{.Agda} 处的完整性 `cmp`{.Agda} 用于 `x`{.Agda} 的前驱 `yS`{.Agda}，给出 `yS`{.Agda} 的一个条目。元素 `yS`{.Agda} 是作为 `CS.S`{.Agda} 的元素的 `y`{.Agda}，而由 `R-in`{.Agda}，`ry`{.Agda} 说明 `R`{.Agda} 对 `yS`{.Agda} 与 `xS`{.Agda} 成立。
<!--ja-->
表の `x`{.Agda} での完全性 `cmp`{.Agda} を `x`{.Agda} の前者 `yS`{.Agda} に適用すると、`yS`{.Agda} の項目が得られる。要素 `yS`{.Agda} は `CS.S`{.Agda} の要素としての `y`{.Agda} であり、`ry`{.Agda} は、`R-in`{.Agda} により、`R`{.Agda} が `yS`{.Agda} と `xS`{.Agda} について成り立つことを述べる。
<!--/-->

```agda
        read : Σ[ y ∶ S ] ((y ∈ᵗ x) × (y ∈ᵗ M) × (C.π y ≡ w)) → w ∈ᵗ v .fst
        read (y , (y∈x , y∈M , e)) = rec♯ ((w ∈ v .fst) .fst) ((w ∈ v .fst) .snd) inner (cmp yS ry)
          where
```

<!--en-->
The set `yS`{.Agda} is `y`{.Agda} packaged by `up`{.Agda}, and `ry`{.Agda} is the proof that `R`{.Agda} holds of `yS`{.Agda} and `xS`{.Agda}, built by `R-in`{.Agda} from `y∈M`{.Agda}, `x∈M`{.Agda} and `y∈x`{.Agda}.
<!--zh-->
集合 `yS`{.Agda} 是经 `up`{.Agda} 包装的 `y`{.Agda}，而 `ry`{.Agda} 是 `R`{.Agda} 对 `yS`{.Agda} 与 `xS`{.Agda} 成立的证明，由 `R-in`{.Agda} 从 `y∈M`{.Agda}、`x∈M`{.Agda} 与 `y∈x`{.Agda} 构造。
<!--ja-->
集合 `yS`{.Agda} は `up`{.Agda} で包んだ `y`{.Agda} であり、`ry`{.Agda} は、`R`{.Agda} が `yS`{.Agda} と `xS`{.Agda} について成り立つことの証明で、`R-in`{.Agda} が `y∈M`{.Agda}、`x∈M`{.Agda}、`y∈x`{.Agda} から作る。
<!--/-->

```agda
          yS : CS.S
          yS = up y y∈M
          ry : Holds R yS xS
          ry = R-in yS xS y∈M x∈M y∈x
```

<!--en-->
The function `inner`{.Agda} receives the entry: a set `u`{.Agda} and the fact `fu`{.Agda} that `F`{.Agda} holds of `yS`{.Agda} and `u`{.Agda}. By `val`{.Agda}, the entry `u`{.Agda} belongs to `v`{.Agda}, because `yS`{.Agda} is a predecessor of `x`{.Agda} at which `u`{.Agda} is recorded. It remains to identify `u`{.Agda} with `w`{.Agda}: the equation `eu`{.Agda} below gives `u ≡ π y`{.Agda} and `e`{.Agda} gives `π y ≡ w`{.Agda}, so the composite `eu ∙ e`{.Agda} transports membership in `v`{.Agda} from `u`{.Agda} to `w`{.Agda}.
<!--zh-->
函数 `inner`{.Agda} 接收这个条目：集合 `u`{.Agda}，以及 `F`{.Agda} 对 `yS`{.Agda} 与 `u`{.Agda} 成立的事实 `fu`{.Agda}。由 `val`{.Agda}，条目 `u`{.Agda} 属于 `v`{.Agda}，因为 `yS`{.Agda} 是 `x`{.Agda} 的前驱，且 `u`{.Agda} 记录在 `yS`{.Agda} 处。余下要把 `u`{.Agda} 与 `w`{.Agda} 等同：下面的等式 `eu`{.Agda} 给出 `u ≡ π y`{.Agda}，`e`{.Agda} 给出 `π y ≡ w`{.Agda}，所以复合 `eu ∙ e`{.Agda} 把属于 `v`{.Agda} 的陈述从 `u`{.Agda} 传输到 `w`{.Agda}。
<!--ja-->
関数 `inner`{.Agda} は項目を受け取る。集合 `u`{.Agda} と、`F`{.Agda} が `yS`{.Agda} と `u`{.Agda} について成り立つという事実 `fu`{.Agda} である。`val`{.Agda} により、項目 `u`{.Agda} は `v`{.Agda} に属する。`yS`{.Agda} が `x`{.Agda} の前者であり、そこで `u`{.Agda} が記録されているからである。残るのは `u`{.Agda} と `w`{.Agda} の同一視であり、下の等式 `eu`{.Agda} が `u ≡ π y`{.Agda} を、`e`{.Agda} が `π y ≡ w`{.Agda} を与えるので、合成 `eu ∙ e`{.Agda} が `v`{.Agda} への所属を `u`{.Agda} から `w`{.Agda} へ輸送する。
<!--/-->

```agda
          inner : Σ[ u ∶ CS.S ] Holds F yS u → w ∈ᵗ v .fst
          inner (u , fu) =
            subst (λ t → t ∈ᵗ v .fst) (eu ∙ e) (val u .snd ∣ yS , (ry , fu) ∣♯)
```

<!--en-->
The equation `eu`{.Agda} is the induction hypothesis at `y`{.Agda}, a member of `x`{.Agda}. The table is correct at its entry `fu`{.Agda}, which gives the completeness and the value at `yS`{.Agda} that the hypothesis asks for.
<!--zh-->
等式 `eu`{.Agda} 是 `x`{.Agda} 的成员 `y`{.Agda} 处的归纳假设。表在条目 `fu`{.Agda} 处是正确的，这给出归纳假设所要求的、在 `yS`{.Agda} 处的完整性与取值。
<!--ja-->
等式 `eu`{.Agda} は、`x`{.Agda} の要素 `y`{.Agda} での帰納法の仮定である。表は項目 `fu`{.Agda} で正しいので、仮定が求める `yS`{.Agda} での完全性と値が得られる。
<!--/-->

```agda
            where
            eu : u .fst ≡ C.π y
            eu = IH y y∈x (yS .snd) y∈M u (hc yS u fu .fst) (hc yS u fu .snd)
```

<!--en-->
**Lemma** (`value-val`{.Agda}) The same statement for an element `x`{.Agda} of `CS.S`{.Agda}, in the form in which it is used below: if `F`{.Agda} is a correct table, `x`{.Agda} belongs to `M`{.Agda}, `F`{.Agda} is complete at `x`{.Agda} and `v`{.Agda} is its value there, then the underlying set of `v`{.Agda} is `π (x .fst)`{.Agda}. It is `value-val′`{.Agda} at the underlying set of `x`{.Agda}, with the constructibility proof `x .snd`{.Agda}.
<!--zh-->
**引理** (`value-val`{.Agda}) 对 `CS.S`{.Agda} 的元素 `x`{.Agda}，下面使用的是如下形式的同一陈述：若 `F`{.Agda} 是正确的表，`x`{.Agda} 属于 `M`{.Agda}，`F`{.Agda} 在 `x`{.Agda} 处完整，且 `v`{.Agda} 是它在那里的取值，则 `v`{.Agda} 的底层集合是 `π (x .fst)`{.Agda}。它就是 `value-val′`{.Agda} 在 `x`{.Agda} 的底层集合上的实例，可构造性证明取 `x .snd`{.Agda}。
<!--ja-->
**補題** (`value-val`{.Agda}) `CS.S`{.Agda} の要素 `x`{.Agda} についての同じ主張を、以下で使う形で述べる。`F`{.Agda} が正しい表で、`x`{.Agda} が `M`{.Agda} に属し、`F`{.Agda} が `x`{.Agda} で完全で、`v`{.Agda} がそこでの値なら、`v`{.Agda} の基礎となる集合は `π (x .fst)`{.Agda} である。これは `x`{.Agda} の基礎となる集合での `value-val′`{.Agda} であり、構成可能性の証明は `x .snd`{.Agda} である。
<!--/-->

```agda
  value-val : (F : CS.S) → Correct F R → (x : CS.S) → x .fst ∈ᵗ M → (v : CS.S)
            → Complete F R x → ValueIs F R x v → v .fst ≡ C.π (x .fst)
  value-val F hc x = value-val′ F hc (x .fst) (x .snd)
```

<!--en-->
**Lemma** (`piFo-val`{.Agda}) The formula `piFo`{.Agda} is single-valued over `M`{.Agda}, and its value is the collapse: if `q`{.Agda} belongs to `M`{.Agda} and the environment `v ∷ q ∷ []`{.Agda} satisfies `piFo`{.Agda}, then the underlying set of `v`{.Agda} is `π (q .fst)`{.Agda}.
<!--zh-->
**引理** (`piFo-val`{.Agda}) 公式 `piFo`{.Agda} 在 `M`{.Agda} 上是单值的，且它的值就是塌缩：若 `q`{.Agda} 属于 `M`{.Agda}，且环境 `v ∷ q ∷ []`{.Agda} 满足 `piFo`{.Agda}，则 `v`{.Agda} 的底层集合是 `π (q .fst)`{.Agda}。
<!--ja-->
**補題** (`piFo-val`{.Agda}) 論理式 `piFo`{.Agda} は `M`{.Agda} の上で一価であり、その値は崩壊である。`q`{.Agda} が `M`{.Agda} に属し、環境 `v ∷ q ∷ []`{.Agda} が `piFo`{.Agda} を充足するなら、`v`{.Agda} の基礎となる集合は `π (q .fst)`{.Agda} である。
<!--/-->

```agda
  piFo-val : (q : CS.S) → q .fst ∈ᵗ M → (v : CS.S) → ⟨ (v ∷ q ∷ []) ⊨ piFo ⟩♯
           → v .fst ≡ C.π (q .fst)
```

<!--en-->
**Proof** The goal is an equation in `V♯`{.Agda}, hence null by `nullPath`{.Agda}, so `rec♯`{.Agda} opens the table that `piFo-out`{.Agda} provides, and `value-val`{.Agda} applies to it.
<!--zh-->
**证明** 目标是 `V♯`{.Agda} 中的等式，由 `nullPath`{.Agda} 它是零化命题，所以 `rec♯`{.Agda} 打开 `piFo-out`{.Agda} 提供的表，再对它应用 `value-val`{.Agda}。
<!--ja-->
**証明** 目標は `V♯`{.Agda} の等式であり、`nullPath`{.Agda} により零化命題なので、`rec♯`{.Agda} が `piFo-out`{.Agda} の与える表を開き、それに `value-val`{.Agda} を適用する。
<!--/-->

```agda
  piFo-val q mq v h = rec♯ ((v .fst ≡ C.π (q .fst)) , trunc (v .fst) (C.π (q .fst)))
    (nullPath (v .fst) (C.π (q .fst)))
    (λ { (F , (hc , (hm , hv))) → value-val F hc q mq v hm hv })
    (piFo-out v q h)
```

<!--en-->
### Slices of `M`{.Agda}

The tables built below are indexed by a slice of `M`{.Agda}: the elements of `M`{.Agda} that belong to a given constructible set `K`{.Agda}. The slice must itself be an element of `L`, so that it can serve as the domain of an internal recursion, and separation provides it. The module `Cut`{.Agda} fixes `K`{.Agda}.
<!--zh-->
### `M`{.Agda} 的切片

下面构造的表以 `M`{.Agda} 的切片为索引：切片由 `M`{.Agda} 中属于给定可构造集合 `K`{.Agda} 的元素组成。切片本身必须是 `L` 的元素，才能充当内部递归的论域，而分离提供了这一点。模块 `Cut`{.Agda} 固定 `K`{.Agda}。
<!--ja-->
### `M`{.Agda} のスライス

以下で作る表は `M`{.Agda} のスライスで添字づけられる。スライスとは、`M`{.Agda} の要素のうち、与えられた構成可能集合 `K`{.Agda} に属するものである。スライス自身が `L` の要素でなければ内部の再帰の論域になれないが、分出がそれを与える。モジュール `Cut`{.Agda} は `K`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Cut (K : CS.S) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`cutFo`{.Agda}) The cutting formula has one free variable and says that it belongs to the constant `K`{.Agda}.
<!--zh-->
**构造** (`cutFo`{.Agda}) 切割公式有一个自由变元，说它属于常元 `K`{.Agda}。
<!--ja-->
**構成** (`cutFo`{.Agda}) 切り出しの論理式は自由変数を一つもち、それが定数 `K`{.Agda} に属することを述べる。
<!--/-->

```agda
    cutFo : Formula CS.S 1
    cutFo = var i0 ∈̇ con K
```

<!--en-->
**Construction** (`cut`{.Agda}) Separation `hasSeparationL`{.Agda} applied to `Mʟ`{.Agda} and `cutFo`{.Agda} returns the slice as an element of `CS.S`{.Agda}. This is separation for a formula of arbitrary complexity, and so it consumes null resizing. The definition and the three facts about it that follow are `opaque`{.Agda}, so later proofs use the slice only through them.
<!--zh-->
**构造** (`cut`{.Agda}) 把分离 `hasSeparationL`{.Agda} 用于 `Mʟ`{.Agda} 与 `cutFo`{.Agda}，就得到切片，它是 `CS.S`{.Agda} 的元素。这是对任意复杂度公式的分离，因而用到零化命题降级。该定义以及随后关于它的三条事实都是 `opaque`{.Agda} 的，所以后面的证明只通过这些事实使用切片。
<!--ja-->
**構成** (`cut`{.Agda}) 分出 `hasSeparationL`{.Agda} を `Mʟ`{.Agda} と `cutFo`{.Agda} に適用すると、スライスが `CS.S`{.Agda} の要素として得られる。これは任意の複雑さの論理式に対する分出であり、したがって零化命題リサイズを使う。この定義と、それについての続く三つの事実は `opaque`{.Agda} であり、以後の証明はスライスをそれらを通してだけ使う。
<!--/-->

```agda
    opaque
      cut : CS.S
      cut = hasSeparationL Mʟ cutFo .fst .fst
```

<!--en-->
**Lemma** (`cut-mem`{.Agda}) An element `y`{.Agda} belongs to the slice exactly when it belongs to `Mʟ`{.Agda} and satisfies the cutting formula. This is the membership specification that separation returns, as an equation of truth values.
<!--zh-->
**引理** (`cut-mem`{.Agda}) 元素 `y`{.Agda} 属于切片，当且仅当它属于 `Mʟ`{.Agda} 且满足切割公式。这是分离返回的成员关系规格，以真值之间的等式给出。
<!--ja-->
**補題** (`cut-mem`{.Agda}) 要素 `y`{.Agda} がスライスに属するのは、`Mʟ`{.Agda} に属し、切り出しの論理式を充足するとき、かつそのときに限る。これは分出が返す所属の仕様であり、真理値の間の等式として与えられる。
<!--/-->

```agda
      cut-mem : (y : CS.S) → (y CS.∈ˢ cut) ≡ ((y CS.∈ˢ Mʟ) ∧̃ ((y ∷ []) ⊨ cutFo))
      cut-mem = hasSeparationL Mʟ cutFo .fst .snd
```

<!--en-->
**Lemma** (`cut-in`{.Agda}) An element of `M`{.Agda} that belongs to `K`{.Agda} belongs to the slice. Satisfaction of the cutting formula at such an element is just the membership in `K`{.Agda}, so the pair of the two memberships is transported along `cut-mem`{.Agda}.
<!--zh-->
**引理** (`cut-in`{.Agda}) `M`{.Agda} 中属于 `K`{.Agda} 的元素属于切片。切割公式在这样的元素处的满足关系恰是属于 `K`{.Agda}，所以把这两个成员关系的对沿 `cut-mem`{.Agda} 传输即可。
<!--ja-->
**補題** (`cut-in`{.Agda}) `M`{.Agda} の要素で `K`{.Agda} に属するものはスライスに属する。そのような要素での切り出しの論理式の充足は `K`{.Agda} への所属にほかならないので、二つの所属の対を `cut-mem`{.Agda} に沿って輸送すればよい。
<!--/-->

```agda
      cut-in : (y : CS.S) → y .fst ∈ᵗ M → y .fst ∈ᵗ K .fst → y .fst ∈ᵗ cut .fst
      cut-in y my yK = subst ⟨_⟩♯ (sym (cut-mem y)) (my , yK)
```

<!--en-->
**Lemma** (`cut-out`{.Agda}) Conversely, an element of the slice belongs to `M`{.Agda} and to `K`{.Agda}, by the same equation read in the other direction.
<!--zh-->
**引理** (`cut-out`{.Agda}) 反过来，切片的元素属于 `M`{.Agda} 且属于 `K`{.Agda}，这是同一条等式反向读取的结果。
<!--ja-->
**補題** (`cut-out`{.Agda}) 逆に、スライスの要素は `M`{.Agda} と `K`{.Agda} に属する。これは同じ等式を逆向きに読んだものである。
<!--/-->

```agda
      cut-out : (y : CS.S) → y .fst ∈ᵗ cut .fst → (y .fst ∈ᵗ M) × (y .fst ∈ᵗ K .fst)
      cut-out y h = subst ⟨_⟩♯ (cut-mem y) h
```

</div>
</details>

<!--en-->
### Goodness at a stage

The induction on stages needs a statement that can be proved at a set `q`{.Agda} from the corresponding statements below it. The statement is about the collapse of `q`{.Agda}: it is constructible, and it satisfies `piFo`{.Agda}. The satisfaction concerns `π q`{.Agda} and `q`{.Agda} as elements of `CS.S`{.Agda}, so the statement is made only for the sets `q`{.Agda} that belong to `M`{.Agda}, and only for those that have appeared at the stage in question.

**Definition** (`Good`{.Agda}) The type `Good δ q`{.Agda} sends the memberships of `q`{.Agda} in `M`{.Agda} and in `Lset δ`{.Agda} to a proof `qL`{.Agda} that `π q`{.Agda} is constructible, together with the following: for every proof `mq`{.Agda} of the membership in `M`{.Agda}, the pair of `π q`{.Agda}, packaged with `qL`{.Agda}, and `up q mq`{.Agda} satisfies `piFo`{.Agda}.
<!--zh-->
### 在某一层处的良好性

沿[层]{.term-ref #stage}的归纳需要这样一个陈述：它在集合 `q`{.Agda} 处的证明可以从其下相应的陈述得出。这个陈述谈论 `q`{.Agda} 的塌缩：它是可构造的，并且满足 `piFo`{.Agda}。满足关系涉及作为 `CS.S`{.Agda} 的元素的 `π q`{.Agda} 与 `q`{.Agda}，所以这个陈述只对属于 `M`{.Agda} 的集合 `q`{.Agda} 作出，而且只针对已在所论[层]{.term-ref #stage}出现的那些集合。

**定义** (`Good`{.Agda}) 类型 `Good δ q`{.Agda} 把 `q`{.Agda} 属于 `M`{.Agda} 与属于 `Lset δ`{.Agda} 的证明，送到 `π q`{.Agda} 可构造的证明 `qL`{.Agda}，并附带如下内容：对 `q`{.Agda} 属于 `M`{.Agda} 的每个证明 `mq`{.Agda}，配上 `qL`{.Agda} 的 `π q`{.Agda} 与 `up q mq`{.Agda} 的对满足 `piFo`{.Agda}。
<!--ja-->
### 段階での良好性

段階に沿った帰納法には、集合 `q`{.Agda} での証明が、その下にある対応する主張から得られるような主張が要る。この主張は `q`{.Agda} の崩壊についてのもので、崩壊は構成可能であり、かつ `piFo`{.Agda} を充足する。充足は `CS.S`{.Agda} の要素としての `π q`{.Agda} と `q`{.Agda} に関わるので、この主張は `M`{.Agda} に属する集合 `q`{.Agda} についてだけ、しかも問題の段階までに現れたものについてだけ述べる。

**定義** (`Good`{.Agda}) 型 `Good δ q`{.Agda} は、`q`{.Agda} が `M`{.Agda} と `Lset δ`{.Agda} に属することから、`π q`{.Agda} が構成可能であることの証明 `qL`{.Agda} を作り、さらに次を伴う。`q`{.Agda} が `M`{.Agda} に属することのどの証明 `mq`{.Agda} についても、`qL`{.Agda} を添えた `π q`{.Agda} と `up q mq`{.Agda} の対が `piFo`{.Agda} を充足する。
<!--/-->

```agda
  Good : S → S → Type (ℓ-suc ℓ)
  Good δ q = q ∈ᵗ M → q ∈ᵗ Lset δ
           → Σ[ qL ∶ ⟨ isL (C.π q) ⟩ ] ((mq : q ∈ᵗ M)
                 → ⟨ ((C.π q , qL) ∷ up q mq ∷ []) ⊨ piFo ⟩♯)
```

<!--en-->
**Fact** (`isPropGood`{.Agda}) Goodness is a proposition. Constructibility of `π q`{.Agda} is a proposition, and so is satisfaction of a formula, which is a truth value; a dependent function into propositions and a dependent pair of propositions are again propositions.
<!--zh-->
**事实** (`isPropGood`{.Agda}) 良好性是命题。`π q`{.Agda} 的可构造性是命题，公式的满足关系是真值，也是命题；以命题为值的依值函数与命题的依值对仍是命题。
<!--ja-->
**事実** (`isPropGood`{.Agda}) 良好性は命題である。`π q`{.Agda} の構成可能性は命題であり、論理式の充足は真理値なので、これも命題である。命題に値をとる依存関数と、命題の依存対は、やはり命題である。
<!--/-->

```agda
  isPropGood : (δ q : S) → isProp (Good δ q)
  isPropGood δ q = isPropΠ2 λ _ _ → isPropΣ ((isL (C.π q)) .snd)
    λ qL → isPropΠ λ mq → (((C.π q , qL) ∷ up q mq ∷ []) ⊨ piFo) .fst .snd
```

<!--en-->
**Lemma** (`nullGood`{.Agda}) Goodness is null. **Proof** Let an irrefutable proposition `P`{.Agda} be given, with a function `f`{.Agda} that proves goodness from each proof of `P`{.Agda}, and fix the hypotheses `mq`{.Agda} and `q∈`{.Agda}. The goal is a dependent pair of a constructibility statement and a family of satisfaction statements, and `nullΣ`{.Agda} reduces it to the nullness of each part.
<!--zh-->
**引理** (`nullGood`{.Agda}) 良好性是零化的。**证明** 给定不可反驳命题 `P`{.Agda}，以及从 `P`{.Agda} 的每个证明得出良好性的函数 `f`{.Agda}，并固定假设 `mq`{.Agda} 与 `q∈`{.Agda}。目标是一个可构造性陈述与一族满足关系陈述的依值对，`nullΣ`{.Agda} 把它归结为各部分的零化性。
<!--ja-->
**補題** (`nullGood`{.Agda}) 良好性は零化命題である。**証明** 反論不能な命題 `P`{.Agda} と、`P`{.Agda} の各証明から良好性を示す関数 `f`{.Agda} が与えられたとし、仮定 `mq`{.Agda} と `q∈`{.Agda} を固定する。目標は構成可能性の主張と充足の主張の族の依存対であり、`nullΣ`{.Agda} がそれを各部分の零化性に帰着させる。
<!--/-->

```agda
  nullGood : (δ q : S) → isNull ℓ (Good δ q , isPropGood δ q)
  nullGood δ q P d f mq q∈ =
```

<!--en-->
The first part is the proposition `isL (π q)`{.Agda}, and the second part is the family of satisfaction statements indexed by the proof `qL`{.Agda}; both are given as arguments of `nullΣ`{.Agda}.
<!--zh-->
第一部分是命题 `isL (π q)`{.Agda}，第二部分是以证明 `qL`{.Agda} 为索引的满足关系陈述族；二者都作为 `nullΣ`{.Agda} 的参数给出。
<!--ja-->
第一の部分は命題 `isL (π q)`{.Agda}、第二の部分は証明 `qL`{.Agda} で添字づけられた充足の主張の族であり、どちらも `nullΣ`{.Agda} の引数として与える。
<!--/-->

```agda
    nullΣ {A = isL (C.π q)}
      {B = λ qL → ((mq' : q ∈ᵗ M) → ⟨ ((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo ⟩♯)
                , isPropΠ λ mq' → (((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo) .fst .snd}
```

<!--en-->
Constructibility is null by `nullIsL`{.Agda}. Satisfaction of a formula is a truth value of `Ω♯⁺ ℓ`{.Agda}, and its second component is the proof of nullness, which is applied under the hypothesis `mq'`{.Agda}. The last line passes the fixed hypotheses to the function `f`{.Agda}.
<!--zh-->
可构造性是零化命题，由 `nullIsL`{.Agda} 得出。公式的满足关系是 `Ω♯⁺ ℓ`{.Agda} 的真值，其第二分量就是零化性的证明，它在假设 `mq'`{.Agda} 之下使用。最后一行把固定的假设交给函数 `f`{.Agda}。
<!--ja-->
構成可能性は `nullIsL`{.Agda} により零化命題である。論理式の充足は `Ω♯⁺ ℓ`{.Agda} の真理値であり、その第二成分が零化性の証明で、仮定 `mq'`{.Agda} の下で使われる。最後の行は、固定した仮定を関数 `f`{.Agda} に渡す。
<!--/-->

```agda
      (nullIsL (C.π q))
      (λ qL P' d' f' mq' → (((C.π q , qL) ∷ up q mq' ∷ []) ⊨ piFo) .snd P' d' (λ p → f' p mq'))
      P d (λ p → f p mq q∈)
```

<!--en-->
### One step of the induction

Fix a stage `δ'`{.Agda}, with a proof `oδ'`{.Agda} that it is an ordinal, and assume goodness at `δ'`{.Agda} for every `q`{.Agda}: for each member of `M`{.Agda} in `Lset δ'`{.Agda}, the collapse is constructible and satisfies `piFo`{.Agda}. The module `Step`{.Agda} gathers these collapse values into one table. It then uses the table to treat every member `q`{.Agda} of `M`{.Agda} all of whose elements lie in `Lset δ'`{.Agda}, the sets that enter at the next stage. Such a `q`{.Agda} need not lie in `Lset δ'`{.Agda} itself, and `M`{.Agda} is not assumed transitive, so the argument cannot use any closure property of `M`{.Agda}; it works argument by argument.
<!--zh-->
### 归纳的一步

固定[层]{.term-ref #stage} `δ'`{.Agda} 以及它是序数的证明 `oδ'`{.Agda}，并对每个 `q`{.Agda} 假设 `δ'`{.Agda} 处的良好性：对 `M`{.Agda} 中属于 `Lset δ'`{.Agda} 的每个元素，塌缩是可构造的，并且满足 `piFo`{.Agda}。模块 `Step`{.Agda} 把这些塌缩值收集成一张表，再用这张表处理 `M`{.Agda} 的每个元素 `q`{.Agda}，只要它的所有元素都落在 `Lset δ'`{.Agda} 内；这样的集合在下一[层]{.term-ref #stage}出现。这样的 `q`{.Agda} 本身未必属于 `Lset δ'`{.Agda}，而且并不假设 `M`{.Agda} 是传递的，所以论证不能使用 `M`{.Agda} 的任何封闭性质，而要逐个自变量地进行。
<!--ja-->
### 帰納法の一歩

段階 `δ'`{.Agda} とそれが順序数であることの証明 `oδ'`{.Agda} を固定し、すべての `q`{.Agda} について `δ'`{.Agda} での良好性を仮定する。すなわち、`M`{.Agda} の要素で `Lset δ'`{.Agda} に属するものそれぞれについて、崩壊が構成可能で `piFo`{.Agda} を充足する。モジュール `Step`{.Agda} は、これらの崩壊値を一つの表に集める。次にその表を使って、`M`{.Agda} の要素 `q`{.Agda} で、その要素がすべて `Lset δ'`{.Agda} に入るものを扱う。そのような集合が次の段階で現れる。このような `q`{.Agda} 自身は `Lset δ'`{.Agda} に属するとは限らず、`M`{.Agda} が推移的であるとも仮定しないので、議論は `M`{.Agda} の閉性に頼れず、引数ごとに進む。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Step (δ' : S) (oδ' : IsOrd δ')
              (IH : (q : S) → Good δ' q) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The slice `Sl`{.Agda} of `M`{.Agda} by the stage consists of the elements of `M`{.Agda} that already lie in `Lset δ'`{.Agda}. The function `LsetS`{.Agda} packages the stage as a constructible set, which `Cut`{.Agda} takes as `K`{.Agda}.
<!--zh-->
`M`{.Agda} 按该[层]{.term-ref #stage}所作的切片 `Sl`{.Agda} 由 `M`{.Agda} 中已在 `Lset δ'`{.Agda} 内的元素组成。函数 `LsetS`{.Agda} 把该[层]{.term-ref #stage}包装成可构造集合，`Cut`{.Agda} 以它为 `K`{.Agda}。
<!--ja-->
段階による `M`{.Agda} のスライス `Sl`{.Agda} は、`M`{.Agda} の要素のうち、すでに `Lset δ'`{.Agda} にあるものからなる。関数 `LsetS`{.Agda} が段階を構成可能集合として包み、`Cut`{.Agda} はそれを `K`{.Agda} とする。
<!--/-->

```agda
    module Sl = Cut (LsetS δ' oδ') using ( cut; cut-in; cut-out )
```

<!--en-->
**Lemma** (`Lδ'-trans`{.Agda}) The stage `Lset δ'`{.Agda} is transitive: a member `y`{.Agda} of an element `x`{.Agda} of the stage is again in the stage. This is `Lset-trans`{.Agda} at `δ'`{.Agda}, and it is what makes the slice closed in the sense defined below.
<!--zh-->
**引理** (`Lδ'-trans`{.Agda}) [层]{.term-ref #stage} `Lset δ'`{.Agda} 是传递的：该[层]{.term-ref #stage}的元素 `x`{.Agda} 的成员 `y`{.Agda} 仍在该[层]{.term-ref #stage}中。这就是 `Lset-trans`{.Agda} 在 `δ'`{.Agda} 处的实例，下面定义的切片的封闭性靠的就是它。
<!--ja-->
**補題** (`Lδ'-trans`{.Agda}) 段階 `Lset δ'`{.Agda} は推移的である。段階の要素 `x`{.Agda} の要素 `y`{.Agda} は、やはり段階に属する。これは `Lset-trans`{.Agda} の `δ'`{.Agda} での場合であり、下で定義するスライスの閉性はこれによる。
<!--/-->

```agda
    Lδ'-trans : {x y : S} → y ∈ᵗ x → x ∈ᵗ Lset δ' → y ∈ᵗ Lset δ'
    Lδ'-trans {x} {y} = Lset-trans δ' {x = x} {y = y}
```

<!--en-->
**Construction** (`πʟ`{.Agda}) An element `y`{.Agda} of the slice belongs to `M`{.Agda} and to `Lset δ'`{.Agda}, by `cut-out`{.Agda}. The hypothesis `IH`{.Agda} then says that `π y`{.Agda} is constructible, and `πʟ y hy`{.Agda} is `π y`{.Agda} packaged with that proof, an element of `CS.S`{.Agda}.
<!--zh-->
**构造** (`πʟ`{.Agda}) 切片的元素 `y`{.Agda} 由 `cut-out`{.Agda} 属于 `M`{.Agda} 且属于 `Lset δ'`{.Agda}。于是假设 `IH`{.Agda} 说 `π y`{.Agda} 是可构造的，`πʟ y hy`{.Agda} 就是配上这个证明的 `π y`{.Agda}，是 `CS.S`{.Agda} 的元素。
<!--ja-->
**構成** (`πʟ`{.Agda}) スライスの要素 `y`{.Agda} は、`cut-out`{.Agda} により `M`{.Agda} と `Lset δ'`{.Agda} に属する。すると仮定 `IH`{.Agda} は `π y`{.Agda} が構成可能であることを述べ、`πʟ y hy`{.Agda} はその証明を添えた `π y`{.Agda}、すなわち `CS.S`{.Agda} の要素である。
<!--/-->

```agda
    πʟ : (y : CS.S) → y .fst ∈ᵗ Sl.cut .fst → CS.S
    πʟ y hy = C.π (y .fst) , IH (y .fst) (Sl.cut-out y hy .fst) (Sl.cut-out y hy .snd) .fst
```

<!--en-->
**Lemma** (`πʟ-graph`{.Agda}) The value `πʟ y hy`{.Agda} satisfies `piFo`{.Agda} at `y`{.Agda}. The hypothesis `IH`{.Agda} states this for `up y my`{.Agda}, the same set with another proof of constructibility, and constructibility is a proposition, so `L≡ refl`{.Agda} identifies the two.
<!--zh-->
**引理** (`πʟ-graph`{.Agda}) 值 `πʟ y hy`{.Agda} 在 `y`{.Agda} 处满足 `piFo`{.Agda}。假设 `IH`{.Agda} 对 `up y my`{.Agda} 陈述了这一点，后者是同一个集合配上另一个可构造性证明；可构造性是命题，所以 `L≡ refl`{.Agda} 把二者等同。
<!--ja-->
**補題** (`πʟ-graph`{.Agda}) 値 `πʟ y hy`{.Agda} は `y`{.Agda} で `piFo`{.Agda} を充足する。仮定 `IH`{.Agda} はこれを `up y my`{.Agda}、すなわち構成可能性の別の証明を添えた同じ集合について述べており、構成可能性は命題なので、`L≡ refl`{.Agda} が二つを同一視する。
<!--/-->

```agda
    πʟ-graph : (y : CS.S) (hy : y .fst ∈ᵗ Sl.cut .fst)
             → ⟨ (πʟ y hy ∷ y ∷ []) ⊨ piFo ⟩♯
```

<!--en-->
**Proof** The statement of `IH`{.Agda} is transported along that identification of `up y my`{.Agda} with `y`{.Agda}.
<!--zh-->
**证明** 把 `IH`{.Agda} 的陈述沿 `up y my`{.Agda} 与 `y`{.Agda} 的这一等同传输。
<!--ja-->
**証明** `IH`{.Agda} の主張を、`up y my`{.Agda} と `y`{.Agda} のこの同一視に沿って輸送する。
<!--/-->

```agda
    πʟ-graph y hy =
      subst (λ y' → ⟨ (πʟ y hy ∷ y' ∷ []) ⊨ piFo ⟩♯) (L≡ refl)
        (IH (y .fst) my (Sl.cut-out y hy .snd) .snd my)
```

<!--en-->
The membership `my`{.Agda} of `y`{.Agda} in `M`{.Agda} is the first component of `cut-out`{.Agda}.
<!--zh-->
`y`{.Agda} 属于 `M`{.Agda} 的成员关系 `my`{.Agda} 是 `cut-out`{.Agda} 的第一个分量。
<!--ja-->
`y`{.Agda} が `M`{.Agda} に属すること `my`{.Agda} は、`cut-out`{.Agda} の第一成分である。
<!--/-->

```agda
      where
      my : y .fst ∈ᵗ M
      my = Sl.cut-out y hy .fst
```

<!--en-->
**Construction** (`Rπ`{.Agda}) The collapse values over the slice form an internal recursion, in the sense of the chapter on recursions: the domain is the slice, and the graph is `piFo`{.Agda}.
<!--zh-->
**构造** (`Rπ`{.Agda}) 切片上的塌缩值构成一个内部递归，即递归那一章所说的递归：论域是切片，图是 `piFo`{.Agda}。
<!--ja-->
**構成** (`Rπ`{.Agda}) スライス上の崩壊値は、再帰の章の意味での内部の再帰をなす。論域はスライスで、グラフは `piFo`{.Agda} である。
<!--/-->

```agda
    private
      Rπ : Recursion
      Rπ = record
        { dom = Sl.cut ; graph = piFo
```

<!--en-->
Functionality asks for exactly one value at each index of the domain. The centre is `πʟ y hy`{.Agda} with its proof `πʟ-graph y hy`{.Agda}. Any other value `v`{.Agda} satisfying `piFo`{.Agda} at `y`{.Agda} has the underlying set `π y`{.Agda} by `piFo-val`{.Agda}, so it equals the centre; the remaining component is a proof of a proposition, and `Σ≡Prop`{.Agda} lifts the equality of underlying sets to an equality of pairs.
<!--zh-->
函数性要求在论域的每个索引上恰有一个值。中心是 `πʟ y hy`{.Agda} 及其证明 `πʟ-graph y hy`{.Agda}。在 `y`{.Agda} 处满足 `piFo`{.Agda} 的任何其他值 `v`{.Agda}，其底层集合由 `piFo-val`{.Agda} 是 `π y`{.Agda}，所以它等于中心；其余分量是命题的证明，`Σ≡Prop`{.Agda} 把底层集合的等式提升为对的等式。
<!--ja-->
関数性は、論域の各添字でちょうど一つの値があることを求める。中心は `πʟ y hy`{.Agda} とその証明 `πʟ-graph y hy`{.Agda} である。`y`{.Agda} で `piFo`{.Agda} を充足する他の値 `v`{.Agda} は、`piFo-val`{.Agda} により基礎となる集合が `π y`{.Agda} なので中心に等しい。残りの成分は命題の証明であり、`Σ≡Prop`{.Agda} が基礎となる集合の等式を対の等式に持ち上げる。
<!--/-->

```agda
        ; funct = λ y hy → (πʟ y hy , πʟ-graph y hy)
          , λ { (v , h) → Σ≡Prop (λ w → ((w ∷ y ∷ []) ⊨ piFo) .fst .snd)
              (sym (L≡ (piFo-val y (Sl.cut-out y hy .fst) v h))) } }
```

<!--en-->
The graph of a recursion, the set of ordered pairs of an index with its value, is built by the chapter on the graphs of recursions. We use its set `F`{.Agda}, the rule `F-in`{.Agda} that the pair of an index of the domain with its value belongs to `F`{.Agda}, and `pair-out`{.Agda}, which recovers the coordinates of a pair of `F`{.Agda}.
<!--zh-->
递归的图，即索引与其取值的有序对所成的集合，由讲递归之图的那一章构造。我们用到它的集合 `F`{.Agda}、规则 `F-in`{.Agda} (论域的索引与其取值的有序对属于 `F`{.Agda})，以及 `pair-out`{.Agda} (它从 `F`{.Agda} 的一个有序对恢复出两个坐标)。
<!--ja-->
再帰のグラフ、すなわち添字とその値の順序対の集合は、再帰のグラフの章が作る。その集合 `F`{.Agda}、論域の添字とその値の順序対が `F`{.Agda} に属するという規則 `F-in`{.Agda}、そして `F`{.Agda} の順序対から二つの座標を復元する `pair-out`{.Agda} を使う。
<!--/-->

```agda
    private module T = RecursionGraph Rπ using ( F; F-in; pair-out )
```

<!--en-->
**Construction** (`Tab`{.Agda}) The table `Tab`{.Agda} is the set `F`{.Agda} of the recursion `Rπ`{.Agda}. By `Tab-in`{.Agda}, it records the value `πʟ y hy`{.Agda} at each element `y`{.Agda} of the slice.
<!--zh-->
**构造** (`Tab`{.Agda}) 表 `Tab`{.Agda} 是递归 `Rπ`{.Agda} 的集合 `F`{.Agda}。由 `Tab-in`{.Agda}，它在切片的每个元素 `y`{.Agda} 处记录值 `πʟ y hy`{.Agda}。
<!--ja-->
**構成** (`Tab`{.Agda}) 表 `Tab`{.Agda} は再帰 `Rπ`{.Agda} の集合 `F`{.Agda} である。`Tab-in`{.Agda} により、スライスの各要素 `y`{.Agda} で値 `πʟ y hy`{.Agda} を記録する。
<!--/-->

```agda
    Tab : CS.S
    Tab = T.F

    Tab-in : (y : CS.S) (hy : y .fst ∈ᵗ Sl.cut .fst) → Holds Tab y (πʟ y hy)
    Tab-in = T.F-in
```

<!--en-->
**Lemma** (`Tab-pair`{.Agda}) Conversely, if the table records `v`{.Agda} at `x`{.Agda}, then `x`{.Agda} belongs to the slice and the underlying set of `v`{.Agda} is the collapse `π (x .fst)`{.Agda}. This is the rule `pair-out`{.Agda}.
<!--zh-->
**引理** (`Tab-pair`{.Agda}) 反过来，若表在 `x`{.Agda} 处记录 `v`{.Agda}，则 `x`{.Agda} 属于切片，且 `v`{.Agda} 的底层集合是塌缩 `π (x .fst)`{.Agda}。这就是规则 `pair-out`{.Agda}。
<!--ja-->
**補題** (`Tab-pair`{.Agda}) 逆に、表が `x`{.Agda} で `v`{.Agda} を記録するなら、`x`{.Agda} はスライスに属し、`v`{.Agda} の基礎となる集合は崩壊 `π (x .fst)`{.Agda} である。これは規則 `pair-out`{.Agda} である。
<!--/-->

```agda
    Tab-pair : (x v : CS.S) → Holds Tab x v
             → (x .fst ∈ᵗ Sl.cut .fst) × (v .fst ≡ C.π (x .fst))
    Tab-pair = T.pair-out
```

<!--en-->
The table needs to be correct and complete at the arguments where it is used, and for that the arguments must not reach outside the slice. **Definition** (`Closed`{.Agda}) An argument `x`{.Agda} is closed when every member of `x`{.Agda} that lies in `M`{.Agda} belongs to the slice. The condition is imposed argument by argument.
<!--zh-->
表在使用它的自变量处必须是正确且完整的，为此这些自变量的成员不能越出切片。**定义** (`Closed`{.Agda}) 当 `x`{.Agda} 的每个属于 `M`{.Agda} 的成员都属于切片时，自变量 `x`{.Agda} 是封闭的。这一条件是逐个自变量地施加的。
<!--ja-->
表は、使われる引数で正しく完全でなければならず、そのためには引数の要素がスライスの外に出てはならない。**定義** (`Closed`{.Agda}) 引数 `x`{.Agda} が閉じているとは、`x`{.Agda} の要素で `M`{.Agda} に属するものがすべてスライスに属することである。この条件は引数ごとに課される。
<!--/-->

```agda
    Closed : CS.S → Type (ℓ-suc ℓ)
    Closed x = (y : S) (y∈x : y ∈ᵗ x .fst) (y∈M : y ∈ᵗ M)
             → y ∈ᵗ Sl.cut .fst
```

<!--en-->
**Lemma** (`slice-closed`{.Agda}) Every element `x`{.Agda} of the slice is closed. A member `y`{.Agda} of `x`{.Agda} that lies in `M`{.Agda} also lies in `Lset δ'`{.Agda}, by the transitivity `Lδ'-trans`{.Agda}, because `x`{.Agda} does; so `cut-in`{.Agda} puts it in the slice.
<!--zh-->
**引理** (`slice-closed`{.Agda}) 切片的每个元素 `x`{.Agda} 都是封闭的。`x`{.Agda} 的属于 `M`{.Agda} 的成员 `y`{.Agda} 也属于 `Lset δ'`{.Agda}，这由传递性 `Lδ'-trans`{.Agda} 得出，因为 `x`{.Agda} 属于它；于是 `cut-in`{.Agda} 把 `y`{.Agda} 放进切片。
<!--ja-->
**補題** (`slice-closed`{.Agda}) スライスのすべての要素 `x`{.Agda} は閉じている。`x`{.Agda} の要素 `y`{.Agda} で `M`{.Agda} に属するものは、`x`{.Agda} が `Lset δ'`{.Agda} に属するので、推移性 `Lδ'-trans`{.Agda} により `Lset δ'`{.Agda} にも属し、`cut-in`{.Agda} がそれをスライスに入れる。
<!--/-->

```agda
    slice-closed : (x : CS.S) → x .fst ∈ᵗ Sl.cut .fst → Closed x
    slice-closed x hx y y∈x y∈M =
      Sl.cut-in (up y y∈M) y∈M (Lδ'-trans {x = x .fst} {y = y} y∈x (Sl.cut-out x hx .snd))
```

<!--en-->
**Lemma** (`complete-of`{.Agda}) The table is complete at every closed argument `x`{.Agda}: each predecessor of `x`{.Agda} under `R`{.Agda} has a recorded value. **Proof** A predecessor `y`{.Agda} comes with `ry`{.Agda}, the fact that `R`{.Agda} holds of `y`{.Agda} and `x`{.Agda}. The entry is the pair of `y`{.Agda} with its collapse, which `Tab-in`{.Agda} provides once `y`{.Agda} is shown to lie in the slice.
<!--zh-->
**引理** (`complete-of`{.Agda}) 表在每个封闭的自变量 `x`{.Agda} 处都是完整的：`x`{.Agda} 在 `R`{.Agda} 下的每个前驱都有记录的取值。**证明** 前驱 `y`{.Agda} 带有 `ry`{.Agda}，即 `R`{.Agda} 对 `y`{.Agda} 与 `x`{.Agda} 成立的事实。条目是 `y`{.Agda} 与它的塌缩的对，只要证明 `y`{.Agda} 在切片中，`Tab-in`{.Agda} 就提供它。
<!--ja-->
**補題** (`complete-of`{.Agda}) 表は、閉じたすべての引数 `x`{.Agda} で完全である。`x`{.Agda} の `R`{.Agda} に関する各前者が記録された値をもつ。**証明** 前者 `y`{.Agda} には `ry`{.Agda}、すなわち `R`{.Agda} が `y`{.Agda} と `x`{.Agda} について成り立つという事実が付く。項目は `y`{.Agda} とその崩壊の対であり、`y`{.Agda} がスライスにあることを示せば `Tab-in`{.Agda} がそれを与える。
<!--/-->

```agda
    complete-of : (x : CS.S) → Closed x → Complete Tab R x
    complete-of x cl y ry = ∣ πʟ y' hy' , Tab-in y' hy' ∣♯
```

<!--en-->
The relation fact `ry`{.Agda} is read by `R-out`{.Agda} into the three facts about `y`{.Agda} and `x`{.Agda}.
<!--zh-->
关系事实 `ry`{.Agda} 由 `R-out`{.Agda} 读成关于 `y`{.Agda} 与 `x`{.Agda} 的三条事实。
<!--ja-->
関係の事実 `ry`{.Agda} は `R-out`{.Agda} によって、`y`{.Agda} と `x`{.Agda} についての三つの事実に読まれる。
<!--/-->

```agda
      where
      ro : (y .fst ∈ᵗ M) × (x .fst ∈ᵗ M) × (y .fst ∈ᵗ x .fst)
      ro = R-out y x ry
```

<!--en-->
The predecessor `y`{.Agda} is packaged as the element `y'`{.Agda} of `CS.S`{.Agda} by `up`{.Agda}. Closedness of `x`{.Agda}, applied to the membership of `y`{.Agda} in `x`{.Agda} and in `M`{.Agda}, puts `y'`{.Agda} in the slice.
<!--zh-->
前驱 `y`{.Agda} 经 `up`{.Agda} 包装成 `CS.S`{.Agda} 的元素 `y'`{.Agda}。把 `x`{.Agda} 的封闭性用于 `y`{.Agda} 属于 `x`{.Agda} 与属于 `M`{.Agda}，就把 `y'`{.Agda} 放进切片。
<!--ja-->
前者 `y`{.Agda} は `up`{.Agda} によって `CS.S`{.Agda} の要素 `y'`{.Agda} として包まれる。`x`{.Agda} の閉性を、`y`{.Agda} が `x`{.Agda} と `M`{.Agda} に属することに適用すると、`y'`{.Agda} がスライスに入る。
<!--/-->

```agda
      y' : CS.S
      y' = up (y .fst) (ro .fst)
      hy' : y' .fst ∈ᵗ Sl.cut .fst
      hy' = cl (y .fst) (ro .snd .snd) (ro .fst)
```

<!--en-->
**Lemma** (`valueIs-of`{.Agda}) At a closed argument `x`{.Agda} of `M`{.Agda}, the table has the collapse as its value: if `v`{.Agda} is a set whose underlying set is `π (x .fst)`{.Agda}, then `ValueIs Tab R x v`{.Agda}. This says that the members of `v`{.Agda} are exactly the values recorded at the predecessors of `x`{.Agda}, and the two directions are proved separately.
<!--zh-->
**引理** (`valueIs-of`{.Agda}) 在 `M`{.Agda} 的封闭自变量 `x`{.Agda} 处，表以塌缩为取值：若集合 `v`{.Agda} 的底层集合是 `π (x .fst)`{.Agda}，则 `ValueIs Tab R x v`{.Agda}。这说明 `v`{.Agda} 的成员恰是 `x`{.Agda} 的各前驱处所记录的值，两个方向分别证明。
<!--ja-->
**補題** (`valueIs-of`{.Agda}) `M`{.Agda} の閉じた引数 `x`{.Agda} で、表は崩壊を値としてもつ。集合 `v`{.Agda} の基礎となる集合が `π (x .fst)`{.Agda} なら、`ValueIs Tab R x v`{.Agda} が成り立つ。これは、`v`{.Agda} の要素がちょうど `x`{.Agda} の前者で記録された値であることを述べ、二つの向きは別々に証明する。
<!--/-->

```agda
    valueIs-of : (x : CS.S) → x .fst ∈ᵗ M → Closed x → (v : CS.S) → v .fst ≡ C.π (x .fst)
               → ValueIs Tab R x v
    valueIs-of x mx cl v ev w = fwd , bwd
      where
```

<!--en-->
For `fwd`{.Agda}, a member `w`{.Agda} of `v`{.Agda} is a member of `π (x .fst)`{.Agda}, so `π-mem-out`{.Agda} gives, in the sense of a sheaf existential, a member `y`{.Agda} of `x`{.Agda} in `M`{.Agda} whose collapse is `w`{.Agda}. The conclusion is again an existential of the same kind, so `map♯`{.Agda} applies a function `read`{.Agda} to the witness.
<!--zh-->
先看 `fwd`{.Agda}。`v`{.Agda} 的成员 `w`{.Agda} 是 `π (x .fst)`{.Agda} 的成员，所以 `π-mem-out`{.Agda} 在层化存在量化的意义下给出 `x`{.Agda} 的一个属于 `M`{.Agda} 的成员 `y`{.Agda}，它的塌缩是 `w`{.Agda}。结论仍是同一类存在量化，所以 `map♯`{.Agda} 把函数 `read`{.Agda} 用于见证。
<!--ja-->
`fwd`{.Agda} では、`v`{.Agda} の要素 `w`{.Agda} は `π (x .fst)`{.Agda} の要素なので、`π-mem-out`{.Agda} が、層化存在量化の意味で、`x`{.Agda} の要素 `y`{.Agda} で `M`{.Agda} に属し崩壊が `w`{.Agda} であるものを与える。結論も同じ種類の存在量化なので、`map♯`{.Agda} が関数 `read`{.Agda} を証人に適用する。
<!--/-->

```agda
      fwd : w .fst ∈ᵗ v .fst → Src Tab R x w
      fwd w∈ = map♯ read (π-mem-out (x .fst) (w .fst) (subst (λ t → w .fst ∈ᵗ t) ev w∈))
        where
```

<!--en-->
The function `read`{.Agda} takes such a member `y`{.Agda} of `x`{.Agda} to a predecessor of `x`{.Agda} at which the table records `w`{.Agda}.
<!--zh-->
函数 `read`{.Agda} 把 `x`{.Agda} 的这样一个成员 `y`{.Agda} 送到 `x`{.Agda} 的一个前驱，表在该前驱处记录 `w`{.Agda}。
<!--ja-->
関数 `read`{.Agda} は、`x`{.Agda} のそのような要素 `y`{.Agda} を、表が `w`{.Agda} を記録する `x`{.Agda} の前者へ送る。
<!--/-->

```agda
        read : Σ[ y ∶ S ] ((y ∈ᵗ x .fst) × (y ∈ᵗ M) × (C.π y ≡ w .fst))
             → Σ[ y ∶ CS.S ] (Holds R y x × Holds Tab y w)
```

<!--en-->
The predecessor is `up y y∈M`{.Agda}. That `R`{.Agda} holds of it and `x`{.Agda} is `R-in`{.Agda}. The entry is `Tab-in`{.Agda}, which applies because closedness of `x`{.Agda} puts `y`{.Agda} in the slice, and it records the collapse `π y`{.Agda}, which is `w`{.Agda} by the equation `e`{.Agda}.
<!--zh-->
前驱是 `up y y∈M`{.Agda}。`R`{.Agda} 对它与 `x`{.Agda} 成立，这是 `R-in`{.Agda}。条目由 `Tab-in`{.Agda} 给出，它适用，是因为 `x`{.Agda} 的封闭性把 `y`{.Agda} 放进了切片，它记录的是塌缩 `π y`{.Agda}，而由等式 `e`{.Agda} 它就是 `w`{.Agda}。
<!--ja-->
前者は `up y y∈M`{.Agda} である。`R`{.Agda} がそれと `x`{.Agda} について成り立つことは `R-in`{.Agda} による。項目は `Tab-in`{.Agda} が与え、`x`{.Agda} の閉性が `y`{.Agda} をスライスに入れるのでこれが適用できる。それが記録するのは崩壊 `π y`{.Agda} であり、等式 `e`{.Agda} によりそれは `w`{.Agda} である。
<!--/-->

```agda
        read (y , (y∈x , y∈M , e)) = up y y∈M
          , ( R-in (up y y∈M) x y∈M mx y∈x
            , subst (λ t → pr y t ∈ᵗ Tab .fst) e (Tab-in (up y y∈M) (cl y y∈x y∈M)) )
```

<!--en-->
For `bwd`{.Agda}, a source value `w`{.Agda} of the table at `x`{.Agda} comes from a predecessor `y`{.Agda} with `ry`{.Agda} and an entry `ty`{.Agda} of `Tab`{.Agda} at `y`{.Agda}. By `Tab-pair`{.Agda}, `w`{.Agda} is the collapse of `y`{.Agda}, and by `R-out`{.Agda} the element `y`{.Agda} belongs to `x`{.Agda} and to `M`{.Agda}. So `π∈-fwd`{.Agda} places `π y`{.Agda} in `π (x .fst)`{.Agda}, and the two equations, for the entry and for `v`{.Agda}, transport this membership to `w ∈ v`{.Agda}.
<!--zh-->
再看 `bwd`{.Agda}。表在 `x`{.Agda} 处的源值 `w`{.Agda} 来自某个前驱 `y`{.Agda}，带有 `ry`{.Agda} 以及 `Tab`{.Agda} 在 `y`{.Agda} 处的条目 `ty`{.Agda}。由 `Tab-pair`{.Agda}，`w`{.Agda} 是 `y`{.Agda} 的塌缩；由 `R-out`{.Agda}，`y`{.Agda} 属于 `x`{.Agda} 且属于 `M`{.Agda}。于是 `π∈-fwd`{.Agda} 把 `π y`{.Agda} 放进 `π (x .fst)`{.Agda}，而条目与 `v`{.Agda} 的两条等式把这一成员关系传输成 `w ∈ v`{.Agda}。
<!--ja-->
`bwd`{.Agda} では、表の `x`{.Agda} での源の値 `w`{.Agda} は、`ry`{.Agda} をもつ前者 `y`{.Agda} と、`Tab`{.Agda} の `y`{.Agda} での項目 `ty`{.Agda} から来る。`Tab-pair`{.Agda} により `w`{.Agda} は `y`{.Agda} の崩壊であり、`R-out`{.Agda} により `y`{.Agda} は `x`{.Agda} と `M`{.Agda} に属する。そこで `π∈-fwd`{.Agda} が `π y`{.Agda} を `π (x .fst)`{.Agda} に入れ、項目についての等式と `v`{.Agda} についての等式が、この所属を `w ∈ v`{.Agda} へ輸送する。
<!--/-->

```agda
      bwd : Src Tab R x w → w .fst ∈ᵗ v .fst
      bwd = rec♯ ((w .fst ∈ v .fst) .fst) ((w .fst ∈ v .fst) .snd) (λ { (y , (ry , ty)) →
        subst2 (λ s t → s ∈ᵗ t) (sym (Tab-pair y w ty .snd)) (sym ev)
          (C.π∈-fwd (x .fst) (y .fst) (R-out y x ry .snd .snd) (R-out y x ry .fst)) })
```

<!--en-->
**Lemma** (`Tab-correct`{.Agda}) The table is correct. If it records `v`{.Agda} at `x`{.Agda}, then `x`{.Agda} lies in the slice, so `x`{.Agda} belongs to `M`{.Agda} and is closed, and `Tab-pair`{.Agda} says that `v`{.Agda} is the collapse of `x`{.Agda}. Completeness comes from `complete-of`{.Agda} and the value clause from `valueIs-of`{.Agda}.
<!--zh-->
**引理** (`Tab-correct`{.Agda}) 表是正确的。若它在 `x`{.Agda} 处记录 `v`{.Agda}，则 `x`{.Agda} 在切片中，所以 `x`{.Agda} 属于 `M`{.Agda} 且是封闭的，而 `Tab-pair`{.Agda} 说 `v`{.Agda} 是 `x`{.Agda} 的塌缩。完整性来自 `complete-of`{.Agda}，取值条款来自 `valueIs-of`{.Agda}。
<!--ja-->
**補題** (`Tab-correct`{.Agda}) 表は正しい。表が `x`{.Agda} で `v`{.Agda} を記録するなら、`x`{.Agda} はスライスにあるので `M`{.Agda} に属して閉じており、`Tab-pair`{.Agda} は `v`{.Agda} が `x`{.Agda} の崩壊であることを述べる。完全性は `complete-of`{.Agda} から、値の条項は `valueIs-of`{.Agda} から来る。
<!--/-->

```agda
    Tab-correct : Correct Tab R
    Tab-correct x v hxv = complete-of x cl , valueIs-of x mx cl v (Tab-pair x v hxv .snd)
      where
```

<!--en-->
The membership `hx`{.Agda} of `x`{.Agda} in the slice is the first component of `Tab-pair`{.Agda}, and `cut-out`{.Agda} turns it into the membership `mx`{.Agda} in `M`{.Agda}.
<!--zh-->
`x`{.Agda} 属于切片的 `hx`{.Agda} 是 `Tab-pair`{.Agda} 的第一个分量，`cut-out`{.Agda} 再把它变成属于 `M`{.Agda} 的 `mx`{.Agda}。
<!--ja-->
`x`{.Agda} がスライスに属すること `hx`{.Agda} は `Tab-pair`{.Agda} の第一成分であり、`cut-out`{.Agda} がそれを `M`{.Agda} への所属 `mx`{.Agda} に変える。
<!--/-->

```agda
      hx : x .fst ∈ᵗ Sl.cut .fst
      hx = Tab-pair x v hxv .fst
      mx : x .fst ∈ᵗ M
      mx = Sl.cut-out x hx .fst
```

<!--en-->
Closedness `cl`{.Agda} of `x`{.Agda} is `slice-closed`{.Agda}.
<!--zh-->
`x`{.Agda} 的封闭性 `cl`{.Agda} 就是 `slice-closed`{.Agda}。
<!--ja-->
`x`{.Agda} の閉性 `cl`{.Agda} は `slice-closed`{.Agda} である。
<!--/-->

```agda
      cl : Closed x
      cl = slice-closed x hx
```

<!--en-->
The table can now serve a set `q`{.Agda} that is not in the slice. The module `At`{.Agda} fixes a member `q`{.Agda} of `M`{.Agda} with `mq`{.Agda}, all of whose elements lie in `Lset δ'`{.Agda}, which is the hypothesis `q⊆`{.Agda}. It proves two things: the collapse `π q`{.Agda} is constructible, and the pair of `π q`{.Agda} with `q`{.Agda} satisfies `piFo`{.Agda}. The element `qS`{.Agda} is `q`{.Agda} packaged by `up`{.Agda}.
<!--zh-->
现在，表可以用于不在切片中的集合 `q`{.Agda}。模块 `At`{.Agda} 固定 `M`{.Agda} 的一个成员 `q`{.Agda} (以及 `mq`{.Agda})，它的所有元素都落在 `Lset δ'`{.Agda} 内，这就是假设 `q⊆`{.Agda}。它证明两件事：塌缩 `π q`{.Agda} 是可构造的，并且 `π q`{.Agda} 与 `q`{.Agda} 的对满足 `piFo`{.Agda}。元素 `qS`{.Agda} 是经 `up`{.Agda} 包装的 `q`{.Agda}。
<!--ja-->
これで表を、スライスにない集合 `q`{.Agda} のために使える。モジュール `At`{.Agda} は `M`{.Agda} の要素 `q`{.Agda} を `mq`{.Agda} とともに固定し、その要素がすべて `Lset δ'`{.Agda} に属すると仮定する。これが仮定 `q⊆`{.Agda} である。示すことは二つで、崩壊 `π q`{.Agda} が構成可能であること、そして `π q`{.Agda} と `q`{.Agda} の対が `piFo`{.Agda} を充足することである。要素 `qS`{.Agda} は `up`{.Agda} で包んだ `q`{.Agda} である。
<!--/-->

```agda
    module At (q : S) (mq : q ∈ᵗ M) (q⊆ : (y : S) → y ∈ᵗ q → y ∈ᵗ Lset δ') where
      qS : CS.S
      qS = up q mq
```

<!--en-->
**Lemma** (`cl`{.Agda}) The argument `qS`{.Agda} is closed. A member `y`{.Agda} of `q`{.Agda} that lies in `M`{.Agda} lies in `Lset δ'`{.Agda} by `q⊆`{.Agda}, so `cut-in`{.Agda} puts it in the slice. Thus the table `Tab`{.Agda} is complete at `qS`{.Agda}, although `q`{.Agda} itself need not lie in the slice.
<!--zh-->
**引理** (`cl`{.Agda}) 自变量 `qS`{.Agda} 是封闭的。`q`{.Agda} 的属于 `M`{.Agda} 的成员 `y`{.Agda} 由 `q⊆`{.Agda} 属于 `Lset δ'`{.Agda}，所以 `cut-in`{.Agda} 把它放进切片。因此表 `Tab`{.Agda} 在 `qS`{.Agda} 处是完整的，尽管 `q`{.Agda} 本身未必在切片中。
<!--ja-->
**補題** (`cl`{.Agda}) 引数 `qS`{.Agda} は閉じている。`q`{.Agda} の要素 `y`{.Agda} で `M`{.Agda} に属するものは、`q⊆`{.Agda} により `Lset δ'`{.Agda} に属するので、`cut-in`{.Agda} がそれをスライスに入れる。したがって、`q`{.Agda} 自身がスライスにあるとは限らなくても、表 `Tab`{.Agda} は `qS`{.Agda} で完全である。
<!--/-->

```agda
      cl : Closed qS
      cl y y∈q y∈M = Sl.cut-in (up y y∈M) y∈M (q⊆ y y∈q)
```

<!--en-->
To show that `π q`{.Agda} is constructible, we collect its members. The slice `Mq`{.Agda} consists of the elements of `M`{.Agda} that belong to `q`{.Agda}, and a recursion over it with graph `piFo`{.Agda} will gather their collapse values by replacement.
<!--zh-->
为证明 `π q`{.Agda} 是可构造的，我们收集它的成员。切片 `Mq`{.Agda} 由 `M`{.Agda} 中属于 `q`{.Agda} 的元素组成，在它之上以 `piFo`{.Agda} 为图的递归将经替换收集它们的塌缩值。
<!--ja-->
`π q`{.Agda} が構成可能であることを示すため、その要素を集める。スライス `Mq`{.Agda} は `M`{.Agda} の要素のうち `q`{.Agda} に属するものからなり、その上でグラフを `piFo`{.Agda} とする再帰が、置換によって崩壊値を集める。
<!--/-->

```agda
      module Mq = Cut qS using ( cut; cut-in; cut-out )
```

<!--en-->
**Construction** (`valR`{.Agda}) The recursion has the slice `Mq`{.Agda} as domain and `piFo`{.Agda} as graph.
<!--zh-->
**构造** (`valR`{.Agda}) 这个递归以切片 `Mq`{.Agda} 为论域，以 `piFo`{.Agda} 为图。
<!--ja-->
**構成** (`valR`{.Agda}) この再帰は、スライス `Mq`{.Agda} を論域、`piFo`{.Agda} をグラフとする。
<!--/-->

```agda
      private
        valR : Recursion
        valR = record
          { dom   = Mq.cut
          ; graph = piFo
```

<!--en-->
Functionality needs a unique value at each index, but only in the sense of a sheaf existential, since the weaker statement suffices: `mereFunct`{.Agda} turns a merely existing unique value into the contractibility that a recursion asks for. The witness function `wit`{.Agda} supplies the value.
<!--zh-->
函数性需要在每个索引上有唯一的值，但只需层化存在量化意义下的，因为较弱的陈述就够了：`mereFunct`{.Agda} 把仅仅存在的唯一值变成递归所要求的可缩性。见证函数 `wit`{.Agda} 提供这个值。
<!--ja-->
関数性は各添字での一意な値を求めるが、層化存在量化の意味でよい。弱い主張で足りるからである。`mereFunct`{.Agda} は、単に存在するだけの一意な値を、再帰が求める可縮性に変える。証人の関数 `wit`{.Agda} がその値を与える。
<!--/-->

```agda
          ; funct = λ y hy → mereFunct piFo y (wit y hy) }
          where
```

<!--en-->
The statement of `wit`{.Agda} says that, in the sense of a sheaf existential, some `v`{.Agda} satisfies `piFo`{.Agda} at `y`{.Agda} and every `v'`{.Agda} satisfying it is equal to `v`{.Agda}.
<!--zh-->
`wit`{.Agda} 的陈述是：在层化存在量化的意义下，某个 `v`{.Agda} 在 `y`{.Agda} 处满足 `piFo`{.Agda}，并且每个满足它的 `v'`{.Agda} 都等于 `v`{.Agda}。
<!--ja-->
`wit`{.Agda} の主張は次のとおりである。層化存在量化の意味で、ある `v`{.Agda} が `y`{.Agda} で `piFo`{.Agda} を充足し、それを充足するすべての `v'`{.Agda} は `v`{.Agda} に等しい。
<!--/-->

```agda
          wit : (y : CS.S) (hy : y .fst ∈ᵗ Mq.cut .fst)
              → ∥ Σ[ v ∶ CS.S ] (⟨ (v ∷ y ∷ []) ⊨ piFo ⟩♯
                                × ((v' : CS.S) → ⟨ (v' ∷ y ∷ []) ⊨ piFo ⟩♯ → v' ≡ v)) ∥♯[ ℓ ]
```

<!--en-->
The value is `πʟ y hy'`{.Agda}, with `πʟ-graph`{.Agda} for the satisfaction. Uniqueness is `piFo-val`{.Agda}, lifted to equality of elements of `CS.S`{.Agda} by `L≡`{.Agda}.
<!--zh-->
这个值是 `πʟ y hy'`{.Agda}，满足关系由 `πʟ-graph`{.Agda} 给出。唯一性是 `piFo-val`{.Agda}，由 `L≡`{.Agda} 提升为 `CS.S`{.Agda} 的元素之间的等式。
<!--ja-->
値は `πʟ y hy'`{.Agda} で、充足は `πʟ-graph`{.Agda} が与える。一意性は `piFo-val`{.Agda} であり、`L≡`{.Agda} で `CS.S`{.Agda} の要素の等式に持ち上げられる。
<!--/-->

```agda
          wit y hy = ∣ πʟ y hy'
            , ( πʟ-graph y hy'
              , λ v' hv' → L≡ (piFo-val y my v' hv') ) ∣♯
```

<!--en-->
The element `y`{.Agda} of the slice `Mq`{.Agda} belongs to `M`{.Agda} and to `q`{.Agda}. Since `q`{.Agda} lies below `Lset δ'`{.Agda} by `q⊆`{.Agda}, it also belongs to the stage slice `Sl`{.Agda}, which is the membership `hy'`{.Agda} that `πʟ`{.Agda} needs.
<!--zh-->
切片 `Mq`{.Agda} 的元素 `y`{.Agda} 属于 `M`{.Agda} 且属于 `q`{.Agda}。因为 `q⊆`{.Agda} 说 `q`{.Agda} 落在 `Lset δ'`{.Agda} 之下，它也属于层的切片 `Sl`{.Agda}，这就是 `πʟ`{.Agda} 所需的成员关系 `hy'`{.Agda}。
<!--ja-->
スライス `Mq`{.Agda} の要素 `y`{.Agda} は `M`{.Agda} と `q`{.Agda} に属する。`q⊆`{.Agda} により `q`{.Agda} は `Lset δ'`{.Agda} の下にあるので、`y`{.Agda} は段階のスライス `Sl`{.Agda} にも属し、これが `πʟ`{.Agda} の必要とする所属 `hy'`{.Agda} である。
<!--/-->

```agda
            where
            my : y .fst ∈ᵗ M
            my = Mq.cut-out y hy .fst
            hy' : y .fst ∈ᵗ Sl.cut .fst
            hy' = Sl.cut-in y my (q⊆ (y .fst) (Mq.cut-out y hy .snd))
```

<!--en-->
Replacement, through the module `Of`{.Agda} of the chapter on recursions, collects the values of `valR`{.Agda} into a constructible set `table`{.Agda}. It comes with `table-in`{.Agda}, which puts a value of the recursion in `table`{.Agda}, and `table-out`{.Agda}, which says that every member of `table`{.Agda} is, in the sense of a sheaf existential, such a value.
<!--zh-->
替换经递归那一章的模块 `Of`{.Agda}，把 `valR`{.Agda} 的值收集成可构造集合 `table`{.Agda}。它附带 `table-in`{.Agda} 和 `table-out`{.Agda}：前者把递归的取值放进 `table`{.Agda}，后者说 `table`{.Agda} 的每个成员在层化存在量化的意义下都是这样的取值。
<!--ja-->
置換は、再帰の章のモジュール `Of`{.Agda} を通して、`valR`{.Agda} の値を構成可能集合 `table`{.Agda} に集める。それには `table-in`{.Agda} が付き、再帰の値を `table`{.Agda} に入れる。また `table-out`{.Agda} は、`table`{.Agda} の各要素が、層化存在量化の意味でそのような値であることを述べる。
<!--/-->

```agda
      private module Vq = Of valR using ( table; table-in; table-out )
```

<!--en-->
**Lemma** (`val≡π`{.Agda}) The set `table`{.Agda} is the collapse `π q`{.Agda}. **Proof** The two sets have the same members, so `extensionalV`{.Agda} applies, and the equation of truth values is proved from two implications.
<!--zh-->
**引理** (`val≡π`{.Agda}) 集合 `table`{.Agda} 就是塌缩 `π q`{.Agda}。**证明** 两个集合的成员相同，所以 `extensionalV`{.Agda} 适用，真值的等式由两个蕴涵证明。
<!--ja-->
**補題** (`val≡π`{.Agda}) 集合 `table`{.Agda} は崩壊 `π q`{.Agda} である。**証明** 二つの集合は同じ要素をもつので `extensionalV`{.Agda} が適用でき、真理値の等式は二つの含意から示される。
<!--/-->

```agda
      val≡π : Vq.table .fst ≡ C.π q
      val≡π = extensionalV {a = Vq.table .fst} {b = C.π q} (λ w → Ω♯⁺≡ (fwd w) (bwd w))
        where
```

<!--en-->
Forward, a member `w`{.Agda} of `table`{.Agda} is, by `table-out`{.Agda}, the value of the recursion at some element `y`{.Agda} of `Mq`{.Agda}. The goal `w ∈ π q`{.Agda} is null, so `rec♯`{.Agda} opens the existential into `read`{.Agda}. The set `w`{.Agda} is constructible, being a member of the constructible set `table`{.Agda}, which gives `wS`{.Agda}.
<!--zh-->
先看正向。由 `table-out`{.Agda}，`table`{.Agda} 的成员 `w`{.Agda} 是递归在 `Mq`{.Agda} 的某个元素 `y`{.Agda} 处的取值。目标 `w ∈ π q`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 把存在量化拆开，交给 `read`{.Agda}。`w`{.Agda} 作为可构造集合 `table`{.Agda} 的成员是可构造的，由此得到 `wS`{.Agda}。
<!--ja-->
順方向では、`table-out`{.Agda} により、`table`{.Agda} の要素 `w`{.Agda} は `Mq`{.Agda} のある要素 `y`{.Agda} での再帰の値である。目標 `w ∈ π q`{.Agda} は零化命題なので、`rec♯`{.Agda} が存在量化を開いて `read`{.Agda} に渡す。`w`{.Agda} は構成可能集合 `table`{.Agda} の要素なので構成可能であり、これが `wS`{.Agda} を与える。
<!--/-->

```agda
        fwd : (w : S) → w ∈ᵗ Vq.table .fst → w ∈ᵗ C.π q
        fwd w hw = rec♯ ((w ∈ C.π q) .fst) ((w ∈ C.π q) .snd) read (Vq.table-out wS hw)
          where
```

<!--en-->
The set `wS`{.Agda} is `w`{.Agda} packaged with its proof of constructibility, which comes from the transitivity of `L`.
<!--zh-->
集合 `wS`{.Agda} 是配上可构造性证明的 `w`{.Agda}，该证明来自 `L` 的传递性。
<!--ja-->
集合 `wS`{.Agda} は構成可能性の証明を添えた `w`{.Agda} であり、その証明は `L` の推移性から来る。
<!--/-->

```agda
          wS : CS.S
          wS = w , isL-trans {x = Vq.table .fst} {y = w} hw (Vq.table .snd)
```

<!--en-->
The function `read`{.Agda} takes the element `y`{.Agda} of the slice and the satisfaction `h`{.Agda} of `piFo`{.Agda} by `w`{.Agda} at `y`{.Agda} to the membership `w ∈ π q`{.Agda}.
<!--zh-->
函数 `read`{.Agda} 把切片的元素 `y`{.Agda}，以及 `w`{.Agda} 在 `y`{.Agda} 处满足 `piFo`{.Agda} 的事实 `h`{.Agda}，送到成员关系 `w ∈ π q`{.Agda}。
<!--ja-->
関数 `read`{.Agda} は、スライスの要素 `y`{.Agda} と、`w`{.Agda} が `y`{.Agda} で `piFo`{.Agda} を充足するという事実 `h`{.Agda} から、所属 `w ∈ π q`{.Agda} を作る。
<!--/-->

```agda
          read : Σ[ y ∶ CS.S ] ((y .fst ∈ᵗ Mq.cut .fst) × ⟨ (wS ∷ y ∷ []) ⊨ piFo ⟩♯)
               → w ∈ᵗ C.π q
```

<!--en-->
By `piFo-val`{.Agda}, the value `w`{.Agda} is the collapse of `y`{.Agda}. The element `y`{.Agda} belongs to `q`{.Agda} and to `M`{.Agda}, by `cut-out`{.Agda}, so `π∈-fwd`{.Agda} places `π y`{.Agda} in `π q`{.Agda}, and the equation transports this membership to `w`{.Agda}.
<!--zh-->
由 `piFo-val`{.Agda}，值 `w`{.Agda} 是 `y`{.Agda} 的塌缩。由 `cut-out`{.Agda}，`y`{.Agda} 属于 `q`{.Agda} 且属于 `M`{.Agda}，所以 `π∈-fwd`{.Agda} 把 `π y`{.Agda} 放进 `π q`{.Agda}，等式再把这一成员关系传输给 `w`{.Agda}。
<!--ja-->
`piFo-val`{.Agda} により、値 `w`{.Agda} は `y`{.Agda} の崩壊である。`cut-out`{.Agda} により `y`{.Agda} は `q`{.Agda} と `M`{.Agda} に属するので、`π∈-fwd`{.Agda} が `π y`{.Agda} を `π q`{.Agda} に入れ、等式がこの所属を `w`{.Agda} へ輸送する。
<!--/-->

```agda
          read (y , (hy , h)) =
            subst (λ t → t ∈ᵗ C.π q)
              (sym (piFo-val y (Mq.cut-out y hy .fst) wS h))
              (C.π∈-fwd q (y .fst) (Mq.cut-out y hy .snd) (Mq.cut-out y hy .fst))
```

<!--en-->
Backward, a member `w`{.Agda} of `π q`{.Agda} is, by `π-mem-out`{.Agda}, the collapse of a member `y`{.Agda} of `q`{.Agda} that lies in `M`{.Agda}. The goal is a membership, hence null, and `rec♯`{.Agda} hands the existential to `read`{.Agda}.
<!--zh-->
再看反向。由 `π-mem-out`{.Agda}，`π q`{.Agda} 的成员 `w`{.Agda} 是 `q`{.Agda} 的某个属于 `M`{.Agda} 的成员 `y`{.Agda} 的塌缩。目标是成员关系，因而是零化命题，`rec♯`{.Agda} 把存在量化交给 `read`{.Agda}。
<!--ja-->
逆方向では、`π-mem-out`{.Agda} により、`π q`{.Agda} の要素 `w`{.Agda} は、`q`{.Agda} の要素 `y`{.Agda} で `M`{.Agda} に属するものの崩壊である。目標は所属であり零化命題なので、`rec♯`{.Agda} が存在量化を `read`{.Agda} に渡す。
<!--/-->

```agda
        bwd : (w : S) → w ∈ᵗ C.π q → w ∈ᵗ Vq.table .fst
        bwd w hw = rec♯ ((w ∈ Vq.table .fst) .fst) ((w ∈ Vq.table .fst) .snd) read (π-mem-out q w hw)
          where
```

<!--en-->
The value `π y`{.Agda} is recorded in `table`{.Agda} by `table-in`{.Agda}, at the index `yS`{.Agda} of the slice `Mq`{.Agda}, with `πʟ-graph`{.Agda} for the satisfaction of `piFo`{.Agda}. The equation `e`{.Agda} identifies this value with `w`{.Agda}.
<!--zh-->
值 `π y`{.Agda} 由 `table-in`{.Agda} 记录在 `table`{.Agda} 中，所在的索引是切片 `Mq`{.Agda} 的 `yS`{.Agda}，`piFo`{.Agda} 的满足关系由 `πʟ-graph`{.Agda} 给出。等式 `e`{.Agda} 把这个值与 `w`{.Agda} 等同。
<!--ja-->
値 `π y`{.Agda} は `table-in`{.Agda} により `table`{.Agda} に記録される。添字はスライス `Mq`{.Agda} の `yS`{.Agda} で、`piFo`{.Agda} の充足は `πʟ-graph`{.Agda} が与える。等式 `e`{.Agda} がこの値を `w`{.Agda} と同一視する。
<!--/-->

```agda
          read : Σ[ y ∶ S ] ((y ∈ᵗ q) × (y ∈ᵗ M) × (C.π y ≡ w)) → w ∈ᵗ Vq.table .fst
          read (y , (y∈q , y∈M , e)) =
            subst (λ t → t ∈ᵗ Vq.table .fst) e
              (Vq.table-in yS (πʟ yS hy') hy (πʟ-graph yS hy'))
```

<!--en-->
The index `yS`{.Agda} is `y`{.Agda} packaged by `up`{.Agda}.
<!--zh-->
索引 `yS`{.Agda} 是经 `up`{.Agda} 包装的 `y`{.Agda}。
<!--ja-->
添字 `yS`{.Agda} は `up`{.Agda} で包んだ `y`{.Agda} である。
<!--/-->

```agda
            where
            yS : CS.S
            yS = up y y∈M
```

<!--en-->
It lies in the slice `Mq`{.Agda} because `y`{.Agda} belongs to `M`{.Agda} and to `q`{.Agda}, and in the stage slice `Sl`{.Agda} because `y`{.Agda} belongs to `q`{.Agda} and `q⊆`{.Agda} puts the members of `q`{.Agda} in `Lset δ'`{.Agda}.
<!--zh-->
它在切片 `Mq`{.Agda} 中，因为 `y`{.Agda} 属于 `M`{.Agda} 且属于 `q`{.Agda}；它在层的切片 `Sl`{.Agda} 中，因为 `y`{.Agda} 属于 `q`{.Agda}，而 `q⊆`{.Agda} 把 `q`{.Agda} 的成员放进 `Lset δ'`{.Agda}。
<!--ja-->
`y`{.Agda} は `M`{.Agda} と `q`{.Agda} に属するので、これはスライス `Mq`{.Agda} に入る。また `y`{.Agda} が `q`{.Agda} に属し、`q⊆`{.Agda} が `q`{.Agda} の要素を `Lset δ'`{.Agda} に入れるので、段階のスライス `Sl`{.Agda} にも入る。
<!--/-->

```agda
            hy : yS .fst ∈ᵗ Mq.cut .fst
            hy = Mq.cut-in yS y∈M y∈q
            hy' : yS .fst ∈ᵗ Sl.cut .fst
            hy' = Sl.cut-in yS y∈M (q⊆ y y∈q)
```

<!--en-->
**Lemma** (`πq-isL`{.Agda}) The collapse `π q`{.Agda} is constructible. It equals the set `table`{.Agda} by `val≡π`{.Agda}, and `table`{.Agda} is an element of `L`, so constructibility is transported along the equation. This is the first component of goodness at `q`{.Agda}.
<!--zh-->
**引理** (`πq-isL`{.Agda}) 塌缩 `π q`{.Agda} 是可构造的。由 `val≡π`{.Agda} 它等于集合 `table`{.Agda}，而 `table`{.Agda} 是 `L` 的元素，所以沿这条等式传输可构造性。这就是 `q`{.Agda} 处良好性的第一个分量。
<!--ja-->
**補題** (`πq-isL`{.Agda}) 崩壊 `π q`{.Agda} は構成可能である。`val≡π`{.Agda} により集合 `table`{.Agda} に等しく、`table`{.Agda} は `L` の要素なので、構成可能性をその等式に沿って輸送する。これが `q`{.Agda} での良好性の第一成分である。
<!--/-->

```agda
      πq-isL : ⟨ isL (C.π q) ⟩
      πq-isL = subst (λ t → ⟨ isL t ⟩) val≡π (Vq.table .snd)
```

<!--en-->
**Lemma** (`good`{.Agda}) The pair of `π q`{.Agda} with `q`{.Agda} satisfies `piFo`{.Agda}, for every proof of membership of `q`{.Agda} in `M`{.Agda}. **Proof** By `piFo-in`{.Agda}, it suffices to exhibit a table that is correct, complete at `qS`{.Agda}, and has the value `π q`{.Agda} there. The table `Tab`{.Agda} is correct by `Tab-correct`{.Agda}. It is complete at `qS`{.Agda} by `complete-of`{.Agda} and `cl`{.Agda}, and its value at `qS`{.Agda} is `π q`{.Agda} by `valueIs-of`{.Agda}, applied to the equation `refl`{.Agda}. An identification of `qS`{.Agda} with `up q mq'`{.Agda}, again by `L≡ refl`{.Agda}, adapts the statement to the proof `mq'`{.Agda} that is given.
<!--zh-->
**引理** (`good`{.Agda}) 对 `q`{.Agda} 属于 `M`{.Agda} 的每个证明，`π q`{.Agda} 与 `q`{.Agda} 的对满足 `piFo`{.Agda}。**证明** 由 `piFo-in`{.Agda}，只需给出一张表，它是正确的，在 `qS`{.Agda} 处完整，并且在那里的取值是 `π q`{.Agda}。表 `Tab`{.Agda} 由 `Tab-correct`{.Agda} 是正确的；由 `complete-of`{.Agda} 与 `cl`{.Agda}，它在 `qS`{.Agda} 处完整；由 `valueIs-of`{.Agda} 用于等式 `refl`{.Agda}，它在 `qS`{.Agda} 处的取值是 `π q`{.Agda}。再由 `L≡ refl`{.Agda} 把 `qS`{.Agda} 与 `up q mq'`{.Agda} 等同，使陈述适应所给的证明 `mq'`{.Agda}。
<!--ja-->
**補題** (`good`{.Agda}) `q`{.Agda} が `M`{.Agda} に属することのどの証明についても、`π q`{.Agda} と `q`{.Agda} の対は `piFo`{.Agda} を充足する。**証明** `piFo-in`{.Agda} により、正しく、`qS`{.Agda} で完全で、そこでの値が `π q`{.Agda} であるような表を挙げれば十分である。表 `Tab`{.Agda} は `Tab-correct`{.Agda} により正しい。`complete-of`{.Agda} と `cl`{.Agda} により `qS`{.Agda} で完全であり、`qS`{.Agda} での値は、`valueIs-of`{.Agda} を等式 `refl`{.Agda} に適用して `π q`{.Agda} である。さらに `L≡ refl`{.Agda} で `qS`{.Agda} を `up q mq'`{.Agda} と同一視して、主張を与えられた証明 `mq'`{.Agda} に合わせる。
<!--/-->

```agda
      good : (mq' : q ∈ᵗ M) → ⟨ ((C.π q , πq-isL) ∷ up q mq' ∷ []) ⊨ piFo ⟩♯
      good mq' = subst (λ q' → ⟨ ((C.π q , πq-isL) ∷ q' ∷ []) ⊨ piFo ⟩♯) (L≡ refl)
        (piFo-in (C.π q , πq-isL) qS Tab Tab-correct (complete-of qS cl)
          (valueIs-of qS mq cl (C.π q , πq-isL) refl))
```

</div>
</details>

<!--en-->
### The induction on stages

Every member of a stage `Lset δ`{.Agda} is a definable subset of `Lset δ'`{.Agda} for some `δ'`{.Agda} below `δ`{.Agda}, and all the elements of such a set lie in `Lset δ'`{.Agda}. This is the hypothesis `q⊆`{.Agda} that the module `Step.At`{.Agda} asks for, and it lets goodness at `δ'`{.Agda} pass to goodness at `δ`{.Agda}. **Lemma** (`good-at`{.Agda}) For every ordinal `δ`{.Agda} and every set `q`{.Agda}, the set `q`{.Agda} is good at `δ`{.Agda}. **Proof** By `∈-induction`{.Agda} on `δ`{.Agda}, with the motive `Pg`{.Agda} given next.
<!--zh-->
### 沿层的归纳

[层]{.term-ref #stage} `Lset δ`{.Agda} 的每个成员，都是某个低于 `δ`{.Agda} 的 `δ'`{.Agda} 处 `Lset δ'`{.Agda} 的可定义子集，而这样的集合的所有元素都落在 `Lset δ'`{.Agda} 内。这正是模块 `Step.At`{.Agda} 所要求的假设 `q⊆`{.Agda}，它使 `δ'`{.Agda} 处的良好性传到 `δ`{.Agda} 处。**引理** (`good-at`{.Agda}) 对每个序数 `δ`{.Agda} 和每个集合 `q`{.Agda}，集合 `q`{.Agda} 在 `δ`{.Agda} 处是良好的。**证明** 对 `δ`{.Agda} 用 `∈-induction`{.Agda}，动机 `Pg`{.Agda} 在下面给出。
<!--ja-->
### 段階に沿った帰納法

段階 `Lset δ`{.Agda} の各要素は、`δ`{.Agda} より下のある `δ'`{.Agda} について `Lset δ'`{.Agda} の定義可能部分集合であり、そのような集合の要素はすべて `Lset δ'`{.Agda} に入る。これは、モジュール `Step.At`{.Agda} が求める仮定 `q⊆`{.Agda} であり、`δ'`{.Agda} での良好性を `δ`{.Agda} での良好性に引き渡す。**補題** (`good-at`{.Agda}) すべての順序数 `δ`{.Agda} とすべての集合 `q`{.Agda} について、集合 `q`{.Agda} は `δ`{.Agda} で良好である。**証明** `δ`{.Agda} についての `∈-induction`{.Agda} による。動機 `Pg`{.Agda} は次に与える。
<!--/-->

```agda
  good-at : (δ : S) → IsOrd δ → (q : S) → Good δ q
  good-at = ∈-induction Pg nullPg go
    where
```

<!--en-->
The motive `Pg δ`{.Agda} says that if `δ`{.Agda} is an ordinal then every `q`{.Agda} is good at `δ`{.Agda}. It is a proposition because goodness is one (`isPropGood`{.Agda}).
<!--zh-->
动机 `Pg δ`{.Agda} 说：若 `δ`{.Agda} 是序数，则每个 `q`{.Agda} 在 `δ`{.Agda} 处都是良好的。它是命题，因为良好性是命题 (`isPropGood`{.Agda})。
<!--ja-->
動機 `Pg δ`{.Agda} は、`δ`{.Agda} が順序数ならすべての `q`{.Agda} が `δ`{.Agda} で良好であることを述べる。良好性が命題である (`isPropGood`{.Agda}) ので、これは命題である。
<!--/-->

```agda
    Pg : S → hProp (ℓ-suc ℓ)
    Pg δ = (IsOrd δ → (q : S) → Good δ q)
         , isPropΠ λ _ → isPropΠ λ q → isPropGood δ q
```

<!--en-->
The motive is null by `nullGood`{.Agda}, with the hypotheses `oδ`{.Agda} and `q`{.Agda} fixed.
<!--zh-->
动机是零化命题，由 `nullGood`{.Agda} 得出，其中假设 `oδ`{.Agda} 与 `q`{.Agda} 保持固定。
<!--ja-->
動機は `nullGood`{.Agda} により零化命題であり、仮定 `oδ`{.Agda} と `q`{.Agda} は固定される。
<!--/-->

```agda
    nullPg : (δ : S) → isNull ℓ (Pg δ)
    nullPg δ P d f oδ q = nullGood δ q P d (λ p → f p oδ q)
```

<!--en-->
The step `go`{.Agda} assumes goodness for the ordinal members `δ'`{.Agda} of `δ`{.Agda}, and takes an ordinal `δ`{.Agda}, a set `q`{.Agda}, and the memberships `mq`{.Agda} in `M`{.Agda} and `q∈Lδ`{.Agda} in `Lset δ`{.Agda}. The decomposition `Lset-out`{.Agda} of membership in a stage gives, in the sense of a sheaf existential, an earlier stage `δ'`{.Agda} below `δ`{.Agda} with `q`{.Agda} among the definable subsets of `Lset δ'`{.Agda}. Goodness is null, so `rec♯`{.Agda} opens the existential into the function `read`{.Agda}.
<!--zh-->
归纳步骤 `go`{.Agda} 对 `δ`{.Agda} 的是序数的成员 `δ'`{.Agda} 假设良好性，并接收序数 `δ`{.Agda}、集合 `q`{.Agda}，以及 `q`{.Agda} 属于 `M`{.Agda} 的 `mq`{.Agda} 和属于 `Lset δ`{.Agda} 的 `q∈Lδ`{.Agda}。[层]{.term-ref #stage}成员关系的分解 `Lset-out`{.Agda} 在层化存在量化的意义下给出 `δ`{.Agda} 之下更早的[层]{.term-ref #stage} `δ'`{.Agda}，`q`{.Agda} 属于 `Lset δ'`{.Agda} 的可定义子集。良好性是零化命题，所以 `rec♯`{.Agda} 把这个存在量化拆开，交给函数 `read`{.Agda}。
<!--ja-->
帰納段階 `go`{.Agda} は、`δ`{.Agda} の要素で順序数であるもの `δ'`{.Agda} について良好性を仮定し、順序数 `δ`{.Agda}、集合 `q`{.Agda}、`q`{.Agda} が `M`{.Agda} に属すること `mq`{.Agda}、`Lset δ`{.Agda} に属すること `q∈Lδ`{.Agda} を受け取る。段階への所属の分解 `Lset-out`{.Agda} は、層化存在量化の意味で、`δ`{.Agda} より下の段階 `δ'`{.Agda} で、`q`{.Agda} が `Lset δ'`{.Agda} の定義可能部分集合の一つであるものを与える。良好性は零化命題なので、`rec♯`{.Agda} がこの存在量化を開いて関数 `read`{.Agda} に渡す。
<!--/-->

```agda
    go : (δ : S) → ((δ' : S) → δ' ∈ᵗ δ → IsOrd δ' → (q : S) → Good δ' q)
       → IsOrd δ → (q : S) → Good δ q
    go δ IH oδ q mq q∈Lδ =
      rec♯ (Good δ q , isPropGood δ q) (nullGood δ q) read (Lset-out δ q q∈Lδ) mq q∈Lδ
```

<!--en-->
Given such a `δ'`{.Agda}, the module `Step.At`{.Agda} yields both components of goodness at `q`{.Agda}: `A.πq-isL`{.Agda} and `A.good`{.Agda}. Its hypotheses are an ordinal `δ'`{.Agda}, goodness at `δ'`{.Agda} for every set, and the inclusion of `q`{.Agda} in `Lset δ'`{.Agda}.
<!--zh-->
给定这样的 `δ'`{.Agda}，模块 `Step.At`{.Agda} 产出 `q`{.Agda} 处良好性的两个分量：`A.πq-isL`{.Agda} 与 `A.good`{.Agda}。它的假设是：序数 `δ'`{.Agda}、`δ'`{.Agda} 处对每个集合的良好性，以及 `q`{.Agda} 含于 `Lset δ'`{.Agda}。
<!--ja-->
そのような `δ'`{.Agda} が与えられれば、モジュール `Step.At`{.Agda} は `q`{.Agda} での良好性の二つの成分 `A.πq-isL`{.Agda} と `A.good`{.Agda} を与える。その仮定は、順序数 `δ'`{.Agda}、`δ'`{.Agda} でのすべての集合についての良好性、そして `q`{.Agda} が `Lset δ'`{.Agda} に含まれることである。
<!--/-->

```agda
      where
      read : Σ[ δ' ∶ S ] ((δ' ∈ᵗ δ) × (q ∈ᵗ 𝒟ₒ (Lset δ'))) → Good δ q
      read (δ' , (δ'∈δ , q∈𝒟)) _ _ = A.πq-isL , A.good
```

<!--en-->
The stage index `δ'`{.Agda} is an ordinal because it is a member of the ordinal `δ`{.Agda}.
<!--zh-->
[层]{.term-ref #stage}索引 `δ'`{.Agda} 是序数，因为它是序数 `δ`{.Agda} 的成员。
<!--ja-->
段階の添字 `δ'`{.Agda} は、順序数 `δ`{.Agda} の要素なので順序数である。
<!--/-->

```agda
        where
        oδ' : IsOrd δ'
        oδ' = mem-ord {A = δ} oδ δ' δ'∈δ
```

<!--en-->
The inclusion of `q`{.Agda} in `Lset δ'`{.Agda} holds because a member of `𝒟ₒ (Lset δ')`{.Agda}, a definable subset of `Lset δ'`{.Agda}, has all its elements in `Lset δ'`{.Agda}, by `𝒟ₒ∋⊆`{.Agda}.
<!--zh-->
`q`{.Agda} 含于 `Lset δ'`{.Agda}，是因为 `𝒟ₒ (Lset δ')`{.Agda} 的成员，即 `Lset δ'`{.Agda} 的可定义子集，其所有元素都在 `Lset δ'`{.Agda} 内，这由 `𝒟ₒ∋⊆`{.Agda} 得出。
<!--ja-->
`q`{.Agda} が `Lset δ'`{.Agda} に含まれるのは、`𝒟ₒ (Lset δ')`{.Agda} の要素、すなわち `Lset δ'`{.Agda} の定義可能部分集合の要素がすべて `Lset δ'`{.Agda} に属するからであり、これは `𝒟ₒ∋⊆`{.Agda} による。
<!--/-->

```agda
        module A = Step.At δ' oδ' (IH δ' δ'∈δ oδ') q mq (λ y y∈q → 𝒟ₒ∋⊆ (Lset δ') q q∈𝒟 y y∈q)
          using ( πq-isL; good )
```

<!--en-->
### The collapse values are constructible

**Lemma** (`π-isL`{.Agda}) For every member `y`{.Agda} of `M`{.Agda}, the collapse `π y`{.Agda} is constructible. **Proof** The set `M`{.Agda} is constructible, so, in the sense of a sheaf existential, it belongs to a stage `Lset α`{.Agda} for an ordinal `α`{.Agda}; the goal `isL (π y)`{.Agda} is null, so `rec♯`{.Agda} opens this existential.
<!--zh-->
### 塌缩值是可构造的

**引理** (`π-isL`{.Agda}) 对 `M`{.Agda} 的每个元素 `y`{.Agda}，塌缩 `π y`{.Agda} 是可构造的。**证明** 集合 `M`{.Agda} 是可构造的，所以在层化存在量化的意义下，它属于某个序数 `α`{.Agda} 处的[层]{.term-ref #stage} `Lset α`{.Agda}；目标 `isL (π y)`{.Agda} 是零化命题，所以 `rec♯`{.Agda} 拆开这个存在量化。
<!--ja-->
### 崩壊値は構成可能である

**補題** (`π-isL`{.Agda}) `M`{.Agda} のすべての要素 `y`{.Agda} について、崩壊 `π y`{.Agda} は構成可能である。**証明** 集合 `M`{.Agda} は構成可能なので、層化存在量化の意味で、ある順序数 `α`{.Agda} について段階 `Lset α`{.Agda} に属する。目標 `isL (π y)`{.Agda} は零化命題なので、`rec♯`{.Agda} がこの存在量化を開く。
<!--/-->

```agda
  π-isL : (y : S) → y ∈ᵗ M → ⟨ isL (C.π y) ⟩
  π-isL y y∈M = rec♯ (isL (C.π y)) (nullIsL (C.π y)) go (Mʟ .snd)
    where
```

<!--en-->
The stage is transitive, so `y`{.Agda} belongs to `Lset α`{.Agda} along with `M`{.Agda}. Goodness at `α`{.Agda}, `good-at α oα y`{.Agda}, then gives constructibility of `π y`{.Agda} as its first component.
<!--zh-->
[层]{.term-ref #stage}是传递的，所以 `y`{.Agda} 与 `M`{.Agda} 一样属于 `Lset α`{.Agda}。`α`{.Agda} 处的良好性 `good-at α oα y`{.Agda} 再以第一个分量给出 `π y`{.Agda} 的可构造性。
<!--ja-->
段階は推移的なので、`M`{.Agda} とともに `y`{.Agda} も `Lset α`{.Agda} に属する。すると `α`{.Agda} での良好性 `good-at α oα y`{.Agda} が、第一成分として `π y`{.Agda} の構成可能性を与える。
<!--/-->

```agda
    go : Σ[ α ∶ S ] (IsOrd α × (M ∈ᵗ Lset α)) → ⟨ isL (C.π y) ⟩
    go (α , (oα , M∈Lα)) =
      good-at α oα y y∈M (Lset-trans α {x = M} {y = y} y∈M M∈Lα) .fst
```

<!--en-->
**Lemma** (`πX-isL`{.Agda}) Every element of the collapse image `πX`{.Agda} is constructible. An element `x`{.Agda} of `πX`{.Agda} is, in the sense of a sheaf existential, the collapse of some element `y`{.Agda} of `M`{.Agda}, by `πX-member`{.Agda}. The goal is null, so `rec♯`{.Agda} opens the existential, and `π-isL`{.Agda} applies after transporting along the equation `π y ≡ x`{.Agda}. The image is thus contained in `L`.
<!--zh-->
**引理** (`πX-isL`{.Agda}) 塌缩像 `πX`{.Agda} 的每个元素都是可构造的。由 `πX-member`{.Agda}，`πX`{.Agda} 的元素 `x`{.Agda} 在层化存在量化的意义下是 `M`{.Agda} 的某个元素 `y`{.Agda} 的塌缩。目标是零化命题，所以 `rec♯`{.Agda} 拆开这个存在量化，再沿等式 `π y ≡ x`{.Agda} 传输后应用 `π-isL`{.Agda}。于是像含于 `L`。
<!--ja-->
**補題** (`πX-isL`{.Agda}) 崩壊像 `πX`{.Agda} のすべての要素は構成可能である。`πX-member`{.Agda} により、`πX`{.Agda} の要素 `x`{.Agda} は、層化存在量化の意味で、`M`{.Agda} のある要素 `y`{.Agda} の崩壊である。目標は零化命題なので、`rec♯`{.Agda} がこの存在量化を開き、等式 `π y ≡ x`{.Agda} に沿って輸送してから `π-isL`{.Agda} を適用する。こうして像は `L` に含まれる。
<!--/-->

```agda
  πX-isL : (x : S) → x ∈ᵗ C.πX → ⟨ isL x ⟩
  πX-isL x x∈πX = rec♯ (isL x) (nullIsL x) go (C.πX-member x x∈πX)
    where
```

<!--en-->
The function `go`{.Agda} transports constructibility along the equation `e`{.Agda} between the collapse of `y`{.Agda} and `x`{.Agda}.
<!--zh-->
函数 `go`{.Agda} 沿 `y`{.Agda} 的塌缩与 `x`{.Agda} 之间的等式 `e`{.Agda} 传输可构造性。
<!--ja-->
関数 `go`{.Agda} は、`y`{.Agda} の崩壊と `x`{.Agda} の間の等式 `e`{.Agda} に沿って構成可能性を輸送する。
<!--/-->

```agda
    go : Σ[ y ∶ S ] ((y ∈ᵗ M) × (C.π y ≡ x)) → ⟨ isL x ⟩
    go (y , (y∈M , e)) = subst (λ w → ⟨ isL w ⟩) e (π-isL y y∈M)
```

</div>
</details>

<!--en-->
## The hull as an iteration

The hull of `X`{.Agda} in the stage `Lset lam`{.Agda} is the set of the hierarchy that is presented by codes. A code is a finite tree that names either a member of `X`{.Agda} or the least witness of a parameter-free formula at the values of its subcodes. The nesting depth of codes is unbounded, so the hull is not obtained by a single use of separation. It is reached by iteration instead. A closure step takes a set `Z`{.Agda} to `Z`{.Agda} together with the default element `∅`{.Agda} and, for every parameter-free formula and every tuple of parameters from `Z`{.Agda} that has a witness, the least witness. A code of depth `n`{.Agda} is evaluated in the `n`{.Agda}-th iterate of the step, started at `X`{.Agda}, so the hull is the union of the iterates. If the step is defined by a formula, the iterates are sets of `L`, and so is their union.

The section has two parts. The first states what a closure step has to satisfy, as a record `StepPack`{.Agda}, and proves from this record alone that the union of the iterates is the hull. The next section builds a step that satisfies the record. The module `Telescope`{.Agda} fixes the data of the hull chapter: an ordinal `lam`{.Agda} closed under successor, a set `X`{.Agda} whose elements lie in `Lset lam`{.Agda}, and the membership of `∅`{.Agda} in `lam`{.Agda}.
<!--zh-->
## 壳作为迭代

`X`{.Agda} 在[层]{.term-ref #stage} `Lset lam`{.Agda} 中的壳，是层级中由码呈现的那个集合。码是一棵有限树，它命名 `X`{.Agda} 的一个成员，或者命名某条无参公式在其子码的值处的最小见证。码的嵌套深度没有上界，所以不能靠一次分离得到壳。我们改用迭代来到达它。一次闭包步骤把集合 `Z`{.Agda} 变成 `Z`{.Agda} 加上默认元素 `∅`{.Agda}，再加上每条无参公式在 `Z`{.Agda} 中参数组处有见证时的最小见证。深度为 `n`{.Agda} 的码在从 `X`{.Agda} 出发的该步骤的第 `n`{.Agda} 次迭代中求值，所以壳是各次迭代的并。若步骤由公式定义，各次迭代是 `L` 的集合，它们的并也是。

本节分两部分。第一部分把闭包步骤必须满足的条件陈述为记录 `StepPack`{.Agda}，并仅从这个记录证明各次迭代的并就是壳。下一节构造满足该记录的步骤。模块 `Telescope`{.Agda} 固定壳那一章的数据：对后继封闭的序数 `lam`{.Agda}、元素都在 `Lset lam`{.Agda} 内的集合 `X`{.Agda}，以及 `∅`{.Agda} 属于 `lam`{.Agda}。
<!--ja-->
## 反復としての包

段階 `Lset lam`{.Agda} における `X`{.Agda} の包は、階層の集合のうち、符号によって提示されるものである。符号は有限の木で、`X`{.Agda} の要素を指すか、部分符号の値での無パラメータ論理式の最小の証人を指す。符号の入れ子の深さには上限がないので、分出を一度使っても包は得られない。代わりに反復によってそこに到達する。閉包の一ステップは、集合 `Z`{.Agda} を、`Z`{.Agda} と既定の要素 `∅`{.Agda} と、さらに `Z`{.Agda} のパラメータの組で証人をもつ各無パラメータ論理式の最小の証人とにする。深さ `n`{.Agda} の符号は、`X`{.Agda} から始めたこの操作の第 `n`{.Agda} 回の反復で評価されるので、包は反復の和集合である。操作が論理式で定義されるなら、各反復は `L` の集合であり、それらの和集合もそうである。

本節は二つの部分からなる。第一の部分は、閉包の一ステップが満たすべき条件をレコード `StepPack`{.Agda} として述べ、このレコードだけから、反復の和集合が包であることを証明する。次の節で、このレコードを満たす操作を作る。モジュール `Telescope`{.Agda} は包の章のデータを固定する。後者について閉じた順序数 `lam`{.Agda}、要素がすべて `Lset lam`{.Agda} に入る集合 `X`{.Agda}、そして `∅`{.Agda} が `lam`{.Agda} に属することである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Telescope (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### Codes, parameters and readings

The hull chapter supplies the hull as `M`{.Agda}, and its module `H`{.Agda} supplies four facts about it: `∅∈Lsetα`{.Agda}, that the empty set lies in the stage; `hull-member`{.Agda}, that membership in the hull is, in the sense of a sheaf existential, being the value of a code; `X⊆M`{.Agda}, that the hull contains `X`{.Agda}; and `Hull⊆L`{.Agda}, that the hull lies in the stage.
<!--zh-->
### 码、参数与读取

壳那一章把壳给作 `M`{.Agda}，它的模块 `H`{.Agda} 给出关于壳的四条事实：`∅∈Lsetα`{.Agda}，空集在[层]{.term-ref #stage}中；`hull-member`{.Agda}，属于壳在层化存在量化的意义下就是成为某个码的值；`X⊆M`{.Agda}，壳包含 `X`{.Agda}；以及 `Hull⊆L`{.Agda}，壳含于该[层]{.term-ref #stage}。
<!--ja-->
### 符号、パラメータ、読み取り

包の章は包を `M`{.Agda} として与え、そのモジュール `H`{.Agda} が包についての四つの事実を与える。`∅∈Lsetα`{.Agda} は空集合が段階に属すること、`hull-member`{.Agda} は包への所属が層化存在量化の意味である符号の値であること、`X⊆M`{.Agda} は包が `X`{.Agda} を含むこと、`Hull⊆L`{.Agda} は包が段階に含まれることである。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆L ∅∈λ
    using ( ∅∈Lsetα; hull-member; X⊆M; Hull⊆L )
```

<!--en-->
The names of the term algebra of the hull chapter are opened. The type `Code`{.Agda} with its constructors `base`{.Agda} and `wit`{.Agda}, the evaluations `val`{.Agda} and `vals`{.Agda}, the least witness `search`{.Agda} with `search-least`{.Agda}, the existence statement `Sat`{.Agda}, the hull `Hull`{.Agda} and the two evaluation lemmas `val-wit`{.Agda} and `val-unsat`{.Agda} are opened publicly, so that they are available to the users of `Telescope`{.Agda}. The membership `inHull`{.Agda} of a value in the hull, the satisfaction `_⊨₀_`{.Agda} of parameter-free formulas and the small copy `Sat-small`{.Agda} are for local use.
<!--zh-->
壳那一章的项代数的名称在此打开。类型 `Code`{.Agda} 及其构造子 `base`{.Agda} 与 `wit`{.Agda}、求值 `val`{.Agda} 与 `vals`{.Agda}、最小见证 `search`{.Agda} 及 `search-least`{.Agda}、存在陈述 `Sat`{.Agda}、壳 `Hull`{.Agda}，以及两条求值引理 `val-wit`{.Agda} 与 `val-unsat`{.Agda} 被公开地打开，使 `Telescope`{.Agda} 的使用者可以使用它们。值属于壳的 `inHull`{.Agda}、无参公式的满足关系 `_⊨₀_`{.Agda} 与小副本 `Sat-small`{.Agda} 则供本地使用。
<!--ja-->
包の章の項代数の名前を開く。型 `Code`{.Agda} とその構成子 `base`{.Agda}、`wit`{.Agda}、評価 `val`{.Agda}、`vals`{.Agda}、最小の証人 `search`{.Agda} と `search-least`{.Agda}、存在の主張 `Sat`{.Agda}、包 `Hull`{.Agda}、二つの評価の補題 `val-wit`{.Agda}、`val-unsat`{.Agda} は公開で開かれ、`Telescope`{.Agda} の利用者が使えるようにする。値が包に属すること `inHull`{.Agda}、無パラメータ論理式の充足関係 `_⊨₀_`{.Agda}、小さな複製 `Sat-small`{.Agda} は局所的に使う。
<!--/-->

```agda
  open HullStage.H.T lam ordλ succλ X X⊆L ∅∈λ public
    using ( Code; base; wit; val; vals; search; search-least; Sat; Hull; val-wit; val-unsat )
  open HullStage.H.T lam ordλ succλ X X⊆L ∅∈λ using ( inHull; _⊨₀_; Sat-small )
```

<!--en-->
**Definition** (`SL`{.Agda}) The type `SL`{.Agda} is the carrier of the stage: the sets of the hierarchy together with a proof that they belong to `Lset lam`{.Agda}. Parameters and witnesses of the formulas that define the hull are elements of `SL`{.Agda}.
<!--zh-->
**定义** (`SL`{.Agda}) 类型 `SL`{.Agda} 是该[层]{.term-ref #stage}的载体：层级的集合配上它们属于 `Lset lam`{.Agda} 的证明。定义壳的公式的参数与见证都是 `SL`{.Agda} 的元素。
<!--ja-->
**定義** (`SL`{.Agda}) 型 `SL`{.Agda} は段階の台である。階層の集合に、それらが `Lset lam`{.Agda} に属することの証明を添えたものである。包を定義する論理式のパラメータと証人は `SL`{.Agda} の要素である。
<!--/-->

```agda
  SL : Type (ℓ-suc ℓ)
  SL = HullStage.ASt.SL lam ordλ succλ X X⊆L ∅∈λ
```

<!--en-->
**Definition** (`From`{.Agda}) A vector of parameters `vs`{.Agda} is drawn from a constructible set `Z`{.Agda} when each of its entries belongs to `Z`{.Agda}.
<!--zh-->
**定义** (`From`{.Agda}) 当参数向量 `vs`{.Agda} 的每个分量都属于可构造集合 `Z`{.Agda} 时，称 `vs`{.Agda} 取自 `Z`{.Agda}。
<!--ja-->
**定義** (`From`{.Agda}) パラメータのベクトル `vs`{.Agda} の各成分が構成可能集合 `Z`{.Agda} に属するとき、`vs`{.Agda} は `Z`{.Agda} から取られているという。
<!--/-->

```agda
  From : {k : ℕ} → CS.S → Vec SL k → Type (ℓ-suc ℓ)
  From {k} Z vs = (i : Fin k) → (lookup i vs) .fst ∈ᵗ Z .fst
```

<!--en-->
**Definition** (`Searched`{.Agda}) A set `z`{.Agda} is searched from `Z`{.Agda} when it is the underlying set of the least witness `search k ψ vs w`{.Agda} of some parameter-free formula `ψ`{.Agda} with `suc k`{.Agda} variables, at parameters `vs`{.Agda} drawn from `Z`{.Agda}, for which a witness exists in the sense of `Sat`{.Agda}.
<!--zh-->
**定义** (`Searched`{.Agda}) 集合 `z`{.Agda} 是从 `Z`{.Agda} 中搜得的，是指它是某条含 `suc k`{.Agda} 个变元的无参公式 `ψ`{.Agda} 在取自 `Z`{.Agda} 的参数 `vs`{.Agda} 处的最小见证 `search k ψ vs w`{.Agda} 的底层集合，其中按 `Sat`{.Agda} 的意义见证存在。
<!--ja-->
**定義** (`Searched`{.Agda}) 集合 `z`{.Agda} が `Z`{.Agda} から探索されるとは、`suc k`{.Agda} 個の変数をもつある無パラメータ論理式 `ψ`{.Agda} の、`Z`{.Agda} から取られたパラメータ `vs`{.Agda} での最小の証人 `search k ψ vs w`{.Agda} の基礎となる集合であることをいう。ここで証人の存在は `Sat`{.Agda} の意味である。
<!--/-->

```agda
  Searched : CS.S → S → Type (ℓ-suc ℓ)
  Searched Z z = Σ[ k ∶ ℕ ] Σ[ ψ ∶ Formula (⊥* {ℓ}) (suc k) ] Σ[ vs ∶ Vec SL k ]
                 Σ[ w ∶ Sat k ψ vs ] (From Z vs × (z ≡ (search k ψ vs w) .fst))
```

<!--en-->
**Definition** (`Reads`{.Agda}) A set `z`{.Agda} reads from `Z`{.Agda} when it is one of three things: an element of `Z`{.Agda}, the default element `∅`{.Agda}, or a set searched from `Z`{.Agda}. These are the only sets that one closure step of `Z`{.Agda} may add.
<!--zh-->
**定义** (`Reads`{.Agda}) 集合 `z`{.Agda} 可从 `Z`{.Agda} 读出，是指它是三者之一：`Z`{.Agda} 的元素、默认元素 `∅`{.Agda}，或从 `Z`{.Agda} 中搜得的集合。这些正是一次对 `Z`{.Agda} 的闭包步骤可能添加的全部集合。
<!--ja-->
**定義** (`Reads`{.Agda}) 集合 `z`{.Agda} が `Z`{.Agda} から読み取れるとは、次の三つのいずれかであることをいう。`Z`{.Agda} の要素、既定の要素 `∅`{.Agda}、または `Z`{.Agda} から探索された集合である。`Z`{.Agda} への閉包の一ステップの一回が加えうるのは、これらの集合だけである。
<!--/-->

```agda
  Reads : CS.S → S → Type (ℓ-suc ℓ)
  Reads Z z = (z ∈ᵗ Z .fst) ⊎ ((z ≡ ∅) ⊎ Searched Z z)
```

<!--en-->
### The specification of a closure step

**Definition** (`StepPack`{.Agda}) The record `StepPack`{.Agda} collects what a definable closure step has to satisfy. Its first field is the operation `Φ`{.Agda} on constructible sets, and its second is a formula `ΦFo`{.Agda} with two free variables that defines it inside `L`.
<!--zh-->
### 闭包步骤的规格

**定义** (`StepPack`{.Agda}) 记录 `StepPack`{.Agda} 收集可定义的闭包步骤必须满足的条件。它的第一个字段是可构造集合上的运算 `Φ`{.Agda}，第二个字段是含两个自由变元的公式 `ΦFo`{.Agda}，它在 `L` 内部定义这个运算。
<!--ja-->
### 閉包の一ステップの仕様

**定義** (`StepPack`{.Agda}) レコード `StepPack`{.Agda} は、定義可能な閉包の一ステップが満たすべきことをまとめる。第一のフィールドは構成可能集合上の演算 `Φ`{.Agda}、第二のフィールドは、`L` の内部でそれを定義する自由変数二つの論理式 `ΦFo`{.Agda} である。
<!--/-->

```agda
  record StepPack : Type (ℓ-suc (ℓ-suc ℓ)) where
    field
      Φ       : CS.S → CS.S
      ΦFo     : Formula CS.S 2
```

<!--en-->
The formula defines `Φ`{.Agda} in the following sense. The field `defines`{.Agda} says that `Φ Z`{.Agda} satisfies `ΦFo`{.Agda} at `Z`{.Agda}, and the field `only`{.Agda} says that every set `Z'`{.Agda} satisfying `ΦFo`{.Agda} at `Z`{.Agda} equals `Φ Z`{.Agda}. Together they say that `ΦFo`{.Agda} is the graph of `Φ`{.Agda}, which is the form that internal recursion along the natural numbers needs.
<!--zh-->
公式按如下意义定义 `Φ`{.Agda}。字段 `defines`{.Agda} 说 `Φ Z`{.Agda} 在 `Z`{.Agda} 处满足 `ΦFo`{.Agda}，字段 `only`{.Agda} 说在 `Z`{.Agda} 处满足 `ΦFo`{.Agda} 的每个集合 `Z'`{.Agda} 都等于 `Φ Z`{.Agda}。二者合起来说明 `ΦFo`{.Agda} 是 `Φ`{.Agda} 的图，这正是沿自然数的内部递归所需的形式。
<!--ja-->
論理式は次の意味で `Φ`{.Agda} を定義する。フィールド `defines`{.Agda} は `Φ Z`{.Agda} が `Z`{.Agda} で `ΦFo`{.Agda} を充足することを述べ、フィールド `only`{.Agda} は `Z`{.Agda} で `ΦFo`{.Agda} を充足する集合 `Z'`{.Agda} がすべて `Φ Z`{.Agda} に等しいことを述べる。二つを合わせると、`ΦFo`{.Agda} は `Φ`{.Agda} のグラフであり、これが自然数に沿った内部の再帰の必要とする形である。
<!--/-->

```agda
      defines : (Z : CS.S) → ⟨ (Φ Z ∷ Z ∷ []) ⊨ ΦFo ⟩♯
      only    : (Z Z' : CS.S) → ⟨ (Z' ∷ Z ∷ []) ⊨ ΦFo ⟩♯ → Z' ≡ Φ Z
```

<!--en-->
Two fields say what the step adds at least. The field `grows`{.Agda} says that every element of `Z`{.Agda} remains in `Φ Z`{.Agda}, and the field `junk`{.Agda} says that `∅`{.Agda}, the default element of the hull, belongs to `Φ Z`{.Agda} whatever `Z`{.Agda} is.
<!--zh-->
两个字段说明步骤至少添加什么。字段 `grows`{.Agda} 说 `Z`{.Agda} 的每个元素都留在 `Φ Z`{.Agda} 中，字段 `junk`{.Agda} 说无论 `Z`{.Agda} 是什么，壳的默认元素 `∅`{.Agda} 都属于 `Φ Z`{.Agda}。
<!--ja-->
二つのフィールドは、操作が少なくとも何を加えるかを述べる。フィールド `grows`{.Agda} は `Z`{.Agda} の各要素が `Φ Z`{.Agda} に残ることを、フィールド `junk`{.Agda} は包の既定の要素 `∅`{.Agda} が `Z`{.Agda} によらず `Φ Z`{.Agda} に属することを述べる。
<!--/-->

```agda
      grows   : (Z : CS.S) (z : S) → z ∈ᵗ Z .fst → z ∈ᵗ (Φ Z) .fst
      junk    : (Z : CS.S) → ∅ ∈ᵗ (Φ Z) .fst
```

<!--en-->
The field `least`{.Agda} says that the step adds the least witnesses: if a parameter-free formula `ψ`{.Agda} with `suc k`{.Agda} variables has a witness at parameters `vs`{.Agda} drawn from `Z`{.Agda}, then its least witness `search k ψ vs w`{.Agda} belongs to `Φ Z`{.Agda}.
<!--zh-->
字段 `least`{.Agda} 说步骤添加最小见证：若含 `suc k`{.Agda} 个变元的无参公式 `ψ`{.Agda} 在取自 `Z`{.Agda} 的参数 `vs`{.Agda} 处有见证，则它的最小见证 `search k ψ vs w`{.Agda} 属于 `Φ Z`{.Agda}。
<!--ja-->
フィールド `least`{.Agda} は、操作が最小の証人を加えることを述べる。`suc k`{.Agda} 個の変数をもつ無パラメータ論理式 `ψ`{.Agda} が、`Z`{.Agda} から取られたパラメータ `vs`{.Agda} で証人をもつなら、その最小の証人 `search k ψ vs w`{.Agda} は `Φ Z`{.Agda} に属する。
<!--/-->

```agda
      least   : (Z : CS.S) (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec SL k)
              → From Z vs → (w : Sat k ψ vs) → (search k ψ vs w) .fst ∈ᵗ (Φ Z) .fst
```

<!--en-->
The field `out`{.Agda} is the converse and bounds the step from above. If the elements of `Z`{.Agda} lie in the stage `Lset lam`{.Agda}, then every element of `Φ Z`{.Agda} reads from `Z`{.Agda}, in the sense of a sheaf existential. Hence the step adds nothing but the default element and least witnesses, and this is what keeps the union of the iterates inside the hull.
<!--zh-->
字段 `out`{.Agda} 是逆命题，从上方限定步骤。若 `Z`{.Agda} 的元素都在[层]{.term-ref #stage} `Lset lam`{.Agda} 内，则 `Φ Z`{.Agda} 的每个元素在层化存在量化的意义下都可从 `Z`{.Agda} 读出。因此步骤除默认元素与最小见证之外不添加任何东西，这正是各次迭代的并保持在壳之内的原因。
<!--ja-->
フィールド `out`{.Agda} は逆であり、操作を上から抑える。`Z`{.Agda} の要素が段階 `Lset lam`{.Agda} に入っているなら、`Φ Z`{.Agda} の各要素は、層化存在量化の意味で、`Z`{.Agda} から読み取れる。したがって操作は既定の要素と最小の証人のほかには何も加えず、これが反復の和集合を包の内部に留める。
<!--/-->

```agda
      out     : (Z : CS.S) → ((z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
              → (z : S) → z ∈ᵗ (Φ Z) .fst → ∥ Reads Z z ∥♯[ ℓ ]
```

<!--en-->
### The union of the iterates

Given a closure step, the module `HullIter`{.Agda} proves that the union of its iterates is the hull. It takes a proof that `X`{.Agda} is constructible and a record `P`{.Agda} of type `StepPack`{.Agda}. Constructibility of `X`{.Agda} is needed because the internal recursion starts from an element of `L`.
<!--zh-->
### 迭代的并

给定一个闭包步骤，模块 `HullIter`{.Agda} 证明它的各次迭代的并就是壳。它接收 `X`{.Agda} 可构造的证明，以及类型为 `StepPack`{.Agda} 的记录 `P`{.Agda}。需要 `X`{.Agda} 可构造，是因为内部递归从 `L` 的一个元素出发。
<!--ja-->
### 反復の和集合

閉包の一ステップが与えられたとき、モジュール `HullIter`{.Agda} は、その反復の和集合が包であることを証明する。引数は `X`{.Agda} が構成可能であることの証明と、型 `StepPack`{.Agda} のレコード `P`{.Agda} である。`X`{.Agda} の構成可能性が要るのは、内部の再帰が `L` の要素から始まるからである。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module HullIter (X-isL : ⟨ isL X ⟩) (P : StepPack) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
Opening the record `P`{.Agda} brings its fields into scope.
<!--zh-->
打开记录 `P`{.Agda} 就把它的字段带入作用域。
<!--ja-->
レコード `P`{.Agda} を開くと、そのフィールドが使えるようになる。
<!--/-->

```agda
    open StepPack P
```

<!--en-->
The start of the iteration is `X`{.Agda}, as an element of `CS.S`{.Agda} paired with its constructibility proof.
<!--zh-->
迭代的起点是 `X`{.Agda}，作为 `CS.S`{.Agda} 的元素，配上它的可构造性证明。
<!--ja-->
反復の出発点は `X`{.Agda} であり、構成可能性の証明を添えた `CS.S`{.Agda} の要素である。
<!--/-->

```agda
    Xʟ : CS.S
    Xʟ = X , X-isL
```

<!--en-->
The module `Iterate`{.Agda}, from the chapter on recursion along the finite ordinals, internalizes the iterates of a step. Its inputs are the start `Xʟ`{.Agda}, the formula `ΦFo`{.Agda}, the function `Φ`{.Agda} and the two hypotheses `defines`{.Agda} and `only`{.Agda}, which say that the formula defines the function. It returns the iterates `it`{.Agda}, the set `iter`{.Agda} of pairs of a numeral with the corresponding iterate and its rules `iter-in`{.Agda} and `iter-out`{.Agda}, and the union `iterUnion`{.Agda} of the iterates with its rules `iterUnion-in`{.Agda} and `iterUnion-out`{.Agda}. The type `Num`{.Agda} and the lemma `ω-num`{.Agda} read an element of the internal natural numbers as a numeral. Its module `Closure`{.Agda}, applied to the field `grows`{.Agda}, gives `it-up`{.Agda}: a member of an iterate remains a member of every later iterate.
<!--zh-->
模块 `Iterate`{.Agda} 来自讲沿有限序数递归的那一章，它把步骤的各次迭代内部化。它的输入是起点 `Xʟ`{.Agda}、公式 `ΦFo`{.Agda}、函数 `Φ`{.Agda}，以及两条假设 `defines`{.Agda} 与 `only`{.Agda}，它们说明公式定义这个函数。它交回迭代 `it`{.Agda}、由数码与对应迭代配成的有序对所成的集合 `iter`{.Agda} 及其规则 `iter-in`{.Agda} 与 `iter-out`{.Agda}，以及各次迭代的并 `iterUnion`{.Agda} 及其规则 `iterUnion-in`{.Agda} 与 `iterUnion-out`{.Agda}。类型 `Num`{.Agda} 与引理 `ω-num`{.Agda} 把内部自然数的元素读作数码。它的模块 `Closure`{.Agda} 用于字段 `grows`{.Agda}，给出 `it-up`{.Agda}：迭代的成员仍是此后每次迭代的成员。
<!--ja-->
モジュール `Iterate`{.Agda} は有限順序数に沿った再帰の章から来て、操作の反復を内部化する。その入力は出発点 `Xʟ`{.Agda}、論理式 `ΦFo`{.Agda}、関数 `Φ`{.Agda}、そして論理式が関数を定義することを述べる二つの仮定 `defines`{.Agda} と `only`{.Agda} である。返すのは、反復 `it`{.Agda}、数項と対応する反復の対の集合 `iter`{.Agda} とその規則 `iter-in`{.Agda}、`iter-out`{.Agda}、そして反復の和集合 `iterUnion`{.Agda} とその規則 `iterUnion-in`{.Agda}、`iterUnion-out`{.Agda} である。型 `Num`{.Agda} と補題 `ω-num`{.Agda} は、内部の自然数の要素を数項として読む。そのモジュール `Closure`{.Agda} をフィールド `grows`{.Agda} に適用すると `it-up`{.Agda} が得られる。反復の要素は、以後のすべての反復の要素であり続ける。
<!--/-->

```agda
    module It = Iterate Xʟ ΦFo Φ defines only
      using ( it; module Closure; iterUnion; iterUnion-in; iterUnion-out; iter; iter-in; iter-out; ω-num; Num )
    module Cl = It.Closure (λ Z z → grows Z (z .fst)) using ( it-up )
```

<!--en-->
**Definition** (`hullStep`{.Agda}) The `n`{.Agda}-th iterate is `hullStep n`{.Agda}, an element of `CS.S`{.Agda}: the step `Φ`{.Agda} applied `n`{.Agda} times to the start.
<!--zh-->
**定义** (`hullStep`{.Agda}) 第 `n`{.Agda} 次迭代是 `hullStep n`{.Agda}，是 `CS.S`{.Agda} 的元素：对起点施行 `n`{.Agda} 次步骤 `Φ`{.Agda}。
<!--ja-->
**定義** (`hullStep`{.Agda}) 第 `n`{.Agda} 回の反復は `hullStep n`{.Agda} であり、`CS.S`{.Agda} の要素である。出発点に操作 `Φ`{.Agda} を `n`{.Agda} 回施したものである。
<!--/-->

```agda
    hullStep : ℕ → CS.S
    hullStep = It.it
```

<!--en-->
**Lemma** (`hullStep-suc`{.Agda}) The iterate `hullStep (suc n)`{.Agda} is `Φ (hullStep n)`{.Agda}. The equation holds by `refl`{.Agda}, because the iteration of the recursion chapter computes its successor stage by applying the step.
<!--zh-->
**引理** (`hullStep-suc`{.Agda}) 迭代 `hullStep (suc n)`{.Agda} 就是 `Φ (hullStep n)`{.Agda}。这条等式由 `refl`{.Agda} 成立，因为递归那一章的迭代是通过施行步骤来计算后继一步的。
<!--ja-->
**補題** (`hullStep-suc`{.Agda}) 反復 `hullStep (suc n)`{.Agda} は `Φ (hullStep n)`{.Agda} である。この等式は `refl`{.Agda} で成り立つ。再帰の章の反復が、後者の段階を操作の適用によって計算するからである。
<!--/-->

```agda
    hullStep-suc : (n : ℕ) → hullStep (suc n) ≡ Φ (hullStep n)
    hullStep-suc n = refl
```

<!--en-->
**Lemma** (`hullStep-≤`{.Agda}) The iterates grow: if `n ≤ n'`{.Agda}, every element of `hullStep n`{.Agda} is an element of `hullStep n'`{.Agda}.
<!--zh-->
**引理** (`hullStep-≤`{.Agda}) 各次迭代递增：若 `n ≤ n'`{.Agda}，则 `hullStep n`{.Agda} 的每个元素都是 `hullStep n'`{.Agda} 的元素。
<!--ja-->
**補題** (`hullStep-≤`{.Agda}) 反復は増大する。`n ≤ n'`{.Agda} なら、`hullStep n`{.Agda} の各要素は `hullStep n'`{.Agda} の要素である。
<!--/-->

```agda
    hullStep-≤ : (n n' : ℕ) → n ≤ n' → (z : S)
               → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ (hullStep n') .fst
```

<!--en-->
**Proof** The order `n ≤ n'`{.Agda} is given by a number `k`{.Agda} and an equation `e`{.Agda} that `k + n`{.Agda} is `n'`{.Agda}. The lemma `it-up`{.Agda} moves `z`{.Agda} from `hullStep n`{.Agda} to `hullStep (k + n)`{.Agda}, and `subst`{.Agda} along `e`{.Agda} replaces `k + n`{.Agda} by `n'`{.Agda}.
<!--zh-->
**证明** 序 `n ≤ n'`{.Agda} 由数 `k`{.Agda} 和等式 `e`{.Agda} 给出，等式说 `k + n`{.Agda} 等于 `n'`{.Agda}。引理 `it-up`{.Agda} 把 `z`{.Agda} 从 `hullStep n`{.Agda} 移到 `hullStep (k + n)`{.Agda}，沿 `e`{.Agda} 的 `subst`{.Agda} 再把 `k + n`{.Agda} 换成 `n'`{.Agda}。
<!--ja-->
**証明** 順序 `n ≤ n'`{.Agda} は、数 `k`{.Agda} と、`k + n`{.Agda} が `n'`{.Agda} に等しいという等式 `e`{.Agda} で与えられる。補題 `it-up`{.Agda} が `z`{.Agda} を `hullStep n`{.Agda} から `hullStep (k + n)`{.Agda} へ移し、`e`{.Agda} に沿った `subst`{.Agda} が `k + n`{.Agda} を `n'`{.Agda} に置き換える。
<!--/-->

```agda
    hullStep-≤ n n' (k , e) z h =
      subst (λ m → z ∈ᵗ (hullStep m) .fst) e (Cl.it-up n k (z , zL) h)
```

<!--en-->
The lemma `it-up`{.Agda} speaks about constructible sets, so `z`{.Agda} must be given with a proof `zL`{.Agda} of constructibility. It holds by the transitivity of `L`, since `z`{.Agda} is a member of the constructible set `hullStep n`{.Agda}.
<!--zh-->
引理 `it-up`{.Agda} 谈论可构造集合，所以 `z`{.Agda} 必须带上可构造性证明 `zL`{.Agda}。它由 `L` 的传递性成立，因为 `z`{.Agda} 是可构造集合 `hullStep n`{.Agda} 的成员。
<!--ja-->
補題 `it-up`{.Agda} は構成可能集合について述べるので、`z`{.Agda} は構成可能性の証明 `zL`{.Agda} とともに与えなければならない。`z`{.Agda} は構成可能集合 `hullStep n`{.Agda} の要素なので、`L` の推移性によりそれが成り立つ。
<!--/-->

```agda
      where
      zL : ⟨ isL z ⟩
      zL = isL-trans {x = (hullStep n) .fst} {y = z} h ((hullStep n) .snd)
```

<!--en-->
**Construction** (`depth`{.Agda} `depths`{.Agda}) A code has a finite depth that says in which iterate its value appears. The two functions are mutually recursive, because a witness code carries a vector of codes.

- `depth`{.Agda} The depth of `base m`{.Agda} is zero, and the depth of `wit k ψ cs`{.Agda} is one more than the depth of its vector of subcodes.
- `depths`{.Agda} The depth of a vector of codes is the maximum of the depths of its entries, and the depth of the empty vector is zero.
<!--zh-->
**构造** (`depth`{.Agda} `depths`{.Agda}) 码有有限的深度，它说明码的值出现在哪一次迭代中。由于见证码带有一个码的向量，这两个函数是互递归的。

- `depth`{.Agda} `base m`{.Agda} 的深度是零，`wit k ψ cs`{.Agda} 的深度比它的子码向量的深度大一。
- `depths`{.Agda} 码的向量的深度是各分量深度的最大值，空向量的深度是零。
<!--ja-->
**構成** (`depth`{.Agda} `depths`{.Agda}) 符号には有限の深さがあり、その値がどの反復で現れるかを表す。証人の符号が符号のベクトルを含むので、二つの関数は相互再帰になる。

- `depth`{.Agda} `base m`{.Agda} の深さは 0 であり、`wit k ψ cs`{.Agda} の深さは、その部分符号のベクトルの深さより一大きい。
- `depths`{.Agda} 符号のベクトルの深さは各成分の深さの最大値であり、空のベクトルの深さは 0 である。
<!--/-->

```agda
    mutual
      depth : Code → ℕ
      depth (base m) = 0
      depth (wit k ψ cs) = suc (depths cs)
```

<!--en-->
The function `depths`{.Agda} gives the empty vector the depth zero, and a vector with head `c`{.Agda} and tail `cs`{.Agda} the maximum of `depth c`{.Agda} and `depths cs`{.Agda}.
<!--zh-->
函数 `depths`{.Agda} 给空向量深度零，给首项为 `c`{.Agda}、尾部为 `cs`{.Agda} 的向量以 `depth c`{.Agda} 与 `depths cs`{.Agda} 的最大值。
<!--ja-->
関数 `depths`{.Agda} は空のベクトルに深さ 0 を与え、先頭が `c`{.Agda}、後尾が `cs`{.Agda} のベクトルに `depth c`{.Agda} と `depths cs`{.Agda} の最大値を与える。
<!--/-->

```agda
      depths : {m : ℕ} → Vec Code m → ℕ
      depths [] = 0
      depths (c ∷ cs) = max (depth c) (depths cs)
```

<!--en-->
### Every code is evaluated in an iterate

The first inclusion, of the hull in the union of the iterates, says that the value of a code of depth `n`{.Agda} belongs to `hullStep n`{.Agda}. It is proved by recursion on the code. The case of a witness code splits according to whether its formula has a witness at the values of its parameters. No decision of this question is available, but the proposition has a small copy, `Sat-small`{.Agda}, and a case distinction on a proposition with a small copy is possible when the goal is null, by `byCasesˢ`{.Agda}. The proposition is needed as an element of `hProp (ℓ-suc ℓ)`{.Agda}.

**Definition** (`SatP`{.Agda}) The proposition `SatP k ψ vs`{.Agda} is `Sat k ψ vs`{.Agda} as a proposition: a sheaf existential of an element of `SL`{.Agda} that satisfies `ψ`{.Agda} when placed before `vs`{.Agda}.
<!--zh-->
### 每个码都在某次迭代中求值

第一个包含关系，即壳含于各次迭代的并，说深度为 `n`{.Agda} 的码的值属于 `hullStep n`{.Agda}。它沿码的结构递归证明。见证码的情形依其公式在参数的值处是否有见证而分情形。这个问题没有判定，但该命题有小副本 `Sat-small`{.Agda}，而对有小副本的命题，当目标是零化命题时可以分情形，用的是 `byCasesˢ`{.Agda}。这个命题需要取作 `hProp (ℓ-suc ℓ)`{.Agda} 的元素。

**定义** (`SatP`{.Agda}) 命题 `SatP k ψ vs`{.Agda} 就是作为命题的 `Sat k ψ vs`{.Agda}：存在 `SL`{.Agda} 的元素放在 `vs`{.Agda} 之前满足 `ψ`{.Agda} 的层化存在量化。
<!--ja-->
### どの符号もある反復で評価される

第一の包含、すなわち包が反復の和集合に含まれることは、深さ `n`{.Agda} の符号の値が `hullStep n`{.Agda} に属することを述べる。これは符号に沿った再帰で証明する。証人の符号の場合は、その論理式がパラメータの値で証人をもつかどうかで場合分けされる。この問いに判定はないが、命題は小さな複製 `Sat-small`{.Agda} をもち、小さな複製をもつ命題についての場合分けは、目標が零化命題であれば `byCasesˢ`{.Agda} で可能である。この命題は `hProp (ℓ-suc ℓ)`{.Agda} の要素として必要になる。

**定義** (`SatP`{.Agda}) 命題 `SatP k ψ vs`{.Agda} は命題としての `Sat k ψ vs`{.Agda} である。すなわち、`vs`{.Agda} の前に置いた `SL`{.Agda} のある要素が `ψ`{.Agda} を充足するという層化存在量化である。
<!--/-->

```agda
    SatP : (k : ℕ) → Formula (⊥* {ℓ}) (suc k) → Vec SL k → hProp (ℓ-suc ℓ)
    SatP k ψ vs = ∥ Σ[ a ∶ SL ] ⟨ (a ∷ vs) ⊨₀ ψ ⟩♯ ∥♯ₚ[ ℓ ]
```

<!--en-->
**Lemma** (`hullStep-in`{.Agda}) The value of every code `c`{.Agda} belongs to the iterate of its depth. The lemma is proved together with `vals-in`{.Agda}, which says the same for a vector of codes, because a witness code contains one. **Proof** By recursion on `c`{.Agda}. For `base m`{.Agda}, the value is the generator named by `m`{.Agda}, which is a member of `X`{.Agda}, the iterate `hullStep 0`{.Agda}, by `member X m`{.Agda}.
<!--zh-->
**引理** (`hullStep-in`{.Agda}) 每个码 `c`{.Agda} 的值都属于它的深度所对应的迭代。该引理与 `vals-in`{.Agda} 一并证明，后者对码的向量陈述同样的事，因为见证码含有一个向量。**证明** 对 `c`{.Agda} 递归。对 `base m`{.Agda}，值是 `m`{.Agda} 所命名的生成元，由 `member X m`{.Agda} 它是 `X`{.Agda}，即迭代 `hullStep 0`{.Agda}，的成员。
<!--ja-->
**補題** (`hullStep-in`{.Agda}) どの符号 `c`{.Agda} の値も、その深さに対応する反復に属する。この補題は、符号のベクトルについて同じことを述べる `vals-in`{.Agda} と一緒に証明する。証人の符号がベクトルを含むからである。**証明** `c`{.Agda} についての再帰による。`base m`{.Agda} では、値は `m`{.Agda} が名指す生成元であり、`member X m`{.Agda} により `X`{.Agda}、すなわち反復 `hullStep 0`{.Agda}、の要素である。
<!--/-->

```agda
    mutual
      hullStep-in : (c : Code) → (val c) .fst ∈ᵗ (hullStep (depth c)) .fst
      hullStep-in (base m) = member X m
```

<!--en-->
For a witness code `wit k ψ cs`{.Agda}, the subcodes `cs`{.Agda} have their values in `hullStep n`{.Agda}, where `n`{.Agda} is the depth of `cs`{.Agda}, by `vals-in`{.Agda}. The goal is the membership of the value in `hullStep (suc n)`{.Agda}. It is a membership and hence null, so `byCasesˢ`{.Agda}, with the small copy `Sat-small`{.Agda}, splits it into the case `inSat`{.Agda} where the formula has a witness and the case `inUnsat`{.Agda} where it does not.
<!--zh-->
对见证码 `wit k ψ cs`{.Agda}，由 `vals-in`{.Agda}，子码 `cs`{.Agda} 的值都在 `hullStep n`{.Agda} 中，其中 `n`{.Agda} 是 `cs`{.Agda} 的深度。目标是值属于 `hullStep (suc n)`{.Agda}。它是成员关系，因而是零化命题，所以 `byCasesˢ`{.Agda} 借小副本 `Sat-small`{.Agda} 把它分成公式有见证的情形 `inSat`{.Agda} 与没有见证的情形 `inUnsat`{.Agda}。
<!--ja-->
証人の符号 `wit k ψ cs`{.Agda} では、`vals-in`{.Agda} により、部分符号 `cs`{.Agda} の値は `hullStep n`{.Agda} に入る。ここで `n`{.Agda} は `cs`{.Agda} の深さである。目標は、値が `hullStep (suc n)`{.Agda} に属することである。これは所属であり零化命題なので、`byCasesˢ`{.Agda} が小さな複製 `Sat-small`{.Agda} を使って、論理式が証人をもつ場合 `inSat`{.Agda} ともたない場合 `inUnsat`{.Agda} に分ける。
<!--/-->

```agda
      hullStep-in (wit k ψ cs) =
        byCasesˢ (SatP k ψ (vals cs)) (Sat-small k ψ (vals cs)) (((val (wit k ψ cs)) .fst ∈ (hullStep (suc (depths cs))) .fst) .fst)
          (((val (wit k ψ cs)) .fst ∈ (hullStep (suc (depths cs))) .fst) .snd) inSat inUnsat
```

<!--en-->
We write `n`{.Agda} for the depth of the vector of subcodes.
<!--zh-->
我们把子码向量的深度记作 `n`{.Agda}。
<!--ja-->
部分符号のベクトルの深さを `n`{.Agda} と書く。
<!--/-->

```agda
        where
        n : ℕ
        n = depths cs
```

<!--en-->
If the formula has a witness `w`{.Agda}, the value of the code is the least witness, by `val-wit`{.Agda}. The field `least`{.Agda} of the step puts the least witness in `Φ (hullStep n)`{.Agda}, which is `hullStep (suc n)`{.Agda}, because the parameters `vals cs`{.Agda} are drawn from `hullStep n`{.Agda} by `vals-in cs`{.Agda}.
<!--zh-->
若公式有见证 `w`{.Agda}，则由 `val-wit`{.Agda}，该码的值是最小见证。因为由 `vals-in cs`{.Agda}，参数 `vals cs`{.Agda} 取自 `hullStep n`{.Agda}，步骤的字段 `least`{.Agda} 把最小见证放进 `Φ (hullStep n)`{.Agda}，也就是 `hullStep (suc n)`{.Agda}。
<!--ja-->
論理式が証人 `w`{.Agda} をもつなら、`val-wit`{.Agda} により、符号の値は最小の証人である。`vals-in cs`{.Agda} によりパラメータ `vals cs`{.Agda} は `hullStep n`{.Agda} から取られているので、操作のフィールド `least`{.Agda} が最小の証人を `Φ (hullStep n)`{.Agda}、すなわち `hullStep (suc n)`{.Agda} に入れる。
<!--/-->

```agda
        inSat : Sat k ψ (vals cs) → (val (wit k ψ cs)) .fst ∈ᵗ (hullStep (suc n)) .fst
        inSat w = subst (λ z → z .fst ∈ᵗ (hullStep (suc n)) .fst) (sym (val-wit k ψ cs w))
          (least (hullStep n) k ψ (vals cs) (vals-in cs) w)
```

<!--en-->
If the formula has no witness, the value of the code is the default element `∅`{.Agda}, by `val-unsat`{.Agda}, and the field `junk`{.Agda} puts `∅`{.Agda} in `Φ (hullStep n)`{.Agda}.
<!--zh-->
若公式没有见证，则由 `val-unsat`{.Agda}，该码的值是默认元素 `∅`{.Agda}，字段 `junk`{.Agda} 把 `∅`{.Agda} 放进 `Φ (hullStep n)`{.Agda}。
<!--ja-->
論理式が証人をもたないなら、`val-unsat`{.Agda} により、符号の値は既定の要素 `∅`{.Agda} であり、フィールド `junk`{.Agda} が `∅`{.Agda} を `Φ (hullStep n)`{.Agda} に入れる。
<!--/-->

```agda
        inUnsat : (Sat k ψ (vals cs) → ⊥₀) → (val (wit k ψ cs)) .fst ∈ᵗ (hullStep (suc n)) .fst
        inUnsat h = subst (λ z → z .fst ∈ᵗ (hullStep (suc n)) .fst) (sym (val-unsat k ψ cs h))
          (junk (hullStep n))
```

<!--en-->
**Lemma** (`vals-in`{.Agda}) The values of a vector of codes are drawn from the iterate at the depth of the vector. For the head `c`{.Agda}, the value lies in `hullStep (depth c)`{.Agda} by `hullStep-in c`{.Agda}, and `hullStep-≤`{.Agda} with `left-≤-max`{.Agda} carries it to the iterate at the maximum of the depths.
<!--zh-->
**引理** (`vals-in`{.Agda}) 码的向量的值取自该向量的深度所对应的迭代。对首项 `c`{.Agda}，由 `hullStep-in c`{.Agda} 其值在 `hullStep (depth c)`{.Agda} 中，`hullStep-≤`{.Agda} 配合 `left-≤-max`{.Agda} 再把它带到最大深度处的迭代。
<!--ja-->
**補題** (`vals-in`{.Agda}) 符号のベクトルの値は、そのベクトルの深さの反復から取られている。先頭 `c`{.Agda} については、`hullStep-in c`{.Agda} により値は `hullStep (depth c)`{.Agda} に入り、`hullStep-≤`{.Agda} と `left-≤-max`{.Agda} がそれを深さの最大値の反復へ運ぶ。
<!--/-->

```agda
      vals-in : {m : ℕ} (cs : Vec Code m) → From (hullStep (depths cs)) (vals cs)
      vals-in (c ∷ cs) zero =
        hullStep-≤ (depth c) (max (depth c) (depths cs)) left-≤-max ((val c) .fst) (hullStep-in c)
```

<!--en-->
For the entry at position `suc i`{.Agda} the induction hypothesis `vals-in cs i`{.Agda} gives membership in `hullStep (depths cs)`{.Agda}, and `hullStep-≤`{.Agda} with `right-≤-max`{.Agda} carries it to the same iterate.
<!--zh-->
对位置 `suc i`{.Agda} 的分量，归纳假设 `vals-in cs i`{.Agda} 给出它属于 `hullStep (depths cs)`{.Agda}，`hullStep-≤`{.Agda} 配合 `right-≤-max`{.Agda} 再把它带到同一次迭代。
<!--ja-->
位置 `suc i`{.Agda} の成分については、帰納法の仮定 `vals-in cs i`{.Agda} が `hullStep (depths cs)`{.Agda} への所属を与え、`hullStep-≤`{.Agda} と `right-≤-max`{.Agda} がそれを同じ反復へ運ぶ。
<!--/-->

```agda
      vals-in (c ∷ cs) (suc i) =
        hullStep-≤ (depths cs) (max (depth c) (depths cs)) right-≤-max
          ((lookup i (vals cs)) .fst) (vals-in cs i)
```

<!--en-->
### Every iterate lies in the hull

The converse inclusion says that every member of an iterate belongs to the hull. It is proved by induction on the iterate. For a member of the next iterate, the field `out`{.Agda} says that it is an old member, the default element, or a set searched from the old iterate. An old member is handled by the induction hypothesis. The other two cases need codes: the default element is the value of the code `wit 0 ⊥̇ []`{.Agda}, because `⊥̇`{.Agda} has no witness, and a set searched at parameters of the hull is the value of a witness code whose subcodes name the parameters. The helper facts for this are private.

**Lemma** (`choose`{.Agda}) Parameters in the hull have codes: if every entry of `vs`{.Agda} belongs to the hull, then, in the sense of a sheaf existential, there is a vector of codes `cs`{.Agda} with `vals cs ≡ vs`{.Agda}. **Proof** By induction on the vector.
<!--zh-->
### 每次迭代都在壳中

反向的包含关系说，迭代的每个成员都属于壳。它沿迭代归纳证明。对下一次迭代的成员，字段 `out`{.Agda} 说它是旧的成员、默认元素，或者是从旧的迭代中搜得的集合。旧成员由归纳假设处理。另外两种情形需要码：默认元素是码 `wit 0 ⊥̇ []`{.Agda} 的值，因为 `⊥̇`{.Agda} 没有见证；在壳的参数处搜得的集合，是某个见证码的值，该码的子码命名这些参数。为此用到的辅助事实是私有的。

**引理** (`choose`{.Agda}) 壳中的参数有码：若 `vs`{.Agda} 的每个分量都属于壳，则在层化存在量化的意义下，存在码的向量 `cs`{.Agda}，使 `vals cs ≡ vs`{.Agda}。**证明** 对向量归纳。
<!--ja-->
### どの反復も包に含まれる

逆向きの包含は、反復のどの要素も包に属することを述べる。これは反復についての帰納法で証明する。次の反復の要素については、フィールド `out`{.Agda} が、それが古い要素か、既定の要素か、古い反復から探索された集合であることを述べる。古い要素は帰納法の仮定で扱う。他の二つの場合には符号が要る。既定の要素は符号 `wit 0 ⊥̇ []`{.Agda} の値である。`⊥̇`{.Agda} が証人をもたないからである。包のパラメータでの探索で得られた集合は、証人の符号の値であり、その符号の部分符号がパラメータを名指す。このための補助的な事実は非公開である。

**補題** (`choose`{.Agda}) 包の中のパラメータには符号がある。`vs`{.Agda} の各成分が包に属するなら、層化存在量化の意味で、`vals cs ≡ vs`{.Agda} をみたす符号のベクトル `cs`{.Agda} が存在する。**証明** ベクトルについての帰納法による。
<!--/-->

```agda
    private
      choose : {k : ℕ} (vs : Vec SL k)
             → ((i : Fin k) → (lookup i vs) .fst ∈ᵗ Hull)
             → ∥ Σ[ cs ∶ Vec Code k ] (vals cs ≡ vs) ∥♯[ ℓ ]
```

<!--en-->
The empty vector of codes serves for the empty vector of parameters.
<!--zh-->
对空的参数向量，取空的码向量即可。
<!--ja-->
空のパラメータのベクトルには、空の符号のベクトルを取ればよい。
<!--/-->

```agda
      choose [] h = ∣ [] , refl ∣♯
```

<!--en-->
For `v ∷ vs`{.Agda}, the membership of `v`{.Agda} in the hull gives, by `hull-member`{.Agda}, a code `c`{.Agda} whose value is `v`{.Agda}, and the induction hypothesis gives codes `cs`{.Agda} for `vs`{.Agda}. The two existentials are combined by `bind♯`{.Agda} and `map♯`{.Agda}, and the equation of the heads is lifted from the underlying sets to elements of `SL`{.Agda} by `Σ≡Prop`{.Agda}, because membership in `Lset lam`{.Agda} is a proposition.
<!--zh-->
对 `v ∷ vs`{.Agda}，`v`{.Agda} 属于壳，由 `hull-member`{.Agda} 得到值为 `v`{.Agda} 的码 `c`{.Agda}，归纳假设给出 `vs`{.Agda} 的码 `cs`{.Agda}。两个存在量化由 `bind♯`{.Agda} 与 `map♯`{.Agda} 合并，首项的等式由 `Σ≡Prop`{.Agda} 从底层集合提升到 `SL`{.Agda} 的元素，因为属于 `Lset lam`{.Agda} 是命题。
<!--ja-->
`v ∷ vs`{.Agda} については、`v`{.Agda} が包に属することから、`hull-member`{.Agda} により値が `v`{.Agda} の符号 `c`{.Agda} が得られ、帰納法の仮定が `vs`{.Agda} の符号 `cs`{.Agda} を与える。二つの存在量化は `bind♯`{.Agda} と `map♯`{.Agda} で合わせ、先頭の等式は基礎となる集合から `SL`{.Agda} の要素へ `Σ≡Prop`{.Agda} で持ち上げる。`Lset lam`{.Agda} への所属が命題だからである。
<!--/-->

```agda
      choose (v ∷ vs) h = bind♯ (HSH.hull-member (v .fst) (h zero)) (λ { (c , ec) → map♯
        (λ { (cs , ecs) → (c ∷ cs)
           , cong₂ _∷_ (Σ≡Prop (λ z → (z ∈ Lset lam) .fst .snd) ec) ecs })
        (choose vs (λ i → h (suc i))) })
```

<!--en-->
**Lemma** (`search-val`{.Agda}) A least witness at parameters that are values of codes belongs to the hull: if `vals cs ≡ vs`{.Agda}, then `search k ψ vs w`{.Agda} belongs to the hull, for every `w`{.Agda}.
<!--zh-->
**引理** (`search-val`{.Agda}) 在码的值所成的参数处的最小见证属于壳：若 `vals cs ≡ vs`{.Agda}，则对每个 `w`{.Agda}，`search k ψ vs w`{.Agda} 属于壳。
<!--ja-->
**補題** (`search-val`{.Agda}) 符号の値であるパラメータでの最小の証人は包に属する。`vals cs ≡ vs`{.Agda} なら、すべての `w`{.Agda} について `search k ψ vs w`{.Agda} は包に属する。
<!--/-->

```agda
      search-val : (k : ℕ) (ψ : Formula (⊥* {ℓ}) (suc k)) (cs : Vec Code k) (vs : Vec SL k)
                 → vals cs ≡ vs → (w : Sat k ψ vs) → (search k ψ vs w) .fst ∈ᵗ Hull
```

<!--en-->
**Proof** Path induction `J`{.Agda} along the equation `vals cs ≡ vs`{.Agda} reduces the claim to the case `vs`{.Agda} equal to `vals cs`{.Agda}. There `val-wit`{.Agda} identifies the least witness with the value of the code `wit k ψ cs`{.Agda}, and `inHull`{.Agda} places that value in the hull.
<!--zh-->
**证明** 沿等式 `vals cs ≡ vs`{.Agda} 的路径归纳 `J`{.Agda}，把断言化为 `vs`{.Agda} 等于 `vals cs`{.Agda} 的情形。此时 `val-wit`{.Agda} 把最小见证与码 `wit k ψ cs`{.Agda} 的值等同，`inHull`{.Agda} 再把该值放进壳。
<!--ja-->
**証明** 等式 `vals cs ≡ vs`{.Agda} に沿ったパスの帰納法 `J`{.Agda} により、主張は `vs`{.Agda} が `vals cs`{.Agda} に等しい場合に帰着する。そこでは `val-wit`{.Agda} が最小の証人を符号 `wit k ψ cs`{.Agda} の値と同一視し、`inHull`{.Agda} がその値を包に入れる。
<!--/-->

```agda
      search-val k ψ cs vs e w =
        J (λ vs' e' → (w' : Sat k ψ vs') → (search k ψ vs' w') .fst ∈ᵗ Hull)
          (λ w' → subst (λ z → z .fst ∈ᵗ Hull) (val-wit k ψ cs w') (inHull (wit k ψ cs)))
          e w
```

<!--en-->
**Lemma** (`junk∈Hull`{.Agda}) The default element `∅`{.Agda} belongs to the hull. It is the value of the code `wit 0 ⊥̇ []`{.Agda}, by `val-unsat`{.Agda}, once the formula `⊥̇`{.Agda} has been shown to have no witness.
<!--zh-->
**引理** (`junk∈Hull`{.Agda}) 默认元素 `∅`{.Agda} 属于壳。只要证明公式 `⊥̇`{.Agda} 没有见证，由 `val-unsat`{.Agda}，`∅`{.Agda} 就是码 `wit 0 ⊥̇ []`{.Agda} 的值。
<!--ja-->
**補題** (`junk∈Hull`{.Agda}) 既定の要素 `∅`{.Agda} は包に属する。論理式 `⊥̇`{.Agda} が証人をもたないことが示されれば、`val-unsat`{.Agda} により、`∅`{.Agda} は符号 `wit 0 ⊥̇ []`{.Agda} の値である。
<!--/-->

```agda
      junk∈Hull : ∅ ∈ᵗ Hull
      junk∈Hull = subst (λ z → z .fst ∈ᵗ Hull) (val-unsat 0 ⊥̇ [] unsat) (inHull (wit 0 ⊥̇ []))
```

<!--en-->
The satisfaction of `⊥̇`{.Agda} is empty, so a witness `a`{.Agda} with its satisfaction `h`{.Agda} would give an element of the empty type `⊥*`{.Agda}, which `⊥*-rec`{.Agda} eliminates. The function `absurd♯`{.Agda} turns this refutation of the pair type into a refutation of the sheaf existential `Sat 0 ⊥̇ []`{.Agda}.
<!--zh-->
`⊥̇`{.Agda} 的满足关系是空的，所以见证 `a`{.Agda} 及其满足关系 `h`{.Agda} 会给出空类型 `⊥*`{.Agda} 的一个元素，而 `⊥*-rec`{.Agda} 消去它。函数 `absurd♯`{.Agda} 把这个对类型的反驳变成对层化存在量化 `Sat 0 ⊥̇ []`{.Agda} 的反驳。
<!--ja-->
`⊥̇`{.Agda} の充足は空なので、証人 `a`{.Agda} とその充足 `h`{.Agda} は空型 `⊥*`{.Agda} の要素を与えることになり、`⊥*-rec`{.Agda} がそれを除去する。関数 `absurd♯`{.Agda} は、この対の型の反駁を、層化存在量化 `Sat 0 ⊥̇ []`{.Agda} の反駁に変える。
<!--/-->

```agda
        where
        unsat : Sat 0 ⊥̇ [] → ⊥₀
        unsat = absurd♯ (λ { (a , h) → ⊥*-rec h })
```

<!--en-->
**Lemma** (`hullStep⊆Hull`{.Agda}) Every member of every iterate belongs to the hull. **Proof** By induction on `n`{.Agda}. At zero the iterate is `X`{.Agda}, which the hull contains by `X⊆M`{.Agda}.
<!--zh-->
**引理** (`hullStep⊆Hull`{.Agda}) 每次迭代的每个成员都属于壳。**证明** 对 `n`{.Agda} 归纳。在零处迭代是 `X`{.Agda}，由 `X⊆M`{.Agda} 壳包含它。
<!--ja-->
**補題** (`hullStep⊆Hull`{.Agda}) どの反復のどの要素も包に属する。**証明** `n`{.Agda} についての帰納法による。0 では反復は `X`{.Agda} であり、包は `X⊆M`{.Agda} によりそれを含む。
<!--/-->

```agda
    hullStep⊆Hull : (n : ℕ) (z : S) → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ Hull
    hullStep⊆Hull 0 z h = HSH.X⊆M z h
```

<!--en-->
At `suc n`{.Agda}, the field `out`{.Agda} applies to `hullStep n`{.Agda}, whose elements lie in the stage by the induction hypothesis and `Hull⊆L`{.Agda}. It says that, in the sense of a sheaf existential, the member `z`{.Agda} reads from `hullStep n`{.Agda}. The goal is a membership in the hull and so null, and `rec♯`{.Agda} opens the existential into the function `read`{.Agda}.
<!--zh-->
在 `suc n`{.Agda} 处，字段 `out`{.Agda} 用于 `hullStep n`{.Agda}，由归纳假设和 `Hull⊆L`{.Agda}，它的元素都在[层]{.term-ref #stage}中。它说在层化存在量化的意义下，成员 `z`{.Agda} 可从 `hullStep n`{.Agda} 读出。目标是属于壳，因而是零化命题，`rec♯`{.Agda} 把这个存在量化拆开，交给函数 `read`{.Agda}。
<!--ja-->
`suc n`{.Agda} では、フィールド `out`{.Agda} が `hullStep n`{.Agda} に適用される。帰納法の仮定と `Hull⊆L`{.Agda} により、その要素は段階に入っている。`out`{.Agda} は、層化存在量化の意味で、要素 `z`{.Agda} が `hullStep n`{.Agda} から読み取れることを述べる。目標は包への所属であり零化命題なので、`rec♯`{.Agda} が存在量化を開いて関数 `read`{.Agda} に渡す。
<!--/-->

```agda
    hullStep⊆Hull (suc n) z h = rec♯ ((z ∈ Hull) .fst) ((z ∈ Hull) .snd) read
      (out (hullStep n) (λ z' hz' → HSH.Hull⊆L z' (hullStep⊆Hull n z' hz')) z h)
      where
```

<!--en-->
The function `read`{.Agda} has three cases. If `z`{.Agda} is in `hullStep n`{.Agda}, the induction hypothesis applies. If `z`{.Agda} is the default element, `junk∈Hull`{.Agda} applies after transporting along the equation.
<!--zh-->
函数 `read`{.Agda} 有三种情形。若 `z`{.Agda} 在 `hullStep n`{.Agda} 中，归纳假设适用。若 `z`{.Agda} 是默认元素，沿等式传输后 `junk∈Hull`{.Agda} 适用。
<!--ja-->
関数 `read`{.Agda} には三つの場合がある。`z`{.Agda} が `hullStep n`{.Agda} にあれば、帰納法の仮定が適用できる。`z`{.Agda} が既定の要素なら、等式に沿って輸送した後に `junk∈Hull`{.Agda} が適用できる。
<!--/-->

```agda
      read : Reads (hullStep n) z → z ∈ᵗ Hull
      read (inl h') = hullStep⊆Hull n z h'
      read (inr (inl e)) = subst (λ t → t ∈ᵗ Hull) (sym e) junk∈Hull
```

<!--en-->
If `z`{.Agda} is searched from `hullStep n`{.Agda}, there are a formula `ψ`{.Agda}, parameters `vs`{.Agda} drawn from `hullStep n`{.Agda} with a witness `w`{.Agda}, and an equation `e`{.Agda} identifying `z`{.Agda} with the least witness. By the induction hypothesis every entry of `vs`{.Agda} lies in the hull, so `choose`{.Agda} gives codes `cs`{.Agda} for them, and `search-val`{.Agda} places the least witness in the hull. The equation `e`{.Agda} transports the membership to `z`{.Agda}.
<!--zh-->
若 `z`{.Agda} 是从 `hullStep n`{.Agda} 中搜得的，就有公式 `ψ`{.Agda}、取自 `hullStep n`{.Agda} 且有见证 `w`{.Agda} 的参数 `vs`{.Agda}，以及把 `z`{.Agda} 与最小见证等同的等式 `e`{.Agda}。由归纳假设，`vs`{.Agda} 的每个分量都在壳中，所以 `choose`{.Agda} 给出它们的码 `cs`{.Agda}，`search-val`{.Agda} 再把最小见证放进壳。等式 `e`{.Agda} 把这一成员关系传输给 `z`{.Agda}。
<!--ja-->
`z`{.Agda} が `hullStep n`{.Agda} から探索されたものなら、論理式 `ψ`{.Agda}、`hullStep n`{.Agda} から取られ証人 `w`{.Agda} をもつパラメータ `vs`{.Agda}、そして `z`{.Agda} を最小の証人と同一視する等式 `e`{.Agda} がある。帰納法の仮定により `vs`{.Agda} の各成分は包に入っているので、`choose`{.Agda} がそれらの符号 `cs`{.Agda} を与え、`search-val`{.Agda} が最小の証人を包に入れる。等式 `e`{.Agda} がこの所属を `z`{.Agda} へ輸送する。
<!--/-->

```agda
      read (inr (inr (k , ψ , vs , w , from , e))) =
        subst (λ t → t ∈ᵗ Hull) (sym e)
          (rec♯ (((search k ψ vs w) .fst ∈ Hull) .fst) (((search k ψ vs w) .fst ∈ Hull) .snd)
            (λ { (cs , ecs) → search-val k ψ cs vs ecs w })
            (choose vs (λ i → hullStep⊆Hull n ((lookup i vs) .fst) (from i))))
```

<!--en-->
**Definition** (`hullL`{.Agda}) The union of the iterates is the set `iterUnion`{.Agda} of `L`. It contains every member of every iterate, and nothing else.
<!--zh-->
**定义** (`hullL`{.Agda}) 各次迭代的并是 `L` 的集合 `iterUnion`{.Agda}。它含有每次迭代的每个成员，此外别无他物。
<!--ja-->
**定義** (`hullL`{.Agda}) 反復の和集合は `L` の集合 `iterUnion`{.Agda} である。それはどの反復のどの要素も含み、それ以外は含まない。
<!--/-->

```agda
    hullL : CS.S
    hullL = It.iterUnion
```

<!--en-->
**Theorem** (`hullL-spec`{.Agda}) The union of the iterates is the hull: the underlying set of `hullL`{.Agda} equals `Hull`{.Agda}. **Proof** By extensionality, `extensionalV`{.Agda}: the two sets have the same members, and the equation of truth values is proved from two implications.
<!--zh-->
**定理** (`hullL-spec`{.Agda}) 各次迭代的并就是壳：`hullL`{.Agda} 的底层集合等于 `Hull`{.Agda}。**证明** 由外延性 `extensionalV`{.Agda}：两个集合的成员相同，真值的等式由两个蕴涵证明。
<!--ja-->
**定理** (`hullL-spec`{.Agda}) 反復の和集合は包である。`hullL`{.Agda} の基礎となる集合は `Hull`{.Agda} に等しい。**証明** 外延性 `extensionalV`{.Agda} による。二つの集合は同じ要素をもち、真理値の等式は二つの含意から示される。
<!--/-->

```agda
    hullL-spec : hullL .fst ≡ Hull
    hullL-spec = extensionalV {a = hullL .fst} {b = Hull} (λ z → Ω♯⁺≡ (fwd z) (bwd z))
      where
```

<!--en-->
Forward, a member `z`{.Agda} of the union lies, by `iterUnion-out`{.Agda}, in some iterate in the sense of a sheaf existential. The lemma asks for `z`{.Agda} as an element of `CS.S`{.Agda}, and the transitivity of `L` supplies its constructibility, since `z`{.Agda} is a member of the constructible set `hullL`{.Agda}. Then `hullStep⊆Hull`{.Agda} puts `z`{.Agda} in the hull.
<!--zh-->
先看正向。并的成员 `z`{.Agda} 由 `iterUnion-out`{.Agda} 在层化存在量化的意义下属于某次迭代。该引理要求 `z`{.Agda} 作为 `CS.S`{.Agda} 的元素，而 `L` 的传递性提供它的可构造性，因为 `z`{.Agda} 是可构造集合 `hullL`{.Agda} 的成员。随后 `hullStep⊆Hull`{.Agda} 把 `z`{.Agda} 放进壳。
<!--ja-->
順方向では、和集合の要素 `z`{.Agda} は、`iterUnion-out`{.Agda} により、層化存在量化の意味である反復に属する。この補題は `z`{.Agda} を `CS.S`{.Agda} の要素として求めるが、`z`{.Agda} は構成可能集合 `hullL`{.Agda} の要素なので、`L` の推移性がその構成可能性を与える。続いて `hullStep⊆Hull`{.Agda} が `z`{.Agda} を包に入れる。
<!--/-->

```agda
      fwd : (z : S) → z ∈ᵗ hullL .fst → z ∈ᵗ Hull
      fwd z h = rec♯ ((z ∈ Hull) .fst) ((z ∈ Hull) .snd)
        (λ { (n , hn) → hullStep⊆Hull n z hn })
        (It.iterUnion-out (z , isL-trans {x = hullL .fst} {y = z} h (hullL .snd)) h)
```

<!--en-->
Backward, a member `z`{.Agda} of the hull is the value of some code `c`{.Agda}, by `hull-member`{.Agda}. By `hullStep-in`{.Agda} it belongs to the iterate of depth `depth c`{.Agda}, after transport along the equation of the value, and `iterUnion-in`{.Agda} puts it in the union.
<!--zh-->
再看反向。由 `hull-member`{.Agda}，壳的成员 `z`{.Agda} 是某个码 `c`{.Agda} 的值。由 `hullStep-in`{.Agda}，沿值的等式传输后，它属于深度为 `depth c`{.Agda} 的迭代，`iterUnion-in`{.Agda} 再把它放进并。
<!--ja-->
逆方向では、`hull-member`{.Agda} により、包の要素 `z`{.Agda} はある符号 `c`{.Agda} の値である。`hullStep-in`{.Agda} により、値の等式に沿って輸送すると、それは深さ `depth c`{.Agda} の反復に属し、`iterUnion-in`{.Agda} がそれを和集合に入れる。
<!--/-->

```agda
      bwd : (z : S) → z ∈ᵗ Hull → z ∈ᵗ hullL .fst
      bwd z h = rec♯ ((z ∈ hullL .fst) .fst) ((z ∈ hullL .fst) .snd)
        (λ { (c , ec) → It.iterUnion-in (depth c) zS
               (subst (λ t → t ∈ᵗ (hullStep (depth c)) .fst) ec (hullStep-in c)) })
        (HSH.hull-member z h)
```

<!--en-->
The element `zS`{.Agda} is `z`{.Agda} as an element of `CS.S`{.Agda}. Its constructibility comes from its membership in the stage, by `Hull⊆L`{.Agda} and `Lset→isL`{.Agda}.
<!--zh-->
元素 `zS`{.Agda} 是作为 `CS.S`{.Agda} 的元素的 `z`{.Agda}。它的可构造性来自它属于该[层]{.term-ref #stage}，由 `Hull⊆L`{.Agda} 与 `Lset→isL`{.Agda} 得出。
<!--ja-->
要素 `zS`{.Agda} は `CS.S`{.Agda} の要素としての `z`{.Agda} である。その構成可能性は、段階への所属から、`Hull⊆L`{.Agda} と `Lset→isL`{.Agda} によって得られる。
<!--/-->

```agda
        where
        zS : CS.S
        zS = z , Lset→isL lam ordλ z (HSH.Hull⊆L z h)
```

<!--en-->
**Corollary** (`M-isL`{.Agda}) The hull is constructible. This is the second of the two facts announced at the beginning of the chapter, and it is obtained by transporting the constructibility of `hullL`{.Agda} along `hullL-spec`{.Agda}.
<!--zh-->
**推论** (`M-isL`{.Agda}) 壳是可构造的。这是本章开头宣布的两个事实中的第二个，它由沿 `hullL-spec`{.Agda} 传输 `hullL`{.Agda} 的可构造性得到。
<!--ja-->
**系** (`M-isL`{.Agda}) 包は構成可能である。これは本章の冒頭で述べた二つの事実の第二であり、`hullL`{.Agda} の構成可能性を `hullL-spec`{.Agda} に沿って輸送して得られる。
<!--/-->

```agda
    M-isL : ⟨ isL HS.M ⟩
    M-isL = subst (λ t → ⟨ isL t ⟩) hullL-spec (hullL .snd)
```

</div>
</details>

<!--en-->
## A definable closure step

The least witness of a formula is a construction of the metatheory: `search`{.Agda} returns it when a witness exists. A closure step inside `L` needs more. It needs a formula in the language of set theory that says "the set `w`{.Agda} is a least witness of some parameter-free formula at parameters drawn from `Z`{.Agda}", with `Z`{.Agda} as a free variable. Then separation can collect these sets into `Φ Z`{.Agda}. The formula can be written because everything it mentions is available in `L` as a set:

- the stage `A`{.Agda} of the witnesses, as a constructible set;
- the well-order of the stage, as a set `Rel`{.Agda} of ordered pairs;
- the satisfaction of every parameter-free formula, as a set of coded environments, stored under a key in the internal graph `pairs`{.Agda} of the satisfaction table;
- environments, as sets coded by their graphs.

With these, the formula `witFo`{.Agda} says: there are a number `k`{.Agda}, a key `s`{.Agda} of a formula with `suc k`{.Agda} variables, a tuple `e`{.Agda} of `k`{.Agda} elements of `Z`{.Agda} and the satisfaction set `T`{.Agda} stored at `s`{.Agda}, such that the tuple `w`{.Agda} followed by `e`{.Agda} belongs to `T`{.Agda}, and no element of `A`{.Agda} below `w`{.Agda} in `Rel`{.Agda} does. The module `Build`{.Agda} constructs this formula, proves that it describes least witnesses in both directions, and assembles the record `StepPack`{.Agda} from it.
<!--zh-->
## 可定义的闭包步骤

公式的最小见证是元理论的构造：存在见证时 `search`{.Agda} 把它交回。`L` 内部的闭包步骤需要更多。它需要集合论语言中的一条公式，说「集合 `w`{.Agda} 是某条无参公式在取自 `Z`{.Agda} 的参数处的最小见证」，其中 `Z`{.Agda} 是自由变元。这样分离就可以把这些集合收集成 `Φ Z`{.Agda}。这条公式之所以写得出来，是因为它所提到的一切在 `L` 中都有集合形式：

- 见证所在的[层]{.term-ref #stage} `A`{.Agda}，作为可构造集合；
- 该[层]{.term-ref #stage}的良序，作为有序对的集合 `Rel`{.Agda}；
- 每条无参公式的满足关系，作为编码环境的集合，存放在满足关系表的内部图 `pairs`{.Agda} 中某个键之下；
- 环境，作为由其图编码的集合。

借助这些，公式 `witFo`{.Agda} 说：存在数 `k`{.Agda}、含 `suc k`{.Agda} 个变元的公式的键 `s`{.Agda}、由 `Z`{.Agda} 的 `k`{.Agda} 个元素组成的组 `e`{.Agda}，以及存放在 `s`{.Agda} 处的满足集 `T`{.Agda}，使得 `w`{.Agda} 接 `e`{.Agda} 的组属于 `T`{.Agda}，而 `A`{.Agda} 中在 `Rel`{.Agda} 下低于 `w`{.Agda} 的元素都不属于。模块 `Build`{.Agda} 构造这条公式，在两个方向上证明它刻画最小见证，并由它装配出记录 `StepPack`{.Agda}。
<!--ja-->
## 定義可能な閉包の一ステップ

論理式の最小の証人はメタ理論の構成であり、証人が存在するとき `search`{.Agda} がそれを返す。`L` の内部の閉包の一ステップにはそれ以上が要る。集合論の言語の論理式で、「集合 `w`{.Agda} は、`Z`{.Agda} から取られたパラメータでの、ある無パラメータ論理式の最小の証人である」と述べるものが要り、そこでは `Z`{.Agda} が自由変数である。そうすれば分出でこれらの集合を `Φ Z`{.Agda} に集められる。この論理式が書けるのは、それが言及するものがすべて `L` の中に集合として存在するからである。

- 証人の属する段階 `A`{.Agda}。構成可能集合として。
- 段階の整列順序。順序対の集合 `Rel`{.Agda} として。
- 各無パラメータ論理式の充足関係。符号化された環境の集合として、充足関係の表の内部のグラフ `pairs`{.Agda} の中の鍵の下に置かれる。
- 環境。そのグラフで符号化された集合として。

これらを使うと、論理式 `witFo`{.Agda} は次を述べる。数 `k`{.Agda}、`suc k`{.Agda} 個の変数をもつ論理式の鍵 `s`{.Agda}、`Z`{.Agda} の `k`{.Agda} 個の要素の組 `e`{.Agda}、そして `s`{.Agda} に置かれた充足集合 `T`{.Agda} が存在して、`w`{.Agda} に `e`{.Agda} を続けた組は `T`{.Agda} に属し、`A`{.Agda} の要素で `Rel`{.Agda} に関して `w`{.Agda} より下にあるものは、どれも属さない。モジュール `Build`{.Agda} はこの論理式を作り、それが両方向で最小の証人を記述することを証明し、そこからレコード `StepPack`{.Agda} を組み立てる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Build where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
### The stage, the order and the satisfaction sets

The ordinal `lam`{.Agda} is constructible, because every ordinal is (`isL-ord`{.Agda}). The first definitions package the stage and its order as elements of `L`.
<!--zh-->
### 层、良序与满足集

序数 `lam`{.Agda} 是可构造的，因为每个序数都是可构造的 (`isL-ord`{.Agda})。最初的定义把[层]{.term-ref #stage}及其良序包装成 `L` 的元素。
<!--ja-->
### 段階、順序、充足集合

順序数 `lam`{.Agda} は構成可能である。すべての順序数がそうだからである (`isL-ord`{.Agda})。最初の定義は、段階とその順序を `L` の要素として包む。
<!--/-->

```agda
    λ-isL : ⟨ isL lam ⟩
    λ-isL = isL-ord lam ordλ
```

<!--en-->
**Construction** (`A`{.Agda}) The stage `Lset lam`{.Agda}, packaged by `LsetS`{.Agda} as a constructible set, so that it can occur in a formula as a constant. It bounds the witnesses.
<!--zh-->
**构造** (`A`{.Agda}) [层]{.term-ref #stage} `Lset lam`{.Agda}，经 `LsetS`{.Agda} 包装成可构造集合，从而可以作为常元出现在公式中。它给见证设界。
<!--ja-->
**構成** (`A`{.Agda}) 段階 `Lset lam`{.Agda} を `LsetS`{.Agda} によって構成可能集合として包んだもの。これにより、論理式に定数として現れうる。証人の上界である。
<!--/-->

```agda
    A : CS.S
    A = LsetS lam ordλ
```

<!--en-->
The chapter on the satisfaction graph builds, for the constructible set `A`{.Agda}, the set `pairs`{.Agda} of ordered pairs of a key with the satisfaction set of the formula it codes. We use it with `pairs-in`{.Agda} and `pairs-out`{.Agda} as the rules of membership, and `valOf`{.Agda} with its unfolding `valOf≡`{.Agda} for the value at a key. The definability machinery of the stage `Lset lam`{.Agda}, `DefOf`{.Agda}, gives the satisfaction `_⊨ᵐ_`{.Agda} in the structure `𝒮M`{.Agda} of the stage, with the interpretation `ι`{.Agda} of constants and the module `SemanticsM`{.Agda}.
<!--zh-->
讲满足关系图的那一章，对可构造集合 `A`{.Agda} 构造集合 `pairs`{.Agda}，它由键与该键所编码公式的满足集配成的有序对组成。我们把 `pairs-in`{.Agda} 与 `pairs-out`{.Agda} 作为成员关系规则来用它，并用 `valOf`{.Agda} 及其展开 `valOf≡`{.Agda} 取键处的值。[层]{.term-ref #stage} `Lset lam`{.Agda} 的可定义性机制 `DefOf`{.Agda} 给出在该[层]{.term-ref #stage}的结构 `𝒮M`{.Agda} 中的满足关系 `_⊨ᵐ_`{.Agda}，连同常元的解释 `ι`{.Agda} 与模块 `SemanticsM`{.Agda}。
<!--ja-->
充足関係のグラフの章は、構成可能集合 `A`{.Agda} について集合 `pairs`{.Agda} を作る。その要素は、鍵と、その鍵が符号化する論理式の充足集合の順序対である。所属の規則として `pairs-in`{.Agda} と `pairs-out`{.Agda} を使い、鍵での値には `valOf`{.Agda} とその展開 `valOf≡`{.Agda} を使う。段階 `Lset lam`{.Agda} の定義可能性の道具立て `DefOf`{.Agda} は、段階の構造 `𝒮M`{.Agda} での充足関係 `_⊨ᵐ_`{.Agda} を、定数の解釈 `ι`{.Agda} とモジュール `SemanticsM`{.Agda} とともに与える。
<!--/-->

```agda
    module SM = SatGraph A using ( pairs; pairs-in; pairs-out; valOf; valOf≡ )
    module DA = DefOf (Lset lam) using ( ι; _⊨ᵐ_; 𝒮M; module SemanticsM )
```

<!--en-->
**Construction** (`C₀`{.Agda}) The set `AllCodes ∅ʟ`{.Agda} contains the keys, at every arity, of the formulas over the members of the empty set, that is, of the formulas without constants. A key is the numeral of an arity paired with a code.
<!--zh-->
**构造** (`C₀`{.Agda}) 集合 `AllCodes ∅ʟ`{.Agda} 含有空集的成员上的公式，即没有常元的公式，在每个元数下的键。键是元数的数码与码配成的对。
<!--ja-->
**構成** (`C₀`{.Agda}) 集合 `AllCodes ∅ʟ`{.Agda} は、空集合の要素の上の論理式、すなわち定数をもたない論理式の、各アリティでの鍵を含む。鍵とは、アリティの数項と符号の対である。
<!--/-->

```agda
    C₀ : CS.S
    C₀ = AllCodes ∅ʟ
```

<!--en-->
**Construction** (`Rel`{.Agda}) The well-order of the stage, which the metatheory has as the relation `orderAt`{.Agda}, has a representative `relL`{.Agda} in `L`: the set of coded pairs `pr b a`{.Agda} for the pairs `b`{.Agda} below `a`{.Agda} in the order of the stage. Its two readings, `relL-fill`{.Agda} and `relL-rep`{.Agda}, pass between a comparison of the metatheory and a pair of the set.
<!--zh-->
**构造** (`Rel`{.Agda}) [层]{.term-ref #stage}的良序在元理论中是关系 `orderAt`{.Agda}，在 `L` 中有代表 `relL`{.Agda}：对在该[层]{.term-ref #stage}的序中 `b`{.Agda} 低于 `a`{.Agda} 的每一对，取编码有序对 `pr b a`{.Agda}，它们所成的集合。它的两种读法 `relL-fill`{.Agda} 与 `relL-rep`{.Agda}，在元理论中的比较与集合中的有序对之间互相转换。
<!--ja-->
**構成** (`Rel`{.Agda}) 段階の整列順序は、メタ理論では関係 `orderAt`{.Agda} であり、`L` には代表 `relL`{.Agda} がある。段階の順序で `b`{.Agda} が `a`{.Agda} より下にある各組について、符号化された対 `pr b a`{.Agda} をとり、それらを集めた集合である。二つの読み方 `relL-fill`{.Agda} と `relL-rep`{.Agda} は、メタ理論での比較と集合の対の間を行き来する。
<!--/-->

```agda
    Rel : CS.S
    Rel = relL lam λ-isL ordλ
```

<!--en-->
**Construction** (`wL`{.Agda} `relOf-at`{.Agda})

- `wL`{.Agda} The well-order of the stage `Lset lam`{.Agda}, a strict well-order of the carrier `SL`{.Agda}. It is the order in which least witnesses are taken.
- `relOf-at`{.Agda} The relation of the metatheory that it induces on `SL`{.Agda}.
<!--zh-->
**构造** (`wL`{.Agda} `relOf-at`{.Agda})

- `wL`{.Agda} [层]{.term-ref #stage} `Lset lam`{.Agda} 的良序，是载体 `SL`{.Agda} 上的严格良序。最小见证就按这条序来取。
- `relOf-at`{.Agda} 它在 `SL`{.Agda} 上诱导的元理论中的关系。
<!--ja-->
**構成** (`wL`{.Agda} `relOf-at`{.Agda})

- `wL`{.Agda} 段階 `Lset lam`{.Agda} の整列順序で、台 `SL`{.Agda} 上の狭義整列順序である。最小の証人はこの順序で取られる。
- `relOf-at`{.Agda} それが `SL`{.Agda} の上に誘導する、メタ理論の関係。
<!--/-->

```agda
    wL : SWO♯ SL
    wL = orderAt lam ordλ

    relOf-at : SL → SL → Type (ℓ-suc ℓ)
    relOf-at = relOf wL
```

<!--en-->
**Lemma** (`pr-snd-isL`{.Agda}) If the ordered pair of `a`{.Agda} and `b`{.Agda} is constructible, so is `b`{.Agda}. The pair `pr a b`{.Agda} contains the unordered pair `⁅ a , b ⁆`{.Agda}, which contains `b`{.Agda}, and constructibility passes down membership twice, by the transitivity of `L`.
<!--zh-->
**引理** (`pr-snd-isL`{.Agda}) 若 `a`{.Agda} 与 `b`{.Agda} 的有序对是可构造的，则 `b`{.Agda} 也是。`pr a b`{.Agda} 含有无序对 `⁅ a , b ⁆`{.Agda}，后者含有 `b`{.Agda}，而可构造性由 `L` 的传递性沿成员关系向下传两次。
<!--ja-->
**補題** (`pr-snd-isL`{.Agda}) `a`{.Agda} と `b`{.Agda} の順序対が構成可能なら、`b`{.Agda} も構成可能である。`pr a b`{.Agda} は非順序対 `⁅ a , b ⁆`{.Agda} を含み、それが `b`{.Agda} を含む。構成可能性は `L` の推移性により、所属に沿って二度下へ伝わる。
<!--/-->

```agda
    pr-snd-isL : (a b : V♯) → ⟨ isL (pr a b) ⟩ → ⟨ isL b ⟩
    pr-snd-isL a b h =
      isL-trans {x = ⁅ a , b ⁆} {y = b} (pair← {a = a} {b = b} {z = b} ∣ inr refl ∣♯)
        (isL-trans {x = pr a b} {y = ⁅ a , b ⁆}
          (pair← {a = ⁅ a ⁆s} {b = ⁅ a , b ⁆} {z = ⁅ a , b ⁆} ∣ inr refl ∣♯) h)
```

<!--en-->
**Construction** (`nn`{.Agda}) The numeral `# k`{.Agda} of a natural number `k`{.Agda}, paired with its proof `numL k`{.Agda} of constructibility, is an element of `CS.S`{.Agda}. Numerals are the indices of environments and the arities of keys.
<!--zh-->
**构造** (`nn`{.Agda}) 自然数 `k`{.Agda} 的数码 `# k`{.Agda}，配上它的可构造性证明 `numL k`{.Agda}，是 `CS.S`{.Agda} 的元素。数码是环境的下标，也是键的元数。
<!--ja-->
**構成** (`nn`{.Agda}) 自然数 `k`{.Agda} の数項 `# k`{.Agda} に、構成可能性の証明 `numL k`{.Agda} を添えたものは、`CS.S`{.Agda} の要素である。数項は環境の添字であり、鍵のアリティである。
<!--/-->

```agda
    nn : ℕ → CS.S
    nn k = # k , numL k
```

<!--en-->
### Keys and satisfaction sets

The hull is built from formulas over the empty alphabet `⊥*`{.Agda}, whereas the satisfaction table of the stage is indexed by formulas whose constants are indices of the presentation of the stage. The empty map `ε′`{.Agda} relabels the first kind into the second. Since a formula over the empty alphabet has no constants, the relabelled formula says the same thing.
<!--zh-->
### 键与满足集

壳由空字母表 `⊥*`{.Agda} 上的公式构建，而该[层]{.term-ref #stage}的满足关系表以常元为该[层]{.term-ref #stage}呈现的下标的公式为索引。空映射 `ε′`{.Agda} 把前一种公式改名为后一种。空字母表上的公式没有常元，所以改名后的公式说的是同一件事。
<!--ja-->
### 鍵と充足集合

包は空のアルファベット `⊥*`{.Agda} 上の論理式から作られるが、段階の充足関係の表は、定数が段階の提示の添字であるような論理式で添字づけられる。空写像 `ε′`{.Agda} は前者を後者に改名する。空のアルファベット上の論理式は定数をもたないので、改名された論理式は同じことを述べる。
<!--/-->

```agda
    ε′ : ⊥* {ℓ} → ⟪ Lset lam ⟫
    ε′ = ⊥*-rec
```

<!--en-->
**Lemma** (`sat-bridge`{.Agda}) The satisfaction of a formula `χ`{.Agda} over the empty alphabet at an environment `δ`{.Agda} of the stage, in the term algebra of the hull, equals the satisfaction of the relabelled formula `mapFo ε′ χ`{.Agda} in the structure of the stage given by `DefOf`{.Agda}.
<!--zh-->
**引理** (`sat-bridge`{.Agda}) 空字母表上的公式 `χ`{.Agda} 在该[层]{.term-ref #stage}的环境 `δ`{.Agda} 处，在壳的项代数中的满足关系，等于改名后的公式 `mapFo ε′ χ`{.Agda} 在 `DefOf`{.Agda} 给出的该[层]{.term-ref #stage}的结构中的满足关系。
<!--ja-->
**補題** (`sat-bridge`{.Agda}) 空のアルファベット上の論理式 `χ`{.Agda} の、段階の環境 `δ`{.Agda} での、包の項代数における充足関係は、改名された論理式 `mapFo ε′ χ`{.Agda} の、`DefOf`{.Agda} が与える段階の構造における充足関係に等しい。
<!--/-->

```agda
    sat-bridge : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) (δ : Vec SL k)
               → (δ ⊨₀ χ) ≡ (δ DA.⊨ᵐ mapFo ε′ χ)
```

<!--en-->
**Proof** The first step replaces the interpretation of constants by the one that `DefOf`{.Agda} uses; two maps out of the empty alphabet are equal by function extensionality. The second step is the relabelling theorem `⊨-map`{.Agda}, which says that satisfaction is preserved when constants are relabelled along a map.
<!--zh-->
**证明** 第一步把常元的解释换成 `DefOf`{.Agda} 所用的解释：由函数外延性，空字母表出发的两个映射相等。第二步是常元改名定理 `⊨-map`{.Agda}，它说沿映射给常元改名时满足关系保持不变。
<!--ja-->
**証明** 第一段階は定数の解釈を `DefOf`{.Agda} が使う解釈に置き換える。空のアルファベットからの二つの写像は、関数の外延性により等しい。第二段階は定数の改名定理 `⊨-map`{.Agda} であり、写像に沿って定数を改名しても充足関係が保たれることを述べる。
<!--/-->

```agda
    sat-bridge k χ δ =
        cong (λ κ → let module I = DA.SemanticsM.At (⊥* {ℓ}) κ in δ I.⊨ χ)
          (funExt (λ b → ⊥*-rec b))
      ∙ sym (⊨-map DA.𝒮M ε′ DA.ι χ δ)
```

<!--en-->
**Construction** (`keyOf`{.Agda}) The key of a formula `χ`{.Agda} with `k`{.Agda} variables, in the satisfaction graph of `A`{.Agda}, is `keyS A (mapFo ε′ χ)`{.Agda}. The definition and the three facts about it that follow are `opaque`{.Agda}, so later proofs use keys only through them.
<!--zh-->
**构造** (`keyOf`{.Agda}) 含 `k`{.Agda} 个变元的公式 `χ`{.Agda} 在 `A`{.Agda} 的满足关系图中的键是 `keyS A (mapFo ε′ χ)`{.Agda}。该定义以及随后关于它的三条事实都是 `opaque`{.Agda} 的，所以后面的证明只通过它们使用键。
<!--ja-->
**構成** (`keyOf`{.Agda}) `k`{.Agda} 個の変数をもつ論理式 `χ`{.Agda} の、`A`{.Agda} の充足関係のグラフにおける鍵は `keyS A (mapFo ε′ χ)`{.Agda} である。この定義と、それについての続く三つの事実は `opaque`{.Agda} であり、以後の証明は鍵をそれらを通してだけ使う。
<!--/-->

```agda
    opaque
      keyOf : (k : ℕ) → Formula (⊥* {ℓ}) k → CS.S
      keyOf k χ = keyS A (mapFo ε′ χ)
```

<!--en-->
**Lemma** (`keyOf∈`{.Agda}) The key of `χ`{.Agda} belongs to `AllCodes A`{.Agda}, the domain of the satisfaction table.
<!--zh-->
**引理** (`keyOf∈`{.Agda}) `χ`{.Agda} 的键属于 `AllCodes A`{.Agda}，即满足关系表的论域。
<!--ja-->
**補題** (`keyOf∈`{.Agda}) `χ`{.Agda} の鍵は `AllCodes A`{.Agda}、すなわち充足関係の表の論域に属する。
<!--/-->

```agda
      keyOf∈ : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) → (keyOf k χ) .fst ∈ᵗ (AllCodes A) .fst
      keyOf∈ k χ = key∈AllCodes A (mapFo ε′ χ)
```

<!--en-->
**Lemma** (`keyOf≡`{.Agda}) The key is by definition `keyS A (mapFo ε′ χ)`{.Agda}. The equation holds by `refl`{.Agda} inside the `opaque`{.Agda} block, and it lets later arguments look through the seal.
<!--zh-->
**引理** (`keyOf≡`{.Agda}) 键按定义就是 `keyS A (mapFo ε′ χ)`{.Agda}。这条等式在 `opaque`{.Agda} 块内由 `refl`{.Agda} 成立，使后面的论证可以看透密封。
<!--ja-->
**補題** (`keyOf≡`{.Agda}) 鍵は定義により `keyS A (mapFo ε′ χ)`{.Agda} である。この等式は `opaque`{.Agda} ブロックの内部で `refl`{.Agda} により成り立ち、以後の議論が封印の中を見通せるようにする。
<!--/-->

```agda
      keyOf≡ : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) → keyOf k χ ≡ keyS A (mapFo ε′ χ)
      keyOf≡ k χ = refl
```

<!--en-->
**Lemma** (`keyOf-fst`{.Agda}) The set underlying the key is the ordered pair of the numeral `# k`{.Agda} and the canonical code `limitCode χ`{.Agda} of the formula. In particular it does not depend on the constants of the stage `A`{.Agda}. **Proof** The key is built from the code of the relabelled formula after its constants are embedded into `V♯`{.Agda}. Relabelling along `ε′`{.Agda} and then along the embedding `⟪ Lset lam ⟫↪`{.Agda} is relabelling along the composite, by `mapFo-comp`{.Agda}, and the composite is the empty map again, since its domain is empty.
<!--zh-->
**引理** (`keyOf-fst`{.Agda}) 键的底层集合是数码 `# k`{.Agda} 与公式的典范码 `limitCode χ`{.Agda} 的有序对。特别地，它不依赖[层]{.term-ref #stage} `A`{.Agda} 的常元。**证明** 键由改名后的公式在其常元嵌入 `V♯`{.Agda} 之后的码构造。先沿 `ε′`{.Agda} 再沿嵌入 `⟪ Lset lam ⟫↪`{.Agda} 改名，由 `mapFo-comp`{.Agda} 就是沿复合映射改名，而复合映射的论域为空，所以它仍是空映射。
<!--ja-->
**補題** (`keyOf-fst`{.Agda}) 鍵の基礎となる集合は、数項 `# k`{.Agda} と論理式の正準な符号 `limitCode χ`{.Agda} の順序対である。特に、それは段階 `A`{.Agda} の定数に依存しない。**証明** 鍵は、改名された論理式の、定数を `V♯`{.Agda} に埋め込んだ後の符号から作られる。`ε′`{.Agda} に沿い、続いて埋め込み `⟪ Lset lam ⟫↪`{.Agda} に沿って改名することは、`mapFo-comp`{.Agda} により合成写像に沿って改名することであり、合成写像は定義域が空なので、やはり空写像である。
<!--/-->

```agda
      keyOf-fst : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
                → (keyOf k χ) .fst ≡ pr (# k) ((limitCode χ) .fst)
      keyOf-fst k χ = cong (pr (# k)) (cong VCode.⌜_⌝
        ( mapFo-comp ε′ ⟪ Lset lam ⟫↪ χ
        ∙ cong (λ f → mapFo f χ) (funExt (λ b → ⊥*-rec b)) ))
```

<!--en-->
**Construction** (`Tof`{.Agda}) The value of the satisfaction table at the key of `χ`{.Agda} is the set `Tof k χ`{.Agda}: the set of coded environments that satisfy `χ`{.Agda}.
<!--zh-->
**构造** (`Tof`{.Agda}) 满足关系表在 `χ`{.Agda} 的键处的值是集合 `Tof k χ`{.Agda}：满足 `χ`{.Agda} 的编码环境所成的集合。
<!--ja-->
**構成** (`Tof`{.Agda}) 充足関係の表の `χ`{.Agda} の鍵での値は集合 `Tof k χ`{.Agda} である。`χ`{.Agda} を充足する符号化された環境の集合である。
<!--/-->

```agda
    Tof : (k : ℕ) → Formula (⊥* {ℓ}) k → CS.S
    Tof k χ = SM.valOf (keyOf k χ) (keyOf∈ k χ)
```

<!--en-->
**Lemma** (`Tof-pair`{.Agda}) The pair of the key of `χ`{.Agda} with `Tof k χ`{.Agda} belongs to `pairs`{.Agda}. This is the rule `pairs-in`{.Agda}.
<!--zh-->
**引理** (`Tof-pair`{.Agda}) `χ`{.Agda} 的键与 `Tof k χ`{.Agda} 的有序对属于 `pairs`{.Agda}。这就是规则 `pairs-in`{.Agda}。
<!--ja-->
**補題** (`Tof-pair`{.Agda}) `χ`{.Agda} の鍵と `Tof k χ`{.Agda} の順序対は `pairs`{.Agda} に属する。これは規則 `pairs-in`{.Agda} である。
<!--/-->

```agda
    Tof-pair : (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
             → pr ((keyOf k χ) .fst) ((Tof k χ) .fst) ∈ᵗ SM.pairs .fst
    Tof-pair k χ = SM.pairs-in (keyOf k χ) (keyOf∈ k χ)
```

<!--en-->
**Lemma** (`valOf-same`{.Agda}) The value of the table at a code `x`{.Agda} whose underlying set equals the key of `χ`{.Agda} is `Tof k χ`{.Agda}, whatever proof `m`{.Agda} of the membership of `x`{.Agda} in the domain is used.
<!--zh-->
**引理** (`valOf-same`{.Agda}) 对底层集合等于 `χ`{.Agda} 的键的码 `x`{.Agda}，表在 `x`{.Agda} 处的值就是 `Tof k χ`{.Agda}，无论用 `x`{.Agda} 属于论域的哪个证明 `m`{.Agda}。
<!--ja-->
**補題** (`valOf-same`{.Agda}) 基礎となる集合が `χ`{.Agda} の鍵に等しい符号 `x`{.Agda} での表の値は、`x`{.Agda} が論域に属することのどの証明 `m`{.Agda} を使っても `Tof k χ`{.Agda} である。
<!--/-->

```agda
    valOf-same : (x : CS.S) (m : x .fst ∈ᵗ (AllCodes A) .fst) (k : ℕ) (χ : Formula (⊥* {ℓ}) k)
               → x .fst ≡ (keyOf k χ) .fst → SM.valOf x m ≡ Tof k χ
```

<!--en-->
**Proof** Path induction `J`{.Agda} is applied to the equation of keys, lifted to an equation of elements of `CS.S`{.Agda} by `L≡`{.Agda}; it replaces `x`{.Agda} by the key of `χ`{.Agda}. In the base case the two proofs of membership are equal, because membership is a proposition, and `valOf x`{.Agda} respects the equality.
<!--zh-->
**证明** 对键之间的等式作路径归纳 `J`{.Agda}，该等式经 `L≡`{.Agda} 提升为 `CS.S`{.Agda} 的元素之间的等式；它把 `x`{.Agda} 换成 `χ`{.Agda} 的键。在基本情形中，两个成员关系证明相等，因为成员关系是命题，而 `valOf x`{.Agda} 尊重这条等式。
<!--ja-->
**証明** 鍵の間の等式にパスの帰納法 `J`{.Agda} を適用する。この等式は `L≡`{.Agda} で `CS.S`{.Agda} の要素の等式に持ち上げられ、`x`{.Agda} を `χ`{.Agda} の鍵に置き換える。基底の場合、所属の二つの証明は、所属が命題なので等しく、`valOf x`{.Agda} はその等式を保つ。
<!--/-->

```agda
    valOf-same x m k χ e =
      J (λ x' e' → (m' : x' .fst ∈ᵗ (AllCodes A) .fst) → SM.valOf x m ≡ SM.valOf x' m')
        (λ m' → cong (SM.valOf x) ((x .fst ∈ (AllCodes A) .fst) .fst .snd m m'))
        (L≡ {x = x} {y = keyOf k χ} e) (keyOf∈ k χ)
```

<!--en-->
**Lemma** (`sat-at`{.Agda}) A coded environment belongs to `Tof k χ`{.Agda} exactly when it satisfies `χ`{.Agda}: if the underlying set of `z`{.Agda} is the graph `graph A δ`{.Agda} of an environment `δ`{.Agda} of the stage, then the truth value of `z ∈ Tof k χ`{.Agda} equals `δ ⊨₀ χ`{.Agda}.
<!--zh-->
**引理** (`sat-at`{.Agda}) 编码环境属于 `Tof k χ`{.Agda}，当且仅当它满足 `χ`{.Agda}：若 `z`{.Agda} 的底层集合是该[层]{.term-ref #stage}的环境 `δ`{.Agda} 的图 `graph A δ`{.Agda}，则 `z ∈ Tof k χ`{.Agda} 的真值等于 `δ ⊨₀ χ`{.Agda}。
<!--ja-->
**補題** (`sat-at`{.Agda}) 符号化された環境が `Tof k χ`{.Agda} に属するのは、それが `χ`{.Agda} を充足するとき、かつそのときに限る。`z`{.Agda} の基礎となる集合が段階の環境 `δ`{.Agda} のグラフ `graph A δ`{.Agda} なら、`z ∈ Tof k χ`{.Agda} の真理値は `δ ⊨₀ χ`{.Agda} に等しい。
<!--/-->

```agda
    sat-at : (k : ℕ) (χ : Formula (⊥* {ℓ}) k) (δ : Vec SL k) (z : CS.S)
           → z .fst ≡ graph A δ → (z CS.∈ˢ Tof k χ) ≡ (δ ⊨₀ χ)
```

<!--en-->
**Proof** The chain of equations has three links. The first unfolds `Tof k χ`{.Agda} to the table value, by `valOf≡`{.Agda}. The second is the defining property `val-sat`{.Agda} of the satisfaction table, which gives the satisfaction of the relabelled formula in the structure of the stage. The third reads this back to the term algebra by `sat-bridge`{.Agda}.
<!--zh-->
**证明** 这条等式链有三环。第一环由 `valOf≡`{.Agda} 把 `Tof k χ`{.Agda} 展开为表的值。第二环是满足关系表的定义性质 `val-sat`{.Agda}，它给出改名后的公式在该[层]{.term-ref #stage}的结构中的满足关系。第三环由 `sat-bridge`{.Agda} 把它读回项代数。
<!--ja-->
**証明** 等式の連鎖は三つの環からなる。第一は `valOf≡`{.Agda} による、`Tof k χ`{.Agda} の表の値への展開である。第二は充足関係の表の定義的な性質 `val-sat`{.Agda} で、改名された論理式の段階の構造での充足を与える。第三は `sat-bridge`{.Agda} による、項代数への読み戻しである。
<!--/-->

```agda
    sat-at k χ δ z qz =
        cong (z CS.∈ˢ_) (SM.valOf≡ (keyOf k χ) (keyOf∈ k χ))
      ∙ val-sat A (mapFo ε′ χ) (keyOf k χ) (keyOf∈ k χ) (cong (λ p → p .fst) (keyOf≡ k χ)) δ z qz
      ∙ sym (sat-bridge k χ δ)
```

<!--en-->
### Reading a key from inside `L`

The formula `witFo`{.Agda} quantifies over keys, and it must recognize the keys of formulas with `suc k`{.Agda} variables for the `k`{.Agda} that it also quantifies over. **Construction** (`keyIn`{.Agda}) The formula `keyIn s a`{.Agda} has the positions `s`{.Agda} and `a`{.Agda} of an environment as parameters. It says that the entry at `s`{.Agda} belongs to `C₀`{.Agda}, and that for some `z`{.Agda} the entry at `s`{.Agda} is the ordered pair of `z`{.Agda} with some second coordinate, where `z`{.Agda} is the successor of the entry at `a`{.Agda}. So `s`{.Agda} is the key of a formula without constants whose arity is one more than the number at `a`{.Agda}. The pair atom `prAtL`{.Agda} and the successor atom `sucAtL`{.Agda} express the two conditions.
<!--zh-->
### 从 `L` 内部读出一个键

公式 `witFo`{.Agda} 对键量化，而对它同时量化的那个 `k`{.Agda}，它必须能识别含 `suc k`{.Agda} 个变元的公式的键。**构造** (`keyIn`{.Agda}) 公式 `keyIn s a`{.Agda} 以环境的位置 `s`{.Agda} 与 `a`{.Agda} 为参数。它说位置 `s`{.Agda} 处的元素属于 `C₀`{.Agda}，并且存在 `z`{.Agda}，使 `s`{.Agda} 处的元素是 `z`{.Agda} 与某个第二坐标的有序对，其中 `z`{.Agda} 是 `a`{.Agda} 处元素的后继。于是 `s`{.Agda} 是某条没有常元的公式的键，其元数比 `a`{.Agda} 处的数大一。有序对原子 `prAtL`{.Agda} 与后继原子 `sucAtL`{.Agda} 表达这两个条件。
<!--ja-->
### `L` の内部で鍵を読む

論理式 `witFo`{.Agda} は鍵について量化するので、同時に量化される `k`{.Agda} について、`suc k`{.Agda} 個の変数をもつ論理式の鍵を認識できなければならない。**構成** (`keyIn`{.Agda}) 論理式 `keyIn s a`{.Agda} は、環境の位置 `s`{.Agda} と `a`{.Agda} をパラメータにとる。これは、`s`{.Agda} の要素が `C₀`{.Agda} に属し、ある `z`{.Agda} について `s`{.Agda} の要素が `z`{.Agda} とある第二座標の順序対であり、`z`{.Agda} が `a`{.Agda} の要素の後者であることを述べる。したがって `s`{.Agda} は、アリティが `a`{.Agda} の数より一つ大きい、定数をもたない論理式の鍵である。二つの条件は、対原子 `prAtL`{.Agda} と後者の原子 `sucAtL`{.Agda} で表される。
<!--/-->

```agda
    opaque
      keyIn : ∀ {n} → Fin n → Fin n → Formula CS.S n
      keyIn s a = (var s ∈̇ con C₀)
                ∧̇ ∃̇ ( sucAtL (suc a) zero
                     ∧̇ ∃̇ (prAtL (suc (suc s)) (suc zero) zero) )
```

<!--en-->
The module `KeyIn`{.Agda} proves the two readings of `keyIn s a`{.Agda} for a fixed environment `γ`{.Agda} and a number `k`{.Agda} that the entry at `a`{.Agda} equals. The target proposition says that the entry at `s`{.Agda} is, in the sense of a sheaf existential, the ordered pair of the numeral for `suc k`{.Agda} with some second coordinate.
<!--zh-->
模块 `KeyIn`{.Agda} 对固定的环境 `γ`{.Agda} 和 `a`{.Agda} 处元素所等于的数 `k`{.Agda}，证明 `keyIn s a`{.Agda} 的两种读法。目标命题说：`s`{.Agda} 处的元素在层化存在量化的意义下，是 `suc k`{.Agda} 的数码与某个第二坐标的有序对。
<!--ja-->
モジュール `KeyIn`{.Agda} は、固定された環境 `γ`{.Agda} と、`a`{.Agda} の要素が等しい数 `k`{.Agda} について、`keyIn s a`{.Agda} の二つの読み方を証明する。目標の命題は、`s`{.Agda} の要素が、層化存在量化の意味で、`suc k`{.Agda} の数項とある第二座標の順序対であることを述べる。
<!--/-->

```agda
    module KeyIn {n : ℕ} (s a : Fin n) (γ : Vec CS.S n) (k : ℕ)
                 (qa : (lookup a γ) .fst ≡ # k) where
```

<!--en-->
The target is private. It is a truth value of null propositions, being a sheaf existential.
<!--zh-->
目标是私有的。它是层化存在量化，因而是零化命题的真值。
<!--ja-->
目標は非公開である。それは層化存在量化なので、零化命題の真理値である。
<!--/-->

```agda
      private
        Target : hProp (ℓ-suc ℓ)
        Target = ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯ₚ[ ℓ ]
```

<!--en-->
The two readings are `opaque`{.Agda} and unfold `keyIn`{.Agda}, so they are the only place where the formula is opened.
<!--zh-->
两种读法是 `opaque`{.Agda} 的，并且展开 `keyIn`{.Agda}，所以它们是唯一打开这条公式的地方。
<!--ja-->
二つの読み方は `opaque`{.Agda} であり、`keyIn`{.Agda} を展開するので、論理式が開かれるのはそこだけである。
<!--/-->

```agda
      opaque
        unfolding keyIn
```

<!--en-->
**Lemma** (`keyIn-in`{.Agda}) If the entry at `s`{.Agda} belongs to `C₀`{.Agda} and equals the ordered pair of the numeral for `suc k`{.Agda} with a set `c`{.Agda}, then `γ`{.Agda} satisfies `keyIn s a`{.Agda}. **Proof** The first conjunct is the hypothesis. For the second, the witnesses are the numeral `numAt`{.Agda} for `suc k`{.Agda} and the second coordinate `cS`{.Agda}.
<!--zh-->
**引理** (`keyIn-in`{.Agda}) 若 `s`{.Agda} 处的元素属于 `C₀`{.Agda}，且等于 `suc k`{.Agda} 的数码与某个集合 `c`{.Agda} 的有序对，则 `γ`{.Agda} 满足 `keyIn s a`{.Agda}。**证明** 第一个合取支就是假设。对第二个，见证是 `suc k`{.Agda} 的数码 `numAt`{.Agda} 与第二坐标 `cS`{.Agda}。
<!--ja-->
**補題** (`keyIn-in`{.Agda}) `s`{.Agda} の要素が `C₀`{.Agda} に属し、`suc k`{.Agda} の数項と集合 `c`{.Agda} の順序対に等しいなら、`γ`{.Agda} は `keyIn s a`{.Agda} を充足する。**証明** 第一の連言肢は仮定である。第二については、証人は `suc k`{.Agda} の数項 `numAt`{.Agda} と第二座標 `cS`{.Agda} である。
<!--/-->

```agda
        keyIn-in : (lookup s γ) .fst ∈ᵗ C₀ .fst → (c : V♯)
                 → (lookup s γ) .fst ≡ pr (# (suc k)) c → ⟨ γ ⊨ keyIn s a ⟩♯
        keyIn-in h c q = h , ∣ numAt , ( hsuc , ∣ cS , hpr ∣♯ ) ∣♯
```

<!--en-->
The numeral for `suc k`{.Agda} is `nn (suc k)`{.Agda}.
<!--zh-->
`suc k`{.Agda} 的数码是 `nn (suc k)`{.Agda}。
<!--ja-->
`suc k`{.Agda} の数項は `nn (suc k)`{.Agda} である。
<!--/-->

```agda
          where
          numAt : CS.S
          numAt = nn (suc k)
```

<!--en-->
The second coordinate `c`{.Agda} is constructible, being the second coordinate of the entry at `s`{.Agda}, which is constructible as a member of `C₀`{.Agda}; this is `pr-snd-isL`{.Agda}.
<!--zh-->
第二坐标 `c`{.Agda} 是可构造的，因为它是 `s`{.Agda} 处元素的第二坐标，而该元素作为 `C₀`{.Agda} 的成员是可构造的；这就是 `pr-snd-isL`{.Agda}。
<!--ja-->
第二座標 `c`{.Agda} は構成可能である。それは `s`{.Agda} の要素の第二座標であり、その要素は `C₀`{.Agda} の要素として構成可能だからである。これが `pr-snd-isL`{.Agda} である。
<!--/-->

```agda
          cS : CS.S
          cS = c , pr-snd-isL (# (suc k)) c
                     (subst (λ u → ⟨ isL u ⟩) q (isL-trans h (C₀ .snd)))
```

<!--en-->
The successor atom holds by `sucAtL-adequate`{.Agda}: the element `numAt`{.Agda} is the successor of the entry at `a`{.Agda} because that entry equals the numeral `# k`{.Agda}.
<!--zh-->
后继原子由 `sucAtL-adequate`{.Agda} 成立：因为 `a`{.Agda} 处的元素等于数码 `# k`{.Agda}，所以 `numAt`{.Agda} 是它的后继。
<!--ja-->
後者の原子は `sucAtL-adequate`{.Agda} により成り立つ。`a`{.Agda} の要素が数項 `# k`{.Agda} に等しいので、`numAt`{.Agda} はその後者である。
<!--/-->

```agda
          hsuc : ⟨ (numAt ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
          hsuc = subst ⟨_⟩♯ (sym (sucAtL-adequate (suc a) zero (numAt ∷ γ)))
            (cong sucV (sym qa))
```

<!--en-->
The pair atom holds by `prAtL-adequate`{.Agda}, because the entry at `s`{.Agda} is the ordered pair, which is the equation `q`{.Agda}.
<!--zh-->
有序对原子由 `prAtL-adequate`{.Agda} 成立，因为 `s`{.Agda} 处的元素是这个有序对，即等式 `q`{.Agda}。
<!--ja-->
対原子は `prAtL-adequate`{.Agda} により成り立つ。`s`{.Agda} の要素がその順序対だからであり、これが等式 `q`{.Agda} である。
<!--/-->

```agda
          hpr : ⟨ (cS ∷ numAt ∷ γ) ⊨ prAtL (suc (suc s)) (suc zero) zero ⟩♯
          hpr = subst ⟨_⟩♯
            (sym (prAtL-adequate (suc (suc s)) (suc zero) zero (cS ∷ numAt ∷ γ))) q
```

<!--en-->
**Lemma** (`keyIn-out`{.Agda}) Conversely, if `γ`{.Agda} satisfies `keyIn s a`{.Agda}, then the entry at `s`{.Agda} belongs to `C₀`{.Agda} and, in the sense of a sheaf existential, is the ordered pair of the numeral for `suc k`{.Agda} with some second coordinate.
<!--zh-->
**引理** (`keyIn-out`{.Agda}) 反过来，若 `γ`{.Agda} 满足 `keyIn s a`{.Agda}，则 `s`{.Agda} 处的元素属于 `C₀`{.Agda}，并且在层化存在量化的意义下，是 `suc k`{.Agda} 的数码与某个第二坐标的有序对。
<!--ja-->
**補題** (`keyIn-out`{.Agda}) 逆に、`γ`{.Agda} が `keyIn s a`{.Agda} を充足するなら、`s`{.Agda} の要素は `C₀`{.Agda} に属し、層化存在量化の意味で、`suc k`{.Agda} の数項とある第二座標の順序対である。
<!--/-->

```agda
        keyIn-out : ⟨ γ ⊨ keyIn s a ⟩♯
                  → ((lookup s γ) .fst ∈ᵗ C₀ .fst)
                  × ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯[ ℓ ]
```

<!--en-->
**Proof** The first component is the first conjunct. The second conjunct is a sheaf existential, and the target is null, so `rec♯`{.Agda} opens it into the function `atNum`{.Agda}.
<!--zh-->
**证明** 第一个分量是第一个合取支。第二个合取支是层化存在量化，而目标是零化命题，所以 `rec♯`{.Agda} 把它拆开，交给函数 `atNum`{.Agda}。
<!--ja-->
**証明** 第一成分は第一の連言肢である。第二の連言肢は層化存在量化であり、目標は零化命題なので、`rec♯`{.Agda} がそれを開いて関数 `atNum`{.Agda} に渡す。
<!--/-->

```agda
        keyIn-out (h , hk) = h , rec♯ Target (null∥∥♯ _) atNum hk
          where
```

<!--en-->
The function `atNum`{.Agda} receives a set `z`{.Agda} that is the successor of the entry at `a`{.Agda}, and the satisfaction of the inner existential, which is again a sheaf existential of a second coordinate.
<!--zh-->
函数 `atNum`{.Agda} 接收集合 `z`{.Agda}，它是 `a`{.Agda} 处元素的后继，并接收内层存在量化的满足关系，该存在量化是第二坐标上的层化存在量化。
<!--ja-->
関数 `atNum`{.Agda} は、`a`{.Agda} の要素の後者である集合 `z`{.Agda} と、内側の存在量化の充足を受け取る。後者はやはり第二座標の層化存在量化である。
<!--/-->

```agda
          atNum : Σ[ z ∶ CS.S ] ( ⟨ (z ∷ γ) ⊨ sucAtL (suc a) zero ⟩♯
                                × ⟨ (z ∷ γ) ⊨ ∃̇ (prAtL (suc (suc s)) (suc zero) zero) ⟩♯ )
                → ∥ Σ[ c ∶ V♯ ] ((lookup s γ) .fst ≡ pr (# (suc k)) c) ∥♯[ ℓ ]
```

<!--en-->
Under `map♯`{.Agda}, the second coordinate `c`{.Agda} is kept. The pair atom is converted to an equation by `prAtL-adequate`{.Agda}, and the equation `qz`{.Agda} below identifies `z`{.Agda} with the numeral for `suc k`{.Agda}, since the entry at `a`{.Agda} is `# k`{.Agda}.
<!--zh-->
在 `map♯`{.Agda} 之下保留第二坐标 `c`{.Agda}。有序对原子由 `prAtL-adequate`{.Agda} 转成等式，而下面的等式 `qz`{.Agda} 把 `z`{.Agda} 与 `suc k`{.Agda} 的数码等同，因为 `a`{.Agda} 处的元素是 `# k`{.Agda}。
<!--ja-->
`map♯`{.Agda} の下で第二座標 `c`{.Agda} を保つ。対原子は `prAtL-adequate`{.Agda} で等式に変わり、下の等式 `qz`{.Agda} が `z`{.Agda} を `suc k`{.Agda} の数項と同一視する。`a`{.Agda} の要素が `# k`{.Agda} だからである。
<!--/-->

```agda
          atNum (z , (hs , hc)) = map♯
            (λ { (c , hp) → c .fst
               , ( subst ⟨_⟩♯ (prAtL-adequate (suc (suc s)) (suc zero) zero (c ∷ z ∷ γ)) hp
                 ∙ cong (λ u → pr u (c .fst)) (qz ∙ cong sucV qa) ) })
            hc
```

<!--en-->
The equation `qz`{.Agda} is the successor atom read by `sucAtL-adequate`{.Agda}.
<!--zh-->
等式 `qz`{.Agda} 是由 `sucAtL-adequate`{.Agda} 读出的后继原子。
<!--ja-->
等式 `qz`{.Agda} は、`sucAtL-adequate`{.Agda} で読んだ後者の原子である。
<!--/-->

```agda
            where
            qz : z .fst ≡ sucV ((lookup a γ) .fst)
            qz = subst ⟨_⟩♯ (sucAtL-adequate (suc a) zero (z ∷ γ)) hs
```

<!--en-->
### The formula for a least witness

The formula speaks about seven sets. The set `Z`{.Agda} is the set from which the parameters are drawn, and `w`{.Agda} is the candidate witness. The number `k`{.Agda} of parameters is a numeral, `s`{.Agda} is the key of the formula, and `e`{.Agda} is the coded tuple of the parameters. The set `e'`{.Agda} is the coded tuple that begins with `w`{.Agda} and continues with `e`{.Agda}, and `T`{.Agda} is the satisfaction set stored at `s`{.Agda}. **Definition** (`Env`{.Agda}) The environment `Env T e' e s k w Z`{.Agda} lists these seven sets in the order `T`{.Agda}, `e'`{.Agda}, `e`{.Agda}, `s`{.Agda}, `k`{.Agda}, `w`{.Agda}, `Z`{.Agda}. The positions `i0`{.Agda} to `i6`{.Agda} of the formulas below refer to them in this order.
<!--zh-->
### 最小见证的公式

公式谈论七个集合。集合 `Z`{.Agda} 是参数所取自的集合，`w`{.Agda} 是候选见证。参数个数 `k`{.Agda} 是数码，`s`{.Agda} 是公式的键，`e`{.Agda} 是参数组的编码。集合 `e'`{.Agda} 是以 `w`{.Agda} 开头、接着 `e`{.Agda} 的编码组，`T`{.Agda} 是存放在 `s`{.Agda} 处的满足集。**定义** (`Env`{.Agda}) 环境 `Env T e' e s k w Z`{.Agda} 按 `T`{.Agda}、`e'`{.Agda}、`e`{.Agda}、`s`{.Agda}、`k`{.Agda}、`w`{.Agda}、`Z`{.Agda} 的顺序列出这七个集合。下面各公式的位置 `i0`{.Agda} 至 `i6`{.Agda} 按这个顺序指它们。
<!--ja-->
### 最小の証人の論理式

論理式は七つの集合について語る。集合 `Z`{.Agda} はパラメータの取られる集合であり、`w`{.Agda} は候補の証人である。パラメータの個数 `k`{.Agda} は数項、`s`{.Agda} は論理式の鍵、`e`{.Agda} はパラメータの組の符号である。集合 `e'`{.Agda} は `w`{.Agda} で始まり `e`{.Agda} が続く符号化された組で、`T`{.Agda} は `s`{.Agda} に置かれた充足集合である。**定義** (`Env`{.Agda}) 環境 `Env T e' e s k w Z`{.Agda} は、この七つの集合を `T`{.Agda}、`e'`{.Agda}、`e`{.Agda}、`s`{.Agda}、`k`{.Agda}、`w`{.Agda}、`Z`{.Agda} の順に並べる。以下の論理式の位置 `i0`{.Agda} から `i6`{.Agda} は、この順序でそれらを指す。
<!--/-->

```agda
    Env : CS.S → CS.S → CS.S → CS.S → CS.S → CS.S → CS.S → Vec CS.S 7
    Env T e' e s k w Z = T ∷ e' ∷ e ∷ s ∷ k ∷ w ∷ Z ∷ []
```

<!--en-->
**Construction** (`minFo`{.Agda}) The formula `minFo`{.Agda} says that `w`{.Agda} is least. For every `w'`{.Agda} in the stage `A`{.Agda}, if some set `e''`{.Agda} that extends `e`{.Agda} by `w'`{.Agda} belongs to `T`{.Agda}, then the pair of `w'`{.Agda} and `w`{.Agda} does not belong to `Rel`{.Agda}: that is, `w'`{.Agda} is not below `w`{.Agda}. The extension is expressed by the atom `consAtL`{.Agda}, and the membership in `Rel`{.Agda} by `appC`{.Agda}. The formula and the next one are `opaque`{.Agda}.
<!--zh-->
**构造** (`minFo`{.Agda}) 公式 `minFo`{.Agda} 说 `w`{.Agda} 是最小的。对[层]{.term-ref #stage} `A`{.Agda} 中的每个 `w'`{.Agda}，若有某个以 `w'`{.Agda} 扩充 `e`{.Agda} 所得的集合 `e''`{.Agda} 属于 `T`{.Agda}，则 `w'`{.Agda} 与 `w`{.Agda} 的有序对不属于 `Rel`{.Agda}，也就是 `w'`{.Agda} 不低于 `w`{.Agda}。扩充由原子 `consAtL`{.Agda} 表达，属于 `Rel`{.Agda} 由 `appC`{.Agda} 表达。这条公式和下一条都是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`minFo`{.Agda}) 論理式 `minFo`{.Agda} は `w`{.Agda} が最小であることを述べる。段階 `A`{.Agda} のすべての `w'`{.Agda} について、`e`{.Agda} を `w'`{.Agda} で拡張した集合 `e''`{.Agda} が `T`{.Agda} に属するなら、`w'`{.Agda} と `w`{.Agda} の順序対は `Rel`{.Agda} に属さない。すなわち `w'`{.Agda} は `w`{.Agda} より下にない。拡張は原子 `consAtL`{.Agda} で、`Rel`{.Agda} への所属は `appC`{.Agda} で表される。この論理式と次の論理式は `opaque`{.Agda} である。
<!--/-->

```agda
    opaque
      minFo : Formula CS.S 7
      minFo = ∀̇∈ (con A)
        ( (∃̇ ( consAtL i0 i1 i4 ∧̇ (var i0 ∈̇ var i2) )) ⇒̇ ¬̇ (appC Rel i0 i6) )
```

<!--en-->
**Construction** (`bodyFo`{.Agda}) The body of the formula is a conjunction of eight conditions. The first is that `k`{.Agda} is a member of `ωʟ`{.Agda}, a natural number of `L`. The second is that `s`{.Agda} is the key of a formula without constants and with `suc k`{.Agda} variables, by `keyIn`{.Agda}.
<!--zh-->
**构造** (`bodyFo`{.Agda}) 公式的主体是八个条件的合取。第一个条件是 `k`{.Agda} 属于 `ωʟ`{.Agda}，即是 `L` 的自然数。第二个条件由 `keyIn`{.Agda} 给出：`s`{.Agda} 是一条没有常元、含 `suc k`{.Agda} 个变元的公式的键。
<!--ja-->
**構成** (`bodyFo`{.Agda}) 論理式の本体は八つの条件の連言である。第一は、`k`{.Agda} が `ωʟ`{.Agda} の要素、すなわち `L` の自然数であることである。第二は、`keyIn`{.Agda} による、`s`{.Agda} が定数をもたず `suc k`{.Agda} 個の変数をもつ論理式の鍵であることである。
<!--/-->

```agda
      bodyFo : Formula CS.S 7
      bodyFo = (var i4 ∈̇ con ωʟ)
            ∧̇ ( keyIn i3 i4
```

<!--en-->
The third condition is that `e`{.Agda} codes a tuple of `k`{.Agda} elements of `Z`{.Agda}, expressed by the atom `envOverAt`{.Agda}. The fourth is that `e'`{.Agda} extends `e`{.Agda} by `w`{.Agda}, expressed by `consAtL`{.Agda}.
<!--zh-->
第三个条件是 `e`{.Agda} 编码 `Z`{.Agda} 的 `k`{.Agda} 个元素组成的组，由原子 `envOverAt`{.Agda} 表达。第四个条件是 `e'`{.Agda} 以 `w`{.Agda} 扩充 `e`{.Agda}，由 `consAtL`{.Agda} 表达。
<!--ja-->
第三の条件は、`e`{.Agda} が `Z`{.Agda} の `k`{.Agda} 個の要素の組を符号化していることで、原子 `envOverAt`{.Agda} で表される。第四は、`e'`{.Agda} が `e`{.Agda} を `w`{.Agda} で拡張したものであることで、`consAtL`{.Agda} で表される。
<!--/-->

```agda
            ∧̇ ( envOverAt i2 i4 i6
            ∧̇ ( consAtL i1 i5 i2
```

<!--en-->
The fifth condition is that the pair of `s`{.Agda} and `T`{.Agda} belongs to the graph `pairs`{.Agda}, so `T`{.Agda} is the satisfaction set stored at `s`{.Agda}. The sixth is that `e'`{.Agda} belongs to `T`{.Agda}, that is, the formula holds at `w`{.Agda} followed by the parameters.
<!--zh-->
第五个条件是 `s`{.Agda} 与 `T`{.Agda} 的有序对属于图 `pairs`{.Agda}，所以 `T`{.Agda} 是存放在 `s`{.Agda} 处的满足集。第六个条件是 `e'`{.Agda} 属于 `T`{.Agda}，也就是公式在 `w`{.Agda} 接参数的组处成立。
<!--ja-->
第五の条件は、`s`{.Agda} と `T`{.Agda} の順序対がグラフ `pairs`{.Agda} に属することで、これにより `T`{.Agda} は `s`{.Agda} に置かれた充足集合になる。第六は、`e'`{.Agda} が `T`{.Agda} に属すること、すなわち論理式が `w`{.Agda} にパラメータを続けた組で成り立つことである。
<!--/-->

```agda
            ∧̇ ( appC SM.pairs i3 i0
            ∧̇ ( (var i1 ∈̇ var i0)
```

<!--en-->
The seventh condition is that `w`{.Agda} belongs to the stage `A`{.Agda}, and the eighth is the minimality `minFo`{.Agda}.
<!--zh-->
第七个条件是 `w`{.Agda} 属于[层]{.term-ref #stage} `A`{.Agda}，第八个是最小性 `minFo`{.Agda}。
<!--ja-->
第七の条件は `w`{.Agda} が段階 `A`{.Agda} に属することであり、第八は最小性 `minFo`{.Agda} である。
<!--/-->

```agda
            ∧̇ ( (var i5 ∈̇ con A)
            ∧̇ minFo ))))))
```

<!--en-->
### Reading the formula

Each conjunct of `bodyFo`{.Agda} has to be extracted when the formula is assumed and assembled when it is proved. The module `BodyRd`{.Agda} fixes the seven sets and proves these readings. The environment `γ₇`{.Agda} is `Env T e' e s k w Z`{.Agda}.
<!--zh-->
### 读取公式

假设这条公式时，要把 `bodyFo`{.Agda} 的每个合取支取出来；证明它时，又要把它们装配起来。模块 `BodyRd`{.Agda} 固定这七个集合，并证明这些读取。环境 `γ₇`{.Agda} 就是 `Env T e' e s k w Z`{.Agda}。
<!--ja-->
### 論理式を読む

`bodyFo`{.Agda} の各連言肢は、論理式を仮定するときに取り出され、証明するときに組み立てられなければならない。モジュール `BodyRd`{.Agda} は七つの集合を固定し、これらの読み取りを証明する。環境 `γ₇`{.Agda} は `Env T e' e s k w Z`{.Agda} である。
<!--/-->

```agda
    module BodyRd (T e' e s k w Z : CS.S) where
      γ₇ : Vec CS.S 7
      γ₇ = Env T e' e s k w Z
```

<!--en-->
**Definition** (`Min`{.Agda}) The minimality condition in the metatheory, for a tuple of parameters given as a function `g`{.Agda}: no `w'`{.Agda} of the stage, such that a set `e''`{.Agda} extending the graph of `g`{.Agda} by `w'`{.Agda} belongs to `T`{.Agda}, has the pair of `w'`{.Agda} and `w`{.Agda} in `Rel`{.Agda}.
<!--zh-->
**定义** (`Min`{.Agda}) 元理论中的最小性条件，针对以函数 `g`{.Agda} 给出的参数组：对[层]{.term-ref #stage}中的任何 `w'`{.Agda}，只要以 `w'`{.Agda} 扩充 `g`{.Agda} 的图所得的集合 `e''`{.Agda} 属于 `T`{.Agda}，`w'`{.Agda} 与 `w`{.Agda} 的有序对就不在 `Rel`{.Agda} 中。
<!--ja-->
**定義** (`Min`{.Agda}) 関数 `g`{.Agda} として与えられたパラメータの組についての、メタ理論での最小性の条件である。段階の `w'`{.Agda} で、`g`{.Agda} のグラフを `w'`{.Agda} で拡張した集合 `e''`{.Agda} が `T`{.Agda} に属するようなものについて、`w'`{.Agda} と `w`{.Agda} の順序対は `Rel`{.Agda} に属さない。
<!--/-->

```agda
      Min : {m : ℕ} (g : Fin m → V♯) → Type (ℓ-suc ℓ)
      Min g = (w' : CS.S) → w' .fst ∈ᵗ A .fst → (e'' : CS.S)
            → e'' .fst ≡ env (cons (w' .fst) g) → e'' .fst ∈ᵗ T .fst
            → pr (w' .fst) (w .fst) ∈ᵗ Rel .fst → ⊥₀
```

<!--en-->
The readings are `opaque`{.Agda} and unfold `bodyFo`{.Agda}. The first three project the conjuncts that concern the numeral, the key and the tuple of parameters.
<!--zh-->
这些读取是 `opaque`{.Agda} 的，并展开 `bodyFo`{.Agda}。前三条投影出涉及数码、键与参数组的合取支。
<!--ja-->
読み取りは `opaque`{.Agda} であり、`bodyFo`{.Agda} を展開する。最初の三つは、数項、鍵、パラメータの組に関する連言肢を射影する。
<!--/-->

```agda
      opaque
        unfolding bodyFo
```

<!--en-->
**Construction** (`b-num`{.Agda} `b-key`{.Agda})

- `b-num`{.Agda} From the formula, `k`{.Agda} is a member of `ωʟ`{.Agda}.
- `b-key`{.Agda} From the formula, `keyIn i3 i4`{.Agda} holds, that is, `s`{.Agda} is the key of a formula without constants with the arity given by `k`{.Agda}.
<!--zh-->
**构造** (`b-num`{.Agda} `b-key`{.Agda})

- `b-num`{.Agda} 由公式得出 `k`{.Agda} 属于 `ωʟ`{.Agda}。
- `b-key`{.Agda} 由公式得出 `keyIn i3 i4`{.Agda} 成立，也就是 `s`{.Agda} 是一条没有常元的公式的键，其元数由 `k`{.Agda} 给出。
<!--ja-->
**構成** (`b-num`{.Agda} `b-key`{.Agda})

- `b-num`{.Agda} 論理式から、`k`{.Agda} が `ωʟ`{.Agda} の要素であることが従う。
- `b-key`{.Agda} 論理式から、`keyIn i3 i4`{.Agda} が成り立つこと、すなわち `s`{.Agda} が、アリティが `k`{.Agda} で与えられる、定数をもたない論理式の鍵であることが従う。
<!--/-->

```agda
        b-num : ⟨ γ₇ ⊨ bodyFo ⟩♯ → k .fst ∈ᵗ ωʟ .fst
        b-num h = h .fst

        b-key : ⟨ γ₇ ⊨ bodyFo ⟩♯ → ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯
        b-key h = h .snd .fst
```

<!--en-->
**Construction** (`b-env`{.Agda}) From the formula, `envOverAt i2 i4 i6`{.Agda} holds: `e`{.Agda} codes a tuple of `k`{.Agda} elements of `Z`{.Agda}.
<!--zh-->
**构造** (`b-env`{.Agda}) 由公式得出 `envOverAt i2 i4 i6`{.Agda} 成立：`e`{.Agda} 编码 `Z`{.Agda} 的 `k`{.Agda} 个元素组成的组。
<!--ja-->
**構成** (`b-env`{.Agda}) 論理式から `envOverAt i2 i4 i6`{.Agda} が成り立つ。`e`{.Agda} は `Z`{.Agda} の `k`{.Agda} 個の要素の組を符号化している。
<!--/-->

```agda
        b-env : ⟨ γ₇ ⊨ bodyFo ⟩♯ → ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
        b-env h = h .snd .snd .fst
```

<!--en-->
**Lemma** (`b-cons`{.Agda}) If `e`{.Agda} is the graph of the tuple `g`{.Agda} and the formula holds, then `e'`{.Agda} is the graph of the tuple `cons (w .fst) g`{.Agda} that begins with `w`{.Agda}. The conjunct for `consAtL`{.Agda} is read through its adequacy theorem `consAtL-adequate`{.Agda}.
<!--zh-->
**引理** (`b-cons`{.Agda}) 若 `e`{.Agda} 是组 `g`{.Agda} 的图且公式成立，则 `e'`{.Agda} 是以 `w`{.Agda} 开头的组 `cons (w .fst) g`{.Agda} 的图。`consAtL`{.Agda} 的合取支经它的充分性定理 `consAtL-adequate`{.Agda} 读出。
<!--ja-->
**補題** (`b-cons`{.Agda}) `e`{.Agda} が組 `g`{.Agda} のグラフで、論理式が成り立つなら、`e'`{.Agda} は `w`{.Agda} で始まる組 `cons (w .fst) g`{.Agda} のグラフである。`consAtL`{.Agda} の連言肢は、その妥当性定理 `consAtL-adequate`{.Agda} を通して読まれる。
<!--/-->

```agda
        b-cons : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g
               → ⟨ γ₇ ⊨ bodyFo ⟩♯ → e' .fst ≡ env (cons (w .fst) g)
        b-cons g hE h =
          subst ⟨_⟩♯ (consAtL-adequate i1 i5 i2 γ₇ g hE) (h .snd .snd .snd .fst)
```

<!--en-->
**Lemma** (`b-tab`{.Agda}) From the formula, the pair of `s`{.Agda} and `T`{.Agda} belongs to `pairs`{.Agda}, by the adequacy theorem `appC-adequate`{.Agda}.
<!--zh-->
**引理** (`b-tab`{.Agda}) 由公式得出 `s`{.Agda} 与 `T`{.Agda} 的有序对属于 `pairs`{.Agda}，这由充分性定理 `appC-adequate`{.Agda} 得到。
<!--ja-->
**補題** (`b-tab`{.Agda}) 論理式から、`s`{.Agda} と `T`{.Agda} の順序対が `pairs`{.Agda} に属することが、妥当性定理 `appC-adequate`{.Agda} により従う。
<!--/-->

```agda
        b-tab : ⟨ γ₇ ⊨ bodyFo ⟩♯ → pr (s .fst) (T .fst) ∈ᵗ SM.pairs .fst
        b-tab h = subst ⟨_⟩♯ (appC-adequate SM.pairs i3 i0 γ₇) (h .snd .snd .snd .snd .fst)
```

<!--en-->
**Construction** (`b-mem`{.Agda} `b-stage`{.Agda})

- `b-mem`{.Agda} From the formula, `e'`{.Agda} belongs to `T`{.Agda}.
- `b-stage`{.Agda} From the formula, `w`{.Agda} belongs to the stage `A`{.Agda}.
<!--zh-->
**构造** (`b-mem`{.Agda} `b-stage`{.Agda})

- `b-mem`{.Agda} 由公式得出 `e'`{.Agda} 属于 `T`{.Agda}。
- `b-stage`{.Agda} 由公式得出 `w`{.Agda} 属于[层]{.term-ref #stage} `A`{.Agda}。
<!--ja-->
**構成** (`b-mem`{.Agda} `b-stage`{.Agda})

- `b-mem`{.Agda} 論理式から、`e'`{.Agda} が `T`{.Agda} に属することが従う。
- `b-stage`{.Agda} 論理式から、`w`{.Agda} が段階 `A`{.Agda} に属することが従う。
<!--/-->

```agda
        b-mem : ⟨ γ₇ ⊨ bodyFo ⟩♯ → e' .fst ∈ᵗ T .fst
        b-mem h = h .snd .snd .snd .snd .snd .fst

        b-stage : ⟨ γ₇ ⊨ bodyFo ⟩♯ → w .fst ∈ᵗ A .fst
        b-stage h = h .snd .snd .snd .snd .snd .snd .fst
```

<!--en-->
**Lemma** (`b-min`{.Agda}) If `e`{.Agda} is the graph of `g`{.Agda} and the formula holds, then `Min g`{.Agda} holds. **Proof** Let `w'`{.Agda} be in the stage, and let `e''`{.Agda} be the graph of the extension of `g`{.Agda} by `w'`{.Agda}, with `e''`{.Agda} in `T`{.Agda}, and suppose that the pair of `w'`{.Agda} and `w`{.Agda} is in `Rel`{.Agda}. The last conjunct of the formula, applied to `w'`{.Agda}, to the existential antecedent witnessed by `e''`{.Agda} and to the atom for `Rel`{.Agda}, gives a contradiction, which `lower`{.Agda} extracts from the interpretation of the negation.
<!--zh-->
**引理** (`b-min`{.Agda}) 若 `e`{.Agda} 是 `g`{.Agda} 的图且公式成立，则 `Min g`{.Agda} 成立。**证明** 设 `w'`{.Agda} 在[层]{.term-ref #stage}中，`e''`{.Agda} 是以 `w'`{.Agda} 扩充 `g`{.Agda} 所得之组的图且属于 `T`{.Agda}，并设 `w'`{.Agda} 与 `w`{.Agda} 的有序对在 `Rel`{.Agda} 中。把公式的最后一个合取支用于 `w'`{.Agda}、由 `e''`{.Agda} 见证的存在型前件，以及关于 `Rel`{.Agda} 的原子，就得到矛盾，`lower`{.Agda} 从否定的解释中把它取出。
<!--ja-->
**補題** (`b-min`{.Agda}) `e`{.Agda} が `g`{.Agda} のグラフで、論理式が成り立つなら、`Min g`{.Agda} が成り立つ。**証明** `w'`{.Agda} が段階にあり、`e''`{.Agda} が `g`{.Agda} を `w'`{.Agda} で拡張した組のグラフで `T`{.Agda} に属し、さらに `w'`{.Agda} と `w`{.Agda} の順序対が `Rel`{.Agda} にあるとする。論理式の最後の連言肢を `w'`{.Agda} に、`e''`{.Agda} が証人となる存在量化の前件に、そして `Rel`{.Agda} についての原子に適用すると矛盾が得られ、`lower`{.Agda} が否定の解釈からそれを取り出す。
<!--/-->

```agda
        b-min : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g → ⟨ γ₇ ⊨ bodyFo ⟩♯ → Min g
        b-min g hE h w' hw' e'' qe hm hr =
          lower (h .snd .snd .snd .snd .snd .snd .snd w' hw' ∣ e'' , (hc , hm) ∣♯
            (subst ⟨_⟩♯ (sym (appC-adequate Rel i0 i6 (w' ∷ γ₇))) hr))
```

<!--en-->
The extension atom for `e''`{.Agda} holds by `consAtL-adequate`{.Agda}, from the equation `qe`{.Agda} that `e''`{.Agda} is the graph of the extension.
<!--zh-->
关于 `e''`{.Agda} 的扩充原子由 `consAtL-adequate`{.Agda} 成立，依据是等式 `qe`{.Agda}，即 `e''`{.Agda} 是扩充之组的图。
<!--ja-->
`e''`{.Agda} についての拡張の原子は、`e''`{.Agda} が拡張の組のグラフであるという等式 `qe`{.Agda} から、`consAtL-adequate`{.Agda} により成り立つ。
<!--/-->

```agda
          where
          hc : ⟨ (e'' ∷ w' ∷ γ₇) ⊨ consAtL i0 i1 i4 ⟩♯
          hc = subst ⟨_⟩♯ (sym (consAtL-adequate i0 i1 i4 (e'' ∷ w' ∷ γ₇) g hE)) qe
```

<!--en-->
**Lemma** (`b-fill`{.Agda}) The eight conjuncts can be assembled into the formula. Given that `e`{.Agda} is the graph of `g`{.Agda}, the membership of `k`{.Agda} in `ωʟ`{.Agda}, the key condition, the tuple condition, the graph of the extension, the pair in `pairs`{.Agda}, the membership of `e'`{.Agda} in `T`{.Agda}, the membership of `w`{.Agda} in the stage and `Min g`{.Agda}, the formula holds.
<!--zh-->
**引理** (`b-fill`{.Agda}) 八个合取支可以装配成公式。给定 `e`{.Agda} 是 `g`{.Agda} 的图、`k`{.Agda} 属于 `ωʟ`{.Agda}、键的条件、参数组的条件、扩充之组的图、`pairs`{.Agda} 中的有序对、`e'`{.Agda} 属于 `T`{.Agda}、`w`{.Agda} 属于[层]{.term-ref #stage}，以及 `Min g`{.Agda}，公式便成立。
<!--ja-->
**補題** (`b-fill`{.Agda}) 八つの連言肢は論理式に組み立てられる。`e`{.Agda} が `g`{.Agda} のグラフであること、`k`{.Agda} が `ωʟ`{.Agda} に属すること、鍵の条件、組の条件、拡張の組のグラフ、`pairs`{.Agda} の中の順序対、`e'`{.Agda} が `T`{.Agda} に属すること、`w`{.Agda} が段階に属すること、そして `Min g`{.Agda} が与えられれば、論理式が成り立つ。
<!--/-->

```agda
        b-fill : {m : ℕ} (g : Fin m → V♯) → e .fst ≡ env g
               → k .fst ∈ᵗ ωʟ .fst → ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯ → ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
               → e' .fst ≡ env (cons (w .fst) g) → pr (s .fst) (T .fst) ∈ᵗ SM.pairs .fst
               → e' .fst ∈ᵗ T .fst → w .fst ∈ᵗ A .fst → Min g
               → ⟨ γ₇ ⊨ bodyFo ⟩♯
```

<!--en-->
**Proof** The first three conjuncts are the hypotheses `c1`{.Agda}, `c2`{.Agda} and `c3`{.Agda} themselves.
<!--zh-->
**证明** 前三个合取支就是假设 `c1`{.Agda}、`c2`{.Agda} 与 `c3`{.Agda} 本身。
<!--ja-->
**証明** 最初の三つの連言肢は、仮定 `c1`{.Agda}、`c2`{.Agda}、`c3`{.Agda} そのものである。
<!--/-->

```agda
        b-fill g hE c1 c2 c3 c4 c5 c6 c7 mn =
          c1 , c2 , c3
```

<!--en-->
The extension and the pair in `pairs`{.Agda} are converted into atoms by `consAtL-adequate`{.Agda} and `appC-adequate`{.Agda}, read in the other direction. The membership of `e'`{.Agda} in `T`{.Agda} and of `w`{.Agda} in the stage are the hypotheses `c6`{.Agda} and `c7`{.Agda}.
<!--zh-->
扩充与 `pairs`{.Agda} 中的有序对由 `consAtL-adequate`{.Agda} 与 `appC-adequate`{.Agda} 反向读取，转成原子。`e'`{.Agda} 属于 `T`{.Agda} 与 `w`{.Agda} 属于[层]{.term-ref #stage}就是假设 `c6`{.Agda} 与 `c7`{.Agda}。
<!--ja-->
拡張と `pairs`{.Agda} の中の順序対は、`consAtL-adequate`{.Agda} と `appC-adequate`{.Agda} を逆向きに読んで原子に変換される。`e'`{.Agda} が `T`{.Agda} に属することと `w`{.Agda} が段階に属することは、仮定 `c6`{.Agda} と `c7`{.Agda} である。
<!--/-->

```agda
          , subst ⟨_⟩♯ (sym (consAtL-adequate i1 i5 i2 γ₇ g hE)) c4
          , subst ⟨_⟩♯ (sym (appC-adequate SM.pairs i3 i0 γ₇)) c5
          , c6 , c7
```

<!--en-->
The last conjunct is minimality. Given `w'`{.Agda} and a sheaf existential antecedent, we refute the antecedent with `absurd♯`{.Agda}: a witness `e''`{.Agda} with its extension atom and its membership in `T`{.Agda} contradicts `Min g`{.Agda}, applied after the atoms are converted back by `consAtL-adequate`{.Agda} and `appC-adequate`{.Agda}. The conclusion is the interpreted negation, which `lift`{.Agda} supplies.
<!--zh-->
最后一个合取支是最小性。给定 `w'`{.Agda} 和层化存在量化型的前件，我们用 `absurd♯`{.Agda} 反驳该前件：见证 `e''`{.Agda} 连同它的扩充原子及其属于 `T`{.Agda}，与 `Min g`{.Agda} 矛盾，而 `Min g`{.Agda} 要在原子经 `consAtL-adequate`{.Agda} 与 `appC-adequate`{.Agda} 转回之后使用。结论是被解释的否定，由 `lift`{.Agda} 提供。
<!--ja-->
最後の連言肢は最小性である。`w'`{.Agda} と層化存在量化の形の前件が与えられたとき、前件を `absurd♯`{.Agda} で反駁する。証人 `e''`{.Agda} とその拡張の原子、および `T`{.Agda} への所属は、原子を `consAtL-adequate`{.Agda} と `appC-adequate`{.Agda} で戻した後に使う `Min g`{.Agda} と矛盾する。結論は解釈された否定であり、`lift`{.Agda} が与える。
<!--/-->

```agda
          , λ w' hw' hex hr → lift (absurd♯
              (λ { (e'' , (hc , hm)) → mn w' hw' e''
                     (subst ⟨_⟩♯ (consAtL-adequate i0 i1 i4 (e'' ∷ w' ∷ γ₇) g hE) hc) hm
                     (subst ⟨_⟩♯ (appC-adequate Rel i0 i6 (w' ∷ γ₇)) hr) })
              hex)
```

<!--en-->
### Hiding the auxiliary sets

The sets `T`{.Agda}, `e'`{.Agda}, `e`{.Agda}, `s`{.Agda} and `k`{.Agda} only serve to state the condition. **Construction** (`witFo`{.Agda}) The formula `witFo`{.Agda} binds them by five existential quantifiers and keeps two free variables, the candidate witness `w`{.Agda} and the set `Z`{.Agda}. It says that `w`{.Agda} is a least witness of some formula at parameters drawn from `Z`{.Agda}.
<!--zh-->
### 隐藏辅助集合

集合 `T`{.Agda}、`e'`{.Agda}、`e`{.Agda}、`s`{.Agda} 与 `k`{.Agda} 只是用来陈述条件。**构造** (`witFo`{.Agda}) 公式 `witFo`{.Agda} 用五个存在量词约束它们，只留下两个自由变元：候选见证 `w`{.Agda} 与集合 `Z`{.Agda}。它说 `w`{.Agda} 是某条公式在取自 `Z`{.Agda} 的参数处的最小见证。
<!--ja-->
### 補助の集合を隠す

集合 `T`{.Agda}、`e'`{.Agda}、`e`{.Agda}、`s`{.Agda}、`k`{.Agda} は条件を述べるためだけに使われる。**構成** (`witFo`{.Agda}) 論理式 `witFo`{.Agda} は、これらを五つの存在量化子で束縛し、自由変数は候補の証人 `w`{.Agda} と集合 `Z`{.Agda} の二つだけを残す。これは、`w`{.Agda} が、`Z`{.Agda} から取られたパラメータでの、ある論理式の最小の証人であることを述べる。
<!--/-->

```agda
    opaque
      witFo : Formula CS.S 2
      witFo = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ bodyFo))))
```

<!--en-->
**Lemma** (`witFo-in`{.Agda}) If the seven sets satisfy `bodyFo`{.Agda}, then `w`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}. The five witnesses are introduced by `∣_∣♯`{.Agda} in the order of the quantifiers, `k`{.Agda}, `s`{.Agda}, `e`{.Agda}, `e'`{.Agda}, `T`{.Agda}.
<!--zh-->
**引理** (`witFo-in`{.Agda}) 若这七个集合满足 `bodyFo`{.Agda}，则 `w`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}。五个见证按量词的顺序 `k`{.Agda}、`s`{.Agda}、`e`{.Agda}、`e'`{.Agda}、`T`{.Agda} 由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**補題** (`witFo-in`{.Agda}) 七つの集合が `bodyFo`{.Agda} を充足するなら、`w`{.Agda} と `Z`{.Agda} は `witFo`{.Agda} を充足する。五つの証人は、量化子の順序 `k`{.Agda}、`s`{.Agda}、`e`{.Agda}、`e'`{.Agda}、`T`{.Agda} で `∣_∣♯`{.Agda} によって導入される。
<!--/-->

```agda
      witFo-in : (w Z T e' e s k : CS.S) → ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯
               → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
      witFo-in w Z T e' e s k h = ∣ k , ∣ s , ∣ e , ∣ e' , ∣ T , h ∣♯ ∣♯ ∣♯ ∣♯ ∣♯
```

<!--en-->
**Lemma** (`witFo-out`{.Agda}) Conversely, if `w`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}, then, in the sense of a sheaf existential, there are five sets satisfying `bodyFo`{.Agda}.
<!--zh-->
**引理** (`witFo-out`{.Agda}) 反过来，若 `w`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}，则在层化存在量化的意义下，存在五个集合满足 `bodyFo`{.Agda}。
<!--ja-->
**補題** (`witFo-out`{.Agda}) 逆に、`w`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足するなら、層化存在量化の意味で、`bodyFo`{.Agda} を充足する五つの集合が存在する。
<!--/-->

```agda
      witFo-out : (w Z : CS.S) → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
                → ∥ Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] Σ[ k ∶ CS.S ]
                     ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
**Proof** Each existential quantifier is a sheaf existential, and the conclusion is again one. The five are opened in turn by `bind♯`{.Agda}, and `map♯`{.Agda} repackages the innermost witness together with the others.
<!--zh-->
**证明** 每个存在量词都是层化存在量化，结论也是。五个量词依次由 `bind♯`{.Agda} 拆开，`map♯`{.Agda} 把最内层的见证与其余见证重新打包。
<!--ja-->
**証明** 各存在量化子は層化存在量化であり、結論もそうである。五つは `bind♯`{.Agda} で順に開かれ、`map♯`{.Agda} が最も内側の証人を他の証人とともに包み直す。
<!--/-->

```agda
      witFo-out w Z h = bind♯ h (λ { (k , hk) → bind♯ hk (λ { (s , hs) →
        bind♯ hs (λ { (e , he) → bind♯ he (λ { (e' , he') → map♯
          (λ { (T , hT) → T , e' , e , s , k , hT }) he' }) }) }) })
```

<!--en-->
**Definition** (`LeastWitness`{.Agda}) In contrast to `witFo`{.Agda}, the key `s`{.Agda} and the coded tuple `e`{.Agda} are kept fixed. A set `z`{.Agda} is a least witness at the tuple `e`{.Agda} drawn from `Z`{.Agda} and the key `s`{.Agda} when, in the sense of a sheaf existential, there are `T`{.Agda}, `e'`{.Agda} and `k`{.Agda} that satisfy `bodyFo`{.Agda} with `z`{.Agda} as the candidate.
<!--zh-->
**定义** (`LeastWitness`{.Agda}) 与 `witFo`{.Agda} 不同，键 `s`{.Agda} 与参数组的编码 `e`{.Agda} 保持固定。集合 `z`{.Agda} 是取自 `Z`{.Agda} 的参数组 `e`{.Agda} 与键 `s`{.Agda} 处的最小见证，是指在层化存在量化的意义下，存在 `T`{.Agda}、`e'`{.Agda} 与 `k`{.Agda}，使以 `z`{.Agda} 为候选时 `bodyFo`{.Agda} 成立。
<!--ja-->
**定義** (`LeastWitness`{.Agda}) `witFo`{.Agda} と違い、鍵 `s`{.Agda} とパラメータの組の符号 `e`{.Agda} は固定したままにする。集合 `z`{.Agda} が、`Z`{.Agda} から取られた組 `e`{.Agda} と鍵 `s`{.Agda} での最小の証人であるとは、層化存在量化の意味で、`z`{.Agda} を候補として `bodyFo`{.Agda} を充足する `T`{.Agda}、`e'`{.Agda}、`k`{.Agda} が存在することをいう。
<!--/-->

```agda
    LeastWitness : CS.S → CS.S → CS.S → CS.S → Type (ℓ-suc ℓ)
    LeastWitness Z e s z =
      ∥ Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
          ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯ ∥♯[ ℓ ]
```

<!--en-->
The formula for a least witness with `e`{.Agda} and `s`{.Agda} free also has to be stated. It has the free variables `Z`{.Agda}, `e`{.Agda}, `s`{.Agda} and `z`{.Agda}, and two further positions `p`{.Agda} and `q`{.Agda} that it does not mention. Since `T`{.Agda}, `e'`{.Agda} and `k`{.Agda} are bound by existential quantifiers in front of these six, the body lives in an environment of nine positions, `Γ₉`{.Agda}. The renaming `ρ₉`{.Agda} sends the seven positions of `bodyFo`{.Agda} to their places in `Γ₉`{.Agda}.
<!--zh-->
还需要陈述把 `e`{.Agda} 与 `s`{.Agda} 留作自由变元的最小见证公式。它的自由变元是 `Z`{.Agda}、`e`{.Agda}、`s`{.Agda} 与 `z`{.Agda}，另有两个它不提及的位置 `p`{.Agda} 与 `q`{.Agda}。由于 `T`{.Agda}、`e'`{.Agda} 与 `k`{.Agda} 由放在这六个变元前面的存在量词约束，主体处于有九个位置的环境 `Γ₉`{.Agda} 中。改名 `ρ₉`{.Agda} 把 `bodyFo`{.Agda} 的七个位置送到它们在 `Γ₉`{.Agda} 中的位置。
<!--ja-->
`e`{.Agda} と `s`{.Agda} を自由にした、最小の証人の論理式も述べなければならない。その自由変数は `Z`{.Agda}、`e`{.Agda}、`s`{.Agda}、`z`{.Agda} であり、さらにそれが言及しない二つの位置 `p`{.Agda} と `q`{.Agda} がある。`T`{.Agda}、`e'`{.Agda}、`k`{.Agda} はこの六つの前に置かれた存在量化子で束縛されるので、本体は九つの位置をもつ環境 `Γ₉`{.Agda} の中にある。改名 `ρ₉`{.Agda} は `bodyFo`{.Agda} の七つの位置を `Γ₉`{.Agda} の中の位置へ送る。
<!--/-->

<!--en-->
**Construction** (`ρ₉`{.Agda}) The renaming sends `T`{.Agda} and `e'`{.Agda} to the first two positions of `Γ₉`{.Agda}, `k`{.Agda} to the third, and `Z`{.Agda}, `e`{.Agda}, `s`{.Agda} and the candidate to the fourth to seventh positions.
<!--zh-->
**构造** (`ρ₉`{.Agda}) 改名把 `T`{.Agda} 与 `e'`{.Agda} 送到 `Γ₉`{.Agda} 的前两个位置，把 `k`{.Agda} 送到第三个位置，把 `Z`{.Agda}、`e`{.Agda}、`s`{.Agda} 和候选送到第四至第七个位置。
<!--ja-->
**構成** (`ρ₉`{.Agda}) 改名は `T`{.Agda} と `e'`{.Agda} を `Γ₉`{.Agda} の最初の二つの位置へ、`k`{.Agda} を三番目の位置へ、`Z`{.Agda}、`e`{.Agda}、`s`{.Agda} と候補を四番目から七番目の位置へ送る。
<!--/-->

```agda
    private
      ρ₉ : Fin 7 → Fin 9
      ρ₉ zero = i0
      ρ₉ (suc zero) = i1
      ρ₉ (suc (suc zero)) = i4
```

<!--en-->
The clauses for the remaining positions complete the renaming.
<!--zh-->
其余位置的子句完成这个改名。
<!--ja-->
残りの位置の節が改名を完成させる。
<!--/-->

```agda
      ρ₉ (suc (suc (suc zero))) = i5
      ρ₉ (suc (suc (suc (suc zero)))) = i2
      ρ₉ (suc (suc (suc (suc (suc zero))))) = i6
      ρ₉ (suc (suc (suc (suc (suc (suc zero)))))) = i3
```

<!--en-->
**Definition** (`Γ₉`{.Agda}) The environment of nine positions lists `T`{.Agda}, `e'`{.Agda}, `k`{.Agda}, `Z`{.Agda}, `e`{.Agda}, `s`{.Agda}, `z`{.Agda}, `p`{.Agda}, `q`{.Agda} in this order.
<!--zh-->
**定义** (`Γ₉`{.Agda}) 有九个位置的环境按 `T`{.Agda}、`e'`{.Agda}、`k`{.Agda}、`Z`{.Agda}、`e`{.Agda}、`s`{.Agda}、`z`{.Agda}、`p`{.Agda}、`q`{.Agda} 的顺序列出它们。
<!--ja-->
**定義** (`Γ₉`{.Agda}) 九つの位置をもつ環境は、`T`{.Agda}、`e'`{.Agda}、`k`{.Agda}、`Z`{.Agda}、`e`{.Agda}、`s`{.Agda}、`z`{.Agda}、`p`{.Agda}、`q`{.Agda} をこの順に並べる。
<!--/-->

```agda
      Γ₉ : (T e' k Z e s z p q : CS.S) → Vec CS.S 9
      Γ₉ T e' k Z e s z p q = T ∷ e' ∷ k ∷ Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []
```

<!--en-->
**Lemma** (`ag₉`{.Agda}) The environment `Γ₉ T e' k Z e s z p q`{.Agda} agrees with `Env T e' e s k z Z`{.Agda} along `ρ₉`{.Agda}: each of the seven positions holds the same set on both sides, and each case holds by `refl`{.Agda}.
<!--zh-->
**引理** (`ag₉`{.Agda}) 环境 `Γ₉ T e' k Z e s z p q`{.Agda} 沿 `ρ₉`{.Agda} 与 `Env T e' e s k z Z`{.Agda} 相符：七个位置在两侧放的是同一个集合，每种情形都由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`ag₉`{.Agda}) 環境 `Γ₉ T e' k Z e s z p q`{.Agda} は `ρ₉`{.Agda} に沿って `Env T e' e s k z Z`{.Agda} と一致する。七つの位置は両側で同じ集合を保持し、各場合は `refl`{.Agda} で成り立つ。
<!--/-->

```agda
      ag₉ : (T e' k Z e s z p q : CS.S)
          → Ren.Agrees ρ₉ (Γ₉ T e' k Z e s z p q) (Env T e' e s k z Z)
```

<!--en-->
The seven cases are the seven positions in turn.
<!--zh-->
七种情形依次是七个位置。
<!--ja-->
七つの場合は、七つの位置を順に扱う。
<!--/-->

```agda
      ag₉ T e' k Z e s z p q zero = refl
      ag₉ T e' k Z e s z p q (suc zero) = refl
      ag₉ T e' k Z e s z p q (suc (suc zero)) = refl
```

<!--en-->
The remaining four positions follow in the same way.
<!--zh-->
其余四个位置同样处理。
<!--ja-->
残りの四つの位置も同様である。
<!--/-->

```agda
      ag₉ T e' k Z e s z p q (suc (suc (suc zero))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc zero)))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc (suc zero))))) = refl
      ag₉ T e' k Z e s z p q (suc (suc (suc (suc (suc (suc zero)))))) = refl
```

<!--en-->
**Construction** (`body₉`{.Agda}) The body in nine positions is the renaming of `bodyFo`{.Agda} along `ρ₉`{.Agda}.
<!--zh-->
**构造** (`body₉`{.Agda}) 九个位置中的主体，是 `bodyFo`{.Agda} 沿 `ρ₉`{.Agda} 的改名。
<!--ja-->
**構成** (`body₉`{.Agda}) 九つの位置での本体は、`bodyFo`{.Agda} を `ρ₉`{.Agda} に沿って改名したものである。
<!--/-->

```agda
      body₉ : Formula CS.S 9
      body₉ = renameFo ρ₉ bodyFo
```

<!--en-->
**Lemma** (`body₉-read`{.Agda}) The satisfaction of `body₉`{.Agda} in `Γ₉`{.Agda} is the satisfaction of `bodyFo`{.Agda} in `Env T e' e s k z Z`{.Agda}, as an equation of types.
<!--zh-->
**引理** (`body₉-read`{.Agda}) `body₉`{.Agda} 在 `Γ₉`{.Agda} 中的满足关系，就是 `bodyFo`{.Agda} 在 `Env T e' e s k z Z`{.Agda} 中的满足关系，作为类型之间的等式。
<!--ja-->
**補題** (`body₉-read`{.Agda}) `Γ₉`{.Agda} における `body₉`{.Agda} の充足は、`Env T e' e s k z Z`{.Agda} における `bodyFo`{.Agda} の充足であり、型の間の等式として成り立つ。
<!--/-->

```agda
      body₉-read : (T e' k Z e s z p q : CS.S)
                 → ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯
                 ≡ ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯
```

<!--en-->
**Proof** This is the renaming theorem `⊨-rename`{.Agda} applied to the agreement `ag₉`{.Agda}.
<!--zh-->
**证明** 这就是把改名定理 `⊨-rename`{.Agda} 用于相符关系 `ag₉`{.Agda}。
<!--ja-->
**証明** これは改名定理 `⊨-rename`{.Agda} を一致 `ag₉`{.Agda} に適用したものである。
<!--/-->

```agda
      body₉-read T e' k Z e s z p q =
        cong ⟨_⟩♯ (Ren.⊨-rename ρ₉ bodyFo (Γ₉ T e' k Z e s z p q)
                    (Env T e' e s k z Z) (ag₉ T e' k Z e s z p q))
```

<!--en-->
**Construction** (`leastWitnessFo`{.Agda}) The formula `leastWitnessFo`{.Agda} binds `T`{.Agda}, `e'`{.Agda} and `k`{.Agda} in `body₉`{.Agda} by three existential quantifiers, leaving the six positions `Z`{.Agda}, `e`{.Agda}, `s`{.Agda}, `z`{.Agda}, `p`{.Agda}, `q`{.Agda}. It is `opaque`{.Agda}, with the two readings that follow.
<!--zh-->
**构造** (`leastWitnessFo`{.Agda}) 公式 `leastWitnessFo`{.Agda} 用三个存在量词约束 `body₉`{.Agda} 中的 `T`{.Agda}、`e'`{.Agda} 与 `k`{.Agda}，留下六个位置 `Z`{.Agda}、`e`{.Agda}、`s`{.Agda}、`z`{.Agda}、`p`{.Agda}、`q`{.Agda}。它是 `opaque`{.Agda} 的，随后是它的两条读取。
<!--ja-->
**構成** (`leastWitnessFo`{.Agda}) 論理式 `leastWitnessFo`{.Agda} は、`body₉`{.Agda} の `T`{.Agda}、`e'`{.Agda}、`k`{.Agda} を三つの存在量化子で束縛し、六つの位置 `Z`{.Agda}、`e`{.Agda}、`s`{.Agda}、`z`{.Agda}、`p`{.Agda}、`q`{.Agda} を残す。これは `opaque`{.Agda} であり、続く二つの読み取りをもつ。
<!--/-->

```agda
    opaque
      leastWitnessFo : Formula CS.S 6
      leastWitnessFo = ∃̇ (∃̇ (∃̇ body₉))
```

<!--en-->
**Lemma** (`leastWitness-in`{.Agda}) A least witness satisfies `leastWitnessFo`{.Agda}: if `LeastWitness Z e s z`{.Agda}, then the environment `Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []`{.Agda} satisfies the formula, whatever `p`{.Agda} and `q`{.Agda} are.
<!--zh-->
**引理** (`leastWitness-in`{.Agda}) 最小见证满足 `leastWitnessFo`{.Agda}：若 `LeastWitness Z e s z`{.Agda}，则无论 `p`{.Agda} 与 `q`{.Agda} 是什么，环境 `Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []`{.Agda} 都满足这条公式。
<!--ja-->
**補題** (`leastWitness-in`{.Agda}) 最小の証人は `leastWitnessFo`{.Agda} を充足する。`LeastWitness Z e s z`{.Agda} なら、`p`{.Agda} と `q`{.Agda} が何であっても、環境 `Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []`{.Agda} はこの論理式を充足する。
<!--/-->

```agda
      leastWitness-in : (Z e s z p q : CS.S) → LeastWitness Z e s z
                      → ⟨ (Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo ⟩♯
```

<!--en-->
**Proof** The goal is a satisfaction of a formula and so null, and `rec♯`{.Agda} opens the sheaf existential of `LeastWitness`{.Agda}. The three witnesses `k`{.Agda}, `e'`{.Agda}, `T`{.Agda} are introduced, and the satisfaction of `body₉`{.Agda} is obtained from that of `bodyFo`{.Agda} by transport along `body₉-read`{.Agda}.
<!--zh-->
**证明** 目标是公式的满足关系，因而是零化命题，`rec♯`{.Agda} 拆开 `LeastWitness`{.Agda} 的层化存在量化。引入三个见证 `k`{.Agda}、`e'`{.Agda}、`T`{.Agda}，`body₉`{.Agda} 的满足关系由 `bodyFo`{.Agda} 的满足关系沿 `body₉-read`{.Agda} 传输得到。
<!--ja-->
**証明** 目標は論理式の充足であり零化命題なので、`rec♯`{.Agda} が `LeastWitness`{.Agda} の層化存在量化を開く。三つの証人 `k`{.Agda}、`e'`{.Agda}、`T`{.Agda} を導入し、`body₉`{.Agda} の充足は `bodyFo`{.Agda} の充足を `body₉-read`{.Agda} に沿って輸送して得られる。
<!--/-->

```agda
      leastWitness-in Z e s z p q = rec♯
        (((Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo) .fst)
        (((Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo) .snd)
        (λ { (T , e' , k , h) →
          ∣ k , ∣ e' , ∣ T , transport (sym (body₉-read T e' k Z e s z p q)) h ∣♯ ∣♯ ∣♯ })
```

<!--en-->
**Lemma** (`leastWitness-out`{.Agda}) Conversely, if the environment satisfies `leastWitnessFo`{.Agda}, then `LeastWitness Z e s z`{.Agda}.
<!--zh-->
**引理** (`leastWitness-out`{.Agda}) 反过来，若环境满足 `leastWitnessFo`{.Agda}，则 `LeastWitness Z e s z`{.Agda} 成立。
<!--ja-->
**補題** (`leastWitness-out`{.Agda}) 逆に、環境が `leastWitnessFo`{.Agda} を充足するなら、`LeastWitness Z e s z`{.Agda} が成り立つ。
<!--/-->

```agda
      leastWitness-out : (Z e s z p q : CS.S)
                       → ⟨ (Z ∷ e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ leastWitnessFo ⟩♯
                       → LeastWitness Z e s z
```

<!--en-->
**Proof** The three quantifiers are opened by `bind♯`{.Agda}, outermost first. The functions `at₁`{.Agda}, `at₂`{.Agda} and `at₃`{.Agda} perform the openings for `k`{.Agda}, `e'`{.Agda} and `T`{.Agda} in turn.
<!--zh-->
**证明** 三个量词由 `bind♯`{.Agda} 从最外层起依次拆开。函数 `at₁`{.Agda}、`at₂`{.Agda} 与 `at₃`{.Agda} 依次完成对 `k`{.Agda}、`e'`{.Agda} 与 `T`{.Agda} 的拆开。
<!--ja-->
**証明** 三つの量化子は `bind♯`{.Agda} で最も外側から順に開かれる。関数 `at₁`{.Agda}、`at₂`{.Agda}、`at₃`{.Agda} が、`k`{.Agda}、`e'`{.Agda}、`T`{.Agda} についての展開を順に行う。
<!--/-->

```agda
      leastWitness-out Z e s z p q h = bind♯ h at₁
        where
```

<!--en-->
The innermost function `at₃`{.Agda} has all three witnesses. It returns the sheaf existential of `LeastWitness`{.Agda}, with the satisfaction of `bodyFo`{.Agda} obtained by transport along `body₉-read`{.Agda} in the other direction.
<!--zh-->
最内层的函数 `at₃`{.Agda} 拥有全部三个见证。它返回 `LeastWitness`{.Agda} 的层化存在量化，其中 `bodyFo`{.Agda} 的满足关系沿 `body₉-read`{.Agda} 反向传输得到。
<!--ja-->
最も内側の関数 `at₃`{.Agda} は三つの証人をすべてもつ。これは `LeastWitness`{.Agda} の層化存在量化を返し、`bodyFo`{.Agda} の充足は `body₉-read`{.Agda} を逆向きに使った輸送で得られる。
<!--/-->

```agda
        at₃ : (k e' : CS.S) → Σ[ T ∶ CS.S ] ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯
            → LeastWitness Z e s z
        at₃ k e' (T , h') = ∣ T , e' , k , transport (body₉-read T e' k Z e s z p q) h' ∣♯
```

<!--en-->
The function `at₂`{.Agda} has `k`{.Agda} and `e'`{.Agda} and opens the innermost existential.
<!--zh-->
函数 `at₂`{.Agda} 拥有 `k`{.Agda} 与 `e'`{.Agda}，拆开最内层的存在量化。
<!--ja-->
関数 `at₂`{.Agda} は `k`{.Agda} と `e'`{.Agda} をもち、最も内側の存在量化を開く。
<!--/-->

```agda
        at₂ : (k : CS.S) → Σ[ e' ∶ CS.S ] ∥ Σ[ T ∶ CS.S ] ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯ ∥♯[ ℓ ]
            → LeastWitness Z e s z
        at₂ k (e' , h') = bind♯ h' (at₃ k e')
```

<!--en-->
The function `at₁`{.Agda} has `k`{.Agda} and opens the existential for `e'`{.Agda}.
<!--zh-->
函数 `at₁`{.Agda} 拥有 `k`{.Agda}，拆开 `e'`{.Agda} 的存在量化。
<!--ja-->
関数 `at₁`{.Agda} は `k`{.Agda} をもち、`e'`{.Agda} についての存在量化を開く。
<!--/-->

```agda
        at₁ : Σ[ k ∶ CS.S ] ∥ Σ[ e' ∶ CS.S ] ∥ Σ[ T ∶ CS.S ]
                ⟨ Γ₉ T e' k Z e s z p q ⊨ body₉ ⟩♯ ∥♯[ ℓ ] ∥♯[ ℓ ]
            → LeastWitness Z e s z
        at₁ (k , h') = bind♯ h' (at₂ k)
```

<!--en-->
### What a least witness determines

A least witness is determined by finite data: the tuple of its parameters, a finite sequence of elements of `Z`{.Agda}, and its key, which lies in the stage `Lset ω`{.Agda}. To extract the number of parameters as a metatheoretic number we use that every member of `ωʟ`{.Agda} is a numeral. **Lemma** (`decode-num`{.Agda}) A member `q`{.Agda} of `ωʟ`{.Agda} is, in the sense of a sheaf existential, the numeral `# n`{.Agda} of a natural number `n`{.Agda}. The specification `ω-specL`{.Agda} of `ωʟ`{.Agda} gives the index of the member, which `numeralL-fst`{.Agda} identifies with the numeral. The lemma is private.
<!--zh-->
### 最小见证决定什么

最小见证由有限的数据决定：它的参数组，即 `Z`{.Agda} 的元素的有限序列，以及它的键，后者在[层]{.term-ref #stage} `Lset ω`{.Agda} 中。为了把参数个数取为元理论中的数，我们用到 `ωʟ`{.Agda} 的每个成员都是数码。**引理** (`decode-num`{.Agda}) `ωʟ`{.Agda} 的成员 `q`{.Agda} 在层化存在量化的意义下，是某个自然数 `n`{.Agda} 的数码 `# n`{.Agda}。`ωʟ`{.Agda} 的规格 `ω-specL`{.Agda} 给出成员的下标，`numeralL-fst`{.Agda} 把它与数码等同。该引理是私有的。
<!--ja-->
### 最小の証人が決めるもの

最小の証人は有限のデータで決まる。そのパラメータの組、すなわち `Z`{.Agda} の要素の有限列と、その鍵で、鍵は段階 `Lset ω`{.Agda} にある。パラメータの個数をメタ理論の数として取り出すため、`ωʟ`{.Agda} のすべての要素が数項であることを使う。**補題** (`decode-num`{.Agda}) `ωʟ`{.Agda} の要素 `q`{.Agda} は、層化存在量化の意味で、ある自然数 `n`{.Agda} の数項 `# n`{.Agda} である。`ωʟ`{.Agda} の仕様 `ω-specL`{.Agda} が要素の添字を与え、`numeralL-fst`{.Agda} がそれを数項と同一視する。この補題は非公開である。
<!--/-->

```agda
    private
      decode-num : (q : CS.S) → q .fst ∈ᵗ ωʟ .fst → ∥ Σ[ n ∶ ℕ ] (q .fst ≡ # n) ∥♯[ ℓ ]
      decode-num q h = map♯ (λ { (n , e) → lower n , (e ∙ numeralL-fst (lower n)) })
        (subst ⟨_⟩♯ (ω-specL q) h)
```

<!--en-->
**Definition** (`LeastWitnessData`{.Agda}) The data attached to a least witness at the tuple `e`{.Agda} and the key `s`{.Agda} over `Z`{.Agda} are a number `n`{.Agda}, a function `g`{.Agda} that assigns to each of `n`{.Agda} positions an index of the presentation of `Z`{.Agda}, the equation that `e`{.Agda} is the graph of the corresponding elements, and the membership of `s`{.Agda} in `Lset ω`{.Agda}.
<!--zh-->
**定义** (`LeastWitnessData`{.Agda}) 附于取自 `Z`{.Agda} 的参数组 `e`{.Agda} 与键 `s`{.Agda} 处最小见证的数据是：数 `n`{.Agda}；给 `n`{.Agda} 个位置各指派 `Z`{.Agda} 的呈现的一个下标的函数 `g`{.Agda}；`e`{.Agda} 是对应元素的图这一等式；以及 `s`{.Agda} 属于 `Lset ω`{.Agda}。
<!--ja-->
**定義** (`LeastWitnessData`{.Agda}) `Z`{.Agda} から取られた組 `e`{.Agda} と鍵 `s`{.Agda} での最小の証人に付随するデータは、数 `n`{.Agda}、`n`{.Agda} 個の位置のそれぞれに `Z`{.Agda} の提示の添字を割り当てる関数 `g`{.Agda}、`e`{.Agda} が対応する要素のグラフであるという等式、そして `s`{.Agda} が `Lset ω`{.Agda} に属することである。
<!--/-->

```agda
    LeastWitnessData : CS.S → CS.S → CS.S → Type (ℓ-suc ℓ)
    LeastWitnessData Z e s =
      Σ[ n ∶ ℕ ] Σ[ g ∶ (Fin n → ⟪ Z .fst ⟫) ]
        ((e .fst ≡ env (λ i → ⟪ Z .fst ⟫↪ (g i))) × (s .fst ∈ᵗ Lset ω))
```

<!--en-->
**Lemma** (`leastWitness-data`{.Agda}) A least witness comes with such data, in the sense of a sheaf existential: if `LeastWitness Z e s z`{.Agda}, then `LeastWitnessData Z e s`{.Agda} holds.
<!--zh-->
**引理** (`leastWitness-data`{.Agda}) 最小见证带有这样的数据，在层化存在量化的意义下：若 `LeastWitness Z e s z`{.Agda}，则 `LeastWitnessData Z e s`{.Agda} 成立。
<!--ja-->
**補題** (`leastWitness-data`{.Agda}) 最小の証人は、層化存在量化の意味で、そのようなデータを伴う。`LeastWitness Z e s z`{.Agda} なら、`LeastWitnessData Z e s`{.Agda} が成り立つ。
<!--/-->

```agda
    opaque
      leastWitness-data : (Z e s z : CS.S) → LeastWitness Z e s z
                        → ∥ LeastWitnessData Z e s ∥♯[ ℓ ]
```

<!--en-->
**Proof** The target is null, so `rec♯`{.Agda} opens `LeastWitness`{.Agda} into the function `body`{.Agda}.
<!--zh-->
**证明** 目标是零化命题，所以 `rec♯`{.Agda} 把 `LeastWitness`{.Agda} 拆开，交给函数 `body`{.Agda}。
<!--ja-->
**証明** 目標は零化命題なので、`rec♯`{.Agda} が `LeastWitness`{.Agda} を開いて関数 `body`{.Agda} に渡す。
<!--/-->

```agda
      leastWitness-data Z e s z =
        rec♯ (∥ LeastWitnessData Z e s ∥♯ₚ[ ℓ ]) (null∥∥♯ _) body
        where
```

<!--en-->
The function `body`{.Agda} receives the sets `T`{.Agda}, `e'`{.Agda}, `k`{.Agda} and the proof `hb`{.Agda} of `bodyFo`{.Agda}.
<!--zh-->
函数 `body`{.Agda} 接收集合 `T`{.Agda}、`e'`{.Agda}、`k`{.Agda} 与 `bodyFo`{.Agda} 的证明 `hb`{.Agda}。
<!--ja-->
関数 `body`{.Agda} は、集合 `T`{.Agda}、`e'`{.Agda}、`k`{.Agda} と `bodyFo`{.Agda} の証明 `hb`{.Agda} を受け取る。
<!--/-->

```agda
        body : Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
                 ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯
             → ∥ LeastWitnessData Z e s ∥♯[ ℓ ]
```

<!--en-->
The first conjunct says that `k`{.Agda} is a member of `ωʟ`{.Agda}, and `decode-num`{.Agda} turns it, in the sense of a sheaf existential, into a natural number `n`{.Agda} with `k`{.Agda} equal to `# n`{.Agda}. The function `at`{.Agda} then builds the data for this `n`{.Agda}.
<!--zh-->
第一个合取支说 `k`{.Agda} 属于 `ωʟ`{.Agda}，`decode-num`{.Agda} 在层化存在量化的意义下把它变成自然数 `n`{.Agda}，使 `k`{.Agda} 等于 `# n`{.Agda}。函数 `at`{.Agda} 再为这个 `n`{.Agda} 构造数据。
<!--ja-->
第一の連言肢は `k`{.Agda} が `ωʟ`{.Agda} の要素であることを述べ、`decode-num`{.Agda} がそれを、層化存在量化の意味で、`k`{.Agda} が `# n`{.Agda} に等しい自然数 `n`{.Agda} に変える。関数 `at`{.Agda} がこの `n`{.Agda} についてのデータを作る。
<!--/-->

```agda
        body (T , e' , k , hb) = map♯ at (decode-num k (BodyRd.b-num T e' e s k z Z hb))
          where
```

<!--en-->
The data consist of `n`{.Agda}, the tuple `g`{.Agda} and the equation `recovers`{.Agda} recovered from the third conjunct, and the membership `s∈Lω`{.Agda} of the key, which is proved next.
<!--zh-->
数据由 `n`{.Agda}、从第三个合取支恢复的参数组 `g`{.Agda} 与等式 `recovers`{.Agda}，以及键的成员关系 `s∈Lω`{.Agda} 组成，最后一项在下面证明。
<!--ja-->
データは、`n`{.Agda}、第三の連言肢から復元される組 `g`{.Agda} と等式 `recovers`{.Agda}、そして鍵の所属 `s∈Lω`{.Agda} からなる。最後のものは次に証明する。
<!--/-->

```agda
          at : Σ[ n ∶ ℕ ] (k .fst ≡ # n) → LeastWitnessData Z e s
          at (n , qk) = n , R.g , R.recovers , s∈Lω
            where
```

<!--en-->
The module `Recover`{.Agda}, from the chapter on sets of environments, recovers a tuple of indices of the presentation of `Z`{.Agda} from the satisfaction of `envOverAt`{.Agda}: it returns `g`{.Agda} and the equation `recovers`{.Agda} that `e`{.Agda} is the graph of the corresponding elements.
<!--zh-->
模块 `Recover`{.Agda} 来自讲环境集合的那一章，它从 `envOverAt`{.Agda} 的满足关系恢复出 `Z`{.Agda} 的呈现的下标组：它交回 `g`{.Agda} 与等式 `recovers`{.Agda}，后者说 `e`{.Agda} 是对应元素的图。
<!--ja-->
モジュール `Recover`{.Agda} は環境の集合の章から来て、`envOverAt`{.Agda} の充足から `Z`{.Agda} の提示の添字の組を復元する。返すのは `g`{.Agda} と、`e`{.Agda} が対応する要素のグラフであるという等式 `recovers`{.Agda} である。
<!--/-->

```agda
            γ : Vec CS.S 7
            γ = Env T e' e s k z Z
            module R = Recover Z n γ i2 i4 i6 qk refl (BodyRd.b-env T e' e s k z Z hb)
              using ( g; recovers )
```

<!--en-->
By `keyIn-out`{.Agda}, the key lies in `C₀`{.Agda} and is, in the sense of a sheaf existential, the pair of the numeral for `suc n`{.Agda} with a set `c`{.Agda}.
<!--zh-->
由 `keyIn-out`{.Agda}，键属于 `C₀`{.Agda}，并且在层化存在量化的意义下是 `suc n`{.Agda} 的数码与某个集合 `c`{.Agda} 的有序对。
<!--ja-->
`keyIn-out`{.Agda} により、鍵は `C₀`{.Agda} に属し、層化存在量化の意味で、`suc n`{.Agda} の数項とある集合 `c`{.Agda} の順序対である。
<!--/-->

```agda
            kr : ((s .fst) ∈ᵗ C₀ .fst) × ∥ Σ[ c ∶ V♯ ] (s .fst ≡ pr (# (suc n)) c) ∥♯[ ℓ ]
            kr = KeyIn.keyIn-out i3 i4 γ n qk (BodyRd.b-key T e' e s k z Z hb)
```

<!--en-->
The goal `s∈Lω`{.Agda} is a membership and so null, and `rec♯`{.Agda} opens the existential into `read`{.Agda}.
<!--zh-->
目标 `s∈Lω`{.Agda} 是成员关系，因而是零化命题，`rec♯`{.Agda} 把存在量化拆开，交给 `read`{.Agda}。
<!--ja-->
目標 `s∈Lω`{.Agda} は所属であり零化命題なので、`rec♯`{.Agda} が存在量化を開いて `read`{.Agda} に渡す。
<!--/-->

```agda
            s∈Lω : s .fst ∈ᵗ Lset ω
            s∈Lω = rec♯ ((s .fst ∈ Lset ω) .fst) ((s .fst ∈ Lset ω) .snd) read (kr .snd)
              where
```

<!--en-->
The set `c`{.Agda} belongs to `C₀`{.Agda} along with the key, so `freeCode-out`{.Agda} says that it is, in the sense of a sheaf existential, the code `limitCode χ`{.Agda} of a formula `χ`{.Agda} without constants.
<!--zh-->
集合 `c`{.Agda} 与键一同属于 `C₀`{.Agda}，所以 `freeCode-out`{.Agda} 说它在层化存在量化的意义下，是某条没有常元的公式 `χ`{.Agda} 的码 `limitCode χ`{.Agda}。
<!--ja-->
集合 `c`{.Agda} は鍵とともに `C₀`{.Agda} に属するので、`freeCode-out`{.Agda} は、それが層化存在量化の意味で、定数をもたない論理式 `χ`{.Agda} の符号 `limitCode χ`{.Agda} であると述べる。
<!--/-->

```agda
              read : Σ[ c ∶ V♯ ] (s .fst ≡ pr (# (suc n)) c) → s .fst ∈ᵗ Lset ω
              read (c , qs) = rec♯ ((s .fst ∈ Lset ω) .fst) ((s .fst ∈ Lset ω) .snd)
```

<!--en-->
The numeral for `suc n`{.Agda} lies in `Lset ω`{.Agda} by `numeral∈limit`{.Agda}, and the code of `χ`{.Agda} lies in `Lset ω`{.Agda} by the membership that accompanies `limitCode`{.Agda}. The lemma `pr∈limit`{.Agda} then puts their ordered pair in `Lset ω`{.Agda}, and the equation `qs`{.Agda} identifies it with the key.
<!--zh-->
由 `numeral∈limit`{.Agda}，`suc n`{.Agda} 的数码属于 `Lset ω`{.Agda}；由伴随 `limitCode`{.Agda} 的成员关系，`χ`{.Agda} 的码属于 `Lset ω`{.Agda}。引理 `pr∈limit`{.Agda} 再把它们的有序对放进 `Lset ω`{.Agda}，等式 `qs`{.Agda} 把它与键等同。
<!--ja-->
`suc n`{.Agda} の数項は `numeral∈limit`{.Agda} により `Lset ω`{.Agda} に属し、`χ`{.Agda} の符号は `limitCode`{.Agda} に付随する所属により `Lset ω`{.Agda} に属する。補題 `pr∈limit`{.Agda} が二つの順序対を `Lset ω`{.Agda} に入れ、等式 `qs`{.Agda} がそれを鍵と同一視する。
<!--/-->

```agda
                (λ { (χ , qc) → subst (λ w → w ∈ᵗ Lset ω) (sym qs)
                       (pr∈limit (# (suc n)) c (numeral∈limit (suc n))
                         (subst (λ w → w ∈ᵗ Lset ω) (sym qc) ((limitCode χ) .snd))) })
```

<!--en-->
The remaining argument of `rec♯`{.Agda} is the existential given by `freeCode-out`{.Agda}, applied to the membership of the second coordinate in `C₀`{.Agda}, which comes from the membership of the key by the equation `qs`{.Agda}.
<!--zh-->
`rec♯`{.Agda} 的最后一个参数是 `freeCode-out`{.Agda} 给出的存在量化，它用于第二坐标属于 `C₀`{.Agda}，该成员关系由键的成员关系借等式 `qs`{.Agda} 得到。
<!--ja-->
`rec♯`{.Agda} の残りの引数は `freeCode-out`{.Agda} が与える存在量化で、第二座標が `C₀`{.Agda} に属することに適用される。この所属は、鍵の所属から等式 `qs`{.Agda} によって得られる。
<!--/-->

```agda
                (freeCode-out (suc n) c (subst (λ u → u ∈ᵗ C₀ .fst) qs (kr .fst)))
```

<!--en-->
**Lemma** (`witFo-leastWitness`{.Agda}) If `z`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}, then, in the sense of a sheaf existential, there are a tuple `e`{.Agda} and a key `s`{.Agda} such that `z`{.Agda} is a least witness at them. The five auxiliary sets that `witFo-out`{.Agda} provides are rearranged, and the others are packaged inside `LeastWitness`{.Agda}.
<!--zh-->
**引理** (`witFo-leastWitness`{.Agda}) 若 `z`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}，则在层化存在量化的意义下，存在参数组 `e`{.Agda} 与键 `s`{.Agda}，使 `z`{.Agda} 是它们处的最小见证。`witFo-out`{.Agda} 提供的五个辅助集合被重新排列，其余几个打包进 `LeastWitness`{.Agda}。
<!--ja-->
**補題** (`witFo-leastWitness`{.Agda}) `z`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足するなら、層化存在量化の意味で、組 `e`{.Agda} と鍵 `s`{.Agda} が存在し、`z`{.Agda} はそれらでの最小の証人である。`witFo-out`{.Agda} が与える五つの補助の集合は並べ替えられ、残りは `LeastWitness`{.Agda} の中に包まれる。
<!--/-->

```agda
      witFo-leastWitness : (z Z : CS.S) → ⟨ (z ∷ Z ∷ []) ⊨ witFo ⟩♯
                         → ∥ Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] LeastWitness Z e s z ∥♯[ ℓ ]
```

<!--en-->
**Proof** The auxiliary sets are rearranged under `map♯`{.Agda}: `e`{.Agda} and `s`{.Agda} are kept free, and `T`{.Agda}, `e'`{.Agda}, `k`{.Agda} are packaged inside `LeastWitness`{.Agda} by `∣_∣♯`{.Agda}.
<!--zh-->
**证明** 辅助集合在 `map♯`{.Agda} 之下重新排列：`e`{.Agda} 与 `s`{.Agda} 保持自由，`T`{.Agda}、`e'`{.Agda}、`k`{.Agda} 由 `∣_∣♯`{.Agda} 打包进 `LeastWitness`{.Agda}。
<!--ja-->
**証明** 補助の集合は `map♯`{.Agda} の下で並べ替えられる。`e`{.Agda} と `s`{.Agda} は自由のままにし、`T`{.Agda}、`e'`{.Agda}、`k`{.Agda} は `∣_∣♯`{.Agda} で `LeastWitness`{.Agda} の中に包まれる。
<!--/-->

```agda
      witFo-leastWitness z Z h = map♯
        (λ { (T , e' , e , s , k , hb) → e , s , ∣ T , e' , k , hb ∣♯ })
        (witFo-out z Z h)
```

<!--en-->
### Least witnesses are unique

Two least witnesses at the same tuple and key are equal. Let a candidate witness be given together with the sets that exhibit it. The module `WitnessBody`{.Agda} collects the facts that follow from the sets alone: the readings of `bodyFo`{.Agda}, the membership of `e'`{.Agda} in `T`{.Agda}, and the membership of the witness in the stage.
<!--zh-->
### 最小见证是唯一的

在同一参数组与键处的两个最小见证相等。给定一个候选见证以及展示它的那些集合。模块 `WitnessBody`{.Agda} 收集仅由这些集合得出的事实：`bodyFo`{.Agda} 的各种读取、`e'`{.Agda} 属于 `T`{.Agda}，以及见证属于[层]{.term-ref #stage}。
<!--ja-->
### 最小の証人は一意である

同じ組と鍵での二つの最小の証人は等しい。候補の証人と、それを示す集合が与えられたとする。モジュール `WitnessBody`{.Agda} は、集合だけから従う事実を集める。`bodyFo`{.Agda} の読み取り、`e'`{.Agda} が `T`{.Agda} に属すること、証人が段階に属することである。
<!--/-->

```agda
    private module WitnessBody (z T e' e s k Z : CS.S) (hb : ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯) where
```

<!--en-->
The readings that the module uses are opened under the name `Rd`{.Agda}.
<!--zh-->
模块用到的读取以名称 `Rd`{.Agda} 打开。
<!--ja-->
モジュールが使う読み取りを、名前 `Rd`{.Agda} で開く。
<!--/-->

```agda
      module Rd = BodyRd T e' e s k z Z
        using ( b-num; b-env; b-cons; b-tab; b-mem; b-stage; b-min )
```

<!--en-->
**Lemma** (`h6`{.Agda}) The set `e'`{.Agda} belongs to `T`{.Agda}, by `b-mem`{.Agda}.
<!--zh-->
**引理** (`h6`{.Agda}) 集合 `e'`{.Agda} 属于 `T`{.Agda}，由 `b-mem`{.Agda} 得出。
<!--ja-->
**補題** (`h6`{.Agda}) 集合 `e'`{.Agda} は `T`{.Agda} に属する。これは `b-mem`{.Agda} による。
<!--/-->

```agda
      h6 : e' .fst ∈ᵗ T .fst
      h6 = Rd.b-mem hb
```

<!--en-->
**Lemma** (`h7`{.Agda}) The witness `z`{.Agda} belongs to the stage `A`{.Agda}, by `b-stage`{.Agda}.
<!--zh-->
**引理** (`h7`{.Agda}) 见证 `z`{.Agda} 属于[层]{.term-ref #stage} `A`{.Agda}，由 `b-stage`{.Agda} 得出。
<!--ja-->
**補題** (`h7`{.Agda}) 証人 `z`{.Agda} は段階 `A`{.Agda} に属する。これは `b-stage`{.Agda} による。
<!--/-->

```agda
      h7 : z .fst ∈ᵗ A .fst
      h7 = Rd.b-stage hb
```

<!--en-->
The submodule `AtNum`{.Agda} fixes the number of parameters as a natural number `n`{.Agda} with `k`{.Agda} equal to `# n`{.Agda}, and recovers the tuple from the third conjunct by the module `Recover`{.Agda}.
<!--zh-->
子模块 `AtNum`{.Agda} 把参数个数固定为自然数 `n`{.Agda}，使 `k`{.Agda} 等于 `# n`{.Agda}，并借模块 `Recover`{.Agda} 从第三个合取支恢复出参数组。
<!--ja-->
サブモジュール `AtNum`{.Agda} は、パラメータの個数を、`k`{.Agda} が `# n`{.Agda} に等しい自然数 `n`{.Agda} として固定し、モジュール `Recover`{.Agda} によって第三の連言肢から組を復元する。
<!--/-->

```agda
      module AtNum (n : ℕ) (qk : k .fst ≡ # n) where
        module R = Recover Z n (Env T e' e s k z Z) i2 i4 i6 qk refl (Rd.b-env hb)
          using ( g; recovers )
```

<!--en-->
**Construction** (`g′`{.Agda}) The tuple of sets of the hierarchy that the recovered indices name.
<!--zh-->
**构造** (`g′`{.Agda}) 恢复出的下标所命名的层级集合组成的组。
<!--ja-->
**構成** (`g′`{.Agda}) 復元された添字が名指す、階層の集合の組。
<!--/-->

```agda
        g′ : Fin n → V♯
        g′ i = ⟪ Z .fst ⟫↪ (R.g i)
```

<!--en-->
**Lemma** (`hE`{.Agda}) The set `e`{.Agda} is the graph of `g′`{.Agda}. This is the equation `recovers`{.Agda}.
<!--zh-->
**引理** (`hE`{.Agda}) 集合 `e`{.Agda} 是 `g′`{.Agda} 的图。这就是等式 `recovers`{.Agda}。
<!--ja-->
**補題** (`hE`{.Agda}) 集合 `e`{.Agda} は `g′`{.Agda} のグラフである。これは等式 `recovers`{.Agda} である。
<!--/-->

```agda
        hE : e .fst ≡ env g′
        hE = R.recovers
```

<!--en-->
The module `WitnessUnique`{.Agda} compares two witnesses `z`{.Agda} and `z'`{.Agda} that are exhibited by two sets of auxiliary data over the same `e`{.Agda}, `s`{.Agda} and `Z`{.Agda}; the number `n`{.Agda} of parameters is read from the first. The argument is by trichotomy of the well-order of the stage: if `z`{.Agda} were below `z'`{.Agda}, then `z`{.Agda} would satisfy the formula and contradict the minimality of `z'`{.Agda}, and symmetrically; so they are equal.
<!--zh-->
模块 `WitnessUnique`{.Agda} 比较两个见证 `z`{.Agda} 与 `z'`{.Agda}，它们由两组辅助数据展示，位于同一个 `e`{.Agda}、`s`{.Agda} 与 `Z`{.Agda} 之上；参数个数 `n`{.Agda} 取自第一个见证。论证依据[层]{.term-ref #stage}良序的三分律：若 `z`{.Agda} 低于 `z'`{.Agda}，则 `z`{.Agda} 满足公式，与 `z'`{.Agda} 的最小性矛盾，反过来也一样；所以二者相等。
<!--ja-->
モジュール `WitnessUnique`{.Agda} は二つの証人 `z`{.Agda} と `z'`{.Agda} を比べる。二つは同じ `e`{.Agda}、`s`{.Agda}、`Z`{.Agda} の上の二組の補助データで示され、パラメータの個数 `n`{.Agda} は最初の証人から読み取る。議論は段階の整列順序の三分律による。`z`{.Agda} が `z'`{.Agda} より下にあるなら、`z`{.Agda} が論理式を充足して `z'`{.Agda} の最小性と矛盾し、逆も同様なので、二つは等しい。
<!--/-->

```agda
    private module WitnessUnique (Z e s z T e' k : CS.S) (hb : ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯) (z' T₂ e'₂ k₂ : CS.S) (hb₂ : ⟨ Env T₂ e'₂ e s k₂ z' Z ⊨ bodyFo ⟩♯) (n : ℕ) (qk : k .fst ≡ # n) where
```

<!--en-->
The module `WitnessBody`{.Agda} is instantiated for each of the two witnesses, and `N`{.Agda} fixes the tuple recovered for the first.
<!--zh-->
模块 `WitnessBody`{.Agda} 对两个见证各实例化一次，`N`{.Agda} 固定为第一个见证恢复出的参数组。
<!--ja-->
モジュール `WitnessBody`{.Agda} は二つの証人のそれぞれについて具体化され、`N`{.Agda} は最初の証人について復元された組を固定する。
<!--/-->

```agda
      module A₁ = WitnessBody z T e' e s k Z hb
      module A₂ = WitnessBody z' T₂ e'₂ e s k₂ Z hb₂
      module N = A₁.AtNum n qk
```

<!--en-->
The two witnesses are packaged as elements of `SL`{.Agda}, the carrier of the order, by their memberships in the stage.
<!--zh-->
两个见证凭各自属于[层]{.term-ref #stage}，被包装成序的载体 `SL`{.Agda} 的元素。
<!--ja-->
二つの証人は、段階への所属によって、順序の台 `SL`{.Agda} の要素として包まれる。
<!--/-->

```agda
      zS : SL
      zS = z .fst , A₁.h7

      z'S : SL
      z'S = z' .fst , A₂.h7
```

<!--en-->
Both extensions `e'`{.Agda} and `e'₂`{.Agda} are graphs of the tuple that begins with the respective witness and continues with `g′`{.Agda}, by `b-cons`{.Agda}.
<!--zh-->
由 `b-cons`{.Agda}，两个扩充 `e'`{.Agda} 与 `e'₂`{.Agda} 分别是以各自的见证开头、接着 `g′`{.Agda} 的组的图。
<!--ja-->
`b-cons`{.Agda} により、二つの拡張 `e'`{.Agda} と `e'₂`{.Agda} は、それぞれの証人で始まり `g′`{.Agda} が続く組のグラフである。
<!--/-->

```agda
      e'≡ : e' .fst ≡ env (cons (z .fst) N.g′)
      e'≡ = A₁.Rd.b-cons N.g′ N.hE hb

      e'₂≡ : e'₂ .fst ≡ env (cons (z' .fst) N.g′)
      e'₂≡ = A₂.Rd.b-cons N.g′ N.hE hb₂
```

<!--en-->
**Lemma** (`T≡`{.Agda}) The satisfaction sets `T`{.Agda} and `T₂`{.Agda} coincide. Both are the value of the table at the key `s`{.Agda}, by `b-tab`{.Agda} and `pairs-out`{.Agda}, and the value at `s`{.Agda} does not depend on the proof of membership.
<!--zh-->
**引理** (`T≡`{.Agda}) 满足集 `T`{.Agda} 与 `T₂`{.Agda} 重合。由 `b-tab`{.Agda} 与 `pairs-out`{.Agda}，二者都是表在键 `s`{.Agda} 处的值，而 `s`{.Agda} 处的值不依赖成员关系的证明。
<!--ja-->
**補題** (`T≡`{.Agda}) 充足集合 `T`{.Agda} と `T₂`{.Agda} は一致する。`b-tab`{.Agda} と `pairs-out`{.Agda} により、どちらも表の鍵 `s`{.Agda} での値であり、`s`{.Agda} での値は所属の証明に依存しない。
<!--/-->

```agda
      T≡ : T .fst ≡ T₂ .fst
      T≡ =
```

<!--en-->
The two memberships of the pairs in `pairs`{.Agda} give the values as `p`{.Agda} and `q`{.Agda}, and the two proofs of the membership of `s`{.Agda} in the domain are equal, because the membership is a proposition.
<!--zh-->
`pairs`{.Agda} 中两个有序对的成员关系把值给作 `p`{.Agda} 与 `q`{.Agda}，而 `s`{.Agda} 属于论域的两个证明相等，因为成员关系是命题。
<!--ja-->
`pairs`{.Agda} の中の二つの順序対への所属は、値を `p`{.Agda} と `q`{.Agda} として与え、`s`{.Agda} が論域に属することの二つの証明は、所属が命題なので等しい。
<!--/-->

```agda
        let p = SM.pairs-out s T (A₁.Rd.b-tab hb)
            q = SM.pairs-out s T₂ (A₂.Rd.b-tab hb₂)
        in p .snd ∙ cong (λ m → (SM.valOf s m) .fst)
          ((s .fst ∈ (AllCodes A) .fst) .fst .snd (p .fst) (q .fst)) ∙ sym (q .snd)
```

<!--en-->
**Lemma** (`not-below`{.Agda}) No witness is below another one. Suppose that `a`{.Agda} is exhibited by auxiliary data with `Ta`{.Agda}, `e'a`{.Agda}, `ka`{.Agda}, and that `b`{.Agda} satisfies the formula for the same tuple, in the sense that the graph `e'b`{.Agda} of `b`{.Agda} followed by `g′`{.Agda} belongs to `Ta`{.Agda}. Then `b`{.Agda} is not below `a`{.Agda} in the order of the stage.
<!--zh-->
**引理** (`not-below`{.Agda}) 没有见证低于另一个见证。设 `a`{.Agda} 由含 `Ta`{.Agda}、`e'a`{.Agda}、`ka`{.Agda} 的辅助数据展示，而 `b`{.Agda} 对同一个参数组满足公式，意思是 `b`{.Agda} 接 `g′`{.Agda} 的组的图 `e'b`{.Agda} 属于 `Ta`{.Agda}。则 `b`{.Agda} 在[层]{.term-ref #stage}的序中不低于 `a`{.Agda}。
<!--ja-->
**補題** (`not-below`{.Agda}) どの証人も他の証人より下にはない。`a`{.Agda} が `Ta`{.Agda}、`e'a`{.Agda}、`ka`{.Agda} をもつ補助データで示され、`b`{.Agda} が同じ組についての論理式を充足する、すなわち `b`{.Agda} に `g′`{.Agda} を続けた組のグラフ `e'b`{.Agda} が `Ta`{.Agda} に属するとする。このとき `b`{.Agda} は段階の順序で `a`{.Agda} より下にない。
<!--/-->

```agda
      not-below : (a b : CS.S) (ha : a .fst ∈ᵗ A .fst) (hb' : b .fst ∈ᵗ A .fst)
                  (Ta e'a ka : CS.S) (hba : ⟨ Env Ta e'a e s ka a Z ⊨ bodyFo ⟩♯)
                  (e'b : CS.S) → e'b .fst ≡ env (cons (b .fst) N.g′) → e'b .fst ∈ᵗ Ta .fst
                → relOf wL (b .fst , hb') (a .fst , ha) → ⊥₀
```

<!--en-->
**Proof** If `b`{.Agda} were below `a`{.Agda}, then the pair of `b`{.Agda} and `a`{.Agda} would belong to `Rel`{.Agda}, by `relL-fill`{.Agda}, and the minimality `b-min`{.Agda} of `a`{.Agda} would refute it.
<!--zh-->
**证明** 若 `b`{.Agda} 低于 `a`{.Agda}，则由 `relL-fill`{.Agda}，`b`{.Agda} 与 `a`{.Agda} 的有序对属于 `Rel`{.Agda}，而 `a`{.Agda} 的最小性 `b-min`{.Agda} 会反驳它。
<!--ja-->
**証明** `b`{.Agda} が `a`{.Agda} より下にあるなら、`relL-fill`{.Agda} により `b`{.Agda} と `a`{.Agda} の順序対は `Rel`{.Agda} に属し、`a`{.Agda} の最小性 `b-min`{.Agda} がそれを反駁する。
<!--/-->

```agda
      not-below a b ha hb' Ta e'a ka hba e'b qe hm b<a =
        BodyRd.b-min Ta e'a e s ka a Z N.g′ N.hE hba b hb' e'b qe hm
          (relL-fill lam λ-isL ordλ (b .fst , hb') (a .fst , ha) b<a)
```

<!--en-->
**Lemma** (`result`{.Agda}) The two witnesses are equal. The goal is an equation in `V♯`{.Agda}, hence null by `nullPath`{.Agda}, and the order of the stage is trichotomous, by `tri∙`{.Agda}, in the sense of a sheaf existential. So `rec♯`{.Agda} opens a trichotomy into the function `go`{.Agda}.
<!--zh-->
**引理** (`result`{.Agda}) 两个见证相等。目标是 `V♯`{.Agda} 中的等式，由 `nullPath`{.Agda} 它是零化命题，而[层]{.term-ref #stage}的序满足三分律 `tri∙`{.Agda}，是层化存在量化意义下的。所以 `rec♯`{.Agda} 把一个三分律拆开，交给函数 `go`{.Agda}。
<!--ja-->
**補題** (`result`{.Agda}) 二つの証人は等しい。目標は `V♯`{.Agda} の等式であり、`nullPath`{.Agda} により零化命題である。段階の順序は、層化存在量化の意味で、`tri∙`{.Agda} により三分律をみたす。そこで `rec♯`{.Agda} が三分律の一つを開いて関数 `go`{.Agda} に渡す。
<!--/-->

```agda
      result : z .fst ≡ z' .fst
      result = rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
        (nullPath (z .fst) (z' .fst)) go (SWO♯.tri∙ wL zS z'S)
```

<!--en-->
The function `go`{.Agda} treats the three cases of the trichotomy.
<!--zh-->
函数 `go`{.Agda} 处理三分律的三种情形。
<!--ja-->
関数 `go`{.Agda} は三分律の三つの場合を扱う。
<!--/-->

```agda
        where
        go : Tri∙ (relOf wL zS z'S) (zS ≡ z'S) (relOf wL z'S zS) → z .fst ≡ z' .fst
```

<!--en-->
If `z`{.Agda} is below `z'`{.Agda}, then `z`{.Agda} satisfies the formula for the same tuple, because `e'`{.Agda} is in `T`{.Agda} and `T`{.Agda} equals `T₂`{.Agda}, so `not-below`{.Agda} refutes the case.
<!--zh-->
若 `z`{.Agda} 低于 `z'`{.Agda}，则 `z`{.Agda} 对同一参数组满足公式，因为 `e'`{.Agda} 在 `T`{.Agda} 中，而 `T`{.Agda} 等于 `T₂`{.Agda}，所以 `not-below`{.Agda} 反驳这一情形。
<!--ja-->
`z`{.Agda} が `z'`{.Agda} より下にあるなら、`e'`{.Agda} が `T`{.Agda} に属し `T`{.Agda} が `T₂`{.Agda} に等しいので、`z`{.Agda} は同じ組についての論理式を充足し、`not-below`{.Agda} がこの場合を反駁する。
<!--/-->

```agda
        go (tri-lt h) = ⊥₀-rec (not-below z' z A₂.h7 A₁.h7 T₂ e'₂ k₂ hb₂ e' e'≡
                      (subst (λ t → e' .fst ∈ᵗ t) T≡ A₁.h6) h)
```

<!--en-->
If `zS`{.Agda} and `z'S`{.Agda} are equal, so are their underlying sets.
<!--zh-->
若 `zS`{.Agda} 与 `z'S`{.Agda} 相等，则它们的底层集合相等。
<!--ja-->
`zS`{.Agda} と `z'S`{.Agda} が等しければ、それらの基礎となる集合も等しい。
<!--/-->

```agda
        go (tri-eq q) = cong (λ p → p .fst) q
```

<!--en-->
The third case, in which `z'`{.Agda} is below `z`{.Agda}, is symmetric to the first.
<!--zh-->
第三种情形，即 `z'`{.Agda} 低于 `z`{.Agda}，与第一种对称。
<!--ja-->
`z'`{.Agda} が `z`{.Agda} より下にある第三の場合は、第一の場合と対称である。
<!--/-->

```agda
        go (tri-gt h) = ⊥₀-rec (not-below z z' A₁.h7 A₂.h7 T e' k hb e'₂ e'₂≡
                      (subst (λ t → e'₂ .fst ∈ᵗ t) (sym T≡) A₂.h6) h)
```

<!--en-->
**Lemma** (`leastWitness-unique`{.Agda}) Two least witnesses at the same tuple and key over `Z`{.Agda} have the same underlying set. **Proof** The goal `Goal`{.Agda} is an equation in `V♯`{.Agda}, and null. The two sheaf existentials of `LeastWitness`{.Agda} are opened in turn by `rec♯`{.Agda}, and the function `inner`{.Agda} receives the two exhibiting data.
<!--zh-->
**引理** (`leastWitness-unique`{.Agda}) 取自 `Z`{.Agda} 的同一参数组与键处的两个最小见证有相同的底层集合。**证明** 目标 `Goal`{.Agda} 是 `V♯`{.Agda} 中的等式，是零化命题。`LeastWitness`{.Agda} 的两个层化存在量化由 `rec♯`{.Agda} 依次拆开，函数 `inner`{.Agda} 接收这两组展示数据。
<!--ja-->
**補題** (`leastWitness-unique`{.Agda}) `Z`{.Agda} 上の同じ組と鍵での二つの最小の証人は、基礎となる集合が等しい。**証明** 目標 `Goal`{.Agda} は `V♯`{.Agda} の等式であり、零化命題である。`LeastWitness`{.Agda} の二つの層化存在量化は `rec♯`{.Agda} で順に開かれ、関数 `inner`{.Agda} が二つの示すデータを受け取る。
<!--/-->

```agda
    opaque
      leastWitness-unique : (Z e s z z' : CS.S) → LeastWitness Z e s z
                          → LeastWitness Z e s z' → z .fst ≡ z' .fst
      leastWitness-unique Z e s z z' l l' = rec♯ Goal nGoal (λ a → rec♯ Goal nGoal (λ b → inner a b) l') l
```

<!--en-->
The goal and its nullness are named.
<!--zh-->
目标与它的零化性在此命名。
<!--ja-->
目標とその零化性に名前を付ける。
<!--/-->

```agda
        where
        Goal : hProp (ℓ-suc ℓ)
        Goal = (z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst)
```

<!--en-->
The nullness of `Goal`{.Agda} is `nullPath`{.Agda}.
<!--zh-->
`Goal`{.Agda} 的零化性就是 `nullPath`{.Agda}。
<!--ja-->
`Goal`{.Agda} の零化性は `nullPath`{.Agda} である。
<!--/-->

```agda
        nGoal : isNull ℓ Goal
        nGoal = nullPath (z .fst) (z' .fst)
```

<!--en-->
The function `inner`{.Agda} takes the data of both witnesses.
<!--zh-->
函数 `inner`{.Agda} 接收两个见证的数据。
<!--ja-->
関数 `inner`{.Agda} は二つの証人のデータを受け取る。
<!--/-->

```agda
        inner : (Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ k ∶ CS.S ]
                   ⟨ Env T e' e s k z Z ⊨ bodyFo ⟩♯)
              → (Σ[ T₂ ∶ CS.S ] Σ[ e'₂ ∶ CS.S ] Σ[ k₂ ∶ CS.S ]
                   ⟨ Env T₂ e'₂ e s k₂ z' Z ⊨ bodyFo ⟩♯)
              → z .fst ≡ z' .fst
```

<!--en-->
The number of parameters of the first witness is decoded by `decode-num`{.Agda}, in the sense of a sheaf existential, and `WitnessUnique.result`{.Agda} then applies, because the conclusion is again an equation and so null.
<!--zh-->
第一个见证的参数个数由 `decode-num`{.Agda} 在层化存在量化的意义下解码，随后 `WitnessUnique.result`{.Agda} 适用，因为结论仍是等式，因而是零化命题。
<!--ja-->
最初の証人のパラメータの個数は `decode-num`{.Agda} によって、層化存在量化の意味で復号され、続いて `WitnessUnique.result`{.Agda} が適用される。結論はやはり等式で零化命題だからである。
<!--/-->

```agda
        inner (T , e' , k , hb) (T₂ , e'₂ , k₂ , hb₂) =
          rec♯ Goal nGoal
            (λ { (n , qk) → WitnessUnique.result Z e s z T e' k hb z' T₂ e'₂ k₂ hb₂ n qk })
            (decode-num k (BodyRd.b-num T e' e s k z Z hb))
```

<!--en-->
### Numerals and vectors

The last helpers serve the construction of the step. **Lemma** (`ω-num`{.Agda}) The statement of `decode-num`{.Agda} is needed again outside the private block, by the construction of the step: a member of `ωʟ`{.Agda} is, in the sense of a sheaf existential, a numeral.
<!--zh-->
### 数码与向量

最后几个辅助事实服务于步骤的构造。**引理** (`ω-num`{.Agda}) 步骤的构造在私有块之外也需要 `decode-num`{.Agda} 的陈述：`ωʟ`{.Agda} 的成员在层化存在量化的意义下是数码。
<!--ja-->
### 数項とベクトル

最後の補助事項は、操作の構成に使う。**補題** (`ω-num`{.Agda}) 操作の構成は、非公開のブロックの外でも `decode-num`{.Agda} の主張を必要とする。`ωʟ`{.Agda} の要素は、層化存在量化の意味で、数項である。
<!--/-->

```agda
    ω-num : (q : CS.S) → q .fst ∈ᵗ ωʟ .fst → ∥ Σ[ n ∶ ℕ ] (q .fst ≡ # n) ∥♯[ ℓ ]
    ω-num q h = map♯ (λ { (n , e) → lower n , (e ∙ numeralL-fst (lower n)) })
      (subst ⟨_⟩♯ (ω-specL q) h)
```

<!--en-->
**Construction** (`vecOf`{.Agda}) A function from positions to elements of `SL`{.Agda} is converted into a vector of the same length, by recursion on the length. The step formula needs vectors of parameters, whereas the tuples recovered from environments are functions.
<!--zh-->
**构造** (`vecOf`{.Agda}) 位置到 `SL`{.Agda} 的元素的函数，按长度递归，转成同样长度的向量。步骤公式需要参数向量，而从环境恢复出的参数组是函数。
<!--ja-->
**構成** (`vecOf`{.Agda}) 位置から `SL`{.Agda} の要素への関数を、長さについての再帰で、同じ長さのベクトルに変換する。操作の論理式はパラメータのベクトルを必要とするが、環境から復元される組は関数である。
<!--/-->

```agda
    vecOf : {k : ℕ} → (Fin k → SL) → Vec SL k
    vecOf {0} f = []
    vecOf {suc k} f = f zero ∷ vecOf (λ i → f (suc i))
```

<!--en-->
**Lemma** (`lookup-vecOf`{.Agda}) Looking up position `i`{.Agda} in `vecOf f`{.Agda} returns `f i`{.Agda}. **Proof** By induction on the length, with `refl`{.Agda} at the first position.
<!--zh-->
**引理** (`lookup-vecOf`{.Agda}) 在 `vecOf f`{.Agda} 中查找位置 `i`{.Agda} 得到 `f i`{.Agda}。**证明** 对长度归纳，在第一个位置处由 `refl`{.Agda} 成立。
<!--ja-->
**補題** (`lookup-vecOf`{.Agda}) `vecOf f`{.Agda} の位置 `i`{.Agda} を引くと `f i`{.Agda} が得られる。**証明** 長さについての帰納法で、最初の位置では `refl`{.Agda} による。
<!--/-->

```agda
    lookup-vecOf : {k : ℕ} (f : Fin k → SL) (i : Fin k) → lookup i (vecOf f) ≡ f i
    lookup-vecOf {suc k} f zero = refl
    lookup-vecOf {suc k} f (suc i) = lookup-vecOf (λ j → f (suc j)) i
```

<!--en-->
### From a least witness to the formula

The formula has to hold of every least witness. Let `Z`{.Agda} be a constructible set, `χ`{.Agda} a formula without constants and with `suc k`{.Agda} variables, `vs`{.Agda} parameters drawn from `Z`{.Agda}, and `w₀`{.Agda} a proof that `χ`{.Agda} has a witness at `vs`{.Agda}. The module `Least`{.Agda} shows that the least witness `search k χ vs w₀`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}. It names the seven sets and proves the eight conditions of `bodyFo`{.Agda} one by one.
<!--zh-->
### 从最小见证到公式

公式必须对每个最小见证成立。设 `Z`{.Agda} 是可构造集合，`χ`{.Agda} 是没有常元、含 `suc k`{.Agda} 个变元的公式，`vs`{.Agda} 是取自 `Z`{.Agda} 的参数，`w₀`{.Agda} 是 `χ`{.Agda} 在 `vs`{.Agda} 处有见证的证明。模块 `Least`{.Agda} 证明最小见证 `search k χ vs w₀`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}。它给出七个集合的名称，并逐条证明 `bodyFo`{.Agda} 的八个条件。
<!--ja-->
### 最小の証人から論理式へ

論理式は、すべての最小の証人について成り立たなければならない。`Z`{.Agda} を構成可能集合、`χ`{.Agda} を定数をもたず `suc k`{.Agda} 個の変数をもつ論理式、`vs`{.Agda} を `Z`{.Agda} から取られたパラメータ、`w₀`{.Agda} を `χ`{.Agda} が `vs`{.Agda} で証人をもつことの証明とする。モジュール `Least`{.Agda} は、最小の証人 `search k χ vs w₀`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足することを示す。七つの集合に名前を付け、`bodyFo`{.Agda} の八つの条件を一つずつ証明する。
<!--/-->

```agda
    module Least (Z : CS.S) (k : ℕ) (χ : Formula (⊥* {ℓ}) (suc k)) (vs : Vec SL k)
                 (from : From Z vs) (w₀ : Sat k χ vs) where
```

<!--en-->
**Definition** (`P`{.Agda}) The predicate that the witness has to satisfy sends a candidate `a`{.Agda} to the truth value of `χ`{.Agda} at the environment `a ∷ vs`{.Agda}.
<!--zh-->
**定义** (`P`{.Agda}) 见证必须满足的谓词，把候选 `a`{.Agda} 送到 `χ`{.Agda} 在环境 `a ∷ vs`{.Agda} 处的真值。
<!--ja-->
**定義** (`P`{.Agda}) 証人が満たすべき述語は、候補 `a`{.Agda} を、`χ`{.Agda} の環境 `a ∷ vs`{.Agda} での真理値に送る。
<!--/-->

```agda
      P : SL → Ω♯⁺ ℓ
      P a = (a ∷ vs) ⊨₀ χ
```

<!--en-->
**Construction** (`a`{.Agda}) The least witness `search k χ vs w₀`{.Agda}, an element of `SL`{.Agda}.
<!--zh-->
**构造** (`a`{.Agda}) 最小见证 `search k χ vs w₀`{.Agda}，是 `SL`{.Agda} 的元素。
<!--ja-->
**構成** (`a`{.Agda}) 最小の証人 `search k χ vs w₀`{.Agda}。`SL`{.Agda} の要素である。
<!--/-->

```agda
      a : SL
      a = search k χ vs w₀
```

<!--en-->
**Lemma** (`a-least`{.Agda}) The witness `a`{.Agda} is least for `P`{.Agda} in the order `wL`{.Agda}. This is `search-least`{.Agda}.
<!--zh-->
**引理** (`a-least`{.Agda}) 见证 `a`{.Agda} 对 `P`{.Agda} 在序 `wL`{.Agda} 中是最小的。这就是 `search-least`{.Agda}。
<!--ja-->
**補題** (`a-least`{.Agda}) 証人 `a`{.Agda} は、順序 `wL`{.Agda} で `P`{.Agda} について最小である。これは `search-least`{.Agda} である。
<!--/-->

```agda
      a-least : IsLeast wL P a
      a-least = search-least k χ vs w₀
```

<!--en-->
**Construction** (`aS`{.Agda}) The witness as an element of `CS.S`{.Agda}. Its constructibility comes from its membership in the stage.
<!--zh-->
**构造** (`aS`{.Agda}) 作为 `CS.S`{.Agda} 的元素的见证。它的可构造性来自它属于[层]{.term-ref #stage}。
<!--ja-->
**構成** (`aS`{.Agda}) `CS.S`{.Agda} の要素としての証人。その構成可能性は段階への所属から来る。
<!--/-->

```agda
      aS : CS.S
      aS = a .fst , Lset→isL lam ordλ (a .fst) (a .snd)
```

<!--en-->
Since `vs`{.Agda} is drawn from `Z`{.Agda}, each entry belongs to `Z`{.Agda}, and the presentation of `Z`{.Agda} gives it an index. **Construction** (`g`{.Agda}) The tuple of indices, one for each position, found in the fibre of the presentation over the entry.
<!--zh-->
因为 `vs`{.Agda} 取自 `Z`{.Agda}，每个分量都属于 `Z`{.Agda}，`Z`{.Agda} 的呈现给它一个下标。**构造** (`g`{.Agda}) 下标组，每个位置一个，在呈现于该分量之上的纤维中找到。
<!--ja-->
`vs`{.Agda} は `Z`{.Agda} から取られているので、各成分は `Z`{.Agda} に属し、`Z`{.Agda} の提示がそれに添字を与える。**構成** (`g`{.Agda}) 添字の組。各位置に一つずつあり、成分の上の提示のファイバーに見つかる。
<!--/-->

```agda
      g : Ix Z k
      g i = ∈-asFiber {z = (lookup i vs) .fst} {v = Z .fst} (from i) .fst
```

<!--en-->
**Lemma** (`g-val`{.Agda}) The element of the hierarchy that the index at a position names is the entry of `vs`{.Agda} at that position. This is the equation in the fibre.
<!--zh-->
**引理** (`g-val`{.Agda}) 某个位置的下标所命名的层级元素，就是 `vs`{.Agda} 在该位置的分量。这就是纤维中的等式。
<!--ja-->
**補題** (`g-val`{.Agda}) ある位置の添字が名指す階層の要素は、その位置の `vs`{.Agda} の成分である。これはファイバーの中の等式である。
<!--/-->

```agda
      g-val : (i : Fin k) → ⟪ Z .fst ⟫↪ (g i) ≡ (lookup i vs) .fst
      g-val i = ∈-asFiber {z = (lookup i vs) .fst} {v = Z .fst} (from i) .snd
```

<!--en-->
**Construction** (`g′`{.Agda}) The tuple of sets of the hierarchy that the indices name.
<!--zh-->
**构造** (`g′`{.Agda}) 下标所命名的层级集合组成的组。
<!--ja-->
**構成** (`g′`{.Agda}) 添字が名指す、階層の集合の組。
<!--/-->

```agda
      g′ : Fin k → V♯
      g′ i = ⟪ Z .fst ⟫↪ (g i)
```

<!--en-->
**Construction** (`e`{.Agda}) The coded tuple of the parameters is `envS Z g`{.Agda}, a constructible set whose underlying set is the graph of `g′`{.Agda}.
<!--zh-->
**构造** (`e`{.Agda}) 参数组的编码是 `envS Z g`{.Agda}，一个可构造集合，其底层集合是 `g′`{.Agda} 的图。
<!--ja-->
**構成** (`e`{.Agda}) パラメータの組の符号は `envS Z g`{.Agda} であり、基礎となる集合が `g′`{.Agda} のグラフであるような構成可能集合である。
<!--/-->

```agda
      e : CS.S
      e = envS Z g
```

<!--en-->
**Construction** (`ext`{.Agda}) For a candidate `b`{.Agda}, the coded environment `ext b`{.Agda} is the tuple `b`{.Agda} followed by `vs`{.Agda}, as a constructible set, from the chapter on the satisfaction bridge. It is the element that the satisfaction set `T`{.Agda} is to contain when `b`{.Agda} satisfies `χ`{.Agda}.
<!--zh-->
**构造** (`ext`{.Agda}) 对候选 `b`{.Agda}，编码环境 `ext b`{.Agda} 是 `b`{.Agda} 接 `vs`{.Agda} 的组，作为可构造集合，来自讲满足关系桥的那一章。当 `b`{.Agda} 满足 `χ`{.Agda} 时，满足集 `T`{.Agda} 应当含有的正是这个元素。
<!--ja-->
**構成** (`ext`{.Agda}) 候補 `b`{.Agda} について、符号化された環境 `ext b`{.Agda} は、`b`{.Agda} に `vs`{.Agda} を続けた組を構成可能集合として表したもので、充足関係の橋の章から来る。`b`{.Agda} が `χ`{.Agda} を充足するとき、充足集合 `T`{.Agda} が含むべき要素がこれである。
<!--/-->

```agda
      ext : SL → CS.S
      ext b = envFor A (b ∷ vs)
```

<!--en-->
**Lemma** (`ext-graph`{.Agda}) The set underlying `ext b`{.Agda} is the graph of the tuple `cons (b .fst) g′`{.Agda}. The graph of the environment `b ∷ vs`{.Agda} is rewritten using `g-val`{.Agda} at each position of `vs`{.Agda}, and the first position holds `b`{.Agda} itself.
<!--zh-->
**引理** (`ext-graph`{.Agda}) `ext b`{.Agda} 的底层集合是组 `cons (b .fst) g′`{.Agda} 的图。环境 `b ∷ vs`{.Agda} 的图在 `vs`{.Agda} 的每个位置上用 `g-val`{.Agda} 改写，第一个位置放的是 `b`{.Agda} 本身。
<!--ja-->
**補題** (`ext-graph`{.Agda}) `ext b`{.Agda} の基礎となる集合は、組 `cons (b .fst) g′`{.Agda} のグラフである。環境 `b ∷ vs`{.Agda} のグラフは `vs`{.Agda} の各位置で `g-val`{.Agda} を使って書き換えられ、最初の位置には `b`{.Agda} 自身がある。
<!--/-->

```agda
      ext-graph : (b : SL) → (ext b) .fst ≡ env (cons (b .fst) g′)
      ext-graph b = envFor-graph A (b ∷ vs)
        ∙ cong env (funExt (λ { zero → refl ; (suc i) → sym (g-val i) }))
```

<!--en-->
**Lemma** (`ext-sat`{.Agda}) The coded environment `ext b`{.Agda} belongs to the satisfaction set `Tof (suc k) χ`{.Agda} exactly when `b ∷ vs`{.Agda} satisfies `χ`{.Agda}. This is `sat-at`{.Agda} applied to the graph of the environment.
<!--zh-->
**引理** (`ext-sat`{.Agda}) 编码环境 `ext b`{.Agda} 属于满足集 `Tof (suc k) χ`{.Agda}，当且仅当 `b ∷ vs`{.Agda} 满足 `χ`{.Agda}。这就是把 `sat-at`{.Agda} 用于该环境的图。
<!--ja-->
**補題** (`ext-sat`{.Agda}) 符号化された環境 `ext b`{.Agda} が充足集合 `Tof (suc k) χ`{.Agda} に属するのは、`b ∷ vs`{.Agda} が `χ`{.Agda} を充足するとき、かつそのときに限る。これは `sat-at`{.Agda} を環境のグラフに適用したものである。
<!--/-->

```agda
      ext-sat : (b : SL) → (ext b CS.∈ˢ Tof (suc k) χ) ≡ ((b ∷ vs) ⊨₀ χ)
      ext-sat b = sat-at (suc k) χ (b ∷ vs) (ext b) (envFor-graph A (b ∷ vs))
```

<!--en-->
**Construction** (`sS`{.Agda}) The key of `χ`{.Agda}, as an element of `CS.S`{.Agda}.
<!--zh-->
**构造** (`sS`{.Agda}) `χ`{.Agda} 的键，作为 `CS.S`{.Agda} 的元素。
<!--ja-->
**構成** (`sS`{.Agda}) `χ`{.Agda} の鍵。`CS.S`{.Agda} の要素として。
<!--/-->

```agda
      sS : CS.S
      sS = keyOf (suc k) χ
```

<!--en-->
**Construction** (`T`{.Agda}) The satisfaction set `Tof (suc k) χ`{.Agda} stored at that key.
<!--zh-->
**构造** (`T`{.Agda}) 存放在该键处的满足集 `Tof (suc k) χ`{.Agda}。
<!--ja-->
**構成** (`T`{.Agda}) その鍵に置かれた充足集合 `Tof (suc k) χ`{.Agda}。
<!--/-->

```agda
      T : CS.S
      T = Tof (suc k) χ
```

<!--en-->
The environment `γ₇`{.Agda} lists the seven sets: `T`{.Agda}, the extension `ext a`{.Agda} for `e'`{.Agda}, the tuple `e`{.Agda}, the key, the numeral `nn k`{.Agda} for `k`{.Agda}, the witness `aS`{.Agda}, and `Z`{.Agda}. The eight conditions follow.
<!--zh-->
环境 `γ₇`{.Agda} 列出七个集合：`T`{.Agda}，作为 `e'`{.Agda} 的扩充 `ext a`{.Agda}，组 `e`{.Agda}，键，作为 `k`{.Agda} 的数码 `nn k`{.Agda}，见证 `aS`{.Agda}，以及 `Z`{.Agda}。下面是八个条件。
<!--ja-->
環境 `γ₇`{.Agda} は七つの集合を並べる。`T`{.Agda}、`e'`{.Agda} としての拡張 `ext a`{.Agda}、組 `e`{.Agda}、鍵、`k`{.Agda} としての数項 `nn k`{.Agda}、証人 `aS`{.Agda}、そして `Z`{.Agda} である。八つの条件が続く。
<!--/-->

```agda
      γ₇ : Vec CS.S 7
      γ₇ = Env T (ext a) e sS (nn k) aS Z
```

<!--en-->
**Lemma** (`c1`{.Agda}) The number of parameters is a member of `ωʟ`{.Agda}: the numeral `# k`{.Agda} belongs to it by `#∈ω`{.Agda}.
<!--zh-->
**引理** (`c1`{.Agda}) 参数个数属于 `ωʟ`{.Agda}：数码 `# k`{.Agda} 由 `#∈ω`{.Agda} 属于它。
<!--ja-->
**補題** (`c1`{.Agda}) パラメータの個数は `ωʟ`{.Agda} の要素である。数項 `# k`{.Agda} は `#∈ω`{.Agda} によりそれに属する。
<!--/-->

```agda
      c1 : ⟨ γ₇ ⊨ (var i4 ∈̇ con ωʟ) ⟩♯
      c1 = #∈ω k
```

<!--en-->
**Lemma** (`c2`{.Agda}) The key condition holds, by `keyIn-in`{.Agda}. The key belongs to `C₀`{.Agda} because its underlying set is the pair of the numeral for `suc k`{.Agda} with the code `limitCode χ`{.Agda}, by `keyOf-fst`{.Agda}, and that pair is a free code by `freeCode-in`{.Agda}.
<!--zh-->
**引理** (`c2`{.Agda}) 键的条件由 `keyIn-in`{.Agda} 成立。由 `keyOf-fst`{.Agda}，键的底层集合是 `suc k`{.Agda} 的数码与码 `limitCode χ`{.Agda} 的有序对，而由 `freeCode-in`{.Agda}，这个有序对是一个无常元的码，所以键属于 `C₀`{.Agda}。
<!--ja-->
**補題** (`c2`{.Agda}) 鍵の条件は `keyIn-in`{.Agda} により成り立つ。`keyOf-fst`{.Agda} により鍵の基礎となる集合は `suc k`{.Agda} の数項と符号 `limitCode χ`{.Agda} の対であり、`freeCode-in`{.Agda} によりこの対は定数をもたない符号なので、鍵は `C₀`{.Agda} に属する。
<!--/-->

```agda
      c2 : ⟨ γ₇ ⊨ keyIn i3 i4 ⟩♯
      c2 = KeyIn.keyIn-in i3 i4 γ₇ k refl
        (subst (λ u → u ∈ᵗ C₀ .fst) (sym (keyOf-fst (suc k) χ)) (freeCode-in (suc k) χ))
        ((limitCode χ) .fst) (keyOf-fst (suc k) χ)
```

<!--en-->
**Lemma** (`c3`{.Agda}) The tuple condition holds. The chapter on sets of environments proves, in the form `envOver Z g`{.Agda}, that the coded tuple of `g`{.Agda} satisfies `envOverAt`{.Agda} for `Z`{.Agda}, and `envOverAt-transport`{.Agda} moves this satisfaction from the short environment `Z ∷ nn k ∷ e ∷ []`{.Agda} to the positions of `γ₇`{.Agda}.
<!--zh-->
**引理** (`c3`{.Agda}) 参数组的条件成立。讲环境集合的那一章以 `envOver Z g`{.Agda} 的形式证明，`g`{.Agda} 的编码组对 `Z`{.Agda} 满足 `envOverAt`{.Agda}，而 `envOverAt-transport`{.Agda} 把这个满足关系从短环境 `Z ∷ nn k ∷ e ∷ []`{.Agda} 移到 `γ₇`{.Agda} 的各个位置。
<!--ja-->
**補題** (`c3`{.Agda}) 組の条件が成り立つ。環境の集合の章は `envOver Z g`{.Agda} の形で、`g`{.Agda} の符号化された組が `Z`{.Agda} について `envOverAt`{.Agda} を充足することを証明しており、`envOverAt-transport`{.Agda} がこの充足を短い環境 `Z ∷ nn k ∷ e ∷ []`{.Agda} から `γ₇`{.Agda} の位置へ移す。
<!--/-->

```agda
      c3 : ⟨ γ₇ ⊨ envOverAt i2 i4 i6 ⟩♯
      c3 = envOverAt-transport (Z ∷ nn k ∷ e ∷ []) γ₇ i2 i1 i0 i2 i4 i6 refl refl refl
             (envOver Z g)
```

<!--en-->
**Lemma** (`c4`{.Agda}) The extension of the tuple is `ext a`{.Agda}, the graph of the tuple that begins with `a`{.Agda} and continues with `g′`{.Agda}. This is `ext-graph`{.Agda}.
<!--zh-->
**引理** (`c4`{.Agda}) 参数组的扩充是 `ext a`{.Agda}，即以 `a`{.Agda} 开头、接着 `g′`{.Agda} 的组的图。这就是 `ext-graph`{.Agda}。
<!--ja-->
**補題** (`c4`{.Agda}) 組の拡張は `ext a`{.Agda} であり、`a`{.Agda} で始まり `g′`{.Agda} が続く組のグラフである。これは `ext-graph`{.Agda} である。
<!--/-->

```agda
      c4 : (ext a) .fst ≡ env (cons (a .fst) g′)
      c4 = ext-graph a
```

<!--en-->
**Lemma** (`c5`{.Agda}) The pair of the key and the satisfaction set belongs to `pairs`{.Agda}, by `Tof-pair`{.Agda}.
<!--zh-->
**引理** (`c5`{.Agda}) 键与满足集的有序对属于 `pairs`{.Agda}，由 `Tof-pair`{.Agda} 得出。
<!--ja-->
**補題** (`c5`{.Agda}) 鍵と充足集合の順序対は `pairs`{.Agda} に属する。これは `Tof-pair`{.Agda} による。
<!--/-->

```agda
      c5 : pr (sS .fst) (T .fst) ∈ᵗ SM.pairs .fst
      c5 = Tof-pair (suc k) χ
```

<!--en-->
**Lemma** (`c6`{.Agda}) The extension `ext a`{.Agda} belongs to `T`{.Agda}, because `a`{.Agda} satisfies `χ`{.Agda}, which is the first component of `a-least`{.Agda}, and `ext-sat`{.Agda} translates this satisfaction into membership.
<!--zh-->
**引理** (`c6`{.Agda}) 扩充 `ext a`{.Agda} 属于 `T`{.Agda}，因为 `a`{.Agda} 满足 `χ`{.Agda}，这是 `a-least`{.Agda} 的第一个分量，而 `ext-sat`{.Agda} 把这个满足关系翻译成成员关系。
<!--ja-->
**補題** (`c6`{.Agda}) 拡張 `ext a`{.Agda} は `T`{.Agda} に属する。`a`{.Agda} が `χ`{.Agda} を充足するからであり、これは `a-least`{.Agda} の第一成分で、`ext-sat`{.Agda} がこの充足を所属に翻訳する。
<!--/-->

```agda
      c6 : (ext a) .fst ∈ᵗ T .fst
      c6 = subst ⟨_⟩♯ (sym (ext-sat a)) (a-least .fst)
```

<!--en-->
**Lemma** (`c7`{.Agda}) The witness belongs to the stage `A`{.Agda}, by its membership in `Lset lam`{.Agda}.
<!--zh-->
**引理** (`c7`{.Agda}) 见证属于[层]{.term-ref #stage} `A`{.Agda}，由它属于 `Lset lam`{.Agda} 得出。
<!--ja-->
**補題** (`c7`{.Agda}) 証人は段階 `A`{.Agda} に属する。これは `Lset lam`{.Agda} への所属による。
<!--/-->

```agda
      c7 : aS .fst ∈ᵗ A .fst
      c7 = a .snd
```

<!--en-->
**Lemma** (`c8`{.Agda}) The minimality condition `Min g′`{.Agda} holds. Let `w'`{.Agda} be in the stage, let `e''`{.Agda} be the graph of the extension of `g′`{.Agda} by `w'`{.Agda} with `e''`{.Agda} in `T`{.Agda}, and let the pair of `w'`{.Agda} and `a`{.Agda} be in `Rel`{.Agda}. The leastness of `a`{.Agda} refutes this, once `w'`{.Agda} is shown to satisfy `χ`{.Agda} and to be below `a`{.Agda}.
<!--zh-->
**引理** (`c8`{.Agda}) 最小性条件 `Min g′`{.Agda} 成立。设 `w'`{.Agda} 在[层]{.term-ref #stage}中，`e''`{.Agda} 是以 `w'`{.Agda} 扩充 `g′`{.Agda} 所得之组的图且属于 `T`{.Agda}，并设 `w'`{.Agda} 与 `a`{.Agda} 的有序对在 `Rel`{.Agda} 中。只要证明 `w'`{.Agda} 满足 `χ`{.Agda} 且低于 `a`{.Agda}，`a`{.Agda} 的最小性就反驳这一情形。
<!--ja-->
**補題** (`c8`{.Agda}) 最小性の条件 `Min g′`{.Agda} が成り立つ。`w'`{.Agda} が段階にあり、`e''`{.Agda} が `g′`{.Agda} を `w'`{.Agda} で拡張した組のグラフで `T`{.Agda} に属し、`w'`{.Agda} と `a`{.Agda} の順序対が `Rel`{.Agda} にあるとする。`w'`{.Agda} が `χ`{.Agda} を充足し `a`{.Agda} より下にあることを示せば、`a`{.Agda} の最小性がこれを反駁する。
<!--/-->

```agda
      c8 : BodyRd.Min T (ext a) e sS (nn k) aS Z g′
      c8 w' w'∈ e'' q hm hr = a-least .snd w'S sat lt'
        where
```

<!--en-->
The candidate `w'`{.Agda} is an element of `SL`{.Agda}, by its membership in the stage.
<!--zh-->
候选 `w'`{.Agda} 凭它属于[层]{.term-ref #stage}，是 `SL`{.Agda} 的元素。
<!--ja-->
候補 `w'`{.Agda} は、段階への所属により、`SL`{.Agda} の要素である。
<!--/-->

```agda
        w'S : SL
        w'S = w' .fst , w'∈
```

<!--en-->
That `w'`{.Agda} is below `a`{.Agda} in the order of `SL`{.Agda} is the pair of `Rel`{.Agda}, read by `relL-rep`{.Agda}.
<!--zh-->
`w'`{.Agda} 在 `SL`{.Agda} 的序中低于 `a`{.Agda}，是 `Rel`{.Agda} 的有序对经 `relL-rep`{.Agda} 读出的结果。
<!--ja-->
`w'`{.Agda} が `SL`{.Agda} の順序で `a`{.Agda} より下にあることは、`Rel`{.Agda} の順序対を `relL-rep`{.Agda} で読んだものである。
<!--/-->

```agda
        lt' : relOf-at w'S a
        lt' = relL-rep lam λ-isL ordλ w'S a hr
```

<!--en-->
That `w'`{.Agda} satisfies `χ`{.Agda} follows from the membership of `e''`{.Agda} in `T`{.Agda}: the set `e''`{.Agda} is the graph of the extension, which is that of `ext w'S`{.Agda}, so `ext-sat`{.Agda} translates the membership into the satisfaction.
<!--zh-->
`w'`{.Agda} 满足 `χ`{.Agda}，是由 `e''`{.Agda} 属于 `T`{.Agda} 得到的：集合 `e''`{.Agda} 是扩充之组的图，也就是 `ext w'S`{.Agda} 的图，所以 `ext-sat`{.Agda} 把成员关系翻译成满足关系。
<!--ja-->
`w'`{.Agda} が `χ`{.Agda} を充足することは、`e''`{.Agda} が `T`{.Agda} に属することから従う。集合 `e''`{.Agda} は拡張の組のグラフであり、それは `ext w'S`{.Agda} のグラフなので、`ext-sat`{.Agda} が所属を充足に翻訳する。
<!--/-->

```agda
        sat : ⟨ (w'S ∷ vs) ⊨₀ χ ⟩♯
        sat = subst ⟨_⟩♯ (ext-sat w'S)
                (subst (λ t → t ∈ᵗ T .fst) (q ∙ sym (ext-graph w'S)) hm)
```

<!--en-->
**Lemma** (`least`{.Agda}) The least witness satisfies `witFo`{.Agda} with `Z`{.Agda}. The five auxiliary sets are introduced by `witFo-in`{.Agda}, and the eight conditions are assembled by `b-fill`{.Agda}. The tuple `e`{.Agda} is the graph of `g′`{.Agda} by `refl`{.Agda}.
<!--zh-->
**引理** (`least`{.Agda}) 最小见证与 `Z`{.Agda} 满足 `witFo`{.Agda}。五个辅助集合由 `witFo-in`{.Agda} 引入，八个条件由 `b-fill`{.Agda} 装配。组 `e`{.Agda} 是 `g′`{.Agda} 的图，由 `refl`{.Agda} 得出。
<!--ja-->
**補題** (`least`{.Agda}) 最小の証人と `Z`{.Agda} は `witFo`{.Agda} を充足する。五つの補助の集合は `witFo-in`{.Agda} で導入され、八つの条件は `b-fill`{.Agda} で組み立てられる。組 `e`{.Agda} が `g′`{.Agda} のグラフであることは `refl`{.Agda} による。
<!--/-->

```agda
      least : ⟨ (aS ∷ Z ∷ []) ⊨ witFo ⟩♯
      least = witFo-in aS Z T (ext a) e sS (nn k)
        (BodyRd.b-fill T (ext a) e sS (nn k) aS Z g′ refl c1 c2 c3 c4 c5 c6 c7 c8)
```

<!--en-->
### From the formula to a least witness

Conversely, suppose that the seven sets satisfy `bodyFo`{.Agda}, with the elements of `Z`{.Agda} in the stage. We show that `w`{.Agda} is searched from `Z`{.Agda}: there are a number `n`{.Agda}, a formula `χ`{.Agda}, parameters `vs`{.Agda} drawn from `Z`{.Agda}, and a witness `w₀`{.Agda}, such that `w`{.Agda} is the least witness `search n χ vs w₀`{.Agda}. The data are all recovered from the seven sets, step by step, in the module `Out`{.Agda}. The conclusion is a sheaf existential, since the formula and the parameters are only recovered in that sense.
<!--zh-->
### 从公式到最小见证

反过来，设这七个集合满足 `bodyFo`{.Agda}，且 `Z`{.Agda} 的元素都在[层]{.term-ref #stage}中。我们证明 `w`{.Agda} 是从 `Z`{.Agda} 中搜得的：存在数 `n`{.Agda}、公式 `χ`{.Agda}、取自 `Z`{.Agda} 的参数 `vs`{.Agda} 与见证 `w₀`{.Agda}，使 `w`{.Agda} 是最小见证 `search n χ vs w₀`{.Agda}。所有这些数据都从七个集合中逐步恢复出来，由模块 `Out`{.Agda} 完成。结论是层化存在量化，因为公式与参数只在这个意义下被恢复。
<!--ja-->
### 論理式から最小の証人へ

逆に、七つの集合が `bodyFo`{.Agda} を充足し、`Z`{.Agda} の要素が段階に入っているとする。`w`{.Agda} が `Z`{.Agda} から探索されたものであることを示す。数 `n`{.Agda}、論理式 `χ`{.Agda}、`Z`{.Agda} から取られたパラメータ `vs`{.Agda}、証人 `w₀`{.Agda} が存在し、`w`{.Agda} は最小の証人 `search n χ vs w₀`{.Agda} である。データはすべて七つの集合から段階的に復元され、モジュール `Out`{.Agda} がそれを行う。結論は層化存在量化である。論理式とパラメータはその意味でしか復元されないからである。
<!--/-->

```agda
    module Out (Z : CS.S) (Z⊆ : (z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
               (w T e' e s k : CS.S) (h : ⟨ Env T e' e s k w Z ⊨ bodyFo ⟩♯) where
```

<!--en-->
The readings of `bodyFo`{.Agda} that the module needs are opened under the name `Rd`{.Agda}.
<!--zh-->
模块需要的 `bodyFo`{.Agda} 的读取以名称 `Rd`{.Agda} 打开。
<!--ja-->
モジュールが必要とする `bodyFo`{.Agda} の読み取りを、名前 `Rd`{.Agda} で開く。
<!--/-->

```agda
      module Rd = BodyRd T e' e s k w Z
        using ( b-num; b-key; b-env; b-cons; b-tab; b-mem; b-stage; b-min )
```

<!--en-->
The witness `w`{.Agda} is an element of `SL`{.Agda}, since it lies in the stage by `b-stage`{.Agda}.
<!--zh-->
见证 `w`{.Agda} 是 `SL`{.Agda} 的元素，因为由 `b-stage`{.Agda} 它在[层]{.term-ref #stage}中。
<!--ja-->
証人 `w`{.Agda} は `SL`{.Agda} の要素である。`b-stage`{.Agda} により段階に属するからである。
<!--/-->

```agda
      wS : SL
      wS = w .fst , Rd.b-stage h
```

<!--en-->
The submodule `AtNum`{.Agda} fixes the number of parameters as a natural number `n`{.Agda} with `k`{.Agda} equal to `# n`{.Agda}. The key `s`{.Agda} belongs to `C₀`{.Agda}, by `keyIn-out`{.Agda}.
<!--zh-->
子模块 `AtNum`{.Agda} 把参数个数固定为自然数 `n`{.Agda}，使 `k`{.Agda} 等于 `# n`{.Agda}。由 `keyIn-out`{.Agda}，键 `s`{.Agda} 属于 `C₀`{.Agda}。
<!--ja-->
サブモジュール `AtNum`{.Agda} は、パラメータの個数を、`k`{.Agda} が `# n`{.Agda} に等しい自然数 `n`{.Agda} として固定する。`keyIn-out`{.Agda} により、鍵 `s`{.Agda} は `C₀`{.Agda} に属する。
<!--/-->

```agda
      module AtNum (n : ℕ) (qk : k .fst ≡ # n) where
        s∈ : s .fst ∈ᵗ C₀ .fst
        s∈ = KeyIn.keyIn-out i3 i4 (Env T e' e s k w Z) n qk (Rd.b-key h) .fst
```

<!--en-->
The tuple of parameters is recovered from the tuple condition by the module `Recover`{.Agda}: it returns the indices `g`{.Agda} and the equation `recovers`{.Agda}.
<!--zh-->
参数组由模块 `Recover`{.Agda} 从参数组的条件恢复出来：它交回下标 `g`{.Agda} 与等式 `recovers`{.Agda}。
<!--ja-->
パラメータの組は、モジュール `Recover`{.Agda} によって組の条件から復元される。返すのは添字 `g`{.Agda} と等式 `recovers`{.Agda} である。
<!--/-->

```agda
        module R = Recover Z n (Env T e' e s k w Z) i2 i4 i6 qk refl (Rd.b-env h)
          using ( g; recovers )
```

<!--en-->
**Construction** (`g′`{.Agda}) The sets named by the indices form the tuple `g′`{.Agda}.
<!--zh-->
**构造** (`g′`{.Agda}) 下标所命名的集合组成组 `g′`{.Agda}。
<!--ja-->
**構成** (`g′`{.Agda}) 添字が名指す集合は組 `g′`{.Agda} をなす。
<!--/-->

```agda
        g′ : Fin n → V♯
        g′ i = ⟪ Z .fst ⟫↪ (R.g i)
```

<!--en-->
**Construction** (`vs`{.Agda}) Since the elements of `Z`{.Agda} lie in the stage by `Z⊆`{.Agda}, the tuple becomes a vector `vs`{.Agda} of elements of `SL`{.Agda}, by `vecOf`{.Agda}.
<!--zh-->
**构造** (`vs`{.Agda}) 因为由 `Z⊆`{.Agda}，`Z`{.Agda} 的元素都在[层]{.term-ref #stage}中，这个组经 `vecOf`{.Agda} 成为 `SL`{.Agda} 的元素的向量 `vs`{.Agda}。
<!--ja-->
**構成** (`vs`{.Agda}) `Z⊆`{.Agda} により `Z`{.Agda} の要素は段階に入るので、この組は `vecOf`{.Agda} によって `SL`{.Agda} の要素のベクトル `vs`{.Agda} になる。
<!--/-->

```agda
        vs : Vec SL n
        vs = vecOf (λ i → g′ i , Z⊆ (g′ i) (member (Z .fst) (R.g i)))
```

<!--en-->
**Lemma** (`vs-val`{.Agda}) The entry of `vs`{.Agda} at a position underlies the set `g′`{.Agda} names there. This is `lookup-vecOf`{.Agda}, applied to the underlying sets.
<!--zh-->
**引理** (`vs-val`{.Agda}) `vs`{.Agda} 在某个位置的分量，其底层集合就是 `g′`{.Agda} 在该位置命名的集合。这就是把 `lookup-vecOf`{.Agda} 用于底层集合。
<!--ja-->
**補題** (`vs-val`{.Agda}) `vs`{.Agda} のある位置の成分の基礎となる集合は、`g′`{.Agda} がその位置で名指す集合である。これは `lookup-vecOf`{.Agda} を基礎となる集合に適用したものである。
<!--/-->

```agda
        vs-val : (i : Fin n) → (lookup i vs) .fst ≡ g′ i
        vs-val i = cong (λ p → p .fst)
          (lookup-vecOf (λ i → g′ i , Z⊆ (g′ i) (member (Z .fst) (R.g i))) i)
```

<!--en-->
**Lemma** (`from`{.Agda}) The vector `vs`{.Agda} is drawn from `Z`{.Agda}: each entry is the set named by an index of the presentation of `Z`{.Agda}, and such a set belongs to `Z`{.Agda}.
<!--zh-->
**引理** (`from`{.Agda}) 向量 `vs`{.Agda} 取自 `Z`{.Agda}：每个分量都是 `Z`{.Agda} 的呈现的某个下标所命名的集合，而这样的集合属于 `Z`{.Agda}。
<!--ja-->
**補題** (`from`{.Agda}) ベクトル `vs`{.Agda} は `Z`{.Agda} から取られている。各成分は `Z`{.Agda} の提示の添字が名指す集合であり、そのような集合は `Z`{.Agda} に属する。
<!--/-->

```agda
        from : From Z vs
        from i = subst (λ u → u ∈ᵗ Z .fst) (sym (vs-val i)) (member (Z .fst) (R.g i))
```

<!--en-->
**Lemma** (`hE`{.Agda}) The set `e`{.Agda} is the graph of `g′`{.Agda}, which is `recovers`{.Agda}.
<!--zh-->
**引理** (`hE`{.Agda}) 集合 `e`{.Agda} 是 `g′`{.Agda} 的图，这就是 `recovers`{.Agda}。
<!--ja-->
**補題** (`hE`{.Agda}) 集合 `e`{.Agda} は `g′`{.Agda} のグラフであり、これは `recovers`{.Agda} である。
<!--/-->

```agda
        hE : e .fst ≡ env g′
        hE = R.recovers
```

<!--en-->
**Construction** (`ext`{.Agda}) For a candidate `b`{.Agda}, the coded environment `ext b`{.Agda} is the tuple `b`{.Agda} followed by `vs`{.Agda}, as in the converse direction.
<!--zh-->
**构造** (`ext`{.Agda}) 对候选 `b`{.Agda}，编码环境 `ext b`{.Agda} 是 `b`{.Agda} 接 `vs`{.Agda} 的组，与相反方向的做法相同。
<!--ja-->
**構成** (`ext`{.Agda}) 候補 `b`{.Agda} について、符号化された環境 `ext b`{.Agda} は、逆向きの場合と同様に、`b`{.Agda} に `vs`{.Agda} を続けた組である。
<!--/-->

```agda
        ext : SL → CS.S
        ext b = envFor A (b ∷ vs)
```

<!--en-->
**Lemma** (`ext-graph`{.Agda}) The set underlying `ext b`{.Agda} is the graph of `cons (b .fst) g′`{.Agda}, with `vs-val`{.Agda} at the positions of `vs`{.Agda}.
<!--zh-->
**引理** (`ext-graph`{.Agda}) `ext b`{.Agda} 的底层集合是 `cons (b .fst) g′`{.Agda} 的图，在 `vs`{.Agda} 的各位置用 `vs-val`{.Agda}。
<!--ja-->
**補題** (`ext-graph`{.Agda}) `ext b`{.Agda} の基礎となる集合は `cons (b .fst) g′`{.Agda} のグラフであり、`vs`{.Agda} の位置では `vs-val`{.Agda} を使う。
<!--/-->

```agda
        ext-graph : (b : SL) → (ext b) .fst ≡ env (cons (b .fst) g′)
        ext-graph b = envFor-graph A (b ∷ vs)
          ∙ cong env (funExt (λ { zero → refl ; (suc i) → vs-val i }))
```

<!--en-->
**Lemma** (`e'≡`{.Agda}) The set `e'`{.Agda} is the graph of the extension of `g′`{.Agda} by `w`{.Agda}, by `b-cons`{.Agda}, and hence the set underlying `ext wS`{.Agda}.
<!--zh-->
**引理** (`e'≡`{.Agda}) 由 `b-cons`{.Agda}，集合 `e'`{.Agda} 是以 `w`{.Agda} 扩充 `g′`{.Agda} 所得之组的图，因而是 `ext wS`{.Agda} 的底层集合。
<!--ja-->
**補題** (`e'≡`{.Agda}) `b-cons`{.Agda} により、集合 `e'`{.Agda} は `g′`{.Agda} を `w`{.Agda} で拡張した組のグラフであり、したがって `ext wS`{.Agda} の基礎となる集合である。
<!--/-->

```agda
        e'≡ : e' .fst ≡ (ext wS) .fst
        e'≡ = Rd.b-cons g′ hE h ∙ sym (ext-graph wS)
```

<!--en-->
The submodule `AtCode`{.Agda} decodes the key. It fixes a formula `χ`{.Agda} with `suc n`{.Agda} variables whose key is `s`{.Agda}, by the equation `qs`{.Agda}. The predicate `P`{.Agda} sends a candidate `b`{.Agda} to the truth value of `χ`{.Agda} at `b ∷ vs`{.Agda}.
<!--zh-->
子模块 `AtCode`{.Agda} 对键解码。它借等式 `qs`{.Agda} 固定一条含 `suc n`{.Agda} 个变元、键为 `s`{.Agda} 的公式 `χ`{.Agda}。谓词 `P`{.Agda} 把候选 `b`{.Agda} 送到 `χ`{.Agda} 在 `b ∷ vs`{.Agda} 处的真值。
<!--ja-->
サブモジュール `AtCode`{.Agda} は鍵を復号する。等式 `qs`{.Agda} によって、`suc n`{.Agda} 個の変数をもち鍵が `s`{.Agda} である論理式 `χ`{.Agda} を固定する。述語 `P`{.Agda} は候補 `b`{.Agda} を、`χ`{.Agda} の `b ∷ vs`{.Agda} での真理値に送る。
<!--/-->

```agda
        module AtCode (χ : Formula (⊥* {ℓ}) (suc n)) (qs : s .fst ≡ (keyOf (suc n) χ) .fst) where
          P : SL → Ω♯⁺ ℓ
          P b = (b ∷ vs) ⊨₀ χ
```

<!--en-->
**Lemma** (`ext-sat`{.Agda}) The coded environment `ext b`{.Agda} belongs to `Tof (suc n) χ`{.Agda} exactly when `P b`{.Agda} holds, by `sat-at`{.Agda}.
<!--zh-->
**引理** (`ext-sat`{.Agda}) 编码环境 `ext b`{.Agda} 属于 `Tof (suc n) χ`{.Agda}，当且仅当 `P b`{.Agda} 成立，由 `sat-at`{.Agda} 得出。
<!--ja-->
**補題** (`ext-sat`{.Agda}) 符号化された環境 `ext b`{.Agda} が `Tof (suc n) χ`{.Agda} に属するのは `P b`{.Agda} が成り立つとき、かつそのときに限る。これは `sat-at`{.Agda} による。
<!--/-->

```agda
          ext-sat : (b : SL) → (ext b CS.∈ˢ Tof (suc n) χ) ≡ P b
          ext-sat b = sat-at (suc n) χ (b ∷ vs) (ext b) (envFor-graph A (b ∷ vs))
```

<!--en-->
The submodule `AtTable`{.Agda} identifies the satisfaction set `T`{.Agda} of the data with `Tof (suc n) χ`{.Agda}, by the hypothesis `qT`{.Agda}. **Lemma** (`sat`{.Agda}) The witness `w`{.Agda} satisfies `χ`{.Agda} at the parameters `vs`{.Agda}. The set `ext wS`{.Agda} is `e'`{.Agda} by `e'≡`{.Agda}, `T`{.Agda} is `Tof (suc n) χ`{.Agda} by `qT`{.Agda}, and `e'`{.Agda} belongs to `T`{.Agda} by `b-mem`{.Agda}; `ext-sat`{.Agda} then gives the satisfaction.
<!--zh-->
子模块 `AtTable`{.Agda} 借假设 `qT`{.Agda} 把数据中的满足集 `T`{.Agda} 与 `Tof (suc n) χ`{.Agda} 等同。**引理** (`sat`{.Agda}) 见证 `w`{.Agda} 在参数 `vs`{.Agda} 处满足 `χ`{.Agda}。由 `e'≡`{.Agda}，`ext wS`{.Agda} 的底层集合是 `e'`{.Agda}；由 `qT`{.Agda}，`T`{.Agda} 是 `Tof (suc n) χ`{.Agda}；由 `b-mem`{.Agda}，`e'`{.Agda} 属于 `T`{.Agda}；于是 `ext-sat`{.Agda} 给出满足关系。
<!--ja-->
サブモジュール `AtTable`{.Agda} は、仮定 `qT`{.Agda} によって、データの充足集合 `T`{.Agda} を `Tof (suc n) χ`{.Agda} と同一視する。**補題** (`sat`{.Agda}) 証人 `w`{.Agda} はパラメータ `vs`{.Agda} で `χ`{.Agda} を充足する。`e'≡`{.Agda} により `ext wS`{.Agda} の基礎となる集合は `e'`{.Agda} であり、`qT`{.Agda} により `T`{.Agda} は `Tof (suc n) χ`{.Agda} であり、`b-mem`{.Agda} により `e'`{.Agda} は `T`{.Agda} に属する。そこで `ext-sat`{.Agda} が充足を与える。
<!--/-->

```agda
          module AtTable (qT : T .fst ≡ (Tof (suc n) χ) .fst) where
            sat : ⟨ P wS ⟩♯
            sat = subst ⟨_⟩♯ (ext-sat wS)
              (subst2 (λ u t → u ∈ᵗ t) e'≡ qT (Rd.b-mem h))
```

<!--en-->
**Lemma** (`min`{.Agda}) No candidate that satisfies `χ`{.Agda} is below `w`{.Agda}. Let `b`{.Agda} satisfy `χ`{.Agda} and be below `w`{.Agda}. Then `Rd.b-min`{.Agda} refutes it, once the data are in the right form. The pair of `b`{.Agda} and `w`{.Agda} belongs to `Rel`{.Agda}, by `relL-fill`{.Agda}.
<!--zh-->
**引理** (`min`{.Agda}) 满足 `χ`{.Agda} 的候选都不低于 `w`{.Agda}。设 `b`{.Agda} 满足 `χ`{.Agda} 且低于 `w`{.Agda}。数据化为合适的形式之后，`Rd.b-min`{.Agda} 反驳这一情形。由 `relL-fill`{.Agda}，`b`{.Agda} 与 `w`{.Agda} 的有序对属于 `Rel`{.Agda}。
<!--ja-->
**補題** (`min`{.Agda}) `χ`{.Agda} を充足する候補は、どれも `w`{.Agda} より下にない。`b`{.Agda} が `χ`{.Agda} を充足し `w`{.Agda} より下にあるとする。データが適切な形になれば、`Rd.b-min`{.Agda} がこれを反駁する。`relL-fill`{.Agda} により、`b`{.Agda} と `w`{.Agda} の順序対は `Rel`{.Agda} に属する。
<!--/-->

```agda
            min : (b : SL) → ⟨ P b ⟩♯ → relOf-at b wS → ⊥₀
            min b pb lt = Rd.b-min g′ hE h bS (b .snd) (ext b) (ext-graph b) hm
              (relL-fill lam λ-isL ordλ b wS lt)
              where
```

<!--en-->
The candidate `b`{.Agda} is an element of `CS.S`{.Agda} by its membership in the stage. The graph of its extension belongs to `T`{.Agda}: it belongs to `Tof (suc n) χ`{.Agda} by `ext-sat`{.Agda}, because `b`{.Agda} satisfies `χ`{.Agda}, and `T`{.Agda} is that set.
<!--zh-->
候选 `b`{.Agda} 凭它属于[层]{.term-ref #stage}，是 `CS.S`{.Agda} 的元素。它的扩充之组的图属于 `T`{.Agda}：因为 `b`{.Agda} 满足 `χ`{.Agda}，由 `ext-sat`{.Agda} 它属于 `Tof (suc n) χ`{.Agda}，而 `T`{.Agda} 就是这个集合。
<!--ja-->
候補 `b`{.Agda} は、段階への所属により、`CS.S`{.Agda} の要素である。その拡張の組のグラフは `T`{.Agda} に属する。`b`{.Agda} が `χ`{.Agda} を充足するので、`ext-sat`{.Agda} によりそれは `Tof (suc n) χ`{.Agda} に属し、`T`{.Agda} はその集合だからである。
<!--/-->

```agda
              bS : CS.S
              bS = b .fst , Lset→isL lam ordλ (b .fst) (b .snd)
              hm : (ext b) .fst ∈ᵗ T .fst
              hm = subst (λ t → (ext b) .fst ∈ᵗ t) (sym qT) (subst ⟨_⟩♯ (sym (ext-sat b)) pb)
```

<!--en-->
**Lemma** (`w₀`{.Agda}) The formula `χ`{.Agda} has a witness at `vs`{.Agda}: the witness is `wS`{.Agda}, with its satisfaction `sat`{.Agda}.
<!--zh-->
**引理** (`w₀`{.Agda}) 公式 `χ`{.Agda} 在 `vs`{.Agda} 处有见证：见证是 `wS`{.Agda}，满足关系为 `sat`{.Agda}。
<!--ja-->
**補題** (`w₀`{.Agda}) 論理式 `χ`{.Agda} は `vs`{.Agda} で証人をもつ。証人は `wS`{.Agda} であり、その充足は `sat`{.Agda} である。
<!--/-->

```agda
            w₀ : Sat n χ vs
            w₀ = ∣ wS , sat ∣♯
```

<!--en-->
The uniqueness of the least element of a well-order needs the carrier to be a set and a sheaf. **Lemma** (`isSetSL`{.Agda}) The type `SL`{.Agda} is a set, as a pair of a set of the hierarchy and a proposition.
<!--zh-->
良序的最小元的唯一性要求载体是集合，并且是[层]{.term-ref #sheaf}。**引理** (`isSetSL`{.Agda}) 类型 `SL`{.Agda} 是集合，因为它是层级的集合与命题的对。
<!--ja-->
整列順序の最小元の一意性には、台が集合かつ層であることが要る。**補題** (`isSetSL`{.Agda}) 型 `SL`{.Agda} は、階層の集合と命題の対なので集合である。
<!--/-->

```agda
            isSetSL : isSet SL
            isSetSL = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset lam) .fst .snd))
```

<!--en-->
**Lemma** (`sheafSL`{.Agda}) The type `SL`{.Agda} is a sheaf, as the restriction of the sheaf `V♯`{.Agda} to the elements that satisfy a null proposition, by `isSheafΣnull`{.Agda}.
<!--zh-->
**引理** (`sheafSL`{.Agda}) 类型 `SL`{.Agda} 是[层]{.term-ref #sheaf}，因为它是[层]{.term-ref #sheaf} `V♯`{.Agda} 限制到满足零化命题的元素上，由 `isSheafΣnull`{.Agda} 得出。
<!--ja-->
**補題** (`sheafSL`{.Agda}) 型 `SL`{.Agda} は、層 `V♯`{.Agda} を零化命題を満たす要素に制限したものなので、`isSheafΣnull`{.Agda} により層である。
<!--/-->

```agda
            sheafSL : isSheaf ℓ SL
            sheafSL = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset lam) .fst) (λ x → (x ∈ Lset lam) .snd)
```

<!--en-->
**Lemma** (`searched`{.Agda}) The witness `w`{.Agda} is searched from `Z`{.Agda}. The data are `n`{.Agda}, `χ`{.Agda}, `vs`{.Agda}, the proof `w₀`{.Agda}, the fact `from`{.Agda}, and the equation that `w`{.Agda} is the least witness. The equation is the uniqueness `isPropLeastOf`{.Agda} of the least element: both `search n χ vs w₀`{.Agda} and `wS`{.Agda}, which satisfies `χ`{.Agda} by `sat`{.Agda} and has nothing below it that does, by `min`{.Agda}, are least for `P`{.Agda}.
<!--zh-->
**引理** (`searched`{.Agda}) 见证 `w`{.Agda} 是从 `Z`{.Agda} 中搜得的。数据是 `n`{.Agda}、`χ`{.Agda}、`vs`{.Agda}、证明 `w₀`{.Agda}、事实 `from`{.Agda}，以及 `w`{.Agda} 是最小见证这一等式。该等式是最小元的唯一性 `isPropLeastOf`{.Agda}：`search n χ vs w₀`{.Agda} 与 `wS`{.Agda} 都对 `P`{.Agda} 是最小的，后者由 `sat`{.Agda} 满足 `χ`{.Agda}，并由 `min`{.Agda} 知其下没有满足 `χ`{.Agda} 的元素。
<!--ja-->
**補題** (`searched`{.Agda}) 証人 `w`{.Agda} は `Z`{.Agda} から探索される。データは `n`{.Agda}、`χ`{.Agda}、`vs`{.Agda}、証明 `w₀`{.Agda}、事実 `from`{.Agda}、そして `w`{.Agda} が最小の証人であるという等式である。この等式は最小元の一意性 `isPropLeastOf`{.Agda} による。`search n χ vs w₀`{.Agda} と `wS`{.Agda} はどちらも `P`{.Agda} について最小である。後者は `sat`{.Agda} により `χ`{.Agda} を充足し、`min`{.Agda} によりその下に充足するものがない。
<!--/-->

```agda
            searched : Searched Z (w .fst)
            searched = n , χ , vs , w₀ , (from , sym (cong (λ q → (q .fst) .fst)
              (isPropLeastOf wL isSetSL sheafSL P
                (search n χ vs w₀ , search-least n χ vs w₀) (wS , (sat , min)))))
```

<!--en-->
**Lemma** (`table`{.Agda}) The key is identified with the table. The pair of `s`{.Agda} and `T`{.Agda} belongs to `pairs`{.Agda} by `b-tab`{.Agda}, so by `pairs-out`{.Agda} the set `T`{.Agda} is the value of the table at `s`{.Agda}. The key `s`{.Agda} is that of `χ`{.Agda} by `qs`{.Agda}, so `valOf-same`{.Agda} identifies that value with `Tof (suc n) χ`{.Agda}, which is the hypothesis of `AtTable`{.Agda}. The conclusion is a sheaf existential, introduced by `∣_∣♯`{.Agda}.
<!--zh-->
**引理** (`table`{.Agda}) 键与表被等同起来。由 `b-tab`{.Agda}，`s`{.Agda} 与 `T`{.Agda} 的有序对属于 `pairs`{.Agda}，所以由 `pairs-out`{.Agda}，集合 `T`{.Agda} 是表在 `s`{.Agda} 处的值。由 `qs`{.Agda}，`s`{.Agda} 是 `χ`{.Agda} 的键，所以 `valOf-same`{.Agda} 把这个值与 `Tof (suc n) χ`{.Agda} 等同，这正是 `AtTable`{.Agda} 的假设。结论是层化存在量化，由 `∣_∣♯`{.Agda} 引入。
<!--ja-->
**補題** (`table`{.Agda}) 鍵と表が同一視される。`b-tab`{.Agda} により `s`{.Agda} と `T`{.Agda} の順序対は `pairs`{.Agda} に属し、`pairs-out`{.Agda} により集合 `T`{.Agda} は表の `s`{.Agda} での値である。`qs`{.Agda} により `s`{.Agda} は `χ`{.Agda} の鍵なので、`valOf-same`{.Agda} がその値を `Tof (suc n) χ`{.Agda} と同一視し、これが `AtTable`{.Agda} の仮定である。結論は層化存在量化であり、`∣_∣♯`{.Agda} で導入される。
<!--/-->

```agda
          table : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
          table = ∣ AtTable.searched
            (p .snd ∙ cong (λ p → p .fst) (valOf-same s (p .fst) (suc n) χ qs)) ∣♯
            where
```

<!--en-->
The membership `p`{.Agda} of the pair in `pairs`{.Agda} is read by `pairs-out`{.Agda}.
<!--zh-->
有序对属于 `pairs`{.Agda} 的 `p`{.Agda} 由 `pairs-out`{.Agda} 读出。
<!--ja-->
対が `pairs`{.Agda} に属すること `p`{.Agda} は、`pairs-out`{.Agda} で読まれる。
<!--/-->

```agda
            p : Σ[ m ∶ s .fst ∈ᵗ (AllCodes A) .fst ] (T .fst ≡ (SM.valOf s m) .fst)
            p = SM.pairs-out s T (Rd.b-tab h)
```

<!--en-->
**Lemma** (`code`{.Agda}) The key is decoded. By `keyIn-out`{.Agda}, the key is, in the sense of a sheaf existential, the pair of the numeral for `suc n`{.Agda} with a set `c`{.Agda}. By `freeCode-out`{.Agda}, `c`{.Agda} is, in the same sense, the code of a formula `χ`{.Agda}. The equation `qs`{.Agda} between the key and the key of `χ`{.Agda} follows, and `AtCode.table`{.Agda} concludes.
<!--zh-->
**引理** (`code`{.Agda}) 键被解码。由 `keyIn-out`{.Agda}，键在层化存在量化的意义下是 `suc n`{.Agda} 的数码与某个集合 `c`{.Agda} 的有序对。由 `freeCode-out`{.Agda}，`c`{.Agda} 在同一意义下是某条公式 `χ`{.Agda} 的码。于是得到键与 `χ`{.Agda} 的键之间的等式 `qs`{.Agda}，`AtCode.table`{.Agda} 完成论证。
<!--ja-->
**補題** (`code`{.Agda}) 鍵が復号される。`keyIn-out`{.Agda} により、鍵は、層化存在量化の意味で、`suc n`{.Agda} の数項とある集合 `c`{.Agda} の順序対である。`freeCode-out`{.Agda} により、`c`{.Agda} は同じ意味である論理式 `χ`{.Agda} の符号である。そこから鍵と `χ`{.Agda} の鍵の間の等式 `qs`{.Agda} が従い、`AtCode.table`{.Agda} が結論を与える。
<!--/-->

```agda
        code : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
        code = bind♯ (KeyIn.keyIn-out i3 i4 (Env T e' e s k w Z) n qk (Rd.b-key h) .snd)
```

<!--en-->
The two existentials are opened by `bind♯`{.Agda}, the conclusion being a sheaf existential again.
<!--zh-->
两个存在量化由 `bind♯`{.Agda} 拆开，结论仍是层化存在量化。
<!--ja-->
二つの存在量化は `bind♯`{.Agda} で開かれ、結論はやはり層化存在量化である。
<!--/-->

```agda
          (λ { (c , qc) → bind♯
            (freeCode-out (suc n) c (subst (λ u → u ∈ᵗ C₀ .fst) qc s∈))
            (λ { (χ , ec) → AtCode.table χ
                   (qc ∙ cong (pr (# (suc n))) ec ∙ sym (keyOf-fst (suc n) χ)) }) })
```

<!--en-->
**Lemma** (`searched`{.Agda}) The witness `w`{.Agda} is searched from `Z`{.Agda}. The number of parameters is a numeral, in the sense of a sheaf existential, by `ω-num`{.Agda} and `b-num`{.Agda}, and `AtNum.code`{.Agda} applies.
<!--zh-->
**引理** (`searched`{.Agda}) 见证 `w`{.Agda} 是从 `Z`{.Agda} 中搜得的。参数个数在层化存在量化的意义下是数码，由 `ω-num`{.Agda} 与 `b-num`{.Agda} 得出，随后 `AtNum.code`{.Agda} 适用。
<!--ja-->
**補題** (`searched`{.Agda}) 証人 `w`{.Agda} は `Z`{.Agda} から探索される。パラメータの個数は、層化存在量化の意味で、`ω-num`{.Agda} と `b-num`{.Agda} により数項であり、`AtNum.code`{.Agda} が適用される。
<!--/-->

```agda
      searched : ∥ Searched Z (w .fst) ∥♯[ ℓ ]
      searched = bind♯ (ω-num k (Rd.b-num h)) (λ { (n , qk) → AtNum.code n qk })
```

<!--en-->
### The step by separation

Let `Z`{.Agda} be a constructible set. The sets to be put into `Φ Z`{.Agda} are the sets `w`{.Agda} such that `w`{.Agda} belongs to `Z`{.Agda}, or `w`{.Agda} is `∅`{.Agda}, or `w`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}. Separation needs a bound that contains all of them: the union of `Z`{.Agda} and the stage `A`{.Agda}, because the least witnesses lie in the stage. **Construction** (`Bnd`{.Agda}) The bound `Bnd Z`{.Agda} is the union of `Z`{.Agda} and `A`{.Agda}, given by `cupʟ`{.Agda}.
<!--zh-->
### 经分离得到步骤

设 `Z`{.Agda} 是可构造集合。要放进 `Φ Z`{.Agda} 的集合 `w`{.Agda} 是满足下列三者之一的集合：`w`{.Agda} 属于 `Z`{.Agda}，或 `w`{.Agda} 是 `∅`{.Agda}，或 `w`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}。分离需要一个包含它们全体的界：`Z`{.Agda} 与[层]{.term-ref #stage} `A`{.Agda} 的并，因为最小见证在该[层]{.term-ref #stage}中。**构造** (`Bnd`{.Agda}) 界 `Bnd Z`{.Agda} 是 `Z`{.Agda} 与 `A`{.Agda} 的并，由 `cupʟ`{.Agda} 给出。
<!--ja-->
### 分出による操作

`Z`{.Agda} を構成可能集合とする。`Φ Z`{.Agda} に入れる集合 `w`{.Agda} は、`w`{.Agda} が `Z`{.Agda} に属するか、`w`{.Agda} が `∅`{.Agda} であるか、`w`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足するかのいずれかである。分出には、それらをすべて含む上界が要る。最小の証人は段階にあるので、`Z`{.Agda} と段階 `A`{.Agda} の和集合がそれである。**構成** (`Bnd`{.Agda}) 上界 `Bnd Z`{.Agda} は `Z`{.Agda} と `A`{.Agda} の和集合であり、`cupʟ`{.Agda} で与えられる。
<!--/-->

```agda
    Bnd : CS.S → CS.S
    Bnd Z = cupʟ Z A
```

<!--en-->
**Lemma** (`bnd-Z`{.Agda}) An element of `Z`{.Agda} belongs to `Bnd Z`{.Agda}, by `cupʟ-inl`{.Agda}.
<!--zh-->
**引理** (`bnd-Z`{.Agda}) `Z`{.Agda} 的元素属于 `Bnd Z`{.Agda}，由 `cupʟ-inl`{.Agda} 得出。
<!--ja-->
**補題** (`bnd-Z`{.Agda}) `Z`{.Agda} の要素は `Bnd Z`{.Agda} に属する。これは `cupʟ-inl`{.Agda} による。
<!--/-->

```agda
    bnd-Z : (Z z : CS.S) → z .fst ∈ᵗ Z .fst → z .fst ∈ᵗ (Bnd Z) .fst
    bnd-Z Z z = cupʟ-inl Z A (z .fst)
```

<!--en-->
**Lemma** (`bnd-L`{.Agda}) An element of the stage belongs to `Bnd Z`{.Agda}, by `cupʟ-inr`{.Agda}.
<!--zh-->
**引理** (`bnd-L`{.Agda}) [层]{.term-ref #stage}的元素属于 `Bnd Z`{.Agda}，由 `cupʟ-inr`{.Agda} 得出。
<!--ja-->
**補題** (`bnd-L`{.Agda}) 段階の要素は `Bnd Z`{.Agda} に属する。これは `cupʟ-inr`{.Agda} による。
<!--/-->

```agda
    bnd-L : (Z z : CS.S) → z .fst ∈ᵗ Lset lam → z .fst ∈ᵗ (Bnd Z) .fst
    bnd-L Z z = cupʟ-inr Z A (z .fst)
```

<!--en-->
**Definition** (`Body`{.Agda}) The three alternatives are collected into one type: `w`{.Agda} belongs to `Z`{.Agda}, or `w`{.Agda} is `∅`{.Agda}, or `w`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}.
<!--zh-->
**定义** (`Body`{.Agda}) 三种可能被收集成一个类型：`w`{.Agda} 属于 `Z`{.Agda}，或 `w`{.Agda} 是 `∅`{.Agda}，或 `w`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}。
<!--ja-->
**定義** (`Body`{.Agda}) 三つの選択肢が一つの型にまとめられる。`w`{.Agda} が `Z`{.Agda} に属するか、`w`{.Agda} が `∅`{.Agda} であるか、`w`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足するかである。
<!--/-->

```agda
    Body : CS.S → CS.S → Type (ℓ-suc ℓ)
    Body Z w = (w .fst ∈ᵗ Z .fst) ⊎ ((w .fst ≡ ∅) ⊎ ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯)
```

<!--en-->
**Lemma** (`wit-L`{.Agda}) A witness lies in the stage: if `w`{.Agda} and `Z`{.Agda} satisfy `witFo`{.Agda}, then `w`{.Agda} belongs to `Lset lam`{.Agda}. **Proof** The goal is a membership and so null. The sheaf existential of `witFo-out`{.Agda} is opened, and `b-stage`{.Agda} gives the membership.
<!--zh-->
**引理** (`wit-L`{.Agda}) 见证在[层]{.term-ref #stage}中：若 `w`{.Agda} 与 `Z`{.Agda} 满足 `witFo`{.Agda}，则 `w`{.Agda} 属于 `Lset lam`{.Agda}。**证明** 目标是成员关系，因而是零化命题。拆开 `witFo-out`{.Agda} 的层化存在量化，`b-stage`{.Agda} 给出成员关系。
<!--ja-->
**補題** (`wit-L`{.Agda}) 証人は段階にある。`w`{.Agda} と `Z`{.Agda} が `witFo`{.Agda} を充足するなら、`w`{.Agda} は `Lset lam`{.Agda} に属する。**証明** 目標は所属であり零化命題である。`witFo-out`{.Agda} の層化存在量化を開き、`b-stage`{.Agda} が所属を与える。
<!--/-->

```agda
    wit-L : (Z w : CS.S) → ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯ → w .fst ∈ᵗ Lset lam
    wit-L Z w hw = rec♯ ((w .fst ∈ Lset lam) .fst) ((w .fst ∈ Lset lam) .snd)
      (λ { (T , e' , e , s , k , h) → BodyRd.b-stage T e' e s k w Z h })
      (witFo-out w Z hw)
```

<!--en-->
**Construction** (`sepFo`{.Agda}) The separating formula has one free variable, the candidate. It says that the candidate belongs to the constant `Z`{.Agda}, or equals `∅ʟ`{.Agda}, or that there is a set `Z''`{.Agda} equal to `Z`{.Agda} such that the candidate and `Z''`{.Agda} satisfy `witFo`{.Agda}. The formula `witFo`{.Agda} has `Z`{.Agda} as a free variable, and the quantifier over a set equal to `Z`{.Agda} is how `Z`{.Agda} is fixed. The bound variable is at position zero and the candidate at position one, so `witFo`{.Agda} is renamed by `ρs`{.Agda}. The formula is `opaque`{.Agda}, together with its two readings.
<!--zh-->
**构造** (`sepFo`{.Agda}) 分离公式有一个自由变元，即候选元素。它说候选元素属于常元 `Z`{.Agda}，或等于 `∅ʟ`{.Agda}，或存在集合 `Z''`{.Agda} 等于 `Z`{.Agda}，使候选元素与 `Z''`{.Agda} 满足 `witFo`{.Agda}。公式 `witFo`{.Agda} 以 `Z`{.Agda} 为自由变元，对等于 `Z`{.Agda} 的集合量化，就是固定 `Z`{.Agda} 的办法。被约束的变元在位置零，候选元素在位置一，所以 `witFo`{.Agda} 要经 `ρs`{.Agda} 改名。这条公式及其两条读取都是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`sepFo`{.Agda}) 分出の論理式は自由変数を一つ、すなわち候補をもつ。これは、候補が定数 `Z`{.Agda} に属するか、`∅ʟ`{.Agda} に等しいか、あるいは `Z`{.Agda} に等しい集合 `Z''`{.Agda} が存在して候補と `Z''`{.Agda} が `witFo`{.Agda} を充足することを述べる。論理式 `witFo`{.Agda} は `Z`{.Agda} を自由変数としてもち、`Z`{.Agda} に等しい集合についての量化が `Z`{.Agda} を固定する方法である。束縛された変数が位置 0、候補が位置 1 にあるので、`witFo`{.Agda} は `ρs`{.Agda} で改名される。この論理式とその二つの読み取りは `opaque`{.Agda} である。
<!--/-->

```agda
    opaque
      sepFo : CS.S → Formula CS.S 1
      sepFo Z = (var i0 ∈̇ con Z)
              ∨̇ ( (var i0 ≐ con ∅ʟ)
                ∨̇ ∃̇ ( (var i0 ≐ con Z) ∧̇ renameFo ρs witFo ) )
```

<!--en-->
**Lemma** (`rs`{.Agda}) The renamed formula holds at `Z'' ∷ w ∷ []`{.Agda} exactly when `witFo`{.Agda} holds at `w ∷ Z'' ∷ []`{.Agda}, as an equation of types. This is the renaming theorem `⊨-rename`{.Agda} applied to the agreement `ags`{.Agda}.
<!--zh-->
**引理** (`rs`{.Agda}) 改名后的公式在 `Z'' ∷ w ∷ []`{.Agda} 处成立，当且仅当 `witFo`{.Agda} 在 `w ∷ Z'' ∷ []`{.Agda} 处成立，作为类型之间的等式。这就是把改名定理 `⊨-rename`{.Agda} 用于相符关系 `ags`{.Agda}。
<!--ja-->
**補題** (`rs`{.Agda}) 改名された論理式が `Z'' ∷ w ∷ []`{.Agda} で成り立つのは、`witFo`{.Agda} が `w ∷ Z'' ∷ []`{.Agda} で成り立つときであり、型の間の等式として成り立つ。これは改名定理 `⊨-rename`{.Agda} を一致 `ags`{.Agda} に適用したものである。
<!--/-->

```agda
      private
        rs : (Z'' w : CS.S)
           → ⟨ (Z'' ∷ w ∷ []) ⊨ renameFo ρs witFo ⟩♯ ≡ ⟨ (w ∷ Z'' ∷ []) ⊨ witFo ⟩♯
        rs Z'' w = cong ⟨_⟩♯ (Ren.⊨-rename ρs witFo (Z'' ∷ w ∷ []) (w ∷ Z'' ∷ []) (ags Z'' w))
```

<!--en-->
**Lemma** (`sep-out`{.Agda}) If a candidate `w`{.Agda} satisfies `sepFo Z`{.Agda}, then, in the sense of a sheaf existential, `Body Z w`{.Agda} holds. **Proof** The disjunctions are sheaf existentials, and the goal is again one, so `bind♯`{.Agda} opens them. The first disjunct gives membership in `Z`{.Agda}.
<!--zh-->
**引理** (`sep-out`{.Agda}) 若候选元素 `w`{.Agda} 满足 `sepFo Z`{.Agda}，则在层化存在量化的意义下 `Body Z w`{.Agda} 成立。**证明** 析取是层化存在量化，目标也是，所以 `bind♯`{.Agda} 把它们拆开。第一个析取支给出属于 `Z`{.Agda}。
<!--ja-->
**補題** (`sep-out`{.Agda}) 候補 `w`{.Agda} が `sepFo Z`{.Agda} を充足するなら、層化存在量化の意味で `Body Z w`{.Agda} が成り立つ。**証明** 選言は層化存在量化であり、目標もそうなので、`bind♯`{.Agda} がそれらを開く。第一の選言肢は `Z`{.Agda} への所属を与える。
<!--/-->

```agda
      sep-out : (Z w : CS.S) → ⟨ (w ∷ []) ⊨ sepFo Z ⟩♯ → ∥ Body Z w ∥♯[ ℓ ]
      sep-out Z w h = bind♯ h (λ
        { (inl hz) → ∣ inl hz ∣♯
        ; (inr h') → bind♯ h' (λ
```

<!--en-->
The second disjunct gives the equation with `∅`{.Agda}. In the third, the existential supplies a set `Z''`{.Agda} equal to `Z`{.Agda}, with the satisfaction of the renamed formula. The renaming equation `rs`{.Agda} turns it into `witFo`{.Agda} at `w ∷ Z'' ∷ []`{.Agda}, and the equality of constructible sets, from `L≡`{.Agda}, replaces `Z''`{.Agda} by `Z`{.Agda}.
<!--zh-->
第二个析取支给出与 `∅`{.Agda} 的等式。在第三个中，存在量化提供等于 `Z`{.Agda} 的集合 `Z''`{.Agda}，以及改名后公式的满足关系。改名的等式 `rs`{.Agda} 把它变成 `witFo`{.Agda} 在 `w ∷ Z'' ∷ []`{.Agda} 处的满足关系，来自 `L≡`{.Agda} 的可构造集合之间的等式再把 `Z''`{.Agda} 换成 `Z`{.Agda}。
<!--ja-->
第二の選言肢は `∅`{.Agda} との等式を与える。第三では、存在量化が `Z`{.Agda} に等しい集合 `Z''`{.Agda} と、改名された論理式の充足を与える。改名の等式 `rs`{.Agda} がそれを `w ∷ Z'' ∷ []`{.Agda} での `witFo`{.Agda} の充足に変え、`L≡`{.Agda} による構成可能集合の等式が `Z''`{.Agda} を `Z`{.Agda} に置き換える。
<!--/-->

```agda
          { (inl e) → ∣ inr (inl e) ∣♯
          ; (inr hw) → map♯ (λ { (Z'' , (eZ , hr)) → inr (inr
              (subst (λ u → ⟨ (w ∷ u ∷ []) ⊨ witFo ⟩♯) (L≡ {x = Z''} {y = Z} eZ)
                (transport (rs Z'' w) hr))) }) hw }) })
```

<!--en-->
**Lemma** (`sep-in`{.Agda}) Conversely, each alternative of `Body Z w`{.Agda} gives the satisfaction of `sepFo Z`{.Agda}: the first and the second directly, and the third with `Z''`{.Agda} equal to `Z`{.Agda} by `refl`{.Agda} and the satisfaction transported along `rs`{.Agda} in the other direction.
<!--zh-->
**引理** (`sep-in`{.Agda}) 反过来，`Body Z w`{.Agda} 的每种可能都给出 `sepFo Z`{.Agda} 的满足关系：第一、第二种直接给出，第三种取 `Z''`{.Agda} 为 `Z`{.Agda}，由 `refl`{.Agda} 得出，满足关系沿 `rs`{.Agda} 反向传输。
<!--ja-->
**補題** (`sep-in`{.Agda}) 逆に、`Body Z w`{.Agda} の各選択肢が `sepFo Z`{.Agda} の充足を与える。第一と第二は直接に、第三は `Z''`{.Agda} を `Z`{.Agda} とし (`refl`{.Agda})、充足を `rs`{.Agda} に沿って逆向きに輸送して与える。
<!--/-->

```agda
      sep-in : (Z w : CS.S) → Body Z w → ⟨ (w ∷ []) ⊨ sepFo Z ⟩♯
      sep-in Z w (inl hz) = ∣ inl hz ∣♯
      sep-in Z w (inr (inl e)) = ∣ inr ∣ inl e ∣♯ ∣♯
      sep-in Z w (inr (inr hw)) = ∣ inr ∣ inr ∣ Z , (refl , transport (sym (rs Z w)) hw) ∣♯ ∣♯ ∣♯
```

<!--en-->
**Construction** (`Φ`{.Agda}) The step is the set that separation, `hasSeparationL`{.Agda}, cuts out of the bound `Bnd Z`{.Agda} by `sepFo Z`{.Agda}. This is separation for a formula of arbitrary complexity and consumes null resizing. The definition is `opaque`{.Agda}, together with its specification.
<!--zh-->
**构造** (`Φ`{.Agda}) 步骤是分离 `hasSeparationL`{.Agda} 用 `sepFo Z`{.Agda} 从界 `Bnd Z`{.Agda} 中分离出的集合。这是对任意复杂度公式的分离，要用零化命题降级。该定义连同它的规格都是 `opaque`{.Agda} 的。
<!--ja-->
**構成** (`Φ`{.Agda}) 操作は、分出 `hasSeparationL`{.Agda} が `sepFo Z`{.Agda} によって上界 `Bnd Z`{.Agda} から切り出す集合である。これは任意の複雑さの論理式に対する分出であり、零化命題リサイズを使う。定義はその仕様とともに `opaque`{.Agda} である。
<!--/-->

```agda
    opaque
      Φ : CS.S → CS.S
      Φ Z = hasSeparationL (Bnd Z) (sepFo Z) .fst .fst
```

<!--en-->
**Lemma** (`Φ-mem`{.Agda}) An element `w`{.Agda} belongs to `Φ Z`{.Agda} exactly when it belongs to the bound and satisfies the separating formula. This is the membership specification returned by separation.
<!--zh-->
**引理** (`Φ-mem`{.Agda}) 元素 `w`{.Agda} 属于 `Φ Z`{.Agda}，当且仅当它属于界并且满足分离公式。这是分离返回的成员关系规格。
<!--ja-->
**補題** (`Φ-mem`{.Agda}) 要素 `w`{.Agda} が `Φ Z`{.Agda} に属するのは、上界に属し、分出の論理式を充足するとき、かつそのときに限る。これは分出が返す所属の仕様である。
<!--/-->

```agda
      Φ-mem : (Z w : CS.S) → (w CS.∈ˢ Φ Z) ≡ ((w CS.∈ˢ Bnd Z) ∧̃ ((w ∷ []) ⊨ sepFo Z))
      Φ-mem Z = hasSeparationL (Bnd Z) (sepFo Z) .fst .snd
```

<!--en-->
**Lemma** (`Φ-in`{.Agda}) Each alternative of `Body Z w`{.Agda} puts `w`{.Agda} in `Φ Z`{.Agda}. By `Φ-mem`{.Agda}, it is enough to show that `w`{.Agda} belongs to the bound and satisfies `sepFo Z`{.Agda}; the second is `sep-in`{.Agda}.
<!--zh-->
**引理** (`Φ-in`{.Agda}) `Body Z w`{.Agda} 的每种可能都把 `w`{.Agda} 放进 `Φ Z`{.Agda}。由 `Φ-mem`{.Agda}，只需证明 `w`{.Agda} 属于界并且满足 `sepFo Z`{.Agda}；后者是 `sep-in`{.Agda}。
<!--ja-->
**補題** (`Φ-in`{.Agda}) `Body Z w`{.Agda} の各選択肢が `w`{.Agda} を `Φ Z`{.Agda} に入れる。`Φ-mem`{.Agda} により、`w`{.Agda} が上界に属し `sepFo Z`{.Agda} を充足することを示せば十分で、後者は `sep-in`{.Agda} である。
<!--/-->

```agda
    Φ-in : (Z w : CS.S) → Body Z w → w .fst ∈ᵗ (Φ Z) .fst
    Φ-in Z w b = subst ⟨_⟩♯ (sym (Φ-mem Z w)) (bnd b , sep-in Z w b)
```

<!--en-->
The membership in the bound is checked case by case. An element of `Z`{.Agda} lies in `Bnd Z`{.Agda} by `bnd-Z`{.Agda}. The set `∅`{.Agda} lies in the stage, by `∅∈Lsetα`{.Agda}, and so in `Bnd Z`{.Agda} by `bnd-L`{.Agda}. A witness lies in the stage by `wit-L`{.Agda}, and so in the bound.
<!--zh-->
属于界逐种情形检验。`Z`{.Agda} 的元素由 `bnd-Z`{.Agda} 属于 `Bnd Z`{.Agda}。由 `∅∈Lsetα`{.Agda}，`∅`{.Agda} 在[层]{.term-ref #stage}中，于是由 `bnd-L`{.Agda} 属于 `Bnd Z`{.Agda}。由 `wit-L`{.Agda}，见证在[层]{.term-ref #stage}中，因而在界中。
<!--ja-->
上界への所属は場合ごとに確かめられる。`Z`{.Agda} の要素は `bnd-Z`{.Agda} により `Bnd Z`{.Agda} に属する。`∅`{.Agda} は `∅∈Lsetα`{.Agda} により段階にあり、したがって `bnd-L`{.Agda} により `Bnd Z`{.Agda} に属する。証人は `wit-L`{.Agda} により段階にあり、したがって上界に属する。
<!--/-->

```agda
      where
      bnd : Body Z w → w .fst ∈ᵗ (Bnd Z) .fst
      bnd (inl hz) = bnd-Z Z w hz
      bnd (inr (inl e)) = bnd-L Z w (subst (λ u → u ∈ᵗ Lset lam) (sym e) HSH.∅∈Lsetα)
      bnd (inr (inr hw)) = bnd-L Z w (wit-L Z w hw)
```

<!--en-->
**Lemma** (`Φ-out`{.Agda}) Conversely, every element of `Φ Z`{.Agda} satisfies `Body Z w`{.Agda}, in the sense of a sheaf existential. By `Φ-mem`{.Agda}, the element satisfies the separating formula, and `sep-out`{.Agda} gives the conclusion.
<!--zh-->
**引理** (`Φ-out`{.Agda}) 反过来，`Φ Z`{.Agda} 的每个元素在层化存在量化的意义下都满足 `Body Z w`{.Agda}。由 `Φ-mem`{.Agda}，该元素满足分离公式，`sep-out`{.Agda} 给出结论。
<!--ja-->
**補題** (`Φ-out`{.Agda}) 逆に、`Φ Z`{.Agda} の各要素は、層化存在量化の意味で `Body Z w`{.Agda} を充足する。`Φ-mem`{.Agda} により要素は分出の論理式を充足し、`sep-out`{.Agda} が結論を与える。
<!--/-->

```agda
    Φ-out : (Z w : CS.S) → w .fst ∈ᵗ (Φ Z) .fst → ∥ Body Z w ∥♯[ ℓ ]
    Φ-out Z w h = sep-out Z w (subst ⟨_⟩♯ (Φ-mem Z w) h .snd)
```

<!--en-->
### The formula that defines the step

The record `StepPack`{.Agda} asks for a formula `ΦFo`{.Agda} that defines `Φ`{.Agda} inside `L`. It says that the second variable is exactly the set of the `w`{.Agda} that satisfy `bodyF`{.Agda}. **Construction** (`bodyF`{.Agda}) The formula `bodyF`{.Agda} has three variables, the candidate, the new set and `Z`{.Agda}. It says that the candidate belongs to `Z`{.Agda}, or equals `∅ʟ`{.Agda}, or satisfies `witFo`{.Agda} with `Z`{.Agda}. The renaming `ρf`{.Agda} moves `witFo`{.Agda} to this environment.
<!--zh-->
### 定义步骤的公式

记录 `StepPack`{.Agda} 要求一条在 `L` 内部定义 `Φ`{.Agda} 的公式 `ΦFo`{.Agda}。它说第二个变元恰是满足 `bodyF`{.Agda} 的 `w`{.Agda} 所成的集合。**构造** (`bodyF`{.Agda}) 公式 `bodyF`{.Agda} 有三个变元：候选元素、新集合与 `Z`{.Agda}。它说候选元素属于 `Z`{.Agda}，或等于 `∅ʟ`{.Agda}，或与 `Z`{.Agda} 满足 `witFo`{.Agda}。改名 `ρf`{.Agda} 把 `witFo`{.Agda} 移到这个环境。
<!--ja-->
### 操作を定義する論理式

レコード `StepPack`{.Agda} は、`L` の内部で `Φ`{.Agda} を定義する論理式 `ΦFo`{.Agda} を求める。これは、第二の変数がちょうど `bodyF`{.Agda} を充足する `w`{.Agda} の集合であることを述べる。**構成** (`bodyF`{.Agda}) 論理式 `bodyF`{.Agda} は三つの変数、すなわち候補、新しい集合、`Z`{.Agda} をもつ。これは、候補が `Z`{.Agda} に属するか、`∅ʟ`{.Agda} に等しいか、`Z`{.Agda} とともに `witFo`{.Agda} を充足することを述べる。改名 `ρf`{.Agda} が `witFo`{.Agda} をこの環境へ移す。
<!--/-->

```agda
    opaque
      bodyF : Formula CS.S 3
      bodyF = (var i0 ∈̇ var i2) ∨̇ ((var i0 ≐ con ∅ʟ) ∨̇ renameFo ρf witFo)
```

<!--en-->
**Construction** (`ΦFo`{.Agda}) The formula `ΦFo`{.Agda} has two variables, a set `Z'`{.Agda} and `Z`{.Agda}. Under a universal quantifier over `w`{.Agda}, it says that `w`{.Agda} belongs to `Z'`{.Agda} exactly when `bodyF`{.Agda} holds of `w`{.Agda}, `Z'`{.Agda} and `Z`{.Agda}.
<!--zh-->
**构造** (`ΦFo`{.Agda}) 公式 `ΦFo`{.Agda} 有两个变元：集合 `Z'`{.Agda} 与 `Z`{.Agda}。在对 `w`{.Agda} 的全称量词之下，它说 `w`{.Agda} 属于 `Z'`{.Agda}，当且仅当 `bodyF`{.Agda} 对 `w`{.Agda}、`Z'`{.Agda} 与 `Z`{.Agda} 成立。
<!--ja-->
**構成** (`ΦFo`{.Agda}) 論理式 `ΦFo`{.Agda} は二つの変数、集合 `Z'`{.Agda} と `Z`{.Agda} をもつ。`w`{.Agda} についての全称量化子の下で、これは、`w`{.Agda} が `Z'`{.Agda} に属するのは `bodyF`{.Agda} が `w`{.Agda}、`Z'`{.Agda}、`Z`{.Agda} について成り立つとき、かつそのときに限ることを述べる。
<!--/-->

```agda
      ΦFo : Formula CS.S 2
      ΦFo = ∀̇ ( ((var i0 ∈̇ var i1) ⇒̇ bodyF) ∧̇ (bodyF ⇒̇ (var i0 ∈̇ var i1)) )
```

<!--en-->
**Lemma** (`rf`{.Agda}) The renamed `witFo`{.Agda} holds at `w ∷ Z' ∷ Z ∷ []`{.Agda} exactly when `witFo`{.Agda} holds at `w ∷ Z ∷ []`{.Agda}. This is `⊨-rename`{.Agda} with the agreement `agf`{.Agda}.
<!--zh-->
**引理** (`rf`{.Agda}) 改名后的 `witFo`{.Agda} 在 `w ∷ Z' ∷ Z ∷ []`{.Agda} 处成立，当且仅当 `witFo`{.Agda} 在 `w ∷ Z ∷ []`{.Agda} 处成立。这就是带相符关系 `agf`{.Agda} 的 `⊨-rename`{.Agda}。
<!--ja-->
**補題** (`rf`{.Agda}) 改名された `witFo`{.Agda} が `w ∷ Z' ∷ Z ∷ []`{.Agda} で成り立つのは、`witFo`{.Agda} が `w ∷ Z ∷ []`{.Agda} で成り立つときである。これは一致 `agf`{.Agda} を伴う `⊨-rename`{.Agda} である。
<!--/-->

```agda
      private
        rf : (w Z' Z : CS.S)
           → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ renameFo ρf witFo ⟩♯ ≡ ⟨ (w ∷ Z ∷ []) ⊨ witFo ⟩♯
        rf w Z' Z = cong ⟨_⟩♯ (Ren.⊨-rename ρf witFo (w ∷ Z' ∷ Z ∷ []) (w ∷ Z ∷ []) (agf w Z' Z))
```

<!--en-->
**Lemma** (`bodyF-out`{.Agda}) If `bodyF`{.Agda} holds at `w ∷ Z' ∷ Z ∷ []`{.Agda}, then `Body Z w`{.Agda} holds, in the sense of a sheaf existential. **Proof** The disjunctions are opened by `bind♯`{.Agda} and `map♯`{.Agda}. The first alternative gives membership in `Z`{.Agda}.
<!--zh-->
**引理** (`bodyF-out`{.Agda}) 若 `bodyF`{.Agda} 在 `w ∷ Z' ∷ Z ∷ []`{.Agda} 处成立，则在层化存在量化的意义下 `Body Z w`{.Agda} 成立。**证明** 析取由 `bind♯`{.Agda} 与 `map♯`{.Agda} 拆开。第一种可能给出属于 `Z`{.Agda}。
<!--ja-->
**補題** (`bodyF-out`{.Agda}) `bodyF`{.Agda} が `w ∷ Z' ∷ Z ∷ []`{.Agda} で成り立つなら、層化存在量化の意味で `Body Z w`{.Agda} が成り立つ。**証明** 選言は `bind♯`{.Agda} と `map♯`{.Agda} で開かれる。第一の選択肢は `Z`{.Agda} への所属を与える。
<!--/-->

```agda
      bodyF-out : (w Z' Z : CS.S) → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ bodyF ⟩♯ → ∥ Body Z w ∥♯[ ℓ ]
      bodyF-out w Z' Z h = bind♯ h (λ
        { (inl hz) → ∣ inl hz ∣♯
```

<!--en-->
The second alternative gives the equation with `∅`{.Agda}, and in the third the satisfaction of the renamed formula is transported along `rf`{.Agda}.
<!--zh-->
第二种可能给出与 `∅`{.Agda} 的等式，在第三种中，改名后公式的满足关系沿 `rf`{.Agda} 传输。
<!--ja-->
第二の選択肢は `∅`{.Agda} との等式を与え、第三では改名された論理式の充足を `rf`{.Agda} に沿って輸送する。
<!--/-->

```agda
        ; (inr h') → map♯ (λ
          { (inl e) → inr (inl e)
          ; (inr hw) → inr (inr (transport (rf w Z' Z) hw)) }) h' })
```

<!--en-->
**Lemma** (`bodyF-in`{.Agda}) Conversely, each alternative of `Body Z w`{.Agda} gives the satisfaction of `bodyF`{.Agda}, the third by transport along `rf`{.Agda} in the other direction.
<!--zh-->
**引理** (`bodyF-in`{.Agda}) 反过来，`Body Z w`{.Agda} 的每种可能都给出 `bodyF`{.Agda} 的满足关系，第三种沿 `rf`{.Agda} 反向传输。
<!--ja-->
**補題** (`bodyF-in`{.Agda}) 逆に、`Body Z w`{.Agda} の各選択肢が `bodyF`{.Agda} の充足を与える。第三のものは `rf`{.Agda} に沿って逆向きに輸送する。
<!--/-->

```agda
      bodyF-in : (w Z' Z : CS.S) → Body Z w → ⟨ (w ∷ Z' ∷ Z ∷ []) ⊨ bodyF ⟩♯
      bodyF-in w Z' Z (inl hz) = ∣ inl hz ∣♯
      bodyF-in w Z' Z (inr (inl e)) = ∣ inr ∣ inl e ∣♯ ∣♯
      bodyF-in w Z' Z (inr (inr hw)) = ∣ inr ∣ inr (transport (sym (rf w Z' Z)) hw) ∣♯ ∣♯
```

<!--en-->
**Lemma** (`Φ-defines`{.Agda}) The set `Φ Z`{.Agda} satisfies `ΦFo`{.Agda} at `Z`{.Agda}. **Proof** For each `w`{.Agda}, two implications have to be shown. If `w`{.Agda} belongs to `Φ Z`{.Agda}, then `Φ-out`{.Agda} gives `Body Z w`{.Agda}, in the sense of a sheaf existential, and `bodyF-in`{.Agda} gives `bodyF`{.Agda}; the goal is null, so `rec♯`{.Agda} opens the existential.
<!--zh-->
**引理** (`Φ-defines`{.Agda}) 集合 `Φ Z`{.Agda} 在 `Z`{.Agda} 处满足 `ΦFo`{.Agda}。**证明** 对每个 `w`{.Agda}，要证明两个蕴涵。若 `w`{.Agda} 属于 `Φ Z`{.Agda}，则 `Φ-out`{.Agda} 在层化存在量化的意义下给出 `Body Z w`{.Agda}，`bodyF-in`{.Agda} 再给出 `bodyF`{.Agda}；目标是零化命题，所以 `rec♯`{.Agda} 拆开这个存在量化。
<!--ja-->
**補題** (`Φ-defines`{.Agda}) 集合 `Φ Z`{.Agda} は `Z`{.Agda} で `ΦFo`{.Agda} を充足する。**証明** 各 `w`{.Agda} について二つの含意を示す。`w`{.Agda} が `Φ Z`{.Agda} に属するなら、`Φ-out`{.Agda} が層化存在量化の意味で `Body Z w`{.Agda} を与え、`bodyF-in`{.Agda} が `bodyF`{.Agda} を与える。目標は零化命題なので、`rec♯`{.Agda} がこの存在量化を開く。
<!--/-->

```agda
      Φ-defines : (Z : CS.S) → ⟨ (Φ Z ∷ Z ∷ []) ⊨ ΦFo ⟩♯
      Φ-defines Z w =
          (λ h → rec♯ (((w ∷ Φ Z ∷ Z ∷ []) ⊨ bodyF) .fst) (((w ∷ Φ Z ∷ Z ∷ []) ⊨ bodyF) .snd)
                   (bodyF-in w (Φ Z) Z) (Φ-out Z w h))
```

<!--en-->
Conversely, if `bodyF`{.Agda} holds, then `bodyF-out`{.Agda} gives `Body Z w`{.Agda} and `Φ-in`{.Agda} puts `w`{.Agda} in `Φ Z`{.Agda}.
<!--zh-->
反过来，若 `bodyF`{.Agda} 成立，则 `bodyF-out`{.Agda} 给出 `Body Z w`{.Agda}，`Φ-in`{.Agda} 再把 `w`{.Agda} 放进 `Φ Z`{.Agda}。
<!--ja-->
逆に、`bodyF`{.Agda} が成り立つなら、`bodyF-out`{.Agda} が `Body Z w`{.Agda} を与え、`Φ-in`{.Agda} が `w`{.Agda} を `Φ Z`{.Agda} に入れる。
<!--/-->

```agda
        , (λ h → rec♯ ((w .fst ∈ (Φ Z) .fst) .fst) ((w .fst ∈ (Φ Z) .fst) .snd)
                   (Φ-in Z w) (bodyF-out w (Φ Z) Z h))
```

<!--en-->
**Lemma** (`Φ-only`{.Agda}) Any set `Z'`{.Agda} that satisfies `ΦFo`{.Agda} at `Z`{.Agda} equals `Φ Z`{.Agda}. **Proof** Two constructible sets with the same members are equal, by `extensionalL`{.Agda}, and the equation of truth values is proved from two implications.
<!--zh-->
**引理** (`Φ-only`{.Agda}) 在 `Z`{.Agda} 处满足 `ΦFo`{.Agda} 的任何集合 `Z'`{.Agda} 都等于 `Φ Z`{.Agda}。**证明** 成员相同的两个可构造集合相等，由 `extensionalL`{.Agda}；真值的等式由两个蕴涵证明。
<!--ja-->
**補題** (`Φ-only`{.Agda}) `Z`{.Agda} で `ΦFo`{.Agda} を充足する集合 `Z'`{.Agda} は、すべて `Φ Z`{.Agda} に等しい。**証明** 同じ要素をもつ二つの構成可能集合は `extensionalL`{.Agda} により等しく、真理値の等式は二つの含意から示される。
<!--/-->

```agda
      Φ-only : (Z Z' : CS.S) → ⟨ (Z' ∷ Z ∷ []) ⊨ ΦFo ⟩♯ → Z' ≡ Φ Z
      Φ-only Z Z' h = extensionalL (λ v → Ω♯⁺≡ (fwd v) (bwd v))
        where
```

<!--en-->
Forward, a member `v`{.Agda} of `Z'`{.Agda} satisfies `bodyF`{.Agda} by the first half of the hypothesis, so `bodyF-out`{.Agda} gives `Body Z v`{.Agda} and `Φ-in`{.Agda} puts `v`{.Agda} in `Φ Z`{.Agda}.
<!--zh-->
先看正向。`Z'`{.Agda} 的成员 `v`{.Agda} 由假设的前半满足 `bodyF`{.Agda}，所以 `bodyF-out`{.Agda} 给出 `Body Z v`{.Agda}，`Φ-in`{.Agda} 再把 `v`{.Agda} 放进 `Φ Z`{.Agda}。
<!--ja-->
順方向では、`Z'`{.Agda} の要素 `v`{.Agda} は仮定の前半により `bodyF`{.Agda} を充足するので、`bodyF-out`{.Agda} が `Body Z v`{.Agda} を与え、`Φ-in`{.Agda} が `v`{.Agda} を `Φ Z`{.Agda} に入れる。
<!--/-->

```agda
        fwd : (v : CS.S) → v .fst ∈ᵗ Z' .fst → v .fst ∈ᵗ (Φ Z) .fst
        fwd v hv = rec♯ ((v .fst ∈ (Φ Z) .fst) .fst) ((v .fst ∈ (Φ Z) .fst) .snd)
          (Φ-in Z v) (bodyF-out v Z' Z (h v .fst hv))
```

<!--en-->
Backward, a member `v`{.Agda} of `Φ Z`{.Agda} gives `Body Z v`{.Agda} by `Φ-out`{.Agda} and then `bodyF`{.Agda} by `bodyF-in`{.Agda}, and the second half of the hypothesis puts `v`{.Agda} in `Z'`{.Agda}.
<!--zh-->
再看反向。`Φ Z`{.Agda} 的成员 `v`{.Agda} 由 `Φ-out`{.Agda} 给出 `Body Z v`{.Agda}，再由 `bodyF-in`{.Agda} 给出 `bodyF`{.Agda}，假设的后半把 `v`{.Agda} 放进 `Z'`{.Agda}。
<!--ja-->
逆方向では、`Φ Z`{.Agda} の要素 `v`{.Agda} から `Φ-out`{.Agda} により `Body Z v`{.Agda} が、さらに `bodyF-in`{.Agda} により `bodyF`{.Agda} が得られ、仮定の後半が `v`{.Agda} を `Z'`{.Agda} に入れる。
<!--/-->

```agda
        bwd : (v : CS.S) → v .fst ∈ᵗ (Φ Z) .fst → v .fst ∈ᵗ Z' .fst
        bwd v hv = h v .snd
          (rec♯ (((v ∷ Z' ∷ Z ∷ []) ⊨ bodyF) .fst) (((v ∷ Z' ∷ Z ∷ []) ⊨ bodyF) .snd)
            (bodyF-in v Z' Z) (Φ-out Z v hv))
```

<!--en-->
### The record

The field `out`{.Agda} of the record asks, for an element of `Φ Z`{.Agda}, for a reading from `Z`{.Agda}. **Lemma** (`out-at`{.Agda}) If the elements of `Z`{.Agda} lie in the stage, every element `z`{.Agda} of `Φ Z`{.Agda} reads from `Z`{.Agda}, in the sense of a sheaf existential. **Proof** By `Φ-out`{.Agda}, `Body Z z`{.Agda} holds in the sense of a sheaf existential, and `bind♯`{.Agda} opens it into the function `cases`{.Agda}.
<!--zh-->
### 记录

记录的字段 `out`{.Agda} 要求，对 `Φ Z`{.Agda} 的元素给出从 `Z`{.Agda} 的读取。**引理** (`out-at`{.Agda}) 若 `Z`{.Agda} 的元素都在[层]{.term-ref #stage}中，则 `Φ Z`{.Agda} 的每个元素 `z`{.Agda} 在层化存在量化的意义下都可从 `Z`{.Agda} 读出。**证明** 由 `Φ-out`{.Agda}，`Body Z z`{.Agda} 在层化存在量化的意义下成立，`bind♯`{.Agda} 把它拆开，交给函数 `cases`{.Agda}。
<!--ja-->
### レコード

レコードのフィールド `out`{.Agda} は、`Φ Z`{.Agda} の各要素について、`Z`{.Agda} からの読み取りを求める。**補題** (`out-at`{.Agda}) `Z`{.Agda} の要素が段階に入っているなら、`Φ Z`{.Agda} の各要素 `z`{.Agda} は、層化存在量化の意味で、`Z`{.Agda} から読み取れる。**証明** `Φ-out`{.Agda} により、`Body Z z`{.Agda} は層化存在量化の意味で成り立ち、`bind♯`{.Agda} がそれを開いて関数 `cases`{.Agda} に渡す。
<!--/-->

```agda
    out-at : (Z : CS.S) → ((z : S) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
           → (z : S) (hz : z ∈ᵗ (Φ Z) .fst) → ∥ Reads Z z ∥♯[ ℓ ]
    out-at Z Z⊆ z hz = bind♯ (Φ-out Z zS hz) cases
      where
```

<!--en-->
The element `zS`{.Agda} is `z`{.Agda} as an element of `CS.S`{.Agda}, constructible as a member of the constructible set `Φ Z`{.Agda}.
<!--zh-->
元素 `zS`{.Agda} 是作为 `CS.S`{.Agda} 的元素的 `z`{.Agda}，它作为可构造集合 `Φ Z`{.Agda} 的成员是可构造的。
<!--ja-->
要素 `zS`{.Agda} は `CS.S`{.Agda} の要素としての `z`{.Agda} であり、構成可能集合 `Φ Z`{.Agda} の要素として構成可能である。
<!--/-->

```agda
      zS : CS.S
      zS = z , isL-trans {x = (Φ Z) .fst} {y = z} hz ((Φ Z) .snd)
```

<!--en-->
The function `viaWit`{.Agda} treats the case in which `zS`{.Agda} satisfies `witFo`{.Agda}, with the five auxiliary sets given. The module `Out`{.Agda} shows that `z`{.Agda} is searched from `Z`{.Agda}, and the third alternative of `Reads`{.Agda} is its injection.
<!--zh-->
函数 `viaWit`{.Agda} 处理 `zS`{.Agda} 满足 `witFo`{.Agda}，且五个辅助集合已给定的情形。模块 `Out`{.Agda} 证明 `z`{.Agda} 是从 `Z`{.Agda} 中搜得的，`Reads`{.Agda} 的第三种可能就是它的注入。
<!--ja-->
関数 `viaWit`{.Agda} は、`zS`{.Agda} が `witFo`{.Agda} を充足し、五つの補助の集合が与えられた場合を扱う。モジュール `Out`{.Agda} が `z`{.Agda} が `Z`{.Agda} から探索されることを示し、`Reads`{.Agda} の第三の選択肢がその入射である。
<!--/-->

```agda
      viaWit : Σ[ T ∶ CS.S ] Σ[ e' ∶ CS.S ] Σ[ e ∶ CS.S ] Σ[ s ∶ CS.S ] Σ[ k ∶ CS.S ]
                 ⟨ Env T e' e s k zS Z ⊨ bodyFo ⟩♯
             → ∥ Reads Z z ∥♯[ ℓ ]
```

<!--en-->
Its definition applies `Out.searched`{.Agda} to the five auxiliary sets, and `map♯`{.Agda} injects the result into the third alternative of `Reads`{.Agda}.
<!--zh-->
它的定义把 `Out.searched`{.Agda} 用于五个辅助集合，`map♯`{.Agda} 再把结果注入 `Reads`{.Agda} 的第三种可能。
<!--ja-->
その定義は `Out.searched`{.Agda} を五つの補助の集合に適用し、`map♯`{.Agda} が結果を `Reads`{.Agda} の第三の選択肢へ入射する。
<!--/-->

```agda
      viaWit (T , e' , e , s , k , hb) =
        map♯ (λ sr → inr (inr sr)) (Out.searched Z Z⊆ zS T e' e s k hb)
```

<!--en-->
The function `cases`{.Agda} translates the three alternatives of `Body Z zS`{.Agda} into the three alternatives of `Reads`{.Agda}.
<!--zh-->
函数 `cases`{.Agda} 把 `Body Z zS`{.Agda} 的三种可能翻译成 `Reads`{.Agda} 的三种可能。
<!--ja-->
関数 `cases`{.Agda} は、`Body Z zS`{.Agda} の三つの選択肢を `Reads`{.Agda} の三つの選択肢に翻訳する。
<!--/-->

```agda
      cases : Body Z zS → ∥ Reads Z z ∥♯[ ℓ ]
```

<!--en-->
The first two alternatives are injected directly, and the third is handled by `viaWit`{.Agda} after `witFo-out`{.Agda} supplies the auxiliary sets.
<!--zh-->
前两种可能直接注入，第三种在 `witFo-out`{.Agda} 提供辅助集合之后由 `viaWit`{.Agda} 处理。
<!--ja-->
最初の二つの選択肢はそのまま入射され、第三のものは `witFo-out`{.Agda} が補助の集合を与えた後に `viaWit`{.Agda} が扱う。
<!--/-->

```agda
      cases (inl h') = ∣ inl h' ∣♯
      cases (inr (inl e)) = ∣ inr (inl e) ∣♯
      cases (inr (inr hw)) = bind♯ (witFo-out zS Z hw) viaWit
```

<!--en-->
**Construction** (`pack`{.Agda}) The step is assembled as a record of type `StepPack`{.Agda}, field by field.
<!--zh-->
**构造** (`pack`{.Agda}) 步骤在此装配成类型为 `StepPack`{.Agda} 的记录，逐字段进行。
<!--ja-->
**構成** (`pack`{.Agda}) 操作は、型 `StepPack`{.Agda} のレコードとして、フィールドごとに組み立てられる。
<!--/-->

```agda
    pack : StepPack
    pack = record
```

<!--en-->
The fields `Φ`{.Agda} and `ΦFo`{.Agda} are the operation and its formula, and `defines`{.Agda} and `only`{.Agda} are `Φ-defines`{.Agda} and `Φ-only`{.Agda}.
<!--zh-->
字段 `Φ`{.Agda} 与 `ΦFo`{.Agda} 是运算及其公式，`defines`{.Agda} 与 `only`{.Agda} 是 `Φ-defines`{.Agda} 与 `Φ-only`{.Agda}。
<!--ja-->
フィールド `Φ`{.Agda} と `ΦFo`{.Agda} は演算とその論理式であり、`defines`{.Agda} と `only`{.Agda} は `Φ-defines`{.Agda} と `Φ-only`{.Agda} である。
<!--/-->

```agda
      { Φ       = Φ
      ; ΦFo     = ΦFo
      ; defines = Φ-defines
      ; only    = Φ-only
```

<!--en-->
An element of `Z`{.Agda} is in `Φ Z`{.Agda} by the first alternative of `Body`{.Agda}, and `∅`{.Agda} is in `Φ Z`{.Agda} by the second.
<!--zh-->
`Z`{.Agda} 的元素由 `Body`{.Agda} 的第一种可能属于 `Φ Z`{.Agda}，`∅`{.Agda} 由第二种可能属于 `Φ Z`{.Agda}。
<!--ja-->
`Z`{.Agda} の要素は `Body`{.Agda} の第一の選択肢により `Φ Z`{.Agda} に属し、`∅`{.Agda} は第二の選択肢により `Φ Z`{.Agda} に属する。
<!--/-->

```agda
      ; grows   = λ Z z hz → Φ-in Z (z , isL-trans {x = Z .fst} {y = z} hz (Z .snd)) (inl hz)
      ; junk    = λ Z → Φ-in Z ∅ʟ (inr (inl refl))
```

<!--en-->
The least witness is in `Φ Z`{.Agda} by the third alternative, whose witness is `Least.least`{.Agda}: the least witness satisfies `witFo`{.Agda} with `Z`{.Agda}.
<!--zh-->
最小见证由第三种可能属于 `Φ Z`{.Agda}，其见证是 `Least.least`{.Agda}：最小见证与 `Z`{.Agda} 满足 `witFo`{.Agda}。
<!--ja-->
最小の証人は第三の選択肢により `Φ Z`{.Agda} に属し、その証拠は `Least.least`{.Agda}、すなわち最小の証人と `Z`{.Agda} が `witFo`{.Agda} を充足することである。
<!--/-->

```agda
      ; least   = λ Z k χ vs from w₀ →
                    Φ-in Z (Least.aS Z k χ vs from w₀) (inr (inr (Least.least Z k χ vs from w₀)))
```

<!--en-->
The upper bound `out`{.Agda} is `out-at`{.Agda}. In this way the step satisfies the whole specification, and `HullIter`{.Agda} applies to it.
<!--zh-->
上界 `out`{.Agda} 就是 `out-at`{.Agda}。这样步骤满足整个规格，`HullIter`{.Agda} 便适用于它。
<!--ja-->
上からの抑え `out`{.Agda} は `out-at`{.Agda} である。こうして操作は仕様全体を満たし、`HullIter`{.Agda} がそれに適用できる。
<!--/-->

```agda
      ; out     = out-at
      }
```

</div>
</details>

</div>
</details>

<!--en-->
## Condensation for hulls of constructible sets

The chapter on transferring structure through condensation proves that the collapse of an elementary hull in a superadequate stage is a stage, under one hypothesis: every element of the collapse image is constructible (`pixL`{.Agda}). Both ingredients of that hypothesis are now available. The hull is constructible, by `M-isL`{.Agda} of the iteration, and the collapse of a constructible set has constructible values, by `πX-isL`{.Agda}. The module `Discharge`{.Agda} combines the second fact with a constructible hull into the hypothesis, and the module `Condense′`{.Agda} chains the whole development. The module `Discharge`{.Agda} takes the data of the hull together with a proof that the hull is constructible.
<!--zh-->
## 可构造集合的壳的凝聚

讲通过凝聚搬运结构的那一章证明：超充分[层]{.term-ref #stage}内初等壳的塌缩是一个[层]{.term-ref #stage}，条件只有一个：塌缩像的每个元素都是可构造的 (`pixL`{.Agda})。这个条件的两项材料现在都已具备。壳是可构造的，这是迭代的 `M-isL`{.Agda}；可构造集合的塌缩取值可构造，这是 `πX-isL`{.Agda}。模块 `Discharge`{.Agda} 把后一事实与可构造的壳合成这个条件，模块 `Condense′`{.Agda} 则把整个发展串联起来。模块 `Discharge`{.Agda} 接收壳的数据，以及壳可构造的证明。
<!--ja-->
## 構成可能集合の包の凝縮

凝縮を通して構造を移す章は、強化された十分な段階の中の初等的な包の崩壊が段階であることを、一つの仮定の下で証明した。仮定とは、崩壊像のすべての要素が構成可能であること (`pixL`{.Agda}) である。この仮定の二つの材料は、いまそろっている。包は構成可能であり、これは反復の `M-isL`{.Agda} による。構成可能集合の崩壊の値は構成可能であり、これは `πX-isL`{.Agda} による。モジュール `Discharge`{.Agda} は後者の事実と構成可能な包から仮定を作り、モジュール `Condense′`{.Agda} は全体の展開をつなぐ。モジュール `Discharge`{.Agda} は、包のデータと、包が構成可能であることの証明を受け取る。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Discharge (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (M-isL : ⟨ isL (HullStage.M lam ordλ succλ X X⊆L ∅∈λ) ⟩) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The hull and the image of its collapse are opened, together with the constructible set of the hull, which is the hull paired with its constructibility proof. The module `PiIn`{.Agda} is instantiated at this constructible set.
<!--zh-->
壳与它的塌缩像在此打开，连同可构造集合形式的壳，即配上可构造性证明的壳。模块 `PiIn`{.Agda} 在这个可构造集合上实例化。
<!--ja-->
包とその崩壊の像を開く。可構造集合としての包、すなわち構成可能性の証明を添えた包も開く。モジュール `PiIn`{.Agda} はこの構成可能集合で具体化される。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSC = HullStage.C lam ordλ succλ X X⊆L ∅∈λ using ( πX )
  module P = PiIn (HS.M , M-isL) using ( πX-isL )
```

<!--en-->
**Corollary** (`pixL`{.Agda}) Every element of the collapse image of the hull is constructible. This is `πX-isL`{.Agda} of the instance of `PiIn`{.Agda}, and it is the hypothesis that condensation asks for.
<!--zh-->
**推论** (`pixL`{.Agda}) 壳的塌缩像的每个元素都是可构造的。这是 `PiIn`{.Agda} 的这个实例的 `πX-isL`{.Agda}，也正是凝聚所要求的假设。
<!--ja-->
**系** (`pixL`{.Agda}) 包の崩壊像のすべての要素は構成可能である。これは `PiIn`{.Agda} のこの具体化の `πX-isL`{.Agda} であり、凝縮が求める仮定である。
<!--/-->

```agda
  pixL : (x : S) → x ∈ᵗ HSC.πX → ⟨ isL x ⟩
  pixL = P.πX-isL
```

</div>
</details>

<!--en-->
The module `Condense′`{.Agda} takes the data of the hull and the two hypotheses of condensation: `elem`{.Agda}, the elementarity of the hull in the stage `Lset lam`{.Agda}, and `sup`{.Agda}, the superadequacy of `lam`{.Agda}. It also takes `X-isL`{.Agda}, the constructibility of the starting set, which the iteration needs. It first instantiates the closure step and the iteration, which gives the constructibility of the hull, then `Discharge`{.Agda} at that constructibility, and last condensation.
<!--zh-->
模块 `Condense′`{.Agda} 接收壳的数据和凝聚的两个假设：`elem`{.Agda}，壳在[层]{.term-ref #stage} `Lset lam`{.Agda} 中的初等性；`sup`{.Agda}，`lam`{.Agda} 的超充分性。它还接收 `X-isL`{.Agda}，即起始集合的可构造性，这是迭代所需要的。它先实例化闭包步骤与迭代，得到壳的可构造性；再在这个可构造性上实例化 `Discharge`{.Agda}；最后用凝聚。
<!--ja-->
モジュール `Condense′`{.Agda} は、包のデータと凝縮の二つの仮定を受け取る。`elem`{.Agda} は包が段階 `Lset lam`{.Agda} の中で初等的であること、`sup`{.Agda} は `lam`{.Agda} が強化された十分な段階であることである。さらに始集合の構成可能性 `X-isL`{.Agda} も受け取り、これは反復が必要とする。まず閉包の一ステップと反復を具体化して包の構成可能性を得て、次にその構成可能性で `Discharge`{.Agda} を具体化し、最後に凝縮を使う。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Condense′ (lam : S) (ordλ : IsOrd lam)
  (succλ : (d : S) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : S) (X⊆L : (x : S) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The closure step `pack`{.Agda} of `Build`{.Agda} and its operation `Φ`{.Agda} come from `Telescope`{.Agda}, together with the record type `StepPack`{.Agda}. The iteration `HullIter`{.Agda} is instantiated at the constructibility of `X`{.Agda} and at this step.
<!--zh-->
`Build`{.Agda} 的闭包步骤 `pack`{.Agda} 及其运算 `Φ`{.Agda} 来自 `Telescope`{.Agda}，记录类型 `StepPack`{.Agda} 也是。迭代 `HullIter`{.Agda} 在 `X`{.Agda} 的可构造性与这个步骤上实例化。
<!--ja-->
`Build`{.Agda} の閉包の一ステップ `pack`{.Agda} とその演算 `Φ`{.Agda} は、レコード型 `StepPack`{.Agda} とともに `Telescope`{.Agda} から来る。反復 `HullIter`{.Agda} は `X`{.Agda} の構成可能性とこの操作で具体化される。
<!--/-->

```agda
  module T = Telescope lam ordλ succλ X X⊆L ∅∈λ using ( Code; val; Reads; module StepPack )
  module TB = Telescope.Build lam ordλ succλ X X⊆L ∅∈λ using ( pack; Φ )
  module HI = Telescope.HullIter lam ordλ succλ X X⊆L ∅∈λ X-isL TB.pack
    using ( hullL; hullL-spec; hullStep; hullStep-suc; hullStep-in; hullStep⊆Hull; depth; M-isL )
```

<!--en-->
The hull, its inclusion in the stage, and the image of its collapse are opened, and `Discharge`{.Agda} is instantiated at the constructibility `M-isL`{.Agda} that the iteration proved.
<!--zh-->
壳、它在[层]{.term-ref #stage}中的包含以及它的塌缩像在此打开，`Discharge`{.Agda} 在迭代所证的可构造性 `M-isL`{.Agda} 上实例化。
<!--ja-->
包、それが段階に含まれること、その崩壊の像を開き、`Discharge`{.Agda} を、反復が証明した構成可能性 `M-isL`{.Agda} で具体化する。
<!--/-->

```agda
  module HS = HullStage lam ordλ succλ X X⊆L ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆L ∅∈λ using ( Hull⊆L )
  module HSC = HullStage.C lam ordλ succλ X X⊆L ∅∈λ using ( πX )
  module D = Discharge lam ordλ succλ X X⊆L ∅∈λ HI.M-isL using ( pixL )
```

<!--en-->
The results of the iteration are restated in terms of the hull `M`{.Agda} of the stage, for the users of `Condense′`{.Agda}. **Definition** (`hullL`{.Agda}) The union of the iterates, a constructible set.
<!--zh-->
迭代的结果在此改用该[层]{.term-ref #stage}的壳 `M`{.Agda} 重述，供 `Condense′`{.Agda} 的使用者使用。**定义** (`hullL`{.Agda}) 各次迭代的并，是可构造集合。
<!--ja-->
反復の結果を、段階の包 `M`{.Agda} を使って述べ直し、`Condense′`{.Agda} の利用者のために提供する。**定義** (`hullL`{.Agda}) 反復の和集合。構成可能集合である。
<!--/-->

```agda
  hullL : CS.S
  hullL = HI.hullL
```

<!--en-->
**Lemma** (`hullL-spec`{.Agda}) The underlying set of `hullL`{.Agda} is the hull `M`{.Agda}.
<!--zh-->
**引理** (`hullL-spec`{.Agda}) `hullL`{.Agda} 的底层集合就是壳 `M`{.Agda}。
<!--ja-->
**補題** (`hullL-spec`{.Agda}) `hullL`{.Agda} の基礎となる集合は包 `M`{.Agda} である。
<!--/-->

```agda
  hullL-spec : hullL .fst ≡ HS.M
  hullL-spec = HI.hullL-spec
```

<!--en-->
**Definition** (`hullStep`{.Agda}) The iterates of the closure step.
<!--zh-->
**定义** (`hullStep`{.Agda}) 闭包步骤的各次迭代。
<!--ja-->
**定義** (`hullStep`{.Agda}) 閉包の一ステップの反復。
<!--/-->

```agda
  hullStep : ℕ → CS.S
  hullStep = HI.hullStep
```

<!--en-->
**Lemma** (`hullStep⊆Hull`{.Agda}) Every element of every iterate belongs to the hull `M`{.Agda}.
<!--zh-->
**引理** (`hullStep⊆Hull`{.Agda}) 每次迭代的每个元素都属于壳 `M`{.Agda}。
<!--ja-->
**補題** (`hullStep⊆Hull`{.Agda}) どの反復のどの要素も包 `M`{.Agda} に属する。
<!--/-->

```agda
  hullStep⊆Hull : (n : ℕ) (z : S) → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ HS.M
  hullStep⊆Hull = HI.hullStep⊆Hull
```

<!--en-->
**Lemma** (`M-isL`{.Agda}) The hull is constructible.
<!--zh-->
**引理** (`M-isL`{.Agda}) 壳是可构造的。
<!--ja-->
**補題** (`M-isL`{.Agda}) 包は構成可能である。
<!--/-->

```agda
  M-isL : ⟨ isL HS.M ⟩
  M-isL = HI.M-isL
```

<!--en-->
**Theorem** (`condenses′`{.Agda}) For a set `X`{.Agda} of `L` inside a superadequate stage `Lset lam`{.Agda}, whose hull is elementary in the stage, the Mostowski collapse of the hull is a stage: there is an ordinal `β`{.Agda} such that the collapse image `πX`{.Agda} equals `Lset β`{.Agda}. **Proof** This is the theorem `condenses`{.Agda} of the chapter on condensation, with the hypothesis `pixL`{.Agda} supplied by `Discharge`{.Agda}.
<!--zh-->
**定理** (`condenses′`{.Agda}) 设 `L` 的集合 `X`{.Agda} 位于超充分[层]{.term-ref #stage} `Lset lam`{.Agda} 内，且它的壳在该[层]{.term-ref #stage}中是初等的，则壳的 Mostowski 塌缩是一个[层]{.term-ref #stage}：存在序数 `β`{.Agda}，使塌缩像 `πX`{.Agda} 等于 `Lset β`{.Agda}。**证明** 这就是讲凝聚的那一章的定理 `condenses`{.Agda}，其假设 `pixL`{.Agda} 由 `Discharge`{.Agda} 提供。
<!--ja-->
**定理** (`condenses′`{.Agda}) `L` の集合 `X`{.Agda} が強化された十分な段階 `Lset lam`{.Agda} の中にあり、その包が段階の中で初等的なら、包の Mostowski 崩壊は段階である。順序数 `β`{.Agda} で、崩壊像 `πX`{.Agda} が `Lset β`{.Agda} に等しいものが存在する。**証明** これは凝縮の章の定理 `condenses`{.Agda} であり、仮定 `pixL`{.Agda} は `Discharge`{.Agda} が供給する。
<!--/-->

```agda
  condenses′ : Σ[ β ∶ S ] (IsOrd β × (HSC.πX ≡ Lset β))
  condenses′ = Condense.condenses lam ordλ succλ X X⊆L ∅∈λ elem sup D.pixL
```

</div>
</details>

<!--en-->
## Recap

The chapter proved two facts about a Skolem hull and its collapse and used them to complete condensation. The collapse of a constructible set `M`{.Agda} is described by the formula `piFo`{.Agda}, whose solutions over `M`{.Agda} are the collapse values (`piFo-val`{.Agda}). Induction on the stage at which a set appears gives goodness at every ordinal (`good-at`{.Agda}), so every collapse value is constructible (`π-isL`{.Agda}) and the collapse image lies in `L` (`πX-isL`{.Agda}). The hull is the union of the iterates of the closure step (`hullL-spec`{.Agda}). The step is defined in `L` by separation from a formula that describes least witnesses in both directions (`pack`{.Agda}), and so the hull is a constructible set (`M-isL`{.Agda}). Applying the first fact to the hull provides the hypothesis that condensation needs, and condensation holds for hulls of constructible sets (`condenses′`{.Agda}). Thus the collapse values and the hull, which are defined by a recursion and by codes of the ambient hierarchy, are shown to be elements of `L`.

The two principles enter only through the imported chapters. Separation for an arbitrary formula, used for the slices (`cut`{.Agda}), for the membership relation (`R`{.Agda}) and for the step (`Φ`{.Agda}), and internal recursion, used for the tables and the iteration, take both. The case distinction on whether a formula has a witness, in `hullStep-in`{.Agda}, uses a small copy of the proposition and no further principle. The next chapter counts the hull, showing that it injects into an infinite cardinal into which the starting set injects.
<!--zh-->
## 小结

本章证明了关于 Skolem 壳及其塌缩的两个事实，并用它们完成凝聚。可构造集合 `M`{.Agda} 的塌缩由公式 `piFo`{.Agda} 描述，`piFo`{.Agda} 在 `M`{.Agda} 上的解就是塌缩值 (`piFo-val`{.Agda})。沿集合出现的[层]{.term-ref #stage}作归纳，得到每个序数处的良好性 (`good-at`{.Agda})，于是每个塌缩值都是可构造的 (`π-isL`{.Agda})，塌缩像含于 `L` (`πX-isL`{.Agda})。壳是闭包步骤的各次迭代的并 (`hullL-spec`{.Agda})。该步骤由分离在 `L` 中从一条在两个方向上描述最小见证的公式定义 (`pack`{.Agda})，因而壳是可构造集合 (`M-isL`{.Agda})。把第一个事实用于壳，就提供了凝聚所需的假设，凝聚对可构造集合的壳成立 (`condenses′`{.Agda})。于是，由外围层级中的递归和码所定义的塌缩值与壳，都被证明是 `L` 的元素。

两条原理只通过所导入的各章进入。对任意公式的分离，用于切片 (`cut`{.Agda})、成员关系 (`R`{.Agda}) 与步骤 (`Φ`{.Agda})，以及内部递归，用于各张表与迭代，两者都需要。`hullStep-in`{.Agda} 中公式是否有见证的分情形，用的是该命题的小副本，不需要别的原理。下一章计数壳，证明起始集合单射到某个无穷基数时，壳也单射到该基数。
<!--ja-->
## まとめ

本章は Skolem 包とその崩壊についての二つの事実を証明し、それらを使って凝縮を完成させた。構成可能集合 `M`{.Agda} の崩壊は論理式 `piFo`{.Agda} で記述され、`M`{.Agda} 上でのその解が崩壊値である (`piFo-val`{.Agda})。集合が現れる段階に沿った帰納法がすべての順序数での良好性を与え (`good-at`{.Agda})、したがってすべての崩壊値が構成可能であり (`π-isL`{.Agda})、崩壊像は `L` に含まれる (`πX-isL`{.Agda})。包は閉包の一ステップの反復の和集合である (`hullL-spec`{.Agda})。操作は、最小の証人を両方向で記述する論理式から、分出によって `L` の中で定義され (`pack`{.Agda})、したがって包は構成可能集合である (`M-isL`{.Agda})。第一の事実を包に適用すると、凝縮が必要とする仮定が得られ、凝縮は構成可能集合の包について成り立つ (`condenses′`{.Agda})。こうして、周囲の階層の再帰と符号で定義された崩壊値と包が、`L` の要素であることが示された。

二つの原理は、導入した各章を通してだけ入る。任意の論理式に対する分出は、スライス (`cut`{.Agda})、所属関係 (`R`{.Agda})、操作 (`Φ`{.Agda}) に使われ、内部の再帰は表と反復に使われる。この二つは両方の原理を必要とする。`hullStep-in`{.Agda} での、論理式が証人をもつかどうかの場合分けは、命題の小さな複製を使い、それ以上の原理は使わない。次の章は包を数え、始集合がある無限基数へ単射するなら包も同じ基数へ単射することを示す。
<!--/-->
