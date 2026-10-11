```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Reflection for an arbitrary formula
<!--zh-->
# 任意公式的反射
<!--ja-->
# 任意の論理式に対する反映
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
This chapter proves reflection for an arbitrary formula: for any formula and any ordinal, `mkReflect`{.Agda} produces a larger ordinal such that, for parameters lying in the corresponding stage, the formula holds in the constructible universe exactly when its relativization to that stage holds. The stage is built by combining the existential reflection step for every quantifier of the formula. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明任意公式的反射：对任意公式和任意序数，`mkReflect`{.Agda} 给出一个更大的序数，使得对落在相应[层]{.term-ref #stage}中的参数，该公式在可构造宇宙中成立，当且仅当它相对化到该[层]{.term-ref #stage}后成立。这一[层]{.term-ref #stage}由公式中每个量词的存在反射步骤合并而成。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は任意の論理式に対する反映を証明する。任意の論理式と任意の順序数に対して、`mkReflect`{.Agda} はより大きい順序数を与え、対応する段階にあるパラメータについて、その論理式が構成可能宇宙で成り立つことは、その段階への相対化が成り立つことと同値になる。この段階は、論理式の各量化子に対する存在反映の手順を組み合わせて作られる。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.FormulaReflection {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( null⊥; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; rec♯; map♯; module Connectives )
open import Base.InternalLEM using ( null→stableˢ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ¬̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantBounding using ( BoundedTm; BoundedFo )
open import FOL.Manipulation.Relativization using ( relativize; module Correct )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} Ω♯r using ( ∅ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; IsOrd; Lset; Lset-trans; _⊨_; ⟦_⟧ )
open import L.Ordinal {ℓ} Ω♯r using ( ∅-ord; bound2 )
open import L.Axioms.Basic {ℓ} Ω♯r using ( LsetS )
open import L.Axioms.Separation {ℓ} Ω♯r using ( ConstBelow; liftFoTo; mkBoundedFo )
open import L.ExistentialReflection {ℓ} nr Ω♯r
  using ( EnvBelow; LsetEnv; pickStage; ClosedFor; module Ladder; module Single )
```

<!--en-->
## The setting

Reflection for an arbitrary formula `φ`{.Agda} finds a stage such that the quantifiers of `φ`{.Agda} over the whole constructible universe can be replaced by quantifiers over that stage. The formula has constants, which are constructible sets, and `n`{.Agda} free variables, which an environment `γ : Vec S n`{.Agda} of constructible sets assigns. We use the carrier `S`{.Agda}, the membership proofs `_∈ᵗ_`{.Agda} of `V♯`{.Agda}, and the connectives of the null propositions as before.
<!--zh-->
## 设置

任意公式 `φ`{.Agda} 的反射要找到一个[层]{.term-ref #stage}，使 `φ`{.Agda} 对整个可构造宇宙的量词可以换成对该[层]{.term-ref #stage}的量词。公式带有常元，它们是可构造集合，并带有 `n`{.Agda} 个自由变元，由可构造集合的环境 `γ : Vec S n`{.Agda} 指派。我们仍使用载体 `S`{.Agda}、`V♯`{.Agda} 的成员关系证明 `_∈ᵗ_`{.Agda}，以及零化命题的联结词。
<!--ja-->
## 設定

任意の論理式 `φ`{.Agda} に対する反映は、`φ`{.Agda} の構成可能宇宙全体にわたる量化子を、ある段階にわたる量化子で置き換えられるような段階を見つける。論理式は構成可能集合である定数をもち、`n`{.Agda} 個の自由変数には構成可能集合の環境 `γ : Vec S n`{.Agda} が値を割り当てる。台 `S`{.Agda}、`V♯`{.Agda} の帰属の証明 `_∈ᵗ_`{.Agda}、零化命題の結合子を引き続き使う。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

<!--en-->
Satisfaction `γ ⊨ φ`{.Agda} and the evaluation of terms `⟦ t ⟧ γ`{.Agda} inside the constructible universe are the shared ones that `L.Constructible`{.Agda} obtains from the absoluteness machinery.
<!--zh-->
可构造宇宙内部的满足关系 `γ ⊨ φ`{.Agda} 与词项求值 `⟦ t ⟧ γ`{.Agda} 是 `L.Constructible`{.Agda} 从绝对性设施得到的共用关系与求值。
<!--ja-->
構成可能宇宙の内部での充足関係 `γ ⊨ φ`{.Agda} と項の評価 `⟦ t ⟧ γ`{.Agda} は、`L.Constructible`{.Agda} が絶対性の仕組みから作る共有のものである。
<!--/-->

<!--en-->
For an ordinal `β`{.Agda}, the module `Cor`{.Agda} instantiates the correctness theorem of relativization at the constructible set `LsetS β oβ`{.Agda}. It provides the reading `γ ⊨ᴬ φ`{.Agda} in which the unbounded quantifiers range over `Lset β`{.Agda}, and the theorem `relativize-correct`{.Agda} that this reading is the satisfaction of the relativized formula.
<!--zh-->
对序数 `β`{.Agda}，模块 `Cor`{.Agda} 在可构造集合 `LsetS β oβ`{.Agda} 处实例化相对化的正确性定理。它提供读法 `γ ⊨ᴬ φ`{.Agda}，其中无界量词的范围是 `Lset β`{.Agda}，并提供定理 `relativize-correct`{.Agda}：这种读法就是相对化后公式的满足。
<!--ja-->
順序数 `β`{.Agda} に対して、モジュール `Cor`{.Agda} は相対化の正当性定理を構成可能集合 `LsetS β oβ`{.Agda} で実例化する。これは、非有界量化子が `Lset β`{.Agda} にわたる読み方 `γ ⊨ᴬ φ`{.Agda} と、この読み方が相対化した論理式の充足であるという定理 `relativize-correct`{.Agda} を与える。
<!--/-->

```agda
module Cor (β : V♯) (oβ : IsOrd β) = Correct 𝒮ʟ id (LsetS β oβ)
```

<!--en-->
## What a formula asks of a stage

An existential quantifier `∃̇ φ`{.Agda} is reflected by existential reflection for its body `φ`{.Agda}, which needs a stage above the step ordinal `Single.Fstep φ σ oσ`{.Agda} built from the stage `σ`{.Agda} of the parameters. A universal quantifier `∀̇ φ`{.Agda} is not an existential one, but it is the negation of `∃̇ (¬̇ φ)`{.Agda}, so it needs the step ordinal for `¬̇ φ`{.Agda}. The type `ContainsSteps φ σ oσ τ`{.Agda} collects these requirements. It says that `τ`{.Agda} contains the step ordinal of every unbounded quantifier of `φ`{.Agda} at `σ`{.Agda}. The definition is by recursion on `φ`{.Agda}. Atoms and falsity ask for nothing.
<!--zh-->
## 公式对[层]{.term-ref #stage}的要求

存在量词 `∃̇ φ`{.Agda} 通过对其主体 `φ`{.Agda} 的存在反射得到反射，这需要一个[层]{.term-ref #stage}高于由参数所在的[层]{.term-ref #stage} `σ`{.Agda} 构造的步骤序数 `Single.Fstep φ σ oσ`{.Agda}。全称量词 `∀̇ φ`{.Agda} 不是存在量词，但它是 `∃̇ (¬̇ φ)`{.Agda} 的否定，所以它需要 `¬̇ φ`{.Agda} 的步骤序数。类型 `ContainsSteps φ σ oσ τ`{.Agda} 收集这些要求。它说：`τ`{.Agda} 含有 `φ`{.Agda} 的每个无界量词在 `σ`{.Agda} 处的步骤序数。定义对 `φ`{.Agda} 递归。原子公式与伪式不提任何要求。
<!--ja-->
## 論理式が段階に求めるもの

存在量化子 `∃̇ φ`{.Agda} は、その本体 `φ`{.Agda} に対する存在反映によって反映される。これには、パラメータの段階 `σ`{.Agda} から作られる段階の一段 `Single.Fstep φ σ oσ`{.Agda} より上にある段階が要る。全称量化子 `∀̇ φ`{.Agda} は存在量化子ではないが、`∃̇ (¬̇ φ)`{.Agda} の否定なので、`¬̇ φ`{.Agda} の一段が要る。型 `ContainsSteps φ σ oσ τ`{.Agda} はこれらの要求を集める。これは、`τ`{.Agda} が `φ`{.Agda} のすべての非有界量化子について `σ`{.Agda} での一段を含むことを述べる。定義は `φ`{.Agda} についての再帰である。原子論理式と偽は何も求めない。
<!--/-->

```agda
ContainsSteps : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) (τ : V♯) → Type (ℓ-suc ℓ)
ContainsSteps (t ∈̇ u)  σ oσ τ = ⊤*
ContainsSteps (t ≐ u)  σ oσ τ = ⊤*
```

<!--en-->
A conjunction, a disjunction and an implication ask for the requirements of both of their parts.
<!--zh-->
合取、析取与蕴涵要求其两部分的要求。
<!--ja-->
連言、論理和、含意は、二つの部分の要求をともに求める。
<!--/-->

```agda
ContainsSteps (φ ∧̇ ψ)  σ oσ τ = ContainsSteps φ σ oσ τ × ContainsSteps ψ σ oσ τ
ContainsSteps (φ ∨̇ ψ)  σ oσ τ = ContainsSteps φ σ oσ τ × ContainsSteps ψ σ oσ τ
ContainsSteps (φ ⇒̇ ψ)  σ oσ τ = ContainsSteps φ σ oσ τ × ContainsSteps ψ σ oσ τ
```

<!--en-->
Falsity asks for nothing.
<!--zh-->
伪式不提要求。
<!--ja-->
偽は何も求めない。
<!--/-->

```agda
ContainsSteps ⊥̇        σ oσ τ = ⊤*
```

<!--en-->
An unbounded quantifier asks for the step ordinal of its body, in the case of `∀̇ φ`{.Agda} for the negated body, together with the requirements of the body itself.
<!--zh-->
无界量词要求其主体的步骤序数 (对 `∀̇ φ`{.Agda} 则是否定主体的步骤序数)，以及主体本身的要求。
<!--ja-->
非有界量化子は、本体の一段 (`∀̇ φ`{.Agda} では否定した本体の一段) と、本体自身の要求を求める。
<!--/-->

```agda
ContainsSteps (∃̇ φ)    σ oσ τ = (Single.Fstep φ σ oσ ∈ᵗ τ) × ContainsSteps φ σ oσ τ
ContainsSteps (∀̇ φ)    σ oσ τ = (Single.Fstep (¬̇ φ) σ oσ ∈ᵗ τ) × ContainsSteps φ σ oσ τ
```

<!--en-->
A bounded quantifier asks only what its body asks. Its range is the value of a term, and members of an element of a stage are again in the stage, so no witness has to be found.
<!--zh-->
有界量词只要求其主体所要求的。它的范围是某个词项的取值，而[层]{.term-ref #stage}的元素的元素仍在该[层]{.term-ref #stage}中，所以无须寻找见证。
<!--ja-->
有界量化子は、本体が求めるものだけを求める。その範囲は項の値であり、段階の要素の要素は再び段階にあるので、証人を見つける必要はない。
<!--/-->

```agda
ContainsSteps (∀̇∈ t φ) σ oσ τ = ContainsSteps φ σ oσ τ
ContainsSteps (∃̇∈ t φ) σ oσ τ = ContainsSteps φ σ oσ τ
```

<!--en-->
**Lemma** (`ContainsSteps-mono`{.Agda}) The requirements persist upward: if `τ ∈ᵗ τ'`{.Agda} and `τ'`{.Agda} is an ordinal, then `ContainsSteps φ σ oσ τ`{.Agda} implies `ContainsSteps φ σ oσ τ'`{.Agda}.
<!--zh-->
**引理** (`ContainsSteps-mono`{.Agda}) 要求向上保持：若 `τ ∈ᵗ τ'`{.Agda} 且 `τ'`{.Agda} 是序数，则 `ContainsSteps φ σ oσ τ`{.Agda} 蕴涵 `ContainsSteps φ σ oσ τ'`{.Agda}。
<!--ja-->
**補題** (`ContainsSteps-mono`{.Agda}) 要求は上へ保たれる。`τ ∈ᵗ τ'`{.Agda} で `τ'`{.Agda} が順序数なら、`ContainsSteps φ σ oσ τ`{.Agda} は `ContainsSteps φ σ oσ τ'`{.Agda} を含意する。
<!--/-->

```agda
ContainsSteps-mono : {τ τ' : V♯} → τ ∈ᵗ τ' → IsOrd τ'
                   → ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ)
                   → ContainsSteps φ σ oσ τ → ContainsSteps φ σ oσ τ'
```

<!--en-->
**Proof** The proof is by recursion on `φ`{.Agda}. For atoms there is nothing to carry.
<!--zh-->
**证明** 证明对 `φ`{.Agda} 递归。原子公式没有需要携带的东西。
<!--ja-->
**証明** 証明は `φ`{.Agda} についての再帰による。原子論理式には運ぶものがない。
<!--/-->

```agda
ContainsSteps-mono h o (t ∈̇ u)  σ oσ _       = tt*
ContainsSteps-mono h o (t ≐ u)  σ oσ _       = tt*
```

<!--en-->
For a conjunction and a disjunction, both components are carried up by the recursive calls.
<!--zh-->
对合取与析取，两个分量都由递归调用上推。
<!--ja-->
連言と論理和では、二つの成分が再帰呼び出しによって引き上げられる。
<!--/-->

```agda
ContainsSteps-mono h o (φ ∧̇ ψ)  σ oσ (a , b) =
  ContainsSteps-mono h o φ σ oσ a , ContainsSteps-mono h o ψ σ oσ b
ContainsSteps-mono h o (φ ∨̇ ψ)  σ oσ (a , b) =
  ContainsSteps-mono h o φ σ oσ a , ContainsSteps-mono h o ψ σ oσ b
```

<!--en-->
An implication behaves in the same way, and falsity again carries nothing.
<!--zh-->
蕴涵同样处理，伪式同样没有需要携带的东西。
<!--ja-->
含意も同様に扱われ、偽もやはり運ぶものがない。
<!--/-->

```agda
ContainsSteps-mono h o (φ ⇒̇ ψ)  σ oσ (a , b) =
  ContainsSteps-mono h o φ σ oσ a , ContainsSteps-mono h o ψ σ oσ b
ContainsSteps-mono h o ⊥̇        σ oσ _       = tt*
```

<!--en-->
For an unbounded quantifier, the step ordinal belongs to `τ`{.Agda}, hence to `τ'`{.Agda}, because the ordinal `τ'`{.Agda} is transitive. The requirements of the body are carried up recursively.
<!--zh-->
对无界量词，步骤序数属于 `τ`{.Agda}，因而属于 `τ'`{.Agda}，因为序数 `τ'`{.Agda} 是传递的。主体的要求由递归上推。
<!--ja-->
非有界量化子では、一段は `τ`{.Agda} に属するので、順序数 `τ'`{.Agda} が推移的であることから `τ'`{.Agda} に属する。本体の要求は再帰によって引き上げられる。
<!--/-->

```agda
ContainsSteps-mono {τ} h o (∃̇ φ) σ oσ (F , a) =
  o .fst {x = τ} {y = Single.Fstep φ σ oσ} F h , ContainsSteps-mono h o φ σ oσ a
ContainsSteps-mono {τ} h o (∀̇ φ) σ oσ (F , a) =
  o .fst {x = τ} {y = Single.Fstep (¬̇ φ) σ oσ} F h , ContainsSteps-mono h o φ σ oσ a
```

<!--en-->
A bounded quantifier asks what its body asks, so the recursive call suffices.
<!--zh-->
有界量词要求的就是其主体所要求的，所以递归调用已足够。
<!--ja-->
有界量化子は本体が求めるものを求めるので、再帰呼び出しで足りる。
<!--/-->

```agda
ContainsSteps-mono h o (∀̇∈ t φ) σ oσ a       = ContainsSteps-mono h o φ σ oσ a
ContainsSteps-mono h o (∃̇∈ t φ) σ oσ a       = ContainsSteps-mono h o φ σ oσ a
```

<!--en-->
## Choosing an ordinal above given ordinals

To meet the requirements of a formula we need an ordinal that contains the right step ordinals. We build it by combining ordinals above a given `σ`{.Agda}. A `Box σ P`{.Agda} is an ordinal `τ`{.Agda} with `σ ∈ᵗ τ`{.Agda} together with a proof of the property `P τ`{.Agda}. The type of boxes is private to this chapter.
<!--zh-->
## 选取高于给定序数的序数

要满足公式的要求，需要一个含有适当步骤序数的序数。我们通过合并高于给定 `σ`{.Agda} 的序数来构造它。`Box σ P`{.Agda} 是一个满足 `σ ∈ᵗ τ`{.Agda} 的序数 `τ`{.Agda}，连同性质 `P τ`{.Agda} 的证明。`Box`{.Agda} 的类型对本章是私有的。
<!--ja-->
## 与えられた順序数より上の順序数を選ぶ

論理式の要求を満たすには、適切な一段を含む順序数が要る。これを、与えられた `σ`{.Agda} より上の順序数を組み合わせて作る。`Box σ P`{.Agda} は、`σ ∈ᵗ τ`{.Agda} を満たす順序数 `τ`{.Agda} と、性質 `P τ`{.Agda} の証明の対である。`Box`{.Agda} の型はこの章の内部だけで使う。
<!--/-->

```agda
private
  Box : (σ : V♯) (P : V♯ → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
  Box σ P = Σ[ τ ∶ V♯ ] (IsOrd τ × (σ ∈ᵗ τ) × P τ)
```

<!--en-->
A property of ordinals is liftable, as recorded by `Raise P`{.Agda}, when it passes from an ordinal `τ`{.Agda} to any ordinal `τ'`{.Agda} that has `τ`{.Agda} as a member. Liftable properties combine well, and `ContainsSteps φ σ oσ`{.Agda} is liftable by `ContainsSteps-mono`{.Agda}.
<!--zh-->
一个序数性质若能从序数 `τ`{.Agda} 传到任何以 `τ`{.Agda} 为元素的序数 `τ'`{.Agda}，就称它可提升，这由 `Raise P`{.Agda} 记录。可提升的性质容易组合，而 `ContainsSteps φ σ oσ`{.Agda} 由 `ContainsSteps-mono`{.Agda} 是可提升的。
<!--ja-->
順序数の性質が、順序数 `τ`{.Agda} から `τ`{.Agda} を要素とする任意の順序数 `τ'`{.Agda} へ移るとき、その性質は持ち上げ可能であるといい、これを `Raise P`{.Agda} が記録する。持ち上げ可能な性質はうまく組み合わさり、`ContainsSteps φ σ oσ`{.Agda} は `ContainsSteps-mono`{.Agda} により持ち上げ可能である。
<!--/-->

```agda
  Raise : (P : V♯ → Type (ℓ-suc ℓ)) → Type (ℓ-suc ℓ)
  Raise P = {τ τ' : V♯} → τ ∈ᵗ τ' → IsOrd τ' → P τ → P τ'
```

<!--en-->
**Construction** (`unitBox`{.Agda}) With no requirement, any ordinal above `σ`{.Agda} will do, and `bound2`{.Agda} applied to `σ`{.Agda} twice provides one.
<!--zh-->
**构造** (`unitBox`{.Agda}) 没有要求时，任何高于 `σ`{.Agda} 的序数都可以，`bound2`{.Agda} 对 `σ`{.Agda} 取两次便给出一个。
<!--ja-->
**構成** (`unitBox`{.Agda}) 要求がなければ `σ`{.Agda} より上の任意の順序数でよく、`bound2`{.Agda} を `σ`{.Agda} に二度適用すれば得られる。
<!--/-->

```agda
  unitBox : (σ : V♯) (oσ : IsOrd σ) → Box σ (λ _ → ⊤*)
  unitBox σ oσ = b .fst , (b .snd .fst , (b .snd .snd .fst , tt*))
    where
    b : Σ[ β ∶ V♯ ] (IsOrd β × (σ ∈ᵗ β) × (σ ∈ᵗ β))
    b = bound2 σ σ oσ oσ
```

<!--en-->
**Construction** (`joinBox`{.Agda}) Two boxes above `σ`{.Agda}, for liftable properties `P`{.Agda} and `Q`{.Agda}, combine into a box for `P`{.Agda} and `Q`{.Agda} together.
<!--zh-->
**构造** (`joinBox`{.Agda}) 对可提升的性质 `P`{.Agda} 与 `Q`{.Agda}，高于 `σ`{.Agda} 的两个盒可以合并成同时满足 `P`{.Agda} 与 `Q`{.Agda} 的盒。
<!--ja-->
**構成** (`joinBox`{.Agda}) 持ち上げ可能な性質 `P`{.Agda} と `Q`{.Agda} について、`σ`{.Agda} より上の二つの `Box`{.Agda} は、`P`{.Agda} と `Q`{.Agda} を同時に満たす `Box`{.Agda} に併合できる。
<!--/-->

```agda
  joinBox : {σ : V♯} {P Q : V♯ → Type (ℓ-suc ℓ)} → Raise P → Raise Q
          → Box σ P → Box σ Q → Box σ (λ τ → P τ × Q τ)
```

<!--en-->
The new ordinal is the bound `b`{.Agda} of the two ordinals, with its proof `ob`{.Agda} of being an ordinal.
<!--zh-->
新的序数是两个序数的上界 `b`{.Agda}，连同它是序数的证明 `ob`{.Agda}。
<!--ja-->
新しい順序数は、二つの順序数の上界 `b`{.Agda} であり、それが順序数であることの証明 `ob`{.Agda} を伴う。
<!--/-->

```agda
  joinBox {σ} rP rQ (τ₁ , (o₁ , (s₁ , p))) (τ₂ , (o₂ , (_ , q))) =
    b .fst
    , ( ob
```

<!--en-->
It lies above `σ`{.Agda}, since `σ`{.Agda} belongs to the first ordinal, which belongs to `b`{.Agda}, and the ordinal `b`{.Agda} is transitive. Each property is raised from its ordinal to `b`{.Agda}.
<!--zh-->
它高于 `σ`{.Agda}，因为 `σ`{.Agda} 属于第一个序数，第一个序数属于 `b`{.Agda}，而序数 `b`{.Agda} 是传递的。每个性质都从它的序数提升到 `b`{.Agda}。
<!--ja-->
`σ`{.Agda} は最初の順序数に属し、それは `b`{.Agda} に属し、順序数 `b`{.Agda} は推移的なので、`b`{.Agda} は `σ`{.Agda} より上にある。各性質はその順序数から `b`{.Agda} へ持ち上げられる。
<!--/-->

```agda
      , ( ob .fst {x = τ₁} {y = σ} s₁ (b .snd .snd .fst)
        , ( rP (b .snd .snd .fst) ob p , rQ (b .snd .snd .snd) ob q ) ) )
    where
```

<!--en-->
The bound comes from `bound2`{.Agda}, and `ob`{.Agda} records that it is an ordinal.
<!--zh-->
上界来自 `bound2`{.Agda}，`ob`{.Agda} 记录它是序数。
<!--ja-->
上界は `bound2`{.Agda} から得られ、`ob`{.Agda} はそれが順序数であることを記録する。
<!--/-->

```agda
    b : Σ[ β ∶ V♯ ] (IsOrd β × (τ₁ ∈ᵗ β) × (τ₂ ∈ᵗ β))
    b  = bound2 τ₁ τ₂ o₁ o₂
    ob : IsOrd (b .fst)
    ob = b .snd .fst
```

<!--en-->
**Construction** (`addBox`{.Agda}) For a liftable property `P`{.Agda}, a box for `P`{.Agda} and an ordinal `F`{.Agda} give a box for the property that also requires `F`{.Agda} to be a member.
<!--zh-->
**构造** (`addBox`{.Agda}) 对可提升的性质 `P`{.Agda}，一个满足 `P`{.Agda} 的盒与一个序数 `F`{.Agda}，给出一个盒，其性质还要求 `F`{.Agda} 是元素。
<!--ja-->
**構成** (`addBox`{.Agda}) 持ち上げ可能な性質 `P`{.Agda} について、`P`{.Agda} の `Box`{.Agda} と順序数 `F`{.Agda} から、さらに `F`{.Agda} が要素であることを要求する性質の `Box`{.Agda} が得られる。
<!--/-->

```agda
  addBox : {σ : V♯} {P : V♯ → Type (ℓ-suc ℓ)} → Raise P
         → (F : V♯) → IsOrd F → Box σ P → Box σ (λ τ → (F ∈ᵗ τ) × P τ)
```

<!--en-->
The new ordinal is the bound `b`{.Agda} of `F`{.Agda} and the ordinal of the given box.
<!--zh-->
新的序数是 `F`{.Agda} 与已给盒的序数的上界 `b`{.Agda}。
<!--ja-->
新しい順序数は、`F`{.Agda} と与えられた `Box`{.Agda} の順序数の上界 `b`{.Agda} である。
<!--/-->

```agda
  addBox {σ} rP F oF (τ , (oτ , (s , p))) =
    b .fst
    , ( ob
```

<!--en-->
It lies above `σ`{.Agda} by transitivity, as in `joinBox`{.Agda}, it has `F`{.Agda} as a member, and the property `P`{.Agda} is raised to it.
<!--zh-->
与 `joinBox`{.Agda} 中一样，由传递性它高于 `σ`{.Agda}，它以 `F`{.Agda} 为元素，并且性质 `P`{.Agda} 被提升到它。
<!--ja-->
`joinBox`{.Agda} と同様に推移性により `σ`{.Agda} より上にあり、`F`{.Agda} を要素とし、性質 `P`{.Agda} がそれへ持ち上げられる。
<!--/-->

```agda
      , ( ob .fst {x = τ} {y = σ} s (b .snd .snd .snd)
        , ( b .snd .snd .fst , rP (b .snd .snd .snd) ob p ) ) )
    where
```

<!--en-->
Again the bound comes from `bound2`{.Agda}, and `ob`{.Agda} records that it is an ordinal.
<!--zh-->
上界同样来自 `bound2`{.Agda}，`ob`{.Agda} 记录它是序数。
<!--ja-->
ここでも上界は `bound2`{.Agda} から得られ、`ob`{.Agda} はそれが順序数であることを記録する。
<!--/-->

```agda
    b : Σ[ β ∶ V♯ ] (IsOrd β × (F ∈ᵗ β) × (τ ∈ᵗ β))
    b  = bound2 F τ oF oτ
    ob : IsOrd (b .fst)
    ob = b .snd .fst
```

<!--en-->
The requirements of a formula are liftable, by `ContainsSteps-mono`{.Agda}.
<!--zh-->
公式的要求是可提升的，这由 `ContainsSteps-mono`{.Agda} 给出。
<!--ja-->
論理式の要求は、`ContainsSteps-mono`{.Agda} により持ち上げ可能である。
<!--/-->

```agda
  raiseSteps : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) → Raise (ContainsSteps φ σ oσ)
  raiseSteps φ σ oσ h o = ContainsSteps-mono h o φ σ oσ
```

<!--en-->
**Construction** (`gstep`{.Agda}) For every formula `φ`{.Agda} and ordinal `σ`{.Agda} there is an ordinal above `σ`{.Agda} that meets all the requirements of `φ`{.Agda} at `σ`{.Agda}.
<!--zh-->
**构造** (`gstep`{.Agda}) 对每个公式 `φ`{.Agda} 与序数 `σ`{.Agda}，存在高于 `σ`{.Agda} 的序数，它满足 `φ`{.Agda} 在 `σ`{.Agda} 处的全部要求。
<!--ja-->
**構成** (`gstep`{.Agda}) 任意の論理式 `φ`{.Agda} と順序数 `σ`{.Agda} に対して、`σ`{.Agda} より上にあり、`σ`{.Agda} での `φ`{.Agda} のすべての要求を満たす順序数が存在する。
<!--/-->

```agda
gstep : ∀ {n} (φ : Formula S n) (σ : V♯) (oσ : IsOrd σ) → Box σ (ContainsSteps φ σ oσ)
```

<!--en-->
The construction is by recursion on `φ`{.Agda}. Atoms have no requirements, and `unitBox`{.Agda} serves.
<!--zh-->
构造对 `φ`{.Agda} 递归。原子公式没有要求，`unitBox`{.Agda} 即可。
<!--ja-->
構成は `φ`{.Agda} についての再帰による。原子論理式には要求がなく、`unitBox`{.Agda} で足りる。
<!--/-->

```agda
gstep (t ∈̇ u)  σ oσ = unitBox σ oσ
gstep (t ≐ u)  σ oσ = unitBox σ oσ
```

<!--en-->
For a conjunction and a disjunction, `joinBox`{.Agda} combines the boxes of the two parts.
<!--zh-->
对合取与析取，`joinBox`{.Agda} 合并两部分的盒。
<!--ja-->
連言と論理和では、`joinBox`{.Agda} が二つの部分の `Box`{.Agda} を併合する。
<!--/-->

```agda
gstep (φ ∧̇ ψ)  σ oσ = joinBox (raiseSteps φ σ oσ) (raiseSteps ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
gstep (φ ∨̇ ψ)  σ oσ = joinBox (raiseSteps φ σ oσ) (raiseSteps ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
```

<!--en-->
An implication is the same, and falsity is again served by `unitBox`{.Agda}.
<!--zh-->
蕴涵同样处理，伪式同样由 `unitBox`{.Agda} 处理。
<!--ja-->
含意も同様であり、偽もやはり `unitBox`{.Agda} で足りる。
<!--/-->

```agda
gstep (φ ⇒̇ ψ)  σ oσ = joinBox (raiseSteps φ σ oσ) (raiseSteps ψ σ oσ)
                        (gstep φ σ oσ) (gstep ψ σ oσ)
gstep ⊥̇        σ oσ = unitBox σ oσ
```

<!--en-->
For `∃̇ φ`{.Agda}, `addBox`{.Agda} adds the step ordinal `Single.Fstep φ σ oσ`{.Agda} to the box of the body.
<!--zh-->
对 `∃̇ φ`{.Agda}，`addBox`{.Agda} 把步骤序数 `Single.Fstep φ σ oσ`{.Agda} 加入主体的盒。
<!--ja-->
`∃̇ φ`{.Agda} では、`addBox`{.Agda} が本体の `Box`{.Agda} に一段 `Single.Fstep φ σ oσ`{.Agda} を加える。
<!--/-->

```agda
gstep (∃̇ φ)    σ oσ = addBox (raiseSteps φ σ oσ)
                        (Single.Fstep φ σ oσ) (Single.Fstep-ord φ σ oσ)
                        (gstep φ σ oσ)
```

<!--en-->
For `∀̇ φ`{.Agda}, it adds the step ordinal for the negated body `¬̇ φ`{.Agda}.
<!--zh-->
对 `∀̇ φ`{.Agda}，它加入否定主体 `¬̇ φ`{.Agda} 的步骤序数。
<!--ja-->
`∀̇ φ`{.Agda} では、否定した本体 `¬̇ φ`{.Agda} の一段を加える。
<!--/-->

```agda
gstep (∀̇ φ)    σ oσ = addBox (raiseSteps φ σ oσ)
                        (Single.Fstep (¬̇ φ) σ oσ) (Single.Fstep-ord (¬̇ φ) σ oσ)
                        (gstep φ σ oσ)
```

<!--en-->
A bounded quantifier asks what its body asks, so the box of the body serves.
<!--zh-->
有界量词的要求就是其主体的要求，所以主体的盒即可。
<!--ja-->
有界量化子は本体が求めるものを求めるので、本体の `Box`{.Agda} で足りる。
<!--/-->

```agda
gstep (∀̇∈ t φ) σ oσ = gstep φ σ oσ
gstep (∃̇∈ t φ) σ oσ = gstep φ σ oσ
```

<!--en-->
## The ladder and the induction

Fix a formula `φ₀`{.Agda} whose constants lie below an ordinal `κ`{.Agda}, as the certificate `bdd`{.Agda} records. We build a ladder of ordinals that starts at the empty ordinal, and whose next rung is a box above the present one that contains `κ`{.Agda} and meets all the requirements of `φ₀`{.Agda}. By the previous chapter its union `Lad.top`{.Agda}, which we call `β`{.Agda}, is closed under witnesses for every formula whose step ordinal appears in the requirements. A structural induction on the subformulas of `φ₀`{.Agda} then shows that the unbounded quantifiers of `φ₀`{.Agda} over the whole universe agree with the quantifiers over `Lset β`{.Agda}.
<!--zh-->
## 梯子与归纳

固定公式 `φ₀`{.Agda}，它的常元都在序数 `κ`{.Agda} 之下，证书 `bdd`{.Agda} 记录这一点。我们构造一个序数梯子，它从空序数出发，下一级是高于当前一级的盒，含有 `κ`{.Agda} 并满足 `φ₀`{.Agda} 的全部要求。由上一章，它的并 `Lad.top`{.Agda} (记作 `β`{.Agda}) 对每个步骤序数出现在要求中的公式的见证封闭。随后对 `φ₀`{.Agda} 的子公式作结构归纳，说明 `φ₀`{.Agda} 中对整个宇宙的无界量词，与对 `Lset β`{.Agda} 的量词取值一致。
<!--ja-->
## 梯子と帰納法

論理式 `φ₀`{.Agda} を固定し、その定数はすべて順序数 `κ`{.Agda} の下にあるとする。証明書 `bdd`{.Agda} がこれを記録する。空の順序数から始まる順序数の梯子を作る。その次の段は、現在の段より上にあって `κ`{.Agda} を含み、`φ₀`{.Agda} のすべての要求を満たす `Box`{.Agda} である。前章により、その和集合 `Lad.top`{.Agda}、すなわち `β`{.Agda} は、一段が要求に現れるすべての論理式の証人について閉じている。続いて `φ₀`{.Agda} の部分論理式についての構造帰納法により、`φ₀`{.Agda} の宇宙全体にわたる非有界量化子が、`Lset β`{.Agda} にわたる量化子と一致することを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Mk {n : ℕ} (φ₀ : Formula S n) (κ : V♯) (oκ : IsOrd κ)
          (bdd : BoundedFo (ConstBelow κ) φ₀) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
The box for the next rung combines two things. It is the box of requirements of `φ₀`{.Agda} at the present rung `σ`{.Agda}, with `κ`{.Agda} added as a member, so the new ordinal contains `κ`{.Agda} and the step ordinals of all unbounded quantifiers of `φ₀`{.Agda}.
<!--zh-->
下一级的盒结合两件事。它是 `φ₀`{.Agda} 在当前一级 `σ`{.Agda} 处的要求之盒，再加入 `κ`{.Agda} 作为元素，所以新序数含有 `κ`{.Agda}，也含有 `φ₀`{.Agda} 的所有无界量词的步骤序数。
<!--ja-->
次の段の `Box`{.Agda} は二つのものを合わせる。現在の段 `σ`{.Agda} での `φ₀`{.Agda} の要求の `Box`{.Agda} に `κ`{.Agda} を要素として加えたものであり、新しい順序数は `κ`{.Agda} を含み、`φ₀`{.Agda} のすべての非有界量化子の一段も含む。
<!--/-->

```agda
  private
    jstep : (σ : V♯) (oσ : IsOrd σ) → Box σ (λ τ → (κ ∈ᵗ τ) × ContainsSteps φ₀ σ oσ τ)
    jstep σ oσ = addBox (raiseSteps φ₀ σ oσ) κ oκ (gstep φ₀ σ oσ)
```

<!--en-->
The ladder `Gₙ`{.Agda} is defined together with the proof `Gₙ-ord`{.Agda} that each of its ordinals is an ordinal.
<!--zh-->
梯子 `Gₙ`{.Agda} 与证明其每个序数确是序数的 `Gₙ-ord`{.Agda} 一起定义。
<!--ja-->
梯子 `Gₙ`{.Agda} は、その各順序数が順序数であることの証明 `Gₙ-ord`{.Agda} と同時に定義される。
<!--/-->

```agda
  Gₙ : ℕ → V♯
  Gₙ-ord : (N : ℕ) → IsOrd (Gₙ N)
```

<!--en-->
It starts at the empty ordinal. A later rung is the ordinal of the box `jstep`{.Agda} over the previous rung.
<!--zh-->
它从空序数开始。后面的一级是前一级之上盒 `jstep`{.Agda} 的序数。
<!--ja-->
空の順序数から始まる。後の段は、前の段の上の `Box`{.Agda} `jstep`{.Agda} の順序数である。
<!--/-->

```agda
  Gₙ 0           = ∅
  Gₙ (suc N)     = jstep (Gₙ N) (Gₙ-ord N) .fst
  Gₙ-ord 0       = ∅-ord
  Gₙ-ord (suc N) = jstep (Gₙ N) (Gₙ-ord N) .snd .fst
```

<!--en-->
Each rung belongs to the next, as the box requires.
<!--zh-->
每一级都属于下一级，这是盒的要求。
<!--ja-->
各段は次の段に属する。これは `Box`{.Agda} の要求である。
<!--/-->

```agda
  Gₙ-step : (N : ℕ) → Gₙ N ∈ᵗ Gₙ (suc N)
  Gₙ-step N = jstep (Gₙ N) (Gₙ-ord N) .snd .snd .fst
```

<!--en-->
This is a ladder in the sense of the previous construction, and `Lad`{.Agda} is the module of its consequences.
<!--zh-->
这是上一个构造意义下的梯子，`Lad`{.Agda} 是它的推论所在的模块。
<!--ja-->
これは前の構成の意味での梯子であり、`Lad`{.Agda} はその帰結のモジュールである。
<!--/-->

```agda
  module Lad = Ladder Gₙ Gₙ-ord Gₙ-step
```

<!--en-->
The [limit stage]{.term-ref #limit-stage} is `β`{.Agda}, the union of the ladder.
<!--zh-->
[极限层]{.term-ref #limit-stage}是 `β`{.Agda}，即梯子的并。
<!--ja-->
[極限段階]{.term-ref #limit-stage}は `β`{.Agda}、すなわち梯子の和集合である。
<!--/-->

```agda
  β : V♯
  β = Lad.top
```

<!--en-->
It is an ordinal by `Lad.top-ord`{.Agda}.
<!--zh-->
由 `Lad.top-ord`{.Agda} 它是序数。
<!--ja-->
`Lad.top-ord`{.Agda} により、それは順序数である。
<!--/-->

```agda
  oβ : IsOrd β
  oβ = Lad.top-ord
```

<!--en-->
The ordinal `κ`{.Agda} belongs to the first nonempty rung `Gₙ 1`{.Agda}, which belongs to `β`{.Agda}, so `κ`{.Agda} belongs to `β`{.Agda} by transitivity of `β`{.Agda}.
<!--zh-->
序数 `κ`{.Agda} 属于第一个非空的一级 `Gₙ 1`{.Agda}，后者属于 `β`{.Agda}，所以由 `β`{.Agda} 的传递性，`κ`{.Agda} 属于 `β`{.Agda}。
<!--ja-->
順序数 `κ`{.Agda} は最初の空でない段 `Gₙ 1`{.Agda} に属し、それは `β`{.Agda} に属するので、`β`{.Agda} の推移性により `κ`{.Agda} は `β`{.Agda} に属する。
<!--/-->

```agda
  κ∈β : κ ∈ᵗ β
  κ∈β = oβ .fst {x = Gₙ 1} {y = κ} (jstep ∅ ∅-ord .snd .snd .snd .fst) (Lad.G∈top 1)
```

<!--en-->
At every rung, the next rung meets all the requirements of `φ₀`{.Agda}.
<!--zh-->
在每一级处，下一级满足 `φ₀`{.Agda} 的全部要求。
<!--ja-->
どの段でも、次の段は `φ₀`{.Agda} のすべての要求を満たす。
<!--/-->

```agda
  containsStepsAt : (N : ℕ) → ContainsSteps φ₀ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N))
  containsStepsAt N = jstep (Gₙ N) (Gₙ-ord N) .snd .snd .snd .snd
```

<!--en-->
**Lemma** (`closureOf`{.Agda}) If the step ordinal of `ψ`{.Agda} at every rung belongs to the next rung, then the [limit stage]{.term-ref #limit-stage} `β`{.Agda} is closed under witnesses for `ψ`{.Agda}.
<!--zh-->
**引理** (`closureOf`{.Agda}) 若 `ψ`{.Agda} 在每一级处的步骤序数都属于下一级，则[极限层]{.term-ref #limit-stage} `β`{.Agda} 对 `ψ`{.Agda} 的见证封闭。
<!--ja-->
**補題** (`closureOf`{.Agda}) すべての段で `ψ`{.Agda} の一段が次の段に属するなら、[極限段階]{.term-ref #limit-stage} `β`{.Agda} は `ψ`{.Agda} の証人について閉じている。
<!--/-->

```agda
  private
    closureOf : {k : ℕ} (ψ : Formula S (suc k))
              → ((N : ℕ) → Single.Fstep ψ (Gₙ N) (Gₙ-ord N) ∈ᵗ Gₙ (suc N))
              → ClosedFor β ψ
```

<!--en-->
**Proof** The lemma `Lad.closure`{.Agda} for ladders needs the answering stage of every environment drawn from a rung to belong to the next rung. That stage belongs to the step ordinal by `Single.pickLand`{.Agda}, and the step ordinal belongs to the next rung by hypothesis, so transitivity of the next rung gives the claim.
<!--zh-->
**证明** 梯子的引理 `Lad.closure`{.Agda} 需要：取自某一级的每个环境的应答[层]{.term-ref #stage}都属于下一级。由 `Single.pickLand`{.Agda}，这个[层]{.term-ref #stage}属于步骤序数，而由假设步骤序数属于下一级，所以由下一级的传递性得到结论。
<!--ja-->
**証明** 梯子についての補題 `Lad.closure`{.Agda} は、ある段から取った各環境の応答段階が次の段に属することを要求する。その段階は `Single.pickLand`{.Agda} により一段に属し、仮定により一段は次の段に属するので、次の段の推移性が主張を与える。
<!--/-->

```agda
    closureOf ψ lands = Lad.closure ψ
      (λ N ms → Gₙ-ord (suc N) .fst
                  {x = Single.Fstep ψ (Gₙ N) (Gₙ-ord N)}
                  {y = pickStage ψ (LsetEnv (Gₙ N) (Gₙ-ord N) ms)}
                  (Single.pickLand ψ (Gₙ N) (Gₙ-ord N) ms) (lands N))
```

<!--en-->
We open the relativization to `Lset β`{.Agda} for this `β`{.Agda}.
<!--zh-->
我们为这个 `β`{.Agda} 打开对 `Lset β`{.Agda} 的相对化。
<!--ja-->
この `β`{.Agda} について、`Lset β`{.Agda} への相対化を開く。
<!--/-->

```agda
  open Cor β oβ using ( _⊨ᴬ_; relativize-correct )
```

<!--en-->
A member of a member of `Lset β`{.Agda} belongs to `Lset β`{.Agda}, by the transitivity of stages.
<!--zh-->
`Lset β`{.Agda} 的元素的元素属于 `Lset β`{.Agda}，这由[层]{.term-ref #stage}的传递性给出。
<!--ja-->
`Lset β`{.Agda} の要素の要素は `Lset β`{.Agda} に属する。これは段階の推移性による。
<!--/-->

```agda
  private
    transβ : {x y : V♯} → x ∈ᵗ y → y ∈ᵗ Lset β → x ∈ᵗ Lset β
    transβ = Lset-trans β
```

<!--en-->
**Lemma** (`lookupInLayer`{.Agda}) Every entry of an environment below `β`{.Agda} belongs to `Lset β`{.Agda}. The proof reads the entry off the structure of the environment.
<!--zh-->
**引理** (`lookupInLayer`{.Agda}) 在 `β`{.Agda} 之下的环境的每个分量都属于 `Lset β`{.Agda}。证明从环境的结构中读出该分量。
<!--ja-->
**補題** (`lookupInLayer`{.Agda}) `β`{.Agda} の下にある環境のすべての成分は `Lset β`{.Agda} に属する。証明は環境の構造から成分を読み取る。
<!--/-->

```agda
    lookupInLayer : ∀ {m} (i : Fin m) (γ : Vec S m) → EnvBelow β γ
                  → (lookup i γ) .fst ∈ᵗ Lset β
    lookupInLayer zero    (a ∷ γ) (ha , _)  = ha
    lookupInLayer (suc i) (a ∷ γ) (_  , hγ) = lookupInLayer i γ hγ
```

<!--en-->
**Lemma** (`tmInLayer`{.Agda}) The value of a term whose constants lie below `β`{.Agda}, at an environment below `β`{.Agda}, belongs to `Lset β`{.Agda}. A constant lies there by the certificate, and a variable by `lookupInLayer`{.Agda}.
<!--zh-->
**引理** (`tmInLayer`{.Agda}) 常元都在 `β`{.Agda} 之下的词项，在 `β`{.Agda} 之下的环境处的取值属于 `Lset β`{.Agda}。常元由证书属于它，变元则由 `lookupInLayer`{.Agda} 属于它。
<!--ja-->
**補題** (`tmInLayer`{.Agda}) 定数がすべて `β`{.Agda} の下にある項の、`β`{.Agda} の下にある環境での値は、`Lset β`{.Agda} に属する。定数は証明書により、変数は `lookupInLayer`{.Agda} により属する。
<!--/-->

```agda
    tmInLayer : ∀ {m} (t : Term S m) (γ : Vec S m) → EnvBelow β γ
              → BoundedTm (ConstBelow β) t → (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tmInLayer (con c) γ _  h = h
    tmInLayer (var i) γ bγ _ = lookupInLayer i γ bγ
```

<!--en-->
**Lemma** (`reflectFo`{.Agda}) Let `χ`{.Agda} be a formula whose constants lie below `β`{.Agda} and whose requirements are met at every rung. For every environment `γ`{.Agda} below `β`{.Agda}, satisfaction of `χ`{.Agda} in the constructible universe equals the reading of `χ`{.Agda} in which unbounded quantifiers range over `Lset β`{.Agda}.
<!--zh-->
**引理** (`reflectFo`{.Agda}) 设 `χ`{.Agda} 是常元都在 `β`{.Agda} 之下、并在每一级处满足其要求的公式。对 `β`{.Agda} 之下的每个环境 `γ`{.Agda}，`χ`{.Agda} 在可构造宇宙中的满足，等于 `χ`{.Agda} 的这样一种读法：其中无界量词的范围是 `Lset β`{.Agda}。
<!--ja-->
**補題** (`reflectFo`{.Agda}) `χ`{.Agda} を、定数がすべて `β`{.Agda} の下にあり、要求がすべての段で満たされる論理式とする。`β`{.Agda} の下にあるすべての環境 `γ`{.Agda} について、`χ`{.Agda} の構成可能宇宙での充足は、非有界量化子が `Lset β`{.Agda} にわたる `χ`{.Agda} の読み方に等しい。
<!--/-->

```agda
  reflectFo : ∀ {m} (χ : Formula S m)
            → ((N : ℕ) → ContainsSteps χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
            → BoundedFo (ConstBelow β) χ
            → (γ : Vec S m) → EnvBelow β γ → (γ ⊨ χ) ≡ (γ ⊨ᴬ χ)
```

<!--en-->
**Lemma** (`reflect∃`{.Agda}) For an existential quantifier whose body satisfies the induction hypothesis and for which `β`{.Agda} is closed under witnesses, the two readings agree.
<!--zh-->
**引理** (`reflect∃`{.Agda}) 对存在量词，若其主体满足归纳假设，且 `β`{.Agda} 对它的见证封闭，则两种读法一致。
<!--ja-->
**補題** (`reflect∃`{.Agda}) 存在量化子について、その本体が帰納法の仮定を満たし、`β`{.Agda} が証人について閉じているなら、二つの読み方は一致する。
<!--/-->

```agda
  private
    reflect∃ : ∀ {m} (χ : Formula S (suc m)) → ClosedFor β χ
             → ((N : ℕ) → ContainsSteps χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
             → BoundedFo (ConstBelow β) χ
             → (γ : Vec S m) → EnvBelow β γ → (γ ⊨ (∃̇ χ)) ≡ (γ ⊨ᴬ (∃̇ χ))
```

<!--en-->
**Proof** The equality of the two truth values is two implications, by `Ω♯⁺≡`{.Agda}.
<!--zh-->
**证明** 由 `Ω♯⁺≡`{.Agda}，两个真值的相等是两个蕴涵。
<!--ja-->
**証明** `Ω♯⁺≡`{.Agda} により、二つの真理値の等式は二つの含意である。
<!--/-->

```agda
    reflect∃ χ cl an bd γ bγ = Ω♯⁺≡ fwd bwd
      where
```

<!--en-->
For the forward direction, suppose that a witness exists in the constructible universe. Closedness of `β`{.Agda} places a witness `t`{.Agda} in `Lset β`{.Agda}, so `t ∷ γ`{.Agda} is below `β`{.Agda}, and the induction hypothesis converts the satisfaction of the body at `t ∷ γ`{.Agda} into the restricted reading. This is done under `map♯`{.Agda}.
<!--zh-->
正向：设可构造宇宙中存在见证。`β`{.Agda} 的封闭性在 `Lset β`{.Agda} 中给出见证 `t`{.Agda}，所以 `t ∷ γ`{.Agda} 在 `β`{.Agda} 之下，归纳假设把主体在 `t ∷ γ`{.Agda} 处的满足换成受限的读法。这在 `map♯`{.Agda} 之下进行。
<!--ja-->
順方向では、構成可能宇宙に証人が存在するとする。`β`{.Agda} が閉じていることから `Lset β`{.Agda} の中に証人 `t`{.Agda} が得られ、`t ∷ γ`{.Agda} は `β`{.Agda} の下にあるので、帰納法の仮定が本体の `t ∷ γ`{.Agda} での充足を制限した読み方に変える。これは `map♯`{.Agda} の下で行う。
<!--/-->

```agda
      fwd : ⟨ γ ⊨ (∃̇ χ) ⟩♯ → ⟨ γ ⊨ᴬ (∃̇ χ) ⟩♯
      fwd ex = map♯
        (λ t → t .fst , (t .snd .fst
             , subst ⟨_⟩♯ (reflectFo χ an bd (t .fst ∷ γ) (t .snd .fst , bγ)) (t .snd .snd)))
        (cl γ bγ ex)
```

<!--en-->
For the backward direction, a witness in `Lset β`{.Agda} for the restricted reading satisfies the body in the constructible universe, by the induction hypothesis in the other direction. The membership in `Lset β`{.Agda} is forgotten.
<!--zh-->
反向：受限读法在 `Lset β`{.Agda} 中的见证，由归纳假设的另一方向，在可构造宇宙中满足主体。属于 `Lset β`{.Agda} 这一点被忘掉。
<!--ja-->
逆方向では、制限した読み方での `Lset β`{.Agda} の中の証人は、帰納法の仮定の逆向きにより、構成可能宇宙で本体を満たす。`Lset β`{.Agda} への所属は忘れられる。
<!--/-->

```agda
      bwd : ⟨ γ ⊨ᴬ (∃̇ χ) ⟩♯ → ⟨ γ ⊨ (∃̇ χ) ⟩♯
      bwd = map♯
        (λ t → t .fst
             , subst ⟨_⟩♯ (sym (reflectFo χ an bd (t .fst ∷ γ) (t .snd .fst , bγ))) (t .snd .snd))
```

<!--en-->
**Lemma** (`reflect∀`{.Agda}) For a universal quantifier whose body satisfies the induction hypothesis, and for which `β`{.Agda} is closed under witnesses for the negated body, the two readings agree.
<!--zh-->
**引理** (`reflect∀`{.Agda}) 对全称量词，若其主体满足归纳假设，且 `β`{.Agda} 对否定主体的见证封闭，则两种读法一致。
<!--ja-->
**補題** (`reflect∀`{.Agda}) 全称量化子について、その本体が帰納法の仮定を満たし、`β`{.Agda} が否定した本体の証人について閉じているなら、二つの読み方は一致する。
<!--/-->

```agda
    reflect∀ : ∀ {m} (χ : Formula S (suc m)) → ClosedFor β (¬̇ χ)
             → ((N : ℕ) → ContainsSteps χ (Gₙ N) (Gₙ-ord N) (Gₙ (suc N)))
             → BoundedFo (ConstBelow β) χ
             → (γ : Vec S m) → EnvBelow β γ → (γ ⊨ (∀̇ χ)) ≡ (γ ⊨ᴬ (∀̇ χ))
```

<!--en-->
**Proof** The equality is again two implications, by `Ω♯⁺≡`{.Agda}.
<!--zh-->
**证明** 这个相等同样是两个蕴涵，由 `Ω♯⁺≡`{.Agda} 得到。
<!--ja-->
**証明** この等式もまた `Ω♯⁺≡`{.Agda} により二つの含意である。
<!--/-->

```agda
    reflect∀ χ cl an bd γ bγ = Ω♯⁺≡ fwd bwd
      where
```

<!--en-->
For the forward direction, a universal statement holds in particular for the elements `x`{.Agda} of `Lset β`{.Agda}, and the induction hypothesis converts each instance.
<!--zh-->
正向：全称陈述对 `Lset β`{.Agda} 的元素 `x`{.Agda} 当然成立，归纳假设转换每个实例。
<!--ja-->
順方向では、全称の主張は特に `Lset β`{.Agda} の要素 `x`{.Agda} について成り立ち、帰納法の仮定が各事例を変換する。
<!--/-->

```agda
      fwd : ⟨ γ ⊨ (∀̇ χ) ⟩♯ → ⟨ γ ⊨ᴬ (∀̇ χ) ⟩♯
      fwd h x x∈A = subst ⟨_⟩♯ (reflectFo χ an bd (x ∷ γ) (x∈A , bγ)) (h x)
```

<!--en-->
For the backward direction, let the restricted statement hold and let `x`{.Agda} be any constructible set. The satisfaction of the body at `x`{.Agda} is a null proposition at level `ℓ-suc ℓ`{.Agda}. Null resizing `nr`{.Agda} gives it a small copy, and a null proposition with a small copy is stable by `null→stableˢ`{.Agda}, so it suffices to refute its negation.
<!--zh-->
反向：设受限的陈述成立，并设 `x`{.Agda} 是任意可构造集合。主体在 `x`{.Agda} 处的满足是等级 `ℓ-suc ℓ`{.Agda} 上的零化命题。零化命题降级 `nr`{.Agda} 给它一个小副本，而有小副本的零化命题由 `null→stableˢ`{.Agda} 是稳定的，所以只需反驳它的否定。
<!--ja-->
逆方向では、制限した主張が成り立つとし、`x`{.Agda} を任意の構成可能集合とする。本体の `x`{.Agda} での充足はレベル `ℓ-suc ℓ`{.Agda} の零化命題である。零化命題リサイズ `nr`{.Agda} がその小さな複製を与え、小さな複製をもつ零化命題は `null→stableˢ`{.Agda} により安定なので、その否定が矛盾することを示せば足りる。
<!--/-->

```agda
      bwd : ⟨ γ ⊨ᴬ (∀̇ χ) ⟩♯ → ⟨ γ ⊨ (∀̇ χ) ⟩♯
      bwd H x = null→stableˢ (((x ∷ γ) ⊨ χ) .fst) (nr (((x ∷ γ) ⊨ χ) .fst) (((x ∷ γ) ⊨ χ) .snd))
                              (((x ∷ γ) ⊨ χ) .snd) λ nsat →
```

<!--en-->
Suppose the body fails at `x`{.Agda}, as `nsat`{.Agda} says. Then a witness for the negated body exists, so by closedness of `β`{.Agda} there is a witness `q`{.Agda} in `Lset β`{.Agda} where the body fails. The empty type is a null proposition, so `rec♯`{.Agda} eliminates this sheaf existential with `collide`{.Agda}, defined below.
<!--zh-->
设主体在 `x`{.Agda} 处不成立，如 `nsat`{.Agda} 所说。那么否定主体有见证，于是由 `β`{.Agda} 的封闭性，在 `Lset β`{.Agda} 中有见证 `q`{.Agda}，主体在 `q`{.Agda} 处不成立。空类型是零化命题，所以 `rec♯`{.Agda} 借助下面定义的 `collide`{.Agda} 消去这个层化存在量化。
<!--ja-->
`nsat`{.Agda} が述べるように、本体が `x`{.Agda} で成り立たないとする。すると否定した本体に証人が存在するので、`β`{.Agda} が閉じていることから、`Lset β`{.Agda} の中に本体が成り立たない証人 `q`{.Agda} がある。空型は零化命題なので、`rec♯`{.Agda} が下で定義する `collide`{.Agda} によりこの層化存在量化を除去する。
<!--/-->

```agda
        rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) collide
          (cl γ bγ ∣ x , (λ sat → lift (nsat sat)) ∣♯) .lower
        where
```

<!--en-->
This is the contradiction. The restricted statement holds at `q`{.Agda} and, by the induction hypothesis, so does the body in the constructible universe, which refutes the failure of the body at `q`{.Agda}. Falsity is a null proposition, so `rec♯`{.Agda} can eliminate the existence of the witness into it, and the contradiction is complete.
<!--zh-->
矛盾由此得到。受限的陈述在 `q`{.Agda} 处成立，由归纳假设，主体在可构造宇宙中也在 `q`{.Agda} 处成立，这反驳了主体在 `q`{.Agda} 处不成立。伪是零化命题，所以 `rec♯`{.Agda} 可以把见证的存在消去到其中，矛盾即告完成。
<!--ja-->
ここで矛盾が得られる。制限した主張は `q`{.Agda} で成り立ち、帰納法の仮定により、構成可能宇宙でも本体は `q`{.Agda} で成り立つ。これは本体が `q`{.Agda} で成り立たないことに反する。偽は零化命題なので、`rec♯`{.Agda} が証人の存在をそこへ除去でき、矛盾が完成する。
<!--/-->

```agda
        collide : Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset β) × ⟨ (q ∷ γ) ⊨ (¬̇ χ) ⟩♯) → ⟨ ⊥ {ℓ-zero} ⟩
        collide (q , (fq∈ , refute)) = lift (lower (refute (subst ⟨_⟩♯
          (sym (reflectFo χ an bd (q ∷ γ) (fq∈ , bγ))) (H q fq∈))))
```

<!--en-->
We now prove `reflectFo`{.Agda} by recursion on `χ`{.Agda}. For atoms, the two readings are computed by the same clauses, so the equality is `refl`{.Agda}.
<!--zh-->
现在对 `χ`{.Agda} 递归证明 `reflectFo`{.Agda}。对原子公式，两种读法由同样的子句计算，所以相等就是 `refl`{.Agda}。
<!--ja-->
`reflectFo`{.Agda} を `χ`{.Agda} についての再帰で示す。原子論理式では、二つの読み方は同じ節で計算されるので、等式は `refl`{.Agda} である。
<!--/-->

```agda
  reflectFo (t ∈̇ u)  an bd γ bγ = refl
  reflectFo (t ≐ u)  an bd γ bγ = refl
```

<!--en-->
For a conjunction, the two components of the requirements and of the certificate go to the two parts, and `cong₂`{.Agda} combines the equalities of the parts.
<!--zh-->
对合取，要求与证书的两个分量分别送往两部分，`cong₂`{.Agda} 把两部分的等式合在一起。
<!--ja-->
連言では、要求と証明書の二つの成分がそれぞれ二つの部分に渡り、`cong₂`{.Agda} が部分の等式を合わせる。
<!--/-->

```agda
  reflectFo (χ ∧̇ ψ)  an bd γ bγ =
    cong₂ _∧̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
```

<!--en-->
A disjunction is handled in the same way.
<!--zh-->
析取同样处理。
<!--ja-->
論理和も同様に扱う。
<!--/-->

```agda
  reflectFo (χ ∨̇ ψ)  an bd γ bγ =
    cong₂ _∨̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
```

<!--en-->
So is an implication.
<!--zh-->
蕴涵也一样。
<!--ja-->
含意も同じである。
<!--/-->

```agda
  reflectFo (χ ⇒̇ ψ)  an bd γ bγ =
    cong₂ _⇒̃_ (reflectFo χ (λ N → an N .fst) (bd .fst) γ bγ)
              (reflectFo ψ (λ N → an N .snd) (bd .snd) γ bγ)
```

<!--en-->
Falsity is `refl`{.Agda}.
<!--zh-->
伪式是 `refl`{.Agda}。
<!--ja-->
偽は `refl`{.Agda} である。
<!--/-->

```agda
  reflectFo ⊥̇        an bd γ bγ = refl
```

<!--en-->
An existential quantifier is `reflect∃`{.Agda}, with closedness from `closureOf`{.Agda}, given that the step ordinal of the body is met at every rung by the first component of the requirements.
<!--zh-->
存在量词是 `reflect∃`{.Agda}，其封闭性来自 `closureOf`{.Agda}，因为要求的第一分量保证了主体的步骤序数在每一级处都被满足。
<!--ja-->
存在量化子は `reflect∃`{.Agda} であり、閉性は `closureOf`{.Agda} から得られる。要求の第一成分が、本体の一段がすべての段で満たされることを保証する。
<!--/-->

```agda
  reflectFo (∃̇ χ)    an bd γ bγ =
    reflect∃ χ (closureOf χ (λ N → an N .fst)) (λ N → an N .snd) bd γ bγ
```

<!--en-->
A universal quantifier is `reflect∀`{.Agda}, with closedness for the negated body from `closureOf`{.Agda}.
<!--zh-->
全称量词是 `reflect∀`{.Agda}，对否定主体的封闭性来自 `closureOf`{.Agda}。
<!--ja-->
全称量化子は `reflect∀`{.Agda} であり、否定した本体についての閉性は `closureOf`{.Agda} から得られる。
<!--/-->

```agda
  reflectFo (∀̇ χ)    an bd γ bγ =
    reflect∀ χ (closureOf (¬̇ χ) (λ N → an N .fst)) (λ N → an N .snd) bd γ bγ
```

<!--en-->
A bounded universal quantifier needs no closedness.
<!--zh-->
有界全称量词不需要封闭性。
<!--ja-->
有界な全称量化子には閉性が要らない。
<!--/-->

```agda
  reflectFo (∀̇∈ t χ) an bd γ bγ = Ω♯⁺≡ fwd bwd
    where
```

<!--en-->
The bounding term `t`{.Agda} has its value in `Lset β`{.Agda}, by `tmInLayer`{.Agda} and the certificate of the term.
<!--zh-->
界定词项 `t`{.Agda} 的取值属于 `Lset β`{.Agda}，这由 `tmInLayer`{.Agda} 与词项的证书给出。
<!--ja-->
界の項 `t`{.Agda} の値は、`tmInLayer`{.Agda} と項の証明書により `Lset β`{.Agda} に属する。
<!--/-->

```agda
    tInβ : (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tInβ = tmInLayer t γ bγ (bd .fst)
```

<!--en-->
For the forward direction, every member `x`{.Agda} of that value is in `Lset β`{.Agda} by `transβ`{.Agda}, so `x ∷ γ`{.Agda} is below `β`{.Agda} and the induction hypothesis converts the instance of the hypothesis at `x`{.Agda}.
<!--zh-->
正向：该取值的每个元素 `x`{.Agda} 由 `transβ`{.Agda} 属于 `Lset β`{.Agda}，所以 `x ∷ γ`{.Agda} 在 `β`{.Agda} 之下，归纳假设转换假设在 `x`{.Agda} 处的实例。
<!--ja-->
順方向では、その値の各要素 `x`{.Agda} は `transβ`{.Agda} により `Lset β`{.Agda} に属するので、`x ∷ γ`{.Agda} は `β`{.Agda} の下にあり、帰納法の仮定が仮定の `x`{.Agda} での事例を変換する。
<!--/-->

```agda
    fwd : ⟨ γ ⊨ (∀̇∈ t χ) ⟩♯ → ⟨ γ ⊨ᴬ (∀̇∈ t χ) ⟩♯
    fwd h x x∈t = subst ⟨_⟩♯
      (reflectFo χ an (bd .snd) (x ∷ γ) (transβ x∈t tInβ , bγ)) (h x x∈t)
```

<!--en-->
The backward direction is the same with the equality reversed.
<!--zh-->
反向相同，只是把等式反过来。
<!--ja-->
逆方向は等式を逆にしただけで同じである。
<!--/-->

```agda
    bwd : ⟨ γ ⊨ᴬ (∀̇∈ t χ) ⟩♯ → ⟨ γ ⊨ (∀̇∈ t χ) ⟩♯
    bwd h x x∈t = subst ⟨_⟩♯
      (sym (reflectFo χ an (bd .snd) (x ∷ γ) (transβ x∈t tInβ , bγ))) (h x x∈t)
```

<!--en-->
A bounded existential quantifier is handled symmetrically.
<!--zh-->
有界存在量词对称地处理。
<!--ja-->
有界な存在量化子は対称的に扱う。
<!--/-->

```agda
  reflectFo (∃̇∈ t χ) an bd γ bγ = Ω♯⁺≡ fwd bwd
    where
```

<!--en-->
As before, the value of the bounding term lies in `Lset β`{.Agda}.
<!--zh-->
与前面一样，界定词项的取值属于 `Lset β`{.Agda}。
<!--ja-->
先ほどと同様に、界の項の値は `Lset β`{.Agda} に属する。
<!--/-->

```agda
    tInβ : (⟦ t ⟧ γ) .fst ∈ᵗ Lset β
    tInβ = tmInLayer t γ bγ (bd .fst)
```

<!--en-->
A witness `u`{.Agda} in the bound is in `Lset β`{.Agda} by `transβ`{.Agda}, and the induction hypothesis converts the satisfaction of the body at `u ∷ γ`{.Agda}. This is done under `map♯`{.Agda}.
<!--zh-->
界中的见证 `u`{.Agda} 由 `transβ`{.Agda} 属于 `Lset β`{.Agda}，归纳假设转换主体在 `u ∷ γ`{.Agda} 处的满足。这在 `map♯`{.Agda} 之下进行。
<!--ja-->
界の中の証人 `u`{.Agda} は `transβ`{.Agda} により `Lset β`{.Agda} に属し、帰納法の仮定が本体の `u ∷ γ`{.Agda} での充足を変換する。これは `map♯`{.Agda} の下で行う。
<!--/-->

```agda
    fwd : ⟨ γ ⊨ (∃̇∈ t χ) ⟩♯ → ⟨ γ ⊨ᴬ (∃̇∈ t χ) ⟩♯
    fwd = map♯ (λ u → u .fst , (u .snd .fst , subst ⟨_⟩♯
      (reflectFo χ an (bd .snd) (u .fst ∷ γ) (transβ (u .snd .fst) tInβ , bγ)) (u .snd .snd)))
```

<!--en-->
The backward direction is the same with the equality reversed.
<!--zh-->
反向相同，只是把等式反过来。
<!--ja-->
逆方向は等式を逆にしただけで同じである。
<!--/-->

```agda
    bwd : ⟨ γ ⊨ᴬ (∃̇∈ t χ) ⟩♯ → ⟨ γ ⊨ (∃̇∈ t χ) ⟩♯
    bwd = map♯ (λ u → u .fst , (u .snd .fst , subst ⟨_⟩♯
      (sym (reflectFo χ an (bd .snd) (u .fst ∷ γ) (transβ (u .snd .fst) tInβ , bγ))) (u .snd .snd)))
```

<!--en-->
**Lemma** (`reflectRel`{.Agda}) For every environment `γ`{.Agda} below `β`{.Agda}, the satisfaction of `φ₀`{.Agda} equals the satisfaction of its relativization to `Lset β`{.Agda}. We apply `reflectFo`{.Agda} to `φ₀`{.Agda}, with the requirements met by `containsStepsAt`{.Agda} and the certificate `bdd`{.Agda} lifted to `β`{.Agda} through `κ ∈ᵗ β`{.Agda}. The relativization theorem then identifies the restricted reading with the satisfaction of the relativized formula.
<!--zh-->
**引理** (`reflectRel`{.Agda}) 对 `β`{.Agda} 之下的每个环境 `γ`{.Agda}，`φ₀`{.Agda} 的满足等于它相对化到 `Lset β`{.Agda} 后的满足。我们把 `reflectFo`{.Agda} 应用于 `φ₀`{.Agda}，要求由 `containsStepsAt`{.Agda} 满足，证书 `bdd`{.Agda} 经 `κ ∈ᵗ β`{.Agda} 提升到 `β`{.Agda}。再由相对化定理，受限读法等同于相对化后公式的满足。
<!--ja-->
**補題** (`reflectRel`{.Agda}) `β`{.Agda} の下にあるすべての環境 `γ`{.Agda} について、`φ₀`{.Agda} の充足は、それを `Lset β`{.Agda} へ相対化したものの充足に等しい。`reflectFo`{.Agda} を `φ₀`{.Agda} に適用し、要求は `containsStepsAt`{.Agda} で満たし、証明書 `bdd`{.Agda} は `κ ∈ᵗ β`{.Agda} を通して `β`{.Agda} へ引き上げる。すると相対化定理が、制限した読み方を相対化した論理式の充足と同一視する。
<!--/-->

```agda
  reflectRel : (γ : Vec S n) → EnvBelow β γ
             → (γ ⊨ φ₀) ≡ (γ ⊨ relativize (LsetS β oβ) φ₀)
  reflectRel γ bγ =
    reflectFo φ₀ containsStepsAt (liftFoTo κ∈β φ₀ bdd) γ bγ
    ∙ sym (relativize-correct φ₀ γ)
```

</div>
</details>

<!--en-->
## Reflection for a formula

The construction so far fixed a bound `κ`{.Agda} for the constants of the formula. It remains to choose this bound and to start the ladder above a given ordinal `δ`{.Agda}.

**Theorem** (`mkReflect`{.Agda}) For every formula `φ`{.Agda} and ordinal `δ`{.Agda} there is an ordinal `β`{.Agda} with `δ ∈ᵗ β`{.Agda} such that, for every environment `γ`{.Agda} below `β`{.Agda}, the formula `φ`{.Agda} holds in the constructible universe exactly when its relativization to `Lset β`{.Agda} holds.
<!--zh-->
## 公式的反射

到此为止，构造固定了公式常元的界 `κ`{.Agda}。剩下要选取这个界，并让梯子从给定序数 `δ`{.Agda} 之上开始。

**定理** (`mkReflect`{.Agda}) 对每个公式 `φ`{.Agda} 与序数 `δ`{.Agda}，存在序数 `β`{.Agda} 满足 `δ ∈ᵗ β`{.Agda}，使得对 `β`{.Agda} 之下的每个环境 `γ`{.Agda}，公式 `φ`{.Agda} 在可构造宇宙中成立，当且仅当它相对化到 `Lset β`{.Agda} 后成立。
<!--ja-->
## 論理式の反映

ここまでの構成は、論理式の定数の上界 `κ`{.Agda} を固定していた。この上界を選び、与えられた順序数 `δ`{.Agda} の上から梯子を始めることが残っている。

**定理** (`mkReflect`{.Agda}) 任意の論理式 `φ`{.Agda} と順序数 `δ`{.Agda} に対して、`δ ∈ᵗ β`{.Agda} を満たす順序数 `β`{.Agda} が存在し、`β`{.Agda} の下にあるすべての環境 `γ`{.Agda} について、`φ`{.Agda} が構成可能宇宙で成り立つことは、それを `Lset β`{.Agda} へ相対化したものが成り立つことと同値になる。
<!--/-->

```agda
opaque
  mkReflect : ∀ {n} (φ : Formula S n) (δ : V♯) → IsOrd δ
            → Σ[ β ∶ V♯ ] Σ[ oβ ∶ IsOrd β ]
                ((δ ∈ᵗ β)
```

<!--en-->
The first component places `β`{.Agda} above `δ`{.Agda}, so the reflecting ordinals are unbounded. The second is the reflection equation itself, an equation of null propositions for every environment below `β`{.Agda}.
<!--zh-->
第一个分量把 `β`{.Agda} 置于 `δ`{.Agda} 之上，所以反射序数是无界的。第二个分量就是反射等式本身，它是对 `β`{.Agda} 之下每个环境成立的零化命题之间的等式。
<!--ja-->
第一の成分は `β`{.Agda} を `δ`{.Agda} より上に置くので、反映する順序数は非有界である。第二の成分は反映の等式そのもので、`β`{.Agda} の下にあるすべての環境についての零化命題の等式である。
<!--/-->

```agda
                 × ((γ : Vec S n) → EnvBelow β γ
                    → (γ ⊨ φ) ≡ (γ ⊨ relativize (LsetS β oβ) φ)))
```

<!--en-->
**Proof** We bound the constants of `φ`{.Agda} below an ordinal `κ`{.Agda} that is also above `δ`{.Agda}, run the ladder construction at `κ`{.Agda}, and take its limit. The local definitions give `κ`{.Agda} and the module instance.
<!--zh-->
**证明** 我们把 `φ`{.Agda} 的常元界定在序数 `κ`{.Agda} 之下，并且 `κ`{.Agda} 也高于 `δ`{.Agda}，在 `κ`{.Agda} 处运行梯子的构造，取它的极限。下面的局部定义给出 `κ`{.Agda} 与模块的实例。
<!--ja-->
**証明** `φ`{.Agda} の定数を、`δ`{.Agda} の上にもある順序数 `κ`{.Agda} の下に抑え、`κ`{.Agda} で梯子の構成を実行し、その極限を取る。以下の局所定義が `κ`{.Agda} とモジュールの実例を与える。
<!--/-->

```agda
  mkReflect φ δ oδ = M.β , (M.oβ , (δ∈β , M.reflectRel))
    where
```

<!--en-->
The constants of `φ`{.Agda} lie below the stage index that `mkBoundedFo`{.Agda} returns.
<!--zh-->
`φ`{.Agda} 的常元都在 `mkBoundedFo`{.Agda} 返回的层索引之下。
<!--ja-->
`φ`{.Agda} の定数は、`mkBoundedFo`{.Agda} が返す段階の添字の下にある。
<!--/-->

```agda
    bdd : Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (ConstBelow σ) φ)
    bdd = mkBoundedFo φ
```

<!--en-->
The operation `bound2`{.Agda} gives an ordinal `κ`{.Agda} that has both this stage index and `δ`{.Agda} as members.
<!--zh-->
操作 `bound2`{.Agda} 给出序数 `κ`{.Agda}，它以这个层索引与 `δ`{.Agda} 为元素。
<!--ja-->
操作 `bound2`{.Agda} は、この段階の添字と `δ`{.Agda} の両方を要素とする順序数 `κ`{.Agda} を与える。
<!--/-->

```agda
    b : Σ[ τ ∶ V♯ ] (IsOrd τ × (bdd .fst ∈ᵗ τ) × (δ ∈ᵗ τ))
    b = bound2 (bdd .fst) δ (bdd .snd .fst) oδ
```

<!--en-->
The module `Mk`{.Agda} is applied to `φ`{.Agda} and `κ`{.Agda}. The certificate of the constants is lifted from the first stage index to `κ`{.Agda} by `liftFoTo`{.Agda}.
<!--zh-->
模块 `Mk`{.Agda} 应用于 `φ`{.Agda} 与 `κ`{.Agda}。常元的证书由 `liftFoTo`{.Agda} 从第一个层索引提升到 `κ`{.Agda}。
<!--ja-->
モジュール `Mk`{.Agda} を `φ`{.Agda} と `κ`{.Agda} に適用する。定数の証明書は `liftFoTo`{.Agda} により最初の段階の添字から `κ`{.Agda} へ引き上げられる。
<!--/-->

```agda
    module M = Mk φ (b .fst) (b .snd .fst)
                  (liftFoTo (b .snd .snd .fst) φ (bdd .snd .snd))
```

<!--en-->
The ordinal `δ`{.Agda} belongs to `κ`{.Agda}, and `κ`{.Agda} belongs to the limit `β`{.Agda}, so `δ`{.Agda} belongs to `β`{.Agda} by transitivity.
<!--zh-->
序数 `δ`{.Agda} 属于 `κ`{.Agda}，而 `κ`{.Agda} 属于极限 `β`{.Agda}，所以由传递性 `δ`{.Agda} 属于 `β`{.Agda}。
<!--ja-->
順序数 `δ`{.Agda} は `κ`{.Agda} に属し、`κ`{.Agda} は極限 `β`{.Agda} に属するので、推移性により `δ`{.Agda} は `β`{.Agda} に属する。
<!--/-->

```agda
    δ∈β : δ ∈ᵗ M.β
    δ∈β = M.oβ .fst {x = b .fst} {y = δ} (b .snd .snd .snd) M.κ∈β
```

<!--en-->
## Recap

Reflection for an arbitrary formula is `mkReflect`{.Agda}. The requirements of a formula, `ContainsSteps`{.Agda}, collect the step ordinal of every unbounded quantifier, and `gstep`{.Agda} meets them by combining ordinals above a given one. The ladder built from `gstep`{.Agda} has a limit `β`{.Agda} that is closed under witnesses for the bodies of the existential quantifiers and for the negated bodies of the universal ones. By induction on the formula, `reflectFo`{.Agda} shows that its satisfaction equals the reading restricted to `Lset β`{.Agda}. The existential cases use closedness directly, the universal cases go through stability of null propositions, and the bounded cases use that members of elements of `Lset β`{.Agda} stay in `Lset β`{.Agda}. Thus every formula holds in the constructible universe exactly when its relativization to the stage `Lset β`{.Agda} holds, for parameters in the stage.
<!--zh-->
## 小结

任意公式的反射是 `mkReflect`{.Agda}。公式的要求 `ContainsSteps`{.Agda} 收集每个无界量词的步骤序数，`gstep`{.Agda} 通过合并高于给定序数的序数来满足它们。由 `gstep`{.Agda} 构造的梯子有极限 `β`{.Agda}，它对存在量词的主体以及全称量词的否定主体的见证封闭。对公式归纳，`reflectFo`{.Agda} 说明它的满足等于受限到 `Lset β`{.Agda} 的读法。存在情形直接用封闭性，全称情形经过零化命题的稳定性，有界情形则用 `Lset β`{.Agda} 的元素的元素仍在 `Lset β`{.Agda} 中。因此，对该[层]{.term-ref #stage}中的参数，每个公式在可构造宇宙中成立，当且仅当它相对化到[层]{.term-ref #stage} `Lset β`{.Agda} 后成立。
<!--ja-->
## まとめ

任意の論理式に対する反映が `mkReflect`{.Agda} である。論理式の要求 `ContainsSteps`{.Agda} は各非有界量化子の一段を集め、`gstep`{.Agda} は与えられた順序数より上の順序数を組み合わせてそれらを満たす。`gstep`{.Agda} から作る梯子の極限 `β`{.Agda} は、存在量化子の本体と、全称量化子の否定した本体の証人について閉じている。論理式についての帰納法により、`reflectFo`{.Agda} はその充足が `Lset β`{.Agda} に制限した読み方に等しいことを示す。存在の場合は閉性を直接使い、全称の場合は零化命題の安定性を通り、有界な場合は `Lset β`{.Agda} の要素の要素が `Lset β`{.Agda} に留まることを使う。したがって、段階のパラメータについて、すべての論理式は構成可能宇宙で成り立つことと、段階 `Lset β`{.Agda} への相対化が成り立つことが同値である。
<!--/-->
