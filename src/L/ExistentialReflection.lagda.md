```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Existential reflection into a constructible stage
<!--zh-->
# 存在公式到可构造层的反射
<!--ja-->
# 存在論理式の構成可能段階への反映
<!--/-->

```agda
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description; Description→StableResizing; stable≡V♯ )
```

<!--en-->
This chapter proves the reflection step for a single existential formula: parameters drawn from an ordinal stage receive an answering stage, the least one that holds a witness, and iterating this step along a ladder of ordinals gives a [limit stage]{.term-ref #limit-stage} `top`{.Agda} that is closed under witnesses. For parameters in that stage, the existential formula holds in the constructible universe exactly when it has a witness in the stage (`reflect`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `ds`{.Agda}, an instance of the description principle, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
本章证明单个存在公式的反射步骤：取自某个序数[层]{.term-ref #stage}的参数获得一个应答[层]{.term-ref #stage}，即含有见证的最小[层]{.term-ref #stage}；沿一列序数梯子迭代这一步骤，得到对见证封闭的[极限层]{.term-ref #limit-stage} `top`{.Agda}。对该[层]{.term-ref #stage}中的参数，存在公式在可构造宇宙中成立，当且仅当它在该[层]{.term-ref #stage}中有见证 (`reflect`{.Agda})。本章以宇宙等级 `ℓ`{.Agda}、描述原理 `ds`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
本章は単一の存在論理式に対する反映の段階を証明する。順序数の段階から取ったパラメータには、証人を含む最小の段階である応答段階が定まり、この手順を順序数の梯子に沿って反復すると、証人について閉じた[極限段階]{.term-ref #limit-stage} `top`{.Agda} が得られる。その段階のパラメータについて、存在論理式が構成可能宇宙で成り立つことは、その段階に証人があることと同値である (`reflect`{.Agda})。本章は宇宙レベル `ℓ`{.Agda}、記述原理 `ds`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.ExistentialReflection {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( hProp♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; null∥∥♯; ∣_∣♯; rec♯; map♯; absurd♯; stable→null
        ; module Connectives )
open import Base.InternalClassical using ( hasSize )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
import V.Description
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ω♯r using ( ∅; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ← )
open import L.Constructible {ℓ} Ω♯r
  using ( 𝒮ʟ; isL; IsOrd; Lset; Lset-mono; Lset-in; Lset-out; Lset→isL; _⊨_; ⟦_⟧ )
open import L.Ordinal {ℓ} Ω♯r using ( ∅-ord; boundingOrd; bound2; setUnion-ord )
open import L.Stage {ℓ} Ω♯r using ( LeastOrd; describeLeastOrd; stable∃L )
```

<!--en-->
## The setting

Existential reflection compares the quantifier of an existential formula over the whole constructible universe with the same quantifier over one stage. For a formula `∃̇ ψ`{.Agda}, the body `ψ`{.Agda} has `k + 1`{.Agda} free variables: position zero holds the quantified variable and the remaining positions hold `k`{.Agda} parameters, an environment `ρ`{.Agda}. We use the carrier `S`{.Agda} of constructible sets. The membership of `V♯`{.Agda} is written `_∈_`{.Agda}, with `_∈ᵗ_`{.Agda} the type of its proofs, and the connectives of the null propositions interpret the logical symbols.
<!--zh-->
## 设置

存在反射把存在公式的量词在整个可构造宇宙上的取值，与同一个量词在某一个[层]{.term-ref #stage}上的取值作比较。对公式 `∃̇ ψ`{.Agda}，主体 `ψ`{.Agda} 有 `k + 1`{.Agda} 个自由变元：位置零放被量化的变元，其余位置放 `k`{.Agda} 个参数，即一个环境 `ρ`{.Agda}。我们使用可构造集合的载体 `S`{.Agda}。`V♯`{.Agda} 的成员关系写作 `_∈_`{.Agda}，`_∈ᵗ_`{.Agda} 是它的证明的类型，零化命题的联结词解释各逻辑符号。
<!--ja-->
## 設定

存在反映は、存在論理式の量化子を構成可能宇宙全体で考えたものと、同じ量化子を一つの段階で考えたものを比較する。論理式 `∃̇ ψ`{.Agda} について、本体 `ψ`{.Agda} は `k + 1`{.Agda} 個の自由変数をもつ。位置 0 に量化される変数があり、残りの位置に `k`{.Agda} 個のパラメータ、すなわち環境 `ρ`{.Agda} がある。構成可能集合の台 `S`{.Agda} を使う。`V♯`{.Agda} の帰属関係は `_∈_`{.Agda} と書き、`_∈ᵗ_`{.Agda} はその証明の型であり、零化命題の結合子が論理記号を解釈する。
<!--/-->

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ ) renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}
```

<!--en-->
The stable reading of the hierarchy is referred to through a private abbreviation; its lemma `SV.stable∈`{.Agda} says that membership is stable.
<!--zh-->
累积层级的稳定读法经一个私有缩写来引用；其中的引理 `SV.stable∈`{.Agda} 说成员关系是稳定的。
<!--ja-->
累積階層の安定な読み方は、非公開の略記を通して参照する。その補題 `SV.stable∈`{.Agda} は、帰属が安定であることを述べる。
<!--/-->

```agda
private module SV = V.Description.Stable {ℓ}
```

<!--en-->
Satisfaction `γ ⊨ φ`{.Agda} inside the constructible universe is the shared relation that `L.Constructible`{.Agda} obtains from the absoluteness machinery for the class `isL`{.Agda}.
<!--zh-->
可构造宇宙内部的满足关系 `γ ⊨ φ`{.Agda} 是 `L.Constructible`{.Agda} 针对类 `isL`{.Agda} 从绝对性设施得到的共用关系。
<!--ja-->
構成可能宇宙の内部での充足関係 `γ ⊨ φ`{.Agda} は、`L.Constructible`{.Agda} がクラス `isL`{.Agda} について絶対性の仕組みから作る共有の関係である。
<!--/-->

<!--en-->
The ladder construction below merges two finite indices, and for this we need the commutativity of addition of natural numbers, `+-comm`{.Agda} from the Cubical library.
<!--zh-->
下面的梯子构造要合并两个有限的下标，为此需要自然数加法的交换律，即 Cubical 库中的 `+-comm`{.Agda}。
<!--ja-->
以下の梯子の構成では二つの有限な添字を併合するので、自然数の加法の可換性、すなわち Cubical ライブラリの `+-comm`{.Agda} が必要になる。
<!--/-->

```agda
open import Cubical.Data.Nat using ( +-comm )
```

<!--en-->
## Satisfaction is stable

The search for an answering stage below decides, in effect, whether a witness exists. Over the whole constructible universe this is a classical question about a sheaf existential, and the description principle makes it a stable one. Every truth value `γ ⊨ φ`{.Agda} satisfies double-negation elimination. Disjunction needs stable resizing, which the description principle implies; existence needs the search of `stable∃L`{.Agda} through the least stage that may contain a witness.
<!--zh-->
## 满足关系是稳定的

下面寻找应答[层]{.term-ref #stage}，实际上是在判定见证是否存在。在整个可构造宇宙上，这是关于层化存在量化的经典问题，而描述原理使它成为稳定的问题。每个真值 `γ ⊨ φ`{.Agda} 都满足双重否定消除。析取需要稳定命题降级，它由描述原理蕴涵；存在需要 `stable∃L`{.Agda} 的搜索，它在可能含有见证的最小[层]{.term-ref #stage}中进行。
<!--ja-->
## 充足関係は安定である

以下で応答段階を探すことは、実質的には証人が存在するかどうかを判定することである。構成可能宇宙全体では、これは層化存在量化についての古典的な問いであり、記述原理がそれを安定な問いにする。すべての真理値 `γ ⊨ φ`{.Agda} は二重否定除去を満たす。選言には、記述原理が導く安定命題リサイズが要る。存在には、証人を含みうる最小の段階を通る `stable∃L`{.Agda} の探索が要る。
<!--/-->

<!--en-->
**Lemma** (`stable∨`{.Agda}) The sheaf disjunction of two stable propositions is stable. The proof glues along a small proposition `R`{.Agda}: it is irrefutable under the hypothesis and implies the sheaf disjunction, which is null at level `ℓ`{.Agda}.
<!--zh-->
**引理** (`stable∨`{.Agda}) 两个稳定命题的层化析取是稳定的。证明沿一个小命题 `R`{.Agda} 粘合：它在前提之下不可反驳，并且蕴涵层化析取，而层化析取在等级 `ℓ`{.Agda} 上是零化的。
<!--ja-->
**補題** (`stable∨`{.Agda}) 二つの安定な命題の層化選言は安定である。証明は小さな命題 `R`{.Agda} に沿って貼り合わせる。それは仮定のもとで反論不能であり、層化選言を導く。層化選言はレベル `ℓ`{.Agda} で零化的である。
<!--/-->

```agda
stable∨ : (A B : hProp♯ ℓ (ℓ-suc ℓ)) → (((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯) → (((⟨ B ⟩♯ → ⊥₀) → ⊥₀) → ⟨ B ⟩♯)
        → ((⟨ A ∨̃ B ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ∨̃ B ⟩♯
stable∨ A B sA sB nn = null∥∥♯ _ R irr found
  where
```

<!--en-->
Stable resizing, which the description principle implies (`Description→StableResizing`{.Agda}), gives small copies `a'`{.Agda} and `b'`{.Agda} of the two disjuncts; a stable proposition is null at its own level.
<!--zh-->
描述原理蕴涵稳定命题降级 (`Description→StableResizing`{.Agda})，它给出两个析取支的小副本 `a'`{.Agda} 与 `b'`{.Agda}；稳定命题在自身等级上是零化的。
<!--ja-->
記述原理が導く安定命題リサイズ (`Description→StableResizing`{.Agda}) が、二つの選言肢の小さな複製 `a'`{.Agda}、`b'`{.Agda} を与える。安定な命題は自分のレベルで零化的である。
<!--/-->

```agda
  a' : hasSize ℓ (A .fst)
  a' = Description→StableResizing ds (A .fst) (stable→null (ℓ-suc ℓ) (A .fst) sA)
  b' : hasSize ℓ (B .fst)
  b' = Description→StableResizing ds (B .fst) (stable→null (ℓ-suc ℓ) (B .fst) sB)
```

<!--en-->
The proposition `R`{.Agda} is the truncated sum of the copies, at level `ℓ`{.Agda}. A refutation of `R`{.Agda} refutes the sheaf disjunction, so the hypothesis makes `R`{.Agda} irrefutable.
<!--zh-->
命题 `R`{.Agda} 是两个副本之和的截断，位于等级 `ℓ`{.Agda}。对 `R`{.Agda} 的反驳就反驳了层化析取，所以前提使 `R`{.Agda} 不可反驳。
<!--ja-->
命題 `R`{.Agda} は複製の直和の切り詰めであり、レベル `ℓ`{.Agda} にある。`R`{.Agda} の反駁は層化選言を反駁するので、仮定により `R`{.Agda} は反論不能である。
<!--/-->

```agda
  R : hProp ℓ
  R = ∥ ⟨ a' .fst ⟩ ⊎ ⟨ b' .fst ⟩ ∥ₚ
  irr : ⟨ ¬ ¬ R ⟩
  irr k = nn (absurd♯ λ s → k ∣ ⊎-rec (λ a → inl (equivFun (a' .snd) a)) (λ b → inr (equivFun (b' .snd) b)) s ∣₁)
```

<!--en-->
Conversely `R`{.Agda} implies the sheaf disjunction, by reading the copies back.
<!--zh-->
反过来，把副本读回，`R`{.Agda} 就蕴涵层化析取。
<!--ja-->
逆に、複製を読み戻せば、`R`{.Agda} は層化選言を導く。
<!--/-->

```agda
  found : ⟨ R ⟩ → ⟨ A ∨̃ B ⟩♯
  found = rec₁ (∥_∥♯ₚ[_] _ ℓ .snd) λ s → ∣ ⊎-rec (λ a → inl (invEq (a' .snd) a)) (λ b → inr (invEq (b' .snd) b)) s ∣♯
```

<!--en-->
**Theorem** (`stable⊨`{.Agda}) Satisfaction in the constructible universe is stable: for every formula `φ`{.Agda} and environment `γ`{.Agda}, a double negation of `γ ⊨ φ`{.Agda} gives `γ ⊨ φ`{.Agda}.
<!--zh-->
**定理** (`stable⊨`{.Agda}) 可构造宇宙中的满足关系是稳定的：对每个公式 `φ`{.Agda} 与环境 `γ`{.Agda}，`γ ⊨ φ`{.Agda} 的双重否定给出 `γ ⊨ φ`{.Agda}。
<!--ja-->
**定理** (`stable⊨`{.Agda}) 構成可能宇宙での充足関係は安定である。各論理式 `φ`{.Agda} と環境 `γ`{.Agda} について、`γ ⊨ φ`{.Agda} の二重否定から `γ ⊨ φ`{.Agda} が得られる。
<!--/-->

```agda
stable⊨ : ∀ {n} (φ : Formula S n) (γ : Vec S n) → ((⟨ γ ⊨ φ ⟩♯ → ⊥₀) → ⊥₀) → ⟨ γ ⊨ φ ⟩♯
```

<!--en-->
**Proof** By induction on `φ`{.Agda}. The atomic formulas are membership, stable by `SV.stable∈`{.Agda}, and equality, stable by `stable≡V♯`{.Agda}; both are read on the underlying sets.
<!--zh-->
**证明** 对 `φ`{.Agda} 归纳。原子公式是成员关系与等词，分别由 `SV.stable∈`{.Agda} 与 `stable≡V♯`{.Agda} 知其稳定；两者都在[底层]{.gloss}集合上读取。
<!--ja-->
**証明** `φ`{.Agda} についての帰納による。原子論理式は帰属と等号であり、それぞれ `SV.stable∈`{.Agda} と `stable≡V♯`{.Agda} により安定である。どちらも基礎の集合で読む。
<!--/-->

```agda
stable⊨ (t ∈̇ u) γ nn = SV.stable∈ ((⟦ t ⟧ γ) .fst) ((⟦ u ⟧ γ) .fst) nn
stable⊨ (t ≐ u) γ nn = stable≡V♯ ((⟦ t ⟧ γ) .fst) ((⟦ u ⟧ γ) .fst) nn
```

<!--en-->
Conjunction, implication, falsity and the universal quantifiers, bounded or not, preserve stability, since they are products and functions whose results are stable.
<!--zh-->
合取、蕴涵、假以及有界或无界的全称量词都保持稳定性，因为它们是结果稳定的积与函数。
<!--ja-->
連言、含意、偽、そして有界かどうかを問わず全称量化子は安定性を保つ。それらは結果が安定な積と関数だからである。
<!--/-->

```agda
stable⊨ (φ ∧̇ ψ) γ nn = stable⊨ φ γ (λ k → nn λ h → k (h .fst)) , stable⊨ ψ γ (λ k → nn λ h → k (h .snd))
stable⊨ (φ ⇒̇ ψ) γ nn a = stable⊨ ψ γ λ k → nn λ f → k (f a)
stable⊨ ⊥̇ γ nn = ⊥₀-rec (nn λ b → ⊥*-rec b)
stable⊨ (∀̇ φ) γ nn x = stable⊨ φ (x ∷ γ) λ k → nn λ h → k (h x)
stable⊨ (∀̇∈ t φ) γ nn x m = stable⊨ φ (x ∷ γ) λ k → nn λ h → k (h x m)
```

<!--en-->
Disjunction is `stable∨`{.Agda}, and the existential quantifiers, bounded or not, are sheaf existentials over the constructible sets with stable bodies, so `stable∃L`{.Agda} applies.
<!--zh-->
析取由 `stable∨`{.Agda} 处理；有界或无界的存在量词是可构造集合上主体稳定的层化存在量化，所以 `stable∃L`{.Agda} 适用。
<!--ja-->
選言は `stable∨`{.Agda} による。存在量化子は、有界かどうかを問わず、本体が安定な構成可能集合上の層化存在量化なので、`stable∃L`{.Agda} が適用できる。
<!--/-->

```agda
stable⊨ (φ ∨̇ ψ) γ nn = stable∨ (γ ⊨ φ) (γ ⊨ ψ) (stable⊨ φ γ) (stable⊨ ψ γ) nn
stable⊨ (∃̇ φ) γ nn = stable∃L ds (λ x → (x ∷ γ) ⊨ φ) (λ x → stable⊨ φ (x ∷ γ)) nn
```

<!--en-->
For the bounded existential the body is a conjunction: membership in the bound, stable by `SV.stable∈`{.Agda}, and the satisfaction of the body.
<!--zh-->
对有界存在量词，主体是一个合取：界中的成员关系由 `SV.stable∈`{.Agda} 是稳定的，另一项是主体的满足。
<!--ja-->
有界な存在量化子では、本体は連言である。上界への帰属は `SV.stable∈`{.Agda} により安定であり、もう一方は本体の充足である。
<!--/-->

```agda
stable⊨ (∃̇∈ t φ) γ nn = stable∃L ds (λ x → (x .fst ∈ (⟦ t ⟧ γ) .fst) ∧̃ ((x ∷ γ) ⊨ φ))
  (λ x nb → SV.stable∈ (x .fst) ((⟦ t ⟧ γ) .fst) (λ k → nb λ h → k (h .fst))
          , stable⊨ φ (x ∷ γ) (λ k → nb λ h → k (h .snd)))
  nn
```

<!--en-->
## Environments inside a stage

The parameters of a formula are constructible sets, and we must say when they lie in a stage and enumerate them by a small type. A stage `Lset σ`{.Agda} for an ordinal `σ`{.Agda} is presented by the small type `⟪ Lset σ ⟫`{.Agda}. Every member of such a stage is constructible, because `σ`{.Agda} is an ordinal, and `LsetElt σ oσ m`{.Agda} is the member presented by the index `m`{.Agda}, packaged as an element of `S`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}内的环境

公式的参数是可构造集合，我们需要说明它们何时落在某个[层]{.term-ref #stage}中，并用小类型把它们枚举出来。对序数 `σ`{.Agda}，[层]{.term-ref #stage} `Lset σ`{.Agda} 由小类型 `⟪ Lset σ ⟫`{.Agda} 呈现。这样的[层]{.term-ref #stage}的每个元素都是可构造的，因为 `σ`{.Agda} 是序数；`LsetElt σ oσ m`{.Agda} 是下标 `m`{.Agda} 所呈现的元素，被打包成 `S`{.Agda} 的元素。
<!--ja-->
## 段階の中の環境

論理式のパラメータは構成可能集合であり、それらがいつ段階に属するかを述べ、小さな型で列挙する必要がある。順序数 `σ`{.Agda} に対して、段階 `Lset σ`{.Agda} は小さな型 `⟪ Lset σ ⟫`{.Agda} で提示される。`σ`{.Agda} は順序数なので、そのような段階のすべての要素は構成可能であり、`LsetElt σ oσ m`{.Agda} は添字 `m`{.Agda} が提示する要素を `S`{.Agda} の要素として包んだものである。
<!--/-->

```agda
LsetElt : (σ : V♯) → IsOrd σ → ⟪ Lset σ ⟫ → S
LsetElt σ oσ m = ⟪ Lset σ ⟫↪ m , Lset→isL σ oσ (⟪ Lset σ ⟫↪ m) (member (Lset σ) m)
```

<!--en-->
A vector of indices gives an environment, entry by entry.
<!--zh-->
下标向量逐项给出一个环境。
<!--ja-->
添字のベクトルは、成分ごとに環境を与える。
<!--/-->

```agda
LsetEnv : (σ : V♯) (oσ : IsOrd σ) {k : ℕ} → Vec (⟪ Lset σ ⟫) k → Vec S k
LsetEnv σ oσ []       = []
LsetEnv σ oσ (m ∷ ms) = LsetElt σ oσ m ∷ LsetEnv σ oσ ms
```

<!--en-->
An environment `ρ`{.Agda} lies below `σ`{.Agda}, written `EnvBelow σ ρ`{.Agda}, when all its entries belong to `Lset σ`{.Agda}. The definition is by recursion on the vector, with `⊤*`{.Agda} for the empty environment.
<!--zh-->
环境 `ρ`{.Agda} 的所有分量都属于 `Lset σ`{.Agda} 时，称它在 `σ`{.Agda} 之下，记作 `EnvBelow σ ρ`{.Agda}。定义对向量递归，空环境对应 `⊤*`{.Agda}。
<!--ja-->
環境 `ρ`{.Agda} のすべての成分が `Lset σ`{.Agda} に属するとき、その環境は `σ`{.Agda} の下にあるといい、`EnvBelow σ ρ`{.Agda} と書く。定義はベクトルについての再帰であり、空の環境には `⊤*`{.Agda} を対応させる。
<!--/-->

```agda
EnvBelow : (σ : V♯) {k : ℕ} → Vec S k → Type (ℓ-suc ℓ)
EnvBelow σ []      = ⊤*
EnvBelow σ (p ∷ ρ) = (p .fst ∈ᵗ Lset σ) × EnvBelow σ ρ
```

<!--en-->
Stages increase along membership, so an environment below `σ`{.Agda} is below every `τ`{.Agda} with `σ ∈ᵗ τ`{.Agda}.
<!--zh-->
[层]{.term-ref #stage}沿成员关系递增，所以在 `σ`{.Agda} 之下的环境，在每个满足 `σ ∈ᵗ τ`{.Agda} 的 `τ`{.Agda} 之下。
<!--ja-->
段階は帰属に沿って増大するので、`σ`{.Agda} の下にある環境は、`σ ∈ᵗ τ`{.Agda} を満たすすべての `τ`{.Agda} の下にある。
<!--/-->

```agda
EnvBelow-mono : {σ τ : V♯} → σ ∈ᵗ τ → {k : ℕ} {ρ : Vec S k} → EnvBelow σ ρ → EnvBelow τ ρ
EnvBelow-mono σ∈τ {ρ = []}    _        = tt*
EnvBelow-mono σ∈τ {ρ = p ∷ ρ} (h , hs) = Lset-mono σ∈τ h , EnvBelow-mono σ∈τ hs
```

<!--en-->
**Lemma** (`indexEnv`{.Agda}) Every environment below `σ`{.Agda} is `LsetEnv σ oσ ms`{.Agda} for some vector of indices `ms`{.Agda}. The environments below a stage are therefore the images of a small type, which is what the bounding of ordinals will require.
<!--zh-->
**引理** (`indexEnv`{.Agda}) 在 `σ`{.Agda} 之下的每个环境都是某个下标向量 `ms`{.Agda} 对应的 `LsetEnv σ oσ ms`{.Agda}。因此一个[层]{.term-ref #stage}之下的环境是某个小类型的像，这正是后面界定序数时所需要的。
<!--ja-->
**補題** (`indexEnv`{.Agda}) `σ`{.Agda} の下にあるすべての環境は、ある添字のベクトル `ms`{.Agda} について `LsetEnv σ oσ ms`{.Agda} に等しい。したがって段階の下にある環境は小さな型の像であり、これは後で順序数の上界を取るときに必要になる。
<!--/-->

```agda
indexEnv : (σ : V♯) (oσ : IsOrd σ) {k : ℕ} (ρ : Vec S k) → EnvBelow σ ρ
         → Σ[ ms ∶ Vec (⟪ Lset σ ⟫) k ] (LsetEnv σ oσ ms ≡ ρ)
```

<!--en-->
**Proof** We recurse on the environment. The empty environment is given by the empty vector.
<!--zh-->
**证明** 我们对环境递归。空环境由空向量给出。
<!--ja-->
**証明** 環境についての再帰で示す。空の環境は空のベクトルで与えられる。
<!--/-->

```agda
indexEnv σ oσ []      _        = [] , refl
```

<!--en-->
For `p ∷ ρ`{.Agda}, the index of the first entry is combined with the vector for the tail, and the equality of environments is built from the equality for the first entry and the equality for the tail.
<!--zh-->
对 `p ∷ ρ`{.Agda}，首项的下标与尾部的向量合在一起，环境的等式由首项的等式和尾部的等式构成。
<!--ja-->
`p ∷ ρ`{.Agda} については、先頭の成分の添字と尾部のベクトルを合わせ、環境の等式は先頭の成分の等式と尾部の等式から作る。
<!--/-->

```agda
indexEnv σ oσ (p ∷ ρ) (h , hs) = (m ∷ rest .fst) , cong₂ _∷_ eltEq (rest .snd)
  where
```

<!--en-->
The index `m`{.Agda} of the first entry comes from its membership in the stage by `∈-asFiber`{.Agda}.
<!--zh-->
首项的下标 `m`{.Agda} 由它属于该[层]{.term-ref #stage}的证明经 `∈-asFiber`{.Agda} 得到。
<!--ja-->
先頭の成分の添字 `m`{.Agda} は、それが段階に属することから `∈-asFiber`{.Agda} によって得られる。
<!--/-->

```agda
  m : ⟪ Lset σ ⟫
  m = ∈-asFiber h .fst
```

<!--en-->
The presented member equals `p`{.Agda}: their underlying sets agree, and constructibility is a proposition, so `Σ≡Prop`{.Agda} applies.
<!--zh-->
呈现的元素等于 `p`{.Agda}：它们的[底层]{.gloss}集合相同，而可构造性是命题，所以 `Σ≡Prop`{.Agda} 适用。
<!--ja-->
提示された要素は `p`{.Agda} に等しい。基礎集合が一致し、構成可能性は命題なので、`Σ≡Prop`{.Agda} が使える。
<!--/-->

```agda
  eltEq : LsetElt σ oσ m ≡ p
  eltEq = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (∈-asFiber h .snd)
```

<!--en-->
The tail is indexed by the recursive call.
<!--zh-->
尾部的下标由递归调用给出。
<!--ja-->
尾部の添字は再帰呼び出しで与えられる。
<!--/-->

```agda
  rest : Σ[ ms ∶ Vec (⟪ Lset σ ⟫) _ ] (LsetEnv σ oσ ms ≡ ρ)
  rest = indexEnv σ oσ ρ hs
```

<!--en-->
## Witnesses and answering stages

Let `ψ`{.Agda} be a formula with parameters `ρ`{.Agda}. Three truth values concern it: the satisfaction of `ψ`{.Agda} at a candidate witness `q`{.Agda}, the existence of a witness, and the existence of a witness inside a given stage. The first is `Sat ψ ρ q`{.Agda}, the satisfaction of `ψ`{.Agda} at the environment `q ∷ ρ`{.Agda}.
<!--zh-->
## 见证与应答[层]{.term-ref #stage}

设 `ψ`{.Agda} 是带参数 `ρ`{.Agda} 的公式。有三个真值与它相关：`ψ`{.Agda} 在候选见证 `q`{.Agda} 处的满足、见证的存在，以及在给定[层]{.term-ref #stage}内见证的存在。第一个是 `Sat ψ ρ q`{.Agda}，即 `ψ`{.Agda} 在环境 `q ∷ ρ`{.Agda} 处的满足。
<!--ja-->
## 証人と応答段階

`ψ`{.Agda} をパラメータ `ρ`{.Agda} をもつ論理式とする。これに関わる真理値は三つある。候補の証人 `q`{.Agda} での `ψ`{.Agda} の充足、証人の存在、そして与えられた段階の中での証人の存在である。一つ目は `Sat ψ ρ q`{.Agda}、すなわち環境 `q ∷ ρ`{.Agda} での `ψ`{.Agda} の充足である。
<!--/-->

```agda
Sat : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → S → hProp♯ ℓ (ℓ-suc ℓ)
Sat ψ ρ q = (q ∷ ρ) ⊨ ψ
```

<!--en-->
The existence of a witness is the sheaf existential of these satisfactions. By definition, it is the satisfaction of `∃̇ ψ`{.Agda} at `ρ`{.Agda}.
<!--zh-->
见证的存在是这些满足的层化存在量化。按定义，它就是 `∃̇ ψ`{.Agda} 在 `ρ`{.Agda} 处的满足。
<!--ja-->
証人の存在は、これらの充足の層化存在量化である。定義により、それは `∃̇ ψ`{.Agda} の `ρ`{.Agda} での充足にほかならない。
<!--/-->

```agda
SatEx : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → hProp♯ ℓ (ℓ-suc ℓ)
SatEx ψ ρ = ∃̃[ q ∶ S ] Sat ψ ρ q
```

<!--en-->
The existence of a witness inside the stage `σ`{.Agda} also requires the underlying set of the witness to belong to `Lset σ`{.Agda}.
<!--zh-->
在[层]{.term-ref #stage} `σ`{.Agda} 内存在见证，还要求见证的[底层]{.gloss}集合属于 `Lset σ`{.Agda}。
<!--ja-->
段階 `σ`{.Agda} の中に証人が存在するには、さらに証人の基礎集合が `Lset σ`{.Agda} に属することが要る。
<!--/-->

```agda
Wit : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
Wit ψ ρ σ = ∃̃[ q ∶ S ] ((q .fst ∈ Lset σ) ∧̃ Sat ψ ρ q)
```

<!--en-->
**Lemma** (`witnessed`{.Agda}) If a witness exists, then some ordinal `α`{.Agda} has a witness in `Lset α`{.Agda}. The conclusion is a truncated existence, because we learn that such an `α`{.Agda} exists but not which one. The goal is null, so `rec♯`{.Agda} eliminates the existence of the witness `u`{.Agda}. Constructibility of `u`{.Agda} is itself such a truncated existence of a stage, and `map♯`{.Agda} pairs that stage with the witness inside it.
<!--zh-->
**引理** (`witnessed`{.Agda}) 若见证存在，则某个序数 `α`{.Agda} 在 `Lset α`{.Agda} 中有见证。结论是截断存在，因为我们只知道这样的 `α`{.Agda} 存在，而不知道是哪一个。目标是零化命题，所以 `rec♯`{.Agda} 消去见证 `u`{.Agda} 的存在。`u`{.Agda} 的可构造性本身就是某个[层]{.term-ref #stage}的截断存在，`map♯`{.Agda} 把那个[层]{.term-ref #stage}与其中的见证配成一对。
<!--ja-->
**補題** (`witnessed`{.Agda}) 証人が存在するなら、ある順序数 `α`{.Agda} について `Lset α`{.Agda} の中に証人がある。結論は切り詰められた存在である。そのような `α`{.Agda} が存在することは分かるが、どれであるかは分からないからである。ゴールは零化命題なので、`rec♯`{.Agda} が証人 `u`{.Agda} の存在を除去する。`u`{.Agda} の構成可能性自体がある段階の切り詰められた存在であり、`map♯`{.Agda} がその段階と、その中の証人を対にする。
<!--/-->

```agda
witnessed : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → ⟨ SatEx ψ ρ ⟩♯
          → ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Wit ψ ρ α ⟩♯) ∥♯[ ℓ ]
witnessed ψ ρ = rec♯ ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Wit ψ ρ α ⟩♯) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
  λ u → map♯ (λ t → t .fst , (t .snd .fst , ∣ u .fst , (t .snd .snd , u .snd) ∣♯)) (u .fst .snd)
```

<!--en-->
**Definition** (`AnswersWitness`{.Agda}) A stage `σ`{.Agda} answers the question for `ψ`{.Agda} and `ρ`{.Agda} when the existence of a witness implies the existence of a witness in `Lset σ`{.Agda}. This is an implication of null propositions, and it does not require deciding whether a witness exists.
<!--zh-->
**定义** (`AnswersWitness`{.Agda}) [层]{.term-ref #stage} `σ`{.Agda} 对 `ψ`{.Agda} 与 `ρ`{.Agda} 的问题作出应答，是指见证的存在蕴涵 `Lset σ`{.Agda} 中见证的存在。这是零化命题之间的蕴涵，不要求判定见证是否存在。
<!--ja-->
**定義** (`AnswersWitness`{.Agda}) 段階 `σ`{.Agda} が `ψ`{.Agda} と `ρ`{.Agda} の問いに応答するとは、証人の存在が `Lset σ`{.Agda} の中の証人の存在を含意することである。これは零化命題の間の含意であり、証人が存在するかどうかを判定する必要はない。
<!--/-->

```agda
AnswersWitness : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯ → hProp♯ ℓ (ℓ-suc ℓ)
AnswersWitness ψ ρ σ = SatEx ψ ρ ⇒̃ Wit ψ ρ σ
```

<!--en-->
**Lemma** (`answered`{.Agda}) It is irrefutable that some ordinal answers the question for `ψ`{.Agda} and `ρ`{.Agda}.
<!--zh-->
**引理** (`answered`{.Agda}) 不可反驳的是：某个序数对 `ψ`{.Agda} 与 `ρ`{.Agda} 的问题作出应答。
<!--ja-->
**補題** (`answered`{.Agda}) ある順序数が `ψ`{.Agda} と `ρ`{.Agda} の問いに応答することは反論不能である。
<!--/-->

```agda
answered : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k)
         → (Σ[ α ∶ V♯ ] (IsOrd α × ⟨ AnswersWitness ψ ρ α ⟩♯) → ⊥₀) → ⊥₀
```

<!--en-->
**Proof** Suppose that no ordinal answers, by `k`{.Agda}. Then no witness exists: a witness would give, by `witnessed`{.Agda}, an ordinal containing one, and that ordinal would answer. So the empty ordinal `∅`{.Agda} answers, because the hypothesis of its implication is refuted, which contradicts `k`{.Agda}. The argument needs no assumption and no decision.
<!--zh-->
**证明** 设由 `k`{.Agda} 没有序数作出应答。那么见证不存在：见证会由 `witnessed`{.Agda} 给出含有它的序数，而那个序数就作出了应答。于是空序数 `∅`{.Agda} 作出应答，因为它的蕴涵的前提被反驳，这与 `k`{.Agda} 矛盾。论证不需要任何假设，也不需要判定。
<!--ja-->
**証明** `k`{.Agda} により、どの順序数も応答しないとする。すると証人は存在しない。証人があれば、`witnessed`{.Agda} によりそれを含む順序数が得られ、その順序数が応答するからである。したがって空の順序数 `∅`{.Agda} が応答する。その含意の前提が反駁されるからであり、これは `k`{.Agda} に反する。この議論には仮定も判定も要らない。
<!--/-->

```agda
answered ψ ρ k = k (∅ , ∅-ord , λ s → ⊥₀-rec (none s))
  where
  none : ⟨ SatEx ψ ρ ⟩♯ → ⊥₀
  none s = absurd♯ (λ t → k (t .fst , t .snd .fst , λ _ → t .snd .snd)) (witnessed ψ ρ s)
```

<!--en-->
**Construction** (`pick`{.Agda}) The answering ordinals have a least element, and it is available as data. Answering is a stable property of ordinals: the existence of a witness inside a stage is a sheaf existential over the constructible sets with a stable body, stable by `stable∃L`{.Agda}, and an implication into a stable proposition is stable. So `describeLeastOrd`{.Agda} turns the irrefutable `answered`{.Agda} into the least answering ordinal.
<!--zh-->
**构造** (`pick`{.Agda}) 应答序数有最小元，并且它可作为数据取得。应答是序数的稳定性质：[层]{.term-ref #stage}内见证的存在是可构造集合上主体稳定的层化存在量化，由 `stable∃L`{.Agda} 是稳定的，而通向稳定命题的蕴涵是稳定的。于是 `describeLeastOrd`{.Agda} 把不可反驳的 `answered`{.Agda} 变成最小的应答序数。
<!--ja-->
**構成** (`pick`{.Agda}) 応答する順序数には最小元があり、それをデータとして取り出せる。応答することは順序数の安定な性質である。段階の中の証人の存在は、本体が安定な構成可能集合上の層化存在量化なので `stable∃L`{.Agda} により安定であり、安定な命題への含意は安定である。そこで `describeLeastOrd`{.Agda} が、反論不能な `answered`{.Agda} を最小の応答する順序数に変える。
<!--/-->

```agda
opaque
  pick : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → LeastOrd (AnswersWitness ψ ρ)
  pick ψ ρ = describeLeastOrd (AnswersWitness ψ ρ) ds stableAnswers (answered ψ ρ)
    where
```

<!--en-->
Answering is stable at every `σ`{.Agda}: the conclusion of its implication is the existence of a witness in `Lset σ`{.Agda}, whose body is a membership and a satisfaction, both stable.
<!--zh-->
应答在每个 `σ`{.Agda} 处都是稳定的：它的蕴涵的结论是 `Lset σ`{.Agda} 中见证的存在，其主体是成员关系与满足，二者都是稳定的。
<!--ja-->
応答することはどの `σ`{.Agda} でも安定である。その含意の結論は `Lset σ`{.Agda} の中の証人の存在であり、その本体は帰属と充足で、どちらも安定である。
<!--/-->

```agda
    stableAnswers : (σ : V♯) → ((⟨ AnswersWitness ψ ρ σ ⟩♯ → ⊥₀) → ⊥₀) → ⟨ AnswersWitness ψ ρ σ ⟩♯
    stableAnswers σ nn s = stable∃L ds (λ q → (q .fst ∈ Lset σ) ∧̃ Sat ψ ρ q)
      (λ q nq → SV.stable∈ (q .fst) (Lset σ) (λ k → nq λ h → k (h .fst))
              , stable⊨ ψ (q ∷ ρ) (λ k → nq λ h → k (h .snd)))
      (λ k → nn λ f → k (f s))
```

<!--en-->
**Definition** (`pickStage`{.Agda}) The least answering ordinal, which we call the answering stage of `ψ`{.Agda} at `ρ`{.Agda}, is the first component of `pick`{.Agda}.
<!--zh-->
**定义** (`pickStage`{.Agda}) 最小的应答序数，我们称之为 `ψ`{.Agda} 在 `ρ`{.Agda} 处的应答[层]{.term-ref #stage}，它是 `pick`{.Agda} 的第一分量。
<!--ja-->
**定義** (`pickStage`{.Agda}) 最小の応答する順序数を、`ρ`{.Agda} での `ψ`{.Agda} の応答段階と呼ぶ。これは `pick`{.Agda} の第一成分である。
<!--/-->

```agda
pickStage : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯
pickStage ψ ρ = pick ψ ρ .fst
```

<!--en-->
**Lemma** (`pickStage-ord`{.Agda}) The answering stage is an ordinal.
<!--zh-->
**引理** (`pickStage-ord`{.Agda}) 应答[层]{.term-ref #stage}是序数。
<!--ja-->
**補題** (`pickStage-ord`{.Agda}) 応答段階は順序数である。
<!--/-->

```agda
pickStage-ord : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → IsOrd (pickStage ψ ρ)
pickStage-ord ψ ρ = pick ψ ρ .snd .fst
```

<!--en-->
**Lemma** (`pickWitness`{.Agda}) If a witness exists, then one lies in the answering stage. This is the answering implication applied to the existence of the witness.
<!--zh-->
**引理** (`pickWitness`{.Agda}) 若见证存在，则应答[层]{.term-ref #stage}中有一个见证。这就是把应答蕴涵作用于见证的存在。
<!--ja-->
**補題** (`pickWitness`{.Agda}) 証人が存在するなら、応答段階の中に証人がある。これは応答の含意を証人の存在に適用したものである。
<!--/-->

```agda
pickWitness : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → ⟨ SatEx ψ ρ ⟩♯
            → ⟨ Wit ψ ρ (pickStage ψ ρ) ⟩♯
pickWitness ψ ρ = pick ψ ρ .snd .snd .fst
```

<!--en-->
**Definition** (`ClosedFor`{.Agda}) A stage `β`{.Agda} is closed under witnesses for `ψ`{.Agda} when every environment below `β`{.Agda} that has a witness has one inside `Lset β`{.Agda}.
<!--zh-->
**定义** (`ClosedFor`{.Agda}) [层]{.term-ref #stage} `β`{.Agda} 对 `ψ`{.Agda} 的见证封闭，是指在 `β`{.Agda} 之下且有见证的每个环境，在 `Lset β`{.Agda} 内也有见证。
<!--ja-->
**定義** (`ClosedFor`{.Agda}) 段階 `β`{.Agda} が `ψ`{.Agda} の証人について閉じているとは、`β`{.Agda} の下にある環境で証人をもつものすべてが、`Lset β`{.Agda} の中にも証人をもつことである。
<!--/-->

```agda
ClosedFor : (β : V♯) {k : ℕ} (ψ : Formula S (suc k)) → Type (ℓ-suc ℓ)
ClosedFor β {k} ψ = (ρ : Vec S k) → EnvBelow β ρ → ⟨ SatEx ψ ρ ⟩♯ → ⟨ Wit ψ ρ β ⟩♯
```

<!--en-->
## The ladder of stages

An answering stage serves one environment, but a closed stage must answer for all environments below it, and a larger stage has more environments and needs larger answers. We therefore iterate. The answering stages of all environments below a stage lie below a larger stage, whose environments are answered in turn, and so on. The module `Ladder`{.Agda} takes a resulting sequence of ordinals `G n`{.Agda}, each a member of the next, and shows that its union `top`{.Agda} is a stage closed under witnesses, once the answers for the environments below `G n`{.Agda} all belong to `G (suc n)`{.Agda}.
<!--zh-->
## [层]{.term-ref #stage}的梯子

一个应答[层]{.term-ref #stage}只服务于一个环境，而封闭的[层]{.term-ref #stage}必须为它之下的所有环境作出应答，更大的[层]{.term-ref #stage}有更多的环境，需要更大的应答。因此我们迭代：某个[层]{.term-ref #stage}之下所有环境的应答[层]{.term-ref #stage}，落在一个更大的[层]{.term-ref #stage}之下；这个更大的[层]{.term-ref #stage}的环境又得到应答，如此继续。模块 `Ladder`{.Agda} 取这样得到的序数序列 `G n`{.Agda}，其中每个都是下一个的元素，并证明：只要 `G n`{.Agda} 之下的环境的应答都属于 `G (suc n)`{.Agda}，它们的并 `top`{.Agda} 就是对见证封闭的[层]{.term-ref #stage}。
<!--ja-->
## 段階の梯子

応答段階は一つの環境に対応するだけだが、閉じた段階はその下にあるすべての環境に応答しなければならず、大きな段階には環境がより多くあり、より大きな応答が要る。そこで反復する。ある段階の下にあるすべての環境の応答段階は、より大きな段階の下にあり、その段階の環境が次に応答され、これが続く。モジュール `Ladder`{.Agda} は、こうして得られる順序数の列 `G n`{.Agda} を取る。各 `G n`{.Agda} は次の要素である。`G n`{.Agda} の下の環境の応答がすべて `G (suc n)`{.Agda} に属するなら、その和集合 `top`{.Agda} が証人について閉じた段階であることを示す。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ladder (G : ℕ → V♯) (G-ord : (n : ℕ) → IsOrd (G n))
              (G-up : (n : ℕ) → G n ∈ᵗ G (suc n)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`reach`{.Agda}) Every ordinal of the ladder belongs to all later ordinals: `G n ∈ᵗ G (suc (d + n))`{.Agda} for every `d`{.Agda}. The proof is by induction on `d`{.Agda}.
<!--zh-->
**引理** (`reach`{.Agda}) 梯子中的每个序数都属于所有后面的序数：对每个 `d`{.Agda}，有 `G n ∈ᵗ G (suc (d + n))`{.Agda}。证明对 `d`{.Agda} 归纳。
<!--ja-->
**補題** (`reach`{.Agda}) 梯子の各順序数は、それより後のすべての順序数に属する。すなわち、すべての `d`{.Agda} について `G n ∈ᵗ G (suc (d + n))`{.Agda} である。証明は `d`{.Agda} についての帰納法による。
<!--/-->

```agda
  reach : (n d : ℕ) → G n ∈ᵗ G (suc (d + n))
  reach n 0       = G-up n
```

<!--en-->
In the successor step, `G n`{.Agda} belongs to `G (suc (d + n))`{.Agda} by induction, and that ordinal belongs to `G (suc (suc (d + n)))`{.Agda} by `G-up`{.Agda}. The transitivity of the latter ordinal gives the claim.
<!--zh-->
在后继步骤中，由归纳假设 `G n`{.Agda} 属于 `G (suc (d + n))`{.Agda}，而由 `G-up`{.Agda}，该序数属于 `G (suc (suc (d + n)))`{.Agda}。后者作为序数是传递的，由此得到结论。
<!--ja-->
後者のステップでは、帰納法の仮定により `G n`{.Agda} は `G (suc (d + n))`{.Agda} に属し、`G-up`{.Agda} によりその順序数は `G (suc (suc (d + n)))`{.Agda} に属する。順序数 `G (suc (suc (d + n)))`{.Agda} の推移性が主張を与える。
<!--/-->

```agda
  reach n (suc d) =
    G-ord (suc (suc (d + n))) .fst {x = G (suc (d + n))} {y = G n}
      (reach n d) (G-up (suc (d + n)))
```

<!--en-->
The ladder is a family indexed by the natural numbers lifted to level `ℓ`{.Agda}, so that it is a small family and its union is a set of `V♯`{.Agda}.
<!--zh-->
梯子是由提升到等级 `ℓ`{.Agda} 的自然数编号的族，所以它是小族，它的并是 `V♯`{.Agda} 的集合。
<!--ja-->
梯子は、レベル `ℓ`{.Agda} に持ち上げた自然数で添字付けられた族であり、小さな族なので、その和集合は `V♯`{.Agda} の集合である。
<!--/-->

```agda
  fam : Lift {ℓ-zero} {ℓ} ℕ → V♯
  fam i = G (lower i)
```

<!--en-->
The union of the family is the [limit stage]{.term-ref #limit-stage} `top`{.Agda}.
<!--zh-->
这个族的并就是[极限层]{.term-ref #limit-stage} `top`{.Agda}。
<!--ja-->
この族の和集合が[極限段階]{.term-ref #limit-stage} `top`{.Agda} である。
<!--/-->

```agda
  top : V♯
  top = ⋃ᶠ (Lift {ℓ-zero} {ℓ} ℕ) fam
```

<!--en-->
A union of ordinals is an ordinal, by `setUnion-ord`{.Agda}.
<!--zh-->
序数的并是序数，这是 `setUnion-ord`{.Agda}。
<!--ja-->
順序数の和集合は順序数である。これは `setUnion-ord`{.Agda} による。
<!--/-->

```agda
  top-ord : IsOrd top
  top-ord = setUnion-ord (Lift {ℓ-zero} {ℓ} ℕ) fam (λ i → G-ord (lower i))
```

<!--en-->
Each ordinal `G n`{.Agda} belongs to `top`{.Agda}, because it belongs to `G (suc n)`{.Agda}, which is in the family.
<!--zh-->
每个序数 `G n`{.Agda} 都属于 `top`{.Agda}，因为它属于 `G (suc n)`{.Agda}，而后者在这个族中。
<!--ja-->
各順序数 `G n`{.Agda} は `top`{.Agda} に属する。それが族に含まれる `G (suc n)`{.Agda} に属するからである。
<!--/-->

```agda
  G∈top : (n : ℕ) → G n ∈ᵗ top
  G∈top n = ⋃ᶠ← ∣ lift (suc n) , G-up n ∣♯
```

<!--en-->
Conversely, a member of `top`{.Agda} belongs to some `G N`{.Agda}. The membership in a union is a sheaf existential, so the conclusion is again a truncated existence.
<!--zh-->
反过来，`top`{.Agda} 的每个元素属于某个 `G N`{.Agda}。属于一个并是层化存在量化，所以结论同样是截断存在。
<!--ja-->
逆に、`top`{.Agda} の要素はある `G N`{.Agda} に属する。和集合への所属は層化存在量化なので、結論はここでも切り詰められた存在である。
<!--/-->

```agda
  δ∈top→fin : (δ : V♯) → δ ∈ᵗ top → ∥ Σ[ N ∶ ℕ ] (δ ∈ᵗ G N) ∥♯[ ℓ ]
  δ∈top→fin δ δ∈ = map♯ (λ t → lower (t .fst) , t .snd) (⋃ᶠ→ δ∈)
```

<!--en-->
**Lemma** (`localize₁`{.Agda}) A set in `Lset top`{.Agda} lies in `Lset (G N)`{.Agda} for some `N`{.Agda}. By `Lset-out`{.Agda}, membership in `Lset top`{.Agda} means that the set is a definable subset of `Lset δ`{.Agda} for some `δ`{.Agda} in `top`{.Agda}; the previous lemma puts `δ`{.Agda} in some `G N`{.Agda}, and `Lset-in`{.Agda} puts the set in `Lset (G N)`{.Agda}.
<!--zh-->
**引理** (`localize₁`{.Agda}) `Lset top`{.Agda} 中的集合对某个 `N`{.Agda} 属于 `Lset (G N)`{.Agda}。由 `Lset-out`{.Agda}，属于 `Lset top`{.Agda} 意味着该集合是 `top`{.Agda} 中某个 `δ`{.Agda} 的 `Lset δ`{.Agda} 的可定义子集；上一条引理把 `δ`{.Agda} 放入某个 `G N`{.Agda}，`Lset-in`{.Agda} 再把该集合放入 `Lset (G N)`{.Agda}。
<!--ja-->
**補題** (`localize₁`{.Agda}) `Lset top`{.Agda} の集合は、ある `N`{.Agda} について `Lset (G N)`{.Agda} に属する。`Lset-out`{.Agda} により、`Lset top`{.Agda} に属することは、その集合が `top`{.Agda} のある `δ`{.Agda} について `Lset δ`{.Agda} の定義可能部分集合であることを意味する。前の補題が `δ`{.Agda} をある `G N`{.Agda} に入れ、`Lset-in`{.Agda} がその集合を `Lset (G N)`{.Agda} に入れる。
<!--/-->

```agda
  localize₁ : (e : V♯) → e ∈ᵗ Lset top → ∥ Σ[ N ∶ ℕ ] (e ∈ᵗ Lset (G N)) ∥♯[ ℓ ]
  localize₁ e e∈ = rec♯ ∥ Σ[ N ∶ ℕ ] (e ∈ᵗ Lset (G N)) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ t → map♯ (λ u → u .fst , Lset-in (G (u .fst)) (t .fst) e (u .snd) (t .snd .snd))
                (δ∈top→fin (t .fst) (t .snd .fst)))
    (Lset-out top e e∈)
```

<!--en-->
**Lemma** (`localize`{.Agda}) Every environment below `top`{.Agda} is below some `G N`{.Agda}. The conclusion is again a truncated existence.
<!--zh-->
**引理** (`localize`{.Agda}) `top`{.Agda} 之下的每个环境都在某个 `G N`{.Agda} 之下。结论同样是截断存在。
<!--ja-->
**補題** (`localize`{.Agda}) `top`{.Agda} の下にあるすべての環境は、ある `G N`{.Agda} の下にある。結論はここでも切り詰められた存在である。
<!--/-->

```agda
  localize : {j : ℕ} (ρ : Vec S j) → EnvBelow top ρ → ∥ Σ[ N ∶ ℕ ] EnvBelow (G N) ρ ∥♯[ ℓ ]
  localize []      _        = ∣ zero , tt* ∣♯
```

<!--en-->
**Proof** The empty environment is below `G 0`{.Agda}. For `p ∷ ρ`{.Agda}, we localize the first entry and the tail separately, obtaining indices `N`{.Agda} and `M`{.Agda}, and merge them.
<!--zh-->
**证明** 空环境在 `G 0`{.Agda} 之下。对 `p ∷ ρ`{.Agda}，我们分别局部化首项与尾部，得到下标 `N`{.Agda} 与 `M`{.Agda}，再把它们合并。
<!--ja-->
**証明** 空の環境は `G 0`{.Agda} の下にある。`p ∷ ρ`{.Agda} については、先頭の成分と尾部を別々に局所化して添字 `N`{.Agda} と `M`{.Agda} を得て、それらを併合する。
<!--/-->

```agda
  localize (p ∷ ρ) (h , hs) = rec♯ ∥ Σ[ N ∶ ℕ ] EnvBelow (G N) (p ∷ ρ) ∥♯ₚ[ ℓ ] (null∥∥♯ _)
    (λ u → map♯ (merge (u .fst) (u .snd)) (localize ρ hs))
    (localize₁ (p .fst) h)
    where
```

<!--en-->
Merging takes the first entry in `Lset (G N)`{.Agda} and the tail below `G M`{.Agda}, and returns one index below which the whole environment lies.
<!--zh-->
合并取在 `Lset (G N)`{.Agda} 中的首项和在 `G M`{.Agda} 之下的尾部，返回一个下标，整个环境都在它之下。
<!--ja-->
併合は、`Lset (G N)`{.Agda} にある先頭の成分と `G M`{.Agda} の下にある尾部を取り、環境全体がその下にあるような一つの添字を返す。
<!--/-->

```agda
    merge : (N : ℕ) → p .fst ∈ᵗ Lset (G N)
          → Σ[ M ∶ ℕ ] EnvBelow (G M) ρ
          → Σ[ M ∶ ℕ ] EnvBelow (G M) (p ∷ ρ)
```

<!--en-->
We take `suc (M + N)`{.Agda}. By `reach`{.Agda}, `G N`{.Agda} belongs to `G (suc (M + N))`{.Agda}, and so does `G M`{.Agda}, after rewriting the sum by `+-comm`{.Agda}. The monotonicity of stages carries the first entry up, and the monotonicity of `EnvBelow`{.Agda} carries the tail up.
<!--zh-->
我们取 `suc (M + N)`{.Agda}。由 `reach`{.Agda}，`G N`{.Agda} 属于 `G (suc (M + N))`{.Agda}，`G M`{.Agda} 也是如此，只需先用 `+-comm`{.Agda} 改写其中的和。[层]{.term-ref #stage}的单调性把首项上推，`EnvBelow`{.Agda} 的单调性把尾部上推。
<!--ja-->
`suc (M + N)`{.Agda} を取る。`reach`{.Agda} により `G N`{.Agda} は `G (suc (M + N))`{.Agda} に属し、`G M`{.Agda} も、和を `+-comm`{.Agda} で書き換えれば同様に属する。段階の単調性が先頭の成分を引き上げ、`EnvBelow`{.Agda} の単調性が尾部を引き上げる。
<!--/-->

```agda
    merge N h' (M , hs') = suc (M + N)
      , ( Lset-mono (reach N M) h'
        , EnvBelow-mono (subst (λ n → G M ∈ᵗ G (suc n)) (+-comm N M) (reach M N)) hs' )
```

<!--en-->
**Lemma** (`land`{.Agda}) If a set belongs to `Lset σ`{.Agda}, with `σ ∈ᵗ τ`{.Agda} and `τ ∈ᵗ top`{.Agda}, then it belongs to `Lset top`{.Agda}. Stages increase along membership, and we apply this twice.
<!--zh-->
**引理** (`land`{.Agda}) 若一个集合属于 `Lset σ`{.Agda}，且 `σ ∈ᵗ τ`{.Agda}、`τ ∈ᵗ top`{.Agda}，则它属于 `Lset top`{.Agda}。[层]{.term-ref #stage}沿成员关系递增，我们把这一点用了两次。
<!--ja-->
**補題** (`land`{.Agda}) 集合が `Lset σ`{.Agda} に属し、`σ ∈ᵗ τ`{.Agda} かつ `τ ∈ᵗ top`{.Agda} なら、それは `Lset top`{.Agda} に属する。段階は帰属に沿って増大するので、これを二回適用する。
<!--/-->

```agda
  land : (q : S) (σ τ : V♯)
       → q .fst ∈ᵗ Lset σ → σ ∈ᵗ τ → τ ∈ᵗ top → q .fst ∈ᵗ Lset top
  land q σ τ fq∈σ σ∈τ τ∈top =
    Lset-mono {α = top} {β = τ} τ∈top (Lset-mono {α = τ} {β = σ} σ∈τ fq∈σ)
```

<!--en-->
The remaining hypothesis concerns the answers. Fix the formula `ψ`{.Agda}. Suppose that for every `n`{.Agda} and every vector of indices `ms`{.Agda} into `Lset (G n)`{.Agda}, the answering stage of the corresponding environment belongs to `G (suc n)`{.Agda}. Then the next ordinal of the ladder accommodates all the answers for the environments drawn from the present one. The inner module fixes `ψ`{.Agda} and this hypothesis `answers`{.Agda}.
<!--zh-->
剩下的假设涉及应答。固定公式 `ψ`{.Agda}。设对每个 `n`{.Agda} 和 `Lset (G n)`{.Agda} 的每个下标向量 `ms`{.Agda}，相应环境的应答[层]{.term-ref #stage}都属于 `G (suc n)`{.Agda}。那么梯子的下一个序数就容纳了取自当前序数的环境的所有应答。内层模块固定 `ψ`{.Agda} 与这个假设 `answers`{.Agda}。
<!--ja-->
残る仮定は応答に関わる。論理式 `ψ`{.Agda} を固定する。すべての `n`{.Agda} と `Lset (G n)`{.Agda} へのすべての添字ベクトル `ms`{.Agda} について、対応する環境の応答段階が `G (suc n)`{.Agda} に属するとする。すると梯子の次の順序数は、現在の順序数から取った環境のすべての応答を収める。内側のモジュールは `ψ`{.Agda} とこの仮定 `answers`{.Agda} を固定する。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {k : ℕ} (ψ : Formula S (suc k))
           (answers : (n : ℕ) (ms : Vec (⟪ Lset (G n) ⟫) k)
                    → pickStage ψ (LsetEnv (G n) (G-ord n) ms) ∈ᵗ G (suc n))
           where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Lemma** (`closure`{.Agda}) The stage `top`{.Agda} is closed under witnesses for `ψ`{.Agda}.

**Proof** Let `ρ`{.Agda} be an environment below `top`{.Agda} with a witness. By `localize`{.Agda} it is below some `G N`{.Agda}, and it remains to find a witness in `Lset top`{.Agda}. The goal is null, so `rec♯`{.Agda} eliminates the truncated existence of `N`{.Agda}.
<!--zh-->
**引理** (`closure`{.Agda}) [层]{.term-ref #stage} `top`{.Agda} 对 `ψ`{.Agda} 的见证封闭。

**证明** 设 `ρ`{.Agda} 是 `top`{.Agda} 之下且有见证的环境。由 `localize`{.Agda}，它在某个 `G N`{.Agda} 之下，剩下要在 `Lset top`{.Agda} 中找到一个见证。目标是零化命题，所以 `rec♯`{.Agda} 消去 `N`{.Agda} 的截断存在。
<!--ja-->
**補題** (`closure`{.Agda}) 段階 `top`{.Agda} は `ψ`{.Agda} の証人について閉じている。

**証明** `ρ`{.Agda} を `top`{.Agda} の下にあり、証人をもつ環境とする。`localize`{.Agda} により、それはある `G N`{.Agda} の下にあり、あとは `Lset top`{.Agda} の中に証人を見つければよい。ゴールは零化命題なので、`rec♯`{.Agda} が `N`{.Agda} の切り詰められた存在を除去する。
<!--/-->

```agda
    closure : ClosedFor top ψ
    closure ρ below sat = rec♯ (Wit ψ ρ top .fst) (Wit ψ ρ top .snd) atRung (localize ρ below)
      where
```

<!--en-->
For a fixed `N`{.Agda} with `ρ`{.Agda} below `G N`{.Agda}, we use the answering stage of an environment of indices that presents `ρ`{.Agda}, and `pickWitness`{.Agda} gives a witness in it. The truncated existence is handled under `map♯`{.Agda}.
<!--zh-->
对固定的 `N`{.Agda}，当 `ρ`{.Agda} 在 `G N`{.Agda} 之下时，我们使用呈现 `ρ`{.Agda} 的下标环境的应答[层]{.term-ref #stage}，`pickWitness`{.Agda} 在其中给出一个见证。截断存在在 `map♯`{.Agda} 之下处理。
<!--ja-->
`ρ`{.Agda} が `G N`{.Agda} の下にあるような `N`{.Agda} を固定し、`ρ`{.Agda} を提示する添字の環境の応答段階を使う。`pickWitness`{.Agda} がその中の証人を与える。切り詰められた存在は `map♯`{.Agda} の下で扱う。
<!--/-->

```agda
      atRung : Σ[ N ∶ ℕ ] EnvBelow (G N) ρ → ⟨ Wit ψ ρ top ⟩♯
      atRung (N , belowN) = map♯ found (pickWitness ψ ρₘ satₘ)
        where
```

<!--en-->
Because `ρ`{.Agda} is below `G N`{.Agda}, `indexEnv`{.Agda} gives a vector of indices `ms`{.Agda} that presents `ρ`{.Agda}.
<!--zh-->
因为 `ρ`{.Agda} 在 `G N`{.Agda} 之下，`indexEnv`{.Agda} 给出呈现 `ρ`{.Agda} 的下标向量 `ms`{.Agda}。
<!--ja-->
`ρ`{.Agda} は `G N`{.Agda} の下にあるので、`indexEnv`{.Agda} は `ρ`{.Agda} を提示する添字のベクトル `ms`{.Agda} を与える。
<!--/-->

```agda
        idx : Σ[ ms ∶ Vec (⟪ Lset (G N) ⟫) k ] (LsetEnv (G N) (G-ord N) ms ≡ ρ)
        idx = indexEnv (G N) (G-ord N) ρ belowN
```

<!--en-->
We write `ρₘ`{.Agda} for the environment given by these indices, and `e`{.Agda} for the equality between it and `ρ`{.Agda}.
<!--zh-->
我们把这些下标给出的环境记作 `ρₘ`{.Agda}，把它与 `ρ`{.Agda} 的等式记作 `e`{.Agda}。
<!--ja-->
これらの添字が与える環境を `ρₘ`{.Agda} と書き、それと `ρ`{.Agda} の等式を `e`{.Agda} と書く。
<!--/-->

```agda
        ρₘ : Vec S k
        ρₘ = LsetEnv (G N) (G-ord N) (idx .fst)
        e : ρₘ ≡ ρ
        e = idx .snd
```

<!--en-->
The existence of a witness for `ρ`{.Agda} transports along `e`{.Agda} to the existence of a witness for `ρₘ`{.Agda}.
<!--zh-->
`ρ`{.Agda} 有见证这一事实沿 `e`{.Agda} 传输为 `ρₘ`{.Agda} 有见证。
<!--ja-->
`ρ`{.Agda} に証人があることは、`e`{.Agda} に沿って `ρₘ`{.Agda} に証人があることに輸送される。
<!--/-->

```agda
        satₘ : ⟨ SatEx ψ ρₘ ⟩♯
        satₘ = subst (λ r → ⟨ SatEx ψ r ⟩♯) (sym e) sat
```

<!--en-->
It remains to move a witness from the answering stage of `ρₘ`{.Agda} to `Lset top`{.Agda}, and from `ρₘ`{.Agda} back to `ρ`{.Agda}.
<!--zh-->
剩下要把见证从 `ρₘ`{.Agda} 的应答[层]{.term-ref #stage}移到 `Lset top`{.Agda}，并把 `ρₘ`{.Agda} 换回 `ρ`{.Agda}。
<!--ja-->
あとは、証人を `ρₘ`{.Agda} の応答段階から `Lset top`{.Agda} へ移し、`ρₘ`{.Agda} を `ρ`{.Agda} に戻すだけである。
<!--/-->

```agda
        found : Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset (pickStage ψ ρₘ)) × ⟨ Sat ψ ρₘ q ⟩♯)
              → Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset top) × ⟨ Sat ψ ρ q ⟩♯)
```

<!--en-->
The witness `q`{.Agda} lies in `Lset (pickStage ψ ρₘ)`{.Agda}. By the hypothesis `answers`{.Agda}, this answering stage belongs to `G (suc N)`{.Agda}, and `G (suc N)`{.Agda} belongs to `top`{.Agda}, so `land`{.Agda} puts `q`{.Agda} in `Lset top`{.Agda}. The satisfaction of `ψ`{.Agda} at `q ∷ ρₘ`{.Agda} transports back along `e`{.Agda} to `q ∷ ρ`{.Agda}.
<!--zh-->
见证 `q`{.Agda} 属于 `Lset (pickStage ψ ρₘ)`{.Agda}。由假设 `answers`{.Agda}，这个应答[层]{.term-ref #stage}属于 `G (suc N)`{.Agda}，而 `G (suc N)`{.Agda} 属于 `top`{.Agda}，所以 `land`{.Agda} 把 `q`{.Agda} 放入 `Lset top`{.Agda}。`ψ`{.Agda} 在 `q ∷ ρₘ`{.Agda} 处的满足沿 `e`{.Agda} 传输回 `q ∷ ρ`{.Agda}。
<!--ja-->
証人 `q`{.Agda} は `Lset (pickStage ψ ρₘ)`{.Agda} に属する。仮定 `answers`{.Agda} により、この応答段階は `G (suc N)`{.Agda} に属し、`G (suc N)`{.Agda} は `top`{.Agda} に属するので、`land`{.Agda} が `q`{.Agda} を `Lset top`{.Agda} に入れる。`q ∷ ρₘ`{.Agda} での `ψ`{.Agda} の充足は、`e`{.Agda} に沿って `q ∷ ρ`{.Agda} に輸送して戻される。
<!--/-->

```agda
        found (q , (fq∈pick , satq)) = q
          , ( land q (pickStage ψ ρₘ) (G (suc N))
                fq∈pick (answers N (idx .fst)) (G∈top (suc N))
            , subst (λ r → ⟨ Sat ψ r q ⟩♯) e satq )
```

<!--en-->
**Lemma** (`reflect-bwd`{.Agda}) A witness inside `Lset top`{.Agda} is in particular a witness: the existence of one gives the satisfaction of `∃̇ ψ`{.Agda} at `ρ`{.Agda}, by forgetting that the witness lies in the stage.
<!--zh-->
**引理** (`reflect-bwd`{.Agda}) `Lset top`{.Agda} 内的见证当然是见证：它的存在给出 `∃̇ ψ`{.Agda} 在 `ρ`{.Agda} 处的满足，只需忘掉见证位于该[层]{.term-ref #stage}这一点。
<!--ja-->
**補題** (`reflect-bwd`{.Agda}) `Lset top`{.Agda} の中の証人はもちろん証人である。その存在は、証人が段階にあることを忘れることで、`ρ`{.Agda} での `∃̇ ψ`{.Agda} の充足を与える。
<!--/-->

```agda
    reflect-bwd : (ρ : Vec S k) → ⟨ Wit ψ ρ top ⟩♯ → ⟨ ρ ⊨ (∃̇ ψ) ⟩♯
    reflect-bwd ρ = map♯ (λ t → t .fst , t .snd .snd)
```

<!--en-->
**Theorem** (`reflect`{.Agda}) For an environment `ρ`{.Agda} below `top`{.Agda}, the satisfaction of `∃̇ ψ`{.Agda} in the constructible universe is the existence of a witness in `Lset top`{.Agda}. By `hProp♯≡`{.Agda} the equality is two implications, which are `closure`{.Agda} and `reflect-bwd`{.Agda}.
<!--zh-->
**定理** (`reflect`{.Agda}) 对 `top`{.Agda} 之下的环境 `ρ`{.Agda}，`∃̇ ψ`{.Agda} 在可构造宇宙中的满足，就是 `Lset top`{.Agda} 中见证的存在。由 `hProp♯≡`{.Agda}，这个等式是两个蕴涵，即 `closure`{.Agda} 与 `reflect-bwd`{.Agda}。
<!--ja-->
**定理** (`reflect`{.Agda}) `top`{.Agda} の下にある環境 `ρ`{.Agda} について、`∃̇ ψ`{.Agda} の構成可能宇宙での充足は、`Lset top`{.Agda} の中の証人の存在にほかならない。`hProp♯≡`{.Agda} により、この等式は二つの含意、すなわち `closure`{.Agda} と `reflect-bwd`{.Agda} である。
<!--/-->

```agda
    reflect : (ρ : Vec S k) → EnvBelow top ρ → (ρ ⊨ (∃̇ ψ)) ≡ Wit ψ ρ top
    reflect ρ below = hProp♯≡ (closure ρ below) (reflect-bwd ρ)
```

</div>
</details>

</div>
</details>

<!--en-->
## One step up the ladder

The ladder requires that each ordinal contains the answers for the environments drawn from the previous one. The module `Single`{.Agda} constructs, for every ordinal `σ`{.Agda}, an ordinal `Fstep σ oσ`{.Agda} that does this. The environments below `σ`{.Agda} are indexed by the small type of vectors of indices into `Lset σ`{.Agda}, by `indexEnv`{.Agda}, so the family of their answering stages is small and has a bounding ordinal.
<!--zh-->
## 梯子上的一步

梯子要求每个序数都容纳取自前一个序数的环境的应答。模块 `Single`{.Agda} 对每个序数 `σ`{.Agda} 构造满足此要求的序数 `Fstep σ oσ`{.Agda}。`σ`{.Agda} 之下的环境由 `indexEnv`{.Agda} 知被 `Lset σ`{.Agda} 的下标向量这一小类型编号，所以它们的应答[层]{.term-ref #stage}所成的族是小的，并有上界序数。
<!--ja-->
## 梯子の一段

梯子は、各順序数が前の順序数から取った環境の応答を収めることを要求する。モジュール `Single`{.Agda} は、各順序数 `σ`{.Agda} に対して、これを満たす順序数 `Fstep σ oσ`{.Agda} を構成する。`σ`{.Agda} の下にある環境は、`indexEnv`{.Agda} により、`Lset σ`{.Agda} への添字ベクトルという小さな型で添字付けられるので、それらの応答段階の族は小さく、上界順序数をもつ。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Single {k : ℕ} (ψ : Formula S (suc k)) where
```
</summary>
<div class="submodule-fold-content">

<!--en-->
**Construction** (`Fbnd`{.Agda}) For every ordinal `σ`{.Agda} there is an ordinal above the answering stage of every environment presented by a vector of indices into `Lset σ`{.Agda}.
<!--zh-->
**构造** (`Fbnd`{.Agda}) 对每个序数 `σ`{.Agda}，存在一个序数，它高于由 `Lset σ`{.Agda} 的下标向量所呈现的每个环境的应答[层]{.term-ref #stage}。
<!--ja-->
**構成** (`Fbnd`{.Agda}) 各順序数 `σ`{.Agda} に対して、`Lset σ`{.Agda} への添字ベクトルが提示するすべての環境の応答段階より上にある順序数が存在する。
<!--/-->

```agda
  Fbnd : (σ : V♯) (oσ : IsOrd σ)
       → Σ[ β ∶ V♯ ] (IsOrd β × ((ms : Vec (⟪ Lset σ ⟫) k)
                               → pickStage ψ (LsetEnv σ oσ ms) ∈ᵗ β))
```

<!--en-->
The family of answering stages is indexed by the small type of vectors, and each member is an ordinal by `pickStage-ord`{.Agda}, so `boundingOrd`{.Agda} supplies the bound.
<!--zh-->
应答[层]{.term-ref #stage}的族由向量这一小类型编号，每个成员由 `pickStage-ord`{.Agda} 是序数，所以 `boundingOrd`{.Agda} 给出上界。
<!--ja-->
応答段階の族は小さなベクトルの型で添字付けられ、各要素は `pickStage-ord`{.Agda} により順序数なので、`boundingOrd`{.Agda} が上界を与える。
<!--/-->

```agda
  Fbnd σ oσ = boundingOrd (Vec (⟪ Lset σ ⟫) k)
                (λ ms → pickStage ψ (LsetEnv σ oσ ms))
                (λ ms → pickStage-ord ψ (LsetEnv σ oσ ms))
```

<!--en-->
**Definition** (`Fstep`{.Agda}) The step `Fstep σ oσ`{.Agda} is an ordinal above both the bound `Fbnd σ oσ`{.Agda} and `σ`{.Agda} itself, from `bound2`{.Agda}.
<!--zh-->
**定义** (`Fstep`{.Agda}) 步骤 `Fstep σ oσ`{.Agda} 是由 `bound2`{.Agda} 得到的、高于上界 `Fbnd σ oσ`{.Agda} 以及 `σ`{.Agda} 本身的序数。
<!--ja-->
**定義** (`Fstep`{.Agda}) 一段 `Fstep σ oσ`{.Agda} は、`bound2`{.Agda} から得られる、上界 `Fbnd σ oσ`{.Agda} と `σ`{.Agda} 自身の両方より上にある順序数である。
<!--/-->

```agda
  opaque
    Fstep : (σ : V♯) → IsOrd σ → V♯
    Fstep σ oσ = bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .fst
```

<!--en-->
**Lemma** (`Fstep-ord`{.Agda}) The step is an ordinal, by the ordinal certificate that `bound2`{.Agda} returns.
<!--zh-->
**引理** (`Fstep-ord`{.Agda}) 这一步是序数，这由 `bound2`{.Agda} 返回的序数证书给出。
<!--ja-->
**補題** (`Fstep-ord`{.Agda}) 一段は順序数である。これは `bound2`{.Agda} が返す順序数の証明書による。
<!--/-->

```agda
  opaque
    unfolding Fstep

    Fstep-ord : (σ : V♯) (oσ : IsOrd σ) → IsOrd (Fstep σ oσ)
    Fstep-ord σ oσ = bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .snd .fst
```

<!--en-->
**Lemma** (`pickLand`{.Agda}) The answering stage of every environment presented by a vector of indices into `Lset σ`{.Agda} belongs to `Fstep σ oσ`{.Agda}.
<!--zh-->
**引理** (`pickLand`{.Agda}) 由 `Lset σ`{.Agda} 的下标向量所呈现的每个环境的应答[层]{.term-ref #stage}，都属于 `Fstep σ oσ`{.Agda}。
<!--ja-->
**補題** (`pickLand`{.Agda}) `Lset σ`{.Agda} への添字ベクトルが提示するすべての環境の応答段階は、`Fstep σ oσ`{.Agda} に属する。
<!--/-->

```agda
    pickLand : (σ : V♯) (oσ : IsOrd σ) (ms : Vec (⟪ Lset σ ⟫) k)
             → pickStage ψ (LsetEnv σ oσ ms) ∈ᵗ Fstep σ oσ
```

<!--en-->
**Proof** The answering stage belongs to the bound `Fbnd σ oσ`{.Agda}, by the property of the bound, and the bound belongs to `Fstep σ oσ`{.Agda}. The ordinal `Fstep σ oσ`{.Agda} is transitive, which gives the claim.
<!--zh-->
**证明** 由上界的性质，应答[层]{.term-ref #stage}属于上界 `Fbnd σ oσ`{.Agda}，而上界属于 `Fstep σ oσ`{.Agda}。序数 `Fstep σ oσ`{.Agda} 是传递的，由此得到结论。
<!--ja-->
**証明** 上界の性質により、応答段階は上界 `Fbnd σ oσ`{.Agda} に属し、上界は `Fstep σ oσ`{.Agda} に属する。順序数 `Fstep σ oσ`{.Agda} は推移的なので、主張が従う。
<!--/-->

```agda
    pickLand σ oσ ms =
      Fstep-ord σ oσ .fst {x = Fbnd σ oσ .fst}
                          {y = pickStage ψ (LsetEnv σ oσ ms)}
        (Fbnd σ oσ .snd .snd ms)
        (bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .snd .snd .fst)
```

</div>
</details>

<!--en-->
## Recap

Existential reflection is `reflect`{.Agda}. The answering stage `pickStage`{.Agda} of a formula and an environment is the least ordinal that holds a witness whenever there is one, and it exists as data under the description principle, because satisfaction is stable (`stable⊨`{.Agda}) and so is answering. For a ladder whose ordinals contain the answers for the environments drawn from the previous one, the union `top`{.Agda} is closed under witnesses by `closure`{.Agda}. The step `Fstep`{.Agda} supplies, for every ordinal, the next ordinal of such a ladder, because the environments below a stage are indexed by a small type. For parameters in `Lset top`{.Agda}, the existential formula therefore holds in the constructible universe exactly when it has a witness in `Lset top`{.Agda}.
<!--zh-->
## 小结

存在反射就是 `reflect`{.Agda}。公式与环境的应答[层]{.term-ref #stage} `pickStage`{.Agda} 是在见证存在时含有见证的最小序数，在描述原理之下它作为数据存在，因为满足关系是稳定的 (`stable⊨`{.Agda})，应答也是稳定的。对于一个梯子，若其中每个序数都容纳取自前一个序数的环境的应答，则由 `closure`{.Agda}，它们的并 `top`{.Agda} 对见证封闭。步骤 `Fstep`{.Agda} 为每个序数提供这种梯子的下一个序数，因为一个[层]{.term-ref #stage}之下的环境由小类型编号。因此，对 `Lset top`{.Agda} 中的参数，存在公式在可构造宇宙中成立，当且仅当它在 `Lset top`{.Agda} 中有见证。
<!--ja-->
## まとめ

存在反映が `reflect`{.Agda} である。論理式と環境の応答段階 `pickStage`{.Agda} は、証人が存在するときそれを含む最小の順序数であり、充足関係が安定であり (`stable⊨`{.Agda})、応答することも安定なので、それは記述原理のもとでデータとして存在する。各順序数が前の順序数から取った環境の応答を収める梯子では、`closure`{.Agda} により、その和集合 `top`{.Agda} が証人について閉じている。一段 `Fstep`{.Agda} は、各順序数に対してそのような梯子の次の順序数を与える。段階の下にある環境が小さな型で添字付けられるからである。したがって `Lset top`{.Agda} のパラメータについて、存在論理式が構成可能宇宙で成り立つことは、`Lset top`{.Agda} の中に証人があることと同値である。
<!--/-->
