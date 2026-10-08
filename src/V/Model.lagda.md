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
This chapter proves that the structure `𝒮ᵥ`{.Agda} on the cumulative hierarchy is a model of Zermelo-Fraenkel set theory under Ω♯-resizing, `V⊨ZF`{.Agda}, and records, axiom by axiom, which part of the assumption each axiom consumes. The weak model `V⊨ZF₀`{.Agda} needs no assumption: extensionality and foundation come from the hierarchy itself, the empty set, pairs and the numerals are given by explicit index types, separation by small conditions and by `Δ₀`{.Agda} formulas uses the small truth values of membership and equality, and replacement reads its set through a mere presentation. The lift `liftV`{.Agda} adds union and power set from Ω¬¬-resizing and separation for all formulas from null resizing, and `V⊨ZF`{.Agda} assembles the two. The presentation theorem `presentation`{.Agda} shows that Ω¬¬-resizing is exactly the statement that every set has a small type of members. The chapter is parameterized by a universe level `ℓ`{.Agda}.
<!--zh-->
本章证明累积层级上的结构 `𝒮ᵥ`{.Agda} 在层化命题宇宙换级下是 ZF 的模型 (`V⊨ZF`{.Agda})，并逐条公理记录每条公理消耗了假设的哪一部分。弱模型 `V⊨ZF₀`{.Agda} 不需要任何假设：外延公理与基础公理来自层级本身，空集、配对与数码由显式的索引类型给出，按小条件与按 `Δ₀`{.Agda} 公式的分离使用成员关系与等词的小真值，替换则经由一个单纯的呈现读出它的集合。提升 `liftV`{.Agda} 由稳定命题宇宙换级添加并与幂集，由零化命题换级添加对所有公式的分离，`V⊨ZF`{.Agda} 把两者合成。呈现定理 `presentation`{.Agda} 说明，稳定命题宇宙换级恰好就是「每个集合都有小的成员类型」这一陈述。本章以宇宙层级 `ℓ`{.Agda} 为参数。
<!--ja-->
本章は累積階層上の構造 `𝒮ᵥ`{.Agda} が層化命題宇宙リサイズのもとで ZF のモデルであること (`V⊨ZF`{.Agda}) を示し、各公理が仮定のどの部分を消費するかを公理ごとに記録する。弱いモデル `V⊨ZF₀`{.Agda} は仮定を必要としない。外延性公理と基礎の公理は階層そのものから得られ、空集合、対、数項は明示的な添字型で与えられ、小さな条件と `Δ₀`{.Agda} の論理式による分出は帰属関係と等号の小さな真理値を使い、置換は単なる提示を通してその集合を読む。持ち上げ `liftV`{.Agda} は、安定命題宇宙リサイズから和集合と冪集合を、零化命題リサイズからすべての論理式による分出を加え、`V⊨ZF`{.Agda} が両者を組み上げる。提示定理 `presentation`{.Agda} は、安定命題宇宙リサイズが、すべての集合が小さな成員の型をもつという主張にほかならないことを示す。本章は宇宙レベル `ℓ`{.Agda} を引数にとる。
<!--/-->

```agda
module V.Model {ℓ : Level} where
```

```agda
open import Base.Impredicativity using ( hasSize )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; Ω♯; ⟨_⟩♯; hProp♯≡; sepHProp♯; glueSheaf; glueSheaf-β
        ; ∥_∥♯[_]; ∣_∣♯; dense♯; rec♯; map♯; null¬; absurd♯; Ω₀; Ω₀≡; ↑₀; module Connectives )
open import Base.InternalClassical
  using ( NR; isEssSmall; ΩResizing♯; Ω♯r→NR; Ω♯r→Ω₀r; isPropHasSize; null→stable₀
        ; ¬¬→∥∥♯₀; ∥∥♯≃¬¬; decProp; denseDec )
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

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; setOf-unique; isZFModel; _⊆ˢ_; isZF₀Model; ZFLift; assemble )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_; ⟦_⟧ )
```

```agda
open import Cubical.Foundations.Equiv using ( fiber; compEquiv; propBiimpl→Equiv )
open import Cubical.Foundations.Prelude using ( isPropIsContr )
```

```agda
realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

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

  ⁅_,_⁆ : V♯ → V♯ → V♯
  ⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))

  fin : (n : ℕ) → Fin n → V♯
  fin (suc n) zero    = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
  fin (suc n) (suc i) = fin n i

  infix 30 #_
  #_ : ℕ → V♯
  # n = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))

  ω : V♯
  ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)
```

```agda
emptyZ : isContr (SetOf (λ _ → ⊥̃))
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()

pairZ : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
pairZ a b = realize _ ⁅ a , b ⁆ (λ x → map♯ which) (λ x → map♯ back)
  where
  which : {x : S} → fiber (⊎-rec (λ _ → a) (λ _ → b)) x → (x ≡ a) ⊎ (x ≡ b)
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
  back : {x : S} → (x ≡ a) ⊎ (x ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p
```

```agda
numeral-zero : (z : S) → z ∈ᵗ # zero → ⊥₀
numeral-zero z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ { (lift ()) }

numeral-suc→ : (n : ℕ) (z : S) → z ∈ᵗ # (suc n) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ]
numeral-suc→ n z = map♯ which
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → (z ∈ᵗ # n) ⊎ (z ≡ # n)
  which (lift zero    , p) = inr (sym p)
  which (lift (suc i) , p) = inl ∣ lift i , p ∣♯

numeral-suc← : (n : ℕ) (z : S) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ] → z ∈ᵗ # (suc n)
numeral-suc← n z = rec♯ ((z ∈ # (suc n)) .fst) ((z ∈ # (suc n)) .snd) back
  where
  back : (z ∈ᵗ # n) ⊎ (z ≡ # n) → z ∈ᵗ # (suc n)
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) m
  back (inr p) = ∣ lift zero , sym p ∣♯

infinityZ : isContr (SetOf (λ x → ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ # (lower n)))
infinityZ = realize _ ω
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
```

<!--en-->
Separation by a condition valued in the small truth values `Ω₀ ℓ`{.Agda} is `separate₀`{.Agda} of the hierarchy chapter.
<!--zh-->
按取值于小真值 `Ω₀ ℓ`{.Agda} 的条件分离，就是层级一章的 `separate₀`{.Agda}。
<!--ja-->
小さな真理値 `Ω₀ ℓ`{.Agda} に値をとる条件による分出は、階層の章の `separate₀`{.Agda} である。
<!--/-->

```agda
separationZ₀ : (a : S) (Q : S → Ω₀ ℓ) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑₀ (Q x)))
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

```agda
private
  Small : (A : hProp (ℓ-suc ℓ)) → hProp (ℓ-suc ℓ)
  Small A = hasSize ℓ A , isPropHasSize ℓ A

  nullSmall : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A → isNull ℓ (Small A)
  nullSmall A nA P d f = (∀[ p ∶ ⟨ P ⟩ ] f p .fst)
    , propBiimpl→Equiv ⟨ A ⟩isProp (isPropΠ λ p → ⟨ f p .fst ⟩isProp)
        (λ a p → equivFun (f p .snd) a)
        (λ k → nA P d λ p → invEq (f p .snd) (k p))

  small : (A : Ω♯ ℓ) (Q : hProp ℓ) → (⟨ A ⟩♯ → ⟨ Q ⟩) → (⟨ Q ⟩ → ⟨ A ⟩♯) → hasSize ℓ (A .fst)
  small A Q f g = Q , propBiimpl→Equiv ⟨ A .fst ⟩isProp ⟨ Q ⟩isProp f g
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module Bounded (v : V♯) (X : Type ℓ) (ix : X → V♯) (pv : sett X ix ≡ v) (B : S → Ω♯ ℓ) (Q : (x : S) → hasSize ℓ (B x .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  mem : (x : X) → ix x ∈ᵗ v
  mem x = subst (ix x ∈ᵗ_) pv ∣ x , refl ∣♯

  out : (z : S) → z ∈ᵗ v → ∥ fiber ix z ∥♯[ ℓ ]
  out z m = subst (z ∈ᵗ_) (sym pv) m

  all-small : hasSize ℓ ((∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) .fst)
  all-small = small (∀̃[ z ∶ S ] (z ∈ v) ⇒̃ B z) (∀[ x ∶ X ] Q (ix x) .fst)
    (λ H x → equivFun (Q (ix x) .snd) (H (ix x) (mem x)))
    (λ K z m → rec♯ (B z .fst) (B z .snd)
        (λ u → subst (λ z → ⟨ B z ⟩♯) (u .snd) (invEq (Q (ix (u .fst)) .snd) (K (u .fst))))
        (out z m))

  some-small : hasSize ℓ ((∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) .fst)
  some-small = small (∃̃[ z ∶ S ] (z ∈ v) ∧̃ B z) (¬ ¬ W)
    (rec♯ (¬ ¬ W) (null¬ ℓ (¬ W)) λ u k →
       absurd♯ (λ w → k ∣ w .fst , equivFun (Q (ix (w .fst)) .snd)
                         (subst (λ z → ⟨ B z ⟩♯) (sym (w .snd)) (u .snd .snd)) ∣₁)
         (out (u .fst) (u .snd .fst)))
    (λ nn → map♯ (λ w → ix (w .fst) , mem (w .fst) , invEq (Q (ix (w .fst)) .snd) (w .snd))
                 (¬¬→∥∥♯₀ nn))
    where
    W : hProp ℓ
    W = ∃[ x ∶ X ] Q (ix x) .fst
```

</div>
</details>

```agda
Δ₀-small : ∀ {n} {φ : Formula S n} → Δ₀ φ → (γ : Vec S n) → hasSize ℓ ((γ ⊨ φ) .fst)
Δ₀-small (δ-∈ {t = t} {u}) γ = ∈-small (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-≐ {t = t} {u}) γ = locallySmall (⟦ t ⟧ γ) (⟦ u ⟧ γ)
Δ₀-small (δ-∧ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∧̃ (γ ⊨ ψ)) (Qφ .fst ∧ Qψ .fst)
  (λ h → equivFun (Qφ .snd) (h .fst) , equivFun (Qψ .snd) (h .snd))
  (λ q → invEq (Qφ .snd) (q .fst) , invEq (Qψ .snd) (q .snd))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-∨ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ∨̃ (γ ⊨ ψ)) (¬ ¬ (Qφ .fst ∨ Qψ .fst))
  (λ h → equivFun (∥∥♯≃¬¬ _)
           (map♯ (⊎-rec (λ a → inl (equivFun (Qφ .snd) a)) (λ b → inr (equivFun (Qψ .snd) b))) h))
  (λ nn → map♯ (⊎-rec (λ a → inl (invEq (Qφ .snd) a)) (λ b → inr (invEq (Qψ .snd) b)))
               (invEq (∥∥♯≃¬¬ _) nn))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = small ((γ ⊨ φ) ⇒̃ (γ ⊨ ψ)) (Qφ .fst ⇒ Qψ .fst)
  (λ h q → equivFun (Qψ .snd) (h (invEq (Qφ .snd) q)))
  (λ k a → invEq (Qψ .snd) (k (equivFun (Qφ .snd) a)))
  where
  Qφ = Δ₀-small dφ γ
  Qψ = Δ₀-small dψ γ
Δ₀-small δ-⊥ γ = small ⊥̃ ⊥ (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
Δ₀-small (δ-∀∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∀̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∀̇∈ t φ) .fst) ((γ ⊨ ∀̇∈ t φ) .snd))
    (λ pr → Bounded.all-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))
Δ₀-small (δ-∃∈ {t = t} {φ} dφ) γ =
  rec♯ (Small ((γ ⊨ ∃̇∈ t φ) .fst)) (nullSmall ((γ ⊨ ∃̇∈ t φ) .fst) ((γ ⊨ ∃̇∈ t φ) .snd))
    (λ pr → Bounded.some-small (⟦ t ⟧ γ) (pr .fst) (pr .snd .fst) (pr .snd .snd)
              (λ x → (x ∷ γ) ⊨ φ) (λ x → Δ₀-small dφ (x ∷ γ)))
    (presented (⟦ t ⟧ γ))
```

<!--en-->
A small copy of a truth value of `Ω♯ ℓ`{.Agda} is a small truth value, since nullness passes along the equivalence (`code♯`{.Agda}). Separation by a `Δ₀`{.Agda} formula is separation by the code of its truth value.
<!--zh-->
`Ω♯ ℓ`{.Agda} 中真值的小副本是一个小真值，因为零化性沿等价传递 (`code♯`{.Agda})。按 `Δ₀`{.Agda} 公式的分离，就是按其真值编码的分离。
<!--ja-->
`Ω♯ ℓ`{.Agda} の真理値の小さな複製は小さな真理値である。零化性は同値に沿って移るからである (`code♯`{.Agda})。`Δ₀`{.Agda} の論理式による分出は、その真理値の符号による分出である。
<!--/-->

```agda
code♯ : (A : Ω♯ ℓ) → hasSize ℓ (A .fst) → Ω₀ ℓ
code♯ A (Q , e) = Q , λ P d f → equivFun e (A .snd P d λ p → invEq e (f p))

separationBy : (a : S) (φ : Formula S 1) → ((x : S) → hasSize ℓ (((x ∷ []) ⊨ φ) .fst))
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationBy a φ sm = realize _ (separate₀ Q a)
  (λ x m → separate₀→ Q x a m .fst , invEq (sm x .snd) (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (h .fst) (equivFun (sm x .snd) (h .snd)))
  where
  Q : S → Ω₀ ℓ
  Q x = code♯ ((x ∷ []) ⊨ φ) (sm x)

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
nullSetOf : (Q : S → Ω♯ ℓ) → isNull ℓ (SetOf Q , λ u v → setOf-unique extensionalV Q u .snd v)
nullSetOf Q P d f = v , spec
  where
  g : ⟨ P ⟩ → V♯
  g p = f p .fst
  v : V♯
  v = glueSheaf isSheafV♯ P d g
  spec : (x : S) → (x ∈ v) ≡ Q x
  spec x = sepHProp♯ P d (x ∈ v) (Q x) λ p →
    cong (x ∈_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (φ : Formula S 2) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Img : S → S → Ω♯ ℓ
    Img a y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)

    Fun : S → Type (ℓ-suc ℓ)
    Fun a = (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)

    Goal : S → hProp (ℓ-suc (ℓ-suc ℓ))
    Goal a = (Fun a → isContr (SetOf (Img a))) , isPropΠ λ _ → isPropIsContr

    settCase : (X : Type ℓ) (ix : X → V♯) → Fun (sett X ix) → isContr (SetOf (Img (sett X ix)))
    settCase X ix fc = realize _ image out inn
      where
      a : S
      a = sett X ix
      F : X → S
      F x = fc (ix x) ∣ x , refl ∣♯ .fst .fst
      image : S
      image = sett X F
      out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
      out y = map♯ λ u → ix (u .fst) , ∣ u .fst , refl ∣♯
        , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .fst .snd)
      inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
      inn y = rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd) λ w →
        rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd)
          (λ u → ∣ u .fst
               , cong (λ p → p .fst)
                   (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .snd
                     (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
          (w .snd .fst)

    glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ Goal (h p) ⟩) → ⟨ Goal (glue P d h) ⟩
    glueCase P d h ih fc = setOf-unique extensionalV (Img (glue P d h))
      (nullSetOf (Img (glue P d h)) P d λ p →
        subst (λ a → SetOf (Img a)) (sym (glue-β P d h p))
          (ih p (λ x m → fc x (subst (x ∈ᵗ_) (sym (glue-β P d h p)) m)) .fst))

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
  ; hasPair         = pairZ
  ; hasSeparation₀  = separationZ₀
  ; hasSeparationΔ₀ = separationΔ₀
  ; hasReplacement  = λ a φ → replacementZ φ a
  ; numeral         = #_
  ; numeral-zero    = numeral-zero
  ; numeral-suc     = λ n z → numeral-suc→ n z , numeral-suc← n z
  ; hasInfinity     = infinityZ }
```

<!--en-->
## The lift

Union and power set need, for every set, a function out of its members, and that is what the presentations of the preceding chapters provide. They are taken from Ω¬¬-resizing alone.
<!--zh-->
## 提升

并与幂集需要对每个集合都有一个从其成员出发的函数，而这正是前几章的呈现所提供的。它们只取自稳定命题宇宙换级。
<!--ja-->
## 持ち上げ

和集合と冪集合は、すべての集合についてその成員からの関数を必要とし、それを与えるのが前の諸章の提示である。これらは安定命題宇宙リサイズだけから得られる。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Lift₀ (Ω₀r : isEssSmall (Ω₀ ℓ)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open import V.Constructions {ℓ} Ω₀r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )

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
对任意公式的分离需要带无界量词的真值的小副本，而这样的真值位于层级 `ℓ-suc ℓ`{.Agda}。零化命题换级提供这个副本，过程中不用任何呈现。
<!--ja-->
任意の論理式による分出には、有界でない量化子を含む真理値の小さな複製が必要であり、そのような真理値はレベル `ℓ-suc ℓ`{.Agda} にある。零化命題リサイズがその複製を与え、提示はまったく使わない。
<!--/-->

```agda
separationNR : NR ℓ → (a : S) (φ : Formula S 1)
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separationNR nr a φ = separationBy a φ λ x → nr (((x ∷ []) ⊨ φ) .fst) (((x ∷ []) ⊨ φ) .snd)
```

<!--en-->
**Construction** (`liftV`{.Agda}) Ω♯-resizing lifts the weak model: union and power set from its Ω¬¬-resizing half, separation from its null-resizing half.
<!--zh-->
**构造** (`liftV`{.Agda}) 层化命题宇宙换级提升弱模型：并与幂集取自它的稳定命题宇宙换级一半，分离取自它的零化命题换级一半。
<!--ja-->
**構成** (`liftV`{.Agda}) 層化命題宇宙リサイズは弱いモデルを持ち上げる。和集合と冪集合はその安定命題宇宙リサイズの半分から、分出はその零化命題リサイズの半分から得る。
<!--/-->

```agda
liftV : ΩResizing♯ ℓ → ZFLift V⊨ZF₀
liftV Ωr = record
  { hasUnion      = Lift₀.unionZ (Ω♯r→Ω₀r Ωr)
  ; hasSeparation = separationNR (Ω♯r→NR Ωr)
  ; hasPower      = Lift₀.powerZ (Ω♯r→Ω₀r Ωr) }
```

<!--en-->
**Theorem** (`V⊨ZF`{.Agda}) Under Ω♯-resizing, the cumulative hierarchy is a model of ZF: the weak model assembled with its lift.
<!--zh-->
**定理** (`V⊨ZF`{.Agda}) 在层化命题宇宙换级之下，累积层级是 ZF 的模型：它就是弱模型与其提升的合成。
<!--ja-->
**定理** (`V⊨ZF`{.Agda}) 層化命題宇宙リサイズのもとで、累積階層は ZF のモデルである。それは弱いモデルとその持ち上げを組み上げたものである。
<!--/-->

```agda
V⊨ZF : ΩResizing♯ ℓ → isZFModel
V⊨ZF Ωr = assemble V⊨ZF₀ (liftV Ωr)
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
| union | Ω¬¬-resizing | `Lift₀.unionZ`{.Agda} |
| power set | Ω¬¬-resizing | `Lift₀.powerZ`{.Agda} |
| separation for every formula | null resizing | `separationNR`{.Agda} |
: Which part of Ω♯-resizing each axiom of ZF consumes in the cumulative hierarchy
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
| 并 | 稳定命题宇宙换级 | `Lift₀.unionZ`{.Agda} |
| 幂集 | 稳定命题宇宙换级 | `Lift₀.powerZ`{.Agda} |
| 对任意公式分离 | 零化命题换级 | `separationNR`{.Agda} |
: 在累积层级中，ZF 的每条公理消耗层化命题宇宙换级的哪一部分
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
| 和集合 | 安定命題宇宙リサイズ | `Lift₀.unionZ`{.Agda} |
| 冪集合 | 安定命題宇宙リサイズ | `Lift₀.powerZ`{.Agda} |
| 任意の論理式による分出 | 零化命題リサイズ | `separationNR`{.Agda} |
: 累積階層において、ZF の各公理が層化命題宇宙リサイズのどの部分を消費するか
<!--/-->

<!--en-->
## The presentation theorem

Ω¬¬-resizing is not merely sufficient for presentations; it is what they say. The two-element set `{∅, {∅}}`{.Agda} already has a type of members equivalent to `Ω₀ ℓ`{.Agda}: a small truth value `Q`{.Agda} gives the member glued along the decision of `Q`{.Agda}, which is `{∅}`{.Agda} where `Q`{.Agda} holds and `∅`{.Agda} where it is refuted, and a member `z`{.Agda} gives the small truth value of `∅ ∈ z`{.Agda}.
<!--zh-->
## 呈现定理

稳定命题宇宙换级对呈现而言不只是充分的；它正是呈现所说的内容。二元集合 `{∅, {∅}}`{.Agda} 的成员类型就已经等价于 `Ω₀ ℓ`{.Agda}：小真值 `Q`{.Agda} 给出沿 `Q`{.Agda} 的判定粘合而得的成员，它在 `Q`{.Agda} 成立处是 `{∅}`{.Agda}，在被反驳处是 `∅`{.Agda}；成员 `z`{.Agda} 则给出 `∅ ∈ z`{.Agda} 的小真值。
<!--ja-->
## 提示定理

安定命題宇宙リサイズは、提示にとって十分であるだけではない。それは提示が述べることそのものである。二元集合 `{∅, {∅}}`{.Agda} の成員の型はすでに `Ω₀ ℓ`{.Agda} と同値である。小さな真理値 `Q`{.Agda} は、`Q`{.Agda} の判定に沿って貼り合わせた成員を与え、それは `Q`{.Agda} が成り立つところでは `{∅}`{.Agda}、反駁されるところでは `∅`{.Agda} である。成員 `z`{.Agda} は `∅ ∈ z`{.Agda} の小さな真理値を与える。
<!--/-->

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
private module TwoElement where
```
</summary>
<div class="submodule-fold-content">

```agda
  one two : V♯
  one = sett (⊤* {ℓ}) (λ _ → ∅)
  two = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → ∅) (λ _ → one))

  ∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
  ∅∉∅ = absurd♯ λ u → ⊥*-rec (u .fst)

  ∅∈one : ∅ ∈ᵗ one
  ∅∈one = ∣ tt* , refl ∣♯

  sub : Ω₀ ℓ → V♯
  sub Q = glue (decProp (Q .fst)) (denseDec (Q .fst)) (⊎-rec (λ _ → one) (λ _ → ∅))

  sub∈two : (Q : Ω₀ ℓ) → sub Q ∈ᵗ two
  sub∈two Q = dense♯ P d which
    where
    P = decProp (Q .fst)
    d = denseDec (Q .fst)
    h = ⊎-rec (λ _ → one) (λ _ → ∅)
    which : ⟨ P ⟩ → ∥ fiber (⊎-rec (λ _ → ∅) (λ _ → one)) (sub Q) ∥♯[ ℓ ]
    which (inl q)  = ∣ inr tt* , sym (glue-β P d h (inl q)) ∣♯
    which (inr nq) = ∣ inl tt* , sym (glue-β P d h (inr nq)) ∣♯

  has∅ : V♯ → Ω₀ ℓ
  has∅ z = ∈-small ∅ z .fst , ∈-smallNull ∅ z

  member→one : (z : V♯) → z ∈ᵗ two → ∅ ∈ᵗ z → one ≡ z
  member→one z m h = rec♯ (Path♯ one z) (nullPath one z) which m
    where
    which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → one ≡ z
    which (inl _ , p) = ⊥₀-rec (∅∉∅ (subst (∅ ∈ᵗ_) (sym p) h))
    which (inr _ , p) = p

  member→∅ : (z : V♯) → z ∈ᵗ two → (∅ ∈ᵗ z → ⊥₀) → ∅ ≡ z
  member→∅ z m nh = rec♯ (Path♯ ∅ z) (nullPath ∅ z) which m
    where
    which : fiber (⊎-rec (λ _ → ∅) (λ _ → one)) z → ∅ ≡ z
    which (inl _ , p) = p
    which (inr _ , p) = ⊥₀-rec (nh (subst (∅ ∈ᵗ_) p ∅∈one))

  Φ : Ω₀ ℓ → Mem two
  Φ Q = sub Q , sub∈two Q

  Ψ : Mem two → Ω₀ ℓ
  Ψ (z , _) = has∅ z

  ΨΦ : (T : Ω₀ ℓ) → Ψ (Φ T) ≡ T
  ΨΦ T = Ω₀≡ (λ h → null→stable₀ (T .fst) (T .snd) λ nq → ∅∉∅ (invEq (∈-small ∅ (sub T) .snd) h (inr nq)))
             (λ q → equivFun (∈-small ∅ (sub T) .snd) (in∅ q))
    where
    in∅ : ⟨ T ⟩♯ → ∅ ∈ᵗ sub T
    in∅ q (inl _)  = ∅∈one
    in∅ q (inr nq) = ⊥₀-rec (nq q)

  ΦΨ : (w : Mem two) → Φ (Ψ w) ≡ w
  ΦΨ (z , m) = Σ≡Prop (λ z → (z ∈ two) .fst .snd) (sep P d (sub Q) z k)
    where
    Q = has∅ z
    P = decProp (Q .fst)
    d = denseDec (Q .fst)
    h = ⊎-rec (λ _ → one) (λ _ → ∅)
    k : ⟨ P ⟩ → sub Q ≡ z
    k (inl q)  = glue-β P d h (inl q) ∙ member→one z m (invEq (∈-small ∅ z .snd) q)
    k (inr nq) = glue-β P d h (inr nq) ∙ member→∅ z m (λ h' → nq (equivFun (∈-small ∅ z .snd) h'))

  Mem-two≃Ω₀ : Mem two ≃ Ω₀ ℓ
  Mem-two≃Ω₀ = isoToEquiv (iso Ψ Φ ΨΦ ΦΨ)
```

</div>
</details>

<!--en-->
**Theorem** (`presentation`{.Agda}) Every set of the hierarchy has an essentially small type of members exactly when Ω¬¬-resizing holds. One direction is `small`{.Agda} of the presentation chapter; the other reads a small copy of `Ω₀ ℓ`{.Agda} off the members of `{∅, {∅}}`{.Agda}.
<!--zh-->
**定理** (`presentation`{.Agda}) 层级中每个集合都有本质上小的成员类型，当且仅当稳定命题宇宙换级成立。一个方向是呈现一章的 `small`{.Agda}；另一个方向从 `{∅, {∅}}`{.Agda} 的成员读出 `Ω₀ ℓ`{.Agda} 的小副本。
<!--ja-->
**定理** (`presentation`{.Agda}) 階層のすべての集合が本質的に小さな成員の型をもつのは、安定命題宇宙リサイズが成り立つときであり、そのときに限る。一方の向きは提示の章の `small`{.Agda} であり、他方は `{∅, {∅}}`{.Agda} の成員から `Ω₀ ℓ`{.Agda} の小さな複製を読み取る。
<!--/-->

```agda
presentation : (isEssSmall (Ω₀ ℓ) → (v : V♯) → isEssSmall (Mem v))
             × (((v : V♯) → isEssSmall (Mem v)) → isEssSmall (Ω₀ ℓ))
presentation = (λ Ω₀r → V.Presentation.small Ω₀r)
             , λ sm → sm TwoElement.two .fst , compEquiv (sm TwoElement.two .snd) TwoElement.Mem-two≃Ω₀
```
