```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Canonical presentations
<!--zh-->
# 典范表示
<!--ja-->
# 標準的な表示
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω₀ )
open import Base.InternalClassical using ( isEssSmall )
```

<!--en-->
This chapter shows that every set of `V♯`{.Agda} is small: its type of members is equivalent to a type of universe level `ℓ`{.Agda}. Each set thus has a canonical presentation `⟪_⟫`{.Agda}, embedded in the hierarchy by `⟪_⟫↪`{.Agda}, and a small form `_∈ₛ_`{.Agda} of membership. The characteristic map of a set codes membership through the small truth values of the bisimulation `_~_`{.Agda}, and only these codes need a small type; membership itself is small with no assumption (`∈-small`{.Agda}). The presentations are sheaves, and a member that is the unique one satisfying a condition valued in null propositions can be extracted from a sheaf existential. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω₀r`{.Agda}, an instance of Ω¬¬-resizing, one half of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明 `V♯`{.Agda} 的每个集合都是小的：其成员类型等价于宇宙层级 `ℓ`{.Agda} 的类型。于是每个集合有一个典范的呈现 `⟪_⟫`{.Agda}，并经 `⟪_⟫↪`{.Agda} 嵌入累积层级，同时有成员关系的小版本 `_∈ₛ_`{.Agda}。集合的特征映射经由互模拟 `_~_`{.Agda} 的小真值为成员关系编码，只有这些编码需要一个小类型；成员关系本身无需假设就是小的 (`∈-small`{.Agda})。这些呈现是层；若某个取值于零化命题的条件恰有唯一的成员满足，则可由层化存在量化提取出该成员。本章以宇宙层级 `ℓ`{.Agda} 和稳定命题宇宙换级 `Ω₀r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理层化命题宇宙换级的一半。
<!--ja-->
本章は `V♯`{.Agda} のすべての集合が小さいこと、すなわち成員の型が宇宙レベル `ℓ`{.Agda} の型と同値であることを示す。これにより各集合は正準な提示 `⟪_⟫`{.Agda} をもち、`⟪_⟫↪`{.Agda} によって累積階層へ埋め込まれ、帰属関係の小さい版 `_∈ₛ_`{.Agda} も得られる。集合の特性写像は双模倣 `_~_`{.Agda} の小さな真理値を通して帰属関係を符号化し、小さな型を必要とするのはこの符号だけである。帰属関係そのものは仮定なしに小さい (`∈-small`{.Agda})。提示は層であり、零化命題に値をとる条件を満たす成員が一意に定まるとき、層化存在量化からその成員を取り出せる。本章は宇宙レベル `ℓ`{.Agda} と安定命題宇宙リサイズ `Ω₀r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である層化命題宇宙リサイズの半分である。
<!--/-->

```agda
module V.Presentation {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ ℓ)) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; sepSheaf; isSheafΠ; isSheafΣnull; isSheaf→null; isSheafHProp♯
        ; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯; absurd♯ )
open import Base.InternalClassical using ( isPropIsEssSmall; extract; module Encoding )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; elimProp; Path♯; nullPath
        ; Mem; _~_; ≡→~; ~→≡; ∈-small )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv
  using ( fiber; compEquiv; invEquiv; equivΠCod; propBiimpl→Equiv; secEq; retEq )
open import Cubical.Foundations.HLevels using ( isSetΠ )
open import Cubical.Foundations.Equiv.Properties using ( isEquiv[equivFunA≃B∘f]→isEquiv[f] )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )
open import Cubical.Functions.Fibration using ( totalEquiv )
```

```agda
isProp∈ᵗ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ᵗ z v = (z ∈ v) .fst .snd

isSheaf≃ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ Y → isSheaf ℓ X
isSheaf≃ e sY P d =
  isEquiv[equivFunA≃B∘f]→isEquiv[f] (λ x _ → x) (equivΠCod λ _ → e) (compEquiv e (_ , sY P d) .snd)

isSheafMem : (a : V♯) → isSheaf ℓ (Mem a)
isSheafMem a P d = isoToEquiv (iso (λ w _ → w) glueM sec ret) .snd
  where
  glueM : (⟨ P ⟩ → Mem a) → Mem a
  glueM k = glue P d (λ p → k p .fst)
          , (glue P d (λ p → k p .fst) ∈ a) .snd P d
              λ p → subst (_∈ᵗ a) (sym (glue-β P d (λ p → k p .fst) p)) (k p .snd)
  sec : (k : ⟨ P ⟩ → Mem a) → (λ _ → glueM k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z a) (glue-β P d (λ p → k p .fst) p)
  ret : (w : Mem a) → glueM (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ z → isProp∈ᵗ z a)
    (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  glueMemIso : Iso (Mem (glue P d h)) ((p : ⟨ P ⟩) → Mem (h p))
  glueMemIso = iso to from sec ret
    where
    to : Mem (glue P d h) → (p : ⟨ P ⟩) → Mem (h p)
    to w p = w .fst , w .snd p
    from : ((p : ⟨ P ⟩) → Mem (h p)) → Mem (glue P d h)
    from t = glue P d (λ p → t p .fst)
           , λ p → subst (_∈ᵗ h p) (sym (glue-β P d (λ p → t p .fst) p)) (t p .snd)
    sec : (t : (p : ⟨ P ⟩) → Mem (h p)) → to (from t) ≡ t
    sec t = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z (h p)) (glue-β P d (λ p → t p .fst) p)
    ret : (w : Mem (glue P d h)) → from (to w) ≡ w
    ret w = Σ≡Prop (λ z → isProp∈ᵗ z (glue P d h))
      (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))

  glueSmall : ((p : ⟨ P ⟩) → isEssSmall (Mem (h p))) → isEssSmall (Mem (glue P d h))
  glueSmall ih = ((p : ⟨ P ⟩) → ih p .fst)
               , compEquiv (equivΠCod λ p → ih p .snd) (invEquiv (isoToEquiv glueMemIso))
```

</div>
</details>


```agda
open Encoding Ω₀r

private
  isSheafΩ : isSheaf ℓ Ω
  isSheafΩ = isSheaf≃ (Ω₀r .snd) (isSheafHProp♯ {ℓ} {ℓ})
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (X : Type ℓ) (ix : X → V♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    v : V♯
    v = sett X ix

    χ : Mem v → X → Ω
    χ w a = code (ix a ~ w .fst)

    χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
    χ-inj w w' q = Σ≡Prop (λ u → isProp∈ᵗ u v)
      (rec♯ (Path♯ (w .fst) (w' .fst)) (nullPath _ _) same (w .snd))
      where
      same : fiber ix (w .fst) → w .fst ≡ w' .fst
      same (a , p) = sym p ∙ ~→≡ (ix a) (w' .fst) (subst ⟨_⟩♯ eq (≡→~ p))
        where
        eq : (ix a ~ w .fst) ≡ (ix a ~ w' .fst)
        eq = sym (decode-code _) ∙ cong decode (funExt⁻ q a) ∙ decode-code _

    Fibₚ : (X → Ω) → hProp (ℓ-suc ℓ)
    Fibₚ c = fiber χ c , λ u u' →
      Σ≡Prop (λ _ → isSetΠ (λ _ → isSetΩ) _ _) (χ-inj (u .fst) (u' .fst) (u .snd ∙ sym (u' .snd)))

    nullFib : (c : X → Ω) → isNull ℓ (Fibₚ c)
    nullFib c = isSheaf→null (Fibₚ c)
      (isSheafΣnull (isSheafMem v) (λ w → (χ w ≡ c) , isSetΠ (λ _ → isSetΩ) _ _)
        λ w P d → sepSheaf (isSheafΠ λ _ → isSheafΩ) P d (χ w) c)

    Hit : (X → Ω) → hProp ℓ
    Hit c = ∥ Σ[ a ∶ X ] (χ (ix a , ∣ a , refl ∣♯) ≡ c) ∥ₚ

    Fib→ : (c : X → Ω) → ⟨ Fibₚ c ⟩ → isDense (Hit c)
    Fib→ c (w , q) k = absurd♯
      (λ u → k ∣ u .fst , cong (λ z a → code (ix a ~ z)) (u .snd) ∙ q ∣₁) (w .snd)

    Fib← : (c : X → Ω) → isDense (Hit c) → ⟨ Fibₚ c ⟩
    Fib← c nn = nullFib c (Hit c) nn
      (rec₁ (Fibₚ c .snd) λ u → (ix (u .fst) , ∣ u .fst , refl ∣♯) , u .snd)

    Fib≃ : (c : X → Ω) → ⟨ Fibₚ c ⟩ ≃ isDense (Hit c)
    Fib≃ c = propBiimpl→Equiv (Fibₚ c .snd) (isPropΠ λ _ → isProp⊥) (Fib→ c) (Fib← c)

  settSmall : isEssSmall (Mem v)
  settSmall = (Σ[ c ∶ (X → Ω) ] isDense (Hit c))
            , compEquiv (Σ-cong-equiv-snd λ c → invEquiv (Fib≃ c)) (invEquiv (totalEquiv χ))
```

</div>
</details>

```agda
small : (v : V♯) → isEssSmall (Mem v)
small = elimProp (λ v → isPropIsEssSmall (Mem v)) (λ X ix _ → settSmall X ix)
                 (λ P d h ih → glueSmall P d h ih)
```

```agda
infix 20 _∈ₛ_
_∈ₛ_ : V♯ → V♯ → hProp ℓ
a ∈ₛ b = ∈-small a b .fst

∈∈ₛ : {a b : V♯} → (a ∈ᵗ b → ⟨ a ∈ₛ b ⟩) × (⟨ a ∈ₛ b ⟩ → a ∈ᵗ b)
∈∈ₛ {a} {b} = equivFun (∈-small a b .snd) , invEq (∈-small a b .snd)
```

```agda
opaque
  ⟪_⟫ : V♯ → Type ℓ
  ⟪ v ⟫ = small v .fst

  ⟪_⟫≃ : (v : V♯) → ⟪ v ⟫ ≃ Mem v
  ⟪ v ⟫≃ = small v .snd
```

```agda
⟪_⟫↪ : (v : V♯) → ⟪ v ⟫ → V♯
⟪ v ⟫↪ m = equivFun ⟪ v ⟫≃ m .fst

member : (v : V♯) (m : ⟪ v ⟫) → ⟪ v ⟫↪ m ∈ᵗ v
member v m = equivFun ⟪ v ⟫≃ m .snd

∈-asFiber : {z v : V♯} → z ∈ᵗ v → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z)
∈-asFiber {z} {v} r = invEq ⟪ v ⟫≃ (z , r) , cong (λ w → w .fst) (secEq ⟪ v ⟫≃ (z , r))

↪-inj : {v : V♯} {m n : ⟪ v ⟫} → ⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n → m ≡ n
↪-inj {v} {m} {n} p = sym (retEq ⟪ v ⟫≃ m)
  ∙ cong (invEq ⟪ v ⟫≃) (Σ≡Prop (λ z → isProp∈ᵗ z v) p)
  ∙ retEq ⟪ v ⟫≃ n
```

```agda
isSheaf⟪⟫ : (a : V♯) → isSheaf ℓ ⟪ a ⟫
isSheaf⟪⟫ a = isSheaf≃ ⟪ a ⟫≃ (isSheafMem a)

isSet⟪⟫ : (a : V♯) → isSet ⟪ a ⟫
isSet⟪⟫ a = isOfHLevelRespectEquiv 2 (invEquiv ⟪ a ⟫≃) (isSetΣ trunc λ z → isProp→isSet (isProp∈ᵗ z a))
```

`-- perf:` `extract⟪⟫` is a sealed extraction, so consumers never meet the eliminated sheaf existential.

```agda
opaque
  extract⟪⟫ : (v : V♯) (φ : ⟪ v ⟫ → hProp (ℓ-suc ℓ)) → ((m : ⟪ v ⟫) → isNull ℓ (φ m))
            → ((m n : ⟪ v ⟫) → ⟨ φ m ⟩ → ⟨ φ n ⟩ → m ≡ n)
            → ∥ Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩ ∥♯[ ℓ ] → Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩
  extract⟪⟫ v φ nφ u t = extract (isSheaf⟪⟫ v) φ nφ u t
```
