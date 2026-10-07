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
open import Base.Impredicativity using ( ΩResizing; Resizing; ΩResizing→Resizing )
```

<!--en-->
This chapter shows that every set of `V♯`{.Agda} is small: its type of members is equivalent to a type of universe level `ℓ`{.Agda}. Each set thus has a canonical presentation `⟪_⟫`{.Agda}, embedded in the hierarchy by `⟪_⟫↪`{.Agda}, and a small form `_∈ₛ_`{.Agda} of membership. The presentations are sheaves, and a member that is the unique one satisfying a condition valued in null propositions can be extracted from a sheaf existential. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明 `V♯`{.Agda} 的每个集合都是小的：其成员类型等价于宇宙层级 `ℓ`{.Agda} 的类型。于是每个集合有一个典范的呈现 `⟪_⟫`{.Agda}，并经 `⟪_⟫↪`{.Agda} 嵌入累积层级，同时有成员关系的小版本 `_∈ₛ_`{.Agda}。这些呈现是层；若某个取值于零化命题的条件恰有唯一的成员满足，则可由层化存在量化提取出该成员。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は `V♯`{.Agda} のすべての集合が小さいこと、すなわち成員の型が宇宙レベル `ℓ`{.Agda} の型と同値であることを示す。これにより各集合は正準な提示 `⟪_⟫`{.Agda} をもち、`⟪_⟫↪`{.Agda} によって累積階層へ埋め込まれ、帰属関係の小さい版 `_∈ₛ_`{.Agda} も得られる。提示は層であり、零化命題に値をとる条件を満たす成員が一意に定まるとき、層化存在量化からその成員を取り出せる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module V.Presentation {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( isDense; isSheaf; ∣_∣♯; rec♯; isNull; map♯; ∥_∥♯[_] )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; elimProp; extensionality )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv
  using ( fiber; compEquiv; invEquiv; equivΠCod; equivPathP; secEq; retEq )
open import Cubical.Foundations.Univalence using ( ua; ua→ )
open import Cubical.Foundations.HLevels using ( isSetΠ; isSetΣ )
open import Cubical.Foundations.Equiv.Properties using ( isEquiv[equivFunA≃B∘f]→isEquiv[f] )
open import Cubical.Data.Sigma using ( ΣPathP; Σ-cong-equiv-snd )
open import Cubical.Functions.Fibration using ( totalEquiv )
```

```agda
Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v

isProp∈ᵗ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ᵗ z v = (z ∈ v) .fst .snd

isEssSmall : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall A = Σ[ X ∶ Type ℓ ] (X ≃ A)

isPropIsEssSmall : (A : Type (ℓ-suc ℓ)) → isProp (isEssSmall A)
isPropIsEssSmall A (X , e) (X' , e') =
  ΣPathP (ua f , equivPathP (ua→ λ s → sym (secEq e' (equivFun e s))))
  where
  f : X ≃ X'
  f = compEquiv e (invEquiv e')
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
private
  Ω : Type ℓ
  Ω = Ωr .fst

  code : hProp (ℓ-suc ℓ) → Ω
  code = equivFun (Ωr .snd)

  isSetΩ : isSet Ω
  isSetΩ = isOfHLevelRespectEquiv 2 (Ωr .snd) isSetHProp

  code-inj : (Q R : hProp (ℓ-suc ℓ)) → code Q ≡ code R → ⟨ Q ⟩ → ⟨ R ⟩
  code-inj Q R q = subst ⟨_⟩ (invEq (congEquiv (Ωr .snd)) q)

  rsz : Resizing (ℓ-suc ℓ) ℓ
  rsz = ΩResizing→Resizing Ωr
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

    Eq : X → V♯ → hProp (ℓ-suc ℓ)
    Eq a z = (ix a ≡ z) , trunc _ _

    χ : Mem v → X → Ω
    χ w a = code (Eq a (w .fst))

    χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
    χ-inj w w' q = Σ≡Prop (λ u → isProp∈ᵗ u v)
      (rec♯ ((w .fst ≡ w' .fst) , trunc _ _) (λ P d f → sep P d _ _ f) same (w .snd))
      where
      same : fiber ix (w .fst) → w .fst ≡ w' .fst
      same u = sym (u .snd) ∙ code-inj (Eq (u .fst) (w .fst)) (Eq (u .fst) (w' .fst))
                                (funExt⁻ q (u .fst)) (u .snd)

    Fib : (X → Ω) → hProp (ℓ-suc ℓ)
    Fib c = fiber χ c , λ u u' →
      Σ≡Prop (λ _ → isSetΠ (λ _ → isSetΩ) _ _) (χ-inj (u .fst) (u' .fst) (u .snd ∙ sym (u' .snd)))

  settSmall : isEssSmall (Mem v)
  settSmall = (Σ[ c ∶ (X → Ω) ] ⟨ rsz (Fib c) .fst ⟩)
            , compEquiv (Σ-cong-equiv-snd λ c → invEquiv (rsz (Fib c) .snd))
                        (invEquiv (totalEquiv χ))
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
a ∈ₛ b = rsz ((a ∈ b) .fst) .fst

∈∈ₛ : {a b : V♯} → (a ∈ᵗ b → ⟨ a ∈ₛ b ⟩) × (⟨ a ∈ₛ b ⟩ → a ∈ᵗ b)
∈∈ₛ {a} {b} = equivFun (rsz ((a ∈ b) .fst) .snd) , invEq (rsz ((a ∈ b) .fst) .snd)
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
represents : (v : V♯) → v ≡ sett ⟪ v ⟫ (⟪ v ⟫↪)
represents v = extensionality v (sett ⟪ v ⟫ (⟪ v ⟫↪))
  (λ z r → ∣ ∈-asFiber r ∣♯)
  (λ z → rec♯ ((z ∈ v) .fst) ((z ∈ v) .snd) λ u → subst (_∈ᵗ v) (u .snd) (member v (u .fst)))
```

```agda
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

isSheaf⟪⟫ : (a : V♯) → isSheaf ℓ ⟪ a ⟫
isSheaf⟪⟫ a = isSheaf≃ ⟪ a ⟫≃ (isSheafMem a)

isSet⟪⟫ : (a : V♯) → isSet ⟪ a ⟫
isSet⟪⟫ a = isOfHLevelRespectEquiv 2 (invEquiv ⟪ a ⟫≃) (isSetΣ trunc λ z → isProp→isSet (isProp∈ᵗ z a))
```

`-- perf:` `extract⟪⟫` is a sealed extraction, so consumers never meet the glued element.

```agda
open Classical (ΩResizing→Resizing Ωr) using ( extract )

opaque
  extract⟪⟫ : (v : V♯) (φ : ⟪ v ⟫ → hProp (ℓ-suc ℓ)) → ((m : ⟪ v ⟫) → isNull ℓ (φ m))
            → ((m n : ⟪ v ⟫) → ⟨ φ m ⟩ → ⟨ φ n ⟩ → m ≡ n)
            → ∥ Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩ ∥♯[ ℓ ] → Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩
  extract⟪⟫ v φ nφ u t = r .fst .lower , r .snd
    where
    Up : Type (ℓ-suc ℓ)
    Up = Lift {ℓ} {ℓ-suc ℓ} ⟪ v ⟫

    sUp : isSheaf ℓ Up
    sUp = isSheaf≃ (isoToEquiv (iso lower lift (λ _ → refl) (λ _ → refl))) (isSheaf⟪⟫ v)

    r : Σ[ m ∶ Up ] ⟨ φ (m .lower) ⟩
    r = extract sUp (λ m → φ (m .lower)) (λ m → nφ (m .lower))
          (λ m n p q → cong lift (u (m .lower) (n .lower) p q))
          (map♯ (λ s → lift (s .fst) , s .snd) t)
```
