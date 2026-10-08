```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Set constructions in the sheaf hierarchy
<!--zh-->
# 层累积层级中的集合构造
<!--ja-->
# 層累積階層における集合の構成
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω₀ )
open import Base.InternalClassical using ( isEssSmall )
```

<!--en-->
This chapter builds the standard sets of the hierarchy `V♯`{.Agda}: the empty set `∅`{.Agda}, pairs `⁅_,_⁆`{.Agda}, unions `⋃_`{.Agda}, successors `sucV`{.Agda}, the set `ω`{.Agda} of natural numbers, separation `separate`{.Agda} by conditions valued in null propositions, and the power set `𝒫V`{.Agda}. For each it proves the characterization of membership, stated with the sheaf existential wherever a disjunction or an existence occurs. Every construction except separation needs only presentations; separation by a condition at level `ℓ-suc ℓ`{.Agda} also takes an instance `nr`{.Agda} of null resizing, which gives the condition a small copy. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω₀r`{.Agda}, an instance of Ω¬¬-resizing, one half of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章构造层级 `V♯`{.Agda} 中的标准集合：空集 `∅`{.Agda}、配对 `⁅_,_⁆`{.Agda}、并集 `⋃_`{.Agda}、后继 `sucV`{.Agda}、自然数集 `ω`{.Agda}、对取值于零化命题的条件作分离的 `separate`{.Agda}，以及幂集 `𝒫V`{.Agda}。对每一个构造，本章证明其成员关系的刻画；凡出现析取或存在之处，都以层化存在量化陈述。除分离之外，每个构造只需要呈现；对层级 `ℓ-suc ℓ`{.Agda} 上条件的分离还要取零化命题换级的实例 `nr`{.Agda}，它为条件提供小副本。本章以宇宙层级 `ℓ`{.Agda} 和稳定命题宇宙换级 `Ω₀r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理层化命题宇宙换级的一半。
<!--ja-->
本章は階層 `V♯`{.Agda} の標準的な集合を構成する。空集合 `∅`{.Agda}、対 `⁅_,_⁆`{.Agda}、和集合 `⋃_`{.Agda}、後者 `sucV`{.Agda}、自然数の集合 `ω`{.Agda}、零化命題に値をとる条件による分出 `separate`{.Agda}、冪集合 `𝒫V`{.Agda} である。それぞれについて帰属関係の特徴づけを示し、論理和や存在が現れる箇所は層化存在量化で述べる。分出以外の構成は提示だけを必要とする。レベル `ℓ-suc ℓ`{.Agda} の条件による分出は、さらに零化命題リサイズの実例 `nr`{.Agda} を受け取り、それが条件に小さな複製を与える。本章は宇宙レベル `ℓ`{.Agda} と安定命題宇宙リサイズ `Ω₀r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である層化命題宇宙リサイズの半分である。
<!--/-->

```agda
module V.Constructions {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ ℓ)) where
```

```agda
open import Base.DoubleNegationSheaf using ( isNull; null∧; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; recΩ; ⟨_⟩♯ )
open import Base.InternalClassical using ( NR; module Encoding )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath; ∈-small; ∈-smallNull )
open import V.Presentation {ℓ} Ω₀r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; isProp∈ᵗ )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Foundations.Equiv using ( fiber )
```

```agda
sett-in : {X : Type ℓ} {ix : X → V♯} {z : V♯} (x : X) → ix x ≡ z → z ∈ᵗ sett X ix
sett-in x p = ∣ x , p ∣♯

sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
         → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)
```

```agda
∅ : V♯
∅ = sett (⊥* {ℓ}) (λ ())

∅-empty : (z : V♯) → z ∈ᵗ ∅ → ⊥₀
∅-empty z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ ()
```

```agda
⁅_⁆s : V♯ → V♯
⁅ a ⁆s = sett (⊤* {ℓ}) (λ _ → a)

singl→ : {a z : V♯} → z ∈ᵗ ⁅ a ⁆s → z ≡ a
singl→ {a} {z} = sett-out (Path♯ z a) (nullPath z a) λ _ p → sym p

singl← : {a z : V♯} → z ≡ a → z ∈ᵗ ⁅ a ⁆s
singl← p = sett-in tt* (sym p)
```

```agda
⁅_,_⁆ : V♯ → V♯ → V♯
⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))

pair→ : {a b z : V♯} → z ∈ᵗ ⁅ a , b ⁆ → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]
pair→ {a} {b} {z} = map♯ which
  where
  which : fiber (⊎-rec (λ _ → a) (λ _ → b)) z → (z ≡ a) ⊎ (z ≡ b)
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)

pair← : {a b z : V♯} → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ] → z ∈ᵗ ⁅ a , b ⁆
pair← {a} {b} {z} = map♯ back
  where
  back : (z ≡ a) ⊎ (z ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) z
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p

pair-singleton : (a : V♯) → ⁅ a , a ⁆ ≡ ⁅ a ⁆s
pair-singleton a = extensionality ⁅ a , a ⁆ ⁅ a ⁆s sub₁ sub₂
  where
  sub₁ : (z : V♯) → z ∈ᵗ ⁅ a , a ⁆ → z ∈ᵗ ⁅ a ⁆s
  sub₁ z h = recΩ (z ∈ ⁅ a ⁆s) (⊎-rec singl← singl←) (pair→ h)
  sub₂ : (z : V♯) → z ∈ᵗ ⁅ a ⁆s → z ∈ᵗ ⁅ a , a ⁆
  sub₂ z h = pair← ∣ inl (singl→ h) ∣♯
```

```agda
⋃ᶠ : (X : Type ℓ) → (X → V♯) → V♯
⋃ᶠ X f = sett (Σ[ x ∶ X ] ⟪ f x ⟫) (λ t → ⟪ f (t .fst) ⟫↪ (t .snd))

⋃ᶠ→ : {X : Type ℓ} {f : X → V♯} {z : V♯} → z ∈ᵗ ⋃ᶠ X f → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ]
⋃ᶠ→ {f = f} = map♯ λ u →
  u .fst .fst , subst (_∈ᵗ f (u .fst .fst)) (u .snd) (member (f (u .fst .fst)) (u .fst .snd))

⋃ᶠ← : {X : Type ℓ} {f : X → V♯} {z : V♯} → ∥ Σ[ x ∶ X ] z ∈ᵗ f x ∥♯[ ℓ ] → z ∈ᵗ ⋃ᶠ X f
⋃ᶠ← = map♯ λ u → (u .fst , ∈-asFiber (u .snd) .fst) , ∈-asFiber (u .snd) .snd
```

```agda
infix 30 ⋃_
⋃_ : V♯ → V♯
⋃ v = ⋃ᶠ ⟪ v ⟫ ⟪ v ⟫↪

⋃→ : {v z : V♯} → z ∈ᵗ ⋃ v → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ]
⋃→ {v} r = map♯ (λ u → ⟪ v ⟫↪ (u .fst) , member v (u .fst) , u .snd) (⋃ᶠ→ r)

⋃← : {v z : V♯} → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) ∥♯[ ℓ ] → z ∈ᵗ ⋃ v
⋃← {v} {z} t = ⋃ᶠ← (map♯ pick t)
  where
  pick : Σ[ y ∶ V♯ ] (y ∈ᵗ v) × (z ∈ᵗ y) → Σ[ m ∶ ⟪ v ⟫ ] z ∈ᵗ ⟪ v ⟫↪ m
  pick u = ∈-asFiber (u .snd .fst) .fst
         , subst (z ∈ᵗ_) (sym (∈-asFiber (u .snd .fst) .snd)) (u .snd .snd)
```

```agda
sucV : V♯ → V♯
sucV x = sett (⟪ x ⟫ ⊎ ⊤* {ℓ}) (⊎-rec ⟪ x ⟫↪ (λ _ → x))

∈sucV→ : {x z : V♯} → z ∈ᵗ sucV x → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ]
∈sucV→ {x} {z} = map♯ which
  where
  which : fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z → (z ∈ᵗ x) ⊎ (z ≡ x)
  which (inl m , p) = inl (subst (_∈ᵗ x) p (member x m))
  which (inr _ , p) = inr (sym p)

∈sucV← : {x z : V♯} → ∥ (z ∈ᵗ x) ⊎ (z ≡ x) ∥♯[ ℓ ] → z ∈ᵗ sucV x
∈sucV← {x} {z} = map♯ back
  where
  back : (z ∈ᵗ x) ⊎ (z ≡ x) → fiber (⊎-rec ⟪ x ⟫↪ (λ _ → x)) z
  back (inl r) = inl (∈-asFiber r .fst) , ∈-asFiber r .snd
  back (inr p) = inr tt* , sym p

∈sucV-inl : {x z : V♯} → z ∈ᵗ x → z ∈ᵗ sucV x
∈sucV-inl r = ∈sucV← ∣ inl r ∣♯

self∈sucV : (x : V♯) → x ∈ᵗ sucV x
self∈sucV x = sett-in (inr tt*) refl
```

```agda
infix 30 #_
#_ : ℕ → V♯
# zero = ∅
# suc n = sucV (# n)

ω : V♯
ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)

ω→ : {z : V♯} → z ∈ᵗ ω → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ]
ω→ = map♯ λ u → lower (u .fst) , sym (u .snd)

ω← : {z : V♯} → ∥ Σ[ n ∶ ℕ ] z ≡ # n ∥♯[ ℓ ] → z ∈ᵗ ω
ω← = map♯ λ u → lift (u .fst) , sym (u .snd)

#-in-ω : (n : ℕ) → # n ∈ᵗ ω
#-in-ω n = sett-in (lift n) refl
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (nr : NR ℓ) (v : V♯) (φ : V♯ → hProp (ℓ-suc ℓ)) (nφ : (z : V♯) → isNull ℓ (φ z)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    small-φ : ⟪ v ⟫ → hProp ℓ
    small-φ m = nr (φ (⟪ v ⟫↪ m)) (nφ _) .fst

  separate : V♯
  separate = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ small-φ m ⟩) (λ t → ⟪ v ⟫↪ (t .fst))

  separate→ : {z : V♯} → z ∈ᵗ separate → (z ∈ᵗ v) × ⟨ φ z ⟩
  separate→ {z} = sett-out ((z ∈ v) .fst ∧ φ z) (null∧ ℓ ((z ∈ v) .fst) (φ z) ((z ∈ v) .snd) (nφ z)) λ t p →
      subst (_∈ᵗ v) p (member v (t .fst))
    , subst (λ w → ⟨ φ w ⟩) p (invEq (nr (φ (⟪ v ⟫↪ (t .fst))) (nφ _) .snd) (t .snd))

  separate← : {z : V♯} → z ∈ᵗ v → ⟨ φ z ⟩ → z ∈ᵗ separate
  separate← {z} r q = ∣ (m , s) , p ∣♯
    where
    m : ⟪ v ⟫
    m = ∈-asFiber r .fst
    p : ⟪ v ⟫↪ m ≡ z
    p = ∈-asFiber r .snd
    q' : ⟨ φ (⟪ v ⟫↪ m) ⟩
    q' = subst (λ w → ⟨ φ w ⟩) (sym p) q
    s : ⟨ small-φ m ⟩
    s = equivFun (nr (φ (⟪ v ⟫↪ m)) (nφ _) .snd) q'
```

</div>
</details>

```agda
open Encoding Ω₀r

∈₀ : V♯ → V♯ → Ω₀ ℓ
∈₀ z x = ∈-small z x .fst , ∈-smallNull z x
```

```agda
subsetOf : (v : V♯) → (⟪ v ⟫ → Ω) → V♯
subsetOf v c = sett (Σ[ m ∶ ⟪ v ⟫ ] ⟨ decode (c m) ⟩♯) (λ t → ⟪ v ⟫↪ (t .fst))

𝒫V : V♯ → V♯
𝒫V v = sett (⟪ v ⟫ → Ω) (subsetOf v)

_⊆ᵗ_ : V♯ → V♯ → Type (ℓ-suc ℓ)
x ⊆ᵗ y = (z : V♯) → z ∈ᵗ x → z ∈ᵗ y
```

```agda
power→ : {v x : V♯} → x ∈ᵗ 𝒫V v → x ⊆ᵗ v
power→ {v} {x} = sett-out Sub nullSub λ c p z r →
  sett-out ((z ∈ v) .fst) ((z ∈ v) .snd) (λ t q → subst (_∈ᵗ v) q (member v (t .fst)))
    (subst (z ∈ᵗ_) (sym p) r)
  where
  Sub : hProp (ℓ-suc ℓ)
  Sub = (x ⊆ᵗ v) , isPropΠ2 λ z _ → isProp∈ᵗ z v
  nullSub : isNull ℓ Sub
  nullSub P d f z r = (z ∈ v) .snd P d λ p → f p z r

power← : {v x : V♯} → x ⊆ᵗ v → x ∈ᵗ 𝒫V v
power← {v} {x} sub = ∣ c₀ , extensionality (subsetOf v c₀) x to from ∣♯
  where
  c₀ : ⟪ v ⟫ → Ω
  c₀ m = code (∈₀ (⟪ v ⟫↪ m) x)
  to : (z : V♯) → z ∈ᵗ subsetOf v c₀ → z ∈ᵗ x
  to z = sett-out ((z ∈ x) .fst) ((z ∈ x) .snd) λ t q →
    subst (_∈ᵗ x) q (invEq (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
      (subst ⟨_⟩♯ (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)) (t .snd)))
  hit : (z : V♯) → z ∈ᵗ x → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z) → z ∈ᵗ subsetOf v c₀
  hit z r t = ∣ (t .fst , subst ⟨_⟩♯ (sym (decode-code (∈₀ (⟪ v ⟫↪ (t .fst)) x)))
                             (equivFun (∈-small (⟪ v ⟫↪ (t .fst)) x .snd)
                               (subst (_∈ᵗ x) (sym (t .snd)) r))) , t .snd ∣♯
  from : (z : V♯) → z ∈ᵗ x → z ∈ᵗ subsetOf v c₀
  from z r = hit z r (∈-asFiber (sub z r))
```
