```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Environment sets, read inside the model
<!--zh-->
# 在模型内部读取环境集
<!--ja-->
# モデル内部での環境集合の読み取り
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves that the formula `envSetAt`{.Agda}, which describes a set of environments by its members, agrees with the constructed set `envSet`{.Agda}. A set that satisfies the description has exactly the members of `envSet`{.Agda}, and `envSet`{.Agda} itself satisfies the description. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明按成员描述环境集的公式 `envSetAt`{.Agda} 与所构造的集合 `envSet`{.Agda} 相一致：满足该描述的集合，其成员恰是 `envSet`{.Agda} 的成员；而 `envSet`{.Agda} 自身也满足该描述。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、環境の集合をその要素で記述する論理式 `envSetAt`{.Agda} が、構成された集合 `envSet`{.Agda} と一致することを証明する。この記述を満たす集合の要素は `envSet`{.Agda} の要素にちょうど一致し、`envSet`{.Agda} 自身もこの記述を満たす。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.EnvironmentAgreement {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; recΩ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( #_ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.Model {ℓ} Ωr using ( envOverAt; envOverAt-transport )
open import L.Coding.Expressions {ℓ} Ωr
  using ( envSetAt; extAt-out; extAt-in; extAt-in-both; numL )
open import L.Coding.EnvironmentSet {ℓ} Ωr
  using ( envSet; envSet-in; envSet-out; envS; envOver; module Recover )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  nn : ℕ → S
  nn j = # j , numL j
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ambient (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  (hE : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯) where
```
</summary>
<div class="submodule-fold-content">

```agda
  into : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
       → z .fst ∈ᵗ (envSet B m) .fst
  into z hz = subst (λ w → w ∈ᵗ (envSet B m) .fst)
    (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb ov))
    where
    ov : ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
    ov = extAt-out Ei (envOverAt zero (suc di) (suc bi)) γ hE z hz

  outof : (z : S) → z .fst ∈ᵗ (envSet B m) .fst
        → z .fst ∈ᵗ (lookup Ei γ) .fst
  outof z hz = recΩ (z .fst ∈ (lookup Ei γ) .fst)
    (λ { (g , eg) →
      extAt-in Ei (envOverAt zero (suc di) (suc bi)) γ hE z
        (envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
          (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
          (sym eg) (sym qd) (sym qb)
          (envOver B g)) })
    (envSet-out B m z hz)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AmbientHolds (B : S) {k : ℕ} (γ : Vec S k) (Ei di bi : Fin k) (m : ℕ)
  (qE : (lookup Ei γ) .fst ≡ (envSet B m) .fst)
  (qd : (lookup di γ) .fst ≡ # m) (qb : (lookup bi γ) .fst ≡ B .fst)
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  holds : ⟨ γ ⊨ envSetAt Ei di bi ⟩♯
  holds = extAt-in-both Ei (envOverAt zero (suc di) (suc bi)) γ fwd bwd
    where
    fwd : (z : S) → z .fst ∈ᵗ (lookup Ei γ) .fst
        → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
    fwd z hz = recΩ ((z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi))
      (λ { (g , eg) → envOverAt-transport (B ∷ nn m ∷ envS B g ∷ []) (z ∷ γ)
             (suc (suc zero)) (suc zero) zero zero (suc di) (suc bi)
             (sym eg) (sym qd) (sym qb) (envOver B g) })
      (envSet-out B m z (subst (λ w → z .fst ∈ᵗ w) qE hz))

    bwd : (z : S) → ⟨ (z ∷ γ) ⊨ envOverAt zero (suc di) (suc bi) ⟩♯
        → z .fst ∈ᵗ (lookup Ei γ) .fst
    bwd z h = subst (λ w → z .fst ∈ᵗ w) (sym qE)
      (subst (λ w → w ∈ᵗ (envSet B m) .fst)
        (sym (Recover.recovers B m (z ∷ γ) zero (suc di) (suc bi) qd qb h))
        (envSet-in B (Recover.g B m (z ∷ γ) zero (suc di) (suc bi) qd qb h)))
```

</div>
</details>

