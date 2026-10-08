```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The power set in L
<!--zh-->
# L 中的幂集
<!--ja-->
# L における冪集合
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves the power set axiom in the constructible universe (`hasPowerL`{.Agda}). The constructible subsets of a set lie among the members of its power set in the hierarchy; constructibility is a null proposition, so null resizing, one half of Ω♯-resizing, makes it small, so their stages are bounded below a single ordinal, and separating the subsets out of the stage above it gives the power set. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中证明幂集公理 (`hasPowerL`{.Agda})。一个集合的可构造子集都是它在累积层级中的幂集的成员；可构造性是零化命题，所以层化命题宇宙换级的一半，即零化命题换级，使它成为小的，于是它们所在的层被界定在同一个序数之下，再从该序数所对应的层中分离出这些子集，便得到幂集。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において冪集合の公理を証明する (`hasPowerL`{.Agda})。集合の構成可能な部分集合は、累積階層における冪集合の成員の中にある。構成可能性は零化命題なので、層化命題宇宙リサイズの半分である零化命題リサイズによって小さくなり、それらの段階は一つの順序数の下に抑えられ、その順序数に対応する段階からこれらの部分集合を分出すると冪集合が得られる。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Power {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; hProp♯≡; module Connectives )
open import Base.InternalClassical using ( Ω♯r→Ω₀r; Ω♯r→NR )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ∀̇∈ )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( 𝒫V; power← )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; nullIsL; isL-trans; IsOrd; Lset; Lset-mono )
open import L.Ordinal {ℓ} Ωr using ( boundingOrd )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf; _⊆ˢ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
subFo : S → Formula S 1
subFo a = ∀̇∈ (var zero) (var zero ∈̇ con a)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Bound (a : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    A P : V♯
    A = a .fst
    P = 𝒫V A

    rsz : (v : V♯) → Σ[ Q ∶ hProp ℓ ] (⟨ isL v ⟩ ≃ ⟨ Q ⟩)
    rsz v = Ω♯r→NR Ωr (isL v) (nullIsL v)

  Ix : Type ℓ
  Ix = Σ[ m ∶ ⟪ P ⟫ ] ⟨ rsz (⟪ P ⟫↪ m) .fst ⟩

  private
    unres : (i : Ix) → ⟨ isL (⟪ P ⟫↪ (i .fst)) ⟩
    unres i = invEq (rsz (⟪ P ⟫↪ (i .fst)) .snd) (i .snd)

    stg : Ix → V♯
    stg i = stage (⟪ P ⟫↪ (i .fst)) (unres i)

    b : Σ[ β ∶ V♯ ] (IsOrd β × ((i : Ix) → stg i ∈ᵗ β))
    b = boundingOrd Ix stg (λ i → stage-ord (⟪ P ⟫↪ (i .fst)) (unres i))

  β : V♯
  β = b .fst

  oβ : IsOrd β
  oβ = b .snd .fst

  below : (x : S) → ⟨ x ⊆ˢ a ⟩♯ → x .fst ∈ᵗ Lset β
  below x x⊆a = subst (_∈ᵗ Lset β) pa
      (Lset-mono {α = β} {β = stg i} (b .snd .snd i) (stage-mem _ (unres i)))
    where
    vsub : (v : V♯) → v ∈ᵗ x .fst → v ∈ᵗ A
    vsub v v∈ = x⊆a (v , isL-trans {x = x .fst} {y = v} v∈ (x .snd)) v∈
    m : ⟪ P ⟫
    m = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .fst
    pa : ⟪ P ⟫↪ m ≡ x .fst
    pa = ∈-asFiber (power← {v = A} {x = x .fst} vsub) .snd
    i : Ix
    i = m , equivFun (rsz (⟪ P ⟫↪ m) .snd) (subst (λ w → ⟨ isL w ⟩) (sym pa) (x .snd))
```

</div>
</details>

```agda
hasPowerL : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))
hasPowerL a =
  subst (λ Q → isContr (SetOf Q)) Q≡
    (hasSeparationL (LsetS (Bound.β a) (Bound.oβ a)) (subFo a))
  where
  Q≡ : (λ x → (x ∈ˢ LsetS (Bound.β a) (Bound.oβ a)) ∧̃ ((x ∷ []) ⊨ subFo a))
     ≡ (λ x → x ⊆ˢ a)
  Q≡ = funExt (λ x → hProp♯≡ (λ h → h .snd) (λ x⊆a → Bound.below a x x⊆a , x⊆a))
```
