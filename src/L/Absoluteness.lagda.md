```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# From ambient formulas to formulas over L
<!--zh-->
# 外围公式到 L 上公式
<!--ja-->
# 周囲の論理式から L 上の論理式へ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter turns a formula about the cumulative hierarchy whose constants are all constructible into a formula over the constructible universe. For bounded formulas, `transferFo`{.Agda} shows that the two readings have the same truth value, using the relabelling of constants and the absoluteness of bounded formulas for a transitive class. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把一个关于累积层级、且常元全为可构造集合的公式，转化为可构造宇宙上的公式。对有界公式，`transferFo`{.Agda} 表明两种读法取相同的真值；证明用到常元改名，以及有界公式对传递类的绝对性。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、累積階層についての論理式で、定数がすべて構成可能なものを、構成可能宇宙上の論理式に移す。有界な論理式について、`transferFo`{.Agda} は二通りの読み方が同じ真理値をとることを示す。証明には定数の改名と、推移的クラスに対する有界な論理式の絶対性を用いる。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Absoluteness {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( Δ₀ )
open import FOL.Manipulation.ConstantBounding using ( BoundedFo; module Relabel )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Absoluteness
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
```

```agda
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open SemV.At V♯ id using () renaming ( _⊨_ to _⊨v_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ )

InL : V♯ → Type (ℓ-suc ℓ)
InL c = ⟨ isL c ⟩

module ToL = Relabel {K = V♯} {K' = S} {W = V♯}
  id (λ p → p .fst) InL (λ c p → c , p) (λ c p → refl)
open ToL public using ( liftFo; Δ₀-liftFo )
```

```agda
transferFo : ∀ {n} (φ : Formula V♯ n) (h : BoundedFo InL φ) → Δ₀ φ
           → (γ : Vec S n) → (γ ⊨ liftFo φ h) ≡ ((map (λ p → p .fst) γ) ⊨v φ)
transferFo φ h dφ γ =
    abs₀ (Δ₀-liftFo h dφ) γ
  ∙ sym (⊨-map 𝒮ᵥ (λ p → p .fst) id (liftFo φ h) (map (λ p → p .fst) γ))
  ∙ cong (λ ψ → (map (λ p → p .fst) γ) ⊨v ψ) (ToL.liftFo-correct φ h)
  ∙ ⊨-map 𝒮ᵥ id id φ (map (λ p → p .fst) γ)
```
