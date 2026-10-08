```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The generalized continuum hypothesis inside L
<!--zh-->
# L 内部的广义连续统假设
<!--ja-->
# L の内部における一般連続体仮説
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter formulates the generalized continuum hypothesis for the constructible universe (`GCHStatement`{.Agda}): for every infinite internal cardinal there is a successor cardinal, in the sense of the sheaf existential, with coded injections in both directions between it and the power set that the model supplies. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章为可构造宇宙陈述广义连续统假设 (`GCHStatement`{.Agda})：对每个无穷的内部基数，在层化存在量化的意义下存在一个后继基数，它与模型所给出的幂集之间在两个方向上都有编码单射。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙に対する一般連続体仮説を述べる (`GCHStatement`{.Agda})。無限な内部基数ごとに、層化存在量化の意味で後続基数が存在し、それとモデルが与える冪集合の間に両方向の符号化された単射がある。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∥_∥♯[_] )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ω )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; IsOrd )
open import L.Cardinal {ℓ} Ω♯⁺r using ( IsCardinalL; InjL; SuccCardL )
```

```agda
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open ZFStructure 𝒮ʟ using ( S )

module ModelL = FOL.ZFModel 𝒮ʟ
```

```agda
GCHStatement : ModelL.isZFModel → Type (ℓ-suc ℓ)
GCHStatement zf =
  (κ : S)
  → IsOrd (κ .fst)
  → IsCardinalL κ
  → (κ .fst ∈ᵗ ω → ⊥₀)
  → ∥ Σ[ δ ∶ S ] (SuccCardL δ κ × InjL (𝒫 κ) δ × InjL δ (𝒫 κ)) ∥♯[ ℓ ]
  where open ModelL.isZFModel zf using ( 𝒫 )
```
