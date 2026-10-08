```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Rank descent through coded pairs
<!--zh-->
# 沿编码对作秩下降
<!--ja-->
# 符号化された対に沿う階数降下
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( ΩResizing♯ )
```

<!--en-->
This chapter proves that the rank of each component of a coded pair, and of each part of a tagged pair of parts, is strictly below the rank of the code, by composing membership steps through the unordered pair of the Kuratowski construction (`payload≺`{.Agda}, `leftPart`{.Agda}, `rightPart`{.Agda}). Membership alone does not descend through a pair, so this rank comparison is the measure that justifies recursion over codes. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω♯-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明，码化有序对的每个分量，以及带标签的双部分之对的每个部分，其秩都严格小于该码的秩；证明的办法是沿 Kuratowski 构造中的无序对把若干步成员关系复合起来 (`payload≺`{.Agda}、`leftPart`{.Agda}、`rightPart`{.Agda})。仅凭成员关系无法穿过一个对作下降，故这一秩的比较就是为沿编码递归提供依据的度量。本章以宇宙层级 `ℓ`{.Agda} 和层化命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、符号化された順序対の各成分と、タグ付きの二部分の対の各部分について、その階数が符号の階数より真に小さいことを証明する。証明は、Kuratowski 対の構成に現れる非順序対を通して所属の各段階を合成して行う (`payload≺`{.Agda}、`leftPart`{.Agda}、`rightPart`{.Agda})。所属だけでは対を通って降下できないので、この階数の比較が符号上の再帰を正当化する尺度になる。本章は宇宙レベル `ℓ`{.Agda} と層化命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.Descent {ℓ : Level} (Ωr : ΩResizing♯ ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ∣_∣♯ )
open import Base.InternalClassical using ( Ω♯r→Ω₀r )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Constructions {ℓ} (Ω♯r→Ω₀r Ωr) using ( ⁅_,_⁆; pair←; ⁅_⁆s )
open import V.Coding {ℓ} (Ω♯r→Ω₀r Ωr) using ( pr )
open import L.Rank {ℓ} Ωr using ( rank; rank-mono; rank-ord )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
pair∈ : (u v w : S) → (w ≡ u) ⊎ (w ≡ v) → w ∈ᵗ ⁅ u , v ⁆
pair∈ u v w h = pair← ∣ h ∣♯

trans≺ : (x y z : S) → x ∈ᵗ y → rank y ∈ᵗ rank z → rank x ∈ᵗ rank z
trans≺ x y z x∈y ry∈rz = rank-ord z .fst (rank-mono x y x∈y) ry∈rz
```

```agda
pair-component≺ : (a b x : S) → (x ≡ a) ⊎ (x ≡ b) → rank x ∈ᵗ rank (pr a b)
pair-component≺ a b x h = trans≺ x ⁅ a , b ⁆ (pr a b) (pair∈ a b x h)
  (rank-mono ⁅ a , b ⁆ (pr a b) (pair∈ ⁅ a ⁆s ⁅ a , b ⁆ ⁅ a , b ⁆ (inr refl)))

payload≺ : (c z : S) → rank z ∈ᵗ rank (pr c z)
payload≺ c z = pair-component≺ c z z (inr refl)

leftPart : (c a b : S) → rank a ∈ᵗ rank (pr c (pr a b))
leftPart c a b = rank-ord (pr c (pr a b)) .fst
  (pair-component≺ a b a (inl refl)) (payload≺ c (pr a b))

rightPart : (c a b : S) → rank b ∈ᵗ rank (pr c (pr a b))
rightPart c a b = rank-ord (pr c (pr a b)) .fst (payload≺ a b) (payload≺ c (pr a b))
```
