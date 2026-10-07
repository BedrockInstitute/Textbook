```agda
{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Manipulation.Renaming where
```

<!--en-->
# Variable renaming
<!--zh-->
# 变元改名
<!--ja-->
# 変数の改名
<!--/-->

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import FOL.Syntax using ( Term; Formula; var )
open import FOL.Hyperdoctrine using ( Subst; _⟨_⟩ₜ; _⟪_⟫; Hyperdoctrine )
import FOL.Semantics
```

<!--en-->
A map between finite variable contexts acts on terms and formulas by renaming free variables, through `renameTm`{.Agda} and `renameFo`{.Agda}. The theorem `⊨-rename`{.Agda} shows that, when two environments agree along the map, the renamed formula and the original have the same truth value in a structure whose truth values are null propositions.
<!--zh-->
有限变元语境之间的映射通过 `renameTm`{.Agda} 和 `renameFo`{.Agda} 改名自由变元，从而作用于词项与公式。定理 `⊨-rename`{.Agda} 表明：只要两个环境沿该映射相符，改名后的公式与原公式在真值为零化命题的结构中取相同的真值。
<!--ja-->
有限な変数文脈の間の写像は、`renameTm`{.Agda} と `renameFo`{.Agda} によって自由変数を改名し、項と論理式に作用する。定理 `⊨-rename`{.Agda} は、二つの環境がその写像に沿って一致するとき、改名された論理式と元の論理式が、真理値が零化命題である構造において同じ真理値をもつことを示す。
<!--/-->

```agda
ren : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Subst {K = K} n m
ren ρ i = var (ρ i)

renameTm : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Term K n → Term K m
renameTm ρ t = t ⟨ ren ρ ⟩ₜ

renameFo : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Formula K n → Formula K m
renameFo ρ φ = φ ⟪ ren ρ ⟫
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Sat {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ))
           {ℓc} {K : Type ℓc} (ι : K → ZFStructure.S 𝒮) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open ZFStructure 𝒮

  private module Sem = FOL.Semantics 𝒮 (sheafTruth _)
  open Sem.At K ι using ( _⊨_ )
  private module A = Sem.Agree K ι
  private module HD = Hyperdoctrine A.H.hyperdoctrine

  Agrees : ∀ {n m} → (Fin n → Fin m) → Vec S m → Vec S n → Type (ℓ-suc ℓ)
  Agrees ρ γ δ = ∀ i → lookup (ρ i) γ ≡ lookup i δ

  ⊨-rename : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n)
             (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ
           → (γ ⊨ renameFo ρ φ) ≡ (δ ⊨ φ)
  ⊨-rename ρ φ γ δ ag =
      sym (A.agree (φ ⟪ ren ρ ⟫) γ)
    ∙ cong (λ h → h (A.look γ)) (HD.sub-lemma φ (ren ρ))
    ∙ cong HD.⟦ φ ⟧ (funExt ag)
    ∙ A.agree φ δ
```

</div>
</details>

