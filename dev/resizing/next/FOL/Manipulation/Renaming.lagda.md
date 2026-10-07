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

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth )
open import FOL.Syntax using ( Term; Formula; var )
open import FOL.Hyperdoctrine using ( Subst; _⟨_⟩ₜ; _⟪_⟫; Hyperdoctrine )
import FOL.Semantics
```

## The syntactic layer

```agda
ren : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Subst {K = K} n m
ren ρ i = var (ρ i)

renameTm : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Term K n → Term K m
renameTm ρ t = t ⟨ ren ρ ⟩ₜ

renameFo : ∀ {ℓc} {K : Type ℓc} {n m} → (Fin n → Fin m) → Formula K n → Formula K m
renameFo ρ φ = φ ⟪ ren ρ ⟫
```

## The semantic layer

```agda
module Sat {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ ℓ))
           {ℓc} {K : Type ℓc} (ι : K → ZFStructure.S 𝒮) where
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
