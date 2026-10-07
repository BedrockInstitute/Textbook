```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# An internal graph of uniform satisfaction
<!--zh-->
# 统一满足关系的内部图
<!--ja-->
# 一様な充足関係の内部グラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.SatisfactionGraphSet {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.CodeSet {ℓ} Ωr using ( AllCodes )
open import FOL.Syntax using ( Formula )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( module Table )
open import L.Recursion {ℓ} Ωr using ( Recursion )
open import L.Recursion.Graph {ℓ} Ωr using () renaming ( module Graph to MapGraph )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
module AbsSF = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsSF using () renaming ( _⊨ᵐ_ to _⊨_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module SatGraph (W : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    valOf : (x : S) → x .fst ∈ᵗ (AllCodes W) .fst → S
    valOf x mx = Table.val W W x mx

    valOf≡ : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → valOf x mx ≡ Table.val W W x mx
    valOf≡ x mx = refl
```

```agda
  private
    opaque
      unfolding valOf
      gr : Formula S 2
      gr = Table.graph W W
```

```agda
      defines' : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → ⟨ (valOf x mx ∷ x ∷ []) ⊨ gr ⟩♯
      defines' x mx = Table.funct W W x mx .fst .snd

      only' : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ gr ⟩♯ → y ≡ valOf x mx
      only' x mx y h = sym (Table.val-uniq W W x mx y h)
```

```agda
    M : Recursion
    M = record
      { dom = AllCodes W ; graph = gr
      ; funct = λ x mx → (valOf x mx , defines' x mx)
          , λ { (y , h) → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ gr) .fst .snd) (sym (only' x mx y h)) } }
```

```agda
    module G = MapGraph M using ( F; F-in; pair-out )

  opaque
    pairs : S
    pairs = G.F
```

```agda
    pairs-in : (x : S) (mx : x .fst ∈ᵗ (AllCodes W) .fst) → pr (x .fst) ((valOf x mx) .fst) ∈ᵗ pairs .fst
    pairs-in = G.F-in
```

```agda
    pairs-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ pairs .fst
              → Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (y .fst ≡ (valOf x mx) .fst)
    pairs-out = G.pair-out
```

```agda
    pairs-shape : (e : S) → e .fst ∈ᵗ pairs .fst
                → ∥ Σ[ x ∶ S ] Σ[ mx ∶ x .fst ∈ᵗ (AllCodes W) .fst ] (e .fst ≡ pr (x .fst) ((valOf x mx) .fst)) ∥♯[ ℓ ]
    pairs-shape e h = MapGraph.F-out M (e .fst) h
```
</div>
</details>

