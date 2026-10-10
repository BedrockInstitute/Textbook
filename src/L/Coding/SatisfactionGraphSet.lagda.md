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
open import Base.Resizing using ( NullResizing; Ω♯Resizing )
```

<!--en-->
For a constructible set, this chapter collects the uniform satisfaction values into one element `pairs`{.Agda} of the constructible universe, whose members are exactly the ordered pairs of a code in `AllCodes`{.Agda} with its satisfaction value. This is an instance of replacement applied to the uniquely valued graph formula, and it gives uniform satisfaction an internal graph. The chapter is parameterized by a universe level `ℓ`{.Agda} and by the two principles the development assumes beyond Cubical Agda: `nr`{.Agda}, an instance of null resizing, and `Ω♯r`{.Agda}, an instance of Ω♯-resizing.
<!--zh-->
对于一个可构造集合，本章把一致满足关系的各个取值汇集成可构造宇宙的一个元素 `pairs`{.Agda}，其成员恰是 `AllCodes`{.Agda} 中的码与它的满足关系取值所成的有序对。这是把替换公理用于取值唯一的图公式的一个实例，它给一致满足关系提供了内部的图。本章以宇宙等级 `ℓ`{.Agda}、零化命题降级 `nr`{.Agda} 和 Ω♯ 降级 `Ω♯r`{.Agda} 为参数；后两者是本书在 Cubical Agda 之外假设的仅有的两条原理。
<!--ja-->
構成可能集合に対して、本章は一様な充足関係の値を、構成可能宇宙の一つの要素 `pairs`{.Agda} に集める。その要素は、`AllCodes`{.Agda} の符号とその充足関係の値の順序対にちょうど一致する。これは値が一意なグラフの論理式に置換公理を適用した例であり、一様な充足関係に内部のグラフを与える。本章は宇宙レベル `ℓ`{.Agda}、零化命題リサイズ `nr`{.Agda}、Ω♯ リサイズ `Ω♯r`{.Agda} を引数にとる。後の二つは、本書が Cubical Agda に加えて仮定するただ二つの原理である。
<!--/-->

```agda
module L.Coding.SatisfactionGraphSet {ℓ : Level} (nr : NullResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_] )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮ʟ; isL; isL-trans )
open import L.Coding.CodeSet {ℓ} nr Ω♯r using ( AllCodes )
open import FOL.Syntax using ( Formula )
open import L.Coding.UniformSatisfaction {ℓ} nr Ω♯r using ( module Table )
open import L.Recursion {ℓ} nr Ω♯r using ( Recursion )
open import L.Recursion.Graph {ℓ} nr Ω♯r using () renaming ( module Graph to MapGraph )
```

```agda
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

