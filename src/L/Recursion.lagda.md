```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Internalizing recursive definitions in L
<!--zh-->
# L 中递归定义的内部化
<!--ja-->
# L における再帰的定義の内部化
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter internalizes recursive definitions in the constructible universe. A `Recursion`{.Agda} is a domain together with a formula that has exactly one value at each point of the domain; replacement collects the values into the set `table`{.Agda}, from which the value function `val`{.Agda} is read off, with `val-uniq`{.Agda}. The chapter also covers a definition given by a function of the metatheory (`Definition`{.Agda}) and a family indexed by a small type (`smallDom`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中把递归定义内部化。`Recursion`{.Agda} 由一个论域和一个公式组成，该公式在论域的每一点上恰有一个值；替换把这些值收集成集合 `table`{.Agda}，由它读出取值函数 `val`{.Agda}，并有 `val-uniq`{.Agda}。本章还处理由元理论中的函数给出的定义 (`Definition`{.Agda}) 和以小类型为索引的族 (`smallDom`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において再帰的定義を内部化する。`Recursion`{.Agda} は論域と、論域の各点でちょうど一つの値をもつ論理式の組であり、置換によってそれらの値が集合 `table`{.Agda} に集められ、そこから値の関数 `val`{.Agda} が読み取られ、`val-uniq`{.Agda} が成り立つ。メタ理論の関数で与えられる定義 (`Definition`{.Agda}) と、小さい型で添字づけられた族 (`smallDom`{.Agda}) も扱う。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Recursion {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; sepSheaf; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset-mono; isSheafL )
open import L.Ordinal {ℓ} Ωr using ( boundingOrd )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Full {ℓ} Ωr using ( hasReplacementL )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( extract )

module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
record Recursion : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom   : S
    graph : Formula S 2
    funct : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)

smallDom : (X : Type ℓ) (f : X → S) → Σ[ d ∶ S ] ((x : X) → ⟨ f x ∈ˢ d ⟩♯)
smallDom X f = LsetS β oβ , mem
  where
  b : Σ[ β ∶ V♯ ] (IsOrd β × ((x : X) → stage ((f x) .fst) (f x .snd) ∈ᵗ β))
  b = boundingOrd X (λ x → stage ((f x) .fst) (f x .snd))
        (λ x → stage-ord ((f x) .fst) (f x .snd))
  β : V♯
  β = b .fst
  oβ : IsOrd β
  oβ = b .snd .fst
  mem : (x : X) → ⟨ f x ∈ˢ LsetS β oβ ⟩♯
  mem x = Lset-mono {α = β} {β = stage ((f x) .fst) (f x .snd)} (b .snd .snd x)
            (stage-mem ((f x) .fst) (f x .snd))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Of (R : Recursion) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Recursion R public

  private
    Image : S → Ω♯ ℓ
    Image y = ∃̃[ x ∶ S ] (x ∈ˢ dom) ∧̃ ((y ∷ x ∷ []) ⊨ graph)
    r : SetOf Image
    r = hasReplacementL dom graph funct .fst

  table : S
  table = r .fst

  table-mem : (y : S) → (y ∈ˢ table) ≡ Image y
  table-mem = r .snd

  table-in : (x y : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → ⟨ y ∈ˢ table ⟩♯
  table-in x y x∈ h = subst ⟨_⟩♯ (sym (table-mem y)) ∣ x , (x∈ , h) ∣♯

  table-out : (y : S) → ⟨ y ∈ˢ table ⟩♯ → ⟨ Image y ⟩♯
  table-out y h = subst ⟨_⟩♯ (table-mem y) h

  val : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → S
  val x x∈ = funct x x∈ .fst .fst

  val-uniq : (x : S) (x∈ : ⟨ x ∈ˢ dom ⟩♯) (y : S)
           → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → val x x∈ ≡ y
  val-uniq x x∈ y h = cong (λ p → p .fst) (funct x x∈ .snd (y , h))
```

</div>
</details>

```agda
mereFunct : (graph : Formula S 2) (x : S)
          → ∥ Σ[ y ∶ S ] (⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
                        × ((y' : S) → ⟨ (y' ∷ x ∷ []) ⊨ graph ⟩♯ → y' ≡ y)) ∥♯[ ℓ ]
          → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯)
mereFunct graph x t = (u .fst , u .snd .fst)
  , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ graph) .fst .snd) (sym (u .snd .snd (v .fst) (v .snd)))
  where
  Sat : S → hProp (ℓ-suc ℓ)
  Sat y = ((y ∷ x ∷ []) ⊨ graph) .fst
  Uniq : S → hProp (ℓ-suc ℓ)
  Uniq y = ((y' : S) → ⟨ Sat y' ⟩ → y' ≡ y) , isPropΠ λ _ → isPropΠ λ _ → isSetS _ _
  φ : S → hProp (ℓ-suc ℓ)
  φ y = Sat y ∧ Uniq y
  nφ : (y : S) → isNull ℓ (φ y)
  nφ y = null∧ ℓ (Sat y) (Uniq y) (((y ∷ x ∷ []) ⊨ graph) .snd)
    λ P d f y' s → sepSheaf isSheafL P d y' y λ p → f p y' s
  unique : (y y' : S) → ⟨ φ y ⟩ → ⟨ φ y' ⟩ → y ≡ y'
  unique y y' h h' = sym (h .snd y' (h' .fst))
  u : Σ[ y ∶ S ] ⟨ φ y ⟩
  u = extract isSheafL φ nφ unique t
```

```agda
record Definition : Type (ℓ-suc (ℓ-suc ℓ)) where
  field
    dom     : S
    fn      : S → S
    graph   : Formula S 2
    defines : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → ⟨ (fn x ∷ x ∷ []) ⊨ graph ⟩♯
    only    : (x : S) → ⟨ x ∈ˢ dom ⟩♯ → (y : S)
            → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x

asRecursion : Definition → Recursion
asRecursion D = record
  { dom   = D.dom
  ; graph = D.graph
  ; funct = λ x x∈ → (D.fn x , D.defines x x∈)
          , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ D.graph) .fst .snd)
                         (sym (D.only x x∈ (v .fst) (v .snd))) }
  where module D = Definition D
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Image (D : Definition) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Definition D public
  private module R = Of (asRecursion D)

  table : S
  table = R.table
```

</div>
</details>

