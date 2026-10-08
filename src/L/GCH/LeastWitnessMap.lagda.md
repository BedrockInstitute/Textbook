```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The least-witness map inside a constructible stage
<!--zh-->
# 可构造层内的最小见证映射
<!--ja-->
# 構成可能な段階における最小の証人の写像
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter turns pointwise existence of witnesses into a definable map. When, for each element of a set, some member of a stage satisfying a formula exists as a sheaf existential, the least such member under the canonical well-ordering of the stage is selected, the selection is expressed by a formula, and its graph is collected as a set of the constructible universe (`Dmap`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把逐点的见证存在性转化为可定义映射。若对集合的每个元素，在层化存在量化的意义下存在该[层]{.term-ref #stage}中满足某条公式的元素，则按该[层]{.term-ref #stage}的典范良序选取其中最小者，用公式表达这一选取，并把它的图收集为可构造宇宙的集合 (`Dmap`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、各点での証人の存在を定義可能な写像に変える。集合の各要素に対し、ある論理式を満たす段階の要素が層化存在量化の意味で存在するとき、その段階の正準整列順序に関して最小のものを選び、この選択を論理式で表し、そのグラフを構成可能宇宙の集合として集める (`Dmap`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.LeastWitnessMap {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; isSheaf; ∥_∥♯[_]; rec♯; map♯; isSheafΣnull )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; ¬̇_; ∀̇∈ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; isSheafV♯; nullPath )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset→isL; L≡ )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( isL-ord )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS )
open import L.Choice.StageOrders {ℓ} Ω♯⁺r using ( orderAt; relOf ) renaming ( Mem to MemOf )
open import L.Choice.InternalWellOrder {ℓ} Ω♯⁺r using ( relL; relL-fill; relL-rep )
import L.WellOrder.Base {ℓ} as WO
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯; IsLeast; lt; eq; gt ) renaming ( Tri to Tri∙ )
open import L.DefinableInjection {ℓ} Ω♯⁺r using ( DefinableMap; module Graph )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appC; appC-adequate )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using ( i0; i1 )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Least (γ : V♯) (oγ : IsOrd γ) (X : S) (P : Formula S 2)
  (have : (x : S) → x .fst ∈ᵗ X .fst
        → ∥ Σ[ w ∶ S ] ((w .fst ∈ᵗ Lset γ) × ⟨ (w ∷ x ∷ []) ⊨ P ⟩♯) ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    Lγ : S
    Lγ = LsetS γ oγ

    Lγ-fst : Lγ .fst ≡ Lset γ
    Lγ-fst = refl

    hγ : ⟨ isL γ ⟩
    hγ = isL-ord γ oγ

  Rγ : S
  Rγ = relL γ hγ oγ

  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ X .fst
```

```agda
  private
    Mγ : Type (ℓ-suc ℓ)
    Mγ = MemOf (Lset γ)

    memS : Mγ → S
    memS c = c .fst , Lset→isL γ oγ (c .fst) (c .snd)

    setMγ : isSet Mγ
    setMγ = isSetΣ trunc (λ x → isProp→isSet ((x ∈ Lset γ) .fst .snd))

    sheafMγ : isSheaf ℓ Mγ
    sheafMγ = isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset γ) .fst) (λ x → (x ∈ Lset γ) .snd)

    module LW = WO.Least Ω♯⁺r (orderAt γ oγ) setMγ sheafMγ

    At : S → S → Ω♯⁺ ℓ
    At w x = (w ∷ x ∷ []) ⊨ P

    Good : S → Mγ → Ω♯⁺ ℓ
    Good x c = At (memS c) x

    toMem : (x w : S) (hw : w .fst ∈ᵗ Lset γ) → ⟨ At w x ⟩♯ → ⟨ Good x (w .fst , hw) ⟩♯
    toMem x w hw = subst (λ v → ⟨ At v x ⟩♯) (L≡ refl)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Sel (x : S) (m : Mem x) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      nonempty : ∥ Σ[ c ∶ Mγ ] ⟨ Good x c ⟩♯ ∥♯[ ℓ ]
      nonempty = map♯ (λ { (w , hw , hp) → (w .fst , hw) , toMem x w hw hp }) (have x m)

    opaque
      pick : Σ[ c ∶ Mγ ] IsLeast (orderAt γ oγ) (Good x) c
      pick = LW.leastOf (Good x) nonempty

      c : Mγ
      c = pick .fst

      c-good : ⟨ Good x c ⟩♯
      c-good = pick .snd .fst

      minimal : (c' : Mγ) → ⟨ Good x c' ⟩♯ → relOf (orderAt γ oγ) c' c → ⊥₀
      minimal = pick .snd .snd

    e : S
    e = memS c

    e-holds : ⟨ (e ∷ x ∷ []) ⊨ P ⟩♯
    e-holds = c-good

    e∈Lγ : e .fst ∈ᵗ Lset γ
    e∈Lγ = c .snd
```

</div>
</details>

```agda
  fn : (x : S) → Mem x → S
  fn x m = Sel.e x m

  fn-holds : (x : S) (m : Mem x) → ⟨ (fn x m ∷ x ∷ []) ⊨ P ⟩♯
  fn-holds x m = Sel.e-holds x m

  fn-in : (x : S) (m : Mem x) → (fn x m) .fst ∈ᵗ Lset γ
  fn-in x m = Sel.e∈Lγ x m

  fn-least : (x : S) (m : Mem x) (w' : S) → w' .fst ∈ᵗ Lset γ → ⟨ (w' ∷ x ∷ []) ⊨ P ⟩♯
           → pr (w' .fst) ((fn x m) .fst) ∈ᵗ Rγ .fst → ⊥₀
  fn-least x m w' hw' hp hr = Sel.minimal x m (w' .fst , hw') (toMem x w' hw' hp)
    (relL-rep γ hγ oγ (w' .fst , hw') (Sel.c x m) hr)
```

```agda
  TWit : (w x : S) → Type (ℓ-suc ℓ)
  TWit w x =
      ⟨ (w ∷ x ∷ []) ⊨ P ⟩♯
    × w .fst ∈ᵗ Lset γ
    × ((w' : S) → w' .fst ∈ᵗ Lset γ → ⟨ (w' ∷ x ∷ []) ⊨ P ⟩♯
        → pr (w' .fst) (w .fst) ∈ᵗ Rγ .fst → ⊥₀)

  fn-unique : (x : S) (m : Mem x) (w : S) → TWit w x → w .fst ≡ (fn x m) .fst
  fn-unique x m w (hp , hw , mn) =
    rec♯ ((w .fst ≡ (fn x m) .fst) , trunc (w .fst) ((fn x m) .fst))
      (nullPath (w .fst) ((fn x m) .fst)) go
      (SWO♯.tri∙ (orderAt γ oγ) c' (Sel.c x m))
    where
    c' : Mγ
    c' = w .fst , hw

    go : Tri∙ (relOf (orderAt γ oγ) c' (Sel.c x m)) (c' ≡ Sel.c x m)
              (relOf (orderAt γ oγ) (Sel.c x m) c')
       → w .fst ≡ (fn x m) .fst
    go (lt k) = ⊥₀-rec (Sel.minimal x m c' (toMem x w hw hp) k)
    go (eq q) = cong (λ p → p .fst) q
    go (gt k) = ⊥₀-rec (mn (fn x m) (fn-in x m) (fn-holds x m)
      (relL-fill γ hγ oγ (Sel.c x m) c' k))
```

```agda
  private
    ρ : Fin 2 → Fin 3
    ρ zero       = zero
    ρ (suc zero) = suc (suc zero)

    ag : (w' w x : S) → Ren.Agrees ρ (w' ∷ w ∷ x ∷ []) (w' ∷ x ∷ [])
    ag w' w x zero       = refl
    ag w' w x (suc zero) = refl
```

```agda
  opaque
    private
      leastFo : Formula S 2
      leastFo = ∀̇∈ (con Lγ) (¬̇ (appC Rγ i0 i1 ∧̇ renameFo ρ P))

      ren : (w' w x : S)
          → ((w' ∷ w ∷ x ∷ []) ⊨ renameFo ρ P) ≡ ((w' ∷ x ∷ []) ⊨ P)
      ren w' w x = Ren.⊨-rename ρ P (w' ∷ w ∷ x ∷ []) (w' ∷ x ∷ []) (ag w' w x)

    fo : Formula S 2
    fo = P ∧̇ ((var i0 ∈̇ con Lγ) ∧̇ leastFo)

    fo-out : (w x : S) → ⟨ (w ∷ x ∷ []) ⊨ fo ⟩♯ → TWit w x
    fo-out w x (hp , (hl , hm)) =
        hp
      , subst (λ v → w .fst ∈ᵗ v) Lγ-fst hl
      , λ w' hw' hp' hr → lower (hm w' (subst (λ v → w' .fst ∈ᵗ v) (sym Lγ-fst) hw')
          ( subst ⟨_⟩♯ (sym (appC-adequate Rγ i0 i1 (w' ∷ w ∷ x ∷ []))) hr
          , subst ⟨_⟩♯ (sym (ren w' w x)) hp' ))

    fo-in : (w x : S) → TWit w x → ⟨ (w ∷ x ∷ []) ⊨ fo ⟩♯
    fo-in w x (hp , hl , mn) =
        hp
      , subst (λ v → w .fst ∈ᵗ v) (sym Lγ-fst) hl
      , λ w' hw' hc → lift (mn w' (subst (λ v → w' .fst ∈ᵗ v) Lγ-fst hw')
          (subst ⟨_⟩♯ (ren w' w x) (hc .snd))
          (subst ⟨_⟩♯ (appC-adequate Rγ i0 i1 (w' ∷ w ∷ x ∷ [])) (hc .fst)))
```

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = X ; cod = Lγ ; fn = fn
    ; into = λ x m → subst (λ v → (fn x m) .fst ∈ᵗ v) (sym Lγ-fst) (fn-in x m)
    ; graph = fo
    ; defines = λ x m → fo-in (fn x m) x (fn-holds x m , fn-in x m , fn-least x m)
    ; only = λ x m w h → L≡ (fn-unique x m w (fo-out w x h)) }

  private module Gr = Graph Dmap using ( F; F-in; pair-out )

  T : S
  T = Gr.F

  T-in : (x : S) (m : Mem x) → pr (x .fst) ((fn x m) .fst) ∈ᵗ T .fst
  T-in = Gr.F-in

  T-out : (x w : S) → pr (x .fst) (w .fst) ∈ᵗ T .fst
        → Σ[ m ∶ Mem x ] (w .fst ≡ (fn x m) .fst)
  T-out = Gr.pair-out
```

</div>
</details>

