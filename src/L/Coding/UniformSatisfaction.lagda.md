```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Uniform satisfaction over all codes
<!--zh-->
# 全部编码上的一致满足关系
<!--ja-->
# 全コード上の一様な充足関係
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter turns the satisfaction graph into a recursion `satRec`{.Agda} on the set `AllCodes`{.Agda}, which gives one value at every code, the uniform satisfaction. It proves with `val-at`{.Agda} that this value at the key of a formula is the set `Sat`{.Agda} of that formula, and with `val-sat`{.Agda} that membership in it agrees with semantic satisfaction. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章把满足关系图变成 `AllCodes`{.Agda} 之集上的递归 `satRec`{.Agda}，它在每个码处给出一个取值，即一致满足关系。本章用 `val-at`{.Agda} 证明，该取值在一条公式的键处恰是这条公式的集合 `Sat`{.Agda}，并用 `val-sat`{.Agda} 证明属于该取值与语义上的满足关系一致。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は充足関係のグラフを、集合 `AllCodes`{.Agda} 上の再帰 `satRec`{.Agda} に変える。この再帰はすべての符号に一つずつ値を与え、これが一様な充足関係である。`val-at`{.Agda} により、論理式の鍵でのこの値がその論理式の集合 `Sat`{.Agda} であることを、`val-sat`{.Agda} により、この値への所属が意味論的な充足関係と一致することを証明する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.UniformSatisfaction {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapFo-comp )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Coding.Model {ℓ} Ωr using ( domAt; domAt-intro; domAt-out )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} Ωr
  using ( intoL; asConst; Sat-spec ) renaming ( graph to envGraph )
open import L.Coding.SatisfactionTable {ℓ} Ωr
  using ( keyʟ; slot; satTable; total; inSlot; entry-in )
open import L.Coding.SlotClosure {ℓ} Ωr using ( slotClosed )
open import L.Coding.EnvironmentTower {ℓ} Ωr using ( towerAt; module Tower; module TowerHolds )
open import L.Coding.Quantification {ℓ} Ωr using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.CodeDomain {ℓ} Ωr using ( Tags )
open import L.Coding.PinnedRecursion {ℓ} Ωr using ( module SatSoundC; module SlotHolds ) renaming ( keyBridge to keyBridge' )
open import L.Coding.SatisfactionGraph {ℓ} Ωr using
  ( satGraph; graph-in; graph-out; Bi; Ti; Ci; Ei; NN; ev; numν; numTags )
open import L.Coding.CodeSet {ℓ} Ωr
  using ( keyS; AllCodes; AllCodes-out; key∈AllCodes )
open import L.Recursion {ℓ} Ωr using ( Recursion; mereFunct; module Of )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = recΩ (Path♯ u v , nullPath u v) f t
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    keyIn : ∀ {n} → Formula ⟪ A .fst ⟫ n → S
    keyIn ψ = keyS A ψ

    keyIn≡ : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n) → (keyIn ψ) .fst ≡ (keyS A ψ) .fst
    keyIn≡ ψ = refl

    keyIn∈ : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n) → ⟨ keyIn ψ ∈ˢ AllCodes A ⟩♯
    keyIn∈ ψ = key∈AllCodes A ψ
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  keyBridge : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            → (keyS A ψ) .fst ≡ (keyʟ (mapFo (asConst A) ψ)) .fst
  keyBridge = keyBridge' A
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  fr : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → Vec S (14 + n)
  fr φ γ = ev numν (Tower.tower B) (slot B φ) (satTable B φ) B γ

  frTags : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → Tags (fr φ γ) NN
  frTags φ γ = numTags (Tower.tower B) (slot B φ) (satTable B φ) B γ

  frTow : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → ⟨ fr φ γ ⊨ towerAt Ei Bi (NN f0) ⟩♯
  frTow φ γ = TowerHolds.holds Ei Bi (NN f0) (fr φ γ) B refl refl refl

  frDom : ∀ {m n} (φ : Formula S m) (γ : Vec S n) → ⟨ fr φ γ ⊨ domAt Ti Ci ⟩♯
  frDom φ γ = domAt-intro Ti Ci (fr φ γ)
    (λ z → (λ h → recΩ (z .fst ∈ (slot B φ) .fst)
              (λ { (w , hw) → inSlot B φ (z .fst) (w .fst) hw }) h)
         , (λ h → total B φ (z .fst) h))
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A B : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
```

```agda
    toB : ∀ {n} → Formula ⟪ B .fst ⟫ n → Formula S n
    toB = mapFo (asConst B)

    exists : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) → x .fst ≡ (keyʟ (toB ψ)) .fst
           → ⟨ (Sat B (toB ψ) ∷ x ∷ []) ⊨ satGraph B ⟩♯
    exists {n} ψ x k = graph-in B x (Sat B (toB ψ))
      ∣ numν
      , (Tower.tower B
      , (slot B (toB ψ)
      , (satTable B (toB ψ)
      , (B
      , (refl
      , (frTags B (toB ψ) δ2
      , (frTow B (toB ψ) δ2
      , (slotClosed B (toB ψ) (Tower.tower B ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
            ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ Sat B (toB ψ) ∷ x ∷ [])
      , (frDom B (toB ψ) δ2
      , (subst (λ w → pr w ((Sat B (toB ψ)) .fst) ∈ᵗ (satTable B (toB ψ)) .fst) (sym k)
            (entry-in B (toB ψ))
      , SlotHolds.holds B Ti Bi Ci Ei NN (fr B (toB ψ) δ2) refl
          (frTags B (toB ψ) δ2) (frTow B (toB ψ) δ2) ψ refl refl)))))))))) ∣♯
      where δ2 = Sat B (toB ψ) ∷ x ∷ []

    unique : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) → x .fst ≡ (keyʟ (toB ψ)) .fst
           → (y : S) → ⟨ (y ∷ x ∷ []) ⊨ satGraph B ⟩♯ → y ≡ Sat B (toB ψ)
    unique {n} ψ x k y hy = Σ≡Prop (λ v → (isL v) .snd)
      (recP (y .fst) ((Sat B (toB ψ)) .fst)
        (λ { (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12))))))))))) →
          SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b (y ∷ x ∷ [])) B eb tg hE hc h12
            ψ (subst (λ u → u ∈ᵗ C .fst) (k ∙ sym (keyBridge' B ψ))
                 (domAt-out Ti Ci (ev ν E C T b (y ∷ x ∷ [])) hd x y ha)) y
            (subst (λ u → pr u (y .fst) ∈ᵗ T .fst) (k ∙ sym (keyBridge' B ψ)) ha) })
        (graph-out B x y hy))
```

```agda
  satRec : Recursion
  Recursion.dom satRec = AllCodes B
  Recursion.graph satRec = satGraph B
  Recursion.funct satRec x x∈ = mereFunct (satGraph B) x
    (map♯
      (λ { (n , ψ , q) → Sat B (toB ψ)
         , ( exists ψ x (q ∙ keyBridge' B ψ)
           , unique ψ x (q ∙ keyBridge' B ψ) ) })
      (AllCodes-out B x x∈))

  module Table = Of satRec
```

```agda
  val-at : ∀ {n} (ψ : Formula ⟪ B .fst ⟫ n) (x : S) (x∈ : ⟨ x ∈ˢ AllCodes B ⟩♯)
         → x .fst ≡ (keyS B ψ) .fst
         → Table.val x x∈ ≡ Sat B (toB ψ)
  val-at ψ x x∈ q =
    Table.val-uniq x x∈ (Sat B (toB ψ)) (exists ψ x (q ∙ keyBridge' B ψ))
```
</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module DA = DefOf (A .fst)
  open DA using ( _⊨ᵐ_ )

  val-sat : ∀ {n} (ψ : Formula ⟪ A .fst ⟫ n)
            (x : S) (x∈ : ⟨ x ∈ˢ AllCodes A ⟩♯) → x .fst ≡ (keyS A ψ) .fst
          → (δ : Vec DA.SM n) (z : S) → z .fst ≡ envGraph A δ
          → (z ∈ˢ Table.val A A x x∈) ≡ (δ ⊨ᵐ ψ)
  val-sat ψ x x∈ q δ z qz =
      cong (z ∈ˢ_)
        (val-at A A ψ x x∈ q ∙ cong (Sat A) (sym (mapFo-comp DA.ι (intoL A) ψ)))
    ∙ Sat-spec A (mapFo DA.ι ψ) δ z qz
    ∙ ⊨-map DA.𝒮M DA.ι id ψ δ
```
</div>
</details>

