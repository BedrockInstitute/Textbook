```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# A formula for the definable power set
<!--zh-->
# 可定义幂集的公式
<!--ja-->
# 定義可能な冪集合を表す論理式
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter writes `DefAt`{.Agda}, a formula that holds when one set is the definable power set of another, the carrier occupying a variable slot rather than a constant. Its members are the subsets cut out of the carrier by codes of one-variable formulas through uniform satisfaction, and `DefAt-stage`{.Agda} proves that at a stage of the constructible hierarchy the formula expresses exactly the definable power set of that stage. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章写出 `DefAt`{.Agda}，这条公式在一个集合是另一个集合的可定义幂集时成立，其中载体占据变元槽位而不是常元。它的成员是由一元公式的码经一致满足关系从载体中截出的子集，而 `DefAt-stage`{.Agda} 证明：在可构造层级的某一层上，该公式所表达的恰是这一层的可定义幂集。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は論理式 `DefAt`{.Agda} を書き下す。これは、ある集合が別の集合の定義可能な冪集合であるときに成り立ち、台は定数ではなく変数のスロットに置かれる。その要素は、一変数の論理式の符号から一様な充足関係を通して台から切り出される部分集合であり、`DefAt-stage`{.Agda} は、構成可能階層のある段階でこの論理式が表すのがその段階の定義可能な冪集合ちょうどであることを証明する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Coding.DefinablePowerSet {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality; Path♯; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( #_ )
open import V.Coding {ℓ} Ωr using ( pr )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; 𝒟ₒ; 𝒟ₒ-intro; 𝒟ₒ-inv )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Axioms.Basic {ℓ} Ωr using ( 𝒟ₒ→isL; LsetS )
open import L.Coding.Model {ℓ} Ωr using ( domAt-out )
open import L.Coding.Expressions {ℓ} Ωr using ( extAt; extAt-out; extAt-in; extAt-in-both; tagAtL; tagAtL-adequate )
open import L.Coding.Environment {ℓ} Ωr using ( env )
open import L.Coding.FormulaRecovery {ℓ} Ωr using ( keyOf; keyOf-fst )
open import L.Coding.CodeSet {ℓ} Ωr
  using ( keyArityAtL; keyArityAtL-in; keyArityAtL-out; hasWitnessAt
        ; codeS; keyS; witnessAt-in; witnessAt-out )
open import L.Coding.SatisfactionGraph {ℓ} Ωr
  using ( satGraphAt; GraphWitAt; graphAt-in; graphAt-out
        ; Bi; Ti; Ci; Ei; NN; ev; numν )
open import L.Coding.EnvironmentTower {ℓ} Ωr using ( module Tower )
open import L.Coding.Quantification {ℓ} Ωr using ( f0; f1; f2; f3; f4; f5; f6; f7; f8; f9 )
open import L.Coding.PinnedRecursion {ℓ} Ωr using ( module SatSoundC; module SlotHolds )
open import L.Coding.SatisfactionTable {ℓ} Ωr
  using ( keyʟ; slot; satTable; entry-in )
open import L.Coding.SlotClosure {ℓ} Ωr using ( slotClosed )
open import L.Coding.Satisfaction {ℓ} Ωr using ( Sat )
open import L.Coding.SatisfactionBridge {ℓ} Ωr using ( asConst; defSet-Sat )
open import L.Coding.UniformSatisfaction {ℓ} Ωr using ( keyBridge; fr; frTags; frTow; frDom )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = recΩ (Path♯ u v , nullPath u v) f t
```

```agda
envOne : V♯ → V♯
envOne y = env {1} (λ _ → y)

envOneAt : ∀ {n} → Fin n → Fin n → Formula S n
envOneAt e y = extAt e (tagAtL zero 0 (suc y))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (e y : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    E : S
    E = lookup e γ

    v : V♯
    v = (lookup y γ) .fst

    readEntry : (z : S) → z .fst ∈ᵗ envOne v → z .fst ≡ pr (# 0) v
    readEntry z = recP (z .fst) (pr (# 0) v)
      (λ { (lift zero , q) → sym q ; (lift (suc ()) , _) })

    entry∈ : (z : S) → z .fst ≡ pr (# 0) v → z .fst ∈ᵗ envOne v
    entry∈ z q = ∣ lift zero , sym q ∣♯

  envOneAt-in : E .fst ≡ envOne v → ⟨ γ ⊨ envOneAt e y ⟩♯
  envOneAt-in q = extAt-in-both e (tagAtL zero 0 (suc y)) γ fwd bwd
    where
    fwd : (z : S) → z .fst ∈ᵗ E .fst → ⟨ (z ∷ γ) ⊨ tagAtL zero 0 (suc y) ⟩♯
    fwd z z∈ = subst ⟨_⟩♯ (sym (tagAtL-adequate zero 0 (suc y) (z ∷ γ)))
      (readEntry z (subst (λ w → z .fst ∈ᵗ w) q z∈))

    bwd : (z : S) → ⟨ (z ∷ γ) ⊨ tagAtL zero 0 (suc y) ⟩♯ → z .fst ∈ᵗ E .fst
    bwd z h = subst (λ w → z .fst ∈ᵗ w) (sym q)
      (entry∈ z (subst ⟨_⟩♯ (tagAtL-adequate zero 0 (suc y) (z ∷ γ)) h))

  envOneAt-out : ⟨ γ ⊨ envOneAt e y ⟩♯ → E .fst ≡ envOne v
  envOneAt-out h = extensionality (E .fst) (envOne v) sub₁ sub₂
    where
    sub₁ : (w : V♯) → w ∈ᵗ E .fst → w ∈ᵗ envOne v
    sub₁ w w∈ = entry∈ wS (subst ⟨_⟩♯
        (tagAtL-adequate zero 0 (suc y) (wS ∷ γ))
        (extAt-out e (tagAtL zero 0 (suc y)) γ h wS w∈))
      where
      wS : S
      wS = w , isL-trans {x = E .fst} {y = w} w∈ (E .snd)

    sub₂ : (w : V♯) → w ∈ᵗ envOne v → w ∈ᵗ E .fst
    sub₂ w = recΩ (w ∈ E .fst)
        (λ { (lift zero , q) →
               subst (λ u → u ∈ᵗ E .fst) (keyOf-fst 0 (lookup y γ) ∙ q) hasKey
           ; (lift (suc ()) , _) })
      where
      hasKey : (keyOf 0 (lookup y γ)) .fst ∈ᵗ E .fst
      hasKey = extAt-in e (tagAtL zero 0 (suc y)) γ h (keyOf 0 (lookup y γ))
        (subst ⟨_⟩♯
          (sym (tagAtL-adequate zero 0 (suc y) (keyOf 0 (lookup y γ) ∷ γ)))
          (keyOf-fst 0 (lookup y γ)))
```
</div>
</details>

```agda
DefinesAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
DefinesAt x w v = extAt x ( (var zero ∈̇ var (suc w))
                          ∧̇ ∃̇ ( envOneAt zero (suc zero)
                               ∧̇ (var zero ∈̇ var (suc (suc v))) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ {n : ℕ} (x w v : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    inner : Formula S (suc n)
    inner = ∃̇ (envOneAt zero (suc zero) ∧̇ (var zero ∈̇ var (suc (suc v))))

    body : Formula S (suc n)
    body = (var zero ∈̇ var (suc w)) ∧̇ inner

    Holds : S → Type (ℓ-suc ℓ)
    Holds z = z .fst ∈ᵗ (lookup w γ) .fst
              × envOne (z .fst) ∈ᵗ (lookup v γ) .fst

    readInner : (z : S) → ⟨ (z ∷ γ) ⊨ inner ⟩♯
              → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
    readInner z = recΩ (envOne (z .fst) ∈ (lookup v γ) .fst) step
      where
      step : Σ[ E ∶ S ] ⟨ (E ∷ z ∷ γ)
               ⊨ (envOneAt zero (suc zero) ∧̇ (var zero ∈̇ var (suc (suc v)))) ⟩♯
           → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
      step (E , (hE , E∈)) = subst (λ u → u ∈ᵗ (lookup v γ) .fst)
        (envOneAt-out zero (suc zero) (E ∷ z ∷ γ) hE) E∈

    fillInner : (z : S) → envOne (z .fst) ∈ᵗ (lookup v γ) .fst
              → ⟨ (z ∷ γ) ⊨ inner ⟩♯
    fillInner z h =
      ∣ E , (envOneAt-in zero (suc zero) (E ∷ z ∷ γ) refl , h) ∣♯
      where
      E : S
      E = envOne (z .fst)
        , isL-trans {x = (lookup v γ) .fst} {y = envOne (z .fst)} h
            ((lookup v γ) .snd)

  DefinesAt-out : ⟨ γ ⊨ DefinesAt x w v ⟩♯
                → (z : S) → z .fst ∈ᵗ (lookup x γ) .fst → Holds z
  DefinesAt-out h z z∈ = hz .fst , readInner z (hz .snd)
    where
    hz : ⟨ (z ∷ γ) ⊨ body ⟩♯
    hz = extAt-out x body γ h z z∈

  DefinesAt-in : ⟨ γ ⊨ DefinesAt x w v ⟩♯
               → (z : S) → Holds z → z .fst ∈ᵗ (lookup x γ) .fst
  DefinesAt-in h z (hw , hv) =
    extAt-in x body γ h z (hw , fillInner z hv)

  DefinesAt-both : ((z : S) → z .fst ∈ᵗ (lookup x γ) .fst → Holds z)
                 → ((z : S) → Holds z → z .fst ∈ᵗ (lookup x γ) .fst)
                 → ⟨ γ ⊨ DefinesAt x w v ⟩♯
  DefinesAt-both f g = extAt-in-both x body γ
    (λ z z∈ → f z z∈ .fst , fillInner z (f z z∈ .snd))
    (λ z h → g z (h .fst , readInner z (h .snd)))
```
</div>
</details>

```agda
isCodeAt : ∀ {n} → Fin n → Fin n → Formula S n
isCodeAt c w = keyArityAtL c 1 ∧̇ hasWitnessAt w c
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  codeAt-in : ∀ {n} (c w : Fin n) (γ : Vec S n)
            → (lookup w γ) .fst ≡ A .fst
            → (ψ : Formula ⟪ A .fst ⟫ 1) → (lookup c γ) .fst ≡ (keyS A ψ) .fst
            → ⟨ γ ⊨ isCodeAt c w ⟩♯
  codeAt-in c w γ qw ψ qc =
    keyArityAtL-in c 1 γ (codeS A ψ) qc , witnessAt-in A w c γ ψ qw qc

  codeAt-out : ∀ {n} (c w : Fin n) (γ : Vec S n)
             → (lookup w γ) .fst ≡ A .fst
             → ⟨ γ ⊨ isCodeAt c w ⟩♯
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ]
                   ((lookup c γ) .fst ≡ (keyS A ψ) .fst)) ∥♯[ ℓ ]
  codeAt-out c w γ qw (hk , hw) =
    bind♯ (keyArityAtL-out c 1 γ hk) step
    where
    step : Σ[ z ∶ S ] ((lookup c γ) .fst ≡ pr (# 1) (z .fst))
         → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ]
               ((lookup c γ) .fst ≡ (keyS A ψ) .fst)) ∥♯[ ℓ ]
    step (z , qz) = witnessAt-out A w c γ qw hw 1 z qz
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
  private
    toB : ∀ {n} → Formula ⟪ B .fst ⟫ n → Formula S n
    toB = mapFo (asConst B)

  graphAt-holds : ∀ {m n} (ψ : Formula ⟪ B .fst ⟫ m) (w c v : Fin n) (γ : Vec S n)
                → (lookup w γ) .fst ≡ B .fst
                → (lookup c γ) .fst ≡ (keyʟ (toB ψ)) .fst
                → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
                → ⟨ γ ⊨ satGraphAt w c v ⟩♯
  graphAt-holds {m} {n} ψ w c v γ qw qc qv = graphAt-in w c v γ
    ∣ numν
    , (Tower.tower B
    , (slot B φ
    , (satTable B φ
    , (B
    , (sym qw
    , (frTags B φ γ
    , (frTow B φ γ
    , (slotClosed B φ (Tower.tower B ∷ numν f0 ∷ numν f1 ∷ numν f2 ∷ numν f3
         ∷ numν f4 ∷ numν f5 ∷ numν f6 ∷ numν f7 ∷ numν f8 ∷ numν f9 ∷ γ)
    , (frDom B φ γ
    , (entry
    , SlotHolds.holds B Ti Bi Ci Ei NN (fr B φ γ) refl
        (frTags B φ γ) (frTow B φ γ) ψ refl refl)))))))))) ∣♯
    where
    φ : Formula S m
    φ = toB ψ

    entry : pr ((lookup c γ) .fst) ((lookup v γ) .fst) ∈ᵗ (satTable B φ) .fst
    entry = subst2 (λ a b → pr a b ∈ᵗ (satTable B φ) .fst)
      (sym qc) (sym qv) (entry-in B φ)

  graphAt-unique : ∀ {m n} (ψ : Formula ⟪ B .fst ⟫ m) (w c v : Fin n) (γ : Vec S n)
                 → (lookup w γ) .fst ≡ B .fst
                 → (lookup c γ) .fst ≡ (keyʟ (toB ψ)) .fst
                 → ⟨ γ ⊨ satGraphAt w c v ⟩♯
                 → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
  graphAt-unique {m} {n} ψ w c v γ qw qc h =
    recP ((lookup v γ) .fst) ((Sat B (toB ψ)) .fst) step
      (graphAt-out w c v γ h)
    where
    step : GraphWitAt w c v γ → (lookup v γ) .fst ≡ (Sat B (toB ψ)) .fst
    step (ν , (E , (C , (T , (b , (eb , (tg , (hE , (hc , (hd , (ha , h12)))))))))))
      = SatSoundC.pinned Ti Bi Ci Ei NN (ev ν E C T b γ) B (eb ∙ qw) tg hE hc h12
          ψ (subst (λ u → u ∈ᵗ C .fst) (qc ∙ sym (keyBridge B ψ))
               (domAt-out Ti Ci (ev ν E C T b γ) hd (lookup c γ) (lookup v γ) ha))
          (lookup v γ)
          (subst (λ u → pr u ((lookup v γ) .fst) ∈ᵗ T .fst)
             (qc ∙ sym (keyBridge B ψ)) ha)
```
</div>
</details>

```agda
private
  sh3 : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  sh3 i = suc (suc (suc i))

DefBody : ∀ {n} → Fin n → Formula S (suc (suc (suc n)))
DefBody w = isCodeAt (suc zero) (sh3 w)
            ∧̇ ( satGraphAt (sh3 w) (suc zero) zero
              ∧̇ DefinesAt (suc (suc zero)) (sh3 w) zero )

DefAt : ∀ {n} → Fin n → Fin n → Formula S n
DefAt u w = extAt u (∃̇ (∃̇ (DefBody w)))

DefOK : S → Type (ℓ-suc ℓ)
DefOK A = (x : V♯) → x ∈ᵗ 𝒟ₒ (A .fst) → ⟨ isL x ⟩
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module _ (A : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private module DA = DefOf (A .fst)

  private
    toS : Formula ⟪ A .fst ⟫ 1 → Formula S 1
    toS ψ = mapFo (asConst A) ψ

    defined-membership : (ψ : Formula ⟪ A .fst ⟫ 1) (y : V♯)
                       → (y ∈ DA.defSet ψ)
                       ≡ ((y ∈ A .fst) ∧̃ (envOne y ∈ (Sat A (toS ψ)) .fst))
    defined-membership ψ y = hProp♯≡ out inn
      where
      at : y ∈ᵗ A .fst → (y ∈ DA.defSet ψ) ≡ (envOne y ∈ (Sat A (toS ψ)) .fst)
      at hy = cong (λ u → u ∈ DA.defSet ψ) (sym e)
        ∙ defSet-Sat A ψ m ∙ cong (λ u → envOne u ∈ (Sat A (toS ψ)) .fst) e
        where
        m = ∈-asFiber hy .fst
        e = ∈-asFiber hy .snd
      out : y ∈ᵗ DA.defSet ψ → y ∈ᵗ A .fst × envOne y ∈ᵗ (Sat A (toS ψ)) .fst
      out h = DA.defSet⊆A ψ y h , subst ⟨_⟩♯ (at (DA.defSet⊆A ψ y h)) h
      inn : y ∈ᵗ A .fst × envOne y ∈ᵗ (Sat A (toS ψ)) .fst → y ∈ᵗ DA.defSet ψ
      inn (hy , h) = subst ⟨_⟩♯ (sym (at hy)) h

  fill : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
       → (z : S) (ψ : Formula ⟪ A .fst ⟫ 1) → DA.defSet ψ ≡ z .fst
       → ⟨ (Sat A (toS ψ) ∷ keyS A ψ ∷ z ∷ γ) ⊨ DefBody w ⟩♯
  fill {n} w γ qw z ψ qz = hcode , (hgraph , hdef)
    where
    δ : Vec S (suc (suc (suc n)))
    δ = Sat A (toS ψ) ∷ keyS A ψ ∷ z ∷ γ

    hcode : ⟨ δ ⊨ isCodeAt (suc zero) (sh3 w) ⟩♯
    hcode = codeAt-in A (suc zero) (sh3 w) δ qw ψ refl

    hgraph : ⟨ δ ⊨ satGraphAt (sh3 w) (suc zero) zero ⟩♯
    hgraph = graphAt-holds A ψ (sh3 w) (suc zero) zero δ qw
               (keyBridge A ψ) refl

    Holds : S → Type (ℓ-suc ℓ)
    Holds y = y .fst ∈ᵗ (lookup w γ) .fst
              × envOne (y .fst) ∈ᵗ (Sat A (toS ψ)) .fst

    agrees : (y : S) → (y .fst ∈ z .fst)
           ≡ ((y .fst ∈ (lookup w γ) .fst) ∧̃ (envOne (y .fst) ∈ (Sat A (toS ψ)) .fst))
    agrees y = cong (λ X → y .fst ∈ X) (sym qz)
      ∙ defined-membership ψ (y .fst)
      ∙ cong (λ X → (y .fst ∈ X) ∧̃ (envOne (y .fst) ∈ (Sat A (toS ψ)) .fst)) (sym qw)

    into : (y : S) → y .fst ∈ᵗ z .fst → Holds y
    into y = subst ⟨_⟩♯ (agrees y)

    back : (y : S) → Holds y → y .fst ∈ᵗ z .fst
    back y = subst ⟨_⟩♯ (sym (agrees y))

    hdef : ⟨ δ ⊨ DefinesAt (suc (suc zero)) (sh3 w) zero ⟩♯
    hdef = DefinesAt-both (suc (suc zero)) (sh3 w) zero δ into back

  read : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
       → (z c v : S) → ⟨ (v ∷ c ∷ z ∷ γ) ⊨ DefBody w ⟩♯
       → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
  read {n} w γ qw z c v (hcode , (hgraph , hdef)) =
    bind♯ (codeAt-out A (suc zero) (sh3 w) δ qw hcode) step
    where
    δ : Vec S (suc (suc (suc n)))
    δ = v ∷ c ∷ z ∷ γ

    step : Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (c .fst ≡ (keyS A ψ) .fst)
         → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
    step (ψ , qc) = ∣ ψ , extensionality (DA.defSet ψ) (z .fst) into back ∣♯
      where
      qv : v .fst ≡ (Sat A (toS ψ)) .fst
      qv = graphAt-unique A ψ (sh3 w) (suc zero) zero δ qw
             (qc ∙ keyBridge A ψ) hgraph

      into : (y : V♯) → y ∈ᵗ DA.defSet ψ → y ∈ᵗ z .fst
      into y hy = DefinesAt-in (suc (suc zero)) (sh3 w) zero δ hdef
        (y , isL-trans (DA.defSet⊆A ψ y hy) (A .snd))
        (subst (λ X → y ∈ᵗ X) (sym qw) (h .fst)
        , subst (λ X → envOne y ∈ᵗ X) (sym qv) (h .snd))
        where h = subst ⟨_⟩♯ (defined-membership ψ y) hy

      back : (y : V♯) → y ∈ᵗ z .fst → y ∈ᵗ DA.defSet ψ
      back y hy = subst ⟨_⟩♯ (sym (defined-membership ψ y))
        (subst (λ X → y ∈ᵗ X) qw (h .fst)
        , subst (λ X → envOne y ∈ᵗ X) qv (h .snd))
        where
        h = DefinesAt-out (suc (suc zero)) (sh3 w) zero δ hdef
          (y , isL-trans hy (z .snd)) hy
```

```agda
  private
    describe : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
             → (z : S) → ⟨ (z ∷ γ) ⊨ ∃̇ (∃̇ (DefBody w)) ⟩♯
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
    describe w γ qw z h = bind♯ h viaCode
      where
      Target : Type (ℓ-suc ℓ)
      Target = ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]

      viaValue : (c : S)
               → Σ[ v ∶ S ] ⟨ (v ∷ c ∷ z ∷ γ) ⊨ DefBody w ⟩♯ → Target
      viaValue c (v , hv) = read w γ qw z c v hv

      viaCode : Σ[ c ∶ S ] ⟨ (c ∷ z ∷ γ) ⊨ ∃̇ (DefBody w) ⟩♯ → Target
      viaCode (c , hc) = bind♯ hc (viaValue c)

    assemble : ∀ {n} (w : Fin n) (γ : Vec S n) → (lookup w γ) .fst ≡ A .fst
             → (z : S)
             → ∥ (Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)) ∥♯[ ℓ ]
             → ⟨ (z ∷ γ) ⊨ ∃̇ (∃̇ (DefBody w)) ⟩♯
    assemble w γ qw z = recΩ ((z ∷ γ) ⊨ ∃̇ (∃̇ (DefBody w))) step
      where
      step : Σ[ ψ ∶ Formula ⟪ A .fst ⟫ 1 ] (DA.defSet ψ ≡ z .fst)
           → ⟨ (z ∷ γ) ⊨ ∃̇ (∃̇ (DefBody w)) ⟩♯
      step (ψ , qψ) = ∣ keyS A ψ , ∣ Sat A (toS ψ) , fill w γ qw z ψ qψ ∣♯ ∣♯

  DefAt-in : ∀ {n} (u w : Fin n) (γ : Vec S n)
           → (lookup w γ) .fst ≡ A .fst
           → (lookup u γ) .fst ≡ 𝒟ₒ (A .fst)
           → ⟨ γ ⊨ DefAt u w ⟩♯
  DefAt-in {n} u w γ qw qu = extAt-in-both u Φ γ f g
    where
    Φ : Formula S (suc n)
    Φ = ∃̇ (∃̇ (DefBody w))

    f : (z : S) → z .fst ∈ᵗ (lookup u γ) .fst → ⟨ (z ∷ γ) ⊨ Φ ⟩♯
    f z z∈ = assemble w γ qw z
      (𝒟ₒ-inv (A .fst) (z .fst) (subst (λ X → z .fst ∈ᵗ X) qu z∈))

    g : (z : S) → ⟨ (z ∷ γ) ⊨ Φ ⟩♯ → z .fst ∈ᵗ (lookup u γ) .fst
    g z hz = subst (λ X → z .fst ∈ᵗ X) (sym qu)
      (𝒟ₒ-intro (A .fst) (z .fst) (describe w γ qw z hz))

  DefAt-out : ∀ {n} (u w : Fin n) (γ : Vec S n) → DefOK A
            → (lookup w γ) .fst ≡ A .fst
            → ⟨ γ ⊨ DefAt u w ⟩♯
            → (lookup u γ) .fst ≡ 𝒟ₒ (A .fst)
  DefAt-out {n} u w γ ok qw h =
    extensionality ((lookup u γ) .fst) (𝒟ₒ (A .fst)) sub₁ sub₂
    where
    Φ : Formula S (suc n)
    Φ = ∃̇ (∃̇ (DefBody w))

    sub₁ : (y : V♯) → y ∈ᵗ (lookup u γ) .fst → y ∈ᵗ 𝒟ₒ (A .fst)
    sub₁ y y∈ = 𝒟ₒ-intro (A .fst) y (describe w γ qw yS (extAt-out u Φ γ h yS y∈))
      where
      yS : S
      yS = y , isL-trans {x = (lookup u γ) .fst} {y = y} y∈ ((lookup u γ) .snd)

    sub₂ : (y : V♯) → y ∈ᵗ 𝒟ₒ (A .fst) → y ∈ᵗ (lookup u γ) .fst
    sub₂ y y∈ = extAt-in u Φ γ h yS (assemble w γ qw yS (𝒟ₒ-inv (A .fst) y y∈))
      where
      yS : S
      yS = y , ok y y∈
```
</div>
</details>

```agda
DefAt-stage : (β : V♯) (oβ : IsOrd β) → ∀ {n} (u w : Fin n) (γ : Vec S n)
            → (lookup w γ) .fst ≡ Lset β
            → (γ ⊨ DefAt u w)
              ≡ ( Path♯ ((lookup u γ) .fst) (𝒟ₒ (Lset β))
                , nullPath ((lookup u γ) .fst) (𝒟ₒ (Lset β)) )
DefAt-stage β oβ u w γ qw = hProp♯≡
  (DefAt-out (LsetS β oβ) u w γ (𝒟ₒ→isL β oβ) qw)
  (DefAt-in (LsetS β oβ) u w γ qw)
```

