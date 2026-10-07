```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Separation and replacement, bounded
<!--zh-->
# 有界分离与替换
<!--ja-->
# 有界な分出公理と置換公理
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter proves separation and replacement in the constructible universe for formulas whose quantifiers are bounded, each giving a unique set (`separateΔ₀`{.Agda}, `replaceΔ₀`{.Agda}). Separation finds one stage that contains the constants of the formula and the source set, and carves the subset out there as a definable subset; replacement bounds the image of a functional relation below an ordinal and then separates it. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙中，对量词有界的公式证明分离与替换，各自给出唯一的集合 (`separateΔ₀`{.Agda}、`replaceΔ₀`{.Agda})。分离先找到一个同时包含公式中的常元和源集合的层，并在该层中把子集作为可定义子集截取出来；替换则先把函数式关系的像界定在某个序数之下，再对它作分离。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は構成可能宇宙において、量化子が有界な論理式に対する分出と置換を証明し、それぞれ一意な集合を与える (`separateΔ₀`{.Agda}、`replaceΔ₀`{.Agda})。分出は論理式の定数と元の集合をともに含む一つの段階を見つけ、そこで部分集合を定義可能部分集合として切り出す。置換は関数的な関係の像をある順序数の下に抑え、そのうえで分出する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Axioms.Separation {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∣_∣♯; rec♯; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇
        ; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-∧; δ-∃∈ )
open import FOL.Manipulation.ConstantBounding
  using ( BoundedTm; BoundedFo; BoundedTm-mono; BoundedFo-mono; module Relabel )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
import FOL.Semantics
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( ∅ )
open import L.Definability {ℓ} Ωr using ( module DefOf )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-trans; Lset-mono; 𝒟ₒ; 𝒟ₒ-intro; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( ∅-ord; boundingOrd; bound2 )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS; 𝒟ₒ→isL; uniqueL )
```

```agda
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_; Transitive )
  renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}
module ModelL = FOL.ZFModel 𝒮ʟ
open ModelL using ( SetOf )
module SemV = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open SemV.At V♯ id using () renaming ( _⊨_ to _⊨v_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using ( abs₀ ) renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
ReplImage : (a : S) (φ : Formula S 2) → S → Ω♯ ℓ
ReplImage a φ z = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((x ∷ z ∷ []) ⊨ φ)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module FunctionalImage (a : S) (R : S → S → Ω♯ ℓ)
                       (fc : (x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ R x y ⟩♯)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Mem : Type (ℓ-suc ℓ)
  Mem = Σ[ x ∶ S ] ⟨ x ∈ˢ a ⟩♯

  img : Mem → S
  img p = fc (p .fst) (p .snd) .fst .fst

  img-sat : (p : Mem) → ⟨ R (p .fst) (img p) ⟩♯
  img-sat p = fc (p .fst) (p .snd) .fst .snd

  img-uniq : (p : Mem) (y : S) → ⟨ R (p .fst) y ⟩♯ → img p ≡ y
  img-uniq p y h = cong (λ p → p .fst) (fc (p .fst) (p .snd) .snd (y , h))

  private
    memS : ⟪ a .fst ⟫ → Mem
    memS m = (⟪ a .fst ⟫↪ m , isL-trans (member (a .fst) m) (a .snd)) , member (a .fst) m

    bImg : Σ[ β ∶ V♯ ] (IsOrd β × ((m : ⟪ a .fst ⟫)
             → stage ((img (memS m)) .fst) (img (memS m) .snd) ∈ᵗ β))
    bImg = boundingOrd ⟪ a .fst ⟫
      (λ m → stage ((img (memS m)) .fst) (img (memS m) .snd))
      (λ m → stage-ord ((img (memS m)) .fst) (img (memS m) .snd))

  βimg : V♯
  βimg = bImg .fst

  βimg-ord : IsOrd βimg
  βimg-ord = bImg .snd .fst

  range∈βimg : (x : S) → ⟨ x ∈ˢ a ⟩♯ → (y : S) → ⟨ R x y ⟩♯ → y .fst ∈ᵗ Lset βimg
  range∈βimg x x∈a y h = subst (λ w → w .fst ∈ᵗ Lset βimg) image≡y
    (Lset-mono {α = βimg} {β = stage ((img (memS m)) .fst) (img (memS m) .snd)}
      (bImg .snd .snd m) (stage-mem ((img (memS m)) .fst) (img (memS m) .snd)))
    where
    m : ⟪ a .fst ⟫
    m = ∈-asFiber x∈a .fst
    q : memS m .fst ≡ x
    q = Σ≡Prop (λ z → (isL z) .snd) (∈-asFiber x∈a .snd)
    image≡y : img (memS m) ≡ y
    image≡y = img-uniq (memS m) y (subst (λ z → ⟨ R z y ⟩♯) (sym q) h)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module AtStage (σ : V♯) (oσ : IsOrd σ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module DefC = DefOf (Lset σ)

  Atrans : Transitive DefC.M
  Atrans = Lset-trans σ

  module RefC = DefC.Refine Atrans
  open RefC.Abs using () renaming ( _⊨ᵛ_ to _⊨σ_ )

  Below : S → Type (ℓ-suc ℓ)
  Below c = c .fst ∈ᵗ Lset σ

  module RL = Relabel {K = S} {K' = ⟪ Lset σ ⟫} {W = V♯}
                (λ p → p .fst) ⟪ Lset σ ⟫↪ Below
                (λ c p → ∈-asFiber p .fst)
                (λ c p → ∈-asFiber p .snd)

  satBridge : (φ : Formula S 1) (h : BoundedFo Below φ) (dφ : Δ₀ φ)
              (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
            → ((⟪ Lset σ ⟫↪ m ∷ []) ⊨σ (mapFo DefC.ι (RL.liftFo φ h)))
              ≡ (((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨ φ)
  satBridge φ h dφ m xL =
      ⊨-map 𝒮ᵥ DefC.ι (λ p → p .fst) (RL.liftFo φ h) (⟪ Lset σ ⟫↪ m ∷ [])
    ∙ sym (⊨-map 𝒮ᵥ ⟪ Lset σ ⟫↪ id (RL.liftFo φ h) (⟪ Lset σ ⟫↪ m ∷ []))
    ∙ cong (λ ψ → (⟪ Lset σ ⟫↪ m ∷ []) ⊨v ψ) (RL.liftFo-correct φ h)
    ∙ ⊨-map 𝒮ᵥ (λ p → p .fst) id φ (⟪ Lset σ ⟫↪ m ∷ [])
    ∙ sym (abs₀ dφ ((⟪ Lset σ ⟫↪ m , xL) ∷ []))

  carveSat : (φ : Formula S 1) (h : BoundedFo Below φ) (dφ : Δ₀ φ)
             (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
           → (⟪ Lset σ ⟫↪ m ∈ DefC.defSet (RL.liftFo φ h))
             ≡ (((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨ φ)
  carveSat φ h dφ m xL =
    RefC.abs-defSet (RL.liftFo φ h) (RL.Δ₀-liftFo h dφ) m ∙ satBridge φ h dφ m xL
```

```agda
  opaque
    carve : Formula ⟪ Lset σ ⟫ 1 → V♯
    carve ψ = DefC.defSet ψ

  opaque
    unfolding carve
    carve∈𝒟ₒ : (ψ : Formula ⟪ Lset σ ⟫ 1) → carve ψ ∈ᵗ 𝒟ₒ (Lset σ)
    carve∈𝒟ₒ ψ = 𝒟ₒ-intro (Lset σ) (DefC.defSet ψ) ∣ ψ , refl ∣♯

    carve⊆ : (ψ : Formula ⟪ Lset σ ⟫ 1) (y : V♯) → y ∈ᵗ carve ψ → y ∈ᵗ Lset σ
    carve⊆ ψ y mem = DefC.defSet⊆A ψ y mem

    imageOut : (φ : Formula S 1) (h : BoundedFo Below φ) (dφ : Δ₀ φ)
               (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
             → ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.liftFo φ h)
             → ⟨ ((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨ φ ⟩♯
    imageOut φ h dφ m xL mem = subst ⟨_⟩♯ (carveSat φ h dφ m xL) mem

    imageIn : (φ : Formula S 1) (h : BoundedFo Below φ) (dφ : Δ₀ φ)
              (m : ⟪ Lset σ ⟫) (xL : ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩)
            → ⟨ ((⟪ Lset σ ⟫↪ m , xL) ∷ []) ⊨ φ ⟩♯
            → ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.liftFo φ h)
    imageIn φ h dφ m xL sat = subst ⟨_⟩♯ (sym (carveSat φ h dφ m xL)) sat

  opaque
    ⊨-transport : (φ : Formula S 1) (dφ : Δ₀ φ) (u v : S) → u .fst ≡ v .fst
                → ⟨ (u ∷ []) ⊨ φ ⟩♯ → ⟨ (v ∷ []) ⊨ φ ⟩♯
    ⊨-transport φ dφ u v p =
      subst (λ z → ⟨ (z ∷ []) ⊨ φ ⟩♯) (Σ≡Prop (λ x → (isL x) .snd) p)

  private
    memberIsL : (m : ⟪ Lset σ ⟫) → ⟨ isL (⟪ Lset σ ⟫↪ m) ⟩
    memberIsL m = Lset→isL σ oσ (⟪ Lset σ ⟫↪ m) (member (Lset σ) m)

  carveAt : (χ : Formula S 1) (hχ : BoundedFo Below χ) (dχ : Δ₀ χ)
            (cover : (z : S) → ⟨ (z ∷ []) ⊨ χ ⟩♯ → z .fst ∈ᵗ Lset σ)
          → isContr (SetOf (λ z → (z ∷ []) ⊨ χ))
  carveAt χ hχ dχ cover = uniqueL (λ z → (z ∷ []) ⊨ χ) (replElt , spec)
    where
    replElt : S
    replElt = carve (RL.liftFo χ hχ)
            , 𝒟ₒ→isL σ oσ (carve (RL.liftFo χ hχ)) (carve∈𝒟ₒ (RL.liftFo χ hχ))
    spec : (z : S) → (z ∈ˢ replElt) ≡ ((z ∷ []) ⊨ χ)
    spec z = hProp♯≡ fwd bwd
      where
      fwd : ⟨ z ∈ˢ replElt ⟩♯ → ⟨ (z ∷ []) ⊨ χ ⟩♯
      fwd z∈ = ⊨-transport χ dχ (⟪ Lset σ ⟫↪ m , memberIsL m) z q
                 (imageOut χ hχ dχ m (memberIsL m) m∈)
        where
        fz∈Lσ : z .fst ∈ᵗ Lset σ
        fz∈Lσ = carve⊆ (RL.liftFo χ hχ) (z .fst) z∈
        m : ⟪ Lset σ ⟫
        m = ∈-asFiber fz∈Lσ .fst
        q : ⟪ Lset σ ⟫↪ m ≡ z .fst
        q = ∈-asFiber fz∈Lσ .snd
        m∈ : ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.liftFo χ hχ)
        m∈ = subst (_∈ᵗ carve (RL.liftFo χ hχ)) (sym q) z∈
      bwd : ⟨ (z ∷ []) ⊨ χ ⟩♯ → ⟨ z ∈ˢ replElt ⟩♯
      bwd qz = subst (_∈ᵗ carve (RL.liftFo χ hχ)) q m∈
        where
        fz∈Lσ : z .fst ∈ᵗ Lset σ
        fz∈Lσ = cover z qz
        m : ⟪ Lset σ ⟫
        m = ∈-asFiber fz∈Lσ .fst
        q : ⟪ Lset σ ⟫↪ m ≡ z .fst
        q = ∈-asFiber fz∈Lσ .snd
        satz : ⟨ ((⟪ Lset σ ⟫↪ m , memberIsL m) ∷ []) ⊨ χ ⟩♯
        satz = ⊨-transport χ dχ z (⟪ Lset σ ⟫↪ m , memberIsL m) (sym q) qz
        m∈ : ⟪ Lset σ ⟫↪ m ∈ᵗ carve (RL.liftFo χ hχ)
        m∈ = imageIn χ hχ dχ m (memberIsL m) satz

  separateAt : (a : S) (fa∈σ : a .fst ∈ᵗ Lset σ)
               (φ : Formula S 1) (h : BoundedFo Below φ) (dφ : Δ₀ φ)
             → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
  separateAt a fa∈σ φ h dφ =
    carveAt ((var zero ∈̇ con a) ∧̇ φ) ((tt* , fa∈σ) , h) (δ-∧ δ-∈ dφ)
      (λ z q → Lset-trans σ {x = a .fst} {y = z .fst} (q .fst) fa∈σ)
```

</div>
</details>

```agda
Below′ : V♯ → S → Type (ℓ-suc ℓ)
Below′ σ c = c .fst ∈ᵗ Lset σ

liftTmTo : {σ β : V♯} → σ ∈ᵗ β → ∀ {n} (t : Term S n)
         → BoundedTm (Below′ σ) t → BoundedTm (Below′ β) t
liftTmTo {σ} {β} σ∈β t h =
  BoundedTm-mono {P = Below′ σ} {Q = Below′ β}
    (λ (c : S) h' → Lset-mono {α = β} {β = σ} σ∈β {x = c .fst} h') t h

liftFoTo : {σ β : V♯} → σ ∈ᵗ β → ∀ {n} (φ : Formula S n)
         → BoundedFo (Below′ σ) φ → BoundedFo (Below′ β) φ
liftFoTo {σ} {β} σ∈β φ h =
  BoundedFo-mono {P = Below′ σ} {Q = Below′ β}
    (λ (c : S) h' → Lset-mono {α = β} {β = σ} σ∈β {x = c .fst} h') φ h

mkBoundedTm : ∀ {n} (t : Term S n) → Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedTm (Below′ σ) t)
mkBoundedTm (con c) = stage (c .fst) (c .snd)
                    , (stage-ord (c .fst) (c .snd) , stage-mem (c .fst) (c .snd))
mkBoundedTm (var i) = ∅ , (∅-ord , _)

private
  mkBounded : ∀ {ℓc ℓd} {C : V♯ → Type ℓc} {D : V♯ → Type ℓd}
            → (liftC : {σ β : V♯} → σ ∈ᵗ β → C σ → C β)
            → (liftD : {σ β : V♯} → σ ∈ᵗ β → D σ → D β)
            → (r₁ : Σ[ σ ∶ V♯ ] (IsOrd σ × C σ))
            → (r₂ : Σ[ σ ∶ V♯ ] (IsOrd σ × D σ))
            → Σ[ σ ∶ V♯ ] (IsOrd σ × (C σ × D σ))
  mkBounded liftC liftD r₁ r₂ = b .fst , (b .snd .fst ,
      ( liftC (b .snd .snd .fst) (r₁ .snd .snd)
      , liftD (b .snd .snd .snd) (r₂ .snd .snd) ))
    where
    b : Σ[ β ∶ V♯ ] (IsOrd β × (r₁ .fst ∈ᵗ β) × (r₂ .fst ∈ᵗ β))
    b = bound2 (r₁ .fst) (r₂ .fst) (r₁ .snd .fst) (r₂ .snd .fst)

mkBoundedFo : ∀ {n} (φ : Formula S n) → Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (Below′ σ) φ)
mkBoundedFo (t ∈̇ u) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftTmTo σ∈β u) (mkBoundedTm t) (mkBoundedTm u)
mkBoundedFo (t ≐ u) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftTmTo σ∈β u) (mkBoundedTm t) (mkBoundedTm u)
mkBoundedFo (φ ∧̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
mkBoundedFo (φ ∨̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
mkBoundedFo (φ ⇒̇ ψ) = mkBounded (λ σ∈β → liftFoTo σ∈β φ) (λ σ∈β → liftFoTo σ∈β ψ) (mkBoundedFo φ) (mkBoundedFo ψ)
mkBoundedFo ⊥̇        = ∅ , (∅-ord , _)
mkBoundedFo (∃̇ φ)    = mkBoundedFo φ
mkBoundedFo (∀̇ φ)    = mkBoundedFo φ
mkBoundedFo (∀̇∈ t φ) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftFoTo σ∈β φ) (mkBoundedTm t) (mkBoundedFo φ)
mkBoundedFo (∃̇∈ t φ) = mkBounded (λ σ∈β → liftTmTo σ∈β t) (λ σ∈β → liftFoTo σ∈β φ) (mkBoundedTm t) (mkBoundedFo φ)
```

```agda
separateΔ₀ : (a : S) (φ : Formula S 1) → Δ₀ φ
           → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))
separateΔ₀ a φ dφ = AtStage.separateAt σ oσ a fa∈σ φ h dφ
  where
  rφ : Σ[ σ ∶ V♯ ] (IsOrd σ × BoundedFo (Below′ σ) φ)
  rφ = mkBoundedFo φ
  sa : V♯
  sa = stage (a .fst) (a .snd)
  bb : Σ[ β ∶ V♯ ] (IsOrd β × (rφ .fst ∈ᵗ β) × (sa ∈ᵗ β))
  bb = bound2 (rφ .fst) sa (rφ .snd .fst) (stage-ord (a .fst) (a .snd))
  σ : V♯
  σ = bb .fst
  oσ : IsOrd σ
  oσ = bb .snd .fst
  h : BoundedFo (AtStage.Below σ oσ) φ
  h = liftFoTo {σ = rφ .fst} {β = σ} (bb .snd .snd .fst) φ (rφ .snd .snd)
  fa∈σ : a .fst ∈ᵗ Lset σ
  fa∈σ = Lset-mono {α = σ} {β = sa} (bb .snd .snd .snd) (stage-mem (a .fst) (a .snd))
```

```agda
replaceΔ₀ : (a : S) (φ : Formula S 2) → Δ₀ φ
          → ((x : S) → ⟨ x ∈ˢ a ⟩♯ → isContr (Σ[ y ∶ S ] ⟨ (x ∷ y ∷ []) ⊨ φ ⟩♯))
          → isContr (SetOf (ReplImage a φ))
replaceΔ₀ a φ dφ fc =
  subst (λ Q → isContr (SetOf Q)) (sym Q≡)
    (separateΔ₀ (LsetS βimg βimg-ord) imageFo (δ-∃∈ dφ))
  where
  module I = FunctionalImage a (λ x y → (x ∷ y ∷ []) ⊨ φ) fc
  open I using ( βimg; βimg-ord; range∈βimg )
  imageFo : Formula S 1
  imageFo = ∃̇∈ (con a) φ
  BoundedImage : S → Ω♯ ℓ
  BoundedImage y = (y ∈ˢ LsetS βimg βimg-ord) ∧̃ ((y ∷ []) ⊨ imageFo)
  Q≡ : ReplImage a φ ≡ BoundedImage
  Q≡ = funExt (λ y → hProp♯≡ (into y) (λ p → p .snd))
    where
    into : (y : S) → ⟨ ReplImage a φ y ⟩♯ → ⟨ BoundedImage y ⟩♯
    into y = rec♯ (BoundedImage y .fst) (BoundedImage y .snd) λ t →
      range∈βimg (t .fst) (t .snd .fst) y (t .snd .snd) , ∣ t .fst , (t .snd .fst , t .snd .snd) ∣♯
```
