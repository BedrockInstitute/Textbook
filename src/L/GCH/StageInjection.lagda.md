```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Injecting an infinite constructible stage into its index
<!--zh-->
# 把无穷可构造层单射到其指标
<!--ja-->
# 無限構成可能段階をその添字へ単射する
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves the stage estimate used in GCH: for an infinite constructible ordinal, the corresponding stage admits an internal coded injection into the ordinal (`stage-counted`{.Agda}). The proof combines condensation of a Skolem hull, the counting of hulls and a cardinal representative of the ordinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明 GCH 所用的[层]{.term-ref #stage}估计：对无穷的可构造序数，相应的[层]{.term-ref #stage}有到该序数的内部编码单射 (`stage-counted`{.Agda})。证明结合 Skolem 壳的凝聚、壳的计数与该序数的基数代表。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は GCH に用いる段階の評価を証明する。無限な構成可能順序数に対して、対応する段階からその順序数への内部の符号化された単射が存在する (`stage-counted`{.Agda})。証明は、Skolem 包の凝縮、包の計数、その順序数の基数代表を組み合わせる。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.StageInjection {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; ⟨_⟩♯; rec♯; bind♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing; extract )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; isSheafV♯; nullPath )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ∅; ω; sucV; self∈sucV )
open import V.Collapse {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( isExt )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans; L≡ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #∈ω; suc-ord )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset→∈; ordL )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucʟ; sucʟ-fst )
open import L.Stage {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( stage; stage-ord; stage-mem )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjL; IsCardinalL )
open import L.GCH.Assembly {ℓ} Ω♯⁺r using ( StageCountedCoded )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( inclusion-coded; injl-trans )
open import L.GCH.CardinalRepresentative {ℓ} Ω♯⁺r using ( cardOf )
open import L.DefinableInjection {ℓ} Ω♯⁺r using ( DefinableMap; module Inj )
open import L.GCH.SkolemHull {ℓ} Ω♯⁺r
  using ( module Frame; module HullStage; module HullElemDown )
open import L.GCH.ConstructibleHull {ℓ} Ω♯⁺r using ( module PiIn; module Condense′ )
open import L.GCH.CardinalSquareLaw {ℓ} Ω♯⁺r using ( ω⊆; no-fin; module Shift )
open import L.GCH.AdequateStages {ℓ} Ω♯⁺r using ( superadequate-above; Superadequate )
open import L.GCH.StageCountingTools {ℓ} Ω♯⁺r using ( move )
open import L.GCH.HullCounting {ℓ} Ω♯⁺r using ( ord⊆Lset; module Count )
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
module Site (lam : V♯) (ordλ : IsOrd lam)
  (succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : V♯) (X⊆Lλ : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆Lλ ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩) where
```
</summary>
<div class="submodule-fold-content">

```agda
  condenses′ = Condense′.condenses′ lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
  M-isL = Condense′.M-isL lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
```

```agda
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆Lλ ∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X X⊆Lλ ∅∈λ
    using ( πX; π; fixes; πX-intro; πX-member )
  module P = PiIn (HS.M , M-isL) using ( piFo; up; good-at; piFo-val )
```

```agda
  β : V♯
  β = condenses′ .fst

  oβ : IsOrd β
  oβ = condenses′ .snd .fst

  ext : HSC.πX ≡ Lset β
  ext = condenses′ .snd .snd

  Lβ : S
  Lβ = LsetS β oβ

  βL : S
  βL = ordL β oβ

  hullL : S
  hullL = Condense′.hullL lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL

  M≡ : hullL .fst ≡ HS.M
  M≡ = Condense′.hullL-spec lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL

  Mext : isExt HS.M
  Mext = Frame.Mext lam ordλ succλ X X⊆Lλ ∅∈λ

  module CI = HullStage.C.InjExt lam ordλ succλ X X⊆Lλ ∅∈λ Mext using ( π-inj )
```

`-- perf:` `pre` is a sealed extraction of the unique preimage under the collapse, so `fn` and its consumers never unfold the choice.

```agda
  Pre : S → Type (ℓ-suc ℓ)
  Pre v = Σ[ x ∶ V♯ ] ((x ∈ᵗ HS.M) × (HSC.π x ≡ v .fst))

  PreP : S → V♯ → hProp (ℓ-suc ℓ)
  PreP v x = ((x ∈ HS.M) .fst) ∧ ((HSC.π x ≡ v .fst) , trunc (HSC.π x) (v .fst))

  nullPre : (v : S) (x : V♯) → isNull ℓ (PreP v x)
  nullPre v x = null∧ ℓ ((x ∈ HS.M) .fst) ((HSC.π x ≡ v .fst) , trunc (HSC.π x) (v .fst))
    ((x ∈ HS.M) .snd) (nullPath (HSC.π x) (v .fst))

  uniqPre : (v : S) (x x' : V♯) → ⟨ PreP v x ⟩ → ⟨ PreP v x' ⟩ → x ≡ x'
  uniqPre v x x' (mx , e) (mx' , e') = CI.π-inj x x' mx mx' (e ∙ sym e')

  Mem : S → Type (ℓ-suc ℓ)
  Mem v = v .fst ∈ᵗ Lβ .fst

  opaque
    pre : (v : S) → Mem v → Pre v
    pre v m = extract isSheafV♯ (PreP v) (nullPre v) (uniqPre v)
      (HSC.πX-member (v .fst) (subst (λ w → v .fst ∈ᵗ w) (sym ext) m))
```

```agda
  fn : (v : S) → Mem v → S
  fn v m = pre v m .fst
         , isL-trans {x = hullL .fst} {y = pre v m .fst}
             (subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)) (hullL .snd)

  ρ : Fin 2 → Fin 2
  ρ zero = suc zero
  ρ (suc zero) = zero

  private
    ag : (x v : S) → Ren.Agrees ρ (x ∷ v ∷ []) (v ∷ x ∷ [])
    ag x v zero = refl
    ag x v (suc zero) = refl

    rn : (x v : S) → ⟨ (x ∷ v ∷ []) ⊨ renameFo ρ P.piFo ⟩♯ ≡ ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
    rn x v = cong ⟨_⟩♯ (Ren.⊨-rename ρ P.piFo (x ∷ v ∷ []) (v ∷ x ∷ []) (ag x v))

  invFo : Formula S 2
  invFo = (var zero ∈̇ con hullL) ∧̇ renameFo ρ P.piFo
```

```agda
  π-graph : (x : S) (mx : x .fst ∈ᵗ HS.M) (v : S) → HSC.π (x .fst) ≡ v .fst
          → ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
  π-graph x mx v e = rec♯ (((v ∷ x ∷ []) ⊨ P.piFo) .fst) (((v ∷ x ∷ []) ⊨ P.piFo) .snd) read M-isL
    where
    read : Σ[ α ∶ V♯ ] (IsOrd α × (HS.M ∈ᵗ Lset α)) → ⟨ (v ∷ x ∷ []) ⊨ P.piFo ⟩♯
    read (α , oα , M∈Lα) =
      subst2 (λ a b → ⟨ (a ∷ b ∷ []) ⊨ P.piFo ⟩♯)
        (L≡ {x = HSC.π (x .fst) , G .fst} {y = v} e) (L≡ {x = P.up (x .fst) mx} {y = x} refl)
        (G .snd mx)
      where
      G : Σ[ qL ∶ ⟨ isL (HSC.π (x .fst)) ⟩ ]
            ((mq : x .fst ∈ᵗ HS.M) → ⟨ ((HSC.π (x .fst) , qL) ∷ P.up (x .fst) mq ∷ []) ⊨ P.piFo ⟩♯)
      G = P.good-at α oα (x .fst) mx (Lset-trans α {x = HS.M} {y = x .fst} mx M∈Lα)
```

```agda
  defines : (v : S) (m : Mem v) → ⟨ (fn v m ∷ v ∷ []) ⊨ invFo ⟩♯
  defines v m =
      subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)
    , transport (sym (rn (fn v m) v)) (π-graph (fn v m) (pre v m .snd .fst) v (pre v m .snd .snd))

  only : (v : S) (m : Mem v) (x' : S) → ⟨ (x' ∷ v ∷ []) ⊨ invFo ⟩♯ → x' ≡ fn v m
  only v m x' (hx , hp) = L≡ (CI.π-inj (x' .fst) (pre v m .fst) mx' (pre v m .snd .fst)
    (sym (P.piFo-val x' mx' v (transport (rn x' v) hp)) ∙ sym (pre v m .snd .snd)))
    where
    mx' : x' .fst ∈ᵗ HS.M
    mx' = subst (λ w → x' .fst ∈ᵗ w) M≡ hx

  Dmap : DefinableMap
  Dmap = record
    { dom = Lβ ; cod = hullL ; fn = fn
    ; into = λ v m → subst (λ w → pre v m .fst ∈ᵗ w) (sym M≡) (pre v m .snd .fst)
    ; graph = invFo ; defines = defines ; only = only }

  inj : (v : S) (m : Mem v) (v' : S) (m' : Mem v') → (fn v m) .fst ≡ (fn v' m') .fst → v .fst ≡ v' .fst
  inj v m v' m' q = sym (pre v m .snd .snd) ∙ cong HSC.π q ∙ pre v' m' .snd .snd

  Lβ↪M : InjL Lβ hullL
  Lβ↪M = Inj.injL Dmap inj
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (δL : S) (oδ : IsOrd (δL .fst)) (δ∉ω : δL .fst ∈ᵗ ω → ⊥₀)
          (μ : S) (oμ : IsOrd (μ .fst)) (cμ : IsCardinalL μ)
          (μ∉ω : μ .fst ∈ᵗ ω → ⊥₀)
          (δ↪μ : InjL δL μ) (μ↪δ : InjL μ δL) where
```
</summary>
<div class="submodule-fold-content">

```agda
  δ : V♯
  δ = δL .fst

  private
    α₀ : V♯
    α₀ = stage δ (δL .snd)

    oα₀ : IsOrd α₀
    oα₀ = stage-ord δ (δL .snd)

    δ∈Lα₀ : δ ∈ᵗ Lset α₀
    δ∈Lα₀ = stage-mem δ (δL .snd)

    sa = superadequate-above α₀ oα₀

  opaque
    lam : V♯
    lam = sa .fst

    ordλ : IsOrd lam
    ordλ = sa .snd .fst

    succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam
    succλ = sa .snd .snd .snd .fst .snd .fst

    sup : Superadequate lam
    sup = sa .snd .snd .snd .snd

    δ∈λ : δ ∈ᵗ lam
    δ∈λ = ordλ .fst (ord∈Lset→∈ α₀ oα₀ δ oδ δ∈Lα₀) (sa .snd .snd .fst)
```

```agda
  X : V♯
  X = sucV δ

  sucδ∈λ : X ∈ᵗ lam
  sucδ∈λ = succλ δ δ∈λ

  X⊆Lλ : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Lset lam
  X⊆Lλ z hz = ord⊆Lset lam ordλ z (ordλ .fst hz sucδ∈λ)

  ∅∈λ : ∅ ∈ᵗ lam
  ∅∈λ = ordλ .fst (ω⊆ δ oδ δ∉ω ∅ (#∈ω zero)) δ∈λ

  X-isL : ⟨ isL X ⟩
  X-isL = subst (λ w → ⟨ isL w ⟩) (sucʟ-fst δL) ((sucʟ δL) .snd)

  XS : S
  XS = X , X-isL

  base : InjL XS μ
  base = injl-trans XS δL μ
    (move (sucʟ δL) XS δL δL (sucʟ-fst δL) refl (Shift.injL δL oδ δ∉ω))
    δ↪μ

  elem = HullElemDown.elem lam ordλ X X⊆Lλ ∅∈λ

  hull↪μ = Count.hull↪κ lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL μ oμ cμ μ∉ω base
```

```agda
  module St = Site lam ordλ succλ X X⊆Lλ ∅∈λ elem sup X-isL
    using ( β; oβ; ext; Lβ; hullL; Lβ↪M )
  module HS = HullStage lam ordλ succλ X X⊆Lλ ∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X X⊆Lλ ∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X X⊆Lλ ∅∈λ
    using ( π; fixes; πX-intro )
```

```agda
  δ∈X : δ ∈ᵗ X
  δ∈X = self∈sucV δ

  δ∈M : δ ∈ᵗ HS.M
  δ∈M = HSH.X⊆M δ δ∈X

  πδ : HSC.π δ ≡ δ
  πδ = HSC.fixes X HSH.X⊆M (suc-ord oδ .fst) δ δ∈X

  δ∈Lβ : δ ∈ᵗ Lset St.β
  δ∈Lβ = subst (λ w → w ∈ᵗ Lset St.β) πδ
    (subst (λ w → HSC.π δ ∈ᵗ w) St.ext (HSC.πX-intro δ δ∈M))

  δ∈β : δ ∈ᵗ St.β
  δ∈β = ord∈Lset→∈ St.β St.oβ δ oδ δ∈Lβ

  Lδ : S
  Lδ = LsetS δ oδ

  result : InjL Lδ δL
  result = injl-trans Lδ St.Lβ δL
    (inclusion-coded Lδ St.Lβ (λ z hz → Lset-mono {α = St.β} {β = δ} δ∈β hz))
    (injl-trans St.Lβ St.hullL δL St.Lβ↪M
      (injl-trans St.hullL μ δL hull↪μ μ↪δ))
```

</div>
</details>

```agda
stage-counted : StageCountedCoded
stage-counted δ Lδ oδ δ∉ω q = bind♯ (cardOf δ oδ) build
  where
  build : Σ[ μ ∶ S ]
            ( IsOrd (μ .fst) × IsCardinalL μ
            × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ δ .fst)
            × InjL δ μ × InjL μ δ )
        → InjL Lδ δ
  build (μ , oμ , cμ , μ⊆δ , δ↪μ , μ↪δ) =
    move (LsetS (δ .fst) oδ) Lδ δ δ (sym q) refl
      (At.result δ oδ δ∉ω μ oμ cμ μ∉ω δ↪μ μ↪δ)
    where
    μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
    μ∉ω h = no-fin δ μ oδ δ∉ω oμ h δ↪μ
```
