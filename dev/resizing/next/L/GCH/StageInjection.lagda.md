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
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.GCH.StageInjection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; ⟨_⟩♯; rec♯; bind♯ )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; isSheafV♯ )
open import V.Constructions {ℓ} Ωr using ( ∅; ω; sucV; self∈sucV )
open import V.Collapse {ℓ} Ωr using ( isExt )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans )
open import L.Ordinal {ℓ} Ωr using ( #∈ω; suc-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ord∈Lset→∈ )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Numerals {ℓ} Ωr using ( sucʟ; sucʟ-fst )
open import L.Stage {ℓ} Ωr using ( stage; stage-ord; stage-mem )
open import L.Cardinal {ℓ} Ωr using ( InjL; IsCardinalL )
open import L.GCH.Assembly {ℓ} Ωr using ( StageCountedCoded )
open import L.InjectionComposition {ℓ} Ωr using ( inclusion-coded; injl-trans )
open import L.GCH.CardinalRepresentative {ℓ} Ωr using ( cardOf )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap; module Inj )
open import L.GCH.SkolemHull {ℓ} Ωr
  using ( module Frame; module HullStage; module HullElemDown )
open import L.GCH.ConstructibleHull {ℓ} Ωr using ( module PiIn; module Condense′ )
open import L.GCH.CardinalSquareLaw {ℓ} Ωr using ( ordL; ω⊆; no-fin; module Shift )
open import L.GCH.AdequateStages {ℓ} Ωr using ( superadequate-above; Superadequate )
open import L.GCH.StageCountingTools {ℓ} Ωr using ( move )
open import L.GCH.OrderType {ℓ} Ωr using ( nullPathV )
open import L.GCH.HullCounting {ℓ} Ωr using ( ord⊆Lset; module Count; S≡ )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( extract )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

## The stage below an infinite cardinal

```agda
module Site (lam : V♯) (ordλ : IsOrd lam)
  (succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : V♯) (X⊆Lλ : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆Lλ ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩) where
```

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
    ((x ∈ HS.M) .snd) (nullPathV (HSC.π x) (v .fst))

  uniqPre : (v : S) (x x' : V♯) → ⟨ PreP v x ⟩ → ⟨ PreP v x' ⟩ → x ≡ x'
  uniqPre v x x' (mx , e) (mx' , e') = CI.π-inj x x' mx mx' (e ∙ sym e')

  isPropPre : (v : S) → isProp (Pre v)
  isPropPre v (x , h) (x' , h') = Σ≡Prop (λ y → (PreP v y) .snd) (uniqPre v x x' h h')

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
        (S≡ {x = HSC.π (x .fst) , G .fst} {y = v} e) (S≡ {x = P.up (x .fst) mx} {y = x} refl)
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
  only v m x' (hx , hp) = S≡ (CI.π-inj (x' .fst) (pre v m .fst) mx' (pre v m .snd .fst)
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

## The stage as an index

```agda
module At (δL : S) (oδ : IsOrd (δL .fst)) (δ∉ω : δL .fst ∈ᵗ ω → ⊥₀)
          (μ : S) (oμ : IsOrd (μ .fst)) (cμ : IsCardinalL μ)
          (μ∉ω : μ .fst ∈ᵗ ω → ⊥₀)
          (δ↪μ : InjL δL μ) (μ↪δ : InjL μ δL) where
```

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
