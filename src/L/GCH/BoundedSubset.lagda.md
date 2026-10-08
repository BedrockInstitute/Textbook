```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Bounded subsets appear at controlled stages
<!--zh-->
# 有界子集落在受控层
<!--ja-->
# 有界部分集合が制御された段階に現れる
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter proves the bounded subset theorem: for an infinite internal cardinal and a constructible set all of whose members lie in the cardinal, there is, as a sheaf existential, an ordinal whose stage contains the set and which admits a coded injection into the cardinal (`internal-bounded-subset`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明有界子集定理：对一个无穷的内部基数，以及一个其全部元素都属于该基数的可构造集合，在层化存在量化的意义下存在一个序数，其[层]{.term-ref #stage}包含该集合，且该序数有到该基数的编码单射 (`internal-bounded-subset`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は有界部分集合定理を証明する。無限な内部基数と、その要素がすべてその基数に属する構成可能集合に対して、層化存在量化の意味で、その段階がこの集合を含み、かつその基数への符号化された単射をもつ順序数が存在する (`internal-bounded-subset`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.BoundedSubset {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( Ω♯⁺≡; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionalV )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ω; sucV; #_; ⁅_⁆s )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #∈ω )
open import L.Ordinal.Stages {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ord∈Lset→∈ )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( LsetS )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pairʟ )
open import L.Stage {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( stage; stage-ord; stage-mem )
open import L.Cardinal {ℓ} Ω♯⁺r using ( InjL; IsCardinalL )
open import L.GCH.Assembly {ℓ} Ω♯⁺r using ( InternalBoundedSubset )
open import L.InjectionComposition {ℓ} Ω♯⁺r using ( inclusion-coded; injl-trans )
open import L.GCH.SkolemHull {ℓ} Ω♯⁺r
  using ( module UnionKit; module HullStage; module HullElemDown )
open import L.GCH.CardinalSquareLaw {ℓ} Ω♯⁺r using ( prodL; ω⊆; pair-law )
open import L.GCH.AdequateStages {ℓ} Ω♯⁺r using ( superadequate-above; Superadequate )
open import L.GCH.StageCountingTools {ℓ} Ω♯⁺r using ( move )
open import L.GCH.StageInjection {ℓ} Ω♯⁺r using ( stage-counted; module Site )
open import L.GCH.OmegaRecursion {ℓ} Ω♯⁺r using ( pairʟ-in )
open import L.GCH.HullCounting {ℓ} Ω♯⁺r
  using ( ord⊆Lset; module Union2; tag-union; module Point; module Count )
```

```agda
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module At (κ : S) (oκ : IsOrd (κ .fst)) (cκ : IsCardinalL κ)
          (κ∉ω : κ .fst ∈ᵗ ω → ⊥₀)
          (y : S) (y⊆κ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ κ .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  num∈κ : (k : ℕ) → # k ∈ᵗ κ .fst
  num∈κ k = ω⊆ (κ .fst) oκ κ∉ω (# k) (#∈ω k)

  Lκ : S
  Lκ = LsetS (κ .fst) oκ

  private
    P₀ : S
    P₀ = pairʟ κ y

    α₀ : V♯
    α₀ = stage (P₀ .fst) (P₀ .snd)

    oα₀ : IsOrd α₀
    oα₀ = stage-ord (P₀ .fst) (P₀ .snd)

    κ∈Lα₀ : κ .fst ∈ᵗ Lset α₀
    κ∈Lα₀ = Lset-trans α₀ {x = P₀ .fst} {y = κ .fst}
      (pairʟ-in κ y κ (inl refl)) (stage-mem (P₀ .fst) (P₀ .snd))

    y∈Lα₀ : y .fst ∈ᵗ Lset α₀
    y∈Lα₀ = Lset-trans α₀ {x = P₀ .fst} {y = y .fst}
      (pairʟ-in κ y y (inr refl)) (stage-mem (P₀ .fst) (P₀ .snd))

    sa = superadequate-above α₀ oα₀
```

```agda
  opaque
    lam : V♯
    lam = sa .fst

    ordλ : IsOrd lam
    ordλ = sa .snd .fst

    succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam
    succλ = sa .snd .snd .snd .fst .snd .fst

    sup : Superadequate lam
    sup = sa .snd .snd .snd .snd

    κ∈λ : κ .fst ∈ᵗ lam
    κ∈λ = ordλ .fst (ord∈Lset→∈ α₀ oα₀ (κ .fst) oκ κ∈Lα₀) (sa .snd .snd .fst)

    y∈Lλ : y .fst ∈ᵗ Lset lam
    y∈Lλ = Lset-mono {α = lam} {β = α₀} (sa .snd .snd .fst) y∈Lα₀
```

```agda
  y⊆Lκ : (z : V♯) → z ∈ᵗ y .fst → z ∈ᵗ Lset (κ .fst)
  y⊆Lκ z hz = ord⊆Lset (κ .fst) oκ z (y⊆κ z hz)

  module UK = UnionKit (κ .fst) lam (y .fst) oκ ordλ κ∈λ y⊆Lκ y∈Lλ κ∉ω
    using ( X; X⊆Lλ; ∅∈λ; Lα∈X; x∈X; X-mem; sgl≡; Xtr )

  X : V♯
  X = UK.X

  module Pt = Point κ (num∈κ 0) y using ( Y; Y-out; Y-in; injL )
  module U = Union2 Lκ Pt.Y using ( D; out; in₁; in₂ )

  Xʟ : S
  Xʟ = U.D
```

```agda
  Xʟ-eq : Xʟ .fst ≡ X
  Xʟ-eq = extensionalV {a = Xʟ .fst} {b = X} (λ z → Ω♯⁺≡ (fwd z) (bwd z))
    where
    fwd : (z : V♯) → z ∈ᵗ Xʟ .fst → z ∈ᵗ X
    fwd z h = rec♯ ((z ∈ X) .fst) ((z ∈ X) .snd) go (U.out zS h)
      where
      zS : S
      zS = z , isL-trans {x = Xʟ .fst} {y = z} h (Xʟ .snd)
      go : (z ∈ᵗ Lset (κ .fst)) ⊎ (z ∈ᵗ Pt.Y .fst) → z ∈ᵗ X
      go (inl hz) = UK.Lα∈X z hz
      go (inr hz) = subst (λ w → w ∈ᵗ X) (sym (Pt.Y-out zS hz)) UK.x∈X
    bwd : (z : V♯) → z ∈ᵗ X → z ∈ᵗ Xʟ .fst
    bwd z h = rec♯ ((z ∈ Xʟ .fst) .fst) ((z ∈ Xʟ .fst) .snd) go (UK.X-mem z h)
      where
      go : (z ∈ᵗ Lset (κ .fst)) ⊎ (z ∈ᵗ ⁅ y .fst ⁆s) → z ∈ᵗ Xʟ .fst
      go (inl hz) = U.in₁ (z , isL-trans {x = Lset (κ .fst)} {y = z} hz (Lκ .snd)) hz
      go (inr hz) = subst (λ w → w ∈ᵗ Xʟ .fst) (sym (UK.sgl≡ z hz)) (U.in₂ y Pt.Y-in)

  X-isL : ⟨ isL X ⟩
  X-isL = subst (λ w → ⟨ isL w ⟩) Xʟ-eq (Xʟ .snd)

  XS : S
  XS = X , X-isL
```

```agda
  pairκ : InjL (prodL κ) κ
  pairκ = pair-law κ oκ cκ κ∉ω

  base : InjL XS κ
  base = move Xʟ XS κ κ Xʟ-eq refl
    (injl-trans Xʟ (prodL κ) κ
      (tag-union κ (num∈κ 0) (num∈κ 1) Lκ Pt.Y (stage-counted κ Lκ oκ κ∉ω refl) Pt.injL)
      pairκ)

  elem = HullElemDown.elem lam ordλ X UK.X⊆Lλ UK.∅∈λ

  hull↪κ = Count.hull↪κ lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ elem sup X-isL κ oκ cκ κ∉ω base
```

```agda
  module St = Site lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ elem sup X-isL
    using ( β; oβ; ext; Lβ; βL; hullL; Lβ↪M )
  module HS = HullStage lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ using ( M )
  module HSH = HullStage.H lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ using ( X⊆M )
  module HSC = HullStage.C lam ordλ succλ X UK.X⊆Lλ UK.∅∈λ
    using ( πX; π; fixes; πX-intro )
```

```agda
  y∈M : y .fst ∈ᵗ HS.M
  y∈M = HSH.X⊆M (y .fst) UK.x∈X

  πy : HSC.π (y .fst) ≡ y .fst
  πy = HSC.fixes X HSH.X⊆M UK.Xtr (y .fst) UK.x∈X

  y∈Lβ : y .fst ∈ᵗ Lset St.β
  y∈Lβ = subst (λ w → w ∈ᵗ Lset St.β) πy
    (subst (λ w → HSC.π (y .fst) ∈ᵗ w) St.ext (HSC.πX-intro (y .fst) y∈M))

  β↪κ : InjL St.βL κ
  β↪κ = injl-trans St.βL St.Lβ κ
    (inclusion-coded St.βL St.Lβ (λ z hz → ord⊆Lset St.β St.oβ z hz))
    (injl-trans St.Lβ St.hullL κ St.Lβ↪M hull↪κ)

  result : Σ[ b ∶ S ] (IsOrd (b .fst) × y .fst ∈ᵗ Lset (b .fst) × InjL b κ)
  result = St.βL , St.oβ , y∈Lβ , β↪κ
```

</div>
</details>

```agda
internal-bounded-subset : InternalBoundedSubset
internal-bounded-subset κ oκ cκ κ∉ω y y⊆κ =
  ∣ At.result κ oκ cκ κ∉ω y y⊆κ ∣♯
```
