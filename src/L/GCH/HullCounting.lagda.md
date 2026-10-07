```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Counting a Skolem hull from a counted start
<!--zh-->
# 从已计数的起点计数 Skolem 壳
<!--ja-->
# 数えられた始集合から Skolem 包を数える
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter proves inside the constructible universe that closing a set under definable least witnesses preserves a bound by an infinite cardinal: if the starting set injects into an infinite cardinal, so does its Skolem hull (`hull↪κ`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部证明：对可定义的最小见证封闭，保持以无穷基数为界这一性质，即若起始集合单射到某个无穷基数，则它的 Skolem 壳也单射到该基数 (`hull↪κ`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙の内部で、定義可能な最小の証人について閉じても無限基数による上界が保たれることを証明する。すなわち、始集合が無限基数へ単射するなら、その Skolem 包も同じ基数へ単射する (`hull↪κ`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.HullCounting {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯; bind♯
        ; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath )
open import V.Constructions {ℓ} Ωr using ( ∅; ω; sucV; #_ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-trans; isSheafL; nullPathL; L≡ )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; #∈ω; boundingOrd )
open import L.Ordinal.Stages {ℓ} Ωr using ( Lset-cumul; ord∈Lset-suc )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS; ∅ʟ )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Axioms.Numerals {ℓ} Ωr using ( pairʟ; unionʟ )
open import L.Coding.Model {ℓ} Ωr
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; appAt; appAt-adequate; svAt; svAt-out
        ; domAt; domAt-in )
open import L.Coding.Expressions {ℓ} Ωr using ( numL; tagAtL; tagAtL-adequate )
open import L.Coding.CodeConstructibility {ℓ} Ωr
  using ( sglʟ; sglʟ-in; sglʟ-out; cupʟ; cupʟ-inl; cupʟ-inr; cupʟ-out )
open import L.Coding.Injection {ℓ} Ωr using ( injAt; injAt-out; module Extract )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL; IsCardinalL )
open import L.InjectionComposition {ℓ} Ωr
  using ( inclusion-coded; injl-trans; appC; appC-adequate; module Relation )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap; module Inj )
open import L.GCH.LeastWitnessMap {ℓ} Ωr using ( module Least )
open import L.GCH.CardinalSquareLaw {ℓ} Ωr using ( prodL; prodL-in; prod-inj; ω⊆; pair-law )
open import L.Stage {ℓ} Ωr using ( LeastOrd; leastOrd; stage; stage-ord; stage-mem )
open import L.Coding.EnvironmentSet {ℓ} Ωr using ( envSet; envSet-in )
open import L.GCH.AdequateStages {ℓ} Ωr using ( Superadequate )
open import L.GCH.SkolemHull {ℓ} Ωr using ( module Frame; module HullStage )
open import L.GCH.ConstructibleHull {ℓ} Ωr using ( module Condense′; module Telescope )
open import L.GCH.StageCountingTools {ℓ} Ωr
  using ( isPropInjCode; injcode-resp; injFo; module InjFo; pinAt; pin-in; pin-out; seq-map; Lω
        ; limit-stage-counted )
open import L.GCH.FiniteSequenceCoding {ℓ} Ωr using ( seqL; seqL-in; seq-count )
```

```agda
open ZFStructure 𝒮ʟ public using ( S; isSetS; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases; extract )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
open import Cubical.Data.Nat using ( znots; snotz )
```

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst
```

```agda
nn : ℕ → S
nn k = # k , numL k
```

```agda
private
  i0 : ∀ {k} → Fin (suc k)
  i0 = zero
  i1 : ∀ {k} → Fin (suc (suc k))
  i1 = suc i0
  i2 : ∀ {k} → Fin (suc (suc (suc k)))
  i2 = suc i1
  i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
  i3 = suc i2
  i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
  i4 = suc i3
  i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
  i5 = suc i4
  i6 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc k)))))))
  i6 = suc i5
  i7 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc k))))))))
  i7 = suc i6
```

```agda
ord⊆Lset : (α : V♯) → IsOrd α → (z : V♯) → z ∈ᵗ α → z ∈ᵗ Lset α
ord⊆Lset α oα z z∈α =
  Lset-cumul z α oz oα z∈α (ord∈Lset-suc z oz)
  where
  oz : IsOrd z
  oz = mem-ord {A = α} oα z z∈α
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Union2 (D₁ D₂ : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  D : S
  D = cupʟ D₁ D₂

  in₁ : (z : S) → z .fst ∈ᵗ D₁ .fst → z .fst ∈ᵗ D .fst
  in₁ z = cupʟ-inl D₁ D₂ (z .fst)

  in₂ : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ∈ᵗ D .fst
  in₂ z = cupʟ-inr D₁ D₂ (z .fst)

  out : (z : S) → z .fst ∈ᵗ D .fst → ∥ (z .fst ∈ᵗ D₁ .fst) ⊎ (z .fst ∈ᵗ D₂ .fst) ∥♯[ ℓ ]
  out z = cupʟ-out D₁ D₂ (z .fst)
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module TagUnion (κ : S) (0∈κ : # 0 ∈ᵗ κ .fst) (1∈κ : # 1 ∈ᵗ κ .fst)
                (D₁ D₂ E₁ E₂ : S) (c₁ : InjCode E₁ D₁ κ) (c₂ : InjCode E₂ D₂ κ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Union2 D₁ D₂ public using ( D; in₁; in₂; out )

  module X₁ = Extract E₁ D₁ (c₁ .fst) ((c₁ .snd) .fst) using ( toFun; toFun-graph )
  module X₂ = Extract E₂ D₂ (c₂ .fst) ((c₂ .snd) .fst) using ( toFun; toFun-graph )

  Mem : S → Type (ℓ-suc ℓ)
  Mem z = z .fst ∈ᵗ D .fst

  off : (z : S) → Mem z → (z .fst ∈ᵗ D₁ .fst → ⊥₀) → z .fst ∈ᵗ D₂ .fst
  off z m nmem = rec♯ ((z .fst ∈ D₂ .fst) .fst) ((z .fst ∈ D₂ .fst) .snd) go (out z m)
    where
    go : (z .fst ∈ᵗ D₁ .fst) ⊎ (z .fst ∈ᵗ D₂ .fst) → z .fst ∈ᵗ D₂ .fst
    go (inl h) = ⊥₀-rec (nmem h)
    go (inr h) = h
```

```agda
  LeftW : (y z : S) → Type (ℓ-suc ℓ)
  LeftW y z = Σ[ v ∶ S ] (Holds E₁ z v × (y .fst ≡ pr (# 0) (v .fst)))

  RightW : (y z : S) → Type (ℓ-suc ℓ)
  RightW y z = Σ[ v ∶ S ] (Holds E₂ z v × (y .fst ≡ pr (# 1) (v .fst)))

  Wit : (y z : S) → Type (ℓ-suc ℓ)
  Wit y z =
      ((z .fst ∈ᵗ D₁ .fst) × ∥ LeftW y z ∥♯[ ℓ ])
    ⊎ (((z .fst ∈ᵗ D₁ .fst) → ⊥₀) × ∥ RightW y z ∥♯[ ℓ ])
```

```agda
  opaque
    fo : Formula S 2
    fo = ((var i1 ∈̇ con D₁) ∧̇ ∃̇ (appC E₁ i2 i0 ∧̇ tagAtL i1 0 i0))
       ∨̇ ((¬̇ (var i1 ∈̇ con D₁)) ∧̇ ∃̇ (appC E₂ i2 i0 ∧̇ tagAtL i1 1 i0))

    private
      rd : (E : S) (k : ℕ) (y z v : S)
         → ⟨ (v ∷ y ∷ z ∷ []) ⊨ appC E i2 i0 ⟩♯ → ⟨ (v ∷ y ∷ z ∷ []) ⊨ tagAtL i1 k i0 ⟩♯
         → Holds E z v × (y .fst ≡ pr (# k) (v .fst))
      rd E k y z v ha ht =
          subst ⟨_⟩♯ (appC-adequate E i2 i0 (v ∷ y ∷ z ∷ [])) ha
        , subst ⟨_⟩♯ (tagAtL-adequate i1 k i0 (v ∷ y ∷ z ∷ [])) ht

      wr : (E : S) (k : ℕ) (y z v : S)
         → Holds E z v → y .fst ≡ pr (# k) (v .fst)
         → ⟨ (v ∷ y ∷ z ∷ []) ⊨ appC E i2 i0 ⟩♯ × ⟨ (v ∷ y ∷ z ∷ []) ⊨ tagAtL i1 k i0 ⟩♯
      wr E k y z v ha ht =
          subst ⟨_⟩♯ (sym (appC-adequate E i2 i0 (v ∷ y ∷ z ∷ []))) ha
        , subst ⟨_⟩♯ (sym (tagAtL-adequate i1 k i0 (v ∷ y ∷ z ∷ []))) ht

    fo-out : (y z : S) → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯ → ∥ Wit y z ∥♯[ ℓ ]
    fo-out y z = map♯
      (λ { (inl (h , hv)) → inl (h , map♯ (λ { (v , (ha , ht)) → v , rd E₁ 0 y z v ha ht }) hv)
         ; (inr (h , hv)) → inr ((λ z∈ → lower (h z∈))
             , map♯ (λ { (v , (ha , ht)) → v , rd E₂ 1 y z v ha ht }) hv) })

    fo-in : (y z : S) → Wit y z → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯
    fo-in y z (inl (h , hv)) =
      ∣ inl (h , map♯ (λ { (v , (ha , ht)) → v , wr E₁ 0 y z v ha ht }) hv) ∣♯
    fo-in y z (inr (h , hv)) =
      ∣ inr ((λ z∈ → lift (h z∈))
           , map♯ (λ { (v , (ha , ht)) → v , wr E₂ 1 y z v ha ht }) hv) ∣♯
```

```agda
  private
    sv₁ : (x y y' : S) → Holds E₁ x y → Holds E₁ x y' → y .fst ≡ y' .fst
    sv₁ = svAt-out zero (E₁ ∷ D₁ ∷ []) (c₁ .fst)
    sv₂ : (x y y' : S) → Holds E₂ x y → Holds E₂ x y' → y .fst ≡ y' .fst
    sv₂ = svAt-out zero (E₂ ∷ D₂ ∷ []) (c₂ .fst)
    ij₁ : (y x x' : S) → Holds E₁ x y → Holds E₁ x' y → x .fst ≡ x' .fst
    ij₁ = injAt-out zero (E₁ ∷ D₁ ∷ []) (((c₁ .snd) .snd) .fst)
    ij₂ : (y x x' : S) → Holds E₂ x y → Holds E₂ x' y → x .fst ≡ x' .fst
    ij₂ = injAt-out zero (E₂ ∷ D₂ ∷ []) (((c₂ .snd) .snd) .fst)
    ran₁ : (x y : S) → Holds E₁ x y → y .fst ∈ᵗ κ .fst
    ran₁ = ((c₁ .snd) .snd) .snd
    ran₂ : (x y : S) → Holds E₂ x y → y .fst ∈ᵗ κ .fst
    ran₂ = ((c₂ .snd) .snd) .snd
```

The two tagged values are read off the witnesses, so no case is ever decided: the value is extracted from the unique graph value, as in `Shift` of CardinalSquareLaw.

```agda
  private
    leftStep : (y y' z : S) → LeftW y z → LeftW y' z → y ≡ y'
    leftStep y y' z (v , hg , e) (v' , hg' , e') =
      L≡ (e ∙ cong (pr (# 0)) (sv₁ z v v' hg hg') ∙ sym e')

    rightStep : (y y' z : S) → RightW y z → RightW y' z → y ≡ y'
    rightStep y y' z (v , hg , e) (v' , hg' , e') =
      L≡ (e ∙ cong (pr (# 1)) (sv₂ z v v' hg hg') ∙ sym e')

    left≡ : (y y' z : S) → ∥ LeftW y z ∥♯[ ℓ ] → ∥ LeftW y' z ∥♯[ ℓ ] → y ≡ y'
    left≡ y y' z a a' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ s → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (leftStep y y' z s) a') a

    right≡ : (y y' z : S) → ∥ RightW y z ∥♯[ ℓ ] → ∥ RightW y' z ∥♯[ ℓ ] → y ≡ y'
    right≡ y y' z a a' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ s → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (rightStep y y' z s) a') a

    Sat : S → S → hProp (ℓ-suc ℓ)
    Sat z y = ((y ∷ z ∷ []) ⊨ fo) .fst

    uniq : (z y y' : S) → ⟨ Sat z y ⟩ → ⟨ Sat z y' ⟩ → y ≡ y'
    uniq z y y' h h' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ w → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (go w) (fo-out y' z h'))
      (fo-out y z h)
      where
      go : Wit y z → Wit y' z → y ≡ y'
      go (inl (_ , a)) (inl (_ , a')) = left≡ y y' z a a'
      go (inl (h₁ , _)) (inr (n , _)) = ⊥₀-rec (n h₁)
      go (inr (n , _)) (inl (h₁ , _)) = ⊥₀-rec (n h₁)
      go (inr (_ , b)) (inr (_ , b')) = right≡ y y' z b b'

    val₁ : (z : S) → z .fst ∈ᵗ D₁ .fst → S
    val₁ z h = prʟ (nn 0) (X₁.toFun (z , h))

    wit₁ : (z : S) (h : z .fst ∈ᵗ D₁ .fst) → Wit (val₁ z h) z
    wit₁ z h = inl (h , ∣ X₁.toFun (z , h)
      , (X₁.toFun-graph (z , h) , prʟ-fst (nn 0) (X₁.toFun (z , h))) ∣♯)

    val₂ : (z : S) → Mem z → (z .fst ∈ᵗ D₁ .fst → ⊥₀) → S
    val₂ z m nmem = prʟ (nn 1) (X₂.toFun (z , off z m nmem))

    wit₂ : (z : S) (m : Mem z) (nmem : z .fst ∈ᵗ D₁ .fst → ⊥₀) → Wit (val₂ z m nmem) z
    wit₂ z m nmem = inr (nmem , ∣ X₂.toFun (z , off z m nmem)
      , (X₂.toFun-graph (z , off z m nmem) , prʟ-fst (nn 1) (X₂.toFun (z , off z m nmem))) ∣♯)

    exists : (z : S) → Mem z → ∥ Σ[ y ∶ S ] ⟨ Sat z y ⟩ ∥♯[ ℓ ]
    exists z m = byCases ((z .fst ∈ D₁ .fst) .fst) ∥ Σ[ y ∶ S ] ⟨ Sat z y ⟩ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (λ h → ∣ val₁ z h , fo-in (val₁ z h) z (wit₁ z h) ∣♯)
      (λ nmem → ∣ val₂ z m nmem , fo-in (val₂ z m nmem) z (wit₂ z m nmem) ∣♯)
```

`-- perf:` `choose` is a sealed extraction from the unique graph value, so the tagged function never unfolds in its consumers.

```agda
  opaque
    choose : (z : S) → Mem z → Σ[ y ∶ S ] ⟨ Sat z y ⟩
    choose z m = extract isSheafL (Sat z) (λ y → ((y ∷ z ∷ []) ⊨ fo) .snd) (uniq z) (exists z m)

  fn : (z : S) → Mem z → S
  fn z m = choose z m .fst

  defines : (z : S) (m : Mem z) → ⟨ (fn z m ∷ z ∷ []) ⊨ fo ⟩♯
  defines z m = choose z m .snd

  only : (z : S) (m : Mem z) (y : S) → ⟨ (y ∷ z ∷ []) ⊨ fo ⟩♯ → y ≡ fn z m
  only z m y h = uniq z y (fn z m) h (defines z m)
```

```agda
  private
    intoL : (y z : S) → LeftW y z → y .fst ∈ᵗ (prodL κ) .fst
    intoL y z (v , hg , e) = subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym e)
      (prodL-in κ (nn 0) v 0∈κ (ran₁ z v hg))

    intoR : (y z : S) → RightW y z → y .fst ∈ᵗ (prodL κ) .fst
    intoR y z (v , hg , e) = subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym e)
      (prodL-in κ (nn 1) v 1∈κ (ran₂ z v hg))

    intoW : (y z : S) → Wit y z → y .fst ∈ᵗ (prodL κ) .fst
    intoW y z (inl (_ , a)) = rec♯ ((y .fst ∈ (prodL κ) .fst) .fst)
      ((y .fst ∈ (prodL κ) .fst) .snd) (intoL y z) a
    intoW y z (inr (_ , b)) = rec♯ ((y .fst ∈ (prodL κ) .fst) .fst)
      ((y .fst ∈ (prodL κ) .fst) .snd) (intoR y z) b

  into : (z : S) (m : Mem z) → (fn z m) .fst ∈ᵗ (prodL κ) .fst
  into z m = rec♯ (((fn z m) .fst ∈ (prodL κ) .fst) .fst) (((fn z m) .fst ∈ (prodL κ) .fst) .snd)
    (intoW (fn z m) z) (fo-out (fn z m) z (defines z m))
```

```agda
  Dmap : DefinableMap
  Dmap = record
    { dom = D ; cod = prodL κ ; fn = fn ; into = into
    ; graph = fo ; defines = defines ; only = only }
```

```agda
  private
    injLL : (y y' z z' : S) → y .fst ≡ y' .fst → LeftW y z → LeftW y' z' → z .fst ≡ z' .fst
    injLL y y' z z' q (v , hg , e) (v' , hg' , e') =
      ij₁ v z z' hg (subst (λ w → pr (z' .fst) w ∈ᵗ E₁ .fst) (sym (p .snd)) hg')
      where
      p : (# 0 ≡ # 0) × (v .fst ≡ v' .fst)
      p = pr-inj (sym e ∙ q ∙ e')

    injRR : (y y' z z' : S) → y .fst ≡ y' .fst → RightW y z → RightW y' z' → z .fst ≡ z' .fst
    injRR y y' z z' q (v , hg , e) (v' , hg' , e') =
      ij₂ v z z' hg (subst (λ w → pr (z' .fst) w ∈ᵗ E₂ .fst) (sym (p .snd)) hg')
      where
      p : (# 1 ≡ # 1) × (v .fst ≡ v' .fst)
      p = pr-inj (sym e ∙ q ∙ e')

    injLR : (y y' z z' : S) → y .fst ≡ y' .fst → LeftW y z → RightW y' z' → z .fst ≡ z' .fst
    injLR y y' z z' q (v , hg , e) (v' , hg' , e') =
      ⊥₀-rec (znots (#-inj 0 1 (pr-inj (sym e ∙ q ∙ e') .fst)))

    injRL : (y y' z z' : S) → y .fst ≡ y' .fst → RightW y z → LeftW y' z' → z .fst ≡ z' .fst
    injRL y y' z z' q (v , hg , e) (v' , hg' , e') =
      ⊥₀-rec (snotz (#-inj 1 0 (pr-inj (sym e ∙ q ∙ e') .fst)))

    injW : (y y' z z' : S) → y .fst ≡ y' .fst → Wit y z → Wit y' z' → z .fst ≡ z' .fst
    injW y y' z z' q (inl (_ , a)) (inl (_ , a')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injLL y y' z z' q s) a') a
    injW y y' z z' q (inl (_ , a)) (inr (_ , b')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injLR y y' z z' q s) b') a
    injW y y' z z' q (inr (_ , b)) (inl (_ , a')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injRL y y' z z' q s) a') b
    injW y y' z z' q (inr (_ , b)) (inr (_ , b')) = rec♯ ((z .fst ≡ z' .fst) , trunc _ _)
      (nullPath _ _) (λ s → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
        (injRR y y' z z' q s) b') b

  inj : (z : S) (m : Mem z) (z' : S) (m' : Mem z')
      → (fn z m) .fst ≡ (fn z' m') .fst → z .fst ≡ z' .fst
  inj z m z' m' q = rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
    (λ w → rec♯ ((z .fst ≡ z' .fst) , trunc _ _) (nullPath _ _)
      (injW (fn z m) (fn z' m') z z' q w) (fo-out (fn z' m') z' (defines z' m')))
    (fo-out (fn z m) z (defines z m))

  injL : InjL D (prodL κ)
  injL = Inj.injL Dmap inj
```

</div>
</details>

```agda
tag-union : (κ : S) → # 0 ∈ᵗ κ .fst → # 1 ∈ᵗ κ .fst
          → (D₁ D₂ : S) → InjL D₁ κ → InjL D₂ κ
          → InjL (unionʟ (pairʟ D₁ D₂)) (prodL κ)
tag-union κ h0 h1 D₁ D₂ u v =
  rec♯ ∥ Σ[ F ∶ S ] InjCode F (unionʟ (pairʟ D₁ D₂)) (prodL κ) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ { (E₁ , c₁) →
      rec♯ ∥ Σ[ F ∶ S ] InjCode F (unionʟ (pairʟ D₁ D₂)) (prodL κ) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
        (λ { (E₂ , c₂) → TagUnion.injL κ h0 h1 D₁ D₂ E₁ E₂ c₁ c₂ }) v })
    u
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module LeastPre (γ : V♯) (oγ : IsOrd γ) (G D P : S)
  (inP : (p z : S) → Holds G p z → p .fst ∈ᵗ P .fst)
  (P⊆L : (p : S) → p .fst ∈ᵗ P .fst → p .fst ∈ᵗ Lset γ)
  (have : (z : S) → z .fst ∈ᵗ D .fst → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem z = z .fst ∈ᵗ D .fst

  private
    graphFo : Formula S 2
    graphFo = appC G i0 i1

    have-γ : (z : S) → Mem z
           → ∥ Σ[ p ∶ S ] ((p .fst ∈ᵗ Lset γ) × ⟨ (p ∷ z ∷ []) ⊨ graphFo ⟩♯) ∥♯[ ℓ ]
    have-γ z m = map♯
      (λ { (p , h) → p , P⊆L p (inP p z h)
                       , subst ⟨_⟩♯ (sym (appC-adequate G i0 i1 (p ∷ z ∷ []))) h })
      (have z m)

    module Ls = Least γ oγ D graphFo have-γ using ( fn; fn-holds; Dmap; T; T-in; T-out )
```

```agda
  fn : (z : S) → Mem z → S
  fn = Ls.fn

  fn-holds : (z : S) (m : Mem z) → Holds G (fn z m) z
  fn-holds z m = subst ⟨_⟩♯ (appC-adequate G i0 i1 (fn z m ∷ z ∷ [])) (Ls.fn-holds z m)

  Dmap : DefinableMap
  Dmap = record Ls.Dmap { cod = P ; into = λ z m → inP (fn z m) z (fn-holds z m) }

  T : S
  T = Ls.T

  T-in : (z : S) (m : Mem z) → pr (z .fst) ((fn z m) .fst) ∈ᵗ T .fst
  T-in = Ls.T-in

  T-out : (z e : S) → pr (z .fst) (e .fst) ∈ᵗ T .fst
        → Σ[ m ∶ Mem z ] (e .fst ≡ (fn z m) .fst)
  T-out = Ls.T-out
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Functional
    (funct : (p z z' : S) → Holds G p z → Holds G p z' → z .fst ≡ z' .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    inj : (z : S) (m : Mem z) (z' : S) (m' : Mem z')
        → (fn z m) .fst ≡ (fn z' m') .fst → z .fst ≡ z' .fst
    inj z m z' m' q = funct (fn z m) z z' (fn-holds z m)
      (subst (λ w → pr w (z' .fst) ∈ᵗ G .fst) (sym q) (fn-holds z' m'))

    injL : InjL D P
    injL = Inj.injL Dmap inj
```

</div>
</details>

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Point (κ : S) (0∈κ : # 0 ∈ᵗ κ .fst) (a : S) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Y : S
  Y = sglʟ a

  Y-in : a .fst ∈ᵗ Y .fst
  Y-in = sglʟ-in a (a .fst) refl

  Y-out : (z : S) → z .fst ∈ᵗ Y .fst → z .fst ≡ a .fst
  Y-out z = sglʟ-out a (z .fst)

  fo : Formula S 2
  fo = var i0 ≐ con ∅ʟ

  Dmap : DefinableMap
  Dmap = record
    { dom = Y ; cod = κ ; fn = λ _ _ → nn 0
    ; into = λ _ _ → 0∈κ
    ; graph = fo
    ; defines = λ z m → refl
    ; only = λ z m y h → L≡ h }

  inj : (z : S) (m : z .fst ∈ᵗ Y .fst) (z' : S) (m' : z' .fst ∈ᵗ Y .fst)
      → (nn 0) .fst ≡ (nn 0) .fst → z .fst ≡ z' .fst
  inj z m z' m' _ = Y-out z m ∙ sym (Y-out z' m')

  injL : InjL Y κ
  injL = Inj.injL Dmap inj
```

</div>
</details>

```agda
nullInjCode : (F a b : S) → isNull ℓ (InjCode F a b , isPropInjCode F a b)
nullInjCode F a b P d f =
    ((F ∷ a ∷ []) ⊨ svAt zero) .snd P d (λ p → f p .fst)
  , ((F ∷ a ∷ []) ⊨ domAt zero (suc zero)) .snd P d (λ p → f p .snd .fst)
  , ((F ∷ a ∷ []) ⊨ injAt zero) .snd P d (λ p → f p .snd .snd .fst)
  , (λ x y h → (y .fst ∈ b .fst) .snd P d (λ p → f p .snd .snd .snd x y h))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Count (lam : V♯) (ordλ : IsOrd lam)
  (succλ : (d : V♯) → d ∈ᵗ lam → sucV d ∈ᵗ lam)
  (X : V♯) (X⊆L : (x : V♯) → x ∈ᵗ X → x ∈ᵗ Lset lam)
  (∅∈λ : ∅ ∈ᵗ lam)
  (elem : Frame.A.Elementary lam ordλ succλ X X⊆L ∅∈λ)
  (sup : Superadequate lam)
  (X-isL : ⟨ isL X ⟩)
  (κ : S) (oκ : IsOrd (κ .fst)) (cκ : IsCardinalL κ) (κ∉ω : κ .fst ∈ᵗ ω → ⊥₀)
  (base : InjL (X , X-isL) κ) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module Cn = Condense′ lam ordλ succλ X X⊆L ∅∈λ elem sup X-isL
    using ( hullStep; hullL; hullStep⊆Hull )
  module B = Telescope.Build lam ordλ succλ X X⊆L ∅∈λ
    using ( Φ; Φ-out; LeastWitness; leastWitnessFo; leastWitness-in; leastWitness-out
          ; LeastWitnessData; leastWitness-data; leastWitness-unique; witFo-leastWitness
          ; Body; pack )
  module It = Telescope.HullIter.It lam ordλ succλ X X⊆L ∅∈λ X-isL B.pack
    using ( Num; iter; iter-in; iter-out; iterUnion-out; ω-num )
  module HSH = HullStage.H lam ordλ succλ X X⊆L ∅∈λ using ( Hull⊆L )
  open Cn using ( hullStep; hullL )
```

```agda
  num∈κ : (k : ℕ) → # k ∈ᵗ κ .fst
  num∈κ k = ω⊆ (κ .fst) oκ κ∉ω (# k) (#∈ω k)

  pairκ : InjL (prodL κ) κ
  pairκ = pair-law κ oκ cκ κ∉ω

  Lω↪κ : InjL Lω κ
  Lω↪κ = injl-trans Lω ωʟ κ limit-stage-counted
    (inclusion-coded ωʟ κ (λ z hz → ω⊆ (κ .fst) oκ κ∉ω z hz))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module OneStep (Z : S) (Z⊆ : (z : V♯) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
                 (E : S) (cE : InjCode E Z κ) where
```
</summary>
<div class="submodule-fold-content">

```agda
    ΦZ : S
    ΦZ = B.Φ Z
```

```agda
    opaque
      D₂ : S
      D₂ = hasSeparationL ΦZ (¬̇ (var i0 ∈̇ con Z)) .fst .fst

      D₂-spec : (z : S) → (z ∈ˢ D₂)
              ≡ ((z ∈ˢ ΦZ) ∧̃ ((z ∷ []) ⊨ ¬̇ (var i0 ∈̇ con Z)))
      D₂-spec z = hasSeparationL ΦZ (¬̇ (var i0 ∈̇ con Z)) .fst .snd z

    opaque
      D₂-in : (z : S) → z .fst ∈ᵗ ΦZ .fst → (z .fst ∈ᵗ Z .fst → ⊥₀) → z .fst ∈ᵗ D₂ .fst
      D₂-in z h nmem = subst ⟨_⟩♯ (sym (D₂-spec z)) (h , λ z∈ → lift (nmem z∈))

      D₂-out : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ∈ᵗ ΦZ .fst × (z .fst ∈ᵗ Z .fst → ⊥₀)
      D₂-out z h = r .fst , λ z∈ → lower (r .snd z∈)
        where
        r : z .fst ∈ᵗ ΦZ .fst × ⟨ (z ∷ []) ⊨ ¬̇ (var i0 ∈̇ con Z) ⟩♯
        r = subst ⟨_⟩♯ (D₂-spec z) h
```

```agda
    opaque
      D∅ : S
      D∅ = hasSeparationL D₂ (var i0 ≐ con ∅ʟ) .fst .fst

      D∅-spec : (z : S) → (z ∈ˢ D∅)
              ≡ ((z ∈ˢ D₂) ∧̃ ((z ∷ []) ⊨ var i0 ≐ con ∅ʟ))
      D∅-spec z = hasSeparationL D₂ (var i0 ≐ con ∅ʟ) .fst .snd z

    opaque
      D∅-in : (z : S) → z .fst ∈ᵗ D₂ .fst → z .fst ≡ ∅ → z .fst ∈ᵗ D∅ .fst
      D∅-in z h e = subst ⟨_⟩♯ (sym (D∅-spec z)) (h , e)

      D∅-out : (z : S) → z .fst ∈ᵗ D∅ .fst → z .fst ∈ᵗ D₂ .fst × (z .fst ≡ ∅)
      D∅-out z h = subst ⟨_⟩♯ (D∅-spec z) h
```

```agda
    opaque
      Dw : S
      Dw = hasSeparationL D₂ (¬̇ (var i0 ≐ con ∅ʟ)) .fst .fst

      Dw-spec : (z : S) → (z ∈ˢ Dw)
              ≡ ((z ∈ˢ D₂) ∧̃ ((z ∷ []) ⊨ ¬̇ (var i0 ≐ con ∅ʟ)))
      Dw-spec z = hasSeparationL D₂ (¬̇ (var i0 ≐ con ∅ʟ)) .fst .snd z

    opaque
      Dw-in : (z : S) → z .fst ∈ᵗ D₂ .fst → (z .fst ≡ ∅ → ⊥₀) → z .fst ∈ᵗ Dw .fst
      Dw-in z h ne = subst ⟨_⟩♯ (sym (Dw-spec z)) (h , λ q → lift (ne q))

      Dw-out : (z : S) → z .fst ∈ᵗ Dw .fst → z .fst ∈ᵗ D₂ .fst × (z .fst ≡ ∅ → ⊥₀)
      Dw-out z h = r .fst , λ q → lower (r .snd q)
        where
        r : z .fst ∈ᵗ D₂ .fst × ⟨ (z ∷ []) ⊨ ¬̇ (var i0 ≐ con ∅ʟ) ⟩♯
        r = subst ⟨_⟩♯ (Dw-spec z) h
```

```agda
    module U₁ = Union2 Z D₂ using ( D; in₁; in₂ )
    module U₃ = Union2 D∅ Dw using ( D; in₁; in₂ )

    ΦZ⊆ : (z : V♯) → z ∈ᵗ ΦZ .fst → z ∈ᵗ U₁.D .fst
    ΦZ⊆ z h = byCases ((z ∈ Z .fst) .fst) ((z ∈ U₁.D .fst) .fst) ((z ∈ U₁.D .fst) .snd)
      (λ hz → U₁.in₁ zS hz) (λ nz → U₁.in₂ zS (D₂-in zS h nz))
      where
      zS : S
      zS = z , isL-trans {x = ΦZ .fst} {y = z} h (ΦZ .snd)

    D₂⊆ : (z : V♯) → z ∈ᵗ D₂ .fst → z ∈ᵗ U₃.D .fst
    D₂⊆ z h = byCases ((z ≡ ∅) , trunc z ∅) ((z ∈ U₃.D .fst) .fst) ((z ∈ U₃.D .fst) .snd)
      (λ e → U₃.in₁ zS (D∅-in zS h e)) (λ ne → U₃.in₂ zS (Dw-in zS h ne))
      where
      zS : S
      zS = z , isL-trans {x = D₂ .fst} {y = z} h (D₂ .snd)

    D∅↪κ : InjL D∅ κ
    D∅↪κ = inclusion-coded D∅ κ
      (λ z hz → subst (λ w → w ∈ᵗ κ .fst)
        (sym (D∅-out (z , isL-trans {x = D∅ .fst} {y = z} hz (D∅ .snd)) hz .snd)) (num∈κ 0))
```

```agda
    module U₂ = Union2 Lω (seqL Z) using ( D; in₁; in₂ )

    PB : S
    PB = prodL U₂.D

    opaque
      pin₅ : Formula S 5
      pin₅ = pinAt Z B.leastWitnessFo

      pin₅-in : (e s z p q : S) → B.LeastWitness Z e s z
              → ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯
      pin₅-in e s z p q h =
        pin-in Z B.leastWitnessFo (e ∷ s ∷ z ∷ p ∷ q ∷ [])
          (B.leastWitness-in Z e s z p q h)

      pin₅-out : (e s z p q : S) → ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯
               → B.LeastWitness Z e s z
      pin₅-out e s z p q h =
        B.leastWitness-out Z e s z p q
          (pin-out Z B.leastWitnessFo (e ∷ s ∷ z ∷ p ∷ q ∷ []) h)
```

```agda
    GWit : (p z : S) → Type (ℓ-suc ℓ)
    GWit p z = Σ[ s ∶ S ] Σ[ e ∶ S ] ((p .fst ≡ pr (s .fst) (e .fst)) × B.LeastWitness Z e s z)

    GW : (p z : S) → Ω♯ ℓ
    GW p z = ∥ GWit p z ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

    opaque
      se₃ : Formula S 3
      se₃ = ∃̇ (∃̇ (prAtL i3 i1 i0 ∧̇ pin₅))

      se₃-in : (z p q s e : S) → p .fst ≡ pr (s .fst) (e .fst)
             → B.LeastWitness Z e s z → ⟨ (z ∷ p ∷ q ∷ []) ⊨ se₃ ⟩♯
      se₃-in z p q s e qp h =
        ∣ s , ∣ e , ( subst ⟨_⟩♯ (sym (prAtL-adequate i3 i1 i0 (e ∷ s ∷ z ∷ p ∷ q ∷ []))) qp
                    , pin₅-in e s z p q h ) ∣♯ ∣♯

      se₃-out : (z p q : S) → ⟨ (z ∷ p ∷ q ∷ []) ⊨ se₃ ⟩♯ → ⟨ GW p z ⟩♯
      se₃-out z p q h = bind♯ h at₁
        where
        at₂ : (s : S) → Σ[ e ∶ S ] ( ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                                   × ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯ )
            → ⟨ GW p z ⟩♯
        at₂ s (e , (qp , h')) = ∣ s , e
          , ( subst ⟨_⟩♯ (prAtL-adequate i3 i1 i0 (e ∷ s ∷ z ∷ p ∷ q ∷ [])) qp
            , pin₅-out e s z p q h' ) ∣♯
        at₁ : Σ[ s ∶ S ] ∥ Σ[ e ∶ S ] ( ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                                      × ⟨ (e ∷ s ∷ z ∷ p ∷ q ∷ []) ⊨ pin₅ ⟩♯ ) ∥♯[ ℓ ]
            → ⟨ GW p z ⟩♯
        at₁ (s , h') = bind♯ h' (at₂ s)
```

```agda
    private module WitnessGraph = Relation PB Dw ((var i1 ∈̇ con PB) ∧̇ se₃)
              (λ p z → (p ∈ˢ PB) ∧̃ GW p z)
              (λ p z q h → h .fst , se₃-out z p q (h .snd))
              (λ p z q h → h .fst , rec♯ (((z ∷ p ∷ q ∷ []) ⊨ se₃) .fst)
                (((z ∷ p ∷ q ∷ []) ⊨ se₃) .snd)
                (λ { (s , e , qp , hw) → se₃-in z p q s e qp hw }) (h .snd))

    G : S
    G = WitnessGraph.rel

    G-in : (p z : S) → p .fst ∈ᵗ PB .fst → z .fst ∈ᵗ Dw .fst
         → (s e : S) → p .fst ≡ pr (s .fst) (e .fst)
         → B.LeastWitness Z e s z → Holds G p z
    G-in p z hp hz s e qp h =
      WitnessGraph.into p z hp hz (hp , ∣ s , e , qp , h ∣♯)

    G-out : (p z : S) → Holds G p z → p .fst ∈ᵗ PB .fst × ⟨ GW p z ⟩♯
    G-out = WitnessGraph.pair-out
```

```agda
    have : (z : S) → z .fst ∈ᵗ Dw .fst → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
    have z hz = bind♯ (B.Φ-out Z z (D₂-out z (Dw-out z hz .fst) .fst)) body
      where
      body : B.Body Z z → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
      body (inl h) = ⊥₀-rec (D₂-out z (Dw-out z hz .fst) .snd h)
      body (inr (inl e)) = ⊥₀-rec (Dw-out z hz .snd e)
      body (inr (inr hw)) = bind♯ (B.witFo-leastWitness z Z hw) read
        where
        read : Σ[ e ∶ S ] Σ[ s ∶ S ] B.LeastWitness Z e s z
             → ∥ Σ[ p ∶ S ] Holds G p z ∥♯[ ℓ ]
        read (e , s , hw') = map♯ at (B.leastWitness-data Z e s z hw')
          where
          at : B.LeastWitnessData Z e s → Σ[ p ∶ S ] Holds G p z
          at (n , g , qe , hs) = prʟ s e
            , G-in (prʟ s e) z
                (subst (λ w → w ∈ᵗ PB .fst) (sym (prʟ-fst s e))
                  (prodL-in U₂.D s e (U₂.in₁ s hs)
                    (U₂.in₂ e (seqL-in Z n e
                      (subst (λ w → w ∈ᵗ (envSet Z n) .fst) (sym qe) (envSet-in Z g))))))
                hz s e (prʟ-fst s e) hw'
```

```agda
    funct : (p z z' : S) → Holds G p z → Holds G p z' → z .fst ≡ z' .fst
    funct p z z' h h' = rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
      (nullPath (z .fst) (z' .fst))
      (λ a → rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
        (nullPath (z .fst) (z' .fst)) (read a) (G-out p z' h' .snd))
      (G-out p z h .snd)
      where
      read : GWit p z → GWit p z' → z .fst ≡ z' .fst
      read (s , e , q , hw) (s₂ , e₂ , q₂ , hw₂) =
        B.leastWitness-unique Z e s z z' hw hw₂'
        where
        ee : (s₂ .fst ≡ s .fst) × (e₂ .fst ≡ e .fst)
        ee = pr-inj (sym q₂ ∙ q)
        hw₂' : B.LeastWitness Z e s z'
        hw₂' = subst2 (λ e' s' → B.LeastWitness Z e' s' z')
          (L≡ {x = e₂} {y = e} (ee .snd)) (L≡ {x = s₂} {y = s} (ee .fst)) hw₂
```

```agda
    γG : V♯
    γG = stage (PB .fst) (PB .snd)

    oγG : IsOrd γG
    oγG = stage-ord (PB .fst) (PB .snd)

    PB⊆Lγ : (p : S) → p .fst ∈ᵗ PB .fst → p .fst ∈ᵗ Lset γG
    PB⊆Lγ p hp = Lset-trans γG {x = PB .fst} {y = p .fst} hp (stage-mem (PB .fst) (PB .snd))

    module LP = LeastPre γG oγG G Dw PB (λ p z h → G-out p z h .fst) PB⊆Lγ have
      using ( module Functional )

    Dw↪PB : InjL Dw PB
    Dw↪PB = LP.Functional.injL funct

    seq↪κ : InjL (seqL Z) κ
    seq↪κ = injl-trans (seqL Z) (seqL κ) κ (seq-map Z κ E cE) (seq-count κ oκ κ∉ω)

    PB↪κ : InjL PB κ
    PB↪κ = injl-trans PB (prodL κ) κ
      (prod-inj U₂.D κ
        (injl-trans U₂.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) Lω (seqL Z) Lω↪κ seq↪κ) pairκ))
      pairκ

    Dw↪κ : InjL Dw κ
    Dw↪κ = injl-trans Dw PB κ Dw↪PB PB↪κ

    D₂↪κ : InjL D₂ κ
    D₂↪κ = injl-trans D₂ U₃.D κ (inclusion-coded D₂ U₃.D D₂⊆)
      (injl-trans U₃.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) D∅ Dw D∅↪κ Dw↪κ) pairκ)

    result : InjL ΦZ κ
    result = injl-trans ΦZ U₁.D κ (inclusion-coded ΦZ U₁.D ΦZ⊆)
      (injl-trans U₁.D (prodL κ) κ (tag-union κ (num∈κ 0) (num∈κ 1) Z D₂ ∣ E , cE ∣♯ D₂↪κ) pairκ)
```

</div>
</details>

```agda
  step-count : (Z : S) → ((z : V♯) → z ∈ᵗ Z .fst → z ∈ᵗ Lset lam)
             → InjL Z κ → InjL (B.Φ Z) κ
  step-count Z Z⊆ = rec♯ ∥ Σ[ F ∶ S ] InjCode F (B.Φ Z) κ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ { (E , cE) → OneStep.result Z Z⊆ E cE })
```

```agda
  iter⊆L : (n : ℕ) (z : V♯) → z ∈ᵗ (hullStep n) .fst → z ∈ᵗ Lset lam
  iter⊆L n z hz = HSH.Hull⊆L z (Cn.hullStep⊆Hull n z hz)

  counted : (n : ℕ) → InjL (hullStep n) κ
  counted 0    = base
  counted (suc n) = step-count (hullStep n) (iter⊆L n) (counted n)
```

```agda
  HoldsAt : ℕ → V♯ → Ω♯ ℓ
  HoldsAt n σ = ∥ Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset σ) × InjCode F (hullStep n) κ) ∥♯ₚ[ ℓ ]
              , isNull∥∥♯ _
```

`-- perf:` `ls` is a sealed least-ordinal construction, so the stage bound `γ` never unfolds the search.

```agda
  opaque
    ls : (n : ℕ) → LeastOrd (HoldsAt n)
    ls n = leastOrd (HoldsAt n) (map♯ from (counted n))
      where
      from : Σ[ F ∶ S ] InjCode F (hullStep n) κ
           → Σ[ α ∶ V♯ ] (IsOrd α × ⟨ HoldsAt n α ⟩♯)
      from (F , code) = stage (F .fst) (F .snd) , stage-ord (F .fst) (F .snd)
        , ∣ F , stage-mem (F .fst) (F .snd) , code ∣♯
```

```agda
  opaque
    γ : V♯
    γ = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst) .fst

    oγ : IsOrd γ
    oγ = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst) .snd .fst

    bnd-in : (n : ℕ) → ls n .fst ∈ᵗ γ
    bnd-in n = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ) (λ n → ls (lower n) .fst) (λ n → ls (lower n) .snd .fst)
                 .snd .snd (lift n)
```

```agda
  code-at-γ : (n : ℕ) → ⟨ HoldsAt n γ ⟩♯
  code-at-γ n = map♯ raise (ls n .snd .snd .fst)
    where
    raise : Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset (ls n .fst)) × InjCode F (hullStep n) κ)
          → Σ[ F ∶ S ] ((F .fst ∈ᵗ Lset γ) × InjCode F (hullStep n) κ)
    raise (F , h , code) = F , Lset-mono {α = γ} {β = ls n .fst} (bnd-in n) h , code
```

```agda
  opaque
    Lγ : S
    Lγ = LsetS γ oγ

    Lγ-fst : Lγ .fst ≡ Lset γ
    Lγ-fst = refl
```

```agda
  opaque
    Iter : S
    Iter = It.iter

    Iter-in : (n : ℕ) → pr (# n) ((hullStep n) .fst) ∈ᵗ Iter .fst
    Iter-in = It.iter-in

    Iter-out : (y : S) → y .fst ∈ᵗ Iter .fst
             → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ pr (# n) ((hullStep n) .fst)) ∥♯[ ℓ ]
    Iter-out = It.iter-out
```

```agda
  TabWit : (F n : S) → Type (ℓ-suc ℓ)
  TabWit F n = (F .fst ∈ᵗ Lset γ) × ∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode F Zn κ) ∥♯[ ℓ ]

  TabP : (F n : S) → Ω♯ ℓ
  TabP F n = (F .fst ∈ Lset γ)
           ∧̃ (∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode F Zn κ) ∥♯ₚ[ ℓ ] , isNull∥∥♯ _)

  opaque
    tabBody : Formula S 3
    tabBody = (var i1 ∈̇ con Lγ) ∧̇ ∃̇ (appC Iter i1 i0 ∧̇ injFo κ i2 i0)

    tab-read : (F n q : S) → ⟨ (n ∷ F ∷ q ∷ []) ⊨ tabBody ⟩♯ → TabWit F n
    tab-read F n q (hF , h) = subst (λ w → F .fst ∈ᵗ w) Lγ-fst hF
      , map♯ (λ { (Zn , hI , hc) → Zn
          , subst ⟨_⟩♯ (appC-adequate Iter i1 i0 (Zn ∷ n ∷ F ∷ q ∷ [])) hI
          , InjFo.read κ i2 i0 (Zn ∷ n ∷ F ∷ q ∷ []) hc }) h

    tab-fill : (F n q : S) → TabWit F n → ⟨ (n ∷ F ∷ q ∷ []) ⊨ tabBody ⟩♯
    tab-fill F n q (hF , h) = subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) hF
      , map♯ (λ { (Zn , hI , hc) → Zn
          , subst ⟨_⟩♯ (sym (appC-adequate Iter i1 i0 (Zn ∷ n ∷ F ∷ q ∷ []))) hI
          , InjFo.fill κ i2 i0 (Zn ∷ n ∷ F ∷ q ∷ []) hc }) h
```

```agda
  private module TableGraph = Relation Lγ ωʟ tabBody TabP tab-read tab-fill

  Gt : S
  Gt = TableGraph.rel

  Gt-in : (F n Zn : S) → F .fst ∈ᵗ Lset γ → n .fst ∈ᵗ ωʟ .fst
        → Holds Iter n Zn → InjCode F Zn κ → Holds Gt F n
  Gt-in F n Zn hF hn hI code = TableGraph.into F n
    (subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) hF) hn (hF , ∣ Zn , hI , code ∣♯)

  Gt-out : (F n : S) → Holds Gt F n → TabWit F n
  Gt-out = TableGraph.pair-out
```

```agda
  have-code : (n : S) → n .fst ∈ᵗ ωʟ .fst → ∥ Σ[ F ∶ S ] Holds Gt F n ∥♯[ ℓ ]
  have-code n hn = bind♯ (It.ω-num n hn) at
    where
    at : It.Num n → ∥ Σ[ F ∶ S ] Holds Gt F n ∥♯[ ℓ ]
    at (k , qk) = map♯
      (λ { (F , hF , code) → F
         , Gt-in F n (hullStep k) hF hn
             (subst (λ w → pr w ((hullStep k) .fst) ∈ᵗ Iter .fst) (cong (λ p → p .fst) qk) (Iter-in k)) code })
      (code-at-γ k)
```

```agda
  module Tb = LeastPre γ oγ Gt ωʟ Lγ
    (λ F n h → subst (λ w → F .fst ∈ᵗ w) (sym Lγ-fst) (Gt-out F n h .fst))
    (λ F hF → subst (λ w → F .fst ∈ᵗ w) Lγ-fst hF)
    have-code
    using ( T; fn; T-in; T-out; fn-holds )

  Te : S
  Te = Tb.T

  eS : (n : S) → n .fst ∈ᵗ ωʟ .fst → S
  eS = Tb.fn

  Te-in : (n : S) (m : n .fst ∈ᵗ ωʟ .fst) → pr (n .fst) ((eS n m) .fst) ∈ᵗ Te .fst
  Te-in = Tb.T-in

  Te-out : (n F : S) → pr (n .fst) (F .fst) ∈ᵗ Te .fst
         → Σ[ m ∶ n .fst ∈ᵗ ωʟ .fst ] (F .fst ≡ (eS n m) .fst)
  Te-out = Tb.T-out

  e-wit : (n : S) (m : n .fst ∈ᵗ ωʟ .fst)
        → ∥ Σ[ Zn ∶ S ] (Holds Iter n Zn × InjCode (eS n m) Zn κ) ∥♯[ ℓ ]
  e-wit n m = Gt-out (eS n m) n (Tb.fn-holds n m) .snd
```

```agda
  e-code : (k : ℕ) → InjCode (eS (nn k) (#∈ω k)) (hullStep k) κ
  e-code k = rec♯ (InjCode F (hullStep k) κ , isPropInjCode F (hullStep k) κ)
    (nullInjCode F (hullStep k) κ) read (e-wit (nn k) (#∈ω k))
    where
    F : S
    F = eS (nn k) (#∈ω k)

    read : Σ[ Zn ∶ S ] (Holds Iter (nn k) Zn × InjCode F Zn κ) → InjCode F (hullStep k) κ
    read (Zn , hI , code) = rec♯ (InjCode F (hullStep k) κ , isPropInjCode F (hullStep k) κ)
      (nullInjCode F (hullStep k) κ) at
      (Iter-out (prʟ (nn k) Zn) (subst (λ w → w ∈ᵗ Iter .fst) (sym (prʟ-fst (nn k) Zn)) hI))
      where
      at : Σ[ k' ∶ ℕ ] ((prʟ (nn k) Zn) .fst ≡ pr (# k') ((hullStep k') .fst))
         → InjCode F (hullStep k) κ
      at (k' , q) = injcode-resp F F Zn (hullStep k) κ refl
        (ee .snd ∙ cong (λ j → (hullStep j) .fst) (sym (#-inj k k' (ee .fst)))) code
        where
        ee : (# k ≡ # k') × (Zn .fst ≡ (hullStep k') .fst)
        ee = pr-inj (sym (prʟ-fst (nn k) Zn) ∙ q)
```

```agda
  FinW : (p z : S) → Type (ℓ-suc ℓ)
  FinW p z = Σ[ n ∶ S ] Σ[ v ∶ S ] Σ[ F ∶ S ]
    ((p .fst ≡ pr (n .fst) (v .fst)) × n .fst ∈ᵗ ωʟ .fst × Holds Te n F × Holds F z v)

  FinWit : (p z : S) → Ω♯ ℓ
  FinWit p z = ∥ FinW p z ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

  opaque
    inner₆ : Formula S 6
    inner₆ = appC Te i2 i0 ∧̇ appAt i0 i3 i1

    inner₆-in : (F v n z p q : S) → Holds Te n F → Holds F z v
              → ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯
    inner₆-in F v n z p q ht hv =
        subst ⟨_⟩♯ (sym (appC-adequate Te i2 i0 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []))) ht
      , subst ⟨_⟩♯ (sym (appAt-adequate i0 i3 i1 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []))) hv

    inner₆-out : (F v n z p q : S) → ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯
               → Holds Te n F × Holds F z v
    inner₆-out F v n z p q (ht , hv) =
        subst ⟨_⟩♯ (appC-adequate Te i2 i0 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ [])) ht
      , subst ⟨_⟩♯ (appAt-adequate i0 i3 i1 (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ [])) hv
```

```agda
  opaque
    nv₃ : Formula S 3
    nv₃ = ∃̇ (∃̇ (prAtL i3 i1 i0 ∧̇ ((var i1 ∈̇ con ωʟ) ∧̇ ∃̇ inner₆)))

    nv₃-in : (z p q n v F : S) → p .fst ≡ pr (n .fst) (v .fst) → n .fst ∈ᵗ ωʟ .fst
           → Holds Te n F → Holds F z v → ⟨ (z ∷ p ∷ q ∷ []) ⊨ nv₃ ⟩♯
    nv₃-in z p q n v F qp hn ht hv =
      ∣ n , ∣ v , ( subst ⟨_⟩♯ (sym (prAtL-adequate i3 i1 i0 (v ∷ n ∷ z ∷ p ∷ q ∷ []))) qp
                  , ( hn , ∣ F , inner₆-in F v n z p q ht hv ∣♯ ) ) ∣♯ ∣♯

    nv₃-out : (z p q : S) → ⟨ (z ∷ p ∷ q ∷ []) ⊨ nv₃ ⟩♯ → ⟨ FinWit p z ⟩♯
    nv₃-out z p q h = bind♯ h at₁
      where
      Inner : (n v : S) → Type (ℓ-suc ℓ)
      Inner n v = ⟨ (v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ prAtL i3 i1 i0 ⟩♯
                × ( n .fst ∈ᵗ ωʟ .fst
                  × ∥ Σ[ F ∶ S ] ⟨ (F ∷ v ∷ n ∷ z ∷ p ∷ q ∷ []) ⊨ inner₆ ⟩♯ ∥♯[ ℓ ] )
      at₃ : (n v : S) → Inner n v → ⟨ FinWit p z ⟩♯
      at₃ n v (qp , (hn , h')) = map♯
        (λ { (F , hi) → n , v , F
           , ( subst ⟨_⟩♯ (prAtL-adequate i3 i1 i0 (v ∷ n ∷ z ∷ p ∷ q ∷ [])) qp
             , hn , inner₆-out F v n z p q hi ) }) h'
      at₂ : (n : S) → Σ[ v ∶ S ] Inner n v → ⟨ FinWit p z ⟩♯
      at₂ n (v , h') = at₃ n v h'
      at₁ : Σ[ n ∶ S ] ∥ Σ[ v ∶ S ] Inner n v ∥♯[ ℓ ] → ⟨ FinWit p z ⟩♯
      at₁ (n , h') = bind♯ h' (at₂ n)
```

```agda
  private module FinalGraph = Relation (prodL κ) hullL nv₃ FinWit
            (λ p z q → nv₃-out z p q)
            (λ p z q → rec♯ (((z ∷ p ∷ q ∷ []) ⊨ nv₃) .fst) (((z ∷ p ∷ q ∷ []) ⊨ nv₃) .snd)
              (λ { (n , v , F , qp , hn , ht , hv) → nv₃-in z p q n v F qp hn ht hv }))

  Gf : S
  Gf = FinalGraph.rel

  Gf-in : (p z n v F : S) → p .fst ∈ᵗ (prodL κ) .fst → z .fst ∈ᵗ hullL .fst
        → p .fst ≡ pr (n .fst) (v .fst) → n .fst ∈ᵗ ωʟ .fst → Holds Te n F → Holds F z v
        → Holds Gf p z
  Gf-in p z n v F hp hz qp hn ht hv = FinalGraph.into p z hp hz ∣ n , v , F , qp , hn , ht , hv ∣♯

  Gf-out : (p z : S) → Holds Gf p z → ⟨ FinWit p z ⟩♯
  Gf-out = FinalGraph.pair-out
```

```agda
  entry-ran : (n F z v : S) → Holds Te n F → Holds F z v → v .fst ∈ᵗ κ .fst
  entry-ran n F z v ht hv = rec♯ ((v .fst ∈ κ .fst) .fst) ((v .fst ∈ κ .fst) .snd)
    (λ { (Zn , _ , code) → ((code .snd) .snd) .snd z v
          (subst (λ w → pr (z .fst) (v .fst) ∈ᵗ w) (Te-out n F ht .snd) hv) })
    (e-wit n (Te-out n F ht .fst))

  inPκ : (p z : S) → Holds Gf p z → p .fst ∈ᵗ (prodL κ) .fst
  inPκ p z h = rec♯ ((p .fst ∈ (prodL κ) .fst) .fst) ((p .fst ∈ (prodL κ) .fst) .snd)
    (λ { (n , v , F , (qp , hn , ht , hv)) →
       subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym qp)
         (prodL-in κ n v (ω⊆ (κ .fst) oκ κ∉ω (n .fst) hn) (entry-ran n F z v ht hv)) })
    (Gf-out p z h)
```

```agda
  have-fin : (z : S) → z .fst ∈ᵗ hullL .fst → ∥ Σ[ p ∶ S ] Holds Gf p z ∥♯[ ℓ ]
  have-fin z hz = bind♯ (It.iterUnion-out z hz) at
    where
    at : Σ[ n ∶ ℕ ] z .fst ∈ᵗ (hullStep n) .fst → ∥ Σ[ p ∶ S ] Holds Gf p z ∥♯[ ℓ ]
    at (n , hn) = map♯ val (domAt-in zero (suc zero) (F ∷ hullStep n ∷ []) (((e-code n) .snd) .fst) z hn)
      where
      F : S
      F = eS (nn n) (#∈ω n)
      val : Σ[ v ∶ S ] Holds F z v → Σ[ p ∶ S ] Holds Gf p z
      val (v , hv) = prʟ (nn n) v
        , Gf-in (prʟ (nn n) v) z (nn n) v F
            (subst (λ w → w ∈ᵗ (prodL κ) .fst) (sym (prʟ-fst (nn n) v))
              (prodL-in κ (nn n) v (num∈κ n) ((((e-code n) .snd) .snd) .snd z v hv)))
            hz (prʟ-fst (nn n) v) (#∈ω n) (Te-in (nn n) (#∈ω n)) hv
```

```agda
  funct-fin : (p z z' : S) → Holds Gf p z → Holds Gf p z' → z .fst ≡ z' .fst
  funct-fin p z z' h h' = rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
    (nullPath (z .fst) (z' .fst))
    (λ a → rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst))
      (nullPath (z .fst) (z' .fst)) (read a) (Gf-out p z' h'))
    (Gf-out p z h)
    where
    read : FinW p z → FinW p z' → z .fst ≡ z' .fst
    read (n , v , F , (qp , hn , ht , hv)) (n' , v' , F' , (qp' , hn' , ht' , hv')) =
      rec♯ ((z .fst ≡ z' .fst) , trunc (z .fst) (z' .fst)) (nullPath (z .fst) (z' .fst))
        (λ { (Zn , _ , code) →
           injAt-out zero (eS n m ∷ Zn ∷ []) (((code .snd) .snd) .fst) v z z'
             (subst (λ w → pr (z .fst) (v .fst) ∈ᵗ w) (Te-out n F ht .snd) hv)
             (subst2 (λ u w → pr (z' .fst) u ∈ᵗ w) (sym (ee .snd)) qF hv') })
        (e-wit n m)
      where
      ee : (n .fst ≡ n' .fst) × (v .fst ≡ v' .fst)
      ee = pr-inj (sym qp ∙ qp')
      m : n .fst ∈ᵗ ωʟ .fst
      m = Te-out n F ht .fst
      pth : let
        left : Σ[ c ∶ S ] (c .fst ∈ᵗ ωʟ .fst)
        left = n' , Te-out n' F' ht' .fst
        right : Σ[ c ∶ S ] (c .fst ∈ᵗ ωʟ .fst)
        right = n , m
        in left ≡ right
      pth = Σ≡Prop (λ c → (c .fst ∈ ωʟ .fst) .fst .snd) (L≡ {x = n'} {y = n} (sym (ee .fst)))
      qF : F' .fst ≡ (eS n m) .fst
      qF = Te-out n' F' ht' .snd ∙ (λ i → (eS ((pth i) .fst) ((pth i) .snd)) .fst)
```

```agda
  γf : V♯
  γf = stage ((prodL κ) .fst) ((prodL κ) .snd)

  oγf : IsOrd γf
  oγf = stage-ord ((prodL κ) .fst) ((prodL κ) .snd)

  prodκ⊆Lγ : (p : S) → p .fst ∈ᵗ (prodL κ) .fst → p .fst ∈ᵗ Lset γf
  prodκ⊆Lγ p hp =
    Lset-trans γf {x = (prodL κ) .fst} {y = p .fst} hp (stage-mem ((prodL κ) .fst) ((prodL κ) .snd))

  module LF = LeastPre γf oγf Gf hullL (prodL κ) inPκ prodκ⊆Lγ have-fin using ( module Functional )

  hull↪κ : InjL hullL κ
  hull↪κ = injl-trans hullL (prodL κ) κ (LF.Functional.injL funct-fin) pairκ
```

</div>
</details>

