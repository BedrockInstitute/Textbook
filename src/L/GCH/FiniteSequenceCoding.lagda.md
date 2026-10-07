```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Coding finite sequences below an infinite ordinal
<!--zh-->
# 在无穷序数以下编码有限序列
<!--ja-->
# 無限順序数の下で有限列をコード化する
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter counts the finite sequences over a constructible set. It collects them as one constructible set (`seqL`{.Agda}) and, for an infinite ordinal, proves an internal coded injection of the set of finite sequences over the ordinal into the ordinal (`seq-count`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章对可构造集合上的有限序列计数。它把全部有限序列收集成一个可构造集合 (`seqL`{.Agda})，并对无穷序数证明：该序数上的有限序列之集有到该序数的内部编码单射 (`seq-count`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能集合上の有限列を数える。すべての有限列を一つの構成可能集合にまとめ (`seqL`{.Agda})、無限順序数に対して、その順序数上の有限列の集合からその順序数への内部の符号化された単射があることを証明する (`seq-count`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.FiniteSequenceCoding {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; bind♯; module Connectives; recΩ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; var; con; _≐_; _∧̇_; ∃̇_; ∀̇∈; ∃̇∈ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj )
open import V.Constructions {ℓ} Ωr using ( ω; sucV; #_ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′; #mono )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal {ℓ} Ωr using ( #∈ω; ∈#-elim )
import L.Ordinal.SquareLaw {ℓ} Ωr as SQ
open import L.Axioms.Basic {ℓ} Ωr using ( extensionalL )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Coding.Model {ℓ} Ωr
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-out; domAt; domAt-in
        ; domAt-out; domAt-intro; appAt; appAt-adequate; envOverAt; envOver-sv
        ; envOver-dom; envOverAt-transport; appC; appC-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( numL; sucAtL; sucAtL-adequate )
open import L.Coding.Injection {ℓ} Ωr using ( injAt; module Extract )
open import L.Coding.Environment {ℓ} Ωr using ( lookup-spec )
open import L.Coding.EnvironmentSet {ℓ} Ωr
  using ( Ix; envS; envOver; envSet; envSet-in; envSet-out; module Recover )
open import L.Recursion {ℓ} Ωr using ( Recursion; module Of; mereFunct; smallDom )
open import L.Cardinal {ℓ} Ωr using ( InjL; IsCardinalL )
open import L.InjectionComposition {ℓ} Ωr using ( injl-trans )
open import L.GCH.CardinalRepresentative {ℓ} Ωr using ( cardOf )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap; module Inj )
open import L.GCH.CardinalSquareLaw {ℓ} Ωr using ( prodL; prodL-in; prod-inj; no-fin; ω⊆; pair-law )
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
open import Cubical.Data.Nat.Order
  using ( _<_; ≤-refl; ≤-suc; suc-≤-suc; pred-≤-pred; ¬-<-zero; <-split; zero-≤ )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )
```

```agda
private
  recPath : ∀ {ℓx} {X : Type ℓx} {x y : V♯} → (X → x ≡ y) → ∥ X ∥♯[ ℓ ] → x ≡ y
  recPath {x = x} {y} f t = rec♯ ((x ≡ y) , trunc x y) (nullPath x y) f t
```

```agda
nn : ℕ → S
nn k = # k , numL k
```

```agda
SeqIx : S → Type ℓ
SeqIx A = Σ[ n ∶ ℕ ] Ix A n
```

```agda
private
  amb : (A : S) → S
  amb A = smallDom (SeqIx A) (λ p → envS A (p .snd)) .fst

  amb-in : (A : S) (p : SeqIx A) → (envS A (p .snd)) .fst ∈ᵗ (amb A) .fst
  amb-in A = smallDom (SeqIx A) (λ p → envS A (p .snd)) .snd
```

```agda
seqFo : S → Formula S 1
seqFo A = ∃̇∈ (con ωʟ) (∃̇ ( (var zero ≐ con A)
                        ∧̇ envOverAt (suc (suc zero)) (suc zero) zero ))
```

```agda
opaque
  seqL : S → S
  seqL A = hasSeparationL (amb A) (seqFo A) .fst .fst

  seqL-spec : (A x : S) → (x ∈ˢ seqL A)
            ≡ ((x ∈ˢ amb A) ∧̃ ((x ∷ []) ⊨ seqFo A))
  seqL-spec A = hasSeparationL (amb A) (seqFo A) .fst .snd
```

```agda
seqL-in : (A : S) (n : ℕ) (x : S)
        → x .fst ∈ᵗ (envSet A n) .fst → x .fst ∈ᵗ (seqL A) .fst
seqL-in A n x hx = recΩ (x .fst ∈ (seqL A) .fst) from (envSet-out A n x hx)
  where
  from : Σ[ g ∶ Ix A n ] (x .fst ≡ (envS A g) .fst) → x .fst ∈ᵗ (seqL A) .fst
  from (g , e) = subst (λ w → w ∈ᵗ (seqL A) .fst) (sym e) canonical
    where
    canonical : (envS A g) .fst ∈ᵗ (seqL A) .fst
    canonical = subst ⟨_⟩♯ (sym (seqL-spec A (envS A g)))
      ( amb-in A (n , g)
      , ∣ nn n , (#∈ω n , ∣ A , (refl , envOver A g) ∣♯) ∣♯ )
```

```agda
seqL-out : (A x : S) → x .fst ∈ᵗ (seqL A) .fst
         → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
seqL-out A x hx = bind♯ (subst ⟨_⟩♯ (seqL-spec A x) hx .snd) step1
  where
  step2 : (d : S) (k : ℕ) → d .fst ≡ # k
        → Σ[ b ∶ S ] ((b .fst ≡ A .fst)
             × ⟨ (b ∷ d ∷ x ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯)
        → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
  step2 d k q (b , eb , hov) =
    ∣ k , subst (λ w → w ∈ᵗ (envSet A k) .fst) (sym R.recovers) (envSet-in A R.g) ∣♯
    where
    module R = Recover A k (b ∷ d ∷ x ∷ []) (suc (suc zero)) (suc zero) zero
                 q eb hov using ( g; recovers )

  step1 : Σ[ d ∶ S ] (d .fst ∈ᵗ ω
            × ∥ Σ[ b ∶ S ] ((b .fst ≡ A .fst)
                 × ⟨ (b ∷ d ∷ x ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯) ∥♯[ ℓ ])
        → ∥ Σ[ n ∶ ℕ ] x .fst ∈ᵗ (envSet A n) .fst ∥♯[ ℓ ]
  step1 (d , d∈ω , h) =
    bind♯ (SQ.FiniteBase.ω-mem→numeral (d .fst) d∈ω) (λ kq → bind♯ h (step2 d (kq .fst) (kq .snd)))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Code (α : S) (oα : IsOrd (α .fst)) (α∉ω : α .fst ∈ᵗ ω → ⊥₀)
            (F : S)
            (sv : ⟨ (F ∷ prodL α ∷ []) ⊨ svAt zero ⟩♯)
            (dm : ⟨ (F ∷ prodL α ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
            (ij : ⟨ (F ∷ prodL α ∷ []) ⊨ injAt zero ⟩♯)
            (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst
                 → y .fst ∈ᵗ α .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  M : Type (ℓ-suc ℓ)
  M = Σ[ v ∶ S ] (v .fst ∈ᵗ α .fst)

  num : ℕ → M
  num k = nn k , ω⊆ (α .fst) oα α∉ω (# k) (#∈ω k)

  up : ⟪ α .fst ⟫ → M
  up m = (⟪ α .fst ⟫↪ m , isL-trans {x = α .fst} {y = ⟪ α .fst ⟫↪ m} (member (α .fst) m) (α .snd))
       , member (α .fst) m

  module E = Extract F (prodL α) sv dm using ( toFun; toFun-graph; toFun-inj )
```

```agda
  opaque
    pairMem : (a u : M) → (prʟ (a .fst) (u .fst)) .fst ∈ᵗ (prodL α) .fst
    pairMem a u = subst (λ w → w ∈ᵗ (prodL α) .fst) (sym (prʟ-fst (a .fst) (u .fst)))
                    (prodL-in α (a .fst) (u .fst) (a .snd) (u .snd))
```

```agda
  opaque
    val : (x : S) → x .fst ∈ᵗ (prodL α) .fst → S
    val x mx = E.toFun (x , mx)

    val-graph : (x : S) (mx : x .fst ∈ᵗ (prodL α) .fst)
              → pr (x .fst) ((val x mx) .fst) ∈ᵗ F .fst
    val-graph x mx = E.toFun-graph (x , mx)

    val-inj : (x : S) (mx : x .fst ∈ᵗ (prodL α) .fst)
              (x' : S) (mx' : x' .fst ∈ᵗ (prodL α) .fst)
            → (val x mx) .fst ≡ (val x' mx') .fst → x .fst ≡ x' .fst
    val-inj x mx x' mx' = E.toFun-inj ij (x , mx) (x' , mx')
```

```agda
  opaque
    app : M → M → M
    app a u = val (prʟ (a .fst) (u .fst)) (pairMem a u)
            , ran (prʟ (a .fst) (u .fst)) (val (prʟ (a .fst) (u .fst)) (pairMem a u))
                (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))

    app-graph : (a u : M)
              → pr (pr ((a .fst) .fst) ((u .fst) .fst)) (((app a u) .fst) .fst) ∈ᵗ F .fst
    app-graph a u = subst (λ w → pr w (((app a u) .fst) .fst) ∈ᵗ F .fst)
                      (prʟ-fst (a .fst) (u .fst))
                      (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))

    app-inj : (a u a' u' : M) → ((app a u) .fst) .fst ≡ ((app a' u') .fst) .fst
            → ((a .fst) .fst ≡ (a' .fst) .fst) × ((u .fst) .fst ≡ (u' .fst) .fst)
    app-inj a u a' u' e = pr-inj
      (sym (prʟ-fst (a .fst) (u .fst))
       ∙ val-inj (prʟ (a .fst) (u .fst)) (pairMem a u) (prʟ (a' .fst) (u' .fst)) (pairMem a' u') e
       ∙ prʟ-fst (a' .fst) (u' .fst))

    app-uniq : (a u : M) (w : S)
             → pr (pr ((a .fst) .fst) ((u .fst) .fst)) (w .fst) ∈ᵗ F .fst
             → w .fst ≡ ((app a u) .fst) .fst
    app-uniq a u w h =
      svAt-out zero (F ∷ prodL α ∷ []) sv (prʟ (a .fst) (u .fst)) w ((app a u) .fst)
        (subst (λ z → pr z (w .fst) ∈ᵗ F .fst) (sym (prʟ-fst (a .fst) (u .fst))) h)
        (val-graph (prʟ (a .fst) (u .fst)) (pairMem a u))
```

```agda
  ext : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → ℕ → M
  ext 0    g k       = num zero
  ext (suc n) g 0    = up (g zero)
  ext (suc n) g (suc k) = ext n (λ i → g (suc i)) k

  ext-at : (n : ℕ) (g : Fin n → ⟪ α .fst ⟫) (i : Fin n) → ext n g (toℕ i) ≡ up (g i)
  ext-at (suc n) g zero    = refl
  ext-at (suc n) g (suc i) = ext-at n (λ j → g (suc j)) i

  chain : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → ℕ → M
  chain n g 0    = num zero
  chain n g (suc k) = app (ext n g k) (chain n g k)

  code : (n : ℕ) → (Fin n → ⟪ α .fst ⟫) → M
  code n g = app (num n) (chain n g n)
```

```agda
  chain-inj : (n : ℕ) (g g' : Fin n → ⟪ α .fst ⟫) (k : ℕ)
            → ((chain n g k) .fst) .fst ≡ ((chain n g' k) .fst) .fst
            → (j : ℕ) → j < k → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst
  chain-inj n g g' 0    e j j<0  = ⊥₀-rec (¬-<-zero j<0)
  chain-inj n g g' (suc k) e j j<sk = go (<-split j<sk)
    where
    q = app-inj (ext n g k) (chain n g k) (ext n g' k) (chain n g' k) e
    go : (j < k) ⊎ (j ≡ k) → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst
    go (inl j<k) = chain-inj n g g' k (q .snd) j j<k
    go (inr j≡k) = subst (λ j → ((ext n g j) .fst) .fst ≡ ((ext n g' j) .fst) .fst) (sym j≡k) (q .fst)
```

```agda
  code-inj : (n : ℕ) (g : Fin n → ⟪ α .fst ⟫) (n' : ℕ) (g' : Fin n' → ⟪ α .fst ⟫)
           → ((code n g) .fst) .fst ≡ ((code n' g') .fst) .fst
           → (envS α g) .fst ≡ (envS α g') .fst
  code-inj n g n' g' e = subst P (#-inj′ (q .fst)) same g' (q .snd)
    where
    q = app-inj (num n) (chain n g n) (num n') (chain n' g' n') e
    P : ℕ → Type (ℓ-suc ℓ)
    P m = (h : Fin m → ⟪ α .fst ⟫)
        → ((chain n g n) .fst) .fst ≡ ((chain m h m) .fst) .fst
        → (envS α g) .fst ≡ (envS α h) .fst
    same : P n
    same h e' = cong (λ (f : Fin n → ⟪ α .fst ⟫) → (envS α f) .fst) (funExt pt)
      where
      pt : (i : Fin n) → g i ≡ h i
      pt i = ↪-inj {v = α .fst}
        ( sym (cong (λ z → (z .fst) .fst) (ext-at n g i))
        ∙ chain-inj n g h n e' (toℕ i) (toℕ<n i)
        ∙ cong (λ z → (z .fst) .fst) (ext-at n h i) )
```

```agda
  StepAt : (s C i : S) → Type (ℓ-suc ℓ)
  StepAt s C i = ∥ Σ[ j ∶ S ] Σ[ a ∶ S ] Σ[ u ∶ S ] Σ[ w ∶ S ]
      ( (j .fst ≡ sucV (i .fst))
      × pr (i .fst) (a .fst) ∈ᵗ s .fst
      × pr (i .fst) (u .fst) ∈ᵗ C .fst
      × pr (j .fst) (w .fst) ∈ᵗ C .fst
      × pr (pr (a .fst) (u .fst)) (w .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]

  DomIs : (s n : S) → Type (ℓ-suc ℓ)
  DomIs s n = (x : S)
    → (x .fst ∈ᵗ n .fst → ∥ Σ[ y ∶ S ] pr (x .fst) (y .fst) ∈ᵗ s .fst ∥♯[ ℓ ])
    × ((y : S) → pr (x .fst) (y .fst) ∈ᵗ s .fst → x .fst ∈ᵗ n .fst)

  EnvC : (m C : S) → Type (ℓ-suc ℓ)
  EnvC m C = ⟨ (α ∷ m ∷ C ∷ []) ⊨ envOverAt (suc (suc zero)) (suc zero) zero ⟩♯

  Wit : (y s : S) → Type (ℓ-suc ℓ)
  Wit y s = ∥ Σ[ n ∶ S ] Σ[ m ∶ S ] Σ[ C ∶ S ]
      ( n .fst ∈ᵗ ω
      × (m .fst ≡ sucV (n .fst))
      × DomIs s n
      × EnvC m C
      × pr (# zero) (# zero) ∈ᵗ C .fst
      × ((i : S) → i .fst ∈ᵗ n .fst → StepAt s C i)
      × ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                     × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ] ) ∥♯[ ℓ ]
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
    i8 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))
    i8 = suc i7
    i12 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc k)))))))))))))
    i12 = suc (suc (suc (suc i8)))
```

```agda
  opaque
    private
      stepFo : Formula S 8
      stepFo = ∃̇ (
            sucAtL i1 i0
         ∧̇ (∃̇ (∃̇ (∃̇ (∃̇ (
              appAt i12 i5 i3
           ∧̇ appAt i8 i5 i2
           ∧̇ appAt i8 i4 i1
           ∧̇ prAtL i0 i3 i2
           ∧̇ appC F i0 i1 ))))))

      finFo : Formula S 7
      finFo = ∃̇ (∃̇ (
            appAt i4 i6 i1
         ∧̇ prAtL i0 i6 i1
         ∧̇ appC F i0 i7 ))

      body : Formula S 7
      body =
          (var i1 ≐ con α)
       ∧̇ (var i0 ≐ con (nn zero))
       ∧̇ sucAtL i4 i3
       ∧̇ domAt i6 i4
       ∧̇ envOverAt i2 i3 i1
       ∧̇ appAt i2 i0 i0
       ∧̇ ∀̇∈ (var i4) stepFo
       ∧̇ finFo

    fo : Formula S 2
    fo = ∃̇∈ (con ωʟ) (∃̇ (∃̇ (∃̇ (∃̇ body))))
```

```agda
    private
      e7 : S → S → S → S → S → S → S → Vec S 7
      e7 y s n m C b z = z ∷ b ∷ C ∷ m ∷ n ∷ y ∷ s ∷ []

      stepOut : (y s n m C b z i : S)
              → ⟨ (i ∷ e7 y s n m C b z) ⊨ stepFo ⟩♯ → StepAt s C i
      stepOut y s n m C b z i h = bind♯ h (λ { (j , (ej , ha)) →
        bind♯ ha (λ { (a , hu) → bind♯ hu (λ { (u , hw) →
        bind♯ hw (λ { (w , hp) → bind♯ hp (λ { (p , (h1 , (h2 , (h3 , (h4 , h5))))) →
          let γ = p ∷ w ∷ u ∷ a ∷ j ∷ i ∷ e7 y s n m C b z in
          ∣ j , a , u , w
          , ( subst ⟨_⟩♯ (sucAtL-adequate i1 i0 (j ∷ i ∷ e7 y s n m C b z)) ej
            , subst ⟨_⟩♯ (appAt-adequate i12 i5 i3 γ) h1
            , subst ⟨_⟩♯ (appAt-adequate i8 i5 i2 γ) h2
            , subst ⟨_⟩♯ (appAt-adequate i8 i4 i1 γ) h3
            , subst (λ q → pr q (w .fst) ∈ᵗ F .fst)
                (subst ⟨_⟩♯ (prAtL-adequate i0 i3 i2 γ) h4)
                (subst ⟨_⟩♯ (appC-adequate F i0 i1 γ) h5) ) ∣♯ }) }) }) }) })

      finOut : (y s n m C b z : S) → ⟨ e7 y s n m C b z ⊨ finFo ⟩♯
             → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                            × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
      finOut y s n m C b z h = bind♯ h (λ { (v , hq) →
        bind♯ hq (λ { (q , (h1 , (h2 , h3))) →
          let γ = q ∷ v ∷ e7 y s n m C b z in
          ∣ v , ( subst ⟨_⟩♯ (appAt-adequate i4 i6 i1 γ) h1
                , subst (λ r → pr r (y .fst) ∈ᵗ F .fst)
                    (subst ⟨_⟩♯ (prAtL-adequate i0 i6 i1 γ) h2)
                    (subst ⟨_⟩♯ (appC-adequate F i0 i7 γ) h3) ) ∣♯ }) })
```

```agda
      bodyOut : (y s n m C b z : S) → n .fst ∈ᵗ ω
              → ⟨ e7 y s n m C b z ⊨ body ⟩♯ → Wit y s
      bodyOut y s n m C b z n∈ω (eb , (ez , (em , (hd , (hE , (h0 , (hS , hF))))))) =
        ∣ n , m , C
        , ( n∈ω
          , subst ⟨_⟩♯ (sucAtL-adequate i4 i3 (e7 y s n m C b z)) em
          , (λ x → domAt-in i6 i4 (e7 y s n m C b z) hd x
                 , domAt-out i6 i4 (e7 y s n m C b z) hd x)
          , envOverAt-transport (e7 y s n m C b z) (α ∷ m ∷ C ∷ [])
              i2 i3 i1 (suc (suc zero)) (suc zero) zero refl refl eb hE
          , subst (λ w → pr w w ∈ᵗ C .fst) ez
              (subst ⟨_⟩♯ (appAt-adequate i2 i0 i0 (e7 y s n m C b z)) h0)
          , (λ i i∈n → stepOut y s n m C b z i (hS i i∈n))
          , finOut y s n m C b z hF ) ∣♯
```

```agda
    fo-out : (y s : S) → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯ → Wit y s
    fo-out y s h = bind♯ h (λ { (n , (n∈ω , hm)) →
      bind♯ hm (λ { (m , hC) → bind♯ hC (λ { (C , hb) →
      bind♯ hb (λ { (b , hz) → bind♯ hz (λ { (z , hbody) →
        bodyOut y s n m C b z n∈ω hbody }) }) }) }) })
```

```agda
    private
      stepIn : (y s n m C i : S) → StepAt s C i
             → ⟨ (i ∷ e7 y s n m C α (nn zero)) ⊨ stepFo ⟩♯
      stepIn y s n m C i = map♯ (λ { (j , a , u , w , (ej , ha , hu , hw , hF)) →
        let γ = prʟ a u ∷ w ∷ u ∷ a ∷ j ∷ i ∷ e7 y s n m C α (nn zero) in
        j , ( subst ⟨_⟩♯ (sym (sucAtL-adequate i1 i0 (j ∷ i ∷ e7 y s n m C α (nn zero)))) ej
            , ∣ a , ∣ u , ∣ w , ∣ prʟ a u
            , ( subst ⟨_⟩♯ (sym (appAt-adequate i12 i5 i3 γ)) ha
              , ( subst ⟨_⟩♯ (sym (appAt-adequate i8 i5 i2 γ)) hu
              , ( subst ⟨_⟩♯ (sym (appAt-adequate i8 i4 i1 γ)) hw
              , ( subst ⟨_⟩♯ (sym (prAtL-adequate i0 i3 i2 γ)) (prʟ-fst a u)
                , subst ⟨_⟩♯ (sym (appC-adequate F i0 i1 γ))
                    (subst (λ q → pr q (w .fst) ∈ᵗ F .fst) (sym (prʟ-fst a u)) hF) )))) ∣♯ ∣♯ ∣♯ ∣♯ ) })

      finIn : (y s n m C : S)
            → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                           × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
            → ⟨ e7 y s n m C α (nn zero) ⊨ finFo ⟩♯
      finIn y s n m C = map♯ (λ { (v , (hv , hy)) →
        let γ = prʟ n v ∷ v ∷ e7 y s n m C α (nn zero) in
        v , ∣ prʟ n v
            , ( subst ⟨_⟩♯ (sym (appAt-adequate i4 i6 i1 γ)) hv
              , ( subst ⟨_⟩♯ (sym (prAtL-adequate i0 i6 i1 γ)) (prʟ-fst n v)
                , subst ⟨_⟩♯ (sym (appC-adequate F i0 i7 γ))
                    (subst (λ q → pr q (y .fst) ∈ᵗ F .fst) (sym (prʟ-fst n v)) hy) )) ∣♯ })
```

```agda
      bodyIn : (y s n m C : S) → m .fst ≡ sucV (n .fst) → DomIs s n → EnvC m C
             → pr (# zero) (# zero) ∈ᵗ C .fst
             → ((i : S) → i .fst ∈ᵗ n .fst → StepAt s C i)
             → ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C .fst
                            × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ]
             → ⟨ e7 y s n m C α (nn zero) ⊨ body ⟩♯
      bodyIn y s n m C em hd hE h0 hS hF =
        let γ = e7 y s n m C α (nn zero) in
          refl
        , ( refl
        , ( subst ⟨_⟩♯ (sym (sucAtL-adequate i4 i3 γ)) em
        , ( domAt-intro i6 i4 γ (λ x →
              recΩ (x .fst ∈ n .fst) (λ { (yy , p) → hd x .snd yy p })
            , hd x .fst)
        , ( envOverAt-transport (α ∷ m ∷ C ∷ []) γ
              (suc (suc zero)) (suc zero) zero i2 i3 i1 refl refl refl hE
        , ( subst ⟨_⟩♯ (sym (appAt-adequate i2 i0 i0 γ)) h0
        , ( (λ i i∈n → stepIn y s n m C i (hS i i∈n))
        , finIn y s n m C hF ))))))
```

```agda
    fo-in : (y s : S) → Wit y s → ⟨ (y ∷ s ∷ []) ⊨ fo ⟩♯
    fo-in y s = recΩ ((y ∷ s ∷ []) ⊨ fo)
      (λ { (n , m , C , (n∈ω , em , hd , hE , h0 , hS , hF)) →
        ∣ n , ( n∈ω
              , ∣ m , ∣ C , ∣ α , ∣ nn zero
              , bodyIn y s n m C em hd hE h0 hS hF ∣♯ ∣♯ ∣♯ ∣♯ ) ∣♯ })
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module AtSeq (N : ℕ) (g : Fin N → ⟪ α .fst ⟫) (s : S) (e : s .fst ≡ (envS α g) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      δ : Vec S 3
      δ = α ∷ nn N ∷ envS α g ∷ []

      dom0 : ⟨ δ ⊨ domAt (suc (suc zero)) (suc zero) ⟩♯
      dom0 = envOver-dom (suc (suc zero)) (suc zero) zero δ (envOver α g)

      gV : Fin N → V♯
      gV i = ⟪ α .fst ⟫↪ (g i)

      extMem : (k : ℕ) (p : k < N)
             → pr (# k) (((ext N g k) .fst) .fst) ∈ᵗ (envS α g) .fst
      extMem k p = subst (λ k → pr (# k) (((ext N g k) .fst) .fst) ∈ᵗ (envS α g) .fst)
        (toFromId' N k p)
        (subst ⟨_⟩♯ (sym (lookup-spec gV i (((ext N g (toℕ i)) .fst) .fst)))
          (cong (λ z → (z .fst) .fst) (ext-at N g i)))
        where
        i : Fin N
        i = fromℕ' N k p

      s-uniq : (k : ℕ) (p : k < N) (a : S)
             → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst
             → a .fst ≡ ((ext N g k) .fst) .fst
      s-uniq k p a ha =
          subst ⟨_⟩♯ (lookup-spec gV i (a .fst))
            (subst (λ k → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst) (sym (toFromId' N k p)) ha)
        ∙ sym (cong (λ z → (z .fst) .fst) (ext-at N g i))
        ∙ cong (λ k → ((ext N g k) .fst) .fst) (toFromId' N k p)
        where
        i : Fin N
        i = fromℕ' N k p

      h : Fin (suc N) → ⟪ α .fst ⟫
      h i = ∈-asFiber {v = α .fst} ((chain N g (toℕ i)) .snd) .fst

      hV : Fin (suc N) → V♯
      hV i = ⟪ α .fst ⟫↪ (h i)

      C : S
      C = envS α h

      chainMem : (k : ℕ) (p : k < suc N)
               → pr (# k) (((chain N g k) .fst) .fst) ∈ᵗ C .fst
      chainMem k p = subst (λ k → pr (# k) (((chain N g k) .fst) .fst) ∈ᵗ C .fst)
        (toFromId' (suc N) k p)
        (subst ⟨_⟩♯ (sym (lookup-spec hV i (((chain N g (toℕ i)) .fst) .fst)))
          (sym (∈-asFiber {v = α .fst} ((chain N g (toℕ i)) .snd) .snd)))
        where
        i : Fin (suc N)
        i = fromℕ' (suc N) k p

      inS : (k : ℕ) (a : S) → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst → pr (# k) (a .fst) ∈ᵗ s .fst
      inS k a = subst (λ w → pr (# k) (a .fst) ∈ᵗ w) (sym e)

      outS : (k : ℕ) (a : S) → pr (# k) (a .fst) ∈ᵗ s .fst → pr (# k) (a .fst) ∈ᵗ (envS α g) .fst
      outS k a = subst (λ w → pr (# k) (a .fst) ∈ᵗ w) e
```

```agda
    wit : Wit ((code N g) .fst) s
    wit = ∣ nn N , nn (suc N) , C
          , ( #∈ω N
            , refl
            , domIs
            , envOver α h
            , chainMem zero (suc-≤-suc zero-≤)
            , step
            , ∣ (chain N g N) .fst
              , ( chainMem N ≤-refl , app-graph (num N) (chain N g N) ) ∣♯ ) ∣♯
      where
      domIs : DomIs s (nn N)
      domIs x =
          (λ m → map♯ (λ { (yy , p) → yy , subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) (sym e) p })
                   (domAt-in (suc (suc zero)) (suc zero) δ dom0 x m))
        , (λ yy p → domAt-out (suc (suc zero)) (suc zero) δ dom0 x yy
                      (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) e p))

      step : (i : S) → i .fst ∈ᵗ # N → StepAt s C i
      step i i∈N = map♯ (λ { (k , p , ei) →
        nn (suc k) , (ext N g k) .fst , (chain N g k) .fst , (chain N g (suc k)) .fst
        , ( cong sucV (sym ei)
          , subst (λ w → pr w (((ext N g k) .fst) .fst) ∈ᵗ s .fst) (sym ei)
              (inS k ((ext N g k) .fst) (extMem k p))
          , subst (λ w → pr w (((chain N g k) .fst) .fst) ∈ᵗ C .fst) (sym ei)
              (chainMem k (≤-suc p))
          , chainMem (suc k) (suc-≤-suc p)
          , app-graph (ext N g k) (chain N g k) ) }) (∈#-elim N (i .fst) i∈N)
```

```agda
    only : (y : S) → Wit y s → y .fst ≡ ((code N g) .fst) .fst
    only y = recPath (λ { (n , m , C' , (n∈ω , em , hd , hE , h0 , hS , hF)) →
        Only.final n m C' n∈ω em hd hE h0 hS hF })
      where
      module Only (n m C' : S) (n∈ω : n .fst ∈ᵗ ω) (em : m .fst ≡ sucV (n .fst))
                  (hd : DomIs s n) (hE : EnvC m C')
                  (h0 : pr (# zero) (# zero) ∈ᵗ C' .fst)
                  (hS : (i : S) → i .fst ∈ᵗ n .fst → StepAt s C' i)
                  (hF : ∥ Σ[ v ∶ S ] ( pr (n .fst) (v .fst) ∈ᵗ C' .fst
                                     × pr (pr (n .fst) (v .fst)) (y .fst) ∈ᵗ F .fst ) ∥♯[ ℓ ])
                  where
        n≡ : n .fst ≡ # N
        n≡ = cong (λ p → p .fst) (extensionalL {a = n} {b = nn N} (λ x → hProp♯≡ (fwd x) (bwd x)))
          where
          fwd : (x : S) → x .fst ∈ᵗ n .fst → x .fst ∈ᵗ # N
          fwd x x∈n = recΩ (x .fst ∈ # N)
            (λ { (yy , p) → domAt-out (suc (suc zero)) (suc zero) δ dom0 x yy
                              (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) e p) })
            (hd x .fst x∈n)
          bwd : (x : S) → x .fst ∈ᵗ # N → x .fst ∈ᵗ n .fst
          bwd x x∈N = recΩ (x .fst ∈ n .fst)
            (λ { (yy , p) → hd x .snd yy (subst (λ w → pr (x .fst) (yy .fst) ∈ᵗ w) (sym e) p) })
            (domAt-in (suc (suc zero)) (suc zero) δ dom0 x x∈N)

        svC : (x v v' : S) → pr (x .fst) (v .fst) ∈ᵗ C' .fst → pr (x .fst) (v' .fst) ∈ᵗ C' .fst
            → v .fst ≡ v' .fst
        svC = svAt-out (suc (suc zero)) (α ∷ m ∷ C' ∷ [])
                (envOver-sv (suc (suc zero)) (suc zero) zero (α ∷ m ∷ C' ∷ []) hE)
```

```agda
        entry : (k : ℕ) → k < suc N → (v : S)
              → pr (# k) (v .fst) ∈ᵗ C' .fst → v .fst ≡ ((chain N g k) .fst) .fst
        entry 0    p v hv = svC (nn zero) v (nn zero) hv h0
        entry (suc k) p v hv = recPath
          (λ { (j , a , u , w , (ej , ha , hu , hw , hFw)) →
            let ea : a .fst ≡ ((ext N g k) .fst) .fst
                ea = s-uniq k p' a (outS k a ha)
                eu : u .fst ≡ ((chain N g k) .fst) .fst
                eu = entry k (≤-suc p') u hu
                ew : w .fst ≡ ((chain N g (suc k)) .fst) .fst
                ew = app-uniq (ext N g k) (chain N g k) w
                       (subst (λ q → pr q (w .fst) ∈ᵗ F .fst) (cong₂ pr ea eu) hFw)
            in svC (nn (suc k)) v w hv
                 (subst (λ z → pr z (w .fst) ∈ᵗ C' .fst) ej hw) ∙ ew })
          (hS (nn k) (subst (λ z → # k ∈ᵗ z) (sym n≡) (#mono k N p')))
          where
          p' : k < N
          p' = pred-≤-pred p

        final : y .fst ≡ ((code N g) .fst) .fst
        final = recPath
          (λ { (v , (hv , hy)) →
            let hv' : pr (# N) (v .fst) ∈ᵗ C' .fst
                hv' = subst (λ z → pr z (v .fst) ∈ᵗ C' .fst) n≡ hv
                ev : v .fst ≡ ((chain N g N) .fst) .fst
                ev = entry N ≤-refl v hv'
            in app-uniq (num N) (chain N g N) y
                 (subst (λ q → pr q (y .fst) ∈ᵗ F .fst) (cong₂ pr n≡ ev) hy) })
          hF
```

</div>
</details>

```agda
  Mem : S → Type (ℓ-suc ℓ)
  Mem s = s .fst ∈ᵗ (seqL α) .fst

  Rep : S → Type (ℓ-suc ℓ)
  Rep s = ∥ Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s .fst ≡ (envS α g) .fst) ∥♯[ ℓ ]

  rep : (s : S) → Mem s → Rep s
  rep s m = bind♯ (seqL-out α s m) (λ t →
    map♯ (λ { (g , e) → t .fst , g , e }) (envSet-out α (t .fst) s (t .snd)))
```

```agda
  R : Recursion
  R = record
    { dom   = seqL α
    ; graph = fo
    ; funct = λ s m → mereFunct fo s (map♯ (λ { (n , g , e) →
        (code n g) .fst
        , ( fo-in ((code n g) .fst) s (AtSeq.wit n g s e)
          , λ y' h → Σ≡Prop (λ v → (isL v) .snd) (AtSeq.only n g s e y' (fo-out y' s h)) ) })
        (rep s m)) }

  module T = Of R using ( funct; val; val-uniq )

  fn : (s : S) → Mem s → S
  fn = T.val

  fn-code : (s : S) (m : Mem s) (n : ℕ) (g : Ix α n) → s .fst ≡ (envS α g) .fst
          → fn s m ≡ (code n g) .fst
  fn-code s m n g e = T.val-uniq s m ((code n g) .fst) (fo-in ((code n g) .fst) s (AtSeq.wit n g s e))

  into : (s : S) (m : Mem s) → (fn s m) .fst ∈ᵗ α .fst
  into s m = recΩ ((fn s m) .fst ∈ α .fst)
    (λ { (n , g , e) → subst (λ w → w .fst ∈ᵗ α .fst) (sym (fn-code s m n g e)) ((code n g) .snd) })
    (rep s m)
```

```agda
  D : DefinableMap
  D = record
    { dom = seqL α ; cod = α ; fn = fn ; into = into ; graph = fo
    ; defines = λ s m → T.funct s m .fst .snd
    ; only    = λ s m y h → sym (T.val-uniq s m y h) }

  inj : (s : S) (m : Mem s) (s' : S) (m' : Mem s')
      → (fn s m) .fst ≡ (fn s' m') .fst → s .fst ≡ s' .fst
  inj s m s' m' e = recPath (λ t → recPath (λ t' → go t t') (rep s' m')) (rep s m)
    where
    go : (t : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s .fst ≡ (envS α g) .fst))
         (t' : Σ[ n ∶ ℕ ] Σ[ g ∶ Ix α n ] (s' .fst ≡ (envS α g) .fst))
       → s .fst ≡ s' .fst
    go (n , g , es) (n' , g' , es') =
        es
      ∙ code-inj n g n' g'
          (sym (cong (λ p → p .fst) (fn-code s m n g es)) ∙ e ∙ cong (λ p → p .fst) (fn-code s' m' n' g' es'))
      ∙ sym es'

  injL : InjL (seqL α) α
  injL = Inj.injL D inj
```

</div>
</details>

```agda
seq-count :
    (α : S) → IsOrd (α .fst) → (α .fst ∈ᵗ ω → ⊥₀)
  → InjL (seqL α) α
seq-count α oα α∉ω = bind♯ pairing
  (λ t → Code.injL α oα α∉ω (t .fst) (t .snd .fst) (t .snd .snd .fst)
           (t .snd .snd .snd .fst) (t .snd .snd .snd .snd))
  where
  pairing : InjL (prodL α) α
  pairing = bind♯ (cardOf α oα) build
    where
    build : Σ[ μ ∶ S ]
              ( IsOrd (μ .fst) × IsCardinalL μ
              × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ α .fst)
              × InjL α μ × InjL μ α )
          → InjL (prodL α) α
    build (μ , oμ , cardμ , _ , α↪μ , μ↪α) =
      injl-trans (prodL α) (prodL μ) α (prod-inj α μ α↪μ)
        (injl-trans (prodL μ) μ α
          (pair-law μ oμ cardμ μ∉ω)
          μ↪α)
      where
      μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
      μ∉ω h = no-fin α μ oα α∉ω oμ h α↪μ
```
