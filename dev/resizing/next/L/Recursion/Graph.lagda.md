```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Graphs of recursive definitions
<!--zh-->
# 递归定义的图
<!--ja-->
# 再帰的定義のグラフ
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Recursion.Graph {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯; sepSheaf )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; sep; trunc; 𝒮ᵥ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; isSheafL )
open import L.Recursion {ℓ} Ωr using ( Recursion; module Of )
open import L.Coding.Model {ℓ} Ωr
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-in; domAt; domAt-intro )
open ZFStructure 𝒮ʟ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

## A formula for ordered pairs

```agda
module PairFo (φ : Formula S 2) where
  ρ : Fin 2 → Fin 3
  ρ zero       = zero
  ρ (suc zero) = suc (suc zero)

  opaque
    pairFo : Formula S 2
    pairFo = ∃̇ (prAtL (suc zero) (suc (suc zero)) zero ∧̇ renameFo ρ φ)

    private
      ag : (z e p : S) → Ren.Agrees ρ (z ∷ e ∷ p ∷ []) (z ∷ p ∷ [])
      ag z e p zero       = refl
      ag z e p (suc zero) = refl

      at : (z e p : S)
         → ⟨ (z ∷ e ∷ p ∷ []) ⊨ prAtL (suc zero) (suc (suc zero)) zero ⟩♯
         ≡ (e .fst ≡ pr (p .fst) (z .fst))
      at z e p = cong ⟨_⟩♯ (prAtL-adequate (suc zero) (suc (suc zero)) zero (z ∷ e ∷ p ∷ []))

      gr : (z e p : S)
         → ⟨ (z ∷ e ∷ p ∷ []) ⊨ renameFo ρ φ ⟩♯ ≡ ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯
      gr z e p = cong ⟨_⟩♯ (Ren.⊨-rename ρ φ (z ∷ e ∷ p ∷ []) (z ∷ p ∷ []) (ag z e p))

    pair-out : (e p : S) → ⟨ (e ∷ p ∷ []) ⊨ pairFo ⟩♯
             → ∥ Σ[ z ∶ S ] ((e .fst ≡ pr (p .fst) (z .fst)) × ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯) ∥♯[ ℓ ]
    pair-out e p = map♯ (λ t →
      t .fst , (transport (at (t .fst) e p) (t .snd .fst) , transport (gr (t .fst) e p) (t .snd .snd)))

    pair-in : (e p z : S) → e .fst ≡ pr (p .fst) (z .fst) → ⟨ (z ∷ p ∷ []) ⊨ φ ⟩♯
            → ⟨ (e ∷ p ∷ []) ⊨ pairFo ⟩♯
    pair-in e p z q h = ∣ z , (transport (sym (at z e p)) q , transport (sym (gr z e p)) h) ∣♯
```

## Domain and values

```agda
module Graph (R₀ : Recursion) where
  open Of R₀ public using ( dom; graph; funct ) renaming ( val to fn )

  Mem : S → Type (ℓ-suc ℓ)
  Mem x = x .fst ∈ᵗ dom .fst

  isPropMem : (x : S) → isProp (Mem x)
  isPropMem x = (x .fst ∈ dom .fst) .fst .snd

  private
    defines : (x : S) (m : Mem x) → ⟨ (fn x m ∷ x ∷ []) ⊨ graph ⟩♯
    defines x m = funct x m .fst .snd

    only : (x : S) (m : Mem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x m
    only x m y h = sym (cong (λ p → p .fst) (funct x m .snd (y , h)))

    module Fo = PairFo graph renaming ( pairFo to fo; pair-out to out; pair-in to into )

    fn-irr : (x : S) (m m' : Mem x) → fn x m ≡ fn x m'
    fn-irr x m m' = cong (fn x) (isPropMem x m m')

    pairOf : (x : S) → Mem x → S
    pairOf x m = prʟ x (fn x m)

    uniq : (x : S) (m : Mem x) (p : S) → ⟨ (p ∷ x ∷ []) ⊨ Fo.fo ⟩♯ → p ≡ pairOf x m
    uniq x m p h = rec♯ ((p ≡ pairOf x m) , isSetS p (pairOf x m))
      (λ P d f → sepSheaf isSheafL P d p (pairOf x m) f)
      (λ t → Σ≡Prop (λ v → (isL v) .snd)
        (t .snd .fst ∙ cong (λ w → pr (x .fst) (w .fst)) (only x m (t .fst) (t .snd .snd))
                     ∙ sym (prʟ-fst x (fn x m))))
      (Fo.out p x h)
```

## Collecting the graph

```agda
    R : Recursion
    R = record
      { dom   = dom
      ; graph = Fo.fo
      ; funct = λ x m →
          ( pairOf x m
          , Fo.into (pairOf x m) x (fn x m) (prʟ-fst x (fn x m)) (defines x m) )
        , λ v → Σ≡Prop (λ w → ((w ∷ x ∷ []) ⊨ Fo.fo) .fst .snd) (sym (uniq x m (v .fst) (v .snd))) }

    module T = Of R using ( table; table-in; table-out )

  F : S
  F = T.table

  F-in : (x : S) (m : Mem x) → pr (x .fst) ((fn x m) .fst) ∈ᵗ F .fst
  F-in x m = subst (_∈ᵗ F .fst) (prʟ-fst x (fn x m))
    (T.table-in x (pairOf x m) m
      (Fo.into (pairOf x m) x (fn x m) (prʟ-fst x (fn x m)) (defines x m)))

  F-out : (p : V♯) → p ∈ᵗ F .fst
        → ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯[ ℓ ]
  F-out p h = rec♯ ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯ₚ[ ℓ ]
    (isNull∥∥♯ _) step (T.table-out pS h)
    where
    pS : S
    pS = p , isL-trans {x = F .fst} {y = p} h (F .snd)

    step : Σ[ x ∶ S ] (Mem x × ⟨ (pS ∷ x ∷ []) ⊨ Fo.fo ⟩♯)
         → ∥ Σ[ x ∶ S ] Σ[ m ∶ Mem x ] (p ≡ pr (x .fst) ((fn x m) .fst)) ∥♯[ ℓ ]
    step (x , (m , g)) = map♯
      (λ t → x , m , (t .snd .fst ∙ cong (λ w → pr (x .fst) (w .fst)) (only x m (t .fst) (t .snd .snd))))
      (Fo.out pS x g)
```

## Recovering the coordinates

```agda
  Fib : S → S → Type (ℓ-suc ℓ)
  Fib x y = Σ[ m ∶ Mem x ] (y .fst ≡ (fn x m) .fst)

  isPropFib : (x y : S) → isProp (Fib x y)
  isPropFib x y = isPropΣ (isPropMem x) (λ m → trunc (y .fst) ((fn x m) .fst))

  private
    nullFib : (x y : S) → isNull ℓ (Fib x y , isPropFib x y)
    nullFib x y P d f = m , sep P d (y .fst) ((fn x m) .fst)
        (λ p → f p .snd ∙ cong (λ m' → (fn x m') .fst) (isPropMem x (f p .fst) m))
      where
      m : Mem x
      m = (x .fst ∈ dom .fst) .snd P d (λ p → f p .fst)

  pair-out : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst → Fib x y
  pair-out x y h = rec♯ (Fib x y , isPropFib x y) (nullFib x y) step (F-out (pr (x .fst) (y .fst)) h)
    where
    step : Σ[ x' ∶ S ] Σ[ m' ∶ Mem x' ] (pr (x .fst) (y .fst) ≡ pr (x' .fst) ((fn x' m') .fst))
         → Fib x y
    step (x' , m' , e) = subst (λ z → Fib z y)
      (Σ≡Prop (λ v → (isL v) .snd) (sym (pr-inj e .fst))) (m' , pr-inj e .snd)

  γ : Vec S 2
  γ = F ∷ dom ∷ []

  sv : ⟨ γ ⊨ svAt zero ⟩♯
  sv = svAt-in zero γ (λ x y y' p q →
    (pair-out x y p) .snd ∙ cong (λ p → p .fst) (fn-irr x ((pair-out x y p) .fst) ((pair-out x y' q) .fst))
    ∙ sym ((pair-out x y' q) .snd))

  dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩♯
  dm = domAt-intro zero (suc zero) γ (λ x → fwd x , bwd x)
    where
    fwd : (x : S) → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ F .fst) ∥♯[ ℓ ] → Mem x
    fwd x = rec♯ ((x .fst ∈ dom .fst) .fst) ((x .fst ∈ dom .fst) .snd)
      (λ t → (pair-out x (t .fst) (t .snd)) .fst)
    bwd : (x : S) → Mem x → ∥ Σ[ y ∶ S ] (pr (x .fst) (y .fst) ∈ᵗ F .fst) ∥♯[ ℓ ]
    bwd x m = ∣ fn x m , F-in x m ∣♯
```
