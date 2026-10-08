```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Recursion along the finite ordinals
<!--zh-->
# 沿有限序数的递归
<!--ja-->
# 有限順序数に沿った再帰
<!--/-->

```agda
open import Base.Prelude
open import Base.InternalClassical using ( Ω♯⁺Resizing )
```

<!--en-->
This chapter represents inside the constructible universe the finite iterates of a definable step from a starting set. Finite correct tables give each iterate and prove it unique, replacement gathers the iterates and their indexed graph (`iter`{.Agda}), and union collects every member reached after finitely many steps (`iterUnion`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ω♯⁺r`{.Agda}, an instance of Ω♯⁺-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章在可构造宇宙内部表示可定义步骤从一个起始集合出发的各次有限迭代。有限的正确表给出每次迭代并证明其唯一，替换收集这些迭代及其带索引的图 (`iter`{.Agda})，并集则收集经有限步到达的全部元素 (`iterUnion`{.Agda})。本章以宇宙等级 `ℓ`{.Agda} 和 Ω♯⁺ 降级 `Ω♯⁺r`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、定義可能な操作を始集合から有限回反復した結果を、構成可能宇宙の内部で表す。有限な正しい表が各反復を与えてその一意性を示し、置換が反復と添字つきグラフを集め (`iter`{.Agda})、和集合が有限回の後に到達するすべての要素を集める (`iterUnion`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と Ω♯⁺ リサイズ `Ω♯⁺r`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.OmegaRecursion {ℓ : Level} (Ω♯⁺r : Ω♯⁺Resizing ℓ) where
```

```agda
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ )
open import Base.InternalClassical using ( Ω♯⁺Resizing→Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Manipulation.Renaming using ( renameFo; module Sat )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ; recPath )
open import V.Coding {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( pr; pr-inj; #-inj )
open import V.Constructions {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( sucV; #_; self∈sucV; pair←; ⋃←; ⋃→ )
open import L.Constructible {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; L≡ )
open import L.Ordinal {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( #∈ω; ∈#-elim; boundingOrd )
open import L.Stage {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( stage; stage-ord; stage-mem )
open import L.Axioms.Basic {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( finSet; finSet-in; finSet-out; module FinOf )
open import L.Axioms.Numerals {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r)
  using ( pairʟ; pairʟ-fst; unionʟ; unionʟ-fst )
open import L.Axioms.Infinity {ℓ} (Ω♯⁺Resizing→Ω♯Resizing Ω♯⁺r) using ( ωʟ )
open import L.Recursion {ℓ} Ω♯⁺r using ( Recursion; module Of; mereFunct )
open import L.Recursion.Graph {ℓ} Ω♯⁺r using () renaming ( module Graph to RecursionGraph )
open import L.Coding.Model {ℓ} Ω♯⁺r using ( appAt; appAt-adequate; prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ω♯⁺r using ( sucAtL; sucAtL-adequate; numL )
```

```agda
open import Cubical.Data.Nat.Order
  using ( _≤_; ≤-refl; ≤-trans; <-weaken; pred-≤-pred; suc-≤-suc )
open import Cubical.Data.FinData.Properties using ( toℕ<n; fromℕ'; toFromId' )

open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )

module Ren = Sat 𝒮ʟ id using ( Agrees; ⊨-rename )
```

```agda
Holds : S → S → S → Type (ℓ-suc ℓ)
Holds F x y = pr (x .fst) (y .fst) ∈ᵗ F .fst

nn : ℕ → S
nn k = # k , numL k

pairʟ-in : (a b y : S) → (y .fst ≡ a .fst) ⊎ (y .fst ≡ b .fst) → y .fst ∈ᵗ (pairʟ a b) .fst
pairʟ-in a b y k = subst (λ w → y .fst ∈ᵗ w) (sym (pairʟ-fst a b)) (pair← ∣ k ∣♯)

unionʟ-in : (A y B : S) → B .fst ∈ᵗ A .fst → y .fst ∈ᵗ B .fst → y .fst ∈ᵗ (unionʟ A) .fst
unionʟ-in A y B hB hy = subst (λ w → y .fst ∈ᵗ w) (sym (unionʟ-fst A)) (⋃← ∣ B .fst , (hB , hy) ∣♯)

unionʟ-out : (A y : S) → y .fst ∈ᵗ (unionʟ A) .fst
           → ∥ Σ[ B ∶ V♯ ] ((B ∈ᵗ A .fst) × (y .fst ∈ᵗ B)) ∥♯[ ℓ ]
unionʟ-out A y h = ⋃→ (subst (λ w → y .fst ∈ᵗ w) (unionʟ-fst A) h)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Iterate (a : S) (stepFo : Formula S 2) (step : S → S)
               (defines : (x : S) → ⟨ (step x ∷ x ∷ []) ⊨ stepFo ⟩♯)
               (only : (x y : S) → ⟨ (y ∷ x ∷ []) ⊨ stepFo ⟩♯ → y ≡ step x) where
```
</summary>
<div class="submodule-fold-content">

```agda
  it : ℕ → S
  it 0    = a
  it (suc n) = step (it n)

  Zero : S → Type (ℓ-suc ℓ)
  Zero F = (v : S) → Holds F (nn 0) v → v .fst ≡ a .fst

  Step : S → Type (ℓ-suc ℓ)
  Step F = (x v x' v' : S) → Holds F x v → Holds F x' v'
         → x' .fst ≡ sucV (x .fst) → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯

  Down : S → Type (ℓ-suc ℓ)
  Down F = (x' v' x : S) → Holds F x' v' → x .fst ∈ᵗ x' .fst
         → ∥ Σ[ v ∶ S ] Holds F x v ∥♯[ ℓ ]

  Correct : S → Type (ℓ-suc ℓ)
  Correct F = Zero F × (Step F × Down F)

  opaque
    zeroAt : ∀ {n} → Fin n → Formula S n
    zeroAt f = ∀̇ ( (var zero ≐ con (nn 0))
                 ⇒̇ ∀̇ ( appAt (suc (suc f)) (suc zero) zero ⇒̇ (var zero ≐ con a) ) )

    zero-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ zeroAt f ⟩♯ → Zero (lookup f γ)
    zero-out f γ h v hv = h (nn 0) refl v
      (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ nn 0 ∷ γ))) hv)

    zero-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Zero (lookup f γ) → ⟨ γ ⊨ zeroAt f ⟩♯
    zero-in f γ h z ez v hv = h v
      (subst (λ t → pr t (v .fst) ∈ᵗ (lookup f γ) .fst) ez
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc f)) (suc zero) zero (v ∷ z ∷ γ)) hv))
```

```agda
  private
    ρ : ∀ {n} → Fin 2 → Fin (suc (suc (suc (suc n))))
    ρ zero       = zero
    ρ (suc zero) = suc (suc zero)

    ag : ∀ {n} (γ : Vec S n) (x v x' v' : S)
       → Ren.Agrees ρ (v' ∷ x' ∷ v ∷ x ∷ γ) (v' ∷ v ∷ [])
    ag γ x v x' v' zero       = refl
    ag γ x v x' v' (suc zero) = refl

  opaque
    stepAt : ∀ {n} → Fin n → Formula S n
    stepAt f = ∀̇ (∀̇ (∀̇ (∀̇ (
        appAt (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero))
      ⇒̇ ( appAt (suc (suc (suc (suc f)))) (suc zero) zero

      ⇒̇ ( sucAtL (suc (suc (suc zero))) (suc zero)
      ⇒̇ renameFo ρ stepFo ) ) ))))

    private
      gr : ∀ {n} (γ : Vec S n) (x v x' v' : S)
         → ⟨ (v' ∷ x' ∷ v ∷ x ∷ γ) ⊨ renameFo ρ stepFo ⟩♯ ≡ ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
      gr γ x v x' v' = cong ⟨_⟩♯
        (Ren.⊨-rename ρ stepFo (v' ∷ x' ∷ v ∷ x ∷ γ) (v' ∷ v ∷ []) (ag γ x v x' v'))

    step-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ stepAt f ⟩♯ → Step (lookup f γ)
    step-out f γ h x v x' v' p q s = transport (gr γ x v x' v')
      (h x v x' v'
        (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero)) (v' ∷ x' ∷ v ∷ x ∷ γ))) p)
        (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v' ∷ x' ∷ v ∷ x ∷ γ))) q)

        (subst ⟨_⟩♯ (sym (sucAtL-adequate (suc (suc (suc zero))) (suc zero) (v' ∷ x' ∷ v ∷ x ∷ γ))) s))

    step-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Step (lookup f γ) → ⟨ γ ⊨ stepAt f ⟩♯
    step-in f γ h x v x' v' p q s = transport (sym (gr γ x v x' v'))
      (h x v x' v'
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc (suc (suc zero))) (suc (suc zero)) (v' ∷ x' ∷ v ∷ x ∷ γ)) p)
        (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v' ∷ x' ∷ v ∷ x ∷ γ)) q)

        (subst ⟨_⟩♯ (sucAtL-adequate (suc (suc (suc zero))) (suc zero) (v' ∷ x' ∷ v ∷ x ∷ γ)) s))
```

```agda
  opaque
    downAt : ∀ {n} → Fin n → Formula S n
    downAt f = ∀̇ (∀̇ (∀̇ (
        appAt (suc (suc (suc f))) (suc (suc zero)) (suc zero)
      ⇒̇ ( (var zero ∈̇ var (suc (suc zero)))

      ⇒̇ ∃̇ (appAt (suc (suc (suc (suc f)))) (suc zero) zero) ) )))

    down-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ downAt f ⟩♯ → Down (lookup f γ)
    down-out f γ h x' v' x p m = map♯
      (λ { (v , q) → v , subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v ∷ x ∷ v' ∷ x' ∷ γ)) q })
      (h x' v' x (subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero) (x ∷ v' ∷ x' ∷ γ))) p) m)

    down-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Down (lookup f γ) → ⟨ γ ⊨ downAt f ⟩♯
    down-in f γ h x' v' x p m = map♯
      (λ { (v , q) → v , subst ⟨_⟩♯ (sym (appAt-adequate (suc (suc (suc (suc f)))) (suc zero) zero (v ∷ x ∷ v' ∷ x' ∷ γ))) q })
      (h x' v' x (subst ⟨_⟩♯ (appAt-adequate (suc (suc (suc f))) (suc (suc zero)) (suc zero) (x ∷ v' ∷ x' ∷ γ)) p) m)

  opaque
    corrAt : ∀ {n} → Fin n → Formula S n
    corrAt f = zeroAt f ∧̇ (stepAt f ∧̇ downAt f)

    corr-out : ∀ {n} (f : Fin n) (γ : Vec S n) → ⟨ γ ⊨ corrAt f ⟩♯ → Correct (lookup f γ)
    corr-out f γ (z , (s , d)) = zero-out f γ z , (step-out f γ s , down-out f γ d)

    corr-in : ∀ {n} (f : Fin n) (γ : Vec S n) → Correct (lookup f γ) → ⟨ γ ⊨ corrAt f ⟩♯
    corr-in f γ (z , (s , d)) = zero-in f γ z , (step-in f γ s , down-in f γ d)

  opaque
    itFo : Formula S 2
    itFo = ∃̇ ( corrAt zero ∧̇ appAt zero (suc (suc zero)) (suc zero) )

    itFo-out : (y q : S) → ⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
             → ∥ Σ[ F ∶ S ] (Correct F × Holds F q y) ∥♯[ ℓ ]
    itFo-out y q = map♯ (λ { (F , (hc , ha)) → F
      , ( corr-out zero (F ∷ y ∷ q ∷ []) hc
        , subst ⟨_⟩♯ (appAt-adequate zero (suc (suc zero)) (suc zero) (F ∷ y ∷ q ∷ [])) ha ) })

    itFo-in : (y q F : S) → Correct F → Holds F q y → ⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
    itFo-in y q F hc hq = ∣ F
      , ( corr-in zero (F ∷ y ∷ q ∷ []) hc
        , subst ⟨_⟩♯ (sym (appAt-adequate zero (suc (suc zero)) (suc zero) (F ∷ y ∷ q ∷ []))) hq ) ∣♯

  itFo-at : (v : S) {x y : S} → x ≡ y
          → ⟨ (v ∷ x ∷ []) ⊨ itFo ⟩♯ → ⟨ (v ∷ y ∷ []) ⊨ itFo ⟩♯
  itFo-at v e = subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ itFo ⟩♯) e
```

```agda
  corr-val : (F : S) → Correct F → (k : ℕ) (v : S)
           → Holds F (nn k) v → v .fst ≡ (it k) .fst
  corr-val F (z , (s , d)) 0    v h = z v h
  corr-val F (z , (s , d)) (suc k) v h =
    recPath (v .fst) ((it (suc k)) .fst) read

      (d (nn (suc k)) v (nn k) h (self∈sucV (# k)))
    where
    read : Σ[ u ∶ S ] Holds F (nn k) u → v .fst ≡ (it (suc k)) .fst
    read (u , hu) = cong (λ p → p .fst) (only (it k) v
      (subst (λ t → ⟨ (v ∷ t ∷ []) ⊨ stepFo ⟩♯)

        (L≡ (corr-val F (z , (s , d)) k u hu))
        (s (nn k) u (nn (suc k)) v hu h refl)))

  itFo-val : (k : ℕ) (v : S) → ⟨ (v ∷ nn k ∷ []) ⊨ itFo ⟩♯ → v .fst ≡ (it k) .fst
  itFo-val k v h = recPath (v .fst) ((it k) .fst)
    (λ { (F , (hc , hv)) → corr-val F hc k v hv }) (itFo-out v (nn k) h)

  private
    e : ℕ → S
    e k = prʟ (nn k) (it k)

  private
    entryStages = boundingOrd (Lift {ℓ-zero} {ℓ} ℕ)
      (λ k → stage ((e (lower k)) .fst) (e (lower k) .snd))
      (λ k → stage-ord ((e (lower k)) .fst) (e (lower k) .snd))

    entryBound : V♯
    entryBound = entryStages .fst

    entryBound-ord : IsOrd entryBound
    entryBound-ord = entryStages .snd .fst

    entry-in-bound : (k : ℕ) → (e k) .fst ∈ᵗ Lset entryBound
    entry-in-bound k = Lset-mono (entryStages .snd .snd (lift k))
      (stage-mem ((e k) .fst) (e k .snd))

  Fn : ℕ → S
  Fn n = finSet (suc n) (λ i → (e (toℕ i)) .fst) ,
    FinOf.finSetL entryBound entryBound-ord
      (suc n) (λ i → (e (toℕ i)) .fst) (λ i → entry-in-bound (toℕ i))

  Fn-in : (n k : ℕ) → k ≤ n → Holds (Fn n) (nn k) (it k)
  Fn-in n k p = subst (λ w → w ∈ᵗ (Fn n) .fst) (prʟ-fst (nn k) (it k))
    (finSet-in (suc n) (λ i → (e (toℕ i)) .fst) ((e k) .fst)
      ∣ fromℕ' (suc n) k (suc-≤-suc p)
      , cong (λ j → (e j) .fst) (toFromId' (suc n) k (suc-≤-suc p)) ∣♯)

  Fn-out : (n : ℕ) (y : S) → y .fst ∈ᵗ (Fn n) .fst
         → ∥ Σ[ k ∶ ℕ ] ((k ≤ n) × (y .fst ≡ pr (# k) ((it k) .fst))) ∥♯[ ℓ ]
  Fn-out n y h = map♯ (λ { (i , q) → toℕ i
    , (pred-≤-pred (toℕ<n i) , sym q ∙ prʟ-fst (nn (toℕ i)) (it (toℕ i))) })
    (finSet-out (suc n) (λ i → (e (toℕ i)) .fst) (y .fst) h)

  Fn-pair : (n : ℕ) (x v : S) → Holds (Fn n) x v
          → ∥ Σ[ k ∶ ℕ ] ((k ≤ n) × ((x .fst ≡ # k) × (v .fst ≡ (it k) .fst))) ∥♯[ ℓ ]
  Fn-pair n x v h = map♯ (λ { (k , (p , q)) → k , (p , pr-inj (sym (prʟ-fst x v) ∙ q)) })
    (Fn-out n (prʟ x v) (subst (λ w → w ∈ᵗ (Fn n) .fst) (sym (prʟ-fst x v)) h))
```

```agda
  Fn-correct : (n : ℕ) → Correct (Fn n)
  Fn-correct n = zeroC , (stepC , downC)
    where
    zeroC : Zero (Fn n)
    zeroC v h = recPath (v .fst) (a .fst)

      (λ { (k , (_ , (ex , ev))) → ev ∙ cong (λ j → (it j) .fst) (sym (#-inj 0 k ex)) })
      (Fn-pair n (nn 0) v h)

    stepC : Step (Fn n)
    stepC x v x' v' hxv hx'v' s = recΩ ((v' ∷ v ∷ []) ⊨ stepFo) outer (Fn-pair n x v hxv)
      where
      outer : Σ[ k ∶ ℕ ] ((k ≤ n) × ((x .fst ≡ # k) × (v .fst ≡ (it k) .fst)))
            → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯

      outer (k , (_ , (ex , ev))) = recΩ ((v' ∷ v ∷ []) ⊨ stepFo) inner (Fn-pair n x' v' hx'v')
        where
        inner : Σ[ k' ∶ ℕ ] ((k' ≤ n) × ((x' .fst ≡ # k') × (v' .fst ≡ (it k') .fst)))
              → ⟨ (v' ∷ v ∷ []) ⊨ stepFo ⟩♯
        inner (k' , (_ , (ex' , ev'))) =

          subst2 (λ p q → ⟨ (p ∷ q ∷ []) ⊨ stepFo ⟩♯)
            (L≡ (sym (ev' ∙ cong (λ j → (it j) .fst) k'≡)))
            (L≡ (sym ev))
            (defines (it k))
          where

          k'≡ : k' ≡ suc k
          k'≡ = #-inj k' (suc k) (sym ex' ∙ s ∙ cong sucV ex)

    downC : Down (Fn n)
    downC x' v' x h m = bind♯ (Fn-pair n x' v' h) outer
      where
      outer : Σ[ k' ∶ ℕ ] ((k' ≤ n) × ((x' .fst ≡ # k') × (v' .fst ≡ (it k') .fst)))
            → ∥ Σ[ v ∶ S ] Holds (Fn n) x v ∥♯[ ℓ ]

      outer (k' , (p' , (ex' , _))) = map♯
        (λ { (j , (j< , ej)) → it j
           , subst (λ t → pr t ((it j) .fst) ∈ᵗ (Fn n) .fst) (sym ej)
               (Fn-in n j (≤-trans (<-weaken j<) p')) })
        (∈#-elim k' (x .fst) (subst (λ w → x .fst ∈ᵗ w) ex' m))

  it-graph : (k : ℕ) → ⟨ (it k ∷ nn k ∷ []) ⊨ itFo ⟩♯
  it-graph k = itFo-in (it k) (nn k) (Fn k) (Fn-correct k) (Fn-in k k ≤-refl)

  Num : S → Type (ℓ-suc ℓ)
  Num q = Σ[ k ∶ ℕ ] (nn k ≡ q)

  ω-num : (q : S) → q .fst ∈ᵗ ωʟ .fst → ∥ Num q ∥♯[ ℓ ]
  ω-num q = map♯ (λ { (i , p) → lower i , L≡ p })
```

```agda
  private
    valR : Recursion
    valR = record
      { dom   = ωʟ
      ; graph = itFo

      ; funct = λ q q∈ → mereFunct itFo q (map♯ (wit q) (ω-num q q∈)) }
      where
      wit : (q : S) → Num q
          → Σ[ y ∶ S ] (⟨ (y ∷ q ∷ []) ⊨ itFo ⟩♯
                       × ((y' : S) → ⟨ (y' ∷ q ∷ []) ⊨ itFo ⟩♯ → y' ≡ y))

      wit q (k , eq) = it k
        , ( itFo-at (it k) eq (it-graph k)
          , λ y h → L≡ (itFo-val k y (itFo-at y (sym eq) h)) )

    module VR = Of valR

  values : S
  values = VR.table

  values-in : (n : ℕ) → (it n) .fst ∈ᵗ values .fst
  values-in n = VR.table-in (nn n) (it n) (#∈ω n) (it-graph n)

  values-out : (y : S) → y .fst ∈ᵗ values .fst → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ (it n) .fst) ∥♯[ ℓ ]
  values-out y hy = bind♯ (VR.table-out y hy)
    (λ { (q , (q∈ , h)) → map♯
      (λ { (k , eq) → k , itFo-val k y (itFo-at y (sym eq) h) }) (ω-num q q∈) })

  iterUnion : S
  iterUnion = unionʟ values

  iterUnion-in : (n : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ iterUnion .fst
  iterUnion-in n z hz = unionʟ-in values z (it n) (values-in n) hz

  iterUnion-out : (z : S) → z .fst ∈ᵗ iterUnion .fst → ∥ Σ[ n ∶ ℕ ] (z .fst ∈ᵗ (it n) .fst) ∥♯[ ℓ ]
  iterUnion-out z h = bind♯ (unionʟ-out values z h)
    (λ { (B , (hB , hz)) → map♯
      (λ { (n , eB) → n , subst (λ w → z .fst ∈ᵗ w) eB hz })
      (values-out (B , isL-trans {x = values .fst} {y = B} hB (values .snd)) hB) })
```

```agda
  private module TR = RecursionGraph valR using ( F; F-in; F-out )

  iter : S
  iter = TR.F

  iter-in : (n : ℕ) → pr (# n) ((it n) .fst) ∈ᵗ iter .fst
  iter-in n = subst (λ v → pr (# n) (v .fst) ∈ᵗ iter .fst)
    (VR.val-uniq (nn n) (#∈ω n) (it n) (it-graph n)) (TR.F-in (nn n) (#∈ω n))

  iter-out : (y : S) → y .fst ∈ᵗ iter .fst → ∥ Σ[ n ∶ ℕ ] (y .fst ≡ pr (# n) ((it n) .fst)) ∥♯[ ℓ ]
  iter-out y hy = bind♯ (TR.F-out (y .fst) hy)
    (λ { (q , q∈ , e) → map♯ (λ { (k , eq) → k
      , e ∙ cong₂ pr (cong (λ p → p .fst) (sym eq))
        (cong (λ p → p .fst) (VR.val-uniq q q∈ (it k) (itFo-at (it k) eq (it-graph k)))) }) (ω-num q q∈) })
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Closure (grows : (x z : S) → z .fst ∈ᵗ x .fst → z .fst ∈ᵗ (step x) .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    it-mono : (n : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ (it (suc n)) .fst
    it-mono n z = grows (it n) z

    it-up : (n k : ℕ) (z : S) → z .fst ∈ᵗ (it n) .fst → z .fst ∈ᵗ (it (k + n)) .fst
    it-up n 0    z h = h
    it-up n (suc k) z h = it-mono (k + n) z (it-up n k z h)
```

</div>
</details>

</div>
</details>

