```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Finite environments as set-coded graphs
<!--zh-->
# 作为集合编码图的有穷环境
<!--ja-->
# 集合で符号化した有限環境
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.Coding.Environment {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; bind♯; isNull∥∥♯ )
open import FOL.Syntax using ( var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; ∀̇∈; ∃̇∈; ⊥̇ )
open import FOL.LevyHierarchy using ( checkΔ₀; Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-∀∈ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; sett; _∈_; 𝒮ᵥ; extensionality )
open import V.Constructions {ℓ} Ωr
  using ( Path♯; nullPath; ⁅_,_⁆; ⁅_⁆s; ∅; ∅-empty; sucV; ∈sucV→; ∈sucV-inl
        ; self∈sucV; #_ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #-inj′ )
open import L.Coding.PairFormulas {ℓ} Ωr
  using ( prAt; prAt-adequate; prChar-fwd; prChar-bwd
        ; ∈pair-introL; ∈pair-introR )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
```

```agda
open import Cubical.Data.Sum using () renaming ( map to sumMap )
open import Cubical.Data.FinData using ( inj-toℕ )
```

```agda
module Sem = FOL.Semantics 𝒮ᵥ (sheafTruth V♯)
open Sem.At V♯ id using ( _⊨_; ⟦_⟧ )

private
  recΩ : ∀ {ℓx} {X : Type ℓx} (Q : Ω♯ ℓ) → (X → ⟨ Q ⟩♯) → ∥ X ∥♯[ ℓ ] → ⟨ Q ⟩♯
  recΩ (Q , nQ) f t = rec♯ Q nQ f t
```

## The graph of an environment

```agda
env : ∀ {n} → (Fin n → V♯) → V♯
env {n} g = sett (Lift {ℓ-zero} {ℓ} (Fin n))
                 (λ li → pr (# (toℕ (lower li))) (g (lower li)))
```

```agda
lookup-spec : ∀ {n} (g : Fin n → V♯) (i : Fin n) (v : V♯)
  → (pr (# (toℕ i)) v ∈ env g) ≡ (Path♯ v (g i) , nullPath v (g i))
lookup-spec {n} g i v = hProp♯≡ fwd bwd
  where
  step : (lj : Lift {ℓ-zero} {ℓ} (Fin n))
       → pr (# (toℕ (lower lj))) (g (lower lj)) ≡ pr (# (toℕ i)) v
       → v ≡ g i
  step lj e = sym (ps .snd) ∙ cong g (inj-toℕ (#-inj′ (ps .fst)))
    where
    ps : (# (toℕ (lower lj)) ≡ # (toℕ i)) × (g (lower lj) ≡ v)
    ps = pr-inj e
  fwd : pr (# (toℕ i)) v ∈ᵗ env g → v ≡ g i
  fwd = recΩ (Path♯ v (g i) , nullPath v (g i)) (λ t → step (t .fst) (t .snd))
  bwd : v ≡ g i → pr (# (toℕ i)) v ∈ᵗ env g
  bwd e = ∣ lift i , cong (pr (# (toℕ i))) (sym e) ∣♯
```

## Recognizing successor indices

```agda
sucAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
sucAt i j = (var i ∈̇ var j)
         ∧̇ ((∀̇∈ (var i) (var zero ∈̇ var (suc j)))
         ∧̇ (∀̇∈ (var j) ((var zero ∈̇ var (suc i)) ∨̇ (var zero ≐ var (suc i)))))

Δ₀-sucAt : ∀ {n} (i j : Fin n) → Δ₀ (sucAt i j)
Δ₀-sucAt i j = δ-∧ δ-∈ (δ-∧ (δ-∀∈ δ-∈) (δ-∀∈ (δ-∨ δ-∈ δ-≐)))

private
  suc-char : (I J : V♯)
    → I ∈ᵗ J
    → ((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
    → ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ])
    → J ≡ sucV I
  suc-char I J hIJ mono cover = extensionality J (sucV I) sub₁ sub₂
    where
    sub₁ : (z : V♯) → z ∈ᵗ J → z ∈ᵗ sucV I
    sub₁ z z∈J = recΩ (z ∈ sucV I)
      (⊎-rec
        (λ h → ∈sucV-inl h)
        (λ e → subst (_∈ᵗ sucV I) (sym e) (self∈sucV I)))
      (cover z z∈J)
    sub₂ : (z : V♯) → z ∈ᵗ sucV I → z ∈ᵗ J
    sub₂ z z∈s = recΩ (z ∈ J)
      (⊎-rec
        (λ h → mono z h)
        (λ e → subst (_∈ᵗ J) (sym e) hIJ))
      (∈sucV→ z∈s)

  suc-intro : (I J : V♯) → J ≡ sucV I
    → (I ∈ᵗ J)
    × (((z : V♯) → z ∈ᵗ I → z ∈ᵗ J)
    × ((z : V♯) → z ∈ᵗ J → ∥ (z ∈ᵗ I) ⊎ (z ≡ I) ∥♯[ ℓ ]))
  suc-intro I J e =
      subst (I ∈ᵗ_) (sym e) (self∈sucV I)
    , (λ z h → subst (z ∈ᵗ_) (sym e) (∈sucV-inl h))
    , (λ z z∈J → ∈sucV→ (subst (z ∈ᵗ_) e z∈J))

sucAt-adequate : ∀ {n} (i j : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ sucAt i j)
  ≡ (Path♯ (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ))
    , nullPath (⟦ var j ⟧ γ) (sucV (⟦ var i ⟧ γ)))
sucAt-adequate i j γ = hProp♯≡
  (λ h → suc-char (⟦ var i ⟧ γ) (⟦ var j ⟧ γ) (h .fst) (h .snd .fst) (h .snd .snd))
  (suc-intro (⟦ var i ⟧ γ) (⟦ var j ⟧ γ))
```

## Shifting an entry

```agda
shiftPairAt : ∀ {n} → Fin n → Fin n → Formula V♯ n
shiftPairAt p' p =
  ∃̇∈ (var p)
    (∃̇∈ (var zero)
      (∃̇∈ (var (suc zero))
        (∃̇∈ (var (suc (suc (suc p'))))
          (∃̇∈ (var zero)
            ( prAt (suc (suc (suc (suc (suc p)))))
                   (suc (suc (suc zero))) (suc (suc zero))
            ∧̇ ( prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
            ∧̇ sucAt (suc (suc (suc zero))) zero ))))))

shiftPairAt-adequate : ∀ {n} (p' p : Fin n) (γ : Vec V♯ n)
  → (γ ⊨ shiftPairAt p' p)
  ≡ (∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ]
       ((⟦ var p ⟧ γ ≡ pr i v) × (⟦ var p' ⟧ γ ≡ pr (sucV i) v)) ∥♯ₚ[ ℓ ]
    , isNull∥∥♯ _)
shiftPairAt-adequate p' p γ = hProp♯≡ fwd bwd
  where
  P : V♯
  P = ⟦ var p ⟧ γ
  P' : V♯
  P' = ⟦ var p' ⟧ γ
  Tgt : Type (ℓ-suc ℓ)
  Tgt = ∥ Σ[ i ∶ V♯ ] Σ[ v ∶ V♯ ] ((P ≡ pr i v) × (P' ≡ pr (sucV i) v)) ∥♯[ ℓ ]

  conclude : (c i v c' j : V♯)
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p))))) (suc (suc (suc zero))) (suc (suc zero)) ⟩♯
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ)
        ⊨ prAt (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero)) ⟩♯
    → ⟨ (j ∷ c' ∷ v ∷ i ∷ c ∷ γ) ⊨ sucAt (suc (suc (suc zero))) zero ⟩♯
    → Tgt
  conclude c i v c' j sat₁ sat₂ sat₃ =
    ∣ i , v
    , subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p)))))
          (suc (suc (suc zero))) (suc (suc zero)) (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₁
    , (subst ⟨_⟩♯
        (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
          (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
        sat₂
       ∙ cong (λ z → pr z v)
          (subst ⟨_⟩♯
            (sucAt-adequate (suc (suc (suc zero))) zero (j ∷ c' ∷ v ∷ i ∷ c ∷ γ))
            sat₃))
    ∣♯

  fwd : ⟨ γ ⊨ shiftPairAt p' p ⟩♯ → Tgt
  fwd h = bind♯ h (λ t₁ →
    bind♯ (t₁ .snd .snd) (λ t₂ →
    bind♯ (t₂ .snd .snd) (λ t₃ →
    bind♯ (t₃ .snd .snd) (λ t₄ →
    bind♯ (t₄ .snd .snd) (λ t₅ →
      conclude (t₁ .fst) (t₂ .fst) (t₃ .fst) (t₄ .fst) (t₅ .fst)
        (t₅ .snd .snd .fst) (t₅ .snd .snd .snd .fst) (t₅ .snd .snd .snd .snd))))))

  build : (i v : V♯) → P ≡ pr i v → P' ≡ pr (sucV i) v → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  build i v eP eP' =
    ∣ ⁅ i , v ⁆
    , subst (⁅ i , v ⁆ ∈ᵗ_) (sym eP)
        (∈pair-introR {u = ⁅ i ⁆s} {v = ⁅ i , v ⁆} {y = ⁅ i , v ⁆} refl)
    , ∣ i , ∈pair-introL {u = i} {v = v} {y = i} refl
      , ∣ v , ∈pair-introR {u = i} {v = v} {y = v} refl
        , ∣ ⁅ sucV i , v ⁆
          , subst (⁅ sucV i , v ⁆ ∈ᵗ_) (sym eP')
              (∈pair-introR {u = ⁅ sucV i ⁆s} {v = ⁅ sucV i , v ⁆}
                            {y = ⁅ sucV i , v ⁆} refl)
          , ∣ sucV i
            , ∈pair-introL {u = sucV i} {v = v} {y = sucV i} refl
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p)))))
                  (suc (suc (suc zero))) (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP
            , subst ⟨_⟩♯
                (sym (prAt-adequate (suc (suc (suc (suc (suc p'))))) zero (suc (suc zero))
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                eP'
            , subst ⟨_⟩♯
                (sym (sucAt-adequate (suc (suc (suc zero))) zero
                  (sucV i ∷ ⁅ sucV i , v ⁆ ∷ v ∷ i ∷ ⁅ i , v ⁆ ∷ γ)))
                refl
            ∣♯
          ∣♯
        ∣♯
      ∣♯
    ∣♯

  bwd : Tgt → ⟨ γ ⊨ shiftPairAt p' p ⟩♯
  bwd = recΩ (γ ⊨ shiftPairAt p' p)
    (λ t → build (t .fst) (t .snd .fst) (t .snd .snd .fst) (t .snd .snd .snd))
```

## Coding the empty entry

```agda
sgl0At : ∀ {n} → Fin n → Formula V♯ n
sgl0At k = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
        ∧̇ (∀̇∈ (var k) (∀̇∈ (var zero) ⊥̇))

pair0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
pair0At k j = (∃̇∈ (var k) (∀̇∈ (var zero) ⊥̇))
           ∧̇ ((var j ∈̇ var k)
           ∧̇ (∀̇∈ (var k) ((∀̇∈ (var zero) ⊥̇) ∨̇ (var zero ≐ var (suc j)))))

tag0At : ∀ {n} → Fin n → Fin n → Formula V♯ n
tag0At s x = (∃̇∈ (var s) (sgl0At zero))
          ∧̇ ((∃̇∈ (var s) (pair0At zero (suc x)))
          ∧̇ (∀̇∈ (var s) (sgl0At zero ∨̇ pair0At zero (suc x))))

private
  Empty' : V♯ → Type (ℓ-suc ℓ)
  Empty' z = (y : V♯) → y ∈ᵗ z → ⊥* {ℓ-suc ℓ}

  empty'→∅ : (z : V♯) → Empty' z → z ≡ ∅
  empty'→∅ z hz = extensionality z ∅
    (λ y h → ⊥*-rec (hz y h))
    (λ y h → ⊥₀-rec (∅-empty y h))

  ∅→empty' : (z : V♯) → z ≡ ∅ → Empty' z
  ∅→empty' z e y y∈z = lift (∅-empty y (subst (y ∈ᵗ_) e y∈z))

  EmptySgl : V♯ → Type (ℓ-suc ℓ)
  EmptySgl w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
            × ((z : V♯) → z ∈ᵗ w → Empty' z)

  EmptyPair : V♯ → V♯ → Type (ℓ-suc ℓ)
  EmptyPair W w = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ]
               × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ Empty' z ⊎ (z ≡ W) ∥♯[ ℓ ]))

  SglOf∅ : V♯ → Type (ℓ-suc ℓ)
  SglOf∅ w = (∅ ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → z ≡ ∅)

  PairOf∅ : V♯ → V♯ → Type (ℓ-suc ℓ)
  PairOf∅ W w = (∅ ∈ᵗ w) × ((W ∈ᵗ w) × ((z : V♯) → z ∈ᵗ w → ∥ (z ≡ ∅) ⊎ (z ≡ W) ∥♯[ ℓ ]))

  empty-member : (w : V♯) → ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ w) × Empty' z) ∥♯[ ℓ ] → ∅ ∈ᵗ w
  empty-member w = recΩ (∅ ∈ w)
    (λ t → subst (_∈ᵗ w) (empty'→∅ (t .fst) (t .snd .snd)) (t .snd .fst))

  EmptySgl→SglOf∅ : (w : V♯) → EmptySgl w → SglOf∅ w
  EmptySgl→SglOf∅ w (h₁ , hall) = empty-member w h₁ , (λ z hz → empty'→∅ z (hall z hz))

  EmptyPair→PairOf∅ : (W w : V♯) → EmptyPair W w → PairOf∅ W w
  EmptyPair→PairOf∅ W w (h₁ , hW , hall) = empty-member w h₁ , hW
    , (λ z hz → map♯ (sumMap (empty'→∅ z) (λ e → e)) (hall z hz))

  SglOf∅→EmptySgl : (w : V♯) → SglOf∅ w → EmptySgl w
  SglOf∅→EmptySgl w (h∅ , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (λ z z∈w → ∅→empty' z (hall z z∈w))

  PairOf∅→EmptyPair : (W w : V♯) → PairOf∅ W w → EmptyPair W w
  PairOf∅→EmptyPair W w (h∅ , hW , hall) =
      (∣ ∅ , (h∅ , ∅→empty' ∅ refl) ∣♯)
    , (hW , λ z z∈w → map♯ (⊎-rec (λ e → inl (∅→empty' z e)) (λ e → inr e))
        (hall z z∈w))

  PairWitness : (V♯ → Type (ℓ-suc ℓ)) → (V♯ → Type (ℓ-suc ℓ)) → V♯ → Type (ℓ-suc ℓ)
  PairWitness P R Q = ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × P w) ∥♯[ ℓ ]
    × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × R w) ∥♯[ ℓ ]
    × ((y : V♯) → y ∈ᵗ Q → ∥ P y ⊎ R y ∥♯[ ℓ ]))

  map-witness : {P R P' R' : V♯ → Type (ℓ-suc ℓ)} (Q : V♯)
    → ((w : V♯) → P w → P' w) → ((w : V♯) → R w → R' w)
    → PairWitness P R Q → PairWitness P' R' Q
  map-witness Q f g (h₁ , h₂ , h₃) =
      map♯ (λ t → t .fst , (t .snd .fst , f (t .fst) (t .snd .snd))) h₁
    , map♯ (λ t → t .fst , (t .snd .fst , g (t .fst) (t .snd .snd))) h₂
    , (λ y hy → map♯ (sumMap (f y) (g y)) (h₃ y hy))

prChar∅-fwd : (Q W : V♯)
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  → ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ])
  → Q ≡ pr ∅ W
prChar∅-fwd Q W h₁ h₂ h₃ = prChar-fwd Q ∅ W (h .fst) ((h .snd) .fst) ((h .snd) .snd)
  where
  h : PairWitness SglOf∅ (PairOf∅ W) Q
  h = map-witness Q EmptySgl→SglOf∅ (EmptyPair→PairOf∅ W) (h₁ , h₂ , h₃)

prChar∅-bwd : (Q W : V♯) → Q ≡ pr ∅ W
  → ∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptySgl w) ∥♯[ ℓ ]
  × (∥ Σ[ w ∶ V♯ ] ((w ∈ᵗ Q) × EmptyPair W w) ∥♯[ ℓ ]
  × ((y : V♯) → y ∈ᵗ Q → ∥ EmptySgl y ⊎ EmptyPair W y ∥♯[ ℓ ]))
prChar∅-bwd Q W e = map-witness Q SglOf∅→EmptySgl (PairOf∅→EmptyPair W) (prChar-bwd Q ∅ W e)

tag0At-adequate : ∀ {n} (s x : Fin n) (γ : Vec V♯ n)
                → (γ ⊨ tag0At s x)
                ≡ (Path♯ (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ))
                  , nullPath (⟦ var s ⟧ γ) (pr ∅ (⟦ var x ⟧ γ)))
tag0At-adequate s x γ = hProp♯≡
  (λ h → prChar∅-fwd _ _ (h .fst) (h .snd .fst) (h .snd .snd))
  (λ e → prChar∅-bwd _ _ e)
```

## Extending an environment

```agda
cons : ∀ {ℓ'} {X : Type ℓ'} {n : ℕ} → X → (Fin n → X) → Fin (suc n) → X
cons m g zero    = m
cons m g (suc i) = g i

consAt : ∀ {n} → Fin n → Fin n → Fin n → Formula V♯ n
consAt e' m e =
  (∃̇∈ (var e') (tag0At zero (suc m)))
  ∧̇ ((∀̇∈ (var e) (∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero))))
  ∧̇ (∀̇∈ (var e') ((tag0At zero (suc m))
                   ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero)))))

Δ₀-consAt : ∀ {n} (e' m e : Fin n) → Δ₀ (consAt e' m e)
Δ₀-consAt e' m e = checkΔ₀ (consAt e' m e) tt

consAt-adequate : ∀ {n} (e' m e : Fin n) (γ : Vec V♯ n)
  {k : ℕ} (g : Fin k → V♯)
  → ⟦ var e ⟧ γ ≡ env g
  → (γ ⊨ consAt e' m e)
  ≡ (Path♯ (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g))
    , nullPath (⟦ var e' ⟧ γ) (env (cons (⟦ var m ⟧ γ) g)))
consAt-adequate e' m e γ {k} g hE = hProp♯≡ fwd bwd
  where
  M : V♯
  M = ⟦ var m ⟧ γ
  E : V♯
  E = ⟦ var e ⟧ γ
  E' : V♯
  E' = ⟦ var e' ⟧ γ
  G' : Fin (suc k) → V♯
  G' = cons M g

  shift-path : {a b x y : V♯} → pr a x ≡ pr b y → pr (sucV a) x ≡ pr (sucV b) y
  shift-path {a} {b} {x} {y} e = cong₂ (λ a b → pr (sucV a) b) (p .fst) (p .snd)
    where
    p : (a ≡ b) × (x ≡ y)
    p = pr-inj e

  classify : ((y : V♯) → y ∈ᵗ E'
               → ∥ ⟨ (y ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
                 ⊎ ⟨ (y ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ])
           → (y : V♯) → y ∈ᵗ E' → y ∈ᵗ env G'
  classify h₃ y y∈E' = recΩ (y ∈ env G')
    (⊎-rec
      (λ tsat →
        ∣ lift zero
        , sym (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (y ∷ γ)) tsat) ∣♯)
      (λ ssat → recΩ (y ∈ env G')
        (λ t₁ → recΩ (y ∈ env G')
          (λ t₂ → recΩ (y ∈ env G')
            (λ t₃ →
                ∣ lift (suc (lower (t₂ .fst)))
                , sym (shift-path (sym (t₃ .snd .snd .fst) ∙ sym (t₂ .snd)))
                ∙ sym (t₃ .snd .snd .snd) ∣♯)
            (subst ⟨_⟩♯ (shiftPairAt-adequate (suc zero) zero (t₁ .fst ∷ y ∷ γ))
                   (t₁ .snd .snd)))
          (subst (t₁ .fst ∈ᵗ_) hE (t₁ .snd .fst)))
        ssat))
    (h₃ y y∈E')

  covered : ⟨ γ ⊨ ∃̇∈ (var e') (tag0At zero (suc m)) ⟩♯
          → ((p : V♯) → p ∈ᵗ E
              → ⟨ (p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)) ⟩♯)
          → (y : V♯) → y ∈ᵗ env G' → y ∈ᵗ E'
  covered h₁ h₂ y y∈G' = recΩ (y ∈ E')
    (λ t → byKey (lower (t .fst)) (t .snd))
    y∈G'
    where
    byKey : (j : Fin (suc k)) → pr (# (toℕ j)) (G' j) ≡ y → y ∈ᵗ E'
    byKey zero eq = recΩ (y ∈ E')
      (λ t →
        subst (_∈ᵗ E')
          (subst ⟨_⟩♯ (tag0At-adequate zero (suc m) (t .fst ∷ γ)) (t .snd .snd) ∙ eq)
          (t .snd .fst))
      h₁
    byKey (suc i₀) eq = recΩ (y ∈ E')
      (λ t₁ → recΩ (y ∈ E')
        (λ t₂ →
          subst (_∈ᵗ E')
            (t₂ .snd .snd .snd
             ∙ shift-path (sym (t₂ .snd .snd .fst))
             ∙ eq)
            (t₁ .snd .fst))
        (subst ⟨_⟩♯
          (shiftPairAt-adequate zero (suc zero) (t₁ .fst ∷ pr (# (toℕ i₀)) (g i₀) ∷ γ))
          (t₁ .snd .snd)))
      (h₂ (pr (# (toℕ i₀)) (g i₀))
          (subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE) ∣ lift i₀ , refl ∣♯))

  fwd : ⟨ γ ⊨ consAt e' m e ⟩♯ → E' ≡ env G'
  fwd h = extensionality E' (env G') (classify (h .snd .snd)) (covered (h .fst) (h .snd .fst))

  bwd : E' ≡ env G' → ⟨ γ ⊨ consAt e' m e ⟩♯
  bwd e'eq =
      ∣ pr (# 0) M
      , subst (pr (# 0) M ∈ᵗ_) (sym e'eq) ∣ lift zero , refl ∣♯
      , subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (pr (# 0) M ∷ γ))) refl ∣♯
    , (λ p p∈E → recΩ ((p ∷ γ) ⊨ ∃̇∈ (var (suc e')) (shiftPairAt zero (suc zero)))
        (λ t →
          ∣ pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst)))
          , subst (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∈ᵗ_)
              (sym e'eq) ∣ lift (suc (lower (t .fst))) , refl ∣♯
          , subst ⟨_⟩♯
              (sym (shiftPairAt-adequate zero (suc zero)
                (pr (# (suc (toℕ (lower (t .fst))))) (g (lower (t .fst))) ∷ p ∷ γ)))
              ∣ # (toℕ (lower (t .fst))) , g (lower (t .fst)) , sym (t .snd) , refl ∣♯ ∣♯)
        (subst (p ∈ᵗ_) hE p∈E))
    , (λ p' p'∈E' → recΩ ((p' ∷ γ) ⊨ (tag0At zero (suc m)
                          ∨̇ (∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero))))
        (λ t → byKey' p' (lower (t .fst)) (t .snd))
        (subst (p' ∈ᵗ_) e'eq p'∈E'))
    where
    byKey' : (p' : V♯) (j : Fin (suc k))
           → pr (# (toℕ j)) (G' j) ≡ p'
           → ∥ ⟨ (p' ∷ γ) ⊨ tag0At zero (suc m) ⟩♯
             ⊎ ⟨ (p' ∷ γ) ⊨ ∃̇∈ (var (suc e)) (shiftPairAt (suc zero) zero) ⟩♯ ∥♯[ ℓ ]
    byKey' p' zero eq =
      ∣ inl (subst ⟨_⟩♯ (sym (tag0At-adequate zero (suc m) (p' ∷ γ))) (sym eq)) ∣♯
    byKey' p' (suc i₀) eq =
      ∣ inr ∣ pr (# (toℕ i₀)) (g i₀)
            , subst (pr (# (toℕ i₀)) (g i₀) ∈ᵗ_) (sym hE)
                ∣ lift i₀ , refl ∣♯
            , subst ⟨_⟩♯
                (sym (shiftPairAt-adequate (suc zero) zero
                  (pr (# (toℕ i₀)) (g i₀) ∷ p' ∷ γ)))
                ∣ # (toℕ i₀) , g i₀ , refl , sym eq ∣♯ ∣♯ ∣♯
```
