```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Existential reflection into a constructible stage
<!--zh-->
# 存在公式到可构造层的反射
<!--ja-->
# 存在論理式の構成可能段階への反映
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

Stage-2 overlay: code only; the trilingual exposition is rewritten in stage 3.

```agda
module L.ExistentialReflection {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯
        ; module Connectives )
open import Base.InternalClassical using ( module Classical )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; 𝒮ᵥ )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( ∅; ⋃ᶠ; ⋃ᶠ→; ⋃ᶠ← )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; IsOrd; Lset; Lset-mono; Lset-in; Lset-out; Lset→isL )
open import L.Ordinal {ℓ} Ωr using ( ∅-ord; boundingOrd; bound2; setUnion-ord )
open import L.Stage {ℓ} Ωr using ( LeastOrd; leastOrd )
open ZFStructure 𝒮ʟ using ( S )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ ) renaming ( _∈ˢ_ to _∈_ )
open Connectives {ℓ}
open Classical (ΩResizing→Resizing Ωr) using ( byCases )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
open import Cubical.Data.Nat using ( +-comm )
```

## Environments drawn from a stage

```agda
LsetElt : (σ : V♯) → IsOrd σ → ⟪ Lset σ ⟫ → S
LsetElt σ oσ m = ⟪ Lset σ ⟫↪ m , Lset→isL σ oσ (⟪ Lset σ ⟫↪ m) (member (Lset σ) m)

LsetEnv : (σ : V♯) (oσ : IsOrd σ) {k : ℕ} → Vec (⟪ Lset σ ⟫) k → Vec S k
LsetEnv σ oσ []       = []
LsetEnv σ oσ (m ∷ ms) = LsetElt σ oσ m ∷ LsetEnv σ oσ ms

Below : (σ : V♯) {k : ℕ} → Vec S k → Type (ℓ-suc ℓ)
Below σ []      = ⊤*
Below σ (p ∷ ρ) = (p .fst ∈ᵗ Lset σ) × Below σ ρ

Below-mono : {σ τ : V♯} → σ ∈ᵗ τ → {k : ℕ} {ρ : Vec S k} → Below σ ρ → Below τ ρ
Below-mono σ∈τ {ρ = []}    _        = tt*
Below-mono σ∈τ {ρ = p ∷ ρ} (h , hs) = Lset-mono σ∈τ h , Below-mono σ∈τ hs

indexEnv : (σ : V♯) (oσ : IsOrd σ) {k : ℕ} (ρ : Vec S k) → Below σ ρ
         → Σ[ ms ∶ Vec (⟪ Lset σ ⟫) k ] (LsetEnv σ oσ ms ≡ ρ)
indexEnv σ oσ []      _        = [] , refl
indexEnv σ oσ (p ∷ ρ) (h , hs) = (m ∷ rest .fst) , cong₂ _∷_ eltEq (rest .snd)
  where
  m : ⟪ Lset σ ⟫
  m = ∈-asFiber h .fst
  eltEq : LsetElt σ oσ m ≡ p
  eltEq = Σ≡Prop (λ x → ⟨ isL x ⟩isProp) (∈-asFiber h .snd)
  rest : Σ[ ms ∶ Vec (⟪ Lset σ ⟫) _ ] (LsetEnv σ oσ ms ≡ ρ)
  rest = indexEnv σ oσ ρ hs
```

## The answering stage

```agda
Sat : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → S → Ω♯ ℓ
Sat ψ ρ q = (q ∷ ρ) ⊨ ψ

SatEx : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → Ω♯ ℓ
SatEx ψ ρ = ∃̃[ q ∶ S ] Sat ψ ρ q

Wit : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯ → Ω♯ ℓ
Wit ψ ρ σ = ∃̃[ q ∶ S ] ((q .fst ∈ Lset σ) ∧̃ Sat ψ ρ q)

witnessed : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → ⟨ SatEx ψ ρ ⟩♯
          → ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Wit ψ ρ α ⟩♯) ∥♯[ ℓ ]
witnessed ψ ρ = rec♯ ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Wit ψ ρ α ⟩♯) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
  λ u → map♯ (λ t → t .fst , (t .snd .fst , ∣ u .fst , (t .snd .snd , u .snd) ∣♯)) (u .fst .snd)
```

```agda
Answers : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯ → Ω♯ ℓ
Answers ψ ρ σ = SatEx ψ ρ ⇒̃ Wit ψ ρ σ

answered : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k)
         → ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Answers ψ ρ α ⟩♯) ∥♯[ ℓ ]
answered ψ ρ = byCases (SatEx ψ ρ .fst) Goal (isNull∥∥♯ _)
  (λ s → map♯ (λ t → t .fst , (t .snd .fst , λ _ → t .snd .snd)) (witnessed ψ ρ s))
  (λ ¬s → ∣ ∅ , (∅-ord , λ s → ⊥₀-rec (¬s s)) ∣♯)
  where
  Goal : hProp (ℓ-suc ℓ)
  Goal = ∥ Σ[ α ∶ V♯ ] (IsOrd α × ⟨ Answers ψ ρ α ⟩♯) ∥♯ₚ[ ℓ ]

opaque
  pick : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → LeastOrd (Answers ψ ρ)
  pick ψ ρ = leastOrd (Answers ψ ρ) (answered ψ ρ)

pickStage : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → V♯
pickStage ψ ρ = pick ψ ρ .fst

pickStage-ord : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → IsOrd (pickStage ψ ρ)
pickStage-ord ψ ρ = pick ψ ρ .snd .fst

pickWitness : {k : ℕ} (ψ : Formula S (suc k)) (ρ : Vec S k) → ⟨ SatEx ψ ρ ⟩♯
            → ⟨ Wit ψ ρ (pickStage ψ ρ) ⟩♯
pickWitness ψ ρ = pick ψ ρ .snd .snd .fst
```

## Ladders and their limits

```agda
ClosedFor : (β : V♯) {k : ℕ} (ψ : Formula S (suc k)) → Type (ℓ-suc ℓ)
ClosedFor β {k} ψ = (ρ : Vec S k) → Below β ρ → ⟨ SatEx ψ ρ ⟩♯ → ⟨ Wit ψ ρ β ⟩♯

module Ladder (G : ℕ → V♯) (G-ord : (n : ℕ) → IsOrd (G n))
              (G-up : (n : ℕ) → G n ∈ᵗ G (suc n)) where
  reach : (n d : ℕ) → G n ∈ᵗ G (suc (d + n))
  reach n 0       = G-up n
  reach n (suc d) =
    G-ord (suc (suc (d + n))) .fst {x = G (suc (d + n))} {y = G n}
      (reach n d) (G-up (suc (d + n)))

  fam : Lift {ℓ-zero} {ℓ} ℕ → V♯
  fam i = G (lower i)

  top : V♯
  top = ⋃ᶠ (Lift {ℓ-zero} {ℓ} ℕ) fam

  top-ord : IsOrd top
  top-ord = setUnion-ord (Lift {ℓ-zero} {ℓ} ℕ) fam (λ i → G-ord (lower i))

  G∈top : (n : ℕ) → G n ∈ᵗ top
  G∈top n = ⋃ᶠ← ∣ lift (suc n) , G-up n ∣♯

  δ∈top→fin : (δ : V♯) → δ ∈ᵗ top → ∥ Σ[ N ∶ ℕ ] (δ ∈ᵗ G N) ∥♯[ ℓ ]
  δ∈top→fin δ δ∈ = map♯ (λ t → lower (t .fst) , t .snd) (⋃ᶠ→ δ∈)

  localize₁ : (e : V♯) → e ∈ᵗ Lset top → ∥ Σ[ N ∶ ℕ ] (e ∈ᵗ Lset (G N)) ∥♯[ ℓ ]
  localize₁ e e∈ = rec♯ ∥ Σ[ N ∶ ℕ ] (e ∈ᵗ Lset (G N)) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ t → map♯ (λ u → u .fst , Lset-in (G (u .fst)) (t .fst) e (u .snd) (t .snd .snd))
                (δ∈top→fin (t .fst) (t .snd .fst)))
    (Lset-out top e e∈)

  localize : {j : ℕ} (ρ : Vec S j) → Below top ρ → ∥ Σ[ N ∶ ℕ ] Below (G N) ρ ∥♯[ ℓ ]
  localize []      _        = ∣ zero , tt* ∣♯
  localize (p ∷ ρ) (h , hs) = rec♯ ∥ Σ[ N ∶ ℕ ] Below (G N) (p ∷ ρ) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ u → map♯ (merge (u .fst) (u .snd)) (localize ρ hs))
    (localize₁ (p .fst) h)
    where
    merge : (N : ℕ) → p .fst ∈ᵗ Lset (G N)
          → Σ[ M ∶ ℕ ] Below (G M) ρ
          → Σ[ M ∶ ℕ ] Below (G M) (p ∷ ρ)
    merge N h' (M , hs') = suc (M + N)
      , ( Lset-mono (reach N M) h'
        , Below-mono (subst (λ n → G M ∈ᵗ G (suc n)) (+-comm N M) (reach M N)) hs' )

  land : (q : S) (σ τ : V♯)
       → q .fst ∈ᵗ Lset σ → σ ∈ᵗ τ → τ ∈ᵗ top → q .fst ∈ᵗ Lset top
  land q σ τ fq∈σ σ∈τ τ∈top =
    Lset-mono {α = top} {β = τ} τ∈top (Lset-mono {α = τ} {β = σ} σ∈τ fq∈σ)
```

## Closure

```agda
  module _ {k : ℕ} (ψ : Formula S (suc k))
           (answers : (n : ℕ) (ms : Vec (⟪ Lset (G n) ⟫) k)
                    → pickStage ψ (LsetEnv (G n) (G-ord n) ms) ∈ᵗ G (suc n))
           where
    closure : ClosedFor top ψ
    closure ρ below sat = rec♯ (Wit ψ ρ top .fst) (Wit ψ ρ top .snd) atRung (localize ρ below)
      where
      atRung : Σ[ N ∶ ℕ ] Below (G N) ρ → ⟨ Wit ψ ρ top ⟩♯
      atRung (N , belowN) = map♯ found (pickWitness ψ ρₘ satₘ)
        where
        idx : Σ[ ms ∶ Vec (⟪ Lset (G N) ⟫) k ] (LsetEnv (G N) (G-ord N) ms ≡ ρ)
        idx = indexEnv (G N) (G-ord N) ρ belowN
        ρₘ : Vec S k
        ρₘ = LsetEnv (G N) (G-ord N) (idx .fst)
        e : ρₘ ≡ ρ
        e = idx .snd
        satₘ : ⟨ SatEx ψ ρₘ ⟩♯
        satₘ = subst (λ r → ⟨ SatEx ψ r ⟩♯) (sym e) sat
        found : Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset (pickStage ψ ρₘ)) × ⟨ Sat ψ ρₘ q ⟩♯)
              → Σ[ q ∶ S ] ((q .fst ∈ᵗ Lset top) × ⟨ Sat ψ ρ q ⟩♯)
        found (q , (fq∈pick , satq)) = q
          , ( land q (pickStage ψ ρₘ) (G (suc N))
                fq∈pick (answers N (idx .fst)) (G∈top (suc N))
            , subst (λ r → ⟨ Sat ψ r q ⟩♯) e satq )

    reflect-bwd : (ρ : Vec S k) → ⟨ Wit ψ ρ top ⟩♯ → ⟨ ρ ⊨ (∃̇ ψ) ⟩♯
    reflect-bwd ρ = map♯ (λ t → t .fst , t .snd .snd)

    reflect : (ρ : Vec S k) → Below top ρ → (ρ ⊨ (∃̇ ψ)) ≡ Wit ψ ρ top
    reflect ρ below = hProp♯≡ (closure ρ below) (reflect-bwd ρ)
```

## The step for a single matrix

```agda
module Single {k : ℕ} (ψ : Formula S (suc k)) where
  Fbnd : (σ : V♯) (oσ : IsOrd σ)
       → Σ[ β ∶ V♯ ] (IsOrd β × ((ms : Vec (⟪ Lset σ ⟫) k)
                               → pickStage ψ (LsetEnv σ oσ ms) ∈ᵗ β))
  Fbnd σ oσ = boundingOrd (Vec (⟪ Lset σ ⟫) k)
                (λ ms → pickStage ψ (LsetEnv σ oσ ms))
                (λ ms → pickStage-ord ψ (LsetEnv σ oσ ms))

  opaque
    Fstep : (σ : V♯) → IsOrd σ → V♯
    Fstep σ oσ = bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .fst

  opaque
    unfolding Fstep

    Fstep-ord : (σ : V♯) (oσ : IsOrd σ) → IsOrd (Fstep σ oσ)
    Fstep-ord σ oσ = bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .snd .fst

    pickLand : (σ : V♯) (oσ : IsOrd σ) (ms : Vec (⟪ Lset σ ⟫) k)
             → pickStage ψ (LsetEnv σ oσ ms) ∈ᵗ Fstep σ oσ
    pickLand σ oσ ms =
      Fstep-ord σ oσ .fst {x = Fbnd σ oσ .fst}
                          {y = pickStage ψ (LsetEnv σ oσ ms)}
        (Fbnd σ oσ .snd .snd ms)
        (bound2 (Fbnd σ oσ .fst) σ (Fbnd σ oσ .snd .fst) oσ .snd .snd .fst)
```
