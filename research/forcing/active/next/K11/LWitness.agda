{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LWitness {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Syntax using ( Formula )
open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; isSheafΣnull )
open import V.Hierarchy {ℓ} using ( _∈_; trunc; isProp∈ᵗ; isSheafV♯ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; Lset; Lset→isL; L≡; _⊨̄_ )
open import L.ExistentialReflection {ℓ} ds Ω♯r using ( SatEx; pickStage; pickStage-ord; pickWitness )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( orderAt; Mem )
open import L.WellOrder.Base {ℓ} using ( module Least )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )
open import Forcing.Stable using ( ¬¬♯; map¬¬ )

open ZFStructure 𝒮̄ʟ using ( S )

module For {n : ℕ} (φ : Formula S (suc n)) (γ : Vec S n) where

  private
    α = pickStage φ γ
    oα = pickStage-ord φ γ

  Candidate : Type (ℓ-suc ℓ)
  Candidate = Mem (Lset α)

  element : Candidate → S
  element x = fst x , Lset→isL α oα (fst x) (snd x)

  predicate : Candidate → Ω♯ (ℓ-suc ℓ)
  predicate x = (element x ∷ γ) ⊨̄ φ

  private module Search = Least (orderAt α oα) (isSetΣSndProp trunc (λ x → isProp∈ᵗ x (Lset α))) (isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset α) .fst) (λ x → (x ∈ Lset α) .snd)) using ( leastOf )

  nonempty : ⟨ SatEx φ γ ⟩♯ → ⟨ ¬¬♯ (Σ[ x ∶ Candidate ] ⟨ predicate x ⟩♯) ⟩♯
  nonempty h = map¬¬ (λ { (x , hx , hφ) → (fst x , hx)
    , subst (λ y → ⟨ (y ∷ γ) ⊨̄ φ ⟩♯) (L≡ refl) hφ }) (pickWitness φ γ h)

  witness : ⟨ SatEx φ γ ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨̄ φ ⟩♯
  witness h = element (fst selected) , fst (snd selected)
    where
    selected = Search.leastOf predicate (nonempty h)

  witness-independent : (h k : ⟨ SatEx φ γ ⟩♯) → fst (witness h) ≡ fst (witness k)
  witness-independent h k = cong (λ t → fst (witness t)) (snd (fst (SatEx φ γ)) h k)

select : ∀ {n} (φ : Formula S (suc n)) (γ : Vec S n)
  → ⟨ SatEx φ γ ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨̄ φ ⟩♯
select φ γ = For.witness φ γ
