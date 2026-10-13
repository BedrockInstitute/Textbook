{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K11.LWitness {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure )
open import FOL.Syntax using ( Formula; ∃̇_ )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; ∥_∥♯[_]; map♯; isSheafΣnull )
open import V.Description using ( stable-small )
open import V.Hierarchy {ℓ} using ( _∈_; trunc; isProp∈ᵗ; isSheafV♯ )
open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫≃ )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; Lset; Lset→isL; L≡; _⊨̃_; _⊨̄_ )
open import L.ExistentialReflection {ℓ} ds Ω♯r using ( SatEx; stable⊨; pickStage; pickStage-ord; pickWitness )
open import L.Choice.StageOrders {ℓ} Ω♯r using ( orderAt; Mem )
open import L.Choice.FiniteStageOrders {ℓ} Ω♯r using ( leastExistsˢ )
open import L.WellOrder.Base {ℓ} using ( IsLeast; extractLeast )
open import L.Model {ℓ} using ( agree )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )

open ZFStructure 𝒮̄ʟ using ( S )

module For {n : ℕ} (φ : Formula S (suc n)) (γ : Vec S n) where

  private
    α = pickStage φ γ
    oα = pickStage-ord φ γ

  Candidate : Type (ℓ-suc ℓ)
  Candidate = Mem (Lset α)

  element : Candidate → S
  element x = fst x , Lset→isL α oα (fst x) (snd x)

  predicate : Candidate → Ω♯⁺ ℓ
  predicate x = (element x ∷ γ) ⊨̃ φ

  nonempty : ⟨ SatEx φ γ ⟩♯ → ∥ Σ[ x ∶ Candidate ] ⟨ predicate x ⟩♯ ∥♯[ ℓ ]
  nonempty h = map♯ (λ { (x , hx , hφ) → (fst x , hx)
    , subst (λ y → ⟨ (y ∷ γ) ⊨̃ φ ⟩♯) (L≡ refl) hφ }) (pickWitness φ γ h)

  opaque
    least : ⟨ SatEx φ γ ⟩♯ → Σ[ x ∶ Candidate ] IsLeast (orderAt α oα) predicate x
    least h = extractLeast (orderAt α oα) (isSetΣSndProp trunc (λ x → isProp∈ᵗ x (Lset α)))
      (isSheafΣnull isSheafV♯ (λ x → (x ∈ Lset α) .fst) (λ x → (x ∈ Lset α) .snd)) predicate
      (leastExistsˢ (orderAt α oα) ⟪ Lset α ⟫≃ predicate
        (λ x → stable-small ds (predicate x .fst) (stable⊨ φ (element x ∷ γ))) (nonempty h))

  witness : ⟨ γ ⊨̄ ∃̇ φ ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨̄ φ ⟩♯
  witness h = element (fst selected) , agree ds Ω♯r φ (element (fst selected) ∷ γ) .fst (fst (snd selected))
    where
    selected = least (agree ds Ω♯r (∃̇ φ) γ .snd h)

  witness-independent : (h k : ⟨ γ ⊨̄ ∃̇ φ ⟩♯) → fst (witness h) ≡ fst (witness k)
  witness-independent h k = cong (λ t → fst (witness t)) (snd (fst (γ ⊨̄ ∃̇ φ)) h k)

select : ∀ {n} (φ : Formula S (suc n)) (γ : Vec S n)
  → ⟨ γ ⊨̄ ∃̇ φ ⟩♯ → Σ[ x ∶ S ] ⟨ (x ∷ γ) ⊨̄ φ ⟩♯
select φ γ = For.witness φ γ
