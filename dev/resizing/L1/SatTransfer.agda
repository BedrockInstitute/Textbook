{-# OPTIONS --cubical --safe #-}
-- Bedrock's L.GCH.SkolemHull.SatTransfer.Along.agree as an instance of the
-- elementarity theorem (Tarski–Vaught ⇒ every formula is preserved).
--
-- The statement below has exactly the hypotheses and conclusion of
-- SatTransfer.Along, generalized from 𝒮ᵥ to any ZFStructureₕ ℓ.
-- Differences from Bedrock's proof:
--   * the constants of the target are read through g (ι = g), so only the
--     final translation mentions mapFo;
--   * LEM is used only to make the hProp fibres Boolean, which turns the ∀
--     case into the ∃ case at the negation (∀-from-∃).
-- In Ω¬¬ fibres that Boolean step needs no LEM.
module L1.SatTransfer where

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; _↾_ )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
import FOL.Semantics

open import L1.Hyperdoctrine
open import L1.Semantic
open import L1.Abs0 using ( hPropTV; module Native )

private variable ℓ : Level

hProp-classical : (S : Type ℓ) → LEM ℓ → TruthValues.isClassical (hPropTV S)
hProp-classical S lem a with lem a
... | yes p = ∣ inl p ∣₁
... | no np = ∣ inr (λ p → ⊥₀-rec (np p)) ∣₁

module SatTransfer (𝒮 : ZFStructureₕ ℓ) (lem : LEM ℓ) (MA MB : ZFStructure.S 𝒮 → hProp ℓ) where
  open ZFStructure 𝒮

  SA SB : Type ℓ
  SA = Σ[ x ∶ S ] ⟨ MA x ⟩
  SB = Σ[ x ∶ S ] ⟨ MB x ⟩

  module SemA = FOL.Semantics (𝒮 ↾ MA)
  module SemB = FOL.Semantics (𝒮 ↾ MB)
  open SemA.At SA (λ a → a) renaming ( _⊨_ to _⊨ᴬ_ )
  open SemB.At SB (λ b → b) renaming ( _⊨_ to _⊨ᴮ_ )

  Agree : (SA → SB) → Type (ℓ-suc ℓ)
  Agree g = (n : ℕ) (φ : Formula SA n) (δ : Vec SA n)
          → (δ ⊨ᴬ φ) ≡ (map g δ ⊨ᴮ mapFo g φ)

  Witness : (SA → SB) → Type ℓ
  Witness g = (n : ℕ) (φ : Formula SA (suc n)) (δ : Vec SA n)
            → ⟨ map g δ ⊨ᴮ mapFo g (∃̇ φ) ⟩
            → ∥ Σ[ q ∶ SA ] ⟨ (g q ∷ map g δ) ⊨ᴮ mapFo g φ ⟩ ∥₁

  module Along (g : SA → SB)
    (at∈ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n)
         → (δ ⊨ᴬ (t ∈̇ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ∈̇ u)))
    (at≐ : (n : ℕ) (t u : Term SA n) (δ : Vec SA n)
         → (δ ⊨ᴬ (t ≐ u)) ≡ (map g δ ⊨ᴮ mapFo g (t ≐ u)))
    (wit : Witness g) where

    module NA = Native (𝒮 ↾ MA) {K = SA} (λ a → a)
    module NB = Native (𝒮 ↾ MB) {K = SA} g
    module SA' = NA.Sem
    module SB' = NB.Sem
    module BB = SemB.At SB (λ b → b)

    HA HB : Hyperdoctrine SA (ℓ-suc ℓ) ℓ
    HA = SA'.hyperdoctrine
    HB = SB'.hyperdoctrine
    private
      module HA = Hyperdoctrine HA
      module HB = Hyperdoctrine HB

    -- environments as vectors
    vecOf : ∀ {n} {A : Type ℓ} → (Fin n → A) → Vec A n
    vecOf {zero} ρ = []
    vecOf {suc n} ρ = ρ zero ∷ vecOf (λ i → ρ (suc i))

    look-vecOf : ∀ {n} {A : Type ℓ} (ρ : Fin n → A) → (λ i → lookup i (vecOf ρ)) ≡ ρ
    look-vecOf {zero} ρ = funExt λ ()
    look-vecOf {suc n} ρ = funExt λ { zero → refl ; (suc i) → funExt⁻' (look-vecOf (λ i → ρ (suc i))) i }
      where funExt⁻' : ∀ {B : Type ℓ} {m} {f h : Fin m → B} → f ≡ h → (i : Fin m) → f i ≡ h i
            funExt⁻' p i = cong (λ k → k i) p

    vecOf-map : ∀ {n} (ρ : Fin n → SA) → vecOf (λ i → g (ρ i)) ≡ map g (vecOf ρ)
    vecOf-map {zero} ρ = refl
    vecOf-map {suc n} ρ = cong (g (ρ zero) ∷_) (vecOf-map (λ i → ρ (suc i)))

    look-map : ∀ {n} (γ : Vec SA n) → (λ i → g (lookup i γ)) ≡ SB'.look (map g γ)
    look-map γ = funExt λ i → go i γ
      where
      go : ∀ {n} (i : Fin n) (γ : Vec SA n) → g (lookup i γ) ≡ lookup i (map g γ)
      go zero (x ∷ γ) = refl
      go (suc i) (x ∷ γ) = go i γ

    -- the target semantics with constants read through g is Bedrock's
    -- semantics of the mapped formula
    mapped : ∀ {n} (φ : Formula SA n) (γ : Vec SB n) → (γ SB'.⊨ᵥ φ) ≡ (γ ⊨ᴮ mapFo g φ)
    mapped (t ∈̇ u) γ = cong₂ (λ a b → a .fst ∈ˢ b .fst) (tm t γ) (tm u γ)
      where tm : ∀ {n} (t : Term SA n) (γ : Vec SB n) → SB'.⟦ t ⟧ᵥ γ ≡ BB.⟦ mapTm g t ⟧ γ
            tm (con c) γ = refl
            tm (var i) γ = refl
    mapped (t ≐ u) γ = cong₂ (λ a b → a .fst ≈ˢ b .fst) (tm t γ) (tm u γ)
      where tm : ∀ {n} (t : Term SA n) (γ : Vec SB n) → SB'.⟦ t ⟧ᵥ γ ≡ BB.⟦ mapTm g t ⟧ γ
            tm (con c) γ = refl
            tm (var i) γ = refl
    mapped (φ ∧̇ ψ) γ = cong₂ _⊓_ (mapped φ γ) (mapped ψ γ)
    mapped (φ ∨̇ ψ) γ = cong₂ _⊔_ (mapped φ γ) (mapped ψ γ)
    mapped (φ ⇒̇ ψ) γ = cong₂ _⇒_ (mapped φ γ) (mapped ψ γ)
    mapped ⊥̇ γ = refl
    mapped (∃̇ φ) γ = cong (λ f → ∃[ x ∶ SB ] f x) (funExt λ x → mapped φ (x ∷ γ))
    mapped (∀̇ φ) γ = cong (λ f → ∀[ x ∶ SB ] f x) (funExt λ x → mapped φ (x ∷ γ))
    mapped (∀̇∈ t φ) γ = cong (λ f → ∀[ x ∶ SB ] f x) (funExt λ x →
      cong₂ _⇒_ (cong (λ s → x .fst ∈ˢ s .fst) (tm t γ)) (mapped φ (x ∷ γ)))
      where tm : ∀ {n} (t : Term SA n) (γ : Vec SB n) → SB'.⟦ t ⟧ᵥ γ ≡ BB.⟦ mapTm g t ⟧ γ
            tm (con c) γ = refl
            tm (var i) γ = refl
    mapped (∃̇∈ t φ) γ = cong (λ f → ∃[ x ∶ SB ] f x) (funExt λ x →
      cong₂ _⊓_ (cong (λ s → x .fst ∈ˢ s .fst) (tm t γ)) (mapped φ (x ∷ γ)))
      where tm : ∀ {n} (t : Term SA n) (γ : Vec SB n) → SB'.⟦ t ⟧ᵥ γ ≡ BB.⟦ mapTm g t ⟧ γ
            tm (con c) γ = refl
            tm (var i) γ = refl

    toB : ∀ {n} (φ : Formula SA n) (ρ : Fin n → SB) → HB.⟦ φ ⟧ ρ ≡ (vecOf ρ ⊨ᴮ mapFo g φ)
    toB φ ρ = cong HB.⟦ φ ⟧ (sym (look-vecOf ρ)) ∙ SB'.agree φ (vecOf ρ) ∙ mapped φ (vecOf ρ)

    -- pulling back along g
    pull : Morphism HB HA
    pull = record
      { f = λ p δ → p (λ i → g (δ i))
      ; f-[] = λ a σ → funExt λ δ → cong a (funExt λ i → tm-g (σ i) δ)
      ; f-⊤ = refl ; f-⊥ = refl
      ; f-∧ = λ a b → refl ; f-∨ = λ a b → refl ; f-⇒ = λ a b → refl
      ; f-mem = funExt λ ρ → sym (at∈ 2 (var zero) (var (suc zero)) (ρ zero ∷ ρ (suc zero) ∷ []))
      ; f-eq = funExt λ ρ → sym (at≐ 2 (var zero) (var (suc zero)) (ρ zero ∷ ρ (suc zero) ∷ []))
      }
      where tm-g : ∀ {n} (t : Term SA n) (δ : Fin n → SA) → SB'.⟦ t ⟧ₜ (λ i → g (δ i)) ≡ g (SA'.⟦ t ⟧ₜ δ)
            tm-g (con c) δ = refl
            tm-g (var i) δ = refl

    open Morphism pull using ( TarskiVaught; module Elementary )

    -- Witness is the Tarski–Vaught condition.
    tarski-vaught : TarskiVaught
    tarski-vaught {n} ψ = funExt λ δ → ⇔toPath (fwd δ) (bwd δ)
      where
      P = HB.⟦ ψ ⟧
      cons-g : (q : SA) (δ : Fin n → SA)
             → (λ i → g (SA'.cons q δ i)) ≡ SB'.cons (g q) (λ i → g (δ i))
      cons-g q δ = funExt λ { zero → refl ; (suc i) → refl }
      fwd : (δ : Fin n → SA) → ⟨ HB.∃ᴴ P (λ i → g (δ i)) ⟩ → ⟨ HA.∃ᴴ (λ ρ → P (λ i → g (ρ i))) δ ⟩
      fwd δ h = map₁ (λ (q , hq) → q ,
          subst (λ v → ⟨ P v ⟩) (sym (cons-g q δ))
            (subst ⟨_⟩ (sym (toB ψ (SB'.cons (g q) (λ i → g (δ i)))))
              (subst (λ v → ⟨ (g q ∷ v) ⊨ᴮ mapFo g ψ ⟩) (sym (vecOf-map δ)) hq)))
        (wit n ψ (vecOf δ)
          (map₁ (λ (y , hy) → y , subst (λ v → ⟨ (y ∷ v) ⊨ᴮ mapFo g ψ ⟩) (vecOf-map δ)
                                    (subst ⟨_⟩ (toB ψ (SB'.cons y (λ i → g (δ i)))) hy)) h))
      bwd : (δ : Fin n → SA) → ⟨ HA.∃ᴴ (λ ρ → P (λ i → g (ρ i))) δ ⟩ → ⟨ HB.∃ᴴ P (λ i → g (δ i)) ⟩
      bwd δ = map₁ λ (q , hq) → g q , subst (λ v → ⟨ P v ⟩) (cons-g q δ) hq

    classicalA : HA.isBoolean
    classicalA = SA'.boolean (hProp-classical SA lem)
    classicalB : HB.isBoolean
    classicalB = SB'.boolean (hProp-classical SB lem)

    open Elementary classicalB classicalA tarski-vaught using ( elementary )

    agree : Agree g
    agree n φ δ =
      sym (NA.correct φ δ)
      ∙ sym (cong (λ h → h (SA'.look δ)) (elementary φ))
      ∙ cong HB.⟦ φ ⟧ (look-map δ)
      ∙ SB'.agree φ (map g δ) ∙ mapped φ (map g δ)
