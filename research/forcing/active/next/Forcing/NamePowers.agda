{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NamePowers {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.NameSeparations 𝒮 using ( Source; sourceAt )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.NameConstruction
import Forcing.Products
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

SubName : (B R z t s : S) → Ω♯ (ℓ-suc ℓ)
SubName B R z t s = ∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b s ⇒̃ Source B R z t a b

subNameAt : ∀ {n} → (B R z t s : Fin n) → Formula S n
subNameAt B R z t s = ∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc s))
  ⇒̇ sourceAt (suc (suc B)) (suc (suc R)) (suc (suc z)) (suc (suc t)) (suc zero) zero))

private
  i₀ i₁ i₂ i₃ i₄ : Fin 5
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))

  focus : Fin 1 → Term S 2
  focus zero = var (suc zero)

  focus-fits : (s p : S) → Fits focus (p ∷ s ∷ []) (s ∷ [])
  focus-fits s p zero = refl

subNameFormula : (B R z t : S) → Formula S 1
subNameFormula B R z t = unary (subNameAt i₄ i₃ i₂ i₁ i₀) (t ∷ z ∷ R ∷ B ∷ [])

sub-name-reading : (B R z t s : S)
  → ((s ∷ []) ⊨ subNameFormula B R z t) ≡ SubName B R z t s
sub-name-reading B R z t s = unary-reading (subNameAt i₄ i₃ i₂ i₁ i₀)
  (t ∷ z ∷ R ∷ B ∷ []) s

powerFormula : (B R z t K b : S) → Formula S 2
powerFormula B R z t K b = (var zero ≐ con b) ∧̇
  ((var (suc zero) ∈̇ con K) ∧̇ instantiate focus (subNameFormula B R z t))

power-reading : (B R z t K b s p : S)
  → ((p ∷ s ∷ []) ⊨ powerFormula B R z t K b)
    ≡ ((p ≈ˢ b) ∧̃ ((s ∈ˢ K) ∧̃ SubName B R z t s))
power-reading B R z t K b s p = cong ((p ≈ˢ b) ∧̃_)
  (cong ((s ∈ˢ K) ∧̃_) (instantiate-reading focus (subNameFormula B R z t)
    (p ∷ s ∷ []) (s ∷ []) (focus-fits s p) ∙ sub-name-reading B R z t s))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; name-comprehension; adjoin; adjoin-right; adjoin-support )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-reading )

  module AtParameters (B R z : S) where

    pool : S → S
    pool A = ℩ (power (Products.cartesian A B))

    poolSupport : S → S
    poolSupport A = Construction.adjoin A (pool A)

    pool-supported : (A : S) → ⟨ Support B A ⟩♯ → ⟨ Support B (poolSupport A) ⟩♯
    pool-supported A supported = Construction.adjoin-support A B (pool A) supported
      (λ s q hs hq → subst ⟨_⟩♯ (Products.cartesian-reading A B q)
        ((subst ⟨_⟩♯ (℩-spec (power (Products.cartesian A B)) s) hs) q hq))

    pool-member-name : (A : S) → ⟨ Support B A ⟩♯ → (s : S)
      → ⟨ s ∈ˢ pool A ⟩♯ → ⟨ Name B s ⟩♯
    pool-member-name A supported s member = ∣ poolSupport A ,
      Construction.adjoin-right A (pool A) s member , pool-supported A supported ∣¬¬

    pool-intro : (A s : S) → ((q : S) → ⟨ q ∈ˢ s ⟩♯ → ⟨ Product A B q ⟩♯)
      → ⟨ s ∈ˢ pool A ⟩♯
    pool-intro A s bounded = subst ⟨_⟩♯ (sym (℩-spec (power (Products.cartesian A B)) s))
      (λ q hq → subst ⟨_⟩♯ (sym (Products.cartesian-reading A B q)) (bounded q hq))

    powerRoot : (A t b : S) → S
    powerRoot A t b = Construction.comprehend (poolSupport A) B (powerFormula B R z t (pool A) b)

    power-root-name : (A t b : S) → ⟨ Support B A ⟩♯ → ⟨ Name B (powerRoot A t b) ⟩♯
    power-root-name A t b supported = Construction.name-comprehension
      (poolSupport A) B (powerFormula B R z t (pool A) b) (pool-supported A supported)

    power-root-entry : (A t b s p : S) → Entry s p (powerRoot A t b)
      ≡ ((s ∈ˢ poolSupport A) ∧̃ ((p ∈ˢ B) ∧̃ ((p ≈ˢ b) ∧̃ ((s ∈ˢ pool A) ∧̃ SubName B R z t s))))
    power-root-entry A t b s p = Construction.entry-reading
      (poolSupport A) B (powerFormula B R z t (pool A) b) s p
      ∙ cong ((s ∈ˢ poolSupport A) ∧̃_) (cong ((p ∈ˢ B) ∧̃_) (power-reading B R z t (pool A) b s p))
