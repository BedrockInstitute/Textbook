{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.SeparationSchema {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AxiomSyntax using ( iff; unaryUnderTwo; separationCore; close )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.ConditionOrder
import Forcing.AtomicSyntax
import Forcing.FormulaInference
import Forcing.SeparationForcing
import Forcing.FormulaCode
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Separations = Forcing.SeparationForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Members = Separations.AtOrder.WithConstants B R z order K ι constants using ( separation-member; module Formulas; module Separation )
      private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι using ( forces-rename )
      module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order K ι using ( existential-density; existential-from-density; implication-intro; module Compiled )
      open Inference.Compiled using ( Forces )
      open Members.Formulas using ( Named )
      open Members.Separation using ( separationRoot; separation-root-name )

      memberBody : ∀ {n} → Formula K (3 + n)
      memberBody = var zero ∈̇ var (suc zero)

      rightBody : ∀ {n} → Formula K (suc n) → Formula K (3 + n)
      rightBody φ = (var zero ∈̇ var (suc (suc zero))) ∧̇ renameFo unaryUnderTwo φ

      allBody : ∀ {n} → Formula K (suc n) → Formula K (2 + n)
      allBody φ = ∀̇ (iff memberBody (rightBody φ))

      core : ∀ {n} → Formula K (suc n) → Formula K n
      core φ = ∀̇ (∃̇ allBody φ)

      private
        environment : ∀ {n} → (A t : S) → Formula K (suc n) → Vec S n → S → Vec S (3 + n)
        environment A t φ γ x = x ∷ separationRoot A t φ γ ∷ t ∷ γ

        opaque
         unfolding Forces
         right-reading : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) (x p : S)
           → Forces (rightBody φ) (environment A t φ γ x) p
             ≡ (Forcing.AtomicSyntax.MemForce 𝒮 B R z p x t ∧̃ Forces φ (x ∷ γ) p)
         right-reading {n} A t φ γ x p = cong₂ _∧̃_
           (Inference.Compiled.mem-reading (var zero) (var (suc (suc zero))) (environment A t φ γ x) p)
           (Renaming.forces-rename unaryUnderTwo φ (environment A t φ γ x) (x ∷ γ) fit p)
           where
           fit : (i : Fin (suc n)) → lookup (unaryUnderTwo i) (environment A t φ γ x) ≡ lookup i (x ∷ γ)
           fit zero = refl
           fit (suc i) = refl

        body-reading : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → (x p : S)
          → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Positive B z p ⟩♯
          → Forces memberBody (environment A t φ γ x) p ≡ Forces (rightBody φ) (environment A t φ γ x) p
        body-reading A t φ γ named supported htA x p hx ht positive =
          Inference.Compiled.mem-reading (var zero) (var (suc zero)) (environment A t φ γ x) p
          ∙ Members.separation-member A t φ γ named supported htA p x positive hx ht
          ∙ sym (right-reading A t φ γ x p)

        all-forcing : ∀ {n} (A t : S) (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B t ⟩♯ → (p : S)
          → ⟨ Forces (allBody φ) (separationRoot A t φ γ ∷ t ∷ γ) p ⟩♯
        all-forcing A t φ γ named supported htA ht p = subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading (iff memberBody (rightBody φ))
            (separationRoot A t φ γ ∷ t ∷ γ) p))
          (λ x hx → subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading
              (memberBody ⇒̇ rightBody φ) (rightBody φ ⇒̇ memberBody) (environment A t φ γ x) p))
            (Inference.implication-intro memberBody (rightBody φ) (environment A t φ γ x) p
              (λ q hq → subst ⟨_⟩♯ (body-reading A t φ γ named supported htA x q hx ht (fst hq , fst (snd hq)))) ,
            Inference.implication-intro (rightBody φ) memberBody (environment A t φ γ x) p
              (λ q hq → subst ⟨_⟩♯ (sym (body-reading A t φ γ named supported htA x q hx ht (fst hq , fst (snd hq)))))))

      abstract
        separation-forcing : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ
          → (p : S) → ⟨ Forces (core φ) γ p ⟩♯
        separation-forcing φ γ named p = subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading (∃̇ allBody φ) γ p))
          (λ t ht → rec¬¬ (Forces (∃̇ allBody φ) (t ∷ γ) p)
            (λ { (A , htA , supported) → Inference.existential-from-density (allBody φ) (t ∷ γ) p
              (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
                ∣ separationRoot A t φ γ , separation-root-name A t φ γ supported ,
                  all-forcing A t φ γ named supported htA ht q ∣¬¬ ∣¬¬) }) ht)

    module Pure where

      private module General = WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( separation-forcing; module Inference )
      open General.Inference.Compiled using ( Forces )
      Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
      Named γ = ∀ i → ⟨ Name B (lookup i γ) ⟩♯

      private
        named∷ : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        named∷ γ named x hx zero = hx
        named∷ γ named x hx (suc i) = named i

        close-forcing : ∀ {n} (φ : Formula ⊥₀ n) (p : S)
          → ((γ : Vec S n) → Named γ → ⟨ Forces φ γ p ⟩♯)
          → ⟨ Forces (close φ) [] p ⟩♯
        close-forcing {zero} φ p every = every [] (λ ())
        close-forcing {suc n} φ p every = close-forcing {n} (∀̇ φ) p
          (λ γ named → subst ⟨_⟩♯ (sym (General.Inference.Compiled.universal-reading φ γ p))
            (λ x hx → every (x ∷ γ) (named∷ γ named x hx)))

      abstract
        separation-schema-forcing : ∀ {n} (φ : Formula ⊥₀ (suc n)) (p : S)
          → ⟨ Forces (close (separationCore φ)) [] p ⟩♯
        separation-schema-forcing φ p = close-forcing (separationCore φ) p
          (λ γ named → General.separation-forcing φ γ named p)
