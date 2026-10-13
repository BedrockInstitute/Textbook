{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckRelationName {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.GenericFunction 𝒮 using ( checkFormula; check-reading )
import Forcing.GenericFunction
import Forcing.CheckForcing
import Forcing.CheckRecursion
import Forcing.OrdinaryInduction
import Forcing.OrdinaryOperations
import Forcing.NameConstruction
import Forcing.NameFamilies
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  checkParameters : Fin 2 → Term S 3
  checkParameters zero = var (suc (suc zero))
  checkParameters (suc zero) = var zero

  bodyParameters : Fin 2 → Term S 3
  bodyParameters zero = var (suc zero)
  bodyParameters (suc zero) = var zero

  check-fits : (a p s : S) → Fits checkParameters (a ∷ p ∷ s ∷ []) (s ∷ a ∷ [])
  check-fits a p s zero = refl
  check-fits a p s (suc zero) = refl

  body-fits : (a p s : S) → Fits bodyParameters (a ∷ p ∷ s ∷ []) (p ∷ a ∷ [])
  body-fits a p s zero = refl
  body-fits a p s (suc zero) = refl

sourceFormula : S → S → Formula S 2 → Formula S 2
sourceFormula b A φ = ∃̇∈ (con A)
  (instantiate checkParameters (checkFormula b) ∧̇ instantiate bodyParameters φ)

Source : S → S → Formula S 2 → S → S → Ω♯ (ℓ-suc ℓ)
Source b A φ s p = ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ (Check b a s ∧̃ ((p ∷ a ∷ []) ⊨ φ))

source-reading : (b A : S) (φ : Formula S 2) (s p : S)
  → ((p ∷ s ∷ []) ⊨ sourceFormula b A φ) ≡ Source b A φ s p
source-reading b A φ s p = cong (λ P → ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ P a)
  (funExt (λ a → cong₂ _∧̃_
    (instantiate-reading checkParameters (checkFormula b) (a ∷ p ∷ s ∷ [])
      (s ∷ a ∷ []) (check-fits a p s) ∙ check-reading b s a)
    (instantiate-reading bodyParameters φ (a ∷ p ∷ s ∷ [])
      (p ∷ a ∷ []) (body-fits a p s))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Images = Forcing.GenericFunction.FromZFC 𝒮 model describes using ( module CheckImage )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( comprehend; entry-reading; member-product; name-bounded )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )
  module Checks = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( check; checked; check-name )

  module OnRelation (B b A : S) (hb : ⟨ b ∈ˢ B ⟩♯) (φ : Formula S 2) where

    private module Image = Images.CheckImage b A using ( image; image-names; image-reading )

    opaque
      name : S
      name = Construction.comprehend Image.image B (sourceFormula b A φ)

      name-valid : ⟨ Name B name ⟩♯
      name-valid = rec¬¬ (Name B name)
        (λ { (D , includes , supported) → Construction.name-bounded D B name supported
          (λ q hq → map¬¬ (λ { (s , hs , rest) → s , includes s hs , rest })
            (Construction.member-product Image.image B (sourceFormula b A φ) q hq)) })
        (Families.family-support B Image.image (Image.image-names B hb))

      entry-reading : (s p : S) → Entry s p name ≡ ((p ∈ˢ B) ∧̃ Source b A φ s p)
      entry-reading s p = Construction.entry-reading Image.image B (sourceFormula b A φ) s p
        ∙ cong (λ P → (s ∈ˢ Image.image) ∧̃ ((p ∈ˢ B) ∧̃ P)) (source-reading b A φ s p)
        ∙ Ω♯≡ snd (λ h → rec¬¬ (s ∈ˢ Image.image)
          (λ { (a , ha , checked , body) → subst ⟨_⟩♯ (sym (Image.image-reading s))
            ∣ a , ha , checked ∣¬¬ }) (snd h) , h)

    abstract
      entry-in : (a p : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ p ∈ˢ B ⟩♯
        → ⟨ (p ∷ a ∷ []) ⊨ φ ⟩♯ → ⟨ Entry (Checks.check b a) p name ⟩♯
      entry-in a p ha hp body = subst ⟨_⟩♯ (sym (entry-reading (Checks.check b a) p))
        (hp , ∣ a , ha , Checks.checked b a , body ∣¬¬)

      child-reading : (s p : S) → ⟨ Entry s p name ⟩♯
        → ⟨ ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃
          ((s ≈ˢ Checks.check b a) ∧̃ ((p ∷ a ∷ []) ⊨ φ)) ⟩♯
      child-reading s p entry = map¬¬
        (λ { (a , ha , checked , body) → a , ha , equality-realizes s (Checks.check b a)
          (Recursion.unique b a s (Checks.check b a) checked (Checks.checked b a)) , body })
        (snd (subst ⟨_⟩♯ (entry-reading s p) entry))
