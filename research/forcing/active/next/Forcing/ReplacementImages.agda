{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ReplacementImages {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.ConditionOrder
import Forcing.FormulaCode
import Forcing.ReplacementBounds
import Forcing.SeparationForcing

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (collect : HasCollection) where

  private module Bounds = Forcing.ReplacementBounds.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )
  private module Separations = Forcing.SeparationForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      module Members = Bounds.AtOrder.WithConstants B R z order K ι constants using ( Named; module AtFormula; module Inference )
      private module Separation = Separations.AtOrder.WithConstants B R z order K ι constants using ( separation-member; module Separation )
      private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι using ( forces-rename )
      module Inference = Members.Inference using ( existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Members public using ( Named )
      open Compiled using ( Forces )

      imageMap : ∀ {n} → Fin (2 + n) → Fin (3 + n)
      imageMap zero = suc zero
      imageMap (suc zero) = zero
      imageMap (suc (suc i)) = suc (suc (suc i))

      body : ∀ {n} → Formula K (2 + n) → Formula K (3 + n)
      body φ = (var zero ∈̇ var (suc (suc zero))) ∧̇ renameFo imageMap φ

      imageFormula : ∀ {n} → Formula K (2 + n) → Formula K (2 + n)
      imageFormula φ = ∃̇ body φ

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) (named : Named η) where

        module Actual = Members.AtFormula φ η named using ( BoundedImage; Functional; Image; image-bound )
        open Actual public using ( Functional; Image )

        private
          named-t : (t : S) → ⟨ Name B t ⟩♯ → Named (t ∷ η)
          named-t t ht zero = ht
          named-t t ht (suc i) = named i

          body-reading : (x y t p : S)
            → Forces (body φ) (x ∷ y ∷ t ∷ η) p
              ≡ (MemForce B R z p x t ∧̃ Forces φ (y ∷ x ∷ η) p)
          body-reading x y t p =
            Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc zero))) (renameFo imageMap φ) (x ∷ y ∷ t ∷ η) p
            ∙ cong₂ _∧̃_
             (Compiled.mem-reading (var zero) (var (suc (suc zero))) (x ∷ y ∷ t ∷ η) p)
             (Renaming.forces-rename imageMap φ (x ∷ y ∷ t ∷ η) (y ∷ x ∷ η)
               (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p)

        image-reading : (nr : NullResizing ℓ) (t y p : S)
          → Forces (imageFormula φ) (y ∷ t ∷ η) p ≡ Image t y p
        image-reading nr t y p = Ω♯⁺≡
          (λ forced q hq → map♯ (λ { (r , hr , found) → r , hr , map♯
            (λ { (x , hx , piece) → x , hx , subst ⟨_⟩♯ (body-reading x y t r) piece }) found })
            (Inference.existential-density nr (body φ) (y ∷ t ∷ η) p forced q hq))
          (λ image → Inference.existential-from-density (body φ) (y ∷ t ∷ η) p
            (λ q hq → map♯ (λ { (r , hr , found) → r , hr , map♯
              (λ { (x , hx , piece) → x , hx , subst ⟨_⟩♯ (sym (body-reading x y t r)) piece }) found }) (image q hq)))

        ImageSet : (t s b : S) → Ω♯⁺ ℓ
        ImageSet t s b = ∀̃[ p ∶ S ] Below B R z p b ⇒̃
          (∀̃[ y ∶ S ] Name B y ⇒̃
            ((MemForce B R z p y s ⇒̃ Image t y p) ∧̃ (Image t y p ⇒̃ MemForce B R z p y s)))

        private
          separate-image : (nr : NullResizing ℓ) (t C b : S) → ⟨ Name B t ⟩♯ → ⟨ Name B C ⟩♯
            → ⟨ Actual.BoundedImage t C b ⟩♯
            → (D : S) → ⟨ C ∈ˢ D ⟩♯ → ⟨ Support B D ⟩♯
            → Σ[ s ∶ S ] ⟨ Name B s ∧̃ ImageSet t s b ⟩♯
          separate-image nr t C b ht hC bounded D hCD supported = s ,
            Separation.Separation.separation-root-name D C (imageFormula φ) (t ∷ η) supported ,
            λ p hp y hy →
              (λ member → snd (subst ⟨_⟩♯ (reading p hp y hy) member)) ,
              (λ image → subst ⟨_⟩♯ (sym (reading p hp y hy)) (bounded p hp y hy image , image))
            where
            s : S
            s = Separation.Separation.separationRoot D C (imageFormula φ) (t ∷ η)
            reading : (p : S) → ⟨ Below B R z p b ⟩♯
              → (y : S) → ⟨ Name B y ⟩♯
              → MemForce B R z p y s ≡ (MemForce B R z p y C ∧̃ Image t y p)
            reading p hp y hy = Separation.separation-member D C (imageFormula φ) (t ∷ η)
              (named-t t ht) supported hCD p y (fst hp , fst (snd hp)) hy hC
              ∙ cong (MemForce B R z p y C ∧̃_) (image-reading nr t y p)

        abstract
          image-name : (nr : NullResizing ℓ) (t b : S) → ⟨ Name B t ⟩♯ → ⟨ Positive B z b ⟩♯
            → ⟨ Functional b ⟩♯ → ⟨ ∃̃[ s ∶ S ] Name B s ∧̃ ImageSet t s b ⟩♯
          image-name nr t b ht positive functional = recΩ (∃̃[ s ∶ S ] Name B s ∧̃ ImageSet t s b)
            (λ { (C , hC , bounded) → map♯
              (λ { (D , hCD , supported) → separate-image nr t C b ht hC bounded D hCD supported }) hC })
            (Actual.image-bound nr t b ht positive functional)
