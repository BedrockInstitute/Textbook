{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.ReplacementSchema {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AxiomSyntax using ( iff; firstOutput; secondOutput; imageBody; replacementCore; close )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.ConditionOrder
import Forcing.FormulaRegularity
import Forcing.FormulaRenaming
import Forcing.ReplacementImages
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (collect : HasCollection) where

  private module Images = Forcing.ReplacementImages.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Members = Images.AtOrder.WithConstants B R z order K ι constants using ( Named; module AtFormula; module Inference )
      private module Renaming = Forcing.FormulaRenaming.AtParameters.WithConstants 𝒮 B R z K ι using ( forces-rename )
      private module Formulas = Regularity.AtOrder.WithConstants B R z order K ι constants using ( regular )
      module Inference = Members.Inference using ( existential-density; existential-from-density; implication-elim; implication-intro; module Clauses; module Compiled )
      module Compiled = Inference.Compiled
      open Members public using ( Named )
      open Compiled using ( Forces )
      private module Logic = Regularity.AtOrder.Logic B R z order using ( module Regular )

      private
        push-named : ∀ {m} (γ : Vec S m) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        witness-intro : ∀ {m} (ψ : Formula K (suc m)) (γ : Vec S m) → Named γ
          → (p : S) → ⟨ p ∈ˢ B ⟩ → (v : S) → ⟨ Name B v ⟩ → ⟨ Forces ψ (v ∷ γ) p ⟩
          → ⟨ Forces (∃̇ ψ) γ p ⟩
        witness-intro ψ γ named p hp v hv body = Inference.existential-from-density ψ γ p
          (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
            ∣ v , hv , Logic.Regular.lower (Formulas.regular ψ (v ∷ γ) (push-named γ named v hv))
              p q hp hq body ∣₁ ∣₁)

      equalityBody : ∀ {n} → Formula K (3 + n)
      equalityBody = var (suc zero) ≐ var zero

      comparisonBody : ∀ {n} → Formula K (2 + n) → Formula K (3 + n)
      comparisonBody φ = renameFo firstOutput φ ∧̇ renameFo secondOutput φ

      functionalBody : ∀ {n} → Formula K (2 + n) → Formula K n
      functionalBody φ = ∀̇ (∀̇ (∀̇ (comparisonBody φ ⇒̇ equalityBody)))

      memberBody : ∀ {n} → Formula K (3 + n)
      memberBody = var zero ∈̇ var (suc zero)

      resultBody : ∀ {n} → Formula K (2 + n) → Formula K (3 + n)
      resultBody φ = ∃̇∈ (var (suc (suc zero))) (renameFo imageBody φ)

      allBody : ∀ {n} → Formula K (2 + n) → Formula K (2 + n)
      allBody φ = ∀̇ (iff memberBody (resultBody φ))

      outputBody : ∀ {n} → Formula K (2 + n) → Formula K n
      outputBody φ = ∀̇ (∃̇ allBody φ)

      core : ∀ {n} → Formula K (2 + n) → Formula K n
      core φ = functionalBody φ ⇒̇ outputBody φ

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) (named : Named η) where

        private module Actual = Members.AtFormula φ η named using ( Functional; Image; ImageSet; image-name )

        private
          named-three : (x y v : S) → ⟨ Name B x ⟩ → ⟨ Name B y ⟩ → ⟨ Name B v ⟩
            → Named (v ∷ y ∷ x ∷ η)
          named-three x y v hx hy hv zero = hv
          named-three x y v hx hy hv (suc zero) = hy
          named-three x y v hx hy hv (suc (suc zero)) = hx
          named-three x y v hx hy hv (suc (suc (suc i))) = named i

          comparison-reading : (x y v p : S)
            → Forces (comparisonBody φ) (v ∷ y ∷ x ∷ η) p
              ≡ (Forces φ (y ∷ x ∷ η) p ⊓ Forces φ (v ∷ x ∷ η) p)
          comparison-reading x y v p =
            Inference.Clauses.conjunction-reading (renameFo firstOutput φ) (renameFo secondOutput φ) (v ∷ y ∷ x ∷ η) p
            ∙ cong₂ _⊓_
              (Renaming.forces-rename firstOutput φ (v ∷ y ∷ x ∷ η) (y ∷ x ∷ η)
                (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p)
              (Renaming.forces-rename secondOutput φ (v ∷ y ∷ x ∷ η) (v ∷ x ∷ η)
                (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p)

          functional-reading : (lem : LEM ℓ) (b : S) → ⟨ Positive B z b ⟩
            → ⟨ Forces (functionalBody φ) η b ⟩ → ⟨ Actual.Functional b ⟩
          functional-reading lem b positive forced p hp x hx y hy v hv left right =
            subst ⟨_⟩ (Compiled.eq-reading (var (suc zero)) (var zero) (v ∷ y ∷ x ∷ η) p)
              (Inference.implication-elim lem (comparisonBody φ) equalityBody (v ∷ y ∷ x ∷ η)
                (Formulas.regular (comparisonBody φ) (v ∷ y ∷ x ∷ η) (named-three x y v hx hy hv))
                (Formulas.regular equalityBody (v ∷ y ∷ x ∷ η) (named-three x y v hx hy hv))
                p (fst hp , fst (snd hp)) implication
                (subst ⟨_⟩ (sym (comparison-reading x y v p)) (left , right)))
            where
            at-p : ⟨ Forces (functionalBody φ) η p ⟩
            at-p = Logic.Regular.lower (Formulas.regular (functionalBody φ) η named) b p (fst positive) hp forced
            first : ⟨ Forces (∀̇ (∀̇ (comparisonBody φ ⇒̇ equalityBody))) (x ∷ η) p ⟩
            first = subst ⟨_⟩ (Inference.Clauses.universal-reading
              (∀̇ (∀̇ (comparisonBody φ ⇒̇ equalityBody))) η p) at-p x hx
            second : ⟨ Forces (∀̇ (comparisonBody φ ⇒̇ equalityBody)) (y ∷ x ∷ η) p ⟩
            second = subst ⟨_⟩ (Inference.Clauses.universal-reading
              (∀̇ (comparisonBody φ ⇒̇ equalityBody)) (x ∷ η) p) first y hy
            implication : ⟨ Forces (comparisonBody φ ⇒̇ equalityBody) (v ∷ y ∷ x ∷ η) p ⟩
            implication = subst ⟨_⟩ (Inference.Clauses.universal-reading
              (comparisonBody φ ⇒̇ equalityBody) (y ∷ x ∷ η) p) second v hv

          resultWitness : Formula K (4 + n)
          resultWitness = (var zero ∈̇ var (suc (suc (suc zero)))) ∧̇ renameFo imageBody φ

          result-witness-reading : (x y s t p : S)
            → Forces resultWitness (x ∷ y ∷ s ∷ t ∷ η) p
              ≡ (MemForce B R z p x t ⊓ Forces φ (y ∷ x ∷ η) p)
          result-witness-reading x y s t p =
            Inference.Clauses.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (renameFo imageBody φ)
              (x ∷ y ∷ s ∷ t ∷ η) p
            ∙ cong₂ _⊓_
              (Compiled.mem-reading (var zero) (var (suc (suc (suc zero)))) (x ∷ y ∷ s ∷ t ∷ η) p)
              (Renaming.forces-rename imageBody φ (x ∷ y ∷ s ∷ t ∷ η) (y ∷ x ∷ η)
                (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p)

          result-reading : (lem : LEM ℓ) (y s t p : S)
            → Forces (resultBody φ) (y ∷ s ∷ t ∷ η) p ≡ Actual.Image t y p
          result-reading lem y s t p =
            Inference.Clauses.bounded-existential-reading (var (suc (suc zero))) (renameFo imageBody φ) (y ∷ s ∷ t ∷ η) p
            ∙ ⇔toPath
              (λ forced q hq → map₁ (λ { (r , hr , found) → r , hr , map₁
                (λ { (x , hx , piece) → x , hx , subst ⟨_⟩ (result-witness-reading x y s t r) piece }) found })
                (Inference.existential-density lem resultWitness (y ∷ s ∷ t ∷ η) p forced q hq))
              (λ image → Inference.existential-from-density resultWitness (y ∷ s ∷ t ∷ η) p
                (λ q hq → map₁ (λ { (r , hr , found) → r , hr , map₁
                  (λ { (x , hx , piece) → x , hx , subst ⟨_⟩ (sym (result-witness-reading x y s t r)) piece }) found }) (image q hq)))

          all-forcing : (lem : LEM ℓ) (t s b : S) → ⟨ Actual.ImageSet t s b ⟩
            → ⟨ Forces (allBody φ) (s ∷ t ∷ η) b ⟩
          all-forcing lem t s b image = subst ⟨_⟩
            (sym (Inference.Clauses.universal-reading (iff memberBody (resultBody φ)) (s ∷ t ∷ η) b))
            (λ y hy → subst ⟨_⟩ (sym (Inference.Clauses.conjunction-reading
                (memberBody ⇒̇ resultBody φ) (resultBody φ ⇒̇ memberBody) (y ∷ s ∷ t ∷ η) b))
              (Inference.implication-intro memberBody (resultBody φ) (y ∷ s ∷ t ∷ η) b
                (λ p hp member → subst ⟨_⟩ (sym (result-reading lem y s t p))
                  (fst (image p hp y hy) (subst ⟨_⟩
                    (Compiled.mem-reading (var zero) (var (suc zero)) (y ∷ s ∷ t ∷ η) p) member))) ,
              Inference.implication-intro (resultBody φ) memberBody (y ∷ s ∷ t ∷ η) b
                (λ p hp exists → subst ⟨_⟩
                  (sym (Compiled.mem-reading (var zero) (var (suc zero)) (y ∷ s ∷ t ∷ η) p))
                  (snd (image p hp y hy) (subst ⟨_⟩ (result-reading lem y s t p) exists)))))

          output-forcing : (lem : LEM ℓ) (b : S) → ⟨ Positive B z b ⟩
            → ⟨ Actual.Functional b ⟩ → ⟨ Forces (outputBody φ) η b ⟩
          output-forcing lem b positive functional = subst ⟨_⟩
            (sym (Inference.Clauses.universal-reading (∃̇ allBody φ) η b))
            (λ t ht → rec₁ ⟨ Forces (∃̇ allBody φ) (t ∷ η) b ⟩isProp
              (λ { (s , hs , image) → witness-intro (allBody φ) (t ∷ η) (push-named η named t ht)
                b (fst positive) s hs (all-forcing lem t s b image) })
              (Actual.image-name lem t b ht positive functional))

        abstract
          replacement-forcing : (lem : LEM ℓ) (p : S) → ⟨ Forces (core φ) η p ⟩
          replacement-forcing lem p = Inference.implication-intro (functionalBody φ) (outputBody φ) η p
            (λ q hq forced → output-forcing lem q (fst hq , fst (snd hq))
              (functional-reading lem q (fst hq , fst (snd hq)) forced))

    module Pure where

      private module General = WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( Named; module AtFormula; module Inference )
      open General.Inference.Compiled using ( Forces )
      open General using ( Named )

      private
        named∷ : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        named∷ γ named x hx zero = hx
        named∷ γ named x hx (suc i) = named i

        close-forcing : ∀ {n} (φ : Formula ⊥₀ n) (p : S)
          → ((γ : Vec S n) → Named γ → ⟨ Forces φ γ p ⟩)
          → ⟨ Forces (close φ) [] p ⟩
        close-forcing {zero} φ p every = every [] (λ ())
        close-forcing {suc n} φ p every = close-forcing {n} (∀̇ φ) p
          (λ γ named → subst ⟨_⟩ (sym (General.Inference.Clauses.universal-reading φ γ p))
            (λ x hx → every (x ∷ γ) (named∷ γ named x hx)))

      abstract
        replacement-schema-forcing : (lem : LEM ℓ) → ∀ {n} (φ : Formula ⊥₀ (2 + n)) (p : S)
          → ⟨ Forces (close (replacementCore φ)) [] p ⟩
        replacement-schema-forcing lem φ p = close-forcing (replacementCore φ) p
          (λ γ named → General.AtFormula.replacement-forcing φ γ named lem p)
