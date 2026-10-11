{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CollectionSchema {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AxiomSyntax using ( binaryUnderOne; binaryUnderTwo; collectionCore; close )
open import Forcing.AtomicSyntax 𝒮 using ( MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Collection 𝒮 using ( HasCollection )
import Forcing.ConditionOrder
import Forcing.FormulaRegularity
import Forcing.FormulaCode
import Forcing.CollectionForcing
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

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

  private module Collections = Forcing.CollectionForcing.WithOperations 𝒮 reflect realize pairing separate unite power collect using ( module AtOrder )
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Members = Collections.AtOrder.WithConstants B R z order K ι constants using ( Named; module AtFormula; module Inference )
      private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K ι using ( forces-rename )
      private module Formulas = Regularity.AtOrder.WithConstants B R z order K ι constants using ( regular )
      module Inference = Members.Inference using ( existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Members public using ( Named )
      open Compiled using ( Forces )
      private module Logic = Regularity.AtOrder.Logic B R z order using ( module Regular )

      private
        push-named : ∀ {m} (γ : Vec S m) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        witness-intro : ∀ {m} (ψ : Formula K (suc m)) (γ : Vec S m) → Named γ
          → (p : S) → ⟨ p ∈ˢ B ⟩♯ → (v : S) → ⟨ Name B v ⟩♯ → ⟨ Forces ψ (v ∷ γ) p ⟩♯
          → ⟨ Forces (∃̇ ψ) γ p ⟩♯
        witness-intro ψ γ named p hp v hv body = Inference.existential-from-density ψ γ p
          (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
            ∣ v , hv , Logic.Regular.lower (Formulas.regular ψ (v ∷ γ) (push-named γ named v hv))
              p q hp hq body ∣♯ ∣♯)

      memberBody : ∀ {n} → Formula K (2 + n)
      memberBody = var zero ∈̇ var (suc zero)

      leftBody : ∀ {n} → Formula K (2 + n) → Formula K (suc n)
      leftBody φ = ∀̇∈ (var zero) (∃̇ renameFo binaryUnderOne φ)

      resultBody : ∀ {n} → Formula K (2 + n) → Formula K (4 + n)
      resultBody φ = (var zero ∈̇ var (suc (suc zero))) ∧̇ renameFo binaryUnderTwo φ

      rightBody : ∀ {n} → Formula K (2 + n) → Formula K (2 + n)
      rightBody φ = ∀̇∈ (var (suc zero)) (∃̇ resultBody φ)

      core : ∀ {n} → Formula K (2 + n) → Formula K n
      core φ = ∀̇ (leftBody φ ⇒̇ ∃̇ rightBody φ)

      module AtFormula {n} (φ : Formula K (2 + n)) (η : Vec S n) (named : Named η) where

        private module Actual = Members.AtFormula φ η named using ( Collects; Total; collection-name )

        private
          left-reading : (v x t p : S)
            → Forces (renameFo binaryUnderOne φ) (v ∷ x ∷ t ∷ η) p ≡ Forces φ (v ∷ x ∷ η) p
          left-reading v x t p = Renaming.forces-rename binaryUnderOne φ
            (v ∷ x ∷ t ∷ η) (v ∷ x ∷ η) (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p

          result-reading : (v x C t p : S)
            → Forces (resultBody φ) (v ∷ x ∷ C ∷ t ∷ η) p
              ≡ (MemForce B R z p v C ∧̃ Forces φ (v ∷ x ∷ η) p)
          result-reading v x C t p =
            Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc zero))) (renameFo binaryUnderTwo φ) (v ∷ x ∷ C ∷ t ∷ η) p
            ∙ cong₂ _∧̃_
             (Compiled.mem-reading (var zero) (var (suc (suc zero))) (v ∷ x ∷ C ∷ t ∷ η) p)
             (Renaming.forces-rename binaryUnderTwo φ (v ∷ x ∷ C ∷ t ∷ η) (v ∷ x ∷ η)
               (λ { zero → refl ; (suc zero) → refl ; (suc (suc i)) → refl }) p)

          total-reading : (nr : NullResizing ℓ) (t b : S) → ⟨ Name B t ⟩♯ → ⟨ Positive B z b ⟩♯
            → ⟨ Forces (leftBody φ) (t ∷ η) b ⟩♯ → ⟨ Actual.Total t b ⟩♯
          total-reading nr t b ht positive forced q hq x hx member r hr = map♯
            (λ { (s , hs , found) → s , hs , map♯
              (λ { (v , hv , body) → v , hv , subst ⟨_⟩♯ (left-reading v x t s) body }) found })
            (Inference.existential-density nr (renameFo binaryUnderOne φ) (x ∷ t ∷ η) q existence r hr)
            where
            named-t : Named (t ∷ η)
            named-t = push-named η named t ht
            named-xt : Named (x ∷ t ∷ η)
            named-xt = push-named (t ∷ η) named-t x hx
            implication : ⟨ Forces (memberBody ⇒̇ ∃̇ renameFo binaryUnderOne φ) (x ∷ t ∷ η) q ⟩♯
            implication = subst ⟨_⟩♯
              (Inference.Compiled.bounded-universal-reading (var zero) (∃̇ renameFo binaryUnderOne φ) (t ∷ η) q
                ∙ Inference.Compiled.universal-reading (memberBody ⇒̇ ∃̇ renameFo binaryUnderOne φ) (t ∷ η) q)
              (Logic.Regular.lower (Formulas.regular (leftBody φ) (t ∷ η) named-t) b q (fst positive) hq forced) x hx
            existence : ⟨ Forces (∃̇ renameFo binaryUnderOne φ) (x ∷ t ∷ η) q ⟩♯
            existence = Inference.implication-elim memberBody (∃̇ renameFo binaryUnderOne φ) (x ∷ t ∷ η)
              q (fst hq , fst (snd hq)) implication
              (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (x ∷ t ∷ η) q)) member)

          collects-reading : (C t b : S) → ⟨ Actual.Collects C t b ⟩♯
            → ⟨ Forces (rightBody φ) (C ∷ t ∷ η) b ⟩♯
          collects-reading C t b collected = subst ⟨_⟩♯
            (sym (Inference.Compiled.bounded-universal-reading (var (suc zero)) (∃̇ resultBody φ) (C ∷ t ∷ η) b
              ∙ Inference.Compiled.universal-reading ((var zero ∈̇ var (suc (suc zero))) ⇒̇ ∃̇ resultBody φ) (C ∷ t ∷ η) b))
            (λ x hx → Inference.implication-intro (var zero ∈̇ var (suc (suc zero))) (∃̇ resultBody φ) (x ∷ C ∷ t ∷ η) b
              (λ q hq member → Inference.existential-from-density (resultBody φ) (x ∷ C ∷ t ∷ η) q
                (λ r hr → map♯ (λ { (s , hs , found) → s , hs , map♯
                  (λ { (v , hv , body) → v , hv , subst ⟨_⟩♯ (sym (result-reading v x C t s)) body }) found })
                  (collected q hq x hx
                    (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc (suc zero))) (x ∷ C ∷ t ∷ η) q) member) r hr))))

          implication-forcing : (nr : NullResizing ℓ) (t p : S) → ⟨ Name B t ⟩♯
            → ⟨ Forces (leftBody φ ⇒̇ ∃̇ rightBody φ) (t ∷ η) p ⟩♯
          implication-forcing nr t p ht = Inference.implication-intro (leftBody φ) (∃̇ rightBody φ) (t ∷ η) p
            (λ q hq antecedent → recΩ (Forces (∃̇ rightBody φ) (t ∷ η) q)
              (λ { (C , hC , collected) → witness-intro (rightBody φ) (t ∷ η) (push-named η named t ht)
                q (fst hq) C hC (collects-reading C t q collected) })
              (Actual.collection-name nr t q ht (fst hq , fst (snd hq))
                (total-reading nr t q ht (fst hq , fst (snd hq)) antecedent)))

        abstract
          collection-forcing : (nr : NullResizing ℓ) (p : S) → ⟨ Forces (core φ) η p ⟩♯
          collection-forcing nr p = subst ⟨_⟩♯
            (sym (Inference.Compiled.universal-reading (leftBody φ ⇒̇ ∃̇ rightBody φ) η p))
            (λ t ht → implication-forcing nr t p ht)

    module Pure where

      private module General = WithConstants ⊥₀ ⊥₀-rec ⊥₀-elim using ( Named; module AtFormula; module Inference )
      open General.Inference.Compiled using ( Forces )
      open General using ( Named )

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
        collection-schema-forcing : (nr : NullResizing ℓ) → ∀ {n} (φ : Formula ⊥₀ (2 + n)) (p : S)
          → ⟨ Forces (close (collectionCore φ)) [] p ⟩♯
        collection-schema-forcing nr φ p = close-forcing (collectionCore φ) p
          (λ γ named → General.AtFormula.collection-forcing φ γ named nr p)
