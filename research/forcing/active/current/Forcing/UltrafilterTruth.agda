{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.UltrafilterTruth {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇_; ∃̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Filter; Truth )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Cubical.HITs.SetQuotients.Base using ( squash/ )
import Forcing.BooleanOrder
import Forcing.GenericQuotient
import Forcing.UltrafilterQuantifiers
import Forcing.FiniteSyntax
import FOL.Semantics

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Quotients = Forcing.GenericQuotient.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtFilter )
  private module QuantifierValues = Forcing.UltrafilterQuantifiers.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    private module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L extensional realize reading using ( order )
    private module Quantifiers = QuantifierValues.AtAlgebra lem B L Cm Kc R reading using ( module AtUltrafilter )

    module AtUltrafilter (U : S → hProp ℓ) (filter : Filter B R (fst (Lattice.⊥ᴮ L)) U)
      (decides : (b : Pt B) → ⟨ U (fst b) ⊔ U (fst (Complement.¬ᴮ_ Cm b)) ⟩) where

      module Quotient = Quotients.AtFilter B R (fst (Lattice.⊥ᴮ L)) Order.order U filter
      open Quotient public using ( ValidName; Carrier; value; membership; structure; representative; point )
      private module Quantified = Quantifiers.AtUltrafilter U filter decides using ( module Acceptance; module WithConstants )
      module Acceptance = Quantified.Acceptance using ( Accepted; conjunction-reading; disjunction-reading; false-reading; implication-reading; top-accepted )
      open Acceptance using ( Accepted )

      names : ∀ {n} → Vec ValidName n → Vec S n
      names [] = []
      names (d ∷ γ) = fst d ∷ names γ

      values : ∀ {n} → Vec ValidName n → Vec Carrier n
      values [] = []
      values (d ∷ γ) = value d ∷ values γ

      EnvVal : ∀ {n} → Vec ValidName n → Vec Carrier n → Type ℓ
      EnvVal γ η = ∀ i → value (lookup i γ) ≡ lookup i η

      env-cons : ∀ {n} (γ : Vec ValidName n) (η : Vec Carrier n) → EnvVal γ η
        → (d : ValidName) → EnvVal (d ∷ γ) (value d ∷ η)
      env-cons γ η h d zero = refl
      env-cons γ η h d (suc i) = h i

      env-values : ∀ {n} (γ : Vec ValidName n) → EnvVal γ (values γ)
      env-values [] ()
      env-values (d ∷ γ) zero = refl
      env-values (d ∷ γ) (suc i) = env-values γ i

      lift-environment : ∀ {n} (η : Vec Carrier n) → ∥ Σ[ γ ∶ Vec ValidName n ] EnvVal γ η ∥₁
      lift-environment [] = ∣ [] , (λ ()) ∣₁
      lift-environment (x ∷ η) = rec₁ squash₁
        (λ { (d , equal) → map₁ (λ { (γ , h) → d ∷ γ ,
          (λ { zero → equal ; (suc i) → h i }) }) (lift-environment η) }) (representative x)

      private
        all-values : (Q : Carrier → hProp ℓ)
          → (∀[ d ∶ ValidName ] Q (value d)) ≡ (∀[ x ∶ Carrier ] Q x)
        all-values Q = ⇔toPath
          (λ all x → rec₁ ⟨ Q x ⟩isProp
            (λ { (d , equal) → subst (λ y → ⟨ Q y ⟩) equal (all d) }) (representative x))
          (λ all d → all (value d))

        some-values : (Q : Carrier → hProp ℓ)
          → (∃[ d ∶ ValidName ] Q (value d)) ≡ (∃[ x ∶ Carrier ] Q x)
        some-values Q = ⇔toPath (map₁ (λ { (d , body) → value d , body }))
          (rec₁ ⟨ ∃[ d ∶ ValidName ] Q (value d) ⟩isProp
            (λ { (x , body) → map₁ (λ { (d , equal) → d ,
              subst (λ y → ⟨ Q y ⟩) (sym equal) body }) (representative x) }))

      module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

        module FormulaValues = Quantified.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( Fullness; module Logical; module Values; module WithFullness )
        module Logical = FormulaValues.Logical using ( bounded-existential-value; bounded-universal-value; conjunction-value; disjunction-value; false-value; implication-value )
        module Values = FormulaValues.Values using ( value; value-reading; module AtFilter; module Compiled; module Formulas )
        private module AcceptedValues = Values.AtFilter U filter using ( value-truth )
        private module Ground = At K (λ c → fst (ν c)) using ( ⟦_⟧ )
        module Model = FOL.Semantics.At structure K (λ c → value (ν c)) using ( _⊨_; ⟦_⟧ )
        open Model using () renaming ( _⊨_ to _⊨ᴺ_; ⟦_⟧ to ⟦_⟧ᴺ )

        termName : ∀ {n} → Term K n → Vec ValidName n → ValidName
        termName (con c) γ = ν c
        termName (var i) γ = lookup i γ

        private
          named-environment : ∀ {n} (γ : Vec ValidName n) → Values.Formulas.Named (names γ)
          named-environment [] ()
          named-environment (d ∷ γ) zero = snd d
          named-environment (d ∷ γ) (suc i) = named-environment γ i

          lookup-names : ∀ {n} (γ : Vec ValidName n) (i : Fin n)
            → lookup i (names γ) ≡ fst (lookup i γ)
          lookup-names [] ()
          lookup-names (d ∷ γ) zero = refl
          lookup-names (d ∷ γ) (suc i) = lookup-names γ i

          term-ground : ∀ {n} (t : Term K n) (γ : Vec ValidName n)
            → Ground.⟦ t ⟧ (names γ) ≡ fst (termName t γ)
          term-ground (con c) γ = refl
          term-ground (var i) γ = lookup-names γ i

          term-value : ∀ {n} (t : Term K n) (γ : Vec ValidName n) (η : Vec Carrier n)
            → EnvVal γ η → value (termName t γ) ≡ ⟦ t ⟧ᴺ η
          term-value (con c) γ η h = refl
          term-value (var i) γ η h = h i

          weaken-value : ∀ {n} (t : Term K n) (x : Carrier) (η : Vec Carrier n)
            → ⟦ Values.Compiled.weaken t ⟧ᴺ (x ∷ η) ≡ ⟦ t ⟧ᴺ η
          weaken-value (con c) x η = refl
          weaken-value (var i) x η = refl

        membership-reading : ∀ {n} (t u : Term K n) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η → Accepted (Values.value (t ∈̇ u) (names γ)) ≡ (η ⊨ᴺ (t ∈̇ u))
        membership-reading t u γ η h = sym (AcceptedValues.value-truth (t ∈̇ u) (names γ) (named-environment γ))
          ∙ cong (Truth U) (funExt (λ p → Values.Compiled.mem-reading t u (names γ) p
            ∙ cong₂ (MemForce B R (fst (Lattice.⊥ᴮ L)) p) (term-ground t γ) (term-ground u γ)))
          ∙ sym (Quotient.value-membership (termName t γ) (termName u γ))
          ∙ cong₂ membership (term-value t γ η h) (term-value u γ η h)

        equality-reading : ∀ {n} (t u : Term K n) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η → Accepted (Values.value (t ≐ u) (names γ)) ≡ (η ⊨ᴺ (t ≐ u))
        equality-reading t u γ η h = sym (AcceptedValues.value-truth (t ≐ u) (names γ) (named-environment γ))
          ∙ cong (Truth U) (funExt (λ p → Values.Compiled.eq-reading t u (names γ) p
            ∙ cong₂ (EqForce B R (fst (Lattice.⊥ᴮ L)) p) (term-ground t γ) (term-ground u γ)))
          ∙ sym (Quotient.value-equality (termName t γ) (termName u γ))
          ∙ cong₂ (λ x y → (x ≡ y) , squash/ x y) (term-value t γ η h) (term-value u γ η h)

        private
          bounded-membership : ∀ {n} (t : Term K n) (d : ValidName) (γ : Vec ValidName n) (η : Vec Carrier n)
            → EnvVal γ η
            → Accepted (Values.value (var zero ∈̇ Values.Compiled.weaken t) (fst d ∷ names γ))
              ≡ membership (value d) (⟦ t ⟧ᴺ η)
          bounded-membership t d γ η h = membership-reading (var zero) (Values.Compiled.weaken t)
            (d ∷ γ) (value d ∷ η) (env-cons γ η h d)
            ∙ cong (membership (value d)) (weaken-value t (value d) η)

        module WithFullness
          (fullness : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n)
            → Values.Formulas.Named γ → ⟨ FormulaValues.Fullness φ γ ⟩) where

          private module QuantifierTruth = FormulaValues.WithFullness fullness using ( existential-reading; universal-reading )
          private
            universal-clause : ∀ {n} (φ : Formula K (suc n)) (γ : Vec ValidName n) (Q : Carrier → hProp ℓ)
              → ((d : ValidName) → Accepted (Values.value φ (fst d ∷ names γ)) ≡ Q (value d))
              → Accepted (Values.value (∀̇ φ) (names γ)) ≡ (∀[ x ∶ Carrier ] Q x)
            universal-clause φ γ Q family = QuantifierTruth.universal-reading φ (names γ) (named-environment γ)
              ∙ cong (λ F → ∀[ d ∶ ValidName ] F d) (funExt family) ∙ all-values Q

            existential-clause : ∀ {n} (φ : Formula K (suc n)) (γ : Vec ValidName n) (Q : Carrier → hProp ℓ)
              → ((d : ValidName) → Accepted (Values.value φ (fst d ∷ names γ)) ≡ Q (value d))
              → Accepted (Values.value (∃̇ φ) (names γ)) ≡ (∃[ x ∶ Carrier ] Q x)
            existential-clause φ γ Q family = QuantifierTruth.existential-reading φ (names γ) (named-environment γ)
              ∙ cong (λ F → ∃[ d ∶ ValidName ] F d) (funExt family) ∙ some-values Q

          abstract
            boolean-model-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
              → EnvVal γ η → Accepted (Values.value φ (names γ)) ≡ (η ⊨ᴺ φ)
            boolean-model-truth (t ∈̇ u) γ η h = membership-reading t u γ η h
            boolean-model-truth (t ≐ u) γ η h = equality-reading t u γ η h
            boolean-model-truth (φ ∧̇ ψ) γ η h = cong Accepted
              (Logical.conjunction-value φ ψ (names γ) (named-environment γ))
              ∙ Acceptance.conjunction-reading (Values.value φ (names γ)) (Values.value ψ (names γ))
              ∙ cong₂ _⊓_ (boolean-model-truth φ γ η h) (boolean-model-truth ψ γ η h)
            boolean-model-truth (φ ∨̇ ψ) γ η h = cong Accepted
              (Logical.disjunction-value φ ψ (names γ) (named-environment γ))
              ∙ Acceptance.disjunction-reading (Values.value φ (names γ)) (Values.value ψ (names γ))
              ∙ cong₂ _⊔_ (boolean-model-truth φ γ η h) (boolean-model-truth ψ γ η h)
            boolean-model-truth (φ ⇒̇ ψ) γ η h = cong Accepted
              (Logical.implication-value φ ψ (names γ) (named-environment γ))
              ∙ Acceptance.implication-reading (Values.value φ (names γ)) (Values.value ψ (names γ))
              ∙ cong₂ _⇒_ (boolean-model-truth φ γ η h) (boolean-model-truth ψ γ η h)
            boolean-model-truth ⊥̇ γ η h = cong Accepted (Logical.false-value (names γ) (named-environment γ))
              ∙ Acceptance.false-reading
            boolean-model-truth (∀̇ φ) γ η h = universal-clause φ γ (λ x → (x ∷ η) ⊨ᴺ φ)
              (λ d → boolean-model-truth φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d))
            boolean-model-truth (∃̇ φ) γ η h = existential-clause φ γ (λ x → (x ∷ η) ⊨ᴺ φ)
              (λ d → boolean-model-truth φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d))
            boolean-model-truth (∀̇∈ t φ) γ η h = cong Accepted (Logical.bounded-universal-value t φ (names γ)) ∙ universal-clause
              ((var zero ∈̇ Values.Compiled.weaken t) ⇒̇ φ) γ
              (λ x → membership x (⟦ t ⟧ᴺ η) ⇒ ((x ∷ η) ⊨ᴺ φ))
              (λ d → cong Accepted (Logical.implication-value (var zero ∈̇ Values.Compiled.weaken t) φ
                (fst d ∷ names γ) (named-environment (d ∷ γ)))
                ∙ Acceptance.implication-reading
                  (Values.value (var zero ∈̇ Values.Compiled.weaken t) (fst d ∷ names γ))
                  (Values.value φ (fst d ∷ names γ))
                ∙ cong₂ _⇒_ (bounded-membership t d γ η h)
                  (boolean-model-truth φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d)))
            boolean-model-truth (∃̇∈ t φ) γ η h = cong Accepted (Logical.bounded-existential-value t φ (names γ)) ∙ existential-clause
              ((var zero ∈̇ Values.Compiled.weaken t) ∧̇ φ) γ
              (λ x → membership x (⟦ t ⟧ᴺ η) ⊓ ((x ∷ η) ⊨ᴺ φ))
              (λ d → cong Accepted (Logical.conjunction-value (var zero ∈̇ Values.Compiled.weaken t) φ
                (fst d ∷ names γ) (named-environment (d ∷ γ)))
                ∙ Acceptance.conjunction-reading
                  (Values.value (var zero ∈̇ Values.Compiled.weaken t) (fst d ∷ names γ))
                  (Values.value φ (fst d ∷ names γ))
                ∙ cong₂ _⊓_ (bounded-membership t d γ η h)
                  (boolean-model-truth φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d)))

            boolean-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n)
              → Accepted (Values.value φ (names γ)) ≡ (values γ ⊨ᴺ φ)
            boolean-truth φ γ = boolean-model-truth φ γ (values γ) (env-values γ)

            forcing-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
              → EnvVal γ η → Truth U (Values.Compiled.Forces φ (names γ)) ≡ (η ⊨ᴺ φ)
            forcing-truth φ γ η h = AcceptedValues.value-truth φ (names γ) (named-environment γ)
              ∙ boolean-model-truth φ γ η h

            sentence-from-top : (φ : Formula K 0) → Values.value φ [] ≡ Lattice.⊤ᴮ L
              → ⟨ [] ⊨ᴺ φ ⟩
            sentence-from-top φ top = subst ⟨_⟩ (boolean-truth φ [])
              (subst (λ b → ⟨ Accepted b ⟩) (sym top) Acceptance.top-accepted)

      private module Named = WithConstants ValidName id using ( module FormulaValues; module Values; module WithFullness )
      private module Literals = FOL.Semantics.At structure Carrier id using ( _⊨_ )
      private module Lifting = Forcing.FiniteSyntax.Along value representative using ( lift-formula )

      lift-formula : ∀ {n} (φ : Formula Carrier n)
        → ∥ Σ[ ψ ∶ Formula ValidName n ] mapFo value ψ ≡ φ ∥₁
      lift-formula = Lifting.lift-formula

      module WithLiteralFullness
        (fullness : ∀ {n} (φ : Formula ValidName (suc n)) (γ : Vec S n)
          → Named.Values.Formulas.Named γ → ⟨ Named.FormulaValues.Fullness φ γ ⟩) where

        private module Interpreted = Named.WithFullness fullness using ( boolean-model-truth )

        literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
          → ∥ Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
            (mapFo value ψ ≡ φ) × EnvVal γ η
            × (Accepted (Named.Values.value ψ (names γ)) ≡ Literals._⊨_ η φ) ∥₁
        literal-truth φ η = rec₁ squash₁
          (λ { (ψ , formula-path) → map₁ (λ { (γ , parameters) → ψ , γ , formula-path , parameters ,
            (Interpreted.boolean-model-truth ψ γ η parameters
              ∙ sym (⊨-map structure value id ψ η)
              ∙ cong (Literals._⊨_ η) formula-path) }) (lift-environment η) }) (lift-formula φ)
