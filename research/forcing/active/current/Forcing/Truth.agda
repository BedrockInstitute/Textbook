{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Truth {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Definability 𝒮 using ( defined-congr )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode; someCode )
open import Cubical.HITs.SetQuotients.Base using ( squash/ )
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.GenericExtensionality
import Forcing.FiniteSyntax
import FOL.Semantics

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Extensions = Forcing.GenericExtensionality.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtGeneric (lem : LEM ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Extensions.AtGeneric lem B R z order U generic
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading )
    private module Equality = Equivalence.AtOrder B R z order using ( equality-lower; equality-dense; symmetric )
    private module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Neg )
    private module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Code; defined-code; neg-reading; all-reading; some-reading; module WithConstants; frame )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular; AllNames; Counterexample; module AtGeneric )
    private module Evaluations = Logic.AtGeneric lem U generic separate using ( Evaluation; evaluation; result-congr; predicate-congr; eval-negative; eval-conjunction; eval-false; eval-all; implication-reading; disjunction-reading; existential-reading )
    open Evaluations using ( Evaluation; evaluation; result-congr; predicate-congr )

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
      code-negative : ∀ {n} (C : Formula S (4 + n)) (γ : Vec S n) (Q : hProp ℓ)
        → Evaluation (Codes.Code C γ) Q → Evaluation (Codes.Code (negCode C) γ) (Q ⇒ ⊥ {ℓ})
      code-negative C γ Q e = predicate-congr (Conditions.Neg (Codes.Code C γ))
        (Codes.Code (negCode C) γ) (Q ⇒ ⊥ {ℓ}) (λ p → sym (Codes.neg-reading C γ p))
        (Evaluations.eval-negative (Codes.Code C γ) Q (Codes.defined-code C γ) e)

      code-conjunction : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n) (P Q : hProp ℓ)
        → Evaluation (Codes.Code C γ) P → Evaluation (Codes.Code D γ) Q
        → Evaluation (Codes.Code (C ∧̇ D) γ) (P ⊓ Q)
      code-conjunction C D γ P Q = Evaluations.eval-conjunction (Codes.Code C γ) (Codes.Code D γ) P Q

      code-implication : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n) (P Q : hProp ℓ)
        → Evaluation (Codes.Code C γ) P → Evaluation (Codes.Code D γ) Q
        → Evaluation (Codes.Code (impCode C D) γ) (P ⇒ Q)
      code-implication C D γ P Q left right = result-congr (Codes.Code (impCode C D) γ)
        ((P ⊓ (Q ⇒ ⊥ {ℓ})) ⇒ ⊥ {ℓ}) (P ⇒ Q) (Evaluations.implication-reading P Q)
        (code-negative (C ∧̇ negCode D) γ (P ⊓ (Q ⇒ ⊥ {ℓ}))
          (code-conjunction C (negCode D) γ P (Q ⇒ ⊥ {ℓ}) left (code-negative D γ Q right)))

      code-disjunction : ∀ {n} (C D : Formula S (4 + n)) (γ : Vec S n) (P Q : hProp ℓ)
        → Evaluation (Codes.Code C γ) P → Evaluation (Codes.Code D γ) Q
        → Evaluation (Codes.Code (negCode (negCode C ∧̇ negCode D)) γ) (P ⊔ Q)
      code-disjunction C D γ P Q left right = result-congr
        (Codes.Code (negCode (negCode C ∧̇ negCode D)) γ)
        (((P ⇒ ⊥ {ℓ}) ⊓ (Q ⇒ ⊥ {ℓ})) ⇒ ⊥ {ℓ}) (P ⊔ Q) (Evaluations.disjunction-reading P Q)
        (code-negative (negCode C ∧̇ negCode D) γ ((P ⇒ ⊥ {ℓ}) ⊓ (Q ⇒ ⊥ {ℓ}))
          (code-conjunction (negCode C) (negCode D) γ (P ⇒ ⊥ {ℓ}) (Q ⇒ ⊥ {ℓ})
            (code-negative C γ P left) (code-negative D γ Q right)))

      all-values : (Q : Carrier → hProp ℓ) → (∀[ d ∶ ValidName ] Q (value d)) ≡ (∀[ x ∶ Carrier ] Q x)
      all-values Q = ⇔toPath
        (λ all x → rec₁ ⟨ Q x ⟩isProp (λ { (d , equal) → subst (λ y → ⟨ Q y ⟩) equal (all d) })
          (representative x)) (λ all d → all (value d))

      code-all : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (Q : Carrier → hProp ℓ)
        → ((d : ValidName) → Evaluation (Codes.Code C (fst d ∷ γ)) (Q (value d)))
        → Evaluation (Codes.Code (allCode C) γ) (∀[ x ∶ Carrier ] Q x)
      code-all C γ Q family = result-congr (Codes.Code (allCode C) γ)
        (∀[ d ∶ ValidName ] Q (value d)) (∀[ x ∶ Carrier ] Q x) (all-values Q)
        (predicate-congr (Logic.AllNames P) (Codes.Code (allCode C) γ)
          (∀[ d ∶ ValidName ] Q (value d)) (λ p → sym (Codes.all-reading C γ p))
          (Evaluations.eval-all P (λ d → Q (value d)) all-defined counter-defined
            (λ x hx → family (x , hx))))
        where
        P = λ x → Codes.Code C (x ∷ γ)
        all-defined = defined-congr (Codes.Code (allCode C) γ) (Logic.AllNames P)
          (Codes.defined-code (allCode C) γ) (λ p → Codes.all-reading C γ p)
        counter-defined = defined-congr (Codes.Code (someCode (negCode C)) γ) (Logic.Counterexample P)
          (Codes.defined-code (someCode (negCode C)) γ)
          (λ p → Codes.some-reading (negCode C) γ p
            ∙ cong (λ F → ∃[ x ∶ S ] Name B x ⊓ F x)
              (funExt (λ x → Codes.neg-reading C (x ∷ γ) p)))

      code-exists : ∀ {n} (C : Formula S (5 + n)) (γ : Vec S n) (Q : Carrier → hProp ℓ)
        → ((d : ValidName) → Evaluation (Codes.Code C (fst d ∷ γ)) (Q (value d)))
        → Evaluation (Codes.Code (negCode (allCode (negCode C))) γ) (∃[ x ∶ Carrier ] Q x)
      code-exists C γ Q family = result-congr (Codes.Code (negCode (allCode (negCode C))) γ)
        ((∀[ x ∶ Carrier ] Q x ⇒ ⊥ {ℓ}) ⇒ ⊥ {ℓ}) (∃[ x ∶ Carrier ] Q x)
        (Evaluations.existential-reading Carrier Q)
        (code-negative (allCode (negCode C)) γ (∀[ x ∶ Carrier ] Q x ⇒ ⊥ {ℓ})
          (code-all (negCode C) γ (λ x → Q x ⇒ ⊥ {ℓ})
            (λ d → code-negative C (fst d ∷ γ) (Q (value d)) (family d))))

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Compiled = Codes.WithConstants K (λ c → fst (ν c))
      private module Ground = At K (λ c → fst (ν c)) using ( ⟦_⟧ )
      module Model = FOL.Semantics.At structure K (λ c → value (ν c)) using ( _⊨_; ⟦_⟧ )
      open Model using () renaming ( _⊨_ to _⊨ᴺ_; ⟦_⟧ to ⟦_⟧ᴺ )

      termName : ∀ {n} → Term K n → Vec ValidName n → ValidName
      termName (con c) γ = ν c
      termName (var i) γ = lookup i γ

      private
        lookup-names : ∀ {n} (γ : Vec ValidName n) (i : Fin n) → lookup i (names γ) ≡ fst (lookup i γ)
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
          → ⟦ Compiled.weaken t ⟧ᴺ (x ∷ η) ≡ ⟦ t ⟧ᴺ η
        weaken-value (con c) x η = refl
        weaken-value (var i) x η = refl

        mem-evaluation : ∀ {n} (t u : Term K n) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η → Evaluation (Codes.Code (Compiled.memCode t u) (names γ)) (η ⊨ᴺ (t ∈̇ u))
        mem-evaluation t u γ η h = predicate-congr (λ p → MemForce B R z p (fst s) (fst v))
          (Codes.Code (Compiled.memCode t u) (names γ)) (η ⊨ᴺ (t ∈̇ u))
          (λ p → sym (Compiled.code-mem-reading t u (names γ) p
            ∙ cong₂ (MemForce B R z p) (term-ground t γ) (term-ground u γ)))
          (evaluation (λ p → MemForce B R z p (fst s) (fst v)) (η ⊨ᴺ (t ∈̇ u))
            (record { lower = Membership.membership-lower (fst s) (fst v)
                    ; closed = λ p hp → Membership.membership-dense (fst s) (fst v) p (fst hp) })
            (sym (value-membership s v) ∙ cong₂ membership (term-value t γ η h) (term-value u γ η h)))
          where
          s = termName t γ
          v = termName u γ

        eq-evaluation : ∀ {n} (t u : Term K n) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η → Evaluation (Codes.Code (Compiled.eqCode t u) (names γ)) (η ⊨ᴺ (t ≐ u))
        eq-evaluation t u γ η h = predicate-congr (λ p → EqForce B R z p (fst s) (fst v))
          (Codes.Code (Compiled.eqCode t u) (names γ)) (η ⊨ᴺ (t ≐ u))
          (λ p → sym (Compiled.code-eq-reading t u (names γ) p
            ∙ cong₂ (EqForce B R z p) (term-ground t γ) (term-ground u γ)))
          (evaluation (λ p → EqForce B R z p (fst s) (fst v)) (η ⊨ᴺ (t ≐ u))
            (record { lower = Equality.equality-lower (fst s) (fst v) (snd s) (snd v)
                    ; closed = λ p hp → Equality.equality-dense (fst s) (fst v) (snd s) (snd v) p (fst hp) })
            (sym (value-equality s v) ∙ cong₂ (λ x y → (x ≡ y) , squash/ x y)
              (term-value t γ η h) (term-value u γ η h)))
          where
          s = termName t γ
          v = termName u γ

        bounded-membership : ∀ {n} (t : Term K n) (d : ValidName) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η
          → Evaluation (Codes.Code (Compiled.memCode (var zero) (Compiled.weaken t)) (fst d ∷ names γ))
            (membership (value d) (⟦ t ⟧ᴺ η))
        bounded-membership t d γ η h = result-congr
          (Codes.Code (Compiled.memCode (var zero) (Compiled.weaken t)) (fst d ∷ names γ))
          (membership (value d) (⟦ Compiled.weaken t ⟧ᴺ (value d ∷ η)))
          (membership (value d) (⟦ t ⟧ᴺ η)) (cong (membership (value d)) (weaken-value t (value d) η))
          (mem-evaluation (var zero) (Compiled.weaken t) (d ∷ γ) (value d ∷ η) (env-cons γ η h d))

      opaque
       unfolding Compiled.Forces
       formula-eval : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
         → EnvVal γ η → Evaluation (Compiled.Forces φ (names γ)) (η ⊨ᴺ φ)
       formula-eval (t ∈̇ u) γ η h = mem-evaluation t u γ η h
       formula-eval (t ≐ u) γ η h = eq-evaluation t u γ η h
       formula-eval (φ ∧̇ ψ) γ η h = code-conjunction (Compiled.forceCode φ) (Compiled.forceCode ψ)
         (names γ) (η ⊨ᴺ φ) (η ⊨ᴺ ψ) (formula-eval φ γ η h) (formula-eval ψ γ η h)
       formula-eval (φ ∨̇ ψ) γ η h = code-disjunction (Compiled.forceCode φ) (Compiled.forceCode ψ)
         (names γ) (η ⊨ᴺ φ) (η ⊨ᴺ ψ) (formula-eval φ γ η h) (formula-eval ψ γ η h)
       formula-eval (φ ⇒̇ ψ) γ η h = code-implication (Compiled.forceCode φ) (Compiled.forceCode ψ)
         (names γ) (η ⊨ᴺ φ) (η ⊨ᴺ ψ) (formula-eval φ γ η h) (formula-eval ψ γ η h)
       formula-eval ⊥̇ γ η h = Evaluations.eval-false
       formula-eval (∃̇ φ) γ η h = code-exists (Compiled.forceCode φ) (names γ)
         (λ x → (x ∷ η) ⊨ᴺ φ) (λ d → formula-eval φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d))
       formula-eval (∀̇ φ) γ η h = code-all (Compiled.forceCode φ) (names γ)
         (λ x → (x ∷ η) ⊨ᴺ φ) (λ d → formula-eval φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d))
       formula-eval (∀̇∈ t φ) γ η h = code-all
         (impCode (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)) (names γ)
         (λ x → membership x (⟦ t ⟧ᴺ η) ⇒ ((x ∷ η) ⊨ᴺ φ))
         (λ d → code-implication (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)
           (fst d ∷ names γ) (membership (value d) (⟦ t ⟧ᴺ η)) ((value d ∷ η) ⊨ᴺ φ)
           (bounded-membership t d γ η h) (formula-eval φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d)))
       formula-eval (∃̇∈ t φ) γ η h = code-exists
         (Compiled.memCode (var zero) (Compiled.weaken t) ∧̇ Compiled.forceCode φ) (names γ)
         (λ x → membership x (⟦ t ⟧ᴺ η) ⊓ ((x ∷ η) ⊨ᴺ φ))
         (λ d → code-conjunction (Compiled.memCode (var zero) (Compiled.weaken t)) (Compiled.forceCode φ)
           (fst d ∷ names γ) (membership (value d) (⟦ t ⟧ᴺ η)) ((value d ∷ η) ⊨ᴺ φ)
           (bounded-membership t d γ η h) (formula-eval φ (d ∷ γ) (value d ∷ η) (env-cons γ η h d)))

      forcing-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
        → EnvVal γ η → Truth U (Compiled.Forces φ (names γ)) ≡ (η ⊨ᴺ φ)
      forcing-truth φ γ η h = Evaluation.truth (formula-eval φ γ η h)

      canonical-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n)
        → Truth U (Compiled.Forces φ (names γ)) ≡ (values γ ⊨ᴺ φ)
      canonical-truth φ γ = forcing-truth φ γ (values γ) (env-values γ)

    private module Named = WithConstants ValidName id using ( forcing-truth; module Compiled )
    private module Literals = FOL.Semantics.At structure Carrier id using ( _⊨_ )
    private module Lifting = Forcing.FiniteSyntax.Along value representative using ( lift-formula )

    lift-formula : ∀ {n} (φ : Formula Carrier n)
      → ∥ Σ[ ψ ∶ Formula ValidName n ] mapFo value ψ ≡ φ ∥₁
    lift-formula = Lifting.lift-formula

    literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
      → ∥ Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
        (mapFo value ψ ≡ φ) × EnvVal γ η
        × (Truth U (Named.Compiled.Forces ψ (names γ)) ≡ Literals._⊨_ η φ) ∥₁
    literal-truth φ η = rec₁ squash₁
      (λ { (ψ , formula-path) → map₁ (λ { (γ , parameters) → ψ , γ , formula-path , parameters ,
        (Named.forcing-truth ψ γ η parameters
          ∙ sym (⊨-map structure value id ψ η)
          ∙ cong (Literals._⊨_ η) formula-path) }) (lift-environment η) }) (lift-formula φ)
