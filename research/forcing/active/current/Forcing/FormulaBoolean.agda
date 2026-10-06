{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaBoolean {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Filter; Generic; Truth )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl )
import Forcing.FormulaRegularity
import Forcing.BooleanDensity
import Forcing.BooleanSupremum
import Forcing.DefinableValueImages
import Forcing.OrdinaryOperations
import Forcing.BooleanImplication
import Forcing.Truth
open import Cubical.Foundations.Prelude using ( isProp→PathP )

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Extensions = Forcing.Truth.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    open Lattice L using ( ⊥ᴮ )
    open CodedComplete Kc using ( supᴮ )
    private module Density = Forcing.BooleanDensity 𝒮 lem reflect realize extensional B L Cm Kc using ( Nonzero; module AtRelation )
    private module Relation = Density.AtRelation R reading using ( module Conditions; module OnSet; module Order )
    private module Suprema = Forcing.BooleanSupremum.AtComplete 𝒮 extensional B L Kc using ( supremum-only; supremum-total )
    private module Implication = Forcing.BooleanImplication 𝒮 extensional B L Cm using ( ≤⊥→≡⊥ )
    module Regular = Regularity.AtOrder B R (fst ⊥ᴮ) Relation.Order.order using ( module Codes; module Logic; module WithConstants )
    private module Conditions = Relation.Conditions using ( dense-intro )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Formulas = Regular.WithConstants K ι constants
      module Compiled = Formulas.Compiled

      conditionsFormula : ∀ {n} → Formula K n → Vec S n → Formula S 1
      conditionsFormula φ γ = unary (Compiled.forceCode φ) (fst ⊥ᴮ ∷ R ∷ B ∷ γ)

      conditions : ∀ {n} → Formula K n → Vec S n → S
      conditions φ γ = ℩ (separate B (conditionsFormula φ γ))

      opaque
       unfolding Compiled.Forces
       conditions-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : S)
         → (p ∈ˢ conditions φ γ) ≡ ((p ∈ˢ B) ⊓ Compiled.Forces φ γ p)
       conditions-reading φ γ p = ℩-spec (separate B (conditionsFormula φ γ)) p
         ∙ cong ((p ∈ˢ B) ⊓_) (unary-reading (Compiled.forceCode φ) (fst ⊥ᴮ ∷ R ∷ B ∷ γ) p)

      conditions-bounded : ∀ {n} (φ : Formula K n) (γ : Vec S n) → ⟨ conditions φ γ ⊆ˢ B ⟩
      conditions-bounded φ γ p member = fst (subst ⟨_⟩ (conditions-reading φ γ p) member)

      private
        members : ∀ {n} (φ : Formula K n) (γ : Vec S n) (p : Pt B)
          → (fst p ∈ˢ conditions φ γ) ≡ Compiled.Forces φ γ (fst p)
        members φ γ p = conditions-reading φ γ (fst p)
          ∙ ⇔toPath snd (λ forced → snd p , forced)

      value : ∀ {n} → Formula K n → Vec S n → Pt B
      value φ γ = supᴮ (conditions φ γ) (conditions-bounded φ γ)

      value-by-conditions : ∀ {n m} (φ : Formula K n) (γ : Vec S n) (ψ : Formula K m) (δ : Vec S m)
        → conditions φ γ ≡ conditions ψ δ → value φ γ ≡ value ψ δ
      value-by-conditions φ γ ψ δ same i = supᴮ (same i)
        (isProp→PathP (λ j → ⟨ same j ⊆ˢ B ⟩isProp) (conditions-bounded φ γ) (conditions-bounded ψ δ) i)

      value-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Formulas.Named γ
        → (p : Pt B) → ⟨ Density.Nonzero p ⟩
        → (p ≤ᴮ value φ γ) ≡ Compiled.Forces φ γ (fst p)
      value-reading φ γ named p nonzero = Realization.density-reading lower-law p
        ∙ ⇔toPath
          (Regular.Logic.Regular.closed certificate (fst p)
            (snd p , λ same → nonzero (Pt≡ (reflect (fst p) (fst ⊥ᴮ) same))))
          (Conditions.dense-intro (Compiled.Forces φ γ) lower-law (fst p) (snd p))
        where
        certificate = Formulas.regular φ γ named
        lower-law = Regular.Logic.Regular.lower certificate
        module Realization = Relation.OnSet (conditions φ γ) (conditions-bounded φ γ)
          (Compiled.Forces φ γ) (members φ γ) using ( density-reading )

      private
        frameParameters : ∀ {n} → Fin (4 + n) → Term S (3 + n)
        frameParameters zero = var zero
        frameParameters (suc zero) = con (fst ⊥ᴮ)
        frameParameters (suc (suc zero)) = con R
        frameParameters (suc (suc (suc zero))) = con B
        frameParameters (suc (suc (suc (suc i)))) = var (suc (suc (suc i)))

        frame-fits : ∀ {n} (γ : Vec S n) (p X v : S)
          → Fits frameParameters (p ∷ X ∷ v ∷ γ) (Regular.Codes.frame γ p)
        frame-fits γ p X v zero = refl
        frame-fits γ p X v (suc zero) = refl
        frame-fits γ p X v (suc (suc zero)) = refl
        frame-fits γ p X v (suc (suc (suc zero))) = refl
        frame-fits γ p X v (suc (suc (suc (suc i)))) = refl

        supParameters : ∀ {n} → Fin 3 → Term S (2 + n)
        supParameters zero = con B
        supParameters (suc zero) = var zero
        supParameters (suc (suc zero)) = var (suc zero)

        sup-fits : ∀ {n} (γ : Vec S n) (X v : S)
          → Fits supParameters (X ∷ v ∷ γ) (B ∷ X ∷ v ∷ [])
        sup-fits γ X v zero = refl
        sup-fits γ X v (suc zero) = refl
        sup-fits γ X v (suc (suc zero)) = refl

      ConditionSet : ∀ {n} → Formula K n → Vec S n → S → hProp ℓ
      ConditionSet φ γ X = ∀[ p ∶ S ]
        ((p ∈ˢ X) ⇒ ((p ∈ˢ B) ⊓ Compiled.Forces φ γ p))
        ⊓ (((p ∈ˢ B) ⊓ Compiled.Forces φ γ p) ⇒ (p ∈ˢ X))

      conditionSetFormula : ∀ {n} → Formula K n → Formula S (2 + n)
      conditionSetFormula φ = ∀̇ ((member ⇒̇ desired) ∧̇ (desired ⇒̇ member))
        where
        member = var zero ∈̇ var (suc zero)
        desired = (var zero ∈̇ con B) ∧̇ instantiate frameParameters (Compiled.forceCode φ)

      opaque
       unfolding Compiled.Forces
       condition-set-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (X v : S)
         → ((X ∷ v ∷ γ) ⊨ conditionSetFormula φ) ≡ ConditionSet φ γ X
       condition-set-reading φ γ X v = cong
         (λ F → ∀[ p ∶ S ] ((p ∈ˢ X) ⇒ ((p ∈ˢ B) ⊓ F p))
           ⊓ (((p ∈ˢ B) ⊓ F p) ⇒ (p ∈ˢ X)))
         (funExt (λ p → instantiate-reading frameParameters (Compiled.forceCode φ)
           (p ∷ X ∷ v ∷ γ) (Regular.Codes.frame γ p) (frame-fits γ p X v)))

      private
        supFormula : ∀ {n} → Formula S (2 + n)
        supFormula = instantiate supParameters
          (Forcing.BooleanSupremum.supremumAt 𝒮 zero (suc zero) (suc (suc zero)))

        sup-reading : ∀ {n} (γ : Vec S n) (X v : S)
          → ((X ∷ v ∷ γ) ⊨ supFormula) ≡ Forcing.BooleanSupremum.Supremum 𝒮 B X v
        sup-reading γ X v = instantiate-reading supParameters
          (Forcing.BooleanSupremum.supremumAt 𝒮 zero (suc zero) (suc (suc zero)))
          (X ∷ v ∷ γ) (B ∷ X ∷ v ∷ []) (sup-fits γ X v)

      valueFormula : ∀ {n} → Formula K n → Formula S (1 + n)
      valueFormula φ = ∃̇ (conditionSetFormula φ ∧̇ supFormula)

      value-graph-reading : ∀ {n} (φ : Formula K n) (γ : Vec S n) (v : S)
        → ((v ∷ γ) ⊨ valueFormula φ) ≡ (∃[ X ∶ S ] ConditionSet φ γ X
          ⊓ Forcing.BooleanSupremum.Supremum 𝒮 B X v)
      value-graph-reading φ γ v = cong (λ F → ∃[ X ∶ S ] F X)
        (funExt (λ X → cong₂ _⊓_ (condition-set-reading φ γ X v) (sup-reading γ X v)))

      value-total : ∀ {n} (φ : Formula K n) (γ : Vec S n)
        → ⟨ (fst (value φ γ) ∷ γ) ⊨ valueFormula φ ⟩
      value-total φ γ = subst ⟨_⟩ (sym (value-graph-reading φ γ (fst (value φ γ))))
        ∣ conditions φ γ ,
          (λ p → subst ⟨_⟩ (conditions-reading φ γ p) , subst ⟨_⟩ (sym (conditions-reading φ γ p))) ,
          Suprema.supremum-total (conditions φ γ) (conditions-bounded φ γ) ∣₁

      value-bounded : ∀ {n} (φ : Formula K n) (γ : Vec S n) (v : S)
        → ⟨ (v ∷ γ) ⊨ valueFormula φ ⟩ → ⟨ v ∈ˢ B ⟩
      value-bounded φ γ v found = rec₁ ⟨ v ∈ˢ B ⟩isProp
        (λ { (X , law , supremum) → fst supremum }) (subst ⟨_⟩ (value-graph-reading φ γ v) found)

      value-only : ∀ {n} (φ : Formula K n) (γ : Vec S n) (v : S)
        → ⟨ (v ∷ γ) ⊨ valueFormula φ ⟩ → v ≡ fst (value φ γ)
      value-only φ γ v found = rec₁ (isSetS v (fst (value φ γ)))
        (λ { (X , law , supremum) → Suprema.supremum-only (conditions φ γ) (conditions-bounded φ γ) v
          (subst (λ Y → ⟨ Forcing.BooleanSupremum.Supremum 𝒮 B Y v ⟩)
            (extensional (λ p → ⇔toPath (fst (law p)) (snd (law p))
              ∙ sym (conditions-reading φ γ p))) supremum) })
        (subst ⟨_⟩ (value-graph-reading φ γ v) found)

      value-unique : ∀ {n} (φ : Formula K n) (γ : Vec S n)
        → isContr (Σ[ v ∶ S ] ⟨ (v ∷ γ) ⊨ valueFormula φ ⟩)
      value-unique φ γ = (fst (value φ γ) , value-total φ γ) ,
        λ { (v , found) → Σ≡Prop (λ w → ⟨ (w ∷ γ) ⊨ valueFormula φ ⟩isProp)
          (sym (value-only φ γ v found)) }

      module OnBinaryFormula (φ : Formula K 2) where


      module AtFilter (U : S → hProp ℓ) (filter : Filter B R (fst ⊥ᴮ) U) where

        private
          accepted-nonzero : (p : Pt B) → ⟨ U (fst p) ⟩ → ⟨ Density.Nonzero p ⟩
          accepted-nonzero p accepted same = snd (Filter.proper filter (fst p) accepted)
            (realize (fst p) (fst ⊥ᴮ) (cong fst same))

        value-truth : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Formulas.Named γ
          → Truth U (Compiled.Forces φ γ) ≡ U (fst (value φ γ))
        value-truth φ γ named = ⇔toPath forward backward
          where
          forward : ⟨ Truth U (Compiled.Forces φ γ) ⟩ → ⟨ U (fst (value φ γ)) ⟩
          forward = rec₁ ⟨ U (fst (value φ γ)) ⟩isProp
            (λ { (p , accepted , forced) →
              let positive = Filter.proper filter p accepted
                  point = p , fst positive
                  nonzero = accepted-nonzero point accepted
                  under = subst ⟨_⟩ (sym (value-reading φ γ named point nonzero)) forced
                  valuePositive = snd (value φ γ) ,
                    (λ same → nonzero (Implication.≤⊥→≡⊥ point
                      (subst (λ v → ⟨ point ≤ᴮ v ⟩)
                        (Pt≡ {u = value φ γ} {v = ⊥ᴮ}
                          (reflect (fst (value φ γ)) (fst ⊥ᴮ) same)) under)))
              in Filter.upward filter p (fst (value φ γ)) accepted valuePositive
                (subst ⟨_⟩ (sym (reading p (fst (value φ γ))))
                  (fst positive , snd (value φ γ) , under)) })

          backward : ⟨ U (fst (value φ γ)) ⟩ → ⟨ Truth U (Compiled.Forces φ γ) ⟩
          backward accepted = ∣ fst (value φ γ) , accepted ,
            subst ⟨_⟩ (value-reading φ γ named (value φ γ)
              (accepted-nonzero (value φ γ) accepted)) (≤ᴮ-refl (value φ γ)) ∣₁

      module AtGeneric (U : S → hProp ℓ) (generic : Generic B R (fst ⊥ᴮ) U) where

        module Quotient = Extensions.AtGeneric lem B R (fst ⊥ᴮ) Relation.Order.order U generic
        module Interpreted = Quotient.WithConstants K (λ c → ι c , constants c)
        private module Accepted = AtFilter U (Generic.filter generic) using ( value-truth )

        private
          named-environment : ∀ {n} (γ : Vec Quotient.ValidName n)
            → Formulas.Named (Quotient.names γ)
          named-environment [] ()
          named-environment (d ∷ γ) zero = snd d
          named-environment (d ∷ γ) (suc i) = named-environment γ i

        boolean-truth : ∀ {n} (φ : Formula K n) (γ : Vec Quotient.ValidName n)
          → U (fst (value φ (Quotient.names γ)))
            ≡ Interpreted.Model._⊨_ (Quotient.values γ) φ
        boolean-truth φ γ = sym (Accepted.value-truth φ (Quotient.names γ) (named-environment γ))
          ∙ Interpreted.canonical-truth φ γ

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
