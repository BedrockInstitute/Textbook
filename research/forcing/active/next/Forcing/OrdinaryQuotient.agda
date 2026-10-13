{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryQuotient {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter; Truth )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.Infinity 𝒮 using ( HasInfinity )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
import FOL.Semantics
import Forcing.AxiomSyntax
import Forcing.Logic
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryWellOrder
import Forcing.ExtensionModel
import Forcing.UltrafilterPoint
import Forcing.UltrafilterAcceptance
import Forcing.FormulaFullnessConstruction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (infinity : HasInfinity) (describes : DefinableDescription)
  (wellOrders : HasWellOrder) where

  private
    module Models = Forcing.ExtensionModel.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect infinity describes using ( module AtMeets )
    module Fullnesses = Forcing.FormulaFullnessConstruction.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      module Ultrafilters = Forcing.UltrafilterPoint.AtAlgebra 𝒮 reflect realize extensional separate B L Cm Kc R reading using ( z; order; Fullness; module AtUltrafilter; module FromValues )
      module Formulas = Fullnesses.AtAlgebra B L Cm Kc R reading using ( module WithConstants )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R Ultrafilters.z Ultrafilters.order using ( Name♯; Cond )
      module Named = Formulas.WithConstants Logic.Name♯ (λ x → x) using ( value; ⟦_⟧ᴾ; value-reading; module WithWitnesses )

      fullness : Ultrafilters.Fullness
      fullness = Ultrafilters.FromValues.fullness (λ φ → Named.value Named.⟦ φ ⟧ᴾ) (λ φ ρ p hp → Named.value-reading φ ρ (p , hp))
        (Named.WithWitnesses.fullness collect wellOrders)

    module AtUltrafilter (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R Ultrafilters.z U)
      (decides : (b : Pt B) → ⟨ U (fst b) ∨̄ U (fst (Complement.¬ᴮ_ Cm b)) ⟩♯) where

      private module Constructed = Ultrafilters.AtUltrafilter U filter decides fullness using ( meets )
      module Extension = Models.AtMeets B R Ultrafilters.z Ultrafilters.order U filter Constructed.meets
        using ( ValidName; Carrier; value; structure; names; values; EnvVal; names-vec; literal-truth; describesQ; GT-⊤; module WithConstants; module WithChoice )
      open Extension public using ( ValidName; Carrier; value; structure; names; values; EnvVal; describesQ; GT-⊤ )
      module Choice = Extension.WithChoice wellOrders using ( modelsZFC; ordinaryZFC )
      open Choice public using ( modelsZFC; ordinaryZFC )

      private module Acceptance = Forcing.UltrafilterAcceptance.AtAlgebra.AtUltrafilter 𝒮 reflect realize extensional B L Cm R reading U filter decides using ( upward )

      module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

        private
          module Truths = Extension.WithConstants K ν using ( forcing-truth; module Model; module Compiled )
          module Coded = Formulas.WithConstants K ν using ( value; ⟦_⟧ᴾ; value-reading )
        open Truths public using ( module Model )

        boolean-value : ∀ {n} → Formula K n → Vec ValidName n → Pt B
        boolean-value φ γ = Coded.value Coded.⟦ φ ⟧ᴾ (λ i → lookup i γ)

        private
          member : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (c : Logic.Cond)
            → (fst c ⊆ˢ fst (boolean-value φ γ)) ≡ Truths.Compiled.Forces φ (names γ) (fst c)
          member φ γ c = Coded.value-reading φ (λ i → lookup i γ) c ∙ cong (λ δ → Truths.Compiled.Forces φ δ (fst c)) (sym (Extension.names-vec γ))

          forward : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) → ⟨ U (fst (boolean-value φ γ)) ⟩♯ → ⟨ Truth U (Truths.Compiled.Forces φ (names γ)) ⟩♯
          forward φ γ u = ∣ fst (boolean-value φ γ) , u , subst ⟨_⟩♯ (member φ γ (fst (boolean-value φ γ) , Filter.proper filter (fst (boolean-value φ γ)) u)) (λ x h → h) ∣¬¬

          backward : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) → ⟨ Truth U (Truths.Compiled.Forces φ (names γ)) ⟩♯ → ⟨ U (fst (boolean-value φ γ)) ⟩♯
          backward φ γ = rec¬¬ (U (fst (boolean-value φ γ))) λ { (p , hp , f) → Acceptance.upward (p , fst (Filter.proper filter p hp)) (boolean-value φ γ) hp
            (subst ⟨_⟩♯ (sym (member φ γ (p , Filter.proper filter p hp))) f) }

        accepted : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) → U (fst (boolean-value φ γ)) ≡ Truth U (Truths.Compiled.Forces φ (names γ))
        accepted φ γ = Ω♯≡ (forward φ γ) (backward φ γ)

        boolean-model-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
          → EnvVal γ η → U (fst (boolean-value φ γ)) ≡ Truths.Model._⊨_ η φ
        boolean-model-truth φ γ η h = accepted φ γ ∙ Truths.forcing-truth φ γ η h

      private module Literal = WithConstants ValidName (λ d → d) using ( boolean-value; accepted )
      module Literals = FOL.Semantics.At structure (stableTruth _) Carrier (λ x → x) using ( _⊨_ )

      literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
        → ⟨ ¬¬♯ (Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
          (mapFo value ψ ≡ φ) × EnvVal γ η × (U (fst (Literal.boolean-value ψ γ)) ≡ Literals._⊨_ η φ)) ⟩♯
      literal-truth φ η = map¬¬ (λ { (ψ , γ , formula-path , parameters , truth) →
        ψ , γ , formula-path , parameters , Literal.accepted ψ γ ∙ truth }) (Extension.literal-truth φ η)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )

  private
    models : ModelsZF
    models axiom = axioms (Forcing.AxiomSyntax.zf axiom)

    module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 equality-reflects models describes using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
    module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 equality-reflects equality-realizes models describes using ( membership-induction )
    module WellOrders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) = WithOperations.AtAlgebra equality-reflects equality-realizes Sets.extensional
      Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity describes WellOrders.hasWellOrder
      B L Cm Kc R reading
