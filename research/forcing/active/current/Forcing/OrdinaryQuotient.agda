{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryQuotient {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; Complement; CodedComplete )
open import Forcing.AxiomSyntax using ( PureFormula; ZFCAxiom; zfcSentence; foundationSentence )
import Forcing.OrdinaryUltrafilter
import Forcing.OrdinaryTheory
import Forcing.BooleanAxiomValues
import Forcing.FormulaValueInterpretation
import Forcing.Foundation
import FOL.Semantics
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )

open hPropView 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module AtUltrafilter (U : S → hProp ℓ) (filter : Filter B R (fst (Lattice.⊥ᴮ L)) U)
      (decides : (b : Pt B) → ⟨ U (fst b) ⊔ U (fst (Complement.¬ᴮ_ Cm b)) ⟩) where

      opaque
        structure : ZFStructureₕ ℓ
        structure = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.structure
          𝒮 model lem B L Cm Kc R reading U filter decides

      Carrier : Type ℓ
      Carrier = ZFStructure.S structure

      ValidName : Type ℓ
      ValidName = Σ[ t ∶ S ] ⟨ Name B t ⟩

      opaque
        unfolding structure

        value : ValidName → Carrier
        value = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.value
          𝒮 model lem B L Cm Kc R reading U filter decides

        names : ∀ {n} → Vec ValidName n → Vec S n
        names = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.names
          𝒮 model lem B L Cm Kc R reading U filter decides

        values : ∀ {n} → Vec ValidName n → Vec Carrier n
        values = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.values
          𝒮 model lem B L Cm Kc R reading U filter decides

      EnvVal : ∀ {n} → Vec ValidName n → Vec Carrier n → Type ℓ
      EnvVal γ η = ∀ i → value (lookup i γ) ≡ lookup i η

      opaque
        unfolding structure

        equality-reflects : (x y : Carrier) → ⟨ hPropView._≈ˢ_ structure x y ⟩ → x ≡ y
        equality-reflects x y h = h

        equality-realizes : (x y : Carrier) → x ≡ y → ⟨ hPropView._≈ˢ_ structure x y ⟩
        equality-realizes x y h = h

        inhabitant : Carrier
        inhabitant = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.inhabitant
          𝒮 model lem B L Cm Kc R reading U filter decides

      module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

        opaque
          boolean-value : ∀ {n} → Formula K n → Vec S n → Pt B
          boolean-value = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.Values.value
            𝒮 model lem B L Cm Kc R reading U filter decides K ν

        module Model = FOL.Semantics.At structure K (λ c → value (ν c)) using ( _⊨_ )

        opaque
          unfolding structure value names values boolean-value

          boolean-model-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
            → EnvVal γ η → U (fst (boolean-value φ (names γ))) ≡ Model._⊨_ η φ
          boolean-model-truth {n} φ γ η h =
            Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.boolean-model-truth
              𝒮 model lem B L Cm Kc R reading U filter decides K ν {n = n} φ γ η h

          boolean-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n)
            → U (fst (boolean-value φ (names γ))) ≡ Model._⊨_ (values γ) φ
          boolean-truth {n} φ γ =
            Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.boolean-truth
              𝒮 model lem B L Cm Kc R reading U filter decides K ν {n = n} φ γ

          sentence-from-top : (φ : Formula K 0) → boolean-value φ [] ≡ Lattice.⊤ᴮ L
            → ⟨ Model._⊨_ [] φ ⟩
          sentence-from-top φ top =
            Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.WithConstants.sentence-from-top
              𝒮 model lem B L Cm Kc R reading U filter decides K ν φ top

      private
        empty-name : ⊥₀ → ValidName
        empty-name ()

      module Sentences = WithConstants ⊥₀ empty-name using ( boolean-value; sentence-from-top; module Model )
      module Foundation = Forcing.Foundation structure using ( HasFoundation )

      pure-value : ∀ {n} → PureFormula n → Vec S n → Pt B
      pure-value = Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value 𝒮 model lem B L Cm Kc R reading

      opaque
        unfolding Sentences.boolean-value Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.value

        pure-value-agreement : ∀ {n} (φ : PureFormula n) (γ : Vec S n)
          → Sentences.boolean-value φ γ ≡ pure-value φ γ
        pure-value-agreement φ γ = Forcing.FormulaValueInterpretation.FromZFC.AtAlgebra.empty-interpretation-agreement
          𝒮 model lem B L Cm Kc R reading
          ((λ c → fst (empty-name c)) , (λ c → snd (empty-name c))) (⊥₀-rec , ⊥₀-elim) φ γ

      abstract
        foundation-from-top : Sentences.boolean-value foundationSentence [] ≡ Lattice.⊤ᴮ L
          → Foundation.HasFoundation
        foundation-from-top = Sentences.sentence-from-top foundationSentence

      private module Named = WithConstants ValidName id using ( boolean-value )
      module Literals = FOL.Semantics.At structure Carrier id using ( _⊨_ )

      opaque
        unfolding structure value names values Named.boolean-value

        literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
          → ∥ Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
            (mapFo value ψ ≡ φ) × EnvVal γ η
            × (U (fst (Named.boolean-value ψ (names γ))) ≡ Literals._⊨_ η φ) ∥₁
        literal-truth {n} φ η = Forcing.OrdinaryUltrafilter.FromZFC.AtAlgebra.AtUltrafilter.LiteralTruth.literal-truth
          𝒮 model lem B L Cm Kc R reading U filter decides {n = n} φ η

      module Theory = Forcing.OrdinaryTheory structure using ( ModelsZFC; OrdinaryZFC )

      abstract
        zfc-top : (axiom : ZFCAxiom) → Sentences.boolean-value (zfcSentence axiom) [] ≡ Lattice.⊤ᴮ L
        zfc-top axiom = pure-value-agreement (zfcSentence axiom) []
          ∙ Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.zfc-top 𝒮 model lem B L Cm Kc R reading axiom

        modelsZFC : Theory.ModelsZFC
        modelsZFC axiom = subst ⟨_⟩
          (cong (λ ι → FOL.Semantics.At._⊨_ structure ⊥₀ ι [] (zfcSentence axiom)) (funExt (λ ())))
          (Sentences.sentence-from-top (zfcSentence axiom) (zfc-top axiom))

        ordinaryZFC : Theory.OrdinaryZFC
        ordinaryZFC = record
          { point = inhabitant
          ; equality-reflects = equality-reflects
          ; equality-realizes = equality-realizes
          ; axioms = modelsZFC
          }
