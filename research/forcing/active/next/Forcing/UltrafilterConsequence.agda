{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.UltrafilterConsequence {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive; Filter; Truth )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import FOL.Semantics
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.FormulaCode
import Forcing.FormulaRegularity
import Forcing.Logic
import Forcing.BooleanOrder
import Forcing.BooleanOrderReflection
import Forcing.OrdinaryQuotient
import Forcing.Extraction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; stable; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private
      module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L Sets.extensional (OrdinaryZFC.equality-realizes model) reading using ( order )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R (fst (Lattice.⊥ᴮ L)) Order.order using ( module Regular )
      module Reflection = Forcing.BooleanOrderReflection.FromZFC.AtAlgebra 𝒮 model describes B L Cm using ( contains-point; module Supplier )
      module Decoding = Reflection.Supplier.AtRelation R reading using ( decoded )
      module Quotients = Forcing.OrdinaryQuotient.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( module AtUltrafilter )
      module Regularity = Forcing.FormulaRegularity.FromZFC.AtOrder 𝒮 model describes B R (fst (Lattice.⊥ᴮ L)) Order.order using ( module WithConstants )

    ValidName : Type (ℓ-suc ℓ)
    ValidName = Forcing.Logic.ValidName 𝒮 B

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R (fst (Lattice.⊥ᴮ L)) K (λ c → fst (ν c)) using ( Forces; eq-reading; mem-reading )
      open Compiled using ( Forces )
      private module Regular = Regularity.WithConstants K (λ c → fst (ν c)) (λ c → snd (ν c)) using ( Named; regular )
      open Regular public using ( Named )

      Consequence : ∀ {n} → Formula K n → Formula K n → Type (ℓ-max (ℓ-suc (ℓ-suc ℓ)) κ)
      Consequence {n} φ ψ = (𝒯 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) → Forcing.OrdinaryTheory.OrdinaryZFC 𝒯
        → Forcing.Extraction.DefinableDescription 𝒯 → (ι : K → ZFStructure.S 𝒯) (η : Vec (ZFStructure.S 𝒯) n)
        → ⟨ FOL.Semantics.At._⊨_ 𝒯 (stableTruth _) K ι η φ ⟩♯ → ⟨ FOL.Semantics.At._⊨_ 𝒯 (stableTruth _) K ι η ψ ⟩♯

      private
        pack : ∀ {n} (γ : Vec S n) → Named γ → Vec ValidName n
        pack [] named = []
        pack (x ∷ γ) named = (x , named zero) ∷ pack γ (λ i → named (suc i))

      abstract
        forcing-on-names : ∀ {n} (φ ψ : Formula K n) → Consequence φ ψ
          → (γ : Vec S n) → Named γ → (p : S) → ⟨ Positive B (fst (Lattice.⊥ᴮ L)) p ⟩♯
          → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
        forcing-on-names {n} φ ψ consequence γ named p positive antecedent =
          Logic.Regular.closed (Regular.regular ψ γ named) p positive λ q below →
            stable (∃̄[ r ∶ S ] Below B R (fst (Lattice.⊥ᴮ L)) r q ∧̃ Forces ψ γ r) λ none →
              ⊥*-rec (rec¬¬ ⊥̃ (refute q below none) (Reflection.contains-point (q , fst below)
                λ e → ⊥*-rec (fst (snd below) (OrdinaryZFC.equality-realizes model q (fst (Lattice.⊥ᴮ L)) (cong fst e)))))
          where
          refute : (q : S) → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) q p ⟩♯ → (⟨ ∃̄[ r ∶ S ] Below B R (fst (Lattice.⊥ᴮ L)) r q ∧̃ Forces ψ γ r ⟩♯ → ⊥₀)
            → Σ[ U ∶ S ] ⟨ Reflection.Supplier.Predicate U ∧̃ (q ∈ˢ U) ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
          refute q below none (U , good , member) = rec¬¬ ⊥̃ pick reached
            where
            filter : Filter B R (fst (Lattice.⊥ᴮ L)) (_∈ˢ U)
            filter = Decoding.decoded U good

            module Point = Quotients.AtUltrafilter (_∈ˢ U) filter (Reflection.Supplier.decides U good)
              using ( structure; ordinaryZFC; describesQ; value; values; names; module Extension )
            module Truths = Point.Extension.WithConstants K ν using ( canonical-truth; module Model )

            γ′ : Vec ValidName n
            γ′ = pack γ named

            unpack : ∀ {m} (δ : Vec S m) (h : Named δ) → Point.names (pack δ h) ≡ δ
            unpack [] h = refl
            unpack (x ∷ δ) h = cong (x ∷_) (unpack δ (λ i → h (suc i)))

            source : ⟨ Truth (_∈ˢ U) (Forces φ (Point.names γ′)) ⟩♯
            source = subst (λ δ → ⟨ Truth (_∈ˢ U) (Forces φ δ) ⟩♯) (sym (unpack γ named))
              ∣ q , member , Logic.Regular.lower (Regular.regular φ γ named) p q (fst positive) below antecedent ∣¬¬

            holds : (χ : Formula K n) → Truth (_∈ˢ U) (Forces χ (Point.names γ′)) ≡ Truths.Model._⊨_ (Point.values γ′) χ
            holds χ = Truths.canonical-truth χ γ′

            reached : ⟨ Truth (_∈ˢ U) (Forces ψ (Point.names γ′)) ⟩♯
            reached = subst ⟨_⟩♯ (sym (holds ψ))
              (consequence Point.structure Point.ordinaryZFC Point.describesQ (λ c → Point.value (ν c)) (Point.values γ′) (subst ⟨_⟩♯ (holds φ) source))

            conclude : (r : S) → ⟨ r ∈ˢ U ⟩♯ → ⟨ Forces ψ γ r ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
            conclude r hr f = rec¬¬ ⊥̃ (λ { (s , hs , sq , sr) → ⊥₀-rec (none ∣ s , sq ,
                Logic.Regular.lower (Regular.regular ψ γ named) r s (fst (Filter.proper filter r hr)) sr f ∣¬¬) })
              (Filter.directed filter q r member hr)

            pick : Σ[ r ∶ S ] ⟨ (r ∈ˢ U) ∧̃ Forces ψ (Point.names γ′) r ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
            pick (r , hr , f) = conclude r hr (subst (λ δ → ⟨ Forces ψ δ r ⟩♯) (unpack γ named) f)
