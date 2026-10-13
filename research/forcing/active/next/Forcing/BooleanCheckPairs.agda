{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanCheckPairs {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.LevyHierarchy using ( checkΔ₀ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckForcing
import Forcing.PairProperties
import Forcing.BooleanOrder
open import Forcing.FunctionRenaming 𝒮 using ( pair-renaming )
import Forcing.FormulaCode
import Forcing.CheckAbsoluteness
import Forcing.BooleanFunctionRules
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Absoluteness = Forcing.CheckAbsoluteness.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes using ( module AtOrder )
  private module Pairs = Forcing.PairProperties.WithEquality.WithPairing 𝒮 equality-reflects equality-realizes Sets.hasPair using ( ordered; ordered-pair )
  module Checks = Forcing.CheckForcing.FromZFC 𝒮 model describes using ( check; checked; check-name )
  open Pairs public using ( ordered; ordered-pair )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    module Order = Forcing.BooleanOrder.FromReading 𝒮 B R L Sets.extensional equality-realizes reading using ( order )
    private module Rules = Forcing.BooleanFunctionRules.FromZFC.AtAlgebra 𝒮 model describes B L Cm Kc R reading using ( module WithConstants )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      private module Delta = Absoluteness.AtOrder.WithConstants B R (fst (Lattice.⊥ᴮ L)) Order.order b hb ⊥₀ ⊥₀-rec using ( agreement )

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        module Functions = Rules.WithConstants K ν using ( entry-membership; injective; typed-total; module Compiled )
        module Compiled = Functions.Compiled using ( Forces; eq-reading; mem-reading )
        private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R (fst (Lattice.⊥ᴮ L)) K (λ c → fst (ν c)) using ( forces-rename )
        open Compiled using ( Forces )

        private
          triple : Formula ⊥₀ 3
          triple = kPairAt zero (suc zero) (suc (suc zero))

          select : ∀ {n} → Fin n → Fin n → Fin n → Fin 3 → Fin n
          select a x y zero = a
          select a x y (suc zero) = x
          select a x y (suc (suc zero)) = y

          opaque
           unfolding Forces
           checked-pair : (a x y p : S) → ⟨ KPair a x y ⟩♯ → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) p b ⟩♯
             → ⟨ Forces (kPairAt zero (suc zero) (suc (suc zero)))
               (Checks.check b a ∷ Checks.check b x ∷ Checks.check b y ∷ []) p ⟩♯
           checked-pair a x y p pair positive = subst ⟨_⟩♯
             (sym (Delta.agreement triple (checkΔ₀ triple tt) (a ∷ x ∷ y ∷ []) p positive)) pair

        abstract
          check-pair : ∀ {n} (a x y : Fin n) (γ : Vec S n) (w u v p : S)
            → ⟨ KPair w u v ⟩♯ → lookup a γ ≡ Checks.check b w
            → lookup x γ ≡ Checks.check b u → lookup y γ ≡ Checks.check b v
            → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) p b ⟩♯
            → ⟨ Forces (kPairAt a x y) γ p ⟩♯
          check-pair a x y γ w u v p pair atA atX atY positive = subst ⟨_⟩♯
            (cong (λ φ → Forces φ γ p) (pair-renaming (select a x y) zero (suc zero) (suc (suc zero))))
            (subst ⟨_⟩♯ (sym (Renaming.forces-rename (select a x y)
              (kPairAt zero (suc zero) (suc (suc zero))) γ
              (Checks.check b w ∷ Checks.check b u ∷ Checks.check b v ∷ []) agree p))
            (checked-pair w u v p pair positive))
            where
            agree : (i : Fin 3) → lookup (select a x y i) γ
              ≡ lookup i (Checks.check b w ∷ Checks.check b u ∷ Checks.check b v ∷ [])
            agree zero = atA
            agree (suc zero) = atX
            agree (suc (suc zero)) = atY

          canonical-pair : ∀ {n} (a x y : Fin n) (γ : Vec S n) (u v p : S)
            → lookup a γ ≡ Checks.check b (ordered u v)
            → lookup x γ ≡ Checks.check b u → lookup y γ ≡ Checks.check b v
            → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) p b ⟩♯
            → ⟨ Forces (kPairAt a x y) γ p ⟩♯
          canonical-pair a x y γ u v p = check-pair a x y γ (ordered u v) u v p (ordered-pair u v)
