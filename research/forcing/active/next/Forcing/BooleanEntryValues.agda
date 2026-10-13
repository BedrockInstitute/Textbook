{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.BooleanEntryValues {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.AtomicSyntax 𝒮 using ( Below; MemForce )
open import Forcing.PossibleValueSyntax 𝒮 using ( Value )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckRecursion
import Forcing.PairProperties
open import Forcing.FunctionRenaming 𝒮 using ( entry-renaming )
import Forcing.FormulaCode
import Forcing.BooleanCheckPairs
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Pairs = Forcing.PairProperties.WithEquality.WithPairing.WithExtensionality 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.extensional using ( ordered-unique )
  private module Checked = Forcing.BooleanCheckPairs.FromZFC 𝒮 model describes using ( ordered; ordered-pair; module AtAlgebra; module Checks )
  module Checks = Checked.Checks using ( check; check-name; checked )
  open Checked public using ( ordered; ordered-pair )

  abstract
    canonical-value : (B R z b f p x y : S)
      → Value B R z b f p x y ≡ MemForce B R z p (Checks.check b (ordered x y)) f
    canonical-value B R z b f p x y = Ω♯≡
      {A = Value B R z b f p x y}
      {B = MemForce B R z p (Checks.check b (ordered x y)) f}
      (rec¬¬ (MemForce B R z p (Checks.check b (ordered x y)) f)
        (λ { (a , rest) → rec¬¬ (MemForce B R z p (Checks.check b (ordered x y)) f)
          (λ { (s , pair , checked , member) → subst (λ t → ⟨ MemForce B R z p t f ⟩♯)
            (Recursion.unique b a s (Checks.check b a) checked (Checks.checked b a)
              ∙ cong (Checks.check b) (Pairs.ordered-unique a x y pair)) member }) rest }))
      (λ member → ∣ ordered x y , ∣ Checks.check b (ordered x y) , ordered-pair x y ,
        Checks.checked b (ordered x y) , member ∣¬¬ ∣¬¬)

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L)
    (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    private module PairAlgebra = Checked.AtAlgebra B L Cm Kc R reading using ( module Order; module WithBase )
    module Order = PairAlgebra.Order using ( order )

    module WithBase (b : S) (hb : ⟨ b ∈ˢ B ⟩♯) where

      module WithConstants {κ} (K : Type κ) (ν : K → Σ[ t ∶ S ] ⟨ Name B t ⟩♯) where

        private module CheckPairs = PairAlgebra.WithBase.WithConstants b hb K ν using ( check-pair; module Functions )
        module Functions = CheckPairs.Functions using ( entry-membership; injective; typed-total; module Compiled )
        module Compiled = Functions.Compiled using ( Forces; eq-reading; mem-reading )
        open Compiled using ( Forces )
        private module Renaming = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R (fst (Lattice.⊥ᴮ L)) K (λ c → fst (ν c)) using ( forces-rename )

        abstract
          checked-pair-entry : ∀ {n} (x y F : Fin n) (γ : Vec S n)
            → ((i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯) → (w u v p : S)
            → ⟨ KPair w u v ⟩♯ → lookup x γ ≡ Checks.check b u → lookup y γ ≡ Checks.check b v
            → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) p b ⟩♯
            → Forces (entryAt x y F) γ p
              ≡ MemForce B R (fst (Lattice.⊥ᴮ L)) p (Checks.check b w) (lookup F γ)
          checked-pair-entry {n} x y F γ named w u v p pair atX atY below =
            sym (Renaming.forces-rename suc (entryAt x y F) (Checks.check b w ∷ γ) γ (λ i → refl) p)
            ∙ cong (λ φ → Forces φ (Checks.check b w ∷ γ) p) (entry-renaming suc x y F)
            ∙ Functions.entry-membership zero (suc x) (suc y) (suc F)
              (Checks.check b w ∷ γ) named-head p (fst below , fst (snd below))
              (CheckPairs.check-pair zero (suc x) (suc y) (Checks.check b w ∷ γ)
                w u v p pair refl atX atY below)
            where
            named-head : (i : Fin (suc n)) → ⟨ Name B (lookup i (Checks.check b w ∷ γ)) ⟩♯
            named-head zero = Checks.check-name B b w hb
            named-head (suc i) = named i

          entry-reading : ∀ {n} (x y F : Fin n) (γ : Vec S n)
            → ((i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯) → (u v p : S)
            → lookup x γ ≡ Checks.check b u → lookup y γ ≡ Checks.check b v
            → ⟨ Below B R (fst (Lattice.⊥ᴮ L)) p b ⟩♯
            → Forces (entryAt x y F) γ p ≡ Value B R (fst (Lattice.⊥ᴮ L)) b (lookup F γ) p u v
          entry-reading x y F γ named u v p atX atY below =
            checked-pair-entry x y F γ named (ordered u v) u v p (ordered-pair u v) atX atY below
            ∙ sym (canonical-value B R (fst (Lattice.⊥ᴮ L)) b (lookup F γ) p u v)
