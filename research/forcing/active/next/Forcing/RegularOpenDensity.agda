{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenDensity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ChainCondition 𝒮 using ( Compatible )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Lattice; _≤ᴮ_; ⊆ˢ-trans )
import Forcing.OrdinaryOperations
import Forcing.RegularOpenCompletion
import Forcing.BooleanOrder
import Forcing.ConditionOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Completions = Forcing.RegularOpenCompletion.FromZFC 𝒮 model describes using ( module AtOrder )
  private module Orders = Forcing.BooleanOrder.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( entry-reading; relation; module AtLattice )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    module Completion = Completions.AtOrder P T w given
    private module Algebra = Completion.Algebra using ( bottom; completion; lattice; meet; ≤-antisym )
    private module Classical = Completion.WithClassical using ( compatibility-reading; principal-dense )

    B : S
    B = Algebra.completion

    R : S
    R = Orders.relation B

    z : S
    z = fst Algebra.bottom

    order : ConditionOrder B R z
    order = Orders.AtLattice.order B Algebra.lattice Sets.extensional

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-trans )

    reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))
    reading = Orders.entry-reading B

    principal : S → S
    principal p = fst (Completion.principal p)

    principal-member : (p : S) → ⟨ principal p ∈ˢ B ⟩♯
    principal-member p = snd (Completion.principal p)

    abstract
      principal-positive : (p : S) → ⟨ Positive P w p ⟩♯ → ⟨ Positive B z (principal p) ⟩♯
      principal-positive p positive = principal-member p , λ equal → Completion.principal-nonzero p positive
        (Σ≡Prop (λ u → snd (fst (u ∈ˢ B))) (equality-reflects (principal p) z equal))

      principal-below : (p u : S) → ⟨ Positive P w p ⟩♯ → ⟨ u ∈ˢ B ⟩♯
        → ⟨ principal p ⊆ˢ u ⟩♯ → ⟨ Below B R z (principal p) u ⟩♯
      principal-below p u positive hu bound = fst hp , snd hp ,
        subst ⟨_⟩♯ (sym (reading (principal p) u)) (fst hp , hu , bound)
        where
        hp : ⟨ Positive B z (principal p) ⟩♯
        hp = principal-positive p positive

      principal-monotone : (p q : S) → ⟨ Positive P w p ⟩♯ → ⟨ Positive P w q ⟩♯
        → ⟨ Entry p q T ⟩♯ → ⟨ Below B R z (principal p) (principal q) ⟩♯
      principal-monotone p q hp hq hpq = principal-below p (principal q) hp (principal-member q)
        (Completion.principal-monotone p q hp hq hpq)

      principal-dense : (u : S) → ⟨ Positive B z u ⟩♯
        → ⟨ ∃̄[ p ∶ S ] Positive P w p ∧̃ Below B R z (principal p) u ⟩♯
      principal-dense u positive = map¬¬ (λ { (p , hp , bound) → p , hp ,
        principal-below p u hp (fst positive) bound })
        (Classical.principal-dense (u , fst positive)
          (λ same → snd positive (equality-realizes u z (cong fst same))))

      compatible-from-below : (p q u : S) → ⟨ Positive P w p ⟩♯ → ⟨ Positive P w q ⟩♯
        → ⟨ Below B R z u (principal p) ⟩♯ → ⟨ Below B R z u (principal q) ⟩♯
        → ⟨ Compatible P T w p q ⟩♯
      compatible-from-below p q u hp hq hup huq = subst ⟨_⟩♯
        (Classical.compatibility-reading p q hp hq) nonzero
        where
        belowMeet : ⟨ (u , fst hup) ≤ᴮ Algebra.meet (Completion.principal p) (Completion.principal q) ⟩♯
        belowMeet = Lattice.∧̃-glb Algebra.lattice (Completion.principal p) (Completion.principal q)
          (u , fst hup) (snd (snd (subst ⟨_⟩♯ (reading u (principal p)) (snd (snd hup)))))
          (snd (snd (subst ⟨_⟩♯ (reading u (principal q)) (snd (snd huq)))))

        nonzero : ⟨ Completion.Nonzero (Algebra.meet (Completion.principal p) (Completion.principal q)) ⟩♯
        nonzero same = fst (snd hup) (equality-realizes u z
          (cong fst (Algebra.≤-antisym (u , fst hup) Algebra.bottom
            (subst (λ v → ⟨ (u , fst hup) ≤ᴮ v ⟩♯) same belowMeet)
            (Lattice.⊥-least Algebra.lattice (u , fst hup)))))

    PrincipalWitness : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
    PrincipalWitness D u = ∃̄[ p ∶ S ] Positive P w p ∧̃ ((u ≈ˢ principal p) ∧̃ D p)

    abstract
      transfer-density : (D : S → Ω♯ (ℓ-suc ℓ))
        → ((p : S) → ⟨ Positive P w p ⟩♯ → ⟨ ∃̄[ q ∶ S ] Below P T w q p ∧̃ D q ⟩♯)
        → (u : S) → ⟨ Conditions.Dense (PrincipalWitness D) u ⟩♯
      transfer-density D dense u v hv = rec¬¬ target
        (λ { (p , hp , belowV) → map¬¬ (λ { (q , hq , member) → principal q ,
          Conditions.below-trans v (principal p) (principal q) (fst hv)
            (principal-monotone q p (fst hq , fst (snd hq)) hp (snd (snd hq))) belowV ,
          ∣ q , (fst hq , fst (snd hq)) , equality-realizes (principal q) (principal q) refl , member ∣¬¬ })
          (dense p hp) }) (principal-dense v (fst hv , fst (snd hv)))
        where
        target : Ω♯ (ℓ-suc ℓ)
        target = ∃̄[ r ∶ S ] Below B R z r v ∧̃ PrincipalWitness D r
