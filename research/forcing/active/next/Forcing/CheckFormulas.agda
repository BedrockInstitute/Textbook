{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CheckFormulas {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∨̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.EntryInduction 𝒮 using ( MembershipInduction )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.AxiomSyntax using ( emptyAt; successorAt; iff )
import Forcing.CheckMembership
import Forcing.CheckSuccessors
import Forcing.FormulaInference
open import Forcing.Infinity 𝒮 using ( Empty; Successor )
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {s t : S} → ((p : S) → (p ∈ˢ s) ≡ (p ∈ˢ t)) → s ≡ t)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (induction : MembershipInduction) (collect : HasCollection) (describes : DefinableDescription) where

  private module Members = Forcing.CheckMembership.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( module AtOrder; module Checks )
  private module Successors = Forcing.CheckSuccessors.WithOperations 𝒮 reflect realize extensional pairing separate unite power induction collect describes using ( module AtOrder )
  module Checks = Members.Checks

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Core = Members.AtOrder B R z order using ( empty-member-absurd )
    private module Steps = Successors.AtOrder B R z order using ( density-member; member-density )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( Witnesses; disjunction-density; disjunction-from-density; existential-density; existential-from-density; implication-intro; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    empty-forcing : ∀ {n} (γ : Vec S n) (eᵢ : Fin n) (b e p : S)
      → lookup eᵢ γ ≡ Checks.check b e → ⟨ Empty e ⟩♯ → ⟨ Forces (emptyAt eᵢ) γ p ⟩♯
    empty-forcing γ eᵢ b e p atE empty = subst ⟨_⟩♯
      (sym (Inference.Compiled.universal-reading ((var zero ∈̇ var (suc eᵢ)) ⇒̇ ⊥̇) γ p))
      (λ a ha → Inference.implication-intro (var zero ∈̇ var (suc eᵢ)) ⊥̇ (a ∷ γ) p
        (λ q hq member → ⊥*-rec (Core.empty-member-absurd b e a q empty (fst hq , fst (snd hq))
          (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc eᵢ)) (a ∷ γ) q
            ∙ cong (MemForce B R z q a) atE) member))))

    module AtNames {n} (γ : Vec S n) (xᵢ sᵢ : Fin n) (b x s : S)
      (atX : lookup xᵢ γ ≡ Checks.check b x) (atS : lookup sᵢ γ ≡ Checks.check b s) where

      private
        memX memS eqX : Formula ⊥₀ (suc n)
        memX = var zero ∈̇ var (suc xᵢ)
        memS = var zero ∈̇ var (suc sᵢ)
        eqX = var zero ≐ var (suc xᵢ)

        readX : (a p : S) → Forces memX (a ∷ γ) p ≡ MemForce B R z p a (Checks.check b x)
        readX a p = Compiled.mem-reading (var zero) (var (suc xᵢ)) (a ∷ γ) p
          ∙ cong (MemForce B R z p a) atX

        readS : (a p : S) → Forces memS (a ∷ γ) p ≡ MemForce B R z p a (Checks.check b s)
        readS a p = Compiled.mem-reading (var zero) (var (suc sᵢ)) (a ∷ γ) p
          ∙ cong (MemForce B R z p a) atS

        readEq : (a p : S) → Forces eqX (a ∷ γ) p ≡ EqForce B R z p a (Checks.check b x)
        readEq a p = Compiled.eq-reading (var zero) (var (suc xᵢ)) (a ∷ γ) p
          ∙ cong (EqForce B R z p a) atX

        member-disjunction : (a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
          → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯ → ⟨ Forces memS (a ∷ γ) p ⟩♯
          → ⟨ Forces (memX ∨̇ eqX) (a ∷ γ) p ⟩♯
        member-disjunction a p hb hp hpb ha successor member =
          Inference.disjunction-from-density memX eqX (a ∷ γ) p
            (λ q hq → map¬¬ (λ { (r , hr , choice) → r , hr , subst ⟨_⟩♯
              (sym (cong₂ _∨̄_ (readX a r) (readEq a r))) choice })
              (Steps.member-density b x s a p hb hp hpb ha successor (subst ⟨_⟩♯ (readS a p) member) q hq))

        disjunction-member : (a p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
          → ⟨ Name B a ⟩♯ → ⟨ Successor x s ⟩♯ → ⟨ Forces (memX ∨̇ eqX) (a ∷ γ) p ⟩♯
          → ⟨ Forces memS (a ∷ γ) p ⟩♯
        disjunction-member a p hb hp hpb ha successor choice = subst ⟨_⟩♯ (sym (readS a p))
          (Steps.density-member b x s a p hb hp hpb ha successor
            (λ q hq → map¬¬ (λ { (r , hr , found) → r , hr , subst ⟨_⟩♯
              (cong₂ _∨̄_ (readX a r) (readEq a r)) found })
              (Inference.disjunction-density memX eqX (a ∷ γ) p choice q hq)))

      abstract
        opaque
         unfolding Forces
         successor-forcing : (p : S) → ⟨ b ∈ˢ B ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
           → ⟨ Successor x s ⟩♯ → ⟨ Forces (successorAt xᵢ sᵢ) γ p ⟩♯
         successor-forcing p hb hp hpb successor = subst ⟨_⟩♯
           (sym (Inference.Compiled.universal-reading (iff memS (memX ∨̇ eqX)) γ p))
           (λ a ha → Inference.implication-intro memS (memX ∨̇ eqX) (a ∷ γ) p
               (λ q hq → member-disjunction a q hb (fst hq)
                 (ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb) ha successor) ,
             Inference.implication-intro (memX ∨̇ eqX) memS (a ∷ γ) p
               (λ q hq → disjunction-member a q hb (fst hq)
                 (ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb) ha successor))
