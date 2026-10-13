{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.EmptyForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ⊥̇ )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.AxiomSyntax using ( emptyAt; emptySentence )
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.FormulaInference
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))) where

  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( module WithOperations )
  private module Supports = Names.WithOperations pairing unite using ( name-empty )

  module AtOrder (B R z : S) (order : ConditionOrder B R z)
    (e : S) (empty : (q : S) → ⟨ q ∈ˢ e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( existential-density; existential-from-density; implication-intro; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    empty-name : ⟨ Name B e ⟩♯
    empty-name = Supports.name-empty B e empty

    private
      memberBody : Formula ⊥₀ 2
      memberBody = var zero ∈̇ var (suc zero)

      empty-entry : (s b : S) → ⟨ Entry s b e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      empty-entry s b = rec¬¬ ⊥̃ (λ { (q , hq , _) → empty q hq })

      empty-membership : (p s : S) → ⟨ Positive B z p ⟩♯
        → ⟨ MemForce B R z p s e ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      empty-membership p s positive member = rec¬¬ ⊥̃
        (λ { (r , children) → rec¬¬ ⊥̃
          (λ { (a , weights) → rec¬¬ ⊥̃
            (λ { (b , _ , entry , _ , _) → empty-entry a b entry }) weights }) children })
        (snd member p (Conditions.below-refl p (fst positive) (snd positive)))

    abstract
      empty-forcing : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Forces (emptyAt zero) (e ∷ []) p ⟩♯
      empty-forcing p positive = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (memberBody ⇒̇ ⊥̇) (e ∷ []) p))
        (λ s _ → Inference.implication-intro memberBody ⊥̇ (s ∷ e ∷ []) p
          (λ q hq member → ⊥*-rec (empty-membership q s (fst hq , fst (snd hq))
            (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc zero)) (s ∷ e ∷ []) q) member))))

      empty-sentence-forcing : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Forces emptySentence [] p ⟩♯
      empty-sentence-forcing p positive = Inference.existential-from-density (emptyAt zero) [] p
        (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
          ∣ e , empty-name , empty-forcing q (fst hq , fst (snd hq)) ∣¬¬ ∣¬¬)
