{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PairingForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∨̇_; _⇒̇_; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( EqWitness )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.AxiomSyntax using ( iff; pairingSentence )
import Forcing.NamePairs
import Forcing.ConditionOrder
import Forcing.FormulaInference

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Pairs = Forcing.NamePairs.WithOperations 𝒮 reflect realize pairing separate unite power using ( pairRoot; pair-root-entry; pair-root-name )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( disjunction-density; disjunction-from-density; existential-density; existential-from-density; implication-intro; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    private
      Choices : (x s t p : S) → Ω♯⁺ ℓ
      Choices x s t p = EqForce B R z p x s ∨̃ EqForce B R z p x t

      member-choices : (p x s t : S) → ⟨ MemForce B R z p x (Pairs.pairRoot B s t) ⟩♯
        → ⟨ Conditions.Dense (Choices x s t) p ⟩♯
      member-choices p x s t member q hq = recΩ target
        (λ { (r , children) → recΩ target
          (λ { (d , weights) → recΩ target
            (λ { (b , hr , entry , _ , equal) → map♯
              (λ { (inl left) → r , hr , ∣ inl
                  (subst (λ v → ⟨ EqForce B R z r x v ⟩♯) (reflect d s left) equal) ∣♯
                 ; (inr right) → r , hr , ∣ inr
                  (subst (λ v → ⟨ EqForce B R z r x v ⟩♯) (reflect d t right) equal) ∣♯ })
              (snd (subst ⟨_⟩♯ (Pairs.pair-root-entry B s t d b) entry)) }) weights }) children })
        (snd member q hq)
        where
        target : Ω♯⁺ ℓ
        target = ∃̃[ r ∶ S ] Below B R z r q ∧̃ Choices x s t r

      choices-member : (p x s t : S) → ⟨ p ∈ˢ B ⟩♯
        → ⟨ Conditions.Dense (Choices x s t) p ⟩♯
        → ⟨ MemForce B R z p x (Pairs.pairRoot B s t) ⟩♯
      choices-member p x s t hp dense = hp , λ q hq → recΩ (EqWitness false B R z q x (Pairs.pairRoot B s t))
        (λ { (r , hr , choices) → recΩ (EqWitness false B R z q x (Pairs.pairRoot B s t))
          (λ { (inl equal) → ∣ r , ∣ s , ∣ r , hr ,
              subst ⟨_⟩♯ (sym (Pairs.pair-root-entry B s t s r))
                (fst hr , ∣ inl (realize s s refl) ∣♯) ,
              ConditionOrder.reflexive order r (fst hr) , equal ∣♯ ∣♯ ∣♯
             ; (inr equal) → ∣ r , ∣ t , ∣ r , hr ,
              subst ⟨_⟩♯ (sym (Pairs.pair-root-entry B s t t r))
                (fst hr , ∣ inr (realize t t refl) ∣♯) ,
              ConditionOrder.reflexive order r (fst hr) , equal ∣♯ ∣♯ ∣♯ }) choices }) (dense q hq)

    abstract
      pair-member-density : (p x s t : S)
        → MemForce B R z p x (Pairs.pairRoot B s t)
          ≡ ((p ∈ˢ B) ∧̃ Conditions.Dense (λ q → EqForce B R z q x s ∨̃ EqForce B R z q x t) p)
      pair-member-density p x s t = Ω♯⁺≡
        (λ member → fst member , member-choices p x s t member)
        (λ { (hp , dense) → choices-member p x s t hp dense })

    private
      memberBody leftBody rightBody : Formula ⊥₀ 4
      memberBody = var zero ∈̇ var (suc zero)
      leftBody = var zero ≐ var (suc (suc (suc zero)))
      rightBody = var zero ≐ var (suc (suc zero))

      choicesBody : Formula ⊥₀ 4
      choicesBody = leftBody ∨̇ rightBody

      pairBody : Formula ⊥₀ 3
      pairBody = ∀̇ (iff memberBody choicesBody)

      γ : (x s t : S) → Vec S 4
      γ x s t = x ∷ Pairs.pairRoot B s t ∷ t ∷ s ∷ []

      member-disjunction : (p x s t : S) → ⟨ Forces memberBody (γ x s t) p ⟩♯
        → ⟨ Forces choicesBody (γ x s t) p ⟩♯
      member-disjunction p x s t member = Inference.disjunction-from-density leftBody rightBody (γ x s t) p
        (λ q hq → map♯ (λ { (r , hr , choices) → r , hr , map♯
          (λ { (inl equal) → inl (subst ⟨_⟩♯
              (sym (Compiled.eq-reading (var zero) (var (suc (suc (suc zero)))) (γ x s t) r)) equal)
             ; (inr equal) → inr (subst ⟨_⟩♯
              (sym (Compiled.eq-reading (var zero) (var (suc (suc zero))) (γ x s t) r)) equal) }) choices })
          (member-choices p x s t
            (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc zero)) (γ x s t) p) member) q hq))

      disjunction-member : (nr : NullResizing ℓ) → (p x s t : S) → ⟨ Positive B z p ⟩♯
        → ⟨ Forces choicesBody (γ x s t) p ⟩♯ → ⟨ Forces memberBody (γ x s t) p ⟩♯
      disjunction-member nr p x s t positive choices = subst ⟨_⟩♯
        (sym (Compiled.mem-reading (var zero) (var (suc zero)) (γ x s t) p))
        (choices-member p x s t (fst positive)
          (λ q hq → map♯ (λ { (r , hr , branches) → r , hr , map♯
            (λ { (inl equal) → inl (subst ⟨_⟩♯
                (Compiled.eq-reading (var zero) (var (suc (suc (suc zero)))) (γ x s t) r) equal)
               ; (inr equal) → inr (subst ⟨_⟩♯
                (Compiled.eq-reading (var zero) (var (suc (suc zero))) (γ x s t) r) equal) }) branches })
            (Inference.disjunction-density nr leftBody rightBody (γ x s t) p choices q hq)))

      pair-body-forcing : (nr : NullResizing ℓ) → (p s t : S) → ⟨ Positive B z p ⟩♯
        → ⟨ Forces pairBody (Pairs.pairRoot B s t ∷ t ∷ s ∷ []) p ⟩♯
      pair-body-forcing nr p s t positive = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (iff memberBody choicesBody)
          (Pairs.pairRoot B s t ∷ t ∷ s ∷ []) p))
        (λ x _ → subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading (memberBody ⇒̇ choicesBody)
            (choicesBody ⇒̇ memberBody) (γ x s t) p))
          (Inference.implication-intro memberBody choicesBody (γ x s t) p
            (λ q hq → member-disjunction q x s t) ,
          Inference.implication-intro choicesBody memberBody (γ x s t) p
            (λ q hq → disjunction-member nr q x s t (fst hq , fst (snd hq)))))

    abstract
      pairing-forcing : (nr : NullResizing ℓ) → (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Forces pairingSentence [] p ⟩♯
      pairing-forcing nr p positive = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (∀̇ (∃̇ pairBody)) [] p))
        (λ s hs → subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading (∃̇ pairBody) (s ∷ []) p))
          (λ t ht → Inference.existential-from-density pairBody (t ∷ s ∷ []) p
            (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
              ∣ Pairs.pairRoot B s t , Pairs.pair-root-name B s t hs ht ,
                pair-body-forcing nr q s t (fst hq , fst (snd hq)) ∣♯ ∣♯)))
