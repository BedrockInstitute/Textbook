{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ChoiceSchema {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import Forcing.AxiomSyntax using ( nonemptyAt; disjointAt; transversalAt; choiceSentence )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder )
import Forcing.ConditionOrder
import Forcing.FormulaRegularity
import Forcing.ChoiceForcing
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
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a)))
  (well-order : HasWellOrder) where

  private module Choices = Forcing.ChoiceForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      private module Actual = Choices.AtOrder B R z order using ( Disjoint; Nonempty; Selected; Transversal; Unique; choice-name )
      private module Formulas = Regularity.AtOrder.WithConstants B R z order K ι constants using ( Named; regular )
      module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order K ι using ( Witnesses; existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
      module Compiled = Inference.Compiled
      open Formulas using ( Named )
      open Compiled using ( Forces )
      private module Logic = Regularity.AtOrder.Logic B R z order using ( module Regular )

      private
        push-named : ∀ {m} (γ : Vec S m) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        witness-intro : ∀ {m} (ψ : Formula K (suc m)) (γ : Vec S m) → Named γ
          → (p : S) → ⟨ p ∈ˢ B ⟩♯ → (v : S) → ⟨ Name B v ⟩♯ → ⟨ Forces ψ (v ∷ γ) p ⟩♯
          → ⟨ Forces (∃̇ ψ) γ p ⟩♯
        witness-intro ψ γ named p hp v hv body = Inference.existential-from-density ψ γ p
          (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
            ∣ v , hv , Logic.Regular.lower (Formulas.regular ψ (v ∷ γ) (push-named γ named v hv))
              p q hp hq body ∣♯ ∣♯)

      private
        member : ∀ {n} → Formula K (2 + n)
        member = var zero ∈̇ var (suc zero)

        all-out : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (p : S)
          → ⟨ Forces (∀̇ φ) γ p ⟩♯ → (x : S) → ⟨ Name B x ⟩♯ → ⟨ Forces φ (x ∷ γ) p ⟩♯
        all-out φ γ p forced = subst ⟨_⟩♯ (Inference.Compiled.universal-reading φ γ p) forced

        use : ∀ {n} (φ ψ : Formula K n) (γ : Vec S n) → Named γ
          → (p : S) → ⟨ Positive B z p ⟩♯
          → ⟨ Forces (φ ⇒̇ ψ) γ p ⟩♯ → ⟨ Forces φ γ p ⟩♯ → ⟨ Forces ψ γ p ⟩♯
        use φ ψ γ named p positive = Inference.implication-elim φ ψ γ p positive

        one : (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ [])
        one x hx zero = hx

        nonempty-out : (nr : NullResizing ℓ) (τ b : S) → ⟨ Name B τ ⟩♯ → ⟨ Positive B z b ⟩♯
          → ⟨ Forces (nonemptyAt zero) (τ ∷ []) b ⟩♯ → ⟨ Actual.Nonempty τ b ⟩♯
        nonempty-out nr τ b hτ positive forced p hp t ht member-t q hq = map♯
          (λ { (r , hr , found) → r , hr , map♯
            (λ { (v , hv , body) → v , hv , subst ⟨_⟩♯
              (Compiled.mem-reading (var zero) (var (suc zero)) (v ∷ t ∷ τ ∷ []) r) body }) found })
          (Inference.existential-density nr member (t ∷ τ ∷ []) p exists q hq)
          where
          named : Named (t ∷ τ ∷ [])
          named = push-named (τ ∷ []) (one τ hτ) t ht
          at-p : ⟨ Forces (nonemptyAt zero) (τ ∷ []) p ⟩♯
          at-p = Logic.Regular.lower (Formulas.regular (nonemptyAt zero) (τ ∷ []) (one τ hτ)) b p (fst positive) hp forced
          exists : ⟨ Forces (∃̇ member) (t ∷ τ ∷ []) p ⟩♯
          exists = use member (∃̇ member) (t ∷ τ ∷ []) named p (fst hp , fst (snd hp))
            (all-out (member ⇒̇ ∃̇ member) (τ ∷ []) p
              (subst ⟨_⟩♯ (Inference.Compiled.bounded-universal-reading (var zero) (∃̇ member) (τ ∷ []) p) at-p) t ht)
            (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (t ∷ τ ∷ []) p)) member-t)

        disjointLeaf : Formula K 4
        disjointLeaf = (var zero ∈̇ var (suc (suc zero))) ⇒̇
          ((var zero ∈̇ var (suc zero)) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero)))

        disjointSecond : Formula K 3
        disjointSecond = (var zero ∈̇ var (suc (suc zero))) ⇒̇ ∀̇ disjointLeaf

        disjointFirst : Formula K 2
        disjointFirst = member ⇒̇ ∀̇ disjointSecond

        disjoint-out : (τ b : S) → ⟨ Name B τ ⟩♯ → ⟨ Positive B z b ⟩♯
          → ⟨ Forces (disjointAt zero) (τ ∷ []) b ⟩♯ → ⟨ Actual.Disjoint τ b ⟩♯
        disjoint-out τ b hτ positive forced p hp t ht member-t w hw member-w y hy left right =
          subst ⟨_⟩♯ (Compiled.eq-reading (var (suc (suc zero))) (var (suc zero)) (y ∷ w ∷ t ∷ τ ∷ []) p)
            (use (var zero ∈̇ var (suc zero)) (var (suc (suc zero)) ≐ var (suc zero))
              (y ∷ w ∷ t ∷ τ ∷ []) named-y p positive-p after-left
              (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (y ∷ w ∷ t ∷ τ ∷ []) p)) right))
          where
          positive-p : ⟨ Positive B z p ⟩♯
          positive-p = fst hp , fst (snd hp)
          named-t : Named (t ∷ τ ∷ [])
          named-t = push-named (τ ∷ []) (one τ hτ) t ht
          named-w : Named (w ∷ t ∷ τ ∷ [])
          named-w = push-named (t ∷ τ ∷ []) named-t w hw
          named-y : Named (y ∷ w ∷ t ∷ τ ∷ [])
          named-y = push-named (w ∷ t ∷ τ ∷ []) named-w y hy
          at-p : ⟨ Forces (disjointAt zero) (τ ∷ []) p ⟩♯
          at-p = Logic.Regular.lower (Formulas.regular (disjointAt zero) (τ ∷ []) (one τ hτ)) b p (fst positive) hp forced
          after-t : ⟨ Forces (∀̇ disjointSecond) (t ∷ τ ∷ []) p ⟩♯
          after-t = subst ⟨_⟩♯ (Inference.Compiled.bounded-universal-reading (var (suc zero)) (∀̇ disjointLeaf) (t ∷ τ ∷ []) p)
            (use member (∀̇∈ (var (suc zero)) (∀̇ disjointLeaf)) (t ∷ τ ∷ []) named-t p positive-p
            (all-out (member ⇒̇ ∀̇∈ (var (suc zero)) (∀̇ disjointLeaf)) (τ ∷ []) p
              (subst ⟨_⟩♯ (Inference.Compiled.bounded-universal-reading (var zero) (∀̇∈ (var (suc zero)) (∀̇ disjointLeaf)) (τ ∷ []) p) at-p) t ht)
            (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (t ∷ τ ∷ []) p)) member-t))
          after-w : ⟨ Forces (∀̇ disjointLeaf) (w ∷ t ∷ τ ∷ []) p ⟩♯
          after-w = use (var zero ∈̇ var (suc (suc zero))) (∀̇ disjointLeaf) (w ∷ t ∷ τ ∷ []) named-w p positive-p
            (all-out disjointSecond (t ∷ τ ∷ []) p after-t w hw)
            (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc (suc zero))) (w ∷ t ∷ τ ∷ []) p)) member-w)
          after-left : ⟨ Forces ((var zero ∈̇ var (suc zero)) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero)))
            (y ∷ w ∷ t ∷ τ ∷ []) p ⟩♯
          after-left = use (var zero ∈̇ var (suc (suc zero)))
            ((var zero ∈̇ var (suc zero)) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero)))
            (y ∷ w ∷ t ∷ τ ∷ []) named-y p positive-p
            (all-out disjointLeaf (w ∷ t ∷ τ ∷ []) p after-w y hy)
            (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc (suc zero))) (y ∷ w ∷ t ∷ τ ∷ []) p)) left)

        intersectionBody : Formula K 5
        intersectionBody = (var zero ∈̇ var (suc (suc (suc zero)))) ∧̇ (var zero ∈̇ var (suc (suc zero)))

        uniqueBody : Formula K 5
        uniqueBody = intersectionBody ⇒̇ (var zero ≐ var (suc zero))

        selectedBody : Formula K 4
        selectedBody = ((var zero ∈̇ var (suc (suc zero))) ∧̇ (var zero ∈̇ var (suc zero))) ∧̇ ∀̇ uniqueBody

        transversalFirst : Formula K 3
        transversalFirst = (var zero ∈̇ var (suc (suc zero))) ⇒̇ ∃̇ selectedBody

        unique-in : (τ C t v p : S) → ⟨ Actual.Unique C t v p ⟩♯
          → ⟨ Forces (∀̇ uniqueBody) (v ∷ t ∷ C ∷ τ ∷ []) p ⟩♯
        unique-in τ C t v p unique = subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading uniqueBody (v ∷ t ∷ C ∷ τ ∷ []) p))
          (λ y hy → Inference.implication-intro intersectionBody (var zero ≐ var (suc zero)) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) p
            (λ q hq pair → subst ⟨_⟩♯
              (sym (Compiled.eq-reading (var zero) (var (suc zero)) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) q))
              (unique q hq y hy
                (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc (suc (suc zero)))) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) q) (fst (subst ⟨_⟩♯ (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (var zero ∈̇ var (suc (suc zero))) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) q) pair)) ,
                  subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc (suc zero))) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) q) (snd (subst ⟨_⟩♯ (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (var zero ∈̇ var (suc (suc zero))) (y ∷ v ∷ t ∷ C ∷ τ ∷ []) q) pair))))))

        selected-in : (τ C t p : S) → ⟨ Actual.Selected C t p ⟩♯
          → ⟨ Inference.Witnesses selectedBody (t ∷ C ∷ τ ∷ []) p ⟩♯
        selected-in τ C t p = map♯ (λ { (v , hv , member-pair , unique) → v , hv ,
          subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading ((var zero ∈̇ var (suc (suc zero))) ∧̇ (var zero ∈̇ var (suc zero)))
            (∀̇ uniqueBody) (v ∷ t ∷ C ∷ τ ∷ []) p))
          (subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc zero))) (var zero ∈̇ var (suc zero))
            (v ∷ t ∷ C ∷ τ ∷ []) p))
          (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc (suc zero))) (v ∷ t ∷ C ∷ τ ∷ []) p)) (fst member-pair) ,
            subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) (v ∷ t ∷ C ∷ τ ∷ []) p)) (snd member-pair)) ,
          unique-in τ C t v p unique) })

        transversal-in : (τ C b : S) → ⟨ Actual.Transversal τ C b ⟩♯
          → ⟨ Forces (transversalAt (suc zero) zero) (C ∷ τ ∷ []) b ⟩♯
        transversal-in τ C b transversal = subst ⟨_⟩♯
          (sym (Inference.Compiled.bounded-universal-reading (var (suc zero)) (∃̇ selectedBody) (C ∷ τ ∷ []) b)) (subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading transversalFirst (C ∷ τ ∷ []) b))
          (λ t ht → Inference.implication-intro (var zero ∈̇ var (suc (suc zero))) (∃̇ selectedBody) (t ∷ C ∷ τ ∷ []) b
            (λ p hp member-t → Inference.existential-from-density selectedBody (t ∷ C ∷ τ ∷ []) p
              (λ q hq → map♯ (λ { (r , hr , selected) → r , hr , selected-in τ C t r selected })
                (transversal p hp t ht
                  (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc (suc zero))) (t ∷ C ∷ τ ∷ []) p) member-t) q hq)))))

        choice-at-name : (nr : NullResizing ℓ) (τ p : S) → ⟨ Name B τ ⟩♯
          → ⟨ Forces ((nonemptyAt zero) ⇒̇ ((disjointAt zero) ⇒̇ ∃̇ transversalAt (suc zero) zero)) (τ ∷ []) p ⟩♯
        choice-at-name nr τ p hτ = Inference.implication-intro (nonemptyAt zero)
          ((disjointAt zero) ⇒̇ ∃̇ transversalAt (suc zero) zero) (τ ∷ []) p
          (λ q hq inhabited → Inference.implication-intro (disjointAt zero)
            (∃̇ transversalAt (suc zero) zero) (τ ∷ []) q
            (λ r hr disjoint → recΩ (Forces (∃̇ transversalAt (suc zero) zero) (τ ∷ []) r)
              (λ { (C , hC , transversal) → witness-intro (transversalAt (suc zero) zero) (τ ∷ []) (one τ hτ)
                r (fst hr) C hC (transversal-in τ C r transversal) })
              (Actual.choice-name well-order τ r hτ (fst hr , fst (snd hr))
                (nonempty-out nr τ r hτ (fst hr , fst (snd hr))
                  (Logic.Regular.lower (Formulas.regular (nonemptyAt zero) (τ ∷ []) (one τ hτ)) q r (fst hq) hr inhabited))
                (disjoint-out τ r hτ (fst hr , fst (snd hr)) disjoint))))

      abstract
        choice-forcing : (nr : NullResizing ℓ) (p : S) → ⟨ Forces choiceSentence [] p ⟩♯
        choice-forcing nr p = subst ⟨_⟩♯
          (sym (Inference.Compiled.universal-reading
            ((nonemptyAt zero) ⇒̇ ((disjointAt zero) ⇒̇ ∃̇ transversalAt (suc zero) zero)) [] p))
          (λ τ hτ → choice-at-name nr τ p hτ)
