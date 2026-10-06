{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaFullnessConstruction {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; con; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.NameFamilies 𝒮 using ( FamilySupport )
open import Forcing.WellOrder 𝒮 using ( WellOrder; HasWellOrder )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; isSetPt; Lattice; Complement; CodedComplete; _≤ᴮ_; ⊆ˢ-trans )
import Forcing.FormulaBooleanQuantifiers
import Forcing.BooleanMixing
import Forcing.MinimalSelection
import Forcing.BooleanPredicateClauses
import Forcing.BooleanImplication
import Forcing.Logic

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Families = Forcing.FormulaBooleanQuantifiers.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
  private module Mixers = Forcing.BooleanMixing.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
  private module Selections = Forcing.MinimalSelection.WithSeparation 𝒮 reflect separate using ( module AtOrder )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Quantifiers = Families.AtAlgebra lem B L Cm Kc R reading using ( module WithConstants )
    module Mixing = Mixers.AtAlgebra lem B L Cm Kc R reading using ( module Atomic; module Mixing; module OnSelection )
    private module Predicates = Forcing.BooleanPredicateClauses 𝒮 lem reflect realize extensional B L Cm Kc R reading using ( positive-bound; module Density; module Relation )
    private module Selectors = Selections.AtOrder B R (fst (Lattice.⊥ᴮ L)) Predicates.Relation.Order.order using ( module Conditions; module OnFamily )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R (fst (Lattice.⊥ᴮ L)) Predicates.Relation.Order.order using ( module Regular )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm
    open CodedComplete Kc using ( supᴮ; sup-lub )

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩) where

      module Pools = Quantifiers.WithConstants K ι constants using ( Pool; existential-value; image; image-bounded; module Logical; module Values; module WithCollection )
      module Values = Pools.Values using ( value; value-only; value-reading; module Compiled; module Formulas )
      open Values using ( value; value-reading; value-only )
      open Values.Formulas using ( Named )

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        forceParameters : ∀ {n} → Vec S n → Fin (5 + n) → Term S 2
        forceParameters γ zero = var zero
        forceParameters γ (suc zero) = con (fst (Lattice.⊥ᴮ L))
        forceParameters γ (suc (suc zero)) = con R
        forceParameters γ (suc (suc (suc zero))) = con B
        forceParameters γ (suc (suc (suc (suc zero)))) = var (suc zero)
        forceParameters γ (suc (suc (suc (suc (suc i))))) = con (lookup i γ)

        force-fit : ∀ {n} (γ : Vec S n) (s p : S)
          → Fits (forceParameters γ) (p ∷ s ∷ [])
            (p ∷ fst (Lattice.⊥ᴮ L) ∷ R ∷ B ∷ s ∷ γ)
        force-fit γ s p zero = refl
        force-fit γ s p (suc zero) = refl
        force-fit γ s p (suc (suc zero)) = refl
        force-fit γ s p (suc (suc (suc zero))) = refl
        force-fit γ s p (suc (suc (suc (suc zero)))) = refl
        force-fit γ s p (suc (suc (suc (suc (suc i))))) = refl

      forceFamily : ∀ {n} → Formula K (suc n) → Vec S n → Formula S 2
      forceFamily φ γ = instantiate (forceParameters γ) (Values.Compiled.forceCode φ)

      opaque
       unfolding Values.Compiled.Forces
       force-family-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (s p : S)
         → ((p ∷ s ∷ []) ⊨ forceFamily φ γ) ≡ Values.Compiled.Forces φ (s ∷ γ) p
       force-family-reading φ γ s p = instantiate-reading (forceParameters γ) (Values.Compiled.forceCode φ)
         (p ∷ s ∷ []) (p ∷ fst (Lattice.⊥ᴮ L) ∷ R ∷ B ∷ s ∷ γ) (force-fit γ s p)

      Fullness : ∀ {n} → Formula K (suc n) → Vec S n → hProp ℓ
      Fullness φ γ = ∃[ t ∶ S ] Name B t ⊓
        ((value φ (t ∷ γ) ≡ value (∃̇ φ) γ) , isSetPt B (value φ (t ∷ γ)) (value (∃̇ φ) γ))

      module OnPool {n} (φ : Formula K (suc n)) (γ : Vec S n) (named : Named γ)
        (A : S) (pool : ⟨ Pools.Pool φ γ A ⟩) (W : S) (inside : ⟨ A ⊆ˢ W ⟩)
        (supported : ⟨ Support B W ⟩) (T : S) (well : ⟨ WellOrder A T ⟩) where

        private
          source-name : (s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ Name B s ⟩
          source-name = fst pool

          force-lower : (s : S) → ⟨ s ∈ˢ A ⟩
            → ⟨ Selectors.Conditions.Lower (λ p → (p ∷ s ∷ []) ⊨ forceFamily φ γ) ⟩
          force-lower s hs p q hp hq forced = subst ⟨_⟩ (sym (force-family-reading φ γ s q))
            (Logic.Regular.lower (Values.Formulas.regular φ (s ∷ γ) (push-named γ named s (source-name s hs)))
              p q hp hq (subst ⟨_⟩ (force-family-reading φ γ s p) forced))

        module Selection = Selectors.OnFamily A T well (forceFamily φ γ) force-lower using ( Chosen; chosen-compatible; chosen-dense; chosen-reading; chosenFormula )
        module Mixed = Mixing.OnSelection W supported Selection.chosenFormula using ( Compatible; Selected; mixed; mixed-name; module Constructed; module WithConstants )
        module Branches = Mixed.WithConstants K ι constants using ( branch-value-bound )

        private
          chosen : (s p : S) → ⟨ Mixed.Selected s p ⟩ → ⟨ Selection.Chosen s p ⟩
          chosen s p = subst ⟨_⟩ (Selection.chosen-reading s p)

          overlap-equality : Mixed.Constructed.Overlap
          overlap-equality p q s t r hp hq hs ht left right hrp hrq = subst
            (λ u → ⟨ EqForce B R (fst (Lattice.⊥ᴮ L)) r s u ⟩)
            (Selection.chosen-compatible p q s t r hp hq (chosen s p left) (chosen t q right) hrp hrq)
            (Mixing.Mixing.Equality.reflexive r s (fst hrp) (source-name s (fst (chosen s p left))))

          compatible : Mixed.Compatible
          compatible p q s t hs ht left right = Predicates.positive-bound (p ⊓ᴮ q)
            (Mixing.Atomic.equality s t) (λ r positive under →
              subst ⟨_⟩ (sym (Mixing.Atomic.name-equality-reading s t
                (source-name s (fst (chosen s (fst p) left)))
                (source-name t (fst (chosen t (fst q) right))) r))
                (overlap-equality (fst p) (fst q) s t (fst r) (snd p) (snd q) hs ht left right
                  (Predicates.Relation.positive-below r p positive (⊆ˢ-trans under (⊓-lb₁ p q)))
                  (Predicates.Relation.positive-below r q positive (⊆ˢ-trans under (⊓-lb₂ p q)))))

        mixed : S
        mixed = Mixed.mixed

        mixed-name : ⟨ Name B mixed ⟩
        mixed-name = Mixed.mixed-name

        private
          mixed-named : Named (mixed ∷ γ)
          mixed-named = push-named γ named mixed mixed-name

          branch-forces : (p : Pt B) → ⟨ Predicates.Density.Nonzero p ⟩ → (s : S)
            → ⟨ Selection.Chosen s (fst p) ⟩ → ⟨ Values.Compiled.Forces φ (mixed ∷ γ) (fst p) ⟩
          branch-forces p positive s (hs , body , earliest) = subst ⟨_⟩
            (value-reading φ (mixed ∷ γ) mixed-named p positive)
            (Branches.branch-value-bound compatible φ γ named p s (inside s hs)
              (subst ⟨_⟩ (sym (Selection.chosen-reading s (fst p))) (hs , body , earliest))
              (subst ⟨_⟩ (sym (value-reading φ (s ∷ γ) (push-named γ named s (source-name s hs)) p positive))
                (subst ⟨_⟩ (force-family-reading φ γ s (fst p)) body)))

        pool-upper : (s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ value φ (s ∷ γ) ≤ᴮ value φ (mixed ∷ γ) ⟩
        pool-upper s hs = Predicates.positive-bound (value φ (s ∷ γ)) (value φ (mixed ∷ γ)) bound
          where
          bound : (p : Pt B) → ⟨ Predicates.Density.Nonzero p ⟩ → ⟨ p ≤ᴮ value φ (s ∷ γ) ⟩
            → ⟨ p ≤ᴮ value φ (mixed ∷ γ) ⟩
          bound p positive under = subst ⟨_⟩ (sym (value-reading φ (mixed ∷ γ) mixed-named p positive))
            (Logic.Regular.closed (Values.Formulas.regular φ (mixed ∷ γ) mixed-named) (fst p)
              (snd p , λ same → positive (Pt≡ {u = p} {v = ⊥ᴮ} (reflect (fst p) (fst ⊥ᴮ) same))) dense)
            where
            selected = Selection.chosen-dense s (fst p) hs (snd p)
              (subst ⟨_⟩ (sym (force-family-reading φ γ s (fst p)))
                (subst ⟨_⟩ (value-reading φ (s ∷ γ) (push-named γ named s (source-name s hs)) p positive) under))

            dense : ⟨ Selectors.Conditions.Dense (Values.Compiled.Forces φ (mixed ∷ γ)) (fst p) ⟩
            dense q hq = map₁ (λ { (r , hr , sources) → r , hr ,
              rec₁ ⟨ Values.Compiled.Forces φ (mixed ∷ γ) r ⟩isProp
                (λ { (t , ht) → branch-forces (r , fst hr)
                  (Predicates.Relation.below-nonzero (r , fst hr) (q , fst hq) hr) t ht }) sources })
              (selected q hq)

        attained : value φ (mixed ∷ γ) ≡ value (∃̇ φ) γ
        attained = ≤ᴮ-antisym (Pools.Logical.existential-upper φ γ named mixed mixed-name)
          (subst (λ u → ⟨ u ≤ᴮ value φ (mixed ∷ γ) ⟩) (sym (Pools.existential-value φ γ named))
            (sup-lub (Pools.image φ γ) (Pools.image-bounded φ γ) (value φ (mixed ∷ γ)) image-upper))
          where
          image-upper : (u : Pt B) → ⟨ fst u ∈ˢ Pools.image φ γ ⟩ → ⟨ u ≤ᴮ value φ (mixed ∷ γ) ⟩
          image-upper u hu = rec₁ ⟨ u ≤ᴮ value φ (mixed ∷ γ) ⟩isProp
            (λ { (s , hs , graph) → subst (λ v → ⟨ v ≤ᴮ value φ (mixed ∷ γ) ⟩)
              (sym (Pt≡ {u = u} {v = value φ (s ∷ γ)} (value-only φ (s ∷ γ) (fst u) graph)))
              (pool-upper s hs) }) (snd pool (fst u) hu)

      module WithWitnesses (collect : HasCollection) (wellOrders : HasWellOrder) where

        private module Supported = Pools.WithCollection collect using ( supported-pool )

        abstract
          fullness : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) → Named γ → ⟨ Fullness φ γ ⟩
          fullness φ γ named = rec₁ ⟨ Fullness φ γ ⟩isProp
            (λ { (A , pool , supports) → rec₁ ⟨ Fullness φ γ ⟩isProp
              (λ { (W , inside , supported) → rec₁ ⟨ Fullness φ γ ⟩isProp
                (λ { (T , well) → witness A pool W inside supported T well }) (wellOrders A) }) supports })
            (Supported.supported-pool φ γ)
            where
            witness : (A : S) → ⟨ Pools.Pool φ γ A ⟩ → (W : S) → ⟨ A ⊆ˢ W ⟩
              → ⟨ Support B W ⟩ → (T : S) → ⟨ WellOrder A T ⟩ → ⟨ Fullness φ γ ⟩
            witness A pool W inside supported T well = ∣ Actual.mixed , Actual.mixed-name , Actual.attained ∣₁
              where
              module Actual = OnPool φ γ named A pool W inside supported T well using ( attained; mixed; mixed-name )
