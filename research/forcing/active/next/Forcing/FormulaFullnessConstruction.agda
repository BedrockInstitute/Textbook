{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaFullnessConstruction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; var; con; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits; unary; unary-reading )
open import Forcing.Names 𝒮 using ( Name; Support; nameAt )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Collection 𝒮 using ( HasCollection )
open import Forcing.WellOrder 𝒮 using ( WellOrder; HasWellOrder )
open import Forcing.BooleanAlgebra 𝒮 using ( Lattice; Complement; CodedComplete )
open import Forcing.Doctrine.Frame using ( Env; cons )
import Forcing.BooleanOrder
import Forcing.BooleanMixing
import Forcing.ConditionOrder
import Forcing.Doctrine.Regular
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.MinimalSelection
import Forcing.NameFamilies
import Forcing.Values.Boolean
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private
    module Mixers = Forcing.BooleanMixing.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
    module Booleans = Forcing.Values.Boolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra )
    module Selections = Forcing.MinimalSelection.WithSeparation 𝒮 reflect realize separate using ( module AtOrder )

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    open Forcing.BooleanOrder.FromReading 𝒮 B R L extensional realize reading using ( order )
    private
      module Mixing = Mixers.AtAlgebra B L Cm Kc R reading using ( module Equality; module OnSelection )
      module Values = Booleans.AtAlgebra B L Cm Kc R reading using ( module WithConstants )
      module Selectors = Selections.AtOrder B R (fst (Lattice.⊥ᴮ L)) order using ( module OnFamily )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R (fst (Lattice.⊥ᴮ L)) order using ( Cond; Name♯; vec; module Ground )
      module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R (fst (Lattice.⊥ᴮ L)) order using ( Lower )
    open ConditionOrder order using ( zero-only )

    module WithConstants {κ} (K : Type κ) (ν : K → Logic.Name♯) where

      private
        module Coded = Values.WithConstants K ν using ( value; ⟦_⟧ᴾ; _∋_; reads; code-ext; code-reg; value-in; value-out; value-∃-ub; value-∃-lub; module Agree )
        module D = Forcing.Doctrine.Regular (Logic.Ground.frame K ν) using ( ∃ᶠ )
        module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R (fst (Lattice.⊥ᴮ L)) K (λ c → fst (ν c)) using ( Forces; forceCode; code-reading )
      open Coded public using ( value; ⟦_⟧ᴾ; _∋_ )

      Fullness : ∀ {n} → Formula K (suc n) → Env ν n → Type (ℓ-suc ℓ)
      Fullness φ ρ = ⟨ ¬¬♯ (Σ[ x ∶ Logic.Name♯ ] value ⟦ φ ⟧ᴾ (cons ν x ρ) ≡ value ⟦ ∃̇ φ ⟧ᴾ ρ) ⟩♯

      value-reading : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (c : Logic.Cond) → (value ⟦ φ ⟧ᴾ ρ ∋ c) ≡ Compiled.Forces φ (Logic.vec ρ) (fst c)
      value-reading φ ρ c = sym (λ i → Coded.reads ⟦ φ ⟧ᴾ ρ i c) ∙ sym (Coded.Agree.agree φ ρ c)

      private
        parameters : ∀ {n} → Vec S n → Fin 2 → Fin 2 → Fin (5 + n) → Term S 2
        parameters γ a b zero = var a
        parameters γ a b (suc zero) = con (fst (Lattice.⊥ᴮ L))
        parameters γ a b (suc (suc zero)) = con R
        parameters γ a b (suc (suc (suc zero))) = con B
        parameters γ a b (suc (suc (suc (suc zero)))) = var b
        parameters γ a b (suc (suc (suc (suc (suc i))))) = con (lookup i γ)

        fits : ∀ {n} (γ : Vec S n) (a b : Fin 2) (δ : Vec S 2)
          → Fits (parameters γ a b) δ (lookup a δ ∷ fst (Lattice.⊥ᴮ L) ∷ R ∷ B ∷ lookup b δ ∷ γ)
        fits γ a b δ zero = refl
        fits γ a b δ (suc zero) = refl
        fits γ a b δ (suc (suc zero)) = refl
        fits γ a b δ (suc (suc (suc zero))) = refl
        fits γ a b δ (suc (suc (suc (suc zero)))) = refl
        fits γ a b δ (suc (suc (suc (suc (suc i))))) = refl

        family : ∀ {n} → Formula K (suc n) → Vec S n → Fin 2 → Fin 2 → Formula S 2
        family φ γ a b = instantiate (parameters γ a b) (nameAt (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) ∧̇ Compiled.forceCode φ)

        family-reading : ∀ {n} (φ : Formula K (suc n)) (γ : Vec S n) (a b : Fin 2) (δ : Vec S 2)
          → (δ ⊨ family φ γ a b) ≡ (Name B (lookup b δ) ∧̃ Compiled.Forces φ (lookup b δ ∷ γ) (lookup a δ))
        family-reading φ γ a b δ = instantiate-reading (parameters γ a b)
          (nameAt (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) ∧̇ Compiled.forceCode φ) δ _ (fits γ a b δ)
          ∙ cong (Name B (lookup b δ) ∧̃_) (Compiled.code-reading φ (lookup b δ ∷ γ) (lookup a δ))

        member : ∀ {n} (φ : Formula K (suc n)) (ρ : Env ν n) (x : Logic.Name♯) (c : Logic.Cond)
          → (value ⟦ φ ⟧ᴾ (cons ν x ρ) ∋ c) ≡ Compiled.Forces φ (fst x ∷ Logic.vec ρ) (fst c)
        member φ ρ x = value-reading φ (cons ν x ρ)

        family-lower : ∀ {n} (φ : Formula K (suc n)) (ρ : Env ν n) (s : S) → ⟨ Name B s ⟩♯
          → ⟨ Conditions.Lower (λ p → (p ∷ s ∷ []) ⊨ family φ (Logic.vec ρ) zero (suc zero)) ⟩♯
        family-lower φ ρ s hs p q hp hq x = subst ⟨_⟩♯ (sym (family-reading φ (Logic.vec ρ) zero (suc zero) (q ∷ s ∷ [])))
          (hs , subst ⟨_⟩♯ (member φ ρ (s , hs) (q , fst hq , fst (snd hq)))
            (fst (Coded.code-reg (value ⟦ φ ⟧ᴾ (cons ν (s , hs) ρ))) (p , hp , positive) (q , fst hq , fst (snd hq)) hq
              (subst ⟨_⟩♯ (sym (member φ ρ (s , hs) (p , hp , positive)))
                (snd (subst ⟨_⟩♯ (family-reading φ (Logic.vec ρ) zero (suc zero) (p ∷ s ∷ [])) x)))))
          where
          positive : ⟨ (p ≈ˢ fst (Lattice.⊥ᴮ L)) ⇒̃ ⊥̃ ⟩♯
          positive h = fst (snd hq) (zero-only q (fst hq)
            (subst (λ c → ⟨ Entry q c R ⟩♯) (reflect p (fst (Lattice.⊥ᴮ L)) h) (snd (snd hq))))

      module OnPool {n} (φ : Formula K (suc n)) (ρ : Env ν n) (A : S) (names : (s : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ Name B s ⟩♯)
        (covers : (x : Logic.Name♯) (c : Logic.Cond) → ⟨ Compiled.Forces φ (fst x ∷ Logic.vec ρ) (fst c) ⟩♯
          → ⟨ ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ Compiled.Forces φ (s ∷ Logic.vec ρ) (fst c) ⟩♯)
        (W : S) (inside : ⟨ A ⊆ˢ W ⟩♯) (supported : ⟨ Support B W ⟩♯) (T : S) (well : ⟨ WellOrder A T ⟩♯) where

        private
          module Selection = Selectors.OnFamily A T well (family φ (Logic.vec ρ) zero (suc zero)) (λ s hs → family-lower φ ρ s (names s hs)) using ( Chosen; chosen-compatible; chosen-dense; chosen-reading; chosenFormula )
          module Mixed = Mixing.OnSelection W supported Selection.chosenFormula using ( mixed; mixed-name; Overlap; module WithConstants )
          module Branches = Mixed.WithConstants K ν using ( branch-member )

          compatible : Mixed.Overlap
          compatible p q s t r hp hq hs ht left right hrp hrq = subst (λ u → ⟨ EqForce B R (fst (Lattice.⊥ᴮ L)) r s u ⟩♯)
            (Selection.chosen-compatible p q s t r hp hq (subst ⟨_⟩♯ (Selection.chosen-reading s p) left)
              (subst ⟨_⟩♯ (Selection.chosen-reading t q) right) hrp hrq)
            (Mixing.Equality.reflexive r s (fst hrp) ∣ W , hs , supported ∣¬¬)

        mixed♯ : Logic.Name♯
        mixed♯ = Mixed.mixed , Mixed.mixed-name

        private
          branch : (r : Logic.Cond) (t : S) → ⟨ Selection.Chosen t (fst r) ⟩♯ → ⟨ value ⟦ φ ⟧ᴾ (cons ν mixed♯ ρ) ∋ r ⟩♯
          branch r t chosen = subst ⟨_⟩♯ (Branches.branch-member compatible φ ρ (fst r , fst (snd r)) t (inside t (fst chosen))
              (subst ⟨_⟩♯ (sym (Selection.chosen-reading t (fst r))) chosen) r (λ x h → h))
            (subst ⟨_⟩♯ (sym (member φ ρ (t , ∣ W , inside t (fst chosen) , supported ∣¬¬) r))
              (snd (subst ⟨_⟩♯ (family-reading φ (Logic.vec ρ) zero (suc zero) (fst r ∷ t ∷ [])) (fst (snd chosen)))))

          bound : (x : Logic.Name♯) (c : Logic.Cond) → ⟨ value ⟦ φ ⟧ᴾ (cons ν x ρ) ∋ c ⟩♯ → ⟨ value ⟦ φ ⟧ᴾ (cons ν mixed♯ ρ) ∋ c ⟩♯
          bound x c m = snd (Coded.code-reg (value ⟦ φ ⟧ᴾ (cons ν mixed♯ ρ))) c λ q hq k → rec¬¬ ⊥̃
            (λ { (s , hs , f) → rec¬¬ ⊥̃ (λ { (r , hr , chosen) → rec¬¬ ⊥̃ (λ { (t , ht) → k (r , fst hr , fst (snd hr)) hr (branch (r , fst hr , fst (snd hr)) t ht) }) chosen })
              (Selection.chosen-dense s (fst c) hs (fst (snd c))
                (subst ⟨_⟩♯ (sym (family-reading φ (Logic.vec ρ) zero (suc zero) (fst c ∷ s ∷ []))) (names s hs , f)) (fst q) hq) })
            (covers x c (subst ⟨_⟩♯ (member φ ρ x c) m))

        attained : value ⟦ φ ⟧ᴾ (cons ν mixed♯ ρ) ≡ value ⟦ ∃̇ φ ⟧ᴾ ρ
        attained = Coded.code-ext (λ c m → Coded.value-in ⟦ ∃̇ φ ⟧ᴾ ρ {c} (Coded.value-out (D.∃ᶠ ⟦ φ ⟧ᴾ) ρ {c} (Coded.value-∃-ub ⟦ φ ⟧ᴾ ρ mixed♯ c m)))
          λ c m → Coded.value-∃-lub ⟦ φ ⟧ᴾ ρ (value ⟦ φ ⟧ᴾ (cons ν mixed♯ ρ)) bound c (Coded.value-in (D.∃ᶠ ⟦ φ ⟧ᴾ) ρ {c} (Coded.value-out ⟦ ∃̇ φ ⟧ᴾ ρ {c} m))

      module WithWitnesses (collect : HasCollection) (wellOrders : HasWellOrder) where

        private
          module Families = Forcing.NameFamilies.WithOperations 𝒮 separate unite collect using ( family-support )

          module Pool {n} (φ : Formula K (suc n)) (ρ : Env ν n) where

            χ : Formula S 2
            χ = family φ (Logic.vec ρ) (suc zero) zero

            index : S
            index = ℩ (separate B (∃̇ χ))

            module Over (D : S) (collected : (p : S) → ⟨ p ∈ˢ index ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ ((y ∷ p ∷ []) ⊨ χ) ⟩♯) where

              A : S
              A = ℩ (separate D (unary (nameAt (suc zero) zero) (B ∷ [])))

              names : (s : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ Name B s ⟩♯
              names s hs = subst ⟨_⟩♯ (unary-reading (nameAt (suc zero) zero) (B ∷ []) s)
                (snd (subst ⟨_⟩♯ (℩-spec (separate D (unary (nameAt (suc zero) zero) (B ∷ []))) s) hs))

              covers : (x : Logic.Name♯) (c : Logic.Cond) → ⟨ Compiled.Forces φ (fst x ∷ Logic.vec ρ) (fst c) ⟩♯
                → ⟨ ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ Compiled.Forces φ (s ∷ Logic.vec ρ) (fst c) ⟩♯
              covers x c f = map¬¬ (λ { (y , hy , h) → let r = subst ⟨_⟩♯ (family-reading φ (Logic.vec ρ) (suc zero) zero (y ∷ fst c ∷ [])) h in
                  y , subst ⟨_⟩♯ (sym (℩-spec (separate D (unary (nameAt (suc zero) zero) (B ∷ []))) y))
                    (hy , subst ⟨_⟩♯ (sym (unary-reading (nameAt (suc zero) zero) (B ∷ []) y)) (fst r)) , snd r })
                (collected (fst c) (subst ⟨_⟩♯ (sym (℩-spec (separate B (∃̇ χ)) (fst c)))
                  (fst (snd c) , ∣ fst x , subst ⟨_⟩♯ (sym (family-reading φ (Logic.vec ρ) (suc zero) zero (fst x ∷ fst c ∷ []))) (snd x , f) ∣¬¬)))

        opaque
          fullness : ∀ {n} (φ : Formula K (suc n)) (ρ : Env ν n) → Fullness φ ρ
          fullness φ ρ = bind¬¬ (collect P.index P.χ λ p hp → snd (subst ⟨_⟩♯ (℩-spec (separate B (∃̇ P.χ)) p) hp))
            λ { (D , collected) → let open P.Over D collected using ( A; names; covers ) in
              bind¬¬ (Families.family-support B A names) λ { (W , inside , supported) → map¬¬
                (λ { (T , well) → let open OnPool φ ρ A names covers W inside supported T well using ( mixed♯; attained )
                  in mixed♯ , attained }) (wellOrders A) } }
            where module P = Pool φ ρ using ( χ; index; module Over )

