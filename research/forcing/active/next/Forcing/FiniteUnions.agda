{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteUnions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.FiniteSets 𝒮 using ( Finite; finiteAt )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.FiniteInduction
import Forcing.Names
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

UnionOfTwo : S → S → S → Ω♯ (ℓ-suc ℓ)
UnionOfTwo X Y Z = ∀̃[ x ∶ S ]
  (((x ∈ˢ Z) ⇒̃ ((x ∈ˢ X) ∨̄ (x ∈ˢ Y))) ∧̃ (((x ∈ˢ X) ∨̄ (x ∈ˢ Y)) ⇒̃ (x ∈ˢ Z)))

unionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
unionAt X Y Z = ∀̇
  (((var zero ∈̇ var (suc Z)) ⇒̇ ((var zero ∈̇ var (suc X)) ∨̇ (var zero ∈̇ var (suc Y))))
    ∧̇ (((var zero ∈̇ var (suc X)) ∨̇ (var zero ∈̇ var (suc Y))) ⇒̇ (var zero ∈̇ var (suc Z))))

union-at-reading : ∀ {n} (X Y Z : Fin n) (γ : Vec S n)
  → (γ ⊨ unionAt X Y Z) ≡ UnionOfTwo (lookup X γ) (lookup Y γ) (lookup Z γ)
union-at-reading X Y Z γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  union-constant-reading : ∀ {n} (X Y Z : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (unionAt X Y Z) ≡ UnionOfTwo (lookup X γ) (lookup Y γ) (lookup Z γ)
  union-constant-reading X Y Z γ = Ω♯≡ (λ h → h) (λ h → h)

UnionBound : S → S → S → Ω♯ (ℓ-suc ℓ)
UnionBound ω Y X = ∀̃[ Z ∶ S ] UnionOfTwo X Y Z ⇒̃ Finite ω Z

private
  unionSchema : Formula S 3
  unionSchema = ∀̇ (unionAt (suc zero) (suc (suc zero)) zero ⇒̇ finiteAt (suc (suc (suc zero))) zero)

unionFormula : S → S → Formula S 1
unionFormula ω Y = unary unionSchema (Y ∷ ω ∷ [])

union-formula-reading : (ω Y X : S) → ((X ∷ []) ⊨ unionFormula ω Y) ≡ UnionBound ω Y X
union-formula-reading ω Y X = unary-reading unionSchema (Y ∷ ω ∷ []) X

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasUnion; hasReplacement )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( zero-empty; zero-set; natural-unique )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models describes using ( insert; insert-reading; module OnNaturals )
  private module Induction = Forcing.FiniteInduction.FromTheory 𝒮 reflect realize models describes using ( module OnNaturals )
  private module Combined = Forcing.Names.WithEquality.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasUnion using ( combine; combine-left; combine-reading; combine-right )
  open Combined public using ( combine; combine-reading; combine-left; combine-right )

  combine-law : (X Y : S) → ⟨ UnionOfTwo X Y (combine X Y) ⟩♯
  combine-law X Y x = subst ⟨_⟩♯ (combine-reading X Y x) , subst ⟨_⟩♯ (sym (combine-reading X Y x))

  combine-unique : (X Y Z : S) → ⟨ UnionOfTwo X Y Z ⟩♯ → Z ≡ combine X Y
  combine-unique X Y Z law = Sets.extensional (λ x → Ω♯≡
    (λ hx → snd (combine-law X Y x) (fst (law x) hx))
    (λ hx → snd (law x) (fst (combine-law X Y x) hx)))

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-insert )
    private module FiniteInduction = Induction.OnNaturals ω natural using ( formula-induction )

    finite-union : (X Y Z : S) → ⟨ Finite ω X ⟩♯ → ⟨ Finite ω Y ⟩♯
      → ⟨ UnionOfTwo X Y Z ⟩♯ → ⟨ Finite ω Z ⟩♯
    finite-union X Y Z finiteX finiteY law =
      subst ⟨_⟩♯ (union-formula-reading ω Y X)
        (FiniteInduction.formula-induction (unionFormula ω Y) base step X finiteX) Z law
      where
      base : ⟨ (Naturals.zero-set ∷ []) ⊨ unionFormula ω Y ⟩♯
      base = subst ⟨_⟩♯ (sym (union-formula-reading ω Y Naturals.zero-set))
        (λ A law → subst (λ C → ⟨ Finite ω C ⟩♯) (sym (same A law)) finiteY)
        where
        same : (A : S) → ⟨ UnionOfTwo Naturals.zero-set Y A ⟩♯ → A ≡ Y
        same A law = Sets.extensional (λ x → Ω♯≡
          (λ hx → rec¬¬ (x ∈ˢ Y)
            (λ { (inl impossible) → ⊥*-rec (Naturals.zero-empty x impossible)
               ; (inr member) → member }) (fst (law x) hx))
          (λ hx → snd (law x) ∣ inr hx ∣¬¬))

      step : (A a : S) → ⟨ Finite ω A ⟩♯ → ⟨ (A ∷ []) ⊨ unionFormula ω Y ⟩♯
        → ⟨ (FiniteSets.insert A a ∷ []) ⊨ unionFormula ω Y ⟩♯
      step A a finiteA previous = subst ⟨_⟩♯ (sym (union-formula-reading ω Y (FiniteSets.insert A a)))
        (λ D law → subst (λ C → ⟨ Finite ω C ⟩♯) (sym (same D law))
          (Finite.finite-insert (combine A Y) a
            (subst ⟨_⟩♯ (union-formula-reading ω Y A) previous (combine A Y) (combine-law A Y))))
        where
        same : (D : S) → ⟨ UnionOfTwo (FiniteSets.insert A a) Y D ⟩♯
          → D ≡ FiniteSets.insert (combine A Y) a
        same D law = Sets.extensional (λ x → Ω♯≡
          (λ hx → rec¬¬ (x ∈ˢ FiniteSets.insert (combine A Y) a)
            (λ { (inl member) → rec¬¬ (x ∈ˢ FiniteSets.insert (combine A Y) a)
              (λ { (inl old) → subst ⟨_⟩♯ (sym (FiniteSets.insert-reading (combine A Y) a x))
                    ∣ inl (combine-left A Y x old) ∣¬¬
                 ; (inr same) → subst ⟨_⟩♯ (sym (FiniteSets.insert-reading (combine A Y) a x)) ∣ inr same ∣¬¬ })
              (subst ⟨_⟩♯ (FiniteSets.insert-reading A a x) member)
               ; (inr member) → subst ⟨_⟩♯ (sym (FiniteSets.insert-reading (combine A Y) a x))
                 ∣ inl (combine-right A Y x member) ∣¬¬ }) (fst (law x) hx))
          (λ hx → rec¬¬ (x ∈ˢ D)
            (λ { (inl member) → rec¬¬ (x ∈ˢ D)
              (λ { (inl old) → snd (law x) ∣ inl
                (subst ⟨_⟩♯ (sym (FiniteSets.insert-reading A a x)) ∣ inl old ∣¬¬) ∣¬¬
                 ; (inr old) → snd (law x) ∣ inr old ∣¬¬ })
              (subst ⟨_⟩♯ (combine-reading A Y x) member)
               ; (inr same) → snd (law x) ∣ inl
                 (subst ⟨_⟩♯ (sym (FiniteSets.insert-reading A a x)) ∣ inr same ∣¬¬) ∣¬¬ })
            (subst ⟨_⟩♯ (FiniteSets.insert-reading (combine A Y) a x) hx)))

    finite-combine : (X Y : S) → ⟨ Finite ω X ⟩♯ → ⟨ Finite ω Y ⟩♯ → ⟨ Finite ω (combine X Y) ⟩♯
    finite-combine X Y finiteX finiteY = finite-union X Y (combine X Y) finiteX finiteY (combine-law X Y)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
