{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanFilter {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( null⇒; null⊥; ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter; Positive )
open import Forcing.WellOrder 𝒮 using ( subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; Lattice; Complement; _≤ᴮ_; ≤ᴮ-refl )
import Forcing.BooleanImplication
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithSeparation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    open Forcing.BooleanImplication 𝒮 extensional B L Cm

    IsFilter : S → Ω♯ (ℓ-suc ℓ)
    IsFilter F = (F ⊆ˢ B) ∧̃ ((fst ⊤ᴮ ∈ˢ F) ∧̃
      ((∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃ (∀̃[ q ∶ S ] (q ∈ˢ B) ⇒̃ ((p ⊆ˢ q) ⇒̃ (q ∈ˢ F)))) ∧̃
      (∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃ (∀̃[ q ∶ S ] (q ∈ˢ F) ⇒̃
        (∃̄[ r ∶ S ] (r ∈ˢ F) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)))))))

    Proper : S → Ω♯ (ℓ-suc ℓ)
    Proper F = (fst ⊥ᴮ ∈ˢ F) ⇒̃ ⊥̃

    Nonzero : Pt B → Ω♯ (ℓ-suc ℓ)
    Nonzero b = (Zero ⇒ ⊥ {ℓ-suc ℓ}) , null⇒ (ℓ-suc ℓ) Zero ⊥ (null⊥ (ℓ-suc ℓ))
      where
      Zero : hProp (ℓ-suc ℓ)
      Zero = (b ≡ ⊥ᴮ) , isSetPt B b ⊥ᴮ

    filterFormula : Formula S 1
    filterFormula = (∀̇∈ (var zero) (var zero ∈̇ con B)) ∧̇
      ((con (fst ⊤ᴮ) ∈̇ var zero) ∧̇
        ((∀̇∈ (var zero) (∀̇∈ (con B)
          (subsetAt (suc zero) zero ⇒̇ (var zero ∈̇ var (suc (suc zero)))))) ∧̇
        (∀̇∈ (var zero) (∀̇∈ (var (suc zero)) (∃̇
          ((var zero ∈̇ var (suc (suc (suc zero)))) ∧̇
            (subsetAt zero (suc (suc zero)) ∧̇ subsetAt zero (suc zero))))))))

    filter-reading : (F : S) → ((F ∷ []) ⊨ filterFormula) ≡ IsFilter F
    filter-reading F = Ω♯≡ (λ h → h) (λ h → h)

    properFormula : Formula S 1
    properFormula = ¬̇ (con (fst ⊥ᴮ) ∈̇ var zero)

    proper-reading : (F : S) → ((F ∷ []) ⊨ properFormula) ≡ Proper F
    proper-reading F = Ω♯≡ (λ h → h) (λ h → h)

    principalFormula : Pt B → Formula S 1
    principalFormula b = ∀̇∈ (con (fst b)) (var zero ∈̇ var (suc zero))

    principal : Pt B → S
    principal b = ℩ (separate B (principalFormula b))

    principal-reading : (b : Pt B) (p : S)
      → (p ∈ˢ principal b) ≡ ((p ∈ˢ B) ∧̃ (fst b ⊆ˢ p))
    principal-reading b p = ℩-spec (separate B (principalFormula b)) p

    principal-self : (b : Pt B) → ⟨ fst b ∈ˢ principal b ⟩♯
    principal-self b = subst ⟨_⟩♯ (sym (principal-reading b (fst b))) (snd b , ≤ᴮ-refl b)

    principal-filter : (b : Pt B) → ⟨ IsFilter (principal b) ⟩♯
    principal-filter b = bounded , top , upward , directed
      where
      bounded : ⟨ principal b ⊆ˢ B ⟩♯
      bounded p hp = fst (subst ⟨_⟩♯ (principal-reading b p) hp)

      top : ⟨ fst ⊤ᴮ ∈ˢ principal b ⟩♯
      top = subst ⟨_⟩♯ (sym (principal-reading b (fst ⊤ᴮ))) (snd ⊤ᴮ , ⊤-greatest b)

      upward : (p : S) → ⟨ p ∈ˢ principal b ⟩♯ → (q : S) → ⟨ q ∈ˢ B ⟩♯
        → ⟨ p ⊆ˢ q ⟩♯ → ⟨ q ∈ˢ principal b ⟩♯
      upward p hp q hq below = subst ⟨_⟩♯ (sym (principal-reading b q))
        (hq , λ x hx → below x (snd (subst ⟨_⟩♯ (principal-reading b p) hp) x hx))

      directed : (p : S) → ⟨ p ∈ˢ principal b ⟩♯ → (q : S) → ⟨ q ∈ˢ principal b ⟩♯
        → ⟨ ∃̄[ r ∶ S ] (r ∈ˢ principal b) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)) ⟩♯
      directed p hp q hq = ∣ fst b , principal-self b ,
        snd (subst ⟨_⟩♯ (principal-reading b p) hp) , snd (subst ⟨_⟩♯ (principal-reading b q) hq) ∣¬¬

    principal-proper : (b : Pt B) → Proper (principal b) ≡ Nonzero b
    principal-proper b = Ω♯≡
      (λ proper same → proper (subst (λ u → ⟨ fst u ∈ˢ principal b ⟩♯) same (principal-self b)))
      (λ nonzero member → nonzero (≤⊥→≡⊥ b (snd (subst ⟨_⟩♯ (principal-reading b (fst ⊥ᴮ)) member))))

    module OnSet (F : S) (filter : ⟨ IsFilter F ⟩♯) where

      Contains : Pt B → Ω♯ (ℓ-suc ℓ)
      Contains p = fst p ∈ˢ F

      contains-top : ⟨ Contains ⊤ᴮ ⟩♯
      contains-top = fst (snd filter)

      contains-upward : (p q : Pt B) → ⟨ Contains p ⟩♯ → ⟨ p ≤ᴮ q ⟩♯ → ⟨ Contains q ⟩♯
      contains-upward p q hp below = fst (snd (snd filter)) (fst p) hp (fst q) (snd q) below

      contains-meet : (p q : Pt B) → ⟨ Contains p ⟩♯ → ⟨ Contains q ⟩♯ → ⟨ Contains (p ⊓ᴮ q) ⟩♯
      contains-meet p q hp hq = rec¬¬ (Contains (p ⊓ᴮ q))
        (λ { (r , hr , rp , rq) → fst (snd (snd filter)) r hr (fst (p ⊓ᴮ q)) (snd (p ⊓ᴮ q))
          (∧̃-glb p q (r , fst filter r hr) rp rq) })
        (snd (snd (snd filter)) (fst p) hp (fst q) hq)

    module AtRelation (R : S)
      (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

      module OnFilter (F : S) (filter : ⟨ IsFilter F ⟩♯) (proper : ⟨ Proper F ⟩♯) where

        predicate : S → Ω♯ (ℓ-suc ℓ)
        predicate p = p ∈ˢ F

        private
          positive : (p : S) → ⟨ predicate p ⟩♯ → ⟨ Positive B (fst ⊥ᴮ) p ⟩♯
          positive p hp = fst filter p hp ,
            λ same → proper (subst (λ q → ⟨ q ∈ˢ F ⟩♯) (reflect p (fst ⊥ᴮ) same) hp)

        decoded : Filter B R (fst ⊥ᴮ) predicate
        decoded = record
          { inhabited = ∣ fst ⊤ᴮ , fst (snd filter) ∣¬¬
          ; proper = positive
          ; upward = λ p q hp hq relation → fst (snd (snd filter)) p hp q (fst hq)
              (snd (snd (subst ⟨_⟩♯ (reading p q) relation)))
          ; directed = λ p q hp hq → map¬¬
              (λ { (r , hr , rp , rq) → r , hr ,
                (fst (positive r hr) , snd (positive r hr) ,
                  subst ⟨_⟩♯ (sym (reading r p)) (fst filter r hr , fst filter p hp , rp)) ,
                (fst (positive r hr) , snd (positive r hr) ,
                  subst ⟨_⟩♯ (sym (reading r q)) (fst filter r hr , fst filter q hq , rq)) })
              (snd (snd (snd filter)) p hp q hq)
          }

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model) Sets.extensional Sets.hasSeparation public
