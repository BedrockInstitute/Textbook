{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 3, items 2 and 4, and the audit lemma for B):
--   (D1) the description axiom is the book's own sheaf condition one level up,
--        Description = isSheaf (ℓ-suc ℓ) V♯, and it is equivalent to Sheaf⁺ V♯ and to
--        Extraction V♯ ("a set uniquely determined in the ¬¬ sense exists");
--   (D2) NullResizing → Description → StableResizing (its place among the atoms);
--   (D3) E passes to every subclass cut out by a stable predicate (L, grounds, names);
--   (D4) carriers valued in Ω⁺ (classes, class names, A → Ω⁺ for any A) and their
--        stable subtypes are (ℓ+1)-sheaves with no assumption.  NOTE: for a carrier of
--        level ℓ+2 this does NOT yield E by the A0 argument, because the witness
--        proposition Σ y. φ y lives at ℓ+2 and cannot be glued along; see Sheafified.agda
--        for the carriers where E is nevertheless free (those ¬¬-covered by V♯).
--   (D5) the least-element lemma: on V♯ with Description, every ¬¬-inhabited stable
--        predicate whose members are ordinals (¬¬-trichotomous for ∈) has a least member,
--        as data.  This is the shape of the audited sites ExistentialReflection.pick,
--        HullCounting.ls, WellOrder.Base.Least, CardinalRepresentative, Assembly, LeastWitnessMap.
open import Base.Prelude
module Description {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; isIrrefutable; isSheaf; isSheafΠ; isSheafΣnull; isSheafHProp♯; ⟨_⟩♯; null¬ )
open import Base.InternalClassical using ( null→stableˢ )
open import Base.Resizing using ( NullResizing; StableResizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; Path♯; nullPath; locallySmall; isSheafV♯; ∈-induction )
open import StableLogic {ℓ}
open import ExtractionTransfer {ℓ}
  using ( Extraction; Unique; Sheaf⁺; sheaf→extraction; extraction→sheaf; module Names )
import StableTruth
open import UniformCollapse {ℓ} using ( nr→extraction; sheaf⁺→isSheaf )

open import Cubical.Foundations.Equiv using ( invEq; secEq )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- V♯ is a set with stable identity (small copies of its equality, no assumption)

isSetV♯ : isSet V♯
isSetV♯ = ZFStructure.isSetS 𝒮̃ᵥ

stableV♯ : Stable≡ V♯
stableV♯ x y = null→stableˢ (Path♯ x y) (locallySmall x y) (nullPath x y)

------------------------------------------------------------------------
-- (D1) the description axiom and its equivalent forms

Description : Type (ℓ-suc (ℓ-suc ℓ))
Description = isSheaf (ℓ-suc ℓ) V♯

description→sheaf⁺ : Description → Sheaf⁺ V♯
description→sheaf⁺ d P irr h = invEq e h , λ p → cong (λ f → f p) (secEq e h)
  where e = (λ (y : V♯) (_ : ⟨ P ⟩) → y) , d P irr

sheaf⁺→description : Sheaf⁺ V♯ → Description
sheaf⁺→description = sheaf⁺→isSheaf V♯ isSetV♯ stableV♯

description→E : Description → Extraction V♯
description→E d = sheaf→extraction V♯ (description→sheaf⁺ d)

E→description : Extraction V♯ → Description
E→description ex = sheaf⁺→description (extraction→sheaf V♯ isSetV♯ stableV♯ ex)

------------------------------------------------------------------------
-- (D2) between the atoms

nr→description : NullResizing ℓ → Description
nr→description nr = E→description (nr→extraction nr V♯ isSheafV♯)

description→sr : Description → StableResizing ℓ
description→sr d = StableTruth.extraction→sr (description→E d)

------------------------------------------------------------------------
-- (D3) subclasses cut out by a stable predicate inherit E (ExtractionTransfer A1)

E-subclass : Description → (P : V♯ → Ω⁺) → Extraction (Σ[ v ∶ V♯ ] ⟨ P v ⟩♯)
E-subclass d P = Names.restrict V♯ P (description→E d)

------------------------------------------------------------------------
-- (D4) Ω⁺-valued carriers at level ℓ+2 are (ℓ+1)-sheaves for free

sheafClass : ∀ {ℓa} (A : Type ℓa) → isSheaf (ℓ-suc ℓ) (A → Ω⁺)
sheafClass A = isSheafΠ λ _ → isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ}

sheafSub : ∀ {ℓx} (X : Type ℓx) → isSheaf (ℓ-suc ℓ) X → (P : X → Ω⁺)
         → isSheaf (ℓ-suc ℓ) (Σ[ x ∶ X ] ⟨ P x ⟩♯)
sheafSub X sX P = isSheafΣnull sX (λ x → P x .fst) (λ x → P x .snd)

------------------------------------------------------------------------
-- (D5) least elements from the description axiom: no search, no decision procedure

module LeastV (ex : Extraction V♯) (Ord : V♯ → Ω⁺)
  (tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → (((x ∈ᵗ y) ⊎ ((x ≡ y) ⊎ (y ∈ᵗ x))) → ⊥₀) → ⊥₀) where

  IsLeast : (V♯ → Ω⁺) → V♯ → Ω⁺
  IsLeast φ x = φ x ∧⁺ ∀⁺ λ y → φ y ⇒⁺ ¬⁺ ((y ∈ x) .fst)

  least : (φ : V♯ → Ω⁺) → ((x : V♯) → ⟨ φ x ⟩♯ → ⟨ Ord x ⟩♯)
        → isIrrefutable (Σ[ x ∶ V♯ ] ⟨ φ x ⟩♯) → Σ[ x ∶ V♯ ] ⟨ IsLeast φ x ⟩♯
  least φ ord nn = ex (IsLeast φ) unique exists
    where
    unique : Unique (IsLeast φ)
    unique x x' (p , m) (p' , m') = stableV♯ x x' λ k →
      tri x x' (ord x p) (ord x' p') (⊎-rec (m' x p) (⊎-rec k (m x' p')))
    -- if no least member existed, induction along membership would empty the predicate
    none : ((Σ[ x ∶ V♯ ] ⟨ IsLeast φ x ⟩♯) → ⊥₀) → (x : V♯) → ⟨ φ x ⟩♯ → ⊥₀
    none k = ∈-induction (λ x → (⟨ φ x ⟩♯ → ⊥₀) , isProp→ isProp⊥) (λ x → null¬ ℓ ⟨ φ x ⟩♯)
      λ x ih p → k (x , p , λ y q l → ih y l q)
    exists : isIrrefutable (Σ[ x ∶ V♯ ] ⟨ IsLeast φ x ⟩♯)
    exists k = nn λ v → none k (v .fst) (v .snd)
