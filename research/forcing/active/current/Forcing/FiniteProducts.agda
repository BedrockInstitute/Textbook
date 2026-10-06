{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FiniteProducts {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( KPair; unary; unary-reading )
open import Forcing.Products 𝒮 using ( Product; Cartesian; cartesianAt )
open import Forcing.FiniteSets 𝒮 using ( Finite; finiteAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.FiniteInduction
import Forcing.FiniteUnions
import Forcing.ProductBounds
import Forcing.SetFunctions

open hPropView 𝒮
open At S id using ( _⊨_ )

ProductFinite : S → S → S → hProp ℓ
ProductFinite ω Y X = ∀[ P ∶ S ] Cartesian X Y P ⇒ Finite ω P

private
  schema : Formula S 3
  schema = ∀̇ (cartesianAt (suc zero) (suc (suc zero)) zero ⇒̇ finiteAt (suc (suc (suc zero))) zero)

productFiniteFormula : S → S → Formula S 1
productFiniteFormula ω Y = unary schema (Y ∷ ω ∷ [])

product-finite-reading : (ω Y X : S)
  → ((X ∷ []) ⊨ productFiniteFormula ω Y) ≡ ProductFinite ω Y X
product-finite-reading ω Y X = unary-reading schema (Y ∷ ω ∷ []) X

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( extensional )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( zero-empty; zero-set; natural-unique )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models lem using ( insert; insert-reading; module OnNaturals )
  private module Induction = Forcing.FiniteInduction.FromTheory 𝒮 reflect realize models lem using ( module OnNaturals )
  private module Unions = Forcing.FiniteUnions.FromTheory 𝒮 reflect realize models lem using ( combine; combine-left; combine-reading; combine-right; module OnNaturals )
  private module Products = Forcing.ProductBounds.FromTheory 𝒮 reflect realize models using ( cartesian; cartesian-law; cartesian-reading; module Row )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( inclusion )
  open Products public using ( cartesian; cartesian-reading; cartesian-law )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩) where

    private module Finite = FiniteSets.OnNaturals ω natural using ( finite-bound; finite-empty )
    private module FiniteInduction = Induction.OnNaturals ω natural using ( formula-induction )
    private module FiniteUnions = Unions.OnNaturals ω natural using ( finite-combine )

    finite-product : (X Y P : S) → ⟨ Finite ω X ⟩ → ⟨ Finite ω Y ⟩
      → ⟨ Cartesian X Y P ⟩ → ⟨ Finite ω P ⟩
    finite-product X Y P finiteX finiteY law = subst ⟨_⟩ (product-finite-reading ω Y X)
      (FiniteInduction.formula-induction (productFiniteFormula ω Y) base step X finiteX) P law
      where
      base : ⟨ (Naturals.zero-set ∷ []) ⊨ productFiniteFormula ω Y ⟩
      base = subst ⟨_⟩ (sym (product-finite-reading ω Y Naturals.zero-set))
        (λ A law → Finite.finite-empty A (λ p hp → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (x , hx , values) → Naturals.zero-empty x hx }) (fst (law p) hp)))

      step : (A a : S) → ⟨ Finite ω A ⟩ → ⟨ (A ∷ []) ⊨ productFiniteFormula ω Y ⟩
        → ⟨ (FiniteSets.insert A a ∷ []) ⊨ productFiniteFormula ω Y ⟩
      step A a finiteA previous = subst ⟨_⟩ (sym (product-finite-reading ω Y (FiniteSets.insert A a)))
        (λ D law → subst (λ C → ⟨ Finite ω C ⟩) (sym (same D law))
          (FiniteUnions.finite-combine old Row.row finiteOld finiteRow))
        where
        module Row = Products.Row a Y using ( bound; row; row-reading )
        old = cartesian A Y
        joined = Unions.combine old Row.row

        finiteOld : ⟨ Finite ω old ⟩
        finiteOld = subst ⟨_⟩ (product-finite-reading ω Y A) previous old (cartesian-law A Y)

        finiteRow : ⟨ Finite ω Row.row ⟩
        finiteRow = Finite.finite-bound Row.row Y Row.bound finiteY

        forward : (p : S) → ⟨ Product (FiniteSets.insert A a) Y p ⟩ → ⟨ p ∈ˢ joined ⟩
        forward p = rec₁ ⟨ p ∈ˢ joined ⟩isProp
          (λ { (x , hx , values) → rec₁ ⟨ p ∈ˢ joined ⟩isProp
            (λ { (y , hy , pair) → rec₁ ⟨ p ∈ˢ joined ⟩isProp
              (λ { (inl member) → Unions.combine-left old Row.row p
                    (subst ⟨_⟩ (sym (cartesian-reading A Y p)) ∣ x , member , ∣ y , hy , pair ∣₁ ∣₁)
                 ; (inr equal) → Unions.combine-right old Row.row p
                    (subst ⟨_⟩ (sym (Row.row-reading p)) ∣ y , hy ,
                      subst (λ t → ⟨ KPair p t y ⟩) (reflect x a equal) pair ∣₁) })
              (subst ⟨_⟩ (FiniteSets.insert-reading A a x) hx) }) values })

        backward : (p : S) → ⟨ p ∈ˢ joined ⟩ → ⟨ Product (FiniteSets.insert A a) Y p ⟩
        backward p hp = rec₁ ⟨ Product (FiniteSets.insert A a) Y p ⟩isProp
          (λ { (inl member) → rec₁ ⟨ Product (FiniteSets.insert A a) Y p ⟩isProp
              (λ { (x , hx , values) → ∣ x ,
                subst ⟨_⟩ (sym (FiniteSets.insert-reading A a x)) ∣ inl hx ∣₁ , values ∣₁ })
              (subst ⟨_⟩ (cartesian-reading A Y p) member)
             ; (inr member) → map₁ (λ { (y , hy , pair) → a ,
                subst ⟨_⟩ (sym (FiniteSets.insert-reading A a a)) ∣ inr (realize a a refl) ∣₁ ,
                ∣ y , hy , pair ∣₁ }) (subst ⟨_⟩ (Row.row-reading p) member) })
          (subst ⟨_⟩ (Unions.combine-reading old Row.row p) hp)

        same : (D : S) → ⟨ Cartesian (FiniteSets.insert A a) Y D ⟩ → D ≡ joined
        same D law = Sets.extensional (λ p → ⇔toPath
          (λ hp → forward p (fst (law p) hp)) (λ hp → snd (law p) (backward p hp)))

    finite-cartesian : (X Y : S) → ⟨ Finite ω X ⟩ → ⟨ Finite ω Y ⟩ → ⟨ Finite ω (cartesian X Y) ⟩
    finite-cartesian X Y finiteX finiteY = finite-product X Y (cartesian X Y)
      finiteX finiteY (cartesian-law X Y)

    finite-natural : (n : S) → ⟨ n ∈ˢ ω ⟩ → ⟨ Finite ω n ⟩
    finite-natural n hn = ∣ n , hn , Functions.inclusion n n (λ x hx → hx) ∣₁

    finite-square-bound : (n : S) → ⟨ n ∈ˢ ω ⟩
      → ⟨ ∃[ m ∶ S ] (m ∈ˢ ω) ⊓ CardinalLE (cartesian n n) m ⟩
    finite-square-bound n hn = finite-cartesian n n (finite-natural n hn) (finite-natural n hn)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
