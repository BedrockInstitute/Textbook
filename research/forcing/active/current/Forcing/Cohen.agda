{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Cohen {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Generic 𝒮 using ( GlobalDense )
open import Forcing.Coding 𝒮 using ( Entry )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.Products
import Forcing.FiniteFunctionOrder

open hPropView 𝒮

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( omega-natural; successor; successor-spec; zero-empty; zero-set; ω; natural-unique )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair; unordered; unordered-spec )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian-reading; cartesian )
  private module Orders = Forcing.FiniteFunctionOrder.FromTheory 𝒮 reflect realize models lem using ( module OnSets )

  zero-bit : S
  zero-bit = Naturals.zero-set

  one-bit : S
  one-bit = Naturals.successor zero-bit

  bits : S
  bits = Pairing.unordered zero-bit one-bit

  bits-reading : (x : S) → (x ∈ˢ bits) ≡ ((x ≈ˢ zero-bit) ⊔ (x ≈ˢ one-bit))
  bits-reading = Pairing.unordered-spec zero-bit one-bit

  zero-member : ⟨ zero-bit ∈ˢ bits ⟩
  zero-member = subst ⟨_⟩ (sym (bits-reading zero-bit)) ∣ inl (realize zero-bit zero-bit refl) ∣₁

  one-member : ⟨ one-bit ∈ˢ bits ⟩
  one-member = subst ⟨_⟩ (sym (bits-reading one-bit)) ∣ inr (realize one-bit one-bit refl) ∣₁

  bit-distinct : ⟨ (zero-bit ≈ˢ one-bit) ⇒ ⊥ {ℓ} ⟩
  bit-distinct same = Naturals.zero-empty zero-bit
    (subst (λ a → ⟨ zero-bit ∈ˢ a ⟩) (sym (reflect zero-bit one-bit same))
      (subst ⟨_⟩ (sym (Naturals.successor-spec zero-bit zero-bit)) ∣ inr (realize zero-bit zero-bit refl) ∣₁))

  module OnCardinal (κ : S) where

    coordinates : S
    coordinates = Products.cartesian κ Naturals.ω

    module Order = Orders.OnSets Naturals.ω coordinates bits Naturals.omega-natural using ( base; base-member; base-positive; carrier; carrier-reading; common-extension; common-value; coordinate-dense; coordinate-set; coordinate-set-reading; entry-monotone; entry-reading; greatest; order; positive; relation; module AtGeneric; module Maps )
    open Order public using
      ( carrier; relation; carrier-reading; entry-reading; order; positive; base; base-member; base-positive; greatest
      ; coordinate-set; coordinate-set-reading; entry-monotone; common-extension; module AtGeneric )

    coordinate : S → S → S
    coordinate = Pairing.ordered

    coordinate-member : (i n : S) → ⟨ i ∈ˢ κ ⟩ → ⟨ n ∈ˢ Naturals.ω ⟩ → ⟨ coordinate i n ∈ˢ coordinates ⟩
    coordinate-member i n hi hn = subst ⟨_⟩ (sym (Products.cartesian-reading κ Naturals.ω (coordinate i n)))
      ∣ i , hi , ∣ n , hn , Pairing.ordered-pair i n ∣₁ ∣₁

    coordinate-dense : (x : S) → ⟨ x ∈ˢ coordinates ⟩
      → ⟨ GlobalDense carrier relation carrier (coordinate-set x) ⟩
    coordinate-dense x hx = Order.coordinate-dense x zero-bit hx zero-member

    opposite-incompatible : (r p q x : S) → ⟨ r ∈ˢ carrier ⟩
      → ⟨ Entry r p relation ⟩ → ⟨ Entry r q relation ⟩
      → ⟨ Entry x zero-bit p ⟩ → ⟨ Entry x one-bit q ⟩ → ⟨ ⊥ {ℓ} ⟩
    opposite-incompatible r p q x hr first second zero-entry one-entry =
      bit-distinct (Order.common-value r p q x zero-bit one-bit hr first second zero-entry one-entry)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) lem public
