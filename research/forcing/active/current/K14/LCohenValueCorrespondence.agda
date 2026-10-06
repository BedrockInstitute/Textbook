{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K14.LCohenValueCorrespondence {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import L.Constructible {ℓ} using ( 𝒮ʟ )
open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Names 𝒮ʟ using ( Name )
open import Forcing.BooleanAlgebra 𝒮ʟ using ( Pt; Lattice; _≤ᴮ_ )
open import Forcing.AxiomSyntax using ( PureFormula; ZFCAxiom; zfcSentence )
open import Forcing.Continuum 𝒮ʟ using ( notContinuumSentence )
import Forcing.Cohen
import Forcing.FormulaCode
import Forcing.BooleanAxiomValues
import K14.LCohenGround
import Forcing.CohenPureValues

open hPropView 𝒮ʟ
private module Ground = K14.LCohenGround {ℓ} lem using ( B; R; complement; complete; ground; lattice; not-continuum-top; reading; value; κ )
module Cohen = Forcing.Cohen.FromZFC.OnCardinal 𝒮ʟ Ground.ground lem Ground.κ using ( carrier; relation )
module Poset = Forcing.FormulaCode.Parameters.WithConstants 𝒮ʟ Cohen.carrier Cohen.relation Cohen.carrier ⊥₀ ⊥₀-rec using ( Forces )

principal : S → Pt Ground.B
principal = Forcing.CohenPureValues.FromZFC.OnCardinal.principal 𝒮ʟ Ground.ground lem Ground.κ

image : ∀ {n} → Vec S n → Vec S n
image = Forcing.CohenPureValues.FromZFC.OnCardinal.image 𝒮ʟ Ground.ground lem Ground.κ

Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
Named γ = ∀ i → ⟨ Name Cohen.carrier (lookup i γ) ⟩

forcing-value : ∀ {n} (φ : PureFormula n) (γ : Vec S n) → Named γ
  → (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → Poset.Forces φ γ p ≡ (_≤ᴮ_ {a = Ground.B} (principal p) (Ground.value φ (image γ)))
forcing-value = Forcing.CohenPureValues.FromZFC.OnCardinal.WithReading.forcing-value
  𝒮ʟ Ground.ground lem Ground.κ Ground.reading


opaque
  Forces : ∀ {n} → PureFormula n → Vec S n → S → hProp (ℓ-suc ℓ)
  Forces = Poset.Forces

  forces-reading : ∀ {n} (φ : PureFormula n) (γ : Vec S n) (p : S)
    → Forces φ γ p ≡ Poset.Forces φ γ p
  forces-reading φ γ p = refl

  forced-from-top : ∀ {n} (φ : PureFormula n) (γ : Vec S n) → Named γ
    → Ground.value φ (image γ) ≡ Lattice.⊤ᴮ Ground.lattice
    → (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Forces φ γ p ⟩
  forced-from-top = Forcing.CohenPureValues.FromZFC.OnCardinal.WithReading.forced-from-top
    𝒮ʟ Ground.ground lem Ground.κ Ground.reading

not-continuum-forced : (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Forces notContinuumSentence [] p ⟩
not-continuum-forced = forced-from-top notContinuumSentence [] (λ ()) Ground.not-continuum-top

zfc-forced : (axiom : ZFCAxiom) (p : S) → ⟨ p ∈ˢ Cohen.carrier ⟩ → ⟨ Forces (zfcSentence axiom) [] p ⟩
zfc-forced axiom = forced-from-top (zfcSentence axiom) [] (λ ())
  (Forcing.BooleanAxiomValues.FromZFC.AtAlgebra.zfc-top
    𝒮ʟ Ground.ground lem Ground.B Ground.lattice Ground.complement Ground.complete Ground.R Ground.reading axiom)
