{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RelationFibers {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.AxiomSyntax using ( iff )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.PowerSyntax 𝒮 using ( Power; powerAt )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE; cardinalLEAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.Fibers
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

RelationFiber : S → S → S → S → Ω♯ (ℓ-suc ℓ)
RelationFiber W G i D = (D ⊆ˢ W) ∧̃ (∀̃[ n ∶ S ] (n ∈ˢ W) ⇒̃
  ((Entry i n G ⇒̃ (n ∈ˢ D)) ∧̃ ((n ∈ˢ D) ⇒̃ Entry i n G)))

RowAgreement : S → S → S → S → Ω♯ (ℓ-suc ℓ)
RowAgreement W G i j = ∀̃[ n ∶ S ] (n ∈ˢ W) ⇒̃
  ((Entry i n G ⇒̃ Entry j n G) ∧̃ (Entry j n G ⇒̃ Entry i n G))

SeparatedRows : S → S → S → Ω♯ (ℓ-suc ℓ)
SeparatedRows A W G = ∀̃[ i ∶ S ] (i ∈ˢ A) ⇒̃
  (∀̃[ j ∶ S ] (j ∈ˢ A) ⇒̃ (RowAgreement W G i j ⇒̃ (i ≈ˢ j)))

PowerInjection : S → S → Ω♯ (ℓ-suc ℓ)
PowerInjection A W = ∃̄[ P ∶ S ] Power P W ∧̃ CardinalLE A P

relationFiberAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
relationFiberAt W G i D = (∀̇∈ (var D) (var zero ∈̇ var (suc W))) ∧̇
  (∀̇∈ (var W) (iff (entryAt (suc i) zero (suc G)) (var zero ∈̇ var (suc D))))

rowAgreementAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
rowAgreementAt W G i j = ∀̇∈ (var W)
  (iff (entryAt (suc i) zero (suc G)) (entryAt (suc j) zero (suc G)))

separatedRowsAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
separatedRowsAt A W G = ∀̇∈ (var A) (∀̇∈ (var (suc A))
  (rowAgreementAt (suc (suc W)) (suc (suc G)) (suc zero) zero ⇒̇ (var (suc zero) ≐ var zero)))

powerInjectionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Formula K n
powerInjectionAt A W = ∃̇ (powerAt zero (suc W) ∧̇ cardinalLEAt (suc A) zero)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  private module Semantics = At K ι using ( _⊨_ )

  fiber-reading : ∀ {n} (W G i D : Fin n) (γ : Vec S n)
    → Semantics._⊨_ γ (relationFiberAt W G i D)
      ≡ RelationFiber (lookup W γ) (lookup G γ) (lookup i γ) (lookup D γ)
  fiber-reading W G i D γ = Ω♯≡ (λ h → h) (λ h → h)

  agreement-reading : ∀ {n} (W G i j : Fin n) (γ : Vec S n)
    → Semantics._⊨_ γ (rowAgreementAt W G i j)
      ≡ RowAgreement (lookup W γ) (lookup G γ) (lookup i γ) (lookup j γ)
  agreement-reading W G i j γ = Ω♯≡ (λ h → h) (λ h → h)

  separated-reading : ∀ {n} (A W G : Fin n) (γ : Vec S n)
    → Semantics._⊨_ γ (separatedRowsAt A W G) ≡ SeparatedRows (lookup A γ) (lookup W γ) (lookup G γ)
  separated-reading A W G γ = Ω♯≡ (λ h → h) (λ h → h)

  injection-reading : ∀ {n} (A W : Fin n) (γ : Vec S n)
    → Semantics._⊨_ γ (powerInjectionAt A W) ≡ PowerInjection (lookup A γ) (lookup W γ)
  injection-reading A W γ = Ω♯≡ (λ h → h) (λ h → h)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  private module Fibers = Forcing.Fibers.FromZFC 𝒮 model describes using ( module Family )

  entryFormula : S → Formula S 2
  entryFormula G = binary (entryAt zero (suc zero) (suc (suc zero))) (G ∷ [])

  entry-reading : (G i n : S) → ((i ∷ n ∷ []) ⊨ entryFormula G) ≡ Entry i n G
  entry-reading G i n = binary-reading (entryAt zero (suc zero) (suc (suc zero))) (G ∷ []) i n

  from-fiber : (W G i D : S) → ⟨ Forcing.Fibers.Fiber 𝒮 (entryFormula G) W i D ⟩♯
    → ⟨ RelationFiber W G i D ⟩♯
  from-fiber W G i D law = (λ n hn → fst (fst (law n) hn)) ,
    λ n hn → (λ entry → snd (law n) (hn , subst ⟨_⟩♯ (sym (entry-reading G i n)) entry)) ,
      λ member → subst ⟨_⟩♯ (entry-reading G i n) (snd (fst (law n) member))

  abstract
    fiber-equality : (W G i j D E : S) → ⟨ RelationFiber W G i D ⟩♯
      → ⟨ RelationFiber W G j E ⟩♯ → ⟨ RowAgreement W G i j ⟩♯ → ⟨ D ≈ˢ E ⟩♯
    fiber-equality W G i j D E left right agree = equality-realizes D E
      (Sets.extensional (λ n → Ω♯≡
        (λ hD → let hn = fst left n hD in fst (snd right n hn)
          (fst (agree n hn) (snd (snd left n hn) hD)))
        (λ hE → let hn = fst right n hE in fst (snd left n hn)
          (snd (agree n hn) (snd (snd right n hn) hE)))))

    same-fiber-agreement : (W G i j D : S) → ⟨ RelationFiber W G i D ⟩♯
      → ⟨ RelationFiber W G j D ⟩♯ → ⟨ RowAgreement W G i j ⟩♯
    same-fiber-agreement W G i j D left right n hn =
      (λ entry → snd (snd right n hn) (fst (snd left n hn) entry)) ,
      λ entry → snd (snd left n hn) (fst (snd right n hn) entry)

    separated-injection : (A W G : S) → ⟨ SeparatedRows A W G ⟩♯ → ⟨ PowerInjection A W ⟩♯
    separated-injection A W G separated = ∣ Family.power , Family.power-law ,
      ∣ Family.graph , Family.function , injective ∣¬¬ ∣¬¬
      where
      module Family = Fibers.Family A W (entryFormula G) using ( entry-reading; function; graph; power; power-law )

      injective : (i j D : S) → ⟨ Entry i D Family.graph ∧̃ Entry j D Family.graph ⟩♯ → ⟨ i ≈ˢ j ⟩♯
      injective i j D (left , right) = separated i (fst first) j (fst second)
        (same-fiber-agreement W G i j D
          (from-fiber W G i D (snd first)) (from-fiber W G j D (snd second)))
        where
        first : ⟨ (i ∈ˢ A) ∧̃ Forcing.Fibers.Fiber 𝒮 (entryFormula G) W i D ⟩♯
        first = subst ⟨_⟩♯ (Family.entry-reading i D) left

        second : ⟨ (j ∈ˢ A) ∧̃ Forcing.Fibers.Fiber 𝒮 (entryFormula G) W j D ⟩♯
        second = subst ⟨_⟩♯ (Family.entry-reading j D) right
