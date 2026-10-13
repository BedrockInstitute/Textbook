{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Cantor {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ⊥̇; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; Singleton; singletonAt; entryAt; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.PowerSyntax 𝒮 using ( Power )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds; module Defined )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( unordered; unordered-singleton )

  power : S → S
  power A = ℩ (Sets.hasPower A)

  power-law : (A : S) → ⟨ Power (power A) A ⟩♯
  power-law A X = subst ⟨_⟩♯ (℩-spec (Sets.hasPower A) X) , subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower A) X))

  power-unique : (P Q A : S) → ⟨ Power P A ⟩♯ → ⟨ Power Q A ⟩♯ → P ≡ Q
  power-unique P Q A first second = Sets.extensional (λ X → Ω♯≡
    (λ member → snd (second X) (fst (first X) member))
    (λ member → snd (first X) (fst (second X) member)))

  singleton-injection : (A P : S) → ⟨ Power P A ⟩♯ → ⟨ CardinalLE A P ⟩♯
  singleton-injection A P law = ∣ Graph.graph , Graph.function total unique , injective ∣¬¬
    where
    formula : Formula S 2
    formula = singletonAt (suc zero) zero
    reading : (x y : S) → ((x ∷ y ∷ []) ⊨ formula) ≡ Singleton y x
    reading x y = refl
    module Graph = Functions.Defined A P formula using ( entry-reading; function; graph )

    total : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ P) ∧̃ ((x ∷ y ∷ []) ⊨ formula) ⟩♯
    total x hx = ∣ Pairing.unordered x x , snd (law (Pairing.unordered x x))
      (λ u hu → subst (λ v → ⟨ v ∈ˢ A ⟩♯) (sym (reflect u x (snd singleton u hu))) hx) ,
      subst ⟨_⟩♯ (sym (reading x (Pairing.unordered x x))) singleton ∣¬¬
      where
      singleton = Pairing.unordered-singleton x

    unique : (x y z : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ formula ⟩♯
      → ⟨ (x ∷ z ∷ []) ⊨ formula ⟩♯ → ⟨ y ≈ˢ z ⟩♯
    unique x y z hx hy hz = realize y z (Sets.extensional (λ u → Ω♯≡
      (λ member → subst (λ v → ⟨ v ∈ˢ z ⟩♯) (sym (reflect u x (snd first u member))) (fst second))
      (λ member → subst (λ v → ⟨ v ∈ˢ y ⟩♯) (sym (reflect u x (snd second u member))) (fst first))))
      where
      first = subst ⟨_⟩♯ (reading x y) hy
      second = subst ⟨_⟩♯ (reading x z) hz

    injective : (x y t : S) → ⟨ Entry x t Graph.graph ⟩♯ × ⟨ Entry y t Graph.graph ⟩♯ → ⟨ x ≈ˢ y ⟩♯
    injective x y t (hx , hy) = snd second x (fst first)
      where
      first = subst ⟨_⟩♯ (reading x t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx)))
      second = subst ⟨_⟩♯ (reading y t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy)))

  no-power-injection : (A P : S) → ⟨ Power P A ⟩♯ → ⟨ CardinalLE P A ⇒̃ ⊥̃ ⟩♯
  no-power-injection A P law = rec¬¬ ⊥̃ reject
    where
    reject : Σ[ F ∶ S ] ⟨ Injection P A F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    reject (F , injection) = rec¬¬ ⊥̃ point (fst (snd (fst injection)) D member)
      where
      schema : Formula S 3
      schema = ∀̇∈ (var (suc zero)) (entryAt zero (suc zero) (suc (suc (suc zero)))
        ⇒̇ ((var (suc zero) ∈̇ var zero) ⇒̇ ⊥̇))
      formula : Formula S 1
      formula = unary schema (P ∷ F ∷ [])
      body : S → Ω♯ (ℓ-suc ℓ)
      body x = ∀̃[ t ∶ S ] (t ∈ˢ P) ⇒̃ (Entry t x F ⇒̃ ((x ∈ˢ t) ⇒̃ ⊥̃))
      reading : (x : S) → ((x ∷ []) ⊨ formula) ≡ body x
      reading x = unary-reading schema (P ∷ F ∷ []) x
      supplier = Sets.hasSeparation A formula
      D = ℩ supplier
      diagonal : (x : S) → (x ∈ˢ D) ≡ ((x ∈ˢ A) ∧̃ body x)
      diagonal x = ℩-spec supplier x ∙ cong ((x ∈ˢ A) ∧̃_) (reading x)
      member : ⟨ D ∈ˢ P ⟩♯
      member = snd (law D) (λ x hx → fst (subst ⟨_⟩♯ (diagonal x) hx))

      point : Σ[ x ∶ S ] ⟨ Entry D x F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      point (x , entry) = not-member (subst ⟨_⟩♯ (sym (diagonal x)) (bound , excluded))
        where
        bound = snd (Functions.entry-bounds P A F D x (fst (fst injection)) entry)
        not-member : ⟨ (x ∈ˢ D) ⇒̃ ⊥̃ ⟩♯
        not-member hx = snd (subst ⟨_⟩♯ (diagonal x) hx) D member entry hx
        excluded : ⟨ body x ⟩♯
        excluded t ht incoming hx = not-member
          (subst (λ v → ⟨ x ∈ˢ v ⟩♯) (reflect t D (snd injection t D x (incoming , entry))) hx)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
