{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.SubsetOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.BinaryRelations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

reverseSubsetFormula : Formula S 2
reverseSubsetFormula = ∀̇∈ (var (suc zero)) (var zero ∈̇ var (suc zero))

reverse-subset-reading : (p q : S) → ((p ∷ q ∷ []) ⊨ reverseSubsetFormula) ≡ (q ⊆ˢ p)
reverse-subset-reading p q = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( no-self-member; natural-unique )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )

  module OnSet (B : S) where

    private module Built = Relations.FromFormula B B reverseSubsetFormula using ( entry-reading; relation )

    relation : S
    relation = Built.relation

    entry-reading : (p q : S) → Entry p q relation ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (q ⊆ˢ p)))
    entry-reading p q = Built.entry-reading p q

    positive : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Positive B B p ⟩♯
    positive p hp = hp , λ same → Naturals.no-self-member B
      (subst (λ x → ⟨ x ∈ˢ B ⟩♯) (reflect p B same) hp)

    order : ConditionOrder B relation B
    ConditionOrder.reflexive order p hp = subst ⟨_⟩♯ (sym (entry-reading p p)) (hp , hp , λ x hx → hx)
    ConditionOrder.transitive order p q r hp hq hr first second =
      subst ⟨_⟩♯ (sym (entry-reading p r)) (hp , hr , λ x hx →
        snd (snd (subst ⟨_⟩♯ (entry-reading p q) first)) x
          (snd (snd (subst ⟨_⟩♯ (entry-reading q r) second)) x hx))
    ConditionOrder.zero-only order p hp incoming = ⊥*-rec
      (Naturals.no-self-member B (fst (snd (subst ⟨_⟩♯ (entry-reading p B) incoming))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
