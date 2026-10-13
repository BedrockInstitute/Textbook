{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenExamples {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( ⊤̇ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.BinaryRelations
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.RegularOpenCompletion
import Forcing.Cohen
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( no-self-member )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model) Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )
  private module Completions = Forcing.RegularOpenCompletion.FromZFC 𝒮 model describes using ( module AtOrder )

  module IndiscreteOnSet (B : S) where

    private module Built = Relations.FromFormula B B ⊤̇ using ( entry-reading; relation )

    R : S
    R = Built.relation

    entry-reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ (q ∈ˢ B))
    entry-reading p q = Built.entry-reading p q ∙ Ω♯≡
      (λ { (hp , hq , _) → hp , hq }) (λ { (hp , hq) → hp , hq , id })

    positive : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Positive B B p ⟩♯
    positive p hp = hp , λ equal → Naturals.no-self-member B
      (subst (λ q → ⟨ q ∈ˢ B ⟩♯) (OrdinaryZFC.equality-reflects model p B equal) hp)

    order : ConditionOrder B R B
    order = record
      { reflexive = λ p hp → subst ⟨_⟩♯ (sym (entry-reading p p)) (hp , hp)
      ; transitive = λ p q r hp hq hr first second → subst ⟨_⟩♯ (sym (entry-reading p r)) (hp , hr)
      ; zero-only = λ p hp incoming → ⊥*-rec (Naturals.no-self-member B
          (snd (subst ⟨_⟩♯ (entry-reading p B) incoming)))
      }

    module Completion = Completions.AtOrder B R B order using ( principal; principal-member; module Algebra )
    module Algebra = Completion.Algebra using ( bounded; positives-reading; top; ≤-antisym )

    principal-top : (p : S) → ⟨ p ∈ˢ B ⟩♯ → Completion.principal p ≡ Algebra.top
    principal-top p hp = Algebra.≤-antisym (Completion.principal p) Algebra.top
      (Algebra.bounded (Completion.principal p))
      (λ r hr → Completion.principal-member p r (positive p hp)
        (fst (subst ⟨_⟩♯ (Algebra.positives-reading r) hr) ,
          snd (subst ⟨_⟩♯ (Algebra.positives-reading r) hr) ,
          subst ⟨_⟩♯ (sym (entry-reading r p))
            (fst (subst ⟨_⟩♯ (Algebra.positives-reading r) hr) , hp)))

  module TwoConditions where

    private module Bits = Forcing.Cohen.FromZFC 𝒮 model describes using ( bit-distinct; bits; one-bit; one-member; zero-bit; zero-member )
    module Indiscrete = IndiscreteOnSet Bits.bits using ( R; entry-reading; principal-top; module Completion )

    p q : S
    p = Bits.zero-bit
    q = Bits.one-bit

    distinct : ⟨ (p ≈ˢ q) ⇒̃ ⊥̃ ⟩♯
    distinct = Bits.bit-distinct

    both-directions : ⟨ Entry p q Indiscrete.R ∧̃ Entry q p Indiscrete.R ⟩♯
    both-directions = subst ⟨_⟩♯ (sym (Indiscrete.entry-reading p q)) (Bits.zero-member , Bits.one-member) ,
      subst ⟨_⟩♯ (sym (Indiscrete.entry-reading q p)) (Bits.one-member , Bits.zero-member)

    identified : Indiscrete.Completion.principal p ≡ Indiscrete.Completion.principal q
    identified = Indiscrete.principal-top p Bits.zero-member ∙ sym (Indiscrete.principal-top q Bits.one-member)
