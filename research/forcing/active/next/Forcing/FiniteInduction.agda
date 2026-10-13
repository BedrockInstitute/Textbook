{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteInduction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; var; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE; cardinalLEAt )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.Infinity 𝒮 using ( Empty )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryFinite
import Forcing.SetFunctions
import Forcing.FiniteDeletion
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Bound : Formula S 1 → S → Ω♯ (ℓ-suc ℓ)
Bound φ n = ∀̃[ X ∶ S ] CardinalLE X n ⇒̃ ((X ∷ []) ⊨ φ)

private
  under : Fin 1 → Term S 2
  under zero = var zero

boundFormula : Formula S 1 → Formula S 1
boundFormula φ = ∀̇ (cardinalLEAt zero (suc zero) ⇒̇ instantiate under φ)

bound-reading : (φ : Formula S 1) (n : S) → ((n ∷ []) ⊨ boundFormula φ) ≡ Bound φ n
bound-reading φ n = cong (λ P → ∀̃[ X ∶ S ] CardinalLE X n ⇒̃ P X)
  (funExt (λ X → instantiate-reading under φ (X ∷ n ∷ []) (X ∷ []) (λ { zero → refl })))

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( empty-unique; formula-induction; omega-natural; successor; zero-empty; zero-set; ω; natural-unique )
  private module FiniteSets = Forcing.OrdinaryFinite.FromTheory 𝒮 reflect realize models describes using ( insert; insert-reading )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds )
  private module Deletion = Forcing.FiniteDeletion.FromTheory 𝒮 reflect realize models describes using ( delete-bound; erase; erase-law; reinsert )
  open FiniteSets public using ( insert; insert-reading )

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private
      same : Naturals.ω ≡ ω
      same = Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural

    formula-induction : (φ : Formula S 1) → ⟨ (Naturals.zero-set ∷ []) ⊨ φ ⟩♯
      → ((X a : S) → ⟨ Finite ω X ⟩♯ → ⟨ (X ∷ []) ⊨ φ ⟩♯ → ⟨ (insert X a ∷ []) ⊨ φ ⟩♯)
      → (X : S) → ⟨ Finite ω X ⟩♯ → ⟨ (X ∷ []) ⊨ φ ⟩♯
    formula-induction φ base step X = rec¬¬ ((X ∷ []) ⊨ φ)
      (λ { (n , hn , bound) → all n (subst (λ w → ⟨ n ∈ˢ w ⟩♯) (sym same) hn) X bound })
      where
      empty-case : (E : S) → ⟨ Empty E ⟩♯ → ⟨ (E ∷ []) ⊨ φ ⟩♯
      empty-case E empty = subst (λ A → ⟨ (A ∷ []) ⊨ φ ⟩♯)
        (sym (Naturals.empty-unique E empty)) base

      zero-case : ⟨ Bound φ Naturals.zero-set ⟩♯
      zero-case A = rec¬¬ ((A ∷ []) ⊨ φ) (λ { (F , injection) → empty-case A
        (λ x hx → rec¬¬ ⊥̃ (λ { (y , entry) → Naturals.zero-empty y
          (snd (Functions.entry-bounds A Naturals.zero-set F x y (fst (fst injection)) entry)) })
          (fst (snd (fst injection)) x hx)) })

      successor-case : (n : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ Bound φ n ⟩♯
        → ⟨ Bound φ (Naturals.successor n) ⟩♯
      successor-case n hn previous A bound = byCases (∃̄[ a ∶ S ] a ∈ˢ A) ((A ∷ []) ⊨ φ)
        (λ member → rec¬¬ ((A ∷ []) ⊨ φ)
          (λ { (a , ha) → subst (λ Y → ⟨ (Y ∷ []) ⊨ φ ⟩♯) (Deletion.reinsert A a ha)
            (step (Deletion.erase A a) a
              ∣ n , subst (λ w → ⟨ n ∈ˢ w ⟩♯) same hn , smaller a ha ∣¬¬
              (previous (Deletion.erase A a) (smaller a ha))) }) member)
        λ missing → empty-case A (λ a ha → (missing ∣ a , ha ∣¬¬))
        where
        smaller : (a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ CardinalLE (Deletion.erase A a) n ⟩♯
        smaller a ha = Deletion.delete-bound A (Deletion.erase A a) a n bound ha (Deletion.erase-law A a)

      all : (n : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ Bound φ n ⟩♯
      all n hn = subst ⟨_⟩♯ (bound-reading φ n)
        (Naturals.formula-induction (boundFormula φ)
          (subst ⟨_⟩♯ (sym (bound-reading φ Naturals.zero-set)) zero-case)
          (λ k hk body → subst ⟨_⟩♯ (sym (bound-reading φ (Naturals.successor k)))
            (successor-case k hk (subst ⟨_⟩♯ (bound-reading φ k) body))) n hn)

    inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (φ : Formula K 1)
      → ⟨ At._⊨_ K ι (Naturals.zero-set ∷ []) φ ⟩♯
      → ((X a : S) → ⟨ Finite ω X ⟩♯ → ⟨ At._⊨_ K ι (X ∷ []) φ ⟩♯
        → ⟨ At._⊨_ K ι (insert X a ∷ []) φ ⟩♯)
      → (X : S) → ⟨ Finite ω X ⟩♯ → ⟨ At._⊨_ K ι (X ∷ []) φ ⟩♯
    inductionWithConstants ι φ base step X finite = subst ⟨_⟩♯ (⊨-map 𝒮 (stableTruth _) ι id φ (X ∷ []))
      (formula-induction (mapFo ι φ)
        (subst ⟨_⟩♯ (sym (⊨-map 𝒮 (stableTruth _) ι id φ (Naturals.zero-set ∷ []))) base)
        (λ Y a finite body → subst ⟨_⟩♯ (sym (⊨-map 𝒮 (stableTruth _) ι id φ (insert Y a ∷ [])))
          (step Y a finite (subst ⟨_⟩♯ (⊨-map 𝒮 (stableTruth _) ι id φ (Y ∷ [])) body))) X finite)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
