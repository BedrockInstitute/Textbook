{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalNameValues {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Names 𝒮 using ( Support )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Coverage; module WithRelation )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.EntryInduction
import Forcing.Names
import Forcing.GraphOperations
import Forcing.DefinableRecursion
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

childFormula : Formula S 2
childFormula = ∃̇ (entryAt (suc zero) zero (suc (suc zero)))

private module RecursionSyntax = WithRelation childFormula using ( Before; Compatible; Domain; Graph; Operator )

Body : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Body C F x r = ∃̄[ a ∶ S ] ∃̄[ p ∶ S ] Entry a p x ∧̃ ((p ∈ˢ C) ∧̃ Entry a r F)

bodyAt : ∀ {n} → S → Fin n → Fin n → Fin n → Formula S n
bodyAt C F x r = ∃̇ (∃̇ (entryAt (suc zero) zero (suc (suc x))
  ∧̇ ((var zero ∈̇ con C) ∧̇ entryAt (suc zero) (suc (suc r)) (suc (suc F)))))

ValueStep : S → S → S → S → Ω♯ (ℓ-suc ℓ)
ValueStep C F x t = ∀̃[ r ∶ S ] ((r ∈ˢ t) ⇒̃ Body C F x r) ∧̃ (Body C F x r ⇒̃ (r ∈ˢ t))

valueStep : S → Formula S 3
valueStep C = ∀̇ (((var zero ∈̇ var (suc zero))
  ⇒̇ bodyAt C (suc (suc (suc zero))) (suc (suc zero)) zero)
  ∧̇ (bodyAt C (suc (suc (suc zero))) (suc (suc zero)) zero
    ⇒̇ (var zero ∈̇ var (suc zero))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Entries = Forcing.EntryInduction.WithInduction 𝒮 Induction.membership-induction using ( entry-induction )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( support-entry )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range )

  private
    bodyFormula : (C F x : S) → Formula S 1
    bodyFormula C F x = unary (bodyAt C (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ [])

    body-reading : (C F x r : S) → ((r ∷ []) ⊨ bodyFormula C F x) ≡ Body C F x r
    body-reading C F x r = unary-reading (bodyAt C (suc (suc zero)) (suc zero) zero) (x ∷ F ∷ []) r

    next : S → S → S → S
    next C F x = ℩ (Sets.hasSeparation (Operations.range F) (bodyFormula C F x))

    next-reading : (C F x r : S) → (r ∈ˢ next C F x) ≡ Body C F x r
    next-reading C F x r = Ω♯≡
      (λ member → subst ⟨_⟩♯ (body-reading C F x r) (snd (subst ⟨_⟩♯ (℩-spec supplier r) member)))
      (λ body → subst ⟨_⟩♯ (sym (℩-spec supplier r))
        (rec¬¬ (r ∈ˢ Operations.range F)
          (λ { (a , rest) → rec¬¬ (r ∈ˢ Operations.range F)
            (λ { (p , edge , accepted , found) → Operations.entry-range F a r found }) rest }) body ,
          subst ⟨_⟩♯ (sym (body-reading C F x r)) body))
      where
      supplier = Sets.hasSeparation (Operations.range F) (bodyFormula C F x)

    transfer : (C F G x r : S) → ⟨ RecursionSyntax.Domain G x ⟩♯
      → ⟨ RecursionSyntax.Compatible F G x ⟩♯ → ⟨ Body C F x r ⟩♯ → ⟨ Body C G x r ⟩♯
    transfer C F G x r domain agrees = rec¬¬ (Body C G x r)
      (λ { (a , rest) → rec¬¬ (Body C G x r)
        (λ { (p , edge , accepted , found) → map¬¬
          (λ { (t , result) → a , ∣ p , edge , accepted ,
            subst (λ t → ⟨ Entry a t G ⟩♯)
              (sym (equality-reflects r t (agrees a ∣ p , edge ∣¬¬ r t (found , result)))) result ∣¬¬ })
          (domain a ∣ p , edge ∣¬¬) }) rest })

    operator : (A C : S) → RecursionSyntax.Operator A (valueStep C)
    operator A C = record
      { total = λ F x hx domain → ∣ next C F x ,
          (λ r → (λ hr → subst ⟨_⟩♯ (next-reading C F x r) hr) ,
            (λ body → subst ⟨_⟩♯ (sym (next-reading C F x r)) body)) ∣¬¬
      ; relocate = λ F G x t hx domainF domainG agrees result → λ r →
          (λ hr → transfer C F G x r domainG agrees (fst (result r) hr)) ,
          (λ body → snd (result r) (transfer C G F x r domainF
            (λ a child s u (hs , hu) → equality-realizes s u
              (sym (equality-reflects u s (agrees a child u s (hu , hs))))) body))
      ; functional = λ F x s t hx domain hs ht → equality-realizes s t (Sets.extensional
          (λ r → Ω♯≡ (λ hr → snd (ht r) (fst (hs r) hr))
            (λ hr → snd (hs r) (fst (ht r) hr))))
      }

  module AtSupport (B A C : S) (supported : ⟨ Support B A ⟩♯) where

    private
      bounded : (x : S) → ⟨ x ∈ˢ A ⟩♯ → (a : S)
        → ⟨ RecursionSyntax.Before a x ⟩♯ → ⟨ a ∈ˢ A ⟩♯
      bounded x hx a = rec¬¬ (a ∈ˢ A)
        (λ { (p , edge) → fst (Names.support-entry B A x a p supported hx edge) })

      induction : Forcing.DefinableRecursion.Induction 𝒮 A childFormula
      induction φ step x hx = Entries.entry-induction ((var zero ∈̇ con A) ⇒̇ φ)
        (λ y ih hy → step y hy (λ a child → rec¬¬ ((a ∷ []) ⊨ φ)
          (λ { (p , edge) → ih a p edge (bounded y hy a ∣ p , edge ∣¬¬) }) child)) x hx

    module Recursion = Forcing.DefinableRecursion.FromTheory 𝒮 equality-reflects equality-realizes
      (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes A childFormula bounded induction (valueStep C) (operator A C) using ( complete )

    CompleteGraph : S → Ω♯ (ℓ-suc ℓ)
    CompleteGraph F = RecursionSyntax.Graph A (valueStep C) F ∧̃ Coverage F A

    exists : ⟨ ∃̄[ F ∶ S ] CompleteGraph F ⟩♯
    exists = Recursion.complete

    output-reading : (F : S) → ⟨ CompleteGraph F ⟩♯ → (x r z : S)
      → ⟨ Entry x r F ⟩♯ → (z ∈ˢ r) ≡ Body C F x z
    output-reading F complete x r z found = Ω♯≡
      (fst (snd (snd (fst complete) x r found) z))
      (snd (snd (snd (fst complete) x r found) z))
