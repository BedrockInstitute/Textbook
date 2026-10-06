{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinalEnumeration {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.OrdinaryChoice 𝒮 using ( Selected )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt; ordinal-transitive; ordinal-comparable )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Function; Injection; Surjective; functionAt; surjectiveAt )
open import Forcing.RecursionSyntax 𝒮 using ( Graph; Coverage )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.Infinity
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryChoice
import Forcing.OrdinaryHartogs
import Forcing.EnumerationStep
import Forcing.BoundedRecursion

open hPropView 𝒮
open At S id using ( _⊨_ )
private module Enum = Forcing.EnumerationStep 𝒮 using ( Covered; Residual; enumStep; step-reading; module FromTheory )

Enumeration : S → S → S → hProp ℓ
Enumeration A D F = Ordinal D ⊓ (Function D A F ⊓ Surjective D A F)

enumerationAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
enumerationAt A D F = ordinalAt D ∧̇ (functionAt D A F ∧̇ surjectiveAt D A F)

enumeration-reading : ∀ {n} (A D F : Fin n) (γ : Vec S n)
  → (γ ⊨ enumerationAt A D F) ≡ Enumeration (lookup A γ) (lookup D γ) (lookup F γ)
enumeration-reading A D F γ = refl

HasEnumerations : Type ℓ
HasEnumerations = (A : S) → ⟨ ∃[ D ∶ S ] ∃[ F ∶ S ] Enumeration A D F ⟩

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models using ( zero-empty; zero-set; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models lem using ( zero-ordinal )
  private module Choice = Forcing.OrdinaryChoice.FromTheory 𝒮 reflect realize models choice using ( hasSelectors )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models lem using ( hartogs-law; not-injection; hartogs; hartogs-unique )
  private module Nonempty (A C a : S) (ha : ⟨ a ∈ˢ A ⟩) (selector : ⟨ Selected A C ⟩) where

    D = Hartogs.hartogs A
    ordinal = fst (Hartogs.hartogs-law A)
    φ = Enum.enumStep A C a
    module Step = Enum.FromTheory reflect realize models lem A C a selector using ( operator )
    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 reflect realize models lem
      D (ordinal-transitive D ordinal) φ (Step.operator D) using ( complete; graph-domain; unique )

    module FromGraph (F : S) (good : ⟨ Graph D φ F ⟩) (coverage : ⟨ Coverage F D ⟩) where

      value : (i t : S) → ⟨ Entry i t F ⟩ → ⟨ t ∈ˢ A ⟩
      value i t root = rec₁ ⟨ t ∈ˢ A ⟩isProp
        (λ { (T , law , selected) → rec₁ ⟨ t ∈ˢ A ⟩isProp
          (λ { (inl (ht , entry)) → fst (fst (law t) ht)
             ; (inr (empty , same)) → subst (λ v → ⟨ v ∈ˢ A ⟩) (sym (reflect t a same)) ha }) selected })
        (subst ⟨_⟩ (Enum.step-reading A C a F i t) (snd (snd good i t root)))

      typed : ⟨ Relation D A F ⟩
      typed p hp = map₁ (λ { (i , values) → i , map₁
        (λ { (t , hi , pair) → t , hi , value i t ∣ p , hp , pair ∣₁ , pair }) values }) (fst good p hp)

      function : ⟨ Function D A F ⟩
      function = typed , coverage , λ i s t (hs , ht) → realize s t
        (Recursion.unique i s t ∣ F , good , hs ∣₁ ∣ F , good , ht ∣₁)

      private
        repetition : (missing : ⟨ Surjective D A F ⟩ → ⊥₀) (i j t : S)
          → ⟨ Entry i t F ⟩ → ⟨ Entry j t F ⟩ → ⟨ i ∈ˢ j ⟩ → ⟨ ⊥ {ℓ} ⟩
        repetition missing i j t earlier later before = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (T , law , selected) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (inl (ht , entry)) → snd (fst (law t) ht) ∣ i , before , earlier ∣₁
               ; (inr (empty , same)) → lift (missing (finished T law empty)) }) selected })
          (subst ⟨_⟩ (Enum.step-reading A C a F j t) (snd (snd good j t later)))
          where
          finished : (T : S) → ⟨ Enum.Residual A F j T ⟩ → ⟨ Forcing.Infinity.Empty 𝒮 T ⟩ → ⟨ Surjective D A F ⟩
          finished T law empty y hy with lem (Enum.Covered F j y)
          ... | yes covered = map₁ (λ { (k , hk , entry) → k , Recursion.graph-domain F k y good entry , entry }) covered
          ... | no absent = ⊥*-rec (empty y (snd (law y) (hy , λ covered → lift (absent covered))))

        injective : (missing : ⟨ Surjective D A F ⟩ → ⊥₀)
          → (i j t : S) → ⟨ Entry i t F ⟩ × ⟨ Entry j t F ⟩ → ⟨ i ≈ˢ j ⟩
        injective missing i j t (hi , hj) = rec₁ ⟨ i ≈ˢ j ⟩isProp
          (λ { (inl same) → same
             ; (inr comparison) → rec₁ ⟨ i ≈ˢ j ⟩isProp
               (λ { (inl before) → ⊥*-rec (repetition missing i j t hi hj before)
                  ; (inr before) → ⊥*-rec (repetition missing j i t hj hi before) }) comparison })
          (ordinal-comparable D ordinal i (Recursion.graph-domain F i t good hi) j (Recursion.graph-domain F j t good hj))

      surjective : ⟨ Surjective D A F ⟩
      surjective with lem (Surjective D A F)
      ... | yes onto = onto
      ... | no missing = ⊥*-rec (Hartogs.not-injection D A (Hartogs.hartogs-law A) ∣ F , function , injective missing ∣₁)

    result : ⟨ ∃[ D ∶ S ] ∃[ F ∶ S ] Enumeration A D F ⟩
    result = map₁ (λ { (F , good , coverage) → D , ∣ F , ordinal ,
      FromGraph.function F good coverage , FromGraph.surjective F good coverage ∣₁ }) Recursion.complete

  private
    empty-entry : (x y : S) → ⟨ Entry x y Naturals.zero-set ⟩ → ⟨ ⊥ {ℓ} ⟩
    empty-entry x y = rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (p , hp , pair) → Naturals.zero-empty p hp })

    empty-enumeration : (A : S) → (⟨ ∃[ a ∶ S ] a ∈ˢ A ⟩ → ⊥₀)
      → ⟨ ∃[ D ∶ S ] ∃[ F ∶ S ] Enumeration A D F ⟩
    empty-enumeration A empty = ∣ Naturals.zero-set , ∣ Naturals.zero-set , Ordinals.zero-ordinal ,
      ((λ p hp → ⊥*-rec (Naturals.zero-empty p hp)) , (λ x hx → ⊥*-rec (Naturals.zero-empty x hx)) ,
        (λ x y z (hy , hz) → ⊥*-rec (empty-entry x y hy))) ,
      (λ x hx → ⊥₀-rec (empty ∣ x , hx ∣₁)) ∣₁ ∣₁

  hasEnumerations : HasEnumerations
  hasEnumerations A with lem (∃[ a ∶ S ] a ∈ˢ A)
  ... | no empty = empty-enumeration A empty
  ... | yes inhabited = rec₁ ⟨ ∃[ D ∶ S ] ∃[ F ∶ S ] Enumeration A D F ⟩isProp
    (λ { (a , ha) → rec₁ ⟨ ∃[ D ∶ S ] ∃[ F ∶ S ] Enumeration A D F ⟩isProp
      (λ { (C , legal , selected) → Nonempty.result A C a ha selected }) (Choice.hasSelectors A) }) inhabited

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) Sets.hasChoice lem public
