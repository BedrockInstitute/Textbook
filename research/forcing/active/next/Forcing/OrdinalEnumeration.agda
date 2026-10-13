{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalEnumeration {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; _∧̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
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
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ¬̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Enum = Forcing.EnumerationStep 𝒮 using ( Covered; Residual; enumStep; step-reading; module FromTheory )

Enumeration : S → S → S → Ω♯ (ℓ-suc ℓ)
Enumeration A D F = Ordinal D ∧̃ (Function D A F ∧̃ Surjective D A F)

enumerationAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
enumerationAt A D F = ordinalAt D ∧̇ (functionAt D A F ∧̇ surjectiveAt D A F)

enumeration-reading : ∀ {n} (A D F : Fin n) (γ : Vec S n)
  → (γ ⊨ enumerationAt A D F) ≡ Enumeration (lookup A γ) (lookup D γ) (lookup F γ)
enumeration-reading A D F γ = Ω♯≡ (λ h → h) (λ h → h)

HasEnumerations : Type (ℓ-suc ℓ)
HasEnumerations = (A : S) → ⟨ ∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F ⟩♯

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( zero-empty; zero-set; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( zero-ordinal )
  private module Choice = Forcing.OrdinaryChoice.FromTheory 𝒮 reflect realize models describes choice using ( hasSelectors )
  private module Hartogs = Forcing.OrdinaryHartogs.FromTheory 𝒮 reflect realize models describes using ( hartogs-law; not-injection; hartogs; hartogs-unique )
  private module Nonempty (A C a : S) (ha : ⟨ a ∈ˢ A ⟩♯) (selector : ⟨ Selected A C ⟩♯) where

    D = Hartogs.hartogs A
    ordinal = fst (Hartogs.hartogs-law A)
    φ = Enum.enumStep A C a
    module Step = Enum.FromTheory reflect realize models describes A C a selector using ( operator )
    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 reflect realize models describes
      D (ordinal-transitive D ordinal) φ (Step.operator D) using ( complete; graph-domain; unique )

    module FromGraph (F : S) (good : ⟨ Graph D φ F ⟩♯) (coverage : ⟨ Coverage F D ⟩♯) where

      value : (i t : S) → ⟨ Entry i t F ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      value i t root = rec¬¬ (t ∈ˢ A)
        (λ { (T , law , selected) → rec¬¬ (t ∈ˢ A)
          (λ { (inl (ht , entry)) → fst (fst (law t) ht)
             ; (inr (empty , same)) → subst (λ v → ⟨ v ∈ˢ A ⟩♯) (sym (reflect t a same)) ha }) selected })
        (subst ⟨_⟩♯ (Enum.step-reading A C a F i t) (snd (snd good i t root)))

      typed : ⟨ Relation D A F ⟩♯
      typed p hp = map¬¬ (λ { (i , values) → i , map¬¬
        (λ { (t , hi , pair) → t , hi , value i t ∣ p , hp , pair ∣¬¬ , pair }) values }) (fst good p hp)

      function : ⟨ Function D A F ⟩♯
      function = typed , coverage , λ i s t (hs , ht) → realize s t
        (Recursion.unique i s t ∣ F , good , hs ∣¬¬ ∣ F , good , ht ∣¬¬)

      private
        repetition : (missing : ⟨ ¬̃ (Surjective D A F) ⟩♯) (i j t : S)
          → ⟨ Entry i t F ⟩♯ → ⟨ Entry j t F ⟩♯ → ⟨ i ∈ˢ j ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        repetition missing i j t earlier later before = rec¬¬ ⊥̃
          (λ { (T , law , selected) → rec¬¬ ⊥̃
            (λ { (inl (ht , entry)) → snd (fst (law t) ht) ∣ i , before , earlier ∣¬¬
               ; (inr (empty , same)) → missing (finished T law empty) }) selected })
          (subst ⟨_⟩♯ (Enum.step-reading A C a F j t) (snd (snd good j t later)))
          where
          finished : (T : S) → ⟨ Enum.Residual A F j T ⟩♯ → ⟨ Forcing.Infinity.Empty 𝒮 T ⟩♯ → ⟨ Surjective D A F ⟩♯
          finished T law empty y hy = byCases (Enum.Covered F j y) (∃̄[ x ∶ S ] (x ∈ˢ D) ∧̃ Entry x y F)
            (λ covered → map¬¬ (λ { (k , hk , entry) → k , Recursion.graph-domain F k y good entry , entry }) covered)
            λ absent → ⊥*-rec (empty y (snd (law y) (hy , absent)))

        injective : (missing : ⟨ ¬̃ (Surjective D A F) ⟩♯)
          → (i j t : S) → ⟨ Entry i t F ⟩♯ × ⟨ Entry j t F ⟩♯ → ⟨ i ≈ˢ j ⟩♯
        injective missing i j t (hi , hj) = rec¬¬ (i ≈ˢ j)
          (λ { (inl same) → same
             ; (inr comparison) → rec¬¬ (i ≈ˢ j)
               (λ { (inl before) → ⊥*-rec (repetition missing i j t hi hj before)
                  ; (inr before) → ⊥*-rec (repetition missing j i t hj hi before) }) comparison })
          (ordinal-comparable D ordinal i (Recursion.graph-domain F i t good hi) j (Recursion.graph-domain F j t good hj))

      surjective : ⟨ Surjective D A F ⟩♯
      surjective = byCases (Surjective D A F) (Surjective D A F)
        (λ onto → onto)
        λ missing → ⊥*-rec (Hartogs.not-injection D A (Hartogs.hartogs-law A) ∣ F , function , injective missing ∣¬¬)

    result : ⟨ ∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F ⟩♯
    result = map¬¬ (λ { (F , good , coverage) → D , ∣ F , ordinal ,
      FromGraph.function F good coverage , FromGraph.surjective F good coverage ∣¬¬ }) Recursion.complete

  private
    empty-entry : (x y : S) → ⟨ Entry x y Naturals.zero-set ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    empty-entry x y = rec¬¬ ⊥̃ (λ { (p , hp , pair) → Naturals.zero-empty p hp })

    empty-enumeration : (A : S) → ⟨ ¬̃ (∃̄[ a ∶ S ] a ∈ˢ A) ⟩♯
      → ⟨ ∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F ⟩♯
    empty-enumeration A empty = ∣ Naturals.zero-set , ∣ Naturals.zero-set , Ordinals.zero-ordinal ,
      ((λ p hp → ⊥*-rec (Naturals.zero-empty p hp)) , (λ x hx → ⊥*-rec (Naturals.zero-empty x hx)) ,
        (λ x y z (hy , hz) → ⊥*-rec (empty-entry x y hy))) ,
      (λ x hx → ⊥*-rec (empty ∣ x , hx ∣¬¬)) ∣¬¬ ∣¬¬

  hasEnumerations : HasEnumerations
  hasEnumerations A = byCases (∃̄[ a ∶ S ] a ∈ˢ A) (∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F)
    (rec¬¬ (∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F)
      (λ { (a , ha) → rec¬¬ (∃̄[ D ∶ S ] ∃̄[ F ∶ S ] Enumeration A D F)
        (λ { (C , legal , selected) → Nonempty.result A C a ha selected }) (Choice.hasSelectors A) }))
    (empty-enumeration A)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasChoice )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes Sets.hasChoice public
