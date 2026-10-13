{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CardinalPredicateAlignment {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Singleton; Pair; KPair; Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.Infinity 𝒮 using ( Successor; Inductive )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.PowerSyntax 𝒮 using ( Power )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.SetFunctions
import Compatibility.CardinalSyntax
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Old = Compatibility.CardinalSyntax 𝒮 using ( injectable; isInductive; isInjection; isKPair; isOmega; isPowerSet; isRelation; isSuccOf )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair )
  private module Pairs = Forcing.PairProperties.WithEquality.WithPairing 𝒮 reflect realize Sets.hasPair using ( unordered; unordered-pair; unordered-singleton; module WithExtensionality )
  private module Unique = Pairs.WithExtensionality Sets.extensional using ( singleton-unique; unordered-unique )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds; module Defined )

  pair-from-old : (p x y : S) → ⟨ Old.isKPair p x y ⟩♯ → ⟨ KPair p x y ⟩♯
  pair-from-old p x y law =
    ∣ Pairs.unordered x x , snd (law (Pairs.unordered x x)) ∣ inl (Pairs.unordered-singleton x) ∣¬¬ ,
      Pairs.unordered-singleton x ∣¬¬ ,
    ∣ Pairs.unordered x y , snd (law (Pairs.unordered x y)) ∣ inr (Pairs.unordered-pair x y) ∣¬¬ ,
      Pairs.unordered-pair x y ∣¬¬ , λ t → fst (law t)

  pair-to-old : (p x y : S) → ⟨ KPair p x y ⟩♯ → ⟨ Old.isKPair p x y ⟩♯
  pair-to-old p x y law t = snd (snd law) t , rec¬¬ (t ∈ˢ p)
    (λ { (inl single) → rec¬¬ (t ∈ˢ p)
      (λ { (w , hw , other) → subst (λ a → ⟨ a ∈ˢ p ⟩♯)
        (Unique.singleton-unique w x other ∙ sym (Unique.singleton-unique t x single)) hw }) (fst law)
       ; (inr pair) → rec¬¬ (t ∈ˢ p)
         (λ { (w , hw , other) → subst (λ a → ⟨ a ∈ˢ p ⟩♯)
           (Unique.unordered-unique w x y other ∙ sym (Unique.unordered-unique t x y pair)) hw }) (fst (snd law)) })

  pair-agreement : (p x y : S) → Old.isKPair p x y ≡ KPair p x y
  pair-agreement p x y = Ω♯≡ (pair-from-old p x y) (pair-to-old p x y)

  injection-to-old : (F A B : S) → ⟨ Injection A B F ⟩♯ → ⟨ Old.isInjection F A B ⟩♯
  injection-to-old F A B law = (relation , λ p hp q hq → functional p q hp hq) , domain , range ,
      λ p hp q hq → injective p q hp hq
    where
    relation : ⟨ Old.isRelation F ⟩♯
    relation p hp = map¬¬ (λ { (x , values) → x , map¬¬
      (λ { (y , hx , hy , pair) → y , pair-to-old p x y pair }) values }) (fst (fst law) p hp)

    functional : (p q : S) → ⟨ p ∈ˢ F ⟩♯ → ⟨ q ∈ˢ F ⟩♯ → (x y z : S)
      → ⟨ Old.isKPair p x y ∧̃ Old.isKPair q x z ⟩♯ → ⟨ y ≈ˢ z ⟩♯
    functional p q hp hq x y z (first , second) = snd (snd (fst law)) x y z
      (∣ p , hp , pair-from-old p x y first ∣¬¬ , ∣ q , hq , pair-from-old q x z second ∣¬¬)

    domain : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] ∃̄[ p ∶ S ] (p ∈ˢ F) ∧̃ Old.isKPair p x y ⟩♯
    domain x hx = map¬¬ (λ { (y , entries) → y , map¬¬
      (λ { (p , hp , pair) → p , hp , pair-to-old p x y pair }) entries }) (fst (snd (fst law)) x hx)

    range : (p : S) → ⟨ p ∈ˢ F ⟩♯ → (x y : S) → ⟨ Old.isKPair p x y ⟩♯ → ⟨ y ∈ˢ B ⟩♯
    range p hp x y pair = snd (Functions.entry-bounds A B F x y (fst (fst law))
      ∣ p , hp , pair-from-old p x y pair ∣¬¬)

    injective : (p q : S) → ⟨ p ∈ˢ F ⟩♯ → ⟨ q ∈ˢ F ⟩♯ → (x y z : S)
      → ⟨ Old.isKPair p x y ∧̃ Old.isKPair q z y ⟩♯ → ⟨ x ≈ˢ z ⟩♯
    injective p q hp hq x y z (first , second) = snd law x z y
      (∣ p , hp , pair-from-old p x y first ∣¬¬ , ∣ q , hq , pair-from-old q z y second ∣¬¬)

  private
    restrictionSchema : Formula S 3
    restrictionSchema = entryAt zero (suc zero) (suc (suc zero))

    restrictionFormula : S → Formula S 2
    restrictionFormula F = binary restrictionSchema (F ∷ [])

    restriction-reading : (F x y : S) → ((x ∷ y ∷ []) ⊨ restrictionFormula F) ≡ Entry x y F
    restriction-reading F x y = binary-reading restrictionSchema (F ∷ []) x y

  module Restricted (F A B : S) (law : ⟨ Old.isInjection F A B ⟩♯) where

    private module Graph = Functions.Defined A B (restrictionFormula F) using ( entry-reading; function; graph )

    graph : S
    graph = Graph.graph

    private
      total : (x : S) → ⟨ x ∈ˢ A ⟩♯
        → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ restrictionFormula F) ⟩♯
      total x hx = rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ restrictionFormula F))
        (λ { (y , entries) → map¬¬ (λ { (p , hp , pair) → y ,
          fst (snd (snd law)) p hp x y pair , subst ⟨_⟩♯ (sym (restriction-reading F x y))
            ∣ p , hp , pair-from-old p x y pair ∣¬¬ }) entries }) (fst (snd law) x hx)

      unique-entries : (x y z : S) → ⟨ Entry x y F ⟩♯ → ⟨ Entry x z F ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique-entries x y z first second = rec¬¬ (y ≈ˢ z)
        (λ { (p , hp , one) → rec¬¬ (y ≈ˢ z)
          (λ { (q , hq , two) → snd (fst law) p hp q hq x y z
            (pair-to-old p x y one , pair-to-old q x z two) }) second }) first

      injective-entries : (x y t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Entry y t F ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective-entries x y t first second = rec¬¬ (x ≈ˢ y)
        (λ { (p , hp , one) → rec¬¬ (x ≈ˢ y)
          (λ { (q , hq , two) → snd (snd (snd law)) p hp q hq x t y
            (pair-to-old p x t one , pair-to-old q y t two) }) second }) first

      old-entry : (x y : S) → ⟨ Entry x y graph ⟩♯ → ⟨ Entry x y F ⟩♯
      old-entry x y entry = subst ⟨_⟩♯ (restriction-reading F x y)
        (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x y) entry)))

    injection : ⟨ Injection A B graph ⟩♯
    injection = Graph.function total
      (λ x y z hx first second → unique-entries x y z
        (subst ⟨_⟩♯ (restriction-reading F x y) first)
        (subst ⟨_⟩♯ (restriction-reading F x z) second)) ,
      λ x y t (first , second) → injective-entries x y t (old-entry x t first) (old-entry y t second)

  cardinal-agreement : (A B : S) → Old.injectable A B ≡ CardinalLE A B
  cardinal-agreement A B = Ω♯≡
    (map¬¬ (λ { (F , law) → Restricted.graph F A B law , Restricted.injection F A B law }))
    (map¬¬ (λ { (F , law) → F , injection-to-old F A B law }))

  successor-agreement : (y x : S) → Old.isSuccOf y x ≡ Successor x y
  successor-agreement y x = Ω♯≡ forward backward
    where
    forward : ⟨ Old.isSuccOf y x ⟩♯ → ⟨ Successor x y ⟩♯
    forward (member , contained , bounded) z = bounded z , rec¬¬ (z ∈ˢ y)
      (λ { (inl h) → contained z h
         ; (inr same) → subst (λ a → ⟨ a ∈ˢ y ⟩♯) (sym (reflect z x same)) member })

    backward : ⟨ Successor x y ⟩♯ → ⟨ Old.isSuccOf y x ⟩♯
    backward law = snd (law x) ∣ inr (realize x x refl) ∣¬¬ ,
      (λ z h → snd (law z) ∣ inl h ∣¬¬) , λ z → fst (law z)

  inductive-agreement : (A : S) → Old.isInductive A ≡ Inductive A
  inductive-agreement A = cong
    (λ P → (∃̄[ e ∶ S ] (e ∈ˢ A) ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ e) ⇒̃ ⊥̃))
      ∧̃ (∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ A) ∧̃ P x y)))
    (funExt (λ x → funExt (λ y → successor-agreement y x)))

  omega-agreement : (ω : S) → Old.isOmega ω ≡ NaturalNumbers ω
  omega-agreement ω = cong₂ _∧̃_ (inductive-agreement ω)
    (cong (λ P → ∀̃[ A ∶ S ] P A ⇒̃ (ω ⊆ˢ A)) (funExt inductive-agreement))

  power-agreement : (P A : S) → Old.isPowerSet P A ≡ Power P A
  power-agreement P A = refl

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
