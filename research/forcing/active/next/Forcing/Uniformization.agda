{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Uniformization {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.OrdinaryChoice 𝒮 using ( Selected )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Function )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryChoice
import Forcing.SetFunctions
import Forcing.BinaryRelations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Fiber : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Fiber B R x T = ∀̃[ y ∶ S ]
  (((y ∈ˢ T) ⇒̃ ((y ∈ˢ B) ∧̃ Entry x y R)) ∧̃ (((y ∈ˢ B) ∧̃ Entry x y R) ⇒̃ (y ∈ˢ T)))

Chosen : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Chosen B R C x y = ∃̄[ T ∶ S ] Fiber B R x T ∧̃ ((y ∈ˢ T) ∧̃ Entry T y C)

private
  fiberAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
  fiberAt B R x T = ∀̇
    (((var zero ∈̇ var (suc T)) ⇒̇ ((var zero ∈̇ var (suc B)) ∧̇ entryAt (suc x) zero (suc R)))
      ∧̇ (((var zero ∈̇ var (suc B)) ∧̇ entryAt (suc x) zero (suc R)) ⇒̇ (var zero ∈̇ var (suc T))))

  chosenSchema : Formula S 5
  chosenSchema = ∃̇ (fiberAt (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) (suc zero) zero
    ∧̇ ((var (suc (suc zero)) ∈̇ var zero)
      ∧̇ entryAt zero (suc (suc zero)) (suc (suc (suc (suc (suc zero)))))))

chosenFormula : S → S → S → Formula S 2
chosenFormula B R C = binary chosenSchema (B ∷ R ∷ C ∷ [])

chosen-reading : (B R C x y : S) → ((x ∷ y ∷ []) ⊨ chosenFormula B R C) ≡ Chosen B R C x y
chosen-reading B R C x y = binary-reading chosenSchema (B ∷ R ∷ C ∷ []) x y

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Choice = Forcing.OrdinaryChoice.FromTheory 𝒮 reflect realize models describes choice using ( hasSelectors )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( module Defined )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )

  module AtSelector (A B R C : S) (selected : ⟨ Selected B C ⟩♯)
    (total : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ Entry x y R ⟩♯) where

    private module Graph = Functions.Defined A B (chosenFormula B R C) using ( entry-reading; function; graph )

    private
      fiberSchema : Formula S 3
      fiberSchema = entryAt (suc zero) zero (suc (suc zero))

      fiberFormula : S → Formula S 1
      fiberFormula x = unary fiberSchema (x ∷ R ∷ [])

      fiber-reading : (x y : S) → ((y ∷ []) ⊨ fiberFormula x) ≡ Entry x y R
      fiber-reading x y = unary-reading fiberSchema (x ∷ R ∷ []) y

      total-selected : (x : S) → ⟨ x ∈ˢ A ⟩♯
        → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ chosenFormula B R C) ⟩♯
      total-selected x hx = map¬¬ (λ { (y , hy , cy , unique) → y , fst (subst ⟨_⟩♯ (reading y) hy) ,
        subst ⟨_⟩♯ (sym (chosen-reading B R C x y)) ∣ T , law , hy , cy ∣¬¬ })
        (selected T (subset , nonempty))
        where
        supplier = Sets.hasSeparation B (fiberFormula x)
        T = ℩ supplier
        reading : (y : S) → (y ∈ˢ T) ≡ ((y ∈ˢ B) ∧̃ Entry x y R)
        reading y = ℩-spec supplier y ∙ cong ((y ∈ˢ B) ∧̃_) (fiber-reading x y)
        law : ⟨ Fiber B R x T ⟩♯
        law y = subst ⟨_⟩♯ (reading y) , subst ⟨_⟩♯ (sym (reading y))
        subset : ⟨ T ⊆ˢ B ⟩♯
        subset y hy = fst (fst (law y) hy)
        nonempty : ⟨ ∃̄[ y ∶ S ] y ∈ˢ T ⟩♯
        nonempty = map¬¬ (λ { (y , hy , entry) → y , snd (law y) (hy , entry) }) (total x hx)

      unique-selected : (x y z : S) → ⟨ Chosen B R C x y ⟩♯ → ⟨ Chosen B R C x z ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique-selected x y z first second = rec¬¬ (y ≈ˢ z)
        (λ { (T , lawT , hy , cy) → rec¬¬ (y ≈ˢ z)
          (λ { (V , lawV , hz , cz) →
            let same = Sets.extensional (λ a → Ω♯≡
                  (λ ha → snd (lawT a) (fst (lawV a) ha))
                  (λ ha → snd (lawV a) (fst (lawT a) ha)))
                inT = subst (λ a → ⟨ z ∈ˢ a ⟩♯) same hz
                entryT = subst (λ a → ⟨ Entry a z C ⟩♯) same cz
            in rec¬¬ (y ≈ˢ z)
              (λ { (a , ha , ca , unique) → realize y z
                (reflect y a (unique y cy) ∙ sym (reflect z a (unique z entryT))) })
              (selected T ((λ a ha → fst (fst (lawT a) ha)) , ∣ y , hy ∣¬¬)) }) second }) first

    graph : S
    graph = Graph.graph

    function : ⟨ Function A B graph ⟩♯
    function = Graph.function total-selected (λ x y z hx hy hz → unique-selected x y z
      (subst ⟨_⟩♯ (chosen-reading B R C x y) hy) (subst ⟨_⟩♯ (chosen-reading B R C x z) hz))

    correct : (x y : S) → ⟨ Entry x y graph ⟩♯ → ⟨ Entry x y R ⟩♯
    correct x y entry = rec¬¬ (Entry x y R)
      (λ { (T , law , hy , cy) → snd (fst (law y) hy) })
      (subst ⟨_⟩♯ (chosen-reading B R C x y) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x y) entry))))

  uniformize : (A B R : S)
    → ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ Entry x y R ⟩♯)
    → ⟨ ∃̄[ F ∶ S ] Function A B F ∧̃ (∀̃[ x ∶ S ] ∀̃[ y ∶ S ] Entry x y F ⇒̃ Entry x y R) ⟩♯
  uniformize A B R total = map¬¬ (λ { (C , legal , selected) →
    AtSelector.graph A B R C selected total , AtSelector.function A B R C selected total ,
    AtSelector.correct A B R C selected total }) (Choice.hasSelectors B)

  uniformize-formula : (A B : S) (φ : Formula S 2)
    → ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ φ) ⟩♯)
    → ⟨ ∃̄[ F ∶ S ] Function A B F ∧̃
      (∀̃[ x ∶ S ] ∀̃[ y ∶ S ] Entry x y F ⇒̃ ((x ∷ y ∷ []) ⊨ φ)) ⟩♯
  uniformize-formula A B φ total = map¬¬ (λ { (F , function , correct) → F , function ,
    λ x y entry → snd (snd (subst ⟨_⟩♯ (Relation.entry-reading x y) (correct x y entry))) })
    (uniformize A B Relation.relation (λ x hx → map¬¬ (λ { (y , hy , body) → y , hy ,
      subst ⟨_⟩♯ (sym (Relation.entry-reading x y)) (hx , hy , body) }) (total x hx)))
    where
    module Relation = Relations.FromFormula A B φ using ( entry-reading; relation )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
