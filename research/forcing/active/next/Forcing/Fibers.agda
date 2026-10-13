{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Fibers {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.FunctionSyntax 𝒮 using ( Function )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PowerSyntax
import Forcing.SetFunctions
import Forcing.GraphOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Fiber : Formula S 2 → S → S → S → Ω♯ (ℓ-suc ℓ)
Fiber φ X i D = ∀̃[ x ∶ S ]
  (((x ∈ˢ D) ⇒̃ ((x ∈ˢ X) ∧̃ ((i ∷ x ∷ []) ⊨ φ)))
    ∧̃ (((x ∈ˢ X) ∧̃ ((i ∷ x ∷ []) ⊨ φ)) ⇒̃ (x ∈ˢ D)))

FiberWithConstants : ∀ {κ} {K : Type κ} → (K → S) → Formula K 2 → S → S → S → Ω♯ (ℓ-suc ℓ)
FiberWithConstants {K = K} ι φ X i D = ∀̃[ x ∶ S ]
  (((x ∈ˢ D) ⇒̃ ((x ∈ˢ X) ∧̃ At._⊨_ K ι (i ∷ x ∷ []) φ))
    ∧̃ (((x ∈ˢ X) ∧̃ At._⊨_ K ι (i ∷ x ∷ []) φ) ⇒̃ (x ∈ˢ D)))

fiber-constant-reading : ∀ {κ} {K : Type κ} (ι : K → S) (φ : Formula K 2) (X i D : S)
  → Fiber (mapFo ι φ) X i D ≡ FiberWithConstants ι φ X i D
fiber-constant-reading ι φ X i D = cong
  (λ P → ∀̃[ x ∶ S ] ((x ∈ˢ D) ⇒̃ ((x ∈ˢ X) ∧̃ P x)) ∧̃ (((x ∈ˢ X) ∧̃ P x) ⇒̃ (x ∈ˢ D)))
  (funExt (λ x → ⊨-map 𝒮 (stableTruth _) ι id φ (i ∷ x ∷ [])))

private
  positions : Fin 2 → Term S 3
  positions zero = var (suc zero)
  positions (suc zero) = var zero

  positions-fits : (i D x : S) → Fits positions (x ∷ i ∷ D ∷ []) (i ∷ x ∷ [])
  positions-fits i D x zero = refl
  positions-fits i D x (suc zero) = refl

  memberPositions : S → Fin 2 → Term S 1
  memberPositions i zero = con i
  memberPositions i (suc zero) = var zero

  member-fits : (i x : S) → Fits (memberPositions i) (x ∷ []) (i ∷ x ∷ [])
  member-fits i x zero = refl
  member-fits i x (suc zero) = refl

fiberFormula : Formula S 2 → S → Formula S 2
fiberFormula φ X = ∀̇
  (((var zero ∈̇ var (suc (suc zero))) ⇒̇ ((var zero ∈̇ con X) ∧̇ instantiate positions φ))
    ∧̇ (((var zero ∈̇ con X) ∧̇ instantiate positions φ) ⇒̇ (var zero ∈̇ var (suc (suc zero)))))

fiber-formula-reading : (φ : Formula S 2) (X i D : S)
  → ((i ∷ D ∷ []) ⊨ fiberFormula φ X) ≡ Fiber φ X i D
fiber-formula-reading φ X i D = cong
  (λ P → ∀̃[ x ∶ S ] ((x ∈ˢ D) ⇒̃ ((x ∈ˢ X) ∧̃ P x)) ∧̃ (((x ∈ˢ X) ∧̃ P x) ⇒̃ (x ∈ˢ D)))
  (funExt (λ x → instantiate-reading positions φ (x ∷ i ∷ D ∷ []) (i ∷ x ∷ []) (positions-fits i D x)))

memberFormula : Formula S 2 → S → Formula S 1
memberFormula φ i = instantiate (memberPositions i) φ

member-formula-reading : (φ : Formula S 2) (i x : S)
  → ((x ∷ []) ⊨ memberFormula φ i) ≡ ((i ∷ x ∷ []) ⊨ φ)
member-formula-reading φ i x = instantiate-reading (memberPositions i) φ
  (x ∷ []) (i ∷ x ∷ []) (member-fits i x)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( module Defined )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( range; range-reading )

  module Family (J X : S) (φ : Formula S 2) where

    power : S
    power = ℩ (Sets.hasPower X)

    power-law : ⟨ Forcing.PowerSyntax.Power 𝒮 power X ⟩♯
    power-law D = (λ member → subst ⟨_⟩♯ (℩-spec (Sets.hasPower X) D) member) ,
      (λ subset → subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower X) D)) subset)

    fiber : S → S
    fiber i = ℩ (Sets.hasSeparation X (memberFormula φ i))

    fiber-reading : (i x : S) → (x ∈ˢ fiber i) ≡ ((x ∈ˢ X) ∧̃ ((i ∷ x ∷ []) ⊨ φ))
    fiber-reading i x = ℩-spec (Sets.hasSeparation X (memberFormula φ i)) x
      ∙ cong ((x ∈ˢ X) ∧̃_) (member-formula-reading φ i x)

    fiber-law : (i : S) → ⟨ Fiber φ X i (fiber i) ⟩♯
    fiber-law i x = subst ⟨_⟩♯ (fiber-reading i x) , subst ⟨_⟩♯ (sym (fiber-reading i x))

    private module Built = Functions.Defined J power (fiberFormula φ X) using ( entry-reading; function; graph )

    private
      subset : (i D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ D ⊆ˢ X ⟩♯
      subset i D law x hx = fst (fst (law x) hx)

      power-member : (i D : S) → ⟨ Fiber φ X i D ⟩♯ → ⟨ D ∈ˢ power ⟩♯
      power-member i D law = subst ⟨_⟩♯ (sym (℩-spec (Sets.hasPower X) D)) (subset i D law)

      total : (i : S) → ⟨ i ∈ˢ J ⟩♯
        → ⟨ ∃̄[ D ∶ S ] (D ∈ˢ power) ∧̃ ((i ∷ D ∷ []) ⊨ fiberFormula φ X) ⟩♯
      total i hi = ∣ fiber i , power-member i (fiber i) (fiber-law i) ,
        subst ⟨_⟩♯ (sym (fiber-formula-reading φ X i (fiber i))) (fiber-law i) ∣¬¬

      unique : (i D E : S) → ⟨ i ∈ˢ J ⟩♯ → ⟨ (i ∷ D ∷ []) ⊨ fiberFormula φ X ⟩♯
        → ⟨ (i ∷ E ∷ []) ⊨ fiberFormula φ X ⟩♯ → ⟨ D ≈ˢ E ⟩♯
      unique i D E hi first second = realize D E (Sets.extensional (λ x → Ω♯≡
        (λ hx → snd (lawE x) (fst (lawD x) hx))
        (λ hx → snd (lawD x) (fst (lawE x) hx))))
        where
        lawD = subst ⟨_⟩♯ (fiber-formula-reading φ X i D) first
        lawE = subst ⟨_⟩♯ (fiber-formula-reading φ X i E) second

    graph : S
    graph = Built.graph

    function : ⟨ Function J power graph ⟩♯
    function = Built.function total unique

    entry-reading : (i D : S) → Entry i D graph ≡ ((i ∈ˢ J) ∧̃ Fiber φ X i D)
    entry-reading i D = Built.entry-reading i D
      ∙ cong (λ P → (i ∈ˢ J) ∧̃ ((D ∈ˢ power) ∧̃ P)) (fiber-formula-reading φ X i D)
      ∙ Ω♯≡ (λ { (hi , hD , law) → hi , law })
        (λ { (hi , law) → hi , power-member i D law , law })

    family : S
    family = Graphs.range graph

    family-reading : (D : S) → (D ∈ˢ family) ≡ (∃̄[ i ∶ S ] (i ∈ˢ J) ∧̃ Fiber φ X i D)
    family-reading D = Graphs.range-reading graph D ∙ Ω♯≡
      (map¬¬ (λ { (i , entry) → i , subst ⟨_⟩♯ (entry-reading i D) entry }))
      (map¬¬ (λ { (i , hi , law) → i , subst ⟨_⟩♯ (sym (entry-reading i D)) (hi , law) }))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
