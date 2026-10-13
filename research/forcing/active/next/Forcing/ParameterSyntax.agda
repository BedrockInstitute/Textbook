{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.ParameterSyntax where

open import Base.Prelude
open import FOL.Syntax
  using ( Term; Formula; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Manipulation.ConstantMapping using ( mapTm; mapFo; mapTm-comp; mapFo-comp )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import Forcing.AxiomSyntax using ( PureFormula )
open import Cubical.Data.Vec using ( _++_ )
import FOL.Semantics
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

left : ∀ {m} (n : ℕ) → Fin m → Fin (m + n)
left n zero = zero
left n (suc i) = suc (left n i)

right : (m : ℕ) → ∀ {n} → Fin n → Fin (m + n)
right zero i = i
right (suc m) i = suc (right m i)

left-reading : ∀ {ℓ} {A : Type ℓ} {m n} (γ : Vec A m) (δ : Vec A n) (i : Fin m)
  → lookup (left n i) (γ ++ δ) ≡ lookup i γ
left-reading (x ∷ γ) δ zero = refl
left-reading (x ∷ γ) δ (suc i) = left-reading γ δ i

right-reading : ∀ {ℓ} {A : Type ℓ} {m n} (γ : Vec A m) (δ : Vec A n) (i : Fin n)
  → lookup (right m i) (γ ++ δ) ≡ lookup i δ
right-reading [] δ i = refl
right-reading (x ∷ γ) δ i = right-reading γ δ i

record TermPresentation {ℓ} {K : Type ℓ} {n} (t : Term K n) : Type ℓ where
  constructor term-presentation
  field
    size : ℕ
    constants : Vec K size
    body : Term (Fin size) n
    decoding : mapTm (λ i → lookup i constants) body ≡ t

record FormulaPresentation {ℓ} {K : Type ℓ} {n} (φ : Formula K n) : Type ℓ where
  constructor formula-presentation
  field
    size : ℕ
    constants : Vec K size
    body : Formula (Fin size) n
    decoding : mapFo (λ i → lookup i constants) body ≡ φ

private
  term-left : ∀ {ℓ} {K : Type ℓ} {m r n} (γ : Vec K m) (δ : Vec K r) (t : Term (Fin m) n)
    → mapTm (λ i → lookup i (γ ++ δ)) (mapTm (left r) t) ≡ mapTm (λ i → lookup i γ) t
  term-left γ δ t = mapTm-comp (left _) (λ i → lookup i (γ ++ δ)) t
    ∙ cong (λ f → mapTm f t) (funExt (left-reading γ δ))

  term-right : ∀ {ℓ} {K : Type ℓ} {m r n} (γ : Vec K m) (δ : Vec K r) (t : Term (Fin r) n)
    → mapTm (λ i → lookup i (γ ++ δ)) (mapTm (right m) t) ≡ mapTm (λ i → lookup i δ) t
  term-right γ δ t = mapTm-comp (right _) (λ i → lookup i (γ ++ δ)) t
    ∙ cong (λ f → mapTm f t) (funExt (right-reading γ δ))

  formula-left : ∀ {ℓ} {K : Type ℓ} {m r n} (γ : Vec K m) (δ : Vec K r) (φ : Formula (Fin m) n)
    → mapFo (λ i → lookup i (γ ++ δ)) (mapFo (left r) φ) ≡ mapFo (λ i → lookup i γ) φ
  formula-left γ δ φ = mapFo-comp (left _) (λ i → lookup i (γ ++ δ)) φ
    ∙ cong (λ f → mapFo f φ) (funExt (left-reading γ δ))

  formula-right : ∀ {ℓ} {K : Type ℓ} {m r n} (γ : Vec K m) (δ : Vec K r) (φ : Formula (Fin r) n)
    → mapFo (λ i → lookup i (γ ++ δ)) (mapFo (right m) φ) ≡ mapFo (λ i → lookup i δ) φ
  formula-right γ δ φ = mapFo-comp (right _) (λ i → lookup i (γ ++ δ)) φ
    ∙ cong (λ f → mapFo f φ) (funExt (right-reading γ δ))

term : ∀ {ℓ} {K : Type ℓ} {n} (t : Term K n) → TermPresentation t
term (con k) = term-presentation 1 (k ∷ []) (con zero) refl
term (var i) = term-presentation 0 [] (var i) refl

formula : ∀ {ℓ} {K : Type ℓ} {n} (φ : Formula K n) → FormulaPresentation φ
formula (t ∈̇ u) with term t | term u
... | term-presentation m γ s hs | term-presentation r δ v hv =
  formula-presentation (m + r) (γ ++ δ) (mapTm (left r) s ∈̇ mapTm (right m) v)
    (cong₂ _∈̇_ (term-left γ δ s ∙ hs) (term-right γ δ v ∙ hv))
formula (t ≐ u) with term t | term u
... | term-presentation m γ s hs | term-presentation r δ v hv =
  formula-presentation (m + r) (γ ++ δ) (mapTm (left r) s ≐ mapTm (right m) v)
    (cong₂ _≐_ (term-left γ δ s ∙ hs) (term-right γ δ v ∙ hv))
formula (φ ∧̇ ψ) with formula φ | formula ψ
... | formula-presentation m γ χ hχ | formula-presentation r δ θ hθ =
  formula-presentation (m + r) (γ ++ δ) (mapFo (left r) χ ∧̇ mapFo (right m) θ)
    (cong₂ _∧̇_ (formula-left γ δ χ ∙ hχ) (formula-right γ δ θ ∙ hθ))
formula (φ ∨̇ ψ) with formula φ | formula ψ
... | formula-presentation m γ χ hχ | formula-presentation r δ θ hθ =
  formula-presentation (m + r) (γ ++ δ) (mapFo (left r) χ ∨̇ mapFo (right m) θ)
    (cong₂ _∨̇_ (formula-left γ δ χ ∙ hχ) (formula-right γ δ θ ∙ hθ))
formula (φ ⇒̇ ψ) with formula φ | formula ψ
... | formula-presentation m γ χ hχ | formula-presentation r δ θ hθ =
  formula-presentation (m + r) (γ ++ δ) (mapFo (left r) χ ⇒̇ mapFo (right m) θ)
    (cong₂ _⇒̇_ (formula-left γ δ χ ∙ hχ) (formula-right γ δ θ ∙ hθ))
formula ⊥̇ = formula-presentation 0 [] ⊥̇ refl
formula (∃̇ φ) with formula φ
... | formula-presentation m γ ψ equal = formula-presentation m γ (∃̇ ψ) (cong ∃̇_ equal)
formula (∀̇ φ) with formula φ
... | formula-presentation m γ ψ equal = formula-presentation m γ (∀̇ ψ) (cong ∀̇_ equal)
formula (∀̇∈ t φ) with term t | formula φ
... | term-presentation m γ s hs | formula-presentation r δ ψ hψ =
  formula-presentation (m + r) (γ ++ δ) (∀̇∈ (mapTm (left r) s) (mapFo (right m) ψ))
    (cong₂ ∀̇∈ (term-left γ δ s ∙ hs) (formula-right γ δ ψ ∙ hψ))
formula (∃̇∈ t φ) with term t | formula φ
... | term-presentation m γ s hs | formula-presentation r δ ψ hψ =
  formula-presentation (m + r) (γ ++ δ) (∃̇∈ (mapTm (left r) s) (mapFo (right m) ψ))
    (cong₂ ∃̇∈ (term-left γ δ s ∙ hs) (formula-right γ δ ψ ∙ hψ))

pureTerm : ∀ {m n} → Term (Fin m) n → Term ⊥₀ (n + m)
pureTerm {n = n} (con i) = var (right n i)
pureTerm {m = m} (var i) = var (left m i)

pureFormula : ∀ {m n} → Formula (Fin m) n → PureFormula (n + m)
pureFormula (t ∈̇ u) = pureTerm t ∈̇ pureTerm u
pureFormula (t ≐ u) = pureTerm t ≐ pureTerm u
pureFormula (φ ∧̇ ψ) = pureFormula φ ∧̇ pureFormula ψ
pureFormula (φ ∨̇ ψ) = pureFormula φ ∨̇ pureFormula ψ
pureFormula (φ ⇒̇ ψ) = pureFormula φ ⇒̇ pureFormula ψ
pureFormula ⊥̇ = ⊥̇
pureFormula (∃̇ φ) = ∃̇ pureFormula φ
pureFormula (∀̇ φ) = ∀̇ pureFormula φ
pureFormula (∀̇∈ t φ) = ∀̇∈ (pureTerm t) (pureFormula φ)
pureFormula (∃̇∈ t φ) = ∃̇∈ (pureTerm t) (pureFormula φ)

module Semantics {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

  open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
  open FOL.Semantics 𝒮 (stableTruth _) using ( module At )
  private module Pure = At ⊥₀ (⊥₀-rec {A = S}) using ( _⊨_; ⟦_⟧ )
  private module Literal = At S id using ( _⊨_ )

  finiteTerm : ∀ {m n} → Vec S m → Vec S n → Term (Fin m) n → S
  finiteTerm {m} δ γ t = At.⟦_⟧ (Fin m) (λ i → lookup i δ) t γ

  finiteSat : ∀ {m n} → Vec S m → Vec S n → Formula (Fin m) n → Ω♯ (ℓ-suc ℓ)
  finiteSat {m} δ γ φ = At._⊨_ (Fin m) (λ i → lookup i δ) γ φ

  term-reading : ∀ {m n} (t : Term (Fin m) n) (γ : Vec S n) (δ : Vec S m)
    → Pure.⟦ pureTerm t ⟧ (γ ++ δ) ≡ finiteTerm δ γ t
  term-reading (con i) γ δ = right-reading γ δ i
  term-reading (var i) γ δ = left-reading γ δ i

  formula-reading : ∀ {m n} (φ : Formula (Fin m) n) (γ : Vec S n) (δ : Vec S m)
    → Pure._⊨_ (γ ++ δ) (pureFormula φ) ≡ finiteSat δ γ φ
  formula-reading (t ∈̇ u) γ δ = cong₂ _∈ˢ_ (term-reading t γ δ) (term-reading u γ δ)
  formula-reading (t ≐ u) γ δ = cong₂ _≈ˢ_ (term-reading t γ δ) (term-reading u γ δ)
  formula-reading (φ ∧̇ ψ) γ δ = cong₂ _∧̃_ (formula-reading φ γ δ) (formula-reading ψ γ δ)
  formula-reading (φ ∨̇ ψ) γ δ = cong₂ _∨̄_ (formula-reading φ γ δ) (formula-reading ψ γ δ)
  formula-reading (φ ⇒̇ ψ) γ δ = cong₂ _⇒̃_ (formula-reading φ γ δ) (formula-reading ψ γ δ)
  formula-reading ⊥̇ γ δ = refl
  formula-reading (∃̇ φ) γ δ = cong (λ P → ∃̄[ x ∶ S ] P x)
    (funExt (λ x → formula-reading φ (x ∷ γ) δ))
  formula-reading (∀̇ φ) γ δ = cong (λ P → ∀̃[ x ∶ S ] P x)
    (funExt (λ x → formula-reading φ (x ∷ γ) δ))
  formula-reading (∀̇∈ t φ) γ δ = cong (λ P → ∀̃[ x ∶ S ] P x)
    (funExt (λ x → cong₂ _⇒̃_ (cong (x ∈ˢ_) (term-reading t γ δ))
      (formula-reading φ (x ∷ γ) δ)))
  formula-reading (∃̇∈ t φ) γ δ = cong (λ P → ∃̄[ x ∶ S ] P x)
    (funExt (λ x → cong₂ _∧̃_ (cong (x ∈ˢ_) (term-reading t γ δ))
      (formula-reading φ (x ∷ γ) δ)))

  record Parameters {κ} {K : Type κ} {n} (ι : K → S) (φ : Formula K n) : Type (ℓ-suc (ℓ-suc ℓ)) where
    constructor parameters
    field
      size : ℕ
      values : Vec S size
      body : PureFormula (n + size)
      reading : (γ : Vec S n) → Pure._⊨_ (γ ++ values) body ≡ At._⊨_ K ι γ φ

  parameterize : ∀ {κ} {K : Type κ} {n} (ι : K → S) (φ : Formula K n) → Parameters ι φ
  parameterize ι φ with formula (mapFo ι φ)
  ... | formula-presentation m δ ψ decode = parameters m δ (pureFormula ψ) (λ γ →
    formula-reading ψ γ δ ∙ sym (⊨-map 𝒮 (stableTruth _) (λ i → lookup i δ) id ψ γ)
      ∙ cong (λ χ → Literal._⊨_ γ χ) decode ∙ ⊨-map 𝒮 (stableTruth _) ι id φ γ)
