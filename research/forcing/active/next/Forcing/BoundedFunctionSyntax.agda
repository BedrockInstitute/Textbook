{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.BoundedFunctionSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; _⇒̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; checkΔ₀ )
open import FOL.Manipulation.Renaming using ( renameFo )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Function; Injection )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

BoundedRelation : S → S → S → Ω♯ (ℓ-suc ℓ)
BoundedRelation A D F = ∀̃[ p ∶ S ] (p ∈ˢ F) ⇒̃
  (∃̄[ x ∶ S ] (x ∈ˢ A) ∧̃ (∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ KPair p x y))

TypedTotal : S → S → S → Ω♯ (ℓ-suc ℓ)
TypedTotal A D F = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ Entry x y F)

BoundedFunctional : S → S → S → Ω♯ (ℓ-suc ℓ)
BoundedFunctional A D F = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃
  (∀̃[ y ∶ S ] (y ∈ˢ D) ⇒̃ (∀̃[ z ∶ S ] (z ∈ˢ D) ⇒̃
    ((Entry x y F ∧̃ Entry x z F) ⇒̃ (y ≈ˢ z))))

BoundedInjective : S → S → S → Ω♯ (ℓ-suc ℓ)
BoundedInjective A D F = ∀̃[ x ∶ S ] (x ∈ˢ A) ⇒̃
  (∀̃[ y ∶ S ] (y ∈ˢ A) ⇒̃ (∀̃[ z ∶ S ] (z ∈ˢ D) ⇒̃
    ((Entry x z F ∧̃ Entry y z F) ⇒̃ (x ≈ˢ y))))

BoundedFunction : S → S → S → Ω♯ (ℓ-suc ℓ)
BoundedFunction A D F = BoundedRelation A D F ∧̃ (TypedTotal A D F ∧̃ BoundedFunctional A D F)

BoundedInjection : S → S → S → Ω♯ (ℓ-suc ℓ)
BoundedInjection A D F = BoundedFunction A D F ∧̃ BoundedInjective A D F

boundedRelationAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
boundedRelationAt A D F = ∀̇∈ (var F) (∃̇∈ (var (suc A))
  (∃̇∈ (var (suc (suc D))) (kPairAt (suc (suc zero)) (suc zero) zero)))

typedTotalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
typedTotalAt A D F = ∀̇∈ (var A) (∃̇∈ (var (suc D)) (entryAt (suc zero) zero (suc (suc F))))

boundedFunctionalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
boundedFunctionalAt A D F = ∀̇∈ (var A) (∀̇∈ (var (suc D)) (∀̇∈ (var (suc (suc D)))
  ((entryAt (suc (suc zero)) (suc zero) (suc (suc (suc F)))
    ∧̇ entryAt (suc (suc zero)) zero (suc (suc (suc F)))) ⇒̇ (var (suc zero) ≐ var zero))))

boundedInjectiveAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
boundedInjectiveAt A D F = ∀̇∈ (var A) (∀̇∈ (var (suc A)) (∀̇∈ (var (suc (suc D)))
  ((entryAt (suc (suc zero)) zero (suc (suc (suc F)))
    ∧̇ entryAt (suc zero) zero (suc (suc (suc F)))) ⇒̇ (var (suc (suc zero)) ≐ var (suc zero)))))

boundedFunctionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
boundedFunctionAt A D F = boundedRelationAt A D F ∧̇ (typedTotalAt A D F ∧̇ boundedFunctionalAt A D F)

boundedInjectionAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
boundedInjectionAt A D F = boundedFunctionAt A D F ∧̇ boundedInjectiveAt A D F

function-bounded : ∀ {κ} {K : Type κ} {n} (A D F : Fin n) → Δ₀ (boundedFunctionAt {K = K} A D F)
function-bounded A D F = checkΔ₀ (boundedFunctionAt A D F) tt

injection-bounded : ∀ {κ} {K : Type κ} {n} (A D F : Fin n) → Δ₀ (boundedInjectionAt {K = K} A D F)
injection-bounded A D F = checkΔ₀ (boundedInjectionAt A D F) tt

function-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (A D F : Fin n)
  → renameFo ρ (boundedFunctionAt {K = K} A D F) ≡ boundedFunctionAt (ρ A) (ρ D) (ρ F)
function-renaming ρ A D F = refl

injection-renaming : ∀ {κ} {K : Type κ} {n m} (ρ : Fin n → Fin m) (A D F : Fin n)
  → renameFo ρ (boundedInjectionAt {K = K} A D F) ≡ boundedInjectionAt (ρ A) (ρ D) (ρ F)
injection-renaming ρ A D F = refl

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  function-reading : ∀ {n} (A D F : Fin n) (γ : Vec S n)
    → (γ ⊨ boundedFunctionAt A D F) ≡ BoundedFunction (lookup A γ) (lookup D γ) (lookup F γ)
  function-reading A D F γ = Ω♯≡ (λ h → h) (λ h → h)

  injection-reading : ∀ {n} (A D F : Fin n) (γ : Vec S n)
    → (γ ⊨ boundedInjectionAt A D F) ≡ BoundedInjection (lookup A γ) (lookup D γ) (lookup F γ)
  injection-reading A D F γ = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds )

  relation-out : (A D F : S) → ⟨ BoundedRelation A D F ⟩♯ → ⟨ Relation A D F ⟩♯
  relation-out A D F bounded p hp = map¬¬
    (λ { (x , hx , ys) → x , map¬¬ (λ { (y , hy , pair) → y , hx , hy , pair }) ys }) (bounded p hp)

  relation-in : (A D F : S) → ⟨ Relation A D F ⟩♯ → ⟨ BoundedRelation A D F ⟩♯
  relation-in A D F relation p hp = rec¬¬ (∃̄[ x ∶ S ] (x ∈ˢ A) ∧̃ (∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ KPair p x y))
    (λ { (x , ys) → map¬¬ (λ { (y , hx , hy , pair) → x , hx , ∣ y , hy , pair ∣¬¬ }) ys }) (relation p hp)

  function-out : (A D F : S) → ⟨ BoundedFunction A D F ⟩♯ → ⟨ Function A D F ⟩♯
  function-out A D F bounded = relation ,
    (λ x hx → map¬¬ (λ { (y , hy , entry) → y , entry }) (fst (snd bounded) x hx)) ,
    λ x y z (left , right) → snd (snd bounded) x
      (fst (Functions.entry-bounds A D F x y relation left)) y
      (snd (Functions.entry-bounds A D F x y relation left)) z
      (snd (Functions.entry-bounds A D F x z relation right)) (left , right)
    where
    relation : ⟨ Relation A D F ⟩♯
    relation = relation-out A D F (fst bounded)

  function-in : (A D F : S) → ⟨ Function A D F ⟩♯ → ⟨ BoundedFunction A D F ⟩♯
  function-in A D F function = relation-in A D F (fst function) ,
    (λ x hx → map¬¬ (λ { (y , entry) → y , snd (Functions.entry-bounds A D F x y (fst function) entry) , entry })
      (fst (snd function) x hx)) ,
    λ x hx y hy z hz entries → snd (snd function) x y z entries

  injection-out : (A D F : S) → ⟨ BoundedInjection A D F ⟩♯ → ⟨ Injection A D F ⟩♯
  injection-out A D F bounded = function , λ x y z (left , right) → snd bounded x
    (fst (Functions.entry-bounds A D F x z (fst function) left)) y
    (fst (Functions.entry-bounds A D F y z (fst function) right)) z
    (snd (Functions.entry-bounds A D F x z (fst function) left)) (left , right)
    where
    function : ⟨ Function A D F ⟩♯
    function = function-out A D F (fst bounded)

  injection-in : (A D F : S) → ⟨ Injection A D F ⟩♯ → ⟨ BoundedInjection A D F ⟩♯
  injection-in A D F injection = function-in A D F (fst injection) ,
    λ x hx y hy z hz entries → snd injection x y z entries

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
