{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryWellOrder {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∧̇_; _∈̇_; _⇒̇_; ⊥̇; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.FunctionSyntax 𝒮 using ( Injection )
open import Forcing.OrdinalSyntax 𝒮 using ( ordinal-minimum; ordinal-comparable )
open import Forcing.OrdinalEnumeration 𝒮 using ( Enumeration )
open import Forcing.WellOrder 𝒮 using ( HasWellOrder; WellOrder )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinalEnumeration
import Forcing.SetFunctions
import Forcing.OrderPullback

open hPropView 𝒮
open At S id using ( _⊨_ )

Chosen : S → S → S → S → hProp ℓ
Chosen D F x i = Entry i x F ⊓ (∀[ j ∶ S ] (j ∈ˢ D) ⇒ (Entry j x F ⇒ ((j ∈ˢ i) ⇒ ⊥ {ℓ})))

private
  chosenSchema : Formula S 4
  chosenSchema = entryAt (suc zero) zero (suc (suc (suc zero)))
    ∧̇ ∀̇∈ (var (suc (suc zero)))
      (entryAt zero (suc zero) (suc (suc (suc (suc zero)))) ⇒̇ ((var zero ∈̇ var (suc (suc zero))) ⇒̇ ⊥̇))

chosenFormula : S → S → Formula S 2
chosenFormula D F = binary chosenSchema (D ∷ F ∷ [])

chosen-reading : (D F x i : S) → ((x ∷ i ∷ []) ⊨ chosenFormula D F) ≡ Chosen D F x i
chosen-reading D F x i = binary-reading chosenSchema (D ∷ F ∷ []) x i

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) (lem : LEM ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasSeparation )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models lem using ( coded-well-order; membership-graph )
  private module Enumerations = Forcing.OrdinalEnumeration.FromTheory 𝒮 reflect realize models choice lem using ( hasEnumerations )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( entry-bounds; module Defined )
  private module Pullbacks = Forcing.OrderPullback.FromTheory 𝒮 reflect realize models using ( module On )

  module FromEnumeration (A D F : S) (enumeration : ⟨ Enumeration A D F ⟩) where

    private
      ordinal = fst enumeration
      function = fst (snd enumeration)
      surjective = snd (snd enumeration)
    private module Graph = Functions.Defined A D (chosenFormula D F) using ( entry-reading; function; graph )

    private
      fiberSchema : Formula S 3
      fiberSchema = entryAt zero (suc zero) (suc (suc zero))
      fiberFormula : S → Formula S 1
      fiberFormula x = unary fiberSchema (x ∷ F ∷ [])
      fiberFormula-reading : (x i : S) → ((i ∷ []) ⊨ fiberFormula x) ≡ Entry i x F
      fiberFormula-reading x i = unary-reading fiberSchema (x ∷ F ∷ []) i

      total : (x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ ∃[ i ∶ S ] (i ∈ˢ D) ⊓ ((x ∷ i ∷ []) ⊨ chosenFormula D F) ⟩
      total x hx = map₁ choose (ordinal-minimum D ordinal T (subset , nonempty))
        where
        supplier = Sets.hasSeparation D (fiberFormula x)
        T = ℩ supplier
        reading : (i : S) → (i ∈ˢ T) ≡ ((i ∈ˢ D) ⊓ Entry i x F)
        reading i = ℩-spec supplier i ∙ cong ((i ∈ˢ D) ⊓_) (fiberFormula-reading x i)
        subset : ⟨ T ⊆ˢ D ⟩
        subset i hi = fst (subst ⟨_⟩ (reading i) hi)
        nonempty : ⟨ ∃[ i ∶ S ] i ∈ˢ T ⟩
        nonempty = map₁ (λ { (i , hi , entry) → i , subst ⟨_⟩ (sym (reading i)) (hi , entry) }) (surjective x hx)
        choose : Σ[ i ∶ S ] ⟨ (i ∈ˢ T) ⊓ (∀[ j ∶ S ] (j ∈ˢ T) ⇒ ((j ∈ˢ i) ⇒ ⊥ {ℓ})) ⟩
          → Σ[ i ∶ S ] ⟨ (i ∈ˢ D) ⊓ ((x ∷ i ∷ []) ⊨ chosenFormula D F) ⟩
        choose (i , hi , least) = i , fst cell , subst ⟨_⟩ (sym (chosen-reading D F x i))
          (snd cell , λ j hj entry before → least j (subst ⟨_⟩ (sym (reading j)) (hj , entry)) before)
          where
          cell = subst ⟨_⟩ (reading i) hi

      unique : (x i j : S) → ⟨ x ∈ˢ A ⟩ → ⟨ (x ∷ i ∷ []) ⊨ chosenFormula D F ⟩
        → ⟨ (x ∷ j ∷ []) ⊨ chosenFormula D F ⟩ → ⟨ i ≈ˢ j ⟩
      unique x i j hx hi hj = rec₁ ⟨ i ≈ˢ j ⟩isProp
        (λ { (inl same) → same
           ; (inr comparison) → rec₁ ⟨ i ≈ˢ j ⟩isProp
             (λ { (inl before) → ⊥*-rec (snd other i (fst (Functions.entry-bounds D A F i x (fst function) (fst first))) (fst first) before)
                ; (inr before) → ⊥*-rec (snd first j (fst (Functions.entry-bounds D A F j x (fst function) (fst other))) (fst other) before) }) comparison })
        (ordinal-comparable D ordinal i (fst (Functions.entry-bounds D A F i x (fst function) (fst first)))
          j (fst (Functions.entry-bounds D A F j x (fst function) (fst other))))
        where
        first = subst ⟨_⟩ (chosen-reading D F x i) hi
        other = subst ⟨_⟩ (chosen-reading D F x j) hj

    least-preimage : S
    least-preimage = Graph.graph

    least-preimage-injection : ⟨ Injection A D least-preimage ⟩
    least-preimage-injection = Graph.function total unique , λ x y i (hx , hy) → snd (snd function) i x y
      (fst (subst ⟨_⟩ (chosen-reading D F x i) (snd (snd (subst ⟨_⟩ (Graph.entry-reading x i) hx)))) ,
        fst (subst ⟨_⟩ (chosen-reading D F y i) (snd (snd (subst ⟨_⟩ (Graph.entry-reading y i) hy)))))

    private module Order = Pullbacks.On A D least-preimage (Ordinals.membership-graph D) least-preimage-injection (Ordinals.coded-well-order D ordinal) using ( order; well-order )

    order : S
    order = Order.order

    well-order : ⟨ WellOrder A order ⟩
    well-order = Order.well-order

  hasWellOrder : HasWellOrder
  hasWellOrder A = rec₁ ⟨ ∃[ W ∶ S ] WellOrder A W ⟩isProp
    (λ { (D , graphs) → map₁ (λ { (F , enumeration) → FromEnumeration.order A D F enumeration ,
      FromEnumeration.well-order A D F enumeration }) graphs }) (Enumerations.hasEnumerations A)

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( hasChoice; hasSeparation )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) Sets.hasChoice lem public
