{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrderTypeFunctions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse; Range; OrderType )
import Forcing.AxiomSyntax
import Forcing.SetFunctions
import Forcing.WellOrderCollapse
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( module Defined )
  private module Collapses = Forcing.WellOrderCollapse.FromTheory 𝒮 reflect realize models describes using ( module On )

  forward-injection : (D W A : S) → ⟨ WellOrder D W ⟩♯
    → ⟨ OrderType D W A ⟩♯ → ⟨ CardinalLE D A ⟩♯
  forward-injection D W A order type = rec¬¬ (CardinalLE D A) build (snd type)
    where
    module Order = Collapses.On D W order using ( graph-from-collapse; module FromGraph )

    build : Σ[ F ∶ S ] ⟨ Collapse D W F ∧̃ Range A F ⟩♯ → ⟨ CardinalLE D A ⟩♯
    build (F , collapsed , range) = ∣ Graph.graph , Graph.function total unique , injective ∣¬¬
      where
      module Original = Order.FromGraph F (Order.graph-from-collapse F collapsed) (fst (snd collapsed)) using ( domain; functional; injective )
      schema : Formula S 3
      schema = entryAt zero (suc zero) (suc (suc zero))
      formula : Formula S 2
      formula = binary schema (F ∷ [])
      module Graph = Functions.Defined D A formula using ( entry-reading; function; graph )

      reading : (x y : S) → ((x ∷ y ∷ []) ⊨ formula) ≡ Entry x y F
      reading x y = binary-reading schema (F ∷ []) x y

      total : (x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ A) ∧̃ ((x ∷ y ∷ []) ⊨ formula) ⟩♯
      total x hx = map¬¬ (λ { (y , entry) → y , snd (range y) ∣ x , entry ∣¬¬ ,
        subst ⟨_⟩♯ (sym (reading x y)) entry }) (fst (snd collapsed) x hx)

      unique : (x y z : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ formula ⟩♯
        → ⟨ (x ∷ z ∷ []) ⊨ formula ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique x y z hx hy hz = realize y z (Original.functional x y z
        (subst ⟨_⟩♯ (reading x y) hy) (subst ⟨_⟩♯ (reading x z) hz))

      injective : (x y t : S) → ⟨ Entry x t Graph.graph ⟩♯ × ⟨ Entry y t Graph.graph ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective x y t (hx , hy) = realize x y (Original.injective x y t t
        (subst ⟨_⟩♯ (reading x t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx))))
        (subst ⟨_⟩♯ (reading y t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy)))) refl)

  inverse-injection : (D W A B : S) → ⟨ WellOrder D W ⟩♯ → ⟨ D ⊆ˢ B ⟩♯
    → ⟨ OrderType D W A ⟩♯ → ⟨ CardinalLE A B ⟩♯
  inverse-injection D W A B order subset type = rec¬¬ (CardinalLE A B) build (snd type)
    where
    module Order = Collapses.On D W order using ( graph-from-collapse; module FromGraph )

    build : Σ[ F ∶ S ] ⟨ Collapse D W F ∧̃ Range A F ⟩♯
      → ⟨ CardinalLE A B ⟩♯
    build (F , collapsed , range) = ∣ Inverse.graph , Inverse.function total unique , injective ∣¬¬
      where
      module Original = Order.FromGraph F (Order.graph-from-collapse F collapsed) (fst (snd collapsed)) using ( domain; functional; injective )
      schema : Formula S 3
      schema = entryAt (suc zero) zero (suc (suc zero))
      formula : Formula S 2
      formula = binary schema (F ∷ [])
      module Inverse = Functions.Defined A B formula using ( entry-reading; function; graph )

      reading : (x y : S) → ((x ∷ y ∷ []) ⊨ formula) ≡ Entry y x F
      reading x y = binary-reading schema (F ∷ []) x y

      total : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ formula) ⟩♯
      total x hx = map¬¬ (λ { (y , entry) → y , subset y (Original.domain y x entry) ,
        subst ⟨_⟩♯ (sym (reading x y)) entry }) (fst (range x) hx)

      unique : (x y z : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ formula ⟩♯
        → ⟨ (x ∷ z ∷ []) ⊨ formula ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique x y z hx hy hz = realize y z (Original.injective y z x x
        (subst ⟨_⟩♯ (reading x y) hy) (subst ⟨_⟩♯ (reading x z) hz) refl)

      injective : (x y t : S) → ⟨ Entry x t Inverse.graph ⟩♯ × ⟨ Entry y t Inverse.graph ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective x y t (hx , hy) = realize x y (Original.functional t x y
        (subst ⟨_⟩♯ (reading x t) (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading x t) hx))))
        (subst ⟨_⟩♯ (reading y t) (snd (snd (subst ⟨_⟩♯ (Inverse.entry-reading y t) hy)))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
