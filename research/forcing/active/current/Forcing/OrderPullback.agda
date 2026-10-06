{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrderPullback {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_; ∃̇∈; var )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions

open hPropView 𝒮
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasSeparation )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( entry-bounds; module Defined )

  module On (A B F W : S) (injection : ⟨ Injection A B F ⟩) (originalOrder : ⟨ WellOrder B W ⟩) where

    private
      function = fst injection
      bounds : (x u : S) → ⟨ Entry x u F ⟩ → ⟨ (x ∈ˢ A) ⊓ (u ∈ˢ B) ⟩
      bounds x u = Functions.entry-bounds A B F x u (fst function)

      schema : Formula S 4
      schema = ∃̇ (∃̇ (entryAt (suc (suc zero)) (suc zero) (suc (suc (suc (suc zero))))
        ∧̇ (entryAt (suc (suc (suc zero))) zero (suc (suc (suc (suc zero))))
          ∧̇ entryAt (suc zero) zero (suc (suc (suc (suc (suc zero))))))))
      formula : Formula S 2
      formula = binary schema (F ∷ W ∷ [])
    private module Built = Functions.Defined A A formula using ( entry-reading; graph )

    private
      Witness : S → S → hProp ℓ
      Witness x y = ∃[ u ∶ S ] ∃[ v ∶ S ] Entry x u F ⊓ (Entry y v F ⊓ Entry u v W)

      formula-reading : (x y : S) → ((x ∷ y ∷ []) ⊨ formula) ≡ Witness x y
      formula-reading x y = binary-reading schema (F ∷ W ∷ []) x y

    order : S
    order = Built.graph

    private
      order-out : (x y : S) → ⟨ Entry x y order ⟩ → ⟨ Witness x y ⟩
      order-out x y root = subst ⟨_⟩ (formula-reading x y) (snd (snd (subst ⟨_⟩ (Built.entry-reading x y) root)))

      order-in : (x y u v : S) → ⟨ x ∈ˢ A ⟩ → ⟨ y ∈ˢ A ⟩
        → ⟨ Entry x u F ⟩ → ⟨ Entry y v F ⟩ → ⟨ Entry u v W ⟩ → ⟨ Entry x y order ⟩
      order-in x y u v hx hy xu yv uv = subst ⟨_⟩ (sym (Built.entry-reading x y))
        (hx , hy , subst ⟨_⟩ (sym (formula-reading x y)) ∣ u , ∣ v , xu , yv , uv ∣₁ ∣₁)

      irreflexive : (x : S) → ⟨ x ∈ˢ A ⟩ → ⟨ Entry x x order ⟩ → ⟨ ⊥ {ℓ} ⟩
      irreflexive x hx root = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (u , values) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (v , xu , xv , uv) → fst originalOrder v (snd (bounds x v xv))
            (subst (λ a → ⟨ Entry a v W ⟩) (reflect u v (snd (snd function) x u v (xu , xv))) uv) }) values })
        (order-out x x root)

      transitive : (x : S) → ⟨ x ∈ˢ A ⟩ → (y : S) → ⟨ y ∈ˢ A ⟩ → (z : S) → ⟨ z ∈ˢ A ⟩
        → ⟨ Entry x y order ⟩ → ⟨ Entry y z order ⟩ → ⟨ Entry x z order ⟩
      transitive x hx y hy z hz xy yz = rec₁ ⟨ Entry x z order ⟩isProp
        (λ { (u , values) → rec₁ ⟨ Entry x z order ⟩isProp
          (λ { (v , xu , yv , uv) → rec₁ ⟨ Entry x z order ⟩isProp
            (λ { (a , outputs) → rec₁ ⟨ Entry x z order ⟩isProp
              (λ { (b , ya , zb , ab) → order-in x z u b hx hz xu zb
                (fst (snd originalOrder) u (snd (bounds x u xu)) a (snd (bounds y a ya)) b (snd (bounds z b zb))
                  (subst (λ t → ⟨ Entry u t W ⟩) (reflect v a (snd (snd function) y v a (yv , ya))) uv) ab) }) outputs })
            (order-out y z yz) }) values }) (order-out x y xy)

      comparable : (x : S) → ⟨ x ∈ˢ A ⟩ → (y : S) → ⟨ y ∈ˢ A ⟩
        → ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩
      comparable x hx y hy = rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
        (λ { (u , xu) → rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
          (λ { (v , yv) → rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
            (λ { (inl same) → ∣ inl (snd injection x y u
              (xu , subst (λ t → ⟨ Entry y t F ⟩) (sym (reflect u v same)) yv)) ∣₁
               ; (inr comparison) → map₁
                 (λ { (inl uv) → inr ∣ inl (order-in x y u v hx hy xu yv uv) ∣₁
                    ; (inr vu) → inr ∣ inr (order-in y x v u hy hx yv xu vu) ∣₁ }) comparison })
            (fst (snd (snd originalOrder)) u (snd (bounds x u xu)) v (snd (bounds y v yv))) })
          (fst (snd function) y hy) }) (fst (snd function) x hx)

      imageSchema : Formula S 3
      imageSchema = ∃̇∈ (var (suc zero)) (entryAt zero (suc zero) (suc (suc (suc zero))))

      imageFormula : S → Formula S 1
      imageFormula T = unary imageSchema (T ∷ F ∷ [])

      imageFormula-reading : (T u : S) → ((u ∷ []) ⊨ imageFormula T)
        ≡ (∃[ x ∶ S ] (x ∈ˢ T) ⊓ Entry x u F)
      imageFormula-reading T u = unary-reading imageSchema (T ∷ F ∷ []) u

      minimum : (T : S) → ⟨ (T ⊆ˢ A) ⊓ (∃[ x ∶ S ] x ∈ˢ T) ⟩
        → ⟨ ∃[ x ∶ S ] (x ∈ˢ T) ⊓ (∀[ y ∶ S ] (y ∈ˢ T) ⇒ (Entry y x order ⇒ ⊥ {ℓ})) ⟩
      minimum T (subset , inhabited) = rec₁ ⟨ ∃[ x ∶ S ] (x ∈ˢ T)
          ⊓ (∀[ y ∶ S ] (y ∈ˢ T) ⇒ (Entry y x order ⇒ ⊥ {ℓ})) ⟩isProp choose
        (snd (snd (snd originalOrder)) U (below , nonempty))
        where
        supplier = Sets.hasSeparation B (imageFormula T)
        U = ℩ supplier

        reading : (u : S) → (u ∈ˢ U) ≡ ((u ∈ˢ B) ⊓ (∃[ x ∶ S ] (x ∈ˢ T) ⊓ Entry x u F))
        reading u = ℩-spec supplier u ∙ cong ((u ∈ˢ B) ⊓_) (imageFormula-reading T u)

        below : ⟨ U ⊆ˢ B ⟩
        below u hu = fst (subst ⟨_⟩ (reading u) hu)

        nonempty : ⟨ ∃[ u ∶ S ] u ∈ˢ U ⟩
        nonempty = rec₁ ⟨ ∃[ u ∶ S ] u ∈ˢ U ⟩isProp
          (λ { (x , hx) → map₁ (λ { (u , xu) → u , subst ⟨_⟩ (sym (reading u))
            (snd (bounds x u xu) , ∣ x , hx , xu ∣₁) }) (fst (snd function) x (subset x hx)) }) inhabited

        choose : Σ[ u ∶ S ] ⟨ (u ∈ˢ U) ⊓ (∀[ v ∶ S ] (v ∈ˢ U) ⇒ (Entry v u W ⇒ ⊥ {ℓ})) ⟩
          → ⟨ ∃[ x ∶ S ] (x ∈ˢ T) ⊓ (∀[ y ∶ S ] (y ∈ˢ T) ⇒ (Entry y x order ⇒ ⊥ {ℓ})) ⟩
        choose (u , hu , least) = rec₁ ⟨ ∃[ x ∶ S ] (x ∈ˢ T)
            ⊓ (∀[ y ∶ S ] (y ∈ˢ T) ⇒ (Entry y x order ⇒ ⊥ {ℓ})) ⟩isProp
          (λ { (x , hx , xu) → ∣ x , hx , minimal x xu ∣₁ }) (snd (subst ⟨_⟩ (reading u) hu))
          where
          minimal : (x : S) → ⟨ Entry x u F ⟩ → (y : S) → ⟨ y ∈ˢ T ⟩ → ⟨ Entry y x order ⟩ → ⟨ ⊥ {ℓ} ⟩
          minimal x xu y hy root = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (v , outputs) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
              (λ { (w , yv , xw , vw) → least v (subst ⟨_⟩ (sym (reading v))
                (snd (bounds y v yv) , ∣ y , hy , yv ∣₁))
                (subst (λ t → ⟨ Entry v t W ⟩) (reflect w u (snd (snd function) x w u (xw , xu))) vw) }) outputs })
            (order-out y x root)

    well-order : ⟨ WellOrder A order ⟩
    well-order = irreflexive , transitive , comparable , minimum

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) public
