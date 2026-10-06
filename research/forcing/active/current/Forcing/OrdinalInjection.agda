{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinalInjection {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinal-transitive; ordinal-irreflexive; ordinal-relation-transitive; ordinal-comparable; ordinal-minimum )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Injection )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.GraphOperations
import Forcing.OrderTypeSyntax

open hPropView 𝒮
open At S id using ( _⊨_ )
private module Types = Forcing.OrderTypeSyntax 𝒮 using ( Body; Collapse; OrderType; Range; Steps )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( hasPair; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models using ( entry-bounds; module Defined )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range-reading; range )
  module On (A B F : S) (ordinal : ⟨ Ordinal A ⟩) (injection : ⟨ Injection A B F ⟩) where

    image : S
    image = Operations.range F

    private
      original = fst injection
      bounds : (x y : S) → ⟨ Entry x y F ⟩ → ⟨ (x ∈ˢ A) ⊓ (y ∈ˢ B) ⟩
      bounds x y = Functions.entry-bounds A B F x y (fst original)

    image-reading : (y : S) → (y ∈ˢ image) ≡ (∃[ x ∶ S ] Entry x y F)
    image-reading = Operations.range-reading F

    image-subset : ⟨ image ⊆ˢ B ⟩
    image-subset y hy = rec₁ ⟨ y ∈ˢ B ⟩isProp
      (λ { (x , entry) → snd (bounds x y entry) }) (subst ⟨_⟩ (image-reading y) hy)

    private
      inverseSchema : Formula S 3
      inverseSchema = entryAt (suc zero) zero (suc (suc zero))
      inverseFormula : Formula S 2
      inverseFormula = binary inverseSchema (F ∷ [])
    private module Inverse = Functions.Defined image A inverseFormula using ( entry-reading; graph; typed )

    private
      inverse-reading : (y x : S) → ((y ∷ x ∷ []) ⊨ inverseFormula) ≡ Entry x y F
      inverse-reading y x = binary-reading inverseSchema (F ∷ []) y x

    inverse : S
    inverse = Inverse.graph

    inverse-entry : (y x : S) → Entry y x inverse ≡ ((y ∈ˢ image) ⊓ ((x ∈ˢ A) ⊓ Entry x y F))
    inverse-entry y x = Inverse.entry-reading y x
      ∙ cong ((y ∈ˢ image) ⊓_) (cong ((x ∈ˢ A) ⊓_) (inverse-reading y x))

    inverse-typed : ⟨ Relation image A inverse ⟩
    inverse-typed = Inverse.typed

    inverse-coverage : (y : S) → ⟨ y ∈ˢ image ⟩ → ⟨ ∃[ x ∶ S ] Entry y x inverse ⟩
    inverse-coverage y hy = map₁ (λ { (x , entry) → x , subst ⟨_⟩ (sym (inverse-entry y x))
      (hy , fst (bounds x y entry) , entry) }) (subst ⟨_⟩ (image-reading y) hy)

    private
      orderSchema : Formula S 3
      orderSchema = ∃̇ (∃̇
        (entryAt (suc zero) (suc (suc zero)) (suc (suc (suc (suc zero))))
          ∧̇ (entryAt zero (suc (suc (suc zero))) (suc (suc (suc (suc zero))))
            ∧̇ (var (suc zero) ∈̇ var zero))))
      orderFormula : Formula S 2
      orderFormula = binary orderSchema (F ∷ [])
    private module Ordered = Functions.Defined image image orderFormula using ( entry-reading; graph; typed )

    private
      orderFormula-reading : (x y : S) → ((x ∷ y ∷ []) ⊨ orderFormula)
        ≡ (∃[ u ∶ S ] ∃[ v ∶ S ] Entry u x F ⊓ (Entry v y F ⊓ (u ∈ˢ v)))
      orderFormula-reading x y = binary-reading orderSchema (F ∷ []) x y

    order : S
    order = Ordered.graph

    order-typed : ⟨ Relation image image order ⟩
    order-typed = Ordered.typed

    private
      Witness : S → S → hProp ℓ
      Witness x y = ∃[ u ∶ S ] ∃[ v ∶ S ] Entry u x F ⊓ (Entry v y F ⊓ (u ∈ˢ v))

      order-out : (x y : S) → ⟨ Entry x y order ⟩ → ⟨ Witness x y ⟩
      order-out x y root = subst ⟨_⟩ (orderFormula-reading x y)
        (snd (snd (subst ⟨_⟩ (Ordered.entry-reading x y) root)))

      order-in : (x y u v : S) → ⟨ x ∈ˢ image ⟩ → ⟨ y ∈ˢ image ⟩
        → ⟨ Entry u x F ⟩ → ⟨ Entry v y F ⟩ → ⟨ u ∈ˢ v ⟩ → ⟨ Entry x y order ⟩
      order-in x y u v hx hy ux vy before = subst ⟨_⟩ (sym (Ordered.entry-reading x y))
        (hx , hy , subst ⟨_⟩ (sym (orderFormula-reading x y)) ∣ u , ∣ v , ux , vy , before ∣₁ ∣₁)

      injective : (x y t : S) → ⟨ Entry x t F ⟩ → ⟨ Entry y t F ⟩ → x ≡ y
      injective x y t hx hy = reflect x y (snd injection x y t (hx , hy))

      irreflexive : (x : S) → ⟨ x ∈ˢ image ⟩ → ⟨ Entry x x order ⟩ → ⟨ ⊥ {ℓ} ⟩
      irreflexive x hx root = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (u , values) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (v , ux , vx , before) → ordinal-irreflexive A ordinal v (fst (bounds v x vx))
            (subst (λ a → ⟨ a ∈ˢ v ⟩) (injective u v x ux vx) before) }) values }) (order-out x x root)

      transitive : (x : S) → ⟨ x ∈ˢ image ⟩ → (y : S) → ⟨ y ∈ˢ image ⟩
        → (z : S) → ⟨ z ∈ˢ image ⟩ → ⟨ Entry x y order ⟩ → ⟨ Entry y z order ⟩ → ⟨ Entry x z order ⟩
      transitive x hx y hy z hz xy yz = rec₁ ⟨ Entry x z order ⟩isProp
        (λ { (u , values) → rec₁ ⟨ Entry x z order ⟩isProp
          (λ { (v , ux , vy , uv) → rec₁ ⟨ Entry x z order ⟩isProp
            (λ { (a , outputs) → rec₁ ⟨ Entry x z order ⟩isProp
              (λ { (b , ay , bz , ab) → order-in x z u b hx hz ux bz
                (ordinal-relation-transitive A ordinal u (fst (bounds u x ux))
                  a (fst (bounds a y ay)) b (fst (bounds b z bz))
                  (subst (λ w → ⟨ u ∈ˢ w ⟩) (injective v a y vy ay) uv) ab) }) outputs })
            (order-out y z yz) }) values }) (order-out x y xy)

      comparable : (x : S) → ⟨ x ∈ˢ image ⟩ → (y : S) → ⟨ y ∈ˢ image ⟩
        → ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩
      comparable x hx y hy = rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
        (λ { (u , ux) → rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
          (λ { (v , vy) → rec₁ ⟨ (x ≈ˢ y) ⊔ (Entry x y order ⊔ Entry y x order) ⟩isProp
            (λ { (inl same) → ∣ inl (snd (snd original) u x y
              (ux , subst (λ a → ⟨ Entry a y F ⟩) (sym (reflect u v same)) vy)) ∣₁
               ; (inr comparison) → map₁
                 (λ { (inl uv) → inr ∣ inl (order-in x y u v hx hy ux vy uv) ∣₁
                    ; (inr vu) → inr ∣ inr (order-in y x v u hy hx vy ux vu) ∣₁ }) comparison })
            (ordinal-comparable A ordinal u (fst (bounds u x ux)) v (fst (bounds v y vy))) })
          (subst ⟨_⟩ (image-reading y) hy) }) (subst ⟨_⟩ (image-reading x) hx)

      preimageSchema : Formula S 3
      preimageSchema = ∃̇∈ (var (suc zero)) (entryAt (suc zero) zero (suc (suc (suc zero))))

      preimageFormula : S → Formula S 1
      preimageFormula T = unary preimageSchema (T ∷ F ∷ [])

      preimageFormula-reading : (T x : S) → ((x ∷ []) ⊨ preimageFormula T)
        ≡ (∃[ y ∶ S ] (y ∈ˢ T) ⊓ Entry x y F)
      preimageFormula-reading T x = unary-reading preimageSchema (T ∷ F ∷ []) x

      minimum : (T : S) → ⟨ (T ⊆ˢ image) ⊓ (∃[ y ∶ S ] y ∈ˢ T) ⟩
        → ⟨ ∃[ y ∶ S ] (y ∈ˢ T) ⊓ (∀[ z ∶ S ] (z ∈ˢ T) ⇒ (Entry z y order ⇒ ⊥ {ℓ})) ⟩
      minimum T (subset , inhabited) = rec₁ ⟨ ∃[ y ∶ S ] (y ∈ˢ T)
          ⊓ (∀[ z ∶ S ] (z ∈ˢ T) ⇒ (Entry z y order ⇒ ⊥ {ℓ})) ⟩isProp choose
        (ordinal-minimum A ordinal U (below , nonempty))
        where
        supplier = Sets.hasSeparation A (preimageFormula T)
        U = ℩ supplier

        reading : (x : S) → (x ∈ˢ U) ≡ ((x ∈ˢ A) ⊓ (∃[ y ∶ S ] (y ∈ˢ T) ⊓ Entry x y F))
        reading x = ℩-spec supplier x ∙ cong ((x ∈ˢ A) ⊓_) (preimageFormula-reading T x)

        below : ⟨ U ⊆ˢ A ⟩
        below x hx = fst (subst ⟨_⟩ (reading x) hx)

        nonempty : ⟨ ∃[ x ∶ S ] x ∈ˢ U ⟩
        nonempty = rec₁ ⟨ ∃[ x ∶ S ] x ∈ˢ U ⟩isProp
          (λ { (y , hy) → map₁ (λ { (x , entry) → x , subst ⟨_⟩ (sym (reading x))
            (fst (bounds x y entry) , ∣ y , hy , entry ∣₁) })
            (subst ⟨_⟩ (image-reading y) (subset y hy)) }) inhabited

        choose : Σ[ u ∶ S ] ⟨ (u ∈ˢ U) ⊓ (∀[ v ∶ S ] (v ∈ˢ U) ⇒ ((v ∈ˢ u) ⇒ ⊥ {ℓ})) ⟩
          → ⟨ ∃[ y ∶ S ] (y ∈ˢ T) ⊓ (∀[ z ∶ S ] (z ∈ˢ T) ⇒ (Entry z y order ⇒ ⊥ {ℓ})) ⟩
        choose (u , hu , least) = rec₁ ⟨ ∃[ y ∶ S ] (y ∈ˢ T)
            ⊓ (∀[ z ∶ S ] (z ∈ˢ T) ⇒ (Entry z y order ⇒ ⊥ {ℓ})) ⟩isProp
          (λ { (y , hy , uy) → ∣ y , hy , minimal y uy ∣₁ }) (snd (subst ⟨_⟩ (reading u) hu))
          where
          minimal : (y : S) → ⟨ Entry u y F ⟩ → (z : S) → ⟨ z ∈ˢ T ⟩ → ⟨ Entry z y order ⟩ → ⟨ ⊥ {ℓ} ⟩
          minimal y uy z hz root = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (v , outputs) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
              (λ { (w , vz , wy , before) → least v
                (subst ⟨_⟩ (sym (reading v)) (fst (bounds v z vz) , ∣ z , hz , vz ∣₁))
                (subst (λ a → ⟨ v ∈ˢ a ⟩) (injective w u y wy uy) before) }) outputs }) (order-out z y root)

    well-order : ⟨ WellOrder image order ⟩
    well-order = irreflexive , transitive , comparable , minimum

    private
      collapsed : ⟨ Types.Collapse image order inverse ⟩
      collapsed =
        (λ p hp → map₁ (λ { (x , values) → x , map₁
          (λ { (u , hx , hu , pair) → u , hx , pair }) values }) (inverse-typed p hp)) ,
        inverse-coverage , steps
        where
        steps : ⟨ Types.Steps image order inverse ⟩
        steps x u root z = forward , backward
          where
          cell = subst ⟨_⟩ (inverse-entry x u) root
          ux = snd (snd cell)

          forward : ⟨ z ∈ˢ u ⟩ → ⟨ Types.Body image order inverse x z ⟩
          forward before = map₁ (λ { (y , zy) → y , Operations.entry-range F z y zy ,
            order-in y x z u (Operations.entry-range F z y zy) (fst cell) zy ux before ,
            subst ⟨_⟩ (sym (inverse-entry y z))
              (Operations.entry-range F z y zy , hz , zy) }) (fst (snd original) z hz)
            where
            hz = ordinal-transitive A ordinal u (fst (snd cell)) z before

          backward : ⟨ Types.Body image order inverse x z ⟩ → ⟨ z ∈ˢ u ⟩
          backward = rec₁ ⟨ z ∈ˢ u ⟩isProp (λ { (y , hy , before , value) →
            rec₁ ⟨ z ∈ˢ u ⟩isProp (λ { (v , outputs) → rec₁ ⟨ z ∈ˢ u ⟩isProp
              (λ { (w , vy , wx , vw) → subst2 (λ a b → ⟨ a ∈ˢ b ⟩)
                (injective v z y vy (snd (snd (subst ⟨_⟩ (inverse-entry y z) value))))
                (injective w u x wx ux) vw }) outputs }) (order-out y x before) })

      inverse-range : ⟨ Types.Range A inverse ⟩
      inverse-range u =
        (λ hu → map₁ (λ { (x , ux) → x , subst ⟨_⟩ (sym (inverse-entry x u))
          (Operations.entry-range F u x ux , hu , ux) }) (fst (snd original) u hu)) ,
        rec₁ ⟨ u ∈ˢ A ⟩isProp (λ { (x , root) → fst (snd (subst ⟨_⟩ (inverse-entry x u) root)) })

    order-type : ⟨ Types.OrderType image order A ⟩
    order-type = ordinal , ∣ inverse , collapsed , inverse-range ∣₁

module FromZFC (model : OrdinaryZFC) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) public
