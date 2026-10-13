{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalInjection {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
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
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
private module Types = Forcing.OrderTypeSyntax 𝒮 using ( Body; Collapse; OrderType; Range; Steps )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds; module Defined )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range-reading; range )
  module On (A B F : S) (ordinal : ⟨ Ordinal A ⟩♯) (injection : ⟨ Injection A B F ⟩♯) where

    image : S
    image = Operations.range F

    private
      original = fst injection
      bounds : (x y : S) → ⟨ Entry x y F ⟩♯ → ⟨ (x ∈ˢ A) ∧̃ (y ∈ˢ B) ⟩♯
      bounds x y = Functions.entry-bounds A B F x y (fst original)

    image-reading : (y : S) → (y ∈ˢ image) ≡ (∃̄[ x ∶ S ] Entry x y F)
    image-reading = Operations.range-reading F

    image-subset : ⟨ image ⊆ˢ B ⟩♯
    image-subset y hy = rec¬¬ (y ∈ˢ B)
      (λ { (x , entry) → snd (bounds x y entry) }) (subst ⟨_⟩♯ (image-reading y) hy)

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

    inverse-entry : (y x : S) → Entry y x inverse ≡ ((y ∈ˢ image) ∧̃ ((x ∈ˢ A) ∧̃ Entry x y F))
    inverse-entry y x = Inverse.entry-reading y x
      ∙ cong ((y ∈ˢ image) ∧̃_) (cong ((x ∈ˢ A) ∧̃_) (inverse-reading y x))

    inverse-typed : ⟨ Relation image A inverse ⟩♯
    inverse-typed = Inverse.typed

    inverse-coverage : (y : S) → ⟨ y ∈ˢ image ⟩♯ → ⟨ ∃̄[ x ∶ S ] Entry y x inverse ⟩♯
    inverse-coverage y hy = map¬¬ (λ { (x , entry) → x , subst ⟨_⟩♯ (sym (inverse-entry y x))
      (hy , fst (bounds x y entry) , entry) }) (subst ⟨_⟩♯ (image-reading y) hy)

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
        ≡ (∃̄[ u ∶ S ] ∃̄[ v ∶ S ] Entry u x F ∧̃ (Entry v y F ∧̃ (u ∈ˢ v)))
      orderFormula-reading x y = binary-reading orderSchema (F ∷ []) x y

    order : S
    order = Ordered.graph

    order-typed : ⟨ Relation image image order ⟩♯
    order-typed = Ordered.typed

    private
      Witness : S → S → Ω♯ (ℓ-suc ℓ)
      Witness x y = ∃̄[ u ∶ S ] ∃̄[ v ∶ S ] Entry u x F ∧̃ (Entry v y F ∧̃ (u ∈ˢ v))

      order-out : (x y : S) → ⟨ Entry x y order ⟩♯ → ⟨ Witness x y ⟩♯
      order-out x y root = subst ⟨_⟩♯ (orderFormula-reading x y)
        (snd (snd (subst ⟨_⟩♯ (Ordered.entry-reading x y) root)))

      order-in : (x y u v : S) → ⟨ x ∈ˢ image ⟩♯ → ⟨ y ∈ˢ image ⟩♯
        → ⟨ Entry u x F ⟩♯ → ⟨ Entry v y F ⟩♯ → ⟨ u ∈ˢ v ⟩♯ → ⟨ Entry x y order ⟩♯
      order-in x y u v hx hy ux vy before = subst ⟨_⟩♯ (sym (Ordered.entry-reading x y))
        (hx , hy , subst ⟨_⟩♯ (sym (orderFormula-reading x y)) ∣ u , ∣ v , ux , vy , before ∣¬¬ ∣¬¬)

      injective : (x y t : S) → ⟨ Entry x t F ⟩♯ → ⟨ Entry y t F ⟩♯ → x ≡ y
      injective x y t hx hy = reflect x y (snd injection x y t (hx , hy))

      irreflexive : (x : S) → ⟨ x ∈ˢ image ⟩♯ → ⟨ Entry x x order ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      irreflexive x hx root = rec¬¬ ⊥̃
        (λ { (u , values) → rec¬¬ ⊥̃
          (λ { (v , ux , vx , before) → ordinal-irreflexive A ordinal v (fst (bounds v x vx))
            (subst (λ a → ⟨ a ∈ˢ v ⟩♯) (injective u v x ux vx) before) }) values }) (order-out x x root)

      transitive : (x : S) → ⟨ x ∈ˢ image ⟩♯ → (y : S) → ⟨ y ∈ˢ image ⟩♯
        → (z : S) → ⟨ z ∈ˢ image ⟩♯ → ⟨ Entry x y order ⟩♯ → ⟨ Entry y z order ⟩♯ → ⟨ Entry x z order ⟩♯
      transitive x hx y hy z hz xy yz = rec¬¬ (Entry x z order)
        (λ { (u , values) → rec¬¬ (Entry x z order)
          (λ { (v , ux , vy , uv) → rec¬¬ (Entry x z order)
            (λ { (a , outputs) → rec¬¬ (Entry x z order)
              (λ { (b , ay , bz , ab) → order-in x z u b hx hz ux bz
                (ordinal-relation-transitive A ordinal u (fst (bounds u x ux))
                  a (fst (bounds a y ay)) b (fst (bounds b z bz))
                  (subst (λ w → ⟨ u ∈ˢ w ⟩♯) (injective v a y vy ay) uv) ab) }) outputs })
            (order-out y z yz) }) values }) (order-out x y xy)

      comparable : (x : S) → ⟨ x ∈ˢ image ⟩♯ → (y : S) → ⟨ y ∈ˢ image ⟩♯
        → ⟨ (x ≈ˢ y) ∨̄ (Entry x y order ∨̄ Entry y x order) ⟩♯
      comparable x hx y hy = rec¬¬ ((x ≈ˢ y) ∨̄ (Entry x y order ∨̄ Entry y x order))
        (λ { (u , ux) → rec¬¬ ((x ≈ˢ y) ∨̄ (Entry x y order ∨̄ Entry y x order))
          (λ { (v , vy) → rec¬¬ ((x ≈ˢ y) ∨̄ (Entry x y order ∨̄ Entry y x order))
            (λ { (inl same) → ∣ inl (snd (snd original) u x y
              (ux , subst (λ a → ⟨ Entry a y F ⟩♯) (sym (reflect u v same)) vy)) ∣¬¬
               ; (inr comparison) → map¬¬
                 (λ { (inl uv) → inr ∣ inl (order-in x y u v hx hy ux vy uv) ∣¬¬
                    ; (inr vu) → inr ∣ inr (order-in y x v u hy hx vy ux vu) ∣¬¬ }) comparison })
            (ordinal-comparable A ordinal u (fst (bounds u x ux)) v (fst (bounds v y vy))) })
          (subst ⟨_⟩♯ (image-reading y) hy) }) (subst ⟨_⟩♯ (image-reading x) hx)

      preimageSchema : Formula S 3
      preimageSchema = ∃̇∈ (var (suc zero)) (entryAt (suc zero) zero (suc (suc (suc zero))))

      preimageFormula : S → Formula S 1
      preimageFormula T = unary preimageSchema (T ∷ F ∷ [])

      preimageFormula-reading : (T x : S) → ((x ∷ []) ⊨ preimageFormula T)
        ≡ (∃̄[ y ∶ S ] (y ∈ˢ T) ∧̃ Entry x y F)
      preimageFormula-reading T x = unary-reading preimageSchema (T ∷ F ∷ []) x

      minimum : (T : S) → ⟨ (T ⊆ˢ image) ∧̃ (∃̄[ y ∶ S ] y ∈ˢ T) ⟩♯
        → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ T) ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ T) ⇒̃ (Entry z y order ⇒̃ ⊥̃)) ⟩♯
      minimum T (subset , inhabited) = rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ T)
          ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ T) ⇒̃ (Entry z y order ⇒̃ ⊥̃))) choose
        (ordinal-minimum A ordinal U (below , nonempty))
        where
        supplier = Sets.hasSeparation A (preimageFormula T)
        U = ℩ supplier

        reading : (x : S) → (x ∈ˢ U) ≡ ((x ∈ˢ A) ∧̃ (∃̄[ y ∶ S ] (y ∈ˢ T) ∧̃ Entry x y F))
        reading x = ℩-spec supplier x ∙ cong ((x ∈ˢ A) ∧̃_) (preimageFormula-reading T x)

        below : ⟨ U ⊆ˢ A ⟩♯
        below x hx = fst (subst ⟨_⟩♯ (reading x) hx)

        nonempty : ⟨ ∃̄[ x ∶ S ] x ∈ˢ U ⟩♯
        nonempty = rec¬¬ (∃̄[ x ∶ S ] x ∈ˢ U)
          (λ { (y , hy) → map¬¬ (λ { (x , entry) → x , subst ⟨_⟩♯ (sym (reading x))
            (fst (bounds x y entry) , ∣ y , hy , entry ∣¬¬) })
            (subst ⟨_⟩♯ (image-reading y) (subset y hy)) }) inhabited

        choose : Σ[ u ∶ S ] ⟨ (u ∈ˢ U) ∧̃ (∀̃[ v ∶ S ] (v ∈ˢ U) ⇒̃ ((v ∈ˢ u) ⇒̃ ⊥̃)) ⟩♯
          → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ T) ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ T) ⇒̃ (Entry z y order ⇒̃ ⊥̃)) ⟩♯
        choose (u , hu , least) = rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ T)
            ∧̃ (∀̃[ z ∶ S ] (z ∈ˢ T) ⇒̃ (Entry z y order ⇒̃ ⊥̃)))
          (λ { (y , hy , uy) → ∣ y , hy , minimal y uy ∣¬¬ }) (snd (subst ⟨_⟩♯ (reading u) hu))
          where
          minimal : (y : S) → ⟨ Entry u y F ⟩♯ → (z : S) → ⟨ z ∈ˢ T ⟩♯ → ⟨ Entry z y order ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
          minimal y uy z hz root = rec¬¬ ⊥̃
            (λ { (v , outputs) → rec¬¬ ⊥̃
              (λ { (w , vz , wy , before) → least v
                (subst ⟨_⟩♯ (sym (reading v)) (fst (bounds v z vz) , ∣ z , hz , vz ∣¬¬))
                (subst (λ a → ⟨ v ∈ˢ a ⟩♯) (injective w u y wy uy) before) }) outputs }) (order-out z y root)

    well-order : ⟨ WellOrder image order ⟩♯
    well-order = irreflexive , transitive , comparable , minimum

    private
      collapsed : ⟨ Types.Collapse image order inverse ⟩♯
      collapsed =
        (λ p hp → map¬¬ (λ { (x , values) → x , map¬¬
          (λ { (u , hx , hu , pair) → u , hx , pair }) values }) (inverse-typed p hp)) ,
        inverse-coverage , steps
        where
        steps : ⟨ Types.Steps image order inverse ⟩♯
        steps x u root z = forward , backward
          where
          cell = subst ⟨_⟩♯ (inverse-entry x u) root
          ux = snd (snd cell)

          forward : ⟨ z ∈ˢ u ⟩♯ → ⟨ Types.Body image order inverse x z ⟩♯
          forward before = map¬¬ (λ { (y , zy) → y , Operations.entry-range F z y zy ,
            order-in y x z u (Operations.entry-range F z y zy) (fst cell) zy ux before ,
            subst ⟨_⟩♯ (sym (inverse-entry y z))
              (Operations.entry-range F z y zy , hz , zy) }) (fst (snd original) z hz)
            where
            hz = ordinal-transitive A ordinal u (fst (snd cell)) z before

          backward : ⟨ Types.Body image order inverse x z ⟩♯ → ⟨ z ∈ˢ u ⟩♯
          backward = rec¬¬ (z ∈ˢ u) (λ { (y , hy , before , value) →
            rec¬¬ (z ∈ˢ u) (λ { (v , outputs) → rec¬¬ (z ∈ˢ u)
              (λ { (w , vy , wx , vw) → subst2 (λ a b → ⟨ a ∈ˢ b ⟩♯)
                (injective v z y vy (snd (snd (subst ⟨_⟩♯ (inverse-entry y z) value))))
                (injective w u x wx ux) vw }) outputs }) (order-out y x before) })

      inverse-range : ⟨ Types.Range A inverse ⟩♯
      inverse-range u =
        (λ hu → map¬¬ (λ { (x , ux) → x , subst ⟨_⟩♯ (sym (inverse-entry x u))
          (Operations.entry-range F u x ux , hu , ux) }) (fst (snd original) u hu)) ,
        rec¬¬ (u ∈ˢ A) (λ { (x , root) → fst (snd (subst ⟨_⟩♯ (inverse-entry x u) root)) })

    order-type : ⟨ Types.OrderType image order A ⟩♯
    order-type = ordinal , ∣ inverse , collapsed , inverse-range ∣¬¬

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
