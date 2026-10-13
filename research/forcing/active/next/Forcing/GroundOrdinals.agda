{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GroundOrdinals {ℓ} (𝒮 𝒩 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinal-transitive; ordinal-irreflexive; ordinal-relation-transitive; ordinal-comparable )
import Forcing.OrdinalSyntax
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.Transitivity
import Forcing.Extraction
open import Forcing.Foundation 𝒩 using ( HasFoundation )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Model = ZFStructure 𝒩 using ( S; _∈ˢ_; _≈ˢ_ )
private module Target = Forcing.OrdinalSyntax 𝒩 using ( Comparable; Irreflexive; Ordinal; RelationTransitive )

module WithFoundation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (target-reflect : (x y : Model.S) → ⟨ Model._≈ˢ_ x y ⟩♯ → x ≡ y)
  (target-realize : (x y : Model.S) → x ≡ y → ⟨ Model._≈ˢ_ x y ⟩♯)
  (foundation : HasFoundation)
  (embed : S → Model.S)
  (injective : (a b : S) → embed a ≡ embed b → a ≡ b)
  (members : (a : S) (x : Model.S) → Model._∈ˢ_ x (embed a)
    ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) x)) where

  ground-membership : (a b : S) → Model._∈ˢ_ (embed a) (embed b) ≡ (a ∈ˢ b)
  ground-membership a b = members b (embed a) ∙ Ω♯≡
    (rec¬¬ (a ∈ˢ b) (λ { (c , hc , same) →
      subst (λ x → ⟨ x ∈ˢ b ⟩♯) (injective c a (target-reflect (embed c) (embed a) same)) hc }))
    (λ member → ∣ a , member , target-realize (embed a) (embed a) refl ∣¬¬)

  private
    edge-reading : (a b : S) (x y : Model.S)
      → ⟨ Model._≈ˢ_ (embed a) x ⟩♯ → ⟨ Model._≈ˢ_ (embed b) y ⟩♯
      → Model._∈ˢ_ x y ≡ (a ∈ˢ b)
    edge-reading a b x y left right =
      sym (cong₂ Model._∈ˢ_ (target-reflect (embed a) x left) (target-reflect (embed b) y right))
        ∙ ground-membership a b

  image-transitive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Forcing.Transitivity.Transitive 𝒩 (embed A) ⟩♯
  image-transitive A ordinal x hx y hy = rec¬¬ (Model._∈ˢ_ y (embed A))
    (λ { (a , ha , same) → subst ⟨_⟩♯ (sym (members A y))
      (map¬¬ (λ { (b , hb , equal) → b , ordinal-transitive A ordinal a ha b hb , equal })
        (subst ⟨_⟩♯ (members a y)
          (subst (λ t → ⟨ Model._∈ˢ_ y t ⟩♯) (sym (target-reflect (embed a) x same)) hy))) })
    (subst ⟨_⟩♯ (members A x) hx)

  image-irreflexive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Target.Irreflexive (embed A) ⟩♯
  image-irreflexive A ordinal x hx self = rec¬¬ ⊥̃
    (λ { (a , ha , same) → ordinal-irreflexive A ordinal a ha
      (subst ⟨_⟩♯ (edge-reading a a x x same same) self) })
    (subst ⟨_⟩♯ (members A x) hx)

  image-relation-transitive : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Target.RelationTransitive (embed A) ⟩♯
  image-relation-transitive A ordinal x hx y hy z hz xy yz = rec¬¬ (Model._∈ˢ_ x z)
    (λ { (a , ha , ax) → rec¬¬ (Model._∈ˢ_ x z)
      (λ { (b , hb , by) → rec¬¬ (Model._∈ˢ_ x z)
        (λ { (c , hc , cz) → subst ⟨_⟩♯ (sym (edge-reading a c x z ax cz))
          (ordinal-relation-transitive A ordinal a ha b hb c hc
            (subst ⟨_⟩♯ (edge-reading a b x y ax by) xy)
            (subst ⟨_⟩♯ (edge-reading b c y z by cz) yz)) })
        (subst ⟨_⟩♯ (members A z) hz) }) (subst ⟨_⟩♯ (members A y) hy) })
    (subst ⟨_⟩♯ (members A x) hx)

  image-comparable : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Target.Comparable (embed A) ⟩♯
  image-comparable A ordinal x hx y hy = rec¬¬ Result
    (λ { (a , ha , ax) → rec¬¬ Result
      (λ { (b , hb , by) → map¬¬
        (λ { (inl same) → inl (target-realize x y
                (sym (target-reflect (embed a) x ax) ∙ cong embed (reflect a b same)
                  ∙ target-reflect (embed b) y by))
           ; (inr edge) → inr (map¬¬
               (λ { (inl before) → inl (subst ⟨_⟩♯ (sym (edge-reading a b x y ax by)) before)
                  ; (inr after) → inr (subst ⟨_⟩♯ (sym (edge-reading b a y x by ax)) after) }) edge) })
        (ordinal-comparable A ordinal a ha b hb) }) (subst ⟨_⟩♯ (members A y) hy) })
    (subst ⟨_⟩♯ (members A x) hx)
    where
    Result : Ω♯ (ℓ-suc ℓ)
    Result = Model._≈ˢ_ x y ∨̄ (Model._∈ˢ_ x y ∨̄ Model._∈ˢ_ y x)

  image-ordinal : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Target.Ordinal (embed A) ⟩♯
  image-ordinal A ordinal = image-transitive A ordinal ,
    (image-irreflexive A ordinal , image-relation-transitive A ordinal , image-comparable A ordinal) ,
    λ D nonempty → foundation D (snd nonempty)

module WithEmbedding
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (target-reflect : (x y : Model.S) → ⟨ Model._≈ˢ_ x y ⟩♯ → x ≡ y)
  (target-realize : (x y : Model.S) → x ≡ y → ⟨ Model._≈ˢ_ x y ⟩♯)
  (target-models : Forcing.OrdinaryTheory.ModelsZF 𝒩) (target-sheaf : Forcing.Extraction.DefinableDescription 𝒩)
  (embed : S → Model.S)
  (injective : (a b : S) → embed a ≡ embed b → a ≡ b)
  (members : (a : S) (x : Model.S) → Model._∈ˢ_ x (embed a)
    ≡ (∃̄[ c ∶ S ] (c ∈ˢ a) ∧̃ Model._≈ˢ_ (embed c) x)) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒩 target-reflect target-models target-sheaf using ( hasFoundation )
  open WithFoundation reflect target-reflect target-realize Sets.hasFoundation embed injective members public
