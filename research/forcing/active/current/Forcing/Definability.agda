{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Definability {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; var; _∨̇_; _⇒̇_; ⊥̇; ∀̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( unary; unary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt; EqForce; MemForce; eqForceAt; memForceAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; GlobalDense; Generic; Truth )
import Forcing.ConditionOrder

open hPropView 𝒮
open At S id using ( _⊨_ )

record Defined (P : S → hProp ℓ) : Type ℓ where
  field
    formula : Formula S 1
    forward : (p : S) → ⟨ (p ∷ []) ⊨ formula ⟩ → ⟨ P p ⟩
    backward : (p : S) → ⟨ P p ⟩ → ⟨ (p ∷ []) ⊨ formula ⟩

  reading : (p : S) → ((p ∷ []) ⊨ formula) ≡ P p
  reading p = ⇔toPath (forward p) (backward p)

from-reading : (P : S → hProp ℓ) (φ : Formula S 1)
  → ((p : S) → ((p ∷ []) ⊨ φ) ≡ P p) → Defined P
from-reading P φ h = record
  { formula = φ
  ; forward = λ p → subst ⟨_⟩ (h p)
  ; backward = λ p → subst ⟨_⟩ (sym (h p))
  }

defined-disjunction : (P Q : S → hProp ℓ) → Defined P → Defined Q → Defined (λ p → P p ⊔ Q p)
defined-disjunction P Q h k = from-reading (λ p → P p ⊔ Q p)
  (Defined.formula h ∨̇ Defined.formula k)
  (λ p → cong₂ _⊔_ (Defined.reading h p) (Defined.reading k p))

defined-congr : (P Q : S → hProp ℓ) → Defined P → ((p : S) → P p ≡ Q p) → Defined Q
defined-congr P Q h path = from-reading Q (Defined.formula h)
  (λ p → Defined.reading h p ∙ path p)

private
  focus : ∀ {n} → Fin 1 → Term S (suc n)
  focus zero = var zero

  focus-fits : ∀ {n} (p : S) (γ : Vec S n) → Fits focus (p ∷ γ) (p ∷ [])
  focus-fits p γ zero = refl

  i₀ i₁ i₂ i₃ i₄ : Fin 5
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))

  negativeSchema : Formula S 1 → Formula S 4
  negativeSchema φ = ∀̇ (belowAt i₄ i₃ i₂ i₀ i₁ ⇒̇ (instantiate focus φ ⇒̇ ⊥̇))

Incompatible : S → S → S → S → S → hProp ℓ
Incompatible B R z q p = ∀[ r ∶ S ] Below B R z r p ⇒ (Below B R z r q ⇒ ⊥ {ℓ})

private
  incompatibleSchema : Formula S 5
  incompatibleSchema = ∀̇ (belowAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₁)
    ⇒̇ (belowAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) ⇒̇ ⊥̇))

defined-equality : (B R z s t : S) → Defined (λ p → EqForce B R z p s t)
defined-equality B R z s t = from-reading (λ p → EqForce B R z p s t)
  (unary schema (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading schema (s ∷ t ∷ z ∷ R ∷ B ∷ []) p)
  where
  schema = eqForceAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) (suc i₁)

defined-membership : (B R z s t : S) → Defined (λ p → MemForce B R z p s t)
defined-membership B R z s t = from-reading (λ p → MemForce B R z p s t)
  (unary schema (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading schema (s ∷ t ∷ z ∷ R ∷ B ∷ []) p)
  where
  schema = memForceAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) (suc i₁)

incompatibleFormula : S → S → S → S → Formula S 1
incompatibleFormula B R z p = unary incompatibleSchema (p ∷ z ∷ R ∷ B ∷ [])

incompatibleFormula-reading : (B R z p q : S)
  → ((q ∷ []) ⊨ incompatibleFormula B R z p) ≡ Incompatible B R z q p
incompatibleFormula-reading B R z p q = unary-reading incompatibleSchema (p ∷ z ∷ R ∷ B ∷ []) q

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; Neg; below-refl; below-trans; dense-intro; neg-lower )
  open Conditions using ( Dense; Neg; Lower; below-refl; below-trans )

  defined-negative : (P : S → hProp ℓ) → Defined P → Defined (Neg P)
  defined-negative P h = from-reading (Neg P)
    (unary (negativeSchema (Defined.formula h)) (z ∷ R ∷ B ∷ []))
    (λ p → unary-reading (negativeSchema (Defined.formula h)) (z ∷ R ∷ B ∷ []) p
      ∙ cong (λ Q → ∀[ q ∶ S ] Below B R z q p ⇒ (Q q ⇒ ⊥ {ℓ}))
        (funExt (λ q → instantiate-reading focus (Defined.formula h)
          (q ∷ p ∷ z ∷ R ∷ B ∷ []) (q ∷ []) (focus-fits q (p ∷ z ∷ R ∷ B ∷ []))
          ∙ Defined.reading h q)))

  defined-incompatible : (p : S) → Defined (λ q → Incompatible B R z q p)
  defined-incompatible p = from-reading (λ q → Incompatible B R z q p)
    (incompatibleFormula B R z p) (λ q → incompatibleFormula-reading B R z p q)

  module WithSeparation
    (separate : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ)))) where

    conditionSet : (P : S → hProp ℓ) → Defined P → S
    conditionSet P h = ℩ (separate B (Defined.formula h))

    conditionSet-reading : (P : S → hProp ℓ) (h : Defined P) (p : S)
      → (p ∈ˢ conditionSet P h) ≡ ((p ∈ˢ B) ⊓ P p)
    conditionSet-reading P h p = ℩-spec (separate B (Defined.formula h)) p
      ∙ cong ((p ∈ˢ B) ⊓_) (Defined.reading h p)

    module AtGeneric (lem : LEM ℓ) (U : S → hProp ℓ) (generic : Generic B R z U) where

      open Generic generic

      Compatible : S → S → hProp ℓ
      Compatible p q = ∃[ r ∶ S ] Below B R z r p ⊓ Below B R z r q

      global-density : (P : S → hProp ℓ) (h : Defined P) (p : S)
        → ⟨ Positive B z p ⟩ → ⟨ Dense P p ⟩
        → ⟨ GlobalDense B R z (conditionSet (λ q → P q ⊔ Incompatible B R z q p)
          (defined-disjunction P (λ q → Incompatible B R z q p) h (defined-incompatible p))) ⟩
      global-density P h p hp dense q hq with lem (Compatible p q)
      ... | yes common = rec₁ Target-isProp
        (λ { (r , hrp , hrq) → map₁ (λ { (v , hv , hP) → v ,
          below-trans q r v (fst hq) hv hrq , member v (fst hv) ∣ inl hP ∣₁ }) (dense r hrp) }) common
        where
        family = λ q → P q ⊔ Incompatible B R z q p
        definition = defined-disjunction P (λ q → Incompatible B R z q p) h (defined-incompatible p)
        Target = ∃[ v ∶ S ] Below B R z v q ⊓ (v ∈ˢ conditionSet family definition)
        Target-isProp = ⟨ Target ⟩isProp
        member : (v : S) → ⟨ v ∈ˢ B ⟩ → ⟨ family v ⟩ → ⟨ v ∈ˢ conditionSet family definition ⟩
        member v hv hf = subst ⟨_⟩ (sym (conditionSet-reading family definition v)) (hv , hf)
      ... | no absent = ∣ q , below-refl q (fst hq) (snd hq) ,
        subst ⟨_⟩ (sym (conditionSet-reading
          (λ v → P v ⊔ Incompatible B R z v p)
          (defined-disjunction P (λ v → Incompatible B R z v p) h (defined-incompatible p)) q))
          (fst hq , ∣ inr (λ r hrp hrq → ⊥₀-rec (absent ∣ r , hrp , hrq ∣₁)) ∣₁) ∣₁

      generic-pick : (P : S → hProp ℓ) → Defined P → (p : S)
        → ⟨ U p ⟩ → ⟨ Dense P p ⟩ → ⟨ Truth U P ⟩
      generic-pick P h p hp dense = rec₁ ⟨ Truth U P ⟩isProp
        (λ { (q , hq , hD) → rec₁ ⟨ Truth U P ⟩isProp
          (λ { (inl hP) → ∣ q , hq , hP ∣₁
             ; (inr incompatible) → rec₁ ⟨ Truth U P ⟩isProp
                (λ { (r , hr , hrp , hrq) → ⊥*-rec (incompatible r hrp hrq) }) (directed p q hp hq) })
          (snd (subst ⟨_⟩ (conditionSet-reading family definition q) hD)) })
        (meets (conditionSet family definition) (global-density P h p (proper p hp) dense))
        where
        family = λ q → P q ⊔ Incompatible B R z q p
        definition = defined-disjunction P (λ q → Incompatible B R z q p) h (defined-incompatible p)

      decide-density : (P : S → hProp ℓ) (p : S) → ⟨ Dense (λ q → P q ⊔ Neg P q) p ⟩
      decide-density P p q hq with lem (∃[ r ∶ S ] Below B R z r q ⊓ P r)
      ... | yes witness = map₁ (λ { (r , hr , hP) → r , hr , ∣ inl hP ∣₁ }) witness
      ... | no absent = ∣ q , below-refl q (fst hq) (fst (snd hq)) ,
        ∣ inr (λ r hr hP → ⊥₀-rec (absent ∣ r , hr , hP ∣₁)) ∣₁ ∣₁

      generic-decide : (P : S → hProp ℓ) → Defined P → ⟨ Truth U P ⊔ Truth U (Neg P) ⟩
      generic-decide P h = rec₁ ⟨ Truth U P ⊔ Truth U (Neg P) ⟩isProp
        (λ { (p , hp) → rec₁ ⟨ Truth U P ⊔ Truth U (Neg P) ⟩isProp
          (λ { (q , hq , decision) → map₁
            (λ { (inl hP) → inl ∣ q , hq , hP ∣₁
               ; (inr hN) → inr ∣ q , hq , hN ∣₁ }) decision })
          (generic-pick (λ q → P q ⊔ Neg P q)
            (defined-disjunction P (Neg P) h (defined-negative P h)) p hp (decide-density P p)) }) inhabited

      generic-negative : (P : S → hProp ℓ) → Defined P → ⟨ Lower P ⟩
        → Truth U (Neg P) ≡ (Truth U P ⇒ ⊥ {ℓ})
      generic-negative P h lower = ⇔toPath forward backward
        where
        forward : ⟨ Truth U (Neg P) ⟩ → ⟨ Truth U P ⇒ ⊥ {ℓ} ⟩
        forward = rec₁ ⟨ Truth U P ⇒ ⊥ {ℓ} ⟩isProp
          (λ { (p , hp , hn) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (q , hq , hP) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
              (λ { (r , hr , hrp , hrq) → hn r hrp (lower q r (fst (proper q hq)) hrq hP) })
              (directed p q hp hq) }) })

        backward : ⟨ Truth U P ⇒ ⊥ {ℓ} ⟩ → ⟨ Truth U (Neg P) ⟩
        backward absent = rec₁ ⟨ Truth U (Neg P) ⟩isProp
          (λ { (inl hP) → ⊥*-rec (absent hP)
             ; (inr hN) → hN }) (generic-decide P h)

      generic-dense : (P : S → hProp ℓ) → Defined P → ⟨ Lower P ⟩
        → Truth U (Dense P) ≡ Truth U P
      generic-dense P h lower = ⇔toPath
        (rec₁ ⟨ Truth U P ⟩isProp (λ { (p , hp , dense) → generic-pick P h p hp dense }))
        (map₁ (λ { (p , hp , hP) → p , hp , Conditions.dense-intro P lower p (fst (proper p hp)) hP }))

      generic-conjunction : (P Q : S → hProp ℓ) → ⟨ Lower P ⟩ → ⟨ Lower Q ⟩
        → Truth U (λ p → P p ⊓ Q p) ≡ (Truth U P ⊓ Truth U Q)
      generic-conjunction P Q left right = ⇔toPath
        (λ h → map₁ (λ { (p , hp , hP , hQ) → p , hp , hP }) h ,
          map₁ (λ { (p , hp , hP , hQ) → p , hp , hQ }) h)
        (λ { (hP , hQ) → rec₁ ⟨ Truth U (λ p → P p ⊓ Q p) ⟩isProp
          (λ { (p , hp , hP) → rec₁ ⟨ Truth U (λ p → P p ⊓ Q p) ⟩isProp
            (λ { (q , hq , hQ) → map₁ (λ { (r , hr , hrp , hrq) → r , hr ,
              left p r (fst (proper p hp)) hrp hP , right q r (fst (proper q hq)) hrq hQ })
              (directed p q hp hq) }) hQ }) hP })
