{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Definability {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; Term; var; _∨̇_; _⇒̇_; ⊥̇; ∀̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( unary; unary-reading; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt; EqForce; MemForce; eqForceAt; memForceAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; GlobalDense; Generic; Truth )
open import Forcing.ClassicalSheaf using ( byCases♯ )
import Forcing.ConditionOrder

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

record Defined (P : S → Ω♯⁺ ℓ) : Type (ℓ-suc ℓ) where
  field
    formula : Formula S 1
    forward : (p : S) → ⟨ (p ∷ []) ⊨ formula ⟩♯ → ⟨ P p ⟩♯
    backward : (p : S) → ⟨ P p ⟩♯ → ⟨ (p ∷ []) ⊨ formula ⟩♯

  reading : (p : S) → ((p ∷ []) ⊨ formula) ≡ P p
  reading p = Ω♯⁺≡ (forward p) (backward p)

from-reading : (P : S → Ω♯⁺ ℓ) (φ : Formula S 1) → ((p : S) → ((p ∷ []) ⊨ φ) ≡ P p) → Defined P
from-reading P φ h = record
  { formula = φ ; forward = λ p → subst ⟨_⟩♯ (h p) ; backward = λ p → subst ⟨_⟩♯ (sym (h p)) }

defined-disjunction : (P Q : S → Ω♯⁺ ℓ) → Defined P → Defined Q → Defined (λ p → P p ∨̃ Q p)
defined-disjunction P Q h k = from-reading (λ p → P p ∨̃ Q p)
  (Defined.formula h ∨̇ Defined.formula k)
  (λ p → cong₂ _∨̃_ (Defined.reading h p) (Defined.reading k p))

defined-congr : (P Q : S → Ω♯⁺ ℓ) → Defined P → ((p : S) → P p ≡ Q p) → Defined Q
defined-congr P Q h path = from-reading Q (Defined.formula h) (λ p → Defined.reading h p ∙ path p)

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

  incompatibleSchema : Formula S 5
  incompatibleSchema = ∀̇ (belowAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₁)
    ⇒̇ (belowAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) ⇒̇ ⊥̇))

Incompatible : S → S → S → S → S → Ω♯⁺ ℓ
Incompatible B R z q p = ∀̃[ r ∶ S ] Below B R z r p ⇒̃ (Below B R z r q ⇒̃ ⊥̃)

defined-equality : (B R z s t : S) → Defined (λ p → EqForce B R z p s t)
defined-equality B R z s t = from-reading (λ p → EqForce B R z p s t)
  (unary (eqForceAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) (suc i₁)) (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → Ω♯⁺≡ (λ h → h) (λ h → h))

defined-membership : (B R z s t : S) → Defined (λ p → MemForce B R z p s t)
defined-membership B R z s t = from-reading (λ p → MemForce B R z p s t)
  (unary (memForceAt (suc i₄) (suc i₃) (suc i₂) zero (suc i₀) (suc i₁)) (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → Ω♯⁺≡ (λ h → h) (λ h → h))

incompatibleFormula : S → S → S → S → Formula S 1
incompatibleFormula B R z p = unary incompatibleSchema (p ∷ z ∷ R ∷ B ∷ [])

incompatibleFormula-reading : (B R z p q : S)
  → ((q ∷ []) ⊨ incompatibleFormula B R z p) ≡ Incompatible B R z q p
incompatibleFormula-reading B R z p q = unary-reading incompatibleSchema (p ∷ z ∷ R ∷ B ∷ []) q

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; Neg; below-refl; below-trans; dense-intro )
  open Conditions using ( Dense; Neg; Lower; below-refl; below-trans )

  defined-negative : (P : S → Ω♯⁺ ℓ) → Defined P → Defined (Neg P)
  defined-negative P h = from-reading (Neg P) (unary (negativeSchema (Defined.formula h)) (z ∷ R ∷ B ∷ []))
    (λ p → unary-reading (negativeSchema (Defined.formula h)) (z ∷ R ∷ B ∷ []) p
      ∙ cong (λ Q → ∀̃[ q ∶ S ] Below B R z q p ⇒̃ (Q q ⇒̃ ⊥̃))
        (funExt λ q → instantiate-reading focus (Defined.formula h)
          (q ∷ p ∷ z ∷ R ∷ B ∷ []) (q ∷ []) (focus-fits q (p ∷ z ∷ R ∷ B ∷ [])) ∙ Defined.reading h q))

  defined-incompatible : (p : S) → Defined (λ q → Incompatible B R z q p)
  defined-incompatible p = from-reading (λ q → Incompatible B R z q p)
    (incompatibleFormula B R z p) (incompatibleFormula-reading B R z p)

  module WithSeparation
    (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

    conditionSet : (P : S → Ω♯⁺ ℓ) → Defined P → S
    conditionSet P h = ℩ (separate B (Defined.formula h))

    conditionSet-reading : (P : S → Ω♯⁺ ℓ) (h : Defined P) (p : S)
      → (p ∈ˢ conditionSet P h) ≡ ((p ∈ˢ B) ∧̃ P p)
    conditionSet-reading P h p = ℩-spec (separate B (Defined.formula h)) p
      ∙ cong ((p ∈ˢ B) ∧̃_) (Defined.reading h p)

    module AtGeneric (nr : NullResizing ℓ) (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

      open Generic generic

      Compatible : S → S → Ω♯⁺ ℓ
      Compatible p q = ∃̃[ r ∶ S ] Below B R z r p ∧̃ Below B R z r q

      private
        Family : (P : S → Ω♯⁺ ℓ) → S → S → Ω♯⁺ ℓ
        Family P p q = P q ∨̃ Incompatible B R z q p

        family : (P : S → Ω♯⁺ ℓ) → Defined P → (p : S) → Defined (Family P p)
        family P h p = defined-disjunction P (λ q → Incompatible B R z q p) h (defined-incompatible p)

      global-density : (P : S → Ω♯⁺ ℓ) (h : Defined P) (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Dense P p ⟩♯
        → ⟨ GlobalDense B R z (conditionSet (Family P p) (family P h p)) ⟩♯
      global-density P h p hp dense q hq = byCases♯ nr (Compatible p q) Target
        (recΩ Target λ { (r , hrp , hrq) → map♯ (λ { (v , hv , hP) →
          v , below-trans q r v (fst hq) hv hrq , member v (fst hv) ∣ inl hP ∣♯ }) (dense r hrp) })
        λ absent → ∣ q , below-refl q (fst hq) (snd hq) ,
          member q (fst hq) ∣ inr (λ r hrp hrq → absent ∣ r , hrp , hrq ∣♯) ∣♯ ∣♯
        where
        Target = ∃̃[ v ∶ S ] Below B R z v q ∧̃ (v ∈ˢ conditionSet (Family P p) (family P h p))
        member : (v : S) → ⟨ v ∈ˢ B ⟩♯ → ⟨ Family P p v ⟩♯ → ⟨ v ∈ˢ conditionSet (Family P p) (family P h p) ⟩♯
        member v hv hf = subst ⟨_⟩♯ (sym (conditionSet-reading (Family P p) (family P h p) v)) (hv , hf)

      generic-pick : (P : S → Ω♯⁺ ℓ) → Defined P → (p : S) → ⟨ U p ⟩♯ → ⟨ Dense P p ⟩♯ → ⟨ Truth U P ⟩♯
      generic-pick P h p hp dense = recΩ (Truth U P)
        (λ { (q , hq , hD) → recΩ (Truth U P)
          (λ { (inl hP) → ∣ q , hq , hP ∣♯
             ; (inr incompatible) → recΩ (Truth U P)
                (λ { (r , hr , hrp , hrq) → ⊥*-rec (incompatible r hrp hrq) }) (directed p q hp hq) })
          (snd (subst ⟨_⟩♯ (conditionSet-reading (Family P p) (family P h p) q) hD)) })
        (meets (conditionSet (Family P p) (family P h p)) (global-density P h p (proper p hp) dense))

      decide-density : (P : S → Ω♯⁺ ℓ) (p : S) → ⟨ Dense (λ q → P q ∨̃ Neg P q) p ⟩♯
      decide-density P p q hq = byCases♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ P r)
        (∃̃[ r ∶ S ] Below B R z r q ∧̃ (P r ∨̃ Neg P r))
        (map♯ λ { (r , hr , hP) → r , hr , ∣ inl hP ∣♯ })
        λ absent → ∣ q , below-refl q (fst hq) (fst (snd hq)) , ∣ inr (λ r hr hP → absent ∣ r , hr , hP ∣♯) ∣♯ ∣♯

      generic-decide : (P : S → Ω♯⁺ ℓ) → Defined P → ⟨ Truth U P ∨̃ Truth U (Neg P) ⟩♯
      generic-decide P h = recΩ (Truth U P ∨̃ Truth U (Neg P))
        (λ { (p , hp) → recΩ (Truth U P ∨̃ Truth U (Neg P))
          (λ { (q , hq , decision) → map♯
            (λ { (inl hP) → inl ∣ q , hq , hP ∣♯ ; (inr hN) → inr ∣ q , hq , hN ∣♯ }) decision })
          (generic-pick (λ q → P q ∨̃ Neg P q) (defined-disjunction P (Neg P) h (defined-negative P h))
            p hp (decide-density P p)) }) inhabited

      generic-negative : (P : S → Ω♯⁺ ℓ) → Defined P → ⟨ Lower P ⟩♯ → Truth U (Neg P) ≡ (Truth U P ⇒̃ ⊥̃)
      generic-negative P h lower = Ω♯⁺≡
        (recΩ (Truth U P ⇒̃ ⊥̃) λ { (p , hp , hn) → recΩ ⊥̃ λ { (q , hq , hP) → recΩ ⊥̃
          (λ { (r , hr , hrp , hrq) → hn r hrp (lower q r (fst (proper q hq)) hrq hP) }) (directed p q hp hq) } })
        (λ absent → recΩ (Truth U (Neg P)) (λ { (inl hP) → ⊥*-rec (absent hP) ; (inr hN) → hN })
          (generic-decide P h))

      generic-dense : (P : S → Ω♯⁺ ℓ) → Defined P → ⟨ Lower P ⟩♯ → Truth U (Dense P) ≡ Truth U P
      generic-dense P h lower = Ω♯⁺≡
        (recΩ (Truth U P) λ { (p , hp , dense) → generic-pick P h p hp dense })
        (map♯ λ { (p , hp , hP) → p , hp , Conditions.dense-intro P lower p (fst (proper p hp)) hP })

      generic-conjunction : (P Q : S → Ω♯⁺ ℓ) → ⟨ Lower P ⟩♯ → ⟨ Lower Q ⟩♯
        → Truth U (λ p → P p ∧̃ Q p) ≡ (Truth U P ∧̃ Truth U Q)
      generic-conjunction P Q left right = Ω♯⁺≡
        (λ h → map♯ (λ { (p , hp , hP , hQ) → p , hp , hP }) h , map♯ (λ { (p , hp , hP , hQ) → p , hp , hQ }) h)
        λ { (hP , hQ) → recΩ (Truth U (λ p → P p ∧̃ Q p)) (λ { (p , hp , hP) → recΩ (Truth U (λ p → P p ∧̃ Q p))
          (λ { (q , hq , hQ) → map♯ (λ { (r , hr , hrp , hrq) → r , hr ,
            left p r (fst (proper p hp)) hrp hP , right q r (fst (proper q hq)) hrq hQ }) (directed p q hp hq) }) hQ }) hP }
