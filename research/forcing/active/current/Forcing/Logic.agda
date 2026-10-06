{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.Logic {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive; Generic; Truth )
open import Forcing.Definability 𝒮 using ( Defined )
import Forcing.ConditionOrder
import Forcing.Definability

open hPropView 𝒮
open At S id using ( _⊨_ )

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; Lower; below-refl; neg-lower )
  open Conditions using ( Dense; Neg; Lower; below-refl )

  record Regular (P : S → hProp ℓ) : Type ℓ where
    field
      lower : ⟨ Lower P ⟩
      closed : (p : S) → ⟨ Positive B z p ⟩ → ⟨ Dense P p ⟩ → ⟨ P p ⟩

  negative-regular : (P : S → hProp ℓ) → ⟨ Lower P ⟩ → Regular (Neg P)
  negative-regular P lower = record
    { lower = Conditions.neg-lower P
    ; closed = λ p hp dense q hq hP → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (r , hr , negative) → negative r (below-refl r (fst hr) (fst (snd hr)))
          (lower q r (fst hq) hr hP) }) (dense q hq)
    }

  conjunction-regular : (P Q : S → hProp ℓ) → Regular P → Regular Q → Regular (λ p → P p ⊓ Q p)
  conjunction-regular P Q left right = record
    { lower = λ p q hp hq h → Regular.lower left p q hp hq (fst h) ,
        Regular.lower right p q hp hq (snd h)
    ; closed = λ p hp dense → Regular.closed left p hp
        (λ q hq → map₁ (λ { (r , hr , hP , hQ) → r , hr , hP }) (dense q hq)) ,
        Regular.closed right p hp
          (λ q hq → map₁ (λ { (r , hr , hP , hQ) → r , hr , hQ }) (dense q hq))
    }

  false-regular : Regular (λ p → ⊥ {ℓ})
  false-regular = record
    { lower = λ p q hp hq h → h
    ; closed = λ p hp dense → rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (r , hr , h) → h })
        (dense p (below-refl p (fst hp) (snd hp)))
    }

  AllNames : (S → S → hProp ℓ) → S → hProp ℓ
  AllNames P p = ∀[ x ∶ S ] Name B x ⇒ P x p

  Counterexample : (S → S → hProp ℓ) → S → hProp ℓ
  Counterexample P p = ∃[ x ∶ S ] Name B x ⊓ Neg (P x) p

  all-regular : (P : S → S → hProp ℓ)
    → ((x : S) → ⟨ Name B x ⟩ → Regular (P x)) → Regular (AllNames P)
  all-regular P family = record
    { lower = λ p q hp hq all x hx → Regular.lower (family x hx) p q hp hq (all x hx)
    ; closed = λ p hp dense x hx → Regular.closed (family x hx) p hp
        (λ q hq → map₁ (λ { (r , hr , all) → r , hr , all x hx }) (dense q hq))
    }

  counterexample-dense : (lem : LEM ℓ) (P : S → S → hProp ℓ)
    → ((x : S) → ⟨ Name B x ⟩ → Regular (P x))
    → (p : S) → ⟨ Neg (AllNames P) p ⟩ → ⟨ Dense (Counterexample P) p ⟩
  counterexample-dense lem P family p negative q hq with lem
    (∃[ r ∶ S ] Below B R z r q ⊓ Counterexample P r)
  ... | yes found = found
  ... | no absent = ⊥*-rec (negative q hq (λ x hx → Regular.closed (family x hx) q
    (fst hq , fst (snd hq)) (density x hx)))
    where
    density : (x : S) → ⟨ Name B x ⟩ → ⟨ Dense (P x) q ⟩
    density x hx r hr with lem (∃[ s ∶ S ] Below B R z s r ⊓ P x s)
    ... | yes found = found
    ... | no missing = ⊥₀-rec (absent ∣ r , hr , ∣ x , hx ,
      (λ s hs hP → ⊥₀-rec (missing ∣ s , hs , hP ∣₁)) ∣₁ ∣₁)

  module AtGeneric (lem : LEM ℓ) (U : S → hProp ℓ) (generic : Generic B R z U)
    (separate : (a : S) (φ : Formula S 1)
      → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ)))) where

    private module Definitions = Forcing.Definability.AtOrder 𝒮 B R z order using ( module WithSeparation )
    private module Separated = Definitions.WithSeparation separate using ( module AtGeneric )
    private module Decisions = Separated.AtGeneric lem U generic using ( generic-negative; generic-conjunction; generic-decide; generic-pick )
    open Generic generic using ( proper; directed )

    record Evaluation (P : S → hProp ℓ) (Q : hProp ℓ) : Type ℓ where
      field
        regular : Regular P
        forward : ⟨ Truth U P ⟩ → ⟨ Q ⟩
        backward : ⟨ Q ⟩ → ⟨ Truth U P ⟩

      truth : Truth U P ≡ Q
      truth = ⇔toPath forward backward

    evaluation : (P : S → hProp ℓ) (Q : hProp ℓ)
      → Regular P → Truth U P ≡ Q → Evaluation P Q
    evaluation P Q regular reading = record
      { regular = regular
      ; forward = subst ⟨_⟩ reading
      ; backward = subst ⟨_⟩ (sym reading)
      }

    result-congr : (P : S → hProp ℓ) (Q T : hProp ℓ) → Q ≡ T → Evaluation P Q → Evaluation P T
    result-congr P Q T path e = evaluation P T (Evaluation.regular e) (Evaluation.truth e ∙ path)

    predicate-congr : (P Q : S → hProp ℓ) (T : hProp ℓ)
      → ((p : S) → P p ≡ Q p) → Evaluation P T → Evaluation Q T
    predicate-congr P Q T path = subst (λ F → Evaluation F T) (funExt path)

    eval-negative : (P : S → hProp ℓ) (Q : hProp ℓ) → Defined P
      → Evaluation P Q → Evaluation (Neg P) (Q ⇒ ⊥ {ℓ})
    eval-negative P Q defined e = evaluation (Neg P) (Q ⇒ ⊥ {ℓ})
      (negative-regular P (Regular.lower (Evaluation.regular e)))
      (Decisions.generic-negative P defined (Regular.lower (Evaluation.regular e))
        ∙ cong (_⇒ ⊥ {ℓ}) (Evaluation.truth e))

    eval-conjunction : (P Q : S → hProp ℓ) (A C : hProp ℓ)
      → Evaluation P A → Evaluation Q C → Evaluation (λ p → P p ⊓ Q p) (A ⊓ C)
    eval-conjunction P Q A C left right = evaluation (λ p → P p ⊓ Q p) (A ⊓ C)
      (conjunction-regular P Q (Evaluation.regular left) (Evaluation.regular right))
      (Decisions.generic-conjunction P Q (Regular.lower (Evaluation.regular left))
        (Regular.lower (Evaluation.regular right))
        ∙ cong₂ _⊓_ (Evaluation.truth left) (Evaluation.truth right))

    eval-false : Evaluation (λ p → ⊥ {ℓ}) (⊥ {ℓ})
    eval-false = record
      { regular = false-regular
      ; forward = rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (p , hp , h) → h })
      ; backward = ⊥*-rec
      }

    ValidName : Type ℓ
    ValidName = Σ[ x ∶ S ] ⟨ Name B x ⟩

    eval-all : (P : S → S → hProp ℓ) (Q : ValidName → hProp ℓ)
      → Defined (AllNames P) → Defined (Counterexample P)
      → ((x : S) (hx : ⟨ Name B x ⟩) → Evaluation (P x) (Q (x , hx)))
      → Evaluation (AllNames P) (∀[ d ∶ ValidName ] Q d)
    eval-all P Q all-defined counter-defined family = record
      { regular = all-regular P (λ x hx → Evaluation.regular (family x hx))
      ; forward = λ accepted d → Evaluation.forward (family (fst d) (snd d))
          (map₁ (λ { (p , hp , all) → p , hp , all (fst d) (snd d) }) accepted)
      ; backward = backward
      }
      where
      reject : (desired : ⟨ ∀[ d ∶ ValidName ] Q d ⟩) (q : S) → ⟨ U q ⟩
        → ⟨ Counterexample P q ⟩ → ⟨ ⊥ {ℓ} ⟩
      reject desired q hq = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
        (λ { (x , hx , negative) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
          (λ { (r , hr , hP) → rec₁ ⟨ ⊥ {ℓ} ⟩isProp
            (λ { (s , hs , hsq , hsr) → negative s hsq
              (Regular.lower (Evaluation.regular (family x hx)) r s (fst (proper r hr)) hsr hP) })
            (directed q r hq hr) }) (Evaluation.backward (family x hx) (desired (x , hx))) })

      from-negative : ⟨ ∀[ d ∶ ValidName ] Q d ⟩ → ⟨ Truth U (Neg (AllNames P)) ⟩
        → ⟨ Truth U (AllNames P) ⟩
      from-negative desired = rec₁ ⟨ Truth U (AllNames P) ⟩isProp
        (λ { (p , hp , negative) → rec₁ ⟨ Truth U (AllNames P) ⟩isProp
          (λ { (q , hq , counter) → ⊥*-rec (reject desired q hq counter) })
          (Decisions.generic-pick (Counterexample P) counter-defined p hp
            (counterexample-dense lem P (λ x hx → Evaluation.regular (family x hx)) p negative)) })

      backward : ⟨ ∀[ d ∶ ValidName ] Q d ⟩ → ⟨ Truth U (AllNames P) ⟩
      backward desired = rec₁ ⟨ Truth U (AllNames P) ⟩isProp
        (λ { (inl accepted) → accepted
           ; (inr negative) → from-negative desired negative })
        (Decisions.generic-decide (AllNames P) all-defined)

    double-negative : (P : hProp ℓ) → ((P ⇒ ⊥ {ℓ}) ⇒ ⊥ {ℓ}) ≡ P
    double-negative P = ⇔toPath forward (λ h negative → negative h)
      where
      forward : ⟨ (P ⇒ ⊥ {ℓ}) ⇒ ⊥ {ℓ} ⟩ → ⟨ P ⟩
      forward h with lem P
      ... | yes witness = witness
      ... | no absent = ⊥*-rec (h (λ witness → ⊥₀-rec (absent witness)))

    implication-reading : (P Q : hProp ℓ) → ((P ⊓ (Q ⇒ ⊥ {ℓ})) ⇒ ⊥ {ℓ}) ≡ (P ⇒ Q)
    implication-reading P Q = ⇔toPath
      (λ h p → subst ⟨_⟩ (double-negative Q) (λ nq → h (p , nq)))
      (λ h pair → snd pair (h (fst pair)))

    disjunction-reading : (P Q : hProp ℓ)
      → (((P ⇒ ⊥ {ℓ}) ⊓ (Q ⇒ ⊥ {ℓ})) ⇒ ⊥ {ℓ}) ≡ (P ⊔ Q)
    disjunction-reading P Q = ⇔toPath forward
      (λ h pair → rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (inl p) → fst pair p ; (inr q) → snd pair q }) h)
      where
      forward : ⟨ ((P ⇒ ⊥ {ℓ}) ⊓ (Q ⇒ ⊥ {ℓ})) ⇒ ⊥ {ℓ} ⟩ → ⟨ P ⊔ Q ⟩
      forward h with lem P
      ... | yes p = ∣ inl p ∣₁
      ... | no np = ∣ inr (subst ⟨_⟩ (double-negative Q) (λ nq → h ((λ p → ⊥₀-rec (np p)) , nq))) ∣₁

    existential-reading : (A : Type ℓ) (P : A → hProp ℓ)
      → ((∀[ x ∶ A ] P x ⇒ ⊥ {ℓ}) ⇒ ⊥ {ℓ}) ≡ (∃[ x ∶ A ] P x)
    existential-reading A P = ⇔toPath forward
      (λ witness absent → rec₁ ⟨ ⊥ {ℓ} ⟩isProp (λ { (x , hx) → absent x hx }) witness)
      where
      forward : ⟨ (∀[ x ∶ A ] P x ⇒ ⊥ {ℓ}) ⇒ ⊥ {ℓ} ⟩ → ⟨ ∃[ x ∶ A ] P x ⟩
      forward h = subst ⟨_⟩ (double-negative (∃[ x ∶ A ] P x))
        (λ absent → h (λ x hx → absent ∣ x , hx ∣₁))
