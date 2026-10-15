{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, design round, coordinator's hypothesis on the resizing chapters):
-- the 2x2 map of resizing principles, one topology per level.
--   (M1) the ♭ column's invariance cell: the lift Ω♭ ℓ → Ω♭ (ℓ+1) is an equivalence iff
--        every irrefutable proposition one level up has a small copy (IrrefutableResizing);
--        it implies CoveredResizing;
--   (M2) propositional resizing ⟺ StableResizing × IrrefutableResizing (through split);
--        the conjunct StableResizing is redundant: IrrefutableResizing alone gives
--        propositional resizing (DataImageShift.agda, irrefutableResizing→propResizing);
--   (M3) the factorization ↑⁺ = (Ω⁺♯→Ω♯⁺) ∘ liftΩ♯, whose three "is an equivalence"
--        statements are StableResizing, NullResizing and NullResizing (all in src);
--   (M4) Ω⁺♯-resizing (Ω♯ (ℓ+1) essentially ℓ-small) ⟺ StableResizing × Ω♯Resizing;
--   (M5) Ω-resizing (hProp ℓ essentially small) ⟺ Ω♯Resizing × Ω♭Resizing.
open import Base.Prelude
module AtomMap {ℓ : Level} where

-- The logic on hProp that Base.Prelude exported before wave L1 (2026-10-15),
-- imported here so that this probe keeps its original statements.
open import Cubical.HITs.PropositionalTruncation
  using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁; map to map₁ )
open import Cubical.Functions.Logic
  using ( ∥_∥ₚ; ⊤; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
  renaming ( _⇒_ to infixr 10 _⇒_; ¬_ to infix 13 ¬_; _⊓_ to infixr 12 _∧_; _⊔_ to infixr 12 _∨_ )
open import Cubical.Foundations.HLevels using ( isSetHProp; inhProp→isContr; Π-contractDom )
open import Cubical.Foundations.Equiv.Properties using ( congEquiv )

⊥ : ∀ {ℓ} → hProp ℓ
⊥ = ⊥* , isProp⊥*


open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isPropIsNull; Ω♯; ⟨_⟩♯; Ω♯≡; ∥∥♯→¬¬; null⊤; null¬; isSetHProp♯ )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing
  using ( NullResizing; StableResizing; Ω♯Resizing; isEssSmall; liftΩ♯
        ; StableResizing→isEquivLiftΩ♯; isEquivLiftΩ♯→StableResizing; NullResizing→StableResizing )
open import OuterPart using ( CoveredResizing; Ω♭Resizing; Ω♭; split; irrefutableOuter; hProp≃ΣΩ♭ )
open import LiftFactorization
  using ( ↑⁺; Ω⁺♯→Ω♯⁺; NullResizing→isEquiv↑⁺; isEquiv↑⁺→NullResizing
        ; NullResizing→isEquivΩ⁺♯→Ω♯⁺; isEquivΩ⁺♯→Ω♯⁺→NullResizing )

open import Cubical.Foundations.Equiv using ( isEquiv; compEquiv; invEquiv; propBiimpl→Equiv; secEq; equivΠ; equivΠCod; idEquiv )
open import Cubical.Data.Sigma using ( Σ-cong-equiv; Σ-cong-equiv-snd; Σ-cong-equiv-fst )

------------------------------------------------------------------------
-- (M1) the ♭ column: outer parts, lifted one level

liftΩ♭ : Ω♭ ℓ → Ω♭ (ℓ-suc ℓ)
liftΩ♭ (Q , d) = (Lift {ℓ} {ℓ-suc ℓ} ⟨ Q ⟩ , isOfHLevelLift 1 ⟨ Q ⟩isProp) , λ k → d λ q → k (lift q)

IrrefutableResizing : Type (ℓ-suc (ℓ-suc ℓ))
IrrefutableResizing = (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → hasSize ℓ P

Ω♭Invariance : Type (ℓ-suc (ℓ-suc ℓ))
Ω♭Invariance = isEquiv (liftΩ♭)

private
  isPropIrr : (Q : hProp (ℓ-suc ℓ)) → isProp (isIrrefutable ⟨ Q ⟩)
  isPropIrr Q = isPropΠ λ _ → isProp⊥
  isPropIrr₀ : (Q : hProp ℓ) → isProp (isIrrefutable ⟨ Q ⟩)
  isPropIrr₀ Q = isPropΠ λ _ → isProp⊥

IrrefutableResizing→Ω♭Invariance : IrrefutableResizing → Ω♭Invariance
IrrefutableResizing→Ω♭Invariance ir = isoToEquiv (iso liftΩ♭ down up-down down-up) .snd
  where
  down : Ω♭ (ℓ-suc ℓ) → Ω♭ ℓ
  down (P , d) = ir P d .fst , λ k → d λ p → k (equivFun (ir P d .snd) p)
  up-down : (D : Ω♭ (ℓ-suc ℓ)) → liftΩ♭ (down D) ≡ D
  up-down (P , d) = Σ≡Prop isPropIrr
    (⇔toPath (λ q → invEq (ir P d .snd) (lower q)) (λ p → lift (equivFun (ir P d .snd) p)))
  down-up : (D : Ω♭ ℓ) → down (liftΩ♭ D) ≡ D
  down-up (Q , d) = Σ≡Prop isPropIrr₀
    (⇔toPath (λ r → lower (invEq (ir _ (liftΩ♭ (Q , d) .snd) .snd) r))
             (λ q → equivFun (ir _ (liftΩ♭ (Q , d) .snd) .snd) (lift q)))

Ω♭Invariance→IrrefutableResizing : Ω♭Invariance → IrrefutableResizing
Ω♭Invariance→IrrefutableResizing h P d = T .fst , propBiimpl→Equiv ⟨ P ⟩isProp ⟨ T .fst ⟩isProp
    (λ p → lower (subst (λ D → ⟨ D .fst ⟩) (sym e) p)) (λ t → subst (λ D → ⟨ D .fst ⟩) e (lift t))
  where
  T : Ω♭ ℓ
  T = invEq (liftΩ♭ , h) (P , d)
  e : liftΩ♭ T ≡ (P , d)
  e = secEq (liftΩ♭ , h) (P , d)

-- covered propositions are irrefutable, so the ♭ invariance cell implies CoveredResizing
IrrefutableResizing→CoveredResizing : IrrefutableResizing → CoveredResizing ℓ
IrrefutableResizing→CoveredResizing ir P t = ir P λ k → ∥∥♯→¬¬ t k

------------------------------------------------------------------------
-- (M2) propositional resizing is the two invariance cells together

PropResizing : Type (ℓ-suc (ℓ-suc ℓ))
PropResizing = (A : hProp (ℓ-suc ℓ)) → hasSize ℓ A

PropResizing→StableResizing : PropResizing → StableResizing ℓ
PropResizing→StableResizing pr A _ = pr A

PropResizing→IrrefutableResizing : PropResizing → IrrefutableResizing
PropResizing→IrrefutableResizing pr P _ = pr P

StableResizing×IrrefutableResizing→PropResizing : StableResizing ℓ → IrrefutableResizing → PropResizing
StableResizing×IrrefutableResizing→PropResizing sr ir A =
  (inner .fst ∧ outer .fst) , compEquiv (split A) (Σ-cong-equiv (inner .snd) (λ _ → outer .snd))
  where
  inner : hasSize ℓ (¬ ¬ A)
  inner = sr (¬ ¬ A) (null¬ (ℓ-suc ℓ) ⟨ ¬ A ⟩)
  outer : hasSize ℓ ((¬ ¬ A) ⇒ A)
  outer = ir ((¬ ¬ A) ⇒ A) (irrefutableOuter A)

------------------------------------------------------------------------
-- (M3) the factorization of ↑⁺ through the stable truth values one level up

factor : (T : Ω♯ ℓ) → ↑⁺ T ≡ Ω⁺♯→Ω♯⁺ (liftΩ♯ T)
factor T = Σ≡Prop (isPropIsNull ℓ) refl

-- the three equivalence statements, as already proved in src
first-step : (StableResizing ℓ → isEquiv (liftΩ♯ {ℓ})) × (isEquiv (liftΩ♯ {ℓ}) → StableResizing ℓ)
first-step = StableResizing→isEquivLiftΩ♯ , isEquivLiftΩ♯→StableResizing

second-step : (NullResizing ℓ → isEquiv (Ω⁺♯→Ω♯⁺ {ℓ})) × (isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → NullResizing ℓ)
second-step = NullResizing→isEquivΩ⁺♯→Ω♯⁺ , isEquivΩ⁺♯→Ω♯⁺→NullResizing

composite : (NullResizing ℓ → isEquiv (↑⁺ {ℓ})) × (isEquiv (↑⁺ {ℓ}) → NullResizing ℓ)
composite = NullResizing→isEquiv↑⁺ , isEquiv↑⁺→NullResizing

second-forces-first : isEquiv (Ω⁺♯→Ω♯⁺ {ℓ}) → isEquiv (liftΩ♯ {ℓ})
second-forces-first h = StableResizing→isEquivLiftΩ♯ (NullResizing→StableResizing (isEquivΩ⁺♯→Ω♯⁺→NullResizing h))

------------------------------------------------------------------------
-- (M4) Ω⁺♯-resizing: the stable truth values one level up form a small type

Ω⁺♯Resizing : Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺♯Resizing = Σ[ X ∶ Type ℓ ] (X ≃ Ω♯ (ℓ-suc ℓ))

private
  ⊤⁺ : Ω♯ (ℓ-suc ℓ)
  ⊤⁺ = ⊤ , null⊤ (ℓ-suc ℓ)

  isSetΩ⁺ : isSet (Ω♯ (ℓ-suc ℓ))
  isSetΩ⁺ = isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ)

  -- a truth value holds exactly when it is the true one
  holds≃ : (T : Ω♯ (ℓ-suc ℓ)) → ⟨ T ⟩♯ ≃ (T ≡ ⊤⁺)
  holds≃ T = propBiimpl→Equiv ⟨ T .fst ⟩isProp (isSetΩ⁺ T ⊤⁺)
    (λ t → Ω♯≡ (λ _ → tt*) (λ _ → t)) (λ p → subst ⟨_⟩♯ (sym p) tt*)

Ω⁺♯Resizing→StableResizing : Ω⁺♯Resizing → StableResizing ℓ
Ω⁺♯Resizing→StableResizing (X , e) A nA =
  ((invEq e T ≡ invEq e ⊤⁺) , isSetX _ _) , compEquiv (holds≃ T) (congEquiv (invEquiv e))
  where
  T : Ω♯ (ℓ-suc ℓ)
  T = A , nA
  isSetX : isSet X
  isSetX = isOfHLevelRespectEquiv 2 (invEquiv e) isSetΩ⁺

Ω⁺♯Resizing→Ω♯Resizing : Ω⁺♯Resizing → Ω♯Resizing ℓ
Ω⁺♯Resizing→Ω♯Resizing (X , e) =
  X , compEquiv e (invEquiv (liftΩ♯ , StableResizing→isEquivLiftΩ♯ (Ω⁺♯Resizing→StableResizing (X , e))))

StableResizing×Ω♯Resizing→Ω⁺♯Resizing : StableResizing ℓ → Ω♯Resizing ℓ → Ω⁺♯Resizing
StableResizing×Ω♯Resizing→Ω⁺♯Resizing sr (X , e) = X , compEquiv e (liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr)

------------------------------------------------------------------------
-- (M5) Ω-resizing is the two smallness cells together

ΩResizing : Type (ℓ-suc ℓ)
ΩResizing = isEssSmall (hProp ℓ)

module _ (X : Type ℓ) (e : X ≃ hProp ℓ) where
  private
    -- nullness quantifies over hProp ℓ; with a small copy of hProp ℓ it is small
    smallNull : (Q : hProp ℓ) → isNull ℓ Q
               ≃ ((x : X) → isIrrefutable ⟨ equivFun e x ⟩ → (⟨ equivFun e x ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩)
    smallNull Q = equivΠ (invEquiv e) λ P →
      subst (λ P' → (isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩) ≃ (isIrrefutable ⟨ P' ⟩ → (⟨ P' ⟩ → ⟨ Q ⟩) → ⟨ Q ⟩))
            (sym (secEq e P)) (idEquiv _)

  ΩResizing→Ω♯Resizing : Ω♯Resizing ℓ
  ΩResizing→Ω♯Resizing =
    (Σ[ x ∶ X ] ((x' : X) → isIrrefutable ⟨ equivFun e x' ⟩ → (⟨ equivFun e x' ⟩ → ⟨ equivFun e x ⟩) → ⟨ equivFun e x ⟩))
    , compEquiv (Σ-cong-equiv-snd λ x → invEquiv (smallNull (equivFun e x))) (Σ-cong-equiv-fst e)

  ΩResizing→Ω♭Resizing : Ω♭Resizing ℓ
  ΩResizing→Ω♭Resizing = (Σ[ x ∶ X ] isIrrefutable ⟨ equivFun e x ⟩) , Σ-cong-equiv-fst e

Ω♯Resizing×Ω♭Resizing→ΩResizing : Ω♯Resizing ℓ → Ω♭Resizing ℓ → ΩResizing
Ω♯Resizing×Ω♭Resizing→ΩResizing (Y , eY) (Z , eZ) =
  (Σ[ y ∶ Y ] (⟨ equivFun eY y ⟩♯ → Z))
  , invEquiv (compEquiv hProp≃ΣΩ♭ (Σ-cong-equiv (invEquiv eY) λ R →
      subst (λ R' → (⟨ R ⟩♯ → Ω♭ ℓ) ≃ (⟨ R' ⟩♯ → Z)) (sym (secEq eY R)) (equivΠCod λ _ → invEquiv eZ)))
