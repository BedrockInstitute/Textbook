{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, row decomposition of the resizing grid): each column of the 2-row
-- grid "top row = all propositions, bottom row = stable propositions (the inner part)"
-- splits as   top ⟺ bottom × outer,   where "outer" is the principle about irrefutable
-- propositions (the outer parts (¬ ¬ A) ⇒ A of `Base.Resizing.split`).  We also ask
-- whether the outer factor alone already gives the top.
--
-- Levels, with ℓ the module parameter:
--   * excluded-middle column, all at level ℓ, each in Type (ℓ+1):
--       LEM ℓ, WLEM ℓ, DNE ℓ quantify over hProp ℓ;
--   * pointwise column, relating level ℓ+1 to ℓ, each in Type (ℓ+2):
--       PropResizing, StableResizing ℓ, IrrefutableResizing take P : hProp (ℓ+1)
--       (all / ℓ-null / irrefutable) to hasSize ℓ P;
--   * size column, at level ℓ, each in Type (ℓ+1):
--       ΩResizing = isEssSmall (hProp ℓ), Ω♯Resizing ℓ = isEssSmall (Ω♯ ℓ),
--       Ω♭Resizing ℓ = isEssSmall (Ω♭ ℓ).
--
-- Results ([P] = proved here or imported, checked):
--   (R1) [P] LEM ℓ ⟺ WLEM ℓ × DNE ℓ (`LEM↔WLEM×DNE`), and DNE ℓ → LEM ℓ (`DNE→LEM`):
--        DNE applied to the irrefutable proposition P ∨ ¬P.
--   (R2) [P] PropResizing ⟺ StableResizing ℓ × IrrefutableResizing
--        (`PropResizing↔StableResizing×IrrefutableResizing`, from AtomMap M2), and
--        IrrefutableResizing → PropResizing (`IrrefutableResizing→PropResizing`, the
--        DataImageShift F3a lemma re-exported).
--   (R3) [P] ΩResizing ⟺ Ω♯Resizing ℓ × Ω♭Resizing ℓ (`ΩResizing↔Ω♯Resizing×Ω♭Resizing`).
--        Both directions are AtomMap M5: `ΩResizing→Ω♭Resizing` was already there (Ω♭ ℓ is
--        the subtype of hProp ℓ cut out by the small predicate isIrrefutable), so nothing is
--        re-proved.
--   (R4) [E] expectation: Ω♭Resizing alone does not give ΩResizing (by analogy with
--        independence results).  [P] REFUTED: `Ω♭Resizing→ΩResizing` proves it, by the
--        size-level form of the F3a trick.  P ↦ (P ∨ ¬P, isInl) embeds hProp ℓ into
--        Σ[ D ∶ Ω♭ ℓ ] (⟨ D ⟩ → Bool), which is essentially small once Ω♭ ℓ is (each ⟨ D ⟩
--        is in Type ℓ); P is recovered as the fibre of isInl over true, so hProp ℓ is the
--        fixed-point subtype of an idempotent on a small set, cut out by a path in that
--        small set.  Hence `Ω♭Resizing↔ΩResizing` and `Ω♭Resizing→Ω♯Resizing`.
--   So in all three columns the outer factor alone gives the top row.
open import Base.Prelude
module RowDecomposition {ℓ : Level} where

-- The logic on hProp that Base.Prelude exported before wave L1 (2026-10-15),
-- imported here so that this probe keeps its original statements.
open import Cubical.HITs.PropositionalTruncation
  using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁; map to map₁ )
open import Cubical.Functions.Logic
  using ( ∥_∥ₚ; ⊤; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
  renaming ( _⇒_ to infixr 10 _⇒_; ¬_ to infix 13 ¬_; _⊓_ to infixr 12 _∧_; _⊔_ to infixr 12 _∨_ )
open import Cubical.Foundations.HLevels using ( isSetHProp; inhProp→isContr; Π-contractDom )

⊥ : ∀ {ℓ} → hProp ℓ
⊥ = ⊥* , isProp⊥*


open import Base.DoubleNegationSheaf using ( isIrrefutable )
open import Base.Resizing using ( StableResizing; Ω♯Resizing )
open import OuterPart using ( Ω♭Resizing; Ω♭ )
open import Base.InternalClassical using ( LEM; WLEM; LEM→WLEM )
open import AtomMap {ℓ}
  using ( IrrefutableResizing; PropResizing; ΩResizing
        ; PropResizing→StableResizing; PropResizing→IrrefutableResizing
        ; StableResizing×IrrefutableResizing→PropResizing
        ; ΩResizing→Ω♯Resizing; ΩResizing→Ω♭Resizing; Ω♯Resizing×Ω♭Resizing→ΩResizing )
open import DataImageShift {ℓ} using ( irrefutableResizing→propResizing )

open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; propBiimpl→Equiv; secEq; retEq )
open import Cubical.Foundations.HLevels using ( isSet→ )
open import Cubical.Data.Sigma using ( Σ-cong-equiv; Σ-cong-equiv-fst )
open import Cubical.Data.Sum using ( isProp⊎ )
open import Cubical.Data.Bool using ( isSetBool; false≢true )

------------------------------------------------------------------------
-- (R1) the excluded-middle column

-- irrefutable propositions are true; equivalently Ω♭ ℓ is trivial
DNE : (ℓ' : Level) → Type (ℓ-suc ℓ')
DNE ℓ' = (P : hProp ℓ') → isIrrefutable ⟨ P ⟩ → ⟨ P ⟩

-- P ∨ ¬P, as a proposition because the two sides are disjoint
decided : hProp ℓ → hProp ℓ
decided P = (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) , isProp⊎ (snd P) (snd (¬ P)) λ p np → np p

irrefutableDecided : (P : hProp ℓ) → isIrrefutable ⟨ decided P ⟩
irrefutableDecided P k = k (inr λ p → k (inl p))

DNE→LEM : DNE ℓ → LEM ℓ
DNE→LEM dne P = dne (decided P) (irrefutableDecided P)

LEM→DNE : LEM ℓ → DNE ℓ
LEM→DNE em P d = ⊎-rec (λ p → p) (λ np → ⊥₀-rec (d np)) (em P)

LEM↔WLEM×DNE : (LEM ℓ → WLEM ℓ × DNE ℓ) × (WLEM ℓ × DNE ℓ → LEM ℓ)
LEM↔WLEM×DNE = (λ em → LEM→WLEM em , LEM→DNE em) , λ w → DNE→LEM (snd w)

------------------------------------------------------------------------
-- (R2) the pointwise column (level ℓ+1 propositions, copies at level ℓ)

PropResizing↔StableResizing×IrrefutableResizing :
  (PropResizing → StableResizing ℓ × IrrefutableResizing)
  × (StableResizing ℓ × IrrefutableResizing → PropResizing)
PropResizing↔StableResizing×IrrefutableResizing =
  (λ pr → PropResizing→StableResizing pr , PropResizing→IrrefutableResizing pr)
  , λ w → StableResizing×IrrefutableResizing→PropResizing (fst w) (snd w)

IrrefutableResizing→PropResizing : IrrefutableResizing → PropResizing
IrrefutableResizing→PropResizing = irrefutableResizing→propResizing

------------------------------------------------------------------------
-- (R3) the size column

ΩResizing↔Ω♯Resizing×Ω♭Resizing :
  (ΩResizing → Ω♯Resizing ℓ × Ω♭Resizing ℓ) × (Ω♯Resizing ℓ × Ω♭Resizing ℓ → ΩResizing)
ΩResizing↔Ω♯Resizing×Ω♭Resizing =
  (λ r → ΩResizing→Ω♯Resizing (fst r) (snd r) , ΩResizing→Ω♭Resizing (fst r) (snd r))
  , λ w → Ω♯Resizing×Ω♭Resizing→ΩResizing (fst w) (snd w)

------------------------------------------------------------------------
-- (R4) the outer factor alone gives the size top row

isInl : {A B : Type ℓ} → A ⊎ B → Bool
isInl (inl _) = true
isInl (inr _) = false

-- propositions with a Boolean label on their proofs
Labelled : Type (ℓ-suc ℓ)
Labelled = Σ[ D ∶ Ω♭ ℓ ] (⟨ fst D ⟩ → Bool)

private
  isSetΩ♭ : isSet (Ω♭ ℓ)
  isSetΩ♭ = isSetΣ isSetHProp λ Q → isProp→isSet (isPropΠ λ _ → isProp⊥)

  isSetLabelled : isSet Labelled
  isSetLabelled = isSetΣ isSetΩ♭ λ _ → isSet→ isSetBool

-- the section: a proposition labelled by which side of P ∨ ¬P holds
φ : hProp ℓ → Labelled
φ P = (decided P , irrefutableDecided P) , isInl

-- the retraction: the fibre of the label over true
ψ : Labelled → hProp ℓ
ψ (D , f) = (Σ[ q ∶ ⟨ fst D ⟩ ] (f q ≡ true)) , isPropΣ (snd (fst D)) λ q → isSetBool (f q) true

ψφ : (P : hProp ℓ) → ψ (φ P) ≡ P
ψφ P = ⇔toPath to (λ p → inl p , refl)
  where
  to : Σ[ q ∶ ⟨ P ⟩ ⊎ ⟨ ¬ P ⟩ ] (isInl q ≡ true) → ⟨ P ⟩
  to (inl p , _) = p
  to (inr _ , t) = ⊥₀-rec (false≢true t)

-- hProp ℓ is the fixed-point subtype of the idempotent φ ∘ ψ
hProp≃Fix : hProp ℓ ≃ (Σ[ s ∶ Labelled ] (φ (ψ s) ≡ s))
hProp≃Fix = isoToEquiv (iso (λ P → φ P , cong φ (ψφ P)) (λ w → ψ (fst w)) sec ψφ)
  where
  sec : (w : Σ[ s ∶ Labelled ] (φ (ψ s) ≡ s)) → (φ (ψ (fst w)) , cong φ (ψφ (ψ (fst w)))) ≡ w
  sec (s , p) = Σ≡Prop (λ s' → isSetLabelled (φ (ψ s')) s') p

module _ (Z : Type ℓ) (eZ : Z ≃ Ω♭ ℓ) where
  private
    S : Type ℓ
    S = Σ[ z ∶ Z ] (⟨ fst (equivFun eZ z) ⟩ → Bool)

    g : S ≃ Labelled
    g = Σ-cong-equiv-fst eZ

    isSetS : isSet S
    isSetS = isOfHLevelRespectEquiv 2 (invEquiv g) isSetLabelled

    -- the fixed-point predicate, read as a path in the small set S
    fix : (s : S) → (invEq g (φ (ψ (equivFun g s))) ≡ s) ≃ (φ (ψ (equivFun g s)) ≡ equivFun g s)
    fix s = propBiimpl→Equiv (isSetS _ _) (isSetLabelled _ _)
      (λ p → sym (secEq g _) ∙ cong (equivFun g) p)
      (λ q → cong (invEq g) q ∙ retEq g s)

  Ω♭Resizing→ΩResizing′ : ΩResizing
  Ω♭Resizing→ΩResizing′ =
    (Σ[ s ∶ S ] (invEq g (φ (ψ (equivFun g s))) ≡ s))
    , compEquiv (Σ-cong-equiv g fix) (invEquiv hProp≃Fix)

Ω♭Resizing→ΩResizing : Ω♭Resizing ℓ → ΩResizing
Ω♭Resizing→ΩResizing r = Ω♭Resizing→ΩResizing′ (fst r) (snd r)

Ω♭Resizing→Ω♯Resizing : Ω♭Resizing ℓ → Ω♯Resizing ℓ
Ω♭Resizing→Ω♯Resizing r = fst (fst ΩResizing↔Ω♯Resizing×Ω♭Resizing (Ω♭Resizing→ΩResizing r))

Ω♭Resizing↔ΩResizing : (Ω♭Resizing ℓ → ΩResizing) × (ΩResizing → Ω♭Resizing ℓ)
Ω♭Resizing↔ΩResizing = Ω♭Resizing→ΩResizing , λ r → snd (fst ΩResizing↔Ω♯Resizing×Ω♭Resizing r)
