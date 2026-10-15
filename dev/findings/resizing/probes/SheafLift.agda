{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12): StableResizing is the sheaf condition one level up on the small
-- truth values.  Checked here, without any atom:
--   (L1) a carrier of level ℓ+1 that is a Sheaf⁺ (glues along irrefutable propositions of
--        level ℓ+1) with two points separated by a small-valued predicate gives
--        StableResizing; instances: Ω♯ ℓ (points ⊤, ⊥), V♯ under Description (points
--        {∅}, ∅), hProp ℓ (points ⊤, ⊥);
--   (L2) the sheaf condition transfers along an equivalence, so StableResizing gives
--        isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) through liftΩ♯ : Ω♯ ℓ ≃ Ω♯ (ℓ-suc ℓ) and isSheafHProp♯;
--        together: StableResizing ℓ ⟺ isSheaf (ℓ-suc ℓ) (Ω♯ ℓ); Ω♯ ℓ has stable identity, so
--        NullResizing gives the same condition through UniformLift (UniformCollapse U2);
--   (L3) Description → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) directly: Ω♯ ℓ is equivalent to the
--        stable subclass of V♯ of truth-value sets {∅ | T}, a sheaf by sheafSub;
--   (L4) the other instances of "a sheaf one level up": isSheaf ℓ₀ X lowers to isSheaf ℓ X
--        for ℓ ≤ ℓ₀; isSheaf (ℓ-suc ℓ) (hProp ℓ) ⟺ LEM ℓ × StableResizing ℓ; and
--        isSheaf (ℓ-suc ℓ) (Ω♭ ℓ) ⟺ LEM ℓ ⟺ isSheaf ℓ (Ω♭ ℓ).  Neither gives propositional
--        resizing: on the carriers outside the sheaf the condition is classical logic.
open import Base.Prelude
module SheafLift {ℓ : Level} where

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


open import Base.DoubleNegationSheaf
  using ( isNull; isIrrefutable; isSheaf; isSheafFrom; glueSheaf; glueSheaf-β; sepSheaf
        ; isSheafHProp♯; isSetHProp♯; isPropIsNull; Ω♯; ⟨_⟩♯; Ω♯≡; stable→null; null⊤; null⊥
        ; rec♯; ∣_∣♯ )

open import Base.Resizing
  using ( StableResizing; NullResizing; liftΩ♯; StableResizing→isEquivLiftΩ♯ )
open import OuterPart using ( Ω♭ )
open import Base.InternalClassical using ( LEM )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; _∈_; 𝒮̃ᵥ; Path♯; nullPath; ∈-small; ∈-smallNull; extensionality )
open import StableLogic {ℓ} using ( Ω⁺; ∀⁺; _⇒⁺_; isPropΩ⁺; Stable≡ )
open import StableTruth {ℓ} using ( ∅; one; ∅∈one; ∅∉∅; ≈⁺; ∈⁺ )
open import ExtractionTransfer {ℓ} using ( Sheaf⁺ )
open import Description {ℓ} using ( Description; sheafSub )
open import UniformCollapse {ℓ} using ( nr→uniformLift )

open import Cubical.Foundations.Prelude using ( isContr→isProp )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv; retEq )
open import Cubical.Data.Sum using ( isProp⊎ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- Preliminaries: the decision of a proposition is a proposition and irrefutable;
-- the gluing data of a sheaf one level up

decide : ∀ {ℓa} (A : hProp ℓa) → hProp ℓa
decide A = (⟨ A ⟩ ⊎ ⟨ ¬ A ⟩) , isProp⊎ ⟨ A ⟩isProp ⟨ ¬ A ⟩isProp λ a na → na a

irrefutableDecide : ∀ {ℓa} (A : hProp ℓa) → isIrrefutable ⟨ decide A ⟩
irrefutableDecide A k = k (inr λ a → k (inl a))

-- a proposition null at its own level is stable
ownStable : ∀ {ℓa} (A : hProp ℓa) → isNull ℓa A → ⟨ ¬ ¬ A ⟩ → ⟨ A ⟩
ownStable A nA nn = nA A nn λ a → a

isSheaf→sheaf⁺ : (X : Type (ℓ-suc ℓ)) → isSheaf (ℓ-suc ℓ) X → Sheaf⁺ X
isSheaf→sheaf⁺ X s P d h = glueSheaf s P d h , glueSheaf-β s P d h

------------------------------------------------------------------------
-- (L1) a separated sheaf one level up gives StableResizing

module Separated (X : Type (ℓ-suc ℓ)) (sh : Sheaf⁺ X) (a₀ a₁ : X)
  (S : X → hProp ℓ) (s₀ : ⟨ S a₀ ⟩) (s₁ : ⟨ S a₁ ⟩ → ⊥₀) where

  -- glue a₀ under A and a₁ under ¬ A; the glued point satisfies S exactly when A holds
  sr : StableResizing ℓ
  sr A nA = S x , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ S x ⟩isProp to from
    where
    h : ⟨ decide A ⟩ → X
    h (inl _) = a₀
    h (inr _) = a₁
    g : Σ[ x ∶ X ] ((p : ⟨ decide A ⟩) → x ≡ h p)
    g = sh (decide A) (irrefutableDecide A) h
    x : X
    x = g .fst
    to : ⟨ A ⟩ → ⟨ S x ⟩
    to a = subst (λ y → ⟨ S y ⟩) (sym (g .snd (inl a))) s₀
    from : ⟨ S x ⟩ → ⟨ A ⟩
    from s = ownStable A nA λ na → s₁ (subst (λ y → ⟨ S y ⟩) (g .snd (inr na)) s)

⊤♯ ⊥♯ : Ω♯ ℓ
⊤♯ = ⊤ , null⊤ ℓ
⊥♯ = ⊥ , null⊥ ℓ

-- the small truth values, separated by their own truth
sheafΩ♯→sr : isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ
sheafΩ♯→sr s = Separated.sr (Ω♯ ℓ) (isSheaf→sheaf⁺ (Ω♯ ℓ) s) ⊤♯ ⊥♯ fst tt* ⊥*-rec

-- the propositions, separated by their truth
sheafHProp→sr : isSheaf (ℓ-suc ℓ) (hProp ℓ) → StableResizing ℓ
sheafHProp→sr s = Separated.sr (hProp ℓ) (isSheaf→sheaf⁺ (hProp ℓ) s) ⊤ ⊥ (λ Q → Q) tt* ⊥*-rec

-- the sets under Description, {∅} and ∅ separated by the small copy of "∅ is a member"
description→sr' : Description → StableResizing ℓ
description→sr' d = Separated.sr V♯ (isSheaf→sheaf⁺ V♯ d) one ∅ (λ x → ∈-small ∅ x .fst)
  (equivFun (∈-small ∅ one .snd) ∅∈one) (λ q → ∅∉∅ (invEq (∈-small ∅ ∅ .snd) q))

------------------------------------------------------------------------
-- (L2) the sheaf condition transfers along an equivalence; StableResizing → sheaf

isSheafEquiv : ∀ {ℓx ℓy ℓ₀} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ₀ Y → isSheaf ℓ₀ X
isSheafEquiv {ℓ₀ = ℓ₀} {X} {Y} e sY = isSheafFrom g β sp
  where
  g : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → X) → X
  g P d h = invEq e (glueSheaf sY P d (λ p → equivFun e (h p)))
  β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → X) (p : ⟨ P ⟩) → g P d h ≡ h p
  β P d h p = cong (invEq e) (glueSheaf-β sY P d (λ p → equivFun e (h p)) p) ∙ retEq e (h p)
  sp : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : X) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sp P d a b k = sym (retEq e a)
    ∙ cong (invEq e) (sepSheaf sY P d (equivFun e a) (equivFun e b) λ p → cong (equivFun e) (k p))
    ∙ retEq e b

-- Ω♯ (ℓ-suc ℓ) is a sheaf for the irrefutable propositions of its own level (isSheafHProp♯),
-- and under sr the lift Ω♯ ℓ → Ω♯ (ℓ-suc ℓ) is an equivalence
sr→sheafΩ♯ : StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)
sr→sheafΩ♯ sr = isSheafEquiv (liftΩ♯ , StableResizing→isEquivLiftΩ♯ sr) (isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ})

sr⟺sheafΩ♯ : (StableResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)) × (isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) → StableResizing ℓ)
sr⟺sheafΩ♯ = sr→sheafΩ♯ , sheafΩ♯→sr

-- Ω♯ ℓ has stable identity, so it is also an instance of UniformLift: nr gives the sheaf
-- condition one level up without passing through sr
stableΩ♯ : Stable≡ (Ω♯ ℓ)
stableΩ♯ T T' nn = Ω♯≡
  (λ t → ownStable (T' .fst) (T' .snd) λ nt' → nn λ p → nt' (subst ⟨_⟩♯ p t))
  (λ t' → ownStable (T .fst) (T .snd) λ nt → nn λ p → nt (subst ⟨_⟩♯ (sym p) t'))

nr→sheafΩ♯ : NullResizing ℓ → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)
nr→sheafΩ♯ nr = nr→uniformLift nr (Ω♯ ℓ) (isSetHProp♯ ℓ ℓ) (isSheafHProp♯ {ℓ} {ℓ}) stableΩ♯

------------------------------------------------------------------------
-- (L3) Description → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ) through the truth-value sets {∅ | T}

tv : Ω♯ ℓ → V♯
tv T = sett ⟨ T ⟩♯ (λ _ → ∅)

-- the truth-value sets: every member is ∅ (a stable predicate on V♯)
TV : V♯ → Ω⁺
TV x = ∀⁺ λ y → ∈⁺ y x ⇒⁺ ≈⁺ y ∅

tvTV : (T : Ω♯ ℓ) → ⟨ TV (tv T) ⟩♯
tvTV T y m = rec♯ (Path♯ y ∅) (nullPath y ∅) (λ u → sym (u .snd)) m

-- ∅ ∈ tv T exactly when T holds
tv-in : (T : Ω♯ ℓ) → ⟨ T ⟩♯ → ∅ ∈ᵗ tv T
tv-in T t = ∣ t , refl ∣♯

tv-out : (T : Ω♯ ℓ) → ∅ ∈ᵗ tv T → ⟨ T ⟩♯
tv-out T m = rec♯ (T .fst) (T .snd) fst m

tv-inj : (T T' : Ω♯ ℓ) → tv T ≡ tv T' → T ≡ T'
tv-inj T T' p = Ω♯≡ (λ t → tv-out T' (subst (∅ ∈ᵗ_) p (tv-in T t)))
                    (λ t → tv-out T (subst (∅ ∈ᵗ_) (sym p) (tv-in T' t)))

-- every truth-value set is tv of the small copy of "∅ is a member"
tv-surj : (x : V♯) → ⟨ TV x ⟩♯ → Σ[ T ∶ Ω♯ ℓ ] (tv T ≡ x)
tv-surj x all = T , extensionality (tv T) x to from
  where
  e : (∅ ∈ᵗ x) ≃ ⟨ ∈-small ∅ x .fst ⟩
  e = ∈-small ∅ x .snd
  T : Ω♯ ℓ
  T = ∈-small ∅ x .fst , ∈-smallNull ∅ x
  to : (z : V♯) → z ∈ᵗ tv T → z ∈ᵗ x
  to z m = rec♯ ((z ∈ x) .fst) ((z ∈ x) .snd) (λ u → subst (_∈ᵗ x) (u .snd) (invEq e (u .fst))) m
  from : (z : V♯) → z ∈ᵗ x → z ∈ᵗ tv T
  from z m = ∣ equivFun e (subst (_∈ᵗ x) (all z m) m) , sym (all z m) ∣♯

Ω♯≃TV : Ω♯ ℓ ≃ (Σ[ x ∶ V♯ ] ⟨ TV x ⟩♯)
Ω♯≃TV = isoToEquiv (iso fwd bwd sec ret)
  where
  fwd : Ω♯ ℓ → Σ[ x ∶ V♯ ] ⟨ TV x ⟩♯
  fwd T = tv T , tvTV T
  bwd : Σ[ x ∶ V♯ ] ⟨ TV x ⟩♯ → Ω♯ ℓ
  bwd (x , all) = tv-surj x all .fst
  sec : (w : Σ[ x ∶ V♯ ] ⟨ TV x ⟩♯) → fwd (bwd w) ≡ w
  sec (x , all) = Σ≡Prop (λ x → isPropΩ⁺ (TV x)) (tv-surj x all .snd)
  ret : (T : Ω♯ ℓ) → bwd (fwd T) ≡ T
  ret T = tv-inj _ T (tv-surj (tv T) (tvTV T) .snd)

description→sheafΩ♯ : Description → isSheaf (ℓ-suc ℓ) (Ω♯ ℓ)
description→sheafΩ♯ d = isSheafEquiv Ω♯≃TV (sheafSub V♯ d TV)

-- the chain Description → sheaf one level up on Ω♯ ℓ → StableResizing
description→sr'' : Description → StableResizing ℓ
description→sr'' d = sheafΩ♯→sr (description→sheafΩ♯ d)

------------------------------------------------------------------------
-- (L4) the carriers outside the sheaf: hProp ℓ and Ω♭ ℓ

-- the sheaf condition lowers along the lift of the irrefutable hypotheses
lowerSheaf : ∀ {ℓx ℓ₀} {X : Type ℓx} → isSheaf (ℓ-suc ℓ₀) X → isSheaf ℓ₀ X
lowerSheaf {ℓx} {ℓ₀} {X} s = isSheafFrom g β sp
  where
  ↑ : hProp ℓ₀ → hProp (ℓ-suc ℓ₀)
  ↑ P = Lift {ℓ₀} {ℓ-suc ℓ₀} ⟨ P ⟩ , isOfHLevelLift 1 ⟨ P ⟩isProp
  ↑d : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → isIrrefutable ⟨ ↑ P ⟩
  ↑d P d k = d λ p → k (lift p)
  g : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (⟨ P ⟩ → X) → X
  g P d h = glueSheaf s (↑ P) (↑d P d) (λ q → h (lower q))
  β : (P : hProp ℓ₀) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → X) (p : ⟨ P ⟩) → g P d h ≡ h p
  β P d h p = glueSheaf-β s (↑ P) (↑d P d) (λ q → h (lower q)) (lift p)
  sp : (P : hProp ℓ₀) → isIrrefutable ⟨ P ⟩ → (a b : X) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sp P d a b k = sepSheaf s (↑ P) (↑d P d) a b λ q → k (lower q)

-- double negation elimination at level ℓ, and its equivalence with LEM ℓ
DNE : Type (ℓ-suc ℓ)
DNE = (Q : hProp ℓ) → ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩

dne→lem : DNE → LEM ℓ
dne→lem dne Q = dne (decide Q) (irrefutableDecide Q)

lem→dne : LEM ℓ → DNE
lem→dne lem Q nn = ⊎-rec (λ q → q) (λ nq → ⊥₀-rec (nn nq)) (lem Q)

-- (a) hProp ℓ: a sheaf at its own level already makes every proposition null, hence LEM
sheafHProp→null : isSheaf ℓ (hProp ℓ) → (Q : hProp ℓ) → isNull ℓ Q
sheafHProp→null s Q P d f = subst ⟨_⟩ (sepSheaf s P d ⊤ Q λ p → ⇔toPath (λ _ → f p) (λ _ → tt*)) tt*

sheafHProp→lem : isSheaf (ℓ-suc ℓ) (hProp ℓ) → LEM ℓ
sheafHProp→lem s = dne→lem λ Q → ownStable Q (sheafHProp→null (lowerSheaf s) Q)

-- under LEM ℓ the propositions are the small truth values
lem→hProp≃Ω♯ : LEM ℓ → hProp ℓ ≃ Ω♯ ℓ
lem→hProp≃Ω♯ lem = isoToEquiv (iso (λ Q → Q , stable→null ℓ Q (lem→dne lem Q)) fst
  (λ T → Σ≡Prop (isPropIsNull ℓ) refl) (λ Q → refl))

lem×sr→sheafHProp : LEM ℓ → StableResizing ℓ → isSheaf (ℓ-suc ℓ) (hProp ℓ)
lem×sr→sheafHProp lem sr = isSheafEquiv (lem→hProp≃Ω♯ lem) (sr→sheafΩ♯ sr)

sheafHProp⟺lem×sr : (isSheaf (ℓ-suc ℓ) (hProp ℓ) → LEM ℓ × StableResizing ℓ)
                   × (LEM ℓ × StableResizing ℓ → isSheaf (ℓ-suc ℓ) (hProp ℓ))
sheafHProp⟺lem×sr = (λ s → sheafHProp→lem s , sheafHProp→sr s) , λ (lem , sr) → lem×sr→sheafHProp lem sr

-- (b) Ω♭ ℓ: a sheaf at its own level makes every irrefutable proposition true, hence LEM;
-- under LEM, Ω♭ ℓ is contractible, so it is a sheaf at every level

isPropIsIrrefutable : ∀ {ℓa} (Q : hProp ℓa) → isProp (isIrrefutable ⟨ Q ⟩)
isPropIsIrrefutable Q = isPropΠ λ _ → isProp⊥

⊤♭ : Ω♭ ℓ
⊤♭ = ⊤ , λ k → k tt*

sheafΩ♭→dne : isSheaf ℓ (Ω♭ ℓ) → DNE
sheafΩ♭→dne s Q d = subst (λ R → ⟨ R .fst ⟩)
  (sepSheaf s Q d ⊤♭ (Q , d) λ q → Σ≡Prop isPropIsIrrefutable (⇔toPath (λ _ → q) (λ _ → tt*))) tt*

sheafΩ♭→lem : isSheaf (ℓ-suc ℓ) (Ω♭ ℓ) → LEM ℓ
sheafΩ♭→lem s = dne→lem (sheafΩ♭→dne (lowerSheaf s))

lem→isContrΩ♭ : LEM ℓ → isContr (Ω♭ ℓ)
lem→isContrΩ♭ lem = ⊤♭ , λ (Q , d) →
  Σ≡Prop isPropIsIrrefutable (⇔toPath (λ _ → lem→dne lem Q d) (λ _ → tt*))

isContr→isSheaf : ∀ {ℓx} (ℓ₀ : Level) {X : Type ℓx} → isContr X → isSheaf ℓ₀ X
isContr→isSheaf ℓ₀ c = isSheafFrom (λ _ _ _ → c .fst) (λ _ _ h p → c .snd (h p))
  (λ _ _ a b _ → isContr→isProp c a b)

lem→sheafΩ♭ : (ℓ₀ : Level) → LEM ℓ → isSheaf ℓ₀ (Ω♭ ℓ)
lem→sheafΩ♭ ℓ₀ lem = isContr→isSheaf ℓ₀ (lem→isContrΩ♭ lem)

sheafΩ♭⟺lem : (isSheaf (ℓ-suc ℓ) (Ω♭ ℓ) → LEM ℓ) × (LEM ℓ → isSheaf (ℓ-suc ℓ) (Ω♭ ℓ))
sheafΩ♭⟺lem = sheafΩ♭→lem , lem→sheafΩ♭ (ℓ-suc ℓ)
