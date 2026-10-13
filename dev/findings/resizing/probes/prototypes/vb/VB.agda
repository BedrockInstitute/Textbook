{-# OPTIONS --cubical --safe #-}
-- Layer 0, part 2: the ¬¬-sheaf cumulative hierarchy V𝔅 as a single HIT.
module VB where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path using (isProp→SquareP)
open import Cubical.Foundations.Structure
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Functions.Logic using (isProp⟨⟩)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum as ⊎ using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁; ∣_∣₁)
open import Cubical.Induction.WellFounded using (WellFounded; Acc; acc)

open import Null

private variable ℓ ℓ' : Level

------------------------------------------------------------------------
-- The HIT.  Five constructors on top of the HoTT-book V:
--   seteq uses the sheaf existential ∥_∥ᶜ instead of ∥_∥₁,
--   glue / glue-β / sep make V𝔅 null along small ¬¬-dense propositions.

data V𝔅 (ℓ : Level) : Type (ℓ-suc ℓ) where
  sett   : (X : Type ℓ) → (X → V𝔅 ℓ) → V𝔅 ℓ
  seteq  : (X Y : Type ℓ) (ix : X → V𝔅 ℓ) (iy : Y → V𝔅 ℓ)
         → ((a : X) → ∥ fiber iy (ix a) ∥ᶜ[ ℓ ])
         → ((b : Y) → ∥ fiber ix (iy b) ∥ᶜ[ ℓ ])
         → sett X ix ≡ sett Y iy
  glue   : (P : hProp ℓ) → ¬¬ ⟨ P ⟩ → (⟨ P ⟩ → V𝔅 ℓ) → V𝔅 ℓ
  glue-β : (P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V𝔅 ℓ) (p : ⟨ P ⟩)
         → glue P d h ≡ h p
  sep    : (P : hProp ℓ) → ¬¬ ⟨ P ⟩ → (x y : V𝔅 ℓ) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (V𝔅 ℓ)

------------------------------------------------------------------------
-- Membership, by recursion on the right argument, valued in null propositions.

infix 5 _∈_
_∈_ : V𝔅 ℓ → V𝔅 ℓ → NProp ℓ (ℓ-suc ℓ)
_∈_ {ℓ} A (sett X ix) = ∥ fiber ix A ∥ᶜₚ[ ℓ ] , isNull∥∥ᶜ (fiber ix A)
_∈_ {ℓ} A (seteq X Y ix iy f g i) =
  NProp≡ {ℓ} {ℓ-suc ℓ} {A = A ∈ sett X ix} {B = A ∈ sett Y iy}
    (λ t → bindᶜ t λ { (x , p) → bindᶜ (f x) λ { (y , q) → ∣ y , q ∙ p ∣ᶜ } })
    (λ t → bindᶜ t λ { (y , p) → bindᶜ (g y) λ { (x , q) → ∣ x , q ∙ p ∣ᶜ } }) i
_∈_ {ℓ} A (glue P d h) = glueN {ℓ} {ℓ-suc ℓ} P d (λ p → A ∈ h p)
_∈_ {ℓ} A (glue-β P d h p i) = glueN-β {ℓ} {ℓ-suc ℓ} P d (λ p → A ∈ h p) p i
_∈_ {ℓ} A (sep P d x y k i) =
  sepN {ℓ} {ℓ-suc ℓ} P d (A ∈ x) (A ∈ y) (λ p j → A ∈ k p j) i
_∈_ {ℓ} A (trunc x y p q i j) =
  isSetNProp ℓ (ℓ-suc ℓ) (A ∈ x) (A ∈ y) (λ k → A ∈ p k) (λ k → A ∈ q k) i j

------------------------------------------------------------------------
-- Structural facts, no axioms.

-- (1) V𝔅 is a ¬¬-sheaf for small dense propositions.
isNullV : (P : hProp ℓ) → ¬¬ ⟨ P ⟩ → isEquiv (λ (x : V𝔅 ℓ) (_ : ⟨ P ⟩) → x)
isNullV P d = isoToIsEquiv (iso (λ x _ → x) (glue P d)
  (λ h → funExt λ p → glue-β P d h p)
  (λ x → sep P d (glue P d (λ _ → x)) x (λ p → glue-β P d (λ _ → x) p)))

-- (2) Induction into null propositions (glue is absorbed by nullness).
glueCase : (Z : V𝔅 ℓ → hProp ℓ') → (∀ s → isNull ℓ (Z s))
         → (P : hProp ℓ) (d : ¬¬ ⟨ P ⟩) (h : ⟨ P ⟩ → V𝔅 ℓ)
         → ((p : ⟨ P ⟩) → ⟨ Z (h p) ⟩) → ⟨ Z (glue P d h) ⟩
glueCase Z n P d h r = n (glue P d h) P d λ p → subst (λ s → ⟨ Z s ⟩) (sym (glue-β P d h p)) (r p)

elimNull : (Z : V𝔅 ℓ → hProp ℓ') → (∀ s → isNull ℓ (Z s))
         → ((X : Type ℓ) (ix : X → V𝔅 ℓ) → (∀ x → ⟨ Z (ix x) ⟩) → ⟨ Z (sett X ix) ⟩)
         → ∀ s → ⟨ Z s ⟩
elimNull Z n alg (sett X ix) = alg X ix (λ x → elimNull Z n alg (ix x))
elimNull Z n alg (seteq X Y ix iy f g i) =
  isProp→PathP (λ i → isProp⟨⟩ (Z (seteq X Y ix iy f g i)))
    (alg X ix (λ x → elimNull Z n alg (ix x)))
    (alg Y iy (λ y → elimNull Z n alg (iy y))) i
elimNull Z n alg (glue P d h) = glueCase Z n P d h (λ p → elimNull Z n alg (h p))
elimNull Z n alg (glue-β P d h p i) =
  isProp→PathP (λ i → isProp⟨⟩ (Z (glue-β P d h p i)))
    (glueCase Z n P d h (λ p → elimNull Z n alg (h p))) (elimNull Z n alg (h p)) i
elimNull Z n alg (sep P d x y k i) =
  isProp→PathP (λ i → isProp⟨⟩ (Z (sep P d x y k i)))
    (elimNull Z n alg x) (elimNull Z n alg y) i
elimNull Z n alg (trunc x y p q i j) =
  isProp→SquareP (λ i j → isProp⟨⟩ (Z (trunc x y p q i j)))
    (λ _ → elimNull Z n alg x) (λ _ → elimNull Z n alg y)
    (cong (elimNull Z n alg) p) (cong (elimNull Z n alg) q) i j

-- (3) Classical case distinction producing data (Boolean "mixing").
caseV : (p : hProp ℓ) → (⟨ p ⟩ → V𝔅 ℓ) → (¬ ⟨ p ⟩ → V𝔅 ℓ) → V𝔅 ℓ
caseV p f g = glue Dp (λ k → k (inr λ x → k (inl x))) λ { (inl x) → f x ; (inr y) → g y }
  where Dp : hProp _
        Dp = (⟨ p ⟩ ⊎ (¬ ⟨ p ⟩)) ,
             ⊎.isProp⊎ (isProp⟨⟩ p) (λ x y → funExt λ z → ⊥.rec (x z)) λ x y → y x

caseV-yes : (p : hProp ℓ) (f : ⟨ p ⟩ → V𝔅 ℓ) (g : ¬ ⟨ p ⟩ → V𝔅 ℓ) (x : ⟨ p ⟩)
          → caseV p f g ≡ f x
caseV-yes p f g x = glue-β _ _ _ (inl x)

caseV-no : (p : hProp ℓ) (f : ⟨ p ⟩ → V𝔅 ℓ) (g : ¬ ⟨ p ⟩ → V𝔅 ℓ) (y : ¬ ⟨ p ⟩)
         → caseV p f g ≡ g y
caseV-no p f g y = glue-β _ _ _ (inr y)

------------------------------------------------------------------------
-- Everything below uses exactly one hypothesis: propositional resizing
-- from level ℓ+1 to ℓ (Bedrock's `Resizing (ℓ-suc ℓ) ℓ`).  No LEM, no choice.

module WithResizing {ℓ : Level}
  (rsz : (Q : hProp (ℓ-suc ℓ)) → Σ[ R ∈ hProp ℓ ] (⟨ Q ⟩ ≃ ⟨ R ⟩)) where

  -- (4) Null propositions at level ℓ+1 are ¬¬-stable (null = classical).
  null→stable : (Q : hProp (ℓ-suc ℓ)) → isNull ℓ Q → ¬¬ ⟨ Q ⟩ → ⟨ Q ⟩
  null→stable Q n nnq = n R (λ nr → nnq λ q → nr (equivFun e q)) (invEq e)
    where R = fst (rsz Q) ; e = snd (rsz Q)

  -- (5) The ¬¬-existential is the sheaf existential.
  ¬¬→∥∥ᶜ : {X : Type (ℓ-suc ℓ)} → ¬¬ X → ∥ X ∥ᶜ[ ℓ ]
  ¬¬→∥∥ᶜ {X} nnx = denseᶜ R (λ nr → nnx λ x → nr (equivFun e ∣ x ∣₁))
                      λ r → PT.rec squashᶜ ∣_∣ᶜ (invEq e r)
    where R = fst (rsz (∥ X ∥₁ , PT.isPropPropTrunc))
          e = snd (rsz (∥ X ∥₁ , PT.isPropPropTrunc))

  -- (6) ¬¬-extensionality of presentations: the constructor seteq in its
  --     classical (¬¬) form, which Agda's positivity checker would reject.
  seteq¬¬ : (X Y : Type ℓ) (ix : X → V𝔅 ℓ) (iy : Y → V𝔅 ℓ)
          → ((a : X) → ¬¬ fiber iy (ix a)) → ((b : Y) → ¬¬ fiber ix (iy b))
          → sett X ix ≡ sett Y iy
  seteq¬¬ X Y ix iy f g = seteq X Y ix iy (λ a → ¬¬→∥∥ᶜ (f a)) (λ b → ¬¬→∥∥ᶜ (g b))

  -- (7) Equality in V𝔅 is ¬¬-stable (V𝔅 is ¬¬-separated).
  separated : (x y : V𝔅 ℓ) → ¬¬ (x ≡ y) → x ≡ y
  separated x y nn = sep R (λ nr → nn λ q → nr (equivFun e q)) x y (invEq e)
    where R = fst (rsz ((x ≡ y) , trunc x y))
          e = snd (rsz ((x ≡ y) , trunc x y))

  -- (8) Description: a ¬¬-unique element of V𝔅 is an actual element.
  extract : (φ : V𝔅 ℓ → hProp (ℓ-suc ℓ)) → (∀ x → isNull ℓ (φ x))
          → (∀ x y → ⟨ φ x ⟩ → ⟨ φ y ⟩ → x ≡ y)
          → ¬¬ (Σ[ x ∈ V𝔅 ℓ ] ⟨ φ x ⟩) → Σ[ x ∈ V𝔅 ℓ ] ⟨ φ x ⟩
  extract φ nφ uniq nn = x₀ , nφ x₀ R dR λ r → subst (λ s → ⟨ φ s ⟩) (sym (glue-β R dR pick r)) (snd (invEq e r))
    where
      D : hProp (ℓ-suc ℓ)
      D = (Σ[ x ∈ V𝔅 ℓ ] ⟨ φ x ⟩) ,
          λ (x , p) (y , q) → Σ≡Prop (λ z → isProp⟨⟩ (φ z)) (uniq x y p q)
      R = fst (rsz D) ; e = snd (rsz D)
      dR : ¬¬ ⟨ R ⟩
      dR nr = nn λ s → nr (equivFun e s)
      pick : ⟨ R ⟩ → V𝔅 ℓ
      pick r = fst (invEq e r)
      x₀ = glue R dR pick

  -- (9) Least element along any well-founded relation, as data, provided
  --     minimal elements are unique (e.g. by trichotomy, proved classically
  --     inside 𝔅).  This is the LEM-free replacement for Bedrock's hostLeastOf.
  module Least (_<_ : V𝔅 ℓ → V𝔅 ℓ → Type (ℓ-suc ℓ)) (wf : WellFounded _<_)
               (S : V𝔅 ℓ → hProp (ℓ-suc ℓ)) (nS : ∀ x → isNull ℓ (S x)) where

    Minimal : V𝔅 ℓ → hProp (ℓ-suc ℓ)
    Minimal x = (⟨ S x ⟩ × (∀ y → y < x → ¬ ⟨ S y ⟩)) ,
                isProp× (isProp⟨⟩ (S x)) (isPropΠ2 λ _ _ → isPropΠ λ _ → ⊥.isProp⊥)

    nullMinimal : ∀ x → isNull ℓ (Minimal x)
    nullMinimal x P d f =
      nS x P d (λ p → fst (f p)) ,
      λ y y<x sy → d λ p → snd (f p) y y<x sy

    -- constructive: from ¬¬∃S get ¬¬∃ minimal, by well-founded induction
    ¬¬minimal : ¬¬ (Σ[ x ∈ V𝔅 ℓ ] ⟨ S x ⟩) → ¬¬ (Σ[ x ∈ V𝔅 ℓ ] ⟨ Minimal x ⟩)
    ¬¬minimal nnS noMin = nnS λ (x , sx) → noS x (wf x) sx
      where
        noS : ∀ x → Acc _<_ x → ¬ ⟨ S x ⟩
        noS x (acc r) sx = noMin (x , sx , λ y y<x sy → noS y (r y y<x) sy)

    least : (∀ x y → ⟨ Minimal x ⟩ → ⟨ Minimal y ⟩ → x ≡ y)
          → ¬¬ (Σ[ x ∈ V𝔅 ℓ ] ⟨ S x ⟩) → Σ[ x ∈ V𝔅 ℓ ] ⟨ Minimal x ⟩
    least uniq nn = extract Minimal nullMinimal uniq (¬¬minimal nn)
