{-# OPTIONS --cubical --safe --guardedness #-}
module Base.Sheaf where

open import Base.Prelude
open import Base.Null

open import Cubical.Foundations.Prelude using ( isProp→PathP; fromPathP; substRefl )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ2 )
open import Cubical.Foundations.Equiv
  using ( isEquiv; isPropIsEquiv; invIsEq; secIsEq; retIsEq; invEquiv )
open import Cubical.Foundations.Isomorphism using ( isoToIsEquiv )
open import Cubical.Foundations.Univalence using ( ua )

------------------------------------------------------------------------
-- Sheaves: types in which every family indexed by a small dense
-- proposition has exactly one glued value.

isSheaf : ∀ {ℓ} (ℓ₀ : Level) → Type ℓ → Type (ℓ-max ℓ (ℓ-suc ℓ₀))
isSheaf ℓ₀ Y = (P : hProp ℓ₀) → isDense P → isEquiv (λ (y : Y) (_ : ⟨ P ⟩) → y)

isPropIsSheaf : ∀ {ℓ} (ℓ₀ : Level) (Y : Type ℓ) → isProp (isSheaf ℓ₀ Y)
isPropIsSheaf ℓ₀ Y = isPropΠ2 λ _ _ → isPropIsEquiv _

module _ {ℓ ℓ₀ : Level} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) where

  glueSheaf : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → Y) → Y
  glueSheaf P d = invIsEq (s P d)

  glueSheaf-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Y) (p : ⟨ P ⟩)
              → glueSheaf P d h ≡ h p
  glueSheaf-β P d h p i = secIsEq (s P d) h i p

  sepSheaf : (P : hProp ℓ₀) → isDense P → (a b : Y) → (⟨ P ⟩ → a ≡ b) → a ≡ b
  sepSheaf P d a b k =
    sym (retIsEq (s P d) a) ∙ cong (invIsEq (s P d)) (funExt k) ∙ retIsEq (s P d) b

-- Sheaves are closed under Π.
isSheafΠ : ∀ {ℓ ℓ'} {ℓ₀ : Level} {A : Type ℓ'} {B : A → Type ℓ}
         → ((a : A) → isSheaf ℓ₀ (B a)) → isSheaf ℓ₀ ((a : A) → B a)
isSheafΠ {B = B} s P d = isoToIsEquiv (iso (λ f _ → f) inv sec ret)
  where
  inv : (⟨ P ⟩ → (a : _) → B a) → (a : _) → B a
  inv h a = glueSheaf (s a) P d (λ p → h p a)
  sec : (h : ⟨ P ⟩ → (a : _) → B a) → (λ _ → inv h) ≡ h
  sec h = funExt λ p → funExt λ a → glueSheaf-β (s a) P d (λ p → h p a) p
  ret : (f : (a : _) → B a) → inv (λ _ → f) ≡ f
  ret f = funExt λ a → retIsEq (s a P d) (f a)

-- A proposition is a sheaf exactly when it is null.
null→isSheaf : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isNull ℓ₀ Q → isSheaf ℓ₀ ⟨ Q ⟩
null→isSheaf Q n P d = isoToIsEquiv (iso (λ q _ → q) (n P d)
  (λ h → funExt λ _ → ⟨ Q ⟩isProp _ _) (λ _ → ⟨ Q ⟩isProp _ _))

isSheaf→null : ∀ {ℓ} {ℓ₀ : Level} (Q : hProp ℓ) → isSheaf ℓ₀ ⟨ Q ⟩ → isNull ℓ₀ Q
isSheaf→null Q s = glueSheaf s

------------------------------------------------------------------------
-- The universe of sheaves.  Its carriers live at ℓ-max ℓ₀ ℓ, so that a
-- Π over a small dense proposition stays inside it.

𝔅 : (ℓ₀ ℓ : Level) → Type (ℓ-max (ℓ-suc ℓ₀) (ℓ-suc ℓ))
𝔅 ℓ₀ ℓ = Σ[ Y ∶ Type (ℓ-max ℓ₀ ℓ) ] isSheaf ℓ₀ Y

module _ (ℓ₀ ℓ : Level) where

  private
    collapse : (P : hProp ℓ₀) (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) (p : ⟨ P ⟩)
             → ((q : ⟨ P ⟩) → F q .fst) ≃ F p .fst
    collapse P F p = isoToEquiv (iso (λ k → k p)
      (λ y q → subst (λ r → F r .fst) (⟨ P ⟩isProp p q) y)
      (λ y → cong (λ e → subst (λ r → F r .fst) e y) (isProp→isSet ⟨ P ⟩isProp p p _ refl)
             ∙ substRefl {B = λ r → F r .fst} y)
      (λ k → funExt λ q → fromPathP (cong k (⟨ P ⟩isProp p q))))

  glue𝔅 : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → 𝔅 ℓ₀ ℓ
  glue𝔅 P d F = ((p : ⟨ P ⟩) → F p .fst) , isSheafΠ (λ p → F p .snd)

  -- The universe of sheaves is itself a sheaf (by univalence).
  isSheaf𝔅 : isSheaf ℓ₀ (𝔅 ℓ₀ ℓ)
  isSheaf𝔅 P d = isoToIsEquiv (iso (λ Y _ → Y) (glue𝔅 P d) sec ret)
    where
    sec : (F : ⟨ P ⟩ → 𝔅 ℓ₀ ℓ) → (λ _ → glue𝔅 P d F) ≡ F
    sec F = funExt λ p → Σ≡Prop (isPropIsSheaf ℓ₀) (ua (collapse P F p))
    ret : (Y : 𝔅 ℓ₀ ℓ) → glue𝔅 P d (λ _ → Y) ≡ Y
    ret (Y , sY) = Σ≡Prop (isPropIsSheaf ℓ₀) (ua (invEquiv ((λ y _ → y) , sY P d)))

------------------------------------------------------------------------
-- Sheafification of a type, truncated to a set.

data ♯[_] {ℓ} (ℓ₀ : Level) (X : Type ℓ) : Type (ℓ-max ℓ (ℓ-suc ℓ₀)) where
  η      : X → ♯[ ℓ₀ ] X
  glue   : (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → ♯[ ℓ₀ ] X) → ♯[ ℓ₀ ] X
  glue-β : (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → ♯[ ℓ₀ ] X) (p : ⟨ P ⟩)
         → glue P d h ≡ h p
  sep    : (P : hProp ℓ₀) → isDense P → (x y : ♯[ ℓ₀ ] X) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (♯[ ℓ₀ ] X)

module _ {ℓ} {ℓ₀ : Level} {X : Type ℓ} where

  isSheaf♯ : isSheaf ℓ₀ (♯[ ℓ₀ ] X)
  isSheaf♯ P d = isoToIsEquiv (iso (λ x _ → x) (glue P d)
    (λ h → funExt λ p → glue-β P d h p)
    (λ x → sep P d (glue P d (λ _ → x)) x (glue-β P d (λ _ → x))))

  -- Universal property: maps into a sheaf set extend along η.
  module _ {ℓ'} {Y : Type ℓ'} (setY : isSet Y) (sY : isSheaf ℓ₀ Y) (f : X → Y) where

    ext♯ : ♯[ ℓ₀ ] X → Y
    ext♯ (η x) = f x
    ext♯ (glue P d h) = glueSheaf sY P d (λ p → ext♯ (h p))
    ext♯ (glue-β P d h p i) = glueSheaf-β sY P d (λ p → ext♯ (h p)) p i
    ext♯ (sep P d x y k i) = sepSheaf sY P d (ext♯ x) (ext♯ y) (λ p j → ext♯ (k p j)) i
    ext♯ (trunc x y p q i j) = setY (ext♯ x) (ext♯ y) (cong ext♯ p) (cong ext♯ q) i j

------------------------------------------------------------------------
-- Classical case distinction into any sheaf.  No axiom is needed:
-- ⟨ P ⟩ ⊎ (¬ P) is always a dense proposition.

module _ {ℓ₀ : Level} (P : hProp ℓ₀) where

  decProp : hProp ℓ₀
  decProp = (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩) , isProp⊎′
    where
    isProp⊎′ : isProp (⟨ P ⟩ ⊎ ⟨ ¬ P ⟩)
    isProp⊎′ (inl x) (inl y) = cong inl (⟨ P ⟩isProp x y)
    isProp⊎′ (inl x) (inr ny) = ⊥₀-rec (ny x)
    isProp⊎′ (inr nx) (inl y) = ⊥₀-rec (nx y)
    isProp⊎′ (inr nx) (inr ny) = cong inr (⟨ ¬ P ⟩isProp nx ny)

  denseDec : isDense decProp
  denseDec k = k (inr λ x → k (inl x))

  module _ {ℓ} {Y : Type ℓ} (s : isSheaf ℓ₀ Y) (f : ⟨ P ⟩ → Y) (g : ⟨ ¬ P ⟩ → Y) where

    caseSheaf : Y
    caseSheaf = glueSheaf s decProp denseDec (⊎-rec f g)

    caseSheaf-yes : (x : ⟨ P ⟩) → caseSheaf ≡ f x
    caseSheaf-yes x = glueSheaf-β s decProp denseDec (⊎-rec f g) (inl x)

    caseSheaf-no : (y : ⟨ ¬ P ⟩) → caseSheaf ≡ g y
    caseSheaf-no y = glueSheaf-β s decProp denseDec (⊎-rec f g) (inr y)
