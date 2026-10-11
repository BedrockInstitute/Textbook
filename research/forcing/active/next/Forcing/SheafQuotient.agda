{-# OPTIONS --cubical --safe --guardedness #-}

module Forcing.SheafQuotient where

open import Base.Prelude
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isSheaf; isSheafFrom; glueSheaf; glueSheaf-β; sepSheaf
        ; hProp♯; ⟨_⟩♯; isSetHProp♯; hProp♯≡; isSheafHProp♯
        ; ∥_∥♯[_]; ∣_∣♯; squash♯; irrefutable♯; Ω♯⁺ )
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv )

infixl 25 _/♯_

data _/♯_ {ℓa ℓ₀ ℓr} (A : Type ℓa) (R : A → A → hProp♯ ℓ₀ ℓr)
  : Type (ℓ-max ℓa (ℓ-max (ℓ-suc ℓ₀) ℓr)) where
  [_]    : A → A /♯ R
  eq/    : (a b : A) → ⟨ R a b ⟩♯ → [ a ] ≡ [ b ]
  glue   : (P : hProp ℓ₀) → isIrrefutable P → (⟨ P ⟩ → A /♯ R) → A /♯ R
  glue-β : (P : hProp ℓ₀) (d : isIrrefutable P) (h : ⟨ P ⟩ → A /♯ R) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ₀) → isIrrefutable P → (x y : A /♯ R) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  squash : isSet (A /♯ R)

record isEquivRel♯ {ℓa ℓ₀ ℓr} {A : Type ℓa} (R : A → A → hProp♯ ℓ₀ ℓr)
  : Type (ℓ-max ℓa (ℓ-max ℓ₀ ℓr)) where
  field
    refl♯  : (a : A) → ⟨ R a a ⟩♯
    sym♯   : {a b : A} → ⟨ R a b ⟩♯ → ⟨ R b a ⟩♯
    trans♯ : {a b c : A} → ⟨ R a b ⟩♯ → ⟨ R b c ⟩♯ → ⟨ R a c ⟩♯

module _ {ℓa ℓ₀ ℓr : Level} {A : Type ℓa} {R : A → A → hProp♯ ℓ₀ ℓr} where

  private
    A/R : Type (ℓ-max ℓa (ℓ-max (ℓ-suc ℓ₀) ℓr))
    A/R = _/♯_ {ℓa} {ℓ₀} {ℓr} A R
    cls : A → A/R
    cls = [_]

  isSheaf/♯ : isSheaf ℓ₀ A/R
  isSheaf/♯ = isSheafFrom glue glue-β sep

  module _ {ℓy} {Y : Type ℓy} (setY : isSet Y) (sY : isSheaf ℓ₀ Y)
           (f : A → Y) (f-eq : (a b : A) → ⟨ R a b ⟩♯ → f a ≡ f b) where

    rec/♯ : A/R → Y
    rec/♯ [ a ] = f a
    rec/♯ (eq/ a b r i) = f-eq a b r i
    rec/♯ (glue P d h) = glueSheaf sY P d (λ p → rec/♯ (h p))
    rec/♯ (glue-β P d h p i) = glueSheaf-β sY P d (λ p → rec/♯ (h p)) p i
    rec/♯ (sep P d x y k i) = sepSheaf sY P d (rec/♯ x) (rec/♯ y) (λ p j → rec/♯ (k p j)) i
    rec/♯ (squash x y p q i j) = setY (rec/♯ x) (rec/♯ y) (cong rec/♯ p) (cong rec/♯ q) i j

  elimProp/♯ : ∀ {ℓz} {Z : A/R → Type ℓz} → ((x : A/R) → isProp (Z x))
             → ((a : A) → Z [ a ])
             → ((P : hProp ℓ₀) (d : isIrrefutable P) (h : ⟨ P ⟩ → A/R)
                → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
             → (x : A/R) → Z x
  elimProp/♯ pZ b g [ a ] = b a
  elimProp/♯ {Z = Z} pZ b g (eq/ a c r i) =
    isProp→PathP (λ i → pZ (eq/ a c r i)) (b a) (b c) i
  elimProp/♯ pZ b g (glue P d h) = g P d h (λ p → elimProp/♯ pZ b g (h p))
  elimProp/♯ pZ b g (glue-β P d h p i) =
    isProp→PathP (λ i → pZ (glue-β P d h p i))
      (g P d h (λ p → elimProp/♯ pZ b g (h p))) (elimProp/♯ pZ b g (h p)) i
  elimProp/♯ pZ b g (sep P d x y k i) =
    isProp→PathP (λ i → pZ (sep P d x y k i)) (elimProp/♯ pZ b g x) (elimProp/♯ pZ b g y) i
  elimProp/♯ pZ b g (squash x y p q i j) =
    isProp→SquareP (λ i j → pZ (squash x y p q i j))
      (λ _ → elimProp/♯ pZ b g x) (λ _ → elimProp/♯ pZ b g y)
      (cong (elimProp/♯ pZ b g) p) (cong (elimProp/♯ pZ b g) q) i j

  elimNull/♯ : ∀ {ℓz} {Z : A/R → Type ℓz} → ((x : A/R) → isProp (Z x))
             → ((x : A/R) (P : hProp ℓ₀) → isIrrefutable P → (⟨ P ⟩ → Z x) → Z x)
             → ((a : A) → Z [ a ]) → (x : A/R) → Z x
  elimNull/♯ {Z = Z} pZ nZ b = elimProp/♯ pZ b λ P d h ih →
    nZ (glue P d h) P d λ p → subst Z (sym (glue-β P d h p)) (ih p)

  []-surjective : (x : A/R) → ∥ Σ[ a ∶ A ] ([ a ] ≡ x) ∥♯[ ℓ₀ ]
  []-surjective = elimNull/♯ (λ _ → squash♯) (λ _ → irrefutable♯) λ a → ∣ a , refl ∣♯

  module Universal {ℓy} {Y : Type ℓy} (setY : isSet Y) (sY : isSheaf ℓ₀ Y) where

    Compatible : Type (ℓ-max (ℓ-max ℓa ℓy) (ℓ-max ℓ₀ ℓr))
    Compatible = Σ[ f ∶ (A → Y) ] ((a b : A) → ⟨ R a b ⟩♯ → f a ≡ f b)

    opaque
      universal : (A/R → Y) ≃ Compatible
      universal = isoToEquiv (iso to from (λ _ → refl) ret)
        where
        to : (A/R → Y) → Compatible
        to g = (λ a → g [ a ]) , λ a b r → cong g (eq/ a b r)
        from : Compatible → A/R → Y
        from (f , e) = rec/♯ setY sY f e
        ret : (g : A/R → Y) → from (to g) ≡ g
        ret g = funExt (elimNull/♯ (λ _ → setY _ _) (λ x P d k → sepSheaf sY P d _ _ k) λ _ → refl)

      universal-β : (c : Compatible) (a : A) → invEq universal c [ a ] ≡ c .fst a
      universal-β c a = refl

  module Effective (E : isEquivRel♯ {ℓa} {ℓ₀} {ℓr} R) where
    open isEquivRel♯ E

    opaque
      private
        Rˡ : A → A/R → hProp♯ ℓ₀ ℓr
        Rˡ a = rec/♯ (isSetHProp♯ ℓ₀ ℓr) (isSheafHProp♯ {ℓ₀} {ℓr}) (R a)
          λ b c r → hProp♯≡ {ℓ₀} {ℓr} (λ x → trans♯ x r) (λ y → trans♯ y (sym♯ r))

      effective : {a b : A} → cls a ≡ cls b → ⟨ R a b ⟩♯
      effective {a} q = subst (λ x → ⟨ Rˡ a x ⟩♯) q (refl♯ a)

      effective≃ : (a b : A) → (cls a ≡ cls b) ≃ ⟨ R a b ⟩♯
      effective≃ a b = propBiimpl→Equiv (squash _ _) (R a b .fst .snd) effective (eq/ a b)

module AtΩ♯⁺ {ℓ : Level} (A : Type (ℓ-suc ℓ)) (R : A → A → Ω♯⁺ ℓ)
  (E : isEquivRel♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} R) where

  Q : Type (ℓ-suc ℓ)
  Q = _/♯_ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} A R

  sheafQ : isSheaf ℓ Q
  sheafQ = isSheaf/♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = R}

  open Effective {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = R} E public using ( effective≃ )
