{-# OPTIONS --cubical --safe --guardedness #-}
-- W0 probe: sheafified accessibility and strict well-orders in the batch-1
-- vocabulary, with the least element obtained by internal case analysis and
-- definite description (no host LEM).
module _w0.WellFoundedSheaf where

open import Base.Prelude
open import Base.Impredicativity using ( Resizing )
open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf
        ; ∥_∥♯[_]; ∣_∣♯; rec♯; ∥_∥♯ₚ[_]; isNull∥∥♯; null∧; null¬; nullΠ )
open import Base.InternalClassical using ( module Classical )

open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.HLevels using ( isPropΠ2 )

private variable ℓa ℓr ℓy ℓz : Level

------------------------------------------------------------------------
-- Sheafified accessibility.

module Sheafified {A : Type ℓa} (_<_ : A → A → Type ℓr) (ℓ₀ : Level) where

  data Acc♯ : A → Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀)) where
    acc    : {x : A} → ((y : A) → y < x → Acc♯ y) → Acc♯ x
    glue   : {x : A} (P : hProp ℓ₀) → isDense P → (⟨ P ⟩ → Acc♯ x) → Acc♯ x
    glue-β : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x) (p : ⟨ P ⟩)
           → glue P d h ≡ h p
    sep    : {x : A} (P : hProp ℓ₀) → isDense P → (a b : Acc♯ x) → (⟨ P ⟩ → a ≡ b) → a ≡ b
    trunc  : {x : A} → isSet (Acc♯ x)

  WellFounded♯ : Type (ℓ-max (ℓ-max ℓa ℓr) (ℓ-suc ℓ₀))
  WellFounded♯ = (x : A) → Acc♯ x

  -- Structural recursion into a family of sheaf sets.
  module Rec {Y : A → Type ℓy} (setY : (x : A) → isSet (Y x)) (sY : (x : A) → isSheaf ℓ₀ (Y x))
             (step : (x : A) → ((y : A) → y < x → Y y) → Y x) where

    rec : {x : A} → Acc♯ x → Y x
    rec {x} (acc f) = step x (λ y r → rec (f y r))
    rec {x} (glue P d h) = glueSheaf (sY x) P d (λ p → rec (h p))
    rec {x} (glue-β P d h p i) = glueSheaf-β (sY x) P d (λ p → rec (h p)) p i
    rec {x} (sep P d a b k i) = sepSheaf (sY x) P d (rec a) (rec b) (λ p j → rec (k p j)) i
    rec {x} (trunc a b p q i j) = setY x (rec a) (rec b) (cong rec p) (cong rec q) i j

  module ElimProp {Z : {x : A} → Acc♯ x → Type ℓz} (pZ : {x : A} (a : Acc♯ x) → isProp (Z a))
    (acc* : {x : A} (f : (y : A) → y < x → Acc♯ y) → ((y : A) (r : y < x) → Z (f y r)) → Z (acc f))
    (glue* : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x)
           → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)) where

    elim : {x : A} (a : Acc♯ x) → Z a
    elim (acc f) = acc* f (λ y r → elim (f y r))
    elim (glue P d h) = glue* P d h (λ p → elim (h p))
    elim (glue-β P d h p i) =
      isProp→PathP (λ i → pZ (glue-β P d h p i)) (glue* P d h (λ p → elim (h p))) (elim (h p)) i
    elim (sep P d a b k i) = isProp→PathP (λ i → pZ (sep P d a b k i)) (elim a) (elim b) i
    elim (trunc a b p q i j) =
      isProp→SquareP (λ i j → pZ (trunc a b p q i j))
        (λ _ → elim a) (λ _ → elim b) (cong elim p) (cong elim q) i j

  isPropAcc♯ : {x : A} → isProp (Acc♯ x)
  isPropAcc♯ a = ElimProp.elim {Z = λ {y} a → (b : Acc♯ y) → a ≡ b}
    (λ a → isPropΠ λ b → trunc a b) accCase glueCase a
    where
    accCase : {x : A} (f : (y : A) → y < x → Acc♯ y)
            → ((y : A) (r : y < x) (b : Acc♯ y) → f y r ≡ b) → (b : Acc♯ x) → acc f ≡ b
    accCase {x} f ihf = go
      where
      go : (b : Acc♯ x) → acc f ≡ b
      go (acc g) = cong acc (funExt λ y → funExt λ r → ihf y r (g y r))
      go (glue P d k) = sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)
      go (glue-β P d k p i) =
        isProp→PathP (λ i → trunc (acc f) (glue-β P d k p i))
          (sep P d (acc f) (glue P d k) λ p → go (k p) ∙ sym (glue-β P d k p)) (go (k p)) i
      go (sep P d a b k i) = isProp→PathP (λ i → trunc (acc f) (sep P d a b k i)) (go a) (go b) i
      go (trunc a b p q i j) =
        isProp→SquareP (λ i j → trunc (acc f) (trunc a b p q i j))
          (λ _ → go a) (λ _ → go b) (cong go p) (cong go q) i j
    glueCase : {x : A} (P : hProp ℓ₀) (d : isDense P) (h : ⟨ P ⟩ → Acc♯ x)
             → ((p : ⟨ P ⟩) (b : Acc♯ x) → h p ≡ b) → (b : Acc♯ x) → glue P d h ≡ b
    glueCase P d h ih b = sep P d (glue P d h) b λ p → glue-β P d h p ∙ ih p b

  -- Induction into null propositions.
  induction : (wf : WellFounded♯) (Z : A → hProp ℓz) → ((x : A) → isNull ℓ₀ (Z x))
            → ((x : A) → ((y : A) → y < x → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : A) → ⟨ Z x ⟩
  induction wf Z nZ step x = go (wf x)
    where
    go : {x : A} → Acc♯ x → ⟨ Z x ⟩
    go = ElimProp.elim {Z = λ {x} _ → ⟨ Z x ⟩} (λ {x} _ → ⟨ Z x ⟩isProp)
      (λ {x} f ih → step x ih) (λ {x} P d h ih → nZ x P d ih)

------------------------------------------------------------------------
-- Strict well-orders whose trichotomy holds in the sheaf existential.

data Tri {ℓ₁ ℓ₂ ℓ₃ : Level} (A : Type ℓ₁) (B : Type ℓ₂) (C : Type ℓ₃)
       : Type (ℓ-max ℓ₁ (ℓ-max ℓ₂ ℓ₃)) where
  lt : A → Tri A B C
  eq : B → Tri A B C
  gt : C → Tri A B C

record SWO♯ {ℓc : Level} (ℓ₀ ℓₚ : Level) (A : Type ℓc) : Type (ℓ-max ℓc (ℓ-suc (ℓ-max ℓ₀ ℓₚ))) where
  field
    _<∙_   : A → A → Type ℓₚ
    tri∙   : (a b : A) → ∥ Tri (a <∙ b) (a ≡ b) (b <∙ a) ∥♯[ ℓ₀ ]
    irr∙   : (a : A) → a <∙ a → ⊥₀
    wf∙    : Sheafified.WellFounded♯ _<∙_ ℓ₀

-- The least element, under resizing, for a sheaf carrier and a null property.
module Least {ℓ₁ ℓ₀ : Level} (r : Resizing ℓ₁ ℓ₀) {A : Type ℓ₁}
             (w : SWO♯ ℓ₀ ℓ₁ A) (setA : isSet A) (sA : isSheaf ℓ₀ A) where
  open SWO♯ w
  open Classical r using ( byCases; extract )

  IsLeast : (A → hProp ℓ₁) → A → hProp ℓ₁
  IsLeast P a = (⟨ P a ⟩ × ((b : A) → ⟨ P b ⟩ → b <∙ a → ⊥₀))
              , isProp× ⟨ P a ⟩isProp (isPropΠ2 λ _ _ → isPropΠ λ _ → isProp⊥)

  module _ (P : A → hProp ℓ₁) (nP : (a : A) → isNull ℓ₀ (P a)) where

    nullIsLeast : (a : A) → isNull ℓ₀ (IsLeast P a)
    nullIsLeast a Q d f = nP a Q d (λ q → f q .fst) , λ b pb lt → d λ q → f q .snd b pb lt

    nullPath : (m m' : A) → isNull ℓ₀ ((m ≡ m') , setA m m')
    nullPath m m' Q d f = sepSheaf sA Q d m m' f

    unique : (m m' : A) → ⟨ IsLeast P m ⟩ → ⟨ IsLeast P m' ⟩ → m ≡ m'
    unique m m' (pm , lm) (pm' , lm') =
      rec♯ ((m ≡ m') , setA m m') (nullPath m m') decide (tri∙ m m')
      where
      decide : Tri (m <∙ m') (m ≡ m') (m' <∙ m) → m ≡ m'
      decide (lt m<m') = ⊥₀-rec (lm' m pm m<m')
      decide (eq e)    = e
      decide (gt m'<m) = ⊥₀-rec (lm m' pm' m'<m)

    private
      Goal : hProp (ℓ-max ℓ₁ (ℓ-suc ℓ₀))
      Goal = ∥ Σ[ m ∶ A ] ⟨ IsLeast P m ⟩ ∥♯ₚ[ ℓ₀ ]

      Smaller : A → hProp ℓ₁
      Smaller a = ∥ Σ[ b ∶ A ] ((b <∙ a) × ⟨ P b ⟩) ∥ₚ

      Z : A → hProp (ℓ-max ℓ₁ (ℓ-suc ℓ₀))
      Z a = P a ⇒ Goal

      step : (a : A) → ((b : A) → b <∙ a → ⟨ Z b ⟩) → ⟨ Z a ⟩
      step a ih pa = byCases (Smaller a) Goal (isNull∥∥♯ _)
        (rec₁ (Goal .snd) λ (b , b<a , pb) → ih b b<a pb)
        (λ nsm → ∣ a , pa , (λ b pb b<a → nsm ∣ b , b<a , pb ∣₁) ∣♯)

    leastExists : ∥ Σ[ a ∶ A ] ⟨ P a ⟩ ∥♯[ ℓ₀ ] → ⟨ Goal ⟩
    leastExists = rec♯ Goal (isNull∥∥♯ _) λ (a , pa) →
      Sheafified.induction _<∙_ ℓ₀ wf∙ Z (λ a Q d f p → isNull∥∥♯ _ Q d λ q → f q p) step a pa

    leastOf : ∥ Σ[ a ∶ A ] ⟨ P a ⟩ ∥♯[ ℓ₀ ] → Σ[ m ∶ A ] ⟨ IsLeast P m ⟩
    leastOf t = extract sA (IsLeast P) nullIsLeast unique (leastExists t)
