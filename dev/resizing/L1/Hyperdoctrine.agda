{-# OPTIONS --cubical --safe #-}
-- Layer 1: first-order hyperdoctrines over Bedrock's syntax (FOL.Syntax).
--
-- * Contexts are arities n; arrows are term substitutions Fin n → Term K m.
-- * Each fibre is a Heyting algebra presented by a propositional order;
--   all laws are propositions.  Boolean is an extra property.
-- * Quantifiers exist only along the projections n+1 → n (∃ ⊣ wk ⊣ ∀),
--   with Beck–Chevalley; no arbitrary joins are required.
-- * Levels: constants ℓK, fibre elements ℓP, order ℓ≤, all independent and
--   explicit; nothing ties the fibre level to a carrier.
module L1.Hyperdoctrine where

open import Cubical.Foundations.Prelude hiding (_∧_; _∨_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData using (Fin; zero; suc)
open import Cubical.Data.Sigma using (Σ-syntax; _×_; _,_; fst; snd)
open import Cubical.Data.Unit using (Unit*; tt*)

open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )

private variable
  ℓK ℓP ℓ≤ ℓP' ℓ≤' ℓC : Level
  n m k : ℕ

------------------------------------------------------------------------
-- Substitutions (the base category).

module _ {K : Type ℓK} where

  Subst : ℕ → ℕ → Type ℓK
  Subst n m = Fin n → Term K m

  infixl 20 _⟨_⟩ₜ
  _⟨_⟩ₜ : Term K n → Subst n m → Term K m
  con c ⟨ σ ⟩ₜ = con c
  var i ⟨ σ ⟩ₜ = σ i

  ids : Subst n n
  ids = var

  infixl 7 _⨾_
  _⨾_ : Subst n m → Subst m k → Subst n k
  (σ ⨾ τ) i = σ i ⟨ τ ⟩ₜ

  wkₜ : Term K n → Term K (suc n)
  wkₜ (con c) = con c
  wkₜ (var i) = var (suc i)

  wk : Subst n (suc n)
  wk i = var (suc i)

  ⇑ : Subst n m → Subst (suc n) (suc m)
  ⇑ σ zero = var zero
  ⇑ σ (suc i) = wkₜ (σ i)

  pair : Term K n → Term K n → Subst 2 n
  pair t u zero = t
  pair t u (suc zero) = u

  -- syntactic facts used by the substitution lemma
  wk-lift : (t : Term K n) (σ : Subst n m) → wkₜ t ⟨ ⇑ σ ⟩ₜ ≡ wkₜ (t ⟨ σ ⟩ₜ)
  wk-lift (con c) σ = refl
  wk-lift (var i) σ = refl

  pair-⨾ : (t u : Term K n) (σ : Subst n m) → pair t u ⨾ σ ≡ pair (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  pair-⨾ t u σ = funExt λ { zero → refl ; (suc zero) → refl }

  -- substitution on formulas
  infixl 20 _⟪_⟫
  _⟪_⟫ : Formula K n → Subst n m → Formula K m
  (t ∈̇ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ∈̇ (u ⟨ σ ⟩ₜ)
  (t ≐ u) ⟪ σ ⟫ = (t ⟨ σ ⟩ₜ) ≐ (u ⟨ σ ⟩ₜ)
  (φ ∧̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∧̇ ψ ⟪ σ ⟫
  (φ ∨̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ∨̇ ψ ⟪ σ ⟫
  (φ ⇒̇ ψ) ⟪ σ ⟫ = φ ⟪ σ ⟫ ⇒̇ ψ ⟪ σ ⟫
  ⊥̇ ⟪ σ ⟫ = ⊥̇
  (∃̇ φ) ⟪ σ ⟫ = ∃̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇ φ) ⟪ σ ⟫ = ∀̇ (φ ⟪ ⇑ σ ⟫)
  (∀̇∈ t φ) ⟪ σ ⟫ = ∀̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)
  (∃̇∈ t φ) ⟪ σ ⟫ = ∃̇∈ (t ⟨ σ ⟩ₜ) (φ ⟪ ⇑ σ ⟫)

------------------------------------------------------------------------
-- The interface.

record Hyperdoctrine (K : Type ℓK) (ℓP ℓ≤ : Level) : Type (ℓ-max ℓK (ℓ-suc (ℓ-max ℓP ℓ≤))) where
  infix  3 _≤_
  infixr 7 _∧_
  infixr 6 _∨_
  infixr 5 _⇒_
  infixl 8 _[_]
  field
    -- fibres: Heyting algebras, presented by a propositional order
    P         : ℕ → Type ℓP
    isSetP    : isSet (P n)
    _≤_       : P n → P n → Type ℓ≤
    isProp≤   : {a b : P n} → isProp (a ≤ b)
    ≤-refl    : {a : P n} → a ≤ a
    ≤-trans   : {a b c : P n} → a ≤ b → b ≤ c → a ≤ c
    ≤-antisym : {a b : P n} → a ≤ b → b ≤ a → a ≡ b
    ⊤ ⊥       : P n
    _∧_ _∨_ _⇒_ : P n → P n → P n
    ⊤-max     : {a : P n} → a ≤ ⊤
    ⊥-min     : {a : P n} → ⊥ ≤ a
    ∧-intro   : {a b c : P n} → c ≤ a → c ≤ b → c ≤ a ∧ b
    ∧-fst     : {a b : P n} → a ∧ b ≤ a
    ∧-snd     : {a b : P n} → a ∧ b ≤ b
    ∨-inl     : {a b : P n} → a ≤ a ∨ b
    ∨-inr     : {a b : P n} → b ≤ a ∨ b
    ∨-elim    : {a b c : P n} → a ≤ c → b ≤ c → a ∨ b ≤ c
    ⇒-intro   : {a b c : P n} → c ∧ a ≤ b → c ≤ a ⇒ b
    ⇒-elim    : {a b : P n} → (a ⇒ b) ∧ a ≤ b

    -- reindexing along substitutions, a functor preserving the structure
    _[_]      : P n → Subst {K = K} n m → P m
    []-mono   : {a b : P n} (σ : Subst n m) → a ≤ b → a [ σ ] ≤ b [ σ ]
    []-id     : (a : P n) → a [ ids ] ≡ a
    []-comp   : (a : P n) (σ : Subst n m) (τ : Subst m k) → a [ σ ] [ τ ] ≡ a [ σ ⨾ τ ]
    []-⊤      : (σ : Subst n m) → ⊤ [ σ ] ≡ ⊤
    []-⊥      : (σ : Subst n m) → ⊥ [ σ ] ≡ ⊥
    []-∧      : (a b : P n) (σ : Subst n m) → (a ∧ b) [ σ ] ≡ a [ σ ] ∧ b [ σ ]
    []-∨      : (a b : P n) (σ : Subst n m) → (a ∨ b) [ σ ] ≡ a [ σ ] ∨ b [ σ ]
    []-⇒      : (a b : P n) (σ : Subst n m) → (a ⇒ b) [ σ ] ≡ a [ σ ] ⇒ b [ σ ]

    -- quantifiers along projections: ∃ ⊣ wk ⊣ ∀, with Beck–Chevalley
    ∃ᴴ ∀ᴴ     : P (suc n) → P n
    ∃-unit    : (a : P (suc n)) → a ≤ ∃ᴴ a [ wk ]
    ∃-elim    : {a : P (suc n)} {b : P n} → a ≤ b [ wk ] → ∃ᴴ a ≤ b
    ∀-counit  : (a : P (suc n)) → ∀ᴴ a [ wk ] ≤ a
    ∀-intro   : {a : P (suc n)} {b : P n} → b [ wk ] ≤ a → b ≤ ∀ᴴ a
    BC-∃      : (a : P (suc n)) (σ : Subst n m) → ∃ᴴ a [ σ ] ≡ ∃ᴴ (a [ ⇑ σ ])
    BC-∀      : (a : P (suc n)) (σ : Subst n m) → ∀ᴴ a [ σ ] ≡ ∀ᴴ (a [ ⇑ σ ])

    -- the language: membership and equality
    mem eq    : P 2

  ¬ᴴ_ : P n → P n
  ¬ᴴ a = a ⇒ ⊥

  isBoolean : Type (ℓ-max ℓP ℓ≤)
  isBoolean = {n : ℕ} (a : P n) → ⊤ ≤ a ∨ ¬ᴴ a

  isPropIsBoolean : isProp isBoolean
  isPropIsBoolean = isPropImplicitΠ λ _ → isPropΠ λ _ → isProp≤

  ----------------------------------------------------------------------
  -- Interpretation of formulas.

  atom : P 2 → Term K n → Term K n → P n
  atom r t u = r [ pair t u ]

  bound : Term K n → P (suc n)
  bound t = atom mem (var zero) (wkₜ t)

  ⟦_⟧ : Formula K n → P n
  ⟦ t ∈̇ u ⟧    = atom mem t u
  ⟦ t ≐ u ⟧    = atom eq t u
  ⟦ φ ∧̇ ψ ⟧    = ⟦ φ ⟧ ∧ ⟦ ψ ⟧
  ⟦ φ ∨̇ ψ ⟧    = ⟦ φ ⟧ ∨ ⟦ ψ ⟧
  ⟦ φ ⇒̇ ψ ⟧    = ⟦ φ ⟧ ⇒ ⟦ ψ ⟧
  ⟦ ⊥̇ ⟧        = ⊥
  ⟦ ∃̇ φ ⟧      = ∃ᴴ ⟦ φ ⟧
  ⟦ ∀̇ φ ⟧      = ∀ᴴ ⟦ φ ⟧
  ⟦ ∀̇∈ t φ ⟧   = ∀ᴴ (bound t ⇒ ⟦ φ ⟧)
  ⟦ ∃̇∈ t φ ⟧   = ∃ᴴ (bound t ∧ ⟦ φ ⟧)

  atom-sub : (r : P 2) (t u : Term K n) (σ : Subst n m)
           → atom r t u [ σ ] ≡ atom r (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  atom-sub r t u σ = []-comp r (pair t u) σ ∙ cong (r [_]) (pair-⨾ t u σ)

  bound-lift : (t : Term K n) (σ : Subst n m) → bound t [ ⇑ σ ] ≡ bound (t ⟨ σ ⟩ₜ)
  bound-lift t σ = atom-sub mem (var zero) (wkₜ t) (⇑ σ)
                 ∙ cong (atom mem (var zero)) (wk-lift t σ)

  -- The substitution lemma, valid in every hyperdoctrine.
  sub-lemma : (φ : Formula K n) (σ : Subst n m) → ⟦ φ ⟪ σ ⟫ ⟧ ≡ ⟦ φ ⟧ [ σ ]
  sub-lemma (t ∈̇ u) σ = sym (atom-sub mem t u σ)
  sub-lemma (t ≐ u) σ = sym (atom-sub eq t u σ)
  sub-lemma (φ ∧̇ ψ) σ = cong₂ _∧_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∧ _ _ σ)
  sub-lemma (φ ∨̇ ψ) σ = cong₂ _∨_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∨ _ _ σ)
  sub-lemma (φ ⇒̇ ψ) σ = cong₂ _⇒_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-⇒ _ _ σ)
  sub-lemma ⊥̇ σ = sym ([]-⊥ σ)
  sub-lemma (∃̇ φ) σ = cong ∃ᴴ (sub-lemma φ (⇑ σ)) ∙ sym (BC-∃ _ σ)
  sub-lemma (∀̇ φ) σ = cong ∀ᴴ (sub-lemma φ (⇑ σ)) ∙ sym (BC-∀ _ σ)
  sub-lemma (∀̇∈ t φ) σ =
    cong ∀ᴴ (cong₂ _⇒_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-⇒ _ _ (⇑ σ)))
    ∙ sym (BC-∀ _ σ)
  sub-lemma (∃̇∈ t φ) σ =
    cong ∃ᴴ (cong₂ _∧_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-∧ _ _ (⇑ σ)))
    ∙ sym (BC-∃ _ σ)

  ----------------------------------------------------------------------
  -- Definability tracking: a predicate together with a formula denoting it.
  -- Closed under the connectives, the quantifiers and reindexing.

  Definable : P n → Type (ℓ-max ℓK ℓP)
  Definable {n} a = Σ[ φ ∈ Formula K n ] ⟦ φ ⟧ ≡ a

  module Def where
    mem-at : (t u : Term K n) → Definable (atom mem t u)
    mem-at t u = (t ∈̇ u) , refl

    eq-at : (t u : Term K n) → Definable (atom eq t u)
    eq-at t u = (t ≐ u) , refl

    false : Definable {n} ⊥
    false = ⊥̇ , refl

    and : {a b : P n} → Definable a → Definable b → Definable (a ∧ b)
    and (φ , e) (ψ , f) = (φ ∧̇ ψ) , cong₂ _∧_ e f

    or : {a b : P n} → Definable a → Definable b → Definable (a ∨ b)
    or (φ , e) (ψ , f) = (φ ∨̇ ψ) , cong₂ _∨_ e f

    imp : {a b : P n} → Definable a → Definable b → Definable (a ⇒ b)
    imp (φ , e) (ψ , f) = (φ ⇒̇ ψ) , cong₂ _⇒_ e f

    exists : {a : P (suc n)} → Definable a → Definable (∃ᴴ a)
    exists (φ , e) = (∃̇ φ) , cong ∃ᴴ e

    every : {a : P (suc n)} → Definable a → Definable (∀ᴴ a)
    every (φ , e) = (∀̇ φ) , cong ∀ᴴ e

    reindex : {a : P n} → Definable a → (σ : Subst n m) → Definable (a [ σ ])
    reindex (φ , e) σ = φ ⟪ σ ⟫ , sub-lemma φ σ ∙ cong (_[ σ ]) e

  ----------------------------------------------------------------------
  -- Algebra in the fibres: Frobenius, distributivity, and in the Boolean
  -- case ∀ = ¬∃¬.

  ∧-comm : {a b : P n} → a ∧ b ≤ b ∧ a
  ∧-comm = ∧-intro ∧-snd ∧-fst

  ∧-mono : {a b c d : P n} → a ≤ c → b ≤ d → a ∧ b ≤ c ∧ d
  ∧-mono h k = ∧-intro (≤-trans ∧-fst h) (≤-trans ∧-snd k)

  ≡→≤ : {a b : P n} → a ≡ b → a ≤ b
  ≡→≤ {a = a} p = subst (a ≤_) p ≤-refl

  -- from b ≤ a ⇒ c conclude b ∧ a ≤ c
  uncurry≤ : {a b c : P n} → b ≤ a ⇒ c → b ∧ a ≤ c
  uncurry≤ h = ≤-trans (∧-mono h ≤-refl) ⇒-elim

  distrib : {a b c : P n} → c ∧ (a ∨ b) ≤ (c ∧ a) ∨ (c ∧ b)
  distrib = ≤-trans ∧-comm (uncurry≤ (∨-elim
    (⇒-intro (≤-trans ∧-comm ∨-inl)) (⇒-intro (≤-trans ∧-comm ∨-inr))))

  frobenius : (b : P n) (c : P (suc n)) → b ∧ ∃ᴴ c ≤ ∃ᴴ (b [ wk ] ∧ c)
  frobenius b c = ≤-trans ∧-comm (uncurry≤ (∃-elim
    (subst (c ≤_) (sym ([]-⇒ b _ wk))
      (⇒-intro (≤-trans ∧-comm (∃-unit (b [ wk ] ∧ c)))))))

  ¬¬-elim : isBoolean → (a : P n) → ¬ᴴ ¬ᴴ a ≤ a
  ¬¬-elim em a =
    ≤-trans (∧-intro ≤-refl (≤-trans ⊤-max (em a)))
      (≤-trans distrib (∨-elim ∧-snd (≤-trans ⇒-elim ⊥-min)))

  ∀≡¬∃¬ : isBoolean → (a : P (suc n)) → ∀ᴴ a ≡ ¬ᴴ ∃ᴴ (¬ᴴ a)
  ∀≡¬∃¬ em a = ≤-antisym
    (⇒-intro (≤-trans (frobenius (∀ᴴ a) (¬ᴴ a))
      (∃-elim (subst ((∀ᴴ a [ wk ] ∧ ¬ᴴ a) ≤_) (sym ([]-⊥ wk))
        (≤-trans (∧-mono (∀-counit a) ≤-refl) (≤-trans ∧-comm ⇒-elim))))))
    (∀-intro (≤-trans (≡→≤ ([]-⇒ (∃ᴴ (¬ᴴ a)) ⊥ wk ∙ cong (∃ᴴ (¬ᴴ a) [ wk ] ⇒_) ([]-⊥ wk)))
      (≤-trans (⇒-intro (≤-trans (∧-mono ≤-refl (∃-unit (¬ᴴ a))) ⇒-elim)) (¬¬-elim em a))))

------------------------------------------------------------------------
-- Morphisms and the general preservation theorem.
--
-- A morphism preserves reindexing, the propositional structure and the
-- atoms, but not necessarily the quantifiers.  For a class of formulas, it
-- preserves the denotation as soon as it commutes with the quantifiers that
-- occur in the class.  Bedrock's abs₀, SatTransfer, K5.Truth and the K13
-- quotient truth lemma are meant to be instances.

FormulaClass : Type ℓK → (ℓC : Level) → Type (ℓ-max ℓK (ℓ-suc ℓC))
FormulaClass K ℓC = {n : ℕ} → Formula K n → Type ℓC

record Morphism {K : Type ℓK} (H₁ : Hyperdoctrine K ℓP ℓ≤) (H₂ : Hyperdoctrine K ℓP' ℓ≤')
  : Type (ℓ-max ℓK (ℓ-max ℓP ℓP')) where
  private
    module H₁ = Hyperdoctrine H₁
    module H₂ = Hyperdoctrine H₂
  field
    f    : H₁.P n → H₂.P n
    f-[] : (a : H₁.P n) (σ : Subst n m) → f (a H₁.[ σ ]) ≡ f a H₂.[ σ ]
    f-⊤  : f {n} H₁.⊤ ≡ H₂.⊤
    f-⊥  : f {n} H₁.⊥ ≡ H₂.⊥
    f-∧  : (a b : H₁.P n) → f (a H₁.∧ b) ≡ f a H₂.∧ f b
    f-∨  : (a b : H₁.P n) → f (a H₁.∨ b) ≡ f a H₂.∨ f b
    f-⇒  : (a b : H₁.P n) → f (a H₁.⇒ b) ≡ f a H₂.⇒ f b
    f-mem : f H₁.mem ≡ H₂.mem
    f-eq  : f H₁.eq ≡ H₂.eq

  f-atom : (r : H₁.P 2) (t u : Term K n) → f (H₁.atom r t u) ≡ H₂.atom (f r) t u
  f-atom r t u = f-[] r (pair t u)

  f-bound : (t : Term K n) → f (H₁.bound t) ≡ H₂.bound t
  f-bound t = f-atom H₁.mem (var zero) (wkₜ t) ∙ cong (λ r → H₂.atom r (var zero) (wkₜ t)) f-mem

  -- Commutation with the quantifiers, demanded at each quantifier node.
  Obligation : Formula K n → Type ℓP'
  Obligation (t ∈̇ u)   = Unit*
  Obligation (t ≐ u)   = Unit*
  Obligation (φ ∧̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ∨̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ⇒̇ ψ)   = Obligation φ × Obligation ψ
  Obligation ⊥̇         = Unit*
  Obligation (∃̇ φ)     = Obligation φ × (f (H₁.∃ᴴ H₁.⟦ φ ⟧) ≡ H₂.∃ᴴ (f H₁.⟦ φ ⟧))
  Obligation (∀̇ φ)     = Obligation φ × (f (H₁.∀ᴴ H₁.⟦ φ ⟧) ≡ H₂.∀ᴴ (f H₁.⟦ φ ⟧))
  Obligation (∀̇∈ t φ)  = Obligation φ ×
    (f (H₁.∀ᴴ (H₁.bound t H₁.⇒ H₁.⟦ φ ⟧)) ≡ H₂.∀ᴴ (f (H₁.bound t H₁.⇒ H₁.⟦ φ ⟧)))
  Obligation (∃̇∈ t φ)  = Obligation φ ×
    (f (H₁.∃ᴴ (H₁.bound t H₁.∧ H₁.⟦ φ ⟧)) ≡ H₂.∃ᴴ (f (H₁.bound t H₁.∧ H₁.⟦ φ ⟧)))

  preserve : (φ : Formula K n) → Obligation φ → f H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
  preserve (t ∈̇ u) _ = f-atom H₁.mem t u ∙ cong (λ r → H₂.atom r t u) f-mem
  preserve (t ≐ u) _ = f-atom H₁.eq t u ∙ cong (λ r → H₂.atom r t u) f-eq
  preserve (φ ∧̇ ψ) (o , p) = f-∧ _ _ ∙ cong₂ H₂._∧_ (preserve φ o) (preserve ψ p)
  preserve (φ ∨̇ ψ) (o , p) = f-∨ _ _ ∙ cong₂ H₂._∨_ (preserve φ o) (preserve ψ p)
  preserve (φ ⇒̇ ψ) (o , p) = f-⇒ _ _ ∙ cong₂ H₂._⇒_ (preserve φ o) (preserve ψ p)
  preserve ⊥̇ _ = f-⊥
  preserve (∃̇ φ) (o , q) = q ∙ cong H₂.∃ᴴ (preserve φ o)
  preserve (∀̇ φ) (o , q) = q ∙ cong H₂.∀ᴴ (preserve φ o)
  preserve (∀̇∈ t φ) (o , q) =
    q ∙ cong H₂.∀ᴴ (f-⇒ _ _ ∙ cong₂ H₂._⇒_ (f-bound t) (preserve φ o))
  preserve (∃̇∈ t φ) (o , q) =
    q ∙ cong H₂.∃ᴴ (f-∧ _ _ ∙ cong₂ H₂._∧_ (f-bound t) (preserve φ o))

  -- The preservation theorem, parameterized by a formula class.
  preservation : (C : FormulaClass K ℓC)
               → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
               → {φ : Formula K n} → C φ → f H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
  preservation C obl {φ = φ} c = preserve φ (obl c)

  -- Definability transfers along a morphism on the class.
  transfer : (C : FormulaClass K ℓC) → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
           → {a : H₁.P n} → ((φ , _) : H₁.Definable a) → C φ → H₂.Definable (f a)
  transfer C obl (φ , e) c = φ , sym (preservation C obl c) ∙ cong f e

  ----------------------------------------------------------------------
  -- One-sided preservation: H₂.⟦ φ ⟧ ≤ f H₁.⟦ φ ⟧ (upward absoluteness).
  -- Positive positions (∧, ∨, ∃, ∃∈) only need a lax commutation with ∃;
  -- the other positions fall back to the exact obligation.

  private
    ∃-mono₂ : {a b : H₂.P (suc n)} → a H₂.≤ b → H₂.∃ᴴ a H₂.≤ H₂.∃ᴴ b
    ∃-mono₂ {b = b} h = H₂.∃-elim (H₂.≤-trans h (H₂.∃-unit b))

    ∧-mono₂ : {a b c d : H₂.P n} → a H₂.≤ c → b H₂.≤ d → a H₂.∧ b H₂.≤ c H₂.∧ d
    ∧-mono₂ h k = H₂.∧-intro (H₂.≤-trans H₂.∧-fst h) (H₂.≤-trans H₂.∧-snd k)

    ∨-mono₂ : {a b c d : H₂.P n} → a H₂.≤ c → b H₂.≤ d → a H₂.∨ b H₂.≤ c H₂.∨ d
    ∨-mono₂ h k = H₂.∨-elim (H₂.≤-trans h H₂.∨-inl) (H₂.≤-trans k H₂.∨-inr)

    ≡→≤ : {a b : H₂.P n} → a ≡ b → a H₂.≤ b
    ≡→≤ {a = a} p = subst (a H₂.≤_) p H₂.≤-refl

  UpObligation : Formula K n → Type (ℓ-max ℓP' ℓ≤')
  UpObligation (t ∈̇ u)  = Unit*
  UpObligation (t ≐ u)  = Unit*
  UpObligation (φ ∧̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ∨̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ⇒̇ ψ)  = Lift {j = ℓ≤'} (Obligation (φ ⇒̇ ψ))
  UpObligation ⊥̇        = Unit*
  UpObligation (∃̇ φ)    = UpObligation φ × (H₂.∃ᴴ (f H₁.⟦ φ ⟧) H₂.≤ f (H₁.∃ᴴ H₁.⟦ φ ⟧))
  UpObligation (∀̇ φ)    = Lift {j = ℓ≤'} (Obligation (∀̇ φ))
  UpObligation (∀̇∈ t φ) = Lift {j = ℓ≤'} (Obligation (∀̇∈ t φ))
  UpObligation (∃̇∈ t φ) = UpObligation φ ×
    (H₂.∃ᴴ (f (H₁.bound t H₁.∧ H₁.⟦ φ ⟧)) H₂.≤ f (H₁.∃ᴴ (H₁.bound t H₁.∧ H₁.⟦ φ ⟧)))

  preserve-up : (φ : Formula K n) → UpObligation φ → H₂.⟦ φ ⟧ H₂.≤ f H₁.⟦ φ ⟧
  preserve-up (t ∈̇ u) _ = ≡→≤ (sym (preserve (t ∈̇ u) tt*))
  preserve-up (t ≐ u) _ = ≡→≤ (sym (preserve (t ≐ u) tt*))
  preserve-up (φ ∧̇ ψ) (o , p) = H₂.≤-trans (∧-mono₂ (preserve-up φ o) (preserve-up ψ p)) (≡→≤ (sym (f-∧ _ _)))
  preserve-up (φ ∨̇ ψ) (o , p) = H₂.≤-trans (∨-mono₂ (preserve-up φ o) (preserve-up ψ p)) (≡→≤ (sym (f-∨ _ _)))
  preserve-up (φ ⇒̇ ψ) (lift o) = ≡→≤ (sym (preserve (φ ⇒̇ ψ) o))
  preserve-up ⊥̇ _ = ≡→≤ (sym f-⊥)
  preserve-up (∃̇ φ) (o , q) = H₂.≤-trans (∃-mono₂ (preserve-up φ o)) q
  preserve-up (∀̇ φ) (lift o) = ≡→≤ (sym (preserve (∀̇ φ) o))
  preserve-up (∀̇∈ t φ) (lift o) = ≡→≤ (sym (preserve (∀̇∈ t φ) o))
  preserve-up (∃̇∈ t φ) (o , q) =
    H₂.≤-trans (∃-mono₂ (H₂.≤-trans (∧-mono₂ (≡→≤ (sym (f-bound t))) (preserve-up φ o))
                                    (≡→≤ (sym (f-∧ _ _))))) q

  -- An exact obligation implies the one-sided one.
  exact→up : (φ : Formula K n) → Obligation φ → UpObligation φ
  exact→up (t ∈̇ u) _ = tt*
  exact→up (t ≐ u) _ = tt*
  exact→up (φ ∧̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ∨̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ⇒̇ ψ) o = lift o
  exact→up ⊥̇ _ = tt*
  exact→up (∃̇ φ) (o , q) = exact→up φ o , ≡→≤ (sym q)
  exact→up (∀̇ φ) o = lift o
  exact→up (∀̇∈ t φ) o = lift o
  exact→up (∃̇∈ t φ) (o , q) = exact→up φ o , ≡→≤ (sym q)

  preservation-up : (C : FormulaClass K ℓC)
                  → ({n : ℕ} {φ : Formula K n} → C φ → UpObligation φ)
                  → {φ : Formula K n} → C φ → H₂.⟦ φ ⟧ H₂.≤ f H₁.⟦ φ ⟧
  preservation-up C obl {φ = φ} c = preserve-up φ (obl c)

  ----------------------------------------------------------------------
  -- Boolean fibres: the ∀ obligation follows from the ∃ obligation at the
  -- negation, so a Tarski–Vaught condition gives full elementarity.

  ∀-from-∃ : H₁.isBoolean → H₂.isBoolean → (a : H₁.P (suc n))
           → f (H₁.∃ᴴ (H₁.¬ᴴ a)) ≡ H₂.∃ᴴ (f (H₁.¬ᴴ a))
           → f (H₁.∀ᴴ a) ≡ H₂.∀ᴴ (f a)
  ∀-from-∃ b₁ b₂ a q =
    cong f (H₁.∀≡¬∃¬ b₁ a)
    ∙ f-⇒ _ _ ∙ cong₂ H₂._⇒_ q f-⊥
    ∙ cong (λ x → H₂.¬ᴴ H₂.∃ᴴ x) (f-⇒ a H₁.⊥ ∙ cong (f a H₂.⇒_) f-⊥)
    ∙ sym (H₂.∀≡¬∃¬ b₂ (f a))

  TarskiVaught : Type (ℓ-max ℓK ℓP')
  TarskiVaught = {n : ℕ} (ψ : Formula K (suc n)) → f (H₁.∃ᴴ H₁.⟦ ψ ⟧) ≡ H₂.∃ᴴ (f H₁.⟦ ψ ⟧)

  module Elementary (b₁ : H₁.isBoolean) (b₂ : H₂.isBoolean) (tv : TarskiVaught) where

    private
      mem0 : (t : Term K n) → Formula K (suc n)
      mem0 t = var zero ∈̇ wkₜ t

    obligation : (φ : Formula K n) → Obligation φ
    obligation (t ∈̇ u) = tt*
    obligation (t ≐ u) = tt*
    obligation (φ ∧̇ ψ) = obligation φ , obligation ψ
    obligation (φ ∨̇ ψ) = obligation φ , obligation ψ
    obligation (φ ⇒̇ ψ) = obligation φ , obligation ψ
    obligation ⊥̇ = tt*
    obligation (∃̇ φ) = obligation φ , tv φ
    obligation (∀̇ φ) = obligation φ , ∀-from-∃ b₁ b₂ _ (tv (φ ⇒̇ ⊥̇))
    obligation (∀̇∈ t φ) = obligation φ , ∀-from-∃ b₁ b₂ _ (tv ((mem0 t ⇒̇ φ) ⇒̇ ⊥̇))
    obligation (∃̇∈ t φ) = obligation φ , tv (mem0 t ∧̇ φ)

    elementary : (φ : Formula K n) → f H₁.⟦ φ ⟧ ≡ H₂.⟦ φ ⟧
    elementary φ = preserve φ (obligation φ)
