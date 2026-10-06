{-# OPTIONS --cubical --safe --guardedness #-}
module FOL.Hyperdoctrine where

open import Base.Prelude

open import FOL.Syntax
  using ( Term; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Substitution
  using ( Subst; _⟨_⟩ₜ; ids; _⨾_; wkₜ; wk; ⇑; pair; wk-lift; pair-⨾; _⟪_⟫ )

private variable
  ℓK ℓP₁ ℓ≤₁ ℓP₂ ℓ≤₂ ℓC : Level
  n m k : ℕ

------------------------------------------------------------------------
-- The interface: fibres are Heyting algebras presented by a propositional
-- order, reindexed along substitutions, with quantifiers along projections.

open import Cubical.Foundations.HLevels using ( isPropImplicitΠ )

record Hyperdoctrine (K : Type ℓK) (ℓP ℓ≤ : Level) : Type (ℓ-max ℓK (ℓ-suc (ℓ-max ℓP ℓ≤))) where
  infix  3 _≤_
  infixr 7 _∧ᴴ_
  infixr 6 _∨ᴴ_
  infixr 5 _⇒ᴴ_
  infixl 8 _[_]
  field
    Pred      : ℕ → Type ℓP
    isSetPred : isSet (Pred n)
    _≤_       : Pred n → Pred n → Type ℓ≤
    isProp≤   : {a b : Pred n} → isProp (a ≤ b)
    ≤-refl    : {a : Pred n} → a ≤ a
    ≤-trans   : {a b c : Pred n} → a ≤ b → b ≤ c → a ≤ c
    ≤-antisym : {a b : Pred n} → a ≤ b → b ≤ a → a ≡ b
    ⊤ᴴ ⊥ᴴ     : Pred n
    _∧ᴴ_ _∨ᴴ_ _⇒ᴴ_ : Pred n → Pred n → Pred n
    ⊤ᴴ-max    : {a : Pred n} → a ≤ ⊤ᴴ
    ⊥ᴴ-min    : {a : Pred n} → ⊥ᴴ ≤ a
    ∧ᴴ-intro  : {a b c : Pred n} → c ≤ a → c ≤ b → c ≤ a ∧ᴴ b
    ∧ᴴ-fst    : {a b : Pred n} → a ∧ᴴ b ≤ a
    ∧ᴴ-snd    : {a b : Pred n} → a ∧ᴴ b ≤ b
    ∨ᴴ-inl    : {a b : Pred n} → a ≤ a ∨ᴴ b
    ∨ᴴ-inr    : {a b : Pred n} → b ≤ a ∨ᴴ b
    ∨ᴴ-elim   : {a b c : Pred n} → a ≤ c → b ≤ c → a ∨ᴴ b ≤ c
    ⇒ᴴ-intro  : {a b c : Pred n} → c ∧ᴴ a ≤ b → c ≤ a ⇒ᴴ b
    ⇒ᴴ-elim   : {a b : Pred n} → (a ⇒ᴴ b) ∧ᴴ a ≤ b

    _[_]      : Pred n → Subst {K = K} n m → Pred m
    []-mono   : {a b : Pred n} (σ : Subst n m) → a ≤ b → a [ σ ] ≤ b [ σ ]
    []-id     : (a : Pred n) → a [ ids ] ≡ a
    []-comp   : (a : Pred n) (σ : Subst n m) (τ : Subst m k) → a [ σ ] [ τ ] ≡ a [ σ ⨾ τ ]
    []-⊤      : (σ : Subst n m) → ⊤ᴴ [ σ ] ≡ ⊤ᴴ
    []-⊥      : (σ : Subst n m) → ⊥ᴴ [ σ ] ≡ ⊥ᴴ
    []-∧      : (a b : Pred n) (σ : Subst n m) → (a ∧ᴴ b) [ σ ] ≡ a [ σ ] ∧ᴴ b [ σ ]
    []-∨      : (a b : Pred n) (σ : Subst n m) → (a ∨ᴴ b) [ σ ] ≡ a [ σ ] ∨ᴴ b [ σ ]
    []-⇒      : (a b : Pred n) (σ : Subst n m) → (a ⇒ᴴ b) [ σ ] ≡ a [ σ ] ⇒ᴴ b [ σ ]

    ∃ᴴ ∀ᴴ     : Pred (suc n) → Pred n
    ∃-unit    : (a : Pred (suc n)) → a ≤ ∃ᴴ a [ wk ]
    ∃-elim    : {a : Pred (suc n)} {b : Pred n} → a ≤ b [ wk ] → ∃ᴴ a ≤ b
    ∀-counit  : (a : Pred (suc n)) → ∀ᴴ a [ wk ] ≤ a
    ∀-intro   : {a : Pred (suc n)} {b : Pred n} → b [ wk ] ≤ a → b ≤ ∀ᴴ a
    BC-∃      : (a : Pred (suc n)) (σ : Subst n m) → ∃ᴴ a [ σ ] ≡ ∃ᴴ (a [ ⇑ σ ])
    BC-∀      : (a : Pred (suc n)) (σ : Subst n m) → ∀ᴴ a [ σ ] ≡ ∀ᴴ (a [ ⇑ σ ])

    ∈ᴴ ≈ᴴ     : Pred 2

  ¬ᴴ_ : Pred n → Pred n
  ¬ᴴ a = a ⇒ᴴ ⊥ᴴ

  isBoolean : Type (ℓ-max ℓP ℓ≤)
  isBoolean = {n : ℕ} (a : Pred n) → ⊤ᴴ ≤ a ∨ᴴ ¬ᴴ a

  isPropIsBoolean : isProp isBoolean
  isPropIsBoolean = isPropImplicitΠ λ _ → isPropΠ λ _ → isProp≤

  ----------------------------------------------------------------------
  -- Interpretation of formulas.

  atom : Pred 2 → Term K n → Term K n → Pred n
  atom r t u = r [ pair t u ]

  bound : Term K n → Pred (suc n)
  bound t = atom ∈ᴴ (var zero) (wkₜ t)

  ⟦_⟧ᴴ : Formula K n → Pred n
  ⟦ t ∈̇ u ⟧ᴴ    = atom ∈ᴴ t u
  ⟦ t ≐ u ⟧ᴴ    = atom ≈ᴴ t u
  ⟦ φ ∧̇ ψ ⟧ᴴ    = ⟦ φ ⟧ᴴ ∧ᴴ ⟦ ψ ⟧ᴴ
  ⟦ φ ∨̇ ψ ⟧ᴴ    = ⟦ φ ⟧ᴴ ∨ᴴ ⟦ ψ ⟧ᴴ
  ⟦ φ ⇒̇ ψ ⟧ᴴ    = ⟦ φ ⟧ᴴ ⇒ᴴ ⟦ ψ ⟧ᴴ
  ⟦ ⊥̇ ⟧ᴴ        = ⊥ᴴ
  ⟦ ∃̇ φ ⟧ᴴ      = ∃ᴴ ⟦ φ ⟧ᴴ
  ⟦ ∀̇ φ ⟧ᴴ      = ∀ᴴ ⟦ φ ⟧ᴴ
  ⟦ ∀̇∈ t φ ⟧ᴴ   = ∀ᴴ (bound t ⇒ᴴ ⟦ φ ⟧ᴴ)
  ⟦ ∃̇∈ t φ ⟧ᴴ   = ∃ᴴ (bound t ∧ᴴ ⟦ φ ⟧ᴴ)

  atom-sub : (r : Pred 2) (t u : Term K n) (σ : Subst n m)
           → atom r t u [ σ ] ≡ atom r (t ⟨ σ ⟩ₜ) (u ⟨ σ ⟩ₜ)
  atom-sub r t u σ = []-comp r (pair t u) σ ∙ cong (r [_]) (pair-⨾ t u σ)

  bound-lift : (t : Term K n) (σ : Subst n m) → bound t [ ⇑ σ ] ≡ bound (t ⟨ σ ⟩ₜ)
  bound-lift t σ = atom-sub ∈ᴴ (var zero) (wkₜ t) (⇑ σ)
                 ∙ cong (atom ∈ᴴ (var zero)) (wk-lift t σ)

  sub-lemma : (φ : Formula K n) (σ : Subst n m) → ⟦ φ ⟪ σ ⟫ ⟧ᴴ ≡ ⟦ φ ⟧ᴴ [ σ ]
  sub-lemma (t ∈̇ u) σ = sym (atom-sub ∈ᴴ t u σ)
  sub-lemma (t ≐ u) σ = sym (atom-sub ≈ᴴ t u σ)
  sub-lemma (φ ∧̇ ψ) σ = cong₂ _∧ᴴ_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∧ _ _ σ)
  sub-lemma (φ ∨̇ ψ) σ = cong₂ _∨ᴴ_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-∨ _ _ σ)
  sub-lemma (φ ⇒̇ ψ) σ = cong₂ _⇒ᴴ_ (sub-lemma φ σ) (sub-lemma ψ σ) ∙ sym ([]-⇒ _ _ σ)
  sub-lemma ⊥̇ σ = sym ([]-⊥ σ)
  sub-lemma (∃̇ φ) σ = cong ∃ᴴ (sub-lemma φ (⇑ σ)) ∙ sym (BC-∃ _ σ)
  sub-lemma (∀̇ φ) σ = cong ∀ᴴ (sub-lemma φ (⇑ σ)) ∙ sym (BC-∀ _ σ)
  sub-lemma (∀̇∈ t φ) σ =
    cong ∀ᴴ (cong₂ _⇒ᴴ_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-⇒ _ _ (⇑ σ)))
    ∙ sym (BC-∀ _ σ)
  sub-lemma (∃̇∈ t φ) σ =
    cong ∃ᴴ (cong₂ _∧ᴴ_ (sym (bound-lift t σ)) (sub-lemma φ (⇑ σ)) ∙ sym ([]-∧ _ _ (⇑ σ)))
    ∙ sym (BC-∃ _ σ)

  ----------------------------------------------------------------------
  -- Definability tracking: a predicate together with a formula denoting it.

  Definable : Pred n → Type (ℓ-max ℓK ℓP)
  Definable {n} a = Σ[ φ ∶ Formula K n ] ⟦ φ ⟧ᴴ ≡ a

  module Def where
    mem-at : (t u : Term K n) → Definable (atom ∈ᴴ t u)
    mem-at t u = (t ∈̇ u) , refl

    eq-at : (t u : Term K n) → Definable (atom ≈ᴴ t u)
    eq-at t u = (t ≐ u) , refl

    bottom : Definable {n} ⊥ᴴ
    bottom = ⊥̇ , refl

    and : {a b : Pred n} → Definable a → Definable b → Definable (a ∧ᴴ b)
    and (φ , e) (ψ , f) = (φ ∧̇ ψ) , cong₂ _∧ᴴ_ e f

    or : {a b : Pred n} → Definable a → Definable b → Definable (a ∨ᴴ b)
    or (φ , e) (ψ , f) = (φ ∨̇ ψ) , cong₂ _∨ᴴ_ e f

    imp : {a b : Pred n} → Definable a → Definable b → Definable (a ⇒ᴴ b)
    imp (φ , e) (ψ , f) = (φ ⇒̇ ψ) , cong₂ _⇒ᴴ_ e f

    exists : {a : Pred (suc n)} → Definable a → Definable (∃ᴴ a)
    exists (φ , e) = (∃̇ φ) , cong ∃ᴴ e

    every : {a : Pred (suc n)} → Definable a → Definable (∀ᴴ a)
    every (φ , e) = (∀̇ φ) , cong ∀ᴴ e

    reindex : {a : Pred n} → Definable a → (σ : Subst n m) → Definable (a [ σ ])
    reindex (φ , e) σ = φ ⟪ σ ⟫ , sub-lemma φ σ ∙ cong (_[ σ ]) e

  ----------------------------------------------------------------------
  -- Algebra in the fibres: Frobenius, distributivity, and in the Boolean
  -- case ∀ = ¬∃¬.

  ∧-comm : {a b : Pred n} → a ∧ᴴ b ≤ b ∧ᴴ a
  ∧-comm = ∧ᴴ-intro ∧ᴴ-snd ∧ᴴ-fst

  ∧-mono : {a b c d : Pred n} → a ≤ c → b ≤ d → a ∧ᴴ b ≤ c ∧ᴴ d
  ∧-mono h k = ∧ᴴ-intro (≤-trans ∧ᴴ-fst h) (≤-trans ∧ᴴ-snd k)

  ∨-mono : {a b c d : Pred n} → a ≤ c → b ≤ d → a ∨ᴴ b ≤ c ∨ᴴ d
  ∨-mono h k = ∨ᴴ-elim (≤-trans h ∨ᴴ-inl) (≤-trans k ∨ᴴ-inr)

  ∃-mono : {a b : Pred (suc n)} → a ≤ b → ∃ᴴ a ≤ ∃ᴴ b
  ∃-mono {b = b} h = ∃-elim (≤-trans h (∃-unit b))

  ≡→≤ : {a b : Pred n} → a ≡ b → a ≤ b
  ≡→≤ {a = a} p = subst (a ≤_) p ≤-refl

  uncurry≤ : {a b c : Pred n} → b ≤ a ⇒ᴴ c → b ∧ᴴ a ≤ c
  uncurry≤ h = ≤-trans (∧-mono h ≤-refl) ⇒ᴴ-elim

  distrib : {a b c : Pred n} → c ∧ᴴ (a ∨ᴴ b) ≤ (c ∧ᴴ a) ∨ᴴ (c ∧ᴴ b)
  distrib = ≤-trans ∧-comm (uncurry≤ (∨ᴴ-elim
    (⇒ᴴ-intro (≤-trans ∧-comm ∨ᴴ-inl)) (⇒ᴴ-intro (≤-trans ∧-comm ∨ᴴ-inr))))

  frobenius : (b : Pred n) (c : Pred (suc n)) → b ∧ᴴ ∃ᴴ c ≤ ∃ᴴ (b [ wk ] ∧ᴴ c)
  frobenius b c = ≤-trans ∧-comm (uncurry≤ (∃-elim
    (subst (c ≤_) (sym ([]-⇒ b _ wk))
      (⇒ᴴ-intro (≤-trans ∧-comm (∃-unit (b [ wk ] ∧ᴴ c)))))))

  ¬¬-elim : isBoolean → (a : Pred n) → ¬ᴴ ¬ᴴ a ≤ a
  ¬¬-elim em a =
    ≤-trans (∧ᴴ-intro ≤-refl (≤-trans ⊤ᴴ-max (em a)))
      (≤-trans distrib (∨ᴴ-elim ∧ᴴ-snd (≤-trans ⇒ᴴ-elim ⊥ᴴ-min)))

  ∀≡¬∃¬ : isBoolean → (a : Pred (suc n)) → ∀ᴴ a ≡ ¬ᴴ ∃ᴴ (¬ᴴ a)
  ∀≡¬∃¬ em a = ≤-antisym
    (⇒ᴴ-intro (≤-trans (frobenius (∀ᴴ a) (¬ᴴ a))
      (∃-elim (subst ((∀ᴴ a [ wk ] ∧ᴴ ¬ᴴ a) ≤_) (sym ([]-⊥ wk))
        (≤-trans (∧-mono (∀-counit a) ≤-refl) (≤-trans ∧-comm ⇒ᴴ-elim))))))
    (∀-intro (≤-trans (≡→≤ ([]-⇒ (∃ᴴ (¬ᴴ a)) ⊥ᴴ wk ∙ cong (∃ᴴ (¬ᴴ a) [ wk ] ⇒ᴴ_) ([]-⊥ wk)))
      (≤-trans (⇒ᴴ-intro (≤-trans (∧-mono ≤-refl (∃-unit (¬ᴴ a))) ⇒ᴴ-elim)) (¬¬-elim em a))))

------------------------------------------------------------------------
-- Morphisms and the general preservation theorem.  A morphism preserves
-- reindexing, the propositional structure and the atoms, but not
-- necessarily the quantifiers.  For a class of formulas it preserves the
-- denotation as soon as it commutes with the quantifiers occurring there.

FormulaClass : Type ℓK → (ℓC : Level) → Type (ℓ-max ℓK (ℓ-suc ℓC))
FormulaClass K ℓC = {n : ℕ} → Formula K n → Type ℓC

record Morphism {K : Type ℓK} (H₁ : Hyperdoctrine K ℓP₁ ℓ≤₁) (H₂ : Hyperdoctrine K ℓP₂ ℓ≤₂)
  : Type (ℓ-max ℓK (ℓ-max ℓP₁ ℓP₂)) where
  private module H₁ = Hyperdoctrine H₁
  private module H₂ = Hyperdoctrine H₂
  field
    act     : H₁.Pred n → H₂.Pred n
    act-[]  : (a : H₁.Pred n) (σ : Subst n m) → act (a H₁.[ σ ]) ≡ act a H₂.[ σ ]
    act-⊤   : act {n} H₁.⊤ᴴ ≡ H₂.⊤ᴴ
    act-⊥   : act {n} H₁.⊥ᴴ ≡ H₂.⊥ᴴ
    act-∧   : (a b : H₁.Pred n) → act (a H₁.∧ᴴ b) ≡ act a H₂.∧ᴴ act b
    act-∨   : (a b : H₁.Pred n) → act (a H₁.∨ᴴ b) ≡ act a H₂.∨ᴴ act b
    act-⇒   : (a b : H₁.Pred n) → act (a H₁.⇒ᴴ b) ≡ act a H₂.⇒ᴴ act b
    act-∈   : act H₁.∈ᴴ ≡ H₂.∈ᴴ
    act-≈   : act H₁.≈ᴴ ≡ H₂.≈ᴴ

  act-atom : (r : H₁.Pred 2) (t u : Term K n) → act (H₁.atom r t u) ≡ H₂.atom (act r) t u
  act-atom r t u = act-[] r (pair t u)

  act-bound : (t : Term K n) → act (H₁.bound t) ≡ H₂.bound t
  act-bound t = act-atom H₁.∈ᴴ (var zero) (wkₜ t) ∙ cong (λ r → H₂.atom r (var zero) (wkₜ t)) act-∈

  -- Commutation with the quantifiers, demanded at each quantifier node.
  Obligation : Formula K n → Type ℓP₂
  Obligation (t ∈̇ u)   = ⊤*
  Obligation (t ≐ u)   = ⊤*
  Obligation (φ ∧̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ∨̇ ψ)   = Obligation φ × Obligation ψ
  Obligation (φ ⇒̇ ψ)   = Obligation φ × Obligation ψ
  Obligation ⊥̇         = ⊤*
  Obligation (∃̇ φ)     = Obligation φ × (act (H₁.∃ᴴ H₁.⟦ φ ⟧ᴴ) ≡ H₂.∃ᴴ (act H₁.⟦ φ ⟧ᴴ))
  Obligation (∀̇ φ)     = Obligation φ × (act (H₁.∀ᴴ H₁.⟦ φ ⟧ᴴ) ≡ H₂.∀ᴴ (act H₁.⟦ φ ⟧ᴴ))
  Obligation (∀̇∈ t φ)  = Obligation φ ×
    (act (H₁.∀ᴴ (H₁.bound t H₁.⇒ᴴ H₁.⟦ φ ⟧ᴴ)) ≡ H₂.∀ᴴ (act (H₁.bound t H₁.⇒ᴴ H₁.⟦ φ ⟧ᴴ)))
  Obligation (∃̇∈ t φ)  = Obligation φ ×
    (act (H₁.∃ᴴ (H₁.bound t H₁.∧ᴴ H₁.⟦ φ ⟧ᴴ)) ≡ H₂.∃ᴴ (act (H₁.bound t H₁.∧ᴴ H₁.⟦ φ ⟧ᴴ)))

  preserve : (φ : Formula K n) → Obligation φ → act H₁.⟦ φ ⟧ᴴ ≡ H₂.⟦ φ ⟧ᴴ
  preserve (t ∈̇ u) _ = act-atom H₁.∈ᴴ t u ∙ cong (λ r → H₂.atom r t u) act-∈
  preserve (t ≐ u) _ = act-atom H₁.≈ᴴ t u ∙ cong (λ r → H₂.atom r t u) act-≈
  preserve (φ ∧̇ ψ) (o , p) = act-∧ _ _ ∙ cong₂ H₂._∧ᴴ_ (preserve φ o) (preserve ψ p)
  preserve (φ ∨̇ ψ) (o , p) = act-∨ _ _ ∙ cong₂ H₂._∨ᴴ_ (preserve φ o) (preserve ψ p)
  preserve (φ ⇒̇ ψ) (o , p) = act-⇒ _ _ ∙ cong₂ H₂._⇒ᴴ_ (preserve φ o) (preserve ψ p)
  preserve ⊥̇ _ = act-⊥
  preserve (∃̇ φ) (o , q) = q ∙ cong H₂.∃ᴴ (preserve φ o)
  preserve (∀̇ φ) (o , q) = q ∙ cong H₂.∀ᴴ (preserve φ o)
  preserve (∀̇∈ t φ) (o , q) =
    q ∙ cong H₂.∀ᴴ (act-⇒ _ _ ∙ cong₂ H₂._⇒ᴴ_ (act-bound t) (preserve φ o))
  preserve (∃̇∈ t φ) (o , q) =
    q ∙ cong H₂.∃ᴴ (act-∧ _ _ ∙ cong₂ H₂._∧ᴴ_ (act-bound t) (preserve φ o))

  preservation : (C : FormulaClass K ℓC)
               → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
               → {φ : Formula K n} → C φ → act H₁.⟦ φ ⟧ᴴ ≡ H₂.⟦ φ ⟧ᴴ
  preservation C obl {φ = φ} c = preserve φ (obl c)

  transfer : (C : FormulaClass K ℓC) → ({n : ℕ} {φ : Formula K n} → C φ → Obligation φ)
           → {a : H₁.Pred n} → ((φ , _) : H₁.Definable a) → C φ → H₂.Definable (act a)
  transfer C obl (φ , e) c = φ , sym (preservation C obl c) ∙ cong act e

  ----------------------------------------------------------------------
  -- One-sided preservation: H₂.⟦ φ ⟧ᴴ ≤ act H₁.⟦ φ ⟧ᴴ (upward absoluteness).
  -- Positive positions (∧, ∨, ∃, ∃∈) only need a lax commutation with ∃;
  -- the other positions fall back to the exact obligation.

  UpObligation : Formula K n → Type (ℓ-max ℓP₂ ℓ≤₂)
  UpObligation (t ∈̇ u)  = ⊤*
  UpObligation (t ≐ u)  = ⊤*
  UpObligation (φ ∧̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ∨̇ ψ)  = UpObligation φ × UpObligation ψ
  UpObligation (φ ⇒̇ ψ)  = Lift {j = ℓ≤₂} (Obligation (φ ⇒̇ ψ))
  UpObligation ⊥̇        = ⊤*
  UpObligation (∃̇ φ)    = UpObligation φ × (H₂.∃ᴴ (act H₁.⟦ φ ⟧ᴴ) H₂.≤ act (H₁.∃ᴴ H₁.⟦ φ ⟧ᴴ))
  UpObligation (∀̇ φ)    = Lift {j = ℓ≤₂} (Obligation (∀̇ φ))
  UpObligation (∀̇∈ t φ) = Lift {j = ℓ≤₂} (Obligation (∀̇∈ t φ))
  UpObligation (∃̇∈ t φ) = UpObligation φ ×
    (H₂.∃ᴴ (act (H₁.bound t H₁.∧ᴴ H₁.⟦ φ ⟧ᴴ)) H₂.≤ act (H₁.∃ᴴ (H₁.bound t H₁.∧ᴴ H₁.⟦ φ ⟧ᴴ)))

  preserve-up : (φ : Formula K n) → UpObligation φ → H₂.⟦ φ ⟧ᴴ H₂.≤ act H₁.⟦ φ ⟧ᴴ
  preserve-up (t ∈̇ u) _ = H₂.≡→≤ (sym (preserve (t ∈̇ u) tt*))
  preserve-up (t ≐ u) _ = H₂.≡→≤ (sym (preserve (t ≐ u) tt*))
  preserve-up (φ ∧̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∧-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∧ _ _)))
  preserve-up (φ ∨̇ ψ) (o , p) =
    H₂.≤-trans (H₂.∨-mono (preserve-up φ o) (preserve-up ψ p)) (H₂.≡→≤ (sym (act-∨ _ _)))
  preserve-up (φ ⇒̇ ψ) (lift o) = H₂.≡→≤ (sym (preserve (φ ⇒̇ ψ) o))
  preserve-up ⊥̇ _ = H₂.≡→≤ (sym act-⊥)
  preserve-up (∃̇ φ) (o , q) = H₂.≤-trans (H₂.∃-mono (preserve-up φ o)) q
  preserve-up (∀̇ φ) (lift o) = H₂.≡→≤ (sym (preserve (∀̇ φ) o))
  preserve-up (∀̇∈ t φ) (lift o) = H₂.≡→≤ (sym (preserve (∀̇∈ t φ) o))
  preserve-up (∃̇∈ t φ) (o , q) =
    H₂.≤-trans (H₂.∃-mono (H₂.≤-trans (H₂.∧-mono (H₂.≡→≤ (sym (act-bound t))) (preserve-up φ o))
                                       (H₂.≡→≤ (sym (act-∧ _ _))))) q

  exact→up : (φ : Formula K n) → Obligation φ → UpObligation φ
  exact→up (t ∈̇ u) _ = tt*
  exact→up (t ≐ u) _ = tt*
  exact→up (φ ∧̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ∨̇ ψ) (o , p) = exact→up φ o , exact→up ψ p
  exact→up (φ ⇒̇ ψ) o = lift o
  exact→up ⊥̇ _ = tt*
  exact→up (∃̇ φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)
  exact→up (∀̇ φ) o = lift o
  exact→up (∀̇∈ t φ) o = lift o
  exact→up (∃̇∈ t φ) (o , q) = exact→up φ o , H₂.≡→≤ (sym q)

  preservation-up : (C : FormulaClass K ℓC)
                  → ({n : ℕ} {φ : Formula K n} → C φ → UpObligation φ)
                  → {φ : Formula K n} → C φ → H₂.⟦ φ ⟧ᴴ H₂.≤ act H₁.⟦ φ ⟧ᴴ
  preservation-up C obl {φ = φ} c = preserve-up φ (obl c)

  ----------------------------------------------------------------------
  -- Boolean fibres: the ∀ obligation follows from the ∃ obligation at the
  -- negation, so a Tarski–Vaught condition gives full elementarity.

  ∀-from-∃ : H₁.isBoolean → H₂.isBoolean → (a : H₁.Pred (suc n))
           → act (H₁.∃ᴴ (H₁.¬ᴴ a)) ≡ H₂.∃ᴴ (act (H₁.¬ᴴ a))
           → act (H₁.∀ᴴ a) ≡ H₂.∀ᴴ (act a)
  ∀-from-∃ b₁ b₂ a q =
    cong act (H₁.∀≡¬∃¬ b₁ a)
    ∙ act-⇒ _ _ ∙ cong₂ H₂._⇒ᴴ_ q act-⊥
    ∙ cong (λ x → H₂.¬ᴴ H₂.∃ᴴ x) (act-⇒ a H₁.⊥ᴴ ∙ cong (act a H₂.⇒ᴴ_) act-⊥)
    ∙ sym (H₂.∀≡¬∃¬ b₂ (act a))

  TarskiVaught : Type (ℓ-max ℓK ℓP₂)
  TarskiVaught = {n : ℕ} (ψ : Formula K (suc n)) → act (H₁.∃ᴴ H₁.⟦ ψ ⟧ᴴ) ≡ H₂.∃ᴴ (act H₁.⟦ ψ ⟧ᴴ)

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

    elementary : (φ : Formula K n) → act H₁.⟦ φ ⟧ᴴ ≡ H₂.⟦ φ ⟧ᴴ
    elementary φ = preserve φ (obligation φ)

------------------------------------------------------------------------
-- The two-element Boolean algebra as a hyperdoctrine: reindexing is the
-- identity and ∃ = ∀ = id.  It tests the shape of the interface only.

module TwoElement where

  open import Cubical.Data.Bool using ( isSetBool; _and_; _or_; not )

  private
    _≤ᵇ_ : Bool → Bool → Type
    false ≤ᵇ b = ⊤*
    true ≤ᵇ true = ⊤*
    true ≤ᵇ false = ⊥₀

    _⇒ᵇ_ : Bool → Bool → Bool
    a ⇒ᵇ b = not a or b

    isProp≤ᵇ : (a b : Bool) → isProp (a ≤ᵇ b)
    isProp≤ᵇ false b = isProp⊤*
    isProp≤ᵇ true true = isProp⊤*
    isProp≤ᵇ true false = isProp⊥

    ≤ᵇ-refl : (a : Bool) → a ≤ᵇ a
    ≤ᵇ-refl false = tt*
    ≤ᵇ-refl true = tt*

    ≤ᵇ-trans : (a b c : Bool) → a ≤ᵇ b → b ≤ᵇ c → a ≤ᵇ c
    ≤ᵇ-trans false b c _ _ = tt*
    ≤ᵇ-trans true true true _ _ = tt*
    ≤ᵇ-trans true true false _ ()
    ≤ᵇ-trans true false c () _

    ≤ᵇ-antisym : (a b : Bool) → a ≤ᵇ b → b ≤ᵇ a → a ≡ b
    ≤ᵇ-antisym false false _ _ = refl
    ≤ᵇ-antisym true true _ _ = refl
    ≤ᵇ-antisym false true _ ()
    ≤ᵇ-antisym true false () _

    ≤ᵇ-top : (a : Bool) → a ≤ᵇ true
    ≤ᵇ-top false = tt*
    ≤ᵇ-top true = tt*

    ≤ᵇ-∧-intro : (a b c : Bool) → c ≤ᵇ a → c ≤ᵇ b → c ≤ᵇ (a and b)
    ≤ᵇ-∧-intro a b false _ _ = tt*
    ≤ᵇ-∧-intro true true true _ _ = tt*
    ≤ᵇ-∧-intro false b true () _
    ≤ᵇ-∧-intro true false true _ ()

    ≤ᵇ-∧-fst : (a b : Bool) → (a and b) ≤ᵇ a
    ≤ᵇ-∧-fst false b = tt*
    ≤ᵇ-∧-fst true b = ≤ᵇ-top b

    ≤ᵇ-∧-snd : (a b : Bool) → (a and b) ≤ᵇ b
    ≤ᵇ-∧-snd false b = tt*
    ≤ᵇ-∧-snd true b = ≤ᵇ-refl b

    ≤ᵇ-∨-inl : (a b : Bool) → a ≤ᵇ (a or b)
    ≤ᵇ-∨-inl false b = tt*
    ≤ᵇ-∨-inl true b = tt*

    ≤ᵇ-∨-inr : (a b : Bool) → b ≤ᵇ (a or b)
    ≤ᵇ-∨-inr false b = ≤ᵇ-refl b
    ≤ᵇ-∨-inr true b = ≤ᵇ-top b

    ≤ᵇ-∨-elim : (a b c : Bool) → a ≤ᵇ c → b ≤ᵇ c → (a or b) ≤ᵇ c
    ≤ᵇ-∨-elim false b c _ g = g
    ≤ᵇ-∨-elim true b c f _ = f

    ≤ᵇ-⇒-intro : (a b c : Bool) → (c and a) ≤ᵇ b → c ≤ᵇ (a ⇒ᵇ b)
    ≤ᵇ-⇒-intro a b false _ = tt*
    ≤ᵇ-⇒-intro false b true _ = tt*
    ≤ᵇ-⇒-intro true b true f = f

    ≤ᵇ-⇒-elim : (a b : Bool) → ((a ⇒ᵇ b) and a) ≤ᵇ b
    ≤ᵇ-⇒-elim false b = tt*
    ≤ᵇ-⇒-elim true false = tt*
    ≤ᵇ-⇒-elim true true = tt*

    excluded-middle : (a : Bool) → true ≤ᵇ (a or (a ⇒ᵇ false))
    excluded-middle false = tt*
    excluded-middle true = tt*

  two : Hyperdoctrine ⊤₀ ℓ-zero ℓ-zero
  two = record
    { Pred = λ _ → Bool ; isSetPred = isSetBool
    ; _≤_ = _≤ᵇ_ ; isProp≤ = λ {_} {a} {b} → isProp≤ᵇ a b
    ; ≤-refl = λ {_} {a} → ≤ᵇ-refl a ; ≤-trans = λ {_} {a} {b} {c} → ≤ᵇ-trans a b c
    ; ≤-antisym = λ {_} {a} {b} → ≤ᵇ-antisym a b
    ; ⊤ᴴ = true ; ⊥ᴴ = false ; _∧ᴴ_ = _and_ ; _∨ᴴ_ = _or_ ; _⇒ᴴ_ = _⇒ᵇ_
    ; ⊤ᴴ-max = λ {_} {a} → ≤ᵇ-top a ; ⊥ᴴ-min = tt*
    ; ∧ᴴ-intro = λ {_} {a} {b} {c} → ≤ᵇ-∧-intro a b c
    ; ∧ᴴ-fst = λ {_} {a} {b} → ≤ᵇ-∧-fst a b ; ∧ᴴ-snd = λ {_} {a} {b} → ≤ᵇ-∧-snd a b
    ; ∨ᴴ-inl = λ {_} {a} {b} → ≤ᵇ-∨-inl a b ; ∨ᴴ-inr = λ {_} {a} {b} → ≤ᵇ-∨-inr a b
    ; ∨ᴴ-elim = λ {_} {a} {b} {c} → ≤ᵇ-∨-elim a b c
    ; ⇒ᴴ-intro = λ {_} {a} {b} {c} → ≤ᵇ-⇒-intro a b c
    ; ⇒ᴴ-elim = λ {_} {a} {b} → ≤ᵇ-⇒-elim a b
    ; _[_] = λ a σ → a
    ; []-mono = λ σ h → h ; []-id = λ a → refl ; []-comp = λ a σ τ → refl
    ; []-⊤ = λ σ → refl ; []-⊥ = λ σ → refl
    ; []-∧ = λ a b σ → refl ; []-∨ = λ a b σ → refl ; []-⇒ = λ a b σ → refl
    ; ∃ᴴ = λ a → a ; ∀ᴴ = λ a → a
    ; ∃-unit = λ a → ≤ᵇ-refl a ; ∃-elim = λ h → h
    ; ∀-counit = λ a → ≤ᵇ-refl a ; ∀-intro = λ h → h
    ; BC-∃ = λ a σ → refl ; BC-∀ = λ a σ → refl
    ; ∈ᴴ = false ; ≈ᴴ = true
    }

  two-boolean : Hyperdoctrine.isBoolean two
  two-boolean a = excluded-middle a
