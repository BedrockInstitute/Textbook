{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 3, item F(b), generic part): the ¬¬-sheafification of a
-- setoid at the truth-value level, as ONE construction `Build`: for a setoid (Y, E) of
-- level ℓ+1 with E valued in Ω⁺, its completion X is the type of Ω⁺-valued predicates on
-- Y that are ¬¬-equal to some E x.  Checked, with no assumption:
--   (C1) X is a ¬¬-sheaf at level ℓ+1 (gluing along irrefutable (ℓ+1)-propositions);
--   (C2) η : Y → X is E-injective ("effective") and ¬¬-surjective ("cover");
--   (C3) extraction for X holds by comprehension: the ¬¬-unique element is the class of
--        the y related to its representatives;
--   (C4) quantifiers over X reduce to quantifiers over Y for Ω⁺-valued predicates, so X
--        carries a TruthValues structure with truth values at level ℓ+1 although
--        X : Type (ℓ-suc (ℓ-suc ℓ)); FOL.Hyperdoctrine/ZFStructure accept it unchanged;
--   (C5) with a membership M on Y respecting E, X is a ZFStructure and η preserves ∈, ≈.
-- Instances: V⁺ = Build V♯ (≡) (SheafifiedV.agda) and N/R = Build N R (a quotient of
-- names: no Scott's trick and no NameStable are needed for this carrier).
open import Base.Prelude
module Completion {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( isSheaf; isSheafΠ; isSheafΣnull; isSheafHProp♯; ⟨_⟩♯ )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure )
open import StableLogic {ℓ}

open import Cubical.Foundations.HLevels using ( isSetΠ; isSetΣ )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

infixr 11 _⇔⁺_
_⇔⁺_ : Ω⁺ → Ω⁺ → Ω⁺
A ⇔⁺ B = (A ⇒⁺ B) ∧⁺ (B ⇒⁺ A)

module Build (Y : Type (ℓ-suc ℓ)) (E : Y → Y → Ω⁺)
  (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ E x y ⟩♯)) where

  open BinaryRelation.isEquivRel equiv using ( reflexive; symmetric; transitive )

  IsClass : (Y → Ω⁺) → Ω⁺
  IsClass c = ∃⁺ λ x → ∀⁺ λ y → c y ⇔⁺ E x y

  X : Type (ℓ-suc (ℓ-suc ℓ))
  X = Σ[ c ∶ (Y → Ω⁺) ] ⟨ IsClass c ⟩♯

  η : Y → X
  η x = E x , λ k → k ∣ x , (λ y → (λ r → r) , (λ r → r)) ∣₁

  isSetX : isSet X
  isSetX = isSetΣ (isSetΠ λ _ → isSetΩ⁺) λ c → isProp→isSet (isPropΩ⁺ (IsClass c))

  -- (C1) a sheaf at level ℓ+1, with no assumption
  sheafX : isSheaf (ℓ-suc ℓ) X
  sheafX = isSheafΣnull (isSheafΠ λ _ → isSheafHProp♯ {ℓ-suc ℓ} {ℓ-suc ℓ})
    (λ c → IsClass c .fst) (λ c → IsClass c .snd)

  -- identity of X as a truth value of level ℓ+1
  infix 20 _≈X_
  _≈X_ : X → X → Ω⁺
  (c , _) ≈X (d , _) = ∀⁺ λ y → c y ⇔⁺ d y

  ≈X→≡ : {u v : X} → ⟨ u ≈X v ⟩♯ → u ≡ v
  ≈X→≡ h = Σ≡Prop (λ c → isPropΩ⁺ (IsClass c)) (funExt λ y → Ω⁺≡ (h y .fst) (h y .snd))

  ≡→≈X : {u v : X} → u ≡ v → ⟨ u ≈X v ⟩♯
  ≡→≈X {u} e = subst (λ v → ⟨ u ≈X v ⟩♯) e λ y → (λ p → p) , (λ p → p)

  stableX : (u v : X) → ((u ≡ v → ⊥₀) → ⊥₀) → u ≡ v
  stableX u v nn = ≈X→≡ (stable (u ≈X v) λ k → nn λ e → k (≡→≈X e))

  -- (C2) η is E-injective and ¬¬-surjective
  related : (x y : Y) → ⟨ E x y ⟩♯ → η x ≡ η y
  related x y r = ≈X→≡ λ z → (λ rxz → transitive y x z (symmetric x y r) rxz) , (λ ryz → transitive x y z r ryz)

  effective : (x y : Y) → η x ≡ η y → ⟨ E x y ⟩♯
  effective x y e = ≡→≈X e y .snd (reflexive y)

  η-eq : (x y : Y) → (η x ≈X η y) ≡ E x y
  η-eq x y = Ω⁺≡ (λ h → h y .snd (reflexive y))
    λ r z → (λ rxz → transitive y x z (symmetric x y r) rxz) , (λ ryz → transitive x y z r ryz)

  cover : (u : X) → ((Σ[ x ∶ Y ] (η x ≡ u)) → ⊥₀) → ⊥₀
  cover (c , h) k = h (rec₁ isProp⊥ λ w → k (w .fst , ≈X→≡ λ y → (w .snd y .snd) , (w .snd y .fst)))

  -- (C4) quantifiers over X reduce to quantifiers over Y
  ∀X ∃X : (X → Ω⁺) → Ω⁺
  ∀X F = ∀⁺ λ x → F (η x)
  ∃X F = ∃⁺ λ x → F (η x)

  ∀X-elim : {F : X → Ω⁺} → ⟨ ∀X F ⟩♯ → (u : X) → ⟨ F u ⟩♯
  ∀X-elim {F} h u = stable (F u) λ k → cover u λ v → k (subst (λ u → ⟨ F u ⟩♯) (v .snd) (h (v .fst)))

  ∃X-intro : {F : X → Ω⁺} (u : X) → ⟨ F u ⟩♯ → ⟨ ∃X F ⟩♯
  ∃X-intro {F} u f k = cover u λ v → k ∣ v .fst , subst (λ u → ⟨ F u ⟩♯) (sym (v .snd)) f ∣₁

  -- (C3) extraction by comprehension, with no assumption
  extraction : (φ : X → Ω⁺) → ((u v : X) → ⟨ φ u ⟩♯ → ⟨ φ v ⟩♯ → u ≡ v)
             → ((Σ[ u ∶ X ] ⟨ φ u ⟩♯ → ⊥₀) → ⊥₀) → Σ[ u ∶ X ] ⟨ φ u ⟩♯
  extraction φ unique nn = u₀ , stable (φ u₀) λ k → nn λ w → cover (w .fst) λ v →
      k (subst (λ u → ⟨ φ u ⟩♯) (sym (fix w v)) (w .snd))
    where
    -- the class of the y related to every representative of the described element
    c₀ : Y → Ω⁺
    c₀ y = ∀⁺ λ x → φ (η x) ⇒⁺ E x y
    agree : (w : Σ[ u ∶ X ] ⟨ φ u ⟩♯) (v : Σ[ x ∶ Y ] (η x ≡ w .fst)) (y : Y)
          → ⟨ c₀ y ⇔⁺ E (v .fst) y ⟩♯
    agree w v y = (λ f → f (v .fst) (subst (λ u → ⟨ φ u ⟩♯) (sym (v .snd)) (w .snd)))
                , (λ r x px → transitive x (v .fst) y
                    (effective x (v .fst) (unique (η x) (w .fst) px (w .snd) ∙ sym (v .snd))) r)
    sing : ⟨ IsClass c₀ ⟩♯
    sing k = nn λ w → cover (w .fst) λ v → k ∣ v .fst , agree w v ∣₁
    u₀ : X
    u₀ = c₀ , sing
    fix : (w : Σ[ u ∶ X ] ⟨ φ u ⟩♯) (v : Σ[ x ∶ Y ] (η x ≡ w .fst)) → u₀ ≡ w .fst
    fix w v = ≈X→≡ (agree w v) ∙ v .snd

  -- (C4) the truth-value object over X: carrier at ℓ+2, truth values at ℓ+1
  truthX : TruthValues X Ω⁺ (ℓ-suc ℓ)
  truthX = record
    { isSetΩ = isSetΩ⁺
    ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = isPropΩ⁺
    ; Ω-ext = Ω⁺≡
    ; ⊤ = ⊤⁺ ; ⊥ = ⊥⁺ ; _∧_ = _∧⁺_ ; _∨_ = _∨⁺_ ; _⇒_ = _⇒⁺_
    ; ⊤-in = tt* ; ⊥-out = ⊥*-rec
    ; ∧-in = _,_ ; ∧-fst = fst ; ∧-snd = snd
    ; ∨-inl = λ a k → k ∣ inl a ∣₁ ; ∨-inr = λ b k → k ∣ inr b ∣₁
    ; ∨-elim = λ {a} {b} {c} f g nn → stable c λ nc →
        nn (rec₁ isProp⊥ (⊎-rec (λ x → nc (f x)) (λ y → nc (g y))))
    ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
    ; ∃[_] = ∃X ; ∀[_] = ∀X
    ; ∃-intro = λ {f} x → ∃X-intro {f} x
    ; ∃-elim = λ {f} {c} g nn → stable c λ nc → nn (rec₁ isProp⊥ λ u → nc (g (η (u .fst)) (u .snd)))
    ; ∀-intro = λ f x → f (η x) ; ∀-elim = λ {f} h → ∀X-elim {f} h }

  -- (C5) membership pulled back along η
  module Membership (M : Y → Y → Ω⁺)
    (M-left  : {x x' y : Y} → ⟨ E x x' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x' y ⟩♯)
    (M-right : {x y y' : Y} → ⟨ E y y' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x y' ⟩♯) where

    infix 20 _∈X_
    _∈X_ : X → X → Ω⁺
    (c , _) ∈X (d , _) = ∀⁺ λ x → ∀⁺ λ y → c x ⇒⁺ d y ⇒⁺ M x y

    mem-η : (x y : Y) → (η x ∈X η y) ≡ M x y
    mem-η x y = Ω⁺≡ (λ f → f x y (reflexive x) (reflexive y))
      λ m x' y' e e' → M-right {x'} {y} {y'} e' (M-left {x} {x'} {y} e m)

    𝒮X : ZFStructure (ℓ-suc (ℓ-suc ℓ)) Ω⁺
    𝒮X = record { S = X ; isSetS = isSetX ; _≈ˢ_ = _≈X_ ; _∈ˢ_ = _∈X_ }
