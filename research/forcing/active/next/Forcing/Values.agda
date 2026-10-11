{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import FOL.Syntax using ( Formula; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine )
open import Forcing.Doctrine.Frame using ( NegLogic; Site; Frame; Filter; Env; cons )
import Forcing.Doctrine.Regular

module Forcing.Values {ℓΩ ℓT ℓX ℓK ℓA : Level} {L : NegLogic ℓΩ ℓT ℓX} {𝔖 : Site L} {K : Type ℓK} {ι : K → Site.N 𝔖}
  (F : Frame L 𝔖 K ι ℓA) where

open NegLogic L
open Site 𝔖
open Frame F
module D = Forcing.Doctrine.Regular F
  using ( Pred; Reg; Neg; neg-in; neg-out; lowerᶠ; Pred≡; _≤_; ⊤ᶠ; ⊥ᶠ; _∧ᶠ_; _⇒ᶠ_; _∨ᶠ_; ∀ᶠ; ∃ᶠ; module Doctrine )

private variable n m : ℕ

ε : Env ι 0
ε ()

CodeOf : ∀ {ℓc} {Code : Type ℓc} → (Code → C → Ω) → D.Pred n → Env ι n → Type (ℓ-max ℓc (ℓ-max ℓX ℓT))
CodeOf {Code = Code} _∋_ a ρ =
  Σ[ u ∶ Code ] ((p : C) → ⟨ u ∋ p ⟩ → ⟨ a .fst ρ p ⟩) × ((p : C) → ⟨ a .fst ρ p ⟩ → ⟨ u ∋ p ⟩)

isPropCodeOf : ∀ {ℓc} {Code : Type ℓc} (_∋_ : Code → C → Ω)
  → ({u v : Code} → ((p : C) → ⟨ u ∋ p ⟩ → ⟨ v ∋ p ⟩) → ((p : C) → ⟨ v ∋ p ⟩ → ⟨ u ∋ p ⟩) → u ≡ v)
  → (a : D.Pred n) (ρ : Env ι n) → isProp (CodeOf _∋_ a ρ)
isPropCodeOf _∋_ ext a ρ (u , o , i) (v , o' , i') = Σ≡Prop
  (λ w → isProp× (isPropΠ2 λ p _ → ⟨ a .fst ρ p ⟩isProp) (isPropΠ2 λ p _ → ⟨ w ∋ p ⟩isProp))
  (ext (λ p x → i' p (o p x)) (λ p y → i p (o' p y)))

record Codes (ℓc : Level) : Type (ℓ-max (ℓ-suc ℓc) (ℓ-max (ℓ-max ℓX ℓΩ) (ℓ-max ℓT ℓA))) where
  field
    Code     : Type ℓc
    _∋_      : Code → C → Ω
    code-ext : {u v : Code} → ((p : C) → ⟨ u ∋ p ⟩ → ⟨ v ∋ p ⟩) → ((p : C) → ⟨ v ∋ p ⟩ → ⟨ u ∋ p ⟩) → u ≡ v
    code-reg : (u : Code) → D.Reg (u ∋_)
    code-adm : (u : Code) → Adm {0} (λ _ → u ∋_)
    coded    : {n : ℕ} (a : D.Pred n) (ρ : Env ι n) → CodeOf _∋_ a ρ

module AtCodes {ℓc : Level} (𝒱 : Codes ℓc) where
  open Codes 𝒱

  value : D.Pred n → Env ι n → Code
  value a ρ = coded a ρ .fst

  value-out : (a : D.Pred n) (ρ : Env ι n) {p : C} → ⟨ value a ρ ∋ p ⟩ → ⟨ a .fst ρ p ⟩
  value-out a ρ {p} = coded a ρ .snd .fst p

  value-in : (a : D.Pred n) (ρ : Env ι n) {p : C} → ⟨ a .fst ρ p ⟩ → ⟨ value a ρ ∋ p ⟩
  value-in a ρ {p} = coded a ρ .snd .snd p

  ⌜_⌝ : Code → D.Pred 0
  ⌜ u ⌝ = (λ _ → u ∋_) , (λ _ → code-reg u) , code-adm u

  infix 4 _≤ᶜ_
  _≤ᶜ_ : Code → Code → Type (ℓ-max ℓX ℓT)
  u ≤ᶜ v = (p : C) → ⟨ u ∋ p ⟩ → ⟨ v ∋ p ⟩

  ⊤ᶜ ⊥ᶜ : Code
  ⊤ᶜ = value D.⊤ᶠ ε
  ⊥ᶜ = value D.⊥ᶠ ε

  _∧ᶜ_ _⇒ᶜ_ _∨ᶜ_ : Code → Code → Code
  u ∧ᶜ v = value (⌜ u ⌝ D.∧ᶠ ⌜ v ⌝) ε
  u ⇒ᶜ v = value (⌜ u ⌝ D.⇒ᶠ ⌜ v ⌝) ε
  u ∨ᶜ v = value (⌜ u ⌝ D.∨ᶠ ⌜ v ⌝) ε

  codes : Iso Code (D.Pred 0)
  codes = iso ⌜_⌝ (λ a → value a ε)
    (λ a → D.Pred≡ (λ ρ p x → subst (λ σ → ⟨ a .fst σ p ⟩) (funExt λ ()) (value-out a ε x))
                   (λ ρ p x → value-in a ε (subst (λ σ → ⟨ a .fst σ p ⟩) (funExt λ ()) x)))
    (λ u → code-ext (λ p → value-out ⌜ u ⌝ ε) (λ p → value-in ⌜ u ⌝ ε))

  reads : (a : D.Pred n) (ρ : Env ι n) → a .fst ρ ≡ (value a ρ ∋_)
  reads a ρ = funExt λ p → Ω-ext (value-in a ρ) (value-out a ρ)

  value-congr : (a : D.Pred n) (b : D.Pred m) (ρ : Env ι n) (σ : Env ι m) → a .fst ρ ≡ b .fst σ → value a ρ ≡ value b σ
  value-congr a b ρ σ e = code-ext
    (λ p x → value-in b σ (subst (λ f → ⟨ f p ⟩) e (value-out a ρ x)))
    (λ p y → value-in a ρ (subst (λ f → ⟨ f p ⟩) (sym e) (value-out b σ y)))

  value-⊤ : (ρ : Env ι n) → value D.⊤ᶠ ρ ≡ ⊤ᶜ
  value-⊤ ρ = value-congr D.⊤ᶠ D.⊤ᶠ ρ ε refl

  value-⊥ : (ρ : Env ι n) → value D.⊥ᶠ ρ ≡ ⊥ᶜ
  value-⊥ ρ = value-congr D.⊥ᶠ D.⊥ᶠ ρ ε refl

  value-∧ : (a b : D.Pred n) (ρ : Env ι n) → value (a D.∧ᶠ b) ρ ≡ value a ρ ∧ᶜ value b ρ
  value-∧ a b ρ = value-congr (a D.∧ᶠ b) (⌜ value a ρ ⌝ D.∧ᶠ ⌜ value b ρ ⌝) ρ ε
    (λ i p → reads a ρ i p ∧ reads b ρ i p)

  value-⇒ : (a b : D.Pred n) (ρ : Env ι n) → value (a D.⇒ᶠ b) ρ ≡ value a ρ ⇒ᶜ value b ρ
  value-⇒ a b ρ = value-congr (a D.⇒ᶠ b) (⌜ value a ρ ⌝ D.⇒ᶠ ⌜ value b ρ ⌝) ρ ε
    (λ i p → Π (λ q → Below q p ⇒ (reads a ρ i q ⇒ reads b ρ i q)))

  value-∨ : (a b : D.Pred n) (ρ : Env ι n) → value (a D.∨ᶠ b) ρ ≡ value a ρ ∨ᶜ value b ρ
  value-∨ a b ρ = value-congr (a D.∨ᶠ b) (⌜ value a ρ ⌝ D.∨ᶠ ⌜ value b ρ ⌝) ρ ε
    (λ i → D.Neg (λ p → D.Neg (reads a ρ i) p ∧ D.Neg (reads b ρ i) p))

  value-∀-lb : (a : D.Pred (suc n)) (ρ : Env ι n) (x : N) → value (D.∀ᶠ a) ρ ≤ᶜ value a (cons ι x ρ)
  value-∀-lb a ρ x p m = value-in a (cons ι x ρ) (Π-elim (value-out (D.∀ᶠ a) ρ m) x)

  value-∀-glb : (a : D.Pred (suc n)) (ρ : Env ι n) (w : Code)
              → ((x : N) → w ≤ᶜ value a (cons ι x ρ)) → w ≤ᶜ value (D.∀ᶠ a) ρ
  value-∀-glb a ρ w h p m = value-in (D.∀ᶠ a) ρ (Π-intro λ x → value-out a (cons ι x ρ) (h x p m))

  value-∃-ub : (a : D.Pred (suc n)) (ρ : Env ι n) (x : N) → value a (cons ι x ρ) ≤ᶜ value (D.∃ᶠ a) ρ
  value-∃-ub a ρ x p m = value-in (D.∃ᶠ a) ρ (D.neg-in λ q c y →
    D.neg-out (Π-elim y x) q (below-refl c) (D.lowerᶠ a (cons ι x ρ) p q c (value-out a (cons ι x ρ) m)))

  value-∃-lub : (a : D.Pred (suc n)) (ρ : Env ι n) (w : Code)
              → ((x : N) → value a (cons ι x ρ) ≤ᶜ w) → value (D.∃ᶠ a) ρ ≤ᶜ w
  value-∃-lub a ρ w h p m = snd (code-reg w) p (D.neg-in λ q c nw →
    D.neg-out (value-out (D.∃ᶠ a) ρ m) q c (Π-intro λ x → D.neg-in λ r d ar →
      D.neg-out nw r d (h x r (value-in a (cons ι x ρ) ar))))

  value-top : (a : D.Pred n) (ρ : Env ι n)
            → (value a ρ ≡ ⊤ᶜ → (p : C) → ⟨ a .fst ρ p ⟩) × (((p : C) → ⟨ a .fst ρ p ⟩) → value a ρ ≡ ⊤ᶜ)
  value-top a ρ = (λ e p → value-out a ρ (subst (λ u → ⟨ u ∋ p ⟩) (sym e) (value-in D.⊤ᶠ ε ⊤-in))) ,
    λ h → code-ext (λ p _ → value-in D.⊤ᶠ ε ⊤-in) (λ p _ → value-in a ρ (h p))

  valid-top : (a : D.Pred n)
            → (D.⊤ᶠ D.≤ a → (ρ : Env ι n) → value a ρ ≡ ⊤ᶜ) × (((ρ : Env ι n) → value a ρ ≡ ⊤ᶜ) → D.⊤ᶠ D.≤ a)
  valid-top a = (λ v ρ → snd (value-top a ρ) λ p → v ρ p ⊤-in) , λ h ρ p _ → fst (value-top a ρ) (h ρ) p

  module AtFilter (𝒻 : Filter L Below) where
    open Filter 𝒻 using ( G-inh; Gt; gt-in )

    factor : (a : D.Pred n) (ρ : Env ι n) → Gt (a .fst ρ) ≡ Gt (value a ρ ∋_)
    factor a ρ = cong Gt (reads a ρ)

    top-true : (a : D.Pred n) (ρ : Env ι n) → value a ρ ≡ ⊤ᶜ → ⟨ Gt (a .fst ρ) ⟩
    top-true a ρ e = gt-in λ H → G-inh λ p g → H p g (fst (value-top a ρ) e p)

  module AtDoctrine (memReg : (x y : N) → D.Reg (memF x y)) (eqReg : (x y : N) → D.Reg (eqF x y)) where
    open Hyperdoctrine (D.Doctrine.forcing memReg eqReg) using ( ⟦_⟧ )

    law-∧ : (φ ψ : Formula K n) (ρ : Env ι n) → value ⟦ φ ∧̇ ψ ⟧ ρ ≡ value ⟦ φ ⟧ ρ ∧ᶜ value ⟦ ψ ⟧ ρ
    law-∧ φ ψ = value-∧ ⟦ φ ⟧ ⟦ ψ ⟧
    law-∨ : (φ ψ : Formula K n) (ρ : Env ι n) → value ⟦ φ ∨̇ ψ ⟧ ρ ≡ value ⟦ φ ⟧ ρ ∨ᶜ value ⟦ ψ ⟧ ρ
    law-∨ φ ψ = value-∨ ⟦ φ ⟧ ⟦ ψ ⟧
    law-⇒ : (φ ψ : Formula K n) (ρ : Env ι n) → value ⟦ φ ⇒̇ ψ ⟧ ρ ≡ value ⟦ φ ⟧ ρ ⇒ᶜ value ⟦ ψ ⟧ ρ
    law-⇒ φ ψ = value-⇒ ⟦ φ ⟧ ⟦ ψ ⟧
    law-⊥ : (ρ : Env ι n) → value ⟦ ⊥̇ ⟧ ρ ≡ ⊥ᶜ
    law-⊥ = value-⊥
    law-∃-ub : (φ : Formula K (suc n)) (ρ : Env ι n) (x : N) → value ⟦ φ ⟧ (cons ι x ρ) ≤ᶜ value ⟦ ∃̇ φ ⟧ ρ
    law-∃-ub φ = value-∃-ub ⟦ φ ⟧
    law-∀-lb : (φ : Formula K (suc n)) (ρ : Env ι n) (x : N) → value ⟦ ∀̇ φ ⟧ ρ ≤ᶜ value ⟦ φ ⟧ (cons ι x ρ)
    law-∀-lb φ = value-∀-lb ⟦ φ ⟧
