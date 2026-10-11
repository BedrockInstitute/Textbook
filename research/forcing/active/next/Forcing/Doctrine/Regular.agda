{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Subst )
open import Forcing.Doctrine.Frame using ( NegLogic; Site; Frame; Env; cons; env; ev-sub; env-⇑; env-wk )

module Forcing.Doctrine.Regular {ℓΩ ℓT ℓX ℓK ℓA : Level} {L : NegLogic ℓΩ ℓT ℓX} {𝔖 : Site L} {K : Type ℓK} {ι : K → Site.N 𝔖}
  (F : Frame L 𝔖 K ι ℓA) where

open NegLogic L public
open Site 𝔖 public
open Frame F public

private variable n m k : ℕ

Neg : (C → Ω) → C → Ω
Neg f p = Π (λ q → Below q p ⇒ (f q ⇒ ⊥))

neg-in : {f : C → Ω} {p : C} → ((q : C) → ⟨ Below q p ⟩ → ⟨ f q ⟩ → ⊥₀) → ⟨ Neg f p ⟩
neg-in h = Π-intro λ q → ⇒-intro λ b → ⇒-intro λ x → ⊥₀-rec (h q b x)

neg-out : {f : C → Ω} {p : C} → ⟨ Neg f p ⟩ → (q : C) → ⟨ Below q p ⟩ → ⟨ f q ⟩ → ⊥₀
neg-out h q b x = ⊥-out (⇒-elim (⇒-elim (Π-elim h q) b) x)

Lower Closed Reg : (C → Ω) → Type (ℓ-max ℓX ℓT)
Lower f = (p q : C) → ⟨ Below q p ⟩ → ⟨ f p ⟩ → ⟨ f q ⟩
Closed f = (p : C) → ⟨ Neg (Neg f) p ⟩ → ⟨ f p ⟩
Reg f = Lower f × Closed f

isPropReg : (f : C → Ω) → isProp (Reg f)
isPropReg f = isProp× (isPropΠ4 λ _ q _ _ → ⟨ f q ⟩isProp) (isPropΠ2 λ p _ → ⟨ f p ⟩isProp)
  where open import Cubical.Foundations.HLevels using ( isPropΠ4; isProp× )

neg-lower : (f : C → Ω) → Lower (Neg f)
neg-lower f p q b h = neg-in λ r c x → neg-out h r (below-trans c b) x

neg-closed : (f : C → Ω) → Lower f → Closed (Neg f)
neg-closed f lf p h = neg-in λ q b x → neg-out h q b
  (neg-in λ r c y → neg-out y r (below-refl c) (lf q r c x))

neg-reg : (f : C → Ω) → Lower f → Reg (Neg f)
neg-reg f lf = neg-lower f , neg-closed f lf

Pred : ℕ → Type (ℓ-max (ℓ-max (ℓ-max ℓX ℓΩ) ℓT) ℓA)
Pred n = Σ[ a ∶ (Env ι n → C → Ω) ] ((ρ : Env ι n) → Reg (a ρ)) × Adm a

isPropPredProof : (a : Env ι n → C → Ω) → isProp (((ρ : Env ι n) → Reg (a ρ)) × Adm a)
isPropPredProof a = isProp× (isPropΠ λ ρ → isPropReg (a ρ)) (isPropAdm a)
  where open import Cubical.Foundations.HLevels using ( isProp× )

Pred≡' : {a b : Pred n} → a .fst ≡ b .fst → a ≡ b
Pred≡' = Σ≡Prop isPropPredProof

Pred≡ : {a b : Pred n} → ((ρ : Env ι n) (p : C) → ⟨ a .fst ρ p ⟩ → ⟨ b .fst ρ p ⟩)
      → ((ρ : Env ι n) (p : C) → ⟨ b .fst ρ p ⟩ → ⟨ a .fst ρ p ⟩) → a ≡ b
Pred≡ f g = Pred≡' (funExt λ ρ → funExt λ p → Ω-ext (f ρ p) (g ρ p))

lowerᶠ : (a : Pred n) (ρ : Env ι n) → Lower (a .fst ρ)
lowerᶠ a ρ = a .snd .fst ρ .fst

closed : (a : Pred n) (ρ : Env ι n) → Closed (a .fst ρ)
closed a ρ = a .snd .fst ρ .snd

_≤_ : Pred n → Pred n → Type (ℓ-max ℓX ℓT)
a ≤ b = (ρ : Env ι _) (p : C) → ⟨ a .fst ρ p ⟩ → ⟨ b .fst ρ p ⟩

⊤ᶠ ⊥ᶠ : Pred n
⊤ᶠ = (λ _ _ → ⊤) , (λ ρ → (λ _ _ _ _ → ⊤-in) , (λ _ _ → ⊤-in)) , adm-⊤
⊥ᶠ = (λ _ → Neg (λ _ → ⊤)) , (λ ρ → neg-reg (λ _ → ⊤) (λ _ _ _ _ → ⊤-in)) , adm-neg adm-⊤

_∧ᶠ_ _⇒ᶠ_ _∨ᶠ_ : Pred n → Pred n → Pred n
a ∧ᶠ b = (λ ρ p → a .fst ρ p ∧ b .fst ρ p) , (λ ρ →
  (λ p q c x → ∧-in (lowerᶠ a ρ p q c (∧-fst x)) (lowerᶠ b ρ p q c (∧-snd x))) ,
  (λ p h → ∧-in (closed a ρ p (neg-in λ q c y → neg-out h q c (neg-in λ r d z → neg-out y r d (∧-fst z))))
                (closed b ρ p (neg-in λ q c y → neg-out h q c (neg-in λ r d z → neg-out y r d (∧-snd z)))))) ,
  adm-∧ (a .snd .snd) (b .snd .snd)
a ⇒ᶠ b = (λ ρ p → Π (λ q → Below q p ⇒ (a .fst ρ q ⇒ b .fst ρ q))) , (λ ρ →
  (λ p q c x → Π-intro λ r → ⇒-intro λ d → ⇒-elim (Π-elim x r) (below-trans d c)) ,
  (λ p h → Π-intro λ q → ⇒-intro λ c → ⇒-intro λ y → closed b ρ q
     (neg-in λ r d z → neg-out h r (below-trans d c)
        (neg-in λ s e w → neg-out z s e
           (⇒-elim (⇒-elim (Π-elim w s) (below-refl e)) (lowerᶠ a ρ q s (below-trans e d) y)))))) ,
  adm-⇒ (a .snd .snd) (b .snd .snd)
a ∨ᶠ b = (λ ρ → Neg (λ p → Neg (a .fst ρ) p ∧ Neg (b .fst ρ) p)) ,
  (λ ρ → neg-reg _ λ p q c x → ∧-in (neg-lower _ p q c (∧-fst x)) (neg-lower _ p q c (∧-snd x))) ,
  adm-neg (adm-∧ (adm-neg (a .snd .snd)) (adm-neg (b .snd .snd)))

∀ᶠ ∃ᶠ : Pred (suc n) → Pred n
∀ᶠ a = (λ ρ p → Π (λ x → a .fst (cons ι x ρ) p)) , (λ ρ →
  (λ p q c h → Π-intro λ x → lowerᶠ a (cons ι x ρ) p q c (Π-elim h x)) ,
  (λ p h → Π-intro λ x → closed a (cons ι x ρ) p
     (neg-in λ q c y → neg-out h q c (neg-in λ r d z → neg-out y r d (Π-elim z x))))) ,
  adm-∀ (a .snd .snd)
∃ᶠ a = (λ ρ → Neg (λ q → Π (λ x → Neg (a .fst (cons ι x ρ)) q))) ,
  (λ ρ → neg-reg _ λ p q c h → Π-intro λ x → neg-lower _ p q c (Π-elim h x)) ,
  adm-neg (adm-∀ (adm-neg (a .snd .snd)))

_[_]ᶠ : Pred n → Subst {K = K} n m → Pred m
a [ σ ]ᶠ = (λ ρ → a .fst (env ι σ ρ)) , (λ ρ → a .snd .fst (env ι σ ρ)) , adm-sub (a .snd .snd) σ

module Doctrine (memReg : (x y : N) → Reg (memF x y)) (eqReg : (x y : N) → Reg (eqF x y)) where

  ∈ᶠ ≈ᶠ : Pred 2
  ∈ᶠ = (λ ρ → memF (ρ zero) (ρ (suc zero))) , (λ ρ → memReg (ρ zero) (ρ (suc zero))) , adm-∈
  ≈ᶠ = (λ ρ → eqF (ρ zero) (ρ (suc zero))) , (λ ρ → eqReg (ρ zero) (ρ (suc zero))) , adm-≈

  forcing : Hyperdoctrine K (ℓ-max (ℓ-max (ℓ-max ℓX ℓΩ) ℓT) ℓA) (ℓ-max ℓX ℓT)
  forcing = record
    { Pred      = Pred
    ; isSetPred = isSetΣ (isSetΠ2 λ _ _ → isSetΩ) (λ a → isProp→isSet (isPropPredProof a))
    ; _≤_       = _≤_
    ; isProp≤   = λ {_} {a} {b} → isPropΠ3 λ ρ p _ → ⟨ b .fst ρ p ⟩isProp
    ; ≤-refl    = λ ρ p x → x
    ; ≤-trans   = λ f g ρ p x → g ρ p (f ρ p x)
    ; ≤-antisym = λ f g → Pred≡ f g
    ; ⊤ = ⊤ᶠ ; ⊥ = ⊥ᶠ ; _∧_ = _∧ᶠ_ ; _∨_ = _∨ᶠ_ ; _⇒_ = _⇒ᶠ_
    ; ⊤-max     = λ ρ p _ → ⊤-in
    ; ⊥-min     = λ {_} {a} ρ p x → closed a ρ p (neg-in λ q c _ → neg-out x q c ⊤-in)
    ; ∧-intro   = λ f g ρ p x → ∧-in (f ρ p x) (g ρ p x)
    ; ∧-fst     = λ ρ p → ∧-fst
    ; ∧-snd     = λ ρ p → ∧-snd
    ; ∨-inl     = λ {_} {a} ρ p x → neg-in λ q c y →
        neg-out (∧-fst y) q (below-refl c) (lowerᶠ a ρ p q c x)
    ; ∨-inr     = λ {_} {_} {b} ρ p x → neg-in λ q c y →
        neg-out (∧-snd y) q (below-refl c) (lowerᶠ b ρ p q c x)
    ; ∨-elim    = λ {_} {a} {b} {c} f g ρ p x → closed c ρ p (neg-in λ q d y → neg-out x q d
        (∧-in (neg-in λ r e z → neg-out y r e (f ρ r z)) (neg-in λ r e z → neg-out y r e (g ρ r z))))
    ; ⇒-intro   = λ {_} {a} {b} {c} f ρ p x → Π-intro λ q → ⇒-intro λ d → ⇒-intro λ y →
        f ρ q (∧-in (lowerᶠ c ρ p q d x) y)
    ; ⇒-elim    = λ {_} {a} {b} ρ p x → closed b ρ p (neg-in λ q d y →
        neg-out y q (below-refl d)
          (⇒-elim (⇒-elim (Π-elim (∧-fst x) q) d) (lowerᶠ a ρ p q d (∧-snd x))))
    ; _[_]      = _[_]ᶠ
    ; []-mono   = λ σ f ρ p → f (env ι σ ρ) p
    ; []-id     = λ a → Pred≡' refl
    ; []-comp   = λ a σ τ → Pred≡' (funExt λ ρ → cong (a .fst) (funExt λ i → sym (ev-sub ι (σ i) τ ρ)))
    ; []-⊤      = λ σ → Pred≡' refl
    ; []-⊥      = λ σ → Pred≡' refl
    ; []-∧      = λ a b σ → Pred≡' refl
    ; []-∨      = λ a b σ → Pred≡' refl
    ; []-⇒      = λ a b σ → Pred≡' refl
    ; ∃[_]      = ∃ᶠ
    ; ∀[_]      = ∀ᶠ
    ; ∃-unit    = λ a ρ p x → neg-in λ q c h →
        neg-out (Π-elim h (ρ zero)) q (below-refl c)
          (lowerᶠ a _ p q c (subst (λ r → ⟨ a .fst r p ⟩) (sym (env-wk ι ρ)) x))
    ; ∃-elim    = λ {_} {a} {b} f ρ p x → closed b ρ p (neg-in λ q c y → neg-out x q c
        (Π-intro λ z → neg-in λ r d w → neg-out y r d (f (cons ι z ρ) r w)))
    ; ∀-counit  = λ a ρ p h → subst (λ r → ⟨ a .fst r p ⟩) (env-wk ι ρ) (Π-elim h (ρ zero))
    ; ∀-intro   = λ f ρ p x → Π-intro λ z → f (cons ι z ρ) p x
    ; BC-∃      = λ a σ → Pred≡' (funExt λ ρ → cong (λ F → Neg (λ q → Π (λ x → Neg (F x) q)))
        (funExt λ x → cong (a .fst) (sym (env-⇑ ι σ x ρ))))
    ; BC-∀      = λ a σ → Pred≡' (funExt λ ρ → funExt λ p → cong (λ F → Π (λ x → F x p))
        (funExt λ x → cong (a .fst) (sym (env-⇑ ι σ x ρ))))
    ; ∈         = ∈ᶠ
    ; ≈         = ≈ᶠ
    }
    where open import Cubical.Foundations.HLevels using ( isSetΠ2; isPropΠ3 )

  open Hyperdoctrine forcing using ( isBoolean )

  boolean : isBoolean
  boolean a ρ p _ = neg-in λ q c y → neg-out (∧-snd y) q (below-refl c)
    (Π-intro λ r → ⇒-intro λ d → ⇒-intro λ z →
       ⊥₀-rec (neg-out (∧-fst y) r d z))
