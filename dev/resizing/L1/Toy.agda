{-# OPTIONS --cubical --safe #-}
-- Acceptance instance 3: a toy Boolean hyperdoctrine whose fibres are the
-- two-element Boolean algebra.  Reindexing is the identity and ∃ = ∀ = id.
-- It only tests the shape of the interface (no carrier is involved).
module L1.Toy where

open import Cubical.Foundations.Prelude hiding (_∧_; _∨_)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool; true; false; isSetBool; _and_; _or_; not)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Data.Empty as ⊥₀ using () renaming (⊥ to Empty)

open import L1.Hyperdoctrine

private
  _≤ᵇ_ : Bool → Bool → Type
  false ≤ᵇ b = Unit
  true ≤ᵇ true = Unit
  true ≤ᵇ false = Empty

  isProp≤ᵇ : (a b : Bool) → isProp (a ≤ᵇ b)
  isProp≤ᵇ false b = isPropUnit
  isProp≤ᵇ true true = isPropUnit
  isProp≤ᵇ true false = ⊥₀.isProp⊥

  _⇒ᵇ_ : Bool → Bool → Bool
  a ⇒ᵇ b = not a or b

  refl≤ : (a : Bool) → a ≤ᵇ a
  refl≤ false = tt
  refl≤ true = tt

  trans≤ : (a b c : Bool) → a ≤ᵇ b → b ≤ᵇ c → a ≤ᵇ c
  trans≤ false b c _ _ = tt
  trans≤ true true true _ _ = tt
  trans≤ true true false _ ()
  trans≤ true false c () _

  antisym≤ : (a b : Bool) → a ≤ᵇ b → b ≤ᵇ a → a ≡ b
  antisym≤ false false _ _ = refl
  antisym≤ true true _ _ = refl
  antisym≤ false true _ ()
  antisym≤ true false () _

  top : (a : Bool) → a ≤ᵇ true
  top false = tt
  top true = tt

  ∧I : (a b c : Bool) → c ≤ᵇ a → c ≤ᵇ b → c ≤ᵇ (a and b)
  ∧I a b false _ _ = tt
  ∧I true true true _ _ = tt
  ∧I false b true () _
  ∧I true false true _ ()

  ∧1 : (a b : Bool) → (a and b) ≤ᵇ a
  ∧1 false b = tt
  ∧1 true b = top-or b
    where top-or : (b : Bool) → b ≤ᵇ true
          top-or = top

  ∧2 : (a b : Bool) → (a and b) ≤ᵇ b
  ∧2 false b = tt
  ∧2 true b = refl≤ b

  ∨1 : (a b : Bool) → a ≤ᵇ (a or b)
  ∨1 false b = tt
  ∨1 true b = tt

  ∨2 : (a b : Bool) → b ≤ᵇ (a or b)
  ∨2 false b = refl≤ b
  ∨2 true b = top b

  ∨E : (a b c : Bool) → a ≤ᵇ c → b ≤ᵇ c → (a or b) ≤ᵇ c
  ∨E false b c _ g = g
  ∨E true b c f _ = f

  ⇒I : (a b c : Bool) → (c and a) ≤ᵇ b → c ≤ᵇ (a ⇒ᵇ b)
  ⇒I a b false _ = tt
  ⇒I false b true _ = tt
  ⇒I true b true f = f

  ⇒E : (a b : Bool) → ((a ⇒ᵇ b) and a) ≤ᵇ b
  ⇒E false b = ∧1false (not false or b)
    where ∧1false : (x : Bool) → (x and false) ≤ᵇ b
          ∧1false false = tt
          ∧1false true = tt
  ⇒E true false = tt
  ⇒E true true = tt

  em : (a : Bool) → true ≤ᵇ (a or (a ⇒ᵇ false))
  em false = tt
  em true = tt

toy : Hyperdoctrine Unit ℓ-zero ℓ-zero
toy = record
  { P = λ _ → Bool ; isSetP = isSetBool
  ; _≤_ = _≤ᵇ_ ; isProp≤ = λ {_} {a} {b} → isProp≤ᵇ a b
  ; ≤-refl = λ {_} {a} → refl≤ a ; ≤-trans = λ {_} {a} {b} {c} → trans≤ a b c
  ; ≤-antisym = λ {_} {a} {b} → antisym≤ a b
  ; ⊤ = true ; ⊥ = false ; _∧_ = _and_ ; _∨_ = _or_ ; _⇒_ = _⇒ᵇ_
  ; ⊤-max = λ {_} {a} → top a ; ⊥-min = tt
  ; ∧-intro = λ {_} {a} {b} {c} → ∧I a b c
  ; ∧-fst = λ {_} {a} {b} → ∧1 a b ; ∧-snd = λ {_} {a} {b} → ∧2 a b
  ; ∨-inl = λ {_} {a} {b} → ∨1 a b ; ∨-inr = λ {_} {a} {b} → ∨2 a b
  ; ∨-elim = λ {_} {a} {b} {c} → ∨E a b c
  ; ⇒-intro = λ {_} {a} {b} {c} → ⇒I a b c ; ⇒-elim = λ {_} {a} {b} → ⇒E a b
  ; _[_] = λ a σ → a
  ; []-mono = λ σ f → f ; []-id = λ a → refl ; []-comp = λ a σ τ → refl
  ; []-⊤ = λ σ → refl ; []-⊥ = λ σ → refl
  ; []-∧ = λ a b σ → refl ; []-∨ = λ a b σ → refl ; []-⇒ = λ a b σ → refl
  ; ∃ᴴ = λ a → a ; ∀ᴴ = λ a → a
  ; ∃-unit = λ a → refl≤ a ; ∃-elim = λ f → f
  ; ∀-counit = λ a → refl≤ a ; ∀-intro = λ f → f
  ; BC-∃ = λ a σ → refl ; BC-∀ = λ a σ → refl
  ; mem = false ; eq = true
  }

toy-boolean : Hyperdoctrine.isBoolean toy
toy-boolean a = em a
