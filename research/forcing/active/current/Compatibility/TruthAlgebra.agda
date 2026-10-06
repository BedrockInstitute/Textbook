{-# OPTIONS --cubical --safe --guardedness #-}

module Compatibility.TruthAlgebra where

open import Base.Prelude hiding ( _⊓_; _⊔_; _⇒_; ¬_; ⊤; ⊥ )
open import Base.Prelude using () renaming ( _⊓_ to _⊓ᴾ_; _⊔_ to _⊔ᴾ_; _⇒_ to _⇒ᴾ_; ¬_ to ¬ᴾ_; ⊤ to ⊤ᴾ )

record TruthAlgebra (ℓ ℓ' : Level) : Type (ℓ-suc (ℓ-max ℓ ℓ')) where
  field
    Ω      : Type ℓ'
    isSetΩ : isSet Ω
    _⊓_ _⊔_ _⇒_ : Ω → Ω → Ω
    ¬_     : Ω → Ω
    ⊤ ⊥    : Ω
    ⋀ ⋁    : (A : Type ℓ) → (A → Ω) → Ω

  infixr 12 _⊓_ _⊔_
  infixr 10 _⇒_
  infix  13 ¬_

hPropAlgebra : ∀ ℓ → TruthAlgebra ℓ (ℓ-suc ℓ)
hPropAlgebra ℓ = record
  { Ω      = hProp ℓ
  ; isSetΩ = isSetHProp
  ; _⊓_    = _⊓ᴾ_
  ; _⊔_    = _⊔ᴾ_
  ; _⇒_    = _⇒ᴾ_
  ; ¬_     = ¬ᴾ_
  ; ⊤      = ⊤ᴾ
  ; ⊥      = ⊥* , isProp⊥*
  ; ⋀      = λ A P → ∀[]-syntax P
  ; ⋁      = λ A P → ∃[]-syntax P }
