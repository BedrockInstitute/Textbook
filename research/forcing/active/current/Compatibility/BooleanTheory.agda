{-# OPTIONS --cubical --safe --guardedness #-}

module Compatibility.BooleanTheory where

open import Base.Prelude hiding ( _⊓_; _⊔_; _⇒_; ¬_; ⊤; ⊥ )
open import Compatibility.TruthAlgebra using ( TruthAlgebra )

module BooleanAlgebra {ℓ ℓ'} (𝕋 : TruthAlgebra ℓ ℓ') where
  open TruthAlgebra 𝕋 public

  infix 4 _≤_

  _≤_ : Ω → Ω → Type ℓ'
  a ≤ b = a ⊓ b ≡ a

  isProp≤ : (a b : Ω) → isProp (a ≤ b)
  isProp≤ a b = isSetΩ (a ⊓ b) a

  record BooleanLaws : Type ℓ' where
    field
      ⊓-comm    : (a b : Ω) → (a ⊓ b) ≡ (b ⊓ a)
      ⊓-assoc   : (a b c : Ω) → ((a ⊓ b) ⊓ c) ≡ (a ⊓ (b ⊓ c))
      ⊓-idem    : (a : Ω) → (a ⊓ a) ≡ a
      ⊔-comm    : (a b : Ω) → (a ⊔ b) ≡ (b ⊔ a)
      ⊔-assoc   : (a b c : Ω) → ((a ⊔ b) ⊔ c) ≡ (a ⊔ (b ⊔ c))
      ⊔-idem    : (a : Ω) → (a ⊔ a) ≡ a
      ⊓-absorb  : (a b : Ω) → (a ⊓ (a ⊔ b)) ≡ a
      ⊔-absorb  : (a b : Ω) → (a ⊔ (a ⊓ b)) ≡ a
      ⊓-⊔-dist  : (a b c : Ω) → (a ⊓ (b ⊔ c)) ≡ ((a ⊓ b) ⊔ (a ⊓ c))
      ⊤-unit    : (a : Ω) → (a ⊓ ⊤) ≡ a
      ⊥-unit    : (a : Ω) → (a ⊔ ⊥) ≡ a
      ¬-⊓       : (a : Ω) → (a ⊓ (¬ a)) ≡ ⊥
      ¬-⊔       : (a : Ω) → (a ⊔ (¬ a)) ≡ ⊤
      ⇒-curry   : (a b c : Ω) → (a ⊓ b) ≤ c → a ≤ (b ⇒ c)
      ⇒-uncurry : (a b c : Ω) → a ≤ (b ⇒ c) → (a ⊓ b) ≤ c

  record Nondegenerate : Type ℓ' where
    field
      ⊥≢⊤ : ⊥ ≡ ⊤ → ⊥₀

  IsUpper : {A : Type ℓ} → (A → Ω) → Ω → Type (ℓ-max ℓ ℓ')
  IsUpper {A = A} f a = (x : A) → f x ≤ a

  IsLower : {A : Type ℓ} → (A → Ω) → Ω → Type (ℓ-max ℓ ℓ')
  IsLower {A = A} f a = (x : A) → a ≤ f x

  IsSup : {A : Type ℓ} → (A → Ω) → Ω → Type (ℓ-max ℓ ℓ')
  IsSup f a = IsUpper f a × ((b : Ω) → IsUpper f b → a ≤ b)

  IsInf : {A : Type ℓ} → (A → Ω) → Ω → Type (ℓ-max ℓ ℓ')
  IsInf f a = IsLower f a × ((b : Ω) → IsLower f b → b ≤ a)

  record CompleteHost : Type (ℓ-max (ℓ-suc ℓ) ℓ') where
    field
      ⋁-sup : (A : Type ℓ) (f : A → Ω) → IsSup f (⋁ A f)
      ⋀-inf : (A : Type ℓ) (f : A → Ω) → IsInf f (⋀ A f)

  module BooleanTheory (bl : BooleanLaws) where
    open BooleanLaws bl public

    ≤-refl : (a : Ω) → a ≤ a
    ≤-refl = ⊓-idem

    ≤-trans : (a b c : Ω) → a ≤ b → b ≤ c → a ≤ c
    ≤-trans a b c p q =
      cong (_⊓ c) (sym p) ∙ ⊓-assoc a b c ∙ cong (a ⊓_) q ∙ p

    ≤-antisym : (a b : Ω) → a ≤ b → b ≤ a → a ≡ b
    ≤-antisym a b p q = sym p ∙ ⊓-comm a b ∙ q

    ⊓-≤-l : (a b : Ω) → (a ⊓ b) ≤ a
    ⊓-≤-l a b =
      ⊓-assoc a b a ∙ cong (a ⊓_) (⊓-comm b a) ∙ sym (⊓-assoc a a b)
        ∙ cong (_⊓ b) (⊓-idem a)

    ⊓-≤-r : (a b : Ω) → (a ⊓ b) ≤ b
    ⊓-≤-r a b = ⊓-assoc a b b ∙ cong (a ⊓_) (⊓-idem b)

    ⊓-greatest : (a b c : Ω) → c ≤ a → c ≤ b → c ≤ (a ⊓ b)
    ⊓-greatest a b c p q = sym (⊓-assoc c a b) ∙ cong (_⊓ b) p ∙ q

    ≤-⊔-l : (a b : Ω) → a ≤ (a ⊔ b)
    ≤-⊔-l = ⊓-absorb

    ≤-⊔-r : (a b : Ω) → b ≤ (a ⊔ b)
    ≤-⊔-r a b = cong (b ⊓_) (⊔-comm a b) ∙ ⊓-absorb b a

    ⊔-least : (a b c : Ω) → a ≤ c → b ≤ c → (a ⊔ b) ≤ c
    ⊔-least a b c p q =
      ⊓-comm (a ⊔ b) c ∙ ⊓-⊔-dist c a b
        ∙ cong₂ _⊔_ (⊓-comm c a ∙ p) (⊓-comm c b ∙ q)

    ⊓-mono : (a b c d : Ω) → a ≤ c → b ≤ d → (a ⊓ b) ≤ (c ⊓ d)
    ⊓-mono a b c d p q =
      ⊓-greatest c d (a ⊓ b)
        (≤-trans (a ⊓ b) a c (⊓-≤-l a b) p)
        (≤-trans (a ⊓ b) b d (⊓-≤-r a b) q)

    ⊔-mono : (a b c d : Ω) → a ≤ c → b ≤ d → (a ⊔ b) ≤ (c ⊔ d)
    ⊔-mono a b c d p q =
      ⊔-least a b (c ⊔ d)
        (≤-trans a c (c ⊔ d) p (≤-⊔-l c d))
        (≤-trans b d (c ⊔ d) q (≤-⊔-r c d))

    ⊥-unitˡ : (a : Ω) → (⊥ ⊔ a) ≡ a
    ⊥-unitˡ a = ⊔-comm ⊥ a ∙ ⊥-unit a

    ⊤-unitˡ : (a : Ω) → (⊤ ⊓ a) ≡ a
    ⊤-unitˡ a = ⊓-comm ⊤ a ∙ ⊤-unit a

    ⊥-annihilˡ : (a : Ω) → (⊥ ⊓ a) ≡ ⊥
    ⊥-annihilˡ a = cong (⊥ ⊓_) (sym (⊥-unitˡ a)) ∙ ⊓-absorb ⊥ a

    ⊥-annihil : (a : Ω) → (a ⊓ ⊥) ≡ ⊥
    ⊥-annihil a = ⊓-comm a ⊥ ∙ ⊥-annihilˡ a

    ⊤-annihilˡ : (a : Ω) → (⊤ ⊔ a) ≡ ⊤
    ⊤-annihilˡ a = cong (⊤ ⊔_) (sym (⊤-unitˡ a)) ∙ ⊔-absorb ⊤ a

    ⊤-annihil : (a : Ω) → (a ⊔ ⊤) ≡ ⊤
    ⊤-annihil a = ⊔-comm a ⊤ ∙ ⊤-annihilˡ a

    ⊥-least : (a : Ω) → ⊥ ≤ a
    ⊥-least = ⊥-annihilˡ

    ⊤-greatest : (a : Ω) → a ≤ ⊤
    ⊤-greatest = ⊤-unit

    ≤⊥→≡⊥ : (a : Ω) → a ≤ ⊥ → a ≡ ⊥
    ≤⊥→≡⊥ a p = sym p ∙ ⊥-annihil a

    ⊔-⊓-dist : (a b c : Ω) → (a ⊔ (b ⊓ c)) ≡ ((a ⊔ b) ⊓ (a ⊔ c))
    ⊔-⊓-dist a b c = sym
      ( ⊓-⊔-dist (a ⊔ b) a c
      ∙ cong (_⊔ ((a ⊔ b) ⊓ c)) (⊓-comm (a ⊔ b) a ∙ ⊓-absorb a b)
      ∙ cong (a ⊔_) (⊓-comm (a ⊔ b) c ∙ ⊓-⊔-dist c a b)
      ∙ sym (⊔-assoc a (c ⊓ a) (c ⊓ b))
      ∙ cong (_⊔ (c ⊓ b)) (cong (a ⊔_) (⊓-comm c a) ∙ ⊔-absorb a c)
      ∙ cong (a ⊔_) (⊓-comm c b) )

    complement-unique : (a x y : Ω)
      → (a ⊓ x) ≡ ⊥ → (a ⊔ x) ≡ ⊤ → (a ⊓ y) ≡ ⊥ → (a ⊔ y) ≡ ⊤ → x ≡ y
    complement-unique a x y ax₀ ax₁ ay₀ ay₁ = xy ∙ sym (yx ∙ ⊓-comm y x)
      where
        xy : x ≡ (x ⊓ y)
        xy = sym (⊤-unit x) ∙ cong (x ⊓_) (sym ay₁) ∙ ⊓-⊔-dist x a y
           ∙ cong (_⊔ (x ⊓ y)) (⊓-comm x a ∙ ax₀) ∙ ⊥-unitˡ (x ⊓ y)
        yx : y ≡ (y ⊓ x)
        yx = sym (⊤-unit y) ∙ cong (y ⊓_) (sym ax₁) ∙ ⊓-⊔-dist y a x
           ∙ cong (_⊔ (y ⊓ x)) (⊓-comm y a ∙ ay₀) ∙ ⊥-unitˡ (y ⊓ x)

    ¬-invol : (a : Ω) → (¬ (¬ a)) ≡ a
    ¬-invol a = complement-unique (¬ a) (¬ (¬ a)) a
      (¬-⊓ (¬ a)) (¬-⊔ (¬ a)) (⊓-comm (¬ a) a ∙ ¬-⊓ a) (⊔-comm (¬ a) a ∙ ¬-⊔ a)

    ¬-⊓-dist : (a b : Ω) → (¬ (a ⊓ b)) ≡ ((¬ a) ⊔ (¬ b))
    ¬-⊓-dist a b = complement-unique (a ⊓ b) (¬ (a ⊓ b)) ((¬ a) ⊔ (¬ b))
      (¬-⊓ (a ⊓ b)) (¬-⊔ (a ⊓ b)) meet join
      where
        meet : ((a ⊓ b) ⊓ ((¬ a) ⊔ (¬ b))) ≡ ⊥
        meet = ⊓-⊔-dist (a ⊓ b) (¬ a) (¬ b) ∙ cong₂ _⊔_ l r ∙ ⊔-idem ⊥
          where
            l : ((a ⊓ b) ⊓ (¬ a)) ≡ ⊥
            l = cong (_⊓ (¬ a)) (⊓-comm a b) ∙ ⊓-assoc b a (¬ a)
              ∙ cong (b ⊓_) (¬-⊓ a) ∙ ⊥-annihil b
            r : ((a ⊓ b) ⊓ (¬ b)) ≡ ⊥
            r = ⊓-assoc a b (¬ b) ∙ cong (a ⊓_) (¬-⊓ b) ∙ ⊥-annihil a
        join : ((a ⊓ b) ⊔ ((¬ a) ⊔ (¬ b))) ≡ ⊤
        join = ⊔-comm (a ⊓ b) ((¬ a) ⊔ (¬ b))
             ∙ ⊔-⊓-dist ((¬ a) ⊔ (¬ b)) a b ∙ cong₂ _⊓_ l r ∙ ⊓-idem ⊤
          where
            l : (((¬ a) ⊔ (¬ b)) ⊔ a) ≡ ⊤
            l = ⊔-comm ((¬ a) ⊔ (¬ b)) a ∙ sym (⊔-assoc a (¬ a) (¬ b))
              ∙ cong (_⊔ (¬ b)) (¬-⊔ a) ∙ ⊤-annihilˡ (¬ b)
            r : (((¬ a) ⊔ (¬ b)) ⊔ b) ≡ ⊤
            r = ⊔-assoc (¬ a) (¬ b) b
              ∙ cong ((¬ a) ⊔_) (⊔-comm (¬ b) b ∙ ¬-⊔ b) ∙ ⊤-annihil (¬ a)

    ¬-⊔-dist : (a b : Ω) → (¬ (a ⊔ b)) ≡ ((¬ a) ⊓ (¬ b))
    ¬-⊔-dist a b = complement-unique (a ⊔ b) (¬ (a ⊔ b)) ((¬ a) ⊓ (¬ b))
      (¬-⊓ (a ⊔ b)) (¬-⊔ (a ⊔ b)) meet join
      where
        meet : ((a ⊔ b) ⊓ ((¬ a) ⊓ (¬ b))) ≡ ⊥
        meet = ⊓-comm (a ⊔ b) ((¬ a) ⊓ (¬ b))
             ∙ ⊓-⊔-dist ((¬ a) ⊓ (¬ b)) a b ∙ cong₂ _⊔_ l r ∙ ⊔-idem ⊥
          where
            l : (((¬ a) ⊓ (¬ b)) ⊓ a) ≡ ⊥
            l = ⊓-assoc (¬ a) (¬ b) a ∙ cong ((¬ a) ⊓_) (⊓-comm (¬ b) a)
              ∙ sym (⊓-assoc (¬ a) a (¬ b))
              ∙ cong (_⊓ (¬ b)) (⊓-comm (¬ a) a ∙ ¬-⊓ a) ∙ ⊥-annihilˡ (¬ b)
            r : (((¬ a) ⊓ (¬ b)) ⊓ b) ≡ ⊥
            r = ⊓-assoc (¬ a) (¬ b) b
              ∙ cong ((¬ a) ⊓_) (⊓-comm (¬ b) b ∙ ¬-⊓ b) ∙ ⊥-annihil (¬ a)
        join : ((a ⊔ b) ⊔ ((¬ a) ⊓ (¬ b))) ≡ ⊤
        join = ⊔-⊓-dist (a ⊔ b) (¬ a) (¬ b) ∙ cong₂ _⊓_ l r ∙ ⊓-idem ⊤
          where
            l : ((a ⊔ b) ⊔ (¬ a)) ≡ ⊤
            l = cong (_⊔ (¬ a)) (⊔-comm a b) ∙ ⊔-assoc b a (¬ a)
              ∙ cong (b ⊔_) (¬-⊔ a) ∙ ⊤-annihil b
            r : ((a ⊔ b) ⊔ (¬ b)) ≡ ⊤
            r = ⊔-assoc a b (¬ b) ∙ cong (a ⊔_) (¬-⊔ b) ∙ ⊤-annihil a

    ⇒-def : (a b : Ω) → (a ⇒ b) ≡ ((¬ a) ⊔ b)
    ⇒-def a b = ≤-antisym (a ⇒ b) ((¬ a) ⊔ b) forward backward
      where
        du : ((a ⇒ b) ⊓ a) ≤ b
        du = ⇒-uncurry (a ⇒ b) a b (≤-refl (a ⇒ b))
        decomp : (a ⇒ b) ≡ (((a ⇒ b) ⊓ a) ⊔ ((a ⇒ b) ⊓ (¬ a)))
        decomp = sym (⊤-unit (a ⇒ b)) ∙ cong ((a ⇒ b) ⊓_) (sym (¬-⊔ a))
               ∙ ⊓-⊔-dist (a ⇒ b) a (¬ a)
        forward : (a ⇒ b) ≤ ((¬ a) ⊔ b)
        forward = subst (λ z → z ≤ ((¬ a) ⊔ b)) (sym decomp)
          (⊔-least ((a ⇒ b) ⊓ a) ((a ⇒ b) ⊓ (¬ a)) ((¬ a) ⊔ b)
            (≤-trans ((a ⇒ b) ⊓ a) b ((¬ a) ⊔ b) du (≤-⊔-r (¬ a) b))
            (≤-trans ((a ⇒ b) ⊓ (¬ a)) (¬ a) ((¬ a) ⊔ b)
              (⊓-≤-r (a ⇒ b) (¬ a)) (≤-⊔-l (¬ a) b)))
        cancel : (((¬ a) ⊔ b) ⊓ a) ≡ (a ⊓ b)
        cancel = ⊓-comm ((¬ a) ⊔ b) a ∙ ⊓-⊔-dist a (¬ a) b
               ∙ cong (_⊔ (a ⊓ b)) (¬-⊓ a) ∙ ⊥-unitˡ (a ⊓ b)
        backward : ((¬ a) ⊔ b) ≤ (a ⇒ b)
        backward = ⇒-curry ((¬ a) ⊔ b) a b
          (subst (λ z → z ≤ b) (sym cancel) (⊓-≤-r a b))

    ¬-as-⇒⊥ : (a : Ω) → (¬ a) ≡ (a ⇒ ⊥)
    ¬-as-⇒⊥ a = sym (⇒-def a ⊥ ∙ ⊥-unit (¬ a))

    ≤-as-⊥ : (a b : Ω) → a ≤ b → (a ⊓ (b ⇒ ⊥)) ≡ ⊥
    ≤-as-⊥ a b p = cong (a ⊓_) (sym (¬-as-⇒⊥ b)) ∙ cong (_⊓ (¬ b)) (sym p)
                 ∙ ⊓-assoc a b (¬ b) ∙ cong (a ⊓_) (¬-⊓ b) ∙ ⊥-annihil a

    ⊥-as-≤ : (a b : Ω) → (a ⊓ (b ⇒ ⊥)) ≡ ⊥ → a ≤ b
    ⊥-as-≤ a b h = sym
      ( sym (⊤-unit a) ∙ cong (a ⊓_) (sym (¬-⊔ b)) ∙ ⊓-⊔-dist a b (¬ b)
      ∙ cong ((a ⊓ b) ⊔_) (cong (a ⊓_) (¬-as-⇒⊥ b) ∙ h) ∙ ⊥-unit (a ⊓ b) )

  module CompleteTheory (bl : BooleanLaws) (ch : CompleteHost) where
    open BooleanTheory bl public
    open CompleteHost ch public

    ⋁-dist : (a : Ω) (A : Type ℓ) (f : A → Ω)
      → (a ⊓ (⋁ A f)) ≡ (⋁ A (λ x → a ⊓ f x))
    ⋁-dist a A f = ≤-antisym (a ⊓ (⋁ A f)) (⋁ A g) forward backward
      where
        g : A → Ω
        g x = a ⊓ f x
        c : Ω
        c = ⋁ A g
        backward : (⋁ A g) ≤ (a ⊓ (⋁ A f))
        backward = snd (⋁-sup A g) (a ⊓ (⋁ A f))
          (λ x → ⊓-mono a (f x) a (⋁ A f) (≤-refl a) (fst (⋁-sup A f) x))
        step : (x : A) → (f x) ≤ (c ⊔ (¬ a))
        step x = subst (λ z → z ≤ (c ⊔ (¬ a))) (sym decomp)
          (⊔-least ((f x) ⊓ a) ((f x) ⊓ (¬ a)) (c ⊔ (¬ a)) lft rgt)
          where
            decomp : (f x) ≡ (((f x) ⊓ a) ⊔ ((f x) ⊓ (¬ a)))
            decomp = sym (⊤-unit (f x)) ∙ cong ((f x) ⊓_) (sym (¬-⊔ a))
                   ∙ ⊓-⊔-dist (f x) a (¬ a)
            lft : ((f x) ⊓ a) ≤ (c ⊔ (¬ a))
            lft = ≤-trans ((f x) ⊓ a) c (c ⊔ (¬ a))
              (subst (λ z → z ≤ c) (⊓-comm a (f x)) (fst (⋁-sup A g) x))
              (≤-⊔-l c (¬ a))
            rgt : ((f x) ⊓ (¬ a)) ≤ (c ⊔ (¬ a))
            rgt = ≤-trans ((f x) ⊓ (¬ a)) (¬ a) (c ⊔ (¬ a))
              (⊓-≤-r (f x) (¬ a)) (≤-⊔-r c (¬ a))
        cancel : (a ⊓ (c ⊔ (¬ a))) ≡ (a ⊓ c)
        cancel = ⊓-⊔-dist a c (¬ a) ∙ cong ((a ⊓ c) ⊔_) (¬-⊓ a) ∙ ⊥-unit (a ⊓ c)
        forward : (a ⊓ (⋁ A f)) ≤ (⋁ A g)
        forward = ≤-trans (a ⊓ (⋁ A f)) (a ⊓ (c ⊔ (¬ a))) c
          (⊓-mono a (⋁ A f) a (c ⊔ (¬ a)) (≤-refl a)
            (snd (⋁-sup A f) (c ⊔ (¬ a)) step))
          (subst (λ z → z ≤ c) (sym cancel) (⊓-≤-r a c))
