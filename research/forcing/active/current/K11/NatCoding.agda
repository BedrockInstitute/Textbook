{-# OPTIONS --cubical --safe --guardedness #-}

module K11.NatCoding where

open import Base.Prelude
open import Base.Classical using ( LEM )
open import Cubical.Data.Nat using ( isSetℕ; +-zero; +-suc; znots; snotz )

next : ℕ × ℕ → ℕ × ℕ
next (a , zero) = zero , suc a
next (a , suc b) = suc a , b

unpair : ℕ → ℕ × ℕ
unpair zero = zero , zero
unpair (suc n) = next (unpair n)

walk : (a b c n : ℕ) → unpair n ≡ (c , a + b)
  → unpair (a + n) ≡ (a + c , b)
walk zero b c n h = h
walk (suc a) b c n h =
  cong unpair (sym (+-suc a n))
  ∙ walk a b (suc c) (suc n) (cong next h)
  ∙ cong (λ z → z , b) (+-suc a c)

start : (b : ℕ) → Σ[ n ∶ ℕ ] (unpair n ≡ (zero , b))
start zero = zero , refl
start (suc b) = suc (b + n) , cong next finish
  where
  previous = start b
  n = fst previous
  finish = walk b zero zero n
    (snd previous ∙ cong (λ z → zero , z) (sym (+-zero b)))
    ∙ cong (λ z → z , zero) (+-zero b)

pair-witness : (a b : ℕ) → Σ[ n ∶ ℕ ] (unpair n ≡ (a , b))
pair-witness a b = a + fst s
  , walk a b zero (fst s) (snd s)
    ∙ cong (λ z → z , b) (+-zero a)
  where
  s = start (a + b)

pair : ℕ → ℕ → ℕ
pair a b = fst (pair-witness a b)

unpair-pair : (a b : ℕ) → unpair (pair a b) ≡ (a , b)
unpair-pair a b = snd (pair-witness a b)

pair-inj : (a b c d : ℕ) → pair a b ≡ pair c d → (a ≡ c) × (b ≡ d)
pair-inj a b c d p = cong fst q , cong snd q
  where
  q = sym (unpair-pair a b) ∙ cong unpair p ∙ unpair-pair c d

data Tree : Type where
  leaf : ℕ → Tree
  fork : Tree → Tree → Tree

encodeTree : Tree → ℕ
encodeTree (leaf n) = pair zero n
encodeTree (fork a b) = pair (suc zero) (pair (encodeTree a) (encodeTree b))

encodeTree-inj : (a b : Tree) → encodeTree a ≡ encodeTree b → a ≡ b
encodeTree-inj (leaf a) (leaf b) p = cong leaf (snd (pair-inj 0 a 0 b p))
encodeTree-inj (leaf a) (fork b c) p = ⊥₀-rec
  (znots (fst (pair-inj 0 a 1 (pair (encodeTree b) (encodeTree c)) p)))
encodeTree-inj (fork a b) (leaf c) p = ⊥₀-rec
  (snotz (fst (pair-inj 1 (pair (encodeTree a) (encodeTree b)) 0 c p)))
encodeTree-inj (fork a b) (fork c d) p = cong₂ fork
  (encodeTree-inj a c (fst inner))
  (encodeTree-inj b d (snd inner))
  where
  outer = pair-inj 1 (pair (encodeTree a) (encodeTree b))
    1 (pair (encodeTree c) (encodeTree d)) p
  inner = pair-inj (encodeTree a) (encodeTree b)
    (encodeTree c) (encodeTree d) (snd outer)

module Decoder {ℓ} (lem : LEM ℓ) {A : Type}
  (encode : A → ℕ) (injective : (a b : A) → encode a ≡ encode b → a ≡ b)
  (default : A) where

  Fiber : ℕ → Type
  Fiber n = Σ[ a ∶ A ] (encode a ≡ n)

  fiber-prop : (n : ℕ) → isProp (Fiber n)
  fiber-prop n (a , p) (b , q) = Σ≡Prop (λ _ → isSetℕ _ _)
    (injective a b (p ∙ sym q))

  decision : (n : ℕ) → Dec (∥ Fiber n ∥₁)
  decision n = mapDec lower (λ h x → h (lift x))
    (lem (Lift {ℓ-zero} {ℓ} (∥ Fiber n ∥₁) , isOfHLevelLift 1 squash₁))

  choose : (n : ℕ) → Dec (∥ Fiber n ∥₁) → A
  choose n (yes h) = fst (rec₁ (fiber-prop n) id h)
  choose n (no _) = default

  decode : ℕ → A
  decode n = choose n (decision n)

  decode-encode : (a : A) → decode (encode a) ≡ a
  decode-encode a with decision (encode a)
  ... | yes h = cong fst (fiber-prop (encode a)
    (rec₁ (fiber-prop (encode a)) id h) (a , refl))
  ... | no h = ⊥₀-rec (h ∣ a , refl ∣₁)

module Trees {ℓ} (lem : LEM ℓ) where
  private module D = Decoder lem encodeTree encodeTree-inj (leaf zero) using ( decode-encode; decode )

  enumerate : ℕ → Tree
  enumerate = D.decode

  covers : (t : Tree) → enumerate (encodeTree t) ≡ t
  covers = D.decode-encode
