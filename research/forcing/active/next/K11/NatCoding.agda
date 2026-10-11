{-# OPTIONS --cubical --safe --guardedness #-}

module K11.NatCoding where

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( isSheaf; caseSheaf; caseSheaf-yes )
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

module Decoder {A : Type} (encode : A → ℕ) (injective : (a b : A) → encode a ≡ encode b → a ≡ b) where

  Fiber : ℕ → Type
  Fiber n = Σ[ a ∶ A ] (encode a ≡ n)

  fiber-prop : (n : ℕ) → isProp (Fiber n)
  fiber-prop n (a , p) (b , q) = Σ≡Prop (λ _ → isSetℕ _ _)
    (injective a b (p ∙ sym q))

  module Into {ℓ₀ ℓy} {Y : Type ℓy} (sY : isSheaf ℓ₀ Y) (f : A → Y) (default : Y) where

    Decoded : ℕ → hProp ℓ₀
    Decoded n = Lift (Fiber n) , isOfHLevelLift 1 (fiber-prop n)

    decode : ℕ → Y
    decode n = caseSheaf (Decoded n) sY (λ h → f (fst (lower h))) (λ _ → default)

    decode-encode : (a : A) → decode (encode a) ≡ f a
    decode-encode a = caseSheaf-yes (Decoded (encode a)) sY _ _ (lift (a , refl))
