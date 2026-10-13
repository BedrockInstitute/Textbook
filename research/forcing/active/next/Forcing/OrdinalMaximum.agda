{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinalMaximum {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinal-irreflexive; ordinal-relation-transitive; ordinal-comparable )
open import Forcing.OrdinalPairSyntax 𝒮 using ( Maximum; Lex; maximumAt )
open import Forcing.Coding 𝒮 using ( unary )

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription; describe )
open import Forcing.Stable using ( ⊥̃; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module WithEquality
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯) (describes : DefinableDescription) where

  member : (A a b m : S) → ⟨ Maximum a b m ⟩♯ → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → ⟨ m ∈ˢ A ⟩♯
  member A a b m first ha hb = rec¬¬ (m ∈ˢ A)
    (λ { (inl (same , lower)) → subst (λ x → ⟨ x ∈ˢ A ⟩♯) (sym (reflect m a same)) ha
       ; (inr (same , lower)) → subst (λ x → ⟨ x ∈ˢ A ⟩♯) (sym (reflect m b same)) hb }) first

  left-bound : (a b m : S) → ⟨ Maximum a b m ⟩♯ → ⟨ (a ∈ˢ m) ∨̄ (a ≈ˢ m) ⟩♯
  left-bound a b m = rec¬¬ ((a ∈ˢ m) ∨̄ (a ≈ˢ m))
    (λ { (inl (same , lower)) → ∣ inr (realize a m (sym (reflect m a same))) ∣¬¬
       ; (inr (same , lower)) → ∣ inl (subst (λ x → ⟨ a ∈ˢ x ⟩♯) (sym (reflect m b same)) lower) ∣¬¬ })

  right-bound : (a b m : S) → ⟨ Maximum a b m ⟩♯ → ⟨ (b ∈ˢ m) ∨̄ (b ≈ˢ m) ⟩♯
  right-bound a b m = rec¬¬ ((b ∈ˢ m) ∨̄ (b ≈ˢ m))
    (λ { (inl (same , lower)) → map¬¬
        (λ { (inl equal) → inr (realize b m (reflect b a equal ∙ sym (reflect m a same)))
           ; (inr strict) → inl (subst (λ x → ⟨ b ∈ˢ x ⟩♯) (sym (reflect m a same)) strict) }) lower
       ; (inr (same , lower)) → ∣ inr (realize b m (sym (reflect m b same))) ∣¬¬ })

  module OnOrdinal (A : S) (ordinal : ⟨ Ordinal A ⟩♯) where

    private
      no-self : (a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ a ∈ˢ a ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      no-self = ordinal-irreflexive A ordinal

      trans : (a b c : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → ⟨ c ∈ˢ A ⟩♯
        → ⟨ a ∈ˢ b ⟩♯ → ⟨ b ∈ˢ c ⟩♯ → ⟨ a ∈ˢ c ⟩♯
      trans a b c ha hb hc = ordinal-relation-transitive A ordinal a ha b hb c hc

    exists : (a b : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → ⟨ ∃̄[ m ∶ S ] Maximum a b m ⟩♯
    exists a b ha hb = rec¬¬ (∃̄[ m ∶ S ] Maximum a b m)
      (λ { (inl equal) → ∣ a , ∣ inl (realize a a refl , ∣ inl (realize b a (sym (reflect a b equal))) ∣¬¬) ∣¬¬ ∣¬¬
         ; (inr lower) → map¬¬
           (λ { (inl ab) → b , ∣ inr (realize b b refl , ab) ∣¬¬
              ; (inr ba) → a , ∣ inl (realize a a refl , ∣ inr ba ∣¬¬) ∣¬¬ }) lower })
      (ordinal-comparable A ordinal a ha b hb)

    unique : (a b m n : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯
      → ⟨ Maximum a b m ⟩♯ → ⟨ Maximum a b n ⟩♯ → m ≡ n
    unique a b m n ha hb first second = rec≡ reflect realize
      (λ { (inl (ma , lower)) → rec≡ reflect realize
          (λ { (inl (na , rest)) → reflect m a ma ∙ sym (reflect n a na)
             ; (inr (nb , ab)) → rec≡ reflect realize
               (λ { (inl ba) → reflect m a ma ∙ sym (reflect b a ba) ∙ sym (reflect n b nb)
                  ; (inr ba) → ⊥*-rec (no-self a ha (trans a b a ha hb ha ab ba)) }) lower }) second
         ; (inr (mb , ab)) → rec≡ reflect realize
           (λ { (inl (na , lower)) → rec≡ reflect realize
               (λ { (inl ba) → reflect m b mb ∙ reflect b a ba ∙ sym (reflect n a na)
                  ; (inr ba) → ⊥*-rec (no-self a ha (trans a b a ha hb ha ab ba)) }) lower
              ; (inr (nb , rest)) → reflect m b mb ∙ sym (reflect n b nb) }) second }) first

    opaque
      witness : (a b : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → Σ[ m ∶ S ] ⟨ Maximum a b m ⟩♯
      witness a b ha hb = describe describes (unary (maximumAt (suc zero) (suc (suc zero)) zero) (a ∷ b ∷ []))
        (λ m n → unique a b m n ha hb) (exists a b ha hb)

    maximum : (a b : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → S
    maximum a b ha hb = fst (witness a b ha hb)

    maximum-law : (a b : S) (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯)
      → ⟨ Maximum a b (maximum a b ha hb) ⟩♯
    maximum-law a b ha hb = snd (witness a b ha hb)

    maximum-member : (a b : S) (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯)
      → ⟨ maximum a b ha hb ∈ˢ A ⟩♯
    maximum-member a b ha hb = member A a b (maximum a b ha hb) (maximum-law a b ha hb) ha hb

    lex-irreflexive : (a : S) → ⟨ a ∈ˢ A ⟩♯ → (P : Ω♯ (ℓ-suc ℓ))
      → (⟨ P ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ Lex a a P ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    lex-irreflexive a ha P absent = rec¬¬ ⊥̃
      (λ { (inl self) → no-self a ha self ; (inr (same , body)) → absent body })

    lex-transitive : (a b c : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → ⟨ c ∈ˢ A ⟩♯
      → (P Q R : Ω♯ (ℓ-suc ℓ)) → (⟨ P ⟩♯ → ⟨ Q ⟩♯ → ⟨ R ⟩♯)
      → ⟨ Lex a b P ⟩♯ → ⟨ Lex b c Q ⟩♯ → ⟨ Lex a c R ⟩♯
    lex-transitive a b c ha hb hc P Q R inner first second = rec¬¬ (Lex a c R)
      (λ { (inl ab) → map¬¬
          (λ { (inl bc) → inl (trans a b c ha hb hc ab bc)
             ; (inr (same , body)) → inl (subst (λ x → ⟨ a ∈ˢ x ⟩♯) (reflect b c same) ab) }) second
         ; (inr (same , body)) → map¬¬
           (λ { (inl bc) → inl (subst (λ x → ⟨ x ∈ˢ c ⟩♯) (sym (reflect a b same)) bc)
              ; (inr (next , rest)) → inr (realize a c (reflect a b same ∙ reflect b c next) , inner body rest) }) second }) first
