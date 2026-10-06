{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinalMaximum {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinal-irreflexive; ordinal-relation-transitive; ordinal-comparable )
open import Forcing.OrdinalPairSyntax 𝒮 using ( Maximum; Lex )

open hPropView 𝒮

module WithEquality
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩) where

  member : (A a b m : S) → ⟨ Maximum a b m ⟩ → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → ⟨ m ∈ˢ A ⟩
  member A a b m first ha hb = rec₁ ⟨ m ∈ˢ A ⟩isProp
    (λ { (inl (same , lower)) → subst (λ x → ⟨ x ∈ˢ A ⟩) (sym (reflect m a same)) ha
       ; (inr (same , lower)) → subst (λ x → ⟨ x ∈ˢ A ⟩) (sym (reflect m b same)) hb }) first

  left-bound : (a b m : S) → ⟨ Maximum a b m ⟩ → ⟨ (a ∈ˢ m) ⊔ (a ≈ˢ m) ⟩
  left-bound a b m = rec₁ ⟨ (a ∈ˢ m) ⊔ (a ≈ˢ m) ⟩isProp
    (λ { (inl (same , lower)) → ∣ inr (realize a m (sym (reflect m a same))) ∣₁
       ; (inr (same , lower)) → ∣ inl (subst (λ x → ⟨ a ∈ˢ x ⟩) (sym (reflect m b same)) lower) ∣₁ })

  right-bound : (a b m : S) → ⟨ Maximum a b m ⟩ → ⟨ (b ∈ˢ m) ⊔ (b ≈ˢ m) ⟩
  right-bound a b m = rec₁ ⟨ (b ∈ˢ m) ⊔ (b ≈ˢ m) ⟩isProp
    (λ { (inl (same , lower)) → map₁
        (λ { (inl equal) → inr (realize b m (reflect b a equal ∙ sym (reflect m a same)))
           ; (inr strict) → inl (subst (λ x → ⟨ b ∈ˢ x ⟩) (sym (reflect m a same)) strict) }) lower
       ; (inr (same , lower)) → ∣ inr (realize b m (sym (reflect m b same))) ∣₁ })

  module OnOrdinal (A : S) (ordinal : ⟨ Ordinal A ⟩) where

    private
      no-self : (a : S) → ⟨ a ∈ˢ A ⟩ → ⟨ a ∈ˢ a ⟩ → ⟨ ⊥ {ℓ} ⟩
      no-self = ordinal-irreflexive A ordinal

      trans : (a b c : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → ⟨ c ∈ˢ A ⟩
        → ⟨ a ∈ˢ b ⟩ → ⟨ b ∈ˢ c ⟩ → ⟨ a ∈ˢ c ⟩
      trans a b c ha hb hc = ordinal-relation-transitive A ordinal a ha b hb c hc

    exists : (a b : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → ⟨ ∃[ m ∶ S ] Maximum a b m ⟩
    exists a b ha hb = rec₁ ⟨ ∃[ m ∶ S ] Maximum a b m ⟩isProp
      (λ { (inl equal) → ∣ a , ∣ inl (realize a a refl , ∣ inl (realize b a (sym (reflect a b equal))) ∣₁) ∣₁ ∣₁
         ; (inr lower) → map₁
           (λ { (inl ab) → b , ∣ inr (realize b b refl , ab) ∣₁
              ; (inr ba) → a , ∣ inl (realize a a refl , ∣ inr ba ∣₁) ∣₁ }) lower })
      (ordinal-comparable A ordinal a ha b hb)

    unique : (a b m n : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩
      → ⟨ Maximum a b m ⟩ → ⟨ Maximum a b n ⟩ → m ≡ n
    unique a b m n ha hb first second = rec₁ (isSetS m n)
      (λ { (inl (ma , lower)) → rec₁ (isSetS m n)
          (λ { (inl (na , rest)) → reflect m a ma ∙ sym (reflect n a na)
             ; (inr (nb , ab)) → rec₁ (isSetS m n)
               (λ { (inl ba) → reflect m a ma ∙ sym (reflect b a ba) ∙ sym (reflect n b nb)
                  ; (inr ba) → ⊥*-rec (no-self a ha (trans a b a ha hb ha ab ba)) }) lower }) second
         ; (inr (mb , ab)) → rec₁ (isSetS m n)
           (λ { (inl (na , lower)) → rec₁ (isSetS m n)
               (λ { (inl ba) → reflect m b mb ∙ reflect b a ba ∙ sym (reflect n a na)
                  ; (inr ba) → ⊥*-rec (no-self a ha (trans a b a ha hb ha ab ba)) }) lower
              ; (inr (nb , rest)) → reflect m b mb ∙ sym (reflect n b nb) }) second }) first

    witness : (a b : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → Σ[ m ∶ S ] ⟨ Maximum a b m ⟩
    witness a b ha hb = rec₁
      (λ { (m , hm) (n , hn) → Σ≡Prop (λ z → ⟨ Maximum a b z ⟩isProp) (unique a b m n ha hb hm hn) })
      id (exists a b ha hb)

    maximum : (a b : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → S
    maximum a b ha hb = fst (witness a b ha hb)

    maximum-law : (a b : S) (ha : ⟨ a ∈ˢ A ⟩) (hb : ⟨ b ∈ˢ A ⟩)
      → ⟨ Maximum a b (maximum a b ha hb) ⟩
    maximum-law a b ha hb = snd (witness a b ha hb)

    maximum-member : (a b : S) (ha : ⟨ a ∈ˢ A ⟩) (hb : ⟨ b ∈ˢ A ⟩)
      → ⟨ maximum a b ha hb ∈ˢ A ⟩
    maximum-member a b ha hb = member A a b (maximum a b ha hb) (maximum-law a b ha hb) ha hb

    lex-irreflexive : (a : S) → ⟨ a ∈ˢ A ⟩ → (P : hProp ℓ)
      → (⟨ P ⟩ → ⟨ ⊥ {ℓ} ⟩) → ⟨ Lex a a P ⟩ → ⟨ ⊥ {ℓ} ⟩
    lex-irreflexive a ha P absent = rec₁ ⟨ ⊥ {ℓ} ⟩isProp
      (λ { (inl self) → no-self a ha self ; (inr (same , body)) → absent body })

    lex-transitive : (a b c : S) → ⟨ a ∈ˢ A ⟩ → ⟨ b ∈ˢ A ⟩ → ⟨ c ∈ˢ A ⟩
      → (P Q R : hProp ℓ) → (⟨ P ⟩ → ⟨ Q ⟩ → ⟨ R ⟩)
      → ⟨ Lex a b P ⟩ → ⟨ Lex b c Q ⟩ → ⟨ Lex a c R ⟩
    lex-transitive a b c ha hb hc P Q R inner first second = rec₁ ⟨ Lex a c R ⟩isProp
      (λ { (inl ab) → map₁
          (λ { (inl bc) → inl (trans a b c ha hb hc ab bc)
             ; (inr (same , body)) → inl (subst (λ x → ⟨ a ∈ˢ x ⟩) (reflect b c same) ab) }) second
         ; (inr (same , body)) → map₁
           (λ { (inl bc) → inl (subst (λ x → ⟨ x ∈ˢ c ⟩) (sym (reflect a b same)) bc)
              ; (inr (next , rest)) → inr (realize a c (reflect a b same ∙ reflect b c next) , inner body rest) }) second }) first
