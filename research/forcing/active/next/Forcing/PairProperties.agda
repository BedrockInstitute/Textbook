{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure; stableTruth )

module Forcing.PairProperties {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf
  using ( isNull; null∧; ⟨_⟩♯; Ω♯≡; rec♯ )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( Singleton; Pair; KPair )
open import Forcing.AtomicSyntax 𝒮 using ( Triple )
open import Forcing.Extraction 𝒮 using ( rec≡; null≡ )
open import Forcing.Stable using ( _∨̄_; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module WithEquality
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯) where

  private
    recPath : ∀ {ℓx} {X : Type ℓx} {x y : S} → (X → x ≡ y) → ⟨ ¬¬♯ X ⟩♯ → x ≡ y
    recPath = rec≡ reflect realize

  first-in-member : (q u v w : S) → ⟨ KPair q u v ⟩♯ → ⟨ w ∈ˢ q ⟩♯ → ⟨ u ∈ˢ w ⟩♯
  first-in-member q u v w h hw = rec¬¬ (u ∈ˢ w)
    (λ { (inl hs) → fst hs ; (inr hp) → fst hp }) (snd (snd h) w hw)

  first-equal : (q u v u′ v′ : S) → ⟨ KPair q u v ⟩♯ → ⟨ KPair q u′ v′ ⟩♯ → u ≡ u′
  first-equal q u v u′ v′ h h′ = recPath
    (λ { (w , hw , hs) → sym (reflect u′ u
      (snd hs u′ (first-in-member q u′ v′ w h′ hw))) }) (fst h)

  private
    degenerate-member : (q u v w x : S) → ⟨ KPair q u v ⟩♯ → v ≡ u
      → ⟨ w ∈ˢ q ⟩♯ → ⟨ x ∈ˢ w ⟩♯ → x ≡ u
    degenerate-member q u v w x h vu hw hx = recPath
      (λ { (inl hs) → reflect x u (snd hs x hx)
         ; (inr hp) → recPath
           (λ { (inl xu) → reflect x u xu
              ; (inr xv) → reflect x v xv ∙ vu }) (snd (snd hp) x hx) })
      (snd (snd h) w hw)

    degenerate-second : (q u v v′ : S) → ⟨ KPair q u v ⟩♯ → v ≡ u
      → ⟨ KPair q u v′ ⟩♯ → v′ ≡ u
    degenerate-second q u v v′ h vu h′ = recPath
      (λ { (w , hw , hp) → degenerate-member q u v w v′ h vu hw (fst (snd hp)) })
      (fst (snd h′))

    second-equal : (q u v v′ : S) → ⟨ KPair q u v ⟩♯ → ⟨ KPair q u v′ ⟩♯ → v ≡ v′
    second-equal q u v v′ h h′ = recPath
      (λ { (w , hw , hp) → recPath
        (λ { (inl hs) → let vu = reflect v u (snd hs v (fst (snd hp)))
                        in vu ∙ sym (degenerate-second q u v v′ h vu h′)
           ; (inr hp′) → recPath
             (λ { (inl vu) → reflect v u vu
                ∙ sym (degenerate-second q u v v′ h (reflect v u vu) h′)
                ; (inr vv′) → reflect v v′ vv′ })
             (snd (snd hp′) v (fst (snd hp))) }) (snd (snd h′) w hw) })
      (fst (snd h))

  kPair-injective : (q u v u′ v′ : S) → ⟨ KPair q u v ⟩♯ → ⟨ KPair q u′ v′ ⟩♯
    → (u ≡ u′) × (v ≡ v′)
  kPair-injective q u v u′ v′ h h′ = uu′ , second-equal q u v v′ h
    (subst (λ a → ⟨ KPair q a v′ ⟩♯) (sym uu′) h′)
    where
    uu′ : u ≡ u′
    uu′ = first-equal q u v u′ v′ h h′

  triple-injective : (q p s t p′ s′ t′ : S)
    → ⟨ Triple q p s t ⟩♯ → ⟨ Triple q p′ s′ t′ ⟩♯
    → (p ≡ p′) × ((s ≡ s′) × (t ≡ t′))
  triple-injective q p s t p′ s′ t′ h h′ = rec♯ Target nTarget
    (λ { (a , ha , hq) → rec♯ Target nTarget (λ { (a′ , ha′ , hq′) →
      fst (kPair-injective q p a p′ a′ hq hq′) ,
      kPair-injective a′ s t s′ t′
        (subst (λ w → ⟨ KPair w s t ⟩♯) (snd (kPair-injective q p a p′ a′ hq hq′)) ha)
        ha′ }) h′ }) h
    where
    _≡ₚ_ : S → S → hProp (ℓ-suc ℓ)
    x ≡ₚ y = (x ≡ y) , isSetS x y
    Target : hProp (ℓ-suc ℓ)
    Target = (p ≡ₚ p′) ∧ ((s ≡ₚ s′) ∧ (t ≡ₚ t′))
    nTarget : isNull (ℓ-suc ℓ) Target
    nTarget = null∧ (ℓ-suc ℓ) (p ≡ₚ p′) ((s ≡ₚ s′) ∧ (t ≡ₚ t′)) (null≡ reflect realize p p′)
      (null∧ (ℓ-suc ℓ) (s ≡ₚ s′) (t ≡ₚ t′) (null≡ reflect realize s s′) (null≡ reflect realize t t′))

  module WithPairing
    (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v)))) where

    unordered : S → S → S
    unordered u v = ℩ (pairing u v)

    unordered-spec : (u v x : S)
      → (x ∈ˢ unordered u v) ≡ ((x ≈ˢ u) ∨̄ (x ≈ˢ v))
    unordered-spec u v = ℩-spec (pairing u v)

    unordered-pair : (u v : S) → ⟨ Pair (unordered u v) u v ⟩♯
    unordered-pair u v =
      subst ⟨_⟩♯ (sym (unordered-spec u v u)) ∣ inl (realize u u refl) ∣¬¬ ,
      subst ⟨_⟩♯ (sym (unordered-spec u v v)) ∣ inr (realize v v refl) ∣¬¬ ,
      λ x hx → subst ⟨_⟩♯ (unordered-spec u v x) hx

    unordered-singleton : (u : S) → ⟨ Singleton (unordered u u) u ⟩♯
    unordered-singleton u = fst (unordered-pair u u) , λ x hx →
      rec¬¬ (x ≈ˢ u) (λ { (inl h) → h ; (inr h) → h })
        (subst ⟨_⟩♯ (unordered-spec u u x) hx)

    ordered : S → S → S
    ordered u v = unordered (unordered u u) (unordered u v)

    ordered-pair : (u v : S) → ⟨ KPair (ordered u v) u v ⟩♯
    ordered-pair u v =
      ∣ unordered u u , fst outer , unordered-singleton u ∣¬¬ ,
      ∣ unordered u v , fst (snd outer) , unordered-pair u v ∣¬¬ ,
      λ w hw → map¬¬ (λ { (inl e) → inl
        (subst (λ a → ⟨ Singleton a u ⟩♯) (sym (reflect w (unordered u u) e))
          (unordered-singleton u))
        ; (inr e) → inr
        (subst (λ a → ⟨ Pair a u v ⟩♯) (sym (reflect w (unordered u v) e))
          (unordered-pair u v)) }) (snd (snd outer) w hw)
      where
      outer : ⟨ Pair (ordered u v) (unordered u u) (unordered u v) ⟩♯
      outer = unordered-pair (unordered u u) (unordered u v)

    module WithExtensionality
      (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b) where

      unordered-unique : (p u v : S) → ⟨ Pair p u v ⟩♯ → p ≡ unordered u v
      unordered-unique p u v pair = extensional (λ x → Ω♯≡
        (λ hx → subst ⟨_⟩♯ (sym (unordered-spec u v x)) (snd (snd pair) x hx))
        (λ hx → rec¬¬ (x ∈ˢ p)
          (λ { (inl same) → subst (λ a → ⟨ a ∈ˢ p ⟩♯) (sym (reflect x u same)) (fst pair)
             ; (inr same) → subst (λ a → ⟨ a ∈ˢ p ⟩♯) (sym (reflect x v same)) (fst (snd pair)) })
          (subst ⟨_⟩♯ (unordered-spec u v x) hx)))

      singleton-unique : (p u : S) → ⟨ Singleton p u ⟩♯ → p ≡ unordered u u
      singleton-unique p u singleton = unordered-unique p u u
        (fst singleton , fst singleton , λ x hx → ∣ inl (snd singleton x hx) ∣¬¬)

      ordered-unique : (q u v : S) → ⟨ KPair q u v ⟩♯ → q ≡ ordered u v
      ordered-unique q u v pair = unordered-unique q (unordered u u) (unordered u v)
        (single-in , pair-in , λ w hw → map¬¬
          (λ { (inl single) → inl (realize w (unordered u u) (singleton-unique w u single))
             ; (inr both) → inr (realize w (unordered u v) (unordered-unique w u v both)) })
          (snd (snd pair) w hw))
        where
        single-in : ⟨ unordered u u ∈ˢ q ⟩♯
        single-in = rec¬¬ (unordered u u ∈ˢ q)
          (λ { (w , hw , single) → subst (λ a → ⟨ a ∈ˢ q ⟩♯) (singleton-unique w u single) hw })
          (fst pair)

        pair-in : ⟨ unordered u v ∈ˢ q ⟩♯
        pair-in = rec¬¬ (unordered u v ∈ˢ q)
          (λ { (w , hw , both) → subst (λ a → ⟨ a ∈ˢ q ⟩♯) (unordered-unique w u v both) hw })
          (fst (snd pair))

      kpair-unique : (p q u v : S) → ⟨ KPair p u v ⟩♯ → ⟨ KPair q u v ⟩♯ → p ≡ q
      kpair-unique p q u v first second = ordered-unique p u v first ∙ sym (ordered-unique q u v second)

    triple : S → S → S → S
    triple p s t = ordered p (ordered s t)

    triple-spec : (p s t : S) → ⟨ Triple (triple p s t) p s t ⟩♯
    triple-spec p s t = ∣ ordered s t , ordered-pair s t , ordered-pair p (ordered s t) ∣¬¬
