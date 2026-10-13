{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicRegularity {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch; EqWitness )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.ConditionOrder
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

WeightsIn : S → S → Ω♯ (ℓ-suc ℓ)
WeightsIn B s = ∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b s ⇒̃ (b ∈ˢ B)

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; Neg; below-refl; below-trans; dense-intro; neg-lower )
  open Conditions using ( Dense; Lower; below-refl; below-trans; dense-intro )
  open ConditionOrder order using ( transitive )

  membership-lower : (s t : S) → ⟨ Lower (λ p → MemForce B R z p s t) ⟩♯
  membership-lower s t p q hp hq (hp′ , h) = fst hq , λ r hr →
    h r (below-trans p q r hp hr hq)

  membership-dense : (s t p : S) → ⟨ p ∈ˢ B ⟩♯
    → ⟨ Dense (λ q → MemForce B R z q s t) p ⟩♯ → ⟨ MemForce B R z p s t ⟩♯
  membership-dense s t p hp h = hp , λ q hq → rec¬¬
    (∃̄[ v ∶ S ] ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Below B R z v q
      ∧̃ (Entry a b t ∧̃ (Entry v b R ∧̃ EqForce B R z v s a)))
    (λ { (r , hr , hmem) → map¬¬ (λ { (v , ha) → v , map¬¬
      (λ { (a , hb) → a , map¬¬ (λ { (b , hv , hab , hvb , he) →
        b , below-trans q r v (fst hq) hv hr , hab , hvb , he }) hb }) ha })
      (snd hmem r (below-refl r (fst hr) (fst (snd hr)))) }) (h q hq)

  membership-regular : (s t p : S) → ⟨ p ∈ˢ B ⟩♯
    → MemForce B R z p s t ≡ Dense (λ q → MemForce B R z q s t) p
  membership-regular s t p hp = Ω♯≡
    (dense-intro (λ q → MemForce B R z q s t) (membership-lower s t) p hp)
    (membership-dense s t p hp)

  module ForNames (s t : S)
    (equation : (p : S) → EqForce B R z p s t
      ≡ ((p ∈ˢ B) ∧̃ (EqMatch false B R z p s t ∧̃ EqMatch true B R z p t s)))
    (left-weights : ⟨ WeightsIn B s ⟩♯)
    (right-weights : ⟨ WeightsIn B t ⟩♯) where

    equality-lower : ⟨ Lower (λ p → EqForce B R z p s t) ⟩♯
    equality-lower p q hp hq h = subst ⟨_⟩♯ (sym (equation q))
      (fst hq , (λ a b hab r hr hrb → fst (snd expanded) a b hab r
        (below-trans p q r hp hr hq) hrb) ,
      (λ a b hab r hr hrb → snd (snd expanded) a b hab r
        (below-trans p q r hp hr hq) hrb))
      where
      expanded = subst ⟨_⟩♯ (equation p) h

    match-dense : (k : Bool) (u v : S) → ⟨ WeightsIn B u ⟩♯ → (p : S)
      → ⟨ Dense (λ r → EqMatch k B R z r u v) p ⟩♯ → ⟨ EqMatch k B R z p u v ⟩♯
    match-dense k u v weights p h a b hab q hq hqb = rec¬¬
      (EqWitness k B R z q a v)
      (λ { (r , hr , hm) → map¬¬ (λ { (w , hd) → w , map¬¬ (λ { (d , hc) → d ,
        map¬¬ (λ { (c , hw , hdc , hwc , he) → c ,
          below-trans q r w (fst hq) hw hr , hdc , hwc , he }) hc }) hd })
        (hm a b hab r (below-refl r (fst hr) (fst (snd hr)))
          (transitive r q b (fst hr) (fst hq) (weights a b hab) (snd (snd hr)) hqb)) })
      (h q hq)

    equality-dense : (p : S) → ⟨ p ∈ˢ B ⟩♯
      → ⟨ Dense (λ q → EqForce B R z q s t) p ⟩♯ → ⟨ EqForce B R z p s t ⟩♯
    equality-dense p hp h = subst ⟨_⟩♯ (sym (equation p))
      (hp , match-dense false s t left-weights p
        (λ q hq → map¬¬ (λ { (r , hr , he) → r , hr ,
          fst (snd (subst ⟨_⟩♯ (equation r) he)) }) (h q hq)) ,
      match-dense true t s right-weights p
        (λ q hq → map¬¬ (λ { (r , hr , he) → r , hr ,
          snd (snd (subst ⟨_⟩♯ (equation r) he)) }) (h q hq)))

    equality-regular : (p : S) → ⟨ p ∈ˢ B ⟩♯
      → EqForce B R z p s t ≡ Dense (λ q → EqForce B R z q s t) p
    equality-regular p hp = Ω♯≡
      (dense-intro (λ q → EqForce B R z q s t) equality-lower p hp)
      (equality-dense p hp)
