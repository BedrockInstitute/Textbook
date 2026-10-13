{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.UltrafilterAcceptance {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Generic 𝒮 using ( Filter )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; isSetPt; Lattice; Complement; _≤ᴮ_ )
import Forcing.BooleanImplication
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; _∨̄_; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module AtAlgebra
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (B : S) (L : Lattice B) (Cm : Complement B L) (R : S)
  (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

  open Forcing.BooleanImplication 𝒮 extensional B L Cm

  module AtUltrafilter (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R (fst ⊥ᴮ) U)
    (decides : (b : Pt B) → ⟨ U (fst b) ∨̄ U (fst (¬ᴮ b)) ⟩♯) where

    Accepted : Pt B → Ω♯ (ℓ-suc ℓ)
    Accepted b = U (fst b)

    nonzero : (p : Pt B) → ⟨ Accepted p ⟩♯ → p ≡ ⊥ᴮ → ⟨ ⊥̃ {ℓ} ⟩♯
    nonzero p accepted same = snd (Filter.proper filter (fst p) accepted)
      (realize (fst p) (fst ⊥ᴮ) (cong fst same))

    bottom-absent : ⟨ Accepted ⊥ᴮ ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    bottom-absent accepted = nonzero ⊥ᴮ accepted refl

    upward : (p q : Pt B) → ⟨ Accepted p ⟩♯ → ⟨ p ≤ᴮ q ⟩♯ → ⟨ Accepted q ⟩♯
    upward p q accepted under = Filter.upward filter (fst p) (fst q) accepted
      (snd q , λ same → nonzero p accepted (≤⊥→≡⊥ p
        (subst (λ v → ⟨ p ≤ᴮ v ⟩♯)
          (Pt≡ {u = q} {v = ⊥ᴮ} (reflect (fst q) (fst ⊥ᴮ) same)) under)))
      (subst ⟨_⟩♯ (sym (reading (fst p) (fst q))) (snd p , snd q , under))

    top-accepted : ⟨ Accepted ⊤ᴮ ⟩♯
    top-accepted = rec¬¬ (Accepted ⊤ᴮ)
      (λ { (p , accepted) → upward (p , fst (Filter.proper filter p accepted))
        ⊤ᴮ accepted (⊤-greatest (p , fst (Filter.proper filter p accepted))) })
      (Filter.inhabited filter)

    meet-accepted : (p q : Pt B) → ⟨ Accepted p ⟩♯ → ⟨ Accepted q ⟩♯
      → ⟨ Accepted (p ⊓ᴮ q) ⟩♯
    meet-accepted p q left right = rec¬¬ (Accepted (p ⊓ᴮ q))
      (λ { (r , accepted , belowP , belowQ) →
        let point = r , fst (Filter.proper filter r accepted)
        in upward point (p ⊓ᴮ q) accepted (∧̃-glb p q point
          (snd (snd (subst ⟨_⟩♯ (reading r (fst p)) (snd (snd belowP)))))
          (snd (snd (subst ⟨_⟩♯ (reading r (fst q)) (snd (snd belowQ)))))) })
      (Filter.directed filter (fst p) (fst q) left right)

    false-reading : Accepted ⊥ᴮ ≡ ⊥̃
    false-reading = Ω♯≡ bottom-absent ⊥*-rec

    conjunction-reading : (p q : Pt B)
      → Accepted (p ⊓ᴮ q) ≡ (Accepted p ∧̃ Accepted q)
    conjunction-reading p q = Ω♯≡
      (λ h → upward (p ⊓ᴮ q) p h (∧̃-lb₁ p q) , upward (p ⊓ᴮ q) q h (∧̃-lb₂ p q))
      (λ { (left , right) → meet-accepted p q left right })

    negative-reading : (p : Pt B) → Accepted (¬ᴮ p) ≡ (Accepted p ⇒̃ ⊥̃)
    negative-reading p = Ω♯≡
      (λ negative accepted → bottom-absent
        (subst (λ b → ⟨ Accepted b ⟩♯) (¬-∧̃ p) (meet-accepted p (¬ᴮ p) accepted negative)))
      (λ absent → rec¬¬ (Accepted (¬ᴮ p))
        (λ { (inl accepted) → ⊥*-rec (absent accepted) ; (inr negative) → negative }) (decides p))

    disjunction-reading : (p q : Pt B)
      → Accepted (p ⊔ᴮ q) ≡ (Accepted p ∨̄ Accepted q)
    disjunction-reading p q = Ω♯≡ forward
      (rec¬¬ (Accepted (p ⊔ᴮ q))
        (λ { (inl h) → upward p (p ⊔ᴮ q) h (∨̃-ub₁ p q)
           ; (inr h) → upward q (p ⊔ᴮ q) h (∨̃-ub₂ p q) }))
      where
      forward : ⟨ Accepted (p ⊔ᴮ q) ⟩♯ → ⟨ Accepted p ∨̄ Accepted q ⟩♯
      forward accepted = rec¬¬ (Accepted p ∨̄ Accepted q)
        (λ { (inl left) → ∣ inl left ∣¬¬
           ; (inr negativeP) → rec¬¬ (Accepted p ∨̄ Accepted q)
             (λ { (inl right) → ∣ inr right ∣¬¬
                ; (inr negativeQ) → ⊥*-rec
                  (subst ⟨_⟩♯ (negative-reading (p ⊔ᴮ q))
                    (subst (λ b → ⟨ Accepted b ⟩♯) (sym (De-Morgan-∨̃ p q))
                      (meet-accepted (¬ᴮ p) (¬ᴮ q) negativeP negativeQ)) accepted) })
             (decides q) }) (decides p)

    implication-reading : (p q : Pt B)
      → Accepted (p ⇒̃ᴮ q) ≡ (Accepted p ⇒̃ Accepted q)
    implication-reading p q = Ω♯≡
      (λ h accepted → rec¬¬ (Accepted q)
        (λ { (inl negative) → ⊥*-rec (subst ⟨_⟩♯ (negative-reading p) negative accepted)
           ; (inr right) → right }) (subst ⟨_⟩♯ (disjunction-reading (¬ᴮ p) q) h))
      (λ implication → rec¬¬ (Accepted (p ⇒̃ᴮ q))
        (λ { (inl accepted) → upward q (p ⇒̃ᴮ q) (implication accepted) (∨̃-ub₂ (¬ᴮ p) q)
           ; (inr negative) → upward (¬ᴮ p) (p ⇒̃ᴮ q) negative (∨̃-ub₁ (¬ᴮ p) q) }) (decides p))
