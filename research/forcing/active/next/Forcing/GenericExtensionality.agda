{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GenericExtensionality {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; rec♯; recΩ; absurd♯; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce )
open import Forcing.AtomicWitness 𝒮 using ( Witness; Bad; witnessAt; witness-reading; badAt; bad-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Definability 𝒮 using ( Defined; from-reading; defined-disjunction; defined-equality )
open import Forcing.Generic 𝒮 using ( Positive; Generic )
open import Forcing.SheafQuotient using ( sep; squash )
open import Forcing.ClassicalSheaf using ( stable♯ )
import Forcing.AtomicWitness
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.GenericQuotient
import Forcing.Doctrine.Frame

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

private
  j₀ j₁ j₂ j₃ j₄ j₅ : Fin 6
  j₀ = zero
  j₁ = suc zero
  j₂ = suc (suc zero)
  j₃ = suc (suc (suc zero))
  j₄ = suc (suc (suc (suc zero)))
  j₅ = suc (suc (suc (suc (suc zero))))

defined-witness : (k : Bool) (B R z s t : S) → Defined (λ p → Witness k B R z p s t)
defined-witness k B R z s t = from-reading (λ p → Witness k B R z p s t) (unary (witnessAt k j₅ j₄ j₃ j₀ j₁ j₂) (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading (witnessAt k j₅ j₄ j₃ j₀ j₁ j₂) (s ∷ t ∷ z ∷ R ∷ B ∷ []) p
    ∙ witness-reading k j₅ j₄ j₃ j₀ j₁ j₂ (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []))

defined-bad : (k : Bool) (B R z s t : S) → Defined (λ p → Bad k B R z p s t)
defined-bad k B R z s t = from-reading (λ p → Bad k B R z p s t) (unary (badAt k j₅ j₄ j₃ j₀ j₁ j₂) (s ∷ t ∷ z ∷ R ∷ B ∷ []))
  (λ p → unary-reading (badAt k j₅ j₄ j₃ j₀ j₁ j₂) (s ∷ t ∷ z ∷ R ∷ B ∷ []) p
    ∙ bad-reading k j₅ j₄ j₃ j₀ j₁ j₂ (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ []))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Quotients = Forcing.GenericQuotient.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric; module Names )
  private module Witnesses = Forcing.AtomicWitness.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtGeneric (nr : NullResizing ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    module Quotient = Quotients.AtGeneric B R z order U generic
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership; representative; point
            ; 𝒻; congruence; isSetValidName; module Logic; module Equality; module Regularity )
    open Quotient public using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership; representative; point )
    private module Atomic = Witnesses.AtOrder B R z order using ( membership-density; negative-bad-dense )
    private module Decisions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order separate nr U generic using ( generic-pick; generic-decide )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
    open Generic generic using ( proper; upward; directed )
    open ConditionOrder order using ( reflexive; zero-only )
    open Forcing.Doctrine.Frame.Filter Quotient.𝒻 using ( gt-in; gt-out )

    _≈ᶜ_ : Carrier → Carrier → Ω♯⁺ ℓ
    _≈ᶜ_ = ZFStructure._≈ˢ_ structure

    positive-above : (p b : S) → ⟨ U p ⟩♯ → ⟨ b ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯ → ⟨ Positive B z b ⟩♯
    positive-above p b hp hb hpb = hb , λ h → snd (proper p hp)
      (zero-only p (fst (proper p hp)) (subst (λ c → ⟨ Entry p c R ⟩♯) (reflect b z h) hpb))

    accepted-above : (p b : S) → ⟨ U p ⟩♯ → ⟨ b ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯ → ⟨ U b ⟩♯
    accepted-above p b hp hb hpb = upward p b hp (positive-above p b hp hb hpb) hpb

    member-entry : (d t : ValidName) (b : S) → ⟨ Entry (fst d) b (fst t) ⟩♯ → ⟨ U b ⟩♯ → ⟨ membership (value d) (value t) ⟩♯
    member-entry d t b entry hb = gt-in {f = Quotient.Logic.memF d t} λ H → H (b , proper b hb) hb
      (Quotient.Equality.membership-entry b (fst d) (fst t) b (fst (proper b hb)) (snd d) (fst (proper b hb)) entry
        (reflexive b (fst (proper b hb))))

    equal-at : (s d : ValidName) (p : S) → ⟨ U p ⟩♯ → ⟨ EqForce B R z p (fst s) (fst d) ⟩♯ → value s ≡ value d
    equal-at s d p hp e = subst ⟨_⟩♯ (sym (value-equality s d)) (gt-in {f = Quotient.Logic.eqF s d} λ H → H (p , proper p hp) hp e)

    EntryValue : ValidName → Carrier → Ω♯⁺ ℓ
    EntryValue t x = ∃̃[ d ∶ ValidName ] ∃̃[ b ∶ S ] Entry (fst d) b (fst t) ∧̃ (U b ∧̃ (value d ≈ᶜ x))

    value-entry-reading : (t : ValidName) (x : Carrier) → membership x (value t) ≡ EntryValue t x
    value-entry-reading t x = Ω♯⁺≡ forward backward
      where
      forward : ⟨ membership x (value t) ⟩♯ → ⟨ EntryValue t x ⟩♯
      forward member = recΩ (EntryValue t x) (λ { (s , hsx) → stable♯ nr (EntryValue t x) λ k →
        gt-out {f = Quotient.Logic.memF s t} (subst (λ v → ⟨ membership v (value t) ⟩♯) (sym hsx) member) λ c g m →
          absurd♯ (λ { (p , hp , hW) → absurd♯ (λ { (a , hb) → absurd♯ (λ { (b , entry , hpb , he) →
            let info = Quotients.Names.name-entry B (fst t) a b (snd t) entry
            in k ∣ (a , fst info) , ∣ b , entry , accepted-above p b hp (snd info) hpb ,
                 sym (equal-at s (a , fst info) p hp he) ∙ hsx ∣♯ ∣♯ }) hb }) hW })
            (Decisions.generic-pick (λ q → Witness false B R z q (fst s) (fst t)) (defined-witness false B R z (fst s) (fst t))
              (fst c) g (Atomic.membership-density false (fst s) (fst t) (fst c) (snd s) (snd t) m)) })
        (representative x)

      backward : ⟨ EntryValue t x ⟩♯ → ⟨ membership x (value t) ⟩♯
      backward = recΩ (membership x (value t)) λ { (d , hb) → recΩ (membership x (value t))
        (λ { (b , entry , hb , equal) → subst (λ v → ⟨ membership v (value t) ⟩♯) equal (member-entry d t b entry hb) }) hb }

    private
      reject-bad : (k : Bool) (s t : ValidName)
        → ((d : ValidName) → ⟨ membership (value d) (value s) ⟩♯ → ⟨ membership (value d) (value t) ⟩♯)
        → (p : S) → ⟨ U p ⟩♯ → ⟨ Bad k B R z p (fst s) (fst t) ⟩♯ → ⊥₀
      reject-bad k s t transfer p hp = absurd♯ λ { (a , hb) → absurd♯ (λ { (b , entry , hpb , negative) →
        let info = Quotients.Names.name-entry B (fst s) a b (snd s) entry
            d = a , fst info
        in gt-out {f = Quotient.Logic.memF d t} (transfer d (member-entry d s b entry (accepted-above p b hp (snd info) hpb)))
          λ c g m → absurd♯ (λ { (r , hr , hrp , hrc) →
            absurd♯ (λ { (w , hw , hW) → ⊥*-rec (negative w (Conditions.below-trans p r w (fst (proper p hp)) hw hrp) hW) })
              (Atomic.membership-density k a (fst t) r (fst info) (snd t)
                (Quotient.Regularity.membership-lower a (fst t) (fst c) r (fst (snd c)) hrc m) r
                (Conditions.below-refl r (fst (proper r hr)) (snd (proper r hr)))) })
            (directed p (fst c) hp g) }) hb }

    value-extensional : (s t : ValidName) → ((x : Carrier) → membership x (value s) ≡ membership x (value t))
      → value s ≡ value t
    value-extensional s t same = subst ⟨_⟩♯ (sym (value-equality s t)) (gt-in {f = Quotient.Logic.eqF s t} λ H →
      absurd♯ (⊎-rec (absurd♯ λ { (p , hp , e) → H (p , proper p hp) hp e })
        (absurd♯ λ { (p , hp , negative) → absurd♯ (λ { (q , hq , bad) → absurd♯ (⊎-rec
            (reject-bad false s t (λ d → subst ⟨_⟩♯ (same (value d))) q hq)
            (reject-bad true t s (λ d → subst ⟨_⟩♯ (sym (same (value d)))) q hq)) bad })
          (Decisions.generic-pick (λ q → Bad false B R z q (fst s) (fst t) ∨̃ Bad true B R z q (fst t) (fst s))
            (defined-disjunction _ _ (defined-bad false B R z (fst s) (fst t)) (defined-bad true B R z (fst t) (fst s)))
            p hp (Atomic.negative-bad-dense nr (fst s) (fst t) p (snd s) (snd t) negative)) }))
        (Decisions.generic-decide (λ p → EqForce B R z p (fst s) (fst t)) (defined-equality B R z (fst s) (fst t))))

    extensional : (x y : Carrier) → ((v : Carrier) → membership v x ≡ membership v y) → x ≡ y
    extensional x y same = rec♯ ((x ≡ y) , squash x y) (λ P d k → sep P d x y k) (λ { (s , hsx) →
      rec♯ ((x ≡ y) , squash x y) (λ P d k → sep P d x y k) (λ { (t , hty) → sym hsx ∙ value-extensional s t
        (λ v → cong (membership v) hsx ∙ same v ∙ sym (cong (membership v) hty)) ∙ hty }) (representative y) })
      (representative x)
