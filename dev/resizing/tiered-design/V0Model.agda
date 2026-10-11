{-# OPTIONS --cubical --safe --guardedness #-}
-- Tier T₀ for the sheaf hierarchy (design probe, no assumption at all).
--   V⊨ZF₀ : isZF₀Model 𝒮ᵥ
-- Empty set, pairing and the ω of Fin-indexed numerals are plain `sett`s;
-- Ω₀-separation is the recursion of Separation0; Replacement is new here:
-- the goal `isContr (SetOf Q)` is a null proposition, so `elimProp` reduces
-- it to a presented set `sett X ix`, where the image is `sett X F`.
-- No presentation ⟪_⟫, no ΩResizing, no isEssSmall Ω₀, no NR.

open import Base.Prelude

module V0Model {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯
        ; sepHProp♯; glueSheaf; glueSheaf-β; module Connectives )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; _∈_; 𝒮ᵥ; extensionalV; foundationV; elimProp; isSheafV♯ )
open import LocallySmall {ℓ} using ( Ω₀; isProp∈ )
open import Separation0 {ℓ} using ( separate; separate→; separate← )
open import MerePresentation {ℓ} using ( separationΔ₀ )
open import ZF0Model 𝒮ᵥ using ( isZF₀Model; ↑₀ )
open import Cubical.Foundations.Equiv using ( fiber )
open import Cubical.Foundations.Prelude using ( isPropIsContr )


open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ
open Model using ( SetOf; IsSetOf; setOf-unique )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S id using ( _⊨_ )

realize : (Q : S → Ω♯ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → hProp♯≡ (to x) (from x))

-- `SetOf Q` is a null proposition: witnesses glue along a dense proposition.
isPropSetOf : (Q : S → Ω♯ ℓ) → isProp (SetOf Q)
isPropSetOf Q u v = setOf-unique extensionalV Q u .snd v

nullSetOf : (Q : S → Ω♯ ℓ) → isNull ℓ (SetOf Q , isPropSetOf Q)
nullSetOf Q P d f = v , spec
  where
  g : ⟨ P ⟩ → V♯
  g p = f p .fst
  v : V♯
  v = glueSheaf isSheafV♯ P d g
  spec : (x : S) → (x ∈ v) ≡ Q x
  spec x = sepHProp♯ P d (x ∈ v) (Q x) λ p →
    cong (x ∈_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x

-- basic sets, as in V.Constructions but with no presentation
sett-in : {X : Type ℓ} {ix : X → V♯} {z : V♯} (x : X) → ix x ≡ z → z ∈ᵗ sett X ix
sett-in x p = ∣ x , p ∣♯

sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
         → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)

∅ : V♯
∅ = sett (⊥* {ℓ}) (λ ())

∅-empty : (z : V♯) → z ∈ᵗ ∅ → ⊥₀
∅-empty z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ ()

⁅_,_⁆ : V♯ → V♯ → V♯
⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))

pair→ : {a b z : V♯} → z ∈ᵗ ⁅ a , b ⁆ → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ]
pair→ {a} {b} {z} = map♯ which
  where
  which : fiber (⊎-rec (λ _ → a) (λ _ → b)) z → (z ≡ a) ⊎ (z ≡ b)
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)

pair← : {a b z : V♯} → ∥ (z ≡ a) ⊎ (z ≡ b) ∥♯[ ℓ ] → z ∈ᵗ ⁅ a , b ⁆
pair← {a} {b} {z} = map♯ back
  where
  back : (z ≡ a) ⊎ (z ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) z
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p

-- Fin-indexed numerals: # n = { # 0 , … , # (n-1) } with index Fin n
fin : (n : ℕ) → Fin n → V♯
fin (suc n) zero    = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
fin (suc n) (suc i) = fin n i

infix 30 #_
#_ : ℕ → V♯
# n = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))

#-zero : (z : V♯) → z ∈ᵗ # zero → ⊥₀
#-zero z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ { (lift ()) }

#-suc→ : (n : ℕ) (z : V♯) → z ∈ᵗ # (suc n) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ]
#-suc→ n z = map♯ which
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → (z ∈ᵗ # n) ⊎ (z ≡ # n)
  which (lift zero    , p) = inr (sym p)
  which (lift (suc i) , p) = inl ∣ lift i , p ∣♯

#-suc← : (n : ℕ) (z : V♯) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ] → z ∈ᵗ # (suc n)
#-suc← n z = rec♯ ((z ∈ # (suc n)) .fst) ((z ∈ # (suc n)) .snd) back
  where
  back : (z ∈ᵗ # n) ⊎ (z ≡ # n) → z ∈ᵗ # (suc n)
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) m
  back (inr p) = ∣ lift zero , sym p ∣♯

ω : V♯
ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)

-- the axioms
emptyZ : isContr (SetOf (λ _ → ⊥̃))
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (∅-empty x m)) λ x ()

pairZ : (a b : S) → isContr (SetOf (λ x → (x ≈ˢ a) ∨̃ (x ≈ˢ b)))
pairZ a b = realize _ ⁅ a , b ⁆ (λ x → pair→) (λ x → pair←)

separationZ₀ : (a : S) (Q : S → Ω₀) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ↑₀ (Q x)))
separationZ₀ a Q = realize _ (separate Q a)
  (λ x m → separate→ Q x a m .fst , lift (separate→ Q x a m .snd))
  (λ x h → separate← Q x a (h .fst) (lower (h .snd)))

infinityZ : isContr (SetOf (λ x → ∃̃[ n ∶ Lift {ℓ-zero} {ℓ-suc ℓ} ℕ ] x ≈ˢ # (lower n)))
infinityZ = realize _ ω
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))

-- Replacement.  The goal is a null proposition in `a`, so `elimProp` leaves
-- the presented case `a = sett X ix`, where the image is `sett X F`.
module _ (φ : Formula S 2) where

  Img : S → S → Ω♯ ℓ
  Img a y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)

  Fun : S → Type (ℓ-suc ℓ)
  Fun a = (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)

  Goal : S → hProp (ℓ-suc (ℓ-suc ℓ))
  Goal a = (Fun a → isContr (SetOf (Img a))) , isPropΠ λ _ → isPropIsContr

  settCase : (X : Type ℓ) (ix : X → V♯) → Fun (sett X ix) → isContr (SetOf (Img (sett X ix)))
  settCase X ix fc = realize _ image out inn
    where
    a : S
    a = sett X ix
    F : X → S
    F x = fc (ix x) ∣ x , refl ∣♯ .fst .fst
    image : S
    image = sett X F
    out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
    out y = map♯ λ u → ix (u .fst) , ∣ u .fst , refl ∣♯
      , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
              (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .fst .snd)
    inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
    inn y = rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd) λ w →
      rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd)
        (λ u → ∣ u .fst
             , cong (λ p → p .fst)
                 (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .snd
                   (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
        (w .snd .fst)

  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) → ⟨ Goal (h p) ⟩) → ⟨ Goal (glue P d h) ⟩
  glueCase P d h ih fc = setOf-unique extensionalV (Img (glue P d h))
    (nullSetOf (Img (glue P d h)) P d λ p →
      subst (λ a → SetOf (Img a)) (sym (glue-β P d h p))
        (ih p (λ x m → fc x (subst (x ∈ᵗ_) (sym (glue-β P d h p)) m)) .fst))

  replacementZ : (a : S) → Fun a → isContr (SetOf (Img a))
  replacementZ = elimProp (λ a → Goal a .snd) (λ X ix _ → settCase X ix) glueCase

V⊨ZF₀ : isZF₀Model
V⊨ZF₀ = record
  { extensional    = extensionalV
  ; foundation     = foundationV
  ; hasEmpty       = emptyZ
  ; hasPair        = pairZ
  ; hasSeparation₀ = separationZ₀
  ; hasSeparationΔ₀ = separationΔ₀
  ; hasReplacement = λ a φ → replacementZ φ a
  ; numeral        = #_
  ; numeral-zero   = #-zero
  ; numeral-suc    = λ n z → #-suc→ n z , #-suc← n z
  ; hasInfinity    = infinityZ }
