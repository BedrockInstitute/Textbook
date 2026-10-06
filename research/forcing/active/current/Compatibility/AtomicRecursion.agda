{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Compatibility.AtomicRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import Compatibility.CardinalSyntax 𝒮 using ( ⋁ )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_; ⊆ˢ-trans; Lattice; Complement; CodedComplete )
import Forcing.BooleanImplication

open hPropView 𝒮

module WithEquality
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b) where

  ≈→≡ : {x y : S} → ⟨ x ≈ˢ y ⟩ → x ≡ y
  ≈→≡ {x} {y} = reflect x y

  ≈ˢ-refl : (x : S) → ⟨ x ≈ˢ x ⟩
  ≈ˢ-refl x = realize x x refl

  module Atomic
    (B  : S)
    (L  : Lattice B)
    (Cm : Complement B L)
    (Kc : CodedComplete B L)
    (attain      : (a : S) (f : Pt a → Pt B) → S)
    (attain-sub  : (a : S) (f : Pt a → Pt B) → ⟨ attain a f ⊆ˢ B ⟩)
    (attain-spec : (a : S) (f : Pt a → Pt B) (b : S)
                 → (b ∈ˢ attain a f)
                 ≡ ⋁ S (λ x → ⋁ ⟨ x ∈ˢ a ⟩ (λ h → b ≈ˢ fst (f (x , h)))))
    (Child       : S → S → Type ℓ)
    (isPropChild : (x n : S) → isProp (Child x n))
    (rawPairRec  : (P : S → S → Type ℓ)
                 → ((x y : S) → ((u v : S) → Child u x → Child v y → P u v) → P x y)
                 → (x y : S) → P x y)
    (rawPairComp : (P : S → S → Type ℓ)
                 → (st : (x y : S)
                       → ((u v : S) → Child u x → Child v y → P u v) → P x y)
                 → (x y : S)
                 → rawPairRec P st x y ≡ st x y (λ u v _ _ → rawPairRec P st u v))
    (support     : S → S)
    (support-out : (n x : S) → ⟨ x ∈ˢ support n ⟩ → Child x n)
    (weightᴮ : (n x : S) → Pt B)
    where


    open Lattice L
    open CodedComplete Kc
    open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( _⇒ᴮ_; ⊓-comm )


    Supᴺ : S → Type ℓ
    Supᴺ n = Pt (support n)


    edge : (n : S) (p : Supᴺ n) → Child (fst p) n
    edge n p = support-out n (fst p) (snd p)

    Rec : S → S → Type ℓ
    Rec m n = (u v : S) → Child u m → Child v n → Pt B


    child-indep : (n x : S) (h h' : ⟨ x ∈ˢ support n ⟩)
                → support-out n x h ≡ support-out n x h'
    child-indep n x h h' = isPropChild x n (support-out n x h) (support-out n x h')

    step-indep : (m n : S) (r : Rec m n) (x y : S)
                 (h h' : ⟨ x ∈ˢ support m ⟩) (k k' : ⟨ y ∈ˢ support n ⟩)
               → r x y (support-out m x h) (support-out n y k)
               ≡ r x y (support-out m x h') (support-out n y k')
    step-indep m n r x y h h' k k' =
        cong (λ e → r x y e (support-out n y k)) (child-indep m x h h')
      ∙ cong (λ e → r x y (support-out m x h') e) (child-indep n y k k')



    in-attain : (a : S) (f : Pt a → Pt B) (p : Pt a)
              → ⟨ fst (f p) ∈ˢ attain a f ⟩
    in-attain a f p =
      subst ⟨_⟩ (sym (attain-spec a f (fst (f p))))
        ∣ fst p , ∣ snd p , ≈ˢ-refl (fst (f p)) ∣₁ ∣₁

    from-attain : (a : S) (f : Pt a → Pt B) (c : Pt B)
                → ((p : Pt a) → ⟨ f p ≤ᴮ c ⟩)
                → (u : Pt B) → ⟨ fst u ∈ˢ attain a f ⟩ → ⟨ u ≤ᴮ c ⟩
    from-attain a f c hyp u hu =
      rec₁ (snd (u ≤ᴮ c))
        (λ { (x , inner) → rec₁ (snd (u ≤ᴮ c))
               (λ { (h , e) →
                      subst (λ z → ⟨ z ⊆ˢ fst c ⟩) (sym (≈→≡ e)) (hyp (x , h)) })
               inner })
        (subst ⟨_⟩ (attain-spec a f (fst u)) hu)

    from-attain⁻ : (a : S) (f : Pt a → Pt B) (c : Pt B)
                 → ((p : Pt a) → ⟨ c ≤ᴮ f p ⟩)
                 → (u : Pt B) → ⟨ fst u ∈ˢ attain a f ⟩ → ⟨ c ≤ᴮ u ⟩
    from-attain⁻ a f c hyp u hu =
      rec₁ (snd (c ≤ᴮ u))
        (λ { (x , inner) → rec₁ (snd (c ≤ᴮ u))
               (λ { (h , e) →
                      subst (λ z → ⟨ fst c ⊆ˢ z ⟩) (sym (≈→≡ e)) (hyp (x , h)) })
               inner })
        (subst ⟨_⟩ (attain-spec a f (fst u)) hu)


    opaque
      joinOf : (a : S) (f : Pt a → Pt B) → Pt B
      joinOf a f = supᴮ (attain a f) (attain-sub a f)

      meetOf : (a : S) (f : Pt a → Pt B) → Pt B
      meetOf a f = infᴮ (attain a f) (attain-sub a f)

      joinOf-ub : (a : S) (f : Pt a → Pt B) (p : Pt a)
                → ⟨ f p ≤ᴮ joinOf a f ⟩
      joinOf-ub a f p =
        sup-ub (attain a f) (attain-sub a f) (f p) (in-attain a f p)

      joinOf-lub : (a : S) (f : Pt a → Pt B) (c : Pt B)
                 → ((p : Pt a) → ⟨ f p ≤ᴮ c ⟩)
                 → ⟨ joinOf a f ≤ᴮ c ⟩
      joinOf-lub a f c hyp =
        sup-lub (attain a f) (attain-sub a f) c (from-attain a f c hyp)

      meetOf-lb : (a : S) (f : Pt a → Pt B) (p : Pt a)
                → ⟨ meetOf a f ≤ᴮ f p ⟩
      meetOf-lb a f p =
        inf-lb (attain a f) (attain-sub a f) (f p) (in-attain a f p)

      meetOf-glb : (a : S) (f : Pt a → Pt B) (c : Pt B)
                 → ((p : Pt a) → ⟨ c ≤ᴮ f p ⟩)
                 → ⟨ c ≤ᴮ meetOf a f ⟩
      meetOf-glb a f c hyp =
        inf-glb (attain a f) (attain-sub a f) c (from-attain⁻ a f c hyp)



    stepᴮ : (m n : S) → Rec m n → Pt B
    stepᴮ m n r =
      meetOf (support m)
        (λ p → weightᴮ m (fst p) ⇒ᴮ
               joinOf (support n)
                 (λ q → weightᴮ n (fst q) ⊓ᴮ
                        r (fst p) (fst q) (edge m p) (edge n q)))
      ⊓ᴮ
      meetOf (support n)
        (λ q → weightᴮ n (fst q) ⇒ᴮ
               joinOf (support m)
                 (λ p → weightᴮ m (fst p) ⊓ᴮ
                        r (fst p) (fst q) (edge m p) (edge n q)))



    opaque


      _≈ᴮ_ : S → S → Pt B
      _≈ᴮ_ = rawPairRec (λ _ _ → Pt B) stepᴮ


      _∈ᴮ_ : S → S → Pt B
      m ∈ᴮ n = joinOf (support n) (λ q → weightᴮ n (fst q) ⊓ᴮ (m ≈ᴮ (fst q)))


      _∈ᴮᵒ_ : S → S → Pt B
      y ∈ᴮᵒ m = joinOf (support m) (λ p → weightᴮ m (fst p) ⊓ᴮ ((fst p) ≈ᴮ y))


      famL : (m n : S) → Supᴺ m → Pt B
      famL m n p = weightᴮ m (fst p) ⇒ᴮ ((fst p) ∈ᴮ n)

      famR : (m n : S) → Supᴺ n → Pt B
      famR m n q = weightᴮ n (fst q) ⇒ᴮ ((fst q) ∈ᴮᵒ m)

      leftᴮ : (m n : S) → Pt B
      leftᴮ m n = meetOf (support m) (famL m n)

      rightᴮ : (m n : S) → Pt B
      rightᴮ m n = meetOf (support n) (famR m n)


      ≈ᴮ-step : (m n : S) → (m ≈ᴮ n) ≡ ((leftᴮ m n) ⊓ᴮ (rightᴮ m n))
      ≈ᴮ-step = rawPairComp (λ _ _ → Pt B) stepᴮ


      ∈ᴮ-ub : (m n x : S) → ⟨ x ∈ˢ support n ⟩
            → ⟨ (weightᴮ n x ⊓ᴮ (m ≈ᴮ x)) ≤ᴮ (m ∈ᴮ n) ⟩
      ∈ᴮ-ub m n x h =
        joinOf-ub (support n) (λ q → weightᴮ n (fst q) ⊓ᴮ (m ≈ᴮ (fst q))) (x , h)

      ∈ᴮ-lub : (m n : S) (c : Pt B)
             → ((x : S) → ⟨ x ∈ˢ support n ⟩
                → ⟨ (weightᴮ n x ⊓ᴮ (m ≈ᴮ x)) ≤ᴮ c ⟩)
             → ⟨ (m ∈ᴮ n) ≤ᴮ c ⟩
      ∈ᴮ-lub m n c hyp =
        joinOf-lub (support n) (λ q → weightᴮ n (fst q) ⊓ᴮ (m ≈ᴮ (fst q))) c
          (λ q → hyp (fst q) (snd q))


      ∈ᴮᵒ-ub : (y m x : S) → ⟨ x ∈ˢ support m ⟩
             → ⟨ (weightᴮ m x ⊓ᴮ (x ≈ᴮ y)) ≤ᴮ (y ∈ᴮᵒ m) ⟩
      ∈ᴮᵒ-ub y m x h =
        joinOf-ub (support m) (λ p → weightᴮ m (fst p) ⊓ᴮ ((fst p) ≈ᴮ y)) (x , h)

      ∈ᴮᵒ-lub : (y m : S) (c : Pt B)
              → ((x : S) → ⟨ x ∈ˢ support m ⟩
                 → ⟨ (weightᴮ m x ⊓ᴮ (x ≈ᴮ y)) ≤ᴮ c ⟩)
              → ⟨ (y ∈ᴮᵒ m) ≤ᴮ c ⟩
      ∈ᴮᵒ-lub y m c hyp =
        joinOf-lub (support m) (λ p → weightᴮ m (fst p) ⊓ᴮ ((fst p) ≈ᴮ y)) c
          (λ p → hyp (fst p) (snd p))


      ≈ᴮ-lbˡ : (m n x : S) → ⟨ x ∈ˢ support m ⟩
             → ⟨ (m ≈ᴮ n) ≤ᴮ (weightᴮ m x ⇒ᴮ (x ∈ᴮ n)) ⟩
      ≈ᴮ-lbˡ m n x h =
        subst (λ w → ⟨ w ≤ᴮ (weightᴮ m x ⇒ᴮ (x ∈ᴮ n)) ⟩) (sym (≈ᴮ-step m n))
          (⊆ˢ-trans
            (⊓-lb₁ (leftᴮ m n) (rightᴮ m n))
            (meetOf-lb (support m) (famL m n) (x , h)))


      ≈ᴮ-lbʳ-raw : (m n y : S) → ⟨ y ∈ˢ support n ⟩
                 → ⟨ (m ≈ᴮ n) ≤ᴮ (weightᴮ n y ⇒ᴮ (y ∈ᴮᵒ m)) ⟩
      ≈ᴮ-lbʳ-raw m n y h =
        subst (λ w → ⟨ w ≤ᴮ (weightᴮ n y ⇒ᴮ (y ∈ᴮᵒ m)) ⟩) (sym (≈ᴮ-step m n))
          (⊆ˢ-trans
            (⊓-lb₂ (leftᴮ m n) (rightᴮ m n))
            (meetOf-lb (support n) (famR m n) (y , h)))

      ≈ᴮ-glb-raw : (m n : S) (c : Pt B)
                 → ((x : S) → ⟨ x ∈ˢ support m ⟩
                    → ⟨ c ≤ᴮ (weightᴮ m x ⇒ᴮ (x ∈ᴮ n)) ⟩)
                 → ((y : S) → ⟨ y ∈ˢ support n ⟩
                    → ⟨ c ≤ᴮ (weightᴮ n y ⇒ᴮ (y ∈ᴮᵒ m)) ⟩)
                 → ⟨ c ≤ᴮ (m ≈ᴮ n) ⟩
      ≈ᴮ-glb-raw m n c h₁ h₂ =
        subst (λ w → ⟨ c ≤ᴮ w ⟩) (sym (≈ᴮ-step m n))
          (⊓-glb (leftᴮ m n) (rightᴮ m n) c
            (meetOf-glb (support m) (famL m n) c (λ p → h₁ (fst p) (snd p)))
            (meetOf-glb (support n) (famR m n) c (λ q → h₂ (fst q) (snd q))))




      mirror : (m n : S)
             → ((u v : S) → Child u m → Child v n → (u ≈ᴮ v) ≡ (v ≈ᴮ u))
             → (x : S) → Child x m → (x ∈ᴮ n) ≡ (x ∈ᴮᵒ n)
      mirror m n ih x e =
        cong (joinOf (support n))
          (funExt (λ q → cong (weightᴮ n (fst q) ⊓ᴮ_)
                              (ih x (fst q) e (edge n q))))

      mirror⁻ : (m n : S)
              → ((u v : S) → Child u m → Child v n → (u ≈ᴮ v) ≡ (v ≈ᴮ u))
              → (y : S) → Child y n → (y ∈ᴮᵒ m) ≡ (y ∈ᴮ m)
      mirror⁻ m n ih y e =
        cong (joinOf (support m))
          (funExt (λ p → cong (weightᴮ m (fst p) ⊓ᴮ_)
                              (ih (fst p) y (edge m p) e)))

      symStep : (m n : S)
              → ((u v : S) → Child u m → Child v n → (u ≈ᴮ v) ≡ (v ≈ᴮ u))
              → (m ≈ᴮ n) ≡ (n ≈ᴮ m)
      symStep m n ih =
          ≈ᴮ-step m n
        ∙ cong (_⊓ᴮ (rightᴮ m n)) eqLeft
        ∙ cong ((rightᴮ n m) ⊓ᴮ_) eqRight
        ∙ ⊓-comm (rightᴮ n m) (leftᴮ n m)
        ∙ sym (≈ᴮ-step n m)
        where
          eqLeft : leftᴮ m n ≡ rightᴮ n m
          eqLeft =
            cong (meetOf (support m))
              (funExt (λ p → cong (weightᴮ m (fst p) ⇒ᴮ_)
                                  (mirror m n ih (fst p) (edge m p))))

          eqRight : rightᴮ m n ≡ leftᴮ n m
          eqRight =
            cong (meetOf (support n))
              (funExt (λ q → cong (weightᴮ n (fst q) ⇒ᴮ_)
                                  (mirror⁻ m n ih (fst q) (edge n q))))

      ≈ᴮ-sym : (m n : S) → (m ≈ᴮ n) ≡ (n ≈ᴮ m)
      ≈ᴮ-sym = rawPairRec (λ m n → (m ≈ᴮ n) ≡ (n ≈ᴮ m)) symStep


      ∈ᴮᵒ≡∈ᴮ : (y m : S) → (y ∈ᴮᵒ m) ≡ (y ∈ᴮ m)
      ∈ᴮᵒ≡∈ᴮ y m =
        cong (joinOf (support m))
          (funExt (λ p → cong (weightᴮ m (fst p) ⊓ᴮ_) (≈ᴮ-sym (fst p) y)))

      ≈ᴮ-lbʳ : (m n y : S) → ⟨ y ∈ˢ support n ⟩
             → ⟨ (m ≈ᴮ n) ≤ᴮ (weightᴮ n y ⇒ᴮ (y ∈ᴮ m)) ⟩
      ≈ᴮ-lbʳ m n y h =
        subst (λ w → ⟨ (m ≈ᴮ n) ≤ᴮ (weightᴮ n y ⇒ᴮ w) ⟩) (∈ᴮᵒ≡∈ᴮ y m)
          (≈ᴮ-lbʳ-raw m n y h)

      ≈ᴮ-glb : (m n : S) (c : Pt B)
             → ((x : S) → ⟨ x ∈ˢ support m ⟩
                → ⟨ c ≤ᴮ (weightᴮ m x ⇒ᴮ (x ∈ᴮ n)) ⟩)
             → ((y : S) → ⟨ y ∈ˢ support n ⟩
                → ⟨ c ≤ᴮ (weightᴮ n y ⇒ᴮ (y ∈ᴮ m)) ⟩)
             → ⟨ c ≤ᴮ (m ≈ᴮ n) ⟩
      ≈ᴮ-glb m n c h₁ h₂ =
        ≈ᴮ-glb-raw m n c h₁
          (λ y hy → subst (λ w → ⟨ c ≤ᴮ (weightᴮ n y ⇒ᴮ w) ⟩)
                          (sym (∈ᴮᵒ≡∈ᴮ y m)) (h₂ y hy))



    record AtomicSemantics : Type ℓ where
      field
        eqᴬ  : S → S → Pt B
        memᴬ : S → S → Pt B
        memᴬ-ub  : (m n x : S) → ⟨ x ∈ˢ support n ⟩
                 → ⟨ (weightᴮ n x ⊓ᴮ eqᴬ m x) ≤ᴮ memᴬ m n ⟩
        memᴬ-lub : (m n : S) (c : Pt B)
                 → ((x : S) → ⟨ x ∈ˢ support n ⟩
                    → ⟨ (weightᴮ n x ⊓ᴮ eqᴬ m x) ≤ᴮ c ⟩)
                 → ⟨ memᴬ m n ≤ᴮ c ⟩
        eqᴬ-lbˡ  : (m n x : S) → ⟨ x ∈ˢ support m ⟩
                 → ⟨ eqᴬ m n ≤ᴮ (weightᴮ m x ⇒ᴮ memᴬ x n) ⟩
        eqᴬ-lbʳ  : (m n y : S) → ⟨ y ∈ˢ support n ⟩
                 → ⟨ eqᴬ m n ≤ᴮ (weightᴮ n y ⇒ᴮ memᴬ y m) ⟩
        eqᴬ-glb  : (m n : S) (c : Pt B)
                 → ((x : S) → ⟨ x ∈ˢ support m ⟩
                    → ⟨ c ≤ᴮ (weightᴮ m x ⇒ᴮ memᴬ x n) ⟩)
                 → ((y : S) → ⟨ y ∈ˢ support n ⟩
                    → ⟨ c ≤ᴮ (weightᴮ n y ⇒ᴮ memᴬ y m) ⟩)
                 → ⟨ c ≤ᴮ eqᴬ m n ⟩
        eqᴬ-sym  : (m n : S) → eqᴬ m n ≡ eqᴬ n m

    atomicSemantics : AtomicSemantics
    atomicSemantics = record
      { eqᴬ      = _≈ᴮ_
      ; memᴬ     = _∈ᴮ_
      ; memᴬ-ub  = ∈ᴮ-ub
      ; memᴬ-lub = ∈ᴮ-lub
      ; eqᴬ-lbˡ  = ≈ᴮ-lbˡ
      ; eqᴬ-lbʳ  = ≈ᴮ-lbʳ
      ; eqᴬ-glb  = ≈ᴮ-glb
      ; eqᴬ-sym  = ≈ᴮ-sym }


    record AtomicCore : Type ℓ where
      field
        eqᴬ   : S → S → Pt B
        memᴬ  : S → S → Pt B
        memᴬᵒ : S → S → Pt B
        memᴬ-ub   : (m n x : S) → ⟨ x ∈ˢ support n ⟩
                  → ⟨ (weightᴮ n x ⊓ᴮ eqᴬ m x) ≤ᴮ memᴬ m n ⟩
        memᴬ-lub  : (m n : S) (c : Pt B)
                  → ((x : S) → ⟨ x ∈ˢ support n ⟩
                     → ⟨ (weightᴮ n x ⊓ᴮ eqᴬ m x) ≤ᴮ c ⟩)
                  → ⟨ memᴬ m n ≤ᴮ c ⟩
        memᴬᵒ-ub  : (y m x : S) → ⟨ x ∈ˢ support m ⟩
                  → ⟨ (weightᴮ m x ⊓ᴮ eqᴬ x y) ≤ᴮ memᴬᵒ y m ⟩
        memᴬᵒ-lub : (y m : S) (c : Pt B)
                  → ((x : S) → ⟨ x ∈ˢ support m ⟩
                     → ⟨ (weightᴮ m x ⊓ᴮ eqᴬ x y) ≤ᴮ c ⟩)
                  → ⟨ memᴬᵒ y m ≤ᴮ c ⟩
        eqᴬ-lbˡ   : (m n x : S) → ⟨ x ∈ˢ support m ⟩
                  → ⟨ eqᴬ m n ≤ᴮ (weightᴮ m x ⇒ᴮ memᴬ x n) ⟩
        eqᴬ-lbʳᵒ  : (m n y : S) → ⟨ y ∈ˢ support n ⟩
                  → ⟨ eqᴬ m n ≤ᴮ (weightᴮ n y ⇒ᴮ memᴬᵒ y m) ⟩
        eqᴬ-glbᵒ  : (m n : S) (c : Pt B)
                  → ((x : S) → ⟨ x ∈ˢ support m ⟩
                     → ⟨ c ≤ᴮ (weightᴮ m x ⇒ᴮ memᴬ x n) ⟩)
                  → ((y : S) → ⟨ y ∈ˢ support n ⟩
                     → ⟨ c ≤ᴮ (weightᴮ n y ⇒ᴮ memᴬᵒ y m) ⟩)
                  → ⟨ c ≤ᴮ eqᴬ m n ⟩

    atomicCore : AtomicCore
    atomicCore = record
      { eqᴬ       = _≈ᴮ_
      ; memᴬ      = _∈ᴮ_
      ; memᴬᵒ     = _∈ᴮᵒ_
      ; memᴬ-ub   = ∈ᴮ-ub
      ; memᴬ-lub  = ∈ᴮ-lub
      ; memᴬᵒ-ub  = ∈ᴮᵒ-ub
      ; memᴬᵒ-lub = ∈ᴮᵒ-lub
      ; eqᴬ-lbˡ   = ≈ᴮ-lbˡ
      ; eqᴬ-lbʳᵒ  = ≈ᴮ-lbʳ-raw
      ; eqᴬ-glbᵒ  = ≈ᴮ-glb-raw }
