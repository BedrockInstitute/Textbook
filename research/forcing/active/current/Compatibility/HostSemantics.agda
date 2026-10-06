{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Compatibility.HostSemantics {ℓ} (𝒮 : ZFStructureₕ ℓ)
  (extensional : {a b : ZFStructure.S 𝒮}
    → ((x : ZFStructure.S 𝒮) → ZFStructure._∈ˢ_ 𝒮 x a ≡ ZFStructure._∈ˢ_ 𝒮 x b) → a ≡ b) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.ZFModel 𝒮 using ( _⊆ˢ_ )
open import FOL.Syntax using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import Compatibility.CardinalSyntax 𝒮 using ( Ω )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans; Lattice; Complement; CodedComplete )
open import Compatibility.TruthAlgebra using ( TruthAlgebra )
open import Compatibility.AlgebraStructure using () renaming ( ZFStructure to TruthStructure )
open import Compatibility.BooleanTheory using ( module BooleanAlgebra )
open import Cubical.Foundations.HLevels using ( isSetΣSndProp )
import Compatibility.AlgebraSemantics
import Forcing.BooleanImplication

open hPropView 𝒮

module Reference
  (𝕋ᴿ : TruthAlgebra ℓ (ℓ-suc ℓ))
  (roLaws : BooleanAlgebra.BooleanLaws 𝕋ᴿ)
  (roComplete : BooleanAlgebra.CompleteHost 𝕋ᴿ)
  (IsName : S → Ω)
  (Child : S → S → Type ℓ)
  (rawRec : {ℓp : Level} (P : S → Type ℓp)
          → ((n : S) → ((x : S) → Child x n → P x) → P n)
          → (n : S) → P n)
  (rawPairRec : {ℓp : Level} (P : S → S → Type ℓp)
              → ((x y : S) → ((u v : S) → Child u x → Child v y → P u v) → P x y)
              → (x y : S) → P x y)
  (rawPairComp : {ℓp : Level} (P : S → S → Type ℓp)
               → (st : (x y : S)
                     → ((u v : S) → Child u x → Child v y → P u v) → P x y)
               → (x y : S)
               → rawPairRec P st x y ≡ st x y (λ u v _ _ → rawPairRec P st u v))
  (support     : S → S)
  (support-out : (n x : S) → ⟨ x ∈ˢ support n ⟩ → Child x n)
  (wtᴿ : (n x : S) → TruthAlgebra.Ω 𝕋ᴿ)
  where

  private module RA = BooleanAlgebra 𝕋ᴿ using ( module BooleanTheory; module CompleteHost )
  private module RT = RA.BooleanTheory roLaws using ( ⇒-curry; ⇒-def; ⇒-uncurry; ≤-antisym; ≤-refl; ≤-trans; ⊓-comm; ⊓-greatest; ⊓-idem; ⊓-≤-l; ⊓-≤-r; ⊤-greatest; ⊤-unit )

  open RA.CompleteHost roComplete using ( ⋁-sup ; ⋀-inf )

  infixr 12 _⊓ᴿ_ _⊔ᴿ_
  infixr 10 _⇒ᴿ_
  infix  13 ¬ᴿ_
  infix  4  _≤ᴿ_

  Reg : Type (ℓ-suc ℓ)
  Reg = TruthAlgebra.Ω 𝕋ᴿ

  isSetReg : isSet Reg
  isSetReg = TruthAlgebra.isSetΩ 𝕋ᴿ

  _⊓ᴿ_ _⊔ᴿ_ _⇒ᴿ_ : Reg → Reg → Reg
  _⊓ᴿ_ = TruthAlgebra._⊓_ 𝕋ᴿ
  _⊔ᴿ_ = TruthAlgebra._⊔_ 𝕋ᴿ
  _⇒ᴿ_ = TruthAlgebra._⇒_ 𝕋ᴿ

  ¬ᴿ_ : Reg → Reg
  ¬ᴿ_ = TruthAlgebra.¬_ 𝕋ᴿ

  ⊤ᴿ ⊥ᴿ : Reg
  ⊤ᴿ = TruthAlgebra.⊤ 𝕋ᴿ
  ⊥ᴿ = TruthAlgebra.⊥ 𝕋ᴿ

  ⋀ᴿ ⋁ᴿ : (A : Type ℓ) → (A → Reg) → Reg
  ⋀ᴿ = TruthAlgebra.⋀ 𝕋ᴿ
  ⋁ᴿ = TruthAlgebra.⋁ 𝕋ᴿ

  _≤ᴿ_ : Reg → Reg → Type (ℓ-suc ℓ)
  a ≤ᴿ b = (a ⊓ᴿ b) ≡ a

  isProp≤ᴿ : (a b : Reg) → isProp (a ≤ᴿ b)
  isProp≤ᴿ a b = isSetReg (a ⊓ᴿ b) a

  ≤ᴿ-refl : (a : Reg) → a ≤ᴿ a
  ≤ᴿ-refl = RT.≤-refl

  ≤ᴿ-trans : (a b c : Reg) → a ≤ᴿ b → b ≤ᴿ c → a ≤ᴿ c
  ≤ᴿ-trans = RT.≤-trans

  ≤ᴿ-antisym : (a b : Reg) → a ≤ᴿ b → b ≤ᴿ a → a ≡ b
  ≤ᴿ-antisym = RT.≤-antisym

  ⊓ᴿ-lb₁ : (a b : Reg) → (a ⊓ᴿ b) ≤ᴿ a
  ⊓ᴿ-lb₁ = RT.⊓-≤-l

  ⊓ᴿ-lb₂ : (a b : Reg) → (a ⊓ᴿ b) ≤ᴿ b
  ⊓ᴿ-lb₂ = RT.⊓-≤-r

  ⊓ᴿ-glb : (a b c : Reg) → c ≤ᴿ a → c ≤ᴿ b → c ≤ᴿ (a ⊓ᴿ b)
  ⊓ᴿ-glb = RT.⊓-greatest

  ⊓ᴿ-comm : (a b : Reg) → (a ⊓ᴿ b) ≡ (b ⊓ᴿ a)
  ⊓ᴿ-comm = RT.⊓-comm

  ⊓ᴿ-idem : (a : Reg) → (a ⊓ᴿ a) ≡ a
  ⊓ᴿ-idem = RT.⊓-idem

  ⊤ᴿ-unit : (a : Reg) → (a ⊓ᴿ ⊤ᴿ) ≡ a
  ⊤ᴿ-unit = RT.⊤-unit

  ⊤ᴿ-greatest : (a : Reg) → a ≤ᴿ ⊤ᴿ
  ⊤ᴿ-greatest = RT.⊤-greatest

  ⇒ᴿ-curry : (a b c : Reg) → (a ⊓ᴿ b) ≤ᴿ c → a ≤ᴿ (b ⇒ᴿ c)
  ⇒ᴿ-curry = RT.⇒-curry

  ⇒ᴿ-uncurry : (a b c : Reg) → a ≤ᴿ (b ⇒ᴿ c) → (a ⊓ᴿ b) ≤ᴿ c
  ⇒ᴿ-uncurry = RT.⇒-uncurry

  ⇒ᴿ-def : (a b : Reg) → (a ⇒ᴿ b) ≡ ((¬ᴿ a) ⊔ᴿ b)
  ⇒ᴿ-def = RT.⇒-def

  ⋁ᴿ-ub : (A : Type ℓ) (f : A → Reg) (a : A) → (f a) ≤ᴿ (⋁ᴿ A f)
  ⋁ᴿ-ub A f = fst (⋁-sup A f)

  ⋁ᴿ-lub : (A : Type ℓ) (f : A → Reg) (c : Reg)
         → ((a : A) → (f a) ≤ᴿ c) → (⋁ᴿ A f) ≤ᴿ c
  ⋁ᴿ-lub A f = snd (⋁-sup A f)

  ⋀ᴿ-lb : (A : Type ℓ) (f : A → Reg) (a : A) → (⋀ᴿ A f) ≤ᴿ (f a)
  ⋀ᴿ-lb A f = fst (⋀-inf A f)

  ⋀ᴿ-glb : (A : Type ℓ) (f : A → Reg) (c : Reg)
         → ((a : A) → c ≤ᴿ (f a)) → c ≤ᴿ (⋀ᴿ A f)
  ⋀ᴿ-glb A f = snd (⋀-inf A f)

  ⋀ᴿ-⊎ : (I J : Type ℓ) (f : (I ⊎ J) → Reg)
       → (⋀ᴿ (I ⊎ J) f)
       ≡ ((⋀ᴿ I (λ i → f (inl i))) ⊓ᴿ (⋀ᴿ J (λ j → f (inr j))))
  ⋀ᴿ-⊎ I J f = ≤ᴿ-antisym (⋀ᴿ (I ⊎ J) f) (lft ⊓ᴿ rgt) fwd bwd
    where
      lft rgt : Reg
      lft = ⋀ᴿ I (λ i → f (inl i))
      rgt = ⋀ᴿ J (λ j → f (inr j))

      fwd : (⋀ᴿ (I ⊎ J) f) ≤ᴿ (lft ⊓ᴿ rgt)
      fwd = ⊓ᴿ-glb lft rgt (⋀ᴿ (I ⊎ J) f)
              (⋀ᴿ-glb I (λ i → f (inl i)) (⋀ᴿ (I ⊎ J) f)
                (λ i → ⋀ᴿ-lb (I ⊎ J) f (inl i)))
              (⋀ᴿ-glb J (λ j → f (inr j)) (⋀ᴿ (I ⊎ J) f)
                (λ j → ⋀ᴿ-lb (I ⊎ J) f (inr j)))

      branch : (c : I ⊎ J) → (lft ⊓ᴿ rgt) ≤ᴿ (f c)
      branch (inl i) =
        ≤ᴿ-trans (lft ⊓ᴿ rgt) lft (f (inl i))
          (⊓ᴿ-lb₁ lft rgt) (⋀ᴿ-lb I (λ k → f (inl k)) i)
      branch (inr j) =
        ≤ᴿ-trans (lft ⊓ᴿ rgt) rgt (f (inr j))
          (⊓ᴿ-lb₂ lft rgt) (⋀ᴿ-lb J (λ k → f (inr k)) j)

      bwd : (lft ⊓ᴿ rgt) ≤ᴿ (⋀ᴿ (I ⊎ J) f)
      bwd = ⋀ᴿ-glb (I ⊎ J) f (lft ⊓ᴿ rgt) branch

  ⋀ᴿ-const-⊤ : (A : Type ℓ) → (⋀ᴿ A (λ _ → ⊤ᴿ)) ≡ ⊤ᴿ
  ⋀ᴿ-const-⊤ A = ≤ᴿ-antisym (⋀ᴿ A (λ _ → ⊤ᴿ)) ⊤ᴿ
    (⊤ᴿ-greatest (⋀ᴿ A (λ _ → ⊤ᴿ)))
    (⋀ᴿ-glb A (λ _ → ⊤ᴿ) ⊤ᴿ (λ _ → ≤ᴿ-refl ⊤ᴿ))

  ⇒ᴿ-≤-⊤ : (a b : Reg) → a ≤ᴿ b → (a ⇒ᴿ b) ≡ ⊤ᴿ
  ⇒ᴿ-≤-⊤ a b h = ≤ᴿ-antisym (a ⇒ᴿ b) ⊤ᴿ (⊤ᴿ-greatest (a ⇒ᴿ b))
    (⇒ᴿ-curry ⊤ᴿ a b (≤ᴿ-trans (⊤ᴿ ⊓ᴿ a) a b (⊓ᴿ-lb₂ ⊤ᴿ a) h))

  Supᴺ : S → Type ℓ
  Supᴺ n = Pt (support n)

  edge : (n : S) (p : Supᴺ n) → Child (fst p) n
  edge n p = support-out n (fst p) (snd p)

  stepᴿ : (m n : S)
        → ((u v : S) → Child u m → Child v n → Reg) → Reg
  stepᴿ m n r =
    (⋀ᴿ (Supᴺ m)
      (λ p → (wtᴿ m (fst p)) ⇒ᴿ
             (⋁ᴿ (Supᴺ n)
               (λ q → (wtᴿ n (fst q)) ⊓ᴿ
                      (r (fst p) (fst q) (edge m p) (edge n q))))))
    ⊓ᴿ
    (⋀ᴿ (Supᴺ n)
      (λ q → (wtᴿ n (fst q)) ⇒ᴿ
             (⋁ᴿ (Supᴺ m)
               (λ p → (wtᴿ m (fst p)) ⊓ᴿ
                      (r (fst p) (fst q) (edge m p) (edge n q))))))

  infix 20 _≈ᴿ_ _∈ᴿ_ _∈ᴿᵒ_

  _≈ᴿ_ : S → S → Reg
  _≈ᴿ_ = rawPairRec (λ _ _ → Reg) stepᴿ

  _∈ᴿ_ : S → S → Reg
  m ∈ᴿ n = ⋁ᴿ (Supᴺ n) (λ q → (wtᴿ n (fst q)) ⊓ᴿ (m ≈ᴿ (fst q)))

  _∈ᴿᵒ_ : S → S → Reg
  y ∈ᴿᵒ m = ⋁ᴿ (Supᴺ m) (λ p → (wtᴿ m (fst p)) ⊓ᴿ ((fst p) ≈ᴿ y))

  famLᴿ : (m n : S) → Supᴺ m → Reg
  famLᴿ m n p = (wtᴿ m (fst p)) ⇒ᴿ ((fst p) ∈ᴿ n)

  famRᴿ : (m n : S) → Supᴺ n → Reg
  famRᴿ m n q = (wtᴿ n (fst q)) ⇒ᴿ ((fst q) ∈ᴿᵒ m)

  leftᴿ : (m n : S) → Reg
  leftᴿ m n = ⋀ᴿ (Supᴺ m) (famLᴿ m n)

  rightᴿ : (m n : S) → Reg
  rightᴿ m n = ⋀ᴿ (Supᴺ n) (famRᴿ m n)

  ≈ᴿ-step : (m n : S) → (m ≈ᴿ n) ≡ ((leftᴿ m n) ⊓ᴿ (rightᴿ m n))
  ≈ᴿ-step = rawPairComp (λ _ _ → Reg) stepᴿ

  ∈ᴿ-ub : (m n x : S) → ⟨ x ∈ˢ support n ⟩
        → ((wtᴿ n x) ⊓ᴿ (m ≈ᴿ x)) ≤ᴿ (m ∈ᴿ n)
  ∈ᴿ-ub m n x h =
    ⋁ᴿ-ub (Supᴺ n) (λ q → (wtᴿ n (fst q)) ⊓ᴿ (m ≈ᴿ (fst q))) (x , h)

  ∈ᴿ-lub : (m n : S) (c : Reg)
         → ((x : S) → ⟨ x ∈ˢ support n ⟩ → ((wtᴿ n x) ⊓ᴿ (m ≈ᴿ x)) ≤ᴿ c)
         → (m ∈ᴿ n) ≤ᴿ c
  ∈ᴿ-lub m n c hyp =
    ⋁ᴿ-lub (Supᴺ n) (λ q → (wtᴿ n (fst q)) ⊓ᴿ (m ≈ᴿ (fst q))) c
      (λ q → hyp (fst q) (snd q))

  ∈ᴿᵒ-ub : (y m x : S) → ⟨ x ∈ˢ support m ⟩
         → ((wtᴿ m x) ⊓ᴿ (x ≈ᴿ y)) ≤ᴿ (y ∈ᴿᵒ m)
  ∈ᴿᵒ-ub y m x h =
    ⋁ᴿ-ub (Supᴺ m) (λ p → (wtᴿ m (fst p)) ⊓ᴿ ((fst p) ≈ᴿ y)) (x , h)

  ∈ᴿᵒ-lub : (y m : S) (c : Reg)
          → ((x : S) → ⟨ x ∈ˢ support m ⟩ → ((wtᴿ m x) ⊓ᴿ (x ≈ᴿ y)) ≤ᴿ c)
          → (y ∈ᴿᵒ m) ≤ᴿ c
  ∈ᴿᵒ-lub y m c hyp =
    ⋁ᴿ-lub (Supᴺ m) (λ p → (wtᴿ m (fst p)) ⊓ᴿ ((fst p) ≈ᴿ y)) c
      (λ p → hyp (fst p) (snd p))

  ≈ᴿ-lbˡ : (m n x : S) → ⟨ x ∈ˢ support m ⟩
         → (m ≈ᴿ n) ≤ᴿ ((wtᴿ m x) ⇒ᴿ (x ∈ᴿ n))
  ≈ᴿ-lbˡ m n x h =
    subst (λ w → w ≤ᴿ ((wtᴿ m x) ⇒ᴿ (x ∈ᴿ n))) (sym (≈ᴿ-step m n))
      (≤ᴿ-trans ((leftᴿ m n) ⊓ᴿ (rightᴿ m n)) (leftᴿ m n)
                ((wtᴿ m x) ⇒ᴿ (x ∈ᴿ n))
        (⊓ᴿ-lb₁ (leftᴿ m n) (rightᴿ m n))
        (⋀ᴿ-lb (Supᴺ m) (famLᴿ m n) (x , h)))

  ≈ᴿ-lbʳ-raw : (m n y : S) → ⟨ y ∈ˢ support n ⟩
             → (m ≈ᴿ n) ≤ᴿ ((wtᴿ n y) ⇒ᴿ (y ∈ᴿᵒ m))
  ≈ᴿ-lbʳ-raw m n y h =
    subst (λ w → w ≤ᴿ ((wtᴿ n y) ⇒ᴿ (y ∈ᴿᵒ m))) (sym (≈ᴿ-step m n))
      (≤ᴿ-trans ((leftᴿ m n) ⊓ᴿ (rightᴿ m n)) (rightᴿ m n)
                ((wtᴿ n y) ⇒ᴿ (y ∈ᴿᵒ m))
        (⊓ᴿ-lb₂ (leftᴿ m n) (rightᴿ m n))
        (⋀ᴿ-lb (Supᴺ n) (famRᴿ m n) (y , h)))

  ≈ᴿ-glb-raw : (m n : S) (c : Reg)
             → ((x : S) → ⟨ x ∈ˢ support m ⟩
                → c ≤ᴿ ((wtᴿ m x) ⇒ᴿ (x ∈ᴿ n)))
             → ((y : S) → ⟨ y ∈ˢ support n ⟩
                → c ≤ᴿ ((wtᴿ n y) ⇒ᴿ (y ∈ᴿᵒ m)))
             → c ≤ᴿ (m ≈ᴿ n)
  ≈ᴿ-glb-raw m n c h₁ h₂ =
    subst (λ w → c ≤ᴿ w) (sym (≈ᴿ-step m n))
      (⊓ᴿ-glb (leftᴿ m n) (rightᴿ m n) c
        (⋀ᴿ-glb (Supᴺ m) (famLᴿ m n) c (λ p → h₁ (fst p) (snd p)))
        (⋀ᴿ-glb (Supᴺ n) (famRᴿ m n) c (λ q → h₂ (fst q) (snd q))))

  mirrorᴿ : (m n : S)
          → ((u v : S) → Child u m → Child v n → (u ≈ᴿ v) ≡ (v ≈ᴿ u))
          → (x : S) → Child x m → (x ∈ᴿ n) ≡ (x ∈ᴿᵒ n)
  mirrorᴿ m n ih x e =
    cong (⋁ᴿ (Supᴺ n))
      (funExt (λ q → cong (λ z → (wtᴿ n (fst q)) ⊓ᴿ z)
                          (ih x (fst q) e (edge n q))))

  mirror⁻ᴿ : (m n : S)
           → ((u v : S) → Child u m → Child v n → (u ≈ᴿ v) ≡ (v ≈ᴿ u))
           → (y : S) → Child y n → (y ∈ᴿᵒ m) ≡ (y ∈ᴿ m)
  mirror⁻ᴿ m n ih y e =
    cong (⋁ᴿ (Supᴺ m))
      (funExt (λ p → cong (λ z → (wtᴿ m (fst p)) ⊓ᴿ z)
                          (ih (fst p) y (edge m p) e)))

  symStepᴿ : (m n : S)
           → ((u v : S) → Child u m → Child v n → (u ≈ᴿ v) ≡ (v ≈ᴿ u))
           → (m ≈ᴿ n) ≡ (n ≈ᴿ m)
  symStepᴿ m n ih =
      ≈ᴿ-step m n
    ∙ cong (λ z → z ⊓ᴿ (rightᴿ m n)) eqLeft
    ∙ cong (λ z → (rightᴿ n m) ⊓ᴿ z) eqRight
    ∙ ⊓ᴿ-comm (rightᴿ n m) (leftᴿ n m)
    ∙ sym (≈ᴿ-step n m)
    where
      eqLeft : leftᴿ m n ≡ rightᴿ n m
      eqLeft =
        cong (⋀ᴿ (Supᴺ m))
          (funExt (λ p → cong (λ z → (wtᴿ m (fst p)) ⇒ᴿ z)
                              (mirrorᴿ m n ih (fst p) (edge m p))))

      eqRight : rightᴿ m n ≡ leftᴿ n m
      eqRight =
        cong (⋀ᴿ (Supᴺ n))
          (funExt (λ q → cong (λ z → (wtᴿ n (fst q)) ⇒ᴿ z)
                              (mirror⁻ᴿ m n ih (fst q) (edge n q))))

  ≈ᴿ-sym : (m n : S) → (m ≈ᴿ n) ≡ (n ≈ᴿ m)
  ≈ᴿ-sym = rawPairRec (λ m n → (m ≈ᴿ n) ≡ (n ≈ᴿ m)) symStepᴿ

  ∈ᴿᵒ≡∈ᴿ : (y m : S) → (y ∈ᴿᵒ m) ≡ (y ∈ᴿ m)
  ∈ᴿᵒ≡∈ᴿ y m =
    cong (⋁ᴿ (Supᴺ m))
      (funExt (λ p → cong (λ z → (wtᴿ m (fst p)) ⊓ᴿ z) (≈ᴿ-sym (fst p) y)))

  famR′ᴿ : (m n : S) → Supᴺ n → Reg
  famR′ᴿ m n q = (wtᴿ n (fst q)) ⇒ᴿ ((fst q) ∈ᴿ m)

  right′ᴿ : (m n : S) → Reg
  right′ᴿ m n = ⋀ᴿ (Supᴺ n) (famR′ᴿ m n)

  rightᴿ≡right′ᴿ : (m n : S) → rightᴿ m n ≡ right′ᴿ m n
  rightᴿ≡right′ᴿ m n =
    cong (⋀ᴿ (Supᴺ n))
      (funExt (λ q → cong (λ z → (wtᴿ n (fst q)) ⇒ᴿ z) (∈ᴿᵒ≡∈ᴿ (fst q) m)))

  ≈ᴿ-step′ : (m n : S) → (m ≈ᴿ n) ≡ ((leftᴿ m n) ⊓ᴿ (right′ᴿ m n))
  ≈ᴿ-step′ m n =
    ≈ᴿ-step m n ∙ cong (λ z → (leftᴿ m n) ⊓ᴿ z) (rightᴿ≡right′ᴿ m n)

  ≈ᴿ-lbʳ : (m n y : S) → ⟨ y ∈ˢ support n ⟩
         → (m ≈ᴿ n) ≤ᴿ ((wtᴿ n y) ⇒ᴿ (y ∈ᴿ m))
  ≈ᴿ-lbʳ m n y h =
    subst (λ w → (m ≈ᴿ n) ≤ᴿ ((wtᴿ n y) ⇒ᴿ w)) (∈ᴿᵒ≡∈ᴿ y m)
      (≈ᴿ-lbʳ-raw m n y h)

  ≈ᴿ-glb : (m n : S) (c : Reg)
         → ((x : S) → ⟨ x ∈ˢ support m ⟩ → c ≤ᴿ ((wtᴿ m x) ⇒ᴿ (x ∈ᴿ n)))
         → ((y : S) → ⟨ y ∈ˢ support n ⟩ → c ≤ᴿ ((wtᴿ n y) ⇒ᴿ (y ∈ᴿ m)))
         → c ≤ᴿ (m ≈ᴿ n)
  ≈ᴿ-glb m n c h₁ h₂ =
    ≈ᴿ-glb-raw m n c h₁
      (λ y hy → subst (λ w → c ≤ᴿ ((wtᴿ n y) ⇒ᴿ w)) (sym (∈ᴿᵒ≡∈ᴿ y m))
                  (h₂ y hy))

  weight-under : (n x : S) (h : ⟨ x ∈ˢ support n ⟩)
           → (x ≈ᴿ x) ≡ ⊤ᴿ → (wtᴿ n x) ≤ᴿ (x ∈ᴿ n)
  weight-under n x h e =
    subst (λ w → w ≤ᴿ (x ∈ᴿ n))
      (cong (λ z → (wtᴿ n x) ⊓ᴿ z) e ∙ ⊤ᴿ-unit (wtᴿ n x))
      (∈ᴿ-ub x n x h)

  weight-underᵒ : (n x : S) (h : ⟨ x ∈ˢ support n ⟩)
            → (x ≈ᴿ x) ≡ ⊤ᴿ → (wtᴿ n x) ≤ᴿ (x ∈ᴿᵒ n)
  weight-underᵒ n x h e =
    subst (λ w → w ≤ᴿ (x ∈ᴿᵒ n))
      (cong (λ z → (wtᴿ n x) ⊓ᴿ z) e ∙ ⊤ᴿ-unit (wtᴿ n x))
      (∈ᴿᵒ-ub x n x h)

  reflStepᴿ : (n : S) → ((x : S) → Child x n → (x ≈ᴿ x) ≡ ⊤ᴿ)
            → (n ≈ᴿ n) ≡ ⊤ᴿ
  reflStepᴿ n ih =
      ≈ᴿ-step n n
    ∙ cong (λ z → z ⊓ᴿ (rightᴿ n n)) eqL
    ∙ cong (λ z → ⊤ᴿ ⊓ᴿ z) eqR
    ∙ ⊓ᴿ-idem ⊤ᴿ
    where
      eqL : leftᴿ n n ≡ ⊤ᴿ
      eqL =
          cong (⋀ᴿ (Supᴺ n))
            (funExt (λ p → ⇒ᴿ-≤-⊤ (wtᴿ n (fst p)) ((fst p) ∈ᴿ n)
                             (weight-under n (fst p) (snd p)
                               (ih (fst p) (edge n p)))))
        ∙ ⋀ᴿ-const-⊤ (Supᴺ n)

      eqR : rightᴿ n n ≡ ⊤ᴿ
      eqR =
          cong (⋀ᴿ (Supᴺ n))
            (funExt (λ q → ⇒ᴿ-≤-⊤ (wtᴿ n (fst q)) ((fst q) ∈ᴿᵒ n)
                             (weight-underᵒ n (fst q) (snd q)
                               (ih (fst q) (edge n q)))))
        ∙ ⋀ᴿ-const-⊤ (Supᴺ n)

  ≈ᴿ-refl : (n : S) → (n ≈ᴿ n) ≡ ⊤ᴿ
  ≈ᴿ-refl = rawRec (λ n → (n ≈ᴿ n) ≡ ⊤ᴿ) reflStepᴿ

  weight-≤ᴿ : (n x : S) → ⟨ x ∈ˢ support n ⟩ → (wtᴿ n x) ≤ᴿ (x ∈ᴿ n)
  weight-≤ᴿ n x h = weight-under n x h (≈ᴿ-refl x)

  Name : Type ℓ
  Name = Σ[ n ∶ S ] ⟨ IsName n ⟩

  isSetName : isSet Name
  isSetName = isSetΣSndProp isSetS (λ n → snd (IsName n))

  𝒱 : TruthStructure 𝕋ᴿ
  𝒱 = record
    { S      = Name
    ; isSetS = isSetName
    ; _≈ˢ_   = λ τ σ → (fst τ) ≈ᴿ (fst σ)
    ; _∈ˢ_   = λ τ σ → (fst τ) ∈ᴿ (fst σ) }

  module HostSem = Compatibility.AlgebraSemantics 𝕋ᴿ 𝒱 using ( module At )

  module HAt = HostSem.At (⊥* {ℓ}) ⊥*-rec using ( _⊨_ )

  Src : ℕ → Type ℓ
  Src k = Formula (⊥* {ℓ}) k

  Env : ℕ → Type ℓ
  Env k = Vec Name k

  infix 6 _⊫_

  _⊫_ : ∀ {k} → Env k → Src k → Reg
  _⊫_ = HAt._⊨_

  ⊫-∈ : ∀ {k} (i j : Fin k) (ν : Env k)
      → (ν ⊫ (var i ∈̇ var j)) ≡ ((fst (lookup i ν)) ∈ᴿ (fst (lookup j ν)))
  ⊫-∈ i j ν = refl

  ⊫-≐ : ∀ {k} (i j : Fin k) (ν : Env k)
      → (ν ⊫ (var i ≐ var j)) ≡ ((fst (lookup i ν)) ≈ᴿ (fst (lookup j ν)))
  ⊫-≐ i j ν = refl

  ⊫-∧ : ∀ {k} (φ ψ : Src k) (ν : Env k)
      → (ν ⊫ (φ ∧̇ ψ)) ≡ ((ν ⊫ φ) ⊓ᴿ (ν ⊫ ψ))
  ⊫-∧ φ ψ ν = refl

  ⊫-∃ : ∀ {k} (φ : Src (suc k)) (ν : Env k)
      → (ν ⊫ (∃̇ φ)) ≡ (⋁ᴿ Name (λ τ → (τ ∷ ν) ⊫ φ))
  ⊫-∃ φ ν = refl

  ⊫-∀ : ∀ {k} (φ : Src (suc k)) (ν : Env k)
      → (ν ⊫ (∀̇ φ)) ≡ (⋀ᴿ Name (λ τ → (τ ∷ ν) ⊫ φ))
  ⊫-∀ φ ν = refl

  module Coded
    (B  : S)
    (L  : Lattice B)
    (Cm : Complement B L)
    (Kc : CodedComplete B L)
    (weightᴮ : (n x : S) → Pt B)
    where

    open Lattice L
    open Complement Cm
    open CodedComplete Kc
    open Forcing.BooleanImplication 𝒮 extensional B L Cm using ( _⇒ᴮ_ )

    IsLubᴮ : {I : Type ℓ} → (I → Pt B) → Pt B → Type ℓ
    IsLubᴮ {I} f c = ((i : I) → ⟨ (f i) ≤ᴮ c ⟩)
                   × ((d : Pt B) → ((i : I) → ⟨ (f i) ≤ᴮ d ⟩) → ⟨ c ≤ᴮ d ⟩)

    IsGlbᴮ : {I : Type ℓ} → (I → Pt B) → Pt B → Type ℓ
    IsGlbᴮ {I} f c = ((i : I) → ⟨ c ≤ᴮ (f i) ⟩)
                   × ((d : Pt B) → ((i : I) → ⟨ d ≤ᴮ (f i) ⟩) → ⟨ d ≤ᴮ c ⟩)

    module Agreement
      (_⊑ᴿ_ : Reg → Reg → Type ℓ)
      (isProp⊑ᴿ : (U V : Reg) → isProp (U ⊑ᴿ V))
      (⊑ᴿ→≤ᴿ : (U V : Reg) → U ⊑ᴿ V → U ≤ᴿ V)
      (≤ᴿ→⊑ᴿ : (U V : Reg) → U ≤ᴿ V → U ⊑ᴿ V)
      (reads : Pt B → Reg)
      (reads-inj : (u v : Pt B) → reads u ≡ reads v → u ≡ v)
      (reads-⊤ : reads ⊤ᴮ ≡ ⊤ᴿ)
      (reads-⊥ : reads ⊥ᴮ ≡ ⊥ᴿ)
      (reads-⊓ : (u v : Pt B) → reads (u ⊓ᴮ v) ≡ ((reads u) ⊓ᴿ (reads v)))
      (reads-¬ : (u : Pt B) → reads (¬ᴮ u) ≡ (¬ᴿ (reads u)))
      (reads-⊔ : (u v : Pt B) → reads (u ⊔ᴮ v) ≡ ((reads u) ⊔ᴿ (reads v)))
      (reads-≤→ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩ → (reads u) ⊑ᴿ (reads v))
      (reads-≤← : (u v : Pt B) → (reads u) ⊑ᴿ (reads v) → ⟨ u ≤ᴮ v ⟩)
      (wt-agrees : (n x : S) → reads (weightᴮ n x) ≡ wtᴿ n x)
      (eqᴬ memᴬ : S → S → Pt B)
      (memᴬ-ub  : (m n x : S) → ⟨ x ∈ˢ support n ⟩
                → ⟨ ((weightᴮ n x) ⊓ᴮ (eqᴬ m x)) ≤ᴮ (memᴬ m n) ⟩)
      (memᴬ-lub : (m n : S) (c : Pt B)
                → ((x : S) → ⟨ x ∈ˢ support n ⟩
                   → ⟨ ((weightᴮ n x) ⊓ᴮ (eqᴬ m x)) ≤ᴮ c ⟩)
                → ⟨ (memᴬ m n) ≤ᴮ c ⟩)
      (eqᴬ-lbˡ  : (m n x : S) → ⟨ x ∈ˢ support m ⟩
                → ⟨ (eqᴬ m n) ≤ᴮ ((weightᴮ m x) ⇒ᴮ (memᴬ x n)) ⟩)
      (eqᴬ-lbʳ  : (m n y : S) → ⟨ y ∈ˢ support n ⟩
                → ⟨ (eqᴬ m n) ≤ᴮ ((weightᴮ n y) ⇒ᴮ (memᴬ y m)) ⟩)
      (eqᴬ-glb  : (m n : S) (c : Pt B)
                → ((x : S) → ⟨ x ∈ˢ support m ⟩
                   → ⟨ c ≤ᴮ ((weightᴮ m x) ⇒ᴮ (memᴬ x n)) ⟩)
                → ((y : S) → ⟨ y ∈ˢ support n ⟩
                   → ⟨ c ≤ᴮ ((weightᴮ n y) ⇒ᴮ (memᴬ y m)) ⟩)
                → ⟨ c ≤ᴮ (eqᴬ m n) ⟩)
      (eqᴬ-sym  : (m n : S) → eqᴬ m n ≡ eqᴬ n m)
      where

      Agrees : Pt B → Reg → Ω
      Agrees u U = (((reads u) ⊑ᴿ U) × (U ⊑ᴿ (reads u)))
                 , λ a b i → ( isProp⊑ᴿ (reads u) U (fst a) (fst b) i
                             , isProp⊑ᴿ U (reads u) (snd a) (snd b) i )

      Regᴿ≡ : (U V : Reg) → U ⊑ᴿ V → V ⊑ᴿ U → U ≡ V
      Regᴿ≡ U V h k = ≤ᴿ-antisym U V (⊑ᴿ→≤ᴿ U V h) (⊑ᴿ→≤ᴿ V U k)

      agrees→≡ : (u : Pt B) (U : Reg) → ⟨ Agrees u U ⟩ → reads u ≡ U
      agrees→≡ u U h = Regᴿ≡ (reads u) U (fst h) (snd h)

      ≡→agrees : (u : Pt B) (U : Reg) → reads u ≡ U → ⟨ Agrees u U ⟩
      ≡→agrees u U e =
          ≤ᴿ→⊑ᴿ (reads u) U
            (subst (λ w → (reads u) ≤ᴿ w) e (≤ᴿ-refl (reads u)))
        , ≤ᴿ→⊑ᴿ U (reads u)
            (subst (λ w → w ≤ᴿ (reads u)) e (≤ᴿ-refl (reads u)))

      agrees-unique : (u v : Pt B) (U : Reg)
                    → ⟨ Agrees u U ⟩ → ⟨ Agrees v U ⟩ → u ≡ v
      agrees-unique u v U hu hv =
        reads-inj u v (agrees→≡ u U hu ∙ sym (agrees→≡ v U hv))

      reads-≤ᴿ : (u v : Pt B) → ⟨ u ≤ᴮ v ⟩ → (reads u) ≤ᴿ (reads v)
      reads-≤ᴿ u v h = ⊑ᴿ→≤ᴿ (reads u) (reads v) (reads-≤→ u v h)

      reads-⇒ : (u v : Pt B) → reads (u ⇒ᴮ v) ≡ ((reads u) ⇒ᴿ (reads v))
      reads-⇒ u v =
          reads-⊔ (¬ᴮ u) v
        ∙ cong (λ z → z ⊔ᴿ (reads v)) (reads-¬ u)
        ∙ sym (⇒ᴿ-def (reads u) (reads v))

      ReadsSup : Type (ℓ-suc ℓ)
      ReadsSup = (I : Type ℓ) (f : I → Pt B) (c : Pt B) → IsLubᴮ f c
               → (reads c) ⊑ᴿ (⋁ᴿ I (λ i → reads (f i)))

      ReadsInf : Type (ℓ-suc ℓ)
      ReadsInf = (I : Type ℓ) (f : I → Pt B) (c : Pt B) → IsGlbᴮ f c
               → (⋀ᴿ I (λ i → reads (f i))) ⊑ᴿ (reads c)

      sup-free : (I : Type ℓ) (f : I → Pt B) (c : Pt B)
               → ((i : I) → ⟨ (f i) ≤ᴮ c ⟩)
               → (⋁ᴿ I (λ i → reads (f i))) ≤ᴿ (reads c)
      sup-free I f c ub =
        ⋁ᴿ-lub I (λ i → reads (f i)) (reads c) (λ i → reads-≤ᴿ (f i) c (ub i))

      inf-free : (I : Type ℓ) (f : I → Pt B) (c : Pt B)
               → ((i : I) → ⟨ c ≤ᴮ (f i) ⟩)
               → (reads c) ≤ᴿ (⋀ᴿ I (λ i → reads (f i)))
      inf-free I f c lb =
        ⋀ᴿ-glb I (λ i → reads (f i)) (reads c) (λ i → reads-≤ᴿ c (f i) (lb i))

      reads-sup-≡ : ReadsSup → (I : Type ℓ) (f : I → Pt B) (c : Pt B)
                  → IsLubᴮ f c → reads c ≡ (⋁ᴿ I (λ i → reads (f i)))
      reads-sup-≡ rs I f c lub =
        ≤ᴿ-antisym (reads c) (⋁ᴿ I (λ i → reads (f i)))
          (⊑ᴿ→≤ᴿ (reads c) (⋁ᴿ I (λ i → reads (f i))) (rs I f c lub))
          (sup-free I f c (fst lub))

      reads-inf-≡ : ReadsInf → (I : Type ℓ) (f : I → Pt B) (c : Pt B)
                  → IsGlbᴮ f c → reads c ≡ (⋀ᴿ I (λ i → reads (f i)))
      reads-inf-≡ ri I f c glb =
        ≤ᴿ-antisym (reads c) (⋀ᴿ I (λ i → reads (f i)))
          (inf-free I f c (fst glb))
          (⊑ᴿ→≤ᴿ (⋀ᴿ I (λ i → reads (f i))) (reads c) (ri I f c glb))

      ptIn : (X : S) → ⟨ X ⊆ˢ B ⟩ → Pt X → Pt B
      ptIn X h p = fst p , h (fst p) (snd p)

      supᴮ-lub : (X : S) (h : ⟨ X ⊆ˢ B ⟩) → IsLubᴮ (ptIn X h) (supᴮ X h)
      supᴮ-lub X h = (λ p → sup-ub X h (ptIn X h p) (snd p))
                   , (λ d hd → sup-lub X h d (λ u hu → hd (fst u , hu)))

      infᴮ-glb : (X : S) (h : ⟨ X ⊆ˢ B ⟩) → IsGlbᴮ (ptIn X h) (infᴮ X h)
      infᴮ-glb X h = (λ p → inf-lb X h (ptIn X h p) (snd p))
                   , (λ d hd → inf-glb X h d (λ u hu → hd (fst u , hu)))

      reads-supᴮ : ReadsSup → (X : S) (h : ⟨ X ⊆ˢ B ⟩)
                 → reads (supᴮ X h) ≡ (⋁ᴿ (Pt X) (λ p → reads (ptIn X h p)))
      reads-supᴮ rs X h =
        reads-sup-≡ rs (Pt X) (ptIn X h) (supᴮ X h) (supᴮ-lub X h)

      reads-infᴮ : ReadsInf → (X : S) (h : ⟨ X ⊆ˢ B ⟩)
                 → reads (infᴮ X h) ≡ (⋀ᴿ (Pt X) (λ p → reads (ptIn X h p)))
      reads-infᴮ ri X h =
        reads-inf-≡ ri (Pt X) (ptIn X h) (infᴮ X h) (infᴮ-glb X h)

      memLubᴮ : (m n : S)
              → IsLubᴮ {Supᴺ n}
                  (λ q → (weightᴮ n (fst q)) ⊓ᴮ (eqᴬ m (fst q))) (memᴬ m n)
      memLubᴮ m n = (λ q → memᴬ-ub m n (fst q) (snd q))
                  , (λ d hd → memᴬ-lub m n d (λ x hx → hd (x , hx)))

      eqFamᴮ : (m n : S) → (Supᴺ m ⊎ Supᴺ n) → Pt B
      eqFamᴮ m n (inl p) = (weightᴮ m (fst p)) ⇒ᴮ (memᴬ (fst p) n)
      eqFamᴮ m n (inr q) = (weightᴮ n (fst q)) ⇒ᴮ (memᴬ (fst q) m)

      eqFamᴿ : (m n : S) → (Supᴺ m ⊎ Supᴺ n) → Reg
      eqFamᴿ m n (inl p) = famLᴿ m n p
      eqFamᴿ m n (inr q) = famR′ᴿ m n q

      eqGlbᴮ : (m n : S) → IsGlbᴮ (eqFamᴮ m n) (eqᴬ m n)
      eqGlbᴮ m n = lbs , great
        where
          lbs : (c : Supᴺ m ⊎ Supᴺ n) → ⟨ (eqᴬ m n) ≤ᴮ (eqFamᴮ m n c) ⟩
          lbs (inl p) = eqᴬ-lbˡ m n (fst p) (snd p)
          lbs (inr q) = eqᴬ-lbʳ m n (fst q) (snd q)

          great : (d : Pt B)
                → ((c : Supᴺ m ⊎ Supᴺ n) → ⟨ d ≤ᴮ (eqFamᴮ m n c) ⟩)
                → ⟨ d ≤ᴮ (eqᴬ m n) ⟩
          great d hd = eqᴬ-glb m n d
            (λ x hx → hd (inl (x , hx))) (λ y hy → hd (inr (y , hy)))

      eqStepᴬ : ReadsSup → ReadsInf → (m n : S)
              → ((u v : S) → Child u m → Child v n
                 → reads (eqᴬ u v) ≡ (u ≈ᴿ v))
              → reads (eqᴬ m n) ≡ (m ≈ᴿ n)
      eqStepᴬ rs ri m n ih =
          reads-inf-≡ ri (Supᴺ m ⊎ Supᴺ n) (eqFamᴮ m n) (eqᴬ m n) (eqGlbᴮ m n)
        ∙ cong (⋀ᴿ (Supᴺ m ⊎ Supᴺ n)) (funExt famAgree)
        ∙ ⋀ᴿ-⊎ (Supᴺ m) (Supᴺ n) (eqFamᴿ m n)
        ∙ sym (≈ᴿ-step′ m n)
        where
          memR : (x : S) → Child x m → reads (memᴬ x n) ≡ (x ∈ᴿ n)
          memR x ex =
              reads-sup-≡ rs (Supᴺ n)
                (λ q → (weightᴮ n (fst q)) ⊓ᴮ (eqᴬ x (fst q))) (memᴬ x n)
                (memLubᴮ x n)
            ∙ cong (⋁ᴿ (Supᴺ n)) (funExt (λ q →
                  reads-⊓ (weightᴮ n (fst q)) (eqᴬ x (fst q))
                ∙ cong (λ z → z ⊓ᴿ (reads (eqᴬ x (fst q))))
                       (wt-agrees n (fst q))
                ∙ cong (λ z → (wtᴿ n (fst q)) ⊓ᴿ z)
                       (ih x (fst q) ex (edge n q))))

          memL : (y : S) → Child y n → reads (memᴬ y m) ≡ (y ∈ᴿ m)
          memL y ey =
              reads-sup-≡ rs (Supᴺ m)
                (λ p → (weightᴮ m (fst p)) ⊓ᴮ (eqᴬ y (fst p))) (memᴬ y m)
                (memLubᴮ y m)
            ∙ cong (⋁ᴿ (Supᴺ m)) (funExt (λ p →
                  reads-⊓ (weightᴮ m (fst p)) (eqᴬ y (fst p))
                ∙ cong (λ z → z ⊓ᴿ (reads (eqᴬ y (fst p))))
                       (wt-agrees m (fst p))
                ∙ cong (λ z → (wtᴿ m (fst p)) ⊓ᴿ z)
                       (exch (fst p) (edge m p))))
            where
              exch : (x : S) → Child x m → reads (eqᴬ y x) ≡ (y ≈ᴿ x)
              exch x ex = cong reads (eqᴬ-sym y x)
                        ∙ ih x y ex ey
                        ∙ ≈ᴿ-sym x y

          famAgree : (c : Supᴺ m ⊎ Supᴺ n)
                   → reads (eqFamᴮ m n c) ≡ eqFamᴿ m n c
          famAgree (inl p) =
              reads-⇒ (weightᴮ m (fst p)) (memᴬ (fst p) n)
            ∙ cong (λ z → z ⇒ᴿ (reads (memᴬ (fst p) n))) (wt-agrees m (fst p))
            ∙ cong (λ z → (wtᴿ m (fst p)) ⇒ᴿ z) (memR (fst p) (edge m p))
          famAgree (inr q) =
              reads-⇒ (weightᴮ n (fst q)) (memᴬ (fst q) m)
            ∙ cong (λ z → z ⇒ᴿ (reads (memᴬ (fst q) m))) (wt-agrees n (fst q))
            ∙ cong (λ z → (wtᴿ n (fst q)) ⇒ᴿ z) (memL (fst q) (edge n q))

      eq-agrees : ReadsSup → ReadsInf → (m n : S) → reads (eqᴬ m n) ≡ (m ≈ᴿ n)
      eq-agrees rs ri =
        rawPairRec (λ m n → reads (eqᴬ m n) ≡ (m ≈ᴿ n)) (eqStepᴬ rs ri)

      mem-agrees : ReadsSup → ReadsInf → (m n : S) → reads (memᴬ m n) ≡ (m ∈ᴿ n)
      mem-agrees rs ri m n =
          reads-sup-≡ rs (Supᴺ n)
            (λ q → (weightᴮ n (fst q)) ⊓ᴮ (eqᴬ m (fst q))) (memᴬ m n)
            (memLubᴮ m n)
        ∙ cong (⋁ᴿ (Supᴺ n)) (funExt (λ q →
              reads-⊓ (weightᴮ n (fst q)) (eqᴬ m (fst q))
            ∙ cong (λ z → z ⊓ᴿ (reads (eqᴬ m (fst q)))) (wt-agrees n (fst q))
            ∙ cong (λ z → (wtᴿ n (fst q)) ⊓ᴿ z) (eq-agrees rs ri m (fst q))))

      atomic-agrees-≈ : (rs : ReadsSup) (ri : ReadsInf) (m n : S)
                      → ⟨ Agrees (eqᴬ m n) (m ≈ᴿ n) ⟩
      atomic-agrees-≈ rs ri m n =
        ≡→agrees (eqᴬ m n) (m ≈ᴿ n) (eq-agrees rs ri m n)

      atomic-agrees-∈ : (rs : ReadsSup) (ri : ReadsInf) (m n : S)
                      → ⟨ Agrees (memᴬ m n) (m ∈ᴿ n) ⟩
      atomic-agrees-∈ rs ri m n =
        ≡→agrees (memᴬ m n) (m ∈ᴿ n) (mem-agrees rs ri m n)

      module Formulas
        (value : ∀ {k} → Src k → Env k → Pt B)
        (law-∈ : ∀ {k} (i j : Fin k) (ν : Env k)
               → value (var i ∈̇ var j) ν
               ≡ memᴬ (fst (lookup i ν)) (fst (lookup j ν)))
        (law-≐ : ∀ {k} (i j : Fin k) (ν : Env k)
               → value (var i ≐ var j) ν
               ≡ eqᴬ (fst (lookup i ν)) (fst (lookup j ν)))
        (law-∧ : ∀ {k} (φ ψ : Src k) (ν : Env k)
               → value (φ ∧̇ ψ) ν ≡ ((value φ ν) ⊓ᴮ (value ψ ν)))
        (law-∨ : ∀ {k} (φ ψ : Src k) (ν : Env k)
               → value (φ ∨̇ ψ) ν ≡ ((value φ ν) ⊔ᴮ (value ψ ν)))
        (law-⇒ : ∀ {k} (φ ψ : Src k) (ν : Env k)
               → value (φ ⇒̇ ψ) ν ≡ ((value φ ν) ⇒ᴮ (value ψ ν)))
        (law-⊥ : ∀ {k} (ν : Env k) → value {k} ⊥̇ ν ≡ ⊥ᴮ)
        (law-∃-ub   : ∀ {k} (φ : Src (suc k)) (ν : Env k) (σ : Name)
                    → ⟨ (value φ (σ ∷ ν)) ≤ᴮ (value (∃̇ φ) ν) ⟩)
        (law-∃-lub  : ∀ {k} (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                    → ((σ : Name) → ⟨ (value φ (σ ∷ ν)) ≤ᴮ c ⟩)
                    → ⟨ (value (∃̇ φ) ν) ≤ᴮ c ⟩)
        (law-∀-lb   : ∀ {k} (φ : Src (suc k)) (ν : Env k) (σ : Name)
                    → ⟨ (value (∀̇ φ) ν) ≤ᴮ (value φ (σ ∷ ν)) ⟩)
        (law-∀-glb  : ∀ {k} (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                    → ((σ : Name) → ⟨ c ≤ᴮ (value φ (σ ∷ ν)) ⟩)
                    → ⟨ c ≤ᴮ (value (∀̇ φ) ν) ⟩)
        (law-∃∈-ub  : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Name)
                    → ⟨ ((memᴬ (fst σ) (fst (lookup i ν))) ⊓ᴮ (value φ (σ ∷ ν)))
                        ≤ᴮ (value (∃̇∈ (var i) φ) ν) ⟩)
        (law-∃∈-lub : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                    → ((σ : Name)
                       → ⟨ ((memᴬ (fst σ) (fst (lookup i ν)))
                             ⊓ᴮ (value φ (σ ∷ ν))) ≤ᴮ c ⟩)
                    → ⟨ (value (∃̇∈ (var i) φ) ν) ≤ᴮ c ⟩)
        (law-∀∈-lb  : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (σ : Name)
                    → ⟨ (value (∀̇∈ (var i) φ) ν)
                        ≤ᴮ ((memᴬ (fst σ) (fst (lookup i ν)))
                             ⇒ᴮ (value φ (σ ∷ ν))) ⟩)
        (law-∀∈-glb : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k) (c : Pt B)
                    → ((σ : Name)
                       → ⟨ c ≤ᴮ ((memᴬ (fst σ) (fst (lookup i ν)))
                                  ⇒ᴮ (value φ (σ ∷ ν))) ⟩)
                    → ⟨ c ≤ᴮ (value (∀̇∈ (var i) φ) ν) ⟩)
        where

        ∃-lub : ∀ {k} (φ : Src (suc k)) (ν : Env k)
              → IsLubᴮ {Name} (λ σ → value φ (σ ∷ ν)) (value (∃̇ φ) ν)
        ∃-lub φ ν = (λ σ → law-∃-ub φ ν σ) , (λ d hd → law-∃-lub φ ν d hd)

        ∀-glb : ∀ {k} (φ : Src (suc k)) (ν : Env k)
              → IsGlbᴮ {Name} (λ σ → value φ (σ ∷ ν)) (value (∀̇ φ) ν)
        ∀-glb φ ν = (λ σ → law-∀-lb φ ν σ) , (λ d hd → law-∀-glb φ ν d hd)

        ∃∈-lub : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k)
               → IsLubᴮ {Name}
                   (λ σ → (memᴬ (fst σ) (fst (lookup i ν))) ⊓ᴮ (value φ (σ ∷ ν)))
                   (value (∃̇∈ (var i) φ) ν)
        ∃∈-lub i φ ν = (λ σ → law-∃∈-ub i φ ν σ)
                     , (λ d hd → law-∃∈-lub i φ ν d hd)

        ∀∈-glb : ∀ {k} (i : Fin k) (φ : Src (suc k)) (ν : Env k)
               → IsGlbᴮ {Name}
                   (λ σ → (memᴬ (fst σ) (fst (lookup i ν))) ⇒ᴮ (value φ (σ ∷ ν)))
                   (value (∀̇∈ (var i) φ) ν)
        ∀∈-glb i φ ν = (λ σ → law-∀∈-lb i φ ν σ)
                     , (λ d hd → law-∀∈-glb i φ ν d hd)

        module _ (rs : ReadsSup) (ri : ReadsInf) where

          formula-agrees : ∀ {k} (φ : Src k) (ν : Env k)
                         → reads (value φ ν) ≡ (ν ⊫ φ)
          formula-agrees (con () ∈̇ u) ν
          formula-agrees (var i ∈̇ con ()) ν
          formula-agrees (var i ∈̇ var j) ν =
              cong reads (law-∈ i j ν)
            ∙ mem-agrees rs ri (fst (lookup i ν)) (fst (lookup j ν))
          formula-agrees (con () ≐ u) ν
          formula-agrees (var i ≐ con ()) ν
          formula-agrees (var i ≐ var j) ν =
              cong reads (law-≐ i j ν)
            ∙ eq-agrees rs ri (fst (lookup i ν)) (fst (lookup j ν))
          formula-agrees (φ ∧̇ ψ) ν =
              cong reads (law-∧ φ ψ ν)
            ∙ reads-⊓ (value φ ν) (value ψ ν)
            ∙ cong (λ z → z ⊓ᴿ (reads (value ψ ν))) (formula-agrees φ ν)
            ∙ cong (λ z → (ν ⊫ φ) ⊓ᴿ z) (formula-agrees ψ ν)
          formula-agrees (φ ∨̇ ψ) ν =
              cong reads (law-∨ φ ψ ν)
            ∙ reads-⊔ (value φ ν) (value ψ ν)
            ∙ cong (λ z → z ⊔ᴿ (reads (value ψ ν))) (formula-agrees φ ν)
            ∙ cong (λ z → (ν ⊫ φ) ⊔ᴿ z) (formula-agrees ψ ν)
          formula-agrees (φ ⇒̇ ψ) ν =
              cong reads (law-⇒ φ ψ ν)
            ∙ reads-⇒ (value φ ν) (value ψ ν)
            ∙ cong (λ z → z ⇒ᴿ (reads (value ψ ν))) (formula-agrees φ ν)
            ∙ cong (λ z → (ν ⊫ φ) ⇒ᴿ z) (formula-agrees ψ ν)
          formula-agrees ⊥̇ ν = cong reads (law-⊥ ν) ∙ reads-⊥
          formula-agrees (∃̇ φ) ν =
              reads-sup-≡ rs Name (λ σ → value φ (σ ∷ ν))
                (value (∃̇ φ) ν) (∃-lub φ ν)
            ∙ cong (⋁ᴿ Name) (funExt (λ σ → formula-agrees φ (σ ∷ ν)))
          formula-agrees (∀̇ φ) ν =
              reads-inf-≡ ri Name (λ σ → value φ (σ ∷ ν))
                (value (∀̇ φ) ν) (∀-glb φ ν)
            ∙ cong (⋀ᴿ Name) (funExt (λ σ → formula-agrees φ (σ ∷ ν)))
          formula-agrees (∀̇∈ (con ()) φ) ν
          formula-agrees (∀̇∈ (var i) φ) ν =
              reads-inf-≡ ri Name
                (λ σ → (memᴬ (fst σ) (fst (lookup i ν))) ⇒ᴮ (value φ (σ ∷ ν)))
                (value (∀̇∈ (var i) φ) ν) (∀∈-glb i φ ν)
            ∙ cong (⋀ᴿ Name) (funExt (λ σ →
                  reads-⇒ (memᴬ (fst σ) (fst (lookup i ν))) (value φ (σ ∷ ν))
                ∙ cong (λ z → z ⇒ᴿ (reads (value φ (σ ∷ ν))))
                       (mem-agrees rs ri (fst σ) (fst (lookup i ν)))
                ∙ cong (λ z → ((fst σ) ∈ᴿ (fst (lookup i ν))) ⇒ᴿ z)
                       (formula-agrees φ (σ ∷ ν))))
          formula-agrees (∃̇∈ (con ()) φ) ν
          formula-agrees (∃̇∈ (var i) φ) ν =
              reads-sup-≡ rs Name
                (λ σ → (memᴬ (fst σ) (fst (lookup i ν))) ⊓ᴮ (value φ (σ ∷ ν)))
                (value (∃̇∈ (var i) φ) ν) (∃∈-lub i φ ν)
            ∙ cong (⋁ᴿ Name) (funExt (λ σ →
                  reads-⊓ (memᴬ (fst σ) (fst (lookup i ν))) (value φ (σ ∷ ν))
                ∙ cong (λ z → z ⊓ᴿ (reads (value φ (σ ∷ ν))))
                       (mem-agrees rs ri (fst σ) (fst (lookup i ν)))
                ∙ cong (λ z → ((fst σ) ∈ᴿ (fst (lookup i ν))) ⊓ᴿ z)
                       (formula-agrees φ (σ ∷ ν))))

          formula-agrees-Ω : ∀ {k} (φ : Src k) (ν : Env k)
                           → ⟨ Agrees (value φ ν) (ν ⊫ φ) ⟩
          formula-agrees-Ω φ ν =
            ≡→agrees (value φ ν) (ν ⊫ φ) (formula-agrees φ ν)
