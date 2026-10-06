{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.FormulaRenaming {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.Manipulation.Renaming using ( liftρ; renameTm; renameFo )
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.RegularOpenSyntax 𝒮 using ( Neg )
import FOL.Manipulation.Renaming
import Forcing.FormulaCode

open hPropView 𝒮

module AtParameters (B R z : S) where

  private module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Code; all-reading; module WithConstants; neg-reading )
  open Codes using ( Code )

  private
    negative : ∀ {n m} (C : Formula S (4 + n)) (D : Formula S (4 + m))
      (γ : Vec S n) (δ : Vec S m) → ((p : S) → Code C γ p ≡ Code D δ p)
      → (p : S) → Code (negCode C) γ p ≡ Code (negCode D) δ p
    negative C D γ δ agree p = Codes.neg-reading C γ p
      ∙ cong (λ P → Neg B R z P p) (funExt agree)
      ∙ sym (Codes.neg-reading D δ p)

    implication : ∀ {n m} (C C' : Formula S (4 + n)) (D D' : Formula S (4 + m))
      (γ : Vec S n) (δ : Vec S m) → ((p : S) → Code C γ p ≡ Code D δ p)
      → ((p : S) → Code C' γ p ≡ Code D' δ p)
      → (p : S) → Code (impCode C C') γ p ≡ Code (impCode D D') δ p
    implication C C' D D' γ δ left right = negative (C ∧̇ negCode C') (D ∧̇ negCode D') γ δ
      (λ p → cong₂ _⊓_ (left p) (negative C' D' γ δ right p))

    universal : ∀ {n m} (C : Formula S (5 + n)) (D : Formula S (5 + m))
      (γ : Vec S n) (δ : Vec S m) → ((x p : S) → Code C (x ∷ γ) p ≡ Code D (x ∷ δ) p)
      → (p : S) → Code (allCode C) γ p ≡ Code (allCode D) δ p
    universal C D γ δ agree p = Codes.all-reading C γ p
      ∙ cong (λ P → ∀[ x ∶ S ] Name B x ⇒ P x) (funExt (λ x → agree x p))
      ∙ sym (Codes.all-reading D δ p)

    existential : ∀ {n m} (C : Formula S (5 + n)) (D : Formula S (5 + m))
      (γ : Vec S n) (δ : Vec S m) → ((x p : S) → Code C (x ∷ γ) p ≡ Code D (x ∷ δ) p)
      → (p : S) → Code (negCode (allCode (negCode C))) γ p
        ≡ Code (negCode (allCode (negCode D))) δ p
    existential C D γ δ agree = negative (allCode (negCode C)) (allCode (negCode D)) γ δ
      (universal (negCode C) (negCode D) γ δ
        (λ x → negative C D (x ∷ γ) (x ∷ δ) (agree x)))

  module WithConstants {κ} (K : Type κ) (ι : K → S) where

    private module Compiled = Codes.WithConstants K ι using ( Forces; code-eq-reading; code-mem-reading; eqCode; forceCode; memCode; weaken )
    private module Source = At K ι using ( ⟦_⟧ )
    private module Renaming = FOL.Manipulation.Renaming.Sat 𝒮 ι using ( Agrees; agrees∷; ⟦⟧-rename )
    open Compiled using ( Forces; forceCode; memCode; eqCode; weaken )
    open Renaming using ( Agrees )

    private
      membership : ∀ {n m} (ρ : Fin n → Fin m) (t u : Term K n)
        (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ → (p : S)
        → Code (memCode (renameTm ρ t) (renameTm ρ u)) γ p ≡ Code (memCode t u) δ p
      membership ρ t u γ δ agree p = Compiled.code-mem-reading (renameTm ρ t) (renameTm ρ u) γ p
        ∙ cong₂ (MemForce B R z p) (Renaming.⟦⟧-rename ρ t γ δ agree) (Renaming.⟦⟧-rename ρ u γ δ agree)
        ∙ sym (Compiled.code-mem-reading t u δ p)

      equality : ∀ {n m} (ρ : Fin n → Fin m) (t u : Term K n)
        (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ → (p : S)
        → Code (eqCode (renameTm ρ t) (renameTm ρ u)) γ p ≡ Code (eqCode t u) δ p
      equality ρ t u γ δ agree p = Compiled.code-eq-reading (renameTm ρ t) (renameTm ρ u) γ p
        ∙ cong₂ (EqForce B R z p) (Renaming.⟦⟧-rename ρ t γ δ agree) (Renaming.⟦⟧-rename ρ u γ δ agree)
        ∙ sym (Compiled.code-eq-reading t u δ p)

      weaken-reading : ∀ {n} (t : Term K n) (γ : Vec S n) (x : S)
        → Source.⟦ weaken t ⟧ (x ∷ γ) ≡ Source.⟦ t ⟧ γ
      weaken-reading (con c) γ x = refl
      weaken-reading (var i) γ x = refl

      bounded-member : ∀ {n m} (ρ : Fin n → Fin m) (t : Term K n)
        (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ → (x p : S)
        → Code (memCode (var zero) (weaken (renameTm ρ t))) (x ∷ γ) p
          ≡ Code (memCode (var zero) (weaken t)) (x ∷ δ) p
      bounded-member ρ t γ δ agree x p = Compiled.code-mem-reading (var zero) (weaken (renameTm ρ t)) (x ∷ γ) p
        ∙ cong (MemForce B R z p x)
          (weaken-reading (renameTm ρ t) γ x ∙ Renaming.⟦⟧-rename ρ t γ δ agree ∙ sym (weaken-reading t δ x))
        ∙ sym (Compiled.code-mem-reading (var zero) (weaken t) (x ∷ δ) p)

    opaque
     unfolding Forces
     forces-rename : ∀ {n m} (ρ : Fin n → Fin m) (φ : Formula K n)
       (γ : Vec S m) (δ : Vec S n) → Agrees ρ γ δ → (p : S)
       → Forces (renameFo ρ φ) γ p ≡ Forces φ δ p
     forces-rename ρ (t ∈̇ u) γ δ agree = membership ρ t u γ δ agree
     forces-rename ρ (t ≐ u) γ δ agree = equality ρ t u γ δ agree
     forces-rename ρ (φ ∧̇ ψ) γ δ agree p = cong₂ _⊓_
       (forces-rename ρ φ γ δ agree p) (forces-rename ρ ψ γ δ agree p)
     forces-rename ρ (φ ∨̇ ψ) γ δ agree = negative
       (negCode (forceCode (renameFo ρ φ)) ∧̇ negCode (forceCode (renameFo ρ ψ)))
       (negCode (forceCode φ) ∧̇ negCode (forceCode ψ)) γ δ
       (λ p → cong₂ _⊓_
         (negative (forceCode (renameFo ρ φ)) (forceCode φ) γ δ (forces-rename ρ φ γ δ agree) p)
         (negative (forceCode (renameFo ρ ψ)) (forceCode ψ) γ δ (forces-rename ρ ψ γ δ agree) p))
     forces-rename ρ (φ ⇒̇ ψ) γ δ agree = implication
       (forceCode (renameFo ρ φ)) (forceCode (renameFo ρ ψ)) (forceCode φ) (forceCode ψ) γ δ
       (forces-rename ρ φ γ δ agree) (forces-rename ρ ψ γ δ agree)
     forces-rename ρ ⊥̇ γ δ agree p = refl
     forces-rename ρ (∃̇ φ) γ δ agree = existential
       (forceCode (renameFo (liftρ ρ) φ)) (forceCode φ) γ δ
       (λ x → forces-rename (liftρ ρ) φ (x ∷ γ) (x ∷ δ) (Renaming.agrees∷ x agree))
     forces-rename ρ (∀̇ φ) γ δ agree = universal
       (forceCode (renameFo (liftρ ρ) φ)) (forceCode φ) γ δ
       (λ x → forces-rename (liftρ ρ) φ (x ∷ γ) (x ∷ δ) (Renaming.agrees∷ x agree))
     forces-rename ρ (∀̇∈ t φ) γ δ agree = universal
       (impCode (memCode (var zero) (weaken (renameTm ρ t))) (forceCode (renameFo (liftρ ρ) φ)))
       (impCode (memCode (var zero) (weaken t)) (forceCode φ)) γ δ
       (λ x → implication
         (memCode (var zero) (weaken (renameTm ρ t))) (forceCode (renameFo (liftρ ρ) φ))
         (memCode (var zero) (weaken t)) (forceCode φ) (x ∷ γ) (x ∷ δ)
         (bounded-member ρ t γ δ agree x)
         (forces-rename (liftρ ρ) φ (x ∷ γ) (x ∷ δ) (Renaming.agrees∷ x agree)))
     forces-rename ρ (∃̇∈ t φ) γ δ agree = existential
       (memCode (var zero) (weaken (renameTm ρ t)) ∧̇ forceCode (renameFo (liftρ ρ) φ))
       (memCode (var zero) (weaken t) ∧̇ forceCode φ) γ δ
       (λ x p → cong₂ _⊓_ (bounded-member ρ t γ δ agree x p)
         (forces-rename (liftρ ρ) φ (x ∷ γ) (x ∷ δ) (Renaming.agrees∷ x agree) p))
