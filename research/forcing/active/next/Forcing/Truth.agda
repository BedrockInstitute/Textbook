{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Truth {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∣_∣♯; map♯; bind♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; wkₜ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic; Truth )
open import Forcing.ClassicalSheaf using ( stable♯ )
open import Forcing.Doctrine.Frame using ( Env; cons )
import FOL.Semantics
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.ConditionOrder
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.GenericExtensionality
import Forcing.FiniteSyntax
import Forcing.Doctrine.Regular
import Forcing.Doctrine.Generic
import Forcing.Doctrine.Quotient
import Forcing.Doctrine.Frame

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Extensions = Forcing.GenericExtensionality.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtGeneric )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtGeneric (nr : NullResizing ℓ) (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    module Extension = Extensions.AtGeneric nr B R z order U generic
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; module Quotient )
    open Extension public
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading )
    private
      module Quotient = Extension.Quotient
      module Equality = Equivalence.AtOrder B R z order using ( equality-lower; equality-dense )
      module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
      module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
      module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Neg; Imp; All )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R z order
        using ( Cond; Name♯; Below♯; memF; eqF; site; vec; kripke≡; all≡; module Ground; module WithSeparation )
    open Generic generic using ( proper )

    names : ∀ {n} → Vec ValidName n → Vec S n
    names [] = []
    names (d ∷ γ) = fst d ∷ names γ

    values : ∀ {n} → Vec ValidName n → Vec Carrier n
    values [] = []
    values (d ∷ γ) = value d ∷ values γ

    EnvVal : ∀ {n} → Vec ValidName n → Vec Carrier n → Type (ℓ-suc ℓ)
    EnvVal γ η = ∀ i → value (lookup i γ) ≡ lookup i η

    env-cons : ∀ {n} (γ : Vec ValidName n) (η : Vec Carrier n) → EnvVal γ η → (d : ValidName) → EnvVal (d ∷ γ) (value d ∷ η)
    env-cons γ η h d zero = refl
    env-cons γ η h d (suc i) = h i

    env-values : ∀ {n} (γ : Vec ValidName n) → EnvVal γ (values γ)
    env-values (d ∷ γ) zero = refl
    env-values (d ∷ γ) (suc i) = env-values γ i

    lift-environment : ∀ {n} (η : Vec Carrier n) → ∥ Σ[ γ ∶ Vec ValidName n ] EnvVal γ η ∥♯[ ℓ ]
    lift-environment [] = ∣ [] , (λ ()) ∣♯
    lift-environment (x ∷ η) = bind♯ (representative x) λ { (d , equal) → map♯
      (λ { (γ , h) → d ∷ γ , λ { zero → equal ; (suc i) → h i } }) (lift-environment η) }

    names-vec : ∀ {n} (γ : Vec ValidName n) → names γ ≡ Logic.vec (λ i → lookup i γ)
    names-vec [] = refl
    names-vec (d ∷ γ) = cong (fst d ∷_) (names-vec γ)

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K (λ c → fst (ν c))
      module Model = FOL.Semantics.At structure (sheafTruth _) K (λ c → value (ν c)) using ( _⊨_; ⟦_⟧ )
      open Model using () renaming ( _⊨_ to _⊨ᴺ_; ⟦_⟧ to ⟦_⟧ᴺ )
      open Compiled using ( Forces )

      termName : ∀ {n} → Term K n → Vec ValidName n → ValidName
      termName (con c) γ = ν c
      termName (var i) γ = lookup i γ

      private module Source = At K (λ c → fst (ν c)) using ( ⟦_⟧ )
      open Logic.Ground K ν using ( frame; term-vec )
      private
        module D = Forcing.Doctrine.Regular frame using ( Reg; Neg )
        module GP = Forcing.Doctrine.Generic frame using ( Meets )
        module Agree = FOL.Semantics.Agree structure (sheafTruth (ZFStructure.S structure)) K (λ c → value (ν c)) using ( agree; module H )

        memReg : (x y : ValidName) → D.Reg (Logic.memF x y)
        memReg x y = (λ p q b h → Membership.membership-lower (fst x) (fst y) (fst p) (fst q) (fst (snd p)) b h) ,
          λ p h → Membership.membership-dense (fst x) (fst y) (fst p) (fst (snd p)) λ q hq →
            stable♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ MemForce B R z r (fst x) (fst y)) λ k →
              ⊥*-rec (h (q , fst hq , fst (snd hq)) hq λ r b m → ⊥₀-rec (k ∣ fst r , b , m ∣♯))

        eqReg : (x y : ValidName) → D.Reg (Logic.eqF x y)
        eqReg x y = (λ p q b h → Equality.equality-lower (fst x) (fst y) (snd x) (snd y) (fst p) (fst q) (fst (snd p)) b h) ,
          λ p h → Equality.equality-dense (fst x) (fst y) (snd x) (snd y) (fst p) (fst (snd p)) λ q hq →
            stable♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ EqForce B R z r (fst x) (fst y)) λ k →
              ⊥*-rec (h (q , fst hq , fst (snd hq)) hq λ r b m → ⊥₀-rec (k ∣ fst r , b , m ∣♯))

        𝓂 : GP.Meets Quotient.𝒻
        𝓂 = Logic.WithSeparation.meets separate nr U generic K ν

        module FT = Forcing.Doctrine.Quotient.AtGeneric frame memReg eqReg Quotient.𝒻 𝓂 Quotient.isSetValidName using ( module H₁; module Into )
        module Into = FT.Into structure (λ c → value (ν c))

        classes : Into.Sur.StrongHom
        classes = Forcing.Doctrine.Quotient.AtFilter.WithConstants.classes Logic.site Quotient.isSetValidName Quotient.𝒻 Quotient.congruence ν
        open Forcing.Doctrine.Frame.Filter Quotient.𝒻 using ( Gt; gt-in; gt-out )

        ⟦_⟧ᴰ : ∀ {n} → Formula K n → Env ν n → Logic.Cond → Ω♯⁺ ℓ
        ⟦ φ ⟧ᴰ = Hyperdoctrine.⟦_⟧ FT.H₁.forcing φ .fst

      private
        bound : ∀ {n} → Term K n → ValidName → Env ν n → Logic.Cond → Ω♯⁺ ℓ
        bound t x ρ = Logic.memF x (Forcing.Doctrine.Frame.term ν (wkₜ t) (cons ν x ρ))

        bound-agree : ∀ {n} (t : Term K n) (x : ValidName) (ρ : Env ν n) (d : Logic.Cond)
          → MemForce B R z (fst d) (fst x) (Source.⟦ wkₜ t ⟧ (fst x ∷ Logic.vec ρ)) ≡ bound t x ρ d
        bound-agree t x ρ d = cong (MemForce B R z (fst d) (fst x)) (term-vec (wkₜ t) (cons ν x ρ))

      opaque
        unfolding Forces

        negative : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (d : Logic.Cond)
          → Codes.Neg (Forces φ (Logic.vec ρ)) (fst d) ≡ D.Neg (⟦ φ ⟧ᴰ ρ) d

        agree : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (c : Logic.Cond) → Forces φ (Logic.vec ρ) (fst c) ≡ ⟦ φ ⟧ᴰ ρ c
        agree (t ∈̇ u) ρ c = cong₂ (MemForce B R z (fst c)) (term-vec t ρ) (term-vec u ρ)
        agree (t ≐ u) ρ c = cong₂ (EqForce B R z (fst c)) (term-vec t ρ) (term-vec u ρ)
        agree (φ ∧̇ ψ) ρ c = cong₂ _∧̃_ (agree φ ρ c) (agree ψ ρ c)
        agree (φ ∨̇ ψ) ρ = Logic.kripke≡
          (λ q → Codes.Neg (Forces φ (Logic.vec ρ)) q ∧̃ Codes.Neg (Forces ψ (Logic.vec ρ)) q) (λ _ → ⊥̃)
          (λ d → D.Neg (⟦ φ ⟧ᴰ ρ) d ∧̃ D.Neg (⟦ ψ ⟧ᴰ ρ) d) (λ _ → ⊥̃)
          (λ d → cong₂ _∧̃_ (negative φ ρ d) (negative ψ ρ d)) (λ _ → refl)
        agree (φ ⇒̇ ψ) ρ = Logic.kripke≡ (Forces φ (Logic.vec ρ)) (Forces ψ (Logic.vec ρ)) (⟦ φ ⟧ᴰ ρ) (⟦ ψ ⟧ᴰ ρ)
          (agree φ ρ) (agree ψ ρ)
        agree ⊥̇ ρ c = Ω♯⁺≡ ⊥*-rec λ h → h c (Conditions.below-refl (fst c) (fst (snd c)) (snd (snd c))) tt*
        agree (∃̇ φ) ρ = Logic.kripke≡
          (λ q → Codes.All (λ x → Codes.Neg (Forces φ (x ∷ Logic.vec ρ)) q)) (λ _ → ⊥̃)
          (λ d → ∀̃[ x ∶ ValidName ] D.Neg (⟦ φ ⟧ᴰ (cons ν x ρ)) d) (λ _ → ⊥̃)
          (λ d → Logic.all≡ (λ x → Codes.Neg (Forces φ (x ∷ Logic.vec ρ)) (fst d)) (λ x → D.Neg (⟦ φ ⟧ᴰ (cons ν x ρ)) d)
            (λ x → negative φ (cons ν x ρ) d)) (λ _ → refl)
        agree (∀̇ φ) ρ c = Logic.all≡ (λ x → Forces φ (x ∷ Logic.vec ρ) (fst c)) (λ x → ⟦ φ ⟧ᴰ (cons ν x ρ) c)
          (λ x → agree φ (cons ν x ρ) c)
        agree (∀̇∈ t φ) ρ c = Logic.all≡
          (λ x → Codes.Imp (λ q → MemForce B R z q x (Source.⟦ wkₜ t ⟧ (x ∷ Logic.vec ρ))) (Forces φ (x ∷ Logic.vec ρ)) (fst c))
          (λ x → ∀̃[ d ∶ Logic.Cond ] Logic.Below♯ d c ⇒̃ (bound t x ρ d ⇒̃ ⟦ φ ⟧ᴰ (cons ν x ρ) d))
          (λ x → Logic.kripke≡ (λ q → MemForce B R z q (fst x) (Source.⟦ wkₜ t ⟧ (fst x ∷ Logic.vec ρ)))
            (Forces φ (fst x ∷ Logic.vec ρ)) (bound t x ρ) (⟦ φ ⟧ᴰ (cons ν x ρ))
            (bound-agree t x ρ) (agree φ (cons ν x ρ)) c)
        agree (∃̇∈ t φ) ρ = Logic.kripke≡
          (λ q → Codes.All (λ x → Codes.Neg (λ r → MemForce B R z r x (Source.⟦ wkₜ t ⟧ (x ∷ Logic.vec ρ))
            ∧̃ Forces φ (x ∷ Logic.vec ρ) r) q)) (λ _ → ⊥̃)
          (λ d → ∀̃[ x ∶ ValidName ] D.Neg (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) d) (λ _ → ⊥̃)
          (λ d → Logic.all≡ (λ x → Codes.Neg (λ r → MemForce B R z r x (Source.⟦ wkₜ t ⟧ (x ∷ Logic.vec ρ))
              ∧̃ Forces φ (x ∷ Logic.vec ρ) r) (fst d))
            (λ x → D.Neg (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) d) λ x → Logic.kripke≡
            (λ r → MemForce B R z r (fst x) (Source.⟦ wkₜ t ⟧ (fst x ∷ Logic.vec ρ)) ∧̃ Forces φ (fst x ∷ Logic.vec ρ) r)
            (λ _ → ⊥̃) (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) (λ _ → ⊥̃)
            (λ r → cong₂ _∧̃_ (bound-agree t x ρ r) (agree φ (cons ν x ρ) r)) (λ _ → refl) d) (λ _ → refl)

        negative φ ρ = Logic.kripke≡ (Forces φ (Logic.vec ρ)) (λ _ → ⊥̃) (⟦ φ ⟧ᴰ ρ) (λ _ → ⊥̃) (agree φ ρ) (λ _ → refl)

      gt-truth : ∀ {n} (φ : Formula K n) (ρ : Env ν n) → Truth U (Forces φ (Logic.vec ρ)) ≡ Gt (⟦ φ ⟧ᴰ ρ)
      gt-truth φ ρ = Ω♯⁺≡
        (recΩ (Gt (⟦ φ ⟧ᴰ ρ)) λ { (p , hp , x) → gt-in {f = ⟦ φ ⟧ᴰ ρ} λ H →
          H (p , proper p hp) hp (subst ⟨_⟩♯ (agree φ ρ (p , proper p hp)) x) })
        λ t → stable♯ nr (Truth U (Forces φ (Logic.vec ρ))) λ k → gt-out {f = ⟦ φ ⟧ᴰ ρ} t λ c g y →
          k ∣ fst c , g , subst ⟨_⟩♯ (sym (agree φ ρ c)) y ∣♯

      forcing-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
        → EnvVal γ η → Truth U (Forces φ (names γ)) ≡ (η ⊨ᴺ φ)
      forcing-truth φ γ η h = cong (λ δ → Truth U (Forces φ δ)) (names-vec γ)
        ∙ gt-truth φ (λ i → lookup i γ)
        ∙ Into.forcing-theorem nr classes φ (λ i → lookup i γ)
        ∙ cong (Hyperdoctrine.⟦_⟧ Agree.H.hyperdoctrine φ) (funExt h)
        ∙ Agree.agree φ η

      canonical-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) → Truth U (Forces φ (names γ)) ≡ (values γ ⊨ᴺ φ)
      canonical-truth φ γ = forcing-truth φ γ (values γ) (env-values γ)

    private
      module Named = WithConstants ValidName (λ d → d) using ( forcing-truth; module Compiled )
      module Literals = FOL.Semantics.At structure (sheafTruth _) Carrier (λ x → x) using ( _⊨_ )
      module Lifting = Forcing.FiniteSyntax.Along value representative using ( lift-formula )

    lift-formula : ∀ {n} (φ : Formula Carrier n) → ∥ Σ[ ψ ∶ Formula ValidName n ] mapFo value ψ ≡ φ ∥♯[ ℓ ]
    lift-formula = Lifting.lift-formula

    literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
      → ∥ Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
        (mapFo value ψ ≡ φ) × EnvVal γ η × (Truth U (Named.Compiled.Forces ψ (names γ)) ≡ Literals._⊨_ η φ) ∥♯[ ℓ ]
    literal-truth φ η = bind♯ (lift-formula φ) λ { (ψ , formula-path) → map♯ (λ { (γ , parameters) →
      ψ , γ , formula-path , parameters , (Named.forcing-truth ψ γ η parameters
        ∙ sym (⊨-map structure value (λ x → x) ψ η) ∙ cong (Literals._⊨_ η) formula-path) }) (lift-environment η) }
