{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Truth {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; wkₜ )
open import FOL.Manipulation.ConstantMapping using ( mapFo )
open import FOL.Manipulation.Relabelling using ( ⊨-map )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Filter; Truth )
open import Forcing.Doctrine.Frame using ( Env; cons )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.Coding 𝒮 using ( Entry )
import FOL.Semantics
import Forcing.AtomicEquivalence
import Forcing.AtomicRegularity
import Forcing.ConditionOrder
import Forcing.FormulaCode
import Forcing.Logic
import Forcing.GenericQuotient
import Forcing.FormulaConstantMapping
import Forcing.Point
import Forcing.FiniteSyntax
import Forcing.Doctrine.Regular
import Forcing.Doctrine.Generic
import Forcing.Doctrine.Quotient
import Forcing.Doctrine.Frame
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; stable; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬; absurd¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Quotients = Forcing.GenericQuotient.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtFilter )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private
      module Equality = Equivalence.AtOrder B R z order using ( equality-lower; equality-dense )
      module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
      module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
      module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Neg; Imp; All )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Cond; Name♯; Below♯; memF; eqF; vec; kripke≡; all≡; module Ground )

    module WithConstants {κ} (K : Type κ) (ν : K → Logic.Name♯) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K (λ c → fst (ν c)) using ( Forces )
      open Compiled using ( Forces )
      private module Source = At K (λ c → fst (ν c)) using ( ⟦_⟧ )
      open Logic.Ground K ν using ( frame; term-vec )
      private module D = Forcing.Doctrine.Regular frame using ( Reg; Neg; Pred; module Doctrine )

      memReg : (x y : Logic.Name♯) → D.Reg (Logic.memF x y)
      memReg x y = (λ p q b h → Membership.membership-lower (fst x) (fst y) (fst p) (fst q) (fst (snd p)) b h) ,
        λ p h → Membership.membership-dense (fst x) (fst y) (fst p) (fst (snd p)) λ q hq →
          stable (∃̄[ r ∶ S ] Below B R z r q ∧̃ MemForce B R z r (fst x) (fst y)) λ k →
            ⊥*-rec (h (q , fst hq , fst (snd hq)) hq λ r b m → ⊥₀-rec (k ∣ fst r , b , m ∣¬¬))

      eqReg : (x y : Logic.Name♯) → D.Reg (Logic.eqF x y)
      eqReg x y = (λ p q b h → Equality.equality-lower (fst x) (fst y) (snd x) (snd y) (fst p) (fst q) (fst (snd p)) b h) ,
        λ p h → Equality.equality-dense (fst x) (fst y) (snd x) (snd y) (fst p) (fst (snd p)) λ q hq →
          stable (∃̄[ r ∶ S ] Below B R z r q ∧̃ EqForce B R z r (fst x) (fst y)) λ k →
            ⊥*-rec (h (q , fst hq , fst (snd hq)) hq λ r b m → ⊥₀-rec (k ∣ fst r , b , m ∣¬¬))

      ⟦_⟧ᴾ : ∀ {n} → Formula K n → D.Pred n
      ⟦ φ ⟧ᴾ = Hyperdoctrine.⟦_⟧ (D.Doctrine.forcing memReg eqReg) φ

      ⟦_⟧ᴰ : ∀ {n} → Formula K n → Env ν n → Logic.Cond → Ω♯ (ℓ-suc ℓ)
      ⟦ φ ⟧ᴰ = ⟦ φ ⟧ᴾ .fst

      private
        bound : ∀ {n} → Term K n → Logic.Name♯ → Env ν n → Logic.Cond → Ω♯ (ℓ-suc ℓ)
        bound t x ρ = Logic.memF x (Forcing.Doctrine.Frame.term ν (wkₜ t) (cons ν x ρ))

        bound-agree : ∀ {n} (t : Term K n) (x : Logic.Name♯) (ρ : Env ν n) (d : Logic.Cond)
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
        agree ⊥̇ ρ c = Ω♯≡ ⊥*-rec λ h → h c (Conditions.below-refl (fst c) (fst (snd c)) (snd (snd c))) tt*
        agree (∃̇ φ) ρ = Logic.kripke≡
          (λ q → Codes.All (λ x → Codes.Neg (Forces φ (x ∷ Logic.vec ρ)) q)) (λ _ → ⊥̃)
          (λ d → ∀̃[ x ∶ Logic.Name♯ ] D.Neg (⟦ φ ⟧ᴰ (cons ν x ρ)) d) (λ _ → ⊥̃)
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
          (λ d → ∀̃[ x ∶ Logic.Name♯ ] D.Neg (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) d) (λ _ → ⊥̃)
          (λ d → Logic.all≡ (λ x → Codes.Neg (λ r → MemForce B R z r x (Source.⟦ wkₜ t ⟧ (x ∷ Logic.vec ρ))
              ∧̃ Forces φ (x ∷ Logic.vec ρ) r) (fst d))
            (λ x → D.Neg (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) d) λ x → Logic.kripke≡
            (λ r → MemForce B R z r (fst x) (Source.⟦ wkₜ t ⟧ (fst x ∷ Logic.vec ρ)) ∧̃ Forces φ (fst x ∷ Logic.vec ρ) r)
            (λ _ → ⊥̃) (λ r → bound t x ρ r ∧̃ ⟦ φ ⟧ᴰ (cons ν x ρ) r) (λ _ → ⊥̃)
            (λ r → cong₂ _∧̃_ (bound-agree t x ρ r) (agree φ (cons ν x ρ) r)) (λ _ → refl) d) (λ _ → refl)

        negative φ ρ = Logic.kripke≡ (Forces φ (Logic.vec ρ)) (λ _ → ⊥̃) (⟦ φ ⟧ᴰ ρ) (λ _ → ⊥̃) (agree φ ρ) (λ _ → refl)

  module AtMeets (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (filter : Filter B R z U) (m : Forcing.Point.AtOrder.Meets 𝒮 B R z order U filter) where

    module Quotient = Quotients.AtFilter B R z order U filter
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; 𝒻; isSetValidName )
    open Quotient public
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership; representative; point )
    private
      module Equality = Equivalence.AtOrder B R z order using ( equality-lower; equality-dense )
      module Membership = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; membership-dense )
      module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
      module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Neg; Imp; All; Code; defined-code )
      module Logic = Forcing.Logic.AtOrder 𝒮 B R z order
        using ( Cond; Name♯; Below♯; memF; eqF; site; vec; lookup-vec; kripke≡; all≡; Regular; module Ground )
      module Meets = Forcing.Point.AtOrder.Meets m using ( decide; meets )
      module Order = AtOrder B R z order using ( module WithConstants )
    open Filter filter using ( proper )
    open ConditionOrder order using ( zero-only )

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

    lift-environment : ∀ {n} (η : Vec Carrier n) → ⟨ ¬¬♯ (Σ[ γ ∶ Vec ValidName n ] EnvVal γ η) ⟩♯
    lift-environment [] = ∣ [] , (λ ()) ∣¬¬
    lift-environment (x ∷ η) = bind¬¬ (representative x) λ { (d , equal) → map¬¬
      (λ { (γ , h) → d ∷ γ , λ { zero → equal ; (suc i) → h i } }) (lift-environment η) }

    names-vec : ∀ {n} (γ : Vec ValidName n) → names γ ≡ Logic.vec (λ i → lookup i γ)
    names-vec [] = refl
    names-vec (d ∷ γ) = cong (fst d ∷_) (names-vec γ)

    module WithConstants {κ} (K : Type κ) (ν : K → ValidName) where

      module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z K (λ c → fst (ν c))
      module Model = FOL.Semantics.At structure (stableTruth _) K (λ c → value (ν c)) using ( _⊨_; ⟦_⟧ )
      open Model using () renaming ( _⊨_ to _⊨ᴺ_; ⟦_⟧ to ⟦_⟧ᴺ )
      open Compiled using ( Forces )

      termName : ∀ {n} → Term K n → Vec ValidName n → ValidName
      termName (con c) γ = ν c
      termName (var i) γ = lookup i γ

      open Logic.Ground K ν using ( frame )
      open Order.WithConstants K ν public using ( agree )
      private
        module D = Forcing.Doctrine.Regular frame using ( Reg; Neg; Pred; neg-in; neg-out; lowerᶠ; closed; module Doctrine )
        module GP = Forcing.Doctrine.Generic frame using ( Meets; Decides; meets₂ )
        module Mapping = Forcing.FormulaConstantMapping.AtParameters.Along 𝒮 B R z K ValidName ν fst using ( forcing-mapping )
        module Agree = FOL.Semantics.Agree structure (stableTruth (ZFStructure.S structure)) K (λ c → value (ν c)) using ( agree; module H )

        open Order.WithConstants K ν using ( memReg; eqReg; ⟦_⟧ᴰ )
        open Forcing.Doctrine.Frame.Filter Quotient.𝒻 using ( Gt; gt-in; gt-out )


      private
        named : ∀ {n} (ρ : Env ν n) → Forcing.Point.AtOrder.NamedEnv 𝒮 B R z order (Logic.vec ρ)
        named ρ i = subst (λ x → ⟨ Name B x ⟩♯) (sym (Logic.lookup-vec i ρ)) (snd (ρ i))

        regular : ∀ {n} (a : D.Pred n) (ρ : Env ν n) (C : Formula S (4 + n))
          → ((ρ′ : Env ν n) (c : Logic.Cond) → Codes.Code C (Logic.vec ρ′) (fst c) ≡ a .fst ρ′ c)
          → Logic.Regular (Codes.Code C (Logic.vec ρ))
        regular a ρ C e = record
          { lower = λ p q hp hq x → let q′ = q , fst hq , fst (snd hq) in subst ⟨_⟩♯ (sym (e ρ q′))
              (D.lowerᶠ a ρ (p , hp , λ h → fst (snd hq) (zero-only q (fst hq) (subst (λ c → ⟨ Entry q c R ⟩♯) (reflect p z h) (snd (snd hq)))))
                q′ hq (subst ⟨_⟩♯ (e ρ _) x))
          ; closed = λ p hp dense → subst ⟨_⟩♯ (sym (e ρ (p , hp))) (D.closed a ρ (p , hp) (D.neg-in {f = D.Neg (a .fst ρ)} {p = p , hp} λ q b y →
              absurd¬¬ (λ { (r , hr , x) → D.neg-out {f = a .fst ρ} {p = q} y (r , fst hr , fst (snd hr)) hr (subst ⟨_⟩♯ (e ρ _) x) }) (dense (fst q) b))) }

        decides : GP.Decides Quotient.𝒻
        decides a ρ na nn = rec₁ isProp⊥ (λ { (C , e) → absurd¬¬ (⊎-rec
            (absurd¬¬ λ { (p , hp , x) → na (p , proper p hp) hp (subst ⟨_⟩♯ (e ρ (p , proper p hp)) x) })
            (absurd¬¬ λ { (p , hp , x) → nn (p , proper p hp) hp (D.neg-in {f = a .fst ρ} {p = p , proper p hp} λ q b y → ⊥*-rec (x (fst q) b (subst ⟨_⟩♯ (sym (e ρ q)) y))) }))
          (Meets.decide (Codes.Code C (Logic.vec ρ)) (Codes.defined-code C (Logic.vec ρ)) (regular a ρ C e)) }) (a .snd .snd)

        𝓂 : GP.Meets memReg eqReg Quotient.𝒻
        𝓂 = record { G-meets₂ = GP.meets₂ Quotient.𝒻 decides ; G-meets = λ ψ ρ c g z none →
          absurd¬¬ (λ { (x , hx , t) → absurd¬¬ (λ { (q , hq , f) → none (x , hx) (q , proper q hq) hq
              (subst ⟨_⟩♯ (Mapping.forcing-mapping ψ (x ∷ Logic.vec ρ) q ∙ agree ψ (cons ν (x , hx) ρ) (q , proper q hq)) f) }) t })
            (Meets.meets (mapFo ν ψ) (Logic.vec ρ) (named ρ) (fst c) g
              (subst ⟨_⟩♯ (sym (Mapping.forcing-mapping (∃̇ ψ) (Logic.vec ρ) (fst c) ∙ agree (∃̇ ψ) ρ c)) z)) }

        module FT = Forcing.Doctrine.Quotient.AtGeneric frame memReg eqReg Quotient.𝒻 𝓂 Quotient.isSetValidName using ( module Into )
        module Into = FT.Into structure (λ c → value (ν c))

        classes : Into.Sur.StrongHom
        classes = Forcing.Doctrine.Quotient.AtFilter.WithCarrier.WithConstants.classes Logic.site Quotient.isSetValidName Quotient.𝒻
          structure value value-membership value-equality representative ν

      gt-truth : ∀ {n} (φ : Formula K n) (ρ : Env ν n) → Truth U (Forces φ (Logic.vec ρ)) ≡ Gt (⟦ φ ⟧ᴰ ρ)
      gt-truth φ ρ = Ω♯≡
        (rec¬¬ (Gt (⟦ φ ⟧ᴰ ρ)) λ { (p , hp , x) → gt-in {f = ⟦ φ ⟧ᴰ ρ} λ H →
          H (p , proper p hp) hp (subst ⟨_⟩♯ (agree φ ρ (p , proper p hp)) x) })
        λ t → stable (Truth U (Forces φ (Logic.vec ρ))) λ k → gt-out {f = ⟦ φ ⟧ᴰ ρ} t λ c g y →
          k ∣ fst c , g , subst ⟨_⟩♯ (sym (agree φ ρ c)) y ∣¬¬

      forcing-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) (η : Vec Carrier n)
        → EnvVal γ η → Truth U (Forces φ (names γ)) ≡ (η ⊨ᴺ φ)
      forcing-truth φ γ η h = cong (λ δ → Truth U (Forces φ δ)) (names-vec γ)
        ∙ gt-truth φ (λ i → lookup i γ)
        ∙ Into.forcing-theorem classes φ (λ i → lookup i γ)
        ∙ cong (Hyperdoctrine.⟦_⟧ Agree.H.hyperdoctrine φ) (funExt h)
        ∙ Agree.agree φ η

      canonical-truth : ∀ {n} (φ : Formula K n) (γ : Vec ValidName n) → Truth U (Forces φ (names γ)) ≡ (values γ ⊨ᴺ φ)
      canonical-truth φ γ = forcing-truth φ γ (values γ) (env-values γ)

    private
      module Named = WithConstants ValidName (λ d → d) using ( forcing-truth; module Compiled )
      module Literals = FOL.Semantics.At structure (stableTruth _) Carrier (λ x → x) using ( _⊨_ )
      module Lifting = Forcing.FiniteSyntax.Along value representative using ( lift-formula )

    lift-formula : ∀ {n} (φ : Formula Carrier n) → ⟨ ¬¬♯ (Σ[ ψ ∶ Formula ValidName n ] mapFo value ψ ≡ φ) ⟩♯
    lift-formula = Lifting.lift-formula

    literal-truth : ∀ {n} (φ : Formula Carrier n) (η : Vec Carrier n)
      → ⟨ ¬¬♯ (Σ[ ψ ∶ Formula ValidName n ] Σ[ γ ∶ Vec ValidName n ]
        (mapFo value ψ ≡ φ) × EnvVal γ η × (Truth U (Named.Compiled.Forces ψ (names γ)) ≡ Literals._⊨_ η φ)) ⟩♯
    literal-truth φ η = bind¬¬ (lift-formula φ) λ { (ψ , formula-path) → map¬¬ (λ { (γ , parameters) →
      ψ , γ , formula-path , parameters , (Named.forcing-truth ψ γ η parameters
        ∙ sym (⊨-map structure (stableTruth _) value (λ x → x) ψ η) ∙ cong (Literals._⊨_ η) formula-path) }) (lift-environment η) }

  module AtPoint (B R z : S) (order : ConditionOrder B R z) (π : Forcing.Point.AtOrder.Point 𝒮 B R z order) =
    AtMeets B R z order (Forcing.Point.AtOrder.Point.U π) (Forcing.Point.AtOrder.Point.filter π)
      (Forcing.Point.AtOrder.Point.meets π)
