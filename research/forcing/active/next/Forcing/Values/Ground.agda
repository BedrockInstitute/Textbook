{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Values.Ground {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive; positiveFormula; positiveFormula-reading )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; _≤ᴮ_ )
open import Forcing.Doctrine.Frame using ( Env )
import Forcing.Logic
import Forcing.Values
import Forcing.Doctrine.Regular
import Forcing.RegularOpen
import Forcing.RegularOpenCompletion
import Forcing.Truth
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module AtOrder
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (B R z : S) (order : ConditionOrder B R z) {κ} (K : Type κ) (ν : K → Forcing.Logic.ValidName 𝒮 B) where

  module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Cond; vec; module Codes; module Ground )
  open Logic using ( Cond; vec )
  open Logic.Ground K ν using ( frame )
  module D = Forcing.Doctrine.Regular frame using ( Pred; Reg; lowerᶠ; closed; ⊤ᶠ )
  module V = Forcing.Values frame using ( ε; CodeOf; isPropCodeOf; Codes; module AtCodes )

  Witness : ∀ {n} → D.Pred n → Type (ℓ-suc (ℓ-suc ℓ))
  Witness {n} a = Σ[ C ∶ Formula S (4 + n) ] ((σ : Env ν n) (c : Cond) → Logic.Codes.Code C (vec σ) (fst c) ≡ a .fst σ c)

  module Select {n} (a : D.Pred n) (ρ : Env ν n) (w : Witness a) where

    X : S
    X = ℩ (separate B (positiveFormula B z ∧̇ unary (fst w) (z ∷ R ∷ B ∷ vec ρ)))

    private
      spec : (x : S) → (x ∈ˢ X) ≡ ((x ∈ˢ B) ∧̃ (Positive B z x ∧̃ Logic.Codes.Code (fst w) (vec ρ) x))
      spec x = ℩-spec (separate B (positiveFormula B z ∧̇ unary (fst w) (z ∷ R ∷ B ∷ vec ρ))) x
        ∙ cong ((x ∈ˢ B) ∧̃_) (cong₂ _∧̃_ (positiveFormula-reading B z x) (unary-reading (fst w) (z ∷ R ∷ B ∷ vec ρ) x))

    xpos : (x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ Positive B z x ⟩♯
    xpos x m = fst (snd (subst ⟨_⟩♯ (spec x) m))

    xout : (c : Cond) → ⟨ fst c ∈ˢ X ⟩♯ → ⟨ a .fst ρ c ⟩♯
    xout c m = subst ⟨_⟩♯ (snd w ρ c) (snd (snd (subst ⟨_⟩♯ (spec (fst c)) m)))

    xin : (c : Cond) → ⟨ a .fst ρ c ⟩♯ → ⟨ fst c ∈ˢ X ⟩♯
    xin c x = subst ⟨_⟩♯ (sym (spec (fst c))) (fst (snd c) , snd c , subst ⟨_⟩♯ (sym (snd w ρ c)) x)

    xlower : (p q : S) → ⟨ Positive B z q ⟩♯ → ⟨ Below B R z q p ⟩♯ → ⟨ p ∈ˢ X ⟩♯ → ⟨ q ∈ˢ X ⟩♯
    xlower p q hq b m = xin (q , hq) (D.lowerᶠ a ρ (p , xpos p m) (q , hq) b (xout (p , xpos p m) m))

  module RegularOpen
    (extensional : {s t : S} → ((x : S) → (x ∈ˢ s) ≡ (x ∈ˢ t)) → s ≡ t)
    (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

    private module RO = Forcing.RegularOpen.WithOperations.AtOrder 𝒮 extensional separate power B R z order using ( completion; regular; positive-member; positives-reading; in-completion; ≤-antisym )

    _∋_ : Pt RO.completion → Cond → Ω♯ (ℓ-suc ℓ)
    u ∋ c = fst c ∈ˢ fst u

    code-ext : {u v : Pt RO.completion} → ((c : Cond) → ⟨ u ∋ c ⟩♯ → ⟨ v ∋ c ⟩♯) → ((c : Cond) → ⟨ v ∋ c ⟩♯ → ⟨ u ∋ c ⟩♯) → u ≡ v
    code-ext {u} {v} f g = RO.≤-antisym u v (λ x m → f (x , RO.positive-member u x m) m) (λ x m → g (x , RO.positive-member v x m) m)

    code-reg : (u : Pt RO.completion) → D.Reg (u ∋_)
    code-reg u = (λ p q b m → fst (RO.regular u) (fst p) (fst q) (fst (snd p)) b m) ,
      λ p h → snd (RO.regular u) (fst p) (snd p) λ q hq k → h (q , fst hq , fst (snd hq)) hq λ r hr m → k (fst r) hr m

    opaque
      coded : ∀ {n} (a : D.Pred n) (ρ : Env ν n) → V.CodeOf _∋_ a ρ
      coded a ρ = rec₁ (V.isPropCodeOf _∋_ code-ext a ρ) code (a .snd .snd)
        where
        code : Witness a → V.CodeOf _∋_ a ρ
        code w = (X , RO.in-completion X (λ x m → subst ⟨_⟩♯ (sym (RO.positives-reading x)) (xpos x m))
            ((λ p q _ b m → xlower p q (fst b , fst (snd b)) b m) ,
             λ p hp h → xin (p , hp) (D.closed a ρ (p , hp) λ q hq k →
               h (fst q) hq λ r hr m → k (r , fst hr , fst (snd hr)) hr (xout (r , fst hr , fst (snd hr)) m)))) ,
          xout , xin
          where open Select a ρ w using ( X; xpos; xin; xout; xlower )

    algebra : V.Codes (ℓ-suc ℓ)
    algebra = record { Code = Pt RO.completion ; _∋_ = _∋_ ; code-ext = code-ext ; code-reg = code-reg
      ; code-adm = λ u → ∣ var zero ∈̇ con (fst u) , (λ σ c → Ω♯≡ (λ h → h) (λ h → h)) ∣₁ ; coded = coded }

    open V.AtCodes algebra public

    module WithTruth (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y) (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
      (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
      (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)))) where

      private
        module Agree = Forcing.Truth.WithOperations.AtOrder.WithConstants 𝒮 reflect realize pairing separate unite power B R z order K ν using ( ⟦_⟧ᴾ; agree; module Compiled )
        module Completion = Forcing.RegularOpenCompletion.WithOperations.AtOrder 𝒮 extensional separate power B R z order using ( principal; principal-bound )
      open Agree public using ( ⟦_⟧ᴾ; module Compiled )
      open Completion public using ( principal )

      forcing-member : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (c : Cond) → Compiled.Forces φ (vec ρ) (fst c) ≡ value ⟦ φ ⟧ᴾ ρ ∋ c
      forcing-member φ ρ c = Agree.agree φ ρ c ∙ (λ i → reads ⟦ φ ⟧ᴾ ρ i c)

      forcing-value : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (c : Cond)
        → Compiled.Forces φ (vec ρ) (fst c) ≡ (principal (fst c) ≤ᴮ value ⟦ φ ⟧ᴾ ρ)
      forcing-value φ ρ c = forcing-member φ ρ c ∙ sym (Completion.principal-bound (fst c) (snd c) (value ⟦ φ ⟧ᴾ ρ))
