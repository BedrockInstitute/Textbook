{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Values.Boolean {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; recΩ; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; ⊆ˢ-trans )
open import Forcing.AxiomSyntax using ( pairingSentence )
open import Forcing.ClassicalSheaf using ( stable♯ )
open import Forcing.Doctrine.Frame using ( Env )
import Forcing.Logic
import Forcing.FormulaCode
import Forcing.BooleanPredicateClauses
import Forcing.PairingForcing
import Forcing.Truth
import Forcing.Values.Ground

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module AtAlgebra (nr : NullResizing ℓ) (B : S) (L : Lattice B) (Cm : Complement B L) (Kc : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ∧̃ ((q ∈ˢ B) ∧̃ (p ⊆ˢ q)))) where

    open Lattice L using ( ⊤ᴮ; ⊥ᴮ; ⊤-greatest )
    open CodedComplete Kc using ( supᴮ; sup-ub )
    private
      module Predicates = Forcing.BooleanPredicateClauses 𝒮 nr reflect realize extensional B L Cm Kc R reading using ( positive-extensional; module Density; module Relation )
      module Order = Predicates.Relation.Order using ( order )
      module Truths = Forcing.Truth.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

    module WithConstants {κ} (K : Type κ) (ν : K → Forcing.Logic.ValidName 𝒮 B) where

      module G = Forcing.Values.Ground.AtOrder 𝒮 separate B R (fst ⊥ᴮ) Order.order K ν using ( module Logic; module D; module V; Witness; module Select )
      open G.Logic using ( Cond; vec )
      module Agree = Truths.AtOrder.WithConstants nr B R (fst ⊥ᴮ) Order.order K ν using ( ⟦_⟧ᴾ; agree; module Compiled )
      open Agree public using ( ⟦_⟧ᴾ )

      _∋_ : Pt B → Cond → Ω♯⁺ ℓ
      u ∋ c = fst c ⊆ˢ fst u

      private
        pt : Cond → Pt B
        pt c = fst c , fst (snd c)

      code-ext : {u v : Pt B} → ((c : Cond) → ⟨ u ∋ c ⟩♯ → ⟨ v ∋ c ⟩♯) → ((c : Cond) → ⟨ v ∋ c ⟩♯ → ⟨ u ∋ c ⟩♯) → u ≡ v
      code-ext {u} {v} f g = Predicates.positive-extensional u v λ p hp → Ω♯⁺≡ (f (cond p hp)) (g (cond p hp))
        where
        cond : (p : Pt B) → ⟨ Predicates.Density.Nonzero p ⟩♯ → Cond
        cond p hp = fst p , snd p , λ e → hp (Pt≡ (reflect (fst p) (fst ⊥ᴮ) e))

      code-reg : (u : Pt B) → G.D.Reg (u ∋_)
      code-reg u = (λ p q b m → ⊆ˢ-trans (Predicates.Relation.below-order (pt q) (pt p) b) m) ,
        λ p h → Predicates.Density.AtRelation.dense-bound R reading (_⊆ˢ fst u) (pt p) u (λ r m → m) λ q hq →
          stable♯ nr (∃̃[ r ∶ S ] Below B R (fst ⊥ᴮ) r q ∧̃ (r ⊆ˢ fst u)) λ k →
            ⊥*-rec (h (q , fst hq , fst (snd hq)) hq λ r b m → ⊥₀-rec (k ∣ fst r , b , m ∣♯))

      opaque
        coded : ∀ {n} (a : G.D.Pred n) (ρ : Env ν n) → G.V.CodeOf _∋_ a ρ
        coded a ρ = rec₁ (G.V.isPropCodeOf _∋_ code-ext a ρ) code (a .snd .snd)
          where
          code : G.Witness a → G.V.CodeOf _∋_ a ρ
          code w = supᴮ X bounded , out , λ c x → sup-ub X bounded (pt c) (xin c x)
            where
            open G.Select a ρ w using ( X; xpos; xin; xout; xlower )
            bounded : ⟨ X ⊆ˢ B ⟩♯
            bounded x m = fst (xpos x m)
            out : (c : Cond) → ⟨ fst c ⊆ˢ fst (supᴮ X bounded) ⟩♯ → ⟨ a .fst ρ c ⟩♯
            out c m = G.D.closed a ρ c λ q hq k → recΩ ⊥̃
              (λ { (r , hr , mr) → k (r , fst hr , fst (snd hr)) hr (xout (r , fst hr , fst (snd hr)) mr) })
              (Predicates.Density.AtRelation.OnSet.sup-dense R reading X bounded (_∈ˢ X) (λ _ → refl)
                (λ p q _ b m → xlower p q (fst b , fst (snd b)) b m) (pt c) m (fst q) hq)

      algebra : G.V.Codes (ℓ-suc ℓ)
      algebra = record { Code = Pt B ; _∋_ = _∋_ ; code-ext = code-ext ; code-reg = code-reg
        ; code-adm = λ u → ∣ ∀̇∈ (var zero) (var zero ∈̇ con (fst u)) , (λ σ c → Ω♯⁺≡ (λ h → h) (λ h → h)) ∣₁ ; coded = coded }

      open G.V.AtCodes algebra public

      top : ⊤ᶜ ≡ ⊤ᴮ
      top = code-ext (λ c _ → ⊤-greatest (pt c)) (λ c _ → value-in G.D.⊤ᶠ G.V.ε {c} tt*)

      validity-reading : ∀ {n} (φ : Formula K n) (ρ : Env ν n)
        → (value ⟦ φ ⟧ᴾ ρ ≡ ⊤ᴮ → (c : Cond) → ⟨ Agree.Compiled.Forces φ (vec ρ) (fst c) ⟩♯)
        × (((c : Cond) → ⟨ Agree.Compiled.Forces φ (vec ρ) (fst c) ⟩♯) → value ⟦ φ ⟧ᴾ ρ ≡ ⊤ᴮ)
      validity-reading φ ρ = (λ e c → subst ⟨_⟩♯ (sym (Agree.agree φ ρ c)) (fst (value-top ⟦ φ ⟧ᴾ ρ) (e ∙ sym top) c)) ,
        λ h → snd (value-top ⟦ φ ⟧ᴾ ρ) (λ c → subst ⟨_⟩♯ (Agree.agree φ ρ c) (h c)) ∙ top

    private module Sentences = WithConstants ⊥₀ ⊥₀-rec using ( value; ⟦_⟧ᴾ; validity-reading; module G )
    private module Pairs = Forcing.PairingForcing.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

    pairing-top : Sentences.value Sentences.⟦ pairingSentence ⟧ᴾ Sentences.G.V.ε ≡ ⊤ᴮ
    pairing-top = snd (Sentences.validity-reading pairingSentence Sentences.G.V.ε) λ c →
      subst (λ κ → ⟨ Forcing.FormulaCode.Parameters.WithConstants.Forces 𝒮 B R (fst ⊥ᴮ) ⊥₀ κ pairingSentence [] (fst c) ⟩♯)
        (funExt λ ()) (Pairs.AtOrder.pairing-forcing B R (fst ⊥ᴮ) Order.order nr (fst c) (snd c))
