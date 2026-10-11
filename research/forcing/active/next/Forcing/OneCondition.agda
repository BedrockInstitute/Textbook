{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import Base.Resizing using ( NullResizing )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OneCondition {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) (nr : NullResizing ℓ) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; module Connectives )
open import FOL.Hyperdoctrine using ( Hyperdoctrine )
open import Forcing.AxiomSyntax using ( Sentence; zfcSentence )
open import Forcing.ClassicalSheaf using ( stable♯ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Doctrine.Frame using ( Site; Filter; oneSite; oneFrame )
open import Forcing.Doctrine.Realize using ( sheafLogic )
import FOL.Semantics
import Forcing.Doctrine.Regular
import Forcing.Doctrine.Generic
import Forcing.Doctrine.Quotient
open import Cubical.Data.Unit using ( tt* )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ} using ( ⊤̃ )

private
  ι₀ : ⊥₀ → S
  ι₀ = ⊥₀-rec

  site = oneSite (sheafLogic ℓ) S _∈ˢ_ _≈ˢ_
  frame = oneFrame (sheafLogic ℓ) S ι₀ _∈ˢ_ _≈ˢ_
  module D = Forcing.Doctrine.Regular frame using ( Reg; Neg; neg-in; neg-out )
  module GP = Forcing.Doctrine.Generic frame using ( Meets )
  module Agree = FOL.Semantics.Agree 𝒮 (sheafTruth (ZFStructure.S 𝒮)) ⊥₀ ι₀ using ( agree; look )
  module Pure = FOL.Semantics.At 𝒮 (sheafTruth (ZFStructure.S 𝒮)) ⊥₀ ι₀ using ( _⊨_ )

  reg : (A : Ω♯⁺ ℓ) → D.Reg (λ _ → A)
  reg A = (λ _ _ _ x → x) , λ _ h → stable♯ nr A λ k → ⊥*-rec (h tt* tt* λ _ _ a → ⊥₀-rec (k a))

  𝒻 : Filter (sheafLogic ℓ) (Site.Below site)
  𝒻 = record { G = λ _ → ⊤̃ ; G-pos = λ _ → tt* ; G-inh = λ h → h tt* tt* ; G-dir = λ _ _ h → h tt* tt* tt* tt* }
  open Filter 𝒻 using ( Gt; gt-in; gt-out )

  𝓂 : GP.Meets (λ x y → reg (x ∈ˢ y)) (λ x y → reg (x ≈ˢ y)) 𝒻
  𝓂 = record
    { G-meets₂ = λ a b ρ p _ z nd ne → ⊥*-rec (z tt* tt* ((λ r _ x → ⊥₀-rec (nd r tt* x)) , (λ r _ x → ⊥₀-rec (ne r tt* x))))
    ; G-meets = λ ψ ρ p _ z none → ⊥*-rec (z tt* tt* (λ x r _ y → ⊥₀-rec (none x r tt* y))) }

  module FT = Forcing.Doctrine.Quotient.AtGeneric frame (λ x y → reg (x ∈ˢ y)) (λ x y → reg (x ≈ˢ y)) 𝒻 𝓂 isSetS using ( module H₁; module Into )
  module I = FT.Into 𝒮 ι₀ using ( forcing-theorem; module Sur )
  module H₁ = Hyperdoctrine FT.H₁.forcing using ( ⊤; _≤_; ⟦_⟧ )

  gt≡ : (A : Ω♯⁺ ℓ) → A ≡ Gt (λ _ → A)
  gt≡ A = Ω♯⁺≡ (λ a → gt-in {f = λ _ → A} λ H → H tt* tt* a) λ t → stable♯ nr A λ k → gt-out {f = λ _ → A} t λ _ _ a → k a

identity : I.Sur.StrongHom
identity = record { g = λ x → x ; g-con = λ () ; g-∈ = λ x y → gt≡ (x ∈ˢ y) ; g-≈ = λ x y → gt≡ (x ≈ˢ y)
                  ; g-onto = λ y → ∣ y , refl ∣♯ }

transfer : (φ : Sentence) → Gt (H₁.⟦ φ ⟧ .fst (Agree.look [])) ≡ (Pure._⊨_ [] φ)
transfer φ = I.forcing-theorem nr identity φ (Agree.look []) ∙ Agree.agree φ []

valid→true : (φ : Sentence) → H₁.⊤ H₁.≤ H₁.⟦ φ ⟧ → ⟨ Pure._⊨_ [] φ ⟩♯
valid→true φ v = subst ⟨_⟩♯ (transfer φ) (gt-in {f = H₁.⟦ φ ⟧ .fst (Agree.look [])} λ H → H tt* tt* (v (Agree.look []) tt* tt*))

true→valid : (φ : Sentence) → ⟨ Pure._⊨_ [] φ ⟩♯ → H₁.⊤ H₁.≤ H₁.⟦ φ ⟧
true→valid φ t ρ p _ = subst (λ ρ′ → ⟨ H₁.⟦ φ ⟧ .fst ρ′ p ⟩♯) (funExt λ ())
  (H₁.⟦ φ ⟧ .snd .fst (Agree.look []) .snd p (D.neg-in {f = D.Neg g} {p = p} λ q _ y →
    gt-out {f = g} (subst ⟨_⟩♯ (sym (transfer φ)) t) λ r _ x → D.neg-out {f = g} {p = q} y r tt* x))
  where g = H₁.⟦ φ ⟧ .fst (Agree.look [])

ground : OrdinaryZFC → OrdinaryZFC
ground model = record { point = point ; equality-reflects = equality-reflects ; equality-realizes = equality-realizes
                      ; axioms = λ a → valid→true (zfcSentence a) (true→valid (zfcSentence a) (axioms a)) }
  where open OrdinaryZFC model
