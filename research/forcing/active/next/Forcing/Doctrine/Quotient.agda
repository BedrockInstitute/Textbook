{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import Base.DoubleNegationSheaf
  using ( Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSetHProp♯; isSheafHProp♯; isSheafΠ; sepSheaf )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine )
open import FOL.ZFStructure using ( ZFStructure )
open import Forcing.Doctrine.Frame using ( Site; Frame; Filter; Env )
open import Forcing.Doctrine.Realize using ( sheafLogic )
open import Forcing.SheafQuotient
  using ( _/♯_; [_]; eq/; sep; squash; isEquivRel♯; rec/♯; elimNull/♯; []-surjective; module Effective )
import Forcing.Doctrine.Realize
import Forcing.Doctrine.Generic
import Forcing.Doctrine.Regular
import Forcing.Surjective
open import Cubical.Foundations.HLevels using ( isSetΠ )
open import Cubical.Data.Unit using ( tt* )
open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv using ( invEquiv )

module Forcing.Doctrine.Quotient {ℓ : Level} where

private variable n : ℕ

module AtFilter (𝔖 : Site (sheafLogic ℓ)) (isSetN : isSet (Site.N 𝔖)) (𝒻 : Filter (sheafLogic ℓ) (Site.Below 𝔖)) where
  open Site 𝔖 using ( N; memF; eqF )
  open Filter 𝒻 using ( Gt )

  _≈ᴳ_ _∈ᴳ_ : N → N → Ω♯⁺ ℓ
  x ≈ᴳ y = Gt (eqF x y)
  x ∈ᴳ y = Gt (memF x y)

  module R = Forcing.Doctrine.Realize.Names N isSetN (λ x y → Gt (memF x y)) (λ x y → Gt (eqF x y)) using ( 𝒩; module WithConstants )
  open R using ( 𝒩 )

  record Congruence : Type (ℓ-suc ℓ) where
    field
      equivalence : isEquivRel♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} _≈ᴳ_
      ∈-left  : {x x' y : N} → ⟨ x ≈ᴳ x' ⟩♯ → ⟨ x ∈ᴳ y ⟩♯ → ⟨ x' ∈ᴳ y ⟩♯
      ∈-right : {x y y' : N} → ⟨ y ≈ᴳ y' ⟩♯ → ⟨ x ∈ᴳ y ⟩♯ → ⟨ x ∈ᴳ y' ⟩♯

  module _ (cg : Congruence) where
    open Congruence cg
    open isEquivRel♯ equivalence using ( sym♯ )

    Q : Type (ℓ-suc ℓ)
    Q = _/♯_ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} N _≈ᴳ_

    private
      setΩ = isSetHProp♯ ℓ (ℓ-suc ℓ)
      sheafΩ = isSheafHProp♯ {ℓ} {ℓ-suc ℓ}

      memˡ : N → Q → Ω♯⁺ ℓ
      memˡ x = rec/♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} setΩ sheafΩ (x ∈ᴳ_)
        λ y y' r → Ω♯⁺≡ (∈-right r) (∈-right (sym♯ r))

      memˡ-resp : (x x' : N) → ⟨ x ≈ᴳ x' ⟩♯ → memˡ x ≡ memˡ x'
      memˡ-resp x x' r = funExt (elimNull/♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} (λ _ → setΩ _ _)
        (λ v P d k → sepSheaf sheafΩ P d _ _ k) λ y → Ω♯⁺≡ (∈-left r) (∈-left (sym♯ r)))

    membership : Q → Q → Ω♯⁺ ℓ
    membership = rec/♯ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} (isSetΠ λ _ → setΩ) (isSheafΠ λ _ → sheafΩ) memˡ memˡ-resp

    𝒬 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
    𝒬 = record
      { S = Q ; isSetS = squash ; _∈ˢ_ = membership
      ; _≈ˢ_ = λ u v → ((u ≡ v) , squash u v) , λ P d k → sep P d u v k }

    value-equality : (x y : N) → ⟨ x ≈ᴳ y ⟩♯ ≃ ([ x ] ≡ [ y ])
    value-equality x y = invEquiv (Effective.effective≃ {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} equivalence x y)

    module WithConstants {ℓK : Level} {K : Type ℓK} (ι : K → N) where

      module Sur = Forcing.Surjective 𝒩 𝒬 ι (λ c → [ ι c ]) using ( StrongHom )

      classes : Sur.StrongHom
      classes = record
        { g = [_] ; g-con = λ _ → refl ; g-∈ = λ _ _ → refl
        ; g-≈ = λ x y → Ω♯⁺≡ (Effective.effective {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} equivalence) (eq/ x y)
        ; g-onto = []-surjective {ℓ₀ = ℓ} {ℓr = ℓ-suc ℓ} {R = _≈ᴳ_} }

module AtGeneric {ℓK ℓA : Level} {𝔖 : Site (sheafLogic ℓ)} {K : Type ℓK} {ι : K → Site.N 𝔖} (F : Frame (sheafLogic ℓ) 𝔖 K ι ℓA)
  (memReg : (x y : Site.N 𝔖) → Forcing.Doctrine.Regular.Reg F (Site.memF 𝔖 x y))
  (eqReg : (x y : Site.N 𝔖) → Forcing.Doctrine.Regular.Reg F (Site.eqF 𝔖 x y))
  (𝒻 : Filter (sheafLogic ℓ) (Site.Below 𝔖)) (𝓂 : Forcing.Doctrine.Generic.Meets F memReg eqReg 𝒻)
  (isSetN : isSet (Site.N 𝔖)) where

  open Site 𝔖 using ( N; memF; eqF )
  open Filter 𝒻 using ( Gt )
  module GP = Forcing.Doctrine.Generic F using ( module AtFilter; module AtGeneric )
  open GP.AtGeneric memReg eqReg 𝒻 𝓂 public using ( truth; module H₁ )
  module R = Forcing.Doctrine.Realize.Names N isSetN (λ x y → Gt (memF x y)) (λ x y → Gt (eqF x y)) using ( 𝒩; module WithConstants )

  module Into (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) (ι𝒮 : K → ZFStructure.S 𝒮) where

    module Sur = Forcing.Surjective R.𝒩 𝒮 ι ι𝒮 using ( StrongHom; module Sem₂; module Onto )

    module _ (nr : NullResizing ℓ) (h : Sur.StrongHom) where
      open Sur.StrongHom h using ( g )

      private
        module RR = R.WithConstants.WithResizing ι nr
          (λ x y → GP.AtFilter.gt-reg 𝒻 (memF x y)) (λ x y → GP.AtFilter.gt-reg 𝒻 (eqF x y)) using ( realize; module D )
        module H₂ = Hyperdoctrine (GP.AtGeneric.H₂.forcing memReg eqReg 𝒻 𝓂) using ( ⟦_⟧ )
        module D = Hyperdoctrine RR.D.forcing using ( ⟦_⟧; _∧_; _∨_; _⇒_; ∃[_]; ∀[_]; bound )

        bridge : (φ : Formula K n) → H₂.⟦ φ ⟧ ≡ D.⟦ φ ⟧
        bridge (t ∈̇ u) = refl
        bridge (t ≐ u) = refl
        bridge (φ ∧̇ ψ) = cong₂ D._∧_ (bridge φ) (bridge ψ)
        bridge (φ ∨̇ ψ) = cong₂ D._∨_ (bridge φ) (bridge ψ)
        bridge (φ ⇒̇ ψ) = cong₂ D._⇒_ (bridge φ) (bridge ψ)
        bridge ⊥̇ = refl
        bridge (∃̇ φ) = cong D.∃[_] (bridge φ)
        bridge (∀̇ φ) = cong D.∀[_] (bridge φ)
        bridge (∀̇∈ t φ) = cong (λ a → D.∀[ D.bound t D.⇒ a ]) (bridge φ)
        bridge (∃̇∈ t φ) = cong (λ a → D.∃[ D.bound t D.∧ a ]) (bridge φ)

      forcing-theorem : (φ : Formula K n) (ρ : Env ι n)
                      → Gt (Hyperdoctrine.⟦_⟧ H₁.forcing φ .fst ρ)
                      ≡ Hyperdoctrine.⟦_⟧ Sur.Sem₂.hyperdoctrine φ (λ i → g (ρ i))
      forcing-theorem φ ρ = cong (λ P → P .fst ρ tt*) (truth φ ∙ bridge φ)
        ∙ sym (cong (λ P → P .fst ρ tt*) (RR.realize φ))
        ∙ sym (funExt⁻ (Sur.Onto.elementary h φ) ρ)
