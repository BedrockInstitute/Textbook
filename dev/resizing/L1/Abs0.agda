{-# OPTIONS --cubical --safe #-}
-- Acceptance instance 2: Bedrock's FOL.Absoluteness.abs₀ as an instance of
-- the general preservation theorem.
--
-- Bedrock's semantics is hProp-valued and intuitionistic, so the two
-- hyperdoctrines here are Heyting, not Boolean: the preservation theorem
-- does not need Boolean fibres.  The morphism is restriction along the
-- inclusion of a transitive class M; it commutes with bounded quantifiers
-- by transitivity, which is exactly the obligation of the class Δ₀.
module L1.Abs0 where

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ; module hPropView; _↾_ )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy
  using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈; Σ₁; σ-Δ₀; σ-∃ )
import FOL.Semantics
import FOL.Absoluteness

open import L1.Hyperdoctrine
open import L1.Semantic

private variable ℓ ℓc : Level

------------------------------------------------------------------------
-- hProp truth values over a carrier, with exactly Bedrock's connectives.

hPropTV : (S : Type ℓ) → TruthValues S (ℓ-suc ℓ) ℓ
hPropTV S = record
  { Ω = hProp _ ; isSetΩ = isSetHProp ; T = ⟨_⟩ ; isPropT = λ a → a .snd
  ; Ω-ext = ⇔toPath
  ; ⊤ᵗ = ⊥ ⇒ ⊥ ; ⊥ᵗ = ⊥ ; _∧ᵗ_ = _⊓_ ; _∨ᵗ_ = _⊔_ ; _⇒ᵗ_ = _⇒_
  ; ⊤-in = λ x → x ; ⊥-out = ⊥*-rec
  ; ∧-in = _,_ ; ∧-out₁ = fst ; ∧-out₂ = snd
  ; ∨-in₁ = λ a → ∣ inl a ∣₁ ; ∨-in₂ = λ b → ∣ inr b ∣₁
  ; ∨-out = λ {c = c} f g → rec₁ (c .snd) λ { (inl a) → f a ; (inr b) → g b }
  ; ⇒-in = λ f → f ; ⇒-out = λ f → f
  ; ∃ᵗ = λ f → ∃[ x ∶ S ] f x ; ∀ᵗ = λ f → ∀[ x ∶ S ] f x
  ; ∃-in = λ x fx → ∣ x , fx ∣₁
  ; ∃-out = λ {c = c} f → rec₁ (c .snd) λ (x , fx) → f x fx
  ; ∀-in = λ f → f ; ∀-out = λ f → f
  }

-- Bedrock's satisfaction is the Bedrock-shaped satisfaction of the semantic
-- hyperdoctrine on hPropTV, hence agrees with its denotation.
module Native (𝒮 : ZFStructureₕ ℓ) {K : Type ℓc} (ι : K → ZFStructure.S 𝒮) where
  open ZFStructure 𝒮
  module Sem = Semantic (hPropTV S) ι _∈ˢ_ _≈ˢ_
  module B = FOL.Semantics.At 𝒮 K ι

  private
    tm : ∀ {n} (t : Term K n) (γ : Vec S n) → Sem.⟦ t ⟧ᵥ γ ≡ B.⟦ t ⟧ γ
    tm (con c) γ = refl
    tm (var i) γ = refl

  native : ∀ {n} (φ : Formula K n) (γ : Vec S n) → (γ Sem.⊨ᵥ φ) ≡ (γ B.⊨ φ)
  native (t ∈̇ u) γ = cong₂ _∈ˢ_ (tm t γ) (tm u γ)
  native (t ≐ u) γ = cong₂ _≈ˢ_ (tm t γ) (tm u γ)
  native (φ ∧̇ ψ) γ = cong₂ _⊓_ (native φ γ) (native ψ γ)
  native (φ ∨̇ ψ) γ = cong₂ _⊔_ (native φ γ) (native ψ γ)
  native (φ ⇒̇ ψ) γ = cong₂ _⇒_ (native φ γ) (native ψ γ)
  native ⊥̇ γ = refl
  native (∃̇ φ) γ = cong (λ f → ∃[ x ∶ S ] f x) (funExt λ x → native φ (x ∷ γ))
  native (∀̇ φ) γ = cong (λ f → ∀[ x ∶ S ] f x) (funExt λ x → native φ (x ∷ γ))
  native (∀̇∈ t φ) γ = cong (λ f → ∀[ x ∶ S ] f x) (funExt λ x →
    cong₂ _⇒_ (cong (x ∈ˢ_) (tm t γ)) (native φ (x ∷ γ)))
  native (∃̇∈ t φ) γ = cong (λ f → ∃[ x ∶ S ] f x) (funExt λ x →
    cong₂ _⊓_ (cong (x ∈ˢ_) (tm t γ)) (native φ (x ∷ γ)))

  correct : ∀ {n} (φ : Formula K n) (γ : Vec S n) → Sem.⟦ φ ⟧ (Sem.look γ) ≡ (γ B.⊨ φ)
  correct φ γ = Sem.agree φ γ ∙ native φ γ

  -- Bedrock's FormulaPredicate is a formula predicate of the semantic hyperdoctrine.
  fromBedrock : ∀ {ℓA} {A : Type ℓA} {predicate : A → hProp ℓ}
              → FOL.Semantics.FormulaPredicate 𝒮 A K ι predicate
              → Sem.FormulaPredicate A predicate
  fromBedrock fp = Sem.presented arity formula (λ a → Sem.look (environment a))
    λ a → reading a ∙ sym (correct formula (environment a))
    where open FOL.Semantics.FormulaPredicate fp

------------------------------------------------------------------------

module Instance (𝒮 : ZFStructureₕ ℓ) (M : ZFStructure.S 𝒮 → hProp ℓ)
                (trans : hPropView.Transitive 𝒮 M) where
  open ZFStructure 𝒮

  SM : Type ℓ
  SM = Σ[ x ∶ S ] (x ∈ᶜ M)

  module NV = Native 𝒮 {K = SM} fst
  module NM = Native (𝒮 ↾ M) {K = SM} (λ m → m)
  module SV = NV.Sem
  module SMm = NM.Sem

  HV : Hyperdoctrine SM (ℓ-suc ℓ) ℓ
  HV = SV.hyperdoctrine

  HM : Hyperdoctrine SM (ℓ-suc ℓ) ℓ
  HM = SMm.hyperdoctrine

  private
    module HV = Hyperdoctrine HV
    module HM = Hyperdoctrine HM

    fsts : ∀ {n} → SMm.Env n → SV.Env n
    fsts δ i = δ i .fst

    tm-fst : ∀ {n} (t : Term SM n) (δ : SMm.Env n) → SV.⟦ t ⟧ₜ (fsts δ) ≡ SMm.⟦ t ⟧ₜ δ .fst
    tm-fst (con c) δ = refl
    tm-fst (var i) δ = refl

    wk-ev : ∀ {n} (t : Term SM n) (x : S) (ρ : SV.Env n) → SV.⟦ wkₜ t ⟧ₜ (SV.cons x ρ) ≡ SV.⟦ t ⟧ₜ ρ
    wk-ev (con c) x ρ = refl
    wk-ev (var i) x ρ = refl

    cons-fst : ∀ {n} (xm : SM) (δ : SMm.Env n) → fsts (SMm.cons xm δ) ≡ SV.cons (xm .fst) (fsts δ)
    cons-fst xm δ = funExt λ { zero → refl ; (suc i) → refl }

    -- an element of a bounding term's value lies in M (transitivity)
    inM : ∀ {n} (t : Term SM n) (δ : SMm.Env n) (x : S)
        → ⟨ x ∈ˢ SV.⟦ wkₜ t ⟧ₜ (SV.cons x (fsts δ)) ⟩ → x ∈ᶜ M
    inM t δ x hx = trans (subst (λ s → ⟨ x ∈ˢ s ⟩) (wk-ev t x (fsts δ) ∙ tm-fst t δ) hx)
                         (SMm.⟦ t ⟧ₜ δ .snd)

  -- Restriction along the inclusion M ⊆ S.
  restrict : Morphism HV HM
  restrict = record
    { f = λ p δ → p (fsts δ)
    ; f-[] = λ a σ → funExt λ δ → cong a (funExt λ i → tm-fst (σ i) δ)
    ; f-⊤ = refl ; f-⊥ = refl
    ; f-∧ = λ a b → refl ; f-∨ = λ a b → refl ; f-⇒ = λ a b → refl
    ; f-mem = refl ; f-eq = refl
    }

  open Morphism restrict using (Obligation; preservation; UpObligation; exact→up; preservation-up)

  -- Δ₀ formulas meet the obligations: bounded quantifiers commute with
  -- restriction because M is transitive.
  Δ₀-obligation : ∀ {n} {φ : Formula SM n} → Δ₀ φ → Obligation φ
  Δ₀-obligation δ-∈ = tt*
  Δ₀-obligation δ-≐ = tt*
  Δ₀-obligation (δ-∧ d e) = Δ₀-obligation d , Δ₀-obligation e
  Δ₀-obligation (δ-∨ d e) = Δ₀-obligation d , Δ₀-obligation e
  Δ₀-obligation (δ-⇒ d e) = Δ₀-obligation d , Δ₀-obligation e
  Δ₀-obligation δ-⊥ = tt*
  Δ₀-obligation (δ-∀∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ → ⇔toPath
    (λ h xm → subst (λ r → ⟨ B r ⟩) (sym (cons-fst xm δ)) (h (xm .fst)))
    (λ h x hx → subst (λ r → ⟨ B r ⟩) (cons-fst (x , inM t δ x hx) δ) (h (x , inM t δ x hx)) hx)
    where B = HV.bound t HV.⇒ HV.⟦ φ ⟧
  Δ₀-obligation (δ-∃∈ {t = t} {φ = φ} d) = Δ₀-obligation d , funExt λ δ → ⇔toPath
    (rec₁ squash₁ λ (x , c) →
      ∣ (x , inM t δ x (c .fst)) , subst (λ r → ⟨ C r ⟩) (sym (cons-fst (x , inM t δ x (c .fst)) δ)) c ∣₁)
    (map₁ λ (xm , c) → xm .fst , subst (λ r → ⟨ C r ⟩) (cons-fst xm δ) c)
    where C = HV.bound t HV.∧ HV.⟦ φ ⟧

  -- abs₀, derived from the general preservation theorem at the class Δ₀.
  open FOL.Absoluteness.Single 𝒮 M trans using ( _⊨ᵐ_; _⊨ᵛ_ )

  private
    lookup-map : ∀ {n} (γ : Vec SM n) → fsts (SMm.look γ) ≡ SV.look (map fst γ)
    lookup-map γ = funExt λ i → go i γ
      where
      go : ∀ {n} (i : Fin n) (γ : Vec SM n) → lookup i γ .fst ≡ lookup i (map fst γ)
      go zero (x ∷ γ) = refl
      go (suc i) (x ∷ γ) = go i γ

  abs₀ : ∀ {n} {φ : Formula SM n} → Δ₀ φ → (δ : Vec SM n)
       → (δ ⊨ᵐ φ) ≡ ((map fst δ) ⊨ᵛ φ)
  abs₀ {φ = φ} d δ =
    sym (NM.correct φ δ)
    ∙ sym (cong (λ h → h (SMm.look δ)) (preservation Δ₀ Δ₀-obligation d))
    ∙ cong HV.⟦ φ ⟧ (lookup-map δ)
    ∙ NV.correct φ (map fst δ)

  -- It is Bedrock's theorem (paths between propositions are unique).
  abs₀≡Bedrock : ∀ {n} {φ : Formula SM n} (d : Δ₀ φ) (δ : Vec SM n)
               → abs₀ d δ ≡ FOL.Absoluteness.Single.abs₀ 𝒮 M trans d δ
  abs₀≡Bedrock d δ = isSetHProp _ _ _ _

  -- Σ₁ upward absoluteness (Bedrock's σ₁-up), from the one-sided theorem.
  Σ₁-obligation : ∀ {n} {φ : Formula SM n} → Σ₁ φ → UpObligation φ
  Σ₁-obligation (σ-Δ₀ d) = exact→up _ (Δ₀-obligation d)
  Σ₁-obligation (σ-∃ {φ = φ} s) = Σ₁-obligation s , λ δ →
    map₁ λ (xm , h) → xm .fst , subst (λ r → ⟨ HV.⟦ φ ⟧ r ⟩) (cons-fst xm δ) h

  σ₁-up : ∀ {n} {φ : Formula SM n} → Σ₁ φ → (δ : Vec SM n)
        → ⟨ δ ⊨ᵐ φ ⟩ → ⟨ (map fst δ) ⊨ᵛ φ ⟩
  σ₁-up {φ = φ} s δ h =
    subst ⟨_⟩ (NV.correct φ (map fst δ))
      (subst (λ r → ⟨ HV.⟦ φ ⟧ r ⟩) (lookup-map δ)
        (preservation-up Σ₁ Σ₁-obligation s (SMm.look δ)
          (subst ⟨_⟩ (sym (NM.correct φ δ)) h)))
