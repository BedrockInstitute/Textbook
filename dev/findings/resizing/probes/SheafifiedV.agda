{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 3, item F(b), the instance): V⁺ = Completion.Build V♯ (≡), the
-- sheafified universe.  The atoms of V♯ in the stable reading are sealed (`opaque`, rule
-- S-1 of the performance handbook): nothing below unfolds the hierarchy's bisimulation.
--   (F1) V⁺ is an (ℓ+1)-sheaf and has E, with no assumption (from Completion);
--   (F3) V♯ ≼ V⁺ is an elementary embedding in the stable reading (`agree`), so every
--        ZF axiom holds in V⁺ under exactly the assumptions of its stable reading in V♯;
--        the realized form (an actual set of V⁺ with the right members) is shown for the
--        power set from Ω♯Resizing (`powerᵥ`), through the generic `realizeᵥ`;
--   (F5) under the description axiom, η : V♯ → V⁺ is an equivalence.
open import Base.Prelude
module SheafifiedV {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import Base.Resizing using ( Ω♯Resizing )
open import FOL.ZFStructure using ( ZFStructure )
import FOL.Semantics
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import V.Hierarchy {ℓ} using ( V♯ )
open import StableLogic {ℓ}
open import ExtractionTransfer {ℓ} using ( Extraction )
open import StableTruth {ℓ} using ( ≈⁺; ∈⁺; ext⁺; module Lift⁺ )
open import Description {ℓ} using ( isSetV♯; stableV♯; Description; description→E )
open import Completion {ℓ} using ( module Build )

open import Cubical.Foundations.Equiv using ( isEquiv )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

private variable n : ℕ

------------------------------------------------------------------------
-- the sealed atoms of V♯

opaque
  memᵥ eqᵥ : V♯ → V♯ → Ω⁺
  memᵥ = ∈⁺
  eqᵥ = ≈⁺

  eq-refl : (x : V♯) → ⟨ eqᵥ x x ⟩♯
  eq-refl x = refl
  eq-sym : (x y : V♯) → ⟨ eqᵥ x y ⟩♯ → ⟨ eqᵥ y x ⟩♯
  eq-sym x y = sym
  eq-trans : (x y z : V♯) → ⟨ eqᵥ x y ⟩♯ → ⟨ eqᵥ y z ⟩♯ → ⟨ eqᵥ x z ⟩♯
  eq-trans x y z = _∙_
  mem-left : {x x' y : V♯} → ⟨ eqᵥ x x' ⟩♯ → ⟨ memᵥ x y ⟩♯ → ⟨ memᵥ x' y ⟩♯
  mem-left {y = y} e m = subst (λ a → ⟨ ∈⁺ a y ⟩♯) e m
  mem-right : {x y y' : V♯} → ⟨ eqᵥ y y' ⟩♯ → ⟨ memᵥ x y ⟩♯ → ⟨ memᵥ x y' ⟩♯
  mem-right {x = x} e m = subst (λ b → ⟨ ∈⁺ x b ⟩♯) e m
  extᵥ : {a b : V♯} → ((x : V♯) → memᵥ x a ≡ memᵥ x b) → a ≡ b
  extᵥ = ext⁺
  eq→≡ : {x y : V♯} → ⟨ eqᵥ x y ⟩♯ → x ≡ y
  eq→≡ e = e

eqRel : BinaryRelation.isEquivRel (λ x y → ⟨ eqᵥ x y ⟩♯)
eqRel = BinaryRelation.equivRel eq-refl eq-sym eq-trans

-- the base structure in sealed form
𝒮ᵒ : ZFStructure (ℓ-suc ℓ) Ω⁺
𝒮ᵒ = record { S = V♯ ; isSetS = isSetV♯ ; _≈ˢ_ = eqᵥ ; _∈ˢ_ = memᵥ }

------------------------------------------------------------------------
-- (F1) the sheafified universe

open Build V♯ eqᵥ eqRel public
  renaming ( X to V⁺; isSetX to isSetV⁺; sheafX to sheafV⁺; _≈X_ to _≈ᵥ_; stableX to stableV⁺
           ; cover to η-cover; extraction to E-V⁺; truthX to truthV⁺; ∀X-elim to ∀ᵥ-elim
           ; ≈X→≡ to ≈ᵥ→≡; ≡→≈X to ≡→≈ᵥ; η-eq to η-eqᵥ; effective to η-inj )

open Membership memᵥ mem-left mem-right public
  renaming ( _∈X_ to _∈ᵥ_; mem-η to η-mem; 𝒮X to 𝒮⁺⁺ )

------------------------------------------------------------------------
-- (F3) V♯ ≼ V⁺: the elementary embedding in the stable reading

module Elementary where
  private
    module SemV = FOL.Semantics 𝒮ᵒ (stableTruth V♯)
    module SemV⁺ = FOL.Semantics 𝒮⁺⁺ truthV⁺
  module Base = SemV.At V♯ id using ( _⊨_; ⟦_⟧ )
  module Model = SemV⁺.At V♯ η using ( _⊨_; ⟦_⟧ )

  values : Vec V♯ n → Vec V⁺ n
  values [] = []
  values (x ∷ γ) = η x ∷ values γ

  private
    lookup-values : (i : Fin n) (γ : Vec V♯ n) → lookup i (values γ) ≡ η (lookup i γ)
    lookup-values zero (x ∷ γ) = refl
    lookup-values (suc i) (x ∷ γ) = lookup-values i γ

    ev : (t : Term V♯ n) (γ : Vec V♯ n) → Model.⟦ t ⟧ (values γ) ≡ η (Base.⟦ t ⟧ γ)
    ev (con c) γ = refl
    ev (var i) γ = lookup-values i γ

    bound : (t : Term V♯ n) (γ : Vec V♯ n) (x : V♯)
          → memᵥ x (Base.⟦ t ⟧ γ) ≡ (η x ∈ᵥ Model.⟦ t ⟧ (values γ))
    bound t γ x = sym (cong (η x ∈ᵥ_) (ev t γ) ∙ η-mem x _)

  agree : (φ : Formula V♯ n) (γ : Vec V♯ n) → (γ Base.⊨ φ) ≡ (values γ Model.⊨ φ)
  agree (t ∈̇ u) γ = sym (cong₂ _∈ᵥ_ (ev t γ) (ev u γ) ∙ η-mem _ _)
  agree (t ≐ u) γ = sym (cong₂ _≈ᵥ_ (ev t γ) (ev u γ) ∙ η-eqᵥ _ _)
  agree (φ ∧̇ ψ) γ = cong₂ _∧⁺_ (agree φ γ) (agree ψ γ)
  agree (φ ∨̇ ψ) γ = cong₂ _∨⁺_ (agree φ γ) (agree ψ γ)
  agree (φ ⇒̇ ψ) γ = cong₂ _⇒⁺_ (agree φ γ) (agree ψ γ)
  agree ⊥̇ γ = refl
  agree (∃̇ φ) γ = cong ∃⁺ (funExt λ x → agree φ (x ∷ γ))
  agree (∀̇ φ) γ = cong ∀⁺ (funExt λ x → agree φ (x ∷ γ))
  agree (∀̇∈ t φ) γ = cong ∀⁺ (funExt λ x → cong₂ _⇒⁺_ (bound t γ x) (agree φ (x ∷ γ)))
  agree (∃̇∈ t φ) γ = cong ∃⁺ (funExt λ x → cong₂ _∧⁺_ (bound t γ x) (agree φ (x ∷ γ)))

  -- every sentence true in V♯ (stable reading) is true in V⁺, and conversely
  transfer : (φ : Formula V♯ 0) → ⟨ [] Base.⊨ φ ⟩♯ → ⟨ [] Model.⊨ φ ⟩♯
  transfer φ = subst ⟨_⟩♯ (agree φ [])

------------------------------------------------------------------------
-- (F3) the realized forms of the axioms transfer along η

SetOfᵥ : (V⁺ → Ω⁺) → Type (ℓ-suc (ℓ-suc ℓ))
SetOfᵥ Q = Σ[ s ∶ V⁺ ] ((u : V⁺) → (u ∈ᵥ s) ≡ Q u)

ptwise : (F G : V⁺ → Ω⁺) → ((a : V♯) → F (η a) ≡ G (η a)) → (u : V⁺) → F u ≡ G u
ptwise F G e u = Ω⁺≡ (to F G e u) (to G F (λ a → sym (e a)) u)
  where
  to : (F G : V⁺ → Ω⁺) → ((a : V♯) → F (η a) ≡ G (η a)) → (u : V⁺) → ⟨ F u ⟩♯ → ⟨ G u ⟩♯
  to F G e u f = stable (G u) λ k → η-cover u λ v → k (subst (λ u → ⟨ G u ⟩♯) (v .snd)
    (subst ⟨_⟩♯ (e (v .fst)) (subst (λ u → ⟨ F u ⟩♯) (sym (v .snd)) f)))

realizeᵥ : (Q : V⁺ → Ω⁺) (b : V♯) → ((a : V♯) → memᵥ a b ≡ Q (η a)) → isContr (SetOfᵥ Q)
realizeᵥ Q b h = (η b , spec) , λ { (s' , spec') → Σ≡Prop (λ s → isPropΠ λ u → isSetΩ⁺ _ _) (same s' spec') }
  where
  spec : (u : V⁺) → (u ∈ᵥ η b) ≡ Q u
  spec = ptwise (_∈ᵥ η b) Q (λ a → η-mem a b ∙ h a)
  same : (s' : V⁺) → ((u : V⁺) → (u ∈ᵥ s') ≡ Q u) → η b ≡ s'
  same s' spec' = stableV⁺ _ _ λ k → η-cover s' λ v → k (cong η (extᵥ λ a →
    sym (η-mem a b) ∙ spec (η a) ∙ sym (spec' (η a)) ∙ cong (η a ∈ᵥ_) (sym (v .snd)) ∙ η-mem a (v .fst)) ∙ v .snd)

module Power (Ω♯r : Ω♯Resizing ℓ) where
  open Lift⁺ Ω♯r using ( power⁺ )

  opaque
    unfolding memᵥ
    pow : V♯ → V♯
    pow a = power⁺ a .fst .fst
    pow-spec : (a x : V♯) → memᵥ x (pow a) ≡ (∀⁺ λ z → memᵥ z x ⇒⁺ memᵥ z a)
    pow-spec a = power⁺ a .fst .snd

  Pow : V⁺ → V⁺ → Ω⁺
  Pow a u = ∀X λ z → z ∈ᵥ u ⇒⁺ z ∈ᵥ a

  powerᵥ : (a : V♯) → isContr (SetOfᵥ (Pow (η a)))
  powerᵥ a = realizeᵥ (Pow (η a)) (pow a) λ a' →
    pow-spec a a' ∙ cong ∀⁺ (funExt λ z → cong₂ _⇒⁺_ (sym (η-mem z a')) (sym (η-mem z a)))

------------------------------------------------------------------------
-- (F5) under the description axiom V⁺ is V♯

module UnderDescription (d : Description) where
  private
    ex : Extraction V♯
    ex = description→E d

  η-surj : (u : V⁺) → Σ[ a ∶ V♯ ] (η a ≡ u)
  η-surj u = w .fst , ≈ᵥ→≡ {η (w .fst)} {u} (w .snd)
    where
    w : Σ[ a ∶ V♯ ] ⟨ η a ≈ᵥ u ⟩♯
    w = ex (λ a → η a ≈ᵥ u) (λ a a' p p' → eq→≡ {a} {a'} (η-inj a a' (≈ᵥ→≡ {η a} {u} p ∙ sym (≈ᵥ→≡ {η a'} {u} p'))))
          λ k → η-cover u λ v → k ∣ v .fst , ≡→≈ᵥ {η (v .fst)} {u} (v .snd) ∣₁

  η-equiv : isEquiv η
  η-equiv = isoToEquiv (iso η (λ u → η-surj u .fst) (λ u → η-surj u .snd)
    (λ a → eq→≡ {η-surj (η a) .fst} {a} (η-inj _ a (η-surj (η a) .snd)))) .snd
