{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-08, ported to the current names 2026-10-12): a predicative
-- constructible hierarchy, tier T₀ for L (design probe, no assumption).
-- The book's L needs the presentation function ⟪_⟫ at two places: the index
-- type of the definable power set (Formula ⟪ A ⟫ 1) and the union over the
-- members of the stage ordinal.  Both are genuine functions out of a set's
-- members, which is Ω♯-resizing.  Without resizing the stages must carry
-- their own index types: this file builds
--   * V₀, the plain tree hierarchy (a W-type over Type ℓ) with ⌊_⌋ : V₀ → V♯;
--   * Ω♯ ℓ-valued satisfaction over the index type of a tree;
--   * the definable power set 𝒟₀ : V₀ → V₀ and unions of tree families;
--   * L₀ : I → V₀ along any ℓ-small well-founded relation (I , <);
--   * the class isL₀ and the absoluteness of Δ₀ formulas between the Ω♯ ℓ
--     semantics on a transitive tree and the sheaf semantics on V♯, which is
--     the lemma Δ₀-Separation in L₀ rests on.
-- Everything is --safe with no module parameter.
-- Performance note: the existential witness in `Abs.abs` must be destructured
-- by a pattern lambda (`wit (m , p , q)`); the same term written with the
-- projections `w .fst`, `w .snd .fst` inside `∈-small` did not finish in 300 s
-- at the 8 GB heap cap (bisect record in the tiered-design report of 2026-10-08).

open import Base.Prelude

module TreeL {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯
        ; nullΠ; null×; null→; null¬; module Connectives )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( Δ₀; δ-∈; δ-≐; δ-∧; δ-∨; δ-⇒; δ-⊥; δ-∀∈; δ-∃∈ )
open import FOL.Manipulation.ConstantMapping using ( mapFo; mapTm )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; sett; _∈_; 𝒮̃ᵥ; _~_; ≡≃~; ∈-small; ∈-smallNull )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; isIrrefutable; squash♯; ∥∥♯→¬¬; null⊥ )
open import Base.InternalClassical using ( ¬¬→∥∥♯₀ )
open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv )

-- the small-truth-value helpers that V.Hierarchy keeps private
nn : Type ℓ → Ω♯ ℓ
nn A = (isIrrefutable A , (isProp→ isProp⊥)) , null¬ ℓ (A → ⊥₀)

_∧₀_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
A ∧₀ B = ((⟨ A ⟩♯ × ⟨ B ⟩♯) , isProp× ⟨ A .fst ⟩isProp ⟨ B .fst ⟩isProp) , null× ℓ (A .fst) (B .fst) (A .snd) (B .snd)

∀₀ : {X : Type ℓ} → (X → Ω♯ ℓ) → Ω♯ ℓ
∀₀ {X} F = (((x : X) → ⟨ F x ⟩♯) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)

⊥♭ : Ω♯ ℓ
⊥♭ = (⊥* , isProp⊥*) , null⊥ ℓ

stable₀ : (A : Ω♯ ℓ) → ((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯
stable₀ A nna = A .snd (A .fst) nna (λ a → a)

-- for an ℓ-type the sheaf existential is its double negation
∥∥♯≃¬¬ : (X : Type ℓ) → ∥ X ∥♯[ ℓ ] ≃ (isIrrefutable X)
∥∥♯≃¬¬ X = propBiimpl→Equiv squash♯ ((isProp→ isProp⊥)) ∥∥♯→¬¬ ¬¬→∥∥♯₀
open import Cubical.Induction.WellFounded using ( WellFounded; module WFI )
open import Cubical.Data.Vec using ( map )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
open FOL.Semantics 𝒮̃ᵥ (sheafTruth V♯) using ( module At )
open At V♯ id using ( _⊨_ ) renaming ( ⟦_⟧ to ⟦_⟧ᵛ )

------------------------------------------------------------------------
-- trees and their image in V♯

data V₀ : Type (ℓ-suc ℓ) where
  sup : (X : Type ℓ) → (X → V₀) → V₀

idx : V₀ → Type ℓ
idx (sup X _) = X

br : (t : V₀) → idx t → V₀
br (sup _ f) = f

⌊_⌋ : V₀ → V♯
⌊ sup X f ⌋ = sett X (λ x → ⌊ f x ⌋)

------------------------------------------------------------------------
-- Ω♯ ℓ connectives (small, ¬¬-stable propositions)

∈₀ : V♯ → V♯ → Ω♯ ℓ
∈₀ z x = ∈-small z x .fst , ∈-smallNull z x

_∨₀_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
A ∨₀ B = nn (⟨ A ⟩♯ ⊎ ⟨ B ⟩♯)

_⇒₀_ : Ω♯ ℓ → Ω♯ ℓ → Ω♯ ℓ
A ⇒₀ B = ((⟨ A ⟩♯ → ⟨ B ⟩♯) , isProp→ ⟨ B .fst ⟩isProp) , null→ ℓ ⟨ A ⟩♯ (B .fst) (B .snd)

∃₀ : {X : Type ℓ} → (X → Ω♯ ℓ) → Ω♯ ℓ
∃₀ {X} F = nn (Σ[ x ∶ X ] ⟨ F x ⟩♯)

------------------------------------------------------------------------
-- Ω♯ ℓ-valued satisfaction over the index type of a tree

module Sat (t : V₀) where

  el : idx t → V♯
  el m = ⌊ br t m ⌋

  ⟦_⟧₀ : ∀ {n} → Term (idx t) n → Vec (idx t) n → idx t
  ⟦ con k ⟧₀ γ = k
  ⟦ var i ⟧₀ γ = lookup i γ

  infix 4 _⊨₀_
  _⊨₀_ : ∀ {n} → Vec (idx t) n → Formula (idx t) n → Ω♯ ℓ
  γ ⊨₀ (u ∈̇ v)  = ∈₀ (el (⟦ u ⟧₀ γ)) (el (⟦ v ⟧₀ γ))
  γ ⊨₀ (u ≐ v)  = el (⟦ u ⟧₀ γ) ~ el (⟦ v ⟧₀ γ)
  γ ⊨₀ (φ ∧̇ ψ)  = (γ ⊨₀ φ) ∧₀ (γ ⊨₀ ψ)
  γ ⊨₀ (φ ∨̇ ψ)  = (γ ⊨₀ φ) ∨₀ (γ ⊨₀ ψ)
  γ ⊨₀ (φ ⇒̇ ψ)  = (γ ⊨₀ φ) ⇒₀ (γ ⊨₀ ψ)
  γ ⊨₀ ⊥̇        = ⊥♭
  γ ⊨₀ (∃̇ φ)    = ∃₀ (λ m → (m ∷ γ) ⊨₀ φ)
  γ ⊨₀ (∀̇ φ)    = ∀₀ (λ m → (m ∷ γ) ⊨₀ φ)
  γ ⊨₀ (∀̇∈ u φ) = ∀₀ (λ m → ∈₀ (el m) (el (⟦ u ⟧₀ γ)) ⇒₀ ((m ∷ γ) ⊨₀ φ))
  γ ⊨₀ (∃̇∈ u φ) = ∃₀ (λ m → ∈₀ (el m) (el (⟦ u ⟧₀ γ)) ∧₀ ((m ∷ γ) ⊨₀ φ))

  -- the subset of t defined by φ, as a tree
  defSet₀ : Formula (idx t) 1 → V₀
  defSet₀ φ = sup (Σ[ m ∶ idx t ] ⟨ (m ∷ []) ⊨₀ φ ⟩♯) (λ p → br t (p .fst))

-- the definable power set, as a tree
𝒟₀ : V₀ → V₀
𝒟₀ t = sup (Formula (idx t) 1) (Sat.defSet₀ t)

-- union of a small family of trees
⋃₀ : (J : Type ℓ) → (J → V₀) → V₀
⋃₀ J g = sup (Σ[ j ∶ J ] idx (g j)) (λ p → br (g (p .fst)) (p .snd))

------------------------------------------------------------------------
-- the constructible stages along an ℓ-small well-founded relation

module Stages (I : Type ℓ) (_<_ : I → I → Type ℓ) (wf : WellFounded _<_) where
  open WFI wf

  step : (i : I) → ((j : I) → j < i → V₀) → V₀
  step i rec = ⋃₀ (Σ[ j ∶ I ] (j < i)) (λ p → 𝒟₀ (rec (p .fst) (p .snd)))

  L₀ : I → V₀
  L₀ = induction step

  L₀-compute : (i : I) → L₀ i ≡ step i (λ j _ → L₀ j)
  L₀-compute = induction-compute step

record Notation : Type (ℓ-suc ℓ) where
  field
    I   : Type ℓ
    _<_ : I → I → Type ℓ
    wf  : WellFounded _<_

isL₀ : V♯ → hProp (ℓ-suc ℓ)
isL₀ x = ∥ Σ[ N ∶ Notation ] Σ[ i ∶ Notation.I N ]
           x ∈ᵗ ⌊ Stages.L₀ (Notation.I N) (Notation._<_ N) (Notation.wf N) i ⌋ ∥♯ₚ[ ℓ ]

------------------------------------------------------------------------
-- Δ₀ absoluteness between the Ω♯ ℓ semantics on a transitive tree and the
-- sheaf semantics on V♯ (constants mapped by el, environments by map el)

lookup-map : ∀ {ℓa ℓb} {A : Type ℓa} {B : Type ℓb} {n} (f : A → B) (i : Fin n) (γ : Vec A n)
           → lookup i (map f γ) ≡ f (lookup i γ)
lookup-map f zero    (x ∷ γ) = refl
lookup-map f (suc i) (x ∷ γ) = lookup-map f i γ

-- transitivity of t, in the form `members of branches are merely indexed`
-- (for t = sup X f this is literally z ∈ᵗ el m → z ∈ᵗ ⌊ t ⌋)
module Abs (t : V₀) (tr : (m : idx t) (z : V♯) → z ∈ᵗ Sat.el t m → ∥ fiber (Sat.el t) z ∥♯[ ℓ ]) where
  open Sat t

  term : ∀ {n} (u : Term (idx t) n) (γ : Vec (idx t) n) → ⟦ mapTm el u ⟧ᵛ (map el γ) ≡ el (⟦ u ⟧₀ γ)
  term (con k) γ = refl
  term (var i) γ = lookup-map el i γ

  -- members of a branch are indexed, merely
  index : (m : idx t) (z : V♯) → z ∈ᵗ el m → ∥ fiber el z ∥♯[ ℓ ]
  index m z r = tr m z r

  bi : (A : Ω♯ ℓ) (B : Ω♯⁺ ℓ) → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → ⟨ A ⟩♯ ≃ ⟨ B ⟩♯
  bi A B = propBiimpl→Equiv ⟨ A .fst ⟩isProp ⟨ B .fst ⟩isProp

  abs : ∀ {n} {φ : Formula (idx t) n} → Δ₀ φ → (γ : Vec (idx t) n)
      → ⟨ γ ⊨₀ φ ⟩♯ ≃ ⟨ map el γ ⊨ mapFo el φ ⟩♯
  abs (δ-∈ {t = u} {v}) γ = bi (γ ⊨₀ (u ∈̇ v)) (map el γ ⊨ mapFo el (u ∈̇ v))
    (λ h → subst2 _∈ᵗ_ (sym (term u γ)) (sym (term v γ)) (invEq (∈-small (el (⟦ u ⟧₀ γ)) (el (⟦ v ⟧₀ γ)) .snd) h))
    (λ h → equivFun (∈-small (el (⟦ u ⟧₀ γ)) (el (⟦ v ⟧₀ γ)) .snd) (subst2 _∈ᵗ_ (term u γ) (term v γ) h))
  abs (δ-≐ {t = u} {v}) γ = bi (γ ⊨₀ (u ≐ v)) (map el γ ⊨ mapFo el (u ≐ v))
    (λ h → subst2 _≡_ (sym (term u γ)) (sym (term v γ)) (invEq (≡≃~ _ _) h))
    (λ h → equivFun (≡≃~ _ _) (subst2 _≡_ (term u γ) (term v γ) h))
  abs (δ-∧ {φ = φ} {ψ} dφ dψ) γ = bi (γ ⊨₀ (φ ∧̇ ψ)) (map el γ ⊨ mapFo el (φ ∧̇ ψ))
    (λ h → equivFun (abs dφ γ) (h .fst) , equivFun (abs dψ γ) (h .snd))
    (λ h → invEq (abs dφ γ) (h .fst) , invEq (abs dψ γ) (h .snd))
  abs (δ-∨ {φ = φ} {ψ} dφ dψ) γ = bi (γ ⊨₀ (φ ∨̇ ψ)) (map el γ ⊨ mapFo el (φ ∨̇ ψ))
    (λ nn → map♯ (⊎-rec (λ a → inl (equivFun (abs dφ γ) a)) (λ b → inr (equivFun (abs dψ γ) b)))
                 (¬¬→∥∥♯₀ nn))
    (λ h k → equivFun (∥∥♯≃¬¬ _)
               (map♯ (⊎-rec (λ a → inl (invEq (abs dφ γ) a)) (λ b → inr (invEq (abs dψ γ) b))) h)
               k)
  abs (δ-⇒ {φ = φ} {ψ} dφ dψ) γ = bi (γ ⊨₀ (φ ⇒̇ ψ)) (map el γ ⊨ mapFo el (φ ⇒̇ ψ))
    (λ h a → equivFun (abs dψ γ) (h (invEq (abs dφ γ) a)))
    (λ h a → invEq (abs dψ γ) (h (equivFun (abs dφ γ) a)))
  abs δ-⊥ γ = bi (γ ⊨₀ ⊥̇) (map el γ ⊨ ⊥̇) (λ b → ⊥*-rec b) (λ b → ⊥*-rec b)
  abs (δ-∀∈ {t = u} {φ} dφ) γ = bi (γ ⊨₀ ∀̇∈ u φ) (map el γ ⊨ mapFo el (∀̇∈ u φ))
    (λ H z r → rec♯ (((z ∷ map el γ) ⊨ mapFo el φ) .fst) (((z ∷ map el γ) ⊨ mapFo el φ) .snd)
        (λ w → subst (λ z → ⟨ (z ∷ map el γ) ⊨ mapFo el φ ⟩♯) (w .snd)
                 (equivFun (abs dφ (w .fst ∷ γ))
                   (H (w .fst) (equivFun (∈-small (el (w .fst)) (el (⟦ u ⟧₀ γ)) .snd)
                      (subst (el (w .fst) ∈ᵗ_) (term u γ) (subst (_∈ᵗ ⟦ mapTm el u ⟧ᵛ (map el γ)) (sym (w .snd)) r))))))
        (index (⟦ u ⟧₀ γ) z (subst (z ∈ᵗ_) (term u γ) r)))
    (λ H m r → invEq (abs dφ (m ∷ γ))
        (H (el m) (subst (el m ∈ᵗ_) (sym (term u γ)) (invEq (∈-small (el m) (el (⟦ u ⟧₀ γ)) .snd) r))))
  abs (δ-∃∈ {t = u} {φ} dφ) γ = bi (γ ⊨₀ ∃̇∈ u φ) (map el γ ⊨ mapFo el (∃̇∈ u φ)) fwd bwd
    where
    v v' : V♯
    v  = ⟦ mapTm el u ⟧ᵛ (map el γ)
    v' = el (⟦ u ⟧₀ γ)
    v≡ : v ≡ v'
    v≡ = term u γ
    W : Type ℓ
    W = Σ[ m ∶ idx t ] (⟨ ∈₀ (el m) v' ⟩♯ × ⟨ (m ∷ γ) ⊨₀ φ ⟩♯)
    fwd : ((W → ⊥₀) → ⊥₀) → ⟨ map el γ ⊨ mapFo el (∃̇∈ u φ) ⟩♯
    G : Ω♯⁺ ℓ
    G = map el γ ⊨ mapFo el (∃̇∈ u φ)
    wit : W → ⟨ G ⟩♯
    wit (m , p , q) = ∣ el m
                     , subst (el m ∈ᵗ_) (sym v≡) (invEq (∈-small (el m) v' .snd) p)
                     , equivFun (abs dφ (m ∷ γ)) q ∣♯
    fwd nn = rec♯ (G .fst) (G .snd) wit (¬¬→∥∥♯₀ nn)
    step : (z : V♯) → z ∈ᵗ v → ⟨ (z ∷ map el γ) ⊨ mapFo el φ ⟩♯ → (W → ⊥₀) → ⊥₀
    step z zv zφ k = rec♯ (⊥₀ , isProp⊥) (λ P d f → d f)
      (λ f → k (f .fst
               , equivFun (∈-small (el (f .fst)) v' .snd)
                   (subst (_∈ᵗ v') (sym (f .snd)) (subst (z ∈ᵗ_) v≡ zv))
               , invEq (abs dφ (f .fst ∷ γ))
                   (subst (λ z → ⟨ (z ∷ map el γ) ⊨ mapFo el φ ⟩♯) (sym (f .snd)) zφ)))
      (index (⟦ u ⟧₀ γ) z (subst (z ∈ᵗ_) v≡ zv))
    bwd : ⟨ map el γ ⊨ mapFo el (∃̇∈ u φ) ⟩♯ → (W → ⊥₀) → ⊥₀
    bwd h k = rec♯ (⊥₀ , isProp⊥) (λ P d f → d f)
      (λ s → step (s .fst) (s .snd .fst) (s .snd .snd) k) h
