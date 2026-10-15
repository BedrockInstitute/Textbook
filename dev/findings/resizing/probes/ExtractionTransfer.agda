{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe A (2026-10-12): does the extraction principle E transfer from a ground to its
-- generic extension in the stable reading?  Checked here:
--   (A0) for a carrier with stable identity, E is exactly the ¬¬-sheaf condition at the
--        carrier's own level ℓ+1 (gluing along irrefutable propositions of level ℓ+1);
--   (A1) E passes from a ground to the names, a subtype cut out by a stable predicate;
--   (A2) for the extension Q = N / ≈ᴳ, E_Q is equivalent to NameStable: the truncated
--        existence of a name in a uniquely described class is ¬¬-stable;
--   (A3) E_N → E_Q holds given a well-order of the names (the least name is canonical).
-- Without such a hypothesis the pullback of a unique predicate along cls is unique only up
-- to ≈ᴳ, so E_N does not apply; the transfer is open, with NameStable the exact obligation.
open import Base.Prelude
module ExtractionTransfer {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; isIrrefutable )
open import StableLogic {ℓ}
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )
open import Cubical.HITs.PropositionalTruncation using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁ )
open import Cubical.Induction.WellFounded using ( WellFounded; module WFI )

------------------------------------------------------------------------
-- E for a carrier with Ω⁺-valued predicates

Unique : {X : Type (ℓ-suc ℓ)} → (X → Ω⁺) → Type (ℓ-suc ℓ)
Unique {X} φ = (y y' : X) → ⟨ φ y ⟩♯ → ⟨ φ y' ⟩♯ → y ≡ y'

Extraction : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
Extraction X = (φ : X → Ω⁺) → Unique φ → isIrrefutable (Σ[ y ∶ X ] ⟨ φ y ⟩♯) → Σ[ y ∶ X ] ⟨ φ y ⟩♯

------------------------------------------------------------------------
-- (A0) E is the sheaf condition at the carrier's own level

Sheaf⁺ : Type (ℓ-suc ℓ) → Type (ℓ-suc (ℓ-suc ℓ))
Sheaf⁺ X = (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (h : ⟨ P ⟩ → X)
         → Σ[ x ∶ X ] ((p : ⟨ P ⟩) → x ≡ h p)

sheaf→extraction : (X : Type (ℓ-suc ℓ)) → Sheaf⁺ X → Extraction X
sheaf→extraction X sh φ u nn = y₀ , stable (φ y₀) λ k →
    nn λ w → k (subst (λ y → ⟨ φ y ⟩♯) (sym (β w)) (w .snd))
  where
  W : hProp (ℓ-suc ℓ)
  W = (Σ[ y ∶ X ] ⟨ φ y ⟩♯) , λ { (y , p) (y' , p') → Σ≡Prop (λ y → isPropΩ⁺ (φ y)) (u y y' p p') }
  g : Σ[ x ∶ X ] ((w : ⟨ W ⟩) → x ≡ w .fst)
  g = sh W nn fst
  y₀ : X
  y₀ = g .fst
  β : (w : ⟨ W ⟩) → y₀ ≡ w .fst
  β = g .snd

extraction→sheaf : (X : Type (ℓ-suc ℓ)) (setX : isSet X) → Stable≡ X → Extraction X → Sheaf⁺ X
extraction→sheaf X setX st ex P d h = w .fst , λ p → sym (w .snd p)
  where
  open Identity setX st
  φ : X → Ω⁺
  φ y = ∀⁺ λ p → h p ≈⁺ y
  unique : Unique φ
  unique y y' f f' = st y y' λ k → d λ p → k (sym (f p) ∙ f' p)
  exists : isIrrefutable (Σ[ y ∶ X ] ⟨ φ y ⟩♯)
  exists k = d λ p → k (h p , (λ p' → cong h (P .snd p' p)))
  w : Σ[ y ∶ X ] ⟨ φ y ⟩♯
  w = ex φ unique exists

------------------------------------------------------------------------
-- (A1) from the ground to the names: a subtype cut out by a stable predicate

module Names (S : Type (ℓ-suc ℓ)) (Name : S → Ω⁺) where

  N : Type (ℓ-suc ℓ)
  N = Σ[ s ∶ S ] ⟨ Name s ⟩♯

  restrict : Extraction S → Extraction N
  restrict ex φ u nn = (w .fst , w .snd .fst) , w .snd .snd (w .snd .fst)
    where
    χ : S → Ω⁺
    χ s = Name s ∧⁺ ∀⁺ λ (h : ⟨ Name s ⟩♯) → φ (s , h)
    unique : Unique χ
    unique s s' (h , f) (h' , f') = cong fst (u (s , h) (s' , h') (f h) (f' h'))
    exists : isIrrefutable (Σ[ s ∶ S ] ⟨ χ s ⟩♯)
    exists k = nn λ { ((s , h) , p) →
      k (s , h , (λ h' → subst (λ h → ⟨ φ (s , h) ⟩♯) (isPropΩ⁺ (Name s) h h') p)) }
    w : Σ[ s ∶ S ] ⟨ χ s ⟩♯
    w = ex χ unique exists

------------------------------------------------------------------------
-- (A2) the extension: names modulo a stable equivalence (forced equality at a filter)

module Extension (N : Type (ℓ-suc ℓ)) (isSetN : isSet N) (R : N → N → Ω⁺)
  (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ R x y ⟩♯)) where

  open Quotient N isSetN R equiv using ( Q; cls; surjective; representative )

  -- the exact remaining obligation: a uniquely described class has a name, stably
  NameStable : Type (ℓ-suc (ℓ-suc ℓ))
  NameStable = (φ : Q → Ω⁺) → Unique φ
    → ((∥ Σ[ x ∶ N ] ⟨ φ (cls x) ⟩♯ ∥₁ → ⊥₀) → ⊥₀) → ∥ Σ[ x ∶ N ] ⟨ φ (cls x) ⟩♯ ∥₁

  nameStable→extraction : NameStable → Extraction Q
  nameStable→extraction ns φ u nn = rec₁ propW (λ w → cls (w .fst) , w .snd)
    (ns φ u λ k → nn λ v → representative (v .fst) λ w →
      k ∣ w .fst , subst (λ q → ⟨ φ q ⟩♯) (sym (w .snd)) (v .snd) ∣₁)
    where
    propW : isProp (Σ[ q ∶ Q ] ⟨ φ q ⟩♯)
    propW (q , p) (q' , p') = Σ≡Prop (λ q → isPropΩ⁺ (φ q)) (u q q' p p')

  extraction→nameStable : Extraction Q → NameStable
  extraction→nameStable ex φ u nn = rec₁ squash₁
    (λ w → ∣ w .fst , subst (λ q → ⟨ φ q ⟩♯) (sym (w .snd)) (v .snd) ∣₁) (surjective (v .fst))
    where
    v : Σ[ q ∶ Q ] ⟨ φ q ⟩♯
    v = ex φ u λ k → nn λ t → rec₁ isProp⊥ (λ w → k (cls (w .fst) , w .snd)) t

  -- (A3) a well-order of the names makes the least name of a class canonical: E_N → E_Q
  module WellOrdered (_<_ : N → N → hProp (ℓ-suc ℓ)) (wf : WellFounded (λ x y → ⟨ x < y ⟩))
    (stN : Stable≡ N) (tri : (x y : N) → (((⟨ x < y ⟩) ⊎ ((x ≡ y) ⊎ (⟨ y < x ⟩))) → ⊥₀) → ⊥₀) where

    transfer : Extraction N → Extraction Q
    transfer ex φ u nn = cls (w .fst) , w .snd .fst
      where
      least : N → Ω⁺
      least x = φ (cls x) ∧⁺ ∀⁺ λ y → φ (cls y) ⇒⁺ ¬⁺ (y < x)
      unique : Unique least
      unique x x' (p , m) (p' , m') = stN x x' λ k → tri x x' (⊎-rec (m' x p) (⊎-rec k (m x' p')))
      -- if no least name existed, well-founded induction would show that no name is in the class
      none : ((Σ[ x ∶ N ] ⟨ least x ⟩♯) → ⊥₀) → (x : N) → ⟨ φ (cls x) ⟩♯ → ⊥₀
      none k = WFI.induction wf {P = λ x → ⟨ φ (cls x) ⟩♯ → ⊥₀} λ x ih p → k (x , p , λ y q l → ih y l q)
      exists : isIrrefutable (Σ[ x ∶ N ] ⟨ least x ⟩♯)
      exists k = nn λ v → representative (v .fst) λ w →
        none k (w .fst) (subst (λ q → ⟨ φ q ⟩♯) (sym (w .snd)) (v .snd))
      w : Σ[ x ∶ N ] ⟨ least x ⟩♯
      w = ex least unique exists
