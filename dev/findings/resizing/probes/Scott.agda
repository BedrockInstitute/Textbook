{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 3, item 3): Scott's trick in the stable reading.
-- A class of names (a stable equivalence class of sets) is represented by the SET of its
-- members of least rank.  Inputs: the description axiom (as Extraction V♯), StableResizing
-- (separation by a stable predicate, through small copies), the rank function and the
-- ¬¬-trichotomy of ordinals, and a bounding set for each rank ("V_{ρ+1} exists").  No
-- well-order of the names is used.  Results:
--   (S1) scott : N → V♯ with related (R x y → scott x ≡ scott y) and effective (converse);
--   (S2) the carrier Q' = { s | ¬¬∃ x. scott x ≡ s } ⊆ V♯ is a stable subclass, so it has E
--        from the one axiom (ExtractionTransfer A1), with cls ¬¬-surjective and R-injective:
--        exactly the interface that StableForcingTruth.Extension consumed, so NameStable is
--        not needed;
--   (S3) membership of the extension pulled back along cls, with cls x ∈Q' cls y ≡ M x y.
open import Base.Prelude
module Scott {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( isIrrefutable; Ω♯; ⟨_⟩♯; isNull; nullΠ; null¬ )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing using ( StableResizing )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮̃ᵥ; ∈-induction; separate₀; separate₀→; separate₀← )
open import StableLogic {ℓ}
open import ExtractionTransfer {ℓ} using ( Extraction; Unique; module Names )
open import StableTruth {ℓ} using ( ext⁺; code⁺ ) renaming ( ≈⁺ to eqV; ∈⁺ to memV )
open import Description {ℓ} using ( stableV♯; isSetV♯ )

open import Cubical.Foundations.Equiv using ( invEq; equivFun )
open import Cubical.Foundations.HLevels using ( isSetΣ )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

module Trick (ex : Extraction V♯) (sr : StableResizing ℓ)
  (Ord : V♯ → Ω⁺) (rank : V♯ → V♯) (rank-ord : (v : V♯) → ⟨ Ord (rank v) ⟩♯)
  (tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → (((x ∈ᵗ y) ⊎ ((x ≡ y) ⊎ (y ∈ᵗ x))) → ⊥₀) → ⊥₀)
  (stage : (ρ : V♯) → ⟨ Ord ρ ⟩♯ → Σ[ b ∶ V♯ ] ((v : V♯) → rank v ≡ ρ → v ∈ᵗ b))
  (Name : V♯ → Ω⁺) where

  open Names V♯ Name using ( N )

  module Classes (R : N → N → Ω⁺) (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ R x y ⟩♯)) where
    open BinaryRelation.isEquivRel equiv using ( reflexive; symmetric; transitive )

    -- a name is minimal in its class when no equivalent name has smaller rank
    Min : N → N → Ω⁺
    Min x y = ∀⁺ λ z → R x z ⇒⁺ ¬⁺ ((rank (z .fst) ∈ rank (y .fst)) .fst)

    -- the members of the Scott set of x: the minimal names of its class
    Mem : N → V♯ → Ω⁺
    Mem x v = Name v ∧⁺ ∀⁺ λ (h : ⟨ Name v ⟩♯) → R x (v , h) ∧⁺ Min x (v , h)

    -- the Scott set, described by its members
    ψ : N → V♯ → Ω⁺
    ψ x s = ∀⁺ λ v → (memV v s ⇒⁺ Mem x v) ∧⁺ (Mem x v ⇒⁺ memV v s)

    unique : (x : N) → Unique (ψ x)
    unique x s s' p p' = ext⁺ λ v → Ω⁺≡ (λ m → p' v .snd (p v .fst m)) (λ m → p v .snd (p' v .fst m))

    -- if no name of the class were minimal, induction along membership on ranks would
    -- show that no rank is the rank of a name of the class
    noMin : (x : N) → ((Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯)) → ⊥₀)
          → (ρ : V♯) (z : N) → ⟨ R x z ⟩♯ → rank (z .fst) ≡ ρ → ⊥₀
    noMin x k ρ z r e = ∈-induction Z nullZ step ρ z (r , e)
      where
      B : V♯ → N → hProp (ℓ-suc ℓ)
      B ρ z = (⟨ R x z ⟩♯ × (rank (z .fst) ≡ ρ)) , isProp× (isPropΩ⁺ (R x z)) (isSetV♯ _ _)
      Z : V♯ → hProp (ℓ-suc ℓ)
      Z ρ = ((z : N) → ⟨ B ρ z ⟩ → ⊥₀) , isPropΠ λ _ → isProp→ isProp⊥
      nullZ : (ρ : V♯) → isNull ℓ (Z ρ)
      nullZ ρ = nullΠ ℓ (λ z → (⟨ B ρ z ⟩ → ⊥₀) , isProp→ isProp⊥) λ z → null¬ ℓ ⟨ B ρ z ⟩
      step : (ρ : V♯) → ((ρ' : V♯) → ρ' ∈ᵗ ρ → ⟨ Z ρ' ⟩) → ⟨ Z ρ ⟩
      step ρ ih z (r , e) = k (z , r , λ z' r' l →
        ih (rank (z' .fst)) (subst (rank (z' .fst) ∈ᵗ_) e l) z' (r' , refl))

    -- so every class has, in the ¬¬ sense, a minimal name
    minimal : (x : N) → ((Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯)) → ⊥₀) → ⊥₀
    minimal x k = noMin x k (rank (x .fst)) x (reflexive x) refl

    -- all minimal names of a class have the same rank, by trichotomy of ordinals
    sameRank : (x y z : N) → ⟨ R x y ⟩♯ → ⟨ Min x y ⟩♯ → ⟨ R x z ⟩♯ → ⟨ Min x z ⟩♯
             → rank (y .fst) ≡ rank (z .fst)
    sameRank x y z ry my rz mz = stableV♯ _ _ λ ne →
      tri (rank (y .fst)) (rank (z .fst)) (rank-ord _) (rank-ord _)
        (⊎-rec (mz y ry) (⊎-rec ne (my z rz)))

    -- given a minimal name, the Scott set is a separation of the stage of its rank
    build : (x : N) → Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯) → Σ[ s ∶ V♯ ] ⟨ ψ x s ⟩♯
    build x (z , rz , mz) = s , spec
      where
      ρ = rank (z .fst)
      b = stage ρ (rank-ord (z .fst)) .fst
      inb = stage ρ (rank-ord (z .fst)) .snd
      sz : (v : V♯) → hasSize ℓ (Mem x v .fst)
      sz v = sr (Mem x v .fst) (Mem x v .snd)
      Q : V♯ → Ω♯ ℓ
      Q v = code⁺ (Mem x v) (sz v)
      s = separate₀ Q b
      spec : ⟨ ψ x s ⟩♯
      spec v = (λ m → invEq (sz v .snd) (separate₀→ Q v b m .snd))
             , (λ m → separate₀← Q v b
                 (inb v (sameRank x (v , m .fst) z (m .snd (m .fst) .fst) (m .snd (m .fst) .snd) rz mz))
                 (equivFun (sz v .snd) m))

    exists : (x : N) → isIrrefutable (Σ[ s ∶ V♯ ] ⟨ ψ x s ⟩♯)
    exists x k = minimal x λ w → k (build x w)

    -- (S1) the Scott set, extracted by the description axiom
    scott : N → V♯
    scott x = ex (ψ x) (unique x) (exists x) .fst

    scott-spec : (x : N) → ⟨ ψ x (scott x) ⟩♯
    scott-spec x = ex (ψ x) (unique x) (exists x) .snd

    Mem-resp : (x x' : N) → ⟨ R x x' ⟩♯ → (v : V♯) → ⟨ Mem x v ⟩♯ → ⟨ Mem x' v ⟩♯
    Mem-resp x x' r v (h , f) = h , λ h' →
        transitive x' x (v , h') (symmetric x x' r) (f h' .fst)
      , λ z rz l → f h' .snd z (transitive x x' z r rz) l

    related : (x x' : N) → ⟨ R x x' ⟩♯ → scott x ≡ scott x'
    related x x' r = unique x' (scott x) (scott x')
      (λ v → (λ m → Mem-resp x x' r v (scott-spec x v .fst m))
           , (λ m → scott-spec x v .snd (Mem-resp x' x (symmetric x x' r) v m)))
      (scott-spec x')

    -- a minimal name of x lies in scott x, hence in scott x', hence is equivalent to x'
    effective : (x x' : N) → scott x ≡ scott x' → ⟨ R x x' ⟩♯
    effective x x' e = stable (R x x') λ k → minimal x λ { (z , rz , mz) →
      k (transitive x z x' rz (symmetric x' z
          (scott-spec x' (z .fst) .fst
            (subst (z .fst ∈ᵗ_) e
              (scott-spec x (z .fst) .snd (z .snd , λ h →
                subst (λ h → ⟨ R x (z .fst , h) ∧⁺ Min x (z .fst , h) ⟩♯)
                      (isPropΩ⁺ (Name (z .fst)) (z .snd) h) (rz , mz))))
            .snd (z .snd) .fst))) }

    ----------------------------------------------------------------------
    -- (S2) the carrier of the extension: a stable subclass of V♯

    IsScott : V♯ → Ω⁺
    IsScott s = ∃⁺ λ x → eqV (scott x) s

    Q' : Type (ℓ-suc ℓ)
    Q' = Σ[ s ∶ V♯ ] ⟨ IsScott s ⟩♯

    cls : N → Q'
    cls x = scott x , λ k → k (x , refl)

    isSetQ' : isSet Q'
    isSetQ' = isSetΣ isSetV♯ λ s → isProp→isSet (isPropΩ⁺ (IsScott s))

    stable≡Q' : Stable≡ Q'
    stable≡Q' u v nn = Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (stableV♯ _ _ λ k → nn λ e → k (cong fst e))

    related' : (x y : N) → ⟨ R x y ⟩♯ → cls x ≡ cls y
    related' x y r = Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (related x y r)

    effective' : (x y : N) → cls x ≡ cls y → ⟨ R x y ⟩♯
    effective' x y e = effective x y (cong fst e)

    representative : (u : Q') → ((Σ[ x ∶ N ] (cls x ≡ u)) → ⊥₀) → ⊥₀
    representative (s , h) k = h (λ w →
      k (w .fst , Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (w .snd)))

    -- E for the extension, from the one axiom (A1), with no NameStable
    E-Q' : Extraction Q'
    E-Q' = Names.restrict V♯ IsScott ex

    open Identity isSetQ' stable≡Q' public renaming ( _≈⁺_ to _≈Q'_ )

    ----------------------------------------------------------------------
    -- (S3) membership of the extension

    module Membership (M : N → N → Ω⁺)
      (M-left  : {x x' y : N} → ⟨ R x x' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x' y ⟩♯)
      (M-right : {x y y' : N} → ⟨ R y y' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x y' ⟩♯) where

      infix 20 _∈Q'_
      _∈Q'_ : Q' → Q' → Ω⁺
      (s , _) ∈Q' (t , _) = ∀⁺ λ x → ∀⁺ λ y → eqV (scott x) s ⇒⁺ eqV (scott y) t ⇒⁺ M x y

      mem-class : (x y : N) → (cls x ∈Q' cls y) ≡ M x y
      mem-class x y = Ω⁺≡ (λ f → f x y refl refl)
        λ m x' y' e e' → M-right (effective y y' (sym e')) (M-left (effective x x' (sym e)) m)

      𝒬' : ZFStructure (ℓ-suc ℓ) Ω⁺
      𝒬' = record { S = Q' ; isSetS = isSetQ' ; _≈ˢ_ = _≈Q'_ ; _∈ˢ_ = _∈Q'_ }
