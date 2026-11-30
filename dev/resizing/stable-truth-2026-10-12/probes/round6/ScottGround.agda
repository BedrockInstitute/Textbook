{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 6, route A): does the description principle transfer from a
-- ground to its generic extension, and from there onward?  Scott's trick of round 3
-- (probes/round3/Scott.agda, stated on V♯) is restated over an ABSTRACT ground S in the
-- stable reading, with the extraction principle E_S = isSheaf (ℓ-suc ℓ) S as its only
-- non-ZF input.  Checked here:
--   (G1) over any ground S with E_S, stable-predicate separation, ∈-induction into ℓ-null
--        predicates, a rank function into ¬¬-trichotomous ordinals and stage sets, the
--        Scott set of a class of names exists as data (scott, related, effective);
--   (G2) the extension carrier Q' = { s ∈ S | ¬¬∃ x. scott x ≡ s } is a stable subclass
--        of S; it is a set with stable identity, E_{Q'} holds (A1), and therefore
--        isSheaf (ℓ-suc ℓ) Q' holds (A0): the description principle of the extension is a
--        THEOREM, from the ground's;  the same follows directly from isSheafΣnull;
--   (G3) iteration: names over Q' are a stable subclass of Q', hence of S, so E and the
--        sheaf condition pass on again with no new principle (the ZF inputs of the next
--        round, separation, ranks and stages of Q', are the extension's ZF theorems);
--   (G4) the instance S = V♯: E from Description, separation from sr (which Description
--        supplies), ∈-induction from V.Hierarchy; the rank data stay parameters because
--        src has no V-level rank today.
open import Base.Prelude
module ScottGround {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( Ω♯; ⟨_⟩♯; isNull; isSheaf; nullΠ; null¬; isSheafΣnull )
open import Base.Resizing using ( StableResizing )
open import StableLogic {ℓ}
open import ExtractionTransfer {ℓ} using ( Extraction; Unique; Sheaf⁺; extraction→sheaf; module Names )
open import UniformCollapse {ℓ} using ( sheaf⁺→isSheaf )

open import Cubical.Foundations.HLevels using ( isSetΣ )
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )

------------------------------------------------------------------------
-- (G1) Scott's trick over an abstract ground

module Ground
  (S : Type (ℓ-suc ℓ)) (isSetS : isSet S) (stS : Stable≡ S)
  (_∈ˢ_ : S → S → Ω⁺)
  (ext : (a b : S) → ((v : S) → (v ∈ˢ a) ≡ (v ∈ˢ b)) → a ≡ b)
  (ind : (Z : S → hProp (ℓ-suc ℓ)) → ((x : S) → isNull ℓ (Z x))
       → ((x : S) → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ Z y ⟩) → ⟨ Z x ⟩) → (x : S) → ⟨ Z x ⟩)
  (sep : (a : S) (Q : S → Ω⁺) → Σ[ s ∶ S ] ((v : S) → (v ∈ˢ s) ≡ ((v ∈ˢ a) ∧⁺ Q v)))
  (ex : Extraction S)
  (Ord : S → Ω⁺) (rank : S → S) (rank-ord : (v : S) → ⟨ Ord (rank v) ⟩♯)
  (tri : (x y : S) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → ((⟨ x ∈ˢ y ⟩♯ ⊎ ((x ≡ y) ⊎ ⟨ y ∈ˢ x ⟩♯)) → ⊥₀) → ⊥₀)
  (stage : (ρ : S) → ⟨ Ord ρ ⟩♯ → Σ[ b ∶ S ] ((v : S) → rank v ≡ ρ → ⟨ v ∈ˢ b ⟩♯))
  (Name : S → Ω⁺) where

  open Names S Name using ( N )
  open Identity isSetS stS renaming ( _≈⁺_ to _≈S_ )

  module Classes (R : N → N → Ω⁺) (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ R x y ⟩♯)) where
    open BinaryRelation.isEquivRel equiv using ( reflexive; symmetric; transitive )

    -- a name is minimal in its class when no equivalent name has smaller rank
    Min : N → N → Ω⁺
    Min x y = ∀⁺ λ z → R x z ⇒⁺ ¬⁺ ((rank (z .fst) ∈ˢ rank (y .fst)) .fst)

    -- the members of the Scott set of x: the minimal names of its class
    Mem : N → S → Ω⁺
    Mem x v = Name v ∧⁺ ∀⁺ λ (h : ⟨ Name v ⟩♯) → R x (v , h) ∧⁺ Min x (v , h)

    -- the Scott set, described by its members
    ψ : N → S → Ω⁺
    ψ x s = ∀⁺ λ v → ((v ∈ˢ s) ⇒⁺ Mem x v) ∧⁺ (Mem x v ⇒⁺ (v ∈ˢ s))

    unique : (x : N) → Unique (ψ x)
    unique x s s' p p' = ext s s' λ v → Ω⁺≡ (λ m → p' v .snd (p v .fst m)) (λ m → p v .snd (p' v .fst m))

    -- if no name of the class were minimal, induction along membership on ranks would
    -- show that no rank is the rank of a name of the class
    noMin : (x : N) → ((Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯)) → ⊥₀)
          → (ρ : S) (z : N) → ⟨ R x z ⟩♯ → rank (z .fst) ≡ ρ → ⊥₀
    noMin x k ρ z r e = ind Z nullZ step ρ z (r , e)
      where
      B : S → N → hProp (ℓ-suc ℓ)
      B ρ z = R x z .fst ∧ ((rank (z .fst) ≡ ρ) , isSetS _ _)
      Z : S → hProp (ℓ-suc ℓ)
      Z ρ = ∀[ z ∶ N ] ¬ B ρ z
      nullZ : (ρ : S) → isNull ℓ (Z ρ)
      nullZ ρ = nullΠ ℓ (λ z → ¬ B ρ z) λ z → null¬ ℓ (B ρ z)
      step : (ρ : S) → ((ρ' : S) → ⟨ ρ' ∈ˢ ρ ⟩♯ → ⟨ Z ρ' ⟩) → ⟨ Z ρ ⟩
      step ρ ih z (r , e) = k (z , r , λ z' r' l →
        ih (rank (z' .fst)) (subst (λ ρ → ⟨ rank (z' .fst) ∈ˢ ρ ⟩♯) e l) z' (r' , refl))

    -- so every class has, in the ¬¬ sense, a minimal name
    minimal : (x : N) → ((Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯)) → ⊥₀) → ⊥₀
    minimal x k = noMin x k (rank (x .fst)) x (reflexive x) refl

    -- all minimal names of a class have the same rank, by trichotomy of ordinals
    sameRank : (x y z : N) → ⟨ R x y ⟩♯ → ⟨ Min x y ⟩♯ → ⟨ R x z ⟩♯ → ⟨ Min x z ⟩♯
             → rank (y .fst) ≡ rank (z .fst)
    sameRank x y z ry my rz mz = stS _ _ λ ne →
      tri (rank (y .fst)) (rank (z .fst)) (rank-ord _) (rank-ord _)
        (⊎-rec (mz y ry) (⊎-rec ne (my z rz)))

    -- given a minimal name, the Scott set is a separation of the stage of its rank
    build : (x : N) → Σ[ z ∶ N ] (⟨ R x z ⟩♯ × ⟨ Min x z ⟩♯) → Σ[ s ∶ S ] ⟨ ψ x s ⟩♯
    build x (z , rz , mz) = s , spec
      where
      ρ = rank (z .fst)
      b = stage ρ (rank-ord (z .fst)) .fst
      inb = stage ρ (rank-ord (z .fst)) .snd
      s = sep b (Mem x) .fst
      s-spec = sep b (Mem x) .snd
      spec : ⟨ ψ x s ⟩♯
      spec v = (λ m → subst ⟨_⟩♯ (s-spec v) m .snd)
             , (λ m → subst ⟨_⟩♯ (sym (s-spec v))
                 (inb v (sameRank x (v , m .fst) z (m .snd (m .fst) .fst) (m .snd (m .fst) .snd) rz mz) , m))

    exists : (x : N) → ⟨ ¬ ¬ (∃[ s ∶ S ] ψ x s .fst) ⟩
    exists x k = minimal x λ w → k ∣ build x w ∣₁

    -- the Scott set, extracted by E_S
    scott : N → S
    scott x = ex (ψ x) (unique x) (exists x) .fst

    scott-spec : (x : N) → ⟨ ψ x (scott x) ⟩♯
    scott-spec x = ex (ψ x) (unique x) (exists x) .snd

    Mem-resp : (x x' : N) → ⟨ R x x' ⟩♯ → (v : S) → ⟨ Mem x v ⟩♯ → ⟨ Mem x' v ⟩♯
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
            (subst (λ s → ⟨ z .fst ∈ˢ s ⟩♯) e
              (scott-spec x (z .fst) .snd (z .snd , λ h →
                subst (λ h → ⟨ R x (z .fst , h) ∧⁺ Min x (z .fst , h) ⟩♯)
                      (isPropΩ⁺ (Name (z .fst)) (z .snd) h) (rz , mz))))
            .snd (z .snd) .fst))) }

    ----------------------------------------------------------------------
    -- (G2) the extension carrier: a stable subclass of the ground, with E and the sheaf condition

    IsScott : S → Ω⁺
    IsScott s = ∃⁺ λ x → scott x ≈S s

    Q' : Type (ℓ-suc ℓ)
    Q' = Σ[ s ∶ S ] ⟨ IsScott s ⟩♯

    cls : N → Q'
    cls x = scott x , λ k → k ∣ x , refl ∣₁

    isSetQ' : isSet Q'
    isSetQ' = isSetΣ isSetS λ s → isProp→isSet (isPropΩ⁺ (IsScott s))

    stable≡Q' : Stable≡ Q'
    stable≡Q' u v nn = Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (stS _ _ λ k → nn λ e → k (cong fst e))

    related' : (x y : N) → ⟨ R x y ⟩♯ → cls x ≡ cls y
    related' x y r = Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (related x y r)

    effective' : (x y : N) → cls x ≡ cls y → ⟨ R x y ⟩♯
    effective' x y e = effective x y (cong fst e)

    representative : (u : Q') → ((Σ[ x ∶ N ] (cls x ≡ u)) → ⊥₀) → ⊥₀
    representative (s , h) k = h (rec₁ isProp⊥ λ w →
      k (w .fst , Σ≡Prop (λ s → isPropΩ⁺ (IsScott s)) (w .snd)))

    -- E for the extension, from E_S alone (A1)
    E-Q' : Extraction Q'
    E-Q' = Names.restrict S IsScott ex

    -- the description principle of the extension, as a theorem (A0)
    describesQ' : isSheaf (ℓ-suc ℓ) Q'
    describesQ' = sheaf⁺→isSheaf Q' isSetQ' stable≡Q' (extraction→sheaf Q' isSetQ' stable≡Q' E-Q')

    -- the same, by restriction of the ground's sheaf condition to a stable subclass
    describesQ'-from-S : isSheaf (ℓ-suc ℓ) S → isSheaf (ℓ-suc ℓ) Q'
    describesQ'-from-S dS = isSheafΣnull dS (λ s → IsScott s .fst) (λ s → IsScott s .snd)

    open Identity isSetQ' stable≡Q' public renaming ( _≈⁺_ to _≈Q'_ )

    ----------------------------------------------------------------------
    -- membership of the extension, pulled back along cls (round 3, S3)

    module Membership (M : N → N → Ω⁺)
      (M-left  : {x x' y : N} → ⟨ R x x' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x' y ⟩♯)
      (M-right : {x y y' : N} → ⟨ R y y' ⟩♯ → ⟨ M x y ⟩♯ → ⟨ M x y' ⟩♯) where

      infix 20 _∈Q'_
      _∈Q'_ : Q' → Q' → Ω⁺
      (s , _) ∈Q' (t , _) = ∀⁺ λ x → ∀⁺ λ y → (scott x ≈S s) ⇒⁺ (scott y ≈S t) ⇒⁺ M x y

      mem-class : (x y : N) → (cls x ∈Q' cls y) ≡ M x y
      mem-class x y = Ω⁺≡ (λ f → f x y refl refl)
        λ m x' y' e e' → M-right (effective y y' (sym e')) (M-left (effective x x' (sym e)) m)

    ----------------------------------------------------------------------
    -- (G3) iteration: names over the extension are a stable subclass of Q', hence of S

    module Next (Name' : Q' → Ω⁺) where
      N' : Type (ℓ-suc ℓ)
      N' = Σ[ q ∶ Q' ] ⟨ Name' q ⟩♯

      E-N' : Extraction N'
      E-N' = Names.restrict Q' Name' E-Q'

      describesN' : isSheaf (ℓ-suc ℓ) N'
      describesN' = isSheafΣnull describesQ' (λ q → Name' q .fst) (λ q → Name' q .snd)

------------------------------------------------------------------------
-- (G4) the instance S = V♯ under the description principle

open import V.Hierarchy {ℓ} using ( V♯; ∈-induction )
open import StableTruth {ℓ} using ( ∈⁺; ext⁺ )
open import Description {ℓ} using ( Description; description→E; description→sr; isSetV♯; stableV♯ )
open import LSheafified {ℓ} using ( predSeparation⁺ )

module AtV (d : Description)
  (Ord : V♯ → Ω⁺) (rank : V♯ → V♯) (rank-ord : (v : V♯) → ⟨ Ord (rank v) ⟩♯)
  (tri : (x y : V♯) → ⟨ Ord x ⟩♯ → ⟨ Ord y ⟩♯
       → ((⟨ ∈⁺ x y ⟩♯ ⊎ ((x ≡ y) ⊎ ⟨ ∈⁺ y x ⟩♯)) → ⊥₀) → ⊥₀)
  (stage : (ρ : V♯) → ⟨ Ord ρ ⟩♯ → Σ[ b ∶ V♯ ] ((v : V♯) → rank v ≡ ρ → ⟨ ∈⁺ v b ⟩♯))
  (Name : V♯ → Ω⁺) where

  sr : StableResizing ℓ
  sr = description→sr d

  module V = Ground V♯ isSetV♯ stableV♯ ∈⁺ (λ a b h → ext⁺ h) ∈-induction
    (λ a Q → predSeparation⁺ sr a Q .fst) (description→E d) Ord rank rank-ord tri stage Name
