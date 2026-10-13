{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-13, option D): V♯ as a ZF model in the strong (sheaf) reading under the
-- description principle and Ω♯-resizing, with the assumptions (ds)(Ω♯r) of the book unchanged.
--   (S1) cumulative stages: Vstage : V♯ → V♯ by ∈-recursion (the union of the power sets of the
--        stages of the members), sealed at birth, and rankBelow: a set whose rank lies in α lies in
--        Vstage α, by ∈-induction on the set and with no hypothesis on α. Uses L.Rank (rank on V♯,
--        parameterized by Ω♯r) and the power set 𝒫V of V.Constructions (Ω♯r).
--   (S2) stable∃V: under ds, a sheaf existential over the whole of V♯ with a stable body is stable.
--        The argument of L.Stage.stable∃L with the rank in place of the constructible stage: the
--        least ordinal α such that ¬¬ some witness has its rank in α is data (describeLeastOrd, ds);
--        over Vstage α the existential is bounded, so ∃∈-small and the small copies of the body
--        (stable-small, ds) give it a small copy; a null proposition with a small copy is stable.
--   (S3) stable⊨: the sheaf satisfaction of every formula over V♯ is stable (ds); agree: the sheaf
--        and the stable satisfaction agree on every formula (ds); lem⊨: excluded middle for every
--        formula in the sheaf reading (ds).
--   (S4) V⊨ZF-sheaf : Description ℓ → Ω♯Resizing ℓ → isZFModel 𝒮ᵥ sheafTruth, with the ledger
--        extensionality, foundation, empty set, pairing, numerals, infinity: free;
--        replacement: free (sheafExtracts isSheafV♯ and the data form, as in wave M1);
--        union, power set: Ω♯r; separation for every formula: ds, through (S3).
--        The free axioms are the sheaf-reading proofs of V.Model at 823f7357 (wave M1), verbatim
--        except nullSetOf, whose sepHProp♯ step is written with Ω♯⁺≡ and the null structure.
open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )
module StrongReadingV {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; null¬; Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; glueSheaf; glueSheaf-β; ∥_∥♯[_]; ∥_∥♯ₚ[_]
        ; null∥∥♯; ∣_∣♯; rec♯; map♯; absurd♯; ∥∥♯→¬¬; module Connectives )
open import Base.InternalClassical using ( hasSize; null→stableˢ; ∨̃-small )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; stableTruth; sheafExtracts; module TruthView )
open import FOL.Syntax using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.LevyHierarchy using ( δ-∈; δ-≐ )
import FOL.Semantics
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; _∈_; 𝒮ᵥ; extensionalV; foundationV; elimProp; isSheafV♯; trunc
        ; isProp∈ᵗ; ∈-rec; ∈-rec-eq; ∈-induction )
open import V.Description using ( stable-small; stable≡V♯ )
import V.Description
import V.Model
import V.Presentation
import V.Constructions
import L.Constructible
import L.Ordinal
import L.Rank
import L.Stage

open import Cubical.Foundations.Equiv using ( fiber )
open import Cubical.Foundations.Prelude using ( isPropIsContr )

private module SV = V.Description.Stable {ℓ}
open ZFStructure 𝒮ᵥ using ( S; _∈ˢ_; _≈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮ᵥ sheafTruth
open Model using ( SetOf; setOf-unique; isZFModel; replacement-from-data
                 ; EmptySet; Pairing; Union; Separation; PowerSet; NumeralZero; Infinity )
open FOL.Semantics 𝒮ᵥ (sheafTruth V♯) using ( module At )
open At S (λ x → x) using ( _⊨_; ⟦_⟧ )

------------------------------------------------------------------------
-- (S4, free part) the sheaf-reading axioms that need no assumption: V.Model at 823f7357

realize : (Q : S → Ω♯⁺ ℓ) (b : S)
        → ((x : S) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : S) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
        → isContr (SetOf Q)
realize Q b to from = setOf-unique extensionalV Q (b , λ x → Ω♯⁺≡ (to x) (from x))

private
  sett-out : ∀ {ℓq} {X : Type ℓ} {ix : X → V♯} {z : V♯} (Q : hProp ℓq) → isNull ℓ Q
           → ((x : X) → ix x ≡ z → ⟨ Q ⟩) → z ∈ᵗ sett X ix → ⟨ Q ⟩
  sett-out Q n f = rec♯ Q n λ u → f (u .fst) (u .snd)

private
  ∅ : V♯
  ∅ = sett (⊥* {ℓ}) (λ ())
  ⁅_,_⁆ : V♯ → V♯ → V♯
  ⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))
  fin : (n : ℕ) → Fin n → V♯
  fin (suc n) zero    = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
  fin (suc n) (suc i) = fin n i
  infix 30 #_
  #_ : ℕ → V♯
  # n = sett (Lift {ℓ-zero} {ℓ} (Fin n)) (λ i → fin n (lower i))
  ω : V♯
  ω = sett (Lift {ℓ-zero} {ℓ} ℕ) (λ n → # lower n)

emptyZ : EmptySet
emptyZ = realize _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()

pairZ : Pairing
pairZ a b = realize _ ⁅ a , b ⁆ (λ x → map♯ which) (λ x → map♯ back)
  where
  which : {x : S} → fiber (⊎-rec (λ _ → a) (λ _ → b)) x → (x ≡ a) ⊎ (x ≡ b)
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
  back : {x : S} → (x ≡ a) ⊎ (x ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p

numeral-zero : NumeralZero #_
numeral-zero z = sett-out (⊥₀ , isProp⊥) (λ P d f → d f) λ { (lift ()) }

numeral-suc→ : (n : ℕ) (z : S) → z ∈ᵗ # (suc n) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ]
numeral-suc→ n z = map♯ which
  where
  which : fiber (λ i → fin (suc n) (lower i)) z → (z ∈ᵗ # n) ⊎ (z ≡ # n)
  which (lift zero    , p) = inr (sym p)
  which (lift (suc i) , p) = inl ∣ lift i , p ∣♯

numeral-suc← : (n : ℕ) (z : S) → ∥ (z ∈ᵗ # n) ⊎ (z ≡ # n) ∥♯[ ℓ ] → z ∈ᵗ # (suc n)
numeral-suc← n z = rec♯ ((z ∈ # (suc n)) .fst) ((z ∈ # (suc n)) .snd) back
  where
  back : (z ∈ᵗ # n) ⊎ (z ≡ # n) → z ∈ᵗ # (suc n)
  back (inl m) = map♯ (λ u → lift (suc (lower (u .fst))) , u .snd) m
  back (inr p) = ∣ lift zero , sym p ∣♯

infinityZ : Infinity #_
infinityZ = realize _ ω
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))
  (λ x → map♯ (λ u → lift (lower (u .fst)) , sym (u .snd)))

-- the sets of a given specification form a null type (glue the specified sets along a cover)
nullSetOf : (Q : S → Ω♯⁺ ℓ) → isNull ℓ (SetOf Q , λ u v → setOf-unique extensionalV Q u .snd v)
nullSetOf Q P d f = v , spec
  where
  g : ⟨ P ⟩ → V♯
  g p = f p .fst
  v : V♯
  v = glueSheaf isSheafV♯ P d g
  path : (x : S) (p : ⟨ P ⟩) → (x ∈ v) ≡ Q x
  path x p = cong (x ∈_) (glueSheaf-β isSheafV♯ P d g p) ∙ f p .snd x
  spec : (x : S) → (x ∈ v) ≡ Q x
  spec x = Ω♯⁺≡ (λ m → Q x .snd P d λ p → subst ⟨_⟩♯ (path x p) m)
                (λ q → (x ∈ v) .snd P d λ p → subst ⟨_⟩♯ (sym (path x p)) q)

-- replacement in the data form: the image of a presented set is presented by the values
module _ (φ : Formula S 2) where
  private
    Img : S → S → Ω♯⁺ ℓ
    Img a y = ∃̃[ x ∶ S ] (x ∈ˢ a) ∧̃ ((y ∷ x ∷ []) ⊨ φ)
    Fun : S → Type (ℓ-suc ℓ)
    Fun a = (x : S) → x ∈ᵗ a → isContr (Σ[ y ∶ S ] ⟨ (y ∷ x ∷ []) ⊨ φ ⟩♯)
    Goal : S → hProp (ℓ-suc (ℓ-suc ℓ))
    Goal a = (Fun a → isContr (SetOf (Img a))) , isPropΠ λ _ → isPropIsContr
    settCase : (X : Type ℓ) (ix : X → V♯) → Fun (sett X ix) → isContr (SetOf (Img (sett X ix)))
    settCase X ix fc = realize _ image out inn
      where
      a : S
      a = sett X ix
      F : X → S
      F x = fc (ix x) ∣ x , refl ∣♯ .fst .fst
      image : S
      image = sett X F
      out : (y : S) → y ∈ᵗ image → ⟨ Img a y ⟩♯
      out y = map♯ λ u → ix (u .fst) , ∣ u .fst , refl ∣♯
        , subst (λ v → ⟨ (v ∷ ix (u .fst) ∷ []) ⊨ φ ⟩♯) (u .snd)
                (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .fst .snd)
      inn : (y : S) → ⟨ Img a y ⟩♯ → y ∈ᵗ image
      inn y = rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd) λ w →
        rec♯ ((y ∈ image) .fst) ((y ∈ image) .snd)
          (λ u → ∣ u .fst
               , cong (λ p → p .fst)
                   (fc (ix (u .fst)) ∣ u .fst , refl ∣♯ .snd
                     (y , subst (λ v → ⟨ (y ∷ v ∷ []) ⊨ φ ⟩♯) (sym (u .snd)) (w .snd .snd))) ∣♯)
          (w .snd .fst)
    glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ Goal (h p) ⟩) → ⟨ Goal (glue P d h) ⟩
    glueCase P d h ih fc = setOf-unique extensionalV (Img (glue P d h))
      (nullSetOf (Img (glue P d h)) P d λ p →
        subst (λ a → SetOf (Img a)) (sym (glue-β P d h p))
          (ih p (λ x m → fc x (subst (x ∈ᵗ_) (sym (glue-β P d h p)) m)) .fst))
  replacementZ : (a : S) → Fun a → isContr (SetOf (Img a))
  replacementZ = elimProp (λ a → Goal a .snd) (λ X ix _ → settCase X ix) glueCase

------------------------------------------------------------------------
-- (S1) cumulative stages indexed by every set, and the rank bound   [Ω♯r]

module WithΩ♯r (Ω♯r : Ω♯Resizing ℓ) where
  open V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ∃∈-small )
  open V.Constructions {ℓ} Ω♯r
    using ( ⋃ᶠ; ⋃ᶠ←; ⋃_; ⋃→; ⋃←; sucV; self∈sucV; 𝒫V; power→; power←; separateˢ; separateˢ→; separateˢ← )
  open L.Constructible {ℓ} Ω♯r using ( IsOrd )
  open L.Ordinal {ℓ} Ω♯r using ( suc-ord )
  open L.Rank {ℓ} Ω♯r using ( rank; rank-mono; rank-ord )
  open L.Stage {ℓ} Ω♯r using ( LeastOrd; describeLeastOrd )

  -- the stage of x is the union of the power sets of the stages of the members of x
  stageStep : (x : V♯) → ((y : V♯) → y ∈ᵗ x → V♯) → V♯
  stageStep x rec = ⋃ᶠ ⟪ x ⟫ (λ m → 𝒫V (rec (⟪ x ⟫↪ m) (member x m)))

  opaque
    Vstage : V♯ → V♯
    Vstage = ∈-rec (λ _ → trunc) (λ _ → isSheafV♯) stageStep
    Vstage-compute : (x : V♯) → Vstage x ≡ stageStep x (λ y _ → Vstage y)
    Vstage-compute = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) stageStep

  -- a set lies in the stage of anything containing its rank (no ordinal hypothesis on α)
  rankBelow : (y α : V♯) → rank y ∈ᵗ α → y ∈ᵗ Vstage α
  rankBelow = ∈-induction Z nullZ step
    where
    Z : V♯ → hProp (ℓ-suc ℓ)
    Z y = ((α : V♯) → rank y ∈ᵗ α → y ∈ᵗ Vstage α)
        , isPropΠ λ α → isPropΠ λ _ → isProp∈ᵗ y (Vstage α)
    nullZ : (y : V♯) → isNull ℓ (Z y)
    nullZ y P d f α r = (y ∈ Vstage α) .snd P d λ p → f p α r
    step : (y : V♯) → ((z : V♯) → z ∈ᵗ y → ⟨ Z z ⟩) → ⟨ Z y ⟩
    step y IH α r = subst (y ∈ᵗ_) (sym (Vstage-compute α)) (⋃ᶠ← ∣ m , inPow ∣♯)
      where
      m : ⟪ α ⟫
      m = ∈-asFiber r .fst
      p : ⟪ α ⟫↪ m ≡ rank y
      p = ∈-asFiber r .snd
      inPow : y ∈ᵗ 𝒫V (Vstage (⟪ α ⟫↪ m))
      inPow = power← λ z z∈y →
        subst (λ w → z ∈ᵗ Vstage w) (sym p) (IH z z∈y (rank y) (rank-mono z y z∈y))

  -- (S4) union and power set   [Ω♯r]
  unionZ : Union
  unionZ a = realize _ (⋃ a) (λ x → ⋃→) (λ x → ⋃←)

  powerZ : PowerSet
  powerZ a = realize _ (𝒫V a) (λ x → power→) (λ x → power←)

  ----------------------------------------------------------------------
  -- (S2) a sheaf existential over V♯ with a stable body is stable   [ds, Ω♯r]

  module WithDs (ds : Description ℓ) where

    stable∃V : (A : V♯ → Ω♯⁺ ℓ)
             → ((y : V♯) → ((⟨ A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A y ⟩♯)
             → ((⟨ ∃̃[ y ∶ V♯ ] A y ⟩♯ → ⊥₀) → ⊥₀) → ⟨ ∃̃[ y ∶ V♯ ] A y ⟩♯
    stable∃V A stab nn = map♯ (λ (z , _ , a) → z , a)
      (null→stableˢ X (∃∈-small (Vstage α) (λ z → A z .fst) small) (null∥∥♯ _)
        λ k → least .snd .snd .fst (rec₁ isProp⊥ λ (y , r , a) → k ∣ y , rankBelow y α r , a ∣♯))
      where
      -- ¬¬ some witness has its rank in σ
      Some : V♯ → hProp (ℓ-suc ℓ)
      Some σ = ∥ Σ[ y ∶ V♯ ] ((rank y ∈ᵗ σ) × ⟨ A y ⟩♯) ∥ₚ
      Here : V♯ → Ω♯⁺ ℓ
      Here σ = ¬ ¬ Some σ , null¬ ℓ (¬ Some σ)
      -- ¬¬ some ordinal is such a σ: the successor of the rank of a witness
      someStage : (Σ[ σ ∶ V♯ ] (IsOrd σ × ⟨ Here σ ⟩♯) → ⊥₀) → ⊥₀
      someStage k = nn λ t → absurd♯
        (λ (y , a) → k (sucV (rank y) , suc-ord (rank-ord y) , λ j → j ∣ y , self∈sucV (rank y) , a ∣₁)) t
      -- the least such ordinal, as data (the description principle)
      least : LeastOrd Here
      least = describeLeastOrd Here ds (λ σ nnn k → nnn λ h → h k) someStage
      α : V♯
      α = least .fst
      -- the body has small copies; the existential bounded over Vstage α has a small copy
      small : (z : V♯) → hasSize ℓ (A z .fst)
      small z = stable-small ds (A z .fst) (stab z)
      X : hProp (ℓ-suc ℓ)
      X = ∥ Σ[ z ∶ V♯ ] ((z ∈ᵗ Vstage α) × ⟨ A z ⟩♯) ∥♯ₚ[ ℓ ]

    --------------------------------------------------------------------
    -- (S3) every formula is stable in the sheaf reading; the readings agree; excluded middle

    stable∨ : (A B : Ω♯⁺ ℓ)
            → (((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯) → (((⟨ B ⟩♯ → ⊥₀) → ⊥₀) → ⟨ B ⟩♯)
            → ((⟨ A ∨̃ B ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ∨̃ B ⟩♯
    stable∨ A B sA sB = null→stableˢ ((A ∨̃ B) .fst)
      (∨̃-small A B (stable-small ds (A .fst) sA) (stable-small ds (B .fst) sB)) ((A ∨̃ B) .snd)

    stable⊨ : ∀ {n} (φ : Formula S n) (γ : Vec S n) → ((⟨ γ ⊨ φ ⟩♯ → ⊥₀) → ⊥₀) → ⟨ γ ⊨ φ ⟩♯
    stable⊨ (t ∈̇ u) γ nn = SV.stable∈ (⟦ t ⟧ γ) (⟦ u ⟧ γ) nn
    stable⊨ (t ≐ u) γ nn = stable≡V♯ (⟦ t ⟧ γ) (⟦ u ⟧ γ) nn
    stable⊨ (φ ∧̇ ψ) γ nn = stable⊨ φ γ (λ k → nn λ h → k (h .fst)) , stable⊨ ψ γ (λ k → nn λ h → k (h .snd))
    stable⊨ (φ ⇒̇ ψ) γ nn a = stable⊨ ψ γ λ k → nn λ f → k (f a)
    stable⊨ ⊥̇ γ nn = ⊥₀-rec (nn λ b → ⊥*-rec b)
    stable⊨ (∀̇ φ) γ nn x = stable⊨ φ (x ∷ γ) λ k → nn λ h → k (h x)
    stable⊨ (∀̇∈ t φ) γ nn x m = stable⊨ φ (x ∷ γ) λ k → nn λ h → k (h x m)
    stable⊨ (φ ∨̇ ψ) γ nn = stable∨ (γ ⊨ φ) (γ ⊨ ψ) (stable⊨ φ γ) (stable⊨ ψ γ) nn
    stable⊨ (∃̇ φ) γ nn = stable∃V (λ x → (x ∷ γ) ⊨ φ) (λ x → stable⊨ φ (x ∷ γ)) nn
    stable⊨ (∃̇∈ t φ) γ nn = stable∃V (λ x → (x ∈ˢ ⟦ t ⟧ γ) ∧̃ ((x ∷ γ) ⊨ φ))
      (λ x nb → SV.stable∈ x (⟦ t ⟧ γ) (λ k → nb λ h → k (h .fst))
              , stable⊨ φ (x ∷ γ) (λ k → nb λ h → k (h .snd)))
      nn

    -- excluded middle for every formula, in the sheaf reading
    lem⊨ : ∀ {n} (φ : Formula S n) (γ : Vec S n) → ⟨ γ ⊨ (φ ∨̇ (φ ⇒̇ ⊥̇)) ⟩♯
    lem⊨ φ γ = stable⊨ (φ ∨̇ (φ ⇒̇ ⊥̇)) γ λ k → k ∣ inr (λ a → ⊥₀-rec (k ∣ inl a ∣♯)) ∣♯

    -- the stable reading of the same formulas, and the agreement
    private module AtSt = FOL.Semantics.At SV.𝒮ᵥ (stableTruth V♯) S (λ x → x)
    open AtSt using () renaming ( _⊨_ to _⊨ₛ_ ; ⟦_⟧ to ⟦_⟧ₛ )

    sameValue : ∀ {n} (t : Term S n) (γ : Vec S n) → ⟦ t ⟧ γ ≡ ⟦ t ⟧ₛ γ
    sameValue (con c) γ = refl
    sameValue (var i) γ = refl

    agree : ∀ {n} (φ : Formula S n) (γ : Vec S n)
          → (⟨ γ ⊨ φ ⟩♯ → ⟨ γ ⊨ₛ φ ⟩♯) × (⟨ γ ⊨ₛ φ ⟩♯ → ⟨ γ ⊨ φ ⟩♯)
    agree (t ∈̇ u) γ = V.Model.agreeΔ₀ {ℓ} (λ y → y) (δ-∈ {t = t} {u}) γ
    agree (t ≐ u) γ = V.Model.agreeΔ₀ {ℓ} (λ y → y) (δ-≐ {t = t} {u}) γ
    agree (φ ∧̇ ψ) γ = (λ h → agree φ γ .fst (h .fst) , agree ψ γ .fst (h .snd))
                    , (λ h → agree φ γ .snd (h .fst) , agree ψ γ .snd (h .snd))
    agree (φ ⇒̇ ψ) γ = (λ f a → agree ψ γ .fst (f (agree φ γ .snd a)))
                    , (λ f a → agree ψ γ .snd (f (agree φ γ .fst a)))
    agree ⊥̇ γ = (λ b → ⊥*-rec b) , (λ b → ⊥*-rec b)
    agree (∀̇ φ) γ = (λ h x → agree φ (x ∷ γ) .fst (h x)) , (λ h x → agree φ (x ∷ γ) .snd (h x))
    agree (∀̇∈ t φ) γ =
        (λ h x m → agree φ (x ∷ γ) .fst (h x (subst (x ∈ᵗ_) (sym (sameValue t γ)) (SV.∈→ m))))
      , (λ h x m → agree φ (x ∷ γ) .snd (h x (SV.∈← (subst (x ∈ᵗ_) (sameValue t γ) m))))
    agree (φ ∨̇ ψ) γ =
        (λ s → ∥∥♯→¬¬ (map♯ (⊎-rec (λ a → inl (agree φ γ .fst a)) (λ b → inr (agree ψ γ .fst b))) s))
      , (λ nn → stable⊨ (φ ∨̇ ψ) γ λ k → nn (rec₁ isProp⊥ λ s →
          k ∣ ⊎-rec (λ a → inl (agree φ γ .snd a)) (λ b → inr (agree ψ γ .snd b)) s ∣♯))
    agree (∃̇ φ) γ =
        (λ s → ∥∥♯→¬¬ (map♯ (λ (x , h) → x , agree φ (x ∷ γ) .fst h) s))
      , (λ nn → stable⊨ (∃̇ φ) γ λ k → nn (rec₁ isProp⊥ λ (x , h) → k ∣ x , agree φ (x ∷ γ) .snd h ∣♯))
    agree (∃̇∈ t φ) γ =
        (λ s → ∥∥♯→¬¬ (map♯ (λ (x , m , h) → x , SV.∈← (subst (x ∈ᵗ_) (sameValue t γ) m)
                                              , agree φ (x ∷ γ) .fst h) s))
      , (λ nn → stable⊨ (∃̇∈ t φ) γ λ k → nn (rec₁ isProp⊥ λ (x , m , h) →
          k ∣ x , subst (x ∈ᵗ_) (sym (sameValue t γ)) (SV.∈→ m) , agree φ (x ∷ γ) .snd h ∣♯))

    --------------------------------------------------------------------
    -- (S4) separation for every formula   [ds, Ω♯r]

    separationZ : Separation
    separationZ a φ = realize _ (separateˢ a Φ nΦ sΦ)
      (λ x m → separateˢ→ a Φ nΦ sΦ m) (λ x h → separateˢ← a Φ nΦ sΦ (h .fst) (h .snd))
      where
      Φ : V♯ → hProp (ℓ-suc ℓ)
      Φ x = ((x ∷ []) ⊨ φ) .fst
      nΦ : (x : V♯) → isNull ℓ (Φ x)
      nΦ x = ((x ∷ []) ⊨ φ) .snd
      sΦ : (x : V♯) → hasSize ℓ (Φ x)
      sΦ x = stable-small ds (Φ x) (stable⊨ φ (x ∷ []))

    -- (S4) the model theorem in the sheaf reading
    V⊨ZFˢ : isZFModel
    V⊨ZFˢ = record
      { extensional    = extensionalV
      ; foundation     = foundationV
      ; hasEmpty       = emptyZ
      ; hasPair        = pairZ
      ; hasUnion       = unionZ
      ; hasSeparation  = separationZ
      ; hasReplacement = replacement-from-data (sheafExtracts isSheafV♯) (λ p → p) (λ a φ → replacementZ φ a)
      ; hasPower       = powerZ
      ; numeral        = #_
      ; numeral-zero   = numeral-zero
      ; numeral-suc    = λ n z → numeral-suc→ n z , numeral-suc← n z
      ; hasInfinity    = infinityZ }

------------------------------------------------------------------------
-- the statement with the book's parameter order

V⊨ZF-sheaf : Description ℓ → Ω♯Resizing ℓ → isZFModel
V⊨ZF-sheaf ds Ω♯r = WithΩ♯r.WithDs.V⊨ZFˢ Ω♯r ds
