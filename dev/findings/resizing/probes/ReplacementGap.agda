{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, design round): Replacement on the sheafified carrier V⁺ = Build V♯ (≡).
--   (R1) DNS♯, the double-negation shift for ℓ-null propositions over a small index type,
--        follows from NullResizing;
--   (R2) under DNS♯ every small family of V⁺ sets is bounded by a V⁺ set (collection),
--        with no other assumption;
--   (R3) under DNS♯ and StableResizing the image of a V⁺ set under a function with V⁺
--        values is a V⁺ set: the data form of the Replacement axiom.
-- Without DNS♯ the only missing step of (R2) is the lift of the family of ¬¬-representatives
-- (the hypothesis h below); see DESIGN.md, risk R0.
open import Base.Prelude
module ReplacementGap {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; ⟨_⟩♯; isSheafΣnull; isSheaf→null; ∥_∥♯[_]; ∣_∣♯; rec♯ )
open import Base.InternalClassical using ( null→stableˢ )
open import Base.Resizing using ( NullResizing; StableResizing; lowerNull )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮̃ᵥ; isSheafV♯; presented )
open import StableLogic {ℓ}
open import Completion {ℓ} using ( _⇔⁺_ )
open import SheafifiedV {ℓ}
open import LSheafified {ℓ} using ( ᵗ→mem; η-≡; cover∈; predSeparation⁺ )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

private
  ⊥ₚ : hProp ℓ-zero
  ⊥ₚ = ⊥₀ , isProp⊥
  null⊥₀ : isNull ℓ ⊥ₚ
  null⊥₀ P d h = d h

------------------------------------------------------------------------
-- (R1) the shift principle and its place below NullResizing

DNS♯ : Type (ℓ-suc (ℓ-suc ℓ))
DNS♯ = (X : Type ℓ) (P : X → hProp (ℓ-suc ℓ)) → ((x : X) → isNull ℓ (P x))
     → ((x : X) → isIrrefutable ⟨ P x ⟩) → isIrrefutable ((x : X) → ⟨ P x ⟩)

nr→dns : NullResizing ℓ → DNS♯
nr→dns nr X P nP h k = k λ x → null→stableˢ (P x) (nr (P x) (nP x)) (nP x) (h x)

------------------------------------------------------------------------
-- extensionality on V⁺ and the stability of "the set of Q"

extᵥ⁺ : (s t : V⁺) → ((a : V♯) → (η a ∈ᵥ s) ≡ (η a ∈ᵥ t)) → s ≡ t
extᵥ⁺ s t h = stableV⁺ s t λ k → η-cover s λ v → η-cover t λ w →
  k (sym (v .snd) ∙ cong η (extᵥ λ a →
      sym (η-mem a (v .fst)) ∙ cong (η a ∈ᵥ_) (v .snd) ∙ h a ∙ cong (η a ∈ᵥ_) (sym (w .snd)) ∙ η-mem a (w .fst))
    ∙ w .snd)

isPropSetOfᵥ : (Q : V⁺ → Ω⁺) → isProp (SetOfᵥ Q)
isPropSetOfᵥ Q (s , p) (t , q) =
  Σ≡Prop (λ s → isPropΠ λ u → isSetΩ⁺ _ _) (extᵥ⁺ s t λ a → p (η a) ∙ sym (q (η a)))

-- a ¬¬-existing set of Q exists, by extraction on V⁺
stableSetOfᵥ : (Q : V⁺ → Ω⁺) → ((SetOfᵥ Q → ⊥₀) → ⊥₀) → isContr (SetOfᵥ Q)
stableSetOfᵥ Q nn = (w .fst , spec) , isPropSetOfᵥ Q (w .fst , spec)
  where
  Spec : V⁺ → Ω⁺
  Spec s = ∀X λ u → (u ∈ᵥ s) ⇔⁺ Q u
  w : Σ[ s ∶ V⁺ ] ⟨ Spec s ⟩♯
  w = E-V⁺ Spec (λ s t p q → extᵥ⁺ s t λ a → Ω⁺≡ (λ m → q a .snd (p a .fst m)) (λ m → p a .snd (q a .fst m)))
        λ k → nn λ v → k (v .fst , λ a → subst ⟨_⟩♯ (v .snd (η a)) , subst ⟨_⟩♯ (sym (v .snd (η a))))
  spec : (u : V⁺) → (u ∈ᵥ w .fst) ≡ Q u
  spec u = Ω⁺≡ (∀ᵥ-elim {λ u → (u ∈ᵥ w .fst) ⇔⁺ Q u} (w .snd) u .fst)
               (∀ᵥ-elim {λ u → (u ∈ᵥ w .fst) ⇔⁺ Q u} (w .snd) u .snd)

------------------------------------------------------------------------
-- (R2) collection: a small family of V⁺ sets is bounded, from DNS♯

Bounded : (a : V⁺) (F : (u : V⁺) → ⟨ u ∈ᵥ a ⟩♯ → V⁺) → V⁺ → Type (ℓ-suc (ℓ-suc ℓ))
Bounded a F b = (u : V⁺) (m : ⟨ u ∈ᵥ a ⟩♯) → ⟨ F u m ∈ᵥ b ⟩♯

private
  F-cong : (a : V⁺) (F : (u : V⁺) → ⟨ u ∈ᵥ a ⟩♯ → V⁺) {u v : V⁺} (m : ⟨ u ∈ᵥ a ⟩♯) (n : ⟨ v ∈ᵥ a ⟩♯)
         → u ≡ v → F u m ≡ F v n
  F-cong a F {u} {v} m n e =
    cong (λ (w : Σ[ u ∶ V⁺ ] ⟨ u ∈ᵥ a ⟩♯) → F (w .fst) (w .snd)) (Σ≡Prop (λ u → isPropΩ⁺ (u ∈ᵥ a)) e)

collection : DNS♯ → (a : V⁺) (F : (u : V⁺) → ⟨ u ∈ᵥ a ⟩♯ → V⁺)
           → ((Σ[ b ∶ V⁺ ] Bounded a F b) → ⊥₀) → ⊥₀
collection dns a F k = η-cover a λ { (a₀ , e) →
  rec♯ ⊥ₚ null⊥₀ (λ { (X , ix , p) → go a₀ e X ix p }) (presented a₀) }
  where
  go : (a₀ : V♯) (e : η a₀ ≡ a) (X : Type ℓ) (ix : X → V♯) (p : sett X ix ≡ a₀) → ⊥₀
  go a₀ e X ix p = dns X P nP h λ g → k (η (sett X (λ x → g x .fst)) , bound g)
    where
    inA : (x : X) → ⟨ η (ix x) ∈ᵥ a ⟩♯
    inA x = subst (λ u → ⟨ η (ix x) ∈ᵥ u ⟩♯) e
      (subst ⟨_⟩♯ (sym (η-mem (ix x) a₀)) (ᵗ→mem (ix x) a₀ (subst (ix x ∈ᵗ_) p ∣ x , refl ∣♯)))
    y : X → V⁺
    y x = F (η (ix x)) (inA x)
    -- the ¬¬-representative of each value: an ℓ-null proposition
    P : X → hProp (ℓ-suc ℓ)
    P x = (Σ[ y₀ ∶ V♯ ] ⟨ η y₀ ≈ᵥ y x ⟩♯)
        , λ u v → Σ≡Prop (λ y₀ → isPropΩ⁺ (η y₀ ≈ᵥ y x))
            (η-≡ (u .fst) (v .fst) (≈ᵥ→≡ {η (u .fst)} {y x} (u .snd) ∙ sym (≈ᵥ→≡ {η (v .fst)} {y x} (v .snd))))
    nP : (x : X) → isNull ℓ (P x)
    nP x = isSheaf→null (P x) (isSheafΣnull isSheafV♯ (λ y₀ → (η y₀ ≈ᵥ y x) .fst)
      λ y₀ → lowerNull ((η y₀ ≈ᵥ y x) .fst) ((η y₀ ≈ᵥ y x) .snd))
    h : (x : X) → isIrrefutable ⟨ P x ⟩
    h x k' = η-cover (y x) λ w → k' (w .fst , ≡→≈ᵥ {η (w .fst)} {y x} (w .snd))
    bound : (g : (x : X) → ⟨ P x ⟩) → Bounded a F (η (sett X (λ x → g x .fst)))
    bound g u m = stable (F u m ∈ᵥ η (sett X (λ x → g x .fst))) λ k' →
      cover∈ u a₀ (subst (λ v → ⟨ u ∈ᵥ v ⟩♯) (sym e) m) λ { (b , eb , b∈a₀) →
        rec♯ ⊥ₚ null⊥₀ (λ { (x , q) → k' (member x b eb q) }) (subst (b ∈ᵗ_) (sym p) b∈a₀) }
      where
      member : (x : X) (b : V♯) (eb : η b ≡ u) (q : ix x ≡ b)
             → ⟨ F u m ∈ᵥ η (sett X (λ x → g x .fst)) ⟩♯
      member x b eb q = subst (λ v → ⟨ v ∈ᵥ η (sett X (λ x → g x .fst)) ⟩♯)
        (≈ᵥ→≡ {η (g x .fst)} {y x} (g x .snd) ∙ F-cong a F (inA x) m (cong η q ∙ eb))
        (subst ⟨_⟩♯ (sym (η-mem (g x .fst) (sett X (λ x → g x .fst)))) (ᵗ→mem _ _ ∣ x , refl ∣♯))

------------------------------------------------------------------------
-- (R3) replacement: the image of a set is a set, from DNS♯ and StableResizing

module Image (sr : StableResizing ℓ) (a : V⁺) (F : (u : V⁺) → ⟨ u ∈ᵥ a ⟩♯ → V⁺) where

  Img : V⁺ → Ω⁺
  Img v = ∃X λ u → ∃⁺ λ (m : ⟨ u ∈ᵥ a ⟩♯) → v ≈ᵥ F u m

  Q₀ : V♯ → Ω⁺
  Q₀ y₀ = Img (η y₀)

  opaque
    unfolding memᵥ
    sep : V♯ → V♯
    sep b₀ = predSeparation⁺ sr b₀ Q₀ .fst .fst
    sep-spec : (b₀ x : V♯) → memᵥ x (sep b₀) ≡ (memᵥ x b₀ ∧⁺ Q₀ x)
    sep-spec b₀ = predSeparation⁺ sr b₀ Q₀ .fst .snd

  spec : (b₀ : V♯) → Bounded a F (η b₀) → (x : V♯) → memᵥ x (sep b₀) ≡ Img (η x)
  spec b₀ bd x = sep-spec b₀ x ∙ Ω⁺≡ (λ h → h .snd) (λ q → inb q , q)
    where
    inb : ⟨ Img (η x) ⟩♯ → ⟨ memᵥ x b₀ ⟩♯
    inb q = stable (memᵥ x b₀) λ k → q (λ { (x' , w) → w (λ { (m , r) →
      k (subst ⟨_⟩♯ (η-mem x b₀)
          (subst (λ v → ⟨ v ∈ᵥ η b₀ ⟩♯) (sym (≈ᵥ→≡ {η x} {F (η x') m} r)) (bd (η x') m))) }) })

  replacement : DNS♯ → isContr (SetOfᵥ Img)
  replacement dns = stableSetOfᵥ Img λ k → collection dns a F λ { (b , bd) →
    η-cover b λ { (b₀ , eb) →
      k (realizeᵥ Img (sep b₀) (spec b₀ λ u m → subst (λ v → ⟨ F u m ∈ᵥ v ⟩♯) (sym eb) (bd u m)) .fst) } }
