{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe F1 (positive).  V.Presentation with the assumption weakened from
-- ΩResizing (ℓ-suc ℓ) ℓ to Ω¬¬-resizing at ℓ (isEssSmall Ω₀): every set has a
-- small type of members.  Together with PresentationNeedsResizing this shows
--   V.Presentation.small  ⟺  isEssSmall Ω₀.
-- Null resizing (NR) is not used here.  The codes of membership and equality
-- come from LocallySmall (Ω₀-valued bisimulation), and the fibre of the
-- characteristic map is cut down to level ℓ by the same-level fact that the
-- sheaf existential of an ℓ-type is its double negation.

open import Base.Prelude
open import LocallySmall using ( Ω₀ )
open import BoolSheaf using ( isEssSmall )

module SharpPresentation {ℓ : Level} (Ω₀r : isEssSmall (Ω₀ {ℓ})) where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; sepSheaf; isSheafΠ; isSheafΣnull; isSheaf→null
        ; isSheafHProp♯; ⟨_⟩♯; ∥_∥♯[_]; ∣_∣♯; rec♯ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; elimProp; Path♯; nullPath )
open import LocallySmall {ℓ}
  using ( Ω₀≡; isSetΩ₀; _~_; ≡→~; ~→≡; ∈-small; ∈-smallNull; isProp∈; ⊥ₚ; null⊥₀ )
open import Extract {ℓ} using ( extract♯ )
open import BoolSheaf {ℓ} using ( isPropIsEssSmall )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open import Cubical.Foundations.Prelude using ( funExt⁻ )
open import Cubical.Foundations.Equiv
  using ( fiber; compEquiv; invEquiv; equivΠCod; propBiimpl→Equiv; secEq; retEq )
open import Cubical.Foundations.HLevels using ( isSetΠ )
open import Cubical.Foundations.Equiv.Properties using ( isEquiv[equivFunA≃B∘f]→isEquiv[f] )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-snd )
open import Cubical.Functions.Fibration using ( totalEquiv )

Mem : V♯ → Type (ℓ-suc ℓ)
Mem v = Σ[ z ∶ V♯ ] z ∈ᵗ v

isProp∈ᵗ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ᵗ = isProp∈

------------------------------------------------------------------------
-- Members form a sheaf (as in V.Presentation.isSheafMem, no assumption)

isSheafMem : (a : V♯) → isSheaf ℓ (Mem a)
isSheafMem a P d = isoToEquiv (iso (λ w _ → w) glueM sec ret) .snd
  where
  glueM : (⟨ P ⟩ → Mem a) → Mem a
  glueM k = glue P d (λ p → k p .fst)
          , (glue P d (λ p → k p .fst) ∈ a) .snd P d
              λ p → subst (_∈ᵗ a) (sym (glue-β P d (λ p → k p .fst) p)) (k p .snd)
  sec : (k : ⟨ P ⟩ → Mem a) → (λ _ → glueM k) ≡ k
  sec k = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z a) (glue-β P d (λ p → k p .fst) p)
  ret : (w : Mem a) → glueM (λ _ → w) ≡ w
  ret w = Σ≡Prop (λ z → isProp∈ᵗ z a)
    (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))

isSheaf≃ : ∀ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} → X ≃ Y → isSheaf ℓ Y → isSheaf ℓ X
isSheaf≃ e sY P d =
  isEquiv[equivFunA≃B∘f]→isEquiv[f] (λ x _ → x) (equivΠCod λ _ → e) (compEquiv e (_ , sY P d) .snd)

------------------------------------------------------------------------
-- The glue case (as in V.Presentation, no assumption)

module _ (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯) where
  glueMemIso : Iso (Mem (glue P d h)) ((p : ⟨ P ⟩) → Mem (h p))
  glueMemIso = iso to from sec ret
    where
    to : Mem (glue P d h) → (p : ⟨ P ⟩) → Mem (h p)
    to w p = w .fst , w .snd p
    from : ((p : ⟨ P ⟩) → Mem (h p)) → Mem (glue P d h)
    from t = glue P d (λ p → t p .fst)
           , λ p → subst (_∈ᵗ h p) (sym (glue-β P d (λ p → t p .fst) p)) (t p .snd)
    sec : (t : (p : ⟨ P ⟩) → Mem (h p)) → to (from t) ≡ t
    sec t = funExt λ p → Σ≡Prop (λ z → isProp∈ᵗ z (h p)) (glue-β P d (λ p → t p .fst) p)
    ret : (w : Mem (glue P d h)) → from (to w) ≡ w
    ret w = Σ≡Prop (λ z → isProp∈ᵗ z (glue P d h))
      (sep P d (glue P d (λ _ → w .fst)) (w .fst) (glue-β P d (λ _ → w .fst)))

  glueSmall : ((p : ⟨ P ⟩) → isEssSmall (Mem (h p))) → isEssSmall (Mem (glue P d h))
  glueSmall ih = ((p : ⟨ P ⟩) → ih p .fst)
               , compEquiv (equivΠCod λ p → ih p .snd) (invEquiv (isoToEquiv glueMemIso))

------------------------------------------------------------------------
-- The small type of codes: Ω¬¬-resizing

Ω' : Type ℓ
Ω' = Ω₀r .fst

eΩ : Ω' ≃ Ω₀
eΩ = Ω₀r .snd

code₀ : Ω₀ → Ω'
code₀ = invEq eΩ

decode₀ : Ω' → Ω₀
decode₀ = equivFun eΩ

decode-code₀ : (Q : Ω₀) → decode₀ (code₀ Q) ≡ Q
decode-code₀ = secEq eΩ

isSetΩ' : isSet Ω'
isSetΩ' = isOfHLevelRespectEquiv 2 (invEquiv eΩ) isSetΩ₀

isSheafΩ' : isSheaf ℓ Ω'
isSheafΩ' = isSheaf≃ eΩ (isSheafHProp♯ {ℓ} {ℓ})

------------------------------------------------------------------------
-- The sett case: members of `sett X ix` are small

module _ (X : Type ℓ) (ix : X → V♯) where
  private
    v : V♯
    v = sett X ix

    -- characteristic map, coded through the Ω₀-valued bisimulation
    χ : Mem v → X → Ω'
    χ w a = code₀ (ix a ~ w .fst)

    χ-inj : (w w' : Mem v) → χ w ≡ χ w' → w ≡ w'
    χ-inj w w' q = Σ≡Prop (λ u → isProp∈ᵗ u v)
      (rec♯ (Path♯ (w .fst) (w' .fst)) (nullPath _ _) same (w .snd))
      where
      same : fiber ix (w .fst) → w .fst ≡ w' .fst
      same (a , p) = sym p ∙ ~→≡ (ix a) (w' .fst) (subst ⟨_⟩♯ eq (≡→~ p))
        where
        eq : (ix a ~ w .fst) ≡ (ix a ~ w' .fst)
        eq = sym (decode-code₀ _) ∙ cong decode₀ (funExt⁻ q a) ∙ decode-code₀ _

    Fibₚ : (X → Ω') → hProp (ℓ-suc ℓ)
    Fibₚ c = fiber χ c , λ u u' →
      Σ≡Prop (λ _ → isSetΠ (λ _ → isSetΩ') _ _) (χ-inj (u .fst) (u' .fst) (u .snd ∙ sym (u' .snd)))

    -- the fibre is null: Mem v is a sheaf and so is X → Ω'
    nullFib : (c : X → Ω') → isNull ℓ (Fibₚ c)
    nullFib c = isSheaf→null (Fibₚ c)
      (isSheafΣnull (isSheafMem v) (λ w → (χ w ≡ c) , isSetΠ (λ _ → isSetΩ') _ _)
        λ w P d → sepSheaf (isSheafΠ λ _ → isSheafΩ') P d (χ w) c)

    -- and it is the double negation of an ℓ-type: "some index a hits c"
    Hit : (X → Ω') → hProp ℓ
    Hit c = ∥ Σ[ a ∶ X ] (χ (ix a , ∣ a , refl ∣♯) ≡ c) ∥ₚ

    Fib→ : (c : X → Ω') → ⟨ Fibₚ c ⟩ → isDense (Hit c)
    Fib→ c (w , q) k = rec♯ ⊥ₚ null⊥₀
      (λ u → k ∣ u .fst , cong (λ z a → code₀ (ix a ~ z)) (u .snd) ∙ q ∣₁) (w .snd)

    Fib← : (c : X → Ω') → isDense (Hit c) → ⟨ Fibₚ c ⟩
    Fib← c nn = nullFib c (Hit c) nn
      (rec₁ (Fibₚ c .snd) λ u → (ix (u .fst) , ∣ u .fst , refl ∣♯) , u .snd)

    Fib≃ : (c : X → Ω') → ⟨ Fibₚ c ⟩ ≃ isDense (Hit c)
    Fib≃ c = propBiimpl→Equiv (Fibₚ c .snd) (isPropΠ λ _ → isProp⊥) (Fib→ c) (Fib← c)

  settSmall : isEssSmall (Mem v)
  settSmall = (Σ[ c ∶ (X → Ω') ] isDense (Hit c))
            , compEquiv (Σ-cong-equiv-snd λ c → invEquiv (Fib≃ c)) (invEquiv (totalEquiv χ))

small : (v : V♯) → isEssSmall (Mem v)
small = elimProp (λ v → isPropIsEssSmall (Mem v)) (λ X ix _ → settSmall X ix)
                 (λ P d h ih → glueSmall P d h ih)

------------------------------------------------------------------------
-- Presentations, as in V.Presentation

infix 20 _∈ₛ_
_∈ₛ_ : V♯ → V♯ → hProp ℓ
a ∈ₛ b = ∈-small a b .fst

∈∈ₛ : {a b : V♯} → (a ∈ᵗ b → ⟨ a ∈ₛ b ⟩) × (⟨ a ∈ₛ b ⟩ → a ∈ᵗ b)
∈∈ₛ {a} {b} = equivFun (∈-small a b .snd) , invEq (∈-small a b .snd)

opaque
  ⟪_⟫ : V♯ → Type ℓ
  ⟪ v ⟫ = small v .fst
  ⟪_⟫≃ : (v : V♯) → ⟪ v ⟫ ≃ Mem v
  ⟪ v ⟫≃ = small v .snd

⟪_⟫↪ : (v : V♯) → ⟪ v ⟫ → V♯
⟪ v ⟫↪ m = equivFun ⟪ v ⟫≃ m .fst

member : (v : V♯) (m : ⟪ v ⟫) → ⟪ v ⟫↪ m ∈ᵗ v
member v m = equivFun ⟪ v ⟫≃ m .snd

∈-asFiber : {z v : V♯} → z ∈ᵗ v → Σ[ m ∶ ⟪ v ⟫ ] (⟪ v ⟫↪ m ≡ z)
∈-asFiber {z} {v} r = invEq ⟪ v ⟫≃ (z , r) , cong (λ w → w .fst) (secEq ⟪ v ⟫≃ (z , r))

↪-inj : {v : V♯} {m n : ⟪ v ⟫} → ⟪ v ⟫↪ m ≡ ⟪ v ⟫↪ n → m ≡ n
↪-inj {v} {m} {n} p = sym (retEq ⟪ v ⟫≃ m)
  ∙ cong (invEq ⟪ v ⟫≃) (Σ≡Prop (λ z → isProp∈ᵗ z v) p)
  ∙ retEq ⟪ v ⟫≃ n

isSheaf⟪⟫ : (a : V♯) → isSheaf ℓ ⟪ a ⟫
isSheaf⟪⟫ a = isSheaf≃ ⟪ a ⟫≃ (isSheafMem a)

isSet⟪⟫ : (a : V♯) → isSet ⟪ a ⟫
isSet⟪⟫ a = isOfHLevelRespectEquiv 2 (invEquiv ⟪ a ⟫≃) (isSetΣ trunc λ z → isProp→isSet (isProp∈ᵗ z a))

-- definite description into a presentation: Extract.extract♯, no resizing
extract⟪⟫ : (v : V♯) (φ : ⟪ v ⟫ → hProp (ℓ-suc ℓ)) → ((m : ⟪ v ⟫) → isNull ℓ (φ m))
          → ((m n : ⟪ v ⟫) → ⟨ φ m ⟩ → ⟨ φ n ⟩ → m ≡ n)
          → ∥ Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩ ∥♯[ ℓ ] → Σ[ m ∶ ⟪ v ⟫ ] ⟨ φ m ⟩
extract⟪⟫ v = extract♯ (isSheaf⟪⟫ v)
