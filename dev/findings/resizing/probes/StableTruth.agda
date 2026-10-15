{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12): the unchanged carrier V♯ read with truth values in
-- Ω⁺ = Ω♯ (ℓ-suc ℓ), the propositions stable at their own level ℓ+1, with the
-- double-negation connectives (∨ = ¬¬⊎, ∃ = ¬¬Σ).  Questions settled here:
--   (1) the atomic truth values of V♯ are already stable at ℓ+1 (no new constructor);
--   (2) the resulting TruthValues instance is classical with no assumption;
--   (3) Separation for every formula follows from StableResizing alone;
--   (4) Union and Power Set follow from Ω♯Resizing alone (transfer);
--   (5) Pairing and Empty Set hold with no assumption in this reading;
--   (6) tightness: separation by every stable predicate implies StableResizing;
--   (7) the extraction principle E ("¬¬-unique existence in V♯ has a witness")
--       sits between the atoms: NullResizing → E → StableResizing.
open import Base.Prelude
module StableTruth {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; isIrrefutable; Ω♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯; stable→null
        ; nullΠ; null×; null→; null⊤; null⊥; null¬
        ; ∥_∥♯[_]; ∣_∣♯; rec♯; ∥∥♯→¬¬; absurd♯; isSheafΣnull; isSheaf→null )
open import Base.InternalClassical using ( hasSize; null→stableˢ )
open import Base.Resizing using ( StableResizing; NullResizing; Ω♯Resizing; lowerNull )
open import FOL.Hyperdoctrine using ( TruthValues )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
open import V.Hierarchy {ℓ}
  using ( V♯; sett; trunc; _∈_; 𝒮̃ᵥ; Path♯; nullPath; locallySmall; ∈-small
        ; separate₀; separate₀→; separate₀←; extensionality; isSheafV♯ )
import V.Constructions

open import Cubical.Foundations.Equiv using ( propBiimpl→Equiv; fiber )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- Stable truth values at level ℓ+1

Ω⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺ = Ω♯ (ℓ-suc ℓ)

-- a proposition null at its own level is stable: test nullness on itself
stable : (Q : Ω⁺) → isIrrefutable ⟨ Q ⟩♯ → ⟨ Q ⟩♯
stable Q nn = Q .snd (Q .fst) nn (λ q → q)

mk : (Q : hProp (ℓ-suc ℓ)) → (isIrrefutable ⟨ Q ⟩ → ⟨ Q ⟩) → Ω⁺
mk Q st = Q , stable→null (ℓ-suc ℓ) Q st

-- (1) the book's small copies make equality and membership stable at ℓ+1
≈⁺ : V♯ → V♯ → Ω⁺
≈⁺ x y = mk (Path♯ x y) (null→stableˢ (Path♯ x y) (locallySmall x y) (nullPath x y))

∈⁺ : V♯ → V♯ → Ω⁺
∈⁺ A x = mk ((A ∈ x) .fst) (null→stableˢ ((A ∈ x) .fst) (∈-small A x) ((A ∈ x) .snd))

𝒮⁺ : ZFStructure (ℓ-suc ℓ) Ω⁺
𝒮⁺ = record { S = V♯ ; isSetS = ZFStructure.isSetS 𝒮̃ᵥ ; _≈ˢ_ = ≈⁺ ; _∈ˢ_ = ∈⁺ }

⊤⁺ ⊥⁺ : Ω⁺
⊤⁺ = (⊤* , isProp⊤*) , null⊤ (ℓ-suc ℓ)
⊥⁺ = (⊥* , isProp⊥*) , null⊥ (ℓ-suc ℓ)

infixr 12 _∧⁺_ _∨⁺_
infixr 10 _⇒⁺_

_∧⁺_ _⇒⁺_ _∨⁺_ : Ω⁺ → Ω⁺ → Ω⁺
A ∧⁺ B = ((⟨ A ⟩♯ × ⟨ B ⟩♯) , isProp× ⟨ A .fst ⟩isProp ⟨ B .fst ⟩isProp)
        , null× (ℓ-suc ℓ) (A .fst) (B .fst) (A .snd) (B .snd)
A ⇒⁺ B = ((⟨ A ⟩♯ → ⟨ B ⟩♯) , isProp→ ⟨ B .fst ⟩isProp) , null→ (ℓ-suc ℓ) ⟨ A ⟩♯ (B .fst) (B .snd)
A ∨⁺ B = (isIrrefutable (⟨ A ⟩♯ ⊎ ⟨ B ⟩♯) , isProp→ isProp⊥) , null¬ (ℓ-suc ℓ) ((⟨ A ⟩♯ ⊎ ⟨ B ⟩♯ → ⊥₀))

∀⁺ ∃⁺ : (V♯ → Ω⁺) → Ω⁺
∀⁺ F = (((x : V♯) → ⟨ F x ⟩♯) , isPropΠ λ x → ⟨ F x .fst ⟩isProp) , nullΠ (ℓ-suc ℓ) (λ x → F x .fst) (λ x → F x .snd)
∃⁺ F = (isIrrefutable (Σ[ x ∶ V♯ ] ⟨ F x ⟩♯) , isProp→ isProp⊥) , null¬ (ℓ-suc ℓ) ((Σ[ x ∶ V♯ ] ⟨ F x ⟩♯ → ⊥₀))

stableTruth : TruthValues V♯ Ω⁺ (ℓ-suc ℓ)
stableTruth = record
  { isSetΩ = isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ)
  ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → ⟨ a .fst ⟩isProp
  ; Ω-ext = hProp♯≡ {ℓ-suc ℓ} {ℓ-suc ℓ}
  ; ⊤ = ⊤⁺ ; ⊥ = ⊥⁺ ; _∧_ = _∧⁺_ ; _∨_ = _∨⁺_ ; _⇒_ = _⇒⁺_
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec
  ; ∧-in = _,_ ; ∧-fst = fst ; ∧-snd = snd
  ; ∨-inl = λ a k → k (inl a) ; ∨-inr = λ b k → k (inr b)
  ; ∨-elim = λ {a} {b} {c} f g nn → stable c λ nc →
      nn ((⊎-rec (λ x → nc (f x)) (λ y → nc (g y))))
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; ∃[_] = ∃⁺ ; ∀[_] = ∀⁺
  ; ∃-intro = λ x fx k → k (x , fx)
  ; ∃-elim = λ {f} {c} g nn → stable c λ nc → nn (λ u → nc (g (u .fst) (u .snd)))
  ; ∀-intro = λ f → f ; ∀-elim = λ f → f }

-- (2) internal excluded middle for every truth value, with no assumption
classical : TruthValues.isClassical stableTruth
classical a k = k (inr (λ x → ⊥₀-rec (k (inl x))))

open FOL.Semantics 𝒮⁺ stableTruth using ( module At )
open At V♯ id using ( _⊨_ )

------------------------------------------------------------------------
-- Sets of a predicate, in the stable reading

IsSetOf⁺ : (V♯ → Ω⁺) → V♯ → Type (ℓ-suc (ℓ-suc ℓ))
IsSetOf⁺ Q b = (x : V♯) → ∈⁺ x b ≡ Q x

SetOf⁺ : (V♯ → Ω⁺) → Type (ℓ-suc (ℓ-suc ℓ))
SetOf⁺ Q = Σ[ b ∶ V♯ ] IsSetOf⁺ Q b

isPropIsSetOf⁺ : (Q : V♯ → Ω⁺) (b : V♯) → isProp (IsSetOf⁺ Q b)
isPropIsSetOf⁺ Q b = isPropΠ λ x → isSetHProp♯ (ℓ-suc ℓ) (ℓ-suc ℓ) _ _

ext⁺ : {a b : V♯} → ((x : V♯) → ∈⁺ x a ≡ ∈⁺ x b) → a ≡ b
ext⁺ {a} {b} h = extensionality a b (λ z → subst ⟨_⟩♯ (h z)) (λ z → subst ⟨_⟩♯ (sym (h z)))

realize⁺ : (Q : V♯ → Ω⁺) (b : V♯)
         → ((x : V♯) → x ∈ᵗ b → ⟨ Q x ⟩♯) → ((x : V♯) → ⟨ Q x ⟩♯ → x ∈ᵗ b)
         → isContr (SetOf⁺ Q)
realize⁺ Q b to from = (b , spec) , λ { (b' , spec') →
  Σ≡Prop (isPropIsSetOf⁺ Q) (ext⁺ λ x → spec x ∙ sym (spec' x)) }
  where
  spec : IsSetOf⁺ Q b
  spec x = hProp♯≡ {ℓ-suc ℓ} {ℓ-suc ℓ} (to x) (from x)

-- the axiom forms, spelled with the connectives of stableTruth
Separation⁺ Union⁺ PowerSet⁺ Pairing⁺ EmptySet⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Separation⁺ = (a : V♯) (φ : Formula V♯ 1) → isContr (SetOf⁺ (λ x → ∈⁺ x a ∧⁺ ((x ∷ []) ⊨ φ)))
Union⁺      = (a : V♯) → isContr (SetOf⁺ (λ x → ∃⁺ λ y → ∈⁺ y a ∧⁺ ∈⁺ x y))
PowerSet⁺   = (a : V♯) → isContr (SetOf⁺ (λ x → ∀⁺ λ z → ∈⁺ z x ⇒⁺ ∈⁺ z a))
Pairing⁺    = (a b : V♯) → isContr (SetOf⁺ (λ x → ≈⁺ x a ∨⁺ ≈⁺ x b))
EmptySet⁺   = isContr (SetOf⁺ (λ _ → ⊥⁺))

------------------------------------------------------------------------
-- (3) Separation for every formula from StableResizing alone

code⁺ : (A : Ω⁺) → hasSize ℓ (A .fst) → Ω♯ ℓ
code⁺ A (Q , e) = Q , λ P d f → equivFun e (lowerNull (A .fst) (A .snd) P d λ p → invEq e (f p))

separation⁺ : StableResizing ℓ → Separation⁺
separation⁺ sr a φ = realize⁺ _ (separate₀ Q a)
  (λ x m → separate₀→ Q x a m .fst , invEq (e x) (separate₀→ Q x a m .snd))
  (λ x h → separate₀← Q x a (h .fst) (equivFun (e x) (h .snd)))
  where
  sz : (x : V♯) → hasSize ℓ (((x ∷ []) ⊨ φ) .fst)
  sz x = sr (((x ∷ []) ⊨ φ) .fst) (((x ∷ []) ⊨ φ) .snd)
  e : (x : V♯) → ⟨ (x ∷ []) ⊨ φ ⟩♯ ≃ ⟨ sz x .fst ⟩
  e x = sz x .snd
  Q : V♯ → Ω♯ ℓ
  Q x = code⁺ ((x ∷ []) ⊨ φ) (sz x)

------------------------------------------------------------------------
-- (4) Union and Power Set from Ω♯Resizing alone, transferred from V.Constructions

module Lift⁺ (Ω♯r : Ω♯Resizing ℓ) where
  open V.Constructions {ℓ} Ω♯r using ( ⋃_; ⋃→; ⋃←; 𝒫V; power→; power← )

  union⁺ : Union⁺
  union⁺ a = realize⁺ _ (⋃ a)
    (λ x m → ∥∥♯→¬¬ (⋃→ m))
    (λ x nn → stable (∈⁺ x (⋃ a)) λ nm → nn (λ u → nm (⋃← ∣ u ∣♯)))

  power⁺ : PowerSet⁺
  power⁺ a = realize⁺ _ (𝒫V a) (λ x → power→) (λ x → power←)

------------------------------------------------------------------------
-- (5) Pairing and Empty Set, with no assumption

∅ : V♯
∅ = sett (⊥* {ℓ}) (λ ())

∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
∅∉∅ = absurd♯ λ u → ⊥*-rec (u .fst)

empty⁺ : EmptySet⁺
empty⁺ = realize⁺ _ ∅ (λ x m → ⊥₀-rec (absurd♯ (λ u → ⊥*-rec (u .fst)) m)) λ x ()

⁅_,_⁆ : V♯ → V♯ → V♯
⁅ a , b ⁆ = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → a) (λ _ → b))

pairing⁺ : Pairing⁺
pairing⁺ a b = realize⁺ _ ⁅ a , b ⁆
  (λ x m k → absurd♯ (λ u → k (which u)) m)
  (λ x nn → stable (∈⁺ x ⁅ a , b ⁆) λ nm → nn (λ s → nm ∣ back s ∣♯))
  where
  which : {x : V♯} → fiber (⊎-rec (λ _ → a) (λ _ → b)) x → (x ≡ a) ⊎ (x ≡ b)
  which (inl _ , p) = inl (sym p)
  which (inr _ , p) = inr (sym p)
  back : {x : V♯} → (x ≡ a) ⊎ (x ≡ b) → fiber (⊎-rec (λ _ → a) (λ _ → b)) x
  back (inl p) = inl tt* , sym p
  back (inr p) = inr tt* , sym p

------------------------------------------------------------------------
-- (6) Tightness: separation by every stable predicate implies StableResizing

one : V♯
one = sett (⊤* {ℓ}) (λ _ → ∅)

∅∈one : ∅ ∈ᵗ one
∅∈one = ∣ tt* , refl ∣♯

PredSeparation⁺ : Type (ℓ-suc (ℓ-suc ℓ))
PredSeparation⁺ = (a : V♯) (Q : V♯ → Ω⁺) → isContr (SetOf⁺ (λ x → ∈⁺ x a ∧⁺ Q x))

predSeparation→sr : PredSeparation⁺ → StableResizing ℓ
predSeparation→sr ps A nA = ∈-small ∅ s .fst
  , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ ∈-small ∅ s .fst ⟩isProp
      (λ a → equivFun (∈-small ∅ s .snd) (subst ⟨_⟩♯ (sym (spec ∅)) (∅∈one , a)))
      (λ q → subst ⟨_⟩♯ (spec ∅) (invEq (∈-small ∅ s .snd) q) .snd)
  where
  c = ps one (λ _ → (A , nA))
  s : V♯
  s = c .fst .fst
  spec : IsSetOf⁺ (λ x → ∈⁺ x one ∧⁺ (A , nA)) s
  spec = c .fst .snd

------------------------------------------------------------------------
-- (7) The extraction principle E and its place between the atoms

Extraction : Type (ℓ-suc (ℓ-suc ℓ))
Extraction = (φ : V♯ → Ω⁺) → ((y y' : V♯) → ⟨ φ y ⟩♯ → ⟨ φ y' ⟩♯ → y ≡ y')
           → isIrrefutable (Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯) → Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯

nr→extraction : NullResizing ℓ → Extraction
nr→extraction nr φ u nn = null→stableˢ W (nr W nW) nW nn
  where
  W : hProp (ℓ-suc ℓ)
  W = (Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯) , λ { (y , p) (y' , p') → Σ≡Prop (λ y → ⟨ φ y .fst ⟩isProp) (u y y' p p') }
  nW : isNull ℓ W
  nW = isSheaf→null W (isSheafΣnull isSheafV♯ (λ y → φ y .fst) (λ y → lowerNull (φ y .fst) (φ y .snd)))

-- E decides, in V♯, which of {∅} and ∅ a stable proposition selects, hence resizes it
extraction→sr : Extraction → StableResizing ℓ
extraction→sr ex A nA = ∈-small ∅ y₀ .fst
  , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ ∈-small ∅ y₀ .fst ⟩isProp
      (λ a → equivFun (∈-small ∅ y₀ .snd) (subst (∅ ∈ᵗ_) (sym (p₀ .fst .fst a)) ∅∈one))
      (λ q → nA A (λ na → ∅∉∅ (subst (∅ ∈ᵗ_) (p₀ .fst .snd na) (invEq (∈-small ∅ y₀ .snd) q))) (λ a → a))
  where
  dec : isIrrefutable (⟨ A ⟩ ⊎ (⟨ A ⟩ → ⊥₀))
  dec k = k (inr (λ a → k (inl a)))
  -- the selector: {∅} under A, ∅ under ¬A, and nothing else
  φ : V♯ → Ω⁺
  φ y = mk ((((⟨ A ⟩ → y ≡ one) × ((⟨ A ⟩ → ⊥₀) → y ≡ ∅)) × isIrrefutable ((y ≡ one) ⊎ (y ≡ ∅)))
           , isProp× (isProp× (isProp→ (trunc _ _)) (isProp→ (trunc _ _))) (isProp→ isProp⊥))
    λ nn → ( (λ a → stable (≈⁺ y one) λ np → nn λ w → np (w .fst .fst a))
           , (λ na → stable (≈⁺ y ∅) λ np → nn λ w → np (w .fst .snd na)) )
         , λ k → nn λ w → w .snd k
  ∅≢one : ∅ ≡ one → ⊥₀
  ∅≢one e = ∅∉∅ (subst (∅ ∈ᵗ_) (sym e) ∅∈one)
  unique : (y y' : V♯) → ⟨ φ y ⟩♯ → ⟨ φ y' ⟩♯ → y ≡ y'
  unique y y' p p' = stable (≈⁺ y y') λ ne → dec ((⊎-rec
    (λ a → ne (p .fst .fst a ∙ sym (p' .fst .fst a)))
    (λ na → ne (p .fst .snd na ∙ sym (p' .fst .snd na)))))
  exists : isIrrefutable (Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯)
  exists k = dec ((⊎-rec
    (λ a → k (one , ((λ _ → refl) , (λ na → ⊥₀-rec (na a))) , (λ k' → k' (inl refl))))
    (λ na → k (∅ , ((λ a → ⊥₀-rec (na a)) , (λ _ → refl)) , (λ k' → k' (inr refl))))))
  w₀ : Σ[ y ∶ V♯ ] ⟨ φ y ⟩♯
  w₀ = ex φ unique exists
  y₀ : V♯
  y₀ = w₀ .fst
  p₀ : ⟨ φ y₀ ⟩♯
  p₀ = w₀ .snd
