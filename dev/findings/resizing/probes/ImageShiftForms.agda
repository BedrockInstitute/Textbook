{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, ImageShift round): the equivalent and the sufficient forms of
-- ImageShift (probes/round5/Replacement.agda), on the present tree.
--   (I1) ImageShift ⟺ Replacement⁺: the Replacement schema on V♯ itself, in the stable
--        reading, with the INTERNAL hypothesis "¬¬-unique existence" (∃⁺ = ¬¬Σ) and the
--        internal conclusion ∃⁺ b; `schema` is the first-order instance R = ⟦φ⟧.
--   (I2) the DATA form of Replacement on V♯ (hypothesis isContr, as in the record field
--        FOL.ZFModel.Replacement) holds with no assumption.  So in the stable reading the
--        record field is strictly weaker than the schema, and the gap is exactly ImageShift.
--   (I3) RepShift ("¬¬ a representative function for a small family of V⁺ elements")
--        implies ImageShift; Description and DNS♯ imply RepShift.  The converse
--        ImageShift → RepShift is not proved (a set of representatives is not a function).
--   (I4) the bounded case is free from StableResizing: a family whose values all lie in
--        one η B collects, as data; hence Collection⁺ ∧ sr → ImageShift.  This is the exact
--        point where every attempt to derive ImageShift from sr and Ω♯r stops: a bound.
--   (I5) bookkeeping for the Kripke model of the report: under LEM ℓ every proposition one
--        level up is ℓ-null, so DNS♯ is the unrestricted shift and nr is propositional
--        resizing.  LEM appears only as a hypothesis of these two lemmas.
open import Base.Prelude
module ImageShiftForms {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; isIrrefutable; ⟨_⟩♯; ∥∥♯→¬¬; ∣_∣♯; stable→null; nullΠ; isSheafΣnull; isSheaf→null )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing using ( StableResizing; NullResizing; lowerNull )
open import Base.InternalClassical using ( LEM; LEM→isNull )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import FOL.Syntax using ( Formula )
import FOL.Semantics
open import V.Hierarchy {ℓ} using ( V♯; sett; glue; glue-β; _∈_; 𝒮̃ᵥ; elimProp; isSheafV♯ )
open import StableLogic {ℓ}
open import StableTruth {ℓ} using ( ∈⁺; 𝒮⁺; SetOf⁺; IsSetOf⁺; isPropIsSetOf⁺; ext⁺ )
open import ExtractionTransfer {ℓ} using ( Unique )
open import Completion {ℓ} using ( _⇔⁺_ )
open import Description {ℓ} using ( Description )
open import SheafifiedV {ℓ}
open import LSheafified {ℓ} using ( mem→ᵗ; ᵗ→mem; η-≡; predSeparation⁺ )
open import Replacement {ℓ} using ( ImageShift; DNS; module Family; module Collect )
open import ReplacementGap {ℓ} using ( DNS♯ )

open import Cubical.Foundations.HLevels using ( inhProp→isContr )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

∈ᵗ-prop : (x y : V♯) → isProp (x ∈ᵗ y)
∈ᵗ-prop x y = (x ∈ y) .fst .snd

≡→eq : {x y : V♯} → x ≡ y → ⟨ eqᵥ x y ⟩♯
≡→eq {x} p = subst (λ y → ⟨ eqᵥ x y ⟩♯) p (eq-refl x)

------------------------------------------------------------------------
-- the value relation of a member-indexed family of V⁺ elements, as a stable relation on V♯

module ValueRel (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) where
  R : V♯ → V♯ → Ω⁺
  R x y = ∀⁺ λ (m : x ∈ᵗ a₀) → η y ≈ᵥ u x m

  unique : (x : V♯) → x ∈ᵗ a₀ → Unique (R x)
  unique x m y y' r r' = η-≡ y y' (≈ᵥ→≡ {η y} {u x m} (r m) ∙ sym (≈ᵥ→≡ {η y'} {u x m} (r' m)))

  exists : (x : V♯) → x ∈ᵗ a₀ → ⟨ ∃⁺ (R x) ⟩♯
  exists x m k = η-cover (u x m) λ { (y , e) →
    k ∣ y , (λ m' → ≡→≈ᵥ {η y} {u x m'} (e ∙ cong (u x) (∈ᵗ-prop x a₀ m m'))) ∣₁ }

------------------------------------------------------------------------
-- (I1) ImageShift is the internal Replacement schema on V♯ in the stable reading

Replacement⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Replacement⁺ = (a : V♯) (R : V♯ → V♯ → Ω⁺)
  → ((x : V♯) → x ∈ᵗ a → Unique (R x))
  → ((x : V♯) → x ∈ᵗ a → ⟨ ∃⁺ (R x) ⟩♯)
  → ⟨ ∃⁺ (λ b → ∀⁺ λ y → memᵥ y b ⇔⁺ ∃⁺ λ x → memᵥ x a ∧⁺ R x y) ⟩♯

imageShift→replacement⁺ : ImageShift → Replacement⁺
imageShift→replacement⁺ sh a R unique exists k =
  sh a cls λ { (b , coll) → k ∣ b , (λ y → fw b y (coll y)) ∣₁ }
  where
  -- the class described by R x: the sets equal to every value
  c : (x : V♯) → V♯ → Ω⁺
  c x z = ∀⁺ λ y → R x y ⇒⁺ eqᵥ z y

  isc : (x : V♯) → x ∈ᵗ a → ⟨ IsClass (c x) ⟩♯
  isc x m k' = exists x m (rec₁ isProp⊥ λ { (y₀ , r) → k' ∣ y₀ , (λ y →
      (λ f → eq-sym y y₀ (f y₀ r))
    , (λ e y' r' → subst (λ v → ⟨ eqᵥ y v ⟩♯) (unique x m y₀ y' r r') (eq-sym y₀ y e))) ∣₁ })

  cls : (x : V♯) → x ∈ᵗ a → V⁺
  cls x m = c x , isc x m

  open Family a cls using ( Img; Collects )

  -- a representative of the described class is a value, and conversely
  rep→R : (x : V♯) (m : x ∈ᵗ a) (y : V♯) → ⟨ η y ≈ᵥ cls x m ⟩♯ → ⟨ R x y ⟩♯
  rep→R x m y e = stable (R x y) λ nr → exists x m (rec₁ isProp⊥ λ { (y' , r) →
    nr (subst (λ v → ⟨ R x v ⟩♯) (sym (eq→≡ (e y .fst (eq-refl y) y' r))) r) })

  R→rep : (x : V♯) (m : x ∈ᵗ a) (y : V♯) → ⟨ R x y ⟩♯ → ⟨ η y ≈ᵥ cls x m ⟩♯
  R→rep x m y r z =
      (λ e y' r' → subst (λ v → ⟨ eqᵥ z v ⟩♯) (unique x m y y' r r') (eq-sym y z e))
    , (λ f → eq-sym z y (f y r))

  fw : (b y : V♯) → memᵥ y b ≡ Img y → ⟨ memᵥ y b ⇔⁺ ∃⁺ (λ x → memᵥ x a ∧⁺ R x y) ⟩♯
  fw b y coll = (λ mb → to (subst ⟨_⟩♯ coll mb)) , (λ q → subst ⟨_⟩♯ (sym coll) (from q))
    where
    to : ⟨ Img y ⟩♯ → ⟨ ∃⁺ (λ x → memᵥ x a ∧⁺ R x y) ⟩♯
    to nn k' = nn (rec₁ isProp⊥ λ { (x , m , e) → k' ∣ x , ᵗ→mem x a m , rep→R x m y e ∣₁ })
    from : ⟨ ∃⁺ (λ x → memᵥ x a ∧⁺ R x y) ⟩♯ → ⟨ Img y ⟩♯
    from nn k' = nn (rec₁ isProp⊥ λ { (x , mm , r) →
      k' ∣ x , mem→ᵗ x a mm , R→rep x (mem→ᵗ x a mm) y r ∣₁ })

replacement⁺→imageShift : Replacement⁺ → ImageShift
replacement⁺→imageShift rep a₀ u k = rep a₀ R unique exists (rec₁ isProp⊥ λ { (b , sp) →
  k (b , λ y → Ω⁺≡ (to b y (sp y .fst)) (from b y (sp y .snd))) })
  where
  open Family a₀ u using ( Img; Collects )
  open ValueRel a₀ u
  to : (b y : V♯) → (⟨ memᵥ y b ⟩♯ → ⟨ ∃⁺ (λ x → memᵥ x a₀ ∧⁺ R x y) ⟩♯) → ⟨ memᵥ y b ⟩♯ → ⟨ Img y ⟩♯
  to b y f mb k' = f mb (rec₁ isProp⊥ λ { (x , mm , r) →
    k' ∣ x , mem→ᵗ x a₀ mm , r (mem→ᵗ x a₀ mm) ∣₁ })
  from : (b y : V♯) → (⟨ ∃⁺ (λ x → memᵥ x a₀ ∧⁺ R x y) ⟩♯ → ⟨ memᵥ y b ⟩♯) → ⟨ Img y ⟩♯ → ⟨ memᵥ y b ⟩♯
  from b y g nn = g λ k' → nn (rec₁ isProp⊥ λ { (x , m , e) →
    k' ∣ x , ᵗ→mem x a₀ m , (λ m' → subst (λ m → ⟨ η y ≈ᵥ u x m ⟩♯) (∈ᵗ-prop x a₀ m m') e) ∣₁ })

-- the first-order instance: R is the stable-reading satisfaction of a formula with two
-- free variables, exactly as in FOL.ZFModel.Replacement, but with the internal hypothesis
open FOL.Semantics 𝒮⁺ (stableTruth V♯) using ( module At )
open At V♯ id using ( _⊨_ )

schema : ImageShift → (a : V♯) (φ : Formula V♯ 2)
  → ((x : V♯) → x ∈ᵗ a → Unique (λ y → (y ∷ x ∷ []) ⊨ φ))
  → ((x : V♯) → x ∈ᵗ a → ⟨ ∃⁺ (λ y → (y ∷ x ∷ []) ⊨ φ) ⟩♯)
  → ⟨ ∃⁺ (λ b → ∀⁺ λ y → memᵥ y b ⇔⁺ ∃⁺ λ x → memᵥ x a ∧⁺ ((y ∷ x ∷ []) ⊨ φ)) ⟩♯
schema sh a φ = imageShift→replacement⁺ sh a (λ x y → (y ∷ x ∷ []) ⊨ φ)

------------------------------------------------------------------------
-- (I2) the data form of Replacement on V♯ is free

isPropSetOf⁺ : (Q : V♯ → Ω⁺) → isProp (SetOf⁺ Q)
isPropSetOf⁺ Q (b , sp) (b' , sp') = Σ≡Prop (isPropIsSetOf⁺ Q) (ext⁺ λ x → sp x ∙ sym (sp' x))

-- identity of stable truth values is stable, hence null
nullΩ⁺≡ : (A B : Ω⁺) → isNull ℓ ((A ≡ B) , isSetΩ⁺ A B)
nullΩ⁺≡ A B = stable→null ℓ ((A ≡ B) , isSetΩ⁺ A B) λ nn → Ω⁺≡
  (λ a → stable B λ nb → nn λ e → nb (subst (λ (T : Ω⁺) → ⟨ T ⟩♯) e a))
  (λ b → stable A λ na → nn λ e → na (subst (λ (T : Ω⁺) → ⟨ T ⟩♯) (sym e) b))

-- "there is a set of Q" is ℓ-null: V♯ glues and the specification is a Π of stable identities
nullSetOf⁺ : (Q : V♯ → Ω⁺) → isNull ℓ (SetOf⁺ Q , isPropSetOf⁺ Q)
nullSetOf⁺ Q = isSheaf→null (SetOf⁺ Q , isPropSetOf⁺ Q) (isSheafΣnull isSheafV♯ (λ b → IsSetOf⁺ Q b , isPropIsSetOf⁺ Q b)
  λ b → nullΠ ℓ (λ x → (∈⁺ x b ≡ Q x) , isSetΩ⁺ _ _) (λ x → nullΩ⁺≡ (∈⁺ x b) (Q x)))

dataReplacement⁺ : (a : V♯) (R : V♯ → V♯ → Ω⁺)
  → ((x : V♯) → x ∈ᵗ a → isContr (Σ[ y ∶ V♯ ] ⟨ R x y ⟩♯))
  → isContr (SetOf⁺ (λ y → ∃⁺ λ x → ∈⁺ x a ∧⁺ R x y))
dataReplacement⁺ a R fun = inhProp→isContr (go a R fun) (isPropSetOf⁺ (Q a R))
  where
  Q : V♯ → (V♯ → V♯ → Ω⁺) → V♯ → Ω⁺
  Q a R y = ∃⁺ λ x → ∈⁺ x a ∧⁺ R x y
  Z : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Z a = (R : V♯ → V♯ → Ω⁺) → ((x : V♯) → x ∈ᵗ a → isContr (Σ[ y ∶ V♯ ] ⟨ R x y ⟩♯)) → SetOf⁺ (Q a R)
  go : (a : V♯) → Z a
  go = elimProp (λ a → isPropΠ2 λ R _ → isPropSetOf⁺ (Q a R)) st gl
    where
    st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix)
    st X ix _ R fun = image , spec
      where
      value : X → V♯
      value i = fun (ix i) ∣ i , refl ∣♯ .fst .fst
      value-R : (i : X) → ⟨ R (ix i) (value i) ⟩♯
      value-R i = fun (ix i) ∣ i , refl ∣♯ .fst .snd
      image : V♯
      image = sett X value
      spec : IsSetOf⁺ (λ y → ∃⁺ λ x → ∈⁺ x (sett X ix) ∧⁺ R x y) image
      spec y = Ω⁺≡ to from
        where
        to : y ∈ᵗ image → ⟨ ∃⁺ (λ x → ∈⁺ x (sett X ix) ∧⁺ R x y) ⟩♯
        to m k = ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (i , p) →
          k ∣ ix i , ∣ i , refl ∣♯ , subst (λ v → ⟨ R (ix i) v ⟩♯) p (value-R i) ∣₁ })
        from : ⟨ ∃⁺ (λ x → ∈⁺ x (sett X ix) ∧⁺ R x y) ⟩♯ → y ∈ᵗ image
        from q = stable (∈⁺ y image) λ k → q (rec₁ isProp⊥ λ { (x , m , r) →
          ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (i , p) →
            k ∣ i , cong fst (fun (ix i) ∣ i , refl ∣♯ .snd (y , subst (λ v → ⟨ R v y ⟩♯) (sym p) r)) ∣♯ }) })
    gl : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯) → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)
    gl P d h ih R fun = nullSetOf⁺ _ P d λ p →
      subst (λ a → SetOf⁺ (λ y → ∃⁺ λ x → ∈⁺ x a ∧⁺ R x y)) (sym (glue-β P d h p))
        (ih p R λ x m → fun x (subst (x ∈ᵗ_) (sym (glue-β P d h p)) m))

------------------------------------------------------------------------
-- (I3) representative shift: ¬¬ a representative FUNCTION for a small family

RepShift : Type (ℓ-suc (ℓ-suc ℓ))
RepShift = (X : Type ℓ) (v : X → V⁺) → (((i : X) → Σ[ y ∶ V♯ ] (η y ≡ v i)) → ⊥₀) → ⊥₀

private
  Z′ : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Z′ a₀ = (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → ((Σ[ b ∶ V♯ ] Family.Collects a₀ u b) → ⊥₀) → ⊥₀

  isPropZ′ : (a₀ : V♯) → isProp (Z′ a₀)
  isPropZ′ a₀ = isPropΠ2 λ _ _ → isProp⊥

  glueCase′ : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯) → ((p : ⟨ P ⟩) → Z′ (h p)) → Z′ (glue P d h)
  glueCase′ P d h ih u k = d λ p → subst Z′ (sym (glue-β P d h p)) (ih p) u k

repShift→imageShift : RepShift → ImageShift
repShift→imageShift rs = elimProp {Z = Z′} isPropZ′ st glueCase′
  where
  st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z′ (ix x)) → Z′ (sett X ix)
  st X ix _ u k = rs X (λ i → u (ix i) ∣ i , refl ∣♯) λ r →
    k (Collect.b X ix u r , Collect.collects X ix u r)

description→repShift : Description → RepShift
description→repShift d X v k = k λ i → η-surj (v i)
  where open UnderDescription d using ( η-surj )

dns♯→repShift : DNS♯ → RepShift
dns♯→repShift dns X v k = dns X P nP irr λ r → k λ i → r i .fst , ≈ᵥ→≡ {η (r i .fst)} {v i} (r i .snd)
  where
  P : X → hProp (ℓ-suc ℓ)
  P i = (Σ[ y ∶ V♯ ] ⟨ η y ≈ᵥ v i ⟩♯)
      , λ { (y , e) (y' , e') → Σ≡Prop (λ y → isPropΩ⁺ (η y ≈ᵥ v i))
          (η-≡ y y' (≈ᵥ→≡ {η y} {v i} e ∙ sym (≈ᵥ→≡ {η y'} {v i} e'))) }
  nP : (i : X) → isNull ℓ (P i)
  nP i = isSheaf→null (P i) (isSheafΣnull isSheafV♯ (λ y → (η y ≈ᵥ v i) .fst)
    λ y → lowerNull ((η y ≈ᵥ v i) .fst) ((η y ≈ᵥ v i) .snd))
  irr : (i : X) → ⟨ ¬ ¬ P i ⟩
  irr i k' = η-cover (v i) λ { (y , e) → k' (y , ≡→≈ᵥ {η y} {v i} e) }

------------------------------------------------------------------------
-- (I4) the bounded case from StableResizing alone: separation inside the bound

module Bounded (sr : StableResizing ℓ) (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺)
  (B : V♯) (bd : (x : V♯) (m : x ∈ᵗ a₀) → ⟨ u x m ∈ᵥ η B ⟩♯) where
  open Family a₀ u using ( Img; Collects )

  opaque
    unfolding memᵥ
    b : V♯
    b = predSeparation⁺ sr B Img .fst .fst
    b-spec : (y : V♯) → memᵥ y b ≡ (memᵥ y B ∧⁺ Img y)
    b-spec = predSeparation⁺ sr B Img .fst .snd

  inB : (y : V♯) → ⟨ Img y ⟩♯ → ⟨ memᵥ y B ⟩♯
  inB y q = stable (memᵥ y B) λ k → q (rec₁ isProp⊥ λ { (x , m , e) →
    k (subst ⟨_⟩♯ (η-mem y B) (subst (λ v → ⟨ v ∈ᵥ η B ⟩♯) (sym (≈ᵥ→≡ {η y} {u x m} e)) (bd x m))) })

  collects : Collects b
  collects y = b-spec y ∙ Ω⁺≡ (λ h → h .snd) (λ q → inB y q , q)

boundedShift : StableResizing ℓ → (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺)
  → Σ[ B ∶ V♯ ] ((x : V♯) (m : x ∈ᵗ a₀) → ⟨ u x m ∈ᵥ η B ⟩♯)
  → Σ[ b ∶ V♯ ] Family.Collects a₀ u b
boundedShift sr a₀ u (B , bd) = Bounded.b sr a₀ u B bd , Bounded.collects sr a₀ u B bd

-- ¬¬-Collection on V♯ in the stable reading (no uniqueness) gives ImageShift under sr
Collection⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Collection⁺ = (a : V♯) (R : V♯ → V♯ → Ω⁺)
  → ((x : V♯) → x ∈ᵗ a → ⟨ ∃⁺ (R x) ⟩♯)
  → ⟨ ∃⁺ (λ B → ∀⁺ λ x → memᵥ x a ⇒⁺ ∃⁺ λ y → memᵥ y B ∧⁺ R x y) ⟩♯

collection→imageShift : StableResizing ℓ → Collection⁺ → ImageShift
collection→imageShift sr col a₀ u k = col a₀ R exists (rec₁ isProp⊥ λ { (B , bdd) →
  k (boundedShift sr a₀ u (B , bd B bdd)) })
  where
  open ValueRel a₀ u
  bd : (B : V♯) → ((x : V♯) → ⟨ memᵥ x a₀ ⟩♯ → ⟨ ∃⁺ (λ y → memᵥ y B ∧⁺ R x y) ⟩♯)
     → (x : V♯) (m : x ∈ᵗ a₀) → ⟨ u x m ∈ᵥ η B ⟩♯
  bd B bdd x m = stable (u x m ∈ᵥ η B) λ k' → bdd x (ᵗ→mem x a₀ m) (rec₁ isProp⊥ λ { (y , mB , r) →
    k' (subst (λ v → ⟨ v ∈ᵥ η B ⟩♯) (≈ᵥ→≡ {η y} {u x m} (r m)) (subst ⟨_⟩♯ (sym (η-mem y B)) mB)) })

------------------------------------------------------------------------
-- (I5) under excluded middle for the SMALL propositions, nullness one level up is vacuous

module SmallLEM (em : LEM ℓ) where
  allNull : (A : hProp (ℓ-suc ℓ)) → isNull ℓ A
  allNull = LEM→isNull em

  -- DNS♯ is the unrestricted shift of round 5, and NullResizing is propositional resizing
  dns♯→dns : DNS♯ → DNS
  dns♯→dns dns X P = dns X P (λ x → allNull (P x))

  nr→propResizing : NullResizing ℓ → (A : hProp (ℓ-suc ℓ)) → hasSize ℓ A
  nr→propResizing nr A = nr A (allNull A)
