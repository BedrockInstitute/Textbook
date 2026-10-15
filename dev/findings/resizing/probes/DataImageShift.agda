{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, F3 round): does ImageShift give Description?  The exact shape of
-- the question, and its side results.
--   (F3a) IrrefutableResizing (every irrefutable proposition one level up has a small
--         copy) is propositional resizing: A ⊎ ¬A is an irrefutable proposition, and A is
--         the fibre of "is inl" over its small copy (`irrefutableResizing→propResizing`).
--         Hence it implies nr and Description (`irrefutableResizing→nr`,
--         `irrefutableResizing→description`); the direct argument, transporting the
--         ℓ-sheaf property of V♯ along the small copy, is `irrefutableResizing→description′`.
--   (F3b) DataImageShift, the data form of ImageShift (a collecting set as data for every
--         member-indexed family), is EQUIVALENT to Description, with no size atom
--         (`description⟺dataImageShift`): Description → DataImageShift (η is surjective as
--         data), DataImageShift → sr (the singleton {∅ or {∅}} decides a stable
--         proposition through ∈-small), and DataImageShift → Description (the unique
--         member of a singleton is extracted by bounded extraction).  ImageShift is the
--         pointwise ¬¬ of DataImageShift (`imageShift≡`, by refl) and the collecting
--         proposition Coll a₀ u is an ℓ-null proposition (`nullColl`), so F3 asks exactly
--         whether the irrefutable ℓ-null propositions Coll a₀ u are stable.
--   (F3c) bounded extraction from sr alone (`boundedExtraction`, module `BoundedE`): a
--         ¬¬-unique member of a given set satisfying a stable predicate exists as data
--         (small copies of the predicate on the index type, then gluing of V♯ along the
--         small irrefutable truncation).  The general form of ImageShiftForms I4.
--   (F3d) under sr, ImageShift is equivalent to the member-indexed representative shift
--         RepShiftᵐ (¬¬ a representative FUNCTION on the members of a₀):
--         `imageShift→repShiftᵐ` (needs sr, by F3c inside the collecting set) and
--         `repShiftᵐ→imageShift` (no assumption).  The form over an arbitrary small index
--         type is not settled here.
--   (F3e) the one-member family gives nothing: ImageShift at {∅} holds with no assumption
--         (`imageShiftOne`), and the ¬¬-form of every Description instance is free
--         (`description-irrefutable`).
open import Base.Prelude
module DataImageShift {ℓ : Level} where

-- The logic on hProp that Base.Prelude exported before wave L1 (2026-10-15),
-- imported here so that this probe keeps its original statements.
open import Cubical.HITs.PropositionalTruncation
  using ( ∥_∥₁; ∣_∣₁; squash₁ ) renaming ( rec to rec₁; map to map₁ )
open import Cubical.Functions.Logic
  using ( ∥_∥ₚ; ⊤; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
  renaming ( _⇒_ to infixr 10 _⇒_; ¬_ to infix 13 ¬_; _⊓_ to infixr 12 _∧_; _⊔_ to infixr 12 _∨_ )
open import Cubical.Foundations.HLevels using ( isSetHProp; inhProp→isContr; Π-contractDom )

⊥ : ∀ {ℓ} → hProp ℓ
⊥ = ⊥* , isProp⊥*


open import Base.DoubleNegationSheaf
  using ( isNull; isIrrefutable; isSheaf; ⟨_⟩♯; ∥∥♯→¬¬; ∣_∣♯; isSheafΣnull; isSheaf→null
        ; null¬; nullΠ; null×; null→; null⊤ )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing using ( StableResizing; NullResizing; lowerNull )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sett; glue; glue-β; _∈_; 𝒮̃ᵥ; elimProp; elimNull; isSheafV♯; ∈-small )
open import StableLogic {ℓ}
open import StableTruth {ℓ} using ( ∅; one; ∅∈one; ∅∉∅ )
open import Description {ℓ}
  using ( Description; isSetV♯; stableV♯; description→sheaf⁺; sheaf⁺→description; nr→description )
open import ExtractionTransfer {ℓ} using ( Sheaf⁺ )
open import SheafifiedV {ℓ}
open import LSheafified {ℓ} using ( mem→ᵗ; ᵗ→mem; η-≡ )
open import Replacement {ℓ} using ( ImageShift; module Family; module Collect; ∈ᵗ-prop )
open import ImageShiftForms {ℓ} using ( nullΩ⁺≡; ≡→eq )
open import AtomMap {ℓ} using ( IrrefutableResizing; PropResizing )

open import Cubical.Foundations.Equiv using ( isEquiv; propBiimpl→Equiv; retEq )
import Cubical.HITs.PropositionalTruncation as PT
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- (F3a) IrrefutableResizing is propositional resizing

module Decision (A : hProp (ℓ-suc ℓ)) where
  D : hProp (ℓ-suc ℓ)
  D = (⟨ A ⟩ ⊎ ⟨ ¬ A ⟩) , isPropD
    where
    isPropD : isProp (⟨ A ⟩ ⊎ ⟨ ¬ A ⟩)
    isPropD (inl a) (inl a') = cong inl (⟨ A ⟩isProp a a')
    isPropD (inl a) (inr na) = ⊥₀-rec (na a)
    isPropD (inr na) (inl a) = ⊥₀-rec (na a)
    isPropD (inr na) (inr na') = cong inr (⟨ ¬ A ⟩isProp na na')

  irrD : isIrrefutable ⟨ D ⟩
  irrD k = k (inr λ a → k (inl a))

  isInl : ⟨ A ⟩ ⊎ ⟨ ¬ A ⟩ → hProp ℓ
  isInl (inl _) = ⊤
  isInl (inr _) = ⊥

  fromInl : (d : ⟨ A ⟩ ⊎ ⟨ ¬ A ⟩) → ⟨ isInl d ⟩ → ⟨ A ⟩
  fromInl (inl a) _ = a
  fromInl (inr _) b = ⊥*-rec b

irrefutableResizing→propResizing : IrrefutableResizing → PropResizing
irrefutableResizing→propResizing ir A =
  Q' , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ Q' ⟩isProp to from
  where
  open Decision A
  c = ir D irrD
  Q = c .fst
  e = c .snd
  Q' : hProp ℓ
  Q' = (Σ[ q ∶ ⟨ Q ⟩ ] ⟨ isInl (invEq e q) ⟩) , isPropΣ ⟨ Q ⟩isProp (λ q → ⟨ isInl (invEq e q) ⟩isProp)
  to : ⟨ A ⟩ → ⟨ Q' ⟩
  to a = equivFun e (inl a) , subst (λ d → ⟨ isInl d ⟩) (sym (retEq e (inl a))) tt*
  from : ⟨ Q' ⟩ → ⟨ A ⟩
  from (q , h) = fromInl (invEq e q) h

irrefutableResizing→nr : IrrefutableResizing → NullResizing ℓ
irrefutableResizing→nr ir A _ = irrefutableResizing→propResizing ir A

irrefutableResizing→description : IrrefutableResizing → Description
irrefutableResizing→description ir = nr→description (irrefutableResizing→nr ir)

-- the direct argument: transport the level-ℓ sheaf property along the copy
irrefutableResizing→description′ : IrrefutableResizing → Description
irrefutableResizing→description′ ir P d = isoToEquiv (iso (λ y _ → y) back sec ret) .snd
  where
  c = ir P d
  Q = c .fst
  e = c .snd
  dQ : isIrrefutable ⟨ Q ⟩
  dQ k = d λ p → k (equivFun e p)
  back : (⟨ P ⟩ → V♯) → V♯
  back h = glue Q dQ (λ q → h (invEq e q))
  sec : (h : ⟨ P ⟩ → V♯) → (λ _ → back h) ≡ h
  sec h = funExt λ p → glue-β Q dQ (λ q → h (invEq e q)) (equivFun e p) ∙ cong h (retEq e p)
  ret : (y : V♯) → back (λ _ → y) ≡ y
  ret y = stableV♯ _ y λ k → dQ λ q → k (glue-β Q dQ (λ _ → y) q)

------------------------------------------------------------------------
-- (F3b) the collecting proposition and the data form of ImageShift

Coll : (a₀ : V♯) → ((x : V♯) → x ∈ᵗ a₀ → V⁺) → Type (ℓ-suc (ℓ-suc ℓ))
Coll a₀ u = Σ[ b ∶ V♯ ] Family.Collects a₀ u b

isPropColl : (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → isProp (Coll a₀ u)
isPropColl a₀ u (b , c) (b' , c') =
  Σ≡Prop (λ b → isPropΠ λ y → isSetΩ⁺ _ _) (extᵥ λ y → c y ∙ sym (c' y))

-- the collecting proposition is ℓ-null: V♯ glues and the specification is stable
nullColl : (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → isNull ℓ (Coll a₀ u , isPropColl a₀ u)
nullColl a₀ u = isSheaf→null (Coll a₀ u , isPropColl a₀ u)
  (isSheafΣnull isSheafV♯ (λ b → Family.Collects a₀ u b , isPropΠ λ y → isSetΩ⁺ _ _)
    λ b → nullΠ ℓ (λ y → (memᵥ y b ≡ Family.Img a₀ u y) , isSetΩ⁺ _ _)
                  (λ y → nullΩ⁺≡ (memᵥ y b) (Family.Img a₀ u y)))

DataImageShift : Type (ℓ-suc (ℓ-suc ℓ))
DataImageShift = (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → Coll a₀ u

-- ImageShift is, by definition, the pointwise double negation of DataImageShift
imageShift≡ : ImageShift ≡ ((a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → ⟨ ¬ ¬ (Coll a₀ u , isPropColl a₀ u) ⟩)
imageShift≡ = refl

dataImageShift→imageShift : DataImageShift → ImageShift
dataImageShift→imageShift ds a₀ u k = k (ds a₀ u)

private
  Z : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Z a₀ = (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → Coll a₀ u

  isPropZ : (a₀ : V♯) → isProp (Z a₀)
  isPropZ a₀ = isPropΠ (isPropColl a₀)

  glueCase : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯) → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)
  glueCase P d h ih u = nullColl (glue P d h) u P d λ p → subst Z (sym (glue-β P d h p)) (ih p) u

description→dataImageShift : Description → DataImageShift
description→dataImageShift d = elimProp {Z = Z} isPropZ st glueCase
  where
  open UnderDescription d using ( η-surj )
  st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix)
  st X ix _ u = Collect.b X ix u r , Collect.collects X ix u r
    where r = λ i → η-surj (u (ix i) ∣ i , refl ∣♯)

-- a V⁺ element that is one of two sets according to a stable proposition
module Selector (A : Ω⁺) where
  ∅≢one : ∅ ≡ one → ⊥₀
  ∅≢one e = ∅∉∅ (subst (∅ ∈ᵗ_) (sym e) ∅∈one)

  c : V♯ → Ω⁺
  c z = (A ⇒⁺ eqᵥ one z) ∧⁺ (¬⁺ (A .fst) ⇒⁺ eqᵥ ∅ z)

  dec : ⟨ ¬ ¬ (A .fst ∨ ¬ (A .fst)) ⟩
  dec k = k ∣ inr (λ a → k ∣ inl a ∣₁) ∣₁

  isc : ⟨ IsClass c ⟩♯
  isc k = dec (rec₁ isProp⊥ (⊎-rec
    (λ a → k (one , (λ z → (λ f → f .fst a) , (λ e → (λ _ → e) , (λ na → ⊥₀-rec (na a))))))
    (λ na → k (∅ , (λ z → (λ f → f .snd na) , (λ e → (λ a → ⊥₀-rec (na a)) , (λ _ → e)))))))

  v : V⁺
  v = c , isc

  -- the representatives of v: one under A, ∅ under ¬A
  rep→A : (y : V♯) → ⟨ η y ≈ᵥ v ⟩♯ → ⟨ eqᵥ y one ⟩♯ → ⟨ A ⟩♯
  rep→A y r e = stable A λ na → ∅≢one (eq→≡ {∅} {one} (eq-trans ∅ y one (r y .fst (eq-refl y) .snd na) e))

  A→rep : ⟨ A ⟩♯ → ⟨ η one ≈ᵥ v ⟩♯
  A→rep a z = (λ e → (λ _ → e) , (λ na → ⊥₀-rec (na a))) , (λ f → f .fst a)

-- DataImageShift decides every stable proposition through the small membership of V♯
dataImageShift→sr : DataImageShift → StableResizing ℓ
dataImageShift→sr ds A nA = ∈-small one b .fst
  , propBiimpl→Equiv ⟨ A ⟩isProp ⟨ ∈-small one b .fst ⟩isProp
      (λ a → equivFun (∈-small one b .snd) (mem→ᵗ one b (subst ⟨_⟩♯ (sym (coll one)) (inImg a))))
      (λ q → fromImg (subst ⟨_⟩♯ (coll one) (ᵗ→mem one b (invEq (∈-small one b .snd) q))))
  where
  open Selector (A , nA)
  u : (x : V♯) → x ∈ᵗ one → V⁺
  u _ _ = v
  open Family one u using ( Img )
  b = ds one u .fst
  coll = ds one u .snd
  inImg : ⟨ A ⟩ → ⟨ Img one ⟩♯
  inImg a k = k (∅ , ∅∈one , A→rep a)
  fromImg : ⟨ Img one ⟩♯ → ⟨ A ⟩
  fromImg q = stable (A , nA) λ na → q (λ { (x , m , r) → na (rep→A one r (eq-refl one)) })

------------------------------------------------------------------------
-- (F3c) bounded extraction from StableResizing alone

module BoundedE (sr : StableResizing ℓ) (P : V♯ → Ω⁺)
  (unique : (y y' : V♯) → ⟨ P y ⟩♯ → ⟨ P y' ⟩♯ → y ≡ y') where

  -- the solutions inside a set
  Sol : V♯ → hProp (ℓ-suc ℓ)
  Sol b = (Σ[ y ∶ V♯ ] ⟨ (y ∈ b) .fst ∧ P y .fst ⟩) , isPropSol
    where
    isPropSol : isProp (Σ[ y ∶ V♯ ] ⟨ (y ∈ b) .fst ∧ P y .fst ⟩)
    isPropSol (y , m , p) (y' , m' , p') =
      Σ≡Prop (λ y → ⟨ (y ∈ b) .fst ∧ P y .fst ⟩isProp) (unique y y' p p')

  nullSol : (b : V♯) → isNull ℓ (Sol b)
  nullSol b = isSheaf→null (Sol b) (isSheafΣnull isSheafV♯ (λ y → (y ∈ b) .fst ∧ P y .fst)
    λ y → null× ℓ ((y ∈ b) .fst) (P y .fst) ((y ∈ b) .snd) (lowerNull (P y .fst) (P y .snd)))

  private
    Zb : V♯ → hProp (ℓ-suc ℓ)
    Zb b = (¬ ¬ Sol b) ⇒ Sol b

    nullZb : (b : V♯) → isNull ℓ (Zb b)
    nullZb b = null→ ℓ ⟨ ¬ ¬ Sol b ⟩ (Sol b) (nullSol b)

    -- a presented set: small copies of P on the index type, then gluing along the
    -- small irrefutable truncation of the solutions
    settCase : (X : Type ℓ) (ix : X → V♯) → ((x : X) → ⟨ Zb (ix x) ⟩) → ⟨ Zb (sett X ix) ⟩
    settCase X ix _ nn = y₀ , m₀ , p₀
      where
      sz : (i : X) → hasSize ℓ (P (ix i) .fst)
      sz i = sr (P (ix i) .fst) (P (ix i) .snd)
      Q₀ : X → hProp ℓ
      Q₀ i = sz i .fst
      T : hProp ℓ
      T = ∥ Σ[ i ∶ X ] ⟨ Q₀ i ⟩ ∥ₚ
      irrT : isIrrefutable ⟨ T ⟩
      irrT k = nn λ { (y , m , p) → ∥∥♯→¬¬ m (λ { (i , e) →
        k ∣ i , equivFun (sz i .snd) (subst (λ y → ⟨ P y ⟩♯) (sym e) p) ∣₁ }) }
      f : (Σ[ i ∶ X ] ⟨ Q₀ i ⟩) → V♯
      f (i , _) = ix i
      kf : (s t : Σ[ i ∶ X ] ⟨ Q₀ i ⟩) → f s ≡ f t
      kf (i , q) (i' , q') = unique (ix i) (ix i') (invEq (sz i .snd) q) (invEq (sz i' .snd) q')
      h : ⟨ T ⟩ → V♯
      h = PT.rec→Set isSetV♯ f kf
      y₀ : V♯
      y₀ = glue T irrT h
      m₀ : y₀ ∈ᵗ sett X ix
      m₀ = (y₀ ∈ sett X ix) .snd T irrT λ t →
        PT.elim (λ t → (y₀ ∈ sett X ix) .fst .snd)
          (λ { (i , q) → ∣ i , sym (glue-β T irrT h ∣ i , q ∣₁) ∣♯ }) t
      p₀ : ⟨ P y₀ ⟩♯
      p₀ = lowerNull (P y₀ .fst) (P y₀ .snd) T irrT λ t →
        PT.elim (λ t → isPropΩ⁺ (P y₀))
          (λ { (i , q) → subst (λ y → ⟨ P y ⟩♯) (sym (glue-β T irrT h ∣ i , q ∣₁)) (invEq (sz i .snd) q) }) t

  boundedE : (b : V♯) → ⟨ ¬ ¬ Sol b ⟩ → ⟨ Sol b ⟩
  boundedE = elimNull Zb nullZb settCase

boundedExtraction : StableResizing ℓ → (P : V♯ → Ω⁺) → ((y y' : V♯) → ⟨ P y ⟩♯ → ⟨ P y' ⟩♯ → y ≡ y')
  → (b : V♯) → (((Σ[ y ∶ V♯ ] ((y ∈ᵗ b) × ⟨ P y ⟩♯)) → ⊥₀) → ⊥₀)
  → Σ[ y ∶ V♯ ] ((y ∈ᵗ b) × ⟨ P y ⟩♯)
boundedExtraction sr P unique b nn = BoundedE.boundedE sr P unique b nn

------------------------------------------------------------------------
-- (F3b, continued) DataImageShift gives Description: the member of a singleton

dataImageShift→description : DataImageShift → Description
dataImageShift→description ds = sheaf⁺→description sh
  where
  sr : StableResizing ℓ
  sr = dataImageShift→sr ds
  sh : Sheaf⁺ V♯
  sh P d h = x , fix
    where
    -- the ¬¬-singleton of the described set
    c : V♯ → Ω⁺
    c z = ∀⁺ λ (p : ⟨ P ⟩) → eqᵥ (h p) z
    isc : ⟨ IsClass c ⟩♯
    isc k = d λ p → k (h p , (λ z → (λ f → f p) , (λ e p' → subst (λ q → ⟨ eqᵥ (h q) z ⟩♯) (⟨ P ⟩isProp p p') e)))
    u : (x : V♯) → x ∈ᵗ one → V⁺
    u _ _ = c , isc
    open Family one u using ( Img )
    b = ds one u .fst
    coll = ds one u .snd
    -- every member of b is, under p, the set h p
    mem→h : (y : V♯) → y ∈ᵗ b → (p : ⟨ P ⟩) → y ≡ h p
    mem→h y m p = stableV♯ y (h p) λ k → subst ⟨_⟩♯ (coll y) (ᵗ→mem y b m) (λ { (x , _ , r) →
      k (sym (eq→≡ {h p} {y} (r y .fst (eq-refl y) p))) })
    unique : (y y' : V♯) → ⟨ memᵥ y b ⟩♯ → ⟨ memᵥ y' b ⟩♯ → y ≡ y'
    unique y y' m m' = stableV♯ y y' λ k → d λ p →
      k (mem→h y (mem→ᵗ y b m) p ∙ sym (mem→h y' (mem→ᵗ y' b m') p))
    exists : ((Σ[ y ∶ V♯ ] ((y ∈ᵗ b) × ⟨ memᵥ y b ⟩♯)) → ⊥₀) → ⊥₀
    exists k = d λ p → k (h p , m p , ᵗ→mem (h p) b (m p))
      where
      m : (p : ⟨ P ⟩) → h p ∈ᵗ b
      m p = mem→ᵗ (h p) b (subst ⟨_⟩♯ (sym (coll (h p))) λ k' →
        k' (∅ , ∅∈one , (λ z → (λ e p' → subst (λ q → ⟨ eqᵥ (h q) z ⟩♯) (⟨ P ⟩isProp p p') e) , (λ f → f p))))
    w = boundedExtraction sr (λ y → memᵥ y b) unique b exists
    x : V♯
    x = w .fst
    fix : (p : ⟨ P ⟩) → x ≡ h p
    fix = mem→h x (w .snd .fst)

-- the equivalence, with no size atom
description⟺dataImageShift : (Description → DataImageShift) × (DataImageShift → Description)
description⟺dataImageShift = description→dataImageShift , dataImageShift→description

------------------------------------------------------------------------
-- (F3d) under sr, ImageShift is the member-indexed representative shift

RepShiftᵐ : Type (ℓ-suc (ℓ-suc ℓ))
RepShiftᵐ = (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺)
  → ((((x : V♯) (m : x ∈ᵗ a₀) → Σ[ y ∶ V♯ ] (η y ≡ u x m)) → ⊥₀) → ⊥₀)

imageShift→repShiftᵐ : StableResizing ℓ → ImageShift → RepShiftᵐ
imageShift→repShiftᵐ sr sh a₀ u k = sh a₀ u λ { (b , coll) → k λ x m → rep b coll x m }
  where
  open Family a₀ u using ( Img )
  rep : (b : V♯) → Family.Collects a₀ u b → (x : V♯) (m : x ∈ᵗ a₀) → Σ[ y ∶ V♯ ] (η y ≡ u x m)
  rep b coll x m = w .fst , ≈ᵥ→≡ {η (w .fst)} {u x m} (w .snd .snd)
    where
    R : V♯ → Ω⁺
    R y = η y ≈ᵥ u x m
    unique : (y y' : V♯) → ⟨ R y ⟩♯ → ⟨ R y' ⟩♯ → y ≡ y'
    unique y y' r r' = η-≡ y y' (≈ᵥ→≡ {η y} {u x m} r ∙ sym (≈ᵥ→≡ {η y'} {u x m} r'))
    exists : ((Σ[ y ∶ V♯ ] ((y ∈ᵗ b) × ⟨ R y ⟩♯)) → ⊥₀) → ⊥₀
    exists k' = η-cover (u x m) λ { (y , e) →
      k' (y , mem→ᵗ y b (subst ⟨_⟩♯ (sym (coll y)) λ k'' → k'' (x , m , ≡→≈ᵥ {η y} {u x m} e))
            , ≡→≈ᵥ {η y} {u x m} e) }
    w = boundedExtraction sr R unique b exists

private
  Z′ : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Z′ a₀ = (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → ((Σ[ b ∶ V♯ ] Family.Collects a₀ u b) → ⊥₀) → ⊥₀

  isPropZ′ : (a₀ : V♯) → isProp (Z′ a₀)
  isPropZ′ a₀ = isPropΠ2 λ _ _ → isProp⊥

  glueCase′ : (P : hProp ℓ) (d : isIrrefutable ⟨ P ⟩) (h : ⟨ P ⟩ → V♯) → ((p : ⟨ P ⟩) → Z′ (h p)) → Z′ (glue P d h)
  glueCase′ P d h ih u k = d λ p → subst Z′ (sym (glue-β P d h p)) (ih p) u k

repShiftᵐ→imageShift : RepShiftᵐ → ImageShift
repShiftᵐ→imageShift rs = elimProp {Z = Z′} isPropZ′ st glueCase′
  where
  st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z′ (ix x)) → Z′ (sett X ix)
  st X ix _ u k = rs (sett X ix) u λ r →
    k (Collect.b X ix u (λ i → r (ix i) ∣ i , refl ∣♯) , Collect.collects X ix u (λ i → r (ix i) ∣ i , refl ∣♯))

------------------------------------------------------------------------
-- (F3e) the one-member family gives nothing

-- the ¬¬-form of every Description instance holds with no assumption
description-irrefutable : (P : hProp (ℓ-suc ℓ)) → isIrrefutable ⟨ P ⟩ → (h : ⟨ P ⟩ → V♯)
  → ((Σ[ x ∶ V♯ ] ((p : ⟨ P ⟩) → x ≡ h p)) → ⊥₀) → ⊥₀
description-irrefutable P d h k = d λ p → k (h p , λ p' → cong h (⟨ P ⟩isProp p p'))

-- ImageShift at the one-member set {∅} holds with no assumption
imageShiftOne : (u : (x : V♯) → x ∈ᵗ one → V⁺) → ((Σ[ b ∶ V♯ ] Family.Collects one u b) → ⊥₀) → ⊥₀
imageShiftOne u k = η-cover (u ∅ ∅∈one) λ { (y , e) → k (b y , coll y e) }
  where
  open Family one u using ( Img; u-eq )
  b : V♯ → V♯
  b y = sett (⊤* {ℓ}) (λ _ → y)
  -- every member of {∅} is ∅ in the ¬¬ sense, so every value is the value at ∅
  atZero : (x : V♯) (m : x ∈ᵗ one) → ((u x m ≡ u ∅ ∅∈one) → ⊥₀) → ⊥₀
  atZero x m k' = ∥∥♯→¬¬ m (λ { (_ , p) → k' (u-eq (sym p) m ∅∈one) })
  coll : (y : V♯) → η y ≡ u ∅ ∅∈one → Family.Collects one u (b y)
  coll y e z = Ω⁺≡ to from
    where
    to : ⟨ memᵥ z (b y) ⟩♯ → ⟨ Img z ⟩♯
    to m k' = ∥∥♯→¬¬ (mem→ᵗ z (b y) m) (λ { (_ , p) →
      k' (∅ , ∅∈one , ≡→≈ᵥ {η z} {u ∅ ∅∈one} (cong η (sym p) ∙ e)) })
    from : ⟨ Img z ⟩♯ → ⟨ memᵥ z (b y) ⟩♯
    from q = stable (memᵥ z (b y)) λ k' → q (λ { (x , m , r) → atZero x m λ ux →
      k' (ᵗ→mem z (b y) ∣ tt* , η-≡ y z (e ∙ sym ux ∙ sym (≈ᵥ→≡ {η z} {u x m} r)) ∣♯) })
