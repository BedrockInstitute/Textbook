{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 5): Replacement on the sheafified carrier V⁺ = Build V♯ (≡).
-- FOL.ZFModel states Replacement with a contractible hypothesis (a function on the members,
-- as data).  On the HIT V♯ in the stable reading that form is free (image = sett X F).  On V⁺
-- the values of the function are elements of V⁺, which are only ¬¬-represented in V♯, so the
-- image needs a V♯ set collecting all representatives at once.  Checked here:
--   (R1) ImageShift ("the representatives of a member-indexed family of V⁺ elements are
--        collected by a V♯ set, in the ¬¬ sense") is exactly Replacement on V⁺;
--   (R2) ImageShift follows from the description axiom (hence from NullResizing) and from
--        the double negation shift over small index types.  Nothing below derives it from
--        StableResizing or Ω♯Resizing; the direct attempt stops at a ¬¬-shift over the index
--        type of the domain (see `exists` in imageShift→replacement).
open import Base.Prelude
module Replacement {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; isIrrefutable; ∥∥♯→¬¬; ∣_∣♯ )
open import Base.Resizing using ( NullResizing )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sett; glue; glue-β; _∈_; 𝒮̃ᵥ; elimProp )
open import StableLogic {ℓ}
open import Description {ℓ} using ( Description; nr→description )
open import SheafifiedV {ℓ}
open import LSheafified {ℓ} using ( mem→ᵗ; ᵗ→mem; η-≡ )

open import Cubical.Foundations.HLevels using ( inhProp→isContr )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

∈ᵗ-prop : (x y : V♯) → isProp (x ∈ᵗ y)
∈ᵗ-prop x y = (x ∈ y) .fst .snd

------------------------------------------------------------------------
-- families of V⁺ elements indexed by the members of a set, and their images

module Family (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) where

  u-eq : {x x' : V♯} (p : x ≡ x') (m : x ∈ᵗ a₀) (m' : x' ∈ᵗ a₀) → u x m ≡ u x' m'
  u-eq {x} p m m' = subst (λ x' → (m' : x' ∈ᵗ a₀) → u x m ≡ u x' m') p
    (λ m' → cong (u x) (∈ᵗ-prop x a₀ m m')) m'

  -- y represents the value at x
  W : V♯ → V♯ → hProp (ℓ-suc ℓ)
  W x y = (Σ[ m ∶ x ∈ᵗ a₀ ] ⟨ η y ≈ᵥ u x m ⟩♯) , isPropΣ (∈ᵗ-prop x a₀) (λ m → isPropΩ⁺ (η y ≈ᵥ u x m))

  -- the class of representatives of the values
  Img : V♯ → Ω⁺
  Img y = ¬⁺ (¬ (∃[ x ∶ V♯ ] W x y))

  Collects : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Collects b = (y : V♯) → memᵥ y b ≡ Img y

ImageShift : Type (ℓ-suc (ℓ-suc ℓ))
ImageShift = (a₀ : V♯) (u : (x : V♯) → x ∈ᵗ a₀ → V⁺)
           → ((Σ[ b ∶ V♯ ] Family.Collects a₀ u b) → ⊥₀) → ⊥₀

-- Replacement on V⁺ for a host relation (the formula form is the instance R x y = ⟦ φ ⟧)
Replacementᵥ : Type (ℓ-suc (ℓ-suc ℓ))
Replacementᵥ = (a : V⁺) (R : V⁺ → V⁺ → Ω⁺)
  → ((x : V⁺) → ⟨ x ∈ᵥ a ⟩♯ → isContr (Σ[ y ∶ V⁺ ] ⟨ R x y ⟩♯))
  → isContr (SetOfᵥ (λ y → ∃X λ x → (x ∈ᵥ a) ∧⁺ R x y))

------------------------------------------------------------------------
-- sets of V⁺ are determined by their members, and their existence is ¬¬-stable (E-V⁺)

extᵥ⁺ : (s s' : V⁺) → ((y : V♯) → (η y ∈ᵥ s) ≡ (η y ∈ᵥ s')) → s ≡ s'
extᵥ⁺ s s' h = stableV⁺ s s' λ k → η-cover s λ { (b , e) → η-cover s' λ { (b' , e') →
  k (sym e ∙ cong η (extᵥ λ y → sym (η-mem y b) ∙ cong (η y ∈ᵥ_) e ∙ h y
                                ∙ cong (η y ∈ᵥ_) (sym e') ∙ η-mem y b') ∙ e') } }

isPropSetOfᵥ : (Q : V⁺ → Ω⁺) → isProp (SetOfᵥ Q)
isPropSetOfᵥ Q (s , sp) (s' , sp') =
  Σ≡Prop (λ s → isPropΠ λ u → isSetΩ⁺ _ _) (extᵥ⁺ s s' λ y → sp (η y) ∙ sym (sp' (η y)))

Realizes : (Q : V⁺ → Ω⁺) → V⁺ → Ω⁺
Realizes Q s = ∀X λ u → ((u ∈ᵥ s) ⇒⁺ Q u) ∧⁺ (Q u ⇒⁺ (u ∈ᵥ s))

realizes→SetOf : (Q : V⁺ → Ω⁺) (s : V⁺) → ⟨ Realizes Q s ⟩♯ → SetOfᵥ Q
realizes→SetOf Q s h = s , λ u →
  Ω⁺≡ (∀ᵥ-elim {λ u → ((u ∈ᵥ s) ⇒⁺ Q u) ∧⁺ (Q u ⇒⁺ (u ∈ᵥ s))} h u .fst)
      (∀ᵥ-elim {λ u → ((u ∈ᵥ s) ⇒⁺ Q u) ∧⁺ (Q u ⇒⁺ (u ∈ᵥ s))} h u .snd)

stableSetOf : (Q : V⁺ → Ω⁺) → ((SetOfᵥ Q → ⊥₀) → ⊥₀) → SetOfᵥ Q
stableSetOf Q nn = realizes→SetOf Q (w .fst) (w .snd)
  where
  unique : (s s' : V⁺) → ⟨ Realizes Q s ⟩♯ → ⟨ Realizes Q s' ⟩♯ → s ≡ s'
  unique s s' h h' = cong fst (isPropSetOfᵥ Q (realizes→SetOf Q s h) (realizes→SetOf Q s' h'))
  exists : ((Σ[ s ∶ V⁺ ] ⟨ Realizes Q s ⟩♯) → ⊥₀) → ⊥₀
  exists k = nn λ { (s , sp) → k (s , λ y →
    (λ m → subst ⟨_⟩♯ (sp (η y)) m) , (λ q → subst ⟨_⟩♯ (sym (sp (η y))) q)) }
  w = E-V⁺ (Realizes Q) unique exists

------------------------------------------------------------------------
-- (R1) ImageShift is Replacement on V⁺

imageShift→replacement : ImageShift → Replacementᵥ
imageShift→replacement sh a R fun = inhProp→isContr (stableSetOf Q exists) (isPropSetOfᵥ Q)
  where
  Q : V⁺ → Ω⁺
  Q y = ∃X λ x → (x ∈ᵥ a) ∧⁺ R x y

  module AtBase (a₀ : V♯) (e : η a₀ ≡ a) where
    mem' : (x : V♯) → x ∈ᵗ a₀ → ⟨ η x ∈ᵥ a ⟩♯
    mem' x m = subst (λ a → ⟨ η x ∈ᵥ a ⟩♯) e (subst ⟨_⟩♯ (sym (η-mem x a₀)) (ᵗ→mem x a₀ m))
    memBack : (x : V♯) → ⟨ η x ∈ᵥ a ⟩♯ → x ∈ᵗ a₀
    memBack x m' = mem→ᵗ x a₀ (subst ⟨_⟩♯ (η-mem x a₀) (subst (λ a → ⟨ η x ∈ᵥ a ⟩♯) (sym e) m'))
    -- the family of values, as data
    fam : (x : V♯) → x ∈ᵗ a₀ → V⁺
    fam x m = fun (η x) (mem' x m) .fst .fst
    fam-R : (x : V♯) (m : x ∈ᵗ a₀) → ⟨ R (η x) (fam x m) ⟩♯
    fam-R x m = fun (η x) (mem' x m) .fst .snd
    fam-unique : (x : V♯) (m : x ∈ᵗ a₀) (y : V⁺) → ⟨ R (η x) y ⟩♯ → fam x m ≡ y
    fam-unique x m y r = cong fst (fun (η x) (mem' x m) .snd (y , r))
    open Family a₀ fam using ( Img; Collects )

    -- a V♯ set collecting the representatives is the image set
    spec : (b : V♯) → Collects b → (u : V⁺) → (u ∈ᵥ η b) ≡ Q u
    spec b coll = ptwise (_∈ᵥ η b) Q λ y → η-mem y b ∙ coll y ∙ Ω⁺≡ (to y) (from y)
      where
      to : (y : V♯) → ⟨ Img y ⟩♯ → ⟨ Q (η y) ⟩♯
      to y nn k = nn (rec₁ isProp⊥ λ { (x , m , r) → k ∣ x , mem' x m ,
        subst (λ v → ⟨ R (η x) v ⟩♯) (sym (≈ᵥ→≡ {η y} {fam x m} r)) (fam-R x m) ∣₁ })
      from : (y : V♯) → ⟨ Q (η y) ⟩♯ → ⟨ Img y ⟩♯
      from y nn k = nn (rec₁ isProp⊥ λ { (x , m' , r) → k ∣ x , memBack x m' ,
        ≡→≈ᵥ {η y} {fam x (memBack x m')} (sym (fam-unique x (memBack x m') (η y) r)) ∣₁ })

  -- the only non-constructive step: the representatives of the values must be collected;
  -- without ImageShift one has ¬¬∃ a representative for each member, but no V♯ set
  exists : (SetOfᵥ Q → ⊥₀) → ⊥₀
  exists k = η-cover a λ { (a₀ , e) → sh a₀ (AtBase.fam a₀ e) λ { (b , coll) →
    k (η b , AtBase.spec a₀ e b coll) } }

replacement→imageShift : Replacementᵥ → ImageShift
replacement→imageShift rep a₀ u k = η-cover s λ { (b , e) → k (b , coll b e) }
  where
  open Family a₀ u using ( Img; Collects; u-eq )

  memOf : (x₀ : V♯) → ⟨ η x₀ ∈ᵥ η a₀ ⟩♯ → ⟨ memᵥ x₀ a₀ ⟩♯
  memOf x₀ m = subst ⟨_⟩♯ (η-mem x₀ a₀) m

  -- the relation "y is the value at x", functional on the members of η a₀
  R : V⁺ → V⁺ → Ω⁺
  R x y = ∀⁺ λ x₀ → (x ≈ᵥ η x₀) ⇒⁺ ∀⁺ λ (m : ⟨ memᵥ x₀ a₀ ⟩♯) → (y ≈ᵥ u x₀ (mem→ᵗ x₀ a₀ m))

  fun : (x : V⁺) → ⟨ x ∈ᵥ η a₀ ⟩♯ → isContr (Σ[ y ∶ V⁺ ] ⟨ R x y ⟩♯)
  fun x mx = inhProp→isContr w λ { (y , r) (y' , r') → Σ≡Prop (λ y → isPropΩ⁺ (R x y)) (unique y y' r r') }
    where
    memAt : (x₀ : V♯) → η x₀ ≡ x → ⟨ memᵥ x₀ a₀ ⟩♯
    memAt x₀ e = memOf x₀ (subst (λ x → ⟨ x ∈ᵥ η a₀ ⟩♯) (sym e) mx)
    unique : (y y' : V⁺) → ⟨ R x y ⟩♯ → ⟨ R x y' ⟩♯ → y ≡ y'
    unique y y' r r' = stableV⁺ y y' λ k → η-cover x λ { (x₀ , e) →
      k (≈ᵥ→≡ {y} {u x₀ _} (r x₀ (≡→≈ᵥ {x} {η x₀} (sym e)) (memAt x₀ e))
         ∙ sym (≈ᵥ→≡ {y'} {u x₀ _} (r' x₀ (≡→≈ᵥ {x} {η x₀} (sym e)) (memAt x₀ e)))) }
    exists : ((Σ[ y ∶ V⁺ ] ⟨ R x y ⟩♯) → ⊥₀) → ⊥₀
    exists k = η-cover x λ { (x₀ , e) → k (u x₀ (mem→ᵗ x₀ a₀ (memAt x₀ e)) , λ x₀' e' m' →
      ≡→≈ᵥ (u-eq (η-≡ x₀ x₀' (e ∙ ≈ᵥ→≡ {x} {η x₀'} e')) _ _)) }
    w = E-V⁺ (R x) unique exists

  Q : V⁺ → Ω⁺
  Q y = ∃X λ x → (x ∈ᵥ η a₀) ∧⁺ R x y
  c = rep (η a₀) R fun
  s = c .fst .fst
  sp : (v : V⁺) → (v ∈ᵥ s) ≡ Q v
  sp = c .fst .snd

  coll : (b : V♯) → η b ≡ s → Collects b
  coll b e y = sym (η-mem y b) ∙ cong (η y ∈ᵥ_) e ∙ sp (η y) ∙ Ω⁺≡ (to y) (from y)
    where
    to : (y : V♯) → ⟨ Q (η y) ⟩♯ → ⟨ Img y ⟩♯
    to y nn k = nn (rec₁ isProp⊥ λ { (x₀ , m' , r) →
      k ∣ x₀ , mem→ᵗ x₀ a₀ (memOf x₀ m') , r x₀ (≡→≈ᵥ {η x₀} {η x₀} refl) (memOf x₀ m') ∣₁ })
    from : (y : V♯) → ⟨ Img y ⟩♯ → ⟨ Q (η y) ⟩♯
    from y nn k = nn (rec₁ isProp⊥ λ { (x , m , r) →
      k ∣ x , subst ⟨_⟩♯ (sym (η-mem x a₀)) (ᵗ→mem x a₀ m) , (λ x₀ e' m' →
        ≡→≈ᵥ (≈ᵥ→≡ {η y} {u x m} r ∙ u-eq (η-≡ x x₀ (≈ᵥ→≡ {η x} {η x₀} e')) m _)) ∣₁ })

------------------------------------------------------------------------
-- (R2) sufficient principles

-- an actual choice of representatives collects: the image is a presented set
module Collect (X : Type ℓ) (ix : X → V♯) (u : (x : V♯) → x ∈ᵗ sett X ix → V⁺)
  (r : (i : X) → Σ[ y ∶ V♯ ] (η y ≡ u (ix i) ∣ i , refl ∣♯)) where
  open Family (sett X ix) u using ( Img; Collects; u-eq )

  b : V♯
  b = sett X (λ i → r i .fst)

  collects : Collects b
  collects y = Ω⁺≡ to from
    where
    to : ⟨ memᵥ y b ⟩♯ → ⟨ Img y ⟩♯
    to m k = ∥∥♯→¬¬ (mem→ᵗ y b m) (rec₁ isProp⊥ λ { (i , p) →
      k ∣ ix i , ∣ i , refl ∣♯ , ≡→≈ᵥ (cong η (sym p) ∙ r i .snd) ∣₁ })
    from : ⟨ Img y ⟩♯ → ⟨ memᵥ y b ⟩♯
    from nn = stable (memᵥ y b) λ k → nn (rec₁ isProp⊥ λ { (x , m , e) →
      ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (i , p) → k (ᵗ→mem y b ∣ i ,
        η-≡ (r i .fst) y (r i .snd ∙ u-eq p ∣ i , refl ∣♯ m ∙ sym (≈ᵥ→≡ {η y} {u x m} e)) ∣♯) }) })

private
  Z : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
  Z a₀ = (u : (x : V♯) → x ∈ᵗ a₀ → V⁺) → ((Σ[ b ∶ V♯ ] Family.Collects a₀ u b) → ⊥₀) → ⊥₀

  isPropZ : (a₀ : V♯) → isProp (Z a₀)
  isPropZ a₀ = isPropΠ λ _ → isPropΠ λ _ → isProp⊥

  -- a gluing is, under its irrefutable proposition, one of the glued sets
  glueCase : (P : hProp ℓ) (d : isIrrefutable P) (h : ⟨ P ⟩ → V♯) → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h)
  glueCase P d h ih u k = d λ p → subst Z (sym (glue-β P d h p)) (ih p) u k

-- the description axiom (η surjective as data) gives ImageShift, hence NullResizing does
description→imageShift : Description → ImageShift
description→imageShift d = elimProp {Z = Z} isPropZ st glueCase
  where
  open UnderDescription d using ( η-surj )
  st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix)
  st X ix _ u k = k (Collect.b X ix u r , Collect.collects X ix u r)
    where r = λ i → η-surj (u (ix i) ∣ i , refl ∣♯)

nr→imageShift : NullResizing ℓ → ImageShift
nr→imageShift nr = description→imageShift (nr→description nr)

-- the double negation shift over small index types, for propositions one level up
DNS : Type (ℓ-suc (ℓ-suc ℓ))
DNS = (X : Type ℓ) (P : X → hProp (ℓ-suc ℓ)) → ((i : X) → ⟨ ¬ ¬ P i ⟩) → ⟨ ¬ ¬ (∀[ i ∶ X ] P i) ⟩

dns→imageShift : DNS → ImageShift
dns→imageShift dns = elimProp {Z = Z} isPropZ st glueCase
  where
  st : (X : Type ℓ) (ix : X → V♯) → ((x : X) → Z (ix x)) → Z (sett X ix)
  st X ix _ u k = dns X P irr λ r → k (Collect.b X ix u (r' r) , Collect.collects X ix u (r' r))
    where
    -- "a representative of the value at i", as a proposition of level ℓ+1
    P : X → hProp (ℓ-suc ℓ)
    P i = (Σ[ y ∶ V♯ ] ⟨ η y ≈ᵥ u (ix i) ∣ i , refl ∣♯ ⟩♯)
        , λ { (y , e) (y' , e') → Σ≡Prop (λ y → isPropΩ⁺ (η y ≈ᵥ u (ix i) ∣ i , refl ∣♯))
            (η-≡ y y' (≈ᵥ→≡ {η y} {u (ix i) _} e ∙ sym (≈ᵥ→≡ {η y'} {u (ix i) _} e'))) }
    irr : (i : X) → ⟨ ¬ ¬ P i ⟩
    irr i k = η-cover (u (ix i) ∣ i , refl ∣♯) λ { (y , e) → k (y , ≡→≈ᵥ {η y} {u (ix i) _} e) }
    r' : ((i : X) → ⟨ P i ⟩) → (i : X) → Σ[ y ∶ V♯ ] (η y ≡ u (ix i) ∣ i , refl ∣♯)
    r' r i = r i .fst , ≈ᵥ→≡ {η (r i .fst)} {u (ix i) _} (r i .snd)
