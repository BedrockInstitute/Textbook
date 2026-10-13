{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-08, ported to the current names 2026-10-12): Union for V♯ as a
-- joint-presentation principle, and its exact gap to Ω♯-resizing. Positive, no
-- assumption unless stated. Does Union for V♯ imply Ω♯Resizing ℓ? Open.
--
-- This module proves, with no resizing and no choice:
--   (1) Union  ⟺  JP  ⟺  BP, where
--       JP: every small family f : X → V♯ has a sheaf-mere *joint*
--           presentation, ∥ (i : X) → Presentation (f i) ∥♯;
--       BP: every small family of sets is sheaf-merely bounded by one set.
--   (2) T₀ instances: a bounded family has a union; so does every set of
--       subsets of a fixed set, every transitive set, every subset of a set
--       that has a union, and every set of members of {∅, {∅}} (the set whose
--       member type is Ω♯ ℓ).
--   (3) Sufficient conditions: Ω♯Resizing ℓ → JP (canonical presentations),
--       and AC♯ (sheaf choice over small index types) → JP.
--   (4) AC♯ is free over small propositions, ⊤, ⊥ and closed under ⊎ and Σ;
--       but AC♯ over X implies the double-negation shift DNS over X.
--   (5) A small sheaf set with two distinct points forces Ω♯Resizing ℓ
--       (Ω♯ ℓ is a retract of it); plain small index types carry no such force.

open import Base.Prelude

module UnionJP {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; isSheaf; isSheafHProp♯; sepSheaf; glueSheaf; glueSheaf-β
        ; Ω♯; ⟨_⟩♯; hProp♯≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; irrefutable♯; rec♯; recΩ; bind♯; map♯
        ; null∥∥♯; ∥∥♯→¬¬; module Connectives )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; Ω♯≡; decProp; irrefutableDec; extract )
open import Base.InternalClassical using ( ¬¬→∥∥♯₀ )
open import Base.Resizing using ( Ω♯Resizing; isEssSmall )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
import FOL.ZFModel
open import V.Hierarchy {ℓ}
  using ( V♯; sett; trunc; _∈_; 𝒮̃ᵥ; extensionality; extensionalV; isSheafV♯; nullPath
        ; ∈-small; presented )
open import SheafBool {ℓ} using ( Ω♯Resizingₚ; nullΩ♯Resizing )
open import Cubical.Foundations.Equiv using ( fiber )

open ZFStructure 𝒮̃ᵥ
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
module Model = FOL.ZFModel 𝒮̃ᵥ sheafTruth
open Model using ( SetOf; IsSetOf; isPropIsSetOf; setOf-unique )

-- a small truth value is stable (the same-level reading of nullness)
stable₀ : (A : Ω♯ ℓ) → ((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯
stable₀ A nna = A .snd (A .fst) nna (λ a → a)

-- a presentation of a set; `presented` (V.Hierarchy) gives one sheaf-merely
Presentation : V♯ → Type (ℓ-suc ℓ)
Presentation v = Σ[ X ∶ Type ℓ ] Σ[ ix ∶ (X → V♯) ] (sett X ix ≡ v)

------------------------------------------------------------------------
-- The statements

-- the class of the book's Union field (FOL.ZFModel.isZFModel.hasUnion)
UnionClass : V♯ → V♯ → Ω♯⁺ ℓ
UnionClass a x = ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y)

HasUnion : V♯ → Type (ℓ-suc (ℓ-suc ℓ))
HasUnion a = isContr (SetOf (UnionClass a))

Union : Type (ℓ-suc (ℓ-suc ℓ))
Union = (a : V♯) → HasUnion a

-- the union class of a small family
FamClass : (X : Type ℓ) → (X → V♯) → V♯ → Ω♯⁺ ℓ
FamClass X f x = ∥ Σ[ i ∶ X ] x ∈ᵗ f i ∥♯ₚ[ ℓ ] , null∥∥♯ _

-- JP: joint presentation of small families of sets
JP : Type (ℓ-suc ℓ)
JP = (X : Type ℓ) (f : X → V♯) → ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]

-- BP: every small family of sets is bounded by a set
Bounds : (X : Type ℓ) → (X → V♯) → V♯ → Type (ℓ-suc ℓ)
Bounds X f b = (i : X) (z : V♯) → z ∈ᵗ f i → z ∈ᵗ b

BP : Type (ℓ-suc ℓ)
BP = (X : Type ℓ) (f : X → V♯) → ∥ Σ[ b ∶ V♯ ] Bounds X f b ∥♯[ ℓ ]

-- AC♯: sheaf choice over a small index type, for families at level ℓ+1
AC♯ : Type ℓ → Type (ℓ-suc (ℓ-suc ℓ))
AC♯ X = (A : X → Type (ℓ-suc ℓ)) → ((x : X) → ∥ A x ∥♯[ ℓ ]) → ∥ ((x : X) → A x) ∥♯[ ℓ ]

-- DNS: the double-negation shift over a small index type
DNS : Type ℓ → Type (ℓ-suc ℓ)
DNS X = (B : X → hProp ℓ) → ((x : X) → isIrrefutable (B x)) → isIrrefutable (∀[ x ∶ X ] B x)

------------------------------------------------------------------------
-- Realizers: a sheaf-mere realizer is a realizer

IsSetOfₚ : (Q : V♯ → Ω♯⁺ ℓ) → V♯ → hProp (ℓ-suc (ℓ-suc ℓ))
IsSetOfₚ Q b = IsSetOf Q b , isPropIsSetOf Q b

nullIsSetOf : (Q : V♯ → Ω♯⁺ ℓ) (b : V♯) → isNull ℓ (IsSetOfₚ Q b)
nullIsSetOf Q b P d h x = sepSheaf isSheafHProp♯ P d (x ∈ˢ b) (Q x) (λ p → h p x)

uniqueSetOf : (Q : V♯ → Ω♯⁺ ℓ) (b b' : V♯) → IsSetOf Q b → IsSetOf Q b' → b ≡ b'
uniqueSetOf Q b b' s s' = extensionalV (λ x → s x ∙ sym (s' x))

fromMere : (Q : V♯ → Ω♯⁺ ℓ) → ∥ SetOf Q ∥♯[ ℓ ] → isContr (SetOf Q)
fromMere Q m =
  setOf-unique extensionalV Q (extract isSheafV♯ (IsSetOfₚ Q) (nullIsSetOf Q) (uniqueSetOf Q) m)

-- the union class of `sett X f` is the union class of the family f
famClass≡ : (X : Type ℓ) (f : X → V♯) (x : V♯) → UnionClass (sett X f) x ≡ FamClass X f x
famClass≡ X f x = hProp♯≡ to from
  where
  to : ⟨ UnionClass (sett X f) x ⟩♯ → ∥ Σ[ i ∶ X ] x ∈ᵗ f i ∥♯[ ℓ ]
  to t = bind♯ t λ u →
    map♯ (λ w → w .fst , subst (x ∈ᵗ_) (sym (w .snd)) (u .snd .snd)) (u .snd .fst)
  from : ∥ Σ[ i ∶ X ] x ∈ᵗ f i ∥♯[ ℓ ] → ⟨ UnionClass (sett X f) x ⟩♯
  from = map♯ λ w → f (w .fst) , ∣ w .fst , refl ∣♯ , w .snd

fam→union : (X : Type ℓ) (f : X → V♯) (a : V♯) → sett X f ≡ a
          → SetOf (FamClass X f) → SetOf (UnionClass a)
fam→union X f a p s = subst (λ a → SetOf (UnionClass a)) p
  (s .fst , λ x → s .snd x ∙ sym (famClass≡ X f x))

-- Union of every set reduces to (mere) unions of small families
unionFromFamilies : ((X : Type ℓ) (f : X → V♯) → ∥ SetOf (FamClass X f) ∥♯[ ℓ ]) → Union
unionFromFamilies H a = fromMere (UnionClass a)
  (bind♯ (presented a) λ pr →
     map♯ (fam→union (pr .fst) (pr .snd .fst) a (pr .snd .snd)) (H (pr .fst) (pr .snd .fst)))

------------------------------------------------------------------------
-- (1a) JP → Union: the union of a jointly presented family

module Joint (X : Type ℓ) (f : X → V♯) (pr : (i : X) → Presentation (f i)) where
  Y : X → Type ℓ
  Y i = pr i .fst

  iy : (i : X) → Y i → V♯
  iy i = pr i .snd .fst

  py : (i : X) → sett (Y i) (iy i) ≡ f i
  py i = pr i .snd .snd

  ⋃J : V♯
  ⋃J = sett (Σ[ i ∶ X ] Y i) (λ t → iy (t .fst) (t .snd))

  ⋃J→ : (x : V♯) → x ∈ᵗ ⋃J → ∥ Σ[ i ∶ X ] x ∈ᵗ f i ∥♯[ ℓ ]
  ⋃J→ x = map♯ λ u → u .fst .fst
                    , subst (x ∈ᵗ_) (py (u .fst .fst)) ∣ u .fst .snd , u .snd ∣♯

  ⋃J← : (x : V♯) → ∥ Σ[ i ∶ X ] x ∈ᵗ f i ∥♯[ ℓ ] → x ∈ᵗ ⋃J
  ⋃J← x t = bind♯ t λ u →
    map♯ (λ w → (u .fst , w .fst) , w .snd) (subst (x ∈ᵗ_) (sym (py (u .fst))) (u .snd))

  jointSetOf : SetOf (FamClass X f)
  jointSetOf = ⋃J , λ x → hProp♯≡ (⋃J→ x) (⋃J← x)

JP→Union : JP → Union
JP→Union jp = unionFromFamilies λ X f → map♯ (Joint.jointSetOf X f) (jp X f)

------------------------------------------------------------------------
-- (1b) BP → JP: a bound, merely presented, presents every member of the
--      family as a subfamily, with no choice (membership codes are small)

module Bounded (X : Type ℓ) (f : X → V♯) (Z : Type ℓ) (iz : Z → V♯)
               (bnd : Bounds X f (sett Z iz)) where
  code : X → Z → hProp ℓ
  code i z = ∈-small (iz z) (f i) .fst

  part : X → V♯
  part i = sett (Σ[ z ∶ Z ] ⟨ code i z ⟩) (λ t → iz (t .fst))

  part≡ : (i : X) → part i ≡ f i
  part≡ i = extensionality (part i) (f i) to from
    where
    to : (x : V♯) → x ∈ᵗ part i → x ∈ᵗ f i
    to x = recΩ (x ∈ f i) λ u →
      subst (_∈ᵗ f i) (u .snd) (invEq (∈-small (iz (u .fst .fst)) (f i) .snd) (u .fst .snd))
    from : (x : V♯) → x ∈ᵗ f i → x ∈ᵗ part i
    from x m = map♯ (λ w → (w .fst , equivFun (∈-small (iz (w .fst)) (f i) .snd)
                                        (subst (_∈ᵗ f i) (sym (w .snd)) m))
                          , w .snd)
                    (bnd i x m)

  presentations : (i : X) → Presentation (f i)
  presentations i = _ , _ , part≡ i

boundedJP : (X : Type ℓ) (f : X → V♯) (b : V♯) → Bounds X f b
          → ∥ ((i : X) → Presentation (f i)) ∥♯[ ℓ ]
boundedJP X f b bd = map♯ (λ pr → Bounded.presentations X f (pr .fst) (pr .snd .fst)
                                    (λ i z m → subst (z ∈ᵗ_) (sym (pr .snd .snd)) (bd i z m)))
                          (presented b)

BP→JP : BP → JP
BP→JP bp X f = bind♯ (bp X f) λ w → boundedJP X f (w .fst) (w .snd)

------------------------------------------------------------------------
-- (1c) Union → BP: the union bounds the family

Union→BP : Union → BP
Union→BP un X f = ∣ c .fst .fst , bound ∣♯
  where
  c = un (sett X f)
  bound : Bounds X f (c .fst .fst)
  bound i z m = subst ⟨_⟩♯ (sym (c .fst .snd z)) ∣ f i , ∣ i , refl ∣♯ , m ∣♯

Union→JP : Union → JP
Union→JP un = BP→JP (Union→BP un)

------------------------------------------------------------------------
-- (2) Instances in T₀

-- a bounded family has a union
boundedUnion : (X : Type ℓ) (f : X → V♯) (b : V♯) → Bounds X f b
             → isContr (SetOf (FamClass X f))
boundedUnion X f b bd = fromMere (FamClass X f) (map♯ (Joint.jointSetOf X f) (boundedJP X f b bd))

-- a set whose members are all subsets of one set b has a union
unionOfSubsets : (a b : V♯) → ((y : V♯) → y ∈ᵗ a → (z : V♯) → z ∈ᵗ y → z ∈ᵗ b) → HasUnion a
unionOfSubsets a b sub = fromMere (UnionClass a) (map♯ go (presented a))
  where
  go : Presentation a → SetOf (UnionClass a)
  go (X , f , p) = fam→union X f a p (boundedUnion X f b bd .fst)
    where
    bd : Bounds X f b
    bd i z m = sub (f i) (subst (f i ∈ᵗ_) p ∣ i , refl ∣♯) z m

-- a transitive set has a union (in particular every V♯-ordinal)
transitiveUnion : (a : V♯) → ((y : V♯) → y ∈ᵗ a → (z : V♯) → z ∈ᵗ y → z ∈ᵗ a) → HasUnion a
transitiveUnion a = unionOfSubsets a a

-- a subset of a set that has a union has a union
subsetUnion : (a c : V♯) → ((y : V♯) → y ∈ᵗ a → y ∈ᵗ c) → HasUnion c → HasUnion a
subsetUnion a c sub hc = unionOfSubsets a (hc .fst .fst) λ y m z n →
  subst ⟨_⟩♯ (sym (hc .fst .snd z)) ∣ y , sub y m , n ∣♯

-- the set {∅, {∅}}, whose member type is Ω♯ ℓ (PresentationNeedsResizing)
∅ one two : V♯
∅ = sett (⊥* {ℓ}) (λ ())
one = sett (⊤* {ℓ}) (λ _ → ∅)
two = sett (⊤* {ℓ} ⊎ ⊤* {ℓ}) (⊎-rec (λ _ → ∅) (λ _ → one))

-- its two indexed members are literally presented, so it has a union
unionTwo : HasUnion two
unionTwo = fromMere (UnionClass two)
  ∣ fam→union _ _ two refl (Joint.jointSetOf _ _ pres) ∣♯
  where
  pres : (i : ⊤* ⊎ ⊤*) → Presentation (⊎-rec (λ _ → ∅) (λ _ → one) i)
  pres (inl _) = _ , _ , refl
  pres (inr _) = _ , _ , refl

-- hence every set of members of {∅, {∅}}, i.e. every family of Ω♯ ℓ-coded
-- sets {∅ | Q}, has a union: no coding of Ω♯ ℓ through such sets can force
-- resizing from Union
unionWithinTwo : (a : V♯) → ((y : V♯) → y ∈ᵗ a → y ∈ᵗ two) → HasUnion a
unionWithinTwo a sub = subsetUnion a two sub unionTwo

------------------------------------------------------------------------
-- (3) Sufficient conditions for JP

AC♯→JP : ((X : Type ℓ) → AC♯ X) → JP
AC♯→JP ac X f = ac X (λ i → Presentation (f i)) (λ i → presented (f i))

module _ (Ω♯r : Ω♯Resizing ℓ) where
  open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber )

  -- the canonical presentation by the small type of members
  canonical : (v : V♯) → Presentation v
  canonical v = ⟪ v ⟫ , ⟪ v ⟫↪ , extensionality _ v to from
    where
    to : (x : V♯) → x ∈ᵗ sett ⟪ v ⟫ ⟪ v ⟫↪ → x ∈ᵗ v
    to x = recΩ (x ∈ v) λ u → subst (_∈ᵗ v) (u .snd) (member v (u .fst))
    from : (x : V♯) → x ∈ᵗ v → x ∈ᵗ sett ⟪ v ⟫ ⟪ v ⟫↪
    from x r = ∣ ∈-asFiber r ∣♯

  Ω♯Resizing→JP : JP
  Ω♯Resizing→JP X f = ∣ (λ i → canonical (f i)) ∣♯

  Ω♯Resizing→Union : Union
  Ω♯Resizing→Union = JP→Union Ω♯Resizing→JP

------------------------------------------------------------------------
-- (4) What sheaf choice costs

-- free over a small proposition: decide it under the dense P ∨ ¬P
AC♯-prop : (P : hProp ℓ) → AC♯ ⟨ P ⟩
AC♯-prop P A h = irrefutable♯ (decProp P) (irrefutableDec P) (⊎-rec yes no)
  where
  yes : ⟨ P ⟩ → ∥ ((p : ⟨ P ⟩) → A p) ∥♯[ ℓ ]
  yes p = map♯ (λ a q → subst A (P .snd p q) a) (h p)
  no : ⟨ ¬ P ⟩ → ∥ ((p : ⟨ P ⟩) → A p) ∥♯[ ℓ ]
  no np = ∣ (λ p → ⊥₀-rec (np p)) ∣♯

AC♯-⊤ : AC♯ (⊤* {ℓ})
AC♯-⊤ A h = map♯ (λ a → λ { tt* → a }) (h tt*)

AC♯-⊥ : AC♯ (⊥* {ℓ})
AC♯-⊥ A h = ∣ (λ ()) ∣♯

AC♯-⊎ : {X Y : Type ℓ} → AC♯ X → AC♯ Y → AC♯ (X ⊎ Y)
AC♯-⊎ acX acY A h = bind♯ (acX (λ x → A (inl x)) (λ x → h (inl x))) λ gx →
  map♯ (λ gy → λ { (inl x) → gx x ; (inr y) → gy y }) (acY (λ y → A (inr y)) (λ y → h (inr y)))

AC♯-Σ : {X : Type ℓ} {B : X → Type ℓ} → AC♯ X → ((x : X) → AC♯ (B x)) → AC♯ (Σ X B)
AC♯-Σ {X} {B} acX acB A h =
  map♯ (λ g t → g (t .fst) (t .snd))
       (acX (λ x → (b : B x) → A (x , b)) (λ x → acB x (λ b → A (x , b)) (λ b → h (x , b))))

-- hence JP, and Union, for families indexed by a proposition or a finite type
JP-prop : (P : hProp ℓ) (f : ⟨ P ⟩ → V♯) → ∥ ((p : ⟨ P ⟩) → Presentation (f p)) ∥♯[ ℓ ]
JP-prop P f = AC♯-prop P (λ p → Presentation (f p)) (λ p → presented (f p))

-- but sheaf choice over X already contains the double-negation shift over X
AC♯→DNS : (X : Type ℓ) → AC♯ X → DNS X
AC♯→DNS X ac B d k = ∥∥♯→¬¬ all (rec₁ isProp⊥ k)
  where
  each : (x : X) → ∥ Lift {j = ℓ-suc ℓ} ⟨ B x ⟩ ∥♯[ ℓ ]
  each x = map♯ lift (¬¬→∥∥♯₀ λ n → d x λ b → n ∣ b ∣₁)
  all : ∥ ((x : X) → ⟨ B x ⟩) ∥♯[ ℓ ]
  all = map♯ (λ g x → lower (g x)) (ac (λ x → Lift {j = ℓ-suc ℓ} ⟨ B x ⟩) each)

------------------------------------------------------------------------
-- (5) Sheaf index types would force resizing; plain ones do not

-- a retract of a small set is essentially small
retractSmall : {A : Type (ℓ-suc ℓ)} (Y : Type ℓ) → isSet Y
             → (s : A → Y) (r : Y → A) → ((a : A) → r (s a) ≡ a) → isEssSmall A
retractSmall {A} Y setY s r rs = (Σ[ y ∶ Y ] s (r y) ≡ y) , isoToEquiv (iso to from sec ret)
  where
  to : (Σ[ y ∶ Y ] s (r y) ≡ y) → A
  to (y , _) = r y
  from : A → Σ[ y ∶ Y ] s (r y) ≡ y
  from a = s a , cong s (rs a)
  sec : (a : A) → to (from a) ≡ a
  sec = rs
  ret : (w : Σ[ y ∶ Y ] s (r y) ≡ y) → from (to w) ≡ w
  ret (y , p) = Σ≡Prop (λ y → setY _ _) p

-- a small sheaf set with two distinct points makes Ω♯ ℓ a retract of it
twoPointSheaf→Ω♯Resizing : (Y : Type ℓ) → isSet Y → isSheaf ℓ Y
                         → (y₀ y₁ : Y) → (y₀ ≡ y₁ → ⊥₀) → Ω♯Resizing ℓ
twoPointSheaf→Ω♯Resizing Y setY sY y₀ y₁ ne = retractSmall Y setY e r re
  where
  pick : (Q : Ω♯ ℓ) → ⟨ decProp (Q .fst) ⟩ → Y
  pick Q = ⊎-rec (λ _ → y₁) (λ _ → y₀)
  e : Ω♯ ℓ → Y
  e Q = glueSheaf sY (decProp (Q .fst)) (irrefutableDec (Q .fst)) (pick Q)
  r : Y → Ω♯ ℓ
  r y = ((y ≡ y₁) , setY y y₁) , λ P d h → sepSheaf sY P d y y₁ h
  re : (Q : Ω♯ ℓ) → r (e Q) ≡ Q
  re Q = Ω♯≡ to from
    where
    β = glueSheaf-β sY (decProp (Q .fst)) (irrefutableDec (Q .fst)) (pick Q)
    to : e Q ≡ y₁ → ⟨ Q ⟩♯
    to p = stable₀ Q λ nq → ne (sym (β (inr nq)) ∙ p)
    from : ⟨ Q ⟩♯ → e Q ≡ y₁
    from q = β (inl q)

------------------------------------------------------------------------
-- (6) The exact gap: Ω♯Resizing ℓ is "monic presentations by small
--     *sheaf* index types"; Union is "joint presentations by arbitrary
--     small index types".  Note that two = sett (⊤* ⊎ ⊤*) … is already a
--     monic presentation by a small (non-sheaf) type, with no assumption.

MonicSheafPres : V♯ → Type (ℓ-suc ℓ)
MonicSheafPres v = Σ[ Y ∶ Type ℓ ] Σ[ iy ∶ (Y → V♯) ]
  isSheaf ℓ Y × isSet Y × ((y y' : Y) → iy y ≡ iy y' → y ≡ y') × (sett Y iy ≡ v)

∅∈one : ∅ ∈ᵗ one
∅∈one = ∣ tt* , refl ∣♯

∅∉∅ : ∅ ∈ᵗ ∅ → ⊥₀
∅∉∅ = rec♯ (⊥₀ , isProp⊥) (λ P d h → d h) (λ u → ⊥*-rec (u .fst))

∅≢one : ∅ ≡ one → ⊥₀
∅≢one p = ∅∉∅ (subst (∅ ∈ᵗ_) (sym p) ∅∈one)

monicTwo→Ω♯Resizing : ∥ MonicSheafPres two ∥♯[ ℓ ] → Ω♯Resizing ℓ
monicTwo→Ω♯Resizing = rec♯ Ω♯Resizingₚ nullΩ♯Resizing go
  where
  go : MonicSheafPres two → Ω♯Resizing ℓ
  go (Y , iy , sY , setY , inj , p) =
    twoPointSheaf→Ω♯Resizing Y setY sY (pt ∅ i∅ .fst) (pt one i1 .fst)
      λ q → ∅≢one (sym (pt ∅ i∅ .snd) ∙ cong iy q ∙ pt one i1 .snd)
    where
    pt : (z : V♯) → z ∈ᵗ sett Y iy → Σ[ y ∶ Y ] (iy y ≡ z)
    pt z m = extract sY (λ y → (iy y ≡ z) , trunc _ _) (λ y → nullPath (iy y) z)
                      (λ y y' q q' → inj y y' (q ∙ sym q')) m
    i∅ : ∅ ∈ᵗ sett Y iy
    i∅ = subst (∅ ∈ᵗ_) (sym p) ∣ inl tt* , refl ∣♯
    i1 : one ∈ᵗ sett Y iy
    i1 = subst (one ∈ᵗ_) (sym p) ∣ inr tt* , refl ∣♯

module _ (Ω♯r : Ω♯Resizing ℓ) where
  open import V.Presentation {ℓ} Ω♯r using ( ⟪_⟫; ⟪_⟫↪; isSheaf⟪⟫; isSet⟪⟫; ↪-inj )

  Ω♯Resizing→monic : (v : V♯) → MonicSheafPres v
  Ω♯Resizing→monic v = ⟪ v ⟫ , ⟪ v ⟫↪ , isSheaf⟪⟫ v , isSet⟪⟫ v
                     , (λ m n q → ↪-inj q) , canonical Ω♯r v .snd .snd

------------------------------------------------------------------------
-- (7) Union of a set indexed by a type with sheaf choice, in T₀ for
--     propositions and for types built from ⊤*, ⊥*, ⊎ and Σ

unionByAC♯ : (X : Type ℓ) → AC♯ X → (f : X → V♯) → HasUnion (sett X f)
unionByAC♯ X ac f = fromMere (UnionClass (sett X f))
  (map♯ (λ pr → fam→union X f (sett X f) refl (Joint.jointSetOf X f pr))
        (ac (λ i → Presentation (f i)) (λ i → presented (f i))))

unionProp : (P : hProp ℓ) (f : ⟨ P ⟩ → V♯) → HasUnion (sett ⟨ P ⟩ f)
unionProp P = unionByAC♯ ⟨ P ⟩ (AC♯-prop P)

unionBool : (f : ⊤* {ℓ} ⊎ ⊤* {ℓ} → V♯) → HasUnion (sett (⊤* ⊎ ⊤*) f)
unionBool = unionByAC♯ _ (AC♯-⊎ AC♯-⊤ AC♯-⊤)
