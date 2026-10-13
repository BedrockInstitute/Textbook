{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-12, round 4, task A): the constructible universe on the sheafified
-- carrier V⁺ = Completion.Build V♯ (≡), read with stable truth values Ω⁺.  Everything
-- below is checked with no atom unless the section says otherwise.
--   (A1) pullback of stable predicates and the unique extension of functions along the
--        elementary embedding η : V♯ → V⁺, from the free extraction E-V⁺;
--   (A2) membership induction on V⁺ into stable predicates, from ∈-induction on V♯;
--   (A3) the stable class isL⁺ of constructible elements, through the stages Lset of V♯
--        (Ω♯r, as the present construction), transitive, extending the book's isL, with
--        extraction by comprehension on every stable subclass (Subclass.E-A);
--   (A4) the least ordinal of a ¬¬-inhabited stable class of ordinals of V⁺, as data,
--        with no atom: the shape of ExistentialReflection.pick and HullCounting.ls, which
--        today consume nr through the small copies that L.Stage.leastOrd demands;
--   (A5) the least element of a sheafified well-order on a stable subclass of V⁺, as
--        data, with no atom: the shape of WellOrder.Base.Least, which today takes nr;
--   (A6) the small copy of the constructible class and the set of constructible subsets
--        of a set, from sr and Ω♯r: the shape of Axioms.Power.Bound.rsz, today nr.
open import Base.Prelude
module LSheafified {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯; ∥∥♯→¬¬ )
open import Base.InternalClassical using ( hasSize )
open import Base.Resizing using ( StableResizing; Ω♯Resizing; lowerNull )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; 𝒮̃ᵥ; ∈-induction; separate₀; separate₀→; separate₀← )
open import StableLogic {ℓ}
open import StableTruth {ℓ} using ( ∈⁺; SetOf⁺; realize⁺; code⁺; module Lift⁺ )
open import SheafifiedV {ℓ}

open import Cubical.Foundations.HLevels using ( isSetΣ )
open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

------------------------------------------------------------------------
-- (A1) pullback and extension along η

-- the sealed bridge between the sheaf membership of V♯ and its stable atom
opaque
  unfolding memᵥ
  mem→ᵗ : (x y : V♯) → ⟨ memᵥ x y ⟩♯ → x ∈ᵗ y
  mem→ᵗ x y m = m
  ᵗ→mem : (x y : V♯) → x ∈ᵗ y → ⟨ memᵥ x y ⟩♯
  ᵗ→mem x y m = m

η-≡ : (x y : V♯) → η x ≡ η y → x ≡ y
η-≡ x y e = eq→≡ {x} {y} (η-inj x y e)

pull : (Q : V♯ → Ω⁺) → V⁺ → Ω⁺
pull Q u = ∀⁺ λ a → (η a ≈ᵥ u) ⇒⁺ Q a

pull-η : (Q : V♯ → Ω⁺) (a : V♯) → pull Q (η a) ≡ Q a
pull-η Q a = Ω⁺≡ (λ h → h a (≡→≈ᵥ {η a} {η a} refl))
  λ q a' e → subst (λ x → ⟨ Q x ⟩♯) (sym (η-≡ a' a (≈ᵥ→≡ {η a'} {η a} e))) q

-- the unique extension of f : V♯ → V♯ along η: the ¬¬-unique v with v ≈ η (f a) for
-- every a with η a ≈ u
module Extend (f : V♯ → V♯) where
  spec : V⁺ → V⁺ → Ω⁺
  spec u v = ∀⁺ λ a → (η a ≈ᵥ u) ⇒⁺ (v ≈ᵥ η (f a))

  private
    unique : (u v v' : V⁺) → ⟨ spec u v ⟩♯ → ⟨ spec u v' ⟩♯ → v ≡ v'
    unique u v v' h h' = stableV⁺ v v' λ k → η-cover u λ w →
      k (≈ᵥ→≡ {v} {η (f (w .fst))} (h (w .fst) (≡→≈ᵥ {η (w .fst)} {u} (w .snd)))
         ∙ sym (≈ᵥ→≡ {v'} {η (f (w .fst))} (h' (w .fst) (≡→≈ᵥ {η (w .fst)} {u} (w .snd)))))
    exists : (u : V⁺) → ((Σ[ v ∶ V⁺ ] ⟨ spec u v ⟩♯) → ⊥₀) → ⊥₀
    exists u k = η-cover u λ w → k (η (f (w .fst)) , λ a e →
      ≡→≈ᵥ {η (f (w .fst))} {η (f a)}
        (cong (λ x → η (f x)) (sym (η-≡ a (w .fst) (≈ᵥ→≡ {η a} {u} e ∙ sym (w .snd))))))

  extend : V⁺ → V⁺
  extend u = E-V⁺ (spec u) (unique u) (exists u) .fst

  extend-spec : (u : V⁺) → ⟨ spec u (extend u) ⟩♯
  extend-spec u = E-V⁺ (spec u) (unique u) (exists u) .snd

  extend-η : (a : V♯) → extend (η a) ≡ η (f a)
  extend-η a = ≈ᵥ→≡ {extend (η a)} {η (f a)} (extend-spec (η a) a (≡→≈ᵥ {η a} {η a} refl))

------------------------------------------------------------------------
-- (A2) membership induction on V⁺ into stable predicates

-- a member of an image is, in the ¬¬ sense, the image of a member
cover∈ : (u : V⁺) (a : V♯) → ⟨ u ∈ᵥ η a ⟩♯
       → ((Σ[ b ∶ V♯ ] ((η b ≡ u) × (b ∈ᵗ a))) → ⊥₀) → ⊥₀
cover∈ u a m k = η-cover u λ w → k (w .fst , w .snd ,
  mem→ᵗ (w .fst) a (subst ⟨_⟩♯ (η-mem (w .fst) a) (subst (λ u → ⟨ u ∈ᵥ η a ⟩♯) (sym (w .snd)) m)))

∈ᵥ-induction : (Z : V⁺ → Ω⁺)
             → ((u : V⁺) → ((v : V⁺) → ⟨ v ∈ᵥ u ⟩♯ → ⟨ Z v ⟩♯) → ⟨ Z u ⟩♯)
             → (u : V⁺) → ⟨ Z u ⟩♯
∈ᵥ-induction Z step u = stable (Z u) λ k → η-cover u λ w →
    k (subst (λ u → ⟨ Z u ⟩♯) (w .snd) (onV (w .fst)))
  where
  onV : (a : V♯) → ⟨ Z (η a) ⟩♯
  onV = ∈-induction (λ a → Z (η a) .fst) (λ a → lowerNull (Z (η a) .fst) (Z (η a) .snd))
    λ a ih → step (η a) λ v m → stable (Z v) λ k → cover∈ v a m λ { (b , e , m') →
      k (subst (λ v → ⟨ Z v ⟩♯) e (ih b m')) }

------------------------------------------------------------------------
-- extraction on a stable subclass of V⁺, by comprehension (E-V⁺ restricts)

module Subclass (P : V⁺ → Ω⁺) where
  A : Type (ℓ-suc (ℓ-suc ℓ))
  A = Σ[ u ∶ V⁺ ] ⟨ P u ⟩♯

  isSetA : isSet A
  isSetA = isSetΣ isSetV⁺ λ u → isProp→isSet (isPropΩ⁺ (P u))

  stableA : (w w' : A) → ((w ≡ w' → ⊥₀) → ⊥₀) → w ≡ w'
  stableA w w' nn = Σ≡Prop (λ u → isPropΩ⁺ (P u))
    (stableV⁺ (w .fst) (w' .fst) λ k → nn λ e → k (cong fst e))

  E-A : (φ : A → Ω⁺) → ((w w' : A) → ⟨ φ w ⟩♯ → ⟨ φ w' ⟩♯ → w ≡ w')
      → ((Σ[ w ∶ A ] ⟨ φ w ⟩♯ → ⊥₀) → ⊥₀) → Σ[ w ∶ A ] ⟨ φ w ⟩♯
  E-A φ unique nn = (v .fst , v .snd .fst) , v .snd .snd (v .snd .fst)
    where
    χ : V⁺ → Ω⁺
    χ u = P u ∧⁺ ∀⁺ λ (h : ⟨ P u ⟩♯) → φ (u , h)
    uniqueχ : (u u' : V⁺) → ⟨ χ u ⟩♯ → ⟨ χ u' ⟩♯ → u ≡ u'
    uniqueχ u u' (h , f) (h' , f') = cong fst (unique (u , h) (u' , h') (f h) (f' h'))
    existsχ : ((Σ[ u ∶ V⁺ ] ⟨ χ u ⟩♯) → ⊥₀) → ⊥₀
    existsχ k = nn λ { ((u , h) , p) →
      k (u , h , λ h' → subst (λ h → ⟨ φ (u , h) ⟩♯) (isPropΩ⁺ (P u) h h') p) }
    v : Σ[ u ∶ V⁺ ] ⟨ χ u ⟩♯
    v = E-V⁺ χ uniqueχ existsχ

  -- quantifiers over the subclass reduce to quantifiers over V♯
  ∀A : (A → Ω⁺) → Ω⁺
  ∀A F = ∀X λ u → ∀⁺ λ (h : ⟨ P u ⟩♯) → F (u , h)

  ∀A-elim : {F : A → Ω⁺} → ⟨ ∀A F ⟩♯ → (w : A) → ⟨ F w ⟩♯
  ∀A-elim {F} f w = ∀ᵥ-elim {λ u → ∀⁺ λ h → F (u , h)} f (w .fst) (w .snd)

  ∀A-intro : {F : A → Ω⁺} → ((w : A) → ⟨ F w ⟩♯) → ⟨ ∀A F ⟩♯
  ∀A-intro f a h = f (η a , h)

------------------------------------------------------------------------
-- (A3) the constructible class of V⁺ through the stages of V♯ (Ω♯r, as today)

module Constructible (Ω♯r : Ω♯Resizing ℓ) where
  open import V.Ordinal {ℓ} Ω♯r using ( isTransV; IsOrd; IsOrdₚ )
  open import L.Constructible {ℓ} Ω♯r
    using ( Lset; Lset-trans; isL; Lset→isL )
  open import V.Ordinal.Linear {ℓ} Ω♯r using ( Tri; ord-tri )

  -- transitivity and ordinality are stable at ℓ+1, because membership has small copies
  stableTrans : (A : V♯) → ((isTransV A → ⊥₀) → ⊥₀) → isTransV A
  stableTrans A nn {x} {y} y∈x x∈A = stable (∈⁺ y A) λ k → nn λ t → k (t y∈x x∈A)

  stableIsOrd : (A : V♯) → ((IsOrd A → ⊥₀) → ⊥₀) → IsOrd A
  stableIsOrd A nn = stableTrans A (λ k → nn λ o → k (o .fst))
                   , λ x x∈A → stableTrans x λ k → nn λ o → k (o .snd x x∈A)

  Ord : V♯ → Ω⁺
  Ord A = mk (IsOrdₚ A) (stableIsOrd A)

  Ord⁺ : V⁺ → Ω⁺
  Ord⁺ = pull Ord

  -- constructible: in the ¬¬ sense, a member of the image of a stage with ordinal index
  isL⁺ : V⁺ → Ω⁺
  isL⁺ u = ∃⁺ λ α → Ord α ∧⁺ (u ∈ᵥ η (Lset α))

  isL→isL⁺ : (a : V♯) → ⟨ isL a ⟩ → ⟨ isL⁺ (η a) ⟩♯
  isL→isL⁺ a t k = ∥∥♯→¬¬ t (rec₁ isProp⊥ λ { (α , oα , m) →
    k ∣ α , oα , subst ⟨_⟩♯ (sym (η-mem a (Lset α))) (ᵗ→mem a (Lset α) m) ∣₁ })

  isL⁺→¬¬isL : (a : V♯) → ⟨ isL⁺ (η a) ⟩♯ → ((⟨ isL a ⟩ → ⊥₀) → ⊥₀)
  isL⁺→¬¬isL a h k = h (rec₁ isProp⊥ λ { (α , oα , m) →
    k (Lset→isL α oα a (mem→ᵗ a (Lset α) (subst ⟨_⟩♯ (η-mem a (Lset α)) m))) })

  -- the image of a transitive set is transitive in V⁺
  trans-η : (A : V♯) → isTransV A → (u v : V⁺) → ⟨ v ∈ᵥ u ⟩♯ → ⟨ u ∈ᵥ η A ⟩♯ → ⟨ v ∈ᵥ η A ⟩♯
  trans-η A tA u v m n = stable (v ∈ᵥ η A) λ k → cover∈ u A n λ { (a , e , a∈A) →
    cover∈ v a (subst (λ u → ⟨ v ∈ᵥ u ⟩♯) (sym e) m) λ { (b , e' , b∈a) →
      k (subst (λ v → ⟨ v ∈ᵥ η A ⟩♯) e'
          (subst ⟨_⟩♯ (sym (η-mem b A)) (ᵗ→mem b A (tA b∈a a∈A)))) } }

  isL⁺-trans : (u v : V⁺) → ⟨ v ∈ᵥ u ⟩♯ → ⟨ isL⁺ u ⟩♯ → ⟨ isL⁺ v ⟩♯
  isL⁺-trans u v m h k = h (rec₁ isProp⊥ λ { (α , oα , n) →
    k ∣ α , oα , trans-η (Lset α) (Lset-trans α) u v m n ∣₁ })

  open Subclass isL⁺ public renaming ( A to L⁺; isSetA to isSetL⁺; stableA to stableL⁺; E-A to E-L⁺ )

  𝒮ʟ⁺ : ZFStructure (ℓ-suc (ℓ-suc ℓ)) Ω⁺
  𝒮ʟ⁺ = record { S = L⁺ ; isSetS = isSetL⁺
               ; _≈ˢ_ = λ w w' → w .fst ≈ᵥ w' .fst ; _∈ˢ_ = λ w w' → w .fst ∈ᵥ w' .fst }

  ----------------------------------------------------------------------
  -- (A4) the least ordinal of a stable class of ordinals, as data, with no atom

  tri⁺ : (u v : V⁺) → ⟨ Ord⁺ u ⟩♯ → ⟨ Ord⁺ v ⟩♯
       → ((⟨ u ∈ᵥ v ⟩♯ ⊎ ((u ≡ v) ⊎ ⟨ v ∈ᵥ u ⟩♯)) → ⊥₀) → ⊥₀
  tri⁺ u v ou ov k = η-cover u λ { (a , e) → η-cover v λ { (b , e') →
    ∥∥♯→¬¬ (ord-tri a (ou a (≡→≈ᵥ {η a} {u} e)) b (ov b (≡→≈ᵥ {η b} {v} e')))
      (rec₁ isProp⊥ λ t → k (move a b e e' t)) } }
    where
    move : (a b : V♯) → η a ≡ u → η b ≡ v → Tri a b → ⟨ u ∈ᵥ v ⟩♯ ⊎ ((u ≡ v) ⊎ ⟨ v ∈ᵥ u ⟩♯)
    move a b e e' (inl m) = inl (subst (λ u → ⟨ u ∈ᵥ v ⟩♯) e (subst (λ v → ⟨ η a ∈ᵥ v ⟩♯) e'
      (subst ⟨_⟩♯ (sym (η-mem a b)) (ᵗ→mem a b m))))
    move a b e e' (inr (inl p)) = inr (inl (sym e ∙ cong η p ∙ e'))
    move a b e e' (inr (inr m)) = inr (inr (subst (λ v → ⟨ v ∈ᵥ u ⟩♯) e' (subst (λ u → ⟨ η b ∈ᵥ u ⟩♯) e
      (subst ⟨_⟩♯ (sym (η-mem b a)) (ᵗ→mem b a m)))))

  IsLeast : (V⁺ → Ω⁺) → V⁺ → Ω⁺
  IsLeast φ u = φ u ∧⁺ ∀X λ v → φ v ⇒⁺ ¬⁺ ((v ∈ᵥ u) .fst)

  leastOrd⁺ : (φ : V⁺ → Ω⁺) → ((u : V⁺) → ⟨ φ u ⟩♯ → ⟨ Ord⁺ u ⟩♯)
            → ((Σ[ u ∶ V⁺ ] ⟨ φ u ⟩♯ → ⊥₀) → ⊥₀) → Σ[ u ∶ V⁺ ] ⟨ IsLeast φ u ⟩♯
  leastOrd⁺ φ ord nn = E-V⁺ (IsLeast φ) unique exists
    where
    unique : (u u' : V⁺) → ⟨ IsLeast φ u ⟩♯ → ⟨ IsLeast φ u' ⟩♯ → u ≡ u'
    unique u u' (p , m) (p' , m') = stableV⁺ u u' λ k → tri⁺ u u' (ord u p) (ord u' p')
      (⊎-rec (∀ᵥ-elim {λ v → φ v ⇒⁺ ¬⁺ ((v ∈ᵥ u') .fst)} m' u p)
             (⊎-rec k (∀ᵥ-elim {λ v → φ v ⇒⁺ ¬⁺ ((v ∈ᵥ u) .fst)} m u' p')))
    -- if no least member existed, membership induction would empty the class
    none : ((Σ[ u ∶ V⁺ ] ⟨ IsLeast φ u ⟩♯) → ⊥₀) → (u : V⁺) → ⟨ φ u ⟩♯ → ⊥₀
    none k = ∈ᵥ-induction (λ u → ¬⁺ (φ u .fst)) λ u ih p → k (u , p , λ a q l → ih (η a) l q)
    exists : ((Σ[ u ∶ V⁺ ] ⟨ IsLeast φ u ⟩♯) → ⊥₀) → ⊥₀
    exists k = nn λ v → none k (v .fst) (v .snd)

------------------------------------------------------------------------
-- (A5) the least element of a sheafified well-order on a stable subclass, with no atom

module LeastSub (P : V⁺ → Ω⁺) (_<_ : Subclass.A P → Subclass.A P → hProp (ℓ-suc ℓ))
  (tri : (x y : Subclass.A P) → ((⟨ x < y ⟩ ⊎ ((x ≡ y) ⊎ ⟨ y < x ⟩)) → ⊥₀) → ⊥₀)
  (wf : Sheafified.WellFounded♯ (λ (x y : Subclass.A P) → ⟨ x < y ⟩) ℓ) where

  open Subclass P
  open Sheafified (λ (x y : A) → ⟨ x < y ⟩) ℓ using ( induction )

  -- induction into stable predicates, from the book's sheafified accessibility (SWO♯.wf∙)
  ind : (Z : A → Ω⁺) → ((x : A) → ((y : A) → ⟨ y < x ⟩ → ⟨ Z y ⟩♯) → ⟨ Z x ⟩♯) → (x : A) → ⟨ Z x ⟩♯
  ind Z = induction wf (λ x → Z x .fst) (λ x → lowerNull (Z x .fst) (Z x .snd))

  IsLeast : (A → Ω⁺) → A → Ω⁺
  IsLeast φ x = φ x ∧⁺ ∀A λ y → φ y ⇒⁺ ¬⁺ (y < x)

  least : (φ : A → Ω⁺) → ((Σ[ x ∶ A ] ⟨ φ x ⟩♯ → ⊥₀) → ⊥₀) → Σ[ x ∶ A ] ⟨ IsLeast φ x ⟩♯
  least φ nn = E-A (IsLeast φ) unique exists
    where
    unique : (x x' : A) → ⟨ IsLeast φ x ⟩♯ → ⟨ IsLeast φ x' ⟩♯ → x ≡ x'
    unique x x' (p , m) (p' , m') = stableA x x' λ k → tri x x'
      (⊎-rec (∀A-elim {λ y → φ y ⇒⁺ ¬⁺ (y < x')} m' x p)
             (⊎-rec k (∀A-elim {λ y → φ y ⇒⁺ ¬⁺ (y < x)} m x' p')))
    none : ((Σ[ x ∶ A ] ⟨ IsLeast φ x ⟩♯) → ⊥₀) → (x : A) → ⟨ φ x ⟩♯ → ⊥₀
    none k = ind (λ x → ¬⁺ (φ x .fst)) λ x ih p →
      k (x , p , ∀A-intro {λ y → φ y ⇒⁺ ¬⁺ (y < x)} λ y q l → ih y l q)
    exists : ((Σ[ x ∶ A ] ⟨ IsLeast φ x ⟩♯) → ⊥₀) → ⊥₀
    exists k = nn λ v → none k (v .fst) (v .snd)

------------------------------------------------------------------------
-- (A6) the small copy of the constructible class and the constructible subsets: sr, Ω♯r

-- separation by any stable predicate, from stable resizing (StableTruth (3), predicate form)
predSeparation⁺ : StableResizing ℓ → (a : V♯) (Q : V♯ → Ω⁺)
                → isContr (SetOf⁺ (λ x → ∈⁺ x a ∧⁺ Q x))
predSeparation⁺ sr a Q = realize⁺ _ (separate₀ Q₀ a)
  (λ x m → separate₀→ Q₀ x a m .fst , invEq (e x) (separate₀→ Q₀ x a m .snd))
  (λ x h → separate₀← Q₀ x a (h .fst) (equivFun (e x) (h .snd)))
  where
  sz : (x : V♯) → hasSize ℓ (Q x .fst)
  sz x = sr (Q x .fst) (Q x .snd)
  e : (x : V♯) → ⟨ Q x ⟩♯ ≃ ⟨ sz x .fst ⟩
  e x = sz x .snd
  Q₀ : V♯ → Ω♯ ℓ
  Q₀ x = code⁺ (Q x) (sz x)

module PowerL (sr : StableResizing ℓ) (Ω♯r : Ω♯Resizing ℓ) where
  open Constructible Ω♯r using ( isL⁺ )
  open Lift⁺ Ω♯r using ( power⁺ )

  -- the constructible class of V♯ and its small copy: the drop-in for Axioms.Power.Bound.rsz
  isL₀ : V♯ → Ω⁺
  isL₀ a = isL⁺ (η a)

  rsz : (a : V♯) → hasSize ℓ (isL₀ a .fst)
  rsz a = sr (isL₀ a .fst) (isL₀ a .snd)

  opaque
    unfolding memᵥ
    pow : V♯ → V♯
    pow a = power⁺ a .fst .fst
    𝒫L : (a : V♯) → Σ[ b ∶ V♯ ] ((x : V♯) → memᵥ x b ≡ (memᵥ x (pow a) ∧⁺ isL₀ x))
    𝒫L a = predSeparation⁺ sr (pow a) isL₀ .fst

  -- the set of constructible subsets of η a, realized in V⁺
  𝒫Lᵥ : (a : V♯) → isContr (SetOfᵥ (λ u → (u ∈ᵥ η (pow a)) ∧⁺ isL⁺ u))
  𝒫Lᵥ a = realizeᵥ _ (𝒫L a .fst) λ a' → 𝒫L a .snd a' ∙ cong (_∧⁺ isL₀ a') (sym (η-mem a' (pow a)))
