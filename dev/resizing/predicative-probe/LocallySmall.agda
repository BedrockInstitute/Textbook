{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe 1 (positive, no resizing).
-- The sheaf hierarchy V♯ is locally small: its path types are equivalent to a
-- bisimulation relation valued in small, ¬¬-stable propositions. Consequently
-- membership `z ∈ᵗ v` is a small proposition for every z and v. Nothing here
-- assumes ΩResizing, Resizing, LEM or choice. This is the sheaf analogue of the
-- HoTT book's bisimulation lemma (Lemma 10.5.5) and of
-- Cubical.HITs.CumulativeHierarchy.Properties.identityPrinciple.

open import Base.Prelude

module LocallySmall {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; hProp♯; ⟨_⟩♯; hProp♯≡; isSetHProp♯; glueHProp♯; glueHProp♯-β
        ; sepHProp♯; stable→null; null¬; null∧; nullΠ; ∥_∥♯[_]; ∣_∣♯; squash♯; dense♯; rec♯ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; seteq; glue; glue-β; sep; trunc; _∈_; 𝒮ᵥ; elimProp )

open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

open import Cubical.Foundations.Equiv using ( fiber; propBiimpl→Equiv; equivΠCod )
open import Cubical.Foundations.HLevels using ( isPropΠ; isPropΠ2; isOfHLevel≃ )

------------------------------------------------------------------------
-- Small, ¬¬-stable truth values

-- ℓ-propositions that are null for dense ℓ-propositions.  At the same level,
-- nullness is the same as ¬¬-stability (stable₀ below and stable→null).
Ω₀ : Type (ℓ-suc ℓ)
Ω₀ = hProp♯ ℓ ℓ

isSetΩ₀ : isSet Ω₀
isSetΩ₀ = isSetHProp♯ ℓ ℓ

-- level-explicit versions of the sheaf operations on Ω₀ (the levels ℓ₀ = ℓ are
-- not determined by unification, because ℓ-max ℓ ℓ' = ℓ has several solutions)
Ω₀≡ : {A B : Ω₀} → (⟨ A ⟩♯ → ⟨ B ⟩♯) → (⟨ B ⟩♯ → ⟨ A ⟩♯) → A ≡ B
Ω₀≡ = hProp♯≡ {ℓ} {ℓ}

glue₀ : (P : hProp ℓ) → isDense P → (⟨ P ⟩ → Ω₀) → Ω₀
glue₀ = glueHProp♯ {ℓ} {ℓ}

glue₀-β : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Ω₀) (p : ⟨ P ⟩) → glue₀ P d h ≡ h p
glue₀-β = glueHProp♯-β {ℓ} {ℓ}

sep₀ : (P : hProp ℓ) → isDense P → (A B : Ω₀) → (⟨ P ⟩ → A ≡ B) → A ≡ B
sep₀ = sepHProp♯ {ℓ} {ℓ}

-- A null ℓ-proposition is ¬¬-stable: it is its own dense witness.
-- (Compare Base.InternalClassical.Classical.null→stable, which needs Resizing
-- because there the proposition lives one level above the dense ones.)
stable₀ : (A : Ω₀) → ((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯
stable₀ A nna = A .snd (A .fst) nna (λ a → a)

⊥ₚ : hProp ℓ-zero
⊥ₚ = ⊥₀ , isProp⊥

null⊥₀ : isNull ℓ ⊥ₚ
null⊥₀ P d h = d h

-- double negation of a small type
nn : Type ℓ → Ω₀
nn A = ¬ NA , null¬ ℓ NA
  where
  NA : hProp ℓ
  NA = (A → ⊥₀) , isPropΠ λ _ → isProp⊥

infixr 12 _∧₀_
_∧₀_ : Ω₀ → Ω₀ → Ω₀
A ∧₀ B = (A .fst ∧ B .fst) , null∧ ℓ (A .fst) (B .fst) (A .snd) (B .snd)

∀₀ : {X : Type ℓ} → (X → Ω₀) → Ω₀
∀₀ {X} F = (∀[ x ∶ X ] F x .fst) , nullΠ ℓ (λ x → F x .fst) (λ x → F x .snd)

------------------------------------------------------------------------
-- The bisimulation, first argument a `sett`

module Inner (X : Type ℓ) (r : X → V♯ → Ω₀) where

  Rel : (Y : Type ℓ) (iy : Y → V♯) → Ω₀
  Rel Y iy = (∀₀ λ x → nn (Σ[ y ∶ Y ] ⟨ r x (iy y) ⟩♯))
          ∧₀ (∀₀ λ y → nn (Σ[ x ∶ X ] ⟨ r x (iy y) ⟩♯))

  -- the relation is invariant under the sheaf-equal-image condition of seteq
  transfer : {Y Y' : Type ℓ} {iy : Y → V♯} {iy' : Y' → V♯}
           → ((y : Y) → ∥ fiber iy' (iy y) ∥♯[ ℓ ])
           → ((y' : Y') → ∥ fiber iy (iy' y') ∥♯[ ℓ ])
           → ⟨ Rel Y iy ⟩♯ → ⟨ Rel Y' iy' ⟩♯
  transfer {Y} {Y'} {iy} {iy'} f g (a , b) = a' , b'
    where
    a' : (x : X) → ((Σ[ y' ∶ Y' ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    a' x k = a x λ u → rec♯ ⊥ₚ null⊥₀
      (λ v → k (v .fst , subst (λ w → ⟨ r x w ⟩♯) (sym (v .snd)) (u .snd))) (f (u .fst))
    b' : (y' : Y') → ((Σ[ x ∶ X ] ⟨ r x (iy' y') ⟩♯) → ⊥₀) → ⊥₀
    b' y' k = rec♯ ⊥ₚ null⊥₀
      (λ v → b (v .fst) λ u → k (u .fst , subst (λ w → ⟨ r (u .fst) w ⟩♯) (v .snd) (u .snd))) (g y')

  inner : V♯ → Ω₀
  inner (sett Y iy) = Rel Y iy
  inner (seteq Y Y' iy iy' f g i) =
    Ω₀≡ {A = Rel Y iy} {B = Rel Y' iy'} (transfer f g) (transfer g f) i
  inner (glue P d h) = glue₀ P d (λ p → inner (h p))
  inner (glue-β P d h p i) = glue₀-β P d (λ p → inner (h p)) p i
  inner (sep P d x y k i) = sep₀ P d (inner x) (inner y) (λ p j → inner (k p j)) i
  inner (trunc x y p q i j) =
    isSetΩ₀ (inner x) (inner y) (λ k → inner (p k)) (λ k → inner (q k)) i j

-- `inner` only depends on the family r up to sheaf-equal images.
module _ (X : Type ℓ) (r : X → V♯ → Ω₀) (X' : Type ℓ) (r' : X' → V♯ → Ω₀)
         (H  : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ])
         (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ]) where

  private
    fwd : (Y : Type ℓ) (iy : Y → V♯) → ⟨ Inner.Rel X r Y iy ⟩♯ → ⟨ Inner.Rel X' r' Y iy ⟩♯
    fwd Y iy (a , b) = a' , b'
      where
      a' : (x' : X') → ((Σ[ y ∶ Y ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
      a' x' k = rec♯ ⊥ₚ null⊥₀
        (λ v → a (v .fst) λ u → k (u .fst , subst (λ R → ⟨ R (iy (u .fst)) ⟩♯) (v .snd) (u .snd)))
        (H' x')
      b' : (y : Y) → ((Σ[ x' ∶ X' ] ⟨ r' x' (iy y) ⟩♯) → ⊥₀) → ⊥₀
      b' y k = b y λ u → rec♯ ⊥ₚ null⊥₀
        (λ v → k (v .fst , subst (λ R → ⟨ R (iy y) ⟩♯) (sym (v .snd)) (u .snd)))
        (H (u .fst))

  innerExt→ : (y : V♯) → ⟨ Inner.inner X r y ⟩♯ → ⟨ Inner.inner X' r' y ⟩♯
  innerExt→ = elimProp (λ y → isPropΠ λ _ → ⟨ Inner.inner X' r' y .fst ⟩isProp)
    (λ Y iy _ → fwd Y iy)
    (λ P d h ih s p → ih p (s p))

module _ (X : Type ℓ) (r : X → V♯ → Ω₀) (X' : Type ℓ) (r' : X' → V♯ → Ω₀)
         (H  : (x : X) → ∥ Σ[ x' ∶ X' ] (r' x' ≡ r x) ∥♯[ ℓ ])
         (H' : (x' : X') → ∥ Σ[ x ∶ X ] (r x ≡ r' x') ∥♯[ ℓ ]) where

  innerExt : (y : V♯) → Inner.inner X r y ≡ Inner.inner X' r' y
  innerExt y = Ω₀≡ (innerExt→ X r X' r' H H' y) (innerExt→ X' r' X r H' H y)

------------------------------------------------------------------------
-- The bisimulation

infix 20 _~_
_~_ : V♯ → V♯ → Ω₀
sett X ix ~ y = Inner.inner X (λ x → ix x ~_) y
seteq X X' ix ix' f g i ~ y =
  innerExt X (λ x → ix x ~_) X' (λ x' → ix' x' ~_) H H' y i
  where
  -- local recursion on the sheaf truncation keeps the termination checker
  -- happy, as in Cubical.HITs.CumulativeHierarchy.Base.elim
  H : (x : X) → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
  H x = localRec (f x)
    where
    localRec : ∥ fiber ix' (ix x) ∥♯[ ℓ ] → ∥ Σ[ x' ∶ X' ] ((ix' x' ~_) ≡ (ix x ~_)) ∥♯[ ℓ ]
    localRec ∣ x' , p ∣♯ = ∣ x' , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (dense♯ P d h) = dense♯ P d (λ p → localRec (h p))
  H' : (x' : X') → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
  H' x' = localRec (g x')
    where
    localRec : ∥ fiber ix (ix' x') ∥♯[ ℓ ] → ∥ Σ[ x ∶ X ] ((ix x ~_) ≡ (ix' x' ~_)) ∥♯[ ℓ ]
    localRec ∣ x , p ∣♯ = ∣ x , (λ j z → p j ~ z) ∣♯
    localRec (squash♯ s t j) = squash♯ (localRec s) (localRec t) j
    localRec (dense♯ P d h) = dense♯ P d (λ p → localRec (h p))
glue P d h ~ y = glue₀ P d (λ p → h p ~ y)
glue-β P d h p i ~ y = glue₀-β P d (λ p → h p ~ y) p i
sep P d x x' k i ~ y = sep₀ P d (x ~ y) (x' ~ y) (λ p j → k p j ~ y) i
trunc x x' p q i j ~ y = isSetΩ₀ (x ~ y) (x' ~ y) (λ k → p k ~ y) (λ k → q k ~ y) i j

------------------------------------------------------------------------
-- Bisimulation is equality

-- a glued second argument
~glue : (x : V♯) (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
      → (x ~ glue P d h) ≡ glue₀ P d (λ p → x ~ h p)
~glue = elimProp (λ x → isPropΠ3 λ P d h → isSetΩ₀ _ _)
  (λ X ix _ P d h → refl)
  (λ Q e h' ih P d h →
    cong (glue₀ Q e) (funExt λ q → ih q P d h)
    ∙ Ω₀≡ (λ s p q → s q p) (λ s q p → s p q))
  where open import Cubical.Foundations.HLevels using ( isPropΠ3 )

~refl : (x : V♯) → ⟨ x ~ x ⟩♯
~refl = elimProp (λ x → ⟨ (x ~ x) .fst ⟩isProp)
  (λ X ix ih → (λ x k → k (x , ih x)) , (λ x k → k (x , ih x)))
  (λ P d h ih p → subst ⟨_⟩♯ (sym (~glue (h p) P d h))
     (λ p' → subst (λ z → ⟨ h p ~ z ⟩♯) (cong h (⟨ P ⟩isProp p p')) (ih p)))

≡→~ : {x y : V♯} → x ≡ y → ⟨ x ~ y ⟩♯
≡→~ {x} p = subst (λ z → ⟨ x ~ z ⟩♯) p (~refl x)

~→≡ : (x y : V♯) → ⟨ x ~ y ⟩♯ → x ≡ y
~→≡ = elimProp (λ x → isPropΠ2 λ y _ → trunc x y) settCase glueCase
  where
  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
           → ((p : ⟨ P ⟩) (y : V♯) → ⟨ h p ~ y ⟩♯ → h p ≡ y)
           → (y : V♯) → ⟨ glue P d h ~ y ⟩♯ → glue P d h ≡ y
  glueCase P d h ih y s = sep P d (glue P d h) y λ p → glue-β P d h p ∙ ih p y (s p)

  settCase : (X : Type ℓ) (ix : X → V♯)
           → ((x : X) (y : V♯) → ⟨ ix x ~ y ⟩♯ → ix x ≡ y)
           → (y : V♯) → ⟨ sett X ix ~ y ⟩♯ → sett X ix ≡ y
  settCase X ix ih = elimProp (λ y → isPropΠ λ _ → trunc _ y) settsett settglue
    where
    settsett : (Y : Type ℓ) (iy : Y → V♯) → ((y : Y) → ⟨ sett X ix ~ iy y ⟩♯ → sett X ix ≡ iy y)
             → ⟨ sett X ix ~ sett Y iy ⟩♯ → sett X ix ≡ sett Y iy
    settsett Y iy _ (a , b) = seteq X Y ix iy fw bw
      where
      fw : (x : X) → ∥ fiber iy (ix x) ∥♯[ ℓ ]
      fw x = dense♯ ∥ Σ[ y ∶ Y ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → a x λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , sym (ih x (iy (u .fst)) (u .snd)) ∣♯)
      bw : (y : Y) → ∥ fiber ix (iy y) ∥♯[ ℓ ]
      bw y = dense♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ iy y ⟩♯ ∥ₚ (λ k → b y λ u → k ∣ u ∣₁)
        (rec₁ squash♯ λ u → ∣ u .fst , ih (u .fst) (iy y) (u .snd) ∣♯)
    settglue : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → V♯)
             → ((p : ⟨ P ⟩) → ⟨ sett X ix ~ h p ⟩♯ → sett X ix ≡ h p)
             → ⟨ sett X ix ~ glue P d h ⟩♯ → sett X ix ≡ glue P d h
    settglue P d h ihy s = sep P d (sett X ix) (glue P d h) λ p → ihy p (s p) ∙ sym (glue-β P d h p)

≡≃~ : (x y : V♯) → (x ≡ y) ≃ ⟨ x ~ y ⟩♯
≡≃~ x y = propBiimpl→Equiv (trunc x y) ⟨ (x ~ y) .fst ⟩isProp ≡→~ (~→≡ x y)

-- V♯ is locally small: every path type is equivalent to an ℓ-proposition.
locallySmall : (x y : V♯) → Σ[ Q ∶ hProp ℓ ] ((x ≡ y) ≃ ⟨ Q ⟩)
locallySmall x y = (x ~ y) .fst , ≡≃~ x y

------------------------------------------------------------------------
-- Membership is small

isSmallProp : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isSmallProp A = Σ[ Q ∶ hProp ℓ ] (A ≃ ⟨ Q ⟩)

isPropIsSmallProp : (A : Type (ℓ-suc ℓ)) → isProp A → isProp (isSmallProp A)
isPropIsSmallProp A pA (Q , e) (Q' , e') =
  Σ≡Prop (λ Q → isOfHLevel≃ 1 pA ⟨ Q ⟩isProp)
         (⇔toPath (λ q → equivFun e' (invEq e q)) (λ q' → equivFun e (invEq e' q')))

isProp∈ : (z v : V♯) → isProp (z ∈ᵗ v)
isProp∈ z v = (z ∈ v) .fst .snd

-- membership in a `sett` is the double negation of a small type
∈sett≃ : (z : V♯) (X : Type ℓ) (ix : X → V♯)
       → (z ∈ᵗ sett X ix) ≃ ⟨ nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) ⟩♯
∈sett≃ z X ix = propBiimpl→Equiv squash♯ (isPropΠ λ _ → isProp⊥) to from
  where
  to : z ∈ᵗ sett X ix → ((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀
  to m k = rec♯ ⊥ₚ null⊥₀ (λ u → k (u .fst , ≡→~ (u .snd))) m
  from : (((Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) → ⊥₀) → ⊥₀) → z ∈ᵗ sett X ix
  from nnu = dense♯ ∥ Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯ ∥ₚ (λ k → nnu λ u → k ∣ u ∣₁)
    (rec₁ squash♯ λ u → ∣ u .fst , ~→≡ _ _ (u .snd) ∣♯)

∈-small : (z v : V♯) → isSmallProp (z ∈ᵗ v)
∈-small z = elimProp (λ v → isPropIsSmallProp (z ∈ᵗ v) (isProp∈ z v))
  (λ X ix _ → nn (Σ[ x ∶ X ] ⟨ ix x ~ z ⟩♯) .fst , ∈sett≃ z X ix)
  (λ P d h ih → (∀[ p ∶ ⟨ P ⟩ ] ih p .fst) , equivΠCod λ p → ih p .snd)

-- the small membership proposition is null (hence ¬¬-stable)
∈-smallNull : (z v : V♯) → isNull ℓ (∈-small z v .fst)
∈-smallNull z v P d f =
  equivFun e ((z ∈ v) .snd P d λ p → invEq e (f p))
  where e = ∈-small z v .snd
