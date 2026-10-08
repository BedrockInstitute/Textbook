{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe D (positive, no assumption): the sheafified Bool is Ω₀, and both are large.
--
-- `Sh♯ X` is the sheafification of a set X for the ℓ-topology, as a HIT with the
-- same glue/glue-β/sep/trunc constructors as V♯.  Because `glue` quantifies over
-- `hProp ℓ`, the HIT lives at level ℓ+1 even for X = Bool: the ¬¬-sheafification
-- is nullification at the (large) family of all dense ℓ-propositions.
--   Bool♯ ≃ Ω₀            (the sheaf classifier is the sheafified 1+1, as in a Boolean topos)
--   isEssSmall Bool♯ ↔ isEssSmall Ω₀
--   isEssSmall Ω₀ is a null proposition    (so its ∃♯-form is itself)
--   WLEM at ℓ → isEssSmall Ω₀               (de Jong–Escardó, Prop. 2: WEM implies Ω¬¬-resizing)
--   isSheaf ℓ Bool → WLEM at ℓ              (Bool itself is a sheaf only under WLEM)

open import Base.Prelude

module BoolSheaf {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isDense; isNull; isSheaf; glueSheaf; glueSheaf-β; sepSheaf; isSheafFrom
        ; isSheafHProp♯; ⟨_⟩♯; null⊤; null⊥ )
open import Base.InternalClassical using ( decProp; denseDec )
open import LocallySmall {ℓ} using ( Ω₀; Ω₀≡; isSetΩ₀; glue₀; glue₀-β; sep₀; stable₀ )

open import Cubical.Data.Bool using ( Bool; true; false; true≢false; false≢true )
open import Cubical.Foundations.Prelude using ( isProp→PathP )
open import Cubical.Foundations.Path using ( isProp→SquareP )
open import Cubical.Foundations.Equiv using ( compEquiv; invEquiv; equivPathP; secEq; retEq )
open import Cubical.Foundations.Univalence using ( ua; ua→ )
open import Cubical.Data.Sigma using ( ΣPathP )

------------------------------------------------------------------------
-- Sheafification of a set, as a HIT

data Sh♯ {ℓx} (X : Type ℓx) : Type (ℓ-max ℓx (ℓ-suc ℓ)) where
  η      : X → Sh♯ X
  glue   : (P : hProp ℓ) → isDense P → (⟨ P ⟩ → Sh♯ X) → Sh♯ X
  glue-β : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Sh♯ X) (p : ⟨ P ⟩) → glue P d h ≡ h p
  sep    : (P : hProp ℓ) → isDense P → (x y : Sh♯ X) → (⟨ P ⟩ → x ≡ y) → x ≡ y
  trunc  : isSet (Sh♯ X)

module _ {ℓx ℓy} {X : Type ℓx} {Y : Type ℓy} (setY : isSet Y) (sY : isSheaf ℓ Y) (f : X → Y) where
  rec : Sh♯ X → Y
  rec (η x) = f x
  rec (glue P d h) = glueSheaf sY P d (λ p → rec (h p))
  rec (glue-β P d h p i) = glueSheaf-β sY P d (λ p → rec (h p)) p i
  rec (sep P d x y k i) = sepSheaf sY P d (rec x) (rec y) (λ p j → rec (k p j)) i
  rec (trunc x y p q i j) = setY (rec x) (rec y) (cong rec p) (cong rec q) i j

  rec-glue : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Sh♯ X) (p : ⟨ P ⟩)
           → rec (glue P d h) ≡ rec (h p)
  rec-glue P d h p = glueSheaf-β sY P d (λ p → rec (h p)) p

elimProp : ∀ {ℓx ℓz} {X : Type ℓx} {Z : Sh♯ X → Type ℓz} → ((s : Sh♯ X) → isProp (Z s))
         → ((x : X) → Z (η x))
         → ((P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Sh♯ X)
            → ((p : ⟨ P ⟩) → Z (h p)) → Z (glue P d h))
         → (s : Sh♯ X) → Z s
elimProp pZ e g (η x) = e x
elimProp pZ e g (glue P d h) = g P d h (λ p → elimProp pZ e g (h p))
elimProp pZ e g (glue-β P d h p i) =
  isProp→PathP (λ i → pZ (glue-β P d h p i))
    (g P d h (λ p → elimProp pZ e g (h p))) (elimProp pZ e g (h p)) i
elimProp pZ e g (sep P d x y k i) =
  isProp→PathP (λ i → pZ (sep P d x y k i)) (elimProp pZ e g x) (elimProp pZ e g y) i
elimProp pZ e g (trunc x y p q i j) =
  isProp→SquareP (λ i j → pZ (trunc x y p q i j))
    (λ _ → elimProp pZ e g x) (λ _ → elimProp pZ e g y)
    (cong (elimProp pZ e g) p) (cong (elimProp pZ e g) q) i j

isSheafSh♯ : ∀ {ℓx} (X : Type ℓx) → isSheaf ℓ (Sh♯ X)
isSheafSh♯ X = isSheafFrom glue glue-β sep

------------------------------------------------------------------------
-- Bool♯ ≃ Ω₀

Bool♯ : Type (ℓ-suc ℓ)
Bool♯ = Sh♯ Bool

⊤♭ ⊥♭ : Ω₀
⊤♭ = ⊤ , null⊤ ℓ
⊥♭ = ⊥ , null⊥ ℓ

bit : Bool → Ω₀
bit true  = ⊤♭
bit false = ⊥♭

toΩ₀ : Bool♯ → Ω₀
toΩ₀ = rec isSetΩ₀ (isSheafHProp♯ {ℓ} {ℓ}) bit

fromΩ₀ : Ω₀ → Bool♯
fromΩ₀ Q = glue (decProp (Q .fst)) (denseDec (Q .fst)) (⊎-rec (λ _ → η true) (λ _ → η false))

to-from : (Q : Ω₀) → toΩ₀ (fromΩ₀ Q) ≡ Q
to-from Q = Ω₀≡ fwd bwd
  where
  P = decProp (Q .fst)
  d = denseDec (Q .fst)
  h = ⊎-rec (λ _ → η true) (λ _ → η false)
  β : (s : ⟨ P ⟩) → toΩ₀ (fromΩ₀ Q) ≡ toΩ₀ (h s)
  β = rec-glue isSetΩ₀ (isSheafHProp♯ {ℓ} {ℓ}) bit P d h
  fwd : ⟨ toΩ₀ (fromΩ₀ Q) ⟩♯ → ⟨ Q ⟩♯
  fwd t = Q .snd P d which
    where
    which : ⟨ P ⟩ → ⟨ Q ⟩♯
    which (inl q)  = q
    which (inr nq) = ⊥*-rec (subst ⟨_⟩♯ (β (inr nq)) t)
  bwd : ⟨ Q ⟩♯ → ⟨ toΩ₀ (fromΩ₀ Q) ⟩♯
  bwd q = toΩ₀ (fromΩ₀ Q) .snd P d which
    where
    which : ⟨ P ⟩ → ⟨ toΩ₀ (fromΩ₀ Q) ⟩♯
    which (inl q')  = subst ⟨_⟩♯ (sym (β (inl q'))) tt*
    which (inr nq) = ⊥₀-rec (nq q)

from-to : (b : Bool♯) → fromΩ₀ (toΩ₀ b) ≡ b
from-to = elimProp (λ b → trunc _ b) ηCase glueCase
  where
  ηCase : (x : Bool) → fromΩ₀ (bit x) ≡ η x
  ηCase true = sep P d _ _ k
    where
    P = decProp (⊤ {ℓ})
    d = denseDec (⊤ {ℓ})
    h = ⊎-rec (λ _ → η true) (λ _ → η false)
    k : ⟨ P ⟩ → fromΩ₀ ⊤♭ ≡ η true
    k (inl t) = glue-β P d h (inl t)
    k (inr n) = ⊥₀-rec (n tt*)
  ηCase false = sep P d _ _ k
    where
    P = decProp (⊥ {ℓ})
    d = denseDec (⊥ {ℓ})
    h = ⊎-rec (λ _ → η true) (λ _ → η false)
    k : ⟨ P ⟩ → fromΩ₀ ⊥♭ ≡ η false
    k (inl t) = ⊥*-rec t
    k (inr n) = glue-β P d h (inr n)
  glueCase : (P : hProp ℓ) (d : isDense P) (h : ⟨ P ⟩ → Bool♯)
           → ((p : ⟨ P ⟩) → fromΩ₀ (toΩ₀ (h p)) ≡ h p)
           → fromΩ₀ (toΩ₀ (glue P d h)) ≡ glue P d h
  glueCase P d h ih = sep P d _ _ λ p →
    cong fromΩ₀ (rec-glue isSetΩ₀ (isSheafHProp♯ {ℓ} {ℓ}) bit P d h p) ∙ ih p ∙ sym (glue-β P d h p)

Bool♯≃Ω₀ : Bool♯ ≃ Ω₀
Bool♯≃Ω₀ = isoToEquiv (iso toΩ₀ fromΩ₀ to-from from-to)

------------------------------------------------------------------------
-- Smallness

isEssSmall : Type (ℓ-suc ℓ) → Type (ℓ-suc ℓ)
isEssSmall A = Σ[ X ∶ Type ℓ ] (X ≃ A)

isPropIsEssSmall : (A : Type (ℓ-suc ℓ)) → isProp (isEssSmall A)
isPropIsEssSmall A (X , e) (X' , e') =
  ΣPathP (ua f , equivPathP (ua→ λ s → sym (secEq e' (equivFun e s))))
  where
  f : X ≃ X'
  f = compEquiv e (invEquiv e')

essSmallBool♯→Ω₀ : isEssSmall Bool♯ → isEssSmall Ω₀
essSmallBool♯→Ω₀ (X , e) = X , compEquiv e Bool♯≃Ω₀

essSmallΩ₀→Bool♯ : isEssSmall Ω₀ → isEssSmall Bool♯
essSmallΩ₀→Bool♯ (X , e) = X , compEquiv e (invEquiv Bool♯≃Ω₀)

-- "Ω₀ is small" is a null proposition: its sheaf-existential form is itself
EssSmallΩ₀ : hProp (ℓ-suc ℓ)
EssSmallΩ₀ = isEssSmall Ω₀ , isPropIsEssSmall Ω₀

nullEssSmallΩ₀ : isNull ℓ EssSmallΩ₀
nullEssSmallΩ₀ P d h = X , isoToEquiv (iso to from sec ret)
  where
  X : Type ℓ
  X = (p : ⟨ P ⟩) → h p .fst
  e : (p : ⟨ P ⟩) → h p .fst ≃ Ω₀
  e p = h p .snd
  to : X → Ω₀
  to f = glue₀ P d (λ p → equivFun (e p) (f p))
  from : Ω₀ → X
  from Q p = invEq (e p) Q
  sec : (Q : Ω₀) → to (from Q) ≡ Q
  sec Q = cong (glue₀ P d) (funExt λ p → secEq (e p) Q)
        ∙ sep₀ P d (glue₀ P d (λ _ → Q)) Q (λ p → glue₀-β P d (λ _ → Q) p)
  ret : (f : X) → from (to f) ≡ f
  ret f = funExt λ p →
    cong (invEq (e p)) (glue₀-β P d (λ p' → equivFun (e p') (f p')) p) ∙ retEq (e p) (f p)

------------------------------------------------------------------------
-- Weak excluded middle at ℓ makes Ω₀ ≃ Bool, hence small (de Jong–Escardó, Prop. 2)

WLEM : Type (ℓ-suc ℓ)
WLEM = (Q : hProp ℓ) → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩

WLEM→essSmallΩ₀ : WLEM → isEssSmall Ω₀
WLEM→essSmallΩ₀ wlem = Lift {ℓ-zero} {ℓ} Bool , isoToEquiv (iso (λ b → bit (lower b)) enc sec ret)
  where
  dec : (Q : hProp ℓ) → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩ → Bool
  dec Q (inl _) = false
  dec Q (inr _) = true
  enc : Ω₀ → Lift Bool
  enc Q = lift (dec (Q .fst) (wlem (Q .fst)))
  sec : (Q : Ω₀) → bit (dec (Q .fst) (wlem (Q .fst))) ≡ Q
  sec Q = lemma (wlem (Q .fst))
    where
    lemma : (s : ⟨ ¬ Q .fst ⟩ ⊎ ⟨ ¬ ¬ Q .fst ⟩) → bit (dec (Q .fst) s) ≡ Q
    lemma (inl nq)  = Ω₀≡ ⊥*-rec (λ q → ⊥₀-rec (nq q))
    lemma (inr nnq) = Ω₀≡ (λ _ → stable₀ Q nnq) (λ _ → tt*)
  ret : (b : Lift Bool) → enc (bit (lower b)) ≡ b
  ret (lift true) = cong lift (lemma (wlem (⊤ {ℓ})))
    where
    lemma : (s : ⟨ ¬ (⊤ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊤ {ℓ}) ⟩) → dec (⊤ {ℓ}) s ≡ true
    lemma (inl n) = ⊥₀-rec (n tt*)
    lemma (inr _) = refl
  ret (lift false) = cong lift (lemma (wlem (⊥ {ℓ})))
    where
    lemma : (s : ⟨ ¬ (⊥ {ℓ}) ⟩ ⊎ ⟨ ¬ ¬ (⊥ {ℓ}) ⟩) → dec (⊥ {ℓ}) s ≡ false
    lemma (inl _)  = refl
    lemma (inr nn) = ⊥₀-rec (nn ⊥*-rec)

-- Conversely, Bool is itself an ℓ-sheaf only under weak excluded middle at ℓ
isSheafBool→WLEM : isSheaf ℓ Bool → WLEM
isSheafBool→WLEM s Q = caseBool g refl
  where
  P = decProp Q
  d = denseDec Q
  h : ⟨ P ⟩ → Bool
  h = ⊎-rec (λ _ → true) (λ _ → false)
  g : Bool
  g = glueSheaf s P d h
  β : (x : ⟨ P ⟩) → g ≡ h x
  β = glueSheaf-β s P d h
  caseBool : (b : Bool) → g ≡ b → ⟨ ¬ Q ⟩ ⊎ ⟨ ¬ ¬ Q ⟩
  caseBool true  e = inr λ nq → true≢false (sym e ∙ β (inr nq))
  caseBool false e = inl λ q  → false≢true (sym e ∙ β (inl q))
