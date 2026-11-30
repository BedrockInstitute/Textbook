{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-14, canonicity of V♯): is the sheaf hierarchy V♯ the
-- nullification ○V of the HoTT-book cumulative hierarchy V (the cubical
-- library's Cubical.HITs.CumulativeHierarchy) at the irrefutable propositions
-- of level ℓ?  If it were, V♯ would be "the ¬¬-sheafification of V" as a type,
-- and its gluing constructors would be explained by a single universal
-- property of the library.  Checked facts:
--   (A) The book's sheaf condition isSheaf ℓ agrees with the library's isNull
--       for the family of irrefutable propositions of level ℓ, so V♯ is ○-modal
--       and the canonical map ι : V → V♯ (sett ↦ sett, ∥∥₁ ↦ ∥∥♯) extends to a
--       comparison map ι̂ : ○V → V♯ with ι̂ ∘ η = ι.
--   (B) If ι̂ is injective (in particular, if it is an equivalence) then the
--       double negation shift holds for every family of propositions of level
--       ℓ over a type of level ℓ: ∀ a. ¬¬ Q a implies ¬¬ ∀ a. Q a.  Over ℕ this
--       is DNS, a principle independent of constructive type theory (it fails
--       in the sheaf topos over ℚ, where countably many dense opens can have
--       empty intersection).  Hence "V♯ ≃ ○V" is not provable: V♯ is the
--       sheafification of V as a ZF-algebra, not as a type.  The reason is the
--       one of the stable reading: ○ does not commute with Π over small types,
--       and a V♯-set presented over X has no local presentation over X in V.
open import Base.Prelude
module NullifiedV {ℓ : Level} where

open import Cubical.Foundations.Equiv using ( fiber; isEquiv; invEq; retEq )
open import Cubical.Foundations.Equiv.PathSplit using ( fromIsEquiv; toIsEquiv )
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.CumulativeHierarchy.Base as C
import Cubical.HITs.Nullification as N
open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isSheaf; isNull; hProp♯; ⟨_⟩♯; isSheafHProp♯; stable→null
        ; ∥_∥♯[_]; ∣_∣♯; squash♯; irrefutable♯ )
open import V.Hierarchy {ℓ} using ( V♯; sett; seteq; trunc; isSheafV♯ )

------------------------------------------------------------------------
-- (A) The tests, the nullification, and the comparison map

Test : Type (ℓ-suc ℓ)
Test = Σ[ P ∶ hProp ℓ ] isIrrefutable P

S : Test → Type ℓ
S T = ⟨ T .fst ⟩

○ : ∀ {ℓ'} → Type ℓ' → Type (ℓ-max (ℓ-suc ℓ) ℓ')
○ = N.Null S

η : ∀ {ℓ'} {A : Type ℓ'} → A → ○ A
η = N.∣_∣

-- The book's sheaves for level ℓ are exactly the S-null types of the library.
isSheaf→isNull : ∀ {ℓ'} {Y : Type ℓ'} → isSheaf ℓ Y → N.isNull S Y
isSheaf→isNull sh (P , d) = fromIsEquiv _ (sh P d)

isNull→isSheaf : ∀ {ℓ'} {Y : Type ℓ'} → N.isNull S Y → isSheaf ℓ Y
isNull→isSheaf nl P d = toIsEquiv _ (nl (P , d))

V : Type (ℓ-suc ℓ)
V = C.V ℓ

∥∥₁→∥∥♯ : ∀ {ℓ'} {X : Type ℓ'} → PT.∥ X ∥₁ → ∥ X ∥♯[ ℓ ]
∥∥₁→∥∥♯ = PT.rec squash♯ ∣_∣♯

-- ι sends sett to sett and the truncated witnesses of seteq to sheaf witnesses.
ιElim : C.ElimSet {Z = λ (_ : V) → V♯} (λ _ → trunc)
ιElim = record
  { ElimSett = λ X ix rc → sett X rc
  ; ElimEq   = λ X₁ X₂ ix₁ ix₂ eq rc₁ rc₂ h₁ h₂ →
      seteq X₁ X₂ rc₁ rc₂
        (λ a → ∥∥₁→∥∥♯ (PT.map (λ { ((b , _) , p) → b , p }) (h₁ a)))
        (λ b → ∥∥₁→∥∥♯ (PT.map (λ { ((a , _) , p) → a , p }) (h₂ b)))
  }

ι : V → V♯
ι = C.elim ιElim

ι̂ : ○ V → V♯
ι̂ = N.rec (isSheaf→isNull isSheafV♯) ι

ι̂∘η : (x : V) → ι̂ (η x) ≡ ι x
ι̂∘η x = refl

------------------------------------------------------------------------
-- (B) Injectivity of ι̂ implies the double negation shift at level ℓ

Shift : Type (ℓ-suc ℓ)
Shift = (A : Type ℓ) (Q : A → hProp ℓ)
      → (∀ a → isIrrefutable (Q a)) → isIrrefutable (∀[ a ∶ A ] Q a)

DNS : Type (ℓ-suc ℓ)
DNS = (Q : ℕ → hProp ℓ) → (∀ n → isIrrefutable (Q n)) → isIrrefutable (∀[ n ∶ ℕ ] Q n)

Injective : Type (ℓ-suc ℓ)
Injective = (u v : ○ V) → ι̂ u ≡ ι̂ v → u ≡ v

-- The two sets: X A = { {∅} : a ∈ A } and Y A Q = { {∅ | Q a} : a ∈ A }.
𝟙 : hProp ℓ
𝟙 = ⊤* , isProp⊤*

∅ᶜ : V
∅ᶜ = C.sett (⊥* {ℓ}) ⊥*-rec

one : hProp ℓ → V
one P = C.sett ⟨ P ⟩ (λ _ → ∅ᶜ)

X : Type ℓ → V
X A = C.sett A (λ _ → one 𝟙)

Y : (A : Type ℓ) → (A → hProp ℓ) → V
Y A Q = C.sett A (λ a → one (Q a))

-- In V♯, {∅ | P} = {∅} as soon as P holds, so irrefutable P suffices for the
-- sheaf existential: ι (X A) and ι (Y A Q) are equal under ∀ a. ¬¬ Q a.
one≡ : (P : hProp ℓ) → ⟨ P ⟩ → ι (one P) ≡ ι (one 𝟙)
one≡ P p = seteq ⟨ P ⟩ ⟨ 𝟙 ⟩ (λ _ → ι ∅ᶜ) (λ _ → ι ∅ᶜ)
  (λ _ → ∣ tt* , refl ∣♯) (λ _ → ∣ p , refl ∣♯)

ιX≡ιY : (A : Type ℓ) (Q : A → hProp ℓ) → (∀ a → isIrrefutable (Q a))
      → ι (X A) ≡ ι (Y A Q)
ιX≡ιY A Q d = seteq A A (λ _ → ι (one 𝟙)) (λ a → ι (one (Q a)))
  (λ a → irrefutable♯ (Q a) (d a) λ q → ∣ a , one≡ (Q a) q ∣♯)
  (λ a → irrefutable♯ (Q a) (d a) λ q → ∣ a , sym (one≡ (Q a) q) ∣♯)

-- In ○V, equal images of η are locally equal in V: the predicate "locally
-- equal to x" is a null proposition, so it extends along η.
locallyEqual : V → ○ V → hProp♯ ℓ (ℓ-suc ℓ)
locallyEqual x = N.rec (isSheaf→isNull (isSheafHProp♯ {ℓ} {ℓ-suc ℓ}))
  λ z → let E = ¬ ¬ ((x ≡ z) , C.setIsSet x z)
        in E , stable→null ℓ E (λ h n → h λ k → k n)

η≡→¬¬≡ : (x y : V) → η x ≡ η y → isIrrefutable ((x ≡ y) , C.setIsSet x y)
η≡→¬¬≡ x y p = subst (λ w → ⟨ locallyEqual x w ⟩♯) p (λ k → k refl)

-- In V, X A = Y A Q forces every Q a: {∅ | Q a} is a member of Y A Q, hence
-- of X A, hence equals {∅}, hence contains ∅, which is a proof of Q a.
X≡Y→Q : (A : Type ℓ) (Q : A → hProp ℓ) → X A ≡ Y A Q → ∀ a → ⟨ Q a ⟩
X≡Y→Q A Q p a = PT.rec (Q a .snd) step m₂
  where
  m₁ : ⟨ one (Q a) C.∈ Y A Q ⟩
  m₁ = PT.∣ a , refl ∣₁
  m₂ : ⟨ one (Q a) C.∈ X A ⟩
  m₂ = subst (λ z → ⟨ one (Q a) C.∈ z ⟩) (sym p) m₁
  step : Σ[ _ ∶ A ] one 𝟙 ≡ one (Q a) → ⟨ Q a ⟩
  step (_ , e) = PT.rec (Q a .snd) fst
    (subst (λ z → ⟨ ∅ᶜ C.∈ z ⟩) e PT.∣ tt* , refl ∣₁)

injective→Shift : Injective → Shift
injective→Shift inj A Q d nq =
  η≡→¬¬≡ (X A) (Y A Q) (inj _ _ (ιX≡ιY A Q d)) λ e → nq (X≡Y→Q A Q e)

injective→DNS : Injective → DNS
injective→DNS inj Q d nq =
  injective→Shift inj (Lift ℕ) (λ n → Q (lower n)) (λ n → d (lower n)) λ f → nq λ n → f (lift n)

equiv→DNS : isEquiv ι̂ → DNS
equiv→DNS e = injective→DNS λ u v p →
  sym (retEq (ι̂ , e) u) ∙ cong (invEq (ι̂ , e)) p ∙ retEq (ι̂ , e) v
