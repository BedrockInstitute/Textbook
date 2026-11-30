{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-13, sealed universes): can an impredicative universe of
-- propositions be "sealed" inside a construction of predicative Cubical Agda,
-- the way classical logic is sealed in the ¬¬-sheaves?  Two checked facts:
--   (A) Under either atom of the book, StableResizing ℓ or Ω♯Resizing ℓ, the
--       stable truth values Ω♯ ℓ are closed under quantification over their own
--       predicates on ℕ (SecondOrderClosure).  This is the closure that
--       interprets classical second-order arithmetic through ¬¬-stable
--       propositions and subsets (Swan's argument, de Jong and Escardó 2026,
--       Section 2.3), so each atom alone has at least the consistency strength
--       of Z₂; with Rathjen 2017, Cor. 6.7 (MLTT + UA is far below Z₂) none of
--       them is provable, nor obtainable by any ⊥-preserving interpretation.
--       Via NullResizing→StableResizing and Description→StableResizing this
--       covers nr, PropResizing and Description as well; via WLEM→Ω♯Resizing
--       also WLEM one level up.
--   (B) A "sealed universe" of propositions, i.e. a subuniverse U ⊆ hProp ℓ
--       containing ⊥ and closed under Π over small families (as the modal
--       propositions of every ⊥-preserving reflective subuniverse are), is
--       small exactly when Ω♯Resizing ℓ holds.  So no sealing whatsoever makes
--       a small impredicative Prop appear: the smallest such universe is the
--       stable one, and its smallness is the atom Ω♯r itself.
open import Base.Prelude
module SealedUniverse where

open import Cubical.Foundations.Equiv
  using ( propBiimpl→Equiv; invEquiv; compEquiv; secEq )
open import Base.DoubleNegationSheaf using ( isNull; isPropIsNull; stable→null; Ω♯; ⟨_⟩♯ )
open import Base.InternalClassical using ( null→stable; hasSize )
open import Base.Resizing using ( StableResizing; Ω♯Resizing; isEssSmall )
open import Cubical.Data.Sigma using ( Σ-cong-equiv-fst; Σ-cong-equiv-snd )

------------------------------------------------------------------------
-- Stability at the proposition's own level, as a small type

Stable : ∀ {ℓ} → hProp ℓ → Type ℓ
Stable Q = ⟨ ¬ ¬ Q ⟩ → ⟨ Q ⟩

isPropStable : ∀ {ℓ} (Q : hProp ℓ) → isProp (Stable Q)
isPropStable Q = isProp→ (Q .snd)

stableΠ : ∀ {ℓa ℓ} {A : Type ℓa} (Q : A → hProp ℓ)
        → (∀ a → Stable (Q a)) → Stable (∀[ a ∶ A ] Q a)
stableΠ Q st nn a = st a λ nq → nn λ f → nq (f a)

stableEquiv : ∀ {ℓa ℓb} (P : hProp ℓa) (Q : hProp ℓb) → ⟨ P ⟩ ≃ ⟨ Q ⟩ → Stable P → Stable Q
stableEquiv P Q e st nn = equivFun e (st λ np → nn λ q → np (invEq e q))

stable⊥ : ∀ {ℓ} → Stable (⊥ {ℓ})
stable⊥ nn = ⊥₀-rec (nn ⊥*-rec)

------------------------------------------------------------------------
-- (A) Second-order closure of the stable truth values

-- "Ω♯ ℓ is closed under ∀ over its own predicates on ℕ": for every ambient
-- operator F on predicates there is a stable truth value at level ℓ equivalent
-- to (X : ℕ → Ω♯ ℓ) → F X.  (The latter lives at level ℓ-suc ℓ.)
SecondOrderClosure : (ℓ : Level) → Type (ℓ-suc ℓ)
SecondOrderClosure ℓ =
  (F : (ℕ → Ω♯ ℓ) → Ω♯ ℓ) → Σ[ Q ∶ Ω♯ ℓ ] (⟨ Q ⟩♯ ≃ ((X : ℕ → Ω♯ ℓ) → ⟨ F X ⟩♯))

module _ {ℓ : Level} where

  -- From stable resizing: the quantified proposition is stable, so it has a
  -- copy one level down, and the copy is stable.
  StableResizing→SecondOrderClosure : StableResizing ℓ → SecondOrderClosure ℓ
  StableResizing→SecondOrderClosure sr F = (Q , stable→null ℓ Q stQ) , invEquiv e
    where
    A : hProp (ℓ-suc ℓ)
    A = ∀[ X ∶ (ℕ → Ω♯ ℓ) ] F X .fst
    stA : Stable A
    stA = stableΠ (λ X → F X .fst) (λ X → null→stable (F X))
    copy : hasSize ℓ A
    copy = sr A (stable→null (ℓ-suc ℓ) A stA)
    Q : hProp ℓ
    Q = copy .fst
    e : ⟨ A ⟩ ≃ ⟨ Q ⟩
    e = copy .snd
    stQ : Stable Q
    stQ = stableEquiv A Q e stA

  -- From Ω♯-resizing: quantify over the small copy of the predicates instead.
  Ω♯Resizing→SecondOrderClosure : Ω♯Resizing ℓ → SecondOrderClosure ℓ
  Ω♯Resizing→SecondOrderClosure (X₀ , e₀) F =
    (A , stable→null ℓ A stA) ,
    propBiimpl→Equiv (A .snd) (isPropΠ λ X → ⟨ F X .fst ⟩isProp) to from
    where
    lift₀ : (ℕ → X₀) → (ℕ → Ω♯ ℓ)
    lift₀ x n = equivFun e₀ (x n)
    A : hProp ℓ
    A = ∀[ x ∶ (ℕ → X₀) ] F (lift₀ x) .fst
    stA : Stable A
    stA = stableΠ (λ x → F (lift₀ x) .fst) (λ x → null→stable (F (lift₀ x)))
    to : ⟨ A ⟩ → (X : ℕ → Ω♯ ℓ) → ⟨ F X ⟩♯
    to a X = subst (λ Y → ⟨ F Y ⟩♯) (funExt λ n → secEq e₀ (X n)) (a λ n → invEq e₀ (X n))
    from : ((X : ℕ → Ω♯ ℓ) → ⟨ F X ⟩♯) → ⟨ A ⟩
    from f x = f (lift₀ x)

------------------------------------------------------------------------
-- (B) Sealed universes of propositions

-- A subuniverse of the propositions at level ℓ that contains ⊥ and is closed
-- under Π over small families.  The modal propositions of any reflective
-- subuniverse with ⊥ modal form one (modal types are closed under Π); the
-- stable propositions are the instance of ¬¬.  Decidable propositions are
-- not an instance: Π over an arbitrary small type does not preserve
-- decidability.
record PropUniverse (ℓ : Level) : Type (ℓ-suc ℓ) where
  field
    U   : hProp ℓ → hProp ℓ
    ⊥∈U : ⟨ U ⊥ ⟩
    Π∈U : {A : Type ℓ} (B : A → hProp ℓ) → (∀ a → ⟨ U (B a) ⟩) → ⟨ U (∀[ a ∶ A ] B a) ⟩

  Carrier : Type (ℓ-suc ℓ)
  Carrier = Σ[ Q ∶ hProp ℓ ] ⟨ U Q ⟩

  -- Every negation is in U, hence every stable proposition.
  ¬∈U : (P : hProp ℓ) → ⟨ U (¬ P) ⟩
  ¬∈U P = subst (λ R → ⟨ U R ⟩) path (Π∈U (λ _ → ⊥) (λ _ → ⊥∈U))
    where
    path : (∀[ _ ∶ ⟨ P ⟩ ] ⊥ {ℓ}) ≡ ¬ P
    path = ⇔toPath (λ f p → ⊥*-rec (f p)) (λ f p → ⊥₀-rec (f p))

  stable∈U : (Q : hProp ℓ) → Stable Q → ⟨ U Q ⟩
  stable∈U Q st = subst (λ R → ⟨ U R ⟩) (⇔toPath st (λ q nq → nq q)) (¬∈U (¬ Q))

  -- The stable truth values are the stable members of U.
  Ω♯≃stableCarrier : Ω♯ ℓ ≃ (Σ[ q ∶ Carrier ] Stable (q .fst))
  Ω♯≃stableCarrier = isoToEquiv (iso f g sec ret)
    where
    f : Ω♯ ℓ → Σ[ q ∶ Carrier ] Stable (q .fst)
    f (Q , n) = (Q , stable∈U Q (null→stable (Q , n))) , null→stable (Q , n)
    g : Σ[ q ∶ Carrier ] Stable (q .fst) → Ω♯ ℓ
    g ((Q , _) , st) = Q , stable→null ℓ Q st
    sec : ∀ x → f (g x) ≡ x
    sec ((Q , u) , st) =
      Σ≡Prop (λ q → isPropStable (q .fst)) (Σ≡Prop (λ R → ⟨ U R ⟩isProp) refl)
    ret : ∀ x → g (f x) ≡ x
    ret (Q , n) = Σ≡Prop (isPropIsNull ℓ) refl

  -- A small sealed universe gives Ω♯-resizing.
  small→Ω♯Resizing : isEssSmall Carrier → Ω♯Resizing ℓ
  small→Ω♯Resizing (X , e) =
    (Σ[ x ∶ X ] Stable (equivFun e x .fst)) ,
    invEquiv (Ω♯≃stableCarrier ≃∘ invEquiv (Σ-cong-equiv-fst e))
    where
    _≃∘_ : ∀ {ℓa ℓb ℓc} {A : Type ℓa} {B : Type ℓb} {C : Type ℓc} → A ≃ B → B ≃ C → A ≃ C
    a ≃∘ b = compEquiv a b

open PropUniverse using ( small→Ω♯Resizing )

-- Conversely the stable propositions form a sealed universe, small under Ω♯r.
stableUniverse : (ℓ : Level) → PropUniverse ℓ
stableUniverse ℓ = record
  { U   = λ Q → Stable Q , isPropStable Q
  ; ⊥∈U = stable⊥
  ; Π∈U = λ B → stableΠ B }

Ω♯Resizing→smallStableUniverse : ∀ {ℓ} → Ω♯Resizing ℓ → isEssSmall (PropUniverse.Carrier (stableUniverse ℓ))
Ω♯Resizing→smallStableUniverse {ℓ} (X , e) = X , compEquiv e (Σ-cong-equiv-snd λ Q →
  propBiimpl→Equiv (isPropIsNull ℓ Q) (isPropStable Q) (λ n → null→stable (Q , n)) (stable→null ℓ Q))

-- Exact characterization: Ω♯-resizing is the smallness of some sealed universe.
Ω♯Resizing↔sealed : ∀ {ℓ}
  → (Ω♯Resizing ℓ → Σ[ PU ∶ PropUniverse ℓ ] isEssSmall (PropUniverse.Carrier PU))
  × ((Σ[ PU ∶ PropUniverse ℓ ] isEssSmall (PropUniverse.Carrier PU)) → Ω♯Resizing ℓ)
Ω♯Resizing↔sealed {ℓ} = (λ r → stableUniverse ℓ , Ω♯Resizing→smallStableUniverse r)
                      , (λ (PU , s) → small→Ω♯Resizing PU s)
