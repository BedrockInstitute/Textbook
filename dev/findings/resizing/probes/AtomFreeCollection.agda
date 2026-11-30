{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-14, the atom-free theory T₀): Δ₀-Collection on the sheaf
-- hierarchy V♯ with no assumption (no Description, no Ω♯Resizing, no
-- StableResizing, no LEM), in the two readings of truth.  Collection at a set
-- a says: if every member x of a has some y with φ x y, then some set b
-- contains such a y for every x.  Checked facts:
--   (C1) Collection with bounded witnesses is trivial in both readings: the
--        bound is the collecting set (`boundedColl♯`, `boundedColl⁺`).  The
--        content of the axiom is in the unbounded witnesses only.
--   (C2) Strong reading (∃ = ∥ Σ ∥♯[ ℓ ]): Collection at a set presented over
--        X follows from sheaf choice AC♯ X of UnionJP (`AC♯→Coll♯`), for every
--        relation, not only Δ₀ ones.  UnionJP proves AC♯ for propositions, ⊤,
--        ⊥, ⊎ and Σ, so Collection holds at every set presented over a type
--        built from these (every finitely presented set).
--   (C3) Stable reading (∃ = ¬¬ Σ): the sufficient condition is the double
--        negation shift DNS⁺ X for families of level-(ℓ+1) types over X
--        (`DNS⁺→Coll⁺`), free for propositions, ⊤, ⊥, ⊎ and Σ (`DNS⁺-prop`,
--        `DNS⁺-⊤`, `DNS⁺-⊥`, `DNS⁺-⊎`, `DNS⁺-Σ`).  AC♯ X does not give it,
--        because ¬¬ A → ∥ A ∥♯[ ℓ ] fails one level up (the level gap of
--        resizing-free-zf.md).
--   (C4) Conversely, Collection in the stable reading for a small-valued
--        relation (the truth values of Δ₀ formulas, V.Model.Δ₀-small) implies
--        the instance of DNS♯ (ReplacementGap) at the Σ₁ family
--        P i = ∥ Σ y. φ (ix i) y ∥♯ (`Coll⁺→DNS♯Σ₁`): under a collecting set
--        presented over W each witness exists ¬¬ inside the small type
--        Σ w. φ (ix i) (iw w), and ¬¬ of a small type is its sheaf truncation.
--        So Δ₀-Collection⁺ sits between DNS⁺ and DNS♯ restricted to Σ₁
--        propositions.  Model K refutes DNS♯ but not its Σ₁ instances (Δ₀
--        truth values on constant sets are constant there), and every topos
--        model has nr, hence DNS♯; no model in this directory decides C4's
--        conclusion, and no proof is known.
--   (C5) Strong reading, small-valued relation: Collection is the joint small
--        bounding of the witnesses (`Coll♯→bound`): sheaf-merely one small
--        index type W with iw : W → V♯ such that every ∥ Σ y. φ (ix i) y ∥♯ is
--        inhabited through ∥ Σ w. φ (ix i) (iw w) ∥♯.  This is the shape of
--        Σ-Reflection in KP, and the one Union (joint presentations, UnionJP)
--        has for presentations instead of witnesses.
open import Base.Prelude
module AtomFreeCollection {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isIrrefutable; isNull; ⟨_⟩♯; Ω♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; squash♯
        ; bind♯; map♯; ∥∥♯→¬¬; absurd♯; null∥∥♯ )
open import Base.InternalClassical using ( ¬¬→∥∥♯₀ )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; sett; 𝒮̃ᵥ; elimNull )
open import UnionJP {ℓ} using ( AC♯ )
open import ReplacementGap {ℓ} using ( DNS♯ )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

-- the double negation of a type, with the empty type at level zero as in `¬_`
Irr : ∀ {ℓ'} → Type ℓ' → Type ℓ'
Irr A = (A → ⊥₀) → ⊥₀

-- relations with values at a level ℓ'; a relation of the stable reading
-- (values in Ω♯ (ℓ-suc ℓ)) or of the sheaf reading (values in Ω♯⁺ ℓ) is one
-- at level ℓ+1 through ⟨_⟩♯, and a Δ₀ one is one at level ℓ (Δ₀-small)
Rel : (ℓ' : Level) → Type (ℓ-max (ℓ-suc ℓ) (ℓ-suc ℓ'))
Rel ℓ' = V♯ → V♯ → Type ℓ'

-- small-valued relations: the truth values of Δ₀ formulas (V.Model.Δ₀-small)
SRel : Type (ℓ-suc ℓ)
SRel = V♯ → V♯ → Ω♯ ℓ

------------------------------------------------------------------------
-- The two readings of Collection at a set a

Coll♯ : ∀ {ℓ'} → V♯ → Rel ℓ' → Type (ℓ-max (ℓ-suc ℓ) ℓ')
Coll♯ a φ = ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] φ x y ∥♯[ ℓ ])
          → ∥ Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y ∥♯[ ℓ ]) ∥♯[ ℓ ]

Coll⁺ : ∀ {ℓ'} → V♯ → Rel ℓ' → Type (ℓ-max (ℓ-suc ℓ) ℓ')
Coll⁺ a φ = ((x : V♯) → x ∈ᵗ a → Irr (Σ[ y ∶ V♯ ] φ x y))
          → Irr (Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → Irr (Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y)))

------------------------------------------------------------------------
-- (C1) bounded witnesses: the bound collects

boundedColl♯ : ∀ {ℓ'} (a c : V♯) (φ : Rel ℓ')
  → ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ c) × φ x y ∥♯[ ℓ ])
  → ∥ Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y ∥♯[ ℓ ]) ∥♯[ ℓ ]
boundedColl♯ a c φ h = ∣ c , h ∣♯

boundedColl⁺ : ∀ {ℓ'} (a c : V♯) (φ : Rel ℓ')
  → ((x : V♯) → x ∈ᵗ a → Irr (Σ[ y ∶ V♯ ] (y ∈ᵗ c) × φ x y))
  → Irr (Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ a → Irr (Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y)))
boundedColl⁺ a c φ h k = k (c , h)

------------------------------------------------------------------------
-- (C2) strong reading: sheaf choice over the index type gives Collection

AC♯→Coll♯ : (X : Type ℓ) → AC♯ X → (ix : X → V♯) (φ : Rel (ℓ-suc ℓ)) → Coll♯ (sett X ix) φ
AC♯→Coll♯ X ac ix φ h = map♯ build (ac A each)
  where
  A : X → Type (ℓ-suc ℓ)
  A i = Σ[ y ∶ V♯ ] φ (ix i) y
  each : (i : X) → ∥ A i ∥♯[ ℓ ]
  each i = h (ix i) ∣ i , refl ∣♯
  build : ((i : X) → A i)
        → Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ sett X ix → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y ∥♯[ ℓ ])
  build f = sett X (λ i → f i .fst) , λ x m → map♯
    (λ { (i , p) → f i .fst , ∣ i , refl ∣♯ , subst (λ x → φ x (f i .fst)) p (f i .snd) }) m

------------------------------------------------------------------------
-- (C3) stable reading: the shift for families of types one level up

DNS⁺ : Type ℓ → Type (ℓ-suc (ℓ-suc ℓ))
DNS⁺ X = (A : X → Type (ℓ-suc ℓ)) → ((i : X) → Irr (A i)) → Irr ((i : X) → A i)

DNS⁺→Coll⁺ : (X : Type ℓ) → DNS⁺ X → (ix : X → V♯) (φ : Rel (ℓ-suc ℓ)) → Coll⁺ (sett X ix) φ
DNS⁺→Coll⁺ X dns ix φ h k = dns A each λ f → k (build f)
  where
  A : X → Type (ℓ-suc ℓ)
  A i = Σ[ y ∶ V♯ ] φ (ix i) y
  each : (i : X) → Irr (A i)
  each i = h (ix i) ∣ i , refl ∣♯
  build : ((i : X) → A i)
        → Σ[ b ∶ V♯ ] ((x : V♯) → x ∈ᵗ sett X ix → Irr (Σ[ y ∶ V♯ ] (y ∈ᵗ b) × φ x y))
  build f = sett X (λ i → f i .fst) , λ x m k' → ∥∥♯→¬¬ m (rec₁ isProp⊥
    λ { (i , p) → k' (f i .fst , ∣ i , refl ∣♯ , subst (λ x → φ x (f i .fst)) p (f i .snd)) })

-- DNS⁺ is free over the index types that AC♯ is free over (UnionJP)
DNS⁺-prop : (P : hProp ℓ) → DNS⁺ ⟨ P ⟩
DNS⁺-prop P A h k = k λ p → ⊥₀-rec (h p λ a → k λ p' → subst A (P .snd p p') a)

DNS⁺-⊤ : DNS⁺ (⊤* {ℓ})
DNS⁺-⊤ A h k = h tt* λ a → k λ { tt* → a }

DNS⁺-⊥ : DNS⁺ (⊥* {ℓ})
DNS⁺-⊥ A h k = k λ ()

DNS⁺-⊎ : {X Y : Type ℓ} → DNS⁺ X → DNS⁺ Y → DNS⁺ (X ⊎ Y)
DNS⁺-⊎ dx dy A h k =
  dx (λ x → A (inl x)) (λ x → h (inl x)) λ f →
  dy (λ y → A (inr y)) (λ y → h (inr y)) λ g →
  k λ { (inl x) → f x ; (inr y) → g y }

DNS⁺-Σ : {X : Type ℓ} {B : X → Type ℓ} → DNS⁺ X → ((x : X) → DNS⁺ (B x)) → DNS⁺ (Σ X B)
DNS⁺-Σ dx db A h k =
  dx (λ x → (b : _) → A (x , b)) (λ x → db x (λ b → A (x , b)) (λ b → h (x , b))) λ f →
  k λ { (x , b) → f x b }

------------------------------------------------------------------------
-- (C4) stable reading, Δ₀ relation: Collection implies the Σ₁ instance of DNS♯

-- the Σ₁ family of a small-valued relation over a presented set: null at ℓ,
-- level ℓ+1, in general without a small copy
Σ₁ : (X : Type ℓ) (ix : X → V♯) (φ : SRel) → X → hProp (ℓ-suc ℓ)
Σ₁ X ix φ i = ∥ Σ[ y ∶ V♯ ] ⟨ φ (ix i) y ⟩♯ ∥♯ₚ[ ℓ ]

nullΣ₁ : (X : Type ℓ) (ix : X → V♯) (φ : SRel) (i : X) → isNull ℓ (Σ₁ X ix φ i)
nullΣ₁ X ix φ i = null∥∥♯ _

Coll⁺→DNS♯Σ₁ : (X : Type ℓ) (ix : X → V♯) (φ : SRel)
  → Coll⁺ (sett X ix) (λ x y → ⟨ φ x y ⟩♯)
  → ((i : X) → ⟨ ¬ ¬ Σ₁ X ix φ i ⟩) → ⟨ ¬ ¬ (∀[ i ∶ X ] Σ₁ X ix φ i) ⟩
Coll⁺→DNS♯Σ₁ X ix φ coll h k =
  coll hyp λ { (b , H) → k λ i → fromBound (ix i) b (H (ix i) ∣ i , refl ∣♯) }
  where
  hyp : (x : V♯) → x ∈ᵗ sett X ix → Irr (Σ[ y ∶ V♯ ] ⟨ φ x y ⟩♯)
  hyp x m k' = ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (i , p) →
    h i (absurd♯ λ { (y , q) → k' (y , subst (λ x → ⟨ φ x y ⟩♯) p q) }) })
  -- under a presented bound the witness exists inside a small type
  Bd : V♯ → V♯ → hProp (ℓ-suc ℓ)
  Bd x b = (Irr (Σ[ y ∶ V♯ ] (y ∈ᵗ b) × ⟨ φ x y ⟩♯) → ∥ Σ[ y ∶ V♯ ] ⟨ φ x y ⟩♯ ∥♯[ ℓ ])
         , isPropΠ λ _ → squash♯
  nullBd : (x b : V♯) → isNull ℓ (Bd x b)
  nullBd x b P d f nn = null∥∥♯ _ P d λ p → f p nn
  fromBound : (x b : V♯) → ⟨ Bd x b ⟩
  fromBound x = elimNull (Bd x) (nullBd x) settCase
    where
    settCase : (W : Type ℓ) (iw : W → V♯) → ((w : W) → ⟨ Bd x (iw w) ⟩) → ⟨ Bd x (sett W iw) ⟩
    settCase W iw _ nn = map♯ (λ { (w , q) → iw w , q }) (¬¬→∥∥♯₀ small)
      where
      small : isIrrefutable ∥ Σ[ w ∶ W ] ⟨ φ x (iw w) ⟩♯ ∥ₚ
      small ns = nn λ { (y , m , q) → ∥∥♯→¬¬ m (rec₁ isProp⊥
        λ { (w , e) → ns ∣ w , subst (λ y → ⟨ φ x y ⟩♯) (sym e) q ∣₁ }) }

-- the same statement as an instance of DNS♯ of ReplacementGap
Coll⁺→DNS♯-instance : (X : Type ℓ) (ix : X → V♯) (φ : SRel)
  → Coll⁺ (sett X ix) (λ x y → ⟨ φ x y ⟩♯)
  → ((i : X) → ⟨ ¬ ¬ Σ₁ X ix φ i ⟩) → ⟨ ¬ ¬ (∀[ i ∶ X ] Σ₁ X ix φ i) ⟩
Coll⁺→DNS♯-instance = Coll⁺→DNS♯Σ₁

-- and DNS♯ in full is what the sheaf-existential form of the hypothesis needs
-- to become the stable one; the shape of DNS♯ is recorded for comparison
_ : DNS♯ ≡ ((X : Type ℓ) (P : X → hProp (ℓ-suc ℓ)) → ((x : X) → isNull ℓ (P x))
          → ((x : X) → ⟨ ¬ ¬ P x ⟩) → ⟨ ¬ ¬ (∀[ x ∶ X ] P x) ⟩)
_ = refl

------------------------------------------------------------------------
-- (C5) strong reading, Δ₀ relation: Collection is a joint small bound

Coll♯→bound : (X : Type ℓ) (ix : X → V♯) (φ : SRel)
  → Coll♯ (sett X ix) (λ x y → ⟨ φ x y ⟩♯)
  → ((i : X) → ⟨ Σ₁ X ix φ i ⟩)
  → ∥ Σ[ W ∶ Type ℓ ] Σ[ iw ∶ (W → V♯) ]
      ((i : X) → ∥ Σ[ w ∶ W ] ⟨ φ (ix i) (iw w) ⟩♯ ∥♯[ ℓ ]) ∥♯[ ℓ ]
Coll♯→bound X ix φ coll h = bind♯ (coll hyp) λ { (b , H) → bound b H }
  where
  hyp : (x : V♯) → x ∈ᵗ sett X ix → ∥ Σ[ y ∶ V♯ ] ⟨ φ x y ⟩♯ ∥♯[ ℓ ]
  hyp x m = bind♯ m λ { (i , p) → map♯ (λ { (y , q) → y , subst (λ x → ⟨ φ x y ⟩♯) p q }) (h i) }
  Goal : hProp (ℓ-suc ℓ)
  Goal = ∥ Σ[ W ∶ Type ℓ ] Σ[ iw ∶ (W → V♯) ]
           ((i : X) → ∥ Σ[ w ∶ W ] ⟨ φ (ix i) (iw w) ⟩♯ ∥♯[ ℓ ]) ∥♯ₚ[ ℓ ]
  Bd : V♯ → hProp (ℓ-suc ℓ)
  Bd b = (((x : V♯) → x ∈ᵗ sett X ix → ∥ Σ[ y ∶ V♯ ] (y ∈ᵗ b) × ⟨ φ x y ⟩♯ ∥♯[ ℓ ]) → ⟨ Goal ⟩)
       , isPropΠ λ _ → squash♯
  nullBd : (b : V♯) → isNull ℓ (Bd b)
  nullBd b P d f H = null∥∥♯ _ P d λ p → f p H
  bound : (b : V♯) → ⟨ Bd b ⟩
  bound = elimNull Bd nullBd settCase
    where
    settCase : (W : Type ℓ) (iw : W → V♯) → ((w : W) → ⟨ Bd (iw w) ⟩) → ⟨ Bd (sett W iw) ⟩
    settCase W iw _ H = ∣ W , iw , (λ i → bind♯ (H (ix i) ∣ i , refl ∣♯)
      λ { (y , m , q) → map♯ (λ { (w , e) → w , subst (λ y → ⟨ φ (ix i) y ⟩♯) (sym e) q }) m }) ∣♯
