{-# OPTIONS --cubical --safe --guardedness #-}
-- Probe (2026-10-14, the atom-free theory T₀): Foundation and Σ-Recursion on
-- the sheaf hierarchy V♯ with no assumption.  Checked facts:
--   (F1) ∈-induction holds for every predicate valued in the stable truth
--        values Ω⁺ = Ω♯ (ℓ-suc ℓ) (`∈-induction⁺`), hence for every formula of
--        the stable reading; V.Hierarchy.∈-induction itself covers every
--        predicate null at ℓ, hence every formula of the sheaf reading.  The
--        restriction is the target, not the complexity: a predicate that is
--        neither null nor stable (for instance one carrying data in Type ℓ) is
--        not covered, because the accessibility is the sheafified Acc♯.
--   (R1) The image of a member-indexed family given as data is a set, with no
--        assumption (`Image.image`): Replacement in its data form, the content
--        of V.Model.replacementZ with a function in place of a formula, proved
--        here from the mere presentation of the set, because "b is the image"
--        is a null proposition and a `subst` along the presentation path
--        carries the dependent family.  The membership law is in the stable
--        reading (`Image.out`, ∃ = ¬¬ Σ) and the values are members
--        (`Image.inn`).
--   (R2) ∈-recursion into V♯ with an image-collecting step: `rec x` is the set
--        of the values `rec y` for y ∈ x, a function V♯ → V♯ with its
--        computation law (`rec-eq`), by V.Hierarchy.∈-rec, because V♯ is an
--        ℓ-sheaf set.  Σ-Recursion along ∈ is therefore available with no
--        assumption for every step whose set-forming operations are pairing,
--        Δ₀-separation and images of data; the steps that need Union
--        (transitive closure, rank) are not, and a recursion into a type that
--        is not an ℓ-sheaf set (ℕ, Type ℓ, the index types of TreeL) is not
--        available on V♯ at all.
--   (R3) The example: the recursive copy is the identity (`rec≡id`), by
--        ∈-induction on the null predicate `rec x ≡ x` and extensionality.
open import Base.Prelude
module AtomFreeRecursion {ℓ : Level} where

open import Base.DoubleNegationSheaf
  using ( isNull; ⟨_⟩♯; Ω♯; stable→null; nullΠ; null∧; ∥∥♯→¬¬; rec♯; ∣_∣♯
        ; isSheafΣnull; isSheaf→null )
open import FOL.ZFStructure using ( sheafTruth; module TruthView )
open import V.Hierarchy {ℓ}
  using ( V♯; sett; trunc; _∈_; 𝒮̃ᵥ; isSheafV♯; isProp∈ᵗ; ∈-induction; ∈-rec; ∈-rec-eq
        ; extensionality; Path♯; nullPath; presented )
open import V.Description using ( stable∈ )

open TruthView 𝒮̃ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )

Irr : ∀ {ℓ'} → Type ℓ' → Type ℓ'
Irr A = (A → ⊥₀) → ⊥₀

IrrP : ∀ {ℓ'} → Type ℓ' → hProp ℓ'
IrrP A = Irr A , isPropΠ λ _ → isProp⊥

nullIrr : ∀ {ℓ'} (A : Type ℓ') → isNull ℓ (IrrP A)
nullIrr A P d f k = d λ p → f p k

------------------------------------------------------------------------
-- (F1) ∈-induction for every stable predicate

Ω⁺ : Type (ℓ-suc (ℓ-suc ℓ))
Ω⁺ = Ω♯ (ℓ-suc ℓ)

stable : (Q : Ω⁺) → Irr ⟨ Q ⟩♯ → ⟨ Q ⟩♯
stable Q nn = Q .snd (Q .fst) nn (λ q → q)

∈-induction⁺ : (Z : V♯ → Ω⁺)
             → ((x : V♯) → ((y : V♯) → y ∈ᵗ x → ⟨ Z y ⟩♯) → ⟨ Z x ⟩♯) → (x : V♯) → ⟨ Z x ⟩♯
∈-induction⁺ Z = ∈-induction (λ x → Z x .fst) (λ x → stable→null ℓ (Z x .fst) (stable (Z x)))

------------------------------------------------------------------------
-- (R1) the image of a family given as data on the members of a set

-- "b is the image of g on a": members of b are ¬¬ values, values are members
Spec : (a : V♯) → ((y : V♯) → y ∈ᵗ a → V♯) → V♯ → hProp (ℓ-suc ℓ)
Spec a g b = (∀[ z ∶ V♯ ] ∀[ m ∶ z ∈ᵗ b ] IrrP (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n)))
           ∧ (∀[ y ∶ V♯ ] ∀[ n ∶ y ∈ᵗ a ] (g y n ∈ b) .fst)

nullSpec : (a : V♯) (g : (y : V♯) → y ∈ᵗ a → V♯) (b : V♯) → isNull ℓ (Spec a g b)
nullSpec a g b = null∧ ℓ
  (∀[ z ∶ V♯ ] ∀[ m ∶ z ∈ᵗ b ] IrrP (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n)))
  (∀[ y ∶ V♯ ] ∀[ n ∶ y ∈ᵗ a ] (g y n ∈ b) .fst)
  (nullΠ ℓ (λ z → ∀[ m ∶ z ∈ᵗ b ] IrrP (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n)))
     λ z → nullΠ ℓ (λ m → IrrP (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n))) λ m → nullIrr _)
  (nullΠ ℓ (λ y → ∀[ n ∶ y ∈ᵗ a ] (g y n ∈ b) .fst)
     λ y → nullΠ ℓ (λ n → (g y n ∈ b) .fst) λ n → (g y n ∈ b) .snd)

-- two images are equal: a member of one is ¬¬ a value, hence a member of the other
uniqueSpec : (a : V♯) (g : (y : V♯) → y ∈ᵗ a → V♯) (b b' : V♯)
           → ⟨ Spec a g b ⟩ → ⟨ Spec a g b' ⟩ → b ≡ b'
uniqueSpec a g b b' (o , i) (o' , i') = extensionality b b' (to b b' o i') (to b' b o' i)
  where
  to : (b b' : V♯) → ⟨ ∀[ z ∶ V♯ ] ∀[ m ∶ z ∈ᵗ b ] IrrP (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n)) ⟩
     → ⟨ ∀[ y ∶ V♯ ] ∀[ n ∶ y ∈ᵗ a ] (g y n ∈ b') .fst ⟩
     → (z : V♯) → z ∈ᵗ b → z ∈ᵗ b'
  to b b' o i' z m = stable∈ z b' λ k → o z m λ { (y , n , e) → k (subst (_∈ᵗ b') (sym e) (i' y n)) }

module Image (a : V♯) (g : (y : V♯) → y ∈ᵗ a → V♯) where
  private
    -- the statement, as a family over the set, so that `subst` carries g along
    Q : V♯ → Type (ℓ-suc ℓ)
    Q a = (g : (y : V♯) → y ∈ᵗ a → V♯) → Σ[ b ∶ V♯ ] ⟨ Spec a g b ⟩
    isPropQ : (a : V♯) → isProp (Q a)
    isPropQ a = isPropΠ λ g → λ u v → Σ≡Prop (λ b → Spec a g b .snd) (uniqueSpec a g (u .fst) (v .fst) (u .snd) (v .snd))
    nullQ : (a : V♯) → isNull ℓ (Q a , isPropQ a)
    nullQ a = nullΠ ℓ (λ g → ΣSpec g , isPropΣSpec g) λ g → isSheaf→null (ΣSpec g , isPropΣSpec g)
      (isSheafΣnull isSheafV♯ (Spec a g) (nullSpec a g))
      where
      ΣSpec : (g : (y : V♯) → y ∈ᵗ a → V♯) → Type (ℓ-suc ℓ)
      ΣSpec g = Σ[ b ∶ V♯ ] ⟨ Spec a g b ⟩
      isPropΣSpec : (g : (y : V♯) → y ∈ᵗ a → V♯) → isProp (ΣSpec g)
      isPropΣSpec g u v = Σ≡Prop (λ b → Spec a g b .snd) (uniqueSpec a g (u .fst) (v .fst) (u .snd) (v .snd))
    -- the presented case: the image is indexed by the index type
    settQ : (X : Type ℓ) (ix : X → V♯) → Q (sett X ix)
    settQ X ix g = b , out , inn
      where
      b : V♯
      b = sett X (λ i → g (ix i) ∣ i , refl ∣♯)
      out : (z : V♯) → z ∈ᵗ b → Irr (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ sett X ix ] (z ≡ g y n))
      out z m k = ∥∥♯→¬¬ m (rec₁ isProp⊥ λ { (i , p) → k (ix i , ∣ i , refl ∣♯ , sym p) })
      inn : (y : V♯) (n : y ∈ᵗ sett X ix) → g y n ∈ᵗ b
      inn y n = rec♯ ((g y n ∈ b) .fst) ((g y n ∈ b) .snd)
        (λ { (i , p) → ∣ i , subst (λ y' → (n' : y' ∈ᵗ sett X ix) → g (ix i) ∣ i , refl ∣♯ ≡ g y' n') p
                               (λ n' → cong (g (ix i)) (isProp∈ᵗ (ix i) (sett X ix) ∣ i , refl ∣♯ n')) n ∣♯ }) n
    build : Q a
    build = rec♯ (Q a , isPropQ a) (nullQ a) (λ { (X , ix , e) → subst Q e (settQ X ix) }) (presented a)

  image : V♯
  image = build g .fst

  out : (z : V♯) → z ∈ᵗ image → Irr (Σ[ y ∶ V♯ ] Σ[ n ∶ y ∈ᵗ a ] (z ≡ g y n))
  out = build g .snd .fst

  inn : (y : V♯) (n : y ∈ᵗ a) → g y n ∈ᵗ image
  inn = build g .snd .snd

------------------------------------------------------------------------
-- (R2) ∈-recursion into V♯ with the image-collecting step

step : (x : V♯) → ((y : V♯) → y ∈ᵗ x → V♯) → V♯
step x g = Image.image x g

rec : V♯ → V♯
rec = ∈-rec {Y = λ _ → V♯} (λ _ → trunc) (λ _ → isSheafV♯) step

rec-eq : (x : V♯) → rec x ≡ Image.image x (λ y _ → rec y)
rec-eq = ∈-rec-eq (λ _ → trunc) (λ _ → isSheafV♯) step

------------------------------------------------------------------------
-- (R3) the recursive copy is the identity

rec≡id : (x : V♯) → rec x ≡ x
rec≡id = ∈-induction (λ x → Path♯ (rec x) x) (λ x → nullPath (rec x) x) ind
  where
  ind : (x : V♯) → ((y : V♯) → y ∈ᵗ x → rec y ≡ y) → rec x ≡ x
  ind x ih = rec-eq x ∙ extensionality (Image.image x (λ y _ → rec y)) x to from
    where
    to : (z : V♯) → z ∈ᵗ Image.image x (λ y _ → rec y) → z ∈ᵗ x
    to z m = stable∈ z x λ k → Image.out x (λ y _ → rec y) z m
      λ { (y , n , e) → k (subst (_∈ᵗ x) (sym (e ∙ ih y n)) n) }
    from : (z : V♯) → z ∈ᵗ x → z ∈ᵗ Image.image x (λ y _ → rec y)
    from z n = subst (_∈ᵗ Image.image x (λ y _ → rec y)) (ih z n) (Image.inn x (λ y _ → rec y) z n)
