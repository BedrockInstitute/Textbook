{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FormulaCongruence {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax
  using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; Below )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode )
import Forcing.FormulaCode
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    module Equality = Equivalence.AtOrder B R z order using ( equality-lower; membership-left; membership-right; reflexive; symmetric; transitive )
    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; below-refl; below-trans )
    module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Imp; Neg; All; empty-constants; module WithConstants )

    Local : S → (S → Ω♯ (ℓ-suc ℓ)) → (S → Ω♯ (ℓ-suc ℓ)) → Type (ℓ-suc (ℓ-suc ℓ))
    Local p P Q = (q : S) → ⟨ Below B R z q p ⟩♯ → P q ≡ Q q

    private
      implication-local : (p : S) → ⟨ p ∈ˢ B ⟩♯ → (P P′ Q Q′ : S → Ω♯ (ℓ-suc ℓ))
        → Local p P P′ → Local p Q Q′ → Local p (Codes.Imp P Q) (Codes.Imp P′ Q′)
      implication-local p hp P P′ Q Q′ left right q hq = Ω♯≡
        (λ imp r hr forced → subst ⟨_⟩♯ (right r (Conditions.below-trans p q r hp hr hq))
          (imp r hr (subst ⟨_⟩♯ (sym (left r (Conditions.below-trans p q r hp hr hq))) forced)))
        (λ imp r hr forced → subst ⟨_⟩♯ (sym (right r (Conditions.below-trans p q r hp hr hq)))
          (imp r hr (subst ⟨_⟩♯ (left r (Conditions.below-trans p q r hp hr hq)) forced)))

      negative-local : (p : S) → ⟨ p ∈ˢ B ⟩♯ → (P Q : S → Ω♯ (ℓ-suc ℓ))
        → Local p P Q → Local p (Codes.Neg P) (Codes.Neg Q)
      negative-local p hp P Q agree = implication-local p hp P Q (λ _ → ⊥̃) (λ _ → ⊥̃) agree (λ _ _ → refl)

      all-local : (p : S) (P Q : S → S → Ω♯ (ℓ-suc ℓ))
        → ((x : S) → ⟨ Name B x ⟩♯ → Local p (P x) (Q x))
        → Local p (λ q → Codes.All (λ x → P x q)) (λ q → Codes.All (λ x → Q x q))
      all-local p P Q agree q hq = Ω♯≡
        (λ all x hx → subst ⟨_⟩♯ (agree x hx q hq) (all x hx))
        (λ all x hx → subst ⟨_⟩♯ (sym (agree x hx q hq)) (all x hx))

      membership-congr : (p s t a b : S)
        → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B a ⟩♯ → ⟨ Name B b ⟩♯
        → ⟨ EqForce B R z p s a ⟩♯ → ⟨ EqForce B R z p t b ⟩♯
        → MemForce B R z p s t ≡ MemForce B R z p a b
      membership-congr p s t a b hs ht ha hb equal-left equal-right = Ω♯≡
        (λ forced → Equality.membership-right p a t b ha ht hb equal-right
          (Equality.membership-left p s a t hs ha ht equal-left forced))
        (λ forced → Equality.membership-right p s b t hs hb ht
          (Equality.symmetric p t b ht hb equal-right)
          (Equality.membership-left p a s b ha hs hb (Equality.symmetric p s a hs ha equal-left) forced))

      equality-congr : (p s t a b : S)
        → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B a ⟩♯ → ⟨ Name B b ⟩♯
        → ⟨ EqForce B R z p s a ⟩♯ → ⟨ EqForce B R z p t b ⟩♯
        → EqForce B R z p s t ≡ EqForce B R z p a b
      equality-congr p s t a b hs ht ha hb equal-left equal-right = Ω♯≡
        (λ forced → Equality.transitive p a s b ha hs hb
          (Equality.symmetric p s a hs ha equal-left)
          (Equality.transitive p s t b hs ht hb forced equal-right))
        (λ forced → Equality.transitive p s a t hs ha ht equal-left
          (Equality.transitive p a b t ha hb ht forced (Equality.symmetric p t b ht hb equal-right)))

    module WithConstants {κ} (K : Type κ) (ι : K → S)
      (constants : (c : K) → ⟨ Name B (ι c) ⟩♯) where

      module Compiled = Codes.WithConstants K ι
      private module Source = At K ι using ( ⟦_⟧ )

      Named : ∀ {n} → Vec S n → Type (ℓ-suc ℓ)
      Named {n} γ = (i : Fin n) → ⟨ Name B (lookup i γ) ⟩♯

      Equated : ∀ {n} → S → Vec S n → Vec S n → Type (ℓ-suc ℓ)
      Equated {n} p γ δ = (i : Fin n) → ⟨ EqForce B R z p (lookup i γ) (lookup i δ) ⟩♯

      private
        push-named : ∀ {n} (γ : Vec S n) → Named γ → (x : S) → ⟨ Name B x ⟩♯ → Named (x ∷ γ)
        push-named γ named x hx zero = hx
        push-named γ named x hx (suc i) = named i

        push-equated : ∀ {n} (p : S) → ⟨ p ∈ˢ B ⟩♯ → (γ δ : Vec S n)
          → Equated p γ δ → (x : S) → ⟨ Name B x ⟩♯ → Equated p (x ∷ γ) (x ∷ δ)
        push-equated p hp γ δ equal x hx zero = Equality.reflexive p x hp hx
        push-equated p hp γ δ equal x hx (suc i) = equal i

        term-name : ∀ {n} (t : Term K n) (γ : Vec S n) → Named γ → ⟨ Name B (Source.⟦ t ⟧ γ) ⟩♯
        term-name (con c) γ named = constants c
        term-name (var i) γ named = named i

        term-equated : ∀ {n} (t : Term K n) (γ δ : Vec S n) (p : S) → ⟨ p ∈ˢ B ⟩♯
          → Equated p γ δ → ⟨ EqForce B R z p (Source.⟦ t ⟧ γ) (Source.⟦ t ⟧ δ) ⟩♯
        term-equated (con c) γ δ p hp equal = Equality.reflexive p (ι c) hp (constants c)
        term-equated (var i) γ δ p hp equal = equal i

        term-lower : ∀ {n} (t : Term K n) (γ δ : Vec S n) → Named γ → Named δ
          → (p : S) → ⟨ p ∈ˢ B ⟩♯ → Equated p γ δ → (q : S) → ⟨ Below B R z q p ⟩♯
          → ⟨ EqForce B R z q (Source.⟦ t ⟧ γ) (Source.⟦ t ⟧ δ) ⟩♯
        term-lower t γ δ left right p hp equal q hq = Equality.equality-lower
          (Source.⟦ t ⟧ γ) (Source.⟦ t ⟧ δ) (term-name t γ left) (term-name t δ right)
          p q hp hq (term-equated t γ δ p hp equal)

        membership-local : ∀ {n} (t u : Term K n) (γ δ : Vec S n) → Named γ → Named δ
          → (p : S) → ⟨ p ∈ˢ B ⟩♯ → Equated p γ δ
          → Local p (Compiled.Forces (t ∈̇ u) γ) (Compiled.Forces (t ∈̇ u) δ)
        membership-local t u γ δ left right p hp equal q hq = Compiled.mem-reading t u γ q
          ∙ membership-congr q (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ) (Source.⟦ t ⟧ δ) (Source.⟦ u ⟧ δ)
            (term-name t γ left) (term-name u γ left) (term-name t δ right) (term-name u δ right)
            (term-lower t γ δ left right p hp equal q hq) (term-lower u γ δ left right p hp equal q hq)
          ∙ sym (Compiled.mem-reading t u δ q)

      opaque
       unfolding Compiled.Forces
       forces-congr-below : ∀ {n} (φ : Formula K n) (γ δ : Vec S n) → Named γ → Named δ
         → (p : S) → ⟨ p ∈ˢ B ⟩♯ → Equated p γ δ
         → Local p (Compiled.Forces φ γ) (Compiled.Forces φ δ)
       forces-congr-below (t ∈̇ u) γ δ left right p hp equal = membership-local t u γ δ left right p hp equal
       forces-congr-below (t ≐ u) γ δ left right p hp equal q hq =
         equality-congr q (Source.⟦ t ⟧ γ) (Source.⟦ u ⟧ γ) (Source.⟦ t ⟧ δ) (Source.⟦ u ⟧ δ)
           (term-name t γ left) (term-name u γ left) (term-name t δ right) (term-name u δ right)
           (term-lower t γ δ left right p hp equal q hq) (term-lower u γ δ left right p hp equal q hq)
       forces-congr-below (φ ∧̇ ψ) γ δ left right p hp equal q hq =
         cong₂ _∧̃_ (forces-congr-below φ γ δ left right p hp equal q hq) (forces-congr-below ψ γ δ left right p hp equal q hq)
       forces-congr-below (φ ∨̇ ψ) γ δ left right p hp equal = negative-local p hp
         (λ q → Codes.Neg (Compiled.Forces φ γ) q ∧̃ Codes.Neg (Compiled.Forces ψ γ) q)
         (λ q → Codes.Neg (Compiled.Forces φ δ) q ∧̃ Codes.Neg (Compiled.Forces ψ δ) q)
         (λ q hq → cong₂ _∧̃_
           (negative-local p hp (Compiled.Forces φ γ) (Compiled.Forces φ δ) (forces-congr-below φ γ δ left right p hp equal) q hq)
           (negative-local p hp (Compiled.Forces ψ γ) (Compiled.Forces ψ δ) (forces-congr-below ψ γ δ left right p hp equal) q hq))
       forces-congr-below (φ ⇒̇ ψ) γ δ left right p hp equal = implication-local p hp
         (Compiled.Forces φ γ) (Compiled.Forces φ δ) (Compiled.Forces ψ γ) (Compiled.Forces ψ δ)
         (forces-congr-below φ γ δ left right p hp equal) (forces-congr-below ψ γ δ left right p hp equal)
       forces-congr-below ⊥̇ γ δ left right p hp equal q hq = refl
       forces-congr-below (∃̇ φ) γ δ left right p hp equal = negative-local p hp
         (λ q → Codes.All (λ x → Codes.Neg (Compiled.Forces φ (x ∷ γ)) q))
         (λ q → Codes.All (λ x → Codes.Neg (Compiled.Forces φ (x ∷ δ)) q))
         (all-local p (λ x → Codes.Neg (Compiled.Forces φ (x ∷ γ))) (λ x → Codes.Neg (Compiled.Forces φ (x ∷ δ)))
           (λ x hx → negative-local p hp (Compiled.Forces φ (x ∷ γ)) (Compiled.Forces φ (x ∷ δ))
             (forces-congr-below φ (x ∷ γ) (x ∷ δ) (push-named γ left x hx) (push-named δ right x hx)
               p hp (push-equated p hp γ δ equal x hx))))
       forces-congr-below (∀̇ φ) γ δ left right p hp equal = all-local p
         (λ x → Compiled.Forces φ (x ∷ γ)) (λ x → Compiled.Forces φ (x ∷ δ))
         (λ x hx → forces-congr-below φ (x ∷ γ) (x ∷ δ) (push-named γ left x hx) (push-named δ right x hx)
           p hp (push-equated p hp γ δ equal x hx))
       forces-congr-below (∀̇∈ t φ) γ δ left right p hp equal = all-local p
         (λ x → Codes.Imp (Compiled.Forces (var zero ∈̇ Compiled.weaken t) (x ∷ γ)) (Compiled.Forces φ (x ∷ γ)))
         (λ x → Codes.Imp (Compiled.Forces (var zero ∈̇ Compiled.weaken t) (x ∷ δ)) (Compiled.Forces φ (x ∷ δ)))
         (λ x hx → implication-local p hp
           (Compiled.Forces (var zero ∈̇ Compiled.weaken t) (x ∷ γ)) (Compiled.Forces (var zero ∈̇ Compiled.weaken t) (x ∷ δ))
           (Compiled.Forces φ (x ∷ γ)) (Compiled.Forces φ (x ∷ δ))
           (membership-local (var zero) (Compiled.weaken t) (x ∷ γ) (x ∷ δ)
             (push-named γ left x hx) (push-named δ right x hx) p hp (push-equated p hp γ δ equal x hx))
           (forces-congr-below φ (x ∷ γ) (x ∷ δ) (push-named γ left x hx) (push-named δ right x hx)
             p hp (push-equated p hp γ δ equal x hx)))
       forces-congr-below (∃̇∈ t φ) γ δ left right p hp equal = negative-local p hp
         (λ q → Codes.All (λ x → Codes.Neg (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ γ)) q))
         (λ q → Codes.All (λ x → Codes.Neg (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ δ)) q))
         (all-local p (λ x → Codes.Neg (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ γ)))
           (λ x → Codes.Neg (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ δ)))
           (λ x hx → negative-local p hp (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ γ))
             (Compiled.Forces ((var zero ∈̇ Compiled.weaken t) ∧̇ φ) (x ∷ δ))
             (λ q hq → cong₂ _∧̃_
               (membership-local (var zero) (Compiled.weaken t) (x ∷ γ) (x ∷ δ)
                 (push-named γ left x hx) (push-named δ right x hx) p hp (push-equated p hp γ δ equal x hx) q hq)
               (forces-congr-below φ (x ∷ γ) (x ∷ δ) (push-named γ left x hx) (push-named δ right x hx)
                 p hp (push-equated p hp γ δ equal x hx) q hq))))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
