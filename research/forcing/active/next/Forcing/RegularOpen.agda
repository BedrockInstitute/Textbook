{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpen {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; Pt≡; Lattice; Complement; CodedComplete; _≤ᴮ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RegularOpenSyntax 𝒮 using ( positiveAt; regularAt; Neg; RegularSet )
import Forcing.ConditionOrder
import Forcing.RegularOpenSyntax
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Lower; below-refl; neg-lower )
    private module Syntax = Forcing.RegularOpenSyntax.AtParameters 𝒮 B R z using ( negative-formula-reading; negativeFormula; regularize-formula-reading; regularizeFormula )
    open Conditions using ( Lower; below-refl )

    N : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
    N = Neg B R z

    Regular : (S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
    Regular P = Lower P ∧̃ (∀̃[ p ∶ S ] Positive B z p ⇒̃ (N (N P) p ⇒̃ P p))

    Includes : (S → Ω♯ (ℓ-suc ℓ)) → (S → Ω♯ (ℓ-suc ℓ)) → Ω♯ (ℓ-suc ℓ)
    Includes P Q = ∀̃[ p ∶ S ] Positive B z p ⇒̃ (P p ⇒̃ Q p)

    negative-antitone : (P Q : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Includes P Q ⟩♯ → ⟨ Includes (N Q) (N P) ⟩♯
    negative-antitone P Q inc p hp h q hq k = h q hq (inc q (fst hq , fst (snd hq)) k)

    regularize-monotone : (P Q : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Includes P Q ⟩♯
      → ⟨ Includes (N (N P)) (N (N Q)) ⟩♯
    regularize-monotone P Q inc = negative-antitone (N Q) (N P) (negative-antitone P Q inc)

    regularize-intro : (P : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Lower P ⟩♯ → ⟨ Includes P (N (N P)) ⟩♯
    regularize-intro P lower p hp h q hq negative =
      negative q (below-refl q (fst hq) (fst (snd hq))) (lower p q (fst hp) hq h)

    negative-regular : (P : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Lower P ⟩♯ → ⟨ Regular (N P) ⟩♯
    negative-regular P lower = Conditions.neg-lower P ,
      λ p hp h q hq k → h q hq (regularize-intro P lower q (fst hq , fst (snd hq)) k)

    regularize-regular : (P : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Regular (N (N P)) ⟩♯
    regularize-regular P = negative-regular (N P) (Conditions.neg-lower P)

    conjunction-regular : (P Q : S → Ω♯ (ℓ-suc ℓ)) → ⟨ Regular P ⟩♯ → ⟨ Regular Q ⟩♯
      → ⟨ Regular (λ p → P p ∧̃ Q p) ⟩♯
    conjunction-regular P Q left right =
      (λ p q hp hq h → fst left p q hp hq (fst h) , fst right p q hp hq (snd h)) ,
      λ p hp h → snd left p hp (regularize-monotone (λ q → P q ∧̃ Q q) P
        (λ q hq → fst) p hp h) , snd right p hp
        (regularize-monotone (λ q → P q ∧̃ Q q) Q (λ q hq → snd) p hp h)

    false-regular : ⟨ Regular (λ p → ⊥̃) ⟩♯
    false-regular = (λ p q hp hq h → h) ,
      λ p hp h → h p (below-refl p (fst hp) (snd hp)) (λ q hq → id)

    positiveFormula : Formula S 1
    positiveFormula = unary (positiveAt (suc zero) (suc (suc zero)) zero) (B ∷ z ∷ [])

    positives : S
    positives = ℩ (separate B positiveFormula)

    positives-reading : (p : S) → (p ∈ˢ positives) ≡ Positive B z p
    positives-reading p = ℩-spec (separate B positiveFormula) p
      ∙ cong ((p ∈ˢ B) ∧̃_) (unary-reading
        (positiveAt (suc zero) (suc (suc zero)) zero) (B ∷ z ∷ []) p)
      ∙ Ω♯≡ snd (λ hp → fst hp , hp)

    regularFormula : Formula S 1
    regularFormula = unary (regularAt (suc zero) (suc (suc zero))
      (suc (suc (suc zero))) zero) (B ∷ R ∷ z ∷ [])

    completion : S
    completion = ℩ (separate (℩ (power positives)) regularFormula)

    completion-reading : (X : S) → (X ∈ˢ completion)
      ≡ ((X ⊆ˢ positives) ∧̃ Regular (λ p → p ∈ˢ X))
    completion-reading X = ℩-spec (separate (℩ (power positives)) regularFormula) X
      ∙ cong₂ _∧̃_ (℩-spec (power positives) X)
        (unary-reading (regularAt (suc zero) (suc (suc zero))
          (suc (suc (suc zero))) zero) (B ∷ R ∷ z ∷ []) X)

    bounded : (u : Pt completion) → ⟨ fst u ⊆ˢ positives ⟩♯
    bounded u = fst (subst ⟨_⟩♯ (completion-reading (fst u)) (snd u))

    regular : (u : Pt completion) → ⟨ Regular (λ p → p ∈ˢ fst u) ⟩♯
    regular u = snd (subst ⟨_⟩♯ (completion-reading (fst u)) (snd u))

    positive-member : (u : Pt completion) (p : S) → ⟨ p ∈ˢ fst u ⟩♯ → ⟨ Positive B z p ⟩♯
    positive-member u p h = subst ⟨_⟩♯ (positives-reading p) (bounded u p h)

    in-completion : (X : S) → ⟨ X ⊆ˢ positives ⟩♯ → ⟨ Regular (λ p → p ∈ˢ X) ⟩♯
      → ⟨ X ∈ˢ completion ⟩♯
    in-completion X bound law = subst ⟨_⟩♯ (sym (completion-reading X)) (bound , law)

    from-guarded : (P : S → Ω♯ (ℓ-suc ℓ)) (X : S)
      → ((p : S) → (p ∈ˢ X) ≡ (Positive B z p ∧̃ P p))
      → ⟨ Regular P ⟩♯ → ⟨ X ∈ˢ completion ⟩♯
    from-guarded P X reading law = in-completion X bound
      ((λ p q hp hq h → subst ⟨_⟩♯ (sym (reading q))
        ((fst hq , fst (snd hq)) , fst law p q hp hq
          (snd (subst ⟨_⟩♯ (reading p) h)))) ,
      λ p hp h → subst ⟨_⟩♯ (sym (reading p)) (hp , snd law p hp
        (regularize-monotone (λ q → q ∈ˢ X) P
          (λ q hq k → snd (subst ⟨_⟩♯ (reading q) k)) p hp h)))
      where
      bound : ⟨ X ⊆ˢ positives ⟩♯
      bound p h = subst ⟨_⟩♯ (sym (positives-reading p)) (fst (subst ⟨_⟩♯ (reading p) h))

    selected : Formula S 1 → S
    selected φ = ℩ (separate positives φ)

    selected-reading : (φ : Formula S 1) (p : S)
      → (p ∈ˢ selected φ) ≡ (Positive B z p ∧̃ ((p ∷ []) ⊨ φ))
    selected-reading φ p = ℩-spec (separate positives φ) p
      ∙ cong (_∧̃ ((p ∷ []) ⊨ φ)) (positives-reading p)

    normalized : Formula S 1 → Pt completion
    normalized φ = selected (Syntax.regularizeFormula φ) , from-guarded
      (N (N (λ p → (p ∷ []) ⊨ φ))) (selected (Syntax.regularizeFormula φ))
      (λ p → selected-reading (Syntax.regularizeFormula φ) p
        ∙ cong (Positive B z p ∧̃_) (Syntax.regularize-formula-reading φ p))
      (regularize-regular (λ p → (p ∷ []) ⊨ φ))

    normalized-reading : (φ : Formula S 1) (p : S)
      → (p ∈ˢ fst (normalized φ)) ≡ (Positive B z p ∧̃ N (N (λ q → (q ∷ []) ⊨ φ)) p)
    normalized-reading φ p = selected-reading (Syntax.regularizeFormula φ) p
      ∙ cong (Positive B z p ∧̃_) (Syntax.regularize-formula-reading φ p)

    top : Pt completion
    top = positives , in-completion positives (λ p → id)
      ((λ p q hp hq h → subst ⟨_⟩♯ (sym (positives-reading q)) (fst hq , fst (snd hq))) ,
      λ p hp h → subst ⟨_⟩♯ (sym (positives-reading p)) hp)

    bottom : Pt completion
    bottom = selected ⊥̇ , from-guarded (λ p → ⊥̃) (selected ⊥̇)
      (selected-reading ⊥̇) false-regular

    bottom-empty : (p : S) → ⟨ p ∈ˢ fst bottom ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    bottom-empty p h = snd (subst ⟨_⟩♯ (selected-reading ⊥̇ p) h)

    meetFormula : Pt completion → Pt completion → Formula S 1
    meetFormula u v = (var zero ∈̇ con (fst u)) ∧̇ (var zero ∈̇ con (fst v))

    meet : Pt completion → Pt completion → Pt completion
    meet u v = selected (meetFormula u v) , from-guarded
      (λ p → (p ∈ˢ fst u) ∧̃ (p ∈ˢ fst v)) (selected (meetFormula u v))
      (selected-reading (meetFormula u v))
      (conjunction-regular (λ p → p ∈ˢ fst u) (λ p → p ∈ˢ fst v) (regular u) (regular v))

    meet-reading : (u v : Pt completion) (p : S)
      → (p ∈ˢ fst (meet u v)) ≡ ((p ∈ˢ fst u) ∧̃ (p ∈ˢ fst v))
    meet-reading u v p = selected-reading (meetFormula u v) p
      ∙ Ω♯≡ snd (λ h → positive-member u p (fst h) , h)

    unionFormula : Pt completion → Pt completion → Formula S 1
    unionFormula u v = (var zero ∈̇ con (fst u)) ∨̇ (var zero ∈̇ con (fst v))

    union-lower : (u v : Pt completion) → ⟨ Lower (λ p → (p ∈ˢ fst u) ∨̄ (p ∈ˢ fst v)) ⟩♯
    union-lower u v p q hp hq = map¬¬
      (λ { (inl h) → inl (fst (regular u) p q hp hq h)
         ; (inr h) → inr (fst (regular v) p q hp hq h) })

    join : Pt completion → Pt completion → Pt completion
    join u v = normalized (unionFormula u v)

    join-left : (u v : Pt completion) → ⟨ u ≤ᴮ join u v ⟩♯
    join-left u v p h = subst ⟨_⟩♯ (sym (normalized-reading (unionFormula u v) p))
      (positive-member u p h , regularize-intro
        (λ q → (q ∈ˢ fst u) ∨̄ (q ∈ˢ fst v)) (union-lower u v) p
        (positive-member u p h) ∣ inl h ∣¬¬)

    join-right : (u v : Pt completion) → ⟨ v ≤ᴮ join u v ⟩♯
    join-right u v p h = subst ⟨_⟩♯ (sym (normalized-reading (unionFormula u v) p))
      (positive-member v p h , regularize-intro
        (λ q → (q ∈ˢ fst u) ∨̄ (q ∈ˢ fst v)) (union-lower u v) p
        (positive-member v p h) ∣ inr h ∣¬¬)

    join-least : (u v w : Pt completion) → ⟨ u ≤ᴮ w ⟩♯ → ⟨ v ≤ᴮ w ⟩♯ → ⟨ join u v ≤ᴮ w ⟩♯
    join-least u v w left right p h = snd (regular w) p (fst parsed)
      (regularize-monotone (λ q → (q ∈ˢ fst u) ∨̄ (q ∈ˢ fst v)) (λ q → q ∈ˢ fst w)
        (λ q hq → rec¬¬ (q ∈ˢ fst w)
          (λ { (inl k) → left q k ; (inr k) → right q k })) p (fst parsed) (snd parsed))
      where
      parsed = subst ⟨_⟩♯ (normalized-reading (unionFormula u v) p) h

    lattice : Lattice completion
    lattice = record
      { ⊤ᴮ = top
      ; ⊥ᴮ = bottom
      ; _⊓ᴮ_ = meet
      ; _⊔ᴮ_ = join
      ; ∧̃-lb₁ = λ u v p h → fst (subst ⟨_⟩♯ (meet-reading u v p) h)
      ; ∧̃-lb₂ = λ u v p h → snd (subst ⟨_⟩♯ (meet-reading u v p) h)
      ; ∧̃-glb = λ u v w left right p h → subst ⟨_⟩♯ (sym (meet-reading u v p)) (left p h , right p h)
      ; ∨̃-ub₁ = join-left
      ; ∨̃-ub₂ = join-right
      ; ∨̃-lub = join-least
      ; ⊥-least = λ u p h → ⊥*-rec (bottom-empty p h)
      ; ⊤-greatest = bounded
      }

    ≤-antisym : (u v : Pt completion) → ⟨ u ≤ᴮ v ⟩♯ → ⟨ v ≤ᴮ u ⟩♯ → u ≡ v
    ≤-antisym u v left right = Pt≡ (extensional (λ p → Ω♯≡ (left p) (right p)))

    negativeFormula : Pt completion → Formula S 1
    negativeFormula u = Syntax.negativeFormula (var zero ∈̇ con (fst u))

    negative : Pt completion → Pt completion
    negative u = selected (negativeFormula u) , from-guarded (N (λ p → p ∈ˢ fst u))
      (selected (negativeFormula u))
      (λ p → selected-reading (negativeFormula u) p
        ∙ cong (Positive B z p ∧̃_) (Syntax.negative-formula-reading (var zero ∈̇ con (fst u)) p))
      (negative-regular (λ p → p ∈ˢ fst u) (fst (regular u)))

    negative-reading : (u : Pt completion) (p : S)
      → (p ∈ˢ fst (negative u)) ≡ (Positive B z p ∧̃ N (λ q → q ∈ˢ fst u) p)
    negative-reading u p = selected-reading (negativeFormula u) p
      ∙ cong (Positive B z p ∧̃_) (Syntax.negative-formula-reading (var zero ∈̇ con (fst u)) p)

    meet-negative : (u : Pt completion) → meet u (negative u) ≡ bottom
    meet-negative u = ≤-antisym (meet u (negative u)) bottom
      (λ p h → ⊥*-rec (snd (subst ⟨_⟩♯ (negative-reading u p) (snd (parsed p h)))
        p (below-refl p (fst (positive-member u p (fst (parsed p h))))
          (snd (positive-member u p (fst (parsed p h))))) (fst (parsed p h))))
      (Lattice.⊥-least lattice (meet u (negative u)))
      where
      parsed : (p : S) → ⟨ p ∈ˢ fst (meet u (negative u)) ⟩♯
        → ⟨ (p ∈ˢ fst u) ∧̃ (p ∈ˢ fst (negative u)) ⟩♯
      parsed p h = subst ⟨_⟩♯ (meet-reading u (negative u) p) h

    join-negative : (u : Pt completion) → join u (negative u) ≡ top
    join-negative u = ≤-antisym (join u (negative u)) top
      (bounded (join u (negative u)))
      (λ p h → subst ⟨_⟩♯ (sym (normalized-reading (unionFormula u (negative u)) p))
        (subst ⟨_⟩♯ (positives-reading p) h , λ q hq absent →
          absent q (below-refl q (fst hq) (fst (snd hq))) ∣ inr
            (subst ⟨_⟩♯ (sym (negative-reading u q))
              ((fst hq , fst (snd hq)) , λ r hr hu → absent r hr ∣ inl hu ∣¬¬)) ∣¬¬))

    distributes-forward : (u v w : Pt completion) → ⟨ meet u (join v w) ≤ᴮ join (meet u v) (meet u w) ⟩♯
    distributes-forward u v w p h = subst ⟨_⟩♯
      (sym (normalized-reading (unionFormula (meet u v) (meet u w)) p))
      (hp , λ q hq absent → snd join-member q hq (λ r hr → rec¬¬ ⊥̃
        (λ { (inl hv) → absent r hr ∣ inl (subst ⟨_⟩♯ (sym (meet-reading u v r))
                (lower-u q r hq hr , hv)) ∣¬¬
           ; (inr hw) → absent r hr ∣ inr (subst ⟨_⟩♯ (sym (meet-reading u w r))
                (lower-u q r hq hr , hw)) ∣¬¬ })))
      where
      pair = subst ⟨_⟩♯ (meet-reading u (join v w) p) h
      hp = positive-member u p (fst pair)
      join-member = subst ⟨_⟩♯ (normalized-reading (unionFormula v w) p) (snd pair)
      lower-u : (q r : S) → ⟨ Below B R z q p ⟩♯ → ⟨ Below B R z r q ⟩♯ → ⟨ r ∈ˢ fst u ⟩♯
      lower-u q r hq hr = fst (regular u) p r (fst hp)
        (Forcing.ConditionOrder.AtOrder.below-trans 𝒮 B R z order p q r (fst hp) hr hq) (fst pair)

    distributes-backward : (u v w : Pt completion) → ⟨ join (meet u v) (meet u w) ≤ᴮ meet u (join v w) ⟩♯
    distributes-backward u v w = join-least (meet u v) (meet u w) (meet u (join v w))
      (λ p h → subst ⟨_⟩♯ (sym (meet-reading u (join v w) p))
        (fst (subst ⟨_⟩♯ (meet-reading u v p) h) ,
          join-left v w p (snd (subst ⟨_⟩♯ (meet-reading u v p) h))))
      (λ p h → subst ⟨_⟩♯ (sym (meet-reading u (join v w) p))
        (fst (subst ⟨_⟩♯ (meet-reading u w p) h) ,
          join-right v w p (snd (subst ⟨_⟩♯ (meet-reading u w p) h))))

    meet-join-distributes : (u v w : Pt completion)
      → meet u (join v w) ≡ join (meet u v) (meet u w)
    meet-join-distributes u v w = ≤-antisym (meet u (join v w))
      (join (meet u v) (meet u w)) (distributes-forward u v w) (distributes-backward u v w)

    complement : Complement completion lattice
    complement = record
      { ¬ᴮ_ = negative
      ; ¬-∧̃ = meet-negative
      ; ¬-∨̃ = join-negative
      ; ∧̃-∨̃-dist = λ u v w → ≤-antisym _ _ (distributes-forward u v w) (distributes-backward u v w)
      }

    FamilyUnion : S → S → Ω♯ (ℓ-suc ℓ)
    FamilyUnion X p = ∃̄[ A ∶ S ] (A ∈ˢ X) ∧̃ (p ∈ˢ A)

    familyUnionFormula : S → Formula S 1
    familyUnionFormula X = ∃̇ ((var zero ∈̇ con X) ∧̇ (var (suc zero) ∈̇ var zero))

    family-union-lower : (X : S) → ⟨ X ⊆ˢ completion ⟩♯ → ⟨ Lower (FamilyUnion X) ⟩♯
    family-union-lower X bound p q hp hq = map¬¬ (λ { (A , hA , member) →
      A , hA , fst (regular (A , bound A hA)) p q hp hq member })

    supremum : (X : S) → ⟨ X ⊆ˢ completion ⟩♯ → Pt completion
    supremum X bound = normalized (familyUnionFormula X)

    supremum-upper : (X : S) (bound : ⟨ X ⊆ˢ completion ⟩♯) (u : Pt completion)
      → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ supremum X bound ⟩♯
    supremum-upper X bound u hX p hp = subst ⟨_⟩♯ (sym (normalized-reading (familyUnionFormula X) p))
      (positive-member u p hp , regularize-intro (FamilyUnion X) (family-union-lower X bound)
        p (positive-member u p hp) ∣ fst u , hX , hp ∣¬¬)

    supremum-least : (X : S) (bound : ⟨ X ⊆ˢ completion ⟩♯) (v : Pt completion)
      → ((u : Pt completion) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ u ≤ᴮ v ⟩♯)
      → ⟨ supremum X bound ≤ᴮ v ⟩♯
    supremum-least X bound v upper p h = snd (regular v) p (fst parsed)
      (regularize-monotone (FamilyUnion X) (λ q → q ∈ˢ fst v)
        (λ q hq → rec¬¬ (q ∈ˢ fst v)
          (λ { (A , hA , member) → upper (A , bound A hA) hA q member }))
        p (fst parsed) (snd parsed))
      where
      parsed = subst ⟨_⟩♯ (normalized-reading (familyUnionFormula X) p) h

    FamilyIntersection : S → S → Ω♯ (ℓ-suc ℓ)
    FamilyIntersection X p = ∀̃[ A ∶ S ] (A ∈ˢ X) ⇒̃ (p ∈ˢ A)

    familyIntersectionFormula : S → Formula S 1
    familyIntersectionFormula X = ∀̇ ((var zero ∈̇ con X) ⇒̇ (var (suc zero) ∈̇ var zero))

    family-intersection-regular : (X : S) → ⟨ X ⊆ˢ completion ⟩♯ → ⟨ Regular (FamilyIntersection X) ⟩♯
    family-intersection-regular X bound =
      (λ p q hp hq all A hA → fst (regular (A , bound A hA)) p q hp hq (all A hA)) ,
      λ p hp h A hA → snd (regular (A , bound A hA)) p hp
        (regularize-monotone (FamilyIntersection X) (λ q → q ∈ˢ A)
          (λ q hq all → all A hA) p hp h)

    infimum : (X : S) → ⟨ X ⊆ˢ completion ⟩♯ → Pt completion
    infimum X bound = selected (familyIntersectionFormula X) , from-guarded
      (FamilyIntersection X) (selected (familyIntersectionFormula X))
      (selected-reading (familyIntersectionFormula X)) (family-intersection-regular X bound)

    infimum-lower : (X : S) (bound : ⟨ X ⊆ˢ completion ⟩♯) (u : Pt completion)
      → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ infimum X bound ≤ᴮ u ⟩♯
    infimum-lower X bound u hX p h = snd
      (subst ⟨_⟩♯ (selected-reading (familyIntersectionFormula X) p) h) (fst u) hX

    infimum-greatest : (X : S) (bound : ⟨ X ⊆ˢ completion ⟩♯) (v : Pt completion)
      → ((u : Pt completion) → ⟨ fst u ∈ˢ X ⟩♯ → ⟨ v ≤ᴮ u ⟩♯)
      → ⟨ v ≤ᴮ infimum X bound ⟩♯
    infimum-greatest X bound v lower p h = subst ⟨_⟩♯
      (sym (selected-reading (familyIntersectionFormula X) p))
      (positive-member v p h , λ A hA → lower (A , bound A hA) hA p h)

    complete : CodedComplete completion lattice
    complete = record
      { supᴮ = supremum
      ; sup-ub = supremum-upper
      ; sup-lub = supremum-least
      ; infᴮ = infimum
      ; inf-lb = infimum-lower
      ; inf-glb = infimum-greatest
      }

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Operations = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPower; hasSeparation )
  open WithOperations Operations.extensional Operations.hasSeparation Operations.hasPower public
