{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.RegularOpenCompletion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( null⇒; null⊥; ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading; Entry; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; belowAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.BooleanAlgebra 𝒮 using ( Pt; isSetPt; Lattice; _≤ᴮ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RegularOpenSyntax 𝒮 using ( PrincipalGraph; principalGraphAt )
import Forcing.ConditionOrder
import Forcing.Logic
import Forcing.RegularOpen
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    module Algebra = Forcing.RegularOpen.WithOperations.AtOrder 𝒮 extensional separate power B R z order
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; below-refl; below-trans )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )
    open Conditions using ( Dense; Lower; below-refl; below-trans )
    open Algebra using ( completion; N; normalized; normalized-reading; regular; regularize-intro
      ; regularize-monotone; positive-member; bottom; bottom-empty; meet; meet-reading; ≤-antisym )

    Nonzero : Pt completion → Ω♯ (ℓ-suc ℓ)
    Nonzero u = (Zero ⇒ ⊥ {ℓ-suc ℓ}) , null⇒ (ℓ-suc ℓ) Zero ⊥ (null⊥ (ℓ-suc ℓ))
      where
      Zero : hProp (ℓ-suc ℓ)
      Zero = (u ≡ bottom) , isSetPt completion u bottom

    Compatible : S → S → Ω♯ (ℓ-suc ℓ)
    Compatible p q = ∃̄[ r ∶ S ] Below B R z r p ∧̃ Below B R z r q

    principalFormula : S → Formula S 1
    principalFormula p = unary (belowAt (suc zero) (suc (suc zero))
      (suc (suc (suc zero))) zero (suc (suc (suc (suc zero))))) (B ∷ R ∷ z ∷ p ∷ [])

    principal : S → Pt completion
    principal p = normalized (principalFormula p)

    principal-reading : (p r : S) → (r ∈ˢ fst (principal p))
      ≡ (Positive B z r ∧̃ N (N (λ s → Below B R z s p)) r)
    principal-reading p r = normalized-reading (principalFormula p) r
      ∙ cong (Positive B z r ∧̃_) (cong (λ P → N (N P) r) (funExt (λ s →
        unary-reading (belowAt (suc zero) (suc (suc zero))
          (suc (suc (suc zero))) zero (suc (suc (suc (suc zero))))) (B ∷ R ∷ z ∷ p ∷ []) s)))

    private
      graphParameters : Fin 5 → Term S 2
      graphParameters zero = con B
      graphParameters (suc zero) = con R
      graphParameters (suc (suc zero)) = con z
      graphParameters (suc (suc (suc zero))) = var zero
      graphParameters (suc (suc (suc (suc zero)))) = var (suc zero)

      graph-fits : (p v : S) → Fits graphParameters (p ∷ v ∷ []) (B ∷ R ∷ z ∷ p ∷ v ∷ [])
      graph-fits p v zero = refl
      graph-fits p v (suc zero) = refl
      graph-fits p v (suc (suc zero)) = refl
      graph-fits p v (suc (suc (suc zero))) = refl
      graph-fits p v (suc (suc (suc (suc zero)))) = refl

    graphFormula : Formula S 2
    graphFormula = instantiate graphParameters (principalGraphAt zero (suc zero)
      (suc (suc zero)) (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))

    graph-reading : (p v : S) → ((p ∷ v ∷ []) ⊨ graphFormula) ≡ PrincipalGraph B R z p v
    graph-reading p v = instantiate-reading graphParameters (principalGraphAt zero (suc zero)
      (suc (suc zero)) (suc (suc (suc zero))) (suc (suc (suc (suc zero)))))
      (p ∷ v ∷ []) (B ∷ R ∷ z ∷ p ∷ v ∷ []) (graph-fits p v)

    principal-total : (p : S) → ⟨ (p ∷ fst (principal p) ∷ []) ⊨ graphFormula ⟩♯
    principal-total p = subst ⟨_⟩♯ (sym (graph-reading p (fst (principal p))))
      (λ r → subst ⟨_⟩♯ (principal-reading p r) , subst ⟨_⟩♯ (sym (principal-reading p r)))

    principal-only : (p v : S) → ⟨ (p ∷ v ∷ []) ⊨ graphFormula ⟩♯ → v ≡ fst (principal p)
    principal-only p v h = extensional (λ r → Ω♯≡
      (λ member → subst ⟨_⟩♯ (sym (principal-reading p r)) (fst (law r) member))
      (λ member → snd (law r) (subst ⟨_⟩♯ (principal-reading p r) member)))
      where
      law = subst ⟨_⟩♯ (graph-reading p v) h

    principal-bounded : (p v : S) → ⟨ (p ∷ v ∷ []) ⊨ graphFormula ⟩♯ → ⟨ v ∈ˢ completion ⟩♯
    principal-bounded p v h = subst (λ X → ⟨ X ∈ˢ completion ⟩♯)
      (sym (principal-only p v h)) (snd (principal p))

    cone-lower : (p : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ Lower (λ r → Below B R z r p) ⟩♯
    cone-lower p hp r s hr hsr hrp = below-trans p r s hp hsr hrp

    principal-member : (p r : S) → ⟨ Positive B z p ⟩♯ → ⟨ Below B R z r p ⟩♯
      → ⟨ r ∈ˢ fst (principal p) ⟩♯
    principal-member p r hp hr = subst ⟨_⟩♯ (sym (principal-reading p r))
      ((fst hr , fst (snd hr)) , regularize-intro (λ s → Below B R z s p)
        (cone-lower p (fst hp)) r (fst hr , fst (snd hr)) hr)

    principal-self : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ p ∈ˢ fst (principal p) ⟩♯
    principal-self p hp = principal-member p p hp (below-refl p (fst hp) (snd hp))

    principal-nonzero : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Nonzero (principal p) ⟩♯
    principal-nonzero p hp same = bottom-empty p
      (subst (λ u → ⟨ p ∈ˢ fst u ⟩♯) same (principal-self p hp))

    principal-bound : (p : S) → ⟨ Positive B z p ⟩♯ → (u : Pt completion)
      → (principal p ≤ᴮ u) ≡ (p ∈ˢ fst u)
    principal-bound p hp u = Ω♯≡ (λ bound → bound p (principal-self p hp))
      (λ member r h → snd (regular u) r (fst (parsed r h))
        (regularize-monotone (λ s → Below B R z s p) (λ s → s ∈ˢ fst u)
          (λ s hs below → fst (regular u) p s (fst hp) below member)
          r (fst (parsed r h)) (snd (parsed r h))))
      where
      parsed : (r : S) → ⟨ r ∈ˢ fst (principal p) ⟩♯
        → ⟨ Positive B z r ∧̃ N (N (λ s → Below B R z s p)) r ⟩♯
      parsed r h = subst ⟨_⟩♯ (principal-reading p r) h

    principal-monotone : (p q : S) → ⟨ Positive B z p ⟩♯ → ⟨ Positive B z q ⟩♯
      → ⟨ Entry p q R ⟩♯ → ⟨ principal p ≤ᴮ principal q ⟩♯
    principal-monotone p q hp hq below = subst ⟨_⟩♯ (sym (principal-bound p hp (principal q)))
      (principal-member q p hq (fst hp , snd hp , below))

    dense-regularize : (P : S → Ω♯ (ℓ-suc ℓ)) (p : S) → ⟨ Dense P p ⟩♯ → ⟨ N (N P) p ⟩♯
    dense-regularize P p dense q hq absent = rec¬¬ ⊥̃
      (λ { (r , hr , member) → absent r hr member }) (dense q hq)

    density-regular : (u : Pt completion) → Logic.Regular (λ p → p ∈ˢ fst u)
    density-regular u = record
      { lower = fst (regular u)
      ; closed = λ p hp dense → snd (regular u) p hp (dense-regularize (λ q → q ∈ˢ fst u) p dense)
      }

    incompatible-meet : (p q : S) → ⟨ Positive B z p ⟩♯ → ⟨ Positive B z q ⟩♯
      → ⟨ Compatible p q ⇒̃ ⊥̃ ⟩♯ → meet (principal p) (principal q) ≡ bottom
    incompatible-meet p q hp hq incompatible = ≤-antisym (meet (principal p) (principal q)) bottom
      forward (Lattice.⊥-least Algebra.lattice (meet (principal p) (principal q)))
      where
      forward : ⟨ meet (principal p) (principal q) ≤ᴮ bottom ⟩♯
      forward r h = ⊥*-rec (snd left r (below-refl r (fst (fst left)) (snd (fst left)))
        (λ s hsr hsp → snd right s hsr (λ t hts htq → incompatible ∣ t ,
          below-trans p s t (fst hp) hts hsp , htq ∣¬¬)))
        where
        pair = subst ⟨_⟩♯ (meet-reading (principal p) (principal q) r) h
        left = subst ⟨_⟩♯ (principal-reading p r) (fst pair)
        right = subst ⟨_⟩♯ (principal-reading q r) (snd pair)

    compatible-meet : (p q : S) → ⟨ Positive B z p ⟩♯ → ⟨ Positive B z q ⟩♯
      → ⟨ Compatible p q ⟩♯ → ⟨ Nonzero (meet (principal p) (principal q)) ⟩♯
    compatible-meet p q hp hq common same = rec¬¬ ⊥̃
      (λ { (r , hrp , hrq) → bottom-empty r (subst (λ u → ⟨ r ∈ˢ fst u ⟩♯) same
        (subst ⟨_⟩♯ (sym (meet-reading (principal p) (principal q) r))
          (principal-member p r hp hrp , principal-member q r hq hrq))) }) common

    module WithClassical where

      regularize-dense : (P : S → Ω♯ (ℓ-suc ℓ)) (p : S) → ⟨ N (N P) p ⟩♯ → ⟨ Dense P p ⟩♯
      regularize-dense P p h q hq = byCases (∃̄[ r ∶ S ] Below B R z r q ∧̃ P r) (∃̄[ r ∶ S ] Below B R z r q ∧̃ P r)
        (λ found → found)
        λ absent → ⊥*-rec (h q hq (λ r hr member → ⊥*-rec (absent ∣ r , hr , member ∣¬¬)))

      dense-reading : (P : S → Ω♯ (ℓ-suc ℓ)) (p : S) → N (N P) p ≡ Dense P p
      dense-reading P p = Ω♯≡ (regularize-dense P p) (dense-regularize P p)

      principal-dense : (u : Pt completion) → ⟨ Nonzero u ⟩♯
        → ⟨ ∃̄[ p ∶ S ] Positive B z p ∧̃ (principal p ≤ᴮ u) ⟩♯
      principal-dense u nonzero = byCases (∃̄[ p ∶ S ] p ∈ˢ fst u) (∃̄[ p ∶ S ] Positive B z p ∧̃ (principal p ≤ᴮ u))
        (map¬¬ (λ { (p , member) → p , positive-member u p member ,
          subst ⟨_⟩♯ (sym (principal-bound p (positive-member u p member) u)) member }))
        λ absent → ⊥*-rec (nonzero (≤-antisym u bottom
          (λ p member → ⊥*-rec (absent ∣ p , member ∣¬¬)) (Lattice.⊥-least Algebra.lattice u)))

      compatibility-reading : (p q : S) → ⟨ Positive B z p ⟩♯ → ⟨ Positive B z q ⟩♯
        → Nonzero (meet (principal p) (principal q)) ≡ Compatible p q
      compatibility-reading p q hp hq = Ω♯≡ forward (compatible-meet p q hp hq)
        where
        forward : ⟨ Nonzero (meet (principal p) (principal q)) ⟩♯ → ⟨ Compatible p q ⟩♯
        forward nonzero = byCases (Compatible p q) (Compatible p q) (λ common → common)
          λ absent → ⊥*-rec (nonzero (incompatible-meet p q hp hq absent))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Operations = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPower; hasSeparation )
  open WithOperations Operations.extensional Operations.hasSeparation Operations.hasPower public
