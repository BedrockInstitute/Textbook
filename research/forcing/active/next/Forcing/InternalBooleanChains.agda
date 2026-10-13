{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanChains {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∨̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.WellOrder 𝒮 using ( subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮
  using ( Pt; Lattice; Complement; _≤ᴮ_; ⊆ˢ-trans )
import Forcing.BooleanImplication
import Forcing.InternalBooleanFilter
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithSeparation
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ)))) where

  module AtAlgebra (B : S) (L : Lattice B) (Cm : Complement B L) where

    open Forcing.BooleanImplication 𝒮 extensional B L Cm
    module Filters = Forcing.InternalBooleanFilter.WithSeparation.AtAlgebra
      𝒮 reflect extensional separate B L Cm using ( IsFilter; Nonzero; Proper; principal; principal-filter; principal-proper; principal-self; module OnSet )
    open Filters using ( IsFilter; Proper; module OnSet )

    Chain : S → Ω♯ (ℓ-suc ℓ)
    Chain C = ∀̃[ G ∶ S ] (G ∈ˢ C) ⇒̃
      (∀̃[ H ∶ S ] (H ∈ˢ C) ⇒̃ ((G ⊆ˢ H) ∨̄ (H ⊆ˢ G)))

    chainAt : ∀ {n} → Fin n → Formula S n
    chainAt C = ∀̇∈ (var C) (∀̇∈ (var (suc C))
      (subsetAt (suc zero) zero ∨̇ subsetAt zero (suc zero)))

    chain-reading : ∀ {n} (C : Fin n) (γ : Vec S n)
      → (γ ⊨ chainAt C) ≡ Chain (lookup C γ)
    chain-reading C γ = Ω♯≡ (λ h → h) (λ h → h)

    SeedMember : S → S → S → Ω♯ (ℓ-suc ℓ)
    SeedMember F C p = (p ∈ˢ F) ∨̄ (∃̄[ G ∶ S ] (G ∈ˢ C) ∧̃ (p ∈ˢ G))

    joinSchema : Formula S 3
    joinSchema = (var zero ∈̇ var (suc (suc zero))) ∨̇
      (∃̇∈ (var (suc zero)) (var (suc zero) ∈̇ var zero))

    joinFormula : S → S → Formula S 1
    joinFormula F C = unary joinSchema (C ∷ F ∷ [])

    joinFormula-reading : (F C p : S)
      → ((p ∷ []) ⊨ joinFormula F C) ≡ SeedMember F C p
    joinFormula-reading F C p = unary-reading joinSchema (C ∷ F ∷ []) p

    join : S → S → S
    join F C = ℩ (separate B (joinFormula F C))

    join-reading : (F C p : S) → (p ∈ˢ join F C) ≡ ((p ∈ˢ B) ∧̃ SeedMember F C p)
    join-reading F C p = ℩-spec (separate B (joinFormula F C)) p
      ∙ cong ((p ∈ˢ B) ∧̃_) (joinFormula-reading F C p)

    join-bounded : (F C : S) → ⟨ join F C ⊆ˢ B ⟩♯
    join-bounded F C p hp = fst (subst ⟨_⟩♯ (join-reading F C p) hp)

    join-contains-seed : (F C : S) → ⟨ F ⊆ˢ B ⟩♯ → ⟨ F ⊆ˢ join F C ⟩♯
    join-contains-seed F C bounded p hp =
      subst ⟨_⟩♯ (sym (join-reading F C p)) (bounded p hp , ∣ inl hp ∣¬¬)

    join-contains-member : (F C G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ G ⊆ˢ B ⟩♯ → ⟨ G ⊆ˢ join F C ⟩♯
    join-contains-member F C G member bounded p hp =
      subst ⟨_⟩♯ (sym (join-reading F C p)) (bounded p hp , ∣ inr ∣ G , member , hp ∣¬¬ ∣¬¬)

    join-least : (F C H : S) → ⟨ F ⊆ˢ H ⟩♯
      → ((G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ G ⊆ˢ H ⟩♯) → ⟨ join F C ⊆ˢ H ⟩♯
    join-least F C H seed upper p hp = rec¬¬ (p ∈ˢ H)
      (λ { (inl member) → seed p member
         ; (inr members) → rec¬¬ (p ∈ˢ H)
             (λ { (G , hG , member) → upper G hG p member }) members })
      (snd (subst ⟨_⟩♯ (join-reading F C p) hp))

    module OnChain (F C : S)
      (seed : ⟨ IsFilter F ⟩♯) (proper-seed : ⟨ Proper F ⟩♯)
      (chain : ⟨ Chain C ⟩♯)
      (members : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ IsFilter G ⟩♯)
      (proper-members : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ Proper G ⟩♯)
      (extends-seed : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ F ⊆ˢ G ⟩♯) where

      contains-seed : ⟨ F ⊆ˢ join F C ⟩♯
      contains-seed = join-contains-seed F C (fst seed)

      contains-member : (G : S) → ⟨ G ∈ˢ C ⟩♯ → ⟨ G ⊆ˢ join F C ⟩♯
      contains-member G hG = join-contains-member F C G hG (fst (members G hG))

      join-upward : (p q : Pt B) → ⟨ fst p ∈ˢ join F C ⟩♯
        → ⟨ p ≤ᴮ q ⟩♯ → ⟨ fst q ∈ˢ join F C ⟩♯
      join-upward p q hp below = rec¬¬ (fst q ∈ˢ join F C)
        (λ { (inl member) → contains-seed (fst q) (OnSet.contains-upward F seed p q member below)
           ; (inr family) → rec¬¬ (fst q ∈ˢ join F C)
               (λ { (G , hG , member) → contains-member G hG (fst q)
                 (OnSet.contains-upward G (members G hG) p q member below) }) family })
        (snd (subst ⟨_⟩♯ (join-reading F C (fst p)) hp))

      join-meet : (p q : Pt B) → ⟨ fst p ∈ˢ join F C ⟩♯
        → ⟨ fst q ∈ˢ join F C ⟩♯ → ⟨ fst (p ⊓ᴮ q) ∈ˢ join F C ⟩♯
      join-meet p q hp hq = rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
        (λ { (inl pF) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
            (λ { (inl qF) → contains-seed (fst (p ⊓ᴮ q)) (OnSet.contains-meet F seed p q pF qF)
               ; (inr family) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
                   (λ { (G , hG , qG) → contains-member G hG (fst (p ⊓ᴮ q))
                     (OnSet.contains-meet G (members G hG) p q (extends-seed G hG (fst p) pF) qG) }) family })
            q-members
           ; (inr family) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
               (λ { (G , hG , pG) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
                 (λ { (inl qF) → contains-member G hG (fst (p ⊓ᴮ q))
                     (OnSet.contains-meet G (members G hG) p q pG (extends-seed G hG (fst q) qF))
                    ; (inr others) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
                        (λ { (H , hH , qH) → rec¬¬ (fst (p ⊓ᴮ q) ∈ˢ join F C)
                          (λ { (inl GH) → contains-member H hH (fst (p ⊓ᴮ q))
                              (OnSet.contains-meet H (members H hH) p q (GH (fst p) pG) qH)
                             ; (inr HG) → contains-member G hG (fst (p ⊓ᴮ q))
                                 (OnSet.contains-meet G (members G hG) p q pG (HG (fst q) qH)) })
                          (chain G hG H hH) }) others }) q-members }) family })
        (snd (subst ⟨_⟩♯ (join-reading F C (fst p)) hp))
        where
        q-members = snd (subst ⟨_⟩♯ (join-reading F C (fst q)) hq)

      join-filter : ⟨ IsFilter (join F C) ⟩♯
      join-filter = join-bounded F C , contains-seed (fst ⊤ᴮ) (fst (snd seed)) ,
        (λ p hp q hq below → join-upward (p , join-bounded F C p hp) (q , hq) hp below) ,
        (λ p hp q hq → ∣ fst (p′ p hp ⊓ᴮ p′ q hq) , join-meet (p′ p hp) (p′ q hq) hp hq ,
          ∧̃-lb₁ (p′ p hp) (p′ q hq) , ∧̃-lb₂ (p′ p hp) (p′ q hq) ∣¬¬)
        where
        p′ : (p : S) → ⟨ p ∈ˢ join F C ⟩♯ → Pt B
        p′ p hp = p , join-bounded F C p hp

      join-proper : ⟨ Proper (join F C) ⟩♯
      join-proper bottom = rec¬¬ ⊥̃
        (λ { (inl member) → proper-seed member
           ; (inr family) → rec¬¬ ⊥̃
               (λ { (G , hG , member) → proper-members G hG member }) family })
        (snd (subst ⟨_⟩♯ (join-reading F C (fst ⊥ᴮ)) bottom))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model) Sets.extensional Sets.hasSeparation public
