{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalBooleanExtension {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_; _⇒̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( unary; unary-reading )
open import Forcing.WellOrder 𝒮 using ( subsetAt )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.BooleanAlgebra 𝒮
  using ( Pt; Lattice; Complement; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
import Forcing.BooleanImplication
import Forcing.InternalBooleanFilter
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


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
      𝒮 reflect extensional separate B L Cm using ( IsFilter; Nonzero; Proper; filterFormula; principal; principal-filter; principal-proper; principal-self; properFormula; module OnSet )
    open Filters using ( IsFilter; Proper; module OnSet )

    MeetBelow : S → S → S → Ω♯ (ℓ-suc ℓ)
    MeetBelow s b p = ∀̃[ r ∶ S ] (r ∈ˢ B) ⇒̃
      ((r ⊆ˢ s) ⇒̃ ((r ⊆ˢ b) ⇒̃ (r ⊆ˢ p)))

    meetBelowAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
    meetBelowAt s b p = ∀̇∈ (con B)
      (subsetAt zero (suc s) ⇒̇ (subsetAt zero (suc b) ⇒̇ subsetAt zero (suc p)))

    meetBelow-reading : ∀ {n} (s b p : Fin n) (γ : Vec S n)
      → (γ ⊨ meetBelowAt s b p) ≡ MeetBelow (lookup s γ) (lookup b γ) (lookup p γ)
    meetBelow-reading s b p γ = Ω♯≡ (λ h → h) (λ h → h)

    meetBelow-bound : (s b p : Pt B)
      → ⟨ MeetBelow (fst s) (fst b) (fst p) ⟩♯ → ⟨ (s ⊓ᴮ b) ≤ᴮ p ⟩♯
    meetBelow-bound s b p h = h (fst (s ⊓ᴮ b)) (snd (s ⊓ᴮ b)) (∧̃-lb₁ s b) (∧̃-lb₂ s b)

    meetBelow-from-bound : (s b p : Pt B)
      → ⟨ (s ⊓ᴮ b) ≤ᴮ p ⟩♯ → ⟨ MeetBelow (fst s) (fst b) (fst p) ⟩♯
    meetBelow-from-bound s b p bound r hr rs rb = ⊆ˢ-trans (∧̃-glb s b (r , hr) rs rb) bound

    AdjoinMember : S → S → S → Ω♯ (ℓ-suc ℓ)
    AdjoinMember F b p = ∃̄[ s ∶ S ] (s ∈ˢ F) ∧̃ MeetBelow s b p

    adjoinAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n
    adjoinAt F b p = ∃̇∈ (var F) (meetBelowAt zero (suc b) (suc p))

    adjoinAt-reading : ∀ {n} (F b p : Fin n) (γ : Vec S n)
      → (γ ⊨ adjoinAt F b p) ≡ AdjoinMember (lookup F γ) (lookup b γ) (lookup p γ)
    adjoinAt-reading F b p γ = Ω♯≡ (λ h → h) (λ h → h)

    adjoinSchema : Formula S 3
    adjoinSchema = adjoinAt (suc (suc zero)) (suc zero) zero

    adjoinFormula : S → Pt B → Formula S 1
    adjoinFormula F b = unary adjoinSchema (fst b ∷ F ∷ [])

    adjoinFormula-reading : (F : S) (b : Pt B) (p : S)
      → ((p ∷ []) ⊨ adjoinFormula F b) ≡ AdjoinMember F (fst b) p
    adjoinFormula-reading F b p = unary-reading adjoinSchema (fst b ∷ F ∷ []) p

    adjoin : S → Pt B → S
    adjoin F b = ℩ (separate B (adjoinFormula F b))

    adjoin-reading : (F : S) (b : Pt B) (p : S)
      → (p ∈ˢ adjoin F b) ≡ ((p ∈ˢ B) ∧̃ AdjoinMember F (fst b) p)
    adjoin-reading F b p = ℩-spec (separate B (adjoinFormula F b)) p
      ∙ cong ((p ∈ˢ B) ∧̃_) (adjoinFormula-reading F b p)

    module OnFilter (F : S) (filter : ⟨ IsFilter F ⟩♯) where

      private module Members = OnSet F filter using ( contains-meet; contains-top; contains-upward )

      adjoin-contains : (b : Pt B) → ⟨ F ⊆ˢ adjoin F b ⟩♯
      adjoin-contains b p hp = subst ⟨_⟩♯ (sym (adjoin-reading F b p))
        (fst filter p hp , ∣ p , hp , (λ r hr rp rb → rp) ∣¬¬)

      adjoin-generator : (b : Pt B) → ⟨ fst b ∈ˢ adjoin F b ⟩♯
      adjoin-generator b = subst ⟨_⟩♯ (sym (adjoin-reading F b (fst b)))
        (snd b , ∣ fst ⊤ᴮ , Members.contains-top , (λ r hr rt rb → rb) ∣¬¬)

      adjoin-filter : (b : Pt B) → ⟨ IsFilter (adjoin F b) ⟩♯
      adjoin-filter b = bounded , top , upward , directed
        where
        bounded : ⟨ adjoin F b ⊆ˢ B ⟩♯
        bounded p hp = fst (subst ⟨_⟩♯ (adjoin-reading F b p) hp)

        top : ⟨ fst ⊤ᴮ ∈ˢ adjoin F b ⟩♯
        top = adjoin-contains b (fst ⊤ᴮ) Members.contains-top

        upward : (p : S) → ⟨ p ∈ˢ adjoin F b ⟩♯ → (q : S)
          → ⟨ q ∈ˢ B ⟩♯ → ⟨ p ⊆ˢ q ⟩♯ → ⟨ q ∈ˢ adjoin F b ⟩♯
        upward p hp q hq pq = subst ⟨_⟩♯ (sym (adjoin-reading F b q))
          (hq , map¬¬ (λ { (s , hs , below) → s , hs ,
            (λ r hr rs rb → ⊆ˢ-trans (below r hr rs rb) pq) })
            (snd (subst ⟨_⟩♯ (adjoin-reading F b p) hp)))

        directed : (p : S) → ⟨ p ∈ˢ adjoin F b ⟩♯ → (q : S)
          → ⟨ q ∈ˢ adjoin F b ⟩♯
          → ⟨ ∃̄[ r ∶ S ] (r ∈ˢ adjoin F b) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)) ⟩♯
        directed p hp q hq = rec¬¬ (∃̄[ r ∶ S ]
          (r ∈ˢ adjoin F b) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)))
          (λ { (s , hs , sp) → rec¬¬ (∃̄[ r ∶ S ]
            (r ∈ˢ adjoin F b) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)))
            (λ { (t , ht , tq) → finish s hs sp t ht tq })
            (snd (subst ⟨_⟩♯ (adjoin-reading F b q) hq)) })
          (snd (subst ⟨_⟩♯ (adjoin-reading F b p) hp))
          where
          finish : (s : S) → ⟨ s ∈ˢ F ⟩♯ → ⟨ MeetBelow s (fst b) p ⟩♯
            → (t : S) → ⟨ t ∈ˢ F ⟩♯ → ⟨ MeetBelow t (fst b) q ⟩♯
            → ⟨ ∃̄[ r ∶ S ] (r ∈ˢ adjoin F b) ∧̃ ((r ⊆ˢ p) ∧̃ (r ⊆ˢ q)) ⟩♯
          finish s hs sp t ht tq = ∣ fst w , member , ∧̃-lb₁ p′ q′ , ∧̃-lb₂ p′ q′ ∣¬¬
            where
            s′ = s , fst filter s hs
            t′ = t , fst filter t ht
            p′ = p , bounded p hp
            q′ = q , bounded q hq
            w = p′ ⊓ᴮ q′

            member : ⟨ fst w ∈ˢ adjoin F b ⟩♯
            member = subst ⟨_⟩♯ (sym (adjoin-reading F b (fst w)))
              (snd w , ∣ fst (s′ ⊓ᴮ t′) , Members.contains-meet s′ t′ hs ht ,
                (λ r hr rst rb → ∧̃-glb p′ q′ (r , hr)
                  (sp r hr (⊆ˢ-trans rst (∧̃-lb₁ s′ t′)) rb)
                  (tq r hr (⊆ˢ-trans rst (∧̃-lb₂ s′ t′)) rb)) ∣¬¬)

      adjoin-least : (b : Pt B) (G : S) → ⟨ IsFilter G ⟩♯
        → ⟨ F ⊆ˢ G ⟩♯ → ⟨ fst b ∈ˢ G ⟩♯ → ⟨ adjoin F b ⊆ˢ G ⟩♯
      adjoin-least b G good contains generator p hp = rec¬¬ (p ∈ˢ G)
        (λ { (s , hs , below) → Target.contains-upward (s′ s hs ⊓ᴮ b) p′
          (Target.contains-meet (s′ s hs) b (contains s hs) generator)
          (meetBelow-bound (s′ s hs) b p′ below) })
        (snd (subst ⟨_⟩♯ (adjoin-reading F b p) hp))
        where
        module Target = OnSet G good using ( contains-meet; contains-upward )
        p′ = p , fst (subst ⟨_⟩♯ (adjoin-reading F b p) hp)
        s′ : (s : S) → ⟨ s ∈ˢ F ⟩♯ → Pt B
        s′ s hs = s , fst filter s hs

      adjoin-fixed : (b : Pt B) → ⟨ fst b ∈ˢ F ⟩♯ → adjoin F b ≡ F
      adjoin-fixed b hb = extensional (λ p → Ω♯≡
        (adjoin-least b F filter (λ s hs → hs) hb p) (adjoin-contains b p))

      adjoin-proper : (b : Pt B) → Proper (adjoin F b) ≡ ((fst (¬ᴮ b) ∈ˢ F) ⇒̃ ⊥̃)
      adjoin-proper b = Ω♯≡ forward backward
        where
        forward : ⟨ Proper (adjoin F b) ⟩♯ → ⟨ (fst (¬ᴮ b) ∈ˢ F) ⇒̃ ⊥̃ ⟩♯
        forward proper hc = proper
          (subst (λ p → ⟨ fst p ∈ˢ adjoin F b ⟩♯) (¬-∧̃ b)
            (OnSet.contains-meet (adjoin F b) (adjoin-filter b) b (¬ᴮ b)
              (adjoin-generator b) (adjoin-contains b (fst (¬ᴮ b)) hc)))

        backward : ⟨ (fst (¬ᴮ b) ∈ˢ F) ⇒̃ ⊥̃ ⟩♯ → ⟨ Proper (adjoin F b) ⟩♯
        backward absent member = rec¬¬ ⊥̃
          (λ { (s , hs , below) → absent (Members.contains-upward (s′ s hs) (¬ᴮ b) hs
            (∧̃⊥→≤¬ (s′ s hs) b
              (≤⊥→≡⊥ (s′ s hs ⊓ᴮ b) (meetBelow-bound (s′ s hs) b ⊥ᴮ below)))) })
          (snd (subst ⟨_⟩♯ (adjoin-reading F b (fst ⊥ᴮ)) member))
          where
          s′ : (s : S) → ⟨ s ∈ˢ F ⟩♯ → Pt B
          s′ s hs = s , fst filter s hs

    Maximal : S → Ω♯ (ℓ-suc ℓ)
    Maximal F = IsFilter F ∧̃ (Proper F ∧̃
      (∀̃[ G ∶ S ] IsFilter G ⇒̃ (Proper G ⇒̃ ((F ⊆ˢ G) ⇒̃ (G ⊆ˢ F)))))

    module WithLEM where

      maximal-decides : (F : S) → ⟨ Maximal F ⟩♯
        → (b : Pt B) → ⟨ (fst b ∈ˢ F) ∨̄ (fst (¬ᴮ b) ∈ˢ F) ⟩♯
      maximal-decides F maximal b = byCases (fst (¬ᴮ b) ∈ˢ F) ((fst b ∈ˢ F) ∨̄ (fst (¬ᴮ b) ∈ˢ F))
        (λ hc → ∣ inr hc ∣¬¬) λ absent → ∣ inl
        (snd (snd maximal) (adjoin F b) (Extension.adjoin-filter b)
          (subst ⟨_⟩♯ (sym (Extension.adjoin-proper b)) absent)
          (Extension.adjoin-contains b) (fst b) (Extension.adjoin-generator b)) ∣¬¬
        where
        module Extension = OnFilter F (fst maximal) using ( adjoin-contains; adjoin-filter; adjoin-generator; adjoin-proper )

    decides-maximal : (F : S) → ⟨ IsFilter F ⟩♯ → ⟨ Proper F ⟩♯
      → ((b : Pt B) → ⟨ (fst b ∈ˢ F) ∨̄ (fst (¬ᴮ b) ∈ˢ F) ⟩♯) → ⟨ Maximal F ⟩♯
    decides-maximal F filter proper decides = filter , proper , maximal
      where
      maximal : (G : S) → ⟨ IsFilter G ⟩♯ → ⟨ Proper G ⟩♯
        → ⟨ F ⊆ˢ G ⟩♯ → ⟨ G ⊆ˢ F ⟩♯
      maximal G good properG contains p hp = rec¬¬ (p ∈ˢ F)
        (λ { (inl member) → member
           ; (inr complement) → ⊥*-rec (properG
               (subst (λ b → ⟨ fst b ∈ˢ G ⟩♯) (¬-∧̃ p′)
                 (OnSet.contains-meet G good p′ (¬ᴮ p′) hp (contains (fst (¬ᴮ p′)) complement)))) })
        (decides p′)
        where
        p′ = p , fst good p hp

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasSeparation )
  open WithSeparation (OrdinaryZFC.equality-reflects model) Sets.extensional Sets.hasSeparation public
