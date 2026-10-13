{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Codes {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; instantiate; instantiate-reading; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Coverage; module WithRelation )
open import Forcing.WellOrderRecursion 𝒮 using ( predecessorFormula; predecessor-reading )
open import Forcing.Products 𝒮 using ( Cartesian )
open import Forcing.OrdinalPairSyntax 𝒮 using ( CanonicalLess )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse )
open import Geology.Relations 𝒮 using ( Pairs )
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
import Forcing.WellOrderRecursion
import Forcing.BoundedInduction
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Mark : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Mark c A γ β = ∃̄[ q ∶ S ] ∃̄[ n ∶ S ] KPair q γ β ∧̃ (Entry q n c ∧̃ (n ∈ˢ A))

DecodeStep : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
DecodeStep c A G β v = ∀̃[ w ∶ S ] ((w ∈ˢ v) ⇒̃ (∃̄[ γ ∶ S ] (γ ∈ˢ β) ∧̃ (Mark c A γ β ∧̃ Entry γ w G)))
  ∧̃ ((∃̄[ γ ∶ S ] (γ ∈ˢ β) ∧̃ (Mark c A γ β ∧̃ Entry γ w G)) ⇒̃ (w ∈ˢ v))

DecodingGraph : S → S → S → S → Ω♯ (ℓ-suc ℓ)
DecodingGraph κ c A G = (∀̃[ p ∶ S ] (p ∈ˢ G) ⇒̃ (∃̄[ β ∶ S ] ∃̄[ v ∶ S ] (β ∈ˢ κ) ∧̃ KPair p β v))
  ∧̃ (Coverage G κ ∧̃ (∀̃[ β ∶ S ] ∀̃[ v ∶ S ] Entry β v G ⇒̃ DecodeStep c A G β v))

CanonicalOn : S → S → S → Ω♯ (ℓ-suc ℓ)
CanonicalOn κ P Wc = Cartesian κ κ P ∧̃ (Pairs Wc ∧̃ (∀̃[ p ∶ S ] ∀̃[ q ∶ S ]
  (Entry p q Wc ⇒̃ ((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q)))
  ∧̃ (((p ∈ˢ P) ∧̃ ((q ∈ˢ P) ∧̃ CanonicalLess p q)) ⇒̃ Entry p q Wc)))

Codes : S → S → S → Ω♯ (ℓ-suc ℓ)
Codes A κ x = ∃̄[ P ∶ S ] ∃̄[ Wc ∶ S ] ∃̄[ c ∶ S ] ∃̄[ G ∶ S ] ∃̄[ β₀ ∶ S ]
  CanonicalOn κ P Wc ∧̃ (Collapse P Wc c ∧̃ (DecodingGraph κ c A G ∧̃ ((β₀ ∈ˢ κ) ∧̃ Entry β₀ x G)))

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three
  five : ∀ {n} → Fin (6 + n)
  five = suc four
  six : ∀ {n} → Fin (7 + n)
  six = suc five

  markAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
  markAt c A γ β = ∃̇ (∃̇ (kPairAt one (suc (suc γ)) (suc (suc β))
    ∧̇ (entryAt one zero (suc (suc c)) ∧̇ (var zero ∈̇ var (suc (suc A))))))

  memberAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
  memberAt c A G β w = ∃̇∈ (var β) (markAt (suc c) (suc A) zero (suc β) ∧̇ entryAt zero (suc w) (suc G))

  stepSchema : Formula S 5
  stepSchema = ∀̇ (((var zero ∈̇ var one) ⇒̇ memberAt four five three two zero)
    ∧̇ (memberAt four five three two zero ⇒̇ (var zero ∈̇ var one)))

  imageSchema : Formula S 5
  imageSchema = memberAt three four one two zero

  positions : S → S → Fin 5 → Term S 3
  positions c A zero = var zero
  positions c A (suc zero) = var (suc zero)
  positions c A (suc (suc zero)) = var (suc (suc zero))
  positions c A (suc (suc (suc zero))) = con c
  positions c A (suc (suc (suc (suc zero)))) = con A

decodeFormula : S → S → Formula S 3
decodeFormula c A = instantiate (positions c A) stepSchema

decode-reading : (c A G β t : S) → Result (decodeFormula c A) G β t ≡ DecodeStep c A G β t
decode-reading c A G β t = instantiate-reading (positions c A) stepSchema
  (t ∷ β ∷ G ∷ []) (t ∷ β ∷ G ∷ c ∷ A ∷ [])
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl
     ; (suc (suc (suc zero))) → refl ; (suc (suc (suc (suc zero)))) → refl })

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( membership-graph; membership-reading; coded-well-order )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( range; entry-range )
  private module Recursion = Forcing.WellOrderRecursion.FromZFC 𝒮 model describes using ( module On )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )

  module OnOrdinal (κ c A : S) (ordinal : ⟨ Ordinal κ ⟩♯) where

    private
      E = Ordinals.membership-graph κ
      ρ = predecessorFormula κ E
      φ = decodeFormula c A

      before : (γ β : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ γ ∈ˢ β ⟩♯ → ⟨ WithRelation.Before ρ γ β ⟩♯
      before γ β hβ hγ = subst ⟨_⟩♯ (sym (predecessor-reading κ E γ β))
        (hγκ , subst ⟨_⟩♯ (sym (Ordinals.membership-reading κ γ β)) (hγκ , hβ , hγ))
        where
        hγκ = ordinal-transitive κ ordinal β hβ γ hγ

      Member : S → S → S → Ω♯ (ℓ-suc ℓ)
      Member G β w = ∃̄[ γ ∶ S ] (γ ∈ˢ β) ∧̃ (Mark c A γ β ∧̃ Entry γ w G)

      relocate-member : (G H β w : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ WithRelation.Domain ρ H β ⟩♯
        → ⟨ WithRelation.Compatible ρ G H β ⟩♯ → ⟨ Member G β w ⟩♯ → ⟨ Member H β w ⟩♯
      relocate-member G H β w hβ domain compatible = rec¬¬ (Member H β w)
        (λ { (γ , hγ , mark , entry) → rec¬¬ (Member H β w)
          (λ { (u , found) → ∣ γ , hγ , mark , subst (λ x → ⟨ Entry γ x H ⟩♯)
            (sym (equality-reflects w u (compatible γ (before γ β hβ hγ) w u (entry , found)))) found ∣¬¬ })
          (domain γ (before γ β hβ hγ)) })

      total : (G β : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ WithRelation.Domain ρ G β ⟩♯ → ⟨ ∃̄[ t ∶ S ] Result φ G β t ⟩♯
      total G β _ _ = ∣ t , subst ⟨_⟩♯ (sym (decode-reading c A G β t)) step ∣¬¬
        where
        supplier = Sets.hasSeparation (Graphs.range G) (unary imageSchema (G ∷ β ∷ c ∷ A ∷ []))
        t = ℩ supplier
        reading : (w : S) → (w ∈ˢ t) ≡ ((w ∈ˢ Graphs.range G) ∧̃ Member G β w)
        reading w = ℩-spec supplier w ∙ cong ((w ∈ˢ Graphs.range G) ∧̃_) (unary-reading imageSchema (G ∷ β ∷ c ∷ A ∷ []) w)
        step : ⟨ DecodeStep c A G β t ⟩♯
        step w = (λ hw → snd (subst ⟨_⟩♯ (reading w) hw)) ,
          (λ member → subst ⟨_⟩♯ (sym (reading w)) (rec¬¬ (w ∈ˢ Graphs.range G)
            (λ { (γ , _ , _ , entry) → Graphs.entry-range G γ w entry }) member , member))

      functional : (G β s t : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ WithRelation.Domain ρ G β ⟩♯
        → ⟨ Result φ G β s ⟩♯ → ⟨ Result φ G β t ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      functional G β s t _ _ rs rt = equality-realizes s t (Sets.extensional (λ w → Ω♯≡
        (λ hw → snd (subst ⟨_⟩♯ (decode-reading c A G β t) rt w) (fst (subst ⟨_⟩♯ (decode-reading c A G β s) rs w) hw))
        (λ hw → snd (subst ⟨_⟩♯ (decode-reading c A G β s) rs w) (fst (subst ⟨_⟩♯ (decode-reading c A G β t) rt w) hw))))

      relocate : (G H β t : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ WithRelation.Domain ρ G β ⟩♯
        → ⟨ WithRelation.Domain ρ H β ⟩♯ → ⟨ WithRelation.Compatible ρ G H β ⟩♯
        → ⟨ Result φ G β t ⟩♯ → ⟨ Result φ H β t ⟩♯
      relocate G H β t hβ domainG domainH compatible result =
        subst ⟨_⟩♯ (sym (decode-reading c A H β t)) (λ w →
          (λ hw → relocate-member G H β w hβ domainH compatible (fst (step w) hw)) ,
          (λ member → snd (step w) (relocate-member H G β w hβ domainG
            (λ γ hγ u v (eu , ev) → equality-realizes u v
              (sym (equality-reflects v u (compatible γ hγ v u (ev , eu))))) member)))
        where
        step = subst ⟨_⟩♯ (decode-reading c A G β t) result

      operator : WithRelation.Operator ρ κ φ
      operator = record { total = total ; relocate = relocate ; functional = functional }

      module Values = Recursion.On κ E (Ordinals.coded-well-order κ ordinal) φ operator using ( complete )

    decode-exists : ⟨ ∃̄[ G ∶ S ] DecodingGraph κ c A G ⟩♯
    decode-exists = map¬¬
      (λ { (G , graph , coverage) → G ,
        (λ p hp → map¬¬ (λ { (β , rest) → β , map¬¬ (λ { (v , hβ , pair) → v , hβ , pair }) rest }) (fst graph p hp)) ,
        coverage ,
        (λ β v entry → subst ⟨_⟩♯ (decode-reading c A G β v) (snd (snd graph β v entry))) })
      Values.complete

    private
      Agree : S → S → S → Ω♯ (ℓ-suc ℓ)
      Agree G H β = ∀̃[ v ∶ S ] ∀̃[ v′ ∶ S ] Entry β v G ⇒̃ (Entry β v′ H ⇒̃ (v ≈ˢ v′))

      agreeSchema : Formula S 3
      agreeSchema = ∀̇ (∀̇ (entryAt two one three ⇒̇ (entryAt two zero four ⇒̇ (var one ≐ var zero))))

    decode-unique : (G H : S) → ⟨ DecodingGraph κ c A G ⟩♯ → ⟨ DecodingGraph κ c A H ⟩♯
      → (β v v′ : S) → ⟨ β ∈ˢ κ ⟩♯ → ⟨ Entry β v G ⟩♯ → ⟨ Entry β v′ H ⟩♯ → v ≡ v′
    decode-unique G H (_ , coverG , stepG) (_ , coverH , stepH) β v v′ hβ ev ev′ =
      equality-reflects v v′ (subst ⟨_⟩♯ (reading β) (Induction.formula-induction κ (ordinal-transitive κ ordinal)
        (unary agreeSchema (G ∷ H ∷ [])) (λ β hβ ih → subst ⟨_⟩♯ (sym (reading β)) (at β hβ (λ γ hγ → subst ⟨_⟩♯ (reading γ) (ih γ hγ)))) β hβ) v v′ ev ev′)
      where
      reading : (β : S) → ((β ∷ []) ⊨ unary agreeSchema (G ∷ H ∷ [])) ≡ Agree G H β
      reading β = unary-reading agreeSchema (G ∷ H ∷ []) β
      at : (β : S) → ⟨ β ∈ˢ κ ⟩♯ → ((γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Agree G H γ ⟩♯) → ⟨ Agree G H β ⟩♯
      at β hβ ih u u′ eu eu′ = equality-realizes u u′ (Sets.extensional (λ w → Ω♯≡ (into G H w eu eu′ stepG stepH coverH ih′) (into H G w eu′ eu stepH stepG coverG ih″)))
        where
        ih′ : (γ x y : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ x G ⟩♯ → ⟨ Entry γ y H ⟩♯ → x ≡ y
        ih′ γ x y hγ ex ey = equality-reflects x y (ih γ hγ x y ex ey)
        ih″ : (γ x y : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ x H ⟩♯ → ⟨ Entry γ y G ⟩♯ → x ≡ y
        ih″ γ x y hγ ex ey = sym (equality-reflects y x (ih γ hγ y x ey ex))
        into : (G₁ G₂ w : S) {u₁ u₂ : S} → ⟨ Entry β u₁ G₁ ⟩♯ → ⟨ Entry β u₂ G₂ ⟩♯
          → ((β v : S) → ⟨ Entry β v G₁ ⟩♯ → ⟨ DecodeStep c A G₁ β v ⟩♯)
          → ((β v : S) → ⟨ Entry β v G₂ ⟩♯ → ⟨ DecodeStep c A G₂ β v ⟩♯)
          → ⟨ Coverage G₂ κ ⟩♯
          → ((γ x y : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ x G₁ ⟩♯ → ⟨ Entry γ y G₂ ⟩♯ → x ≡ y)
          → ⟨ w ∈ˢ u₁ ⟩♯ → ⟨ w ∈ˢ u₂ ⟩♯
        into G₁ G₂ w {u₁} {u₂} e₁ e₂ step₁ step₂ cover₂ agree hw = snd (step₂ β u₂ e₂ w)
          (rec¬¬ (¬¬♯ _)
            (λ { (γ , hγ , mark , entry) → map¬¬
              (λ { (y , found) → γ , hγ , mark , subst (λ x → ⟨ Entry γ x G₂ ⟩♯) (sym (agree γ w y hγ entry found)) found })
              (cover₂ γ (ordinal-transitive κ ordinal β hβ γ hγ)) })
            (fst (step₁ β u₁ e₁ w) hw))
