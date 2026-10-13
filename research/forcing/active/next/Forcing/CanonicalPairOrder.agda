{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CanonicalPairOrder {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; con; var; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( KPair; Entry; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮
  using ( Ordinal; ordinal-irreflexive; ordinal-relation-transitive; ordinal-comparable; ordinal-minimum )
open import Forcing.OrdinalPairSyntax 𝒮
  using ( Maximum; Lex; CanonicalLess; PairMaximum; First; Second
        ; canonicalAt; pairMaximumAt; firstAt; secondAt )
open import Forcing.WellOrder 𝒮 using ( WellOrder; Irreflexive; Transitive; Comparable; Minimum )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.Products
import Forcing.BinaryRelations
import Forcing.OrdinalPairSyntax
import Forcing.OrdinalMaximum
import Forcing.OrdinaryNaturals

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private module Reading = Forcing.OrdinalPairSyntax.WithConstants 𝒮 S id using ( canonical-reading; first-reading; pair-maximum-reading; second-reading )

private
  foldLess : {P : Ω♯ (ℓ-suc ℓ)} (p q : S)
    → ((a b c d m n : S) → ⟨ KPair p a b ⟩♯ → ⟨ KPair q c d ⟩♯
      → ⟨ Maximum a b m ⟩♯ → ⟨ Maximum c d n ⟩♯
      → ⟨ Lex m n (Lex a c (b ∈ˢ d)) ⟩♯ → ⟨ P ⟩♯)
    → ⟨ CanonicalLess p q ⟩♯ → ⟨ P ⟩♯
  foldLess {P} p q use = rec¬¬ P (λ { (a , rest) →
    rec¬¬ P (λ { (b , rest) → rec¬¬ P (λ { (c , rest) →
    rec¬¬ P (λ { (d , rest) → rec¬¬ P (λ { (m , rest) →
    rec¬¬ P (λ { (n , pairP , pairQ , maximumP , maximumQ , lower) →
      use a b c d m n pairP pairQ maximumP maximumQ lower }) rest }) rest }) rest }) rest }) rest })

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; module WithExtensionality )
  private module Unique = Pairing.WithExtensionality Sets.extensional using ( ordered-unique )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )
  private module Maxima = Forcing.OrdinalMaximum.WithEquality 𝒮 reflect realize describes using ( left-bound; right-bound; module OnOrdinal )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( successor; successor-spec; natural-unique )

  module OnOrdinal (A : S) (ordinal : ⟨ Ordinal A ⟩♯) where

    private module Max = Maxima.OnOrdinal A ordinal using ( lex-irreflexive; lex-transitive; maximum-law; maximum-member; unique; maximum )

    carrier : S
    carrier = Products.cartesian A A

    carrier-reading : (p : S)
      → (p ∈ˢ carrier) ≡ Forcing.Products.Product 𝒮 A A p
    carrier-reading = Products.cartesian-reading A A

    private module Built = Relations.FromFormula carrier carrier (canonicalAt zero (suc zero)) using ( entry-reading; relation )

    relation : S
    relation = Built.relation

    relation-reading : (p q : S)
      → Entry p q relation ≡ ((p ∈ˢ carrier) ∧̃ ((q ∈ˢ carrier) ∧̃ CanonicalLess p q))
    relation-reading p q = Built.entry-reading p q
      ∙ cong ((p ∈ˢ carrier) ∧̃_) (cong ((q ∈ˢ carrier) ∧̃_)
        (Reading.canonical-reading zero (suc zero) (p ∷ q ∷ [])))

    private
      foldPair : {P : Ω♯ (ℓ-suc ℓ)} (p : S) → ⟨ p ∈ˢ carrier ⟩♯
        → ((a b : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ b ∈ˢ A ⟩♯ → ⟨ KPair p a b ⟩♯ → ⟨ P ⟩♯) → ⟨ P ⟩♯
      foldPair {P} p hp use = rec¬¬ P
        (λ { (a , ha , rest) → rec¬¬ P
          (λ { (b , hb , pair) → use a b ha hb pair }) rest }) (subst ⟨_⟩♯ (carrier-reading p) hp)

      lower-in : (p q a b c d : S)
        (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯) (hc : ⟨ c ∈ˢ A ⟩♯) (hd : ⟨ d ∈ˢ A ⟩♯)
        → ⟨ KPair p a b ⟩♯ → ⟨ KPair q c d ⟩♯
        → ⟨ Lex (Max.maximum a b ha hb) (Max.maximum c d hc hd) (Lex a c (b ∈ˢ d)) ⟩♯
        → ⟨ CanonicalLess p q ⟩♯
      lower-in p q a b c d ha hb hc hd pairP pairQ lower =
        ∣ a , ∣ b , ∣ c , ∣ d , ∣ Max.maximum a b ha hb , ∣ Max.maximum c d hc hd ,
          pairP , pairQ , Max.maximum-law a b ha hb , Max.maximum-law c d hc hd , lower ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬

      lower-out : (p q a b c d : S)
        (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯) (hc : ⟨ c ∈ˢ A ⟩♯) (hd : ⟨ d ∈ˢ A ⟩♯)
        → ⟨ KPair p a b ⟩♯ → ⟨ KPair q c d ⟩♯ → ⟨ CanonicalLess p q ⟩♯
        → ⟨ Lex (Max.maximum a b ha hb) (Max.maximum c d hc hd) (Lex a c (b ∈ˢ d)) ⟩♯
      lower-out p q a b c d ha hb hc hd pairP pairQ = foldLess
        {P = Lex (Max.maximum a b ha hb) (Max.maximum c d hc hd) (Lex a c (b ∈ˢ d))} p q
        (λ u v x y m n pairU pairX maximumU maximumX lower →
          let first = Equality.kPair-injective p a b u v pairP pairU
              second = Equality.kPair-injective q c d x y pairQ pairX
              left = subst (λ z → ⟨ Maximum a z m ⟩♯) (sym (snd first))
                (subst (λ z → ⟨ Maximum z v m ⟩♯) (sym (fst first)) maximumU)
              right = subst (λ z → ⟨ Maximum c z n ⟩♯) (sym (snd second))
                (subst (λ z → ⟨ Maximum z y n ⟩♯) (sym (fst second)) maximumX)
              aligned = subst (λ z → ⟨ Lex m n (Lex a c (b ∈ˢ z)) ⟩♯) (sym (snd second))
                (subst (λ z → ⟨ Lex m n (Lex a z (b ∈ˢ y)) ⟩♯) (sym (fst second))
                (subst (λ z → ⟨ Lex m n (Lex a x (z ∈ˢ y)) ⟩♯) (sym (snd first))
                (subst (λ z → ⟨ Lex m n (Lex z x (v ∈ˢ y)) ⟩♯) (sym (fst first)) lower)))
          in subst (λ z → ⟨ Lex (Max.maximum a b ha hb) z (Lex a c (b ∈ˢ d)) ⟩♯)
            (Max.unique c d n (Max.maximum c d hc hd) hc hd right (Max.maximum-law c d hc hd))
            (subst (λ z → ⟨ Lex z n (Lex a c (b ∈ˢ d)) ⟩♯)
              (Max.unique a b m (Max.maximum a b ha hb) ha hb left (Max.maximum-law a b ha hb)) aligned))

    irreflexive : ⟨ Irreflexive carrier relation ⟩♯
    irreflexive p hp self = foldPair {P = ⊥̃} p hp (λ a b ha hb pair →
      Max.lex-irreflexive (Max.maximum a b ha hb) (Max.maximum-member a b ha hb)
        (Lex a a (b ∈ˢ b))
        (Max.lex-irreflexive a ha (b ∈ˢ b) (ordinal-irreflexive A ordinal b hb))
        (lower-out p p a b a b ha hb ha hb pair pair (snd (snd (subst ⟨_⟩♯ (relation-reading p p) self)))))

    transitive : ⟨ Transitive carrier relation ⟩♯
    transitive p hp q hq r hr pq qr = foldPair {P = Entry p r relation} p hp (λ a b ha hb pairP →
      foldPair {P = Entry p r relation} q hq (λ c d hc hd pairQ →
      foldPair {P = Entry p r relation} r hr (λ e f he hf pairR →
        subst ⟨_⟩♯ (sym (relation-reading p r)) (hp , hr ,
          lower-in p r a b e f ha hb he hf pairP pairR
            (Max.lex-transitive (Max.maximum a b ha hb) (Max.maximum c d hc hd) (Max.maximum e f he hf)
              (Max.maximum-member a b ha hb) (Max.maximum-member c d hc hd) (Max.maximum-member e f he hf)
              (Lex a c (b ∈ˢ d)) (Lex c e (d ∈ˢ f)) (Lex a e (b ∈ˢ f))
              (Max.lex-transitive a c e ha hc he (b ∈ˢ d) (d ∈ˢ f) (b ∈ˢ f)
                (ordinal-relation-transitive A ordinal b hb d hd f hf))
              (lower-out p q a b c d ha hb hc hd pairP pairQ (snd (snd (subst ⟨_⟩♯ (relation-reading p q) pq))))
              (lower-out q r c d e f hc hd he hf pairQ pairR (snd (snd (subst ⟨_⟩♯ (relation-reading q r) qr)))))))))

    private module Compare (p q a b c d : S) (hp : ⟨ p ∈ˢ carrier ⟩♯) (hq : ⟨ q ∈ˢ carrier ⟩♯) (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯) (hc : ⟨ c ∈ˢ A ⟩♯) (hd : ⟨ d ∈ˢ A ⟩♯) (pairP : ⟨ KPair p a b ⟩♯) (pairQ : ⟨ KPair q c d ⟩♯) where

      private
        m = Max.maximum a b ha hb
        n = Max.maximum c d hc hd
        Target = (p ≈ˢ q) ∨̄ (Entry p q relation ∨̄ Entry q p relation)

        before : ⟨ Lex m n (Lex a c (b ∈ˢ d)) ⟩♯ → ⟨ Target ⟩♯
        before lower = ∣ inr ∣ inl (subst ⟨_⟩♯ (sym (relation-reading p q))
          (hp , hq , lower-in p q a b c d ha hb hc hd pairP pairQ lower)) ∣¬¬ ∣¬¬

        after : ⟨ Lex n m (Lex c a (d ∈ˢ b)) ⟩♯ → ⟨ Target ⟩♯
        after lower = ∣ inr ∣ inr (subst ⟨_⟩♯ (sym (relation-reading q p))
          (hq , hp , lower-in q p c d a b hc hd ha hb pairQ pairP lower)) ∣¬¬ ∣¬¬

        last : ⟨ m ≈ˢ n ⟩♯ → ⟨ a ≈ˢ c ⟩♯ → ⟨ Target ⟩♯
        last sameMax sameFirst = rec¬¬ Target
          (λ { (inl sameSecond) → ∣ inl (realize p q
              (Unique.ordered-unique p a b pairP
                ∙ cong₂ Pairing.ordered (reflect a c sameFirst) (reflect b d sameSecond)
                ∙ sym (Unique.ordered-unique q c d pairQ))) ∣¬¬
             ; (inr lower) → rec¬¬ Target
               (λ { (inl bd) → before ∣ inr (sameMax , ∣ inr (sameFirst , bd) ∣¬¬) ∣¬¬
                  ; (inr db) → after ∣ inr (realize n m (sym (reflect m n sameMax)) ,
                      ∣ inr (realize c a (sym (reflect a c sameFirst)) , db) ∣¬¬) ∣¬¬ }) lower })
          (ordinal-comparable A ordinal b hb d hd)

        first : ⟨ m ≈ˢ n ⟩♯ → ⟨ Target ⟩♯
        first sameMax = rec¬¬ Target
          (λ { (inl sameFirst) → last sameMax sameFirst
             ; (inr lower) → rec¬¬ Target
               (λ { (inl ac) → before ∣ inr (sameMax , ∣ inl ac ∣¬¬) ∣¬¬
                  ; (inr ca) → after ∣ inr (realize n m (sym (reflect m n sameMax)) , ∣ inl ca ∣¬¬) ∣¬¬ }) lower })
          (ordinal-comparable A ordinal a ha c hc)

      result : ⟨ Target ⟩♯
      result = rec¬¬ Target
        (λ { (inl sameMax) → first sameMax
           ; (inr lower) → rec¬¬ Target
             (λ { (inl mn) → before ∣ inl mn ∣¬¬ ; (inr nm) → after ∣ inl nm ∣¬¬ }) lower })
        (ordinal-comparable A ordinal m (Max.maximum-member a b ha hb) n (Max.maximum-member c d hc hd))

    comparable : ⟨ Comparable carrier relation ⟩♯
    comparable p hp q hq = foldPair {P = (p ≈ˢ q) ∨̄ (Entry p q relation ∨̄ Entry q p relation)} p hp
      (λ a b ha hb pairP → foldPair {P = (p ≈ˢ q) ∨̄ (Entry p q relation ∨̄ Entry q p relation)} q hq
        (λ c d hc hd pairQ → Compare.result p q a b c d hp hq ha hb hc hd pairP pairQ))

    private module Projection (φ : Formula S 2) (Q : S → S → Ω♯ (ℓ-suc ℓ)) (reading : (p z : S) → ((p ∷ z ∷ []) ⊨ φ) ≡ Q p z) where

      image : S → S
      image D = ℩ (Sets.hasSeparation A (∃̇∈ (con D) φ))

      image-reading : (D z : S)
        → (z ∈ˢ image D) ≡ ((z ∈ˢ A) ∧̃ (∃̄[ p ∶ S ] (p ∈ˢ D) ∧̃ Q p z))
      image-reading D z = ℩-spec (Sets.hasSeparation A (∃̇∈ (con D) φ)) z
        ∙ cong ((z ∈ˢ A) ∧̃_) (cong (λ P → ∃̄[ p ∶ S ] (p ∈ˢ D) ∧̃ P p)
          (funExt (λ p → reading p z)))

      image-in : (D p z : S) → ⟨ p ∈ˢ D ⟩♯ → ⟨ z ∈ˢ A ⟩♯ → ⟨ Q p z ⟩♯ → ⟨ z ∈ˢ image D ⟩♯
      image-in D p z hp hz body = subst ⟨_⟩♯ (sym (image-reading D z)) (hz , ∣ p , hp , body ∣¬¬)

      slice : S → S → S
      slice D m = ℩ (Sets.hasSeparation D (unary φ (m ∷ [])))

      slice-reading : (D m p : S) → (p ∈ˢ slice D m) ≡ ((p ∈ˢ D) ∧̃ Q p m)
      slice-reading D m p = ℩-spec (Sets.hasSeparation D (unary φ (m ∷ []))) p
        ∙ cong ((p ∈ˢ D) ∧̃_) (unary-reading φ (m ∷ []) p ∙ reading p m)

      slice-nonempty : (D m : S) → ⟨ m ∈ˢ image D ⟩♯ → ⟨ ∃̄[ p ∶ S ] p ∈ˢ slice D m ⟩♯
      slice-nonempty D m member = map¬¬
        (λ { (p , hp , body) → p , subst ⟨_⟩♯ (sym (slice-reading D m p)) (hp , body) })
        (snd (subst ⟨_⟩♯ (image-reading D m) member))

      least : (D : S) → ⟨ ∃̄[ p ∶ S ] p ∈ˢ D ⟩♯
        → ((p : S) → ⟨ p ∈ˢ D ⟩♯ → ⟨ ∃̄[ z ∶ S ] (z ∈ˢ A) ∧̃ Q p z ⟩♯)
        → ⟨ ∃̄[ z ∶ S ] (z ∈ˢ image D) ∧̃
          (∀̃[ y ∶ S ] (y ∈ˢ image D) ⇒̃ ((y ∈ˢ z) ⇒̃ ⊥̃)) ⟩♯
      least D nonempty total = ordinal-minimum A ordinal (image D)
        ((λ z hz → fst (subst ⟨_⟩♯ (image-reading D z) hz)) ,
          rec¬¬ (∃̄[ z ∶ S ] z ∈ˢ image D)
            (λ { (p , hp) → map¬¬ (λ { (z , hz , body) → z , image-in D p z hp hz body }) (total p hp) }) nonempty)

    private module MaximumProjection = Projection (pairMaximumAt zero (suc zero)) PairMaximum (λ p m → Reading.pair-maximum-reading zero (suc zero) (p ∷ m ∷ [])) using ( image; image-in; least; slice-nonempty; slice-reading; slice )
    private module FirstProjection = Projection (firstAt zero (suc zero)) First (λ p a → Reading.first-reading zero (suc zero) (p ∷ a ∷ [])) using ( image; image-in; image-reading; least; slice-nonempty; slice-reading; slice )
    private module SecondProjection = Projection (secondAt zero (suc zero)) Second (λ p b → Reading.second-reading zero (suc zero) (p ∷ b ∷ [])) using ( image; image-in; image-reading; least )

    private
      maximum-total : (p : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ ∃̄[ m ∶ S ] (m ∈ˢ A) ∧̃ PairMaximum p m ⟩♯
      maximum-total p hp = foldPair {P = ∃̄[ m ∶ S ] (m ∈ˢ A) ∧̃ PairMaximum p m} p hp
        (λ a b ha hb pair → ∣ Max.maximum a b ha hb , Max.maximum-member a b ha hb ,
          ∣ a , ∣ b , pair , Max.maximum-law a b ha hb ∣¬¬ ∣¬¬ ∣¬¬)

      first-total : (p : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ First p a ⟩♯
      first-total p hp = foldPair {P = ∃̄[ a ∶ S ] (a ∈ˢ A) ∧̃ First p a} p hp
        (λ a b ha hb pair → ∣ a , ha , ∣ b , pair ∣¬¬ ∣¬¬)

      second-total : (p : S) → ⟨ p ∈ˢ carrier ⟩♯ → ⟨ ∃̄[ b ∶ S ] (b ∈ˢ A) ∧̃ Second p b ⟩♯
      second-total p hp = foldPair {P = ∃̄[ b ∶ S ] (b ∈ˢ A) ∧̃ Second p b} p hp
        (λ a b ha hb pair → ∣ b , hb , ∣ a , pair ∣¬¬ ∣¬¬)

      projected-pair : (p a b : S) → ⟨ First p a ⟩♯ → ⟨ Second p b ⟩♯ → ⟨ KPair p a b ⟩♯
      projected-pair p a b first second = rec¬¬ (KPair p a b)
        (λ { (v , pairA) → rec¬¬ (KPair p a b)
          (λ { (u , pairB) → subst (λ z → ⟨ KPair p a z ⟩♯)
            (snd (Equality.kPair-injective p a v u b pairA pairB)) pairA }) second }) first

      projected-maximum : (p a b m : S) (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯)
        → ⟨ KPair p a b ⟩♯ → ⟨ PairMaximum p m ⟩♯ → Max.maximum a b ha hb ≡ m
      projected-maximum p a b m ha hb pair = rec≡ reflect realize
        (λ { (u , rest) → rec≡ reflect realize
          (λ { (v , other , maximum) →
            let equal = Equality.kPair-injective p a b u v pair other
                aligned = subst (λ z → ⟨ Maximum a z m ⟩♯) (sym (snd equal))
                  (subst (λ z → ⟨ Maximum z v m ⟩♯) (sym (fst equal)) maximum)
            in Max.unique a b (Max.maximum a b ha hb) m ha hb (Max.maximum-law a b ha hb) aligned }) rest })

    private module InSubset (D : S) (subset : ⟨ D ⊆ˢ carrier ⟩♯) (nonempty : ⟨ ∃̄[ p ∶ S ] p ∈ˢ D ⟩♯) where

      private
        Target = ∃̄[ q ∶ S ] (q ∈ˢ D) ∧̃
          (∀̃[ r ∶ S ] (r ∈ˢ D) ⇒̃ (Entry r q relation ⇒̃ ⊥̃))

      private module AtMaximum (m : S) (hm : ⟨ m ∈ˢ MaximumProjection.image D ⟩♯) (minimumM : (y : S) → ⟨ y ∈ˢ MaximumProjection.image D ⟩♯ → ⟨ y ∈ˢ m ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

        private
          D₁ = MaximumProjection.slice D m

          subset₁ : ⟨ D₁ ⊆ˢ carrier ⟩♯
          subset₁ p hp = subset p (fst (subst ⟨_⟩♯ (MaximumProjection.slice-reading D m p) hp))

          nonempty₁ : ⟨ ∃̄[ p ∶ S ] p ∈ˢ D₁ ⟩♯
          nonempty₁ = MaximumProjection.slice-nonempty D m hm

        private module AtFirst (a : S) (haImage : ⟨ a ∈ˢ FirstProjection.image D₁ ⟩♯) (minimumA : (y : S) → ⟨ y ∈ˢ FirstProjection.image D₁ ⟩♯ → ⟨ y ∈ˢ a ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

          private
            D₂ = FirstProjection.slice D₁ a

            subset₂ : ⟨ D₂ ⊆ˢ carrier ⟩♯
            subset₂ p hp = subset₁ p (fst (subst ⟨_⟩♯ (FirstProjection.slice-reading D₁ a p) hp))

            nonempty₂ : ⟨ ∃̄[ p ∶ S ] p ∈ˢ D₂ ⟩♯
            nonempty₂ = FirstProjection.slice-nonempty D₁ a haImage

          private module AtSecond (b : S) (hbImage : ⟨ b ∈ˢ SecondProjection.image D₂ ⟩♯) (minimumB : (y : S) → ⟨ y ∈ˢ SecondProjection.image D₂ ⟩♯ → ⟨ y ∈ˢ b ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

            private
              ha : ⟨ a ∈ˢ A ⟩♯
              ha = fst (subst ⟨_⟩♯ (FirstProjection.image-reading D₁ a) haImage)

              hb : ⟨ b ∈ˢ A ⟩♯
              hb = fst (subst ⟨_⟩♯ (SecondProjection.image-reading D₂ b) hbImage)

              chosen : (q : S) → ⟨ q ∈ˢ D₂ ⟩♯ → ⟨ Second q b ⟩♯ → ⟨ Target ⟩♯
              chosen q hq second = ∣ q , qD , no-earlier ∣¬¬
                where
                firstBody = subst ⟨_⟩♯ (FirstProjection.slice-reading D₁ a q) hq
                maxBody = subst ⟨_⟩♯ (MaximumProjection.slice-reading D m q) (fst firstBody)
                qD = fst maxBody
                pair = projected-pair q a b (snd firstBody) second
                maximumPath = projected-maximum q a b m ha hb pair (snd maxBody)

                no-earlier : (r : S) → ⟨ r ∈ˢ D ⟩♯ → ⟨ Entry r q relation ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
                no-earlier r hr before = foldPair {P = ⊥̃} r (subset r hr)
                  (λ c d hc hd pairR → rec¬¬ ⊥̃
                    (λ { (inl lower) → minimumM (Max.maximum c d hc hd)
                          (MaximumProjection.image-in D r (Max.maximum c d hc hd) hr
                            (Max.maximum-member c d hc hd) ∣ c , ∣ d , pairR , Max.maximum-law c d hc hd ∣¬¬ ∣¬¬)
                          (subst (λ z → ⟨ Max.maximum c d hc hd ∈ˢ z ⟩♯) maximumPath lower)
                       ; (inr (sameMax , rest)) →
                         let maxPath = reflect (Max.maximum c d hc hd) (Max.maximum a b ha hb) sameMax ∙ maximumPath
                             r₁ = subst ⟨_⟩♯ (sym (MaximumProjection.slice-reading D m r))
                               (hr , ∣ c , ∣ d , pairR , subst (λ z → ⟨ Maximum c d z ⟩♯) maxPath
                                 (Max.maximum-law c d hc hd) ∣¬¬ ∣¬¬)
                         in rec¬¬ ⊥̃
                           (λ { (inl lower) → minimumA c (FirstProjection.image-in D₁ r c r₁ hc ∣ d , pairR ∣¬¬) lower
                              ; (inr (sameFirst , lower)) →
                                let r₂ = subst ⟨_⟩♯ (sym (FirstProjection.slice-reading D₁ a r))
                                      (r₁ , ∣ d , subst (λ z → ⟨ KPair r z d ⟩♯) (reflect c a sameFirst) pairR ∣¬¬)
                                in minimumB d (SecondProjection.image-in D₂ r d r₂ hd ∣ c , pairR ∣¬¬) lower }) rest })
                    (lower-out r q c d a b hc hd ha hb pairR pair
                      (snd (snd (subst ⟨_⟩♯ (relation-reading r q) before)))))

            result : ⟨ Target ⟩♯
            result = rec¬¬ Target (λ { (q , hq , second) → chosen q hq second })
              (snd (subst ⟨_⟩♯ (SecondProjection.image-reading D₂ b) hbImage))

          result : ⟨ Target ⟩♯
          result = rec¬¬ Target
            (λ { (b , member , minimum) → AtSecond.result b member minimum })
            (SecondProjection.least D₂ nonempty₂ (λ p hp → second-total p (subset₂ p hp)))

        result : ⟨ Target ⟩♯
        result = rec¬¬ Target
          (λ { (a , member , minimum) → AtFirst.result a member minimum })
          (FirstProjection.least D₁ nonempty₁ (λ p hp → first-total p (subset₁ p hp)))

      result : ⟨ Target ⟩♯
      result = rec¬¬ Target
        (λ { (m , member , minimum) → AtMaximum.result m member minimum })
        (MaximumProjection.least D nonempty (λ p hp → maximum-total p (subset p hp)))

    minimum : ⟨ Minimum carrier relation ⟩♯
    minimum D (subset , nonempty) = InSubset.result D subset nonempty

    well-order : ⟨ WellOrder carrier relation ⟩♯
    well-order = irreflexive , transitive , comparable , minimum

    private
      into-successor : (x k m : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ k ∈ˢ A ⟩♯ → ⟨ m ∈ˢ A ⟩♯
        → ⟨ (x ∈ˢ k) ∨̄ (x ≈ˢ k) ⟩♯ → ⟨ (k ∈ˢ m) ∨̄ (k ≈ˢ m) ⟩♯
        → ⟨ x ∈ˢ Naturals.successor m ⟩♯
      into-successor x k m hx hk hm first second = rec¬¬ (x ∈ˢ Naturals.successor m)
        (λ { (inl km) → subst ⟨_⟩♯ (sym (Naturals.successor-spec m x))
            (map¬¬ (λ { (inl xk) → inl (ordinal-relation-transitive A ordinal x hx k hk m hm xk km)
                       ; (inr same) → inl (subst (λ z → ⟨ z ∈ˢ m ⟩♯) (sym (reflect x k same)) km) }) first)
           ; (inr same) → subst ⟨_⟩♯ (sym (Naturals.successor-spec m x))
             (subst (λ z → ⟨ (x ∈ˢ z) ∨̄ (x ≈ˢ z) ⟩♯) (reflect k m same) first) }) second

      square-before : (p a b : S) (ha : ⟨ a ∈ˢ A ⟩♯) (hb : ⟨ b ∈ˢ A ⟩♯) → ⟨ KPair p a b ⟩♯
        → (r : S) → ⟨ r ∈ˢ carrier ⟩♯ → ⟨ Entry r p relation ⟩♯
        → ⟨ Forcing.Products.Product 𝒮
          (Naturals.successor (Max.maximum a b ha hb)) (Naturals.successor (Max.maximum a b ha hb)) r ⟩♯
      square-before p a b ha hb pairP r hr before = foldPair
        {P = Forcing.Products.Product 𝒮
          (Naturals.successor (Max.maximum a b ha hb)) (Naturals.successor (Max.maximum a b ha hb)) r} r hr
        (λ c d hc hd pairR →
          let m = Max.maximum a b ha hb
              k = Max.maximum c d hc hd
              bound = map¬¬ (λ { (inl lower) → inl lower ; (inr (same , rest)) → inr same })
                (lower-out r p c d a b hc hd ha hb pairR pairP
                  (snd (snd (subst ⟨_⟩♯ (relation-reading r p) before))))
          in ∣ c , into-successor c k m hc (Max.maximum-member c d hc hd) (Max.maximum-member a b ha hb)
                (Maxima.left-bound c d k (Max.maximum-law c d hc hd)) bound ,
             ∣ d , into-successor d k m hd (Max.maximum-member c d hc hd) (Max.maximum-member a b ha hb)
                (Maxima.right-bound c d k (Max.maximum-law c d hc hd)) bound , pairR ∣¬¬ ∣¬¬)

    predecessor-square : (p : S) → ⟨ p ∈ˢ carrier ⟩♯
      → ⟨ ∃̄[ m ∶ S ] (m ∈ˢ A) ∧̃
        (∀̃[ r ∶ S ] (r ∈ˢ carrier) ⇒̃ (Entry r p relation ⇒̃
          Forcing.Products.Product 𝒮 (Naturals.successor m) (Naturals.successor m) r)) ⟩♯
    predecessor-square p hp = foldPair
      {P = ∃̄[ m ∶ S ] (m ∈ˢ A) ∧̃
        (∀̃[ r ∶ S ] (r ∈ˢ carrier) ⇒̃ (Entry r p relation ⇒̃
          Forcing.Products.Product 𝒮 (Naturals.successor m) (Naturals.successor m) r))} p hp
      (λ a b ha hb pair → ∣ Max.maximum a b ha hb , Max.maximum-member a b ha hb ,
        square-before p a b ha hb pair ∣¬¬)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
