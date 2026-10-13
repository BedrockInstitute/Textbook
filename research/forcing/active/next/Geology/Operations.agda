{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Operations {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; unary; unary-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.PairProperties 𝒮 using ( Intersection; Restriction; Starts )
open import Geology.Relations 𝒮 using ( Pairs; Image; Converse; Composite; MembershipOn )
import Forcing.OrdinaryOperations
import Forcing.GraphOperations
import Forcing.ProductBounds
import Forcing.PairProperties
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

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

  imageSchema : Formula S 3
  imageSchema = ∃̇∈ (var two) (entryAt zero one two)

  converseSchema : Formula S 2
  converseSchema = ∃̇ (∃̇ (kPairAt two one zero ∧̇ entryAt zero one three))

  compositeSchema : Formula S 3
  compositeSchema = ∃̇ (∃̇ (kPairAt two one zero ∧̇ ∃̇ (entryAt two zero four ∧̇ entryAt zero one five)))

  membershipSchema : Formula S 2
  membershipSchema = ∃̇ (∃̇ (kPairAt two one zero ∧̇ (var one ∈̇ var zero)))

  meetSchema : Formula S 2
  meetSchema = var zero ∈̇ var one

  startsSchema : Formula S 2
  startsSchema = ∃̇ (∃̇ (kPairAt two one zero ∧̇ (var one ∈̇ var three)))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model describes using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  open Products public using ( cartesian; cartesian-reading )

  private
    separated : ∀ {n} → S → Formula S (suc n) → Vec S n → S
    separated a φ parameters = ℩ (Sets.hasSeparation a (unary φ parameters))

    separated-reading : ∀ {n} (a : S) (φ : Formula S (suc n)) (parameters : Vec S n) (x : S)
      → (x ∈ˢ separated a φ parameters) ≡ ((x ∈ˢ a) ∧̃ ((x ∷ parameters) ⊨ φ))
    separated-reading a φ parameters x = ℩-spec (Sets.hasSeparation a (unary φ parameters)) x
      ∙ cong ((x ∈ˢ a) ∧̃_) (unary-reading φ parameters x)

  carrier : S → S
  carrier F = Graphs.union (Graphs.union F)

  entry-carrier : (x y F : S) → ⟨ Entry x y F ⟩♯ → ⟨ (x ∈ˢ carrier F) ∧̃ (y ∈ˢ carrier F) ⟩♯
  entry-carrier x y F = rec¬¬ ((x ∈ˢ carrier F) ∧̃ (y ∈ˢ carrier F))
    (λ { (p , hp , (single , double , _)) →
      rec¬¬ (x ∈ˢ carrier F) (λ { (w , hw , (xw , _)) → into p w x hp hw xw }) single ,
      rec¬¬ (y ∈ˢ carrier F) (λ { (w , hw , (_ , yw , _)) → into p w y hp hw yw }) double })
    where
    into : (p w v : S) → ⟨ p ∈ˢ F ⟩♯ → ⟨ w ∈ˢ p ⟩♯ → ⟨ v ∈ˢ w ⟩♯ → ⟨ v ∈ˢ carrier F ⟩♯
    into p w v hp hw hv = subst ⟨_⟩♯ (sym (Graphs.union-reading (Graphs.union F) v))
      ∣ w , subst ⟨_⟩♯ (sym (Graphs.union-reading F w)) ∣ p , hp , hw ∣¬¬ , hv ∣¬¬

  image : S → S → S
  image F X = separated (carrier F) imageSchema (F ∷ X ∷ [])

  image-law : (F X : S) → ⟨ Image F X (image F X) ⟩♯
  image-law F X y =
    (λ hy → snd (subst ⟨_⟩♯ (separated-reading (carrier F) imageSchema (F ∷ X ∷ []) y) hy)) ,
    (λ found → subst ⟨_⟩♯ (sym (separated-reading (carrier F) imageSchema (F ∷ X ∷ []) y))
      (rec¬¬ (y ∈ˢ carrier F) (λ { (x , _ , entry) → snd (entry-carrier x y F entry) }) found , found))

  converse : S → S
  converse F = separated (cartesian (carrier F) (carrier F)) converseSchema (F ∷ [])

  converse-law : (F : S) → ⟨ Converse F (converse F) ⟩♯
  converse-law F =
    (λ q hq → map¬¬ (λ { (x , rest) → x , map¬¬ (λ { (y , pair , _) → y , pair }) rest }) (body q hq)) ,
    λ x y → out x y , into x y
    where
    G = converse F
    reading : (q : S) → (q ∈ˢ G) ≡ ((q ∈ˢ cartesian (carrier F) (carrier F))
      ∧̃ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ Entry y x F))
    reading q = separated-reading (cartesian (carrier F) (carrier F)) converseSchema (F ∷ []) q
    body : (q : S) → ⟨ q ∈ˢ G ⟩♯ → ⟨ ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ Entry y x F ⟩♯
    body q hq = snd (subst ⟨_⟩♯ (reading q) hq)
    out : (x y : S) → ⟨ Entry x y G ⟩♯ → ⟨ Entry y x F ⟩♯
    out x y = rec¬¬ (Entry y x F)
      (λ { (q , hq , pair) → rec¬¬ (Entry y x F)
        (λ { (x′ , rest) → rec¬¬ (Entry y x F)
          (λ { (y′ , pair′ , entry) → let same = Equality.kPair-injective q x′ y′ x y pair′ pair in
            subst (λ u → ⟨ Entry y u F ⟩♯) (fst same) (subst (λ u → ⟨ Entry u x′ F ⟩♯) (snd same) entry) })
          rest })
        (body q hq) })
    into : (x y : S) → ⟨ Entry y x F ⟩♯ → ⟨ Entry x y G ⟩♯
    into x y entry = ∣ Pairing.ordered x y ,
      subst ⟨_⟩♯ (sym (reading (Pairing.ordered x y)))
        (subst ⟨_⟩♯ (sym (cartesian-reading (carrier F) (carrier F) (Pairing.ordered x y)))
          ∣ x , snd (entry-carrier y x F entry) , ∣ y , fst (entry-carrier y x F entry) , Pairing.ordered-pair x y ∣¬¬ ∣¬¬ ,
         ∣ x , ∣ y , Pairing.ordered-pair x y , entry ∣¬¬ ∣¬¬) ,
      Pairing.ordered-pair x y ∣¬¬

  composite : S → S → S
  composite F G = separated (cartesian (carrier F) (carrier G)) compositeSchema (F ∷ G ∷ [])

  composite-law : (F G : S) → ⟨ Composite F G (composite F G) ⟩♯
  composite-law F G =
    (λ q hq → map¬¬ (λ { (x , rest) → x , map¬¬ (λ { (z , pair , _) → z , pair }) rest }) (body q hq)) ,
    λ x z → out x z , into x z
    where
    H = composite F G
    Middle : S → S → Ω♯ (ℓ-suc ℓ)
    Middle x z = ∃̄[ y ∶ S ] Entry x y F ∧̃ Entry y z G
    reading : (q : S) → (q ∈ˢ H) ≡ ((q ∈ˢ cartesian (carrier F) (carrier G))
      ∧̃ (∃̄[ x ∶ S ] ∃̄[ z ∶ S ] KPair q x z ∧̃ Middle x z))
    reading q = separated-reading (cartesian (carrier F) (carrier G)) compositeSchema (F ∷ G ∷ []) q
    body : (q : S) → ⟨ q ∈ˢ H ⟩♯ → ⟨ ∃̄[ x ∶ S ] ∃̄[ z ∶ S ] KPair q x z ∧̃ Middle x z ⟩♯
    body q hq = snd (subst ⟨_⟩♯ (reading q) hq)
    out : (x z : S) → ⟨ Entry x z H ⟩♯ → ⟨ Middle x z ⟩♯
    out x z = rec¬¬ (Middle x z)
      (λ { (q , hq , pair) → rec¬¬ (Middle x z)
        (λ { (x′ , rest) → rec¬¬ (Middle x z)
          (λ { (z′ , pair′ , middle) → let same = Equality.kPair-injective q x′ z′ x z pair′ pair in
            subst (λ u → ⟨ Middle x u ⟩♯) (snd same) (subst (λ u → ⟨ Middle u z′ ⟩♯) (fst same) middle) })
          rest })
        (body q hq) })
    into : (x z : S) → ⟨ Middle x z ⟩♯ → ⟨ Entry x z H ⟩♯
    into x z middle = ∣ Pairing.ordered x z ,
      subst ⟨_⟩♯ (sym (reading (Pairing.ordered x z)))
        (rec¬¬ (Pairing.ordered x z ∈ˢ cartesian (carrier F) (carrier G))
          (λ { (y , ex , ey) → subst ⟨_⟩♯ (sym (cartesian-reading (carrier F) (carrier G) (Pairing.ordered x z)))
            ∣ x , fst (entry-carrier x y F ex) , ∣ z , snd (entry-carrier y z G ey) , Pairing.ordered-pair x z ∣¬¬ ∣¬¬ })
          middle ,
         ∣ x , ∣ z , Pairing.ordered-pair x z , middle ∣¬¬ ∣¬¬) ,
      Pairing.ordered-pair x z ∣¬¬

  membership : S → S
  membership C = separated (cartesian C C) membershipSchema (C ∷ [])

  membership-law : (C : S) → ⟨ MembershipOn C (membership C) ⟩♯
  membership-law C =
    (λ q hq → map¬¬ (λ { (x , rest) → x , map¬¬ (λ { (y , pair , _) → y , pair }) rest }) (snd (inside q hq))) ,
    λ x y → out x y , into x y
    where
    E = membership C
    reading : (q : S) → (q ∈ˢ E) ≡ ((q ∈ˢ cartesian C C) ∧̃ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ (x ∈ˢ y)))
    reading q = separated-reading (cartesian C C) membershipSchema (C ∷ []) q
    inside : (q : S) → ⟨ q ∈ˢ E ⟩♯ → ⟨ (q ∈ˢ cartesian C C) ∧̃ (∃̄[ x ∶ S ] ∃̄[ y ∶ S ] KPair q x y ∧̃ (x ∈ˢ y)) ⟩♯
    inside q = subst ⟨_⟩♯ (reading q)
    out : (x y : S) → ⟨ Entry x y E ⟩♯ → ⟨ (x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)) ⟩♯
    out x y = rec¬¬ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)))
      (λ { (q , hq , pair) → let (product , body) = inside q hq in rec¬¬ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)))
        (λ { (u , hu , rest) → rec¬¬ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)))
          (λ { (v , hv , pairUV) → rec¬¬ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)))
            (λ { (x′ , rest′) → rec¬¬ ((x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)))
              (λ { (y′ , pair′ , member) →
                let first = Equality.kPair-injective q u v x y pairUV pair
                    second = Equality.kPair-injective q x′ y′ x y pair′ pair
                in subst (λ w → ⟨ w ∈ˢ C ⟩♯) (fst first) hu ,
                   subst (λ w → ⟨ w ∈ˢ C ⟩♯) (snd first) hv ,
                   subst (λ w → ⟨ x ∈ˢ w ⟩♯) (snd second) (subst (λ w → ⟨ w ∈ˢ y′ ⟩♯) (fst second) member) })
              rest′ })
            body })
          rest })
        (subst ⟨_⟩♯ (cartesian-reading C C q) product) })
    into : (x y : S) → ⟨ (x ∈ˢ C) ∧̃ ((y ∈ˢ C) ∧̃ (x ∈ˢ y)) ⟩♯ → ⟨ Entry x y E ⟩♯
    into x y (hx , hy , member) = ∣ Pairing.ordered x y ,
      subst ⟨_⟩♯ (sym (reading (Pairing.ordered x y)))
        (subst ⟨_⟩♯ (sym (cartesian-reading C C (Pairing.ordered x y))) ∣ x , hx , ∣ y , hy , Pairing.ordered-pair x y ∣¬¬ ∣¬¬ ,
         ∣ x , ∣ y , Pairing.ordered-pair x y , member ∣¬¬ ∣¬¬) ,
      Pairing.ordered-pair x y ∣¬¬

  meet : S → S → S
  meet A C = separated A meetSchema (C ∷ [])

  meet-law : (A C : S) → ⟨ Intersection A C (meet A C) ⟩♯
  meet-law A C x =
    (λ hx → subst ⟨_⟩♯ (separated-reading A meetSchema (C ∷ []) x) hx) ,
    (λ both → subst ⟨_⟩♯ (sym (separated-reading A meetSchema (C ∷ []) x)) both)

  restriction : S → S → S
  restriction F A = separated F startsSchema (A ∷ [])

  restriction-law : (F A : S) → ⟨ Restriction F A (restriction F A) ⟩♯
  restriction-law F A p =
    (λ hp → subst ⟨_⟩♯ (separated-reading F startsSchema (A ∷ []) p) hp) ,
    (λ both → subst ⟨_⟩♯ (sym (separated-reading F startsSchema (A ∷ []) p)) both)

  image-below : (F X : S) → ⟨ image F X ⊆ˢ carrier F ⟩♯
  image-below F X y hy = fst (subst ⟨_⟩♯ (separated-reading (carrier F) imageSchema (F ∷ X ∷ []) y) hy)

  converse-below : (F : S) → ⟨ converse F ⊆ˢ cartesian (carrier F) (carrier F) ⟩♯
  converse-below F q hq = fst (subst ⟨_⟩♯ (separated-reading (cartesian (carrier F) (carrier F)) converseSchema (F ∷ []) q) hq)

  composite-below : (F G : S) → ⟨ composite F G ⊆ˢ cartesian (carrier F) (carrier G) ⟩♯
  composite-below F G q hq = fst (subst ⟨_⟩♯ (separated-reading (cartesian (carrier F) (carrier G)) compositeSchema (F ∷ G ∷ []) q) hq)

  membership-below : (C : S) → ⟨ membership C ⊆ˢ cartesian C C ⟩♯
  membership-below C q hq = fst (subst ⟨_⟩♯ (separated-reading (cartesian C C) membershipSchema (C ∷ []) q) hq)

  meet-below : (A C : S) → ⟨ meet A C ⊆ˢ A ⟩♯
  meet-below A C x hx = fst (subst ⟨_⟩♯ (separated-reading A meetSchema (C ∷ []) x) hx)

  restriction-below : (F A : S) → ⟨ restriction F A ⊆ˢ F ⟩♯
  restriction-below F A p hp = fst (subst ⟨_⟩♯ (separated-reading F startsSchema (A ∷ []) p) hp)
