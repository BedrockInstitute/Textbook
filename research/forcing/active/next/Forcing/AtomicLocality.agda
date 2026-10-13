{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicLocality {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth; module TruthView )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; con; _∈̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮
  using ( Triple; Rel; Below; OrientedRel; Match; MatchWitness; Bisim; EqForce
        ; rel-monotone )
import Forcing.PairProperties
import Forcing.Products
import Forcing.AtomicClosure
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open TruthView 𝒮 (stableTruth _) using ( Transitive )
open At S id using ( _⊨_ )

ClosedNames : S → Ω♯ (ℓ-suc ℓ)
ClosedNames A = ∀̃[ s ∶ S ] (s ∈ˢ A)
  ⇒̃ (∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b s ⇒̃ (a ∈ˢ A))

transitive-closed : (A : S) → Transitive (λ s → (s ∈ˢ A) .fst) → ⟨ ClosedNames A ⟩♯
transitive-closed A trans s hs a b = rec¬¬ (a ∈ˢ A)
  (λ { (q , hq , hp) → rec¬¬ (a ∈ˢ A)
    (λ { (w , hw , ha) → trans (fst ha) (trans hw (trans hq hs)) }) (fst hp) })

OrientedEq : Bool → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
OrientedEq false B R z r a d = EqForce B R z r a d
OrientedEq true B R z r a d = EqForce B R z r d a

EqWitness : Bool → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
EqWitness k B R z q a t = ∃̄[ r ∶ S ] ∃̄[ d ∶ S ] ∃̄[ c ∶ S ]
  Below B R z r q ∧̃ (Entry d c t ∧̃ (Entry r c R ∧̃ OrientedEq k B R z r a d))

EqMatch : Bool → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
EqMatch k B R z p s t = ∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b s
  ⇒̃ (∀̃[ q ∶ S ] Below B R z q p ⇒̃ (Entry q b R ⇒̃ EqWitness k B R z q a t))

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; triple-injective; module WithPairing )
  module Pairing = Equality.WithPairing pairing using ( ordered; ordered-pair; triple; triple-spec; unordered; unordered-pair; unordered-spec; module WithExtensionality )
  module Products = Forcing.Products.WithOperations 𝒮 reflect realize pairing separate unite power using ( cartesian; cartesian-law; cartesian-reading; tripleCarrier-components; tripleCarrier-in; module Equality; module Pairing; tripleCarrier )
  module Closure = Forcing.AtomicClosure.WithOperations 𝒮 separate unite power using ( module Bounded )

  module OnClosedNames (B R z A : S) (closed : ⟨ ClosedNames A ⟩♯) where

    X : S
    X = Products.tripleCarrier B A

    module Maximum = Closure.Bounded B R z X using ( fixed; greatest-bisim; maximum; maximum-bisim; maximum-bounded )
    open Maximum using ( maximum; maximum-bounded; maximum-bisim; greatest-bisim; fixed )

    carrier-in : (q p s t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → ⟨ Triple q p s t ⟩♯ → ⟨ q ∈ˢ X ⟩♯
    carrier-in = Products.tripleCarrier-in B A

    carrier-components : (q p s t : S) → ⟨ Triple q p s t ⟩♯ → ⟨ q ∈ˢ X ⟩♯
      → ⟨ (p ∈ˢ B) ∧̃ ((s ∈ˢ A) ∧̃ (t ∈ˢ A)) ⟩♯
    carrier-components = Products.tripleCarrier-components B A

    maximum-unfold : (p s t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → Rel maximum p s t ≡ (Match false B R z maximum p s t ∧̃ Match true B R z maximum p t s)
    maximum-unfold p s t hp hs ht = Ω♯≡ (maximum-bisim p s t) backward
      where
      q : S
      q = Pairing.triple p s t

      hq : ⟨ Triple q p s t ⟩♯
      hq = Pairing.triple-spec p s t

      backward : ⟨ Match false B R z maximum p s t ∧̃ Match true B R z maximum p t s ⟩♯
        → ⟨ Rel maximum p s t ⟩♯
      backward h = ∣ q , hq , subst ⟨_⟩♯ (sym (fixed q))
        (carrier-in q p s t hp hs ht hq , λ p′ s′ t′ hq′ →
          let e = Equality.triple-injective q p s t p′ s′ t′ hq hq′
          in subst2 (λ a b → ⟨ Match false B R z maximum p′ a b ∧̃ Match true B R z maximum p′ b a ⟩♯)
              (fst (snd e)) (snd (snd e))
              (subst (λ a → ⟨ Match false B R z maximum a s t ∧̃ Match true B R z maximum a t s ⟩♯)
                (fst e) h)) ∣¬¬

    restricted : S → S
    restricted F = ℩ (separate F (var zero ∈̇ con X))

    restricted-reading : (F q : S) → (q ∈ˢ restricted F) ≡ ((q ∈ˢ F) ∧̃ (q ∈ˢ X))
    restricted-reading F = ℩-spec (separate F (var zero ∈̇ con X))

    restricted-subset : (F : S) → ⟨ restricted F ⊆ˢ X ⟩♯
    restricted-subset F q hq = snd (subst ⟨_⟩♯ (restricted-reading F q) hq)

    restrict-rel : (F p s t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → ⟨ Rel F p s t ⟩♯ → ⟨ Rel (restricted F) p s t ⟩♯
    restrict-rel F p s t hp hs ht = map¬¬ (λ { (q , hq , hF) → q , hq ,
      subst ⟨_⟩♯ (sym (restricted-reading F q)) (hF , carrier-in q p s t hp hs ht hq) })

    restrict-oriented : (k : Bool) (F r a d : S)
      → ⟨ r ∈ˢ B ⟩♯ → ⟨ a ∈ˢ A ⟩♯ → ⟨ d ∈ˢ A ⟩♯
      → ⟨ OrientedRel k F r a d ⟩♯ → ⟨ OrientedRel k (restricted F) r a d ⟩♯
    restrict-oriented false F r a d hr ha hd = restrict-rel F r a d hr ha hd
    restrict-oriented true F r a d hr ha hd = restrict-rel F r d a hr hd ha

    restrict-match : (k : Bool) (F p s t : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → ⟨ Match k B R z F p s t ⟩♯ → ⟨ Match k B R z (restricted F) p s t ⟩♯
    restrict-match k F p s t hs ht h a b hab q hq hqb = map¬¬ (λ { (r , hd) → r ,
      map¬¬ (λ { (d , hc) → d , map¬¬ (λ { (c , hr , hdc , hrc , hF) →
        c , hr , hdc , hrc , restrict-oriented k F r a d (fst hr)
          (closed s hs a b hab) (closed t ht d c hdc) hF }) hc }) hd }) (h a b hab q hq hqb)

    restricted-bisim : (F : S) → ⟨ Bisim B R z F ⟩♯ → ⟨ Bisim B R z (restricted F) ⟩♯
    restricted-bisim F h p s t = rec¬¬
      (Match false B R z (restricted F) p s t ∧̃ Match true B R z (restricted F) p t s)
      (λ { (q , hq , hG) →
        let hi = subst ⟨_⟩♯ (restricted-reading F q) hG
            ps = carrier-components q p s t hq (snd hi)
            hm = h p s t ∣ q , hq , fst hi ∣¬¬
        in restrict-match false F p s t (fst (snd ps)) (snd (snd ps)) (fst hm) ,
           restrict-match true F p t s (snd (snd ps)) (fst (snd ps)) (snd hm) })

    eqForce-local : (p s t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → EqForce B R z p s t ≡ Rel maximum p s t
    eqForce-local p s t hp hs ht = Ω♯≡
      (λ { (hp , h) → rec¬¬ (Rel maximum p s t)
        (λ { (F , hF , hRel) → rel-monotone (restricted F) maximum
          (greatest-bisim (restricted F) (restricted-subset F) (restricted-bisim F hF)) p s t
          (restrict-rel F p s t hp hs ht hRel) }) h })
      (λ h → hp , ∣ maximum , maximum-bisim , h ∣¬¬)

    oriented-local : (k : Bool) (r a d : S)
      → ⟨ r ∈ˢ B ⟩♯ → ⟨ a ∈ˢ A ⟩♯ → ⟨ d ∈ˢ A ⟩♯
      → OrientedEq k B R z r a d ≡ OrientedRel k maximum r a d
    oriented-local false r a d hr ha hd = eqForce-local r a d hr ha hd
    oriented-local true r a d hr ha hd = eqForce-local r d a hr hd ha

    match-local : (k : Bool) (p s t : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → Match k B R z maximum p s t ≡ EqMatch k B R z p s t
    match-local k p s t hs ht = Ω♯≡
      (λ h a b hab q hq hqb → map¬¬ (λ { (r , hd) → r ,
        map¬¬ (λ { (d , hc) → d , map¬¬ (λ { (c , hr , hdc , hrc , hRel) →
          c , hr , hdc , hrc , subst ⟨_⟩♯
            (sym (oriented-local k r a d (fst hr) (closed s hs a b hab) (closed t ht d c hdc)))
            hRel }) hc }) hd }) (h a b hab q hq hqb))
      (λ h a b hab q hq hqb → map¬¬ (λ { (r , hd) → r ,
        map¬¬ (λ { (d , hc) → d , map¬¬ (λ { (c , hr , hdc , hrc , hEq) →
          c , hr , hdc , hrc , subst ⟨_⟩♯
            (oriented-local k r a d (fst hr) (closed s hs a b hab) (closed t ht d c hdc))
            hEq }) hc }) hd }) (h a b hab q hq hqb))

    eqForce-unfold : (p s t : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
      → EqForce B R z p s t
        ≡ ((p ∈ˢ B) ∧̃ (EqMatch false B R z p s t ∧̃ EqMatch true B R z p t s))
    eqForce-unfold p s t hs ht = Ω♯≡
      (λ h → fst h , subst ⟨_⟩♯ (reading (fst h)) h)
      (λ { (hp , h) → subst ⟨_⟩♯ (sym (reading hp)) h })
      where
      reading : ⟨ p ∈ˢ B ⟩♯ → EqForce B R z p s t
        ≡ (EqMatch false B R z p s t ∧̃ EqMatch true B R z p t s)
      reading hp = eqForce-local p s t hp hs ht ∙ maximum-unfold p s t hp hs ht
        ∙ cong₂ _∧̃_ (match-local false p s t hs ht) (match-local true p t s ht hs)

  support-independent : (B R z A A′ : S) (closed : ⟨ ClosedNames A ⟩♯)
    (closed′ : ⟨ ClosedNames A′ ⟩♯) (p s t : S)
    → ⟨ p ∈ˢ B ⟩♯ → ⟨ s ∈ˢ A ⟩♯ → ⟨ t ∈ˢ A ⟩♯ → ⟨ s ∈ˢ A′ ⟩♯ → ⟨ t ∈ˢ A′ ⟩♯
    → Rel (Closure.Bounded.maximum B R z (Products.tripleCarrier B A)) p s t
      ≡ Rel (Closure.Bounded.maximum B R z (Products.tripleCarrier B A′)) p s t
  support-independent B R z A A′ closed closed′ p s t hp hs ht hs′ ht′ =
    sym (Left.eqForce-local p s t hp hs ht) ∙ Right.eqForce-local p s t hp hs′ ht′
    where
    module Left = OnClosedNames B R z A closed using ( eqForce-local )
    module Right = OnClosedNames B R z A′ closed′ using ( eqForce-local )
