{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.BooleanAtomicLaws {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; MemForce; Below )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch; EqWitness; OrientedEq )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.BooleanAlgebra 𝒮
  using ( Pt; Lattice; Complement; CodedComplete; _≤ᴮ_; ≤ᴮ-refl; ⊆ˢ-trans )
import Forcing.AtomicBoolean
import Forcing.AtomicEquivalence
import Forcing.BooleanImplication
import Forcing.Names
import Forcing.NameWeights

open hPropView 𝒮
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (extensional : {a b : S} → ((x : S) → (x ∈ˢ a) ≡ (x ∈ˢ b)) → a ≡ b)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Values = Forcing.AtomicBoolean.WithOperations 𝒮 reflect realize extensional pairing separate unite power using ( module AtAlgebra; module Sets )
  module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; name-weights )
  module Coefficients = Forcing.NameWeights.WithOperations 𝒮 reflect realize separate unite using ( child-name; children; children-reading; entry-child; module AtComplete )

  module AtAlgebra (lem : LEM ℓ) (B : S) (L : Lattice B)
    (Cm : Complement B L) (complete : CodedComplete B L) (R : S)
    (reading : (p q : S) → Entry p q R ≡ ((p ∈ˢ B) ⊓ ((q ∈ˢ B) ⊓ (p ⊆ˢ q)))) where

    module Atomic = Values.AtAlgebra lem B L Cm complete R reading
    module Relation = Atomic.Relation using ( below-nonzero; below-order; dense-bound; positive-below; module Order )
    module Eq = Equivalence.AtOrder B R (fst (Lattice.⊥ᴮ L)) Relation.Order.order using ( membership-entry; membership-left; membership-right; reflexive; symmetric; transitive; unfold; module Conditions )
    module Weights = Coefficients.AtComplete B L complete using ( weight; weight-least; weight-upper )
    open Forcing.BooleanImplication 𝒮 extensional B L Cm
    open Atomic public using ( equality; membership; name-equality-reading; membership-reading )
    open Coefficients public using ( children; children-reading; child-name )
    open Weights public using ( weight )

    equality-under : (p : Pt B) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ p ≤ᴮ equality s t ⟩ → ⟨ EqForce B R (fst ⊥ᴮ) (fst p) s t ⟩
    equality-under p s t hs ht = subst ⟨_⟩ (name-equality-reading s t hs ht p)

    equality-order : (p : Pt B) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ EqForce B R (fst ⊥ᴮ) (fst p) s t ⟩ → ⟨ p ≤ᴮ equality s t ⟩
    equality-order p s t hs ht = subst ⟨_⟩ (sym (name-equality-reading s t hs ht p))

    membership-under : (p : Pt B) (s t : S)
      → ⟨ p ≤ᴮ membership s t ⟩ → ⟨ MemForce B R (fst ⊥ᴮ) (fst p) s t ⟩
    membership-under p s t = subst ⟨_⟩ (membership-reading s t p)

    membership-order : (p : Pt B) (s t : S)
      → ⟨ MemForce B R (fst ⊥ᴮ) (fst p) s t ⟩ → ⟨ p ≤ᴮ membership s t ⟩
    membership-order p s t = subst ⟨_⟩ (sym (membership-reading s t p))

    equality-reflexive : (s : S) → ⟨ Name B s ⟩ → equality s s ≡ ⊤ᴮ
    equality-reflexive s hs = ≤ᴮ-antisym (⊤-greatest (equality s s))
      (equality-order ⊤ᴮ s s hs hs (Eq.reflexive (fst ⊤ᴮ) s (snd ⊤ᴮ) hs))

    equality-symmetric : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → equality s t ≡ equality t s
    equality-symmetric s t hs ht = ≤ᴮ-antisym
      (equality-order (equality s t) t s ht hs (Eq.symmetric (fst (equality s t)) s t hs ht
        (equality-under (equality s t) s t hs ht (≤ᴮ-refl (equality s t)))))
      (equality-order (equality t s) s t hs ht (Eq.symmetric (fst (equality t s)) t s ht hs
        (equality-under (equality t s) t s ht hs (≤ᴮ-refl (equality t s)))))

    equality-transitive : (s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ (equality s t ⊓ᴮ equality t v) ≤ᴮ equality s v ⟩
    equality-transitive s t v hs ht hv = equality-order p s v hs hv
      (Eq.transitive (fst p) s t v hs ht hv
        (equality-under p s t hs ht (⊓-lb₁ (equality s t) (equality t v)))
        (equality-under p t v ht hv (⊓-lb₂ (equality s t) (equality t v))))
      where
      p = equality s t ⊓ᴮ equality t v

    membership-left : (s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ (equality s t ⊓ᴮ membership s v) ≤ᴮ membership t v ⟩
    membership-left s t v hs ht hv = membership-order p t v
      (Eq.membership-left (fst p) s t v hs ht hv
        (equality-under p s t hs ht (⊓-lb₁ (equality s t) (membership s v)))
        (membership-under p s v (⊓-lb₂ (equality s t) (membership s v))))
      where
      p = equality s t ⊓ᴮ membership s v

    membership-right : (s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ (equality t v ⊓ᴮ membership s t) ≤ᴮ membership s v ⟩
    membership-right s t v hs ht hv = membership-order p s v
      (Eq.membership-right (fst p) s t v hs ht hv
        (equality-under p t v ht hv (⊓-lb₁ (equality t v) (membership s t)))
        (membership-under p s t (⊓-lb₂ (equality t v) (membership s t))))
      where
      p = equality t v ⊓ᴮ membership s t

    query-under : (p u : Pt B) (q : S) → ⟨ Below B R (fst ⊥ᴮ) q (fst p) ⟩
      → ⟨ p ≤ᴮ u ⟩ → ⟨ Below B R (fst ⊥ᴮ) q (fst u) ⟩
    query-under p u q hq h = Relation.positive-below (q , fst hq) u
      (Relation.below-nonzero (q , fst hq) p hq) (⊆ˢ-trans (Relation.below-order (q , fst hq) p hq) h)

    query-entry : (p u : Pt B) (q : S) → ⟨ Below B R (fst ⊥ᴮ) q (fst p) ⟩
      → ⟨ p ≤ᴮ u ⟩ → ⟨ Entry q (fst u) R ⟩
    query-entry p u q hq h = subst ⟨_⟩ (sym (reading q (fst u)))
      (fst hq , snd u , ⊆ˢ-trans (Relation.below-order (q , fst hq) p hq) h)

    unoriented : (k : Bool) (r a d : S) → ⟨ Name B a ⟩ → ⟨ Name B d ⟩
      → ⟨ OrientedEq k B R (fst ⊥ᴮ) r a d ⟩ → ⟨ EqForce B R (fst ⊥ᴮ) r a d ⟩
    unoriented false r a d ha hd h = h
    unoriented true r a d ha hd h = Eq.symmetric r d a hd ha h

    oriented : (k : Bool) (r a d : S) → ⟨ Name B a ⟩ → ⟨ Name B d ⟩
      → ⟨ EqForce B R (fst ⊥ᴮ) r a d ⟩ → ⟨ OrientedEq k B R (fst ⊥ᴮ) r a d ⟩
    oriented false r a d ha hd h = h
    oriented true r a d ha hd h = Eq.symmetric r a d ha hd h

    match-membership : (k : Bool) (u : Pt B) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ EqMatch k B R (fst ⊥ᴮ) (fst u) s t ⟩ → (a : S) (b : Pt B)
      → ⟨ Entry a (fst b) s ⟩ → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a t ⟩
    match-membership k u s t hs ht match a b hab = membership-order p a t
      (snd p , λ q hq → map₁ (λ { (r , hd) → r , map₁ (λ { (d , hc) → d ,
        map₁ (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc ,
          unoriented k r a d (fst (Names.name-entry B s a (fst b) hs hab))
            (fst (Names.name-entry B t d c ht hdc)) he }) hc }) hd })
        (match a (fst b) hab q (query-under p u q hq (⊓-lb₁ u b))
          (query-entry p b q hq (⊓-lb₂ u b))))
      where
      p = u ⊓ᴮ b

    equality-left-bound : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ⟨ u ≤ᴮ equality s t ⟩ → (a : S) (b : Pt B) → ⟨ Entry a (fst b) s ⟩
      → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a t ⟩
    equality-left-bound s t hs ht u h = match-membership false u s t hs ht
      (fst (snd (subst ⟨_⟩ (Eq.unfold (fst u) s t hs ht) (equality-under u s t hs ht h))))

    equality-right-bound : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ⟨ u ≤ᴮ equality s t ⟩ → (a : S) (b : Pt B) → ⟨ Entry a (fst b) t ⟩
      → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a s ⟩
    equality-right-bound s t hs ht u h = match-membership true u t s ht hs
      (snd (snd (subst ⟨_⟩ (Eq.unfold (fst u) s t hs ht) (equality-under u s t hs ht h))))

    bounds-match : (k : Bool) (u : Pt B) (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) s ⟩ → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a t ⟩)
      → ⟨ EqMatch k B R (fst ⊥ᴮ) (fst u) s t ⟩
    bounds-match k u s t hs ht bounds a b hab q hq hqb = map₁
      (λ { (r , hd) → r , map₁ (λ { (d , hc) → d , map₁
        (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc ,
          oriented k r a d (fst (Names.name-entry B s a b hs hab))
            (fst (Names.name-entry B t d c ht hdc)) he }) hc }) hd })
      (snd forced q (Eq.Conditions.below-refl q (fst hq) (fst (snd hq))))
      where
      bᴮ : Pt B
      bᴮ = b , Names.name-weights B s hs a b hab

      qᴮ : Pt B
      qᴮ = q , fst hq

      forced : ⟨ MemForce B R (fst ⊥ᴮ) q a t ⟩
      forced = membership-under qᴮ a t (⊆ˢ-trans
        (⊓-glb u bᴮ qᴮ (Relation.below-order qᴮ u hq)
          (snd (snd (subst ⟨_⟩ (reading q b) hqb)))) (bounds a bᴮ hab))

    equality-greatest : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) s ⟩ → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a t ⟩)
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) t ⟩ → ⟨ (u ⊓ᴮ b) ≤ᴮ membership a s ⟩)
      → ⟨ u ≤ᴮ equality s t ⟩
    equality-greatest s t hs ht u left right = equality-order u s t hs ht
      (subst ⟨_⟩ (sym (Eq.unfold (fst u) s t hs ht)) (snd u ,
        bounds-match false u s t hs ht left , bounds-match true u t s ht hs right))

    equality-implication-left : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → (a : S) (b : Pt B) → ⟨ Entry a (fst b) s ⟩
      → ⟨ equality s t ≤ᴮ (b ⇒ᴮ membership a t) ⟩
    equality-implication-left s t hs ht a b hab = ⇒ᴮ-curry (equality s t) b (membership a t)
      (equality-left-bound s t hs ht (equality s t) (≤ᴮ-refl (equality s t)) a b hab)

    equality-implication-right : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → (a : S) (b : Pt B) → ⟨ Entry a (fst b) t ⟩
      → ⟨ equality s t ≤ᴮ (b ⇒ᴮ membership a s) ⟩
    equality-implication-right s t hs ht a b hab = ⇒ᴮ-curry (equality s t) b (membership a s)
      (equality-right-bound s t hs ht (equality s t) (≤ᴮ-refl (equality s t)) a b hab)

    equality-implication-greatest : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) s ⟩ → ⟨ u ≤ᴮ (b ⇒ᴮ membership a t) ⟩)
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) t ⟩ → ⟨ u ≤ᴮ (b ⇒ᴮ membership a s) ⟩)
      → ⟨ u ≤ᴮ equality s t ⟩
    equality-implication-greatest s t hs ht u left right = equality-greatest s t hs ht u
      (λ a b hab → ⇒ᴮ-uncurry u b (membership a t) (left a b hab))
      (λ a b hab → ⇒ᴮ-uncurry u b (membership a s) (right a b hab))

    membership-upper : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (a : S) (b : Pt B)
      → ⟨ Entry a (fst b) t ⟩ → ⟨ (b ⊓ᴮ equality s a) ≤ᴮ membership s t ⟩
    membership-upper s t hs ht a b hab = membership-order p s t
      (Eq.membership-left (fst p) a s t ha hs ht
        (Eq.symmetric (fst p) s a hs ha (equality-under p s a hs ha (⊓-lb₂ b (equality s a))))
        (Eq.membership-entry (fst p) a t (fst b) (snd p) ha (snd b) hab
          (subst ⟨_⟩ (sym (reading (fst p) (fst b))) (snd p , snd b , ⊓-lb₁ b (equality s a)))))
      where
      p = b ⊓ᴮ equality s a
      ha = fst (Names.name-entry B t a (fst b) ht hab)

    Witness : S → S → S → hProp ℓ
    Witness s t r = ∃[ a ∶ S ] ∃[ b ∶ S ] Entry a b t ⊓ (Entry r b R ⊓ EqForce B R (fst ⊥ᴮ) r s a)

    membership-least : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ((a : S) (b : Pt B) → ⟨ Entry a (fst b) t ⟩ → ⟨ (b ⊓ᴮ equality s a) ≤ᴮ u ⟩)
      → ⟨ membership s t ≤ᴮ u ⟩
    membership-least s t hs ht u bounds = CodedComplete.sup-lub complete
      (Atomic.membershipSet s t) (Atomic.membershipSet-bounded s t) u
      (λ p hp → from-force p (subst ⟨_⟩
        (Values.Sets.membershipConditions-reading B R (fst ⊥ᴮ) s t (fst p)) hp))
      where
      upper : (r : Pt B) → ⟨ Witness s t (fst r) ⟩ → ⟨ r ≤ᴮ u ⟩
      upper r = rec₁ ⟨ r ≤ᴮ u ⟩isProp (λ { (a , hb) → rec₁ ⟨ r ≤ᴮ u ⟩isProp
        (λ { (b , hab , hrb , he) →
          let entry = Names.name-entry B t a b ht hab
              bᴮ = b , snd entry
          in ⊆ˢ-trans (⊓-glb bᴮ (equality s a) r
            (snd (snd (subst ⟨_⟩ (reading (fst r) b) hrb)))
            (equality-order r s a hs (fst entry) he)) (bounds a bᴮ hab) }) hb })

      from-force : (p : Pt B) → ⟨ MemForce B R (fst ⊥ᴮ) (fst p) s t ⟩ → ⟨ p ≤ᴮ u ⟩
      from-force p force = Relation.dense-bound (Witness s t) p u upper
        (λ q hq → map₁ (λ { (r , ha) → r , rec₁
          ⟨ Below B R (fst ⊥ᴮ) r q ⊓ Witness s t r ⟩isProp
          (λ { (a , hb) → rec₁ ⟨ Below B R (fst ⊥ᴮ) r q ⊓ Witness s t r ⟩isProp
            (λ { (b , hr , hab , hrb , he) → hr , ∣ a , ∣ b , hab , hrb , he ∣₁ ∣₁ }) hb }) ha })
          (snd force q hq))

    meet-weight-bound : (n a : S) (u v : Pt B)
      → ((b : Pt B) → ⟨ Entry a (fst b) n ⟩ → ⟨ (u ⊓ᴮ b) ≤ᴮ v ⟩)
      → ⟨ (u ⊓ᴮ weight n a) ≤ᴮ v ⟩
    meet-weight-bound n a u v bounds = subst (λ x → ⟨ x ≤ᴮ v ⟩) (⊓-comm (weight n a) u)
      (⇒ᴮ-uncurry (weight n a) u v (Weights.weight-least n a (u ⇒ᴮ v)
        (λ b hab → ⇒ᴮ-curry b u v (subst (λ x → ⟨ x ≤ᴮ v ⟩) (⊓-comm u b) (bounds b hab)))))

    weighted-equality-left : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → (a : S) → ⟨ a ∈ˢ children s ⟩ → ⟨ equality s t ≤ᴮ (weight s a ⇒ᴮ membership a t) ⟩
    weighted-equality-left s t hs ht a ha = ⇒ᴮ-curry (equality s t) (weight s a) (membership a t)
      (meet-weight-bound s a (equality s t) (membership a t)
        (λ b hab → equality-left-bound s t hs ht (equality s t) (≤ᴮ-refl (equality s t)) a b hab))

    weighted-equality-right : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → (a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ equality s t ≤ᴮ (weight t a ⇒ᴮ membership a s) ⟩
    weighted-equality-right s t hs ht a ha = ⇒ᴮ-curry (equality s t) (weight t a) (membership a s)
      (meet-weight-bound t a (equality s t) (membership a s)
        (λ b hab → equality-right-bound s t hs ht (equality s t) (≤ᴮ-refl (equality s t)) a b hab))

    weighted-equality-greatest : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ((a : S) → ⟨ a ∈ˢ children s ⟩ → ⟨ u ≤ᴮ (weight s a ⇒ᴮ membership a t) ⟩)
      → ((a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ u ≤ᴮ (weight t a ⇒ᴮ membership a s) ⟩)
      → ⟨ u ≤ᴮ equality s t ⟩
    weighted-equality-greatest s t hs ht u left right = equality-greatest s t hs ht u
      (λ a b hab → ⊆ˢ-trans (⊓-glb u (weight s a) (u ⊓ᴮ b) (⊓-lb₁ u b)
        (⊆ˢ-trans (⊓-lb₂ u b) (Weights.weight-upper s a b hab)))
        (⇒ᴮ-uncurry u (weight s a) (membership a t) (left a (Coefficients.entry-child s a (fst b) hab))))
      (λ a b hab → ⊆ˢ-trans (⊓-glb u (weight t a) (u ⊓ᴮ b) (⊓-lb₁ u b)
        (⊆ˢ-trans (⊓-lb₂ u b) (Weights.weight-upper t a b hab)))
        (⇒ᴮ-uncurry u (weight t a) (membership a s) (right a (Coefficients.entry-child t a (fst b) hab))))

    weighted-membership-upper : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → (a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ (weight t a ⊓ᴮ equality s a) ≤ᴮ membership s t ⟩
    weighted-membership-upper s t hs ht a ha = subst (λ x → ⟨ x ≤ᴮ membership s t ⟩)
      (⊓-comm (equality s a) (weight t a))
      (meet-weight-bound t a (equality s a) (membership s t)
        (λ b hab → subst (λ x → ⟨ x ≤ᴮ membership s t ⟩) (⊓-comm b (equality s a))
          (membership-upper s t hs ht a b hab)))

    weighted-membership-least : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (u : Pt B)
      → ((a : S) → ⟨ a ∈ˢ children t ⟩ → ⟨ (weight t a ⊓ᴮ equality s a) ≤ᴮ u ⟩)
      → ⟨ membership s t ≤ᴮ u ⟩
    weighted-membership-least s t hs ht u bounds = membership-least s t hs ht u
      (λ a b hab → ⊆ˢ-trans (⊓-glb (weight t a) (equality s a) (b ⊓ᴮ equality s a)
        (⊆ˢ-trans (⊓-lb₁ b (equality s a)) (Weights.weight-upper t a b hab))
        (⊓-lb₂ b (equality s a))) (bounds a (Coefficients.entry-child t a (fst b) hab)))
