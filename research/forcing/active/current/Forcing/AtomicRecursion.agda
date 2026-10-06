{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicRecursion {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.NameRecursion 𝒮 using ( Child; entry-child )
open import Cubical.Induction.WellFounded using ( WellFounded )
import Forcing.NameRecursion

open hPropView 𝒮

module AtOrder (B R z : S) where

  Predicate : Type (ℓ-suc ℓ)
  Predicate = S → S → S → hProp ℓ

  Oriented : Bool → Predicate → S → S → S → hProp ℓ
  Oriented false E p a d = E p a d
  Oriented true E p a d = E p d a

  Witness : Bool → Predicate → S → S → S → hProp ℓ
  Witness k E q a t = ∃[ r ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ]
    Below B R z r q ⊓ (Entry d c t ⊓ (Entry r c R ⊓ Oriented k E r a d))

  Match : Bool → Predicate → S → S → S → hProp ℓ
  Match k E p s t = ∀[ a ∶ S ] ∀[ b ∶ S ] Entry a b s
    ⇒ (∀[ q ∶ S ] Below B R z q p ⇒ (Entry q b R ⇒ Witness k E q a t))

  EqualityClause : Predicate → S → S → S → hProp ℓ
  EqualityClause E p s t = (p ∈ˢ B) ⊓ (Match false E p s t ⊓ Match true E p t s)

  MembershipClause : Predicate → S → S → S → hProp ℓ
  MembershipClause E p s t = (p ∈ˢ B) ⊓ (∀[ q ∶ S ] Below B R z q p
    ⇒ (∃[ r ∶ S ] ∃[ a ∶ S ] ∃[ b ∶ S ] Below B R z r q
      ⊓ (Entry a b t ⊓ (Entry r b R ⊓ E r s a))))

  clause-transfer : (E F : Predicate) (s t : S)
    → ((a d : S) → Child a s → Child d t → (r : S) → E r a d ≡ F r a d)
    → (p : S) → ⟨ EqualityClause E p s t ⟩ → ⟨ EqualityClause F p s t ⟩
  clause-transfer E F s t ih p (hp , left , right) = hp ,
    (λ a b hab q hq hqb → map₁ (λ { (r , hd) → r , map₁ (λ { (d , hc) → d ,
      map₁ (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc , subst ⟨_⟩
        (ih a d (entry-child a b s hab) (entry-child d c t hdc) r) he }) hc }) hd })
      (left a b hab q hq hqb)) ,
    (λ a b hab q hq hqb → map₁ (λ { (r , hd) → r , map₁ (λ { (d , hc) → d ,
      map₁ (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc , subst ⟨_⟩
        (ih d a (entry-child d c s hdc) (entry-child a b t hab) r) he }) hc }) hd })
      (right a b hab q hq hqb))

  clause-agree : (E F : Predicate) (s t : S)
    → ((a d : S) → Child a s → Child d t → (r : S) → E r a d ≡ F r a d)
    → (p : S) → EqualityClause E p s t ≡ EqualityClause F p s t
  clause-agree E F s t ih p = ⇔toPath
    (clause-transfer E F s t ih p)
    (clause-transfer F E s t (λ a d ha hd r → sym (ih a d ha hd r)) p)

  membership-transfer : (E F : Predicate)
    → ((p s t : S) → E p s t ≡ F p s t) → (p s t : S)
    → ⟨ MembershipClause E p s t ⟩ → ⟨ MembershipClause F p s t ⟩
  membership-transfer E F agree p s t (hp , h) = hp , λ q hq →
    map₁ (λ { (r , ha) → r , map₁ (λ { (a , hb) → a ,
      map₁ (λ { (b , hr , hab , hrb , he) → b , hr , hab , hrb ,
        subst ⟨_⟩ (agree r s a) he }) hb }) ha }) (h q hq)

  membership-agree : (E F : Predicate)
    → ((p s t : S) → E p s t ≡ F p s t) → (p s t : S)
    → MembershipClause E p s t ≡ MembershipClause F p s t
  membership-agree E F agree p s t = ⇔toPath
    (membership-transfer E F agree p s t)
    (membership-transfer F E (λ p s t → sym (agree p s t)) p s t)

  module WithAccessibility (accessible : WellFounded _∈ᵗ_) where

    module Names = Forcing.NameRecursion.WithAccessibility 𝒮 accessible using ( module PairRecursion )

    private
      Motive : S → S → Type (ℓ-suc ℓ)
      Motive s t = S → hProp ℓ

      dependentMeet : (P : hProp ℓ) → (⟨ P ⟩ → hProp ℓ) → hProp ℓ
      dependentMeet P Q = (Σ[ h ∶ ⟨ P ⟩ ] ⟨ Q h ⟩) ,
        isPropΣ ⟨ P ⟩isProp (λ h → ⟨ Q h ⟩isProp)

      Step : (s t : S)
        → ((a d : S) → Child a s → Child d t → Motive a d) → Motive s t
      Step s t ih p = (p ∈ˢ B) ⊓
        ((∀[ a ∶ S ] ∀[ b ∶ S ] ∀[ hab ∶ ⟨ Entry a b s ⟩ ] (∀[ q ∶ S ] Below B R z q p
          ⇒ (Entry q b R ⇒ (∃[ r ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ]
            Below B R z r q ⊓ dependentMeet (Entry d c t) (λ hdc → Entry r c R
              ⊓ (ih a d (entry-child a b s hab) (entry-child d c t hdc) r))))))
        ⊓ (∀[ a ∶ S ] ∀[ b ∶ S ] ∀[ hab ∶ ⟨ Entry a b t ⟩ ] (∀[ q ∶ S ] Below B R z q p
          ⇒ (Entry q b R ⇒ (∃[ r ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ]
            Below B R z r q ⊓ dependentMeet (Entry d c s) (λ hdc → Entry r c R
              ⊓ (ih d a (entry-child d c s hdc) (entry-child a b t hab) r)))))))

    module Rec = Names.PairRecursion Motive Step using ( computation; result )

    equality : Predicate
    equality p s t = Rec.result s t p

    equality-step : (p s t : S) → equality p s t ≡ EqualityClause equality p s t
    equality-step p s t = cong (λ f → f p) (Rec.computation s t)

    membership : Predicate
    membership = MembershipClause equality

    unique : (E : Predicate)
      → ((p s t : S) → E p s t ≡ EqualityClause E p s t)
      → (p s t : S) → E p s t ≡ equality p s t
    unique E equation p s t = Agreement.result s t p
      where
      compare : (s t : S)
        → ((a d : S) → Child a s → Child d t → (r : S) → E r a d ≡ equality r a d)
        → (r : S) → E r s t ≡ equality r s t
      compare s t ih r = equation r s t ∙ clause-agree E equality s t ih r
        ∙ sym (equality-step r s t)

      module Agreement = Names.PairRecursion (λ s t → (r : S) → E r s t ≡ equality r s t) compare using ( result )
