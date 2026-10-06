{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.AtomicEquivalence {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; Term; con; var; _≐_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮
  using ( Below; Match; MatchWitness; Bisim; Rel; EqForce; MemForce; eqForceAt )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch; ClosedNames )
open import Forcing.Names 𝒮 using ( Name; Support; nameAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
import Forcing.AtomicLocality
import Forcing.AtomicRegularity
import Forcing.Names
import Forcing.Relations
import Forcing.ConditionOrder

open hPropView 𝒮
open At S id using ( _⊨_ )

private
  i₀ i₁ i₂ i₃ i₄ i₅ : Fin 6
  i₀ = zero
  i₁ = suc zero
  i₂ = suc (suc zero)
  i₃ = suc (suc (suc zero))
  i₄ = suc (suc (suc (suc zero)))
  i₅ = suc (suc (suc (suc (suc zero))))

  parameters : (B R z : S) → Fin 6 → Term S 3
  parameters B R z zero = var zero
  parameters B R z (suc zero) = var (suc zero)
  parameters B R z (suc (suc zero)) = var (suc (suc zero))
  parameters B R z (suc (suc (suc zero))) = con z
  parameters B R z (suc (suc (suc (suc zero)))) = con R
  parameters B R z (suc (suc (suc (suc (suc zero))))) = con B

  parameters-fits : (B R z p s t : S)
    → Fits (parameters B R z) (p ∷ s ∷ t ∷ []) (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ [])
  parameters-fits B R z p s t zero = refl
  parameters-fits B R z p s t (suc zero) = refl
  parameters-fits B R z p s t (suc (suc zero)) = refl
  parameters-fits B R z p s t (suc (suc (suc zero))) = refl
  parameters-fits B R z p s t (suc (suc (suc (suc zero)))) = refl
  parameters-fits B R z p s t (suc (suc (suc (suc (suc zero))))) = refl

  compositionSchema : Formula S 6
  compositionSchema = ∃̇ (nameAt (suc i₅) zero ∧̇
    (eqForceAt (suc i₅) (suc i₄) (suc i₃) (suc i₀) (suc i₁) zero ∧̇
     eqForceAt (suc i₅) (suc i₄) (suc i₃) (suc i₀) zero (suc i₂)))

diagonalFormula : Formula S 3
diagonalFormula = var (suc zero) ≐ var (suc (suc zero))

flipFormula : (B R z : S) → Formula S 3
flipFormula B R z = instantiate (parameters B R z) (eqForceAt i₅ i₄ i₃ i₀ i₂ i₁)

flip-reading : (B R z p s t : S)
  → ((p ∷ s ∷ t ∷ []) ⊨ flipFormula B R z) ≡ EqForce B R z p t s
flip-reading B R z p s t = instantiate-reading (parameters B R z)
  (eqForceAt i₅ i₄ i₃ i₀ i₂ i₁) (p ∷ s ∷ t ∷ []) (p ∷ s ∷ t ∷ z ∷ R ∷ B ∷ [])
  (parameters-fits B R z p s t)

Composition : S → S → S → S → S → S → hProp ℓ
Composition B R z p s v = ∃[ t ∶ S ] Name B t ⊓ (EqForce B R z p s t ⊓ EqForce B R z p t v)

compositionFormula : (B R z : S) → Formula S 3
compositionFormula B R z = instantiate (parameters B R z) compositionSchema

composition-reading : (B R z p s v : S)
  → ((p ∷ s ∷ v ∷ []) ⊨ compositionFormula B R z) ≡ Composition B R z p s v
composition-reading B R z p s v = instantiate-reading (parameters B R z) compositionSchema
  (p ∷ s ∷ v ∷ []) (p ∷ s ∷ v ∷ z ∷ R ∷ B ∷ []) (parameters-fits B R z p s v)

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ⊔ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ⊓ ((x ∷ []) ⊨ φ))))
  (unite : (a : S)
    → isContr (SetOf (λ x → ∃[ y ∶ S ] (y ∈ˢ a) ⊓ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  module Names = Forcing.Names.WithEquality 𝒮 reflect realize
  module Supports = Names.WithOperations pairing unite using ( common-support; name-empty )
  module Relations = Forcing.Relations.WithOperations 𝒮 reflect realize pairing separate unite power using ( module FromFormula )
  module Locality = Forcing.AtomicLocality.WithOperations 𝒮 reflect realize pairing separate unite power using ( module OnClosedNames )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Lower; Neg; below-refl; below-trans; dense-intro )
    open Conditions using ( below-refl; below-trans )
    module Regularity = Forcing.AtomicRegularity.AtOrder 𝒮 B R z order using ( membership-lower; module ForNames; membership-dense )
    unfold : (p s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → EqForce B R z p s t
        ≡ ((p ∈ˢ B) ⊓ (EqMatch false B R z p s t ⊓ EqMatch true B R z p t s))
    unfold p s t hs ht = rec₁ (isSetHProp (EqForce B R z p s t)
      ((p ∈ˢ B) ⊓ (EqMatch false B R z p s t ⊓ EqMatch true B R z p t s)))
      (λ { (A , hsA , htA , supported) → Locality.OnClosedNames.eqForce-unfold
        B R z A (Names.support-closed B A supported) p s t hsA htA }) (Supports.common-support B s t hs ht)

    equality-lower : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (p q : S)
      → ⟨ p ∈ˢ B ⟩ → ⟨ Below B R z q p ⟩ → ⟨ EqForce B R z p s t ⟩ → ⟨ EqForce B R z q s t ⟩
    equality-lower s t hs ht = Instance.equality-lower
      where
      module Instance = Regularity.ForNames s t (λ p → unfold p s t hs ht)
        (Names.name-weights B s hs) (Names.name-weights B t ht) using ( equality-dense; equality-lower )

    equality-dense : (s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → (p : S)
      → ⟨ p ∈ˢ B ⟩ → ⟨ Conditions.Dense (λ q → EqForce B R z q s t) p ⟩
      → ⟨ EqForce B R z p s t ⟩
    equality-dense s t hs ht = Instance.equality-dense
      where
      module Instance = Regularity.ForNames s t (λ p → unfold p s t hs ht)
        (Names.name-weights B s hs) (Names.name-weights B t ht) using ( equality-dense; equality-lower )

    module OnSupport (A : S) (supported : ⟨ Support B A ⟩) where

      closed : ⟨ ClosedNames A ⟩
      closed = Names.support-closed B A supported

      as-name : (s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ Name B s ⟩
      as-name s hs = ∣ A , hs , supported ∣₁

      module Diagonal = Relations.FromFormula B A diagonalFormula using ( rel-reading; relation )
      module Flip = Relations.FromFormula B A (flipFormula B R z) using ( rel-reading; relation )
      module Compose = Relations.FromFormula B A (compositionFormula B R z) using ( rel-reading; relation )

      flip-rel : (p s t : S) → Rel Flip.relation p s t
        ≡ ((p ∈ˢ B) ⊓ ((s ∈ˢ A) ⊓ ((t ∈ˢ A) ⊓ EqForce B R z p t s)))
      flip-rel p s t = Flip.rel-reading p s t ∙ cong
        (λ P → (p ∈ˢ B) ⊓ ((s ∈ˢ A) ⊓ ((t ∈ˢ A) ⊓ P))) (flip-reading B R z p s t)

      compose-rel : (p s t : S) → Rel Compose.relation p s t
        ≡ ((p ∈ˢ B) ⊓ ((s ∈ˢ A) ⊓ ((t ∈ˢ A) ⊓ Composition B R z p s t)))
      compose-rel p s t = Compose.rel-reading p s t ∙ cong
        (λ P → (p ∈ˢ B) ⊓ ((s ∈ˢ A) ⊓ ((t ∈ˢ A) ⊓ P))) (composition-reading B R z p s t)

      diagonal-at : (p s : S) → ⟨ p ∈ˢ B ⟩ → ⟨ s ∈ˢ A ⟩ → ⟨ Rel Diagonal.relation p s s ⟩
      diagonal-at p s hp hs = subst ⟨_⟩ (sym (Diagonal.rel-reading p s s))
        (hp , hs , hs , realize s s refl)

      diagonal-match : (k : Bool) (p s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ Match k B R z Diagonal.relation p s s ⟩
      diagonal-match false p s hs a b hab q hq hqb = ∣ q , ∣ a , ∣ b ,
        below-refl q (fst hq) (fst (snd hq)) , hab , hqb ,
        diagonal-at q a (fst hq) (closed s hs a b hab) ∣₁ ∣₁ ∣₁
      diagonal-match true p s hs a b hab q hq hqb = ∣ q , ∣ a , ∣ b ,
        below-refl q (fst hq) (fst (snd hq)) , hab , hqb ,
        diagonal-at q a (fst hq) (closed s hs a b hab) ∣₁ ∣₁ ∣₁

      diagonal-bisim : ⟨ Bisim B R z Diagonal.relation ⟩
      diagonal-bisim p s t h = subst
        (λ v → ⟨ Match false B R z Diagonal.relation p s v ⊓ Match true B R z Diagonal.relation p v s ⟩)
        (reflect s t (snd (snd (snd decoded))))
        (diagonal-match false p s (fst (snd decoded)) , diagonal-match true p s (fst (snd decoded)))
        where
        decoded = subst ⟨_⟩ (Diagonal.rel-reading p s t) h

      flip-bisim : ⟨ Bisim B R z Flip.relation ⟩
      flip-bisim p s t h =
        (λ a b hab q hq hqb → map₁ (λ { (r , hd) → r , map₁ (λ { (d , hc) → d ,
          map₁ (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc ,
            subst ⟨_⟩ (sym (flip-rel r a d))
              (fst hr , closed s hs a b hab , closed t ht d c hdc , he) }) hc }) hd })
          (snd (snd expanded) a b hab q hq hqb)) ,
        (λ a b hab q hq hqb → map₁ (λ { (r , hd) → r , map₁ (λ { (d , hc) → d ,
          map₁ (λ { (c , hr , hdc , hrc , he) → c , hr , hdc , hrc ,
            subst ⟨_⟩ (sym (flip-rel r d a))
              (fst hr , closed s hs d c hdc , closed t ht a b hab , he) }) hc }) hd })
          (fst (snd expanded) a b hab q hq hqb))
        where
        decoded = subst ⟨_⟩ (flip-rel p s t) h
        hs = fst (snd decoded)
        ht = fst (snd (snd decoded))
        expanded = subst ⟨_⟩ (unfold p t s (as-name t ht) (as-name s hs)) (snd (snd (snd decoded)))

      compose-bisim : ⟨ Bisim B R z Compose.relation ⟩
      compose-bisim p s v h = rec₁
        ⟨ Match false B R z Compose.relation p s v ⊓ Match true B R z Compose.relation p v s ⟩isProp
        middle (snd (snd (snd decoded)))
        where
        decoded = subst ⟨_⟩ (compose-rel p s v) h
        hp = fst decoded
        hs = fst (snd decoded)
        hv = fst (snd (snd decoded))
        hsN = as-name s hs
        hvN = as-name v hv

        middle : Σ[ t ∶ S ] ⟨ Name B t ⊓ (EqForce B R z p s t ⊓ EqForce B R z p t v) ⟩
          → ⟨ Match false B R z Compose.relation p s v ⊓ Match true B R z Compose.relation p v s ⟩
        middle (t , ht , h , k) = left , right
          where
          expanded-h = subst ⟨_⟩ (unfold p s t hsN ht) h
          expanded-k = subst ⟨_⟩ (unfold p t v ht hvN) k

          left : ⟨ Match false B R z Compose.relation p s v ⟩
          left a b hab q hq hqb = rec₁
            ⟨ MatchWitness false B R z Compose.relation q a v ⟩isProp
            (λ { (r , hd) → rec₁
              ⟨ MatchWitness false B R z Compose.relation q a v ⟩isProp
              (λ { (d , hc) → rec₁
                ⟨ MatchWitness false B R z Compose.relation q a v ⟩isProp
                (λ { (c , hr , hdc , hrc , had) → map₁ (λ { (w , he) → w , map₁ (λ { (e , hf) → e ,
                  map₁ (λ { (f , hw , hef , hwf , hde) → f , below-trans q r w (fst hq) hw hr , hef , hwf ,
                    subst ⟨_⟩ (sym (compose-rel w a e))
                      (fst hw , closed s hs a b hab , closed v hv e f hef ,
                        ∣ d , fst (Names.name-entry B t d c ht hdc) ,
                          equality-lower a d (fst (Names.name-entry B s a b hsN hab))
                            (fst (Names.name-entry B t d c ht hdc)) r w (fst hr) hw had , hde ∣₁) }) hf }) he })
                  (fst (snd expanded-k) d c hdc r (below-trans p q r hp hr hq) hrc) }) hc }) hd })
            (fst (snd expanded-h) a b hab q hq hqb)

          right : ⟨ Match true B R z Compose.relation p v s ⟩
          right a b hab q hq hqb = rec₁
            ⟨ MatchWitness true B R z Compose.relation q a s ⟩isProp
            (λ { (r , hd) → rec₁
              ⟨ MatchWitness true B R z Compose.relation q a s ⟩isProp
              (λ { (d , hc) → rec₁
                ⟨ MatchWitness true B R z Compose.relation q a s ⟩isProp
                (λ { (c , hr , hdc , hrc , hda) → map₁ (λ { (w , he) → w , map₁ (λ { (e , hf) → e ,
                  map₁ (λ { (f , hw , hef , hwf , hed) → f , below-trans q r w (fst hq) hw hr , hef , hwf ,
                    subst ⟨_⟩ (sym (compose-rel w e a))
                      (fst hw , closed s hs e f hef , closed v hv a b hab ,
                        ∣ d , fst (Names.name-entry B t d c ht hdc) , hed ,
                          equality-lower d a (fst (Names.name-entry B t d c ht hdc))
                            (fst (Names.name-entry B v a b hvN hab)) r w (fst hr) hw hda ∣₁) }) hf }) he })
                  (snd (snd expanded-h) d c hdc r (below-trans p q r hp hr hq) hrc) }) hc }) hd })
            (snd (snd expanded-k) a b hab q hq hqb)

    reflexive : (p s : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Name B s ⟩ → ⟨ EqForce B R z p s s ⟩
    reflexive p s hp hs = rec₁ ⟨ EqForce B R z p s s ⟩isProp
      (λ { (A , hsA , supported) → hp , ∣ OnSupport.Diagonal.relation A supported ,
        OnSupport.diagonal-bisim A supported , OnSupport.diagonal-at A supported p s hp hsA ∣₁ }) hs

    symmetric : (p s t : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩
      → ⟨ EqForce B R z p s t ⟩ → ⟨ EqForce B R z p t s ⟩
    symmetric p s t hs ht h = rec₁ ⟨ EqForce B R z p t s ⟩isProp
      (λ { (A , hsA , htA , supported) → fst h , ∣ OnSupport.Flip.relation A supported ,
        OnSupport.flip-bisim A supported , subst ⟨_⟩ (sym (OnSupport.flip-rel A supported p t s))
          (fst h , htA , hsA , h) ∣₁ }) (Supports.common-support B s t hs ht)

    transitive : (p s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ EqForce B R z p s t ⟩ → ⟨ EqForce B R z p t v ⟩ → ⟨ EqForce B R z p s v ⟩
    transitive p s t v hs ht hv h k = rec₁ ⟨ EqForce B R z p s v ⟩isProp
      (λ { (A , hsA , hvA , supported) → fst h , ∣ OnSupport.Compose.relation A supported ,
        OnSupport.compose-bisim A supported , subst ⟨_⟩ (sym (OnSupport.compose-rel A supported p s v))
          (fst h , hsA , hvA , ∣ t , ht , h , k ∣₁) ∣₁ }) (Supports.common-support B s v hs hv)

    membership-left : (p s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ EqForce B R z p s t ⟩ → ⟨ MemForce B R z p s v ⟩ → ⟨ MemForce B R z p t v ⟩
    membership-left p s t v hs ht hv h k = fst k , λ q hq → map₁
      (λ { (r , ha) → r , map₁ (λ { (a , hb) → a , map₁
        (λ { (b , hr , hab , hrb , he) → b , hr , hab , hrb ,
          transitive r t s a ht hs (fst (Names.name-entry B v a b hv hab))
            (symmetric r s t hs ht (equality-lower s t hs ht p r (fst h)
              (below-trans p q r (fst h) hr hq) h)) he }) hb }) ha }) (snd k q hq)

    membership-right : (p s t v : S) → ⟨ Name B s ⟩ → ⟨ Name B t ⟩ → ⟨ Name B v ⟩
      → ⟨ EqForce B R z p t v ⟩ → ⟨ MemForce B R z p s t ⟩ → ⟨ MemForce B R z p s v ⟩
    membership-right p s t v hs ht hv h k = fst h , λ q hq → rec₁
      ⟨ ∃[ w ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ] Below B R z w q
        ⊓ (Entry d c v ⊓ (Entry w c R ⊓ EqForce B R z w s d)) ⟩isProp
      (λ { (r , ha) → rec₁
        ⟨ ∃[ w ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ] Below B R z w q
          ⊓ (Entry d c v ⊓ (Entry w c R ⊓ EqForce B R z w s d)) ⟩isProp
        (λ { (a , hb) → rec₁
          ⟨ ∃[ w ∶ S ] ∃[ d ∶ S ] ∃[ c ∶ S ] Below B R z w q
            ⊓ (Entry d c v ⊓ (Entry w c R ⊓ EqForce B R z w s d)) ⟩isProp
          (λ { (b , hr , hab , hrb , he) → map₁ (λ { (w , hd) → w , map₁
            (λ { (d , hc) → d , map₁ (λ { (c , hw , hdc , hwc , had) → c ,
              below-trans q r w (fst hq) hw hr , hdc , hwc ,
              transitive w s a d hs (fst (Names.name-entry B t a b ht hab))
                (fst (Names.name-entry B v d c hv hdc))
                (equality-lower s a hs (fst (Names.name-entry B t a b ht hab)) r w (fst hr) hw he)
                had }) hc }) hd })
            (fst (snd expanded) a b hab r (below-trans p q r (fst h) hr hq) hrb) }) hb }) ha })
      (snd k q hq)
      where
      expanded = subst ⟨_⟩ (unfold p t v ht hv) h

    membership-entry : (p s t b : S) → ⟨ p ∈ˢ B ⟩ → ⟨ Name B s ⟩ → ⟨ b ∈ˢ B ⟩
      → ⟨ Entry s b t ⟩ → ⟨ Entry p b R ⟩ → ⟨ MemForce B R z p s t ⟩
    membership-entry p s t b hp hs hb hab hpb = hp , λ q hq → ∣ q , ∣ s , ∣ b ,
      below-refl q (fst hq) (fst (snd hq)) , hab ,
      ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb ,
      reflexive q s (fst hq) hs ∣₁ ∣₁ ∣₁
