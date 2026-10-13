{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Mixing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( EqForce; Below )
open import Forcing.AtomicLocality 𝒮 using ( EqMatch; EqWitness )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.RegularOpenSyntax
import Forcing.AtomicEquivalence
import Forcing.NameConstruction
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.OrdinaryOperations
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̄ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̄[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( comprehend; entry-reading; name-comprehension )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( support-entry )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    module Equality = Equivalence.AtOrder B R z order using ( reflexive; unfold; symmetric )
    private module Syntax = Forcing.RegularOpenSyntax.AtParameters 𝒮 B R z using ( below-formula-reading; belowFormula )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )

    private
      i₀ i₁ i₂ i₃ i₄ : Fin 5
      i₀ = zero
      i₁ = suc zero
      i₂ = suc (suc zero)
      i₃ = suc (suc (suc zero))
      i₄ = suc (suc (suc (suc zero)))

      selectionParameters : Fin 2 → Term S 5
      selectionParameters zero = var i₁
      selectionParameters (suc zero) = var i₂

      selection-fits : (b p s d a : S)
        → Fits selectionParameters (b ∷ p ∷ s ∷ d ∷ a ∷ []) (p ∷ s ∷ [])
      selection-fits b p s d a zero = refl
      selection-fits b p s d a (suc zero) = refl

      relationParameters : ∀ {n} → Fin n → Fin n → Fin 3 → Term S n
      relationParameters d b zero = var d
      relationParameters d b (suc zero) = var b
      relationParameters d b (suc (suc zero)) = con R

      relation-fits : ∀ {n} (d b : Fin n) (γ : Vec S n)
        → Fits (relationParameters d b) γ (lookup d γ ∷ lookup b γ ∷ R ∷ [])
      relation-fits d b γ zero = refl
      relation-fits d b γ (suc zero) = refl
      relation-fits d b γ (suc (suc zero)) = refl

      relationFormula : ∀ {n} → Fin n → Fin n → Formula S n
      relationFormula d b = instantiate (relationParameters d b) (entryAt zero (suc zero) (suc (suc zero)))

      relation-reading : ∀ {n} (d b : Fin n) (γ : Vec S n)
        → (γ ⊨ relationFormula d b) ≡ Entry (lookup d γ) (lookup b γ) R
      relation-reading d b γ = instantiate-reading (relationParameters d b)
        (entryAt zero (suc zero) (suc (suc zero))) γ
        (lookup d γ ∷ lookup b γ ∷ R ∷ []) (relation-fits d b γ)

    module OnSelection (W : S) (supported : ⟨ Support B W ⟩♯) (φ : Formula S 2) where

      Selected : S → S → Ω♯ (ℓ-suc ℓ)
      Selected s p = (p ∷ s ∷ []) ⊨ φ

      Body : S → S → Ω♯ (ℓ-suc ℓ)
      Body a d = ∃̄[ s ∶ S ] ∃̄[ p ∶ S ] ∃̄[ b ∶ S ] (s ∈ˢ W) ∧̃ ((p ∈ˢ B)
        ∧̃ (Selected s p ∧̃ (Below B R z d p ∧̃ (Entry a b s ∧̃ Entry d b R))))

      mixFormula : Formula S 2
      mixFormula = ∃̇ (∃̇ (∃̇ ((var i₂ ∈̇ con W) ∧̇ ((var i₁ ∈̇ con B)
        ∧̇ (instantiate selectionParameters φ ∧̇ (Syntax.belowFormula i₃ i₁
          ∧̇ (entryAt i₄ i₀ i₂ ∧̇ relationFormula i₃ i₀)))))))

      body-reading : (a d : S) → ((d ∷ a ∷ []) ⊨ mixFormula) ≡ Body a d
      body-reading a d = cong (λ P → ∃̄[ s ∶ S ] ∃̄[ p ∶ S ] ∃̄[ b ∶ S ]
        (s ∈ˢ W) ∧̃ ((p ∈ˢ B) ∧̃ P s p b))
        (funExt (λ s → funExt (λ p → funExt (λ b → cong₂ _∧̃_
          (instantiate-reading selectionParameters φ (b ∷ p ∷ s ∷ d ∷ a ∷ [])
            (p ∷ s ∷ []) (selection-fits b p s d a))
          (cong₂ _∧̃_ (Syntax.below-formula-reading i₃ i₁ (b ∷ p ∷ s ∷ d ∷ a ∷ []))
            (cong (Entry a b s ∧̃_) (relation-reading i₃ i₀ (b ∷ p ∷ s ∷ d ∷ a ∷ []))))))))

      mixed : S
      mixed = Construction.comprehend W B mixFormula

      mixed-name : ⟨ Name B mixed ⟩♯
      mixed-name = Construction.name-comprehension W B mixFormula supported

      entry-reading : (a d : S) → Entry a d mixed ≡ ((a ∈ˢ W) ∧̃ ((d ∈ˢ B) ∧̃ Body a d))
      entry-reading a d = Construction.entry-reading W B mixFormula a d
        ∙ cong (λ P → (a ∈ˢ W) ∧̃ ((d ∈ˢ B) ∧̃ P)) (body-reading a d)

      entry-origin : (a d : S) → ⟨ Entry a d mixed ⟩♯
        → ⟨ ∃̄[ s ∶ S ] ∃̄[ b ∶ S ] (s ∈ˢ W) ∧̃ Entry a b s ⟩♯
      entry-origin a d entry = rec¬¬ (∃̄[ s ∶ S ] ∃̄[ b ∶ S ] (s ∈ˢ W) ∧̃ Entry a b s)
        (λ { (s , hp) → rec¬¬ (∃̄[ s ∶ S ] ∃̄[ b ∶ S ] (s ∈ˢ W) ∧̃ Entry a b s)
          (λ { (p , hb) → map¬¬ (λ { (b , hs , hp , chosen , below , hab , hdb) →
            s , ∣ b , hs , hab ∣¬¬ }) hb }) hp }) (snd (snd (subst ⟨_⟩♯ (entry-reading a d) entry)))

      Overlap : Type (ℓ-suc ℓ)
      Overlap = (p q s t r : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ q ∈ˢ B ⟩♯
        → ⟨ s ∈ˢ W ⟩♯ → ⟨ t ∈ˢ W ⟩♯ → ⟨ Selected s p ⟩♯ → ⟨ Selected t q ⟩♯
        → ⟨ Below B R z r p ⟩♯ → ⟨ Below B R z r q ⟩♯ → ⟨ EqForce B R z r s t ⟩♯

      mixed-equality : Overlap → (p t : S) → ⟨ p ∈ˢ B ⟩♯ → ⟨ t ∈ˢ W ⟩♯
        → ⟨ Selected t p ⟩♯ → ⟨ EqForce B R z p mixed t ⟩♯
      mixed-equality compatible p t hp ht selected = subst ⟨_⟩♯
        (sym (Equality.unfold p mixed t mixed-name t-name)) (hp , left , right)
        where
        t-name : ⟨ Name B t ⟩♯
        t-name = ∣ W , ht , supported ∣¬¬

        left : ⟨ EqMatch false B R z p mixed t ⟩♯
        left a d entry q hq hqd = rec¬¬ (EqWitness false B R z q a t) first
          (snd (snd (subst ⟨_⟩♯ (entry-reading a d) entry)))
          where
          hd = fst (snd (subst ⟨_⟩♯ (entry-reading a d) entry))
          first : Σ[ s ∶ S ] ⟨ ∃̄[ r ∶ S ] ∃̄[ b ∶ S ] (s ∈ˢ W) ∧̃ ((r ∈ˢ B)
            ∧̃ (Selected s r ∧̃ (Below B R z d r ∧̃ (Entry a b s ∧̃ Entry d b R)))) ⟩♯
            → ⟨ EqWitness false B R z q a t ⟩♯
          first (s , rest) = rec¬¬ (EqWitness false B R z q a t)
            (λ { (r , hb) → rec¬¬ (EqWitness false B R z q a t)
              (λ { (b , hs , hr , chosen , hdr , hab , hdb) →
                let hbB = snd (Names.support-entry B W s a b supported hs hab)
                    hqr = Conditions.below-trans r d q hr (fst hq , fst (snd hq) , hqd) hdr
                    hqb = ConditionOrder.transitive order q d b (fst hq) hd hbB hqd hdb
                    he = compatible r p s t q hr hp hs ht chosen selected hqr hq
                    expanded = subst ⟨_⟩♯ (Equality.unfold q s t ∣ W , hs , supported ∣¬¬ t-name) he
                in fst (snd expanded) a b hab q
                  (Conditions.below-refl q (fst hq) (fst (snd hq))) hqb }) hb }) rest

        right : ⟨ EqMatch true B R z p t mixed ⟩♯
        right a b hab q hq hqb = ∣ q , ∣ a , ∣ q ,
          Conditions.below-refl q (fst hq) (fst (snd hq)) ,
          subst ⟨_⟩♯ (sym (entry-reading a q))
            (ha , fst hq , ∣ t , ∣ p , ∣ b , ht , hp , selected , hq , hab , hqb ∣¬¬ ∣¬¬ ∣¬¬) ,
          ConditionOrder.reflexive order q (fst hq) ,
          Equality.reflexive q a (fst hq) ∣ W , ha , supported ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬
          where
          ha = fst (Names.support-entry B W t a b supported ht hab)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasPower; hasSeparation; hasUnion )
  open WithOperations (OrdinaryZFC.equality-reflects model) (OrdinaryZFC.equality-realizes model)
    Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower public
