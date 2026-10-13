{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GreedyIndependent {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; instantiate; instantiate-reading )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Coverage; module WithRelation )
open import Forcing.WellOrderRecursion 𝒮 using ( predecessorFormula; predecessor-reading )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.WellOrderRecursion
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module AtRelation (ψ : Formula S 2) where

  Related : S → S → Ω♯ (ℓ-suc ℓ)
  Related x y = (x ∷ y ∷ []) ⊨ ψ

  Independent : S → Ω♯ (ℓ-suc ℓ)
  Independent E = ∀̃[ x ∶ S ] (x ∈ˢ E) ⇒̃
    (∀̃[ y ∶ S ] (y ∈ˢ E) ⇒̃ (Related x y ⇒̃ (x ≈ˢ y)))

  Dominates : S → S → Ω♯ (ℓ-suc ℓ)
  Dominates D E = ∀̃[ x ∶ S ] (x ∈ˢ D) ⇒̃
    (∃̄[ y ∶ S ] (y ∈ˢ E) ∧̃ Related y x)

  private
    positions : ∀ {n} → Fin n → Fin n → Fin 2 → Term S n
    positions x y zero = var x
    positions x y (suc zero) = var y

  relatedAt : ∀ {n} → Fin n → Fin n → Formula S n
  relatedAt x y = instantiate (positions x y) ψ

  related-reading : ∀ {n} (x y : Fin n) (γ : Vec S n)
    → (γ ⊨ relatedAt x y) ≡ Related (lookup x γ) (lookup y γ)
  related-reading x y γ = instantiate-reading (positions x y) ψ γ
    (lookup x γ ∷ lookup y γ ∷ []) (λ { zero → refl ; (suc zero) → refl })

  module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription)
    (D W : S) (well : ⟨ WellOrder D W ⟩♯) where

    open OrdinaryZFC model using ( equality-reflects; equality-realizes )
    private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
    private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor; successor-law; zero-empty; zero-set )
    private module Rec = WithRelation (predecessorFormula D W) using ( Compatible; Domain; Graph; Operator; module Operator )

    off on : S
    off = Naturals.zero-set
    on = Naturals.successor off

    different : ⟨ on ≈ˢ off ⇒̃ ⊥̃ ⟩♯
    different same = Naturals.zero-empty off
      (subst (λ t → ⟨ off ∈ˢ t ⟩♯) (equality-reflects on off same)
        (snd (Naturals.successor-law off off) ∣ inr (equality-realizes off off refl) ∣¬¬))

    Stopped : S → S → Ω♯ (ℓ-suc ℓ)
    Stopped F x = ∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃
      (Entry y x W ∧̃ (Entry y on F ∧̃ Related y x))

    private
      slot : ∀ {n} → S → Term S n → Term S n → Fin 3 → Term S n
      slot R x y zero = x
      slot R x y (suc zero) = y
      slot R x y (suc (suc zero)) = con R

      orderAt : ∀ {n} → Fin n → Fin n → Formula S n
      orderAt y x = instantiate (slot W (var y) (var x)) (entryAt zero (suc zero) (suc (suc zero)))

      order-reading : ∀ {n} (y x : Fin n) (γ : Vec S n)
        → (γ ⊨ orderAt y x) ≡ Entry (lookup y γ) (lookup x γ) W
      order-reading y x γ = instantiate-reading (slot W (var y) (var x))
        (entryAt zero (suc zero) (suc (suc zero))) γ
        (lookup y γ ∷ lookup x γ ∷ W ∷ [])
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })

      acceptedSlots : ∀ {n} → Fin n → Fin n → Fin 3 → Term S n
      acceptedSlots F y zero = var y
      acceptedSlots F y (suc zero) = con on
      acceptedSlots F y (suc (suc zero)) = var F

      acceptedAt : ∀ {n} → Fin n → Fin n → Formula S n
      acceptedAt F y = instantiate (acceptedSlots F y) (entryAt zero (suc zero) (suc (suc zero)))

      accepted-reading : ∀ {n} (F y : Fin n) (γ : Vec S n)
        → (γ ⊨ acceptedAt F y) ≡ Entry (lookup y γ) on (lookup F γ)
      accepted-reading F y γ = instantiate-reading (acceptedSlots F y)
        (entryAt zero (suc zero) (suc (suc zero))) γ
        (lookup y γ ∷ on ∷ lookup F γ ∷ [])
        (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })

      stoppedAt : ∀ {n} → Fin n → Fin n → Formula S n
      stoppedAt F x = ∃̇∈ (con D) (orderAt zero (suc x)
        ∧̇ (acceptedAt (suc F) zero ∧̇ relatedAt zero (suc x)))

      stopped-reading : ∀ {n} (F x : Fin n) (γ : Vec S n)
        → (γ ⊨ stoppedAt F x) ≡ Stopped (lookup F γ) (lookup x γ)
      stopped-reading F x γ = cong (λ P → ∃̄[ y ∶ S ] (y ∈ˢ D) ∧̃ P y)
        (funExt (λ y → cong₂ _∧̃_ (order-reading zero (suc x) (y ∷ γ))
          (cong₂ _∧̃_ (accepted-reading (suc F) zero (y ∷ γ))
            (related-reading zero (suc x) (y ∷ γ)))))

    Decision : S → S → S → Ω♯ (ℓ-suc ℓ)
    Decision F x t = ((t ≈ˢ off) ∧̃ Stopped F x)
      ∨̄ ((t ≈ˢ on) ∧̃ (Stopped F x ⇒̃ ⊥̃))

    stepFormula : Formula S 3
    stepFormula = ((var zero ≐ con off) ∧̇ stoppedAt (suc (suc zero)) (suc zero))
      ∨̇ ((var zero ≐ con on) ∧̇ ¬̇ stoppedAt (suc (suc zero)) (suc zero))

    step-reading : (F x t : S) → Result stepFormula F x t ≡ Decision F x t
    step-reading F x t = cong₂ _∨̄_
      (cong ((t ≈ˢ off) ∧̃_) (stopped-reading (suc (suc zero)) (suc zero) (t ∷ x ∷ F ∷ [])))
      (cong ((t ≈ˢ on) ∧̃_) (cong (_⇒̃ ⊥̃)
        (stopped-reading (suc (suc zero)) (suc zero) (t ∷ x ∷ F ∷ []))))

    private
      total : (F x : S) → ⟨ ∃̄[ t ∶ S ] Decision F x t ⟩♯
      total F x = byCases (Stopped F x) (∃̄[ t ∶ S ] Decision F x t)
        (λ stopped → ∣ off , ∣ inl (equality-realizes off off refl , stopped) ∣¬¬ ∣¬¬)
        λ absent → ∣ on , ∣ inr (equality-realizes on on refl , λ h → (absent h)) ∣¬¬ ∣¬¬

      stopped-transfer : (F G x : S) → ⟨ Rec.Domain G x ⟩♯ → ⟨ Rec.Compatible F G x ⟩♯
        → ⟨ Stopped F x ⟩♯ → ⟨ Stopped G x ⟩♯
      stopped-transfer F G x domain compatible = rec¬¬ (Stopped G x)
        (λ { (y , hy , before , accepted , related) →
          let earlier = subst ⟨_⟩♯ (sym (predecessor-reading D W y x)) (hy , before)
          in map¬¬ (λ { (t , entry) → y , hy , before ,
            subst (λ z → ⟨ Entry y z G ⟩♯) (sym (equality-reflects on t
              (compatible y earlier on t (accepted , entry)))) entry , related }) (domain y earlier) })

      decision-transfer : (F G x t : S) → ⟨ Rec.Domain F x ⟩♯ → ⟨ Rec.Domain G x ⟩♯
        → ⟨ Rec.Compatible F G x ⟩♯ → ⟨ Decision F x t ⟩♯ → ⟨ Decision G x t ⟩♯
      decision-transfer F G x t domainF domainG compatible = map¬¬ λ
        { (inl (same , stopped)) → inl (same , stopped-transfer F G x domainG compatible stopped)
        ; (inr (same , absent)) → inr (same , λ stopped → absent
          (stopped-transfer G F x domainF
            (λ y earlier s t entries → equality-realizes s t
              (sym (equality-reflects t s (compatible y earlier t s (snd entries , fst entries))))) stopped)) }

      unique : (F x s t : S) → ⟨ Decision F x s ⟩♯ → ⟨ Decision F x t ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      unique F x s t first second = rec¬¬ (s ≈ˢ t)
        (λ { (inl (same , stopped)) → rec¬¬ (s ≈ˢ t)
            (λ { (inl (other , _)) → equality-realizes s t (equality-reflects s off same ∙ sym (equality-reflects t off other))
               ; (inr (_ , absent)) → ⊥*-rec (absent stopped) }) second
           ; (inr (same , absent)) → rec¬¬ (s ≈ˢ t)
            (λ { (inl (_ , stopped)) → ⊥*-rec (absent stopped)
               ; (inr (other , _)) → equality-realizes s t (equality-reflects s on same ∙ sym (equality-reflects t on other)) }) second }) first

    operator : Rec.Operator D stepFormula
    Rec.Operator.total operator F x hx domain = map¬¬ (λ { (t , h) → t , subst ⟨_⟩♯ (sym (step-reading F x t)) h }) (total F x)
    Rec.Operator.relocate operator F G x t hx domainF domainG compatible result =
      subst ⟨_⟩♯ (sym (step-reading G x t))
        (decision-transfer F G x t domainF domainG compatible (subst ⟨_⟩♯ (step-reading F x t) result))
    Rec.Operator.functional operator F x s t hx domain first second = unique F x s t
      (subst ⟨_⟩♯ (step-reading F x s) first) (subst ⟨_⟩♯ (step-reading F x t) second)

    private module Recursion = Forcing.WellOrderRecursion.FromZFC.On 𝒮 model describes D W well stepFormula operator using ( complete )

    module FromGraph (F : S) (good : ⟨ Rec.Graph D stepFormula F ⟩♯) (coverage : ⟨ Coverage F D ⟩♯) where

      set : S
      set = ℩ (Sets.hasSeparation D (unary (entryAt zero (suc zero) (suc (suc zero))) (on ∷ F ∷ [])))

      reading : (x : S) → (x ∈ˢ set) ≡ ((x ∈ˢ D) ∧̃ Entry x on F)
      reading x = ℩-spec (Sets.hasSeparation D (unary (entryAt zero (suc zero) (suc (suc zero))) (on ∷ F ∷ []))) x
        ∙ cong ((x ∈ˢ D) ∧̃_) (unary-reading (entryAt zero (suc zero) (suc (suc zero))) (on ∷ F ∷ []) x)

      bounded : ⟨ set ⊆ˢ D ⟩♯
      bounded x hx = fst (subst ⟨_⟩♯ (reading x) hx)

      accepted : (x : S) → ⟨ x ∈ˢ set ⟩♯ → ⟨ Stopped F x ⇒̃ ⊥̃ ⟩♯
      accepted x hx = rec¬¬ (Stopped F x ⇒̃ ⊥̃)
        (λ { (inl (same , _)) → ⊥*-rec (different same)
           ; (inr (_ , absent)) → absent })
        (subst ⟨_⟩♯ (step-reading F x on)
          (snd (snd good x on (snd (subst ⟨_⟩♯ (reading x) hx)))))

      independent : ((x y : S) → ⟨ Related x y ⟩♯ → ⟨ Related y x ⟩♯) → ⟨ Independent set ⟩♯
      independent symmetric x hx y hy related = rec¬¬ (x ≈ˢ y)
        (λ { (inl same) → same
           ; (inr compared) → rec¬¬ (x ≈ˢ y)
             (λ { (inl before) → ⊥*-rec (accepted y hy
               ∣ x , bounded x hx , before , snd (subst ⟨_⟩♯ (reading x) hx) , related ∣¬¬)
                ; (inr before) → ⊥*-rec (accepted x hx
               ∣ y , bounded y hy , before , snd (subst ⟨_⟩♯ (reading y) hy) , symmetric x y related ∣¬¬) }) compared })
        (fst (snd (snd well)) x (bounded x hx) y (bounded y hy))

      dominates : ((x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Related x x ⟩♯) → ⟨ Dominates D set ⟩♯
      dominates reflexive x hx = rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ set) ∧̃ Related y x)
        (λ { (t , entry) → rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ set) ∧̃ Related y x)
          (λ { (inl (_ , stopped)) → map¬¬ (λ { (y , hy , before , accepted , related) →
            y , subst ⟨_⟩♯ (sym (reading y)) (hy , accepted) , related }) stopped
             ; (inr (same , _)) → ∣ x , subst ⟨_⟩♯ (sym (reading x))
               (hx , subst (λ z → ⟨ Entry x z F ⟩♯) (equality-reflects t on same) entry) , reflexive x hx ∣¬¬ })
          (subst ⟨_⟩♯ (step-reading F x t) (snd (snd good x t entry))) }) (coverage x hx)

    hasIndependent : ((x : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ Related x x ⟩♯)
      → ((x y : S) → ⟨ Related x y ⟩♯ → ⟨ Related y x ⟩♯)
      → ⟨ ∃̄[ E ∶ S ] (E ⊆ˢ D) ∧̃ (Independent E ∧̃ Dominates D E) ⟩♯
    hasIndependent reflexive symmetric = map¬¬ (λ { (F , good , coverage) →
      FromGraph.set F good coverage , FromGraph.bounded F good coverage ,
      FromGraph.independent F good coverage symmetric , FromGraph.dominates F good coverage reflexive }) Recursion.complete
