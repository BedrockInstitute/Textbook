{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PowerForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _⇒̇_; ∀̇_; ∃̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( SetOf; _⊆ˢ_ )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.NamePowers 𝒮 using ( SubName )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AxiomSyntax using ( iff; powerSentence )
import Forcing.Names
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.FormulaInference
import Forcing.FormulaRegularity
import Forcing.Logic
import Forcing.NameConstruction
import Forcing.PowerNormalization
import Forcing.NamePowers
open import Cubical.Data.Empty using () renaming ( elim to ⊥₀-elim )
open import Forcing.Stable using ( _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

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

  private module Normalizations = Forcing.PowerNormalization.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module PowerNames = Forcing.NamePowers.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtParameters )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Regularity = Forcing.FormulaRegularity.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize pairing separate unite power using ( adjoin-right )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Normalization = Normalizations.AtOrder B R z order using ( normalize; normalize-equality; normalize-in-pool; normalize-name; normalize-subname )
    private module Powers = PowerNames.AtParameters B R z using ( pool; pool-member-name; power-root-entry; power-root-name; powerRoot )
    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl )
    private module Atomic = Equivalence.AtOrder B R z order using ( equality-lower; membership-entry; membership-left; membership-right; symmetric; module Regularity )
    private module Rules = Regularity.AtOrder.WithConstants B R z order ⊥₀ ⊥₀-rec ⊥₀-elim using ( Named; regular )
    private module Logic = Forcing.Logic.AtOrder 𝒮 B R z order using ( Regular )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( existential-density; existential-from-density; implication-elim; implication-intro; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    private
      memberBody : Formula ⊥₀ 3
      memberBody = var zero ∈̇ var (suc zero)

      leftMember rightMember : Formula ⊥₀ 4
      leftMember = var zero ∈̇ var (suc zero)
      rightMember = var zero ∈̇ var (suc (suc (suc zero)))

      subsetBody : Formula ⊥₀ 3
      subsetBody = ∀̇∈ (var zero) rightMember

      allBody : Formula ⊥₀ 2
      allBody = ∀̇ (iff memberBody subsetBody)

      named-three : (s P t : S) → ⟨ Name B s ⟩♯ → ⟨ Name B P ⟩♯ → ⟨ Name B t ⟩♯
        → Rules.Named (s ∷ P ∷ t ∷ [])
      named-three s P t hs hP ht zero = hs
      named-three s P t hs hP ht (suc zero) = hP
      named-three s P t hs hP ht (suc (suc zero)) = ht

      named-four : (a s P t : S) → ⟨ Name B a ⟩♯ → ⟨ Name B s ⟩♯ → ⟨ Name B P ⟩♯ → ⟨ Name B t ⟩♯
        → Rules.Named (a ∷ s ∷ P ∷ t ∷ [])
      named-four a s P t ha hs hP ht zero = ha
      named-four a s P t ha hs hP ht (suc i) = named-three s P t hs hP ht i

      subset-reading : (s P t p : S) → Forces subsetBody (s ∷ P ∷ t ∷ []) p
        ≡ (∀̃[ a ∶ S ] Name B a ⇒̃ Forces (leftMember ⇒̇ rightMember) (a ∷ s ∷ P ∷ t ∷ []) p)
      subset-reading s P t p = Inference.Compiled.bounded-universal-reading (var zero)
        rightMember (s ∷ P ∷ t ∷ []) p
        ∙ Inference.Compiled.universal-reading (leftMember ⇒̇ rightMember) (s ∷ P ∷ t ∷ []) p

      subset-intro : (s P t p : S)
        → ((a : S) → ⟨ Name B a ⟩♯ → (q : S) → ⟨ Below B R z q p ⟩♯
          → ⟨ MemForce B R z q a s ⟩♯ → ⟨ MemForce B R z q a t ⟩♯)
        → ⟨ Forces subsetBody (s ∷ P ∷ t ∷ []) p ⟩♯
      subset-intro s P t p members = subst ⟨_⟩♯ (sym (subset-reading s P t p))
        (λ a ha → Inference.implication-intro leftMember rightMember (a ∷ s ∷ P ∷ t ∷ []) p
          (λ q hq member → subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero)
            (var (suc (suc (suc zero)))) (a ∷ s ∷ P ∷ t ∷ []) q))
            (members a ha q hq (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc zero))
              (a ∷ s ∷ P ∷ t ∷ []) q) member))))

      subset-elim : (s P t p a : S)
        → ⟨ Name B s ⟩♯ → ⟨ Name B P ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B a ⟩♯
        → ⟨ Positive B z p ⟩♯ → ⟨ Forces subsetBody (s ∷ P ∷ t ∷ []) p ⟩♯
        → ⟨ MemForce B R z p a s ⟩♯ → ⟨ MemForce B R z p a t ⟩♯
      subset-elim s P t p a hs hP ht ha positive subset member = subst ⟨_⟩♯
        (Compiled.mem-reading (var zero) (var (suc (suc (suc zero)))) γ p)
        (Inference.implication-elim leftMember rightMember γ p positive
          (subst ⟨_⟩♯ (subset-reading s P t p) subset a ha)
          (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero)) γ p)) member))
        where
        γ : Vec S 4
        γ = a ∷ s ∷ P ∷ t ∷ []
        named : Rules.Named γ
        named = named-four a s P t ha hs hP ht

      subname-member : (s t p x : S) → ⟨ Name B s ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B x ⟩♯
        → ⟨ SubName B R z t s ⟩♯ → ⟨ MemForce B R z p x s ⟩♯ → ⟨ MemForce B R z p x t ⟩♯
      subname-member s t p x hs ht hx sub member = Atomic.Regularity.membership-dense x t p (fst member)
        (λ q hq → rec¬¬ (target q)
          (λ { (r , children) → rec¬¬ (target q)
            (λ { (a , weights) → map¬¬
              (λ { (b , hr , entry , hrb , equal) → r , hr ,
                rec¬¬ (MemForce B R z r x t)
                  (λ { (c , child , below) →
                    let info = Names.name-entry B t a c ht child
                    in Atomic.membership-left r a x t (fst info) hx ht
                      (Atomic.symmetric r x a hx (fst info) equal)
                      (Atomic.membership-entry r a t c (fst hr) (fst info) (snd info) child
                        (ConditionOrder.transitive order r b c (fst hr) (fst below) (snd info)
                          hrb (snd (snd below)))) }) (sub a b entry) }) weights }) children })
          (snd member q hq))
        where
        target : S → Ω♯ (ℓ-suc ℓ)
        target q = ∃̄[ r ∶ S ] Below B R z r q ∧̃ MemForce B R z r x t

      power-member-subset : (A t b s p : S) → ⟨ Support B A ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B s ⟩♯
        → ⟨ Positive B z p ⟩♯ → ⟨ MemForce B R z p s (Powers.powerRoot A t b) ⟩♯
        → ⟨ Forces subsetBody (s ∷ Powers.powerRoot A t b ∷ t ∷ []) p ⟩♯
      power-member-subset A t b s p supported ht hs positive member = Logic.Regular.closed
        (Rules.regular subsetBody (s ∷ root ∷ t ∷ []) (named-three s root t hs hroot ht)) p positive
        (λ q hq → rec¬¬ (target q)
          (λ { (r , children) → rec¬¬ (target q)
            (λ { (u , weights) → map¬¬
              (λ { (c , hr , entry , hrc , equal) → r , hr , follow r u c hr entry equal }) weights }) children })
          (snd member q hq))
        where
        root : S
        root = Powers.powerRoot A t b
        hroot : ⟨ Name B root ⟩♯
        hroot = Powers.power-root-name A t b supported
        target : S → Ω♯ (ℓ-suc ℓ)
        target q = ∃̄[ r ∶ S ] Below B R z r q ∧̃ Forces subsetBody (s ∷ root ∷ t ∷ []) r

        follow : (r u c : S) → ∀ {q} → ⟨ Below B R z r q ⟩♯ → ⟨ Entry u c root ⟩♯
          → ⟨ EqForce B R z r s u ⟩♯ → ⟨ Forces subsetBody (s ∷ root ∷ t ∷ []) r ⟩♯
        follow r u c hr entry equal = subset-intro s root t r
          (λ a ha v hv mem → subname-member u t v a hu ht ha sub
            (Atomic.membership-right v a s u ha hs hu
              (Atomic.equality-lower s u hs hu r v (fst hr) hv equal) mem))
          where
          reading = subst ⟨_⟩♯ (Powers.power-root-entry A t b u c) entry
          hu : ⟨ Name B u ⟩♯
          hu = Powers.pool-member-name A supported u (fst (snd (snd (snd reading))))
          sub : ⟨ SubName B R z t u ⟩♯
          sub = snd (snd (snd (snd reading)))

      subset-power-member : (A t b s p : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
        → ⟨ Name B t ⟩♯ → ⟨ Name B s ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ b ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Forces subsetBody (s ∷ Powers.powerRoot A t b ∷ t ∷ []) p ⟩♯
        → ⟨ MemForce B R z p s (Powers.powerRoot A t b) ⟩♯
      subset-power-member A t b s p supported htA ht hs hp hb hpb subset =
        Atomic.membership-left p norm s root hn hs hroot (Atomic.symmetric p s norm hs hn equal)
          (Atomic.membership-entry p norm root b hp hn hb entry hpb)
        where
        root norm : S
        root = Powers.powerRoot A t b
        norm = Normalization.normalize A t s
        hroot : ⟨ Name B root ⟩♯
        hroot = Powers.power-root-name A t b supported
        hn : ⟨ Name B norm ⟩♯
        hn = Normalization.normalize-name A t s supported
        pool-member : ⟨ norm ∈ˢ Powers.pool A ⟩♯
        pool-member = Normalization.normalize-in-pool A t s
        entry : ⟨ Entry norm b root ⟩♯
        entry = subst ⟨_⟩♯ (sym (Powers.power-root-entry A t b norm b))
          (Construction.adjoin-right A (Powers.pool A) norm pool-member , hb , realize b b refl ,
            pool-member , Normalization.normalize-subname A t s)
        equal : ⟨ EqForce B R z p s norm ⟩♯
        equal = Normalization.normalize-equality A t s supported htA ht hs p hp
          (λ a ha q hq → subset-elim s root t q a hs hroot ht ha (fst hq , fst (snd hq))
            (Logic.Regular.lower (Rules.regular subsetBody (s ∷ root ∷ t ∷ [])
              (named-three s root t hs hroot ht)) p q hp hq subset))

      all-forcing : (A t b p : S) → ⟨ Support B A ⟩♯ → ⟨ t ∈ˢ A ⟩♯
        → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯ → ⟨ b ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯
        → ⟨ Forces allBody (Powers.powerRoot A t b ∷ t ∷ []) p ⟩♯
      all-forcing A t b p supported htA ht hp hb hpb = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (iff memberBody subsetBody) (root ∷ t ∷ []) p))
        (λ s hs → subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading (memberBody ⇒̇ subsetBody)
            (subsetBody ⇒̇ memberBody) (s ∷ root ∷ t ∷ []) p)) (Inference.implication-intro memberBody subsetBody (s ∷ root ∷ t ∷ []) p
            (λ q hq forced → power-member-subset A t b s q supported ht hs (fst hq , fst (snd hq))
              (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc zero)) (s ∷ root ∷ t ∷ []) q) forced)) ,
          Inference.implication-intro subsetBody memberBody (s ∷ root ∷ t ∷ []) p
            (λ q hq forced → subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc zero))
              (s ∷ root ∷ t ∷ []) q))
              (subset-power-member A t b s q supported htA ht hs (fst hq) hb
                (ConditionOrder.transitive order q p b (fst hq) hp hb (snd (snd hq)) hpb) forced))))
        where
        root : S
        root = Powers.powerRoot A t b

    abstract
      power-forcing : (p : S) → ⟨ Forces powerSentence [] p ⟩♯
      power-forcing p = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (∃̇ allBody) [] p))
        (λ t ht → rec¬¬ (Forces (∃̇ allBody) (t ∷ []) p)
          (λ { (A , htA , supported) → Inference.existential-from-density allBody (t ∷ []) p
            (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
              ∣ Powers.powerRoot A t q , Powers.power-root-name A t q supported ,
                all-forcing A t q q supported htA ht (fst hq) (fst hq)
                  (ConditionOrder.reflexive order q (fst hq)) ∣¬¬ ∣¬¬) }) ht)
