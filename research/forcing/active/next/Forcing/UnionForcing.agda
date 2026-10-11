{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.UnionForcing {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _⇒̇_; ∀̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.AtomicLocality 𝒮 using ( EqWitness )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.NameUnions 𝒮 using ( UnionSource )
open import Forcing.NameSeparations 𝒮 using ( Source )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.AxiomSyntax using ( iff; unionSentence )
import Forcing.Names
import Forcing.NameUnions
import Forcing.ConditionOrder
import Forcing.AtomicEquivalence
import Forcing.FormulaInference

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

module WithOperations
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (pairing : (u v : S) → isContr (SetOf (λ x → (x ≈ˢ u) ∨̃ (x ≈ˢ v))))
  (separate : (a : S) (φ : Formula S 1)
    → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
  (unite : (a : S) → isContr (SetOf (λ x → ∃̃[ y ∶ S ] (y ∈ˢ a) ∧̃ (x ∈ˢ y))))
  (power : (a : S) → isContr (SetOf (λ x → x ⊆ˢ a))) where

  private module Unions = Forcing.NameUnions.WithOperations 𝒮 reflect realize pairing separate unite power using ( union-root-entry; union-root-name; unionRoot )
  private module Names = Forcing.Names.WithEquality 𝒮 reflect realize using ( name-entry; support-entry )
  private module Equivalence = Forcing.AtomicEquivalence.WithOperations 𝒮 reflect realize pairing separate unite power using ( module AtOrder )

  module AtOrder (B R z : S) (order : ConditionOrder B R z) where

    private module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; below-refl; below-trans )
    private module Atomic = Equivalence.AtOrder B R z order using ( membership-entry; membership-left; membership-right; symmetric; module Regularity )
    module Inference = Forcing.FormulaInference.AtOrder.WithConstants 𝒮 B R z order ⊥₀ ⊥₀-rec using ( existential-density; existential-from-density; implication-intro; module Compiled )
    module Compiled = Inference.Compiled
    open Compiled using ( Forces )

    Chain : (x t p : S) → Ω♯⁺ ℓ
    Chain x t p = ∃̃[ s ∶ S ] Name B s ∧̃ (MemForce B R z p s t ∧̃ MemForce B R z p x s)

    private
      source-member : (t a p q : S) → ⟨ Name B t ⟩♯ → ⟨ q ∈ˢ B ⟩♯ → ⟨ Entry q p R ⟩♯
        → ⟨ Source B R z t a p ⟩♯ → ⟨ Name B a ∧̃ MemForce B R z q a t ⟩♯
      source-member t a p q ht hq hqp = recΩ (Name B a ∧̃ MemForce B R z q a t)
        (λ { (b , entry , below) →
          let info = Names.name-entry B t a b ht entry
          in fst info , Atomic.membership-entry q a t b hq (fst info) (snd info) entry
            (ConditionOrder.transitive order q p b hq (fst below) (snd info) hqp (snd (snd below))) })

      entry-chain : (p x t a b : S) → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
        → ⟨ p ∈ˢ B ⟩♯ → ⟨ Entry p b R ⟩♯ → ⟨ EqForce B R z p x a ⟩♯
        → ⟨ UnionSource B R z t a b ⟩♯ → ⟨ Chain x t p ⟩♯
      entry-chain p x t a b hx ht hp hpb equal = recΩ (Chain x t p)
        (λ { (s , first , second) →
          let outer = source-member t s b p ht hp hpb first
              inner = source-member s a b p (fst outer) hp hpb second
          in ∣ s , fst outer , snd outer , Atomic.membership-left p a x s
            (fst inner) hx (fst outer) (Atomic.symmetric p x a hx (fst inner) equal) (snd inner) ∣♯ })

      member-chain-density : (A p x t : S) → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
        → ⟨ MemForce B R z p x (Unions.unionRoot A B R z t) ⟩♯
        → ⟨ Conditions.Dense (Chain x t) p ⟩♯
      member-chain-density A p x t hx ht member q hq = recΩ target
        (λ { (r , children) → recΩ target
          (λ { (a , weights) → map♯
            (λ { (b , hr , entry , hrb , equal) → r , hr , entry-chain r x t a b hx ht
              (fst hr) hrb equal
              (snd (snd (subst ⟨_⟩♯ (Unions.union-root-entry A B R z t a b) entry))) }) weights }) children })
        (snd member q hq)
        where
        target : Ω♯⁺ ℓ
        target = ∃̃[ r ∶ S ] Below B R z r q ∧̃ Chain x t r

      chain-member : (A : S) (supported : ⟨ Support B A ⟩♯) (p x t s : S)
        → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Name B s ⟩♯
        → ⟨ MemForce B R z p s t ⟩♯ → ⟨ MemForce B R z p x s ⟩♯
        → ⟨ MemForce B R z p x (Unions.unionRoot A B R z t) ⟩♯
      chain-member A supported p x t s htA hx ht hs outer inner = fst outer , λ q hq →
        recΩ (EqWitness false B R z q x root)
          (λ { (r , children) → recΩ (EqWitness false B R z q x root)
            (λ { (a , weights) → recΩ (EqWitness false B R z q x root)
              (λ { (c , hr , entry , hrc , equal) → extend q hq r a c hr entry hrc equal }) weights }) children })
          (snd outer q hq)
        where
        root : S
        root = Unions.unionRoot A B R z t

        extend : (q : S) → ⟨ Below B R z q p ⟩♯ → (r a c : S)
          → ⟨ Below B R z r q ⟩♯ → ⟨ Entry a c t ⟩♯ → ⟨ Entry r c R ⟩♯
          → ⟨ EqForce B R z r s a ⟩♯ → ⟨ EqWitness false B R z q x root ⟩♯
        extend q hq r a c hr entry hrc equal = recΩ (EqWitness false B R z q x root)
          (λ { (v , children) → recΩ (EqWitness false B R z q x root)
            (λ { (d , weights) → map♯
              (λ { (e , hv , child , hve , same) →
                let haA = fst (Names.support-entry B A t a c supported htA entry)
                    hdA = fst (Names.support-entry B A a d e supported haA child)
                    hvc = ConditionOrder.transitive order v r c (fst hv) (fst hr)
                      (snd info) (snd (snd hv)) hrc
                    new-entry = subst ⟨_⟩♯ (sym (Unions.union-root-entry A B R z t d v))
                      (hdA , fst hv , ∣ a , ∣ c , entry , fst hv , fst (snd hv) , hvc ∣♯ ,
                        ∣ e , child , fst hv , fst (snd hv) , hve ∣♯ ∣♯)
                in v , ∣ d , ∣ v , Conditions.below-trans q r v (fst hq) hv hr ,
                  new-entry , ConditionOrder.reflexive order v (fst hv) , same ∣♯ ∣♯ }) weights }) children })
          (snd member r (Conditions.below-refl r (fst hr) (fst (snd hr))))
          where
          info : ⟨ Name B a ∧̃ (c ∈ˢ B) ⟩♯
          info = Names.name-entry B t a c ht entry

          member : ⟨ MemForce B R z r x a ⟩♯
          member = Atomic.membership-right r x s a hx hs (fst info) equal
            (Atomic.Regularity.membership-lower x s p r (fst inner)
              (Conditions.below-trans p q r (fst inner) hr hq) inner)

      density-member : (A : S) (supported : ⟨ Support B A ⟩♯) (p x t : S)
        → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ p ∈ˢ B ⟩♯
        → ⟨ Conditions.Dense (Chain x t) p ⟩♯
        → ⟨ MemForce B R z p x (Unions.unionRoot A B R z t) ⟩♯
      density-member A supported p x t htA hx ht hp dense =
        Atomic.Regularity.membership-dense x (Unions.unionRoot A B R z t) p hp
          (λ q hq → map♯ (λ { (r , hr , witnesses) → r , hr , recΩ
            (MemForce B R z r x (Unions.unionRoot A B R z t))
            (λ { (s , hs , outer , inner) → chain-member A supported r x t s htA hx ht hs outer inner })
            witnesses }) (dense q hq))

    abstract
      union-member-density : (A : S) (supported : ⟨ Support B A ⟩♯) (p x t : S)
        → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
        → MemForce B R z p x (Unions.unionRoot A B R z t)
          ≡ ((p ∈ˢ B) ∧̃ Conditions.Dense (Chain x t) p)
      union-member-density A supported p x t htA hx ht = Ω♯⁺≡
        (λ member → fst member , member-chain-density A p x t hx ht member)
        (λ { (hp , dense) → density-member A supported p x t htA hx ht hp dense })

    private
      memberBody : Formula ⊥₀ 3
      memberBody = var zero ∈̇ var (suc zero)

      chainBody : Formula ⊥₀ 4
      chainBody = (var zero ∈̇ var (suc (suc (suc zero)))) ∧̇ (var (suc zero) ∈̇ var zero)

      existsBody : Formula ⊥₀ 3
      existsBody = ∃̇ chainBody

      unionBody : Formula ⊥₀ 2
      unionBody = ∀̇ (iff memberBody existsBody)

      γ : (A x t : S) → Vec S 3
      γ A x t = x ∷ Unions.unionRoot A B R z t ∷ t ∷ []

      member-exists : (A p x t : S) → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯
        → ⟨ Forces memberBody (γ A x t) p ⟩♯ → ⟨ Forces existsBody (γ A x t) p ⟩♯
      member-exists A p x t hx ht forced = Inference.existential-from-density chainBody (γ A x t) p
        (λ q hq → map♯ (λ { (r , hr , witnesses) → r , hr , map♯
          (λ { (s , hs , outer , inner) → s , hs , subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (var (suc zero) ∈̇ var zero) (s ∷ γ A x t) r))
            (subst ⟨_⟩♯ (sym (Compiled.mem-reading (var zero) (var (suc (suc (suc zero))))
              (s ∷ γ A x t) r)) outer ,
            subst ⟨_⟩♯ (sym (Compiled.mem-reading (var (suc zero)) (var zero) (s ∷ γ A x t) r)) inner) })
          witnesses }) (member-chain-density A p x t hx ht
            (subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc zero)) (γ A x t) p) forced) q hq))

      exists-member : (nr : NullResizing ℓ) (A : S) (supported : ⟨ Support B A ⟩♯) (p x t : S)
        → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B x ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Positive B z p ⟩♯
        → ⟨ Forces existsBody (γ A x t) p ⟩♯ → ⟨ Forces memberBody (γ A x t) p ⟩♯
      exists-member nr A supported p x t htA hx ht positive forced = subst ⟨_⟩♯
        (sym (Compiled.mem-reading (var zero) (var (suc zero)) (γ A x t) p))
        (density-member A supported p x t htA hx ht (fst positive)
          (λ q hq → map♯ (λ { (r , hr , witnesses) → r , hr , map♯
            (λ { (s , hs , chain) → s , hs ,
              subst ⟨_⟩♯ (Compiled.mem-reading (var zero) (var (suc (suc (suc zero))))
                (s ∷ γ A x t) r) (fst (subst ⟨_⟩♯ (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (var (suc zero) ∈̇ var zero) (s ∷ γ A x t) r) chain)) ,
              subst ⟨_⟩♯ (Compiled.mem-reading (var (suc zero)) (var zero) (s ∷ γ A x t) r)
                (snd (subst ⟨_⟩♯ (Inference.Compiled.conjunction-reading (var zero ∈̇ var (suc (suc (suc zero)))) (var (suc zero) ∈̇ var zero) (s ∷ γ A x t) r) chain)) })
            witnesses }) (Inference.existential-density nr chainBody (γ A x t) p forced q hq)))

      union-body-forcing : (nr : NullResizing ℓ) (A : S) (supported : ⟨ Support B A ⟩♯) (p t : S)
        → ⟨ t ∈ˢ A ⟩♯ → ⟨ Name B t ⟩♯ → ⟨ Positive B z p ⟩♯
        → ⟨ Forces unionBody (Unions.unionRoot A B R z t ∷ t ∷ []) p ⟩♯
      union-body-forcing nr A supported p t htA ht positive = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (iff memberBody existsBody)
          (Unions.unionRoot A B R z t ∷ t ∷ []) p))
        (λ x hx → subst ⟨_⟩♯ (sym (Inference.Compiled.conjunction-reading (memberBody ⇒̇ existsBody)
            (existsBody ⇒̇ memberBody) (γ A x t) p))
          (Inference.implication-intro memberBody existsBody (γ A x t) p
            (λ q hq → member-exists A q x t hx ht) ,
          Inference.implication-intro existsBody memberBody (γ A x t) p
            (λ q hq → exists-member nr A supported q x t htA hx ht (fst hq , fst (snd hq)))))

    abstract
      union-forcing : (nr : NullResizing ℓ) (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Forces unionSentence [] p ⟩♯
      union-forcing nr p positive = subst ⟨_⟩♯
        (sym (Inference.Compiled.universal-reading (∃̇ unionBody) [] p))
        (λ t ht → recΩ (Forces (∃̇ unionBody) (t ∷ []) p)
          (λ { (A , htA , supported) → Inference.existential-from-density unionBody (t ∷ []) p
            (λ q hq → ∣ q , Conditions.below-refl q (fst hq) (fst (snd hq)) ,
              ∣ Unions.unionRoot A B R z t , Unions.union-root-name A B R z t supported ,
                union-body-forcing nr A supported q t htA ht (fst hq , fst (snd hq)) ∣♯ ∣♯) }) ht)
