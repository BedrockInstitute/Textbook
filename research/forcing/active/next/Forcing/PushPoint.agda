{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.PushPoint {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Positive; positiveFormula; positiveFormula-reading; Filter; Generic; GlobalDense; Truth )
open import Forcing.Definability 𝒮 using ( Defined; from-reading )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Doctrine.Frame using ( Env )
import Forcing.ConditionOrder
import Forcing.Definability
import Forcing.Logic
import Forcing.OrdinaryOperations
import Forcing.Point
import Forcing.RegularOpenDensity
import Forcing.Values.Ground
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private
    module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
    module Densities = Forcing.RegularOpenDensity.FromZFC 𝒮 model describes using ( module AtOrder )

  module AtOrder (P T w : S) (given : ConditionOrder P T w) where

    private module Density = Densities.AtOrder P T w given using ( B; R; z; order; reading; principal; principal-member; principal-positive; principal-below; principal-monotone; principal-dense; compatible-from-below; module Completion )
    open Density public using ( B; R; z; order; principal )
    private
      open Density using ( reading; principal-member; principal-positive; principal-below; principal-monotone; principal-dense; compatible-from-below )
      module Completion = Density.Completion using ( principal-self; principal-bound; principal-reading; principalFormula
        ; graphFormula; principal-total; principal-only; module Algebra; module WithClassical )
      module Classical = Completion.WithClassical using ( regularize-dense )
      module Source = Forcing.ConditionOrder.AtOrder 𝒮 P T w given using ( below-refl; below-trans )
      module Target = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( below-refl; below-trans )
      module SourcePoint = Forcing.Point.AtOrder 𝒮 P T w given using ( Point; mkPoint; module FromGeneric )
      module TargetPoint = Forcing.Point.AtOrder 𝒮 B R z order using ( Point; mkPoint; module FromGeneric )

    forward : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
    forward U u = (u ∈ˢ B) ∧̃ Truth U (λ p → p ∈ˢ u)

    backward : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
    backward U p = Positive P w p ∧̃ U (principal p)

    private
      member-below : (p u : S) → ⟨ Positive P w p ⟩♯ → ⟨ u ∈ˢ B ⟩♯ → ⟨ p ∈ˢ u ⟩♯ → ⟨ Below B R z (principal p) u ⟩♯
      member-below p u hp hu m = principal-below p u hp hu (subst ⟨_⟩♯ (sym (Completion.principal-bound p hp (u , hu))) m)

      below-member : (p u : S) → ⟨ Positive P w p ⟩♯ → ⟨ Below B R z (principal p) u ⟩♯ → ⟨ p ∈ˢ u ⟩♯
      below-member p u hp b = snd (snd (subst ⟨_⟩♯ (reading (principal p) u) (snd (snd b)))) p (Completion.principal-self p hp)

      forward-positive : (U : S → Ω♯ (ℓ-suc ℓ)) (u : S) → ⟨ forward U u ⟩♯ → ⟨ Positive B z u ⟩♯
      forward-positive U u (hu , t) = hu , λ e → rec¬¬ ⊥̃ (λ { (p , _ , m) → Completion.Algebra.bottom-empty p
        (subst (λ v → ⟨ p ∈ˢ v ⟩♯) (equality-reflects u z e) m) }) t

      cone : (p : S) → Defined (λ r → Below P T w r p)
      cone p = from-reading _ (Completion.principalFormula p) λ r → Ω♯≡ (λ h → h) (λ h → h)

      refine : (p u : S) → ⟨ Positive P w p ⟩♯ → ⟨ Below B R z u (principal p) ⟩♯
        → ⟨ ∃̄[ q ∶ S ] Below P T w q p ∧̃ Below B R z (principal q) u ⟩♯
      refine p u hp hu = rec¬¬ (∃̄[ q ∶ S ] Below P T w q p ∧̃ Below B R z (principal q) u)
        (λ { (q , hq , hqu) → map¬¬ (λ { (r , hrp , hrq) → r , hrp , Target.below-trans u (principal q) (principal r) (fst hu)
            (principal-monotone r q (fst hrq , fst (snd hrq)) hq (snd (snd hrq))) hqu })
          (compatible-from-below p q (principal q) hp hq (Target.below-trans (principal p) u (principal q) (principal-member p) hqu hu)
            (Target.below-refl (principal q) (principal-member q) (snd (principal-positive q hq)))) })
        (principal-dense u (fst hu , fst (snd hu)))

      refine-two : (p q u : S) → ⟨ Positive P w p ⟩♯ → ⟨ Positive P w q ⟩♯
        → ⟨ Below B R z u (principal p) ⟩♯ → ⟨ Below B R z u (principal q) ⟩♯
        → ⟨ ∃̄[ r ∶ S ] Below P T w r p ∧̃ (Below P T w r q ∧̃ Below B R z (principal r) u) ⟩♯
      refine-two p q u hp hq hup huq = rec¬¬ (∃̄[ r ∶ S ] Below P T w r p ∧̃ (Below P T w r q ∧̃ Below B R z (principal r) u))
        (λ { (r , hrp , hru) → map¬¬ (λ { (s , hsr , hsq) → s , Source.below-trans p r s (fst hp) hsr hrp , hsq ,
            Target.below-trans u (principal r) (principal s) (fst hup)
              (principal-monotone s r (fst hsr , fst (snd hsr)) (fst hrp , fst (snd hrp)) (snd (snd hsr))) hru })
          (compatible-from-below r q (principal r) (fst hrp , fst (snd hrp)) hq
            (Target.below-refl (principal r) (principal-member r) (snd (principal-positive r (fst hrp , fst (snd hrp)))))
            (Target.below-trans (principal q) u (principal r) (principal-member q) hru huq)) })
        (refine p u hp hup)

    module Push (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic P T w U) where

      private
        module G = Generic generic using ( directed; inhabited; meets; proper; upward )
        module Pick = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 P T w given Sets.hasSeparation U generic using ( generic-pick )

        liftedFormula : S → Formula S 1
        liftedFormula D = ∃̇ ((var zero ∈̇ con B) ∧̇ ((var zero ∈̇ con D) ∧̇ (var (suc zero) ∈̇ var zero)))

        lifted : S → S
        lifted D = ℩ (Sets.hasSeparation P (liftedFormula D))

        lifted-dense : (D : S) → ⟨ GlobalDense B R z D ⟩♯ → ⟨ GlobalDense P T w (lifted D) ⟩♯
        lifted-dense D dense p hp = rec¬¬ (∃̄[ q ∶ S ] Below P T w q p ∧̃ (q ∈ˢ lifted D))
          (λ { (u , hu , hD) → map¬¬ (λ { (q , hqp , hqu) → q , hqp ,
            subst ⟨_⟩♯ (sym (℩-spec (Sets.hasSeparation P (liftedFormula D)) q)) (fst hqp ,
              ∣ u , fst hu , hD , below-member q u (fst hqp , fst (snd hqp)) hqu ∣¬¬) }) (refine p u hp hu) })
          (dense (principal p) (principal-positive p hp))

        down : (u : S) → ⟨ u ∈ˢ B ⟩♯ → (p r : S) → ⟨ U p ⟩♯ → ⟨ Below P T w r p ⟩♯ → ⟨ p ∈ˢ u ⟩♯ → ⟨ r ∈ˢ u ⟩♯
        down u hu p r hp = fst (Completion.Algebra.regular (u , hu)) p r (fst (G.proper p hp))

        directed : (u v : S) → ⟨ forward U u ⟩♯ → ⟨ forward U v ⟩♯
          → ⟨ ∃̄[ r ∶ S ] forward U r ∧̃ (Below B R z r u ∧̃ Below B R z r v) ⟩♯
        directed u v (hu , l) (hv , k) = rec¬¬ goal (λ { (p , hp , hpu) → rec¬¬ goal (λ { (q , hq , hqv) →
            map¬¬ (λ { (r , hr , hrp , hrq) → principal r , (principal-member r , ∣ r , hr , Completion.principal-self r (G.proper r hr) ∣¬¬) ,
              member-below r u (G.proper r hr) hu (down u hu p r hp hrp hpu) ,
              member-below r v (G.proper r hr) hv (down v hv q r hq hrq hqv) }) (G.directed p q hp hq) }) k }) l
          where
          goal : Ω♯ (ℓ-suc ℓ)
          goal = ∃̄[ r ∶ S ] forward U r ∧̃ (Below B R z r u ∧̃ Below B R z r v)

      recover : (p : S) → ⟨ Positive P w p ⟩♯ → ⟨ forward U (principal p) ⟩♯ → ⟨ U p ⟩♯
      recover p hp (_ , t) = rec¬¬ (U p) (λ { (q , hq , m) → rec¬¬ (U p) (λ { (r , hr , hrp) → G.upward r p hr hp (snd (snd hrp)) })
        (Pick.generic-pick (λ r → Below P T w r p) (cone p) q hq
          (Classical.regularize-dense (λ r → Below P T w r p) q (snd (subst ⟨_⟩♯ (Completion.principal-reading p q) m)))) }) t

      image-filter : Filter B R z (forward U)
      image-filter = record
        { inhabited = map¬¬ (λ { (p , hp) → principal p , principal-member p , ∣ p , hp , Completion.principal-self p (G.proper p hp) ∣¬¬ }) G.inhabited
        ; proper = forward-positive U
        ; upward = λ { u v (_ , t) hv b → fst hv , map¬¬ (λ { (p , hp , m) → p , hp , snd (snd (subst ⟨_⟩♯ (reading u v) b)) p m }) t }
        ; directed = directed
        }

      pushed : Generic B R z (forward U)
      pushed = record { filter = image-filter ; meets = λ D dense → rec¬¬ (∃̄[ u ∶ S ] forward U u ∧̃ (u ∈ˢ D))
        (λ { (p , hp , m) → map¬¬ (λ { (u , hu , hD , hpu) → u , (hu , ∣ p , hp , hpu ∣¬¬) , hD })
          (snd (subst ⟨_⟩♯ (℩-spec (Sets.hasSeparation P (liftedFormula D)) p) m)) }) (G.meets (lifted D) (lifted-dense D dense)) }

    private
      Witness : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
      Witness D u = ∃̄[ p ∶ S ] Positive P w p ∧̃ (((p ∷ u ∷ []) ⊨ Completion.graphFormula) ∧̃ D p)

      witnessed : (D : S → Ω♯ (ℓ-suc ℓ)) → Defined D → Defined (Witness D)
      witnessed D h = record
        { formula = ∃̇ (((var zero ∈̇ con P) ∧̇ ((var zero ≐ con w) ⇒̇ ⊥̇)) ∧̇ (Completion.graphFormula ∧̇ instantiate focus (Defined.formula h)))
        ; forward = λ u → map¬¬ λ { (p , hp , g , x) → p , hp , g , Defined.forward h p (subst ⟨_⟩♯ (inst p u) x) }
        ; backward = λ u → map¬¬ λ { (p , hp , g , x) → p , hp , g , subst ⟨_⟩♯ (sym (inst p u)) (Defined.backward h p x) }
        }
        where
        focus : Fin 1 → Term S 2
        focus zero = var zero
        inst : (p u : S) → ((p ∷ u ∷ []) ⊨ instantiate focus (Defined.formula h)) ≡ ((p ∷ []) ⊨ Defined.formula h)
        inst p u = instantiate-reading focus (Defined.formula h) (p ∷ u ∷ []) (p ∷ []) λ { zero → refl }

    module Pull (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

      private
        module G = Generic generic using ( directed; inhabited; proper; upward )
        module Pick = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order Sets.hasSeparation U generic using ( generic-pick )

        Reach : (S → Ω♯ (ℓ-suc ℓ)) → S → Ω♯ (ℓ-suc ℓ)
        Reach D v = ∃̄[ p ∶ S ] Positive P w p ∧̃ (Below B R z (principal p) v ∧̃ D p)

        pick : (D : S → Ω♯ (ℓ-suc ℓ)) → Defined D → (u : S) → ⟨ U u ⟩♯
          → ((v : S) → ⟨ Below B R z v u ⟩♯ → ⟨ Reach D v ⟩♯) → ⟨ Truth (backward U) D ⟩♯
        pick D h u hu dense = rec¬¬ (Truth (backward U) D) (λ { (v , hv , x) → map¬¬ (λ { (p , hp , g , d) →
            p , (hp , subst (λ s → ⟨ U s ⟩♯) (Completion.principal-only p v g) hv) , d }) x })
          (Pick.generic-pick (Witness D) (witnessed D h) u hu λ v hv →
            map¬¬ (λ { (p , hp , b , d) → principal p , b , ∣ p , hp , Completion.principal-total p , d ∣¬¬ }) (dense v hv))

        raise : (D : S → Ω♯ (ℓ-suc ℓ)) → Defined D → ((p : S) → ⟨ Positive P w p ⟩♯ → ⟨ ∃̄[ q ∶ S ] Below P T w q p ∧̃ D q ⟩♯)
          → ⟨ Truth (backward U) D ⟩♯
        raise D h dense = rec¬¬ (Truth (backward U) D) (λ { (u , hu) → pick D h u hu λ v hv → rec¬¬ (Reach D v)
          (λ { (p , hp , b) → map¬¬ (λ { (q , hq , d) → q , (fst hq , fst (snd hq)) , Target.below-trans v (principal p) (principal q) (fst hv)
              (principal-monotone q p (fst hq , fst (snd hq)) hp (snd (snd hq))) b , d }) (dense p hp) })
          (principal-dense v (fst hv , fst (snd hv))) }) G.inhabited

        common : (p q : S) → Defined (λ r → Below P T w r p ∧̃ Below P T w r q)
        common p q = from-reading _ (Completion.principalFormula p ∧̇ Completion.principalFormula q) λ r → Ω♯≡ (λ h → h) (λ h → h)

      local : (u : S) → ⟨ U u ⟩♯ → ⟨ Truth (backward U) (λ p → p ∈ˢ u) ⟩♯
      local u hu = pick (λ p → p ∈ˢ u) (from-reading _ (var zero ∈̇ con u) λ _ → refl) u hu λ v hv →
        map¬¬ (λ { (p , hp , b) → p , hp , b , below-member p u hp (Target.below-trans u v (principal p) (fst (G.proper u hu)) b hv) })
          (principal-dense v (fst hv , fst (snd hv)))

      preimage-filter : Filter P T w (backward U)
      preimage-filter = record
        { inhabited = map¬¬ (λ { (p , h , _) → p , h }) (raise (Positive P w) (from-reading _ (positiveFormula P w) (positiveFormula-reading P w))
            λ p hp → ∣ p , Source.below-refl p (fst hp) (snd hp) , hp ∣¬¬)
        ; proper = λ p → fst
        ; upward = λ { p q (hp , a) hq e → hq , G.upward (principal p) (principal q) a (principal-positive q hq) (snd (snd (principal-monotone p q hp hq e))) }
        ; directed = λ { p q (hp , a) (hq , b) → rec¬¬ (Truth (backward U) (λ r → Below P T w r p ∧̃ Below P T w r q))
            (λ { (u , hu , hup , huq) → pick _ (common p q) u hu λ v hv → map¬¬ (λ { (r , hrp , hrq , hrv) → r , (fst hrp , fst (snd hrp)) , hrv , hrp , hrq })
              (refine-two p q v hp hq (Target.below-trans (principal p) u v (principal-member p) hv hup)
                (Target.below-trans (principal q) u v (principal-member q) hv huq)) }) (G.directed (principal p) (principal q) a b) }
        }

      pulled : Generic P T w (backward U)
      pulled = record { filter = preimage-filter ; meets = λ D → raise (λ p → p ∈ˢ D) (from-reading _ (var zero ∈̇ con D) λ _ → refl) }

    pushPoint : (U : S → Ω♯ (ℓ-suc ℓ)) → Generic P T w U → TargetPoint.Point
    pushPoint U generic = TargetPoint.mkPoint (forward U) (Push.image-filter U generic)
      (TargetPoint.FromGeneric.meets Sets.hasSeparation (forward U) (Push.pushed U generic))

    pullPoint : (U : S → Ω♯ (ℓ-suc ℓ)) → Generic B R z U → SourcePoint.Point
    pullPoint U generic = SourcePoint.mkPoint (backward U) (Pull.preimage-filter U generic)
      (SourcePoint.FromGeneric.meets Sets.hasSeparation (backward U) (Pull.pulled U generic))

    abstract
      source-roundtrip : (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic P T w U) → backward (forward U) ≡ U
      source-roundtrip U generic = funExt λ p → Ω♯≡ (λ { (hp , a) → Push.recover U generic p hp a })
        λ a → Generic.proper generic p a , principal-member p , ∣ p , a , Completion.principal-self p (Generic.proper generic p a) ∣¬¬

      target-roundtrip : (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) → forward (backward U) ≡ U
      target-roundtrip U generic = funExt λ u → Ω♯≡
        (λ { (hu , t) → rec¬¬ (U u) (λ { (p , (hp , a) , m) → Generic.upward generic (principal p) u a
          (forward-positive (backward U) u (hu , t)) (snd (snd (member-below p u hp hu m))) }) t })
        λ a → fst (Generic.proper generic u a) , Pull.local U generic u a

    module WithConstants {κ} (K : Type κ) (ν : K → Forcing.Logic.ValidName 𝒮 P) where

      private module Values = Forcing.Values.Ground.AtOrder 𝒮 Sets.hasSeparation P T w given K ν using ( module RegularOpen; module Logic )
      module Ground = Values.RegularOpen Sets.extensional Sets.hasPower using ( value; module WithTruth )
      private module Agreement = Ground.WithTruth equality-reflects equality-realizes Sets.hasPair Sets.hasUnion using ( ⟦_⟧ᴾ; module Compiled; forcing-member )
      open Ground public using ( value )
      open Agreement public using ( ⟦_⟧ᴾ; module Compiled )

      module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic P T w U) where

        private
          member : ∀ {n} (φ : Formula K n) (ρ : Env ν n) (p : S) → ⟨ U p ⟩♯ → Compiled.Forces φ (Values.Logic.vec ρ) p ≡ (p ∈ˢ fst (value ⟦ φ ⟧ᴾ ρ))
          member φ ρ p hp = Agreement.forcing-member φ ρ (p , Generic.proper generic p hp)

          into : ∀ {n} (φ : Formula K n) (ρ : Env ν n) → ⟨ Truth U (Compiled.Forces φ (Values.Logic.vec ρ)) ⟩♯ → ⟨ forward U (fst (value ⟦ φ ⟧ᴾ ρ)) ⟩♯
          into φ ρ t = snd (value ⟦ φ ⟧ᴾ ρ) , map¬¬ (λ { (p , hp , f) → p , hp , subst ⟨_⟩♯ (member φ ρ p hp) f }) t

          out : ∀ {n} (φ : Formula K n) (ρ : Env ν n) → ⟨ forward U (fst (value ⟦ φ ⟧ᴾ ρ)) ⟩♯ → ⟨ Truth U (Compiled.Forces φ (Values.Logic.vec ρ)) ⟩♯
          out φ ρ (_ , t) = map¬¬ (λ { (p , hp , m) → p , hp , subst ⟨_⟩♯ (sym (member φ ρ p hp)) m }) t

        generic-value : ∀ {n} (φ : Formula K n) (ρ : Env ν n) → Truth U (Compiled.Forces φ (Values.Logic.vec ρ)) ≡ forward U (fst (value ⟦ φ ⟧ᴾ ρ))
        generic-value φ ρ = Ω♯≡ (into φ ρ) (out φ ρ)
