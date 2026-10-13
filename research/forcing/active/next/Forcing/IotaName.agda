{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.IotaName {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯≡ )
open import Base.InternalClassical using ( Unique )
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import FOL.Manipulation.Renaming using ( renameFo ) renaming ( module Sat to Renaming )
open import Forcing.Extraction 𝒮 using ( DefinableDescription; rec≡ )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; instantiate; instantiate-reading; Fits )
open import Forcing.Names 𝒮 using ( Name; Support; SupportEntry; nameAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinalAt; ordinal-transitive; module WithConstants )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Geology.ClosurePoint 𝒮 using ( VStage; vstageAt; vstage-reading )
import FOL.Semantics
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryNaturals
import Forcing.GroundHierarchy
import Forcing.FormulaCode
import Forcing.NameConstruction
import Forcing.Point
import Forcing.Extraction
import Forcing.Truth
import Forcing.GenericQuotient
import Forcing.GenericExtensionality
import Geology.ClosurePoint
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[∶]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬ )

open ZFStructure 𝒮 using ( S; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )
open WithConstants S id using ( ordinal-reading )

private
  top : ∀ {n} → Fin 1 → Fin (suc n)
  top zero = zero

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion; hasPower; hasCollection; hasFoundation )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; successor-ordinal; trichotomy )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor; successor-spec; successor-unique )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module Points = Geology.ClosurePoint.FromZFC 𝒮 model describes using ( rank-stage; vstage-unique )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( comprehend; entry-reading; name-comprehension )
  private module Truths = Forcing.Truth.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtMeets )
  private module Extensionalities = Forcing.GenericExtensionality.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtGeneric )

  vstage-transitive : (β v : S) → ⟨ Ordinal β ⟩♯ → ⟨ VStage β v ⟩♯ → ⟨ Transitive v ⟩♯
  vstage-transitive β v oβ = rec¬¬ (Transitive v) λ { (D , rest) → rec¬¬ (Transitive v)
    (λ { (G , succ , stages , ev) → Hierarchy.OnOrdinal.AtStages.transitive D
      (subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β oβ))
      G stages β v ev }) rest }

  entry-in : (v a b t : S) → ⟨ Transitive v ⟩♯ → ⟨ t ∈ˢ v ⟩♯ → ⟨ Entry a b t ⟩♯ → ⟨ a ∈ˢ v ⟩♯
  entry-in v a b t tr ht = rec¬¬ (a ∈ˢ v) λ { (q , hq , pair) → rec¬¬ (a ∈ˢ v)
    (λ { (w , hw , single) → tr w (tr q (tr t ht q hq) w hw) a (fst single) }) (fst pair) }

  module AtGeneric (B R z : S) (order : ConditionOrder B R z) (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Quotient = Forcing.GenericQuotient.WithOperations.AtFilter 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower B R z order U (Generic.filter generic) using ( ValidName; Carrier; value; membership; structure; value-equality; representative; NameEquality; Sat; Rel; rel-lookup; module WithIota )
    open Quotient public using ( ValidName; Carrier; structure )
    open Quotient using ( value; membership; value-equality; representative; NameEquality; Sat; Rel; rel-lookup )
    private module Extension = Truths.AtMeets B R z order U (Generic.filter generic) (Forcing.Point.AtOrder.FromGeneric.meets 𝒮 B R z order Sets.hasSeparation U generic) using ( module WithConstants )
    private module Exts = Extensionalities.AtGeneric B R z order U generic using ( value-entry-reading; extensional )
    private module Model = FOL.Semantics structure (stableTruth _) using ( module At )
    open Generic generic using ( proper )
    open ZFStructure structure using () renaming ( _≈ˢ_ to _≈ᶜ_ )

    private
      frameAt : ∀ {n} → Fin n → Fin n → Fin 5 → Term S n
      frameAt p a zero = var p
      frameAt p a (suc zero) = con z
      frameAt p a (suc (suc zero)) = con R
      frameAt p a (suc (suc (suc zero))) = con B
      frameAt p a (suc (suc (suc (suc zero)))) = var a

      frame-fits : ∀ {n} (p a : Fin n) (γ : Vec S n) → Fits (frameAt p a) γ (lookup p γ ∷ z ∷ R ∷ B ∷ lookup a γ ∷ [])
      frame-fits p a γ zero = refl
      frame-fits p a γ (suc zero) = refl
      frame-fits p a γ (suc (suc zero)) = refl
      frame-fits p a γ (suc (suc (suc zero))) = refl
      frame-fits p a γ (suc (suc (suc (suc zero)))) = refl

      nameSub : ∀ {n} → Fin n → Fin 2 → Term S n
      nameSub t zero = con B
      nameSub t (suc zero) = var t

      named : ∀ {n} → Fin n → Formula S n
      named t = instantiate (nameSub t) (nameAt zero (suc zero))

      named-reading : ∀ {n} (t : Fin n) (γ : Vec S n) → (γ ⊨ named t) ≡ Name B (lookup t γ)
      named-reading t γ = instantiate-reading (nameSub t) (nameAt zero (suc zero)) γ (B ∷ lookup t γ ∷ []) λ { zero → refl ; (suc zero) → refl }

    Sol : ∀ {k} → Formula (Fin k) 1 → (Fin k → Carrier) → Carrier → Ω♯ (ℓ-suc ℓ)
    Sol {k} ψ c x = Model.At._⊨_ (Fin k) c (x ∷ []) ψ

    Θ : ∀ {k} → Formula (Fin k) 1 → (Fin k → Carrier) → Carrier → Ω♯ (ℓ-suc ℓ)
    Θ ψ c w = ∃̄[ x ∶ Carrier ] (Sol ψ c x ∧̃ (∀̃[ y ∶ Carrier ] Sol ψ c y ⇒̃ (y ≈ᶜ x))) ∧̃ membership w x

    θ : ∀ {k} → Formula (Fin k) 1 → Formula (Fin k) 1
    θ ψ = ∃̇ ((renameFo top ψ ∧̇ ∀̇ (renameFo top ψ ⇒̇ (var zero ≐ var (suc zero)))) ∧̇ (var (suc zero) ∈̇ var zero))

    θ-reading : ∀ {k} (ψ : Formula (Fin k) 1) (c : Fin k → Carrier) (w : Carrier) → Model.At._⊨_ (Fin k) c (w ∷ []) (θ ψ) ≡ Θ ψ c w
    θ-reading {k} ψ c w = cong₂ (λ (A : Carrier → Ω♯ (ℓ-suc ℓ)) (C : Carrier → Carrier → Ω♯ (ℓ-suc ℓ))
        → ∃̄[ x ∶ Carrier ] (A x ∧̃ (∀̃[ y ∶ Carrier ] C x y ⇒̃ (y ≈ᶜ x))) ∧̃ membership w x)
      (funExt λ x → ren x (w ∷ [])) (funExt λ x → funExt λ y → ren y (x ∷ w ∷ []))
      where
      ren : ∀ {n} (x : Carrier) (γ : Vec Carrier n) → Model.At._⊨_ (Fin k) c (x ∷ γ) (renameFo top ψ) ≡ Sol ψ c x
      ren x γ = Renaming.⊨-rename structure (stableTruth _) c top ψ (x ∷ γ) (x ∷ []) λ { zero → refl }

    module Iota {k} (ψ : Formula (Fin k) 1) (ν : Vec ValidName k) where

      private
        module Compiled = Forcing.FormulaCode.Parameters.WithConstants 𝒮 B R z (Fin k) (λ i → fst (lookup i ν)) using ( Forces; forceCode; code-reading )
        module Named = Extension.WithConstants (Fin k) (λ i → lookup i ν) using ( canonical-truth )
        open Compiled using ( Forces )

        c : Fin k → Carrier
        c i = value (lookup i ν)

      opaque
        forceAt : ∀ {n} → Formula (Fin k) 1 → Fin n → Fin n → Formula S n
        forceAt φ p a = instantiate (frameAt p a) (Compiled.forceCode φ)

      opaque
        unfolding forceAt
        force-reading : ∀ {n} (φ : Formula (Fin k) 1) (p a : Fin n) (γ : Vec S n)
                      → (γ ⊨ forceAt φ p a) ≡ Forces φ (lookup a γ ∷ []) (lookup p γ)
        force-reading φ p a γ = instantiate-reading (frameAt p a) (Compiled.forceCode φ) γ _ (frame-fits p a γ)
          ∙ Compiled.code-reading φ (lookup a γ ∷ []) (lookup p γ)

      private
        Wit : S → S → Ω♯ (ℓ-suc ℓ)
        Wit r y = Name B y ∧̃ Forces ψ (y ∷ []) r

        wit : ∀ {n} → Fin n → Fin n → Formula S n
        wit r y = named y ∧̇ forceAt ψ r y

        wit-reading : ∀ {n} (r y : Fin n) (γ : Vec S n) → (γ ⊨ wit r y) ≡ Wit (lookup r γ) (lookup y γ)
        wit-reading r y γ = cong₂ _∧̃_ (named-reading y γ) (force-reading ψ r y γ)

        domainFormula : Formula S 1
        domainFormula = ∃̇ wit (suc zero) zero

        Dom : S
        Dom = ℩ (Sets.hasSeparation B domainFormula)

        Cov : S → Ω♯ (ℓ-suc ℓ)
        Cov v = ∀̃[ r ∶ S ] (r ∈ˢ Dom) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ v) ∧̃ Wit r y)

        cov : ∀ {n} → Fin n → Formula S n
        cov u = ∀̇∈ (con Dom) (∃̇∈ (var (suc u)) (wit (suc zero) zero))

        cov-reading : ∀ {n} (u : Fin n) (γ : Vec S n) → (γ ⊨ cov u) ≡ Cov (lookup u γ)
        cov-reading u γ = cong (λ (P : S → S → Ω♯ (ℓ-suc ℓ)) → ∀̃[ r ∶ S ] (r ∈ˢ Dom) ⇒̃ (∃̄[ y ∶ S ] (y ∈ˢ lookup u γ) ∧̃ P r y))
          (funExt λ r → funExt λ y → wit-reading (suc zero) zero (y ∷ r ∷ γ))

        Good : S → Ω♯ (ℓ-suc ℓ)
        Good β = ∃̄[ v ∶ S ] VStage β v ∧̃ Cov v

        goodAt : ∀ {n} → Fin n → Formula S n
        goodAt β = ∃̇ (vstageAt (suc β) zero ∧̇ cov zero)

        good-reading : ∀ {n} (β : Fin n) (γ : Vec S n) → (γ ⊨ goodAt β) ≡ Good (lookup β γ)
        good-reading β γ = cong (λ (P : S → Ω♯ (ℓ-suc ℓ)) → ∃̄[ v ∶ S ] P v)
          (funExt λ v → cong₂ _∧̃_ (vstage-reading (suc β) zero (v ∷ γ)) (cov-reading zero (v ∷ γ)))

        LeastStage : S → Ω♯ (ℓ-suc ℓ)
        LeastStage v = ∃̄[ m ∶ S ] Ordinal m ∧̃ ((VStage m v ∧̃ Cov v) ∧̃ (∀̃[ β ∶ S ] (β ∈ˢ m) ⇒̃ (Good β ⇒̃ ⊥̃)))

        leastFormula : Formula S 1
        leastFormula = ∃̇ (ordinalAt zero ∧̇ ((vstageAt zero (suc zero) ∧̇ cov (suc zero)) ∧̇ ∀̇∈ (var zero) (goodAt zero ⇒̇ ⊥̇)))

        least-reading : (v : S) → ((v ∷ []) ⊨ leastFormula) ≡ LeastStage v
        least-reading v = cong (λ (P : S → Ω♯ (ℓ-suc ℓ)) → ∃̄[ m ∶ S ] P m) (funExt λ m →
          cong₂ _∧̃_ (ordinal-reading zero (m ∷ v ∷ []))
            (cong₂ _∧̃_ (cong₂ _∧̃_ (vstage-reading zero (suc zero) (m ∷ v ∷ [])) (cov-reading (suc zero) (m ∷ v ∷ [])))
              (cong (λ (G : S → Ω♯ (ℓ-suc ℓ)) → ∀̃[ β ∶ S ] (β ∈ˢ m) ⇒̃ (G β ⇒̃ ⊥̃))
                (funExt λ β → good-reading zero (β ∷ m ∷ v ∷ [])))))

        good-exists : ⟨ ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ Good ρ ⟩♯
        good-exists = bind¬¬ (Sets.hasCollection Dom (wit (suc zero) zero)
            (λ r hr → snd (subst ⟨_⟩♯ (℩-spec (Sets.hasSeparation B domainFormula) r) hr)))
          λ { (C , collects) → map¬¬ (λ { (ρ , oρ , rest) → ρ , oρ , map¬¬ (λ { (v , sv , sub) → v , sv ,
            λ r hr → map¬¬ (λ { (y , hy , w) → y , sub y hy , subst ⟨_⟩♯ (wit-reading (suc zero) zero (y ∷ r ∷ [])) w })
              (collects r hr) }) rest }) (Points.rank-stage C) }

        least-exists : ⟨ ∃̄[ v ∶ S ] LeastStage v ⟩♯
        least-exists = bind¬¬ good-exists λ { (ρ , oρ , gρ) → let
            Λ = Naturals.successor ρ
            oΛ = Ordinals.successor-ordinal ρ oρ
            X = ℩ (Sets.hasSeparation Λ (goodAt zero))
            into : (β : S) → ⟨ β ∈ˢ Λ ⟩♯ → ⟨ Good β ⟩♯ → ⟨ β ∈ˢ X ⟩♯
            into β hβ gβ = subst ⟨_⟩♯ (sym (℩-spec (Sets.hasSeparation Λ (goodAt zero)) β))
              (hβ , subst ⟨_⟩♯ (sym (good-reading zero (β ∷ []))) gβ)
          in bind¬¬ (Sets.hasFoundation X ∣ ρ , into ρ (subst ⟨_⟩♯ (sym (Naturals.successor-spec ρ ρ))
              ∣ inr (equality-realizes ρ ρ refl) ∣¬¬) gρ ∣¬¬)
            λ { (m , hm , minimal) → let
                out = subst ⟨_⟩♯ (℩-spec (Sets.hasSeparation Λ (goodAt zero)) m) hm
                mΛ = fst out
              in map¬¬ (λ { (v , sv , cv) → v , ∣ m , Ordinals.member-ordinal Λ m oΛ mΛ , (sv , cv) ,
                  (λ β hβ gβ → minimal β (into β (ordinal-transitive Λ oΛ m mΛ β hβ) gβ) hβ) ∣¬¬ })
                (subst ⟨_⟩♯ (good-reading zero (m ∷ [])) (snd out)) } }

        least-unique : (v v′ : S) → ⟨ LeastStage v ⟩♯ → ⟨ LeastStage v′ ⟩♯ → v ≡ v′
        least-unique v v′ h h′ = rec≡ equality-reflects equality-realizes (λ { (m , om , (sv , cv) , mm) →
          rec≡ equality-reflects equality-realizes (λ { (m′ , om′ , (sv′ , cv′) , mm′) →
            rec≡ equality-reflects equality-realizes
              (λ { (inl e) → Points.vstage-unique m v v′ om sv (subst (λ w → ⟨ VStage w v′ ⟩♯) (sym (equality-reflects m m′ e)) sv′)
                 ; (inr r) → rec≡ equality-reflects equality-realizes
                   (λ { (inl less) → ⊥*-rec (mm′ m less ∣ v , sv , cv ∣¬¬)
                      ; (inr more) → ⊥*-rec (mm m′ more ∣ v′ , sv′ , cv′ ∣¬¬) }) r })
              (Ordinals.trichotomy m m′ om om′) }) h′ }) h

      opaque
        stage : Σ[ v ∶ S ] ⟨ LeastStage v ⟩♯
        stage = fst found , subst ⟨_⟩♯ (least-reading (fst found)) (snd found)
          where
          found : Σ[ v ∶ S ] ⟨ (v ∷ []) ⊨ leastFormula ⟩♯
          found = describes leastFormula
            (λ v v′ h h′ → least-unique v v′ (subst ⟨_⟩♯ (least-reading v) h) (subst ⟨_⟩♯ (least-reading v′) h′))
            (map¬¬ (λ (w : Σ[ v ∶ S ] ⟨ LeastStage v ⟩♯) → fst w , subst ⟨_⟩♯ (sym (least-reading (fst w))) (snd w)) least-exists)

      private
        top-stage : S
        top-stage = fst stage

        stage-cov : ⟨ Cov top-stage ⟩♯
        stage-cov = rec¬¬ (Cov top-stage) (λ { (m , om , (sv , cv) , _) → cv }) (snd stage)

        stage-transitive : ⟨ Transitive top-stage ⟩♯
        stage-transitive = rec¬¬ (Transitive top-stage) (λ { (m , om , (sv , cv) , _) → vstage-transitive m top-stage om sv }) (snd stage)

        W : S
        W = ℩ (Sets.hasSeparation top-stage (named zero))

        W-spec : (t : S) → (t ∈ˢ W) ≡ ((t ∈ˢ top-stage) ∧̃ Name B t)
        W-spec t = ℩-spec (Sets.hasSeparation top-stage (named zero)) t ∙ cong ((t ∈ˢ top-stage) ∧̃_) (named-reading zero (t ∷ []))

        support : ⟨ Support B W ⟩♯
        support t ht q hq = rec¬¬ (SupportEntry B W q) (λ { (A , tA , sA) → map¬¬ (λ { (a , rest) → a , map¬¬
            (λ { (b , pair , aA , bB) → b , pair , subst ⟨_⟩♯ (sym (W-spec a))
              (entry-in top-stage a b t stage-transitive (fst inW) ∣ q , hq , pair ∣¬¬ , ∣ A , aA , sA ∣¬¬) , bB }) rest })
            (sA t tA q hq) }) (snd inW)
          where inW = subst ⟨_⟩♯ (W-spec t) ht

      private
        entry-E : (a p : S) → Entry a p (Construction.comprehend W B (forceAt (θ ψ) zero (suc zero))) ≡ ((a ∈ˢ W) ∧̃ ((p ∈ˢ B) ∧̃ Forces (θ ψ) (a ∷ []) p))
        entry-E a p = Construction.entry-reading W B (forceAt (θ ψ) zero (suc zero)) a p
          ∙ λ i → (a ∈ˢ W) ∧̃ ((p ∈ˢ B) ∧̃ force-reading (θ ψ) zero (suc zero) (p ∷ a ∷ []) i)

      E : ValidName
      E = Construction.comprehend W B (forceAt (θ ψ) zero (suc zero)) , Construction.name-comprehension W B (forceAt (θ ψ) zero (suc zero)) support

      private
        Covered : Carrier → Type (ℓ-suc ℓ)
        Covered w = Σ[ d ∶ ValidName ] ⟨ fst d ∈ˢ W ⟩♯ × (value d ≡ w)

        cover : (x : Carrier) → ⟨ Sol ψ c x ⟩♯ → ((y : Carrier) → ⟨ Sol ψ c y ⟩♯ → y ≡ x)
              → (w : Carrier) → ⟨ membership w x ⟩♯ → ⟨ ¬¬♯ (Covered w) ⟩♯
        cover x sx ux w m = bind¬¬ (representative x) λ { (y₀ , e₀) →
          bind¬¬ (subst ⟨_⟩♯ (sym (Named.canonical-truth ψ (y₀ ∷ []))) (subst (λ v → ⟨ Sol ψ c v ⟩♯) (sym e₀) sx)) λ { (r , ur , fr) →
          bind¬¬ (stage-cov r (subst ⟨_⟩♯ (sym (℩-spec (Sets.hasSeparation B domainFormula) r))
              (fst (proper r ur) , ∣ fst y₀ , subst ⟨_⟩♯ (sym (wit-reading (suc zero) zero (fst y₀ ∷ r ∷ []))) (snd y₀ , fr) ∣¬¬))) λ { (y , hy , ny , fy) →
          bind¬¬ (subst ⟨_⟩♯ (Exts.value-entry-reading (y , ny) w)
              (subst (λ v → ⟨ membership w v ⟩♯) (sym (ux (value (y , ny))
                (subst ⟨_⟩♯ (Named.canonical-truth ψ ((y , ny) ∷ [])) ∣ r , ur , fy ∣¬¬))) m)) λ { (d , rest) →
          map¬¬ (λ { (b , entry , ub , ed) → d , subst ⟨_⟩♯ (sym (W-spec (fst d)))
              (entry-in top-stage (fst d) b y stage-transitive hy entry , snd d) , ed }) rest } } } }

      membership-E : (w : Carrier) → membership w (value E) ≡ Θ ψ c w
      membership-E w = Ω♯≡ forward backward
        where
        forward : ⟨ membership w (value E) ⟩♯ → ⟨ Θ ψ c w ⟩♯
        forward h = rec¬¬ (Θ ψ c w) (λ { (d , rest) → rec¬¬ (Θ ψ c w) (λ { (b , entry , ub , ed) →
            subst (λ v → ⟨ Θ ψ c v ⟩♯) ed (subst ⟨_⟩♯ (θ-reading ψ c (value d))
              (subst ⟨_⟩♯ (Named.canonical-truth (θ ψ) (d ∷ [])) ∣ b , ub , snd (snd (subst ⟨_⟩♯ (entry-E (fst d) b) entry)) ∣¬¬)) }) rest })
          (subst ⟨_⟩♯ (Exts.value-entry-reading E w) h)
        backward : ⟨ Θ ψ c w ⟩♯ → ⟨ membership w (value E) ⟩♯
        backward t = rec¬¬ (membership w (value E)) (λ { (x , (sx , ux) , m) → rec¬¬ (membership w (value E))
            (λ { (d , dW , ed) → rec¬¬ (membership w (value E))
              (λ { (p , up , fp) → subst ⟨_⟩♯ (sym (Exts.value-entry-reading E w))
                ∣ d , ∣ p , subst ⟨_⟩♯ (sym (entry-E (fst d) p)) (dW , fst (proper p up) , fp) , up , ed ∣¬¬ ∣¬¬ })
              (subst ⟨_⟩♯ (sym (Named.canonical-truth (θ ψ) (d ∷ [])))
                (subst ⟨_⟩♯ (sym (θ-reading ψ c (value d))) (subst (λ v → ⟨ Θ ψ c v ⟩♯) (sym ed) t))) })
            (cover x sx ux w m) }) t

    ι-name : ∀ {k} → Formula (Fin k) 1 → Vec ValidName k → ValidName
    ι-name ψ ν = Iota.E ψ ν

    ι-resp : ∀ {k} (ψ : Formula (Fin k) 1) (ν ν′ : Vec ValidName k) → Rel ν ν′
           → ⟨ NameEquality (ι-name ψ ν) (ι-name ψ ν′) ⟩♯
    ι-resp ψ ν ν′ r = subst ⟨_⟩♯ (value-equality (ι-name ψ ν) (ι-name ψ ν′)) (Exts.extensional _ _ λ w →
      Iota.membership-E ψ ν w ∙ cong (λ c → Θ ψ c w) (funExt same) ∙ sym (Iota.membership-E ψ ν′ w))
      where
      same : (i : Fin _) → value (lookup i ν) ≡ value (lookup i ν′)
      same i = subst ⟨_⟩♯ (sym (value-equality (lookup i ν) (lookup i ν′))) (rel-lookup ν ν′ r i)

    ι-spec : ∀ {k} (ψ : Formula (Fin k) 1) (ν : Vec ValidName k) → Unique (Sat ψ ν)
           → ⟨ ¬¬♯ (Σ[ x ∶ Carrier ] ⟨ Sat ψ ν x ⟩♯) ⟩♯ → ⟨ Sat ψ ν (value (ι-name ψ ν)) ⟩♯
    ι-spec ψ ν u = rec¬¬ (Sat ψ ν (value (ι-name ψ ν))) λ { (x , sx) →
      subst (λ v → ⟨ Sat ψ ν v ⟩♯) (sym (equal x sx)) sx }
      where
      equal : (x : Carrier) → ⟨ Sat ψ ν x ⟩♯ → value (ι-name ψ ν) ≡ x
      equal x sx = Exts.extensional _ x λ w → Iota.membership-E ψ ν w ∙ Ω♯≡
        (rec¬¬ (membership w x) λ { (x′ , (sx′ , _) , m) → subst (λ v → ⟨ membership w v ⟩♯) (u x′ x sx′ sx) m })
        (λ m → ∣ x , (sx , λ y sy → u y x sy sx) , m ∣¬¬)

    definable : Forcing.Extraction.DefinableDescription structure
    definable = Quotient.WithIota.definable ι-name ι-resp ι-spec
