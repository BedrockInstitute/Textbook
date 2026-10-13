{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.ClosurePoint {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; instantiate; instantiate-reading )
open import Forcing.Infinity 𝒮 using ( Successor; successorAt; successor-reading )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive; ordinalAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Domain; Compatible; Operator )
open import Geology.SimultaneousCover 𝒮 using ( Covered; coveredAt )
open import Geology.GroundCoding 𝒮 using ( CodingClosed )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RecursionSyntax 𝒮 using ( Graph; Coverage; graphAt; graph-reading )
open import Forcing.OrderTypeSyntax 𝒮 using ( coverageAt )
open import Forcing.GroundHierarchy 𝒮 using ( CumulativeStep; cumulativeStep; Layer )
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.BoundedInduction
import Forcing.BoundedRecursion
import Forcing.AxiomSyntax
import Forcing.OrdinaryHartogs
import Forcing.GraphOperations
import Forcing.SetFunctions
import Forcing.OrdinaryInduction
import Forcing.OrdinalRanks
import Forcing.OrdinalSubsetCases
import Forcing.GroundHierarchy

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Stages : S → S → Ω♯ (ℓ-suc ℓ)
Stages D G = Graph D cumulativeStep G ∧̃ Coverage G D

VStage : S → S → Ω♯ (ℓ-suc ℓ)
VStage β v = ∃̄[ D ∶ S ] ∃̄[ G ∶ S ] Successor β D ∧̃ (Stages D G ∧̃ Entry β v G)

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three

  agreeSchema : Formula S 3
  agreeSchema = ∀̇ (∀̇ (entryAt two one three ⇒̇ (entryAt two zero four ⇒̇ (var one ≐ var zero))))

vstageAt : ∀ {n} → Fin n → Fin n → Formula S n
vstageAt β v = ∃̇ (∃̇ (successorAt (suc (suc β)) one ∧̇ ((graphAt one cumulativeStep zero ∧̇ coverageAt zero one)
  ∧̇ entryAt (suc (suc β)) (suc (suc v)) zero)))

vstage-reading : ∀ {n} (β v : Fin n) (γ : Vec S n) → (γ ⊨ vstageAt β v) ≡ VStage (lookup β γ) (lookup v γ)
vstage-reading β v γ = cong (λ P → ∃̄[ D ∶ S ] ∃̄[ G ∶ S ] P D G) (funExt (λ D → funExt (λ G →
  cong₂ _∧̃_ (successor-reading (suc (suc β)) one (G ∷ D ∷ γ))
    (cong (_∧̃ Entry (lookup β γ) (lookup v γ) G)
      (cong (_∧̃ Coverage G D) (graph-reading one cumulativeStep zero (G ∷ D ∷ γ)))))))

Sup : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Sup θ* F n σ = ∀̃[ z ∶ S ] ((z ∈ˢ σ) ⇒̃ ((z ∈ˢ θ*) ∨̄ Covered F n z)) ∧̃ (((z ∈ˢ θ*) ∨̄ Covered F n z) ⇒̃ (z ∈ˢ σ))

Next : S → S → S → Ω♯ (ℓ-suc ℓ)
Next θ* σ t = (Ordinal σ ∧̃ (∃̄[ v ∶ S ] VStage σ v ∧̃ Hartogs t v)) ∨̄ ((Ordinal σ ⇒̃ ⊥̃) ∧̃ (t ≈ˢ θ*))

IterStep : S → S → S → S → Ω♯ (ℓ-suc ℓ)
IterStep θ* F n t = ∃̄[ σ ∶ S ] Sup θ* F n σ ∧̃ Next θ* σ t

private
  five : ∀ {n} → Fin (6 + n)
  five = suc four

  supBody : Formula S 6
  supBody = (var zero ∈̇ var five) ∨̇ coveredAt four three zero

  iterSchema : Formula S 4
  iterSchema = ∃̇ ((∀̇ (((var zero ∈̇ var one) ⇒̇ supBody) ∧̇ (supBody ⇒̇ (var zero ∈̇ var one))))
    ∧̇ ((ordinalAt zero ∧̇ ∃̇ (vstageAt one zero ∧̇ hartogsAt two zero)) ∨̇ ((ordinalAt zero ⇒̇ ⊥̇) ∧̇ (var one ≐ var four))))

  iter-schema-reading : (t n F θ* : S) → ((t ∷ n ∷ F ∷ θ* ∷ []) ⊨ iterSchema) ≡ IterStep θ* F n t
  iter-schema-reading t n F θ* = cong (λ P → ∃̄[ σ ∶ S ] Sup θ* F n σ ∧̃ ((Ordinal σ ∧̃ (∃̄[ v ∶ S ] P σ v ∧̃ Hartogs t v)) ∨̄ ((Ordinal σ ⇒̃ ⊥̃) ∧̃ (t ≈ˢ θ*))))
    (funExt (λ σ → funExt (λ v → vstage-reading one zero (v ∷ σ ∷ t ∷ n ∷ F ∷ θ* ∷ []))))

  positions : S → Fin 4 → Term S 3
  positions θ* zero = var zero
  positions θ* (suc zero) = var (suc zero)
  positions θ* (suc (suc zero)) = var (suc (suc zero))
  positions θ* (suc (suc (suc zero))) = con θ*

iterFormula : S → Formula S 3
iterFormula θ* = instantiate (positions θ*) iterSchema

iter-reading : (θ* F n t : S) → Result (iterFormula θ*) F n t ≡ IterStep θ* F n t
iter-reading θ* F n t = instantiate-reading (positions θ*) iterSchema (t ∷ n ∷ F ∷ []) (t ∷ n ∷ F ∷ θ* ∷ [])
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl })
  ∙ iter-schema-reading t n F θ*

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( member-ordinal; successor-ordinal )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor; successor-spec; successor-law; successor-unique )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal )
  private module SetsAll = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes SetsAll.hasPair SetsAll.hasSeparation SetsAll.hasUnion using ( range; range-reading; entry-range; union; union-reading; insert; insert-reading )
  private module Hart = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( hartogs; hartogs-law; hartogs-unique )
  private module OrdinalsMore = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( from-ordinal-members; union-ordinal )
  private module NaturalsMore = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; omega-transitive; omega-successor; no-self-member; omega-zero; zero-set; successor-spec )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; compose )

  stages-agree : (D₁ D₂ F₁ F₂ : S) → ⟨ Ordinal D₁ ⟩♯ → ⟨ D₁ ⊆ˢ D₂ ⟩♯ → ⟨ Stages D₁ F₁ ⟩♯ → ⟨ Stages D₂ F₂ ⟩♯
    → (β s s′ : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ⟨ Entry β s F₁ ⟩♯ → ⟨ Entry β s′ F₂ ⟩♯ → s ≡ s′
  stages-agree D₁ D₂ F₁ F₂ ord₁ sub (graph₁ , cover₁) (graph₂ , cover₂) β s s′ hβ es es′ =
    equality-reflects s s′ (subst ⟨_⟩♯ (reading β)
      (Induction.formula-induction D₁ (ordinal-transitive D₁ ord₁) (unary agreeSchema (F₁ ∷ F₂ ∷ []))
        (λ β hβ ih → subst ⟨_⟩♯ (sym (reading β)) (at β hβ (λ γ hγ → subst ⟨_⟩♯ (reading γ) (ih γ hγ)))) β hβ) s s′ es es′)
    where
    Agree : S → Ω♯ (ℓ-suc ℓ)
    Agree β = ∀̃[ s ∶ S ] ∀̃[ s′ ∶ S ] Entry β s F₁ ⇒̃ (Entry β s′ F₂ ⇒̃ (s ≈ˢ s′))
    reading : (β : S) → ((β ∷ []) ⊨ unary agreeSchema (F₁ ∷ F₂ ∷ [])) ≡ Agree β
    reading β = unary-reading agreeSchema (F₁ ∷ F₂ ∷ []) β
    layer : (G₁ G₂ T : S) (β : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ⟨ Coverage G₂ T ⟩♯ → ⟨ D₁ ⊆ˢ T ⟩♯
      → ((γ t t′ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Entry γ t G₁ ⟩♯ → ⟨ Entry γ t′ G₂ ⟩♯ → t ≡ t′)
      → (z : S) → ⟨ Layer G₁ β z ⟩♯ → ⟨ Layer G₂ β z ⟩♯
    layer G₁ G₂ T β hβ cover₂′ sub′ agree z = rec¬¬ (Layer G₂ β z)
      (λ { (γ , hγ , rest) → rec¬¬ (Layer G₂ β z)
        (λ { (t , et , zt) → map¬¬ (λ { (t′ , et′) → γ , hγ , ∣ t′ , et′ , subst (λ w → ⟨ z ⊆ˢ w ⟩♯) (agree γ t t′ hγ et et′) zt ∣¬¬ })
          (cover₂′ γ (sub′ γ (ordinal-transitive D₁ ord₁ β hβ γ hγ))) })
        rest })
    at : (β : S) → ⟨ β ∈ˢ D₁ ⟩♯ → ((γ : S) → ⟨ γ ∈ˢ β ⟩♯ → ⟨ Agree γ ⟩♯) → ⟨ Agree β ⟩♯
    at β hβ ih s s′ es es′ = equality-realizes s s′ (Sets.extensional (λ z → Ω♯≡
      (λ hz → snd (step₂ z) (layer F₁ F₂ D₂ β hβ cover₂ sub (λ γ t t′ hγ et et′ → equality-reflects t t′ (ih γ hγ t t′ et et′)) z (fst (step₁ z) hz)))
      (λ hz → snd (step₁ z) (layer F₂ F₁ D₁ β hβ cover₁ (λ x hx → hx) (λ γ t t′ hγ et et′ → sym (equality-reflects t′ t (ih γ hγ t′ t et′ et))) z (fst (step₂ z) hz)))))
      where
      step₁ = snd (snd graph₁ β s es)
      step₂ = snd (snd graph₂ β s′ es′)

  vstage-total : (β : S) → ⟨ Ordinal β ⟩♯ → ⟨ ∃̄[ v ∶ S ] VStage β v ⟩♯
  vstage-total β ordinal = rec¬¬ target
    (λ { (G , graph , coverage) → map¬¬ (λ { (v , ev) → v , ∣ D , ∣ G , Naturals.successor-law β , (graph , coverage) , ev ∣¬¬ ∣¬¬ })
      (coverage β (subst ⟨_⟩♯ (sym (Naturals.successor-spec β β)) ∣ inr (equality-realizes β β refl) ∣¬¬)) })
    (Hierarchy.OnOrdinal.Recursion.complete D (Ordinals.successor-ordinal β ordinal))
    where
    target = ∃̄[ v ∶ S ] VStage β v
    D = Naturals.successor β

  vstage-unique : (β v v′ : S) → ⟨ Ordinal β ⟩♯ → ⟨ VStage β v ⟩♯ → ⟨ VStage β v′ ⟩♯ → v ≡ v′
  vstage-unique β v v′ ordinal first second = rec≡ equality-reflects equality-realizes
    (λ { (D , rest) → rec≡ equality-reflects equality-realizes
      (λ { (G , succ , stages , ev) → rec≡ equality-reflects equality-realizes
        (λ { (D′ , rest′) → rec≡ equality-reflects equality-realizes
          (λ { (G′ , succ′ , stages′ , ev′) → let
              DD′ = Naturals.successor-unique β D succ ∙ sym (Naturals.successor-unique β D′ succ′)
              ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β ordinal)
            in stages-agree D D′ G G′ ordD (subst (λ w → ⟨ D ⊆ˢ w ⟩♯) DD′ (λ x hx → hx)) stages stages′ β v v′
              (snd (succ β) ∣ inr (equality-realizes β β refl) ∣¬¬) ev ev′ })
          rest′ })
        second })
      rest })
    first

  vstage-match : (θ F β s v : S) → ⟨ Ordinal θ ⟩♯ → ⟨ Stages θ F ⟩♯ → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Entry β s F ⟩♯ → ⟨ VStage β v ⟩♯ → v ≡ s
  vstage-match θ F β s v ordinal stages hβ es = rec≡ equality-reflects equality-realizes
    (λ { (D , rest) → rec≡ equality-reflects equality-realizes
      (λ { (G , succ , stagesG , ev) → let
          ordβ = Ordinals.member-ordinal θ β ordinal hβ
          ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique β D succ)) (Ordinals.successor-ordinal β ordβ)
          sub : ⟨ D ⊆ˢ θ ⟩♯
          sub x hx = rec¬¬ (x ∈ˢ θ)
            (λ { (inl below) → ordinal-transitive θ ordinal β hβ x below
               ; (inr same) → subst (λ w → ⟨ w ∈ˢ θ ⟩♯) (sym (equality-reflects x β same)) hβ })
            (fst (succ x) hx)
        in stages-agree D θ G F ordD sub stagesG stages β v s (snd (succ β) ∣ inr (equality-realizes β β refl) ∣¬¬) ev es })
      rest })

  private
    absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

    bodySchema : Formula S 4
    bodySchema = (var zero ∈̇ var one) ∨̇ coveredAt two three zero

    ordSchema : Formula S 2
    ordSchema = ∀̇ (entryAt one zero two ⇒̇ ordinalAt zero)

    rankStageSchema : Formula S 3
    rankStageSchema = ∀̇ (entryAt one zero two ⇒̇ ∀̇ (entryAt one zero four ⇒̇ ∀̇∈ (var two) (var zero ∈̇ var one)))

  module Iteration (θ* : S) (ordinal* : ⟨ Ordinal θ* ⟩♯) where

    open NaturalsMore using ( ω )

    private
      φ = iterFormula θ*

      relocate-covered : (F G n z : S) → ⟨ Domain G n ⟩♯ → ⟨ Compatible F G n ⟩♯ → ⟨ Covered F n z ⟩♯ → ⟨ Covered G n z ⟩♯
      relocate-covered F G n z domain compatible = rec¬¬ (Covered G n z)
        (λ { (m , hm , rest) → rec¬¬ (Covered G n z)
          (λ { (s , es , zs) → rec¬¬ (Covered G n z)
            (λ { (t , et) → ∣ m , hm , ∣ t , et , subst (λ w → ⟨ z ∈ˢ w ⟩♯) (equality-reflects s t (compatible m hm s t (es , et))) zs ∣¬¬ ∣¬¬ })
            (domain m hm) })
          rest })

      sup-move : (F G n σ : S) → ((z : S) → ⟨ Covered F n z ⟩♯ → ⟨ Covered G n z ⟩♯)
        → ((z : S) → ⟨ Covered G n z ⟩♯ → ⟨ Covered F n z ⟩♯) → ⟨ Sup θ* F n σ ⟩♯ → ⟨ Sup θ* G n σ ⟩♯
      sup-move F G n σ forth back sup z =
        (λ hz → map¬¬ (λ { (inl here) → inl here ; (inr there) → inr (forth z there) }) (fst (sup z) hz)) ,
        (λ which → snd (sup z) (map¬¬ (λ { (inl here) → inl here ; (inr there) → inr (back z there) }) which))

      sup-unique : (F n σ σ′ : S) → ⟨ Sup θ* F n σ ⟩♯ → ⟨ Sup θ* F n σ′ ⟩♯ → σ ≡ σ′
      sup-unique F n σ σ′ sup sup′ = Sets.extensional (λ z → Ω♯≡ (λ hz → snd (sup′ z) (fst (sup z) hz)) (λ hz → snd (sup z) (fst (sup′ z) hz)))

      next-unique : (σ s t : S) → ⟨ Next θ* σ s ⟩♯ → ⟨ Next θ* σ t ⟩♯ → s ≡ t
      next-unique σ s t ns nt = rec≡ equality-reflects equality-realizes
        (λ { (inl (ord , found)) → rec≡ equality-reflects equality-realizes
               (λ { (inl (_ , found′)) → rec≡ equality-reflects equality-realizes
                      (λ { (v , hv , hs) → rec≡ equality-reflects equality-realizes
                        (λ { (v′ , hv′ , ht) → Hart.hartogs-unique s t v hs
                          (subst (λ w → ⟨ Hartogs t w ⟩♯) (sym (vstage-unique σ v v′ ord hv hv′)) ht) }) found′ }) found
                  ; (inr (not , _)) → absurd (not ord) }) nt
           ; (inr (not , sθ)) → rec≡ equality-reflects equality-realizes
               (λ { (inl (ord , _)) → absurd (not ord)
                  ; (inr (_ , tθ)) → equality-reflects s θ* sθ ∙ sym (equality-reflects t θ* tθ) }) nt })
        ns

      total : (F n : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Domain F n ⟩♯ → ⟨ ∃̄[ t ∶ S ] Result φ F n t ⟩♯
      total F n _ _ = byCases (Ordinal σ) (∃̄[ t ∶ S ] Result φ F n t)
        (λ ord → map¬¬ (λ { (v , hv) → Hart.hartogs v , subst ⟨_⟩♯ (sym (iter-reading θ* F n (Hart.hartogs v)))
            ∣ σ , sup , ∣ inl (ord , ∣ v , hv , Hart.hartogs-law v ∣¬¬) ∣¬¬ ∣¬¬ }) (vstage-total σ ord))
        (λ not → ∣ θ* , subst ⟨_⟩♯ (sym (iter-reading θ* F n θ*))
            ∣ σ , sup , ∣ inr (not , equality-realizes θ* θ* refl) ∣¬¬ ∣¬¬ ∣¬¬)
        where
        U = Graphs.union (Graphs.insert (Graphs.range F) θ*)
        supplier = SetsAll.hasSeparation U (unary bodySchema (θ* ∷ F ∷ n ∷ []))
        σ = ℩ supplier
        reading : (z : S) → (z ∈ˢ σ) ≡ ((z ∈ˢ U) ∧̃ ((z ∈ˢ θ*) ∨̄ Covered F n z))
        reading z = ℩-spec supplier z ∙ cong ((z ∈ˢ U) ∧̃_) (unary-reading bodySchema (θ* ∷ F ∷ n ∷ []) z)
        inside : (z : S) → ⟨ (z ∈ˢ θ*) ∨̄ Covered F n z ⟩♯ → ⟨ z ∈ˢ U ⟩♯
        inside z = rec¬¬ (z ∈ˢ U)
          (λ { (inl here) → subst ⟨_⟩♯ (sym (Graphs.union-reading _ z))
                 ∣ θ* , subst ⟨_⟩♯ (sym (Graphs.insert-reading _ θ* θ*)) ∣ inr (equality-realizes θ* θ* refl) ∣¬¬ , here ∣¬¬
             ; (inr there) → rec¬¬ (z ∈ˢ U)
               (λ { (m , hm , rest) → rec¬¬ (z ∈ˢ U)
                 (λ { (s , es , zs) → subst ⟨_⟩♯ (sym (Graphs.union-reading _ z))
                   ∣ s , subst ⟨_⟩♯ (sym (Graphs.insert-reading _ θ* s)) ∣ inl (Graphs.entry-range F m s es) ∣¬¬ , zs ∣¬¬ })
                 rest })
               there })
        sup : ⟨ Sup θ* F n σ ⟩♯
        sup z = (λ hz → snd (subst ⟨_⟩♯ (reading z) hz)) , (λ which → subst ⟨_⟩♯ (sym (reading z)) (inside z which , which))

      functional : (F n s t : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Domain F n ⟩♯ → ⟨ Result φ F n s ⟩♯ → ⟨ Result φ F n t ⟩♯ → ⟨ s ≈ˢ t ⟩♯
      functional F n s t _ _ rs rt = rec¬¬ (s ≈ˢ t)
        (λ { (σ , sup , ns) → rec¬¬ (s ≈ˢ t)
          (λ { (σ′ , sup′ , nt) → equality-realizes s t (next-unique σ s t ns
            (subst (λ w → ⟨ Next θ* w t ⟩♯) (sym (sup-unique F n σ σ′ sup sup′)) nt)) })
          (subst ⟨_⟩♯ (iter-reading θ* F n t) rt) })
        (subst ⟨_⟩♯ (iter-reading θ* F n s) rs)

      relocate : (F G n t : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Domain F n ⟩♯ → ⟨ Domain G n ⟩♯ → ⟨ Compatible F G n ⟩♯
        → ⟨ Result φ F n t ⟩♯ → ⟨ Result φ G n t ⟩♯
      relocate F G n t _ domainF domainG compatible result = subst ⟨_⟩♯ (sym (iter-reading θ* G n t))
        (map¬¬ (λ { (σ , sup , next) → σ , sup-move F G n σ
            (λ z → relocate-covered F G n z domainG compatible)
            (λ z → relocate-covered G F n z domainF (λ m hm u v (eu , ev) → equality-realizes u v (sym (equality-reflects v u (compatible m hm v u (ev , eu)))))) sup ,
          next })
          (subst ⟨_⟩♯ (iter-reading θ* F n t) result))

    operator : Operator ω φ
    operator = record { total = total ; relocate = relocate ; functional = functional }

    module Recursion = Forcing.BoundedRecursion.FromTheory 𝒮 equality-reflects equality-realizes (λ axiom → OrdinaryZFC.axioms model (Forcing.AxiomSyntax.zf axiom)) describes ω NaturalsMore.omega-transitive φ operator using ( complete; graph-domain; unique )

    module Iterated (T : S) (graph : ⟨ Graph ω φ T ⟩♯) (coverage : ⟨ Coverage T ω ⟩♯) where

      step : (n t : S) → ⟨ Entry n t T ⟩♯ → ⟨ IterStep θ* T n t ⟩♯
      step n t e = subst ⟨_⟩♯ (iter-reading θ* T n t) (snd (snd graph n t e))

      sigma-ordinal : (n σ : S) → ⟨ n ∈ˢ ω ⟩♯ → ((m t : S) → ⟨ m ∈ˢ n ⟩♯ → ⟨ Entry m t T ⟩♯ → ⟨ Ordinal t ⟩♯)
        → ⟨ Sup θ* T n σ ⟩♯ → ⟨ Ordinal σ ⟩♯
      sigma-ordinal n σ hn earlier sup = OrdinalsMore.from-ordinal-members σ trans members
        where
        members : (z : S) → ⟨ z ∈ˢ σ ⟩♯ → ⟨ Ordinal z ⟩♯
        members z hz = rec¬¬ (Ordinal z)
          (λ { (inl here) → Ordinals.member-ordinal θ* z ordinal* here
             ; (inr there) → rec¬¬ (Ordinal z)
               (λ { (m , hm , rest) → rec¬¬ (Ordinal z)
                 (λ { (s , es , zs) → Ordinals.member-ordinal s z (earlier m s hm es) zs }) rest }) there })
          (fst (sup z) hz)
        trans : (z : S) → ⟨ z ∈ˢ σ ⟩♯ → (y : S) → ⟨ y ∈ˢ z ⟩♯ → ⟨ y ∈ˢ σ ⟩♯
        trans z hz y hy = snd (sup y) (rec¬¬ ((y ∈ˢ θ*) ∨̄ Covered T n y)
          (λ { (inl here) → ∣ inl (ordinal-transitive θ* ordinal* z here y hy) ∣¬¬
             ; (inr there) → rec¬¬ ((y ∈ˢ θ*) ∨̄ Covered T n y)
               (λ { (m , hm , rest) → rec¬¬ ((y ∈ˢ θ*) ∨̄ Covered T n y)
                 (λ { (s , es , zs) → ∣ inr ∣ m , hm , ∣ s , es , ordinal-transitive s (earlier m s hm es) z zs y hy ∣¬¬ ∣¬¬ ∣¬¬ }) rest }) there })
          (fst (sup z) hz))

      next-hartogs : (σ t : S) → ⟨ Ordinal σ ⟩♯ → ⟨ Next θ* σ t ⟩♯ → ⟨ ∃̄[ v ∶ S ] VStage σ v ∧̃ Hartogs t v ⟩♯
      next-hartogs σ t ord = rec¬¬ target (λ { (inl (_ , found)) → found ; (inr (not , _)) → absurd (not ord) })
        where
        target = ∃̄[ v ∶ S ] VStage σ v ∧̃ Hartogs t v

      private
        Values : S → Ω♯ (ℓ-suc ℓ)
        Values n = ∀̃[ t ∶ S ] Entry n t T ⇒̃ Ordinal t
        values-reading : (n : S) → ((n ∷ []) ⊨ unary ordSchema (T ∷ [])) ≡ Values n
        values-reading n = unary-reading ordSchema (T ∷ []) n

      values-ordinal : (n t : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Entry n t T ⟩♯ → ⟨ Ordinal t ⟩♯
      values-ordinal n t hn = subst ⟨_⟩♯ (values-reading n)
        (Induction.formula-induction ω NaturalsMore.omega-transitive (unary ordSchema (T ∷ []))
          (λ n hn ih → subst ⟨_⟩♯ (sym (values-reading n)) (at n hn (λ m t hm → subst ⟨_⟩♯ (values-reading m) (ih m hm) t))) n hn) t
        where
        at : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → ((m t : S) → ⟨ m ∈ˢ n ⟩♯ → ⟨ Entry m t T ⟩♯ → ⟨ Ordinal t ⟩♯) → ⟨ Values n ⟩♯
        at n hn earlier t e = rec¬¬ (Ordinal t)
          (λ { (σ , sup , next) → rec¬¬ (Ordinal t) (λ { (v , _ , law) → fst law })
            (next-hartogs σ t (sigma-ordinal n σ hn earlier sup) next) })
          (step n t e)

      private
        earlier-ordinal : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → (m t : S) → ⟨ m ∈ˢ n ⟩♯ → ⟨ Entry m t T ⟩♯ → ⟨ Ordinal t ⟩♯
        earlier-ordinal n hn m t hm = values-ordinal m t (ordinal-transitive ω Ordinals′.omega-ordinal n hn m hm)
          where
          module Ordinals′ = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( omega-ordinal )

      θ : S
      θ = Graphs.union (Graphs.range T)

      θ-ordinal : ⟨ Ordinal θ ⟩♯
      θ-ordinal = OrdinalsMore.union-ordinal (Graphs.range T)
        (λ t ht → rec¬¬ (Ordinal t) (λ { (n , e) → values-ordinal n t (Recursion.graph-domain T n t graph e) e })
          (subst ⟨_⟩♯ (Graphs.range-reading T t) ht))

      in-θ : (n t β : S) → ⟨ Entry n t T ⟩♯ → ⟨ β ∈ˢ t ⟩♯ → ⟨ β ∈ˢ θ ⟩♯
      in-θ n t β e hβ = subst ⟨_⟩♯ (sym (Graphs.union-reading _ β)) ∣ t , Graphs.entry-range T n t e , hβ ∣¬¬

      hartogs-below : (n t σ α : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Entry n t T ⟩♯ → ⟨ Sup θ* T n σ ⟩♯ → ⟨ Ordinal α ⟩♯
        → ((v : S) → ⟨ VStage σ v ⟩♯ → ⟨ CardinalLE α v ⟩♯) → ⟨ α ∈ˢ t ⟩♯
      hartogs-below n t σ α hn e sup ordα bound = rec¬¬ (α ∈ˢ t)
        (λ { (σ′ , sup′ , next) → let σσ′ = sup-unique T n σ σ′ sup sup′ in rec¬¬ (α ∈ˢ t)
          (λ { (v , hv , law) → snd (snd law α ordα) (bound v (subst (λ w → ⟨ VStage w v ⟩♯) (sym σσ′) hv)) })
          (next-hartogs σ′ t (subst (λ w → ⟨ Ordinal w ⟩♯) σσ′ (sigma-ordinal n σ hn (earlier-ordinal n hn) sup)) next) })
        (step n t e)

      stage-below : (σ v : S) → ⟨ Ordinal σ ⟩♯ → ⟨ VStage σ v ⟩♯ → ⟨ σ ⊆ˢ v ⟩♯
      stage-below σ v ordσ = rec¬¬ (σ ⊆ˢ v)
        (λ { (D , rest) → rec¬¬ (σ ⊆ˢ v)
          (λ { (G , succ , stages , ev) → let ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique σ D succ)) (Ordinals.successor-ordinal σ ordσ) in
            Hierarchy.OnOrdinal.AtStages.ordinal-stage D ordD G stages σ v (snd (succ σ) ∣ inr (equality-realizes σ σ refl) ∣¬¬) ev })
          rest })

      private
        successor-member : (n : S) → ⟨ n ∈ˢ Naturals.successor n ⟩♯
        successor-member n = subst ⟨_⟩♯ (sym (Naturals.successor-spec n n)) ∣ inr (equality-realizes n n refl) ∣¬¬

        next-stage : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → {P : Ω♯ (ℓ-suc ℓ)}
          → ((t′ σ′ : S) → ⟨ Entry (Naturals.successor n) t′ T ⟩♯ → ⟨ Sup θ* T (Naturals.successor n) σ′ ⟩♯ → ⟨ P ⟩♯) → ⟨ P ⟩♯
        next-stage n hn {P} k = rec¬¬ P
          (λ { (t′ , e′) → rec¬¬ P (λ { (σ′ , sup′ , _) → k t′ σ′ e′ sup′ }) (step _ t′ e′) })
          (coverage _ (NaturalsMore.omega-successor n hn))

        bound-through : (σ α X : S) → ⟨ Ordinal σ ⟩♯ → ⟨ CardinalLE α X ⟩♯
          → ((v : S) → ⟨ VStage σ v ⟩♯ → ⟨ X ⊆ˢ v ⟩♯) → (v : S) → ⟨ VStage σ v ⟩♯ → ⟨ CardinalLE α v ⟩♯
        bound-through σ α X ordσ le sub v hv = rec¬¬ (CardinalLE α v)
          (λ { (f , first) → rec¬¬ (CardinalLE α v)
            (λ { (g , second) → Functions.compose α X v f g first second }) (Functions.inclusion X v (sub v hv)) })
          le

      theta-star : ⟨ θ* ∈ˢ θ ⟩♯
      theta-star = rec¬¬ (θ* ∈ˢ θ)
        (λ { (t₀ , e₀) → rec¬¬ (θ* ∈ˢ θ)
          (λ { (σ₀ , sup₀ , _) → let ordσ₀ = sigma-ordinal _ σ₀ NaturalsMore.omega-zero (earlier-ordinal _ NaturalsMore.omega-zero) sup₀ in
            in-θ _ t₀ θ* e₀ (hartogs-below _ t₀ σ₀ θ* NaturalsMore.omega-zero e₀ sup₀ ordinal*
              (bound-through σ₀ θ* θ* ordσ₀ (Functions.inclusion θ* θ* (λ x hx → hx))
                (λ v hv x hx → stage-below σ₀ v ordσ₀ hv x (snd (sup₀ x) ∣ inl hx ∣¬¬)))) })
          (step _ t₀ e₀) })
        (coverage _ NaturalsMore.omega-zero)

      limit : (β : S) → ⟨ β ∈ˢ θ ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯
      limit β hβ = rec¬¬ (Naturals.successor β ∈ˢ θ)
        (λ { (t , ht , βt) → rec¬¬ (Naturals.successor β ∈ˢ θ)
          (λ { (n , e) → at n t (Recursion.graph-domain T n t graph e) e βt })
          (subst ⟨_⟩♯ (Graphs.range-reading T t) ht) })
        (subst ⟨_⟩♯ (Graphs.union-reading _ β) hβ)
        where
        at : (n t : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Entry n t T ⟩♯ → ⟨ β ∈ˢ t ⟩♯ → ⟨ Naturals.successor β ∈ˢ θ ⟩♯
        at n t hn e βt = next-stage n hn {P = Naturals.successor β ∈ˢ θ} λ t′ σ′ e′ sup′ → let
            ordt = values-ordinal n t hn e
            ordσ′ = sigma-ordinal _ σ′ (NaturalsMore.omega-successor n hn) (earlier-ordinal _ (NaturalsMore.omega-successor n hn)) sup′
            ordβ⁺ = Ordinals.successor-ordinal β (Ordinals.member-ordinal t β ordt βt)
            inside : ⟨ Naturals.successor β ⊆ˢ σ′ ⟩♯
            inside x hx = snd (sup′ x) ∣ inr ∣ n , successor-member n , ∣ t , e ,
              rec¬¬ (x ∈ˢ t)
                (λ { (inl xβ) → ordinal-transitive t ordt β βt x xβ
                   ; (inr same) → subst (λ w → ⟨ w ∈ˢ t ⟩♯) (sym (equality-reflects x β same)) βt })
                (subst ⟨_⟩♯ (Naturals.successor-spec β x) hx) ∣¬¬ ∣¬¬ ∣¬¬
          in in-θ _ t′ _ e′ (hartogs-below _ t′ σ′ _ (NaturalsMore.omega-successor n hn) e′ sup′ ordβ⁺
            (bound-through σ′ _ _ ordσ′ (Functions.inclusion _ _ (λ x hx → hx))
              (λ v hv x hx → stage-below σ′ v ordσ′ hv x (inside x hx))))

      closed : (F : S) → ⟨ Stages θ F ⟩♯ → ⟨ CodingClosed θ F ⟩♯
      closed F stages β hβ s es α ordα le = rec¬¬ (α ∈ˢ θ)
        (λ { (t , ht , βt) → rec¬¬ (α ∈ˢ θ)
          (λ { (n , e) → at n t (Recursion.graph-domain T n t graph e) e βt })
          (subst ⟨_⟩♯ (Graphs.range-reading T t) ht) })
        (subst ⟨_⟩♯ (Graphs.union-reading _ β) hβ)
        where
        canonical : (w : S) → ⟨ VStage β w ⟩♯ → w ≡ s
        canonical w hw = vstage-match θ F β s w θ-ordinal stages hβ es hw
        inside : (σ′ v : S) → ⟨ β ∈ˢ σ′ ⟩♯ → ⟨ Ordinal σ′ ⟩♯ → ⟨ VStage σ′ v ⟩♯ → ⟨ s ⊆ˢ v ⟩♯
        inside σ′ v βσ′ ordσ′ hv = rec¬¬ (s ⊆ˢ v)
          (λ { (D , rest) → rec¬¬ (s ⊆ˢ v)
            (λ { (G , succ , stagesG , ev) → let
                ordD = subst (λ w → ⟨ Ordinal w ⟩♯) (sym (Naturals.successor-unique σ′ D succ)) (Ordinals.successor-ordinal σ′ ordσ′)
                σD = snd (succ σ′) ∣ inr (equality-realizes σ′ σ′ refl) ∣¬¬
                βD = ordinal-transitive D ordD σ′ σD β βσ′
              in rec¬¬ (s ⊆ˢ v)
                (λ { (s″ , es″) → rec¬¬ (s ⊆ˢ v)
                  (λ { (w , hw) → subst (λ x → ⟨ x ⊆ˢ v ⟩♯) (sym (vstage-match D G β s″ w ordD stagesG βD es″ hw) ∙ canonical w hw)
                    (Hierarchy.OnOrdinal.AtStages.monotone D ordD G stagesG β σ′ s″ v βσ′ es″ ev) })
                  (vstage-total β (Ordinals.member-ordinal θ β θ-ordinal hβ)) })
                (snd stagesG β βD) })
            rest })
          hv
        at : (n t : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ Entry n t T ⟩♯ → ⟨ β ∈ˢ t ⟩♯ → ⟨ α ∈ˢ θ ⟩♯
        at n t hn e βt = next-stage n hn {P = α ∈ˢ θ} λ t′ σ′ e′ sup′ → let
            ordσ′ = sigma-ordinal _ σ′ (NaturalsMore.omega-successor n hn) (earlier-ordinal _ (NaturalsMore.omega-successor n hn)) sup′
            βσ′ = snd (sup′ β) ∣ inr ∣ n , successor-member n , ∣ t , e , βt ∣¬¬ ∣¬¬ ∣¬¬
          in in-θ _ t′ α e′ (hartogs-below _ t′ σ′ α (NaturalsMore.omega-successor n hn) e′ sup′ ordα
            (bound-through σ′ α s ordσ′ le (λ v hv → inside σ′ v βσ′ ordσ′ hv)))

  closure-point : (θ* : S) → ⟨ Ordinal θ* ⟩♯
    → ⟨ ∃̄[ θ ∶ S ] Ordinal θ ∧̃ ((θ* ∈ˢ θ) ∧̃ ((∀̃[ β ∶ S ] (β ∈ˢ θ) ⇒̃ (Naturals.successor β ∈ˢ θ))
      ∧̃ (∀̃[ F ∶ S ] Stages θ F ⇒̃ CodingClosed θ F))) ⟩♯
  closure-point θ* ordinal* = map¬¬
    (λ { (T , graph , coverage) → let module I = Iteration.Iterated θ* ordinal* T graph coverage in
      I.θ , I.θ-ordinal , I.theta-star , I.limit , I.closed })
    (Iteration.Recursion.complete θ* ordinal*)

  private module Hulls = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( hasHulls )
  private module RankFunctions = Forcing.OrdinalRanks.FromZFC 𝒮 model describes using ( module AtHull )
  private module Cases = Forcing.OrdinalSubsetCases.FromZFC 𝒮 model describes using ( subset-cases )

  rank-stage : (a : S) → ⟨ ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ (∃̄[ v ∶ S ] VStage ρ v ∧̃ (a ⊆ˢ v)) ⟩♯
  rank-stage a = rec¬¬ target
    (λ { (H , aH , trans) → rec¬¬ target (λ { (R , complete) → in-hull H aH trans R complete })
      (RankFunctions.AtHull.exists H trans) })
    (Hulls.hasHulls a)
    where
    target = ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ (∃̄[ v ∶ S ] VStage ρ v ∧̃ (a ⊆ˢ v))
    in-hull : (H : S) → ⟨ a ∈ˢ H ⟩♯ → (trans : _) → (R : S) → ⟨ RankFunctions.AtHull.CompleteGraph H trans R ⟩♯
      → ⟨ ∃̄[ ρ ∶ S ] Ordinal ρ ∧̃ (∃̄[ v ∶ S ] VStage ρ v ∧̃ (a ⊆ˢ v)) ⟩♯
    in-hull H aH trans R complete@(graph , coverage) = rec¬¬ target
      (λ { (G , stagesG) → rec¬¬ target
        (λ { (r , er) → rec¬¬ target
          (λ { (s , es) → rec¬¬ target
            (λ { (w , hw) → ∣ r , ordinal-value a r er , ∣ w , hw ,
              subst (λ x → ⟨ a ⊆ˢ x ⟩♯) (sym (vstage-match Λ G r s w ordΛ stagesG (rank-in a r aH er) es hw))
                (stage-bound G stagesG a r s aH er es) ∣¬¬ ∣¬¬ })
            (vstage-total r (ordinal-value a r er)) })
          (snd stagesG r (rank-in a r aH er)) })
        (coverage a aH) })
      (Hierarchy.OnOrdinal.Recursion.complete Λ ordΛ)
      where
      module Ranks = RankFunctions.AtHull H trans using ( ordinal-output; rank-drop; module Recursion )
      ordinal-value : (x r : S) → ⟨ Entry x r R ⟩♯ → ⟨ Ordinal r ⟩♯
      ordinal-value = Ranks.ordinal-output R complete
      ranks-ordinal : (r : S) → ⟨ r ∈ˢ Graphs.range R ⟩♯ → ⟨ Ordinal r ⟩♯
      ranks-ordinal r hr = rec¬¬ (Ordinal r) (λ { (x , e) → ordinal-value x r e }) (subst ⟨_⟩♯ (Graphs.range-reading R r) hr)
      top = Graphs.union (Graphs.range R)
      ordTop : ⟨ Ordinal top ⟩♯
      ordTop = OrdinalsMore.union-ordinal (Graphs.range R) ranks-ordinal
      Λ = Naturals.successor top
      ordΛ : ⟨ Ordinal Λ ⟩♯
      ordΛ = Ordinals.successor-ordinal top ordTop
      rank-in : (x r : S) → ⟨ x ∈ˢ H ⟩♯ → ⟨ Entry x r R ⟩♯ → ⟨ r ∈ˢ Λ ⟩♯
      rank-in x r hx er = subst ⟨_⟩♯ (sym (Naturals.successor-spec top r))
        (map¬¬ (λ { (inl same) → inr same ; (inr below) → inl below })
          (Cases.subset-cases r top (ordinal-value x r er) ordTop
            (λ z hz → subst ⟨_⟩♯ (sym (Graphs.union-reading _ z)) ∣ r , Graphs.entry-range R x r er , hz ∣¬¬)))
      Bound : S → S → Ω♯ (ℓ-suc ℓ)
      Bound G x = ∀̃[ r ∶ S ] Entry x r R ⇒̃ (∀̃[ s ∶ S ] Entry r s G ⇒̃ (x ⊆ˢ s))
      bound-reading : (G x : S) → ((x ∷ []) ⊨ unary rankStageSchema (R ∷ G ∷ [])) ≡ Bound G x
      bound-reading G x = unary-reading rankStageSchema (R ∷ G ∷ []) x
      stage-bound : (G : S) → ⟨ Stages Λ G ⟩♯ → (x r s : S) → ⟨ x ∈ˢ H ⟩♯ → ⟨ Entry x r R ⟩♯ → ⟨ Entry r s G ⟩♯ → ⟨ x ⊆ˢ s ⟩♯
      stage-bound G stagesG x r s hx er es = subst ⟨_⟩♯ (bound-reading G x)
        (Induction.formula-induction H trans (unary rankStageSchema (R ∷ G ∷ []))
          (λ x hx ih → subst ⟨_⟩♯ (sym (bound-reading G x)) (at x hx (λ y hy → subst ⟨_⟩♯ (bound-reading G y) (ih y hy)))) x hx) r er s es
        where
        module Stage = Hierarchy.OnOrdinal.AtStages Λ ordΛ G stagesG using ( below )
        at : (x : S) → ⟨ x ∈ˢ H ⟩♯ → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ Bound G y ⟩♯) → ⟨ Bound G x ⟩♯
        at x hx ih r er s es y hy = rec¬¬ (y ∈ˢ s)
          (λ { (r′ , er′) → rec¬¬ (y ∈ˢ s)
            (λ { (s′ , es′) → Stage.below r′ r s y (Ranks.rank-drop R complete x y r′ r hy er′ er) es s′ es′ (ih y hy r′ er′ s′ es′) })
            (snd stagesG r′ (rank-in y r′ (trans x hx y hy) er′)) })
          (coverage y (trans x hx y hy))
