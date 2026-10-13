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
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive; ordinalAt )
open import Forcing.HartogsSyntax 𝒮 using ( Hartogs; hartogsAt )
open import Forcing.FunctionSyntax 𝒮 using ( CardinalLE )
open import Forcing.RecursionSyntax 𝒮 using ( Result; Domain; Compatible; Operator )
open import Geology.SimultaneousCover 𝒮 using ( Covered; coveredAt )
open import Geology.GroundCoding 𝒮 using ( CodingClosed )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.RecursionSyntax 𝒮 using ( Graph; Coverage )
open import Forcing.GroundHierarchy 𝒮 using ( CumulativeStep; cumulativeStep; Layer; vstageAt; vstage-reading )
open import Forcing.GroundHierarchy 𝒮 public using ( VStage )
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.BoundedInduction
import Forcing.BoundedRecursion
import Forcing.AxiomSyntax
import Forcing.OrdinaryHartogs
import Forcing.GraphOperations
import Forcing.SetFunctions
import Forcing.GroundHierarchy

open import Forcing.Extraction 𝒮 using ( rec≡; DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Stages : S → S → Ω♯ (ℓ-suc ℓ)
Stages D G = Graph D cumulativeStep G ∧̃ Coverage G D

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three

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
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( successor; successor-spec; successor-unique )
  private module Induction = Forcing.BoundedInduction.FromZFC 𝒮 model describes using ( formula-induction )
  private module Hierarchy = Forcing.GroundHierarchy.FromZFC 𝒮 model describes using ( module OnOrdinal; vstage-total; vstage-unique; vstage-match; rank-stage )
  open Hierarchy using ( vstage-total; vstage-unique )
  open Hierarchy public using ( vstage-match; rank-stage )
  private module SetsAll = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasPair; hasSeparation; hasUnion )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes SetsAll.hasPair SetsAll.hasSeparation SetsAll.hasUnion using ( range; range-reading; entry-range; union; union-reading; insert; insert-reading )
  private module Hart = Forcing.OrdinaryHartogs.FromZFC 𝒮 model describes using ( hartogs; hartogs-law; hartogs-unique )
  private module OrdinalsMore = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( from-ordinal-members; union-ordinal )
  private module NaturalsMore = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω; omega-transitive; omega-successor; no-self-member; omega-zero; zero-set; successor-spec )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( inclusion; compose )

  private
    absurd : ∀ {ℓa} {A : Type ℓa} → ⟨ ⊥̃ {ℓ} ⟩♯ → A
    absurd = ⊥*-rec

    bodySchema : Formula S 4
    bodySchema = (var zero ∈̇ var one) ∨̇ coveredAt two three zero

    ordSchema : Formula S 2
    ordSchema = ∀̇ (entryAt one zero two ⇒̇ ordinalAt zero)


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
