{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.SmallSets {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; unary; unary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal; SuccessorCardinal )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrderTypeSyntax 𝒮 using ( Collapse; Body )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Geology.Relations 𝒮
  using ( MembershipOn; Image; Converse; Composite; Pairs; PairsOver; SubsetAgreement; SuccessorWitnesses; SimultaneousCover; Closed; module Orders )
open import Geology.PairProperties 𝒮 using ( Bounded; Small; SmallAgreement )
import Forcing.OrdinaryOrdinals
import Forcing.SetFunctions
import Forcing.PairProperties
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.WellOrderCollapse
import Forcing.OrderTypeFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model describes using ( membership-graph; membership-reading; coded-well-order; member-ordinal; trichotomy )
  private module Functions = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( compose; inclusion )
  private module Pairs = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation; extensional )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( no-self-member )
  private module Typed = Forcing.SetFunctions.FromZFC 𝒮 model describes using ( entry-bounds )
  private module Collapses = Forcing.WellOrderCollapse.FromZFC 𝒮 model describes using ( module On; range; range-reading )
  private module Types = Forcing.OrderTypeFunctions.FromZFC 𝒮 model describes using ( inverse-injection )

  membership-order : (α C E : S) → ⟨ Ordinal α ⟩♯ → ⟨ C ⊆ˢ α ⟩♯ → ⟨ MembershipOn C E ⟩♯
    → ⟨ WellOrder C E ⟩♯
  membership-order α C E ordinal sub (_ , entries) =
    Orders.well-order-subset α (Ordinals.membership-graph α) C E
      (Ordinals.coded-well-order α ordinal) sub same
    where
    same : (x y : S) → ⟨ x ∈ˢ C ⟩♯ → ⟨ y ∈ˢ C ⟩♯ → Entry x y E ≡ Entry x y (Ordinals.membership-graph α)
    same x y hx hy = Ω♯≡
      (λ entry → subst ⟨_⟩♯ (sym (Ordinals.membership-reading α x y))
        (sub x hx , sub y hy , snd (snd (fst (entries x y) entry))))
      (λ entry → snd (entries x y)
        (hx , hy , snd (snd (subst ⟨_⟩♯ (Ordinals.membership-reading α x y) entry))))

  below-successor : (δ D β : S) → ⟨ SuccessorCardinal D δ ⟩♯ → ⟨ Ordinal β ⟩♯
    → ⟨ CardinalLE β δ ⟩♯ → ⟨ β ∈ˢ D ⟩♯
  below-successor δ D β (cardinal , hδ , _) ordinal small = rec¬¬ (β ∈ˢ D)
    (λ { (inl same) → ⊥*-rec (snd cardinal δ hδ
           (subst (λ x → ⟨ CardinalLE x δ ⟩♯) (equality-reflects β D same) small))
       ; (inr comparison) → rec¬¬ (β ∈ˢ D)
         (λ { (inl below) → below
            ; (inr above) → ⊥*-rec (snd cardinal δ hδ (compose
              (Functions.inclusion D β (ordinal-transitive β ordinal D above)) small)) })
         comparison })
    (Ordinals.trichotomy β D ordinal (fst cardinal))
    where
    compose : ⟨ CardinalLE D β ⟩♯ → ⟨ CardinalLE β δ ⟩♯ → ⟨ CardinalLE D δ ⟩♯
    compose first second = rec¬¬ (CardinalLE D δ)
      (λ { (F , injection) → rec¬¬ (CardinalLE D δ)
        (λ { (G , other) → Functions.compose D β δ F G injection other }) second }) first

  collapse-reorder : (D W W′ F : S) → ⟨ Collapse D W F ⟩♯
    → ((x y : S) → ⟨ x ∈ˢ D ⟩♯ → ⟨ y ∈ˢ D ⟩♯ → Entry x y W ≡ Entry x y W′)
    → ⟨ Collapse D W′ F ⟩♯
  collapse-reorder D W W′ F (bounded , coverage , steps) same =
    bounded , coverage , λ x t root z →
      (λ member → map¬¬ (λ { (y , hy , before , entry) → y , hy ,
        subst ⟨_⟩♯ (same y x hy (inside x t root)) before , entry }) (fst (steps x t root z) member)) ,
      (λ body → snd (steps x t root z) (map¬¬ (λ { (y , hy , before , entry) → y , hy ,
        subst ⟨_⟩♯ (sym (same y x hy (inside x t root))) before , entry }) body))
    where
    inside : (x t : S) → ⟨ Entry x t F ⟩♯ → ⟨ x ∈ˢ D ⟩♯
    inside x t = rec¬¬ (x ∈ˢ D)
      (λ { (p , hp , pair) → rec¬¬ (x ∈ˢ D)
        (λ { (x′ , rest) → rec¬¬ (x ∈ˢ D)
          (λ { (t′ , hx′ , pair′) → subst (λ v → ⟨ v ∈ˢ D ⟩♯)
            (sym (fst (Pairs.kPair-injective p x t x′ t′ pair pair′))) hx′ })
          rest })
        (bounded p hp) })

  collapse-domain : (D W F x t : S) → ⟨ Collapse D W F ⟩♯ → ⟨ Entry x t F ⟩♯ → ⟨ x ∈ˢ D ⟩♯
  collapse-domain D W F x t (bounded , _) = rec¬¬ (x ∈ˢ D)
    (λ { (p , hp , pair) → rec¬¬ (x ∈ˢ D)
      (λ { (x′ , rest) → rec¬¬ (x ∈ˢ D)
        (λ { (t′ , hx′ , pair′) → subst (λ v → ⟨ v ∈ˢ D ⟩♯)
          (sym (fst (Pairs.kPair-injective p x t x′ t′ pair pair′))) hx′ })
        rest })
      (bounded p hp) })

  module Transport (β δ f F f⁻ Wf : S) (ordinal : ⟨ Ordinal β ⟩♯) (injection : ⟨ Injection β δ f ⟩♯)
    (image : ⟨ Image f β F ⟩♯) (converse : ⟨ Converse f f⁻ ⟩♯)
    (entries : (u v : S) → Entry u v Wf
      ≡ (∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))))) where

    private
      typed = fst (fst injection)
      covering = fst (snd (fst injection))
      functional = snd (snd (fst injection))
      injective = snd injection
      transitive = fst ordinal
      irreflexive = fst (fst (snd ordinal))
      relation-transitive = fst (snd (fst (snd ordinal)))
      comparable = snd (snd (fst (snd ordinal)))
      minimum = snd (snd ordinal)

    source : (γ u : S) → ⟨ Entry γ u f ⟩♯ → ⟨ γ ∈ˢ β ⟩♯
    source γ u entry = fst (Typed.entry-bounds β δ f γ u typed entry)

    preimage : (u : S) → ⟨ u ∈ˢ F ⟩♯ → ⟨ ∃̄[ γ ∶ S ] (γ ∈ˢ β) ∧̃ Entry γ u f ⟩♯
    preimage u hu = fst (image u) hu

    same-source : (γ γ₀ u : S) → ⟨ Entry γ u f ⟩♯ → ⟨ Entry γ₀ u f ⟩♯ → γ ≡ γ₀
    same-source γ γ₀ u e e₀ = equality-reflects γ γ₀ (injective γ γ₀ u (e , e₀))

    order-reading : (γ γ′ u v : S) → ⟨ Entry γ u f ⟩♯ → ⟨ Entry γ′ v f ⟩♯
      → Entry u v Wf ≡ (γ ∈ˢ γ′)
    order-reading γ γ′ u v eu ev = entries u v ∙ Ω♯≡
      (rec¬¬ (γ ∈ˢ γ′)
        (λ { (γ₀ , rest) → rec¬¬ (γ ∈ˢ γ′)
          (λ { (γ₀′ , _ , _ , below , e₀ , e₀′) →
            subst2 (λ a b → ⟨ a ∈ˢ b ⟩♯)
              (sym (same-source γ γ₀ u eu e₀)) (sym (same-source γ′ γ₀′ v ev e₀′)) below })
          rest }))
      (λ below → ∣ γ , ∣ γ′ , source γ u eu , source γ′ v ev , below , eu , ev ∣¬¬ ∣¬¬)

    order : ⟨ WellOrder F Wf ⟩♯
    order = irreflexive-image , transitive-image , comparable-image , minimum-image
      where
      irreflexive-image : (u : S) → ⟨ u ∈ˢ F ⟩♯ → ⟨ Entry u u Wf ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      irreflexive-image u hu loop = rec¬¬ ⊥̃
        (λ { (γ , hγ , e) → irreflexive γ hγ (subst ⟨_⟩♯ (order-reading γ γ u u e e) loop) })
        (preimage u hu)

      transitive-image : (u : S) → ⟨ u ∈ˢ F ⟩♯ → (v : S) → ⟨ v ∈ˢ F ⟩♯ → (w : S) → ⟨ w ∈ˢ F ⟩♯
        → ⟨ Entry u v Wf ⟩♯ → ⟨ Entry v w Wf ⟩♯ → ⟨ Entry u w Wf ⟩♯
      transitive-image u hu v hv w hw uv vw = rec¬¬ (Entry u w Wf)
        (λ { (γ , hγ , eu) → rec¬¬ (Entry u w Wf)
          (λ { (γ′ , hγ′ , ev) → rec¬¬ (Entry u w Wf)
            (λ { (γ″ , hγ″ , ew) → subst ⟨_⟩♯ (sym (order-reading γ γ″ u w eu ew))
              (relation-transitive γ hγ γ′ hγ′ γ″ hγ″
                (subst ⟨_⟩♯ (order-reading γ γ′ u v eu ev) uv)
                (subst ⟨_⟩♯ (order-reading γ′ γ″ v w ev ew) vw)) })
            (preimage w hw) })
          (preimage v hv) })
        (preimage u hu)

      comparable-image : (u : S) → ⟨ u ∈ˢ F ⟩♯ → (v : S) → ⟨ v ∈ˢ F ⟩♯
        → ⟨ (u ≈ˢ v) ∨̄ (Entry u v Wf ∨̄ Entry v u Wf) ⟩♯
      comparable-image u hu v hv = rec¬¬ (¬¬♯ _)
        (λ { (γ , hγ , eu) → rec¬¬ (¬¬♯ _)
          (λ { (γ′ , hγ′ , ev) → map¬¬
            (λ { (inl same) → inl (functional γ u v (eu ,
                   subst (λ a → ⟨ Entry a v f ⟩♯) (sym (equality-reflects γ γ′ same)) ev))
               ; (inr comparison) → inr (map¬¬
                 (λ { (inl below) → inl (subst ⟨_⟩♯ (sym (order-reading γ γ′ u v eu ev)) below)
                    ; (inr above) → inr (subst ⟨_⟩♯ (sym (order-reading γ′ γ v u ev eu)) above) })
                 comparison) })
            (comparable γ hγ γ′ hγ′) })
          (preimage v hv) })
        (preimage u hu)

      preSchema : Formula S 3
      preSchema = ∃̇ ((var zero ∈̇ var (suc (suc zero))) ∧̇ entryAt (suc zero) zero (suc (suc (suc zero))))

      minimum-image : (D : S) → ⟨ (D ⊆ˢ F) ∧̃ (∃̄[ u ∶ S ] u ∈ˢ D) ⟩♯
        → ⟨ ∃̄[ u ∶ S ] (u ∈ˢ D) ∧̃ (∀̃[ v ∶ S ] (v ∈ˢ D) ⇒̃ (Entry v u Wf ⇒̃ ⊥̃)) ⟩♯
      minimum-image D (sub , inhabited) = rec¬¬ (¬¬♯ _)
        (λ { (γ₀ , hγ₀ , least) → rec¬¬ (¬¬♯ _)
          (λ { (u₀ , hu₀ , e₀) → ∣ u₀ , hu₀ , (λ v hv before → rec¬¬ ⊥̃
            (λ { (γ , hγ , ev) → least γ (inside γ ∣ v , hv , ev ∣¬¬)
              (subst ⟨_⟩♯ (order-reading γ γ₀ v u₀ ev e₀) before) })
            (preimage v (sub v hv))) ∣¬¬ })
          (snd (fst (reading γ₀) hγ₀)) })
        (minimum P (fst-sub , nonempty))
        where
        separated = Sets.hasSeparation β (unary preSchema (D ∷ f ∷ []))
        P = ℩ separated

        reading : (γ : S) → ⟨ (γ ∈ˢ P) ⇒̃ ((γ ∈ˢ β) ∧̃ (∃̄[ u ∶ S ] (u ∈ˢ D) ∧̃ Entry γ u f)) ⟩♯
          × ⟨ ((γ ∈ˢ β) ∧̃ (∃̄[ u ∶ S ] (u ∈ˢ D) ∧̃ Entry γ u f)) ⇒̃ (γ ∈ˢ P) ⟩♯
        reading γ = (λ h → let spec = subst ⟨_⟩♯ (℩-spec separated γ) h
                            in fst spec , subst ⟨_⟩♯ (unary-reading preSchema (D ∷ f ∷ []) γ) (snd spec)) ,
          (λ { (hγ , body) → subst ⟨_⟩♯ (sym (℩-spec separated γ))
            (hγ , subst ⟨_⟩♯ (sym (unary-reading preSchema (D ∷ f ∷ []) γ)) body) })

        inside : (γ : S) → ⟨ ∃̄[ u ∶ S ] (u ∈ˢ D) ∧̃ Entry γ u f ⟩♯ → ⟨ γ ∈ˢ P ⟩♯
        inside γ body = snd (reading γ) (rec¬¬ (γ ∈ˢ β)
          (λ { (u , _ , e) → source γ u e }) body , body)

        fst-sub : ⟨ P ⊆ˢ β ⟩♯
        fst-sub γ h = fst (fst (reading γ) h)

        nonempty : ⟨ ∃̄[ γ ∶ S ] γ ∈ˢ P ⟩♯
        nonempty = rec¬¬ (¬¬♯ _)
          (λ { (u , hu) → map¬¬ (λ { (γ , hγ , e) → γ , inside γ ∣ u , hu , e ∣¬¬ }) (preimage u (sub u hu)) })
          inhabited

    inverse-collapse : ⟨ Collapse F Wf f⁻ ⟩♯
    inverse-collapse = bounded , covered , steps
      where
      backward : (u γ : S) → ⟨ Entry u γ f⁻ ⟩♯ → ⟨ Entry γ u f ⟩♯
      backward u γ = fst (snd converse u γ)

      forward : (u γ : S) → ⟨ Entry γ u f ⟩♯ → ⟨ Entry u γ f⁻ ⟩♯
      forward u γ = snd (snd converse u γ)

      bounded : (p : S) → ⟨ p ∈ˢ f⁻ ⟩♯ → ⟨ ∃̄[ u ∶ S ] ∃̄[ γ ∶ S ] (u ∈ˢ F) ∧̃ KPair p u γ ⟩♯
      bounded p hp = rec¬¬ (¬¬♯ _)
        (λ { (u , rest) → rec¬¬ (¬¬♯ _)
          (λ { (γ , pair) → ∣ u , ∣ γ , snd (image u) ∣ γ ,
            source γ u (backward u γ ∣ p , hp , pair ∣¬¬) , backward u γ ∣ p , hp , pair ∣¬¬ ∣¬¬ ,
            pair ∣¬¬ ∣¬¬ })
          rest })
        (fst converse p hp)

      covered : (u : S) → ⟨ u ∈ˢ F ⟩♯ → ⟨ ∃̄[ γ ∶ S ] Entry u γ f⁻ ⟩♯
      covered u hu = map¬¬ (λ { (γ , _ , e) → γ , forward u γ e }) (preimage u hu)

      steps : (u t : S) → ⟨ Entry u t f⁻ ⟩♯ → (z : S)
        → ⟨ ((z ∈ˢ t) ⇒̃ Body F Wf f⁻ u z) ∧̃ (Body F Wf f⁻ u z ⇒̃ (z ∈ˢ t)) ⟩♯
      steps u t root z = into , out
        where
        et = backward u t root
        ht = source t u et

        into : ⟨ z ∈ˢ t ⟩♯ → ⟨ Body F Wf f⁻ u z ⟩♯
        into hz = map¬¬ (λ { (v , ez) → v , snd (image v) ∣ z , hz′ , ez ∣¬¬ ,
            subst ⟨_⟩♯ (sym (order-reading z t v u ez et)) hz , forward v z ez })
          (covering z hz′)
          where
          hz′ = transitive t ht z hz

        out : ⟨ Body F Wf f⁻ u z ⟩♯ → ⟨ z ∈ˢ t ⟩♯
        out = rec¬¬ (z ∈ˢ t)
          (λ { (v , _ , before , ez) → subst ⟨_⟩♯ (order-reading z t v u (backward v z ez) et) before })

  small-agreement : (M N δ θ r D A C : S)
    → ⟨ Ordinal θ ⟩♯ → ⟨ D ⊆ˢ θ ⟩♯ → ⟨ θ ⊆ˢ M ⟩♯ → ⟨ θ ⊆ˢ N ⟩♯ → ⟨ SuccessorCardinal D δ ⟩♯
    → Closed M δ → Closed N δ → ⟨ SubsetAgreement M δ r ⟩♯ → ⟨ SubsetAgreement N δ r ⟩♯
    → ⟨ SuccessorWitnesses M δ D ⟩♯
    → ⟨ A ∈ˢ M ⟩♯ → ⟨ A ⊆ˢ C ⟩♯ → ⟨ C ∈ˢ M ⟩♯ → ⟨ C ∈ˢ N ⟩♯ → ⟨ Bounded θ C ⟩♯ → ⟨ CardinalLE C δ ⟩♯
    → ⟨ A ∈ˢ N ⟩♯
  small-agreement M N δ θ r D A C ordθ Dθ θM θN successor closedM closedN agreeM agreeN witnesses
    hA AC hCM hCN boundedC smallC = rec¬¬ (A ∈ˢ N)
      (λ { (α , hα , Cα) → rec¬¬ (A ∈ˢ N)
        (λ { (E , hE , memE) → rec¬¬ (A ∈ˢ N)
          (λ { (c , hc , colc) → stage₁ α hα Cα E hE memE c hc colc })
          (CM.collapses C E hCM hE (wo α hα Cα E memE) smallC) })
        (CM.memberships C hCM) })
      boundedC
    where
    module CM = Closed closedM
    module CN = Closed closedN

    wo : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ C ⊆ˢ α ⟩♯ → (E : S) → ⟨ MembershipOn C E ⟩♯ → ⟨ WellOrder C E ⟩♯
    wo α hα Cα E memE = membership-order α C E (Ordinals.member-ordinal θ α ordθ hα) Cα memE

    into-r : (x : S) → ⟨ (x ⊆ˢ δ) ∨̄ PairsOver δ x ⟩♯ → ⟨ x ∈ˢ M ⟩♯ → ⟨ x ∈ˢ N ⟩♯
    into-r x kind hx = snd (agreeN x kind) (fst (agreeM x kind) hx)

    stage₁ : (α : S) → ⟨ α ∈ˢ θ ⟩♯ → ⟨ C ⊆ˢ α ⟩♯ → (E : S) → ⟨ E ∈ˢ M ⟩♯ → ⟨ MembershipOn C E ⟩♯
      → (c : S) → ⟨ c ∈ˢ M ⟩♯ → ⟨ Collapse C E c ⟩♯ → ⟨ A ∈ˢ N ⟩♯
    stage₁ α hα Cα E hE memE c hc colc = rec¬¬ (A ∈ˢ N) stage₂
      (witnesses β hβD)
      where
      woE = wo α hα Cα E memE
      module OnC = Collapses.On C E woE using ( graph-from-collapse; collapse-unique; module FromGraph )
      module Gc = OnC.FromGraph c (OnC.graph-from-collapse c colc) (fst (snd colc)) using ( range-ordinal; injective )
      β = Collapses.range c

      ordβ : ⟨ Ordinal β ⟩♯
      ordβ = Gc.range-ordinal

      smallβ : ⟨ CardinalLE β δ ⟩♯
      smallβ = rec¬¬ (CardinalLE β δ)
        (λ { (F₀ , injection₀) → rec¬¬ (CardinalLE β δ)
          (λ { (G₀ , injection₁) → Functions.compose β C δ F₀ G₀ injection₀ injection₁ }) smallC })
        (Types.inverse-injection C E β C woE (λ x hx → hx)
          (ordβ , ∣ c , colc , (λ t → (λ h → subst ⟨_⟩♯ (Collapses.range-reading c t) h) ,
            (λ h → subst ⟨_⟩♯ (sym (Collapses.range-reading c t)) h)) ∣¬¬))

      hβD = below-successor δ D β successor ordβ smallβ
      hβM = θM β (Dθ β hβD)
      hβN = θN β (Dθ β hβD)

      stage₂ : Σ[ f ∶ S ] ⟨ (f ∈ˢ M) ∧̃ Injection β δ f ⟩♯ → ⟨ A ∈ˢ N ⟩♯
      stage₂ (f , hf , injf) = rec¬¬ (A ∈ˢ N)
        (λ { (A′ , hA′ , imA′) → rec¬¬ (A ∈ˢ N)
          (λ { (a , ha , ima) → rec¬¬ (A ∈ˢ N)
            (λ { (F , hF , imF) → rec¬¬ (A ∈ˢ N)
              (λ { (Eβ , hEβ , memβ) → rec¬¬ (A ∈ˢ N)
                (λ { (f⁻ , hf⁻ , convf) → rec¬¬ (A ∈ˢ N)
                  (λ { (t₁ , ht₁ , comp₁) → rec¬¬ (A ∈ˢ N)
                    (λ { (Wf , hWf , comp₂) →
                      stage₃ A′ imA′ a ha ima F hF imF f⁻ convf Wf hWf
                        (entries Eβ memβ f⁻ convf t₁ comp₁ Wf comp₂) (fst comp₂) })
                    (CM.composites t₁ f ht₁ hf) })
                  (CM.composites f⁻ Eβ hf⁻ hEβ) })
                (CM.converses f hf) })
              (CM.memberships β hβM) })
            (CM.images f β hf hβM) })
          (CM.images f A′ hf hA′) })
        (CM.images c A hc hA)
        where
        typedf = fst (fst injf)

        value-in : (x y : S) → ⟨ Entry x y f ⟩♯ → ⟨ y ∈ˢ δ ⟩♯
        value-in x y e = snd (Typed.entry-bounds β δ f x y typedf e)

        entries : (Eβ : S) → ⟨ MembershipOn β Eβ ⟩♯ → (f⁻ : S) → ⟨ Converse f f⁻ ⟩♯
          → (t₁ : S) → ⟨ Composite f⁻ Eβ t₁ ⟩♯ → (Wf : S) → ⟨ Composite t₁ f Wf ⟩♯
          → (u v : S) → Entry u v Wf
            ≡ (∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))))
        entries Eβ memβ f⁻ convf t₁ comp₁ Wf comp₂ u v = Ω♯≡ out into
          where
          out : ⟨ Entry u v Wf ⟩♯
            → ⟨ ∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))) ⟩♯
          out entry = rec¬¬ (∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))))
            (λ { (γ′ , e₁ , ev) → rec¬¬ (∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))))
              (λ { (γ , eu , eβ) → let member = fst (snd memβ γ γ′) eβ in
                ∣ γ , ∣ γ′ , fst member , fst (snd member) , snd (snd member) ,
                  fst (snd convf u γ) eu , ev ∣¬¬ ∣¬¬ })
              (fst (snd comp₁ u γ′) e₁) })
            (fst (snd comp₂ u v) entry)

          into : ⟨ ∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f))) ⟩♯
            → ⟨ Entry u v Wf ⟩♯
          into = rec¬¬ (Entry u v Wf)
            (λ { (γ , rest) → rec¬¬ (Entry u v Wf)
              (λ { (γ′ , hγ , hγ′ , below , eu , ev) → snd (snd comp₂ u v)
                ∣ γ′ , snd (snd comp₁ u γ′) ∣ γ , snd (snd convf u γ) eu ,
                  snd (snd memβ γ γ′) (hγ , hγ′ , below) ∣¬¬ , ev ∣¬¬ })
              rest })

        stage₃ : (A′ : S) → ⟨ Image c A A′ ⟩♯ → (a : S) → ⟨ a ∈ˢ M ⟩♯ → ⟨ Image f A′ a ⟩♯
          → (F : S) → ⟨ F ∈ˢ M ⟩♯ → ⟨ Image f β F ⟩♯ → (f⁻ : S) → ⟨ Converse f f⁻ ⟩♯
          → (Wf : S) → ⟨ Wf ∈ˢ M ⟩♯
          → ((u v : S) → Entry u v Wf
            ≡ (∃̄[ γ ∶ S ] ∃̄[ γ′ ∶ S ] (γ ∈ˢ β) ∧̃ ((γ′ ∈ˢ β) ∧̃ ((γ ∈ˢ γ′) ∧̃ (Entry γ u f ∧̃ Entry γ′ v f)))))
          → ⟨ Pairs Wf ⟩♯ → ⟨ A ∈ˢ N ⟩♯
        stage₃ A′ imA′ a ha ima F hF imF f⁻ convf Wf hWf entriesW pairsW = rec¬¬ (A ∈ˢ N)
          (λ { (g , hg , colg) → rec¬¬ (A ∈ˢ N)
            (λ { (E′ , hE′ , memE′) → rec¬¬ (A ∈ˢ N)
              (λ { (c′ , hc′ , colc′) → stage₄ g hg colg E′ memE′ c′ hc′ colc′ })
              (CN.collapses C E′ hCN hE′ (wo α hα Cα E′ memE′) smallC) })
            (CN.memberships C hCN) })
          (CN.collapses F Wf hFN hWfN T.order
            (Functions.inclusion F δ (λ y hy → rec¬¬ (y ∈ˢ δ)
              (λ { (x , hx , entry) → snd (Typed.entry-bounds β δ f x y typedf entry) })
              (fst (imF y) hy))))
          where
          module T = Transport β δ f F f⁻ Wf ordβ injf imF convf entriesW using ( order; inverse-collapse; same-source; preimage )
          module OnF = Collapses.On F Wf T.order using ( collapse-unique )

          haN : ⟨ a ∈ˢ N ⟩♯
          haN = into-r a ∣ inl (λ y hy → rec¬¬ (y ∈ˢ δ)
            (λ { (x , _ , e) → value-in x y e }) (fst (ima y) hy)) ∣¬¬ ha

          hFN : ⟨ F ∈ˢ N ⟩♯
          hFN = into-r F ∣ inl (λ y hy → rec¬¬ (y ∈ˢ δ)
            (λ { (x , _ , e) → value-in x y e }) (fst (imF y) hy)) ∣¬¬ hF

          hWfN : ⟨ Wf ∈ˢ N ⟩♯
          hWfN = into-r Wf ∣ inr over ∣¬¬ hWf
            where
            over : ⟨ PairsOver δ Wf ⟩♯
            over p hp = rec¬¬ target
              (λ { (u , rest) → rec¬¬ target
                (λ { (v , pair) → rec¬¬ target
                  (λ { (γ , rest′) → rec¬¬ target
                    (λ { (γ′ , _ , _ , _ , eu , ev) → ∣ u , ∣ v , value-in γ u eu , value-in γ′ v ev , pair ∣¬¬ ∣¬¬ })
                    rest′ })
                  (subst ⟨_⟩♯ (entriesW u v) ∣ p , hp , pair ∣¬¬) })
                rest })
              (pairsW p hp)
              where
              target = ∃̄[ x ∶ S ] ∃̄[ y ∶ S ] (x ∈ˢ δ) ∧̃ ((y ∈ˢ δ) ∧̃ KPair p x y)

          stage₄ : (g : S) → ⟨ g ∈ˢ N ⟩♯ → ⟨ Collapse F Wf g ⟩♯ → (E′ : S) → ⟨ MembershipOn C E′ ⟩♯
            → (c′ : S) → ⟨ c′ ∈ˢ N ⟩♯ → ⟨ Collapse C E′ c′ ⟩♯ → ⟨ A ∈ˢ N ⟩♯
          stage₄ g hg colg E′ memE′ c′ hc′ colc′ = rec¬¬ (A ∈ˢ N)
            (λ { (A″ , hA″ , imA″) → rec¬¬ (A ∈ˢ N)
              (λ { (c′⁻ , hc′⁻ , convc′) → rec¬¬ (A ∈ˢ N)
                (λ { (A* , hA* , imA*) → subst (λ X → ⟨ X ∈ˢ N ⟩♯)
                  (Sets.extensional (λ y → Ω♯≡ (forward A″ imA″ c′⁻ convc′ A* imA* y)
                    (backward A″ imA″ c′⁻ convc′ A* imA* y))) hA* })
                (CN.images c′⁻ A″ hc′⁻ hA″) })
              (CN.converses c′ hc′) })
            (CN.images g a hg haN)
            where
            woE′ = wo α hα Cα E′ memE′
            module OnC′ = Collapses.On C E′ woE′ using ( collapse-unique )

            sameE : (x y : S) → ⟨ x ∈ˢ C ⟩♯ → ⟨ y ∈ˢ C ⟩♯ → Entry x y E ≡ Entry x y E′
            sameE x y hx hy = Ω♯≡
              (λ e → snd (snd memE′ x y) (fst (snd memE x y) e))
              (λ e → snd (snd memE x y) (fst (snd memE′ x y) e))

            colc″ : ⟨ Collapse C E′ c ⟩♯
            colc″ = collapse-reorder C E E′ c colc sameE

            c-c′ : (x s : S) → ⟨ Entry x s c ⟩♯ → ⟨ Entry x s c′ ⟩♯
            c-c′ x s e = rec¬¬ (Entry x s c′)
              (λ { (s′ , e′) → subst (λ v → ⟨ Entry x v c′ ⟩♯)
                (sym (OnC′.collapse-unique c c′ x s s′ colc″ colc′ e e′)) e′ })
              (fst (snd colc′) x (inside x s e))
              where
              inside : (x s : S) → ⟨ Entry x s c ⟩♯ → ⟨ x ∈ˢ C ⟩♯
              inside x s e = rec¬¬ (x ∈ˢ C)
                (λ { (p , hp , pair) → rec¬¬ (x ∈ˢ C)
                  (λ { (x′ , rest) → rec¬¬ (x ∈ˢ C)
                    (λ { (t′ , hx′ , pair′) → subst (λ v → ⟨ v ∈ˢ C ⟩♯)
                      (sym (fst (Pairs.kPair-injective p x s x′ t′ pair pair′))) hx′ })
                    rest })
                  (fst colc p hp) })
                e

            c′-c : (x s : S) → ⟨ x ∈ˢ C ⟩♯ → ⟨ Entry x s c′ ⟩♯ → ⟨ Entry x s c ⟩♯
            c′-c x s hx e′ = rec¬¬ (Entry x s c)
              (λ { (s₀ , e₀) → subst (λ v → ⟨ Entry x v c ⟩♯)
                (OnC′.collapse-unique c c′ x s₀ s colc″ colc′ e₀ e′) e₀ })
              (fst (snd colc) x hx)

            g-f : (u s : S) → ⟨ Entry u s g ⟩♯ → ⟨ Entry s u f ⟩♯
            g-f u s e = rec¬¬ (Entry s u f)
              (λ { (s′ , e′) → subst (λ v → ⟨ Entry v u f ⟩♯)
                (sym (OnF.collapse-unique g f⁻ u s s′ colg T.inverse-collapse e e′))
                (fst (snd convf u s′) e′) })
              (fst (snd T.inverse-collapse) u (inF u s e))
              where
              inF : (u s : S) → ⟨ Entry u s g ⟩♯ → ⟨ u ∈ˢ F ⟩♯
              inF u s e = rec¬¬ (u ∈ˢ F)
                (λ { (p , hp , pair) → rec¬¬ (u ∈ˢ F)
                  (λ { (u′ , rest) → rec¬¬ (u ∈ˢ F)
                    (λ { (t′ , hu′ , pair′) → subst (λ v → ⟨ v ∈ˢ F ⟩♯)
                      (sym (fst (Pairs.kPair-injective p u s u′ t′ pair pair′))) hu′ })
                    rest })
                  (fst colg p hp) })
                e

            f-g : (u s : S) → ⟨ s ∈ˢ β ⟩♯ → ⟨ Entry s u f ⟩♯ → ⟨ Entry u s g ⟩♯
            f-g u s hs e = rec¬¬ (Entry u s g)
              (λ { (s′ , e′) → subst (λ v → ⟨ Entry u v g ⟩♯)
                (sym (T.same-source s s′ u e (g-f u s′ e′))) e′ })
              (fst (snd colg) u (snd (imF u) ∣ s , hs , e ∣¬¬))

            forward : (A″ : S) → ⟨ Image g a A″ ⟩♯ → (c′⁻ : S) → ⟨ Converse c′ c′⁻ ⟩♯
              → (A* : S) → ⟨ Image c′⁻ A″ A* ⟩♯ → (y : S) → ⟨ y ∈ˢ A* ⟩♯ → ⟨ y ∈ˢ A ⟩♯
            forward A″ imA″ c′⁻ convc′ A* imA* y hy = rec¬¬ (y ∈ˢ A)
              (λ { (s , hs , es) → rec¬¬ (y ∈ˢ A)
                (λ { (u , hu , eg) → rec¬¬ (y ∈ˢ A)
                  (λ { (s₀ , hs₀ , ef₀) → rec¬¬ (y ∈ˢ A)
                    (λ { (y₀ , hy₀ , ec₀) →
                      let s₀≡s = T.same-source s₀ s u ef₀ (g-f u s eg)
                          ec′ = fst (snd convc′ s y) es
                          ey = c′-c y s (collapse-domain C E′ c′ y s colc′ ec′) ec′
                      in subst (λ v → ⟨ v ∈ˢ A ⟩♯)
                        (Gc.injective y₀ y s₀ s ec₀ ey s₀≡s) hy₀ })
                    (fst (imA′ s₀) hs₀) })
                  (fst (ima u) hu) })
                (fst (imA″ s) hs) })
              (fst (imA* y) hy)

            backward : (A″ : S) → ⟨ Image g a A″ ⟩♯ → (c′⁻ : S) → ⟨ Converse c′ c′⁻ ⟩♯
              → (A* : S) → ⟨ Image c′⁻ A″ A* ⟩♯ → (y : S) → ⟨ y ∈ˢ A ⟩♯ → ⟨ y ∈ˢ A* ⟩♯
            backward A″ imA″ c′⁻ convc′ A* imA* y hy = rec¬¬ (y ∈ˢ A*)
              (λ { (s , ec) → rec¬¬ (y ∈ˢ A*)
                (λ { (u , ef) → snd (imA* y) ∣ s ,
                  snd (imA″ s) ∣ u , snd (ima u) ∣ s , snd (imA′ s) ∣ y , hy , ec ∣¬¬ , ef ∣¬¬ ,
                    f-g u s (sβ s y ec) ef ∣¬¬ ,
                  snd (snd convc′ s y) (c-c′ y s ec) ∣¬¬ })
                (fst (snd (fst injf)) s (sβ s y ec)) })
              (fst (snd colc) y (AC y hy))
              where
              sβ : (s y : S) → ⟨ Entry y s c ⟩♯ → ⟨ s ∈ˢ β ⟩♯
              sβ s y e = subst ⟨_⟩♯ (sym (Collapses.range-reading c s)) ∣ y , e ∣¬¬

  small-sets : (M N δ θ r D : S)
    → ⟨ Ordinal θ ⟩♯ → ⟨ D ⊆ˢ θ ⟩♯ → ⟨ θ ⊆ˢ M ⟩♯ → ⟨ θ ⊆ˢ N ⟩♯ → ⟨ SuccessorCardinal D δ ⟩♯
    → Closed M δ → Closed N δ → ⟨ SubsetAgreement M δ r ⟩♯ → ⟨ SubsetAgreement N δ r ⟩♯
    → ⟨ SuccessorWitnesses M δ D ⟩♯ → ⟨ SimultaneousCover M N δ θ ⟩♯
    → ⟨ SmallAgreement M N δ θ ⟩♯
  small-sets M N δ θ r D ordθ Dθ θM θN successor closedM closedN agreeM agreeN witnesses cover
    A bounded hA small = rec¬¬ (A ∈ˢ N)
      (λ { (C , hCM , hCN , AC , boundedC , smallC) →
        small-agreement M N δ θ r D A C ordθ Dθ θM θN successor closedM closedN agreeM agreeN
          witnesses hA AC hCM hCN boundedC smallC })
      (cover A bounded small)
