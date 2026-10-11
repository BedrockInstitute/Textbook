{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.Lexicographic {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( null∥∥♯; isSheaf; ⟨_⟩♯; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; unary; unary-reading )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.WellOrder 𝒮 using ( WellOrder )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryOrdinals
import Forcing.OrdinaryNaturals
import Forcing.GraphOperations
import Forcing.ProductBounds
import Forcing.PairProperties
import Forcing.Foundation

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

LexLess : S → S → S → S → Ω♯⁺ ℓ
LexLess R W u v = ∃̃[ α ∶ S ] ∃̃[ β ∶ S ] Entry u α R ∧̃ (Entry v β R ∧̃ ((α ∈ˢ β) ∨̃ ((α ≈ˢ β) ∧̃ Entry u v W)))

private
  one : ∀ {n} → Fin (2 + n)
  one = suc zero
  two : ∀ {n} → Fin (3 + n)
  two = suc one
  three : ∀ {n} → Fin (4 + n)
  three = suc two
  four : ∀ {n} → Fin (5 + n)
  four = suc three
  five : ∀ {n} → Fin (6 + n)
  five = suc four

  lexAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
  lexAt R W u v = ∃̇ (∃̇ (entryAt (suc (suc u)) one (suc (suc R)) ∧̇ (entryAt (suc (suc v)) zero (suc (suc R))
    ∧̇ ((var one ∈̇ var zero) ∨̇ ((var one ≐ var zero) ∧̇ entryAt (suc (suc u)) (suc (suc v)) (suc (suc W)))))))

  pairSchema : Formula S 3
  pairSchema = ∃̇ (∃̇ (kPairAt two one zero ∧̇ lexAt three four one zero))

  rankSchema : Formula S 3
  rankSchema = ∃̇∈ (var one) (entryAt zero one three)

  levelSchema : Formula S 3
  levelSchema = entryAt zero one two

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model sheafS using ( hasPair; hasSeparation; hasUnion; hasFoundation )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( range; range-reading; entry-range )
  private module Products = Forcing.ProductBounds.FromZFC 𝒮 model sheafS using ( cartesian; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 equality-reflects equality-realizes using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromZFC 𝒮 model sheafS nr using ( trichotomy )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model sheafS using ( no-self-member )

  private
    absurd : {A : Type ℓ} → ⟨ ⊥̃ ⟩♯ → A
    absurd = ⊥*-rec

  module OnOrder (t W R : S) (order : ⟨ WellOrder t W ⟩♯)
    (total : (u : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ ∃̃[ α ∶ S ] Entry u α R ⟩♯)
    (functional : (u α β : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry u β R ⟩♯ → α ≡ β)
    (ordinals : (u α : S) → ⟨ Entry u α R ⟩♯ → ⟨ Ordinal α ⟩♯) where

    private
      supplier = Sets.hasSeparation (Products.cartesian t t) (unary pairSchema (R ∷ W ∷ []))
      irreflexiveW = fst order
      transitiveW = fst (snd order)
      comparableW = fst (snd (snd order))
      minimumW = snd (snd (snd order))

    L : S
    L = ℩ supplier

    private
      reading : (q : S) → (q ∈ˢ L) ≡ ((q ∈ˢ Products.cartesian t t) ∧̃ (∃̃[ u ∶ S ] ∃̃[ v ∶ S ] KPair q u v ∧̃ LexLess R W u v))
      reading q = ℩-spec supplier q ∙ cong ((q ∈ˢ Products.cartesian t t) ∧̃_) (unary-reading pairSchema (R ∷ W ∷ []) q)

    entry-out : (u v : S) → ⟨ Entry u v L ⟩♯ → ⟨ (u ∈ˢ t) ∧̃ ((v ∈ˢ t) ∧̃ LexLess R W u v) ⟩♯
    entry-out u v = recΩ Goal (λ { (q , hq , pair) → at q (subst ⟨_⟩♯ (reading q) hq) pair })
      where
      Goal : Ω♯⁺ ℓ
      Goal = (u ∈ˢ t) ∧̃ ((v ∈ˢ t) ∧̃ LexLess R W u v)
      at : (q : S) → ⟨ (q ∈ˢ Products.cartesian t t) ∧̃ (∃̃[ u ∶ S ] ∃̃[ v ∶ S ] KPair q u v ∧̃ LexLess R W u v) ⟩♯ → ⟨ KPair q u v ⟩♯ → ⟨ Goal ⟩♯
      at q (product , body) pair = recΩ Goal
        (λ { (a , ha , rest) → recΩ Goal
          (λ { (b , hb , pairAB) → recΩ Goal
            (λ { (u′ , rest′) → recΩ Goal
              (λ { (v′ , pair′ , less) →
                let first = Equality.kPair-injective q a b u v pairAB pair
                    second = Equality.kPair-injective q u′ v′ u v pair′ pair
                in subst (λ w → ⟨ w ∈ˢ t ⟩♯) (fst first) ha , subst (λ w → ⟨ w ∈ˢ t ⟩♯) (snd first) hb ,
                   subst (λ w → ⟨ LexLess R W u w ⟩♯) (snd second) (subst (λ w → ⟨ LexLess R W w v′ ⟩♯) (fst second) less) })
              rest′ })
            body })
          rest })
        (subst ⟨_⟩♯ (Products.cartesian-reading t t q) product)

    entry-in : (u v : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ v ∈ˢ t ⟩♯ → ⟨ LexLess R W u v ⟩♯ → ⟨ Entry u v L ⟩♯
    entry-in u v hu hv less = ∣ Pairing.ordered u v ,
      subst ⟨_⟩♯ (sym (reading (Pairing.ordered u v)))
        (subst ⟨_⟩♯ (sym (Products.cartesian-reading t t (Pairing.ordered u v))) ∣ u , hu , ∣ v , hv , Pairing.ordered-pair u v ∣♯ ∣♯ ,
         ∣ u , ∣ v , Pairing.ordered-pair u v , less ∣♯ ∣♯) ,
      Pairing.ordered-pair u v ∣♯

    private
      Unpacked : S → S → Type (ℓ-suc ℓ)
      Unpacked u v = Σ[ α ∶ S ] Σ[ β ∶ S ] ⟨ Entry u α R ⟩♯ × ⟨ Entry v β R ⟩♯ × ⟨ (α ∈ˢ β) ∨̃ ((α ≈ˢ β) ∧̃ Entry u v W) ⟩♯

      unpack : {P : Ω♯⁺ ℓ} (u v : S) → ⟨ LexLess R W u v ⟩♯ → (Unpacked u v → ⟨ P ⟩♯) → ⟨ P ⟩♯
      unpack {P} u v less k = recΩ P
        (λ { (α , rest) → recΩ P (λ { (β , eα , eβ , which) → k (α , β , eα , eβ , which) }) rest }) less

      irreflexive : (u : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ Entry u u L ⟩♯ → ⟨ ⊥̃ ⟩♯
      irreflexive u hu entry = unpack {⊥̃} u u (snd (snd (entry-out u u entry)))
        (λ { (α , β , eα , eβ , which) → recΩ ⊥̃
          (λ { (inl αβ) → Naturals.no-self-member α (subst (λ w → ⟨ α ∈ˢ w ⟩♯) (sym (functional u α β eα eβ)) αβ)
             ; (inr (_ , self)) → irreflexiveW u hu self })
          which })

      transitive : (u v w : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ v ∈ˢ t ⟩♯ → ⟨ w ∈ˢ t ⟩♯ → ⟨ Entry u v L ⟩♯ → ⟨ Entry v w L ⟩♯ → ⟨ Entry u w L ⟩♯
      transitive u v w hu hv hw uv vw = entry-in u w hu hw
        (unpack {LexLess R W u w} u v (snd (snd (entry-out u v uv)))
          (λ { (α , β , eα , eβ , first) → unpack {LexLess R W u w} v w (snd (snd (entry-out v w vw)))
            (λ { (β′ , γ , eβ′ , eγ , second) → combine α β γ eα eγ (functional v β β′ eβ eβ′) first second }) }))
        where
        combine : (α β γ : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry w γ R ⟩♯ → {β′ : S} → β ≡ β′
          → ⟨ (α ∈ˢ β) ∨̃ ((α ≈ˢ β) ∧̃ Entry u v W) ⟩♯ → ⟨ (β′ ∈ˢ γ) ∨̃ ((β′ ≈ˢ γ) ∧̃ Entry v w W) ⟩♯ → ⟨ LexLess R W u w ⟩♯
        combine α β γ eα eγ {β′} ββ′ first second = recΩ (LexLess R W u w)
          (λ { (inl αβ) → recΩ (LexLess R W u w)
                 (λ { (inl βγ) → ∣ α , ∣ γ , eα , eγ , ∣ inl (ordinal-transitive γ (ordinals w γ eγ) β′ βγ α (subst (λ x → ⟨ α ∈ˢ x ⟩♯) ββ′ αβ)) ∣♯ ∣♯ ∣♯
                    ; (inr (βγ , _)) → ∣ α , ∣ γ , eα , eγ , ∣ inl (subst (λ x → ⟨ α ∈ˢ x ⟩♯) (ββ′ ∙ equality-reflects β′ γ βγ) αβ) ∣♯ ∣♯ ∣♯ })
                 second
             ; (inr (αβ , Wuv)) → recΩ (LexLess R W u w)
                 (λ { (inl βγ) → ∣ α , ∣ γ , eα , eγ , ∣ inl (subst (λ x → ⟨ x ∈ˢ γ ⟩♯) (sym (equality-reflects α β αβ ∙ ββ′)) βγ) ∣♯ ∣♯ ∣♯
                    ; (inr (βγ , Wvw)) → ∣ α , ∣ γ , eα , eγ , ∣ inr (equality-realizes α γ (equality-reflects α β αβ ∙ ββ′ ∙ equality-reflects β′ γ βγ) ,
                        transitiveW u hu v hv w hw Wuv Wvw) ∣♯ ∣♯ ∣♯ })
                 second })
          first

      comparable : (u v : S) → ⟨ u ∈ˢ t ⟩♯ → ⟨ v ∈ˢ t ⟩♯ → ⟨ (u ≈ˢ v) ∨̃ (Entry u v L ∨̃ Entry v u L) ⟩♯
      comparable u v hu hv = recΩ Goal
        (λ { (α , eα) → recΩ Goal (λ { (β , eβ) → at α β eα eβ }) (total v hv) })
        (total u hu)
        where
        Goal : Ω♯⁺ ℓ
        Goal = (u ≈ˢ v) ∨̃ (Entry u v L ∨̃ Entry v u L)
        forward : (α β : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry v β R ⟩♯ → ⟨ (α ∈ˢ β) ∨̃ ((α ≈ˢ β) ∧̃ Entry u v W) ⟩♯ → ⟨ Goal ⟩♯
        forward α β eα eβ which = ∣ inr ∣ inl (entry-in u v hu hv ∣ α , ∣ β , eα , eβ , which ∣♯ ∣♯) ∣♯ ∣♯
        backward : (α β : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry v β R ⟩♯ → ⟨ (β ∈ˢ α) ∨̃ ((β ≈ˢ α) ∧̃ Entry v u W) ⟩♯ → ⟨ Goal ⟩♯
        backward α β eα eβ which = ∣ inr ∣ inr (entry-in v u hv hu ∣ β , ∣ α , eβ , eα , which ∣♯ ∣♯) ∣♯ ∣♯
        at : (α β : S) → ⟨ Entry u α R ⟩♯ → ⟨ Entry v β R ⟩♯ → ⟨ Goal ⟩♯
        at α β eα eβ = recΩ Goal
          (λ { (inl same) → recΩ Goal
                 (λ { (inl uv) → ∣ inl uv ∣♯
                    ; (inr rest) → recΩ Goal
                      (λ { (inl Wuv) → forward α β eα eβ ∣ inr (same , Wuv) ∣♯
                         ; (inr Wvu) → backward α β eα eβ ∣ inr (equality-realizes β α (sym (equality-reflects α β same)) , Wvu) ∣♯ })
                      rest })
                 (comparableW u hu v hv)
             ; (inr rest) → recΩ Goal
               (λ { (inl αβ) → forward α β eα eβ ∣ inl αβ ∣♯
                  ; (inr βα) → backward α β eα eβ ∣ inl βα ∣♯ })
               rest })
          (Ordinals.trichotomy α β (ordinals u α eα) (ordinals v β eβ))

      Least : S → Ω♯⁺ ℓ
      Least Y = ∃̃[ m ∶ S ] (m ∈ˢ Y) ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ Y) ⇒̃ (Entry y m L ⇒̃ ⊥̃))

      minimum : (Y : S) → ⟨ (Y ⊆ˢ t) ∧̃ (∃̃[ x ∶ S ] x ∈ˢ Y) ⟩♯ → ⟨ Least Y ⟩♯
      minimum Y (sub , inhabited) = recΩ (Least Y)
        (λ { (α₀ , hα₀ , lowest) → at α₀ (subst ⟨_⟩♯ (ranks-reading α₀) hα₀) lowest })
        (Sets.hasFoundation ranks (rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          (λ { (y , hy) → map♯ (λ { (α , eα) → α , subst ⟨_⟩♯ (sym (ranks-reading α))
            (Graphs.entry-range R y α eα , ∣ y , hy , eα ∣♯) }) (total y (sub y hy)) })
          inhabited))
        where
        rankSupplier = Sets.hasSeparation (Graphs.range R) (unary rankSchema (Y ∷ R ∷ []))
        ranks = ℩ rankSupplier
        ranks-reading : (α : S) → (α ∈ˢ ranks) ≡ ((α ∈ˢ Graphs.range R) ∧̃ (∃̃[ y ∶ S ] (y ∈ˢ Y) ∧̃ Entry y α R))
        ranks-reading α = ℩-spec rankSupplier α ∙ cong ((α ∈ˢ Graphs.range R) ∧̃_) (unary-reading rankSchema (Y ∷ R ∷ []) α)
        at : (α₀ : S) → ⟨ (α₀ ∈ˢ Graphs.range R) ∧̃ (∃̃[ y ∶ S ] (y ∈ˢ Y) ∧̃ Entry y α₀ R) ⟩♯
          → ⟨ ∀̃[ β ∶ S ] (β ∈ˢ ranks) ⇒̃ ((β ∈ˢ α₀) ⇒̃ ⊥̃) ⟩♯ → ⟨ Least Y ⟩♯
        at α₀ (_ , witness) lowest = recΩ (Least Y)
          (λ { (m , hm , least) → let (mY , em) = subst ⟨_⟩♯ (level-reading m) hm in
            ∣ m , mY , (λ y hy entry → unpack {⊥̃} y m (snd (snd (entry-out y m entry)))
              (λ { (α , β , eα , eβ , which) → recΩ ⊥̃
                (λ { (inl αβ) → lowest α (subst ⟨_⟩♯ (sym (ranks-reading α)) (Graphs.entry-range R y α eα , ∣ y , hy , eα ∣♯))
                       (subst (λ w → ⟨ α ∈ˢ w ⟩♯) (sym (functional m α₀ β em eβ)) αβ)
                   ; (inr (αβ , Wym)) → least y (subst ⟨_⟩♯ (sym (level-reading y))
                       (hy , subst (λ w → ⟨ Entry y w R ⟩♯) (equality-reflects α β αβ ∙ sym (functional m α₀ β em eβ)) eα)) Wym })
                which })) ∣♯ })
          (minimumW level ((λ y hy → sub y (fst (subst ⟨_⟩♯ (level-reading y) hy))) ,
            map♯ (λ { (y , hy , ey) → y , subst ⟨_⟩♯ (sym (level-reading y)) (hy , ey) }) witness))
          where
          levelSupplier = Sets.hasSeparation Y (unary levelSchema (α₀ ∷ R ∷ []))
          level = ℩ levelSupplier
          level-reading : (y : S) → (y ∈ˢ level) ≡ ((y ∈ˢ Y) ∧̃ Entry y α₀ R)
          level-reading y = ℩-spec levelSupplier y ∙ cong ((y ∈ˢ Y) ∧̃_) (unary-reading levelSchema (α₀ ∷ R ∷ []) y)

    well-order : ⟨ WellOrder t L ⟩♯
    well-order = irreflexive , (λ u hu v hv w hw → transitive u v w hu hv hw) , (λ u hu v hv → comparable u v hu hv) , minimum
