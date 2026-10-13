{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Geology.CohenGround {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( Generic; GlobalDense; Positive )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.Cohen
import Forcing.CohenCoordinates
import Forcing.GenericName
import Geology.GroundTransfer
import Geology.GroundDefinability
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  missingFormula : S → Formula S 1
  missingFormula a = (var zero ∈̇ con a) ⇒̇ ⊥̇

  missing-formula-reading : (a q : S) → ((q ∷ []) ⊨ missingFormula a) ≡ ((q ∈ˢ a) ⇒̃ ⊥̃)
  missing-formula-reading a q = Ω♯≡ (λ h → h) (λ h → h)

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasSeparation )
  private module Bits = Forcing.Cohen.FromZFC 𝒮 model describes using ( one-bit; one-member; zero-bit; zero-member; module OnCardinal )
  private module Coordinates = Forcing.CohenCoordinates.FromZFC 𝒮 model describes using ( fresh-rows )
  private module Naturals = Forcing.OrdinaryNaturals.FromZFC 𝒮 model describes using ( ω )
  private module Definability = Geology.GroundDefinability.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Transfers = Geology.GroundTransfer.FromZFC 𝒮 model describes using ( module AtGeneric )
  private module Names = Forcing.GenericName.FromZFC 𝒮 model describes using ( module AtGeneric )

  module OnCardinal (κ : S) where

    module Cohen = Bits.OnCardinal κ using ( base; base-positive; carrier; carrier-reading; coordinate; coordinate-member; entry-reading; greatest; opposite-incompatible; order; positive; relation; module Order )

    private
      missing : S → S
      missing a = ℩ (Sets.hasSeparation Cohen.carrier (missingFormula a))

      missing-reading : (a q : S) → (q ∈ˢ missing a) ≡ ((q ∈ˢ Cohen.carrier) ∧̃ ((q ∈ˢ a) ⇒̃ ⊥̃))
      missing-reading a q = ℩-spec (Sets.hasSeparation Cohen.carrier (missingFormula a)) q
        ∙ cong ((q ∈ˢ Cohen.carrier) ∧̃_) (missing-formula-reading a q)

    module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      open Generic generic using ( inhabited; proper; upward; directed; meets )

      base-generic : ⟨ U Cohen.base ⟩♯
      base-generic = rec¬¬ (U Cohen.base)
        (λ { (p , hp) → upward p Cohen.base hp Cohen.base-positive (Cohen.greatest p (fst (proper p hp))) }) inhabited

      private module Definable = Definability.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( _⊨ⱽ_; module AtBase )
      private module Grounded = Definable.AtBase Cohen.base base-generic using ( Ground; embed; ground-definable )
      open Definable public using ( _⊨ⱽ_ )
      open Grounded public using ( Ground; embed; ground-definable )

      private module Transfer = Transfers.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module Embedding )
      private module Extension = Transfer.Embedding.Extension using ( Carrier; ValidName; membership; representative; structure; value; value-membership )
      private module Embedded = Transfer.Embedding.AtBase Cohen.base base-generic using ( ground-membership; injective )
      private module Filters = Names.AtGeneric Cohen.carrier Cohen.relation Cohen.carrier Cohen.order U generic using ( module AtBase; module Extension )
      private module FilterName = Filters.AtBase Cohen.base base-generic using ( generic-name-reading; generic-set )

      private module Model = ZFStructure Extension.structure using ( _≈ˢ_; _∈ˢ_ )

      generic-set : Extension.Carrier
      generic-set = FilterName.generic-set

      generic-reading : (y : Extension.Carrier)
        → (y Model.∈ˢ generic-set) ≡ (∃̄[ p ∶ S ] U p ∧̃ (embed p Model.≈ˢ y))
      generic-reading y = FilterName.generic-name-reading y

      private
        module Splitting (i : S) (hi : ⟨ i ∈ˢ κ ⟩♯) (a : S)
          (inside : (p : S) → ⟨ p ∈ˢ a ⟩♯ → ⟨ U p ⟩♯) where

          Goal : S → Ω♯ (ℓ-suc ℓ)
          Goal F = ∃̄[ q ∶ S ] Below Cohen.carrier Cohen.relation Cohen.carrier q F ∧̃ (q ∈ˢ missing a)

          module AtFresh (F : S) (positive : ⟨ Positive Cohen.carrier Cohen.carrier F ⟩♯)
            (n : S) (hn : ⟨ n ∈ˢ Naturals.ω ⟩♯)
            (fresh : (t : S) → ⟨ Entry (Cohen.coordinate i n) t F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) where

            private
              finite = subst ⟨_⟩♯ (Cohen.carrier-reading F) (fst positive)

            module Zero = Cohen.Order.Maps.Insert F (Cohen.coordinate i n) Bits.zero-bit finite
              (Cohen.coordinate-member i n hi hn) Bits.zero-member fresh using ( extends; graph; inserted; member )
            module One = Cohen.Order.Maps.Insert F (Cohen.coordinate i n) Bits.one-bit finite
              (Cohen.coordinate-member i n hi hn) Bits.one-member fresh using ( extends; graph; inserted; member )

            zero-below : ⟨ Below Cohen.carrier Cohen.relation Cohen.carrier Zero.graph F ⟩♯
            zero-below = Zero.member , snd (Cohen.positive Zero.graph Zero.member) ,
              subst ⟨_⟩♯ (sym (Cohen.entry-reading Zero.graph F)) (Zero.member , fst positive , Zero.extends)

            one-below : ⟨ Below Cohen.carrier Cohen.relation Cohen.carrier One.graph F ⟩♯
            one-below = One.member , snd (Cohen.positive One.graph One.member) ,
              subst ⟨_⟩♯ (sym (Cohen.entry-reading One.graph F)) (One.member , fst positive , One.extends)

            not-both : ⟨ Zero.graph ∈ˢ a ⟩♯ → ⟨ One.graph ∈ˢ a ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
            not-both zero-in one-in = rec¬¬ ⊥̃
              (λ { (r , _ , (hr , _ , to-zero) , (_ , _ , to-one)) →
                Cohen.opposite-incompatible r Zero.graph One.graph (Cohen.coordinate i n) hr to-zero to-one
                  Zero.inserted One.inserted })
              (directed Zero.graph One.graph (inside Zero.graph zero-in) (inside One.graph one-in))

            found : ⟨ Goal F ⟩♯
            found = byCases (Zero.graph ∈ˢ a) (Goal F)
              (λ zero-in → ∣ One.graph , one-below ,
                subst ⟨_⟩♯ (sym (missing-reading a One.graph)) (One.member , not-both zero-in) ∣¬¬)
              (λ zero-out → ∣ Zero.graph , zero-below ,
                subst ⟨_⟩♯ (sym (missing-reading a Zero.graph)) (Zero.member , zero-out) ∣¬¬)

          dense : ⟨ GlobalDense Cohen.carrier Cohen.relation Cohen.carrier (missing a) ⟩♯
          dense F positive = rec¬¬ (Goal F)
            (λ { (n , hn , fresh , _) → AtFresh.found F positive n hn fresh })
            (Coordinates.fresh-rows F i i (snd (subst ⟨_⟩♯ (Cohen.carrier-reading F) (fst positive))))

      generic-not-ground : (i : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ Ground generic-set ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      generic-not-ground i hi = rec¬¬ ⊥̃ (λ { (a , same) → refute a same })
        where
        refute : (a : S) → embed a ≡ generic-set → ⟨ ⊥̃ {ℓ} ⟩♯
        refute a same = rec¬¬ ⊥̃
          (λ { (p , hp , hD) → snd (subst ⟨_⟩♯ (missing-reading a p) hD) (back p hp) })
          (meets (missing a) (Splitting.dense i hi a inside))
          where
          inside : (p : S) → ⟨ p ∈ˢ a ⟩♯ → ⟨ U p ⟩♯
          inside p hp = rec¬¬ (U p)
            (λ { (q , hq , equal) → subst (λ c → ⟨ U c ⟩♯) (Embedded.injective q p equal) hq })
            (subst ⟨_⟩♯ (generic-reading (embed p))
              (subst (λ v → ⟨ embed p Model.∈ˢ v ⟩♯) same
                (subst ⟨_⟩♯ (sym (Embedded.ground-membership p a)) hp)))

          back : (p : S) → ⟨ U p ⟩♯ → ⟨ p ∈ˢ a ⟩♯
          back p hp = subst ⟨_⟩♯ (Embedded.ground-membership p a)
            (subst (λ v → ⟨ embed p Model.∈ˢ v ⟩♯) (sym same)
              (subst ⟨_⟩♯ (sym (generic-reading (embed p))) ∣ p , hp , refl ∣¬¬))

      proper-ground : (i : S) → ⟨ i ∈ˢ κ ⟩♯ → Σ[ y ∶ Extension.Carrier ] (⟨ Ground y ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
      proper-ground i hi = generic-set , generic-not-ground i hi
