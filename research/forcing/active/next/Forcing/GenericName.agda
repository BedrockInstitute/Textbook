{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GenericName {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; Term; var )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.GroundEmbedding
import Forcing.CheckForcing
import Forcing.GenericFunction
import Forcing.OrdinaryOperations
import Forcing.NameConstruction
import Forcing.NameFamilies
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  swap : Fin 2 → Term S 2
  swap zero = var (suc zero)
  swap (suc zero) = var zero

formula : S → Formula S 2
formula b = instantiate swap (Forcing.GenericFunction.checkFormula 𝒮 b)

formula-reading : (b s p : S) → ((p ∷ s ∷ []) ⊨ formula b) ≡ Check b p s
formula-reading b s p = instantiate-reading swap (Forcing.GenericFunction.checkFormula 𝒮 b)
  (p ∷ s ∷ []) (s ∷ p ∷ []) (λ { zero → refl ; (suc zero) → refl })
  ∙ Forcing.GenericFunction.check-reading 𝒮 b s p

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( hasCollection; hasPair; hasPower; hasSeparation; hasUnion )
  private module Functions = Forcing.GenericFunction.FromZFC 𝒮 model describes using ( module AtGeneric; module CheckImage )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( comprehend; entry-reading; member-product; name-bounded )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module Maps = Functions.AtGeneric B R z order U generic using ( module Extension )
    module Extension = Maps.Extension using ( describesQ; Carrier; ValidName; membership; representative; structure; value; value-entry-reading; value-membership )
    private module Model = ZFStructure Extension.structure using ( _≈ˢ_ )
    open Generic generic using ( proper )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      private module GroundMaps = Forcing.GroundEmbedding.FromZFC.AtGeneric 𝒮 model describes B R z order U generic using ( module AtBase )
      module Ground = GroundMaps.AtBase b hb using ( checkName; embed; value-reading; checked-value )
      open Ground using ( embed )
      private module Image = Functions.CheckImage b B using ( image; image-member; image-names )

      private
        root : S
        root = Construction.comprehend Image.image B (formula b)

        valid : ⟨ Name B root ⟩♯
        valid = rec¬¬ (Name B root)
          (λ { (A , includes , supported) → Construction.name-bounded A B root supported
            (λ q hq → map¬¬ (λ { (s , hs , rest) → s , includes s hs , rest })
              (Construction.member-product Image.image B (formula b) q hq)) })
          (Families.family-support B Image.image (Image.image-names B (fst (proper b hb))))

      name : Extension.ValidName
      name = root , valid

      abstract
        generic-set : Extension.Carrier
        generic-set = Extension.value name

        generic-name-reading : (y : Extension.Carrier)
          → Extension.membership y generic-set
            ≡ (∃̄[ p ∶ S ] U p ∧̃ Model._≈ˢ_ (embed p) y)
        generic-name-reading y = Ω♯≡ forward backward
          where
          Target : Ω♯ (ℓ-suc ℓ)
          Target = ∃̄[ p ∶ S ] U p ∧̃ Model._≈ˢ_ (embed p) y

          forward : ⟨ Extension.membership y generic-set ⟩♯ → ⟨ Target ⟩♯
          forward member = rec¬¬ Target
            (λ { (d , rest) → map¬¬ (λ { (p , entry , hp , same) → p , hp ,
              sym (Ground.value-reading p d
                (subst ⟨_⟩♯ (formula-reading b (fst d) p)
                  (snd (snd (subst ⟨_⟩♯ (Construction.entry-reading Image.image B (formula b) (fst d) p) entry)))))
                ∙ same }) rest }) (subst ⟨_⟩♯ (Extension.value-entry-reading name y) member)

          backward : ⟨ Target ⟩♯ → ⟨ Extension.membership y generic-set ⟩♯
          backward = rec¬¬ (Extension.membership y generic-set)
            (λ { (p , hp , same) → subst ⟨_⟩♯ (sym (Extension.value-entry-reading name y))
              ∣ Ground.checkName p , ∣ p , subst ⟨_⟩♯
                (sym (Construction.entry-reading Image.image B (formula b) (fst (Ground.checkName p)) p))
                (Image.image-member p (fst (proper p hp)) , fst (proper p hp) ,
                  subst ⟨_⟩♯ (sym (formula-reading b (fst (Ground.checkName p)) p))
                    (Forcing.CheckForcing.FromZFC.checked 𝒮 model describes b p)) , hp ,
                Ground.value-reading p (Ground.checkName p) (Forcing.CheckForcing.FromZFC.checked 𝒮 model describes b p)
                  ∙ same ∣¬¬ ∣¬¬ })
