{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.NameValueGraphs {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( binary; binary-reading; unary; unary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt )
open import Forcing.Names 𝒮 using ( Name; Support )
open import Forcing.NamePairs 𝒮 using ( PairName; OrderedName; orderedNameAt )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.OrdinaryWellOrder
import Forcing.CheckForcing
import Forcing.CheckRecursion
import Forcing.GroundEmbedding
import Forcing.ExtensionTheory
import Forcing.NamePairs
import Forcing.NameCollections
import Forcing.NameFamilies
import Forcing.Coding
import Forcing.PairProperties

open hPropView 𝒮
open At S id using ( _⊨_ )

Output : S → S → S → S → hProp ℓ
Output B b q s = ∃[ c ∶ S ] Check b s c ⊓ OrderedName B c s q

outputAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
outputAt B b q s = ∃̇ (checkAt (suc b) (suc s) zero
  ∧̇ orderedNameAt (suc B) zero (suc s) (suc q))

outputSchema : Formula S 4
outputSchema = outputAt (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero)

outputFormula : S → S → Formula S 2
outputFormula B b = binary outputSchema (B ∷ b ∷ [])

output-reading : (B b q s : S) → ((q ∷ s ∷ []) ⊨ outputFormula B b) ≡ Output B b q s
output-reading B b q s = binary-reading outputSchema (B ∷ b ∷ []) q s

poolSchema : Formula S 4
poolSchema = ∃̇∈ (var (suc zero))
  (outputAt (suc (suc (suc zero))) (suc (suc (suc (suc zero)))) (suc zero) zero)

poolFormula : S → S → S → Formula S 1
poolFormula A B b = unary poolSchema (A ∷ B ∷ b ∷ [])

pool-reading : (A B b q : S) → ((q ∷ []) ⊨ poolFormula A B b)
  ≡ (∃[ s ∶ S ] (s ∈ˢ A) ⊓ Output B b q s)
pool-reading A B b q = unary-reading poolSchema (A ∷ B ∷ b ∷ []) q

module FromZFC (model : OrdinaryZFC) (lem : LEM ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model lem using ( membership-induction )
  private module Orders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model lem using ( hasWellOrder )
  private module Checks = Forcing.CheckForcing.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection using ( check; checked )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Pairs = Forcing.NamePairs.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( ordered-root-spec; orderedRoot; pair-root-spec; pairRoot )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )
  private module Collections = Forcing.NameCollections.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder )
  private module Embeddings = Forcing.GroundEmbedding.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity using ( module AtGeneric )
  private module Quotients = Forcing.ExtensionTheory.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection Sets.hasInfinity Orders.hasWellOrder using ( module AtGeneric )

  private
    pair-unique : (B a b t : S) → ⟨ PairName B a b t ⟩ → t ≡ Pairs.pairRoot B a b
    pair-unique B a b t specification = Sets.extensional (λ q → ⇔toPath
      (λ member → snd (Pairs.pair-root-spec B a b q) (fst (specification q) member))
      (λ member → snd (specification q) (fst (Pairs.pair-root-spec B a b q) member)))

    ordered-unique : (B a b t : S) → ⟨ OrderedName B a b t ⟩ → t ≡ Pairs.orderedRoot B a b
    ordered-unique B a b t = rec₁ (isSetS t (Pairs.orderedRoot B a b))
      (λ { (u , rest) → rec₁ (isSetS t (Pairs.orderedRoot B a b))
        (λ { (v , first , second , outer) → pair-unique B u v t outer
          ∙ cong₂ (Pairs.pairRoot B) (pair-unique B a a u first) (pair-unique B a b v second) }) rest })

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → hProp ℓ) (generic : Generic B R z U) where

    module Extension = Quotients.AtGeneric lem B R z order U generic
    private module GroundMaps = Embeddings.AtGeneric lem B R z order U generic using ( module AtBase )
    private module Model = hPropView Extension.structure using ( _≈ˢ_; isSetS )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair )
    private module Equality = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( kPair-injective; module WithPairing )
    private module Unique = Equality.WithPairing.WithExtensionality Extension.hasPair (λ {a} {b} agree → Extension.extensional a b agree) using ( kpair-unique )
    open Generic generic using ( proper )

    Value : S → Extension.Carrier → hProp ℓ
    Value s y = ∃[ d ∶ Extension.ValidName ] ((fst d ≡ s) , isSetS (fst d) s) ⊓ Model._≈ˢ_ (Extension.value d) y

    value-intro : (d : Extension.ValidName) → ⟨ Value (fst d) (Extension.value d) ⟩
    value-intro d = ∣ d , refl , refl ∣₁

    value-unique : (s : S) (d : Extension.ValidName) (y : Extension.Carrier)
      → fst d ≡ s → ⟨ Value s y ⟩ → Extension.value d ≡ y
    value-unique s d y code = rec₁ (Model.isSetS (Extension.value d) y)
      (λ { (v , same , equal) → cong Extension.value
        (Σ≡Prop (λ s → ⟨ Name B s ⟩isProp) (code ∙ sym same)) ∙ equal })

    module AtBase (b : S) (hb : ⟨ U b ⟩) where

      module Ground = GroundMaps.AtBase b hb
      open Ground using ( embed; checked-value )

      private
        OrderedValue : Type _
        OrderedValue = (s : S) (d : Extension.ValidName)
          → ⟨ Codes.KPair (Extension.value (Extension.orderedName (Ground.checkName s) d))
            (embed s) (Extension.value d) ⟩

        ordered-value : OrderedValue
        ordered-value s d = subst
          (λ x → ⟨ Codes.KPair (Extension.value (Extension.orderedName (Ground.checkName s) d))
            x (Extension.value d) ⟩)
          (Ground.value-reading s (Ground.checkName s) (Checks.checked b s))
          (Extension.ordered-name-value (Ground.checkName s) d)

        canonicalRoot : S → S
        canonicalRoot s = Pairs.orderedRoot B (Checks.check b s) s

        output-total : (s : S) → ⟨ Output B b (canonicalRoot s) s ⟩
        output-total s = ∣ Checks.check b s , Checks.checked b s , Pairs.ordered-root-spec B (Checks.check b s) s ∣₁

        output-code : (q s : S) → ⟨ Output B b q s ⟩ → q ≡ canonicalRoot s
        output-code q s = rec₁ (isSetS q (canonicalRoot s))
          (λ { (c , checked , ordered) → ordered-unique B (Checks.check b s) s q
            (subst (λ c → ⟨ OrderedName B c s q ⟩)
              (Recursion.unique b s c (Checks.check b s) checked (Checks.checked b s)) ordered) })

      module AtSupport (A : S) (supported : ⟨ Support B A ⟩) where

        nameAt : (s : S) → ⟨ s ∈ˢ A ⟩ → Extension.ValidName
        nameAt s hs = s , ∣ A , hs , supported ∣₁

        private
          canonical : (s : S) → ⟨ s ∈ˢ A ⟩ → Extension.ValidName
          canonical s hs = Extension.orderedName (Ground.checkName s) (nameAt s hs)

          output-name : (q s : S) → ⟨ s ∈ˢ A ⟩ → ⟨ Output B b q s ⟩ → ⟨ Name B q ⟩
          output-name q s hs found = subst (λ q → ⟨ Name B q ⟩) (sym (output-code q s found))
            (snd (canonical s hs))

          OutputPair : Type _
          OutputPair = (q s : S) (hs : ⟨ s ∈ˢ A ⟩) (found : ⟨ Output B b q s ⟩)
            (d : Extension.ValidName) → fst d ≡ q
            → ⟨ Codes.KPair (Extension.value d) (embed s) (Extension.value (nameAt s hs)) ⟩

          output-pair : OutputPair
          output-pair q s hs found d same = subst
            (λ v → ⟨ Codes.KPair v (embed s) (Extension.value (nameAt s hs)) ⟩)
            (sym (cong Extension.value (Σ≡Prop (λ q → ⟨ Name B q ⟩isProp)
              (same ∙ output-code q s found))))
            (ordered-value s (nameAt s hs))

        GraphReading : Extension.Carrier → Type (ℓ-suc ℓ)
        GraphReading V = (x y : Extension.Carrier) → Codes.Entry x y V
          ≡ (∃[ s ∶ S ] (s ∈ˢ A) ⊓ (Model._≈ˢ_ (embed s) x ⊓ Value s y))

        exists : ∥ Σ[ V ∶ Extension.Carrier ] GraphReading V ∥₁
        exists = rec₁ squash₁ build (Sets.hasCollection A (outputFormula B b)
          (λ s hs → ∣ canonicalRoot s , subst ⟨_⟩ (sym (output-reading B b (canonicalRoot s) s))
            (output-total s) ∣₁))
          where
          build : Σ[ T ∶ S ] ((s : S) → ⟨ s ∈ˢ A ⟩
              → ⟨ ∃[ q ∶ S ] (q ∈ˢ T) ⊓ ((q ∷ s ∷ []) ⊨ outputFormula B b) ⟩)
            → ∥ Σ[ V ∶ Extension.Carrier ] GraphReading V ∥₁
          build (T , covered) = rec₁ squash₁ bounded
            (Families.family-support B F names)
            where
            supplier = Sets.hasSeparation T (poolFormula A B b)
            F = ℩ supplier

            members : (q : S) → (q ∈ˢ F) ≡ ((q ∈ˢ T) ⊓ (∃[ s ∶ S ] (s ∈ˢ A) ⊓ Output B b q s))
            members q = ℩-spec supplier q ∙ cong ((q ∈ˢ T) ⊓_) (pool-reading A B b q)

            names : (q : S) → ⟨ q ∈ˢ F ⟩ → ⟨ Name B q ⟩
            names q member = rec₁ ⟨ Name B q ⟩isProp
              (λ { (s , hs , found) → output-name q s hs found }) (snd (subst ⟨_⟩ (members q) member))

            bounded : Σ[ D ∶ S ] ⟨ (F ⊆ˢ D) ⊓ Support B D ⟩ → ∥ Σ[ V ∶ Extension.Carrier ] GraphReading V ∥₁
            bounded (D , includes , support) = ∣ V , reading ∣₁
              where
              module Collection = Collections.AtOrder.AtPool B R z order F D includes support names using ( collection-root-entry; collection-root-name; collectionRoot )
              root : Extension.ValidName
              root = Collection.collectionRoot b , Collection.collection-root-name b

              V : Extension.Carrier
              V = Extension.value root

              PairBody : Extension.Carrier → hProp ℓ
              PairBody v = ∃[ s ∶ S ] (s ∈ˢ A) ⊓ (∃[ d ∶ Extension.ValidName ]
                ((fst d ≡ s) , isSetS (fst d) s) ⊓ Codes.KPair v (embed s) (Extension.value d))

              member-reading : (v : Extension.Carrier) → Extension.membership v V ≡ PairBody v
              member-reading v = ⇔toPath forward backward
                where
                forward : ⟨ Extension.membership v V ⟩ → ⟨ PairBody v ⟩
                forward member = rec₁ ⟨ PairBody v ⟩isProp
                  (λ { (d , rest) → rec₁ ⟨ PairBody v ⟩isProp
                    (λ { (p , entry , hp , same) → rec₁ ⟨ PairBody v ⟩isProp
                      (λ { (s , hs , found) → ∣ s , hs , ∣ nameAt s hs , refl ,
                        subst (λ q → ⟨ Codes.KPair q (embed s) (Extension.value (nameAt s hs)) ⟩)
                          same (output-pair (fst d) s hs found d refl) ∣₁ ∣₁ })
                      (snd (subst ⟨_⟩ (members (fst d))
                        (fst (subst ⟨_⟩ (Collection.collection-root-entry b (fst d) p) entry)))) }) rest })
                  (subst ⟨_⟩ (Extension.value-entry-reading root v) member)

                backward : ⟨ PairBody v ⟩ → ⟨ Extension.membership v V ⟩
                backward = rec₁ ⟨ Extension.membership v V ⟩isProp
                  (λ { (s , hs , rest) → rec₁ ⟨ Extension.membership v V ⟩isProp
                    (λ { (d , code , pair) → rec₁ ⟨ Extension.membership v V ⟩isProp
                      (λ { (q , hq , body) → include s hs d code pair q hq
                        (subst ⟨_⟩ (output-reading B b q s) body) }) (covered s hs) }) rest })
                  where
                  include : (s : S) (hs : ⟨ s ∈ˢ A ⟩) (d : Extension.ValidName)
                    → fst d ≡ s → ⟨ Codes.KPair v (embed s) (Extension.value d) ⟩
                    → (q : S) → ⟨ q ∈ˢ T ⟩ → ⟨ Output B b q s ⟩ → ⟨ Extension.membership v V ⟩
                  include s hs d code pair q hq found = subst ⟨_⟩ (sym (Extension.value-entry-reading root v))
                    ∣ named , ∣ b , subst ⟨_⟩
                      (sym (Collection.collection-root-entry b q b))
                      (subst ⟨_⟩ (sym (members q)) (hq , ∣ s , hs , found ∣₁) ,
                        fst (proper b hb) , equality-realizes b b refl) , hb ,
                      Unique.kpair-unique (Extension.value named) v (embed s) (Extension.value d)
                        (subst (λ y → ⟨ Codes.KPair (Extension.value named) (embed s) y ⟩)
                          (value-unique s (nameAt s hs) (Extension.value d) refl ∣ d , code , refl ∣₁)
                          (output-pair q s hs found named refl)) pair ∣₁ ∣₁
                    where
                    named : Extension.ValidName
                    named = q , output-name q s hs found

              reading : GraphReading V
              reading x y = ⇔toPath forward backward
                where
                Target : hProp ℓ
                Target = ∃[ s ∶ S ] (s ∈ˢ A) ⊓ (Model._≈ˢ_ (embed s) x ⊓ Value s y)

                forward : ⟨ Codes.Entry x y V ⟩ → ⟨ Target ⟩
                forward = rec₁ ⟨ Target ⟩isProp
                  (λ { (q , hq , pair) → rec₁ ⟨ Target ⟩isProp
                    (λ { (s , hs , rest) → map₁ (λ { (d , code , known) →
                      let same = Equality.kPair-injective q (embed s) (Extension.value d) x y known pair
                      in s , hs , fst same , ∣ d , code , snd same ∣₁ }) rest })
                    (subst ⟨_⟩ (member-reading q) hq) })

                backward : ⟨ Target ⟩ → ⟨ Codes.Entry x y V ⟩
                backward = rec₁ ⟨ Codes.Entry x y V ⟩isProp
                  (λ { (s , hs , equal , valued) → map₁ (λ { (d , code , same) →
                    let pair = Extension.orderedName (Ground.checkName s) d
                        known = ordered-value s d
                    in Extension.value pair , subst ⟨_⟩ (sym (member-reading (Extension.value pair)))
                      ∣ s , hs , ∣ d , code , known ∣₁ ∣₁ ,
                      subst2 (λ a c → ⟨ Codes.KPair (Extension.value pair) a c ⟩) equal same known }) valued })
