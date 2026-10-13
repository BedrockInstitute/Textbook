{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.NameValueGraphs {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∧̇_; ∃̇_; ∃̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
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
import Forcing.NamePairs
import Forcing.NameCollections
import Forcing.NameFamilies
import Forcing.Coding
import Forcing.PairProperties

open import Forcing.Extraction 𝒮 using ( rec≡; null≡; DefinableDescription )
open import Forcing.Stable using ( _∧̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; ¬¬♯; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Output : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Output B b q s = ∃̄[ c ∶ S ] Check b s c ∧̃ OrderedName B c s q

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
  ≡ (∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ Output B b q s)
pool-reading A B b q = unary-reading poolSchema (A ∷ B ∷ b ∷ []) q

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model describes using ( extensional; hasCollection; hasInfinity; hasPair; hasPower; hasSeparation; hasUnion )
  private module Induction = Forcing.OrdinaryInduction.FromZFC 𝒮 model describes using ( membership-induction )
  private module Orders = Forcing.OrdinaryWellOrder.FromZFC 𝒮 model describes using ( hasWellOrder )
  private module Checks = Forcing.CheckForcing.WithOperations 𝒮 equality-reflects equality-realizes Sets.extensional Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower Induction.membership-induction Sets.hasCollection describes using ( check; checked )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 equality-reflects equality-realizes Sets.extensional Induction.membership-induction using ( unique )
  private module Pairs = Forcing.NamePairs.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( ordered-root-spec; orderedRoot; pair-root-entry; pair-root-name; pair-root-spec; pairRoot )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )
  private module Collections = Forcing.NameCollections.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module AtOrder )
  private module Embeddings = Forcing.GroundEmbedding.FromZFC 𝒮 model describes using ( module AtGeneric )

  private
    _≡ᴳ_ : S → S → Ω♯ (ℓ-suc ℓ)
    a ≡ᴳ b = ((a ≡ b) , isSetS a b) , null≡ equality-reflects equality-realizes a b

    pair-unique : (B a b t : S) → ⟨ PairName B a b t ⟩♯ → t ≡ Pairs.pairRoot B a b
    pair-unique B a b t specification = Sets.extensional (λ q → Ω♯≡
      (λ member → snd (Pairs.pair-root-spec B a b q) (fst (specification q) member))
      (λ member → snd (specification q) (fst (Pairs.pair-root-spec B a b q) member)))

    ordered-unique : (B a b t : S) → ⟨ OrderedName B a b t ⟩♯ → t ≡ Pairs.orderedRoot B a b
    ordered-unique B a b t = rec≡ equality-reflects equality-realizes
      (λ { (u , rest) → rec≡ equality-reflects equality-realizes
        (λ { (v , first , second , outer) → pair-unique B u v t outer
          ∙ cong₂ (Pairs.pairRoot B) (pair-unique B a a u first) (pair-unique B a b v second) }) rest })

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic B R z U) where

    private module GroundMaps = Embeddings.AtGeneric B R z order U generic using ( module AtBase; module Extension )

    module Extension = GroundMaps.Extension
      using ( ValidName; Carrier; value; membership; structure; value-equality; value-membership
            ; representative; point; extensional; value-entry-reading; names; values; EnvVal; env-cons
            ; env-values; lift-environment; names-vec; lift-formula; literal-truth; module WithConstants
            ; module Theory; describesQ; modelsZF; hasEmpty; hasPair; hasUnion; hasPower; hasSeparation
            ; hasReplacement; hasCollection; hasInfinity; hasFoundation; FoundationWitness )
    module Choice = GroundMaps.Extension.WithChoice Orders.hasWellOrder using ( modelsZFC; hasChoice; hasUniqueChoice; ordinaryZFC )

    private module Model = ZFStructure Extension.structure using ( _≈ˢ_ )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair; Pair; Singleton )
    private module Equality = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( kPair-injective; module WithPairing )
    private module Unique = Equality.WithPairing.WithExtensionality Extension.hasPair (λ {a} {b} agree → Extension.extensional a b agree) using ( kpair-unique )
    open Generic generic using ( proper; inhabited )

    private
      pairName : Extension.ValidName → Extension.ValidName → Extension.ValidName
      pairName s t = Pairs.pairRoot B (fst s) (fst t) , Pairs.pair-root-name B (fst s) (fst t) (snd s) (snd t)

      orderedName : Extension.ValidName → Extension.ValidName → Extension.ValidName
      orderedName s t = pairName (pairName s s) (pairName s t)

      value-same-root : (s t : Extension.ValidName) → fst s ≡ fst t → Extension.value s ≡ Extension.value t
      value-same-root s t equal = cong Extension.value (Σ≡Prop (λ a → snd (fst (Name B a))) equal)

      pair-name-reading : (s t : Extension.ValidName) (x : Extension.Carrier)
        → Extension.membership x (Extension.value (pairName s t))
          ≡ (Model._≈ˢ_ x (Extension.value s) ∨̄ Model._≈ˢ_ x (Extension.value t))
      pair-name-reading s t x = Ω♯≡ forward backward
        where
        P = pairName s t
        target : Ω♯ (ℓ-suc ℓ)
        target = Model._≈ˢ_ x (Extension.value s) ∨̄ Model._≈ˢ_ x (Extension.value t)

        forward : ⟨ Extension.membership x (Extension.value P) ⟩♯ → ⟨ target ⟩♯
        forward member = rec¬¬ target
          (λ { (d , hd) → rec¬¬ target
            (λ { (p , entry , hp , equal) → map¬¬
              (λ { (inl h) → inl (sym equal ∙ value-same-root d s (equality-reflects (fst d) (fst s) h))
                 ; (inr h) → inr (sym equal ∙ value-same-root d t (equality-reflects (fst d) (fst t) h)) })
              (snd (subst ⟨_⟩♯ (Pairs.pair-root-entry B (fst s) (fst t) (fst d) p) entry)) }) hd })
          (subst ⟨_⟩♯ (Extension.value-entry-reading P x) member)

        side : (d : Extension.ValidName) → x ≡ Extension.value d
          → ⟨ (fst d ≈ˢ fst s) ∨̄ (fst d ≈ˢ fst t) ⟩♯ → ⟨ Extension.membership x (Extension.value P) ⟩♯
        side d equal choice = rec¬¬ (Extension.membership x (Extension.value P))
          (λ { (p , hp) → subst ⟨_⟩♯ (sym (Extension.value-entry-reading P x))
            ∣ d , ∣ p , subst ⟨_⟩♯ (sym (Pairs.pair-root-entry B (fst s) (fst t) (fst d) p))
              (fst (proper p hp) , choice) , hp , sym equal ∣¬¬ ∣¬¬ }) inhabited

        backward : ⟨ target ⟩♯ → ⟨ Extension.membership x (Extension.value P) ⟩♯
        backward = rec¬¬ (Extension.membership x (Extension.value P))
          (λ { (inl equal) → side s equal ∣ inl (equality-realizes (fst s) (fst s) refl) ∣¬¬
             ; (inr equal) → side t equal ∣ inr (equality-realizes (fst t) (fst t) refl) ∣¬¬ })

      pair-name-pair : (s t : Extension.ValidName)
        → ⟨ Codes.Pair (Extension.value (pairName s t)) (Extension.value s) (Extension.value t) ⟩♯
      pair-name-pair s t =
        subst ⟨_⟩♯ (sym (pair-name-reading s t (Extension.value s))) ∣ inl refl ∣¬¬ ,
        subst ⟨_⟩♯ (sym (pair-name-reading s t (Extension.value t))) ∣ inr refl ∣¬¬ ,
        λ x h → subst ⟨_⟩♯ (pair-name-reading s t x) h

      ordered-name-value : (s t : Extension.ValidName)
        → ⟨ Codes.KPair (Extension.value (orderedName s t)) (Extension.value s) (Extension.value t) ⟩♯
      ordered-name-value s t = ∣ Extension.value (pairName s s) , fst outer , singleton ∣¬¬ ,
        ∣ Extension.value (pairName s t) , fst (snd outer) , pair-name-pair s t ∣¬¬ ,
        λ x hx → map¬¬
          (λ { (inl equal) → inl (subst (λ v → ⟨ Codes.Singleton v (Extension.value s) ⟩♯) (sym equal) singleton)
             ; (inr equal) → inr (subst (λ v → ⟨ Codes.Pair v (Extension.value s) (Extension.value t) ⟩♯)
                (sym equal) (pair-name-pair s t)) }) (snd (snd outer) x hx)
        where
        outer = pair-name-pair (pairName s s) (pairName s t)
        singleton : ⟨ Codes.Singleton (Extension.value (pairName s s)) (Extension.value s) ⟩♯
        singleton = fst (pair-name-pair s s) , λ x hx → rec¬¬ (Model._≈ˢ_ x (Extension.value s))
          (λ { (inl equal) → equal ; (inr equal) → equal }) (snd (snd (pair-name-pair s s)) x hx)

    Value : S → Extension.Carrier → Ω♯ (ℓ-suc ℓ)
    Value s y = ∃̄[ d ∶ Extension.ValidName ] (fst d ≡ᴳ s) ∧̃ Model._≈ˢ_ (Extension.value d) y

    value-intro : (d : Extension.ValidName) → ⟨ Value (fst d) (Extension.value d) ⟩♯
    value-intro d = ∣ d , refl , refl ∣¬¬

    value-unique : (s : S) (d : Extension.ValidName) (y : Extension.Carrier)
      → fst d ≡ s → ⟨ Value s y ⟩♯ → Extension.value d ≡ y
    value-unique s d y code = rec¬¬ (Model._≈ˢ_ (Extension.value d) y)
      (λ { (v , same , equal) → cong Extension.value
        (Σ≡Prop (λ s → snd (fst (Name B s))) (code ∙ sym same)) ∙ equal })

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = GroundMaps.AtBase b hb
      open Ground using ( embed; checked-value )

      private
        OrderedValue : Type _
        OrderedValue = (s : S) (d : Extension.ValidName)
          → ⟨ Codes.KPair (Extension.value (orderedName (Ground.checkName s) d))
            (embed s) (Extension.value d) ⟩♯

        ordered-value : OrderedValue
        ordered-value s d = subst
          (λ x → ⟨ Codes.KPair (Extension.value (orderedName (Ground.checkName s) d))
            x (Extension.value d) ⟩♯)
          (Ground.value-reading s (Ground.checkName s) (Checks.checked b s))
          (ordered-name-value (Ground.checkName s) d)

        canonicalRoot : S → S
        canonicalRoot s = Pairs.orderedRoot B (Checks.check b s) s

        output-total : (s : S) → ⟨ Output B b (canonicalRoot s) s ⟩♯
        output-total s = ∣ Checks.check b s , Checks.checked b s , Pairs.ordered-root-spec B (Checks.check b s) s ∣¬¬

        output-code : (q s : S) → ⟨ Output B b q s ⟩♯ → q ≡ canonicalRoot s
        output-code q s = rec≡ equality-reflects equality-realizes
          (λ { (c , checked , ordered) → ordered-unique B (Checks.check b s) s q
            (subst (λ c → ⟨ OrderedName B c s q ⟩♯)
              (Recursion.unique b s c (Checks.check b s) checked (Checks.checked b s)) ordered) })

      module AtSupport (A : S) (supported : ⟨ Support B A ⟩♯) where

        nameAt : (s : S) → ⟨ s ∈ˢ A ⟩♯ → Extension.ValidName
        nameAt s hs = s , ∣ A , hs , supported ∣¬¬

        private
          canonical : (s : S) → ⟨ s ∈ˢ A ⟩♯ → Extension.ValidName
          canonical s hs = orderedName (Ground.checkName s) (nameAt s hs)

          output-name : (q s : S) → ⟨ s ∈ˢ A ⟩♯ → ⟨ Output B b q s ⟩♯ → ⟨ Name B q ⟩♯
          output-name q s hs found = subst (λ q → ⟨ Name B q ⟩♯) (sym (output-code q s found))
            (snd (canonical s hs))

          OutputPair : Type _
          OutputPair = (q s : S) (hs : ⟨ s ∈ˢ A ⟩♯) (found : ⟨ Output B b q s ⟩♯)
            (d : Extension.ValidName) → fst d ≡ q
            → ⟨ Codes.KPair (Extension.value d) (embed s) (Extension.value (nameAt s hs)) ⟩♯

          output-pair : OutputPair
          output-pair q s hs found d same = subst
            {x = Extension.value (orderedName (Ground.checkName s) (nameAt s hs))} {y = Extension.value d}
            (λ v → ⟨ Codes.KPair v (embed s) (Extension.value (nameAt s hs)) ⟩♯)
            (sym (cong Extension.value (Σ≡Prop (λ q → snd (fst (Name B q)))
              (same ∙ output-code q s found))))
            (ordered-value s (nameAt s hs))

        GraphReading : Extension.Carrier → Type (ℓ-suc (ℓ-suc ℓ))
        GraphReading V = (x y : Extension.Carrier) → Codes.Entry x y V
          ≡ (∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (Model._≈ˢ_ (embed s) x ∧̃ Value s y))

        exists : ⟨ ¬¬♯ (Σ[ V ∶ Extension.Carrier ] GraphReading V) ⟩♯
        exists = rec¬¬ (¬¬♯ _) build (Sets.hasCollection A (outputFormula B b)
          (λ s hs → ∣ canonicalRoot s , subst ⟨_⟩♯ (sym (output-reading B b (canonicalRoot s) s))
            (output-total s) ∣¬¬))
          where
          build : Σ[ T ∶ S ] ((s : S) → ⟨ s ∈ˢ A ⟩♯
              → ⟨ ∃̄[ q ∶ S ] (q ∈ˢ T) ∧̃ ((q ∷ s ∷ []) ⊨ outputFormula B b) ⟩♯)
            → ⟨ ¬¬♯ (Σ[ V ∶ Extension.Carrier ] GraphReading V) ⟩♯
          build (T , covered) = rec¬¬ (¬¬♯ _) bounded
            (Families.family-support B F names)
            where
            supplier = Sets.hasSeparation T (poolFormula A B b)
            F = ℩ supplier

            members : (q : S) → (q ∈ˢ F) ≡ ((q ∈ˢ T) ∧̃ (∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ Output B b q s))
            members q = ℩-spec supplier q ∙ cong ((q ∈ˢ T) ∧̃_) (pool-reading A B b q)

            names : (q : S) → ⟨ q ∈ˢ F ⟩♯ → ⟨ Name B q ⟩♯
            names q member = rec¬¬ (Name B q)
              (λ { (s , hs , found) → output-name q s hs found }) (snd (subst ⟨_⟩♯ (members q) member))

            bounded : Σ[ D ∶ S ] ⟨ (F ⊆ˢ D) ∧̃ Support B D ⟩♯ → ⟨ ¬¬♯ (Σ[ V ∶ Extension.Carrier ] GraphReading V) ⟩♯
            bounded (D , includes , support) = ∣ V , reading ∣¬¬
              where
              module Collection = Collections.AtOrder.AtPool B R z order F D includes support names using ( collection-root-entry; collection-root-name; collectionRoot )
              root : Extension.ValidName
              root = Collection.collectionRoot b , Collection.collection-root-name b

              V : Extension.Carrier
              V = Extension.value root

              PairBody : Extension.Carrier → Ω♯ (ℓ-suc ℓ)
              PairBody v = ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (∃̄[ d ∶ Extension.ValidName ]
                (fst d ≡ᴳ s) ∧̃ Codes.KPair v (embed s) (Extension.value d))

              member-reading : (v : Extension.Carrier) → Extension.membership v V ≡ PairBody v
              member-reading v = Ω♯≡ forward backward
                where
                forward : ⟨ Extension.membership v V ⟩♯ → ⟨ PairBody v ⟩♯
                forward member = rec¬¬ (PairBody v)
                  (λ { (d , rest) → rec¬¬ (PairBody v)
                    (λ { (p , entry , hp , same) → rec¬¬ (PairBody v)
                      (λ { (s , hs , found) → ∣ s , hs , ∣ nameAt s hs , refl ,
                        subst (λ q → ⟨ Codes.KPair q (embed s) (Extension.value (nameAt s hs)) ⟩♯)
                          same (output-pair (fst d) s hs found d refl) ∣¬¬ ∣¬¬ })
                      (snd (subst ⟨_⟩♯ (members (fst d))
                        (fst (subst ⟨_⟩♯ (Collection.collection-root-entry b (fst d) p) entry)))) }) rest })
                  (subst ⟨_⟩♯ (Extension.value-entry-reading root v) member)

                backward : ⟨ PairBody v ⟩♯ → ⟨ Extension.membership v V ⟩♯
                backward = rec¬¬ (Extension.membership v V)
                  (λ { (s , hs , rest) → rec¬¬ (Extension.membership v V)
                    (λ { (d , code , pair) → rec¬¬ (Extension.membership v V)
                      (λ { (q , hq , body) → include s hs d code pair q hq
                        (subst ⟨_⟩♯ (output-reading B b q s) body) }) (covered s hs) }) rest })
                  where
                  include : (s : S) (hs : ⟨ s ∈ˢ A ⟩♯) (d : Extension.ValidName)
                    → fst d ≡ s → ⟨ Codes.KPair v (embed s) (Extension.value d) ⟩♯
                    → (q : S) → ⟨ q ∈ˢ T ⟩♯ → ⟨ Output B b q s ⟩♯ → ⟨ Extension.membership v V ⟩♯
                  include s hs d code pair q hq found = subst ⟨_⟩♯ (sym (Extension.value-entry-reading root v))
                    ∣ named , ∣ b , subst ⟨_⟩♯
                      (sym (Collection.collection-root-entry b q b))
                      (subst ⟨_⟩♯ (sym (members q)) (hq , ∣ s , hs , found ∣¬¬) ,
                        fst (proper b hb) , equality-realizes b b refl) , hb ,
                      Unique.kpair-unique (Extension.value named) v (embed s) (Extension.value d)
                        (subst {x = Extension.value (nameAt s hs)} {y = Extension.value d}
                          (λ y → ⟨ Codes.KPair (Extension.value named) (embed s) y ⟩♯)
                          (value-unique s (nameAt s hs) (Extension.value d) refl ∣ d , code , refl ∣¬¬)
                          (output-pair q s hs found named refl)) pair ∣¬¬ ∣¬¬
                    where
                    named : Extension.ValidName
                    named = q , output-name q s hs found

              reading : GraphReading V
              reading x y = Ω♯≡ forward backward
                where
                Target : Ω♯ (ℓ-suc ℓ)
                Target = ∃̄[ s ∶ S ] (s ∈ˢ A) ∧̃ (Model._≈ˢ_ (embed s) x ∧̃ Value s y)

                forward : ⟨ Codes.Entry x y V ⟩♯ → ⟨ Target ⟩♯
                forward = rec¬¬ Target
                  (λ { (q , hq , pair) → rec¬¬ Target
                    (λ { (s , hs , rest) → map¬¬ (λ { (d , code , known) →
                      let same = Equality.kPair-injective q (embed s) (Extension.value d) x y known pair
                      in s , hs , fst same , ∣ d , code , snd same ∣¬¬ }) rest })
                    (subst ⟨_⟩♯ (member-reading q) hq) })

                backward : ⟨ Target ⟩♯ → ⟨ Codes.Entry x y V ⟩♯
                backward = rec¬¬ (Codes.Entry x y V)
                  (λ { (s , hs , equal , valued) → map¬¬ (λ { (d , code , same) →
                    let pair = orderedName (Ground.checkName s) d
                        known = ordered-value s d
                    in Extension.value pair , subst ⟨_⟩♯ (sym (member-reading (Extension.value pair)))
                      ∣ s , hs , ∣ d , code , known ∣¬¬ ∣¬¬ ,
                      subst2 (λ a c → ⟨ Codes.KPair (Extension.value pair) a c ⟩♯) equal same known }) valued })
