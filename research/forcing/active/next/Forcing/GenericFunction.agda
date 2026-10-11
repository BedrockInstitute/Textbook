{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.GenericFunction {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( Entry; KPair; binary; binary-reading )
open import Forcing.CheckSyntax 𝒮 using ( Check; checkAt )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.PartialFunctions 𝒮 using ( PartialFunction )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.CheckForcing
import Forcing.CheckRecursion
import Forcing.GroundEmbedding
import Forcing.PairProperties
import Forcing.Products
import Forcing.NameConstruction
import Forcing.NameFamilies
import Forcing.Coding
import Forcing.FunctionSyntax

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_ )

private
  checkSchema : Formula S 3
  checkSchema = checkAt (suc (suc zero)) (suc zero) zero

  sourceSchema : Formula S 3
  sourceSchema = ∃̇ (checkAt (suc (suc (suc zero))) zero (suc (suc zero))
    ∧̇ (var zero ∈̇ var (suc zero)))

checkFormula : S → Formula S 2
checkFormula b = binary checkSchema (b ∷ [])

check-reading : (b t a : S) → ((t ∷ a ∷ []) ⊨ checkFormula b) ≡ Check b a t
check-reading b t a = binary-reading checkSchema (b ∷ []) t a

Source : S → S → S → Ω♯⁺ ℓ
Source b s p = ∃̃[ a ∶ S ] Check b a s ∧̃ (a ∈ˢ p)

sourceFormula : S → Formula S 2
sourceFormula b = binary sourceSchema (b ∷ [])

source-reading : (b s p : S) → ((p ∷ s ∷ []) ⊨ sourceFormula b) ≡ Source b s p
source-reading b s p = binary-reading sourceSchema (b ∷ []) p s

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models sheafS using ( extensional; hasCollection; hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Induction = Forcing.OrdinaryInduction.FromTheory 𝒮 reflect realize models sheafS nr using ( membership-induction )
  private module Checks = Forcing.CheckForcing.FromTheory 𝒮 reflect realize models sheafS nr using ( check; check-name; checked )
  private module Recursion = Forcing.CheckRecursion.WithInduction 𝒮 reflect realize Sets.extensional Induction.membership-induction using ( unique )
  private module Embeddings = Forcing.GroundEmbedding.FromTheory 𝒮 reflect realize models sheafS nr using ( module AtGeneric )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Construction = Forcing.NameConstruction.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( comprehend; entry-reading; member-product; name-bounded )
  private module Families = Forcing.NameFamilies.WithOperations 𝒮 Sets.hasSeparation Sets.hasUnion Sets.hasCollection using ( family-support )

  module CheckImage (b A : S) where

    private
      supplier = Sets.hasReplacement A (checkFormula b)
        (λ a s t hs ht → realize s t (Recursion.unique b a s t
          (subst ⟨_⟩♯ (check-reading b s a) hs) (subst ⟨_⟩♯ (check-reading b t a) ht)))

    image : S
    image = ℩ supplier

    image-reading : (t : S) → (t ∈ˢ image) ≡ (∃̃[ a ∶ S ] (a ∈ˢ A) ∧̃ Check b a t)
    image-reading t = ℩-spec supplier t ∙ cong (λ P → ∃̃[ a ∶ S ] (a ∈ˢ A) ∧̃ P a)
      (funExt (λ a → check-reading b t a))

    image-member : (a : S) → ⟨ a ∈ˢ A ⟩♯ → ⟨ Checks.check b a ∈ˢ image ⟩♯
    image-member a ha = subst ⟨_⟩♯ (sym (image-reading (Checks.check b a))) ∣ a , ha , Checks.checked b a ∣♯

    image-names : (B : S) → ⟨ b ∈ˢ B ⟩♯ → (t : S) → ⟨ t ∈ˢ image ⟩♯ → ⟨ Name B t ⟩♯
    image-names B hb t ht = recΩ (Name B t)
      (λ { (a , ha , checked) → subst (λ s → ⟨ Name B s ⟩♯)
        (sym (Recursion.unique b a t (Checks.check b a) checked (Checks.checked b a)))
        (Checks.check-name B b a hb) }) (subst ⟨_⟩♯ (image-reading t) ht)

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    private module GroundMaps = Embeddings.AtGeneric nr B R z order U generic using ( member-at; member-witness; equal-witness; module AtBase; module Extension )
    module Extension = GroundMaps.Extension using ( Carrier; FoundationWitness; ValidName; extensional; hasCollection; hasEmpty; hasFoundation; hasInfinity; hasPair; hasPower; hasReplacement; hasSeparation; hasUnion; membership; modelsZF; point; representative; sheafQ; structure; value; value-entry-reading; value-equality; value-membership; module Theory; module WithChoice; module WithConstants )
    private module Model = ZFStructure Extension.structure using ( _≈ˢ_ )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; KPair )
    private module Functions = Forcing.FunctionSyntax Extension.structure using ( Function; Functional; Relation )
    private module Pairing = Forcing.PairProperties.WithEquality Extension.structure (λ x y equal → equal) (λ x y equal → equal) using ( kPair-injective )
    open Generic generic using ( proper; directed )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) (X Y : S)
      (conditions : (p : S) → ⟨ U p ⟩♯ → ⟨ PartialFunction X Y p ⟩♯)
      (monotone : (p q : S) → ⟨ Entry p q R ⟩♯ → ⟨ q ⊆ˢ p ⟩♯)
      (input : (a : S) → ⟨ a ∈ˢ X ⟩♯ → ⟨ ∃̃[ p ∶ S ] U p ∧̃ (∃̃[ c ∶ S ] Entry a c p) ⟩♯) where

      module Ground = GroundMaps.AtBase b hb
      open Ground using ( embed; checked-value )
      private module Image = CheckImage b (Products.cartesian X Y) using ( image; image-member; image-names )

      private
        root = Construction.comprehend Image.image B (sourceFormula b)

        valid : ⟨ Name B root ⟩♯
        valid = recΩ (Name B root)
          (λ { (A , includes , supported) → Construction.name-bounded A B root supported
            (λ q hq → map♯ (λ { (s , hs , rest) → s , includes s hs , rest })
              (Construction.member-product Image.image B (sourceFormula b) q hq)) })
          (Families.family-support B Image.image (Image.image-names B (fst (proper b hb))))

      name : Extension.ValidName
      name = root , valid

      abstract
        graph : Extension.Carrier
        graph = Extension.value name

        member-reading : (v : Extension.Carrier)
          → Extension.membership v graph
            ≡ (∃̃[ p ∶ S ] U p ∧̃ (∃̃[ a ∶ S ] (a ∈ˢ p) ∧̃ Model._≈ˢ_ (embed a) v))
        member-reading v = Ω♯⁺≡ forward backward
          where
          target : Ω♯⁺ ℓ
          target = ∃̃[ p ∶ S ] U p ∧̃ (∃̃[ a ∶ S ] (a ∈ˢ p) ∧̃ Model._≈ˢ_ (embed a) v)

          forward : ⟨ Extension.membership v graph ⟩♯ → ⟨ target ⟩♯
          forward member = recΩ target
            (λ { (s , rest) → recΩ target
              (λ { (p , entry , hp , equal) →
                let body = subst ⟨_⟩♯ (Construction.entry-reading Image.image B (sourceFormula b) (fst s) p) entry
                in map♯ (λ { (a , checked , ha) → p , hp , ∣ a , ha , sym (Ground.value-reading a s checked) ∙ equal ∣♯ })
                  (subst ⟨_⟩♯ (source-reading b (fst s) p) (snd (snd body))) }) rest })
            (subst ⟨_⟩♯ (Extension.value-entry-reading name v) member)

          backward : ⟨ target ⟩♯ → ⟨ Extension.membership v graph ⟩♯
          backward = recΩ (Extension.membership v graph)
            (λ { (p , hp , rest) → recΩ (Extension.membership v graph)
              (λ { (a , ha , equal) → recΩ (Extension.membership v graph)
                (λ { (x , rest) → recΩ (Extension.membership v graph)
                  (λ { (y , hx , hy , pair) → subst ⟨_⟩♯ (sym (Extension.value-entry-reading name v))
                    ∣ Ground.checkName a , ∣ p , subst ⟨_⟩♯
                      (sym (Construction.entry-reading Image.image B (sourceFormula b) (Checks.check b a) p))
                      (Image.image-member a (subst ⟨_⟩♯ (sym (Products.cartesian-reading X Y a))
                        ∣ x , hx , ∣ y , hy , pair ∣♯ ∣♯) , fst (proper p hp) ,
                        subst ⟨_⟩♯ (sym (source-reading b (Checks.check b a) p)) ∣ a , Checks.checked b a , ha ∣♯) ,
                      hp , Ground.value-reading a (Ground.checkName a) (Checks.checked b a) ∙ equal ∣♯ ∣♯ }) rest }) (fst (conditions p hp) a ha) }) rest })

        entry-reading : (x y : Extension.Carrier)
          → Codes.Entry x y graph
            ≡ (∃̃[ p ∶ S ] U p ∧̃ (∃̃[ a ∶ S ] ∃̃[ c ∶ S ]
              Entry a c p ∧̃ (Model._≈ˢ_ (embed a) x ∧̃ Model._≈ˢ_ (embed c) y)))
        entry-reading x y = Ω♯⁺≡ forward backward
          where
          target : Ω♯⁺ ℓ
          target = ∃̃[ p ∶ S ] U p ∧̃ (∃̃[ a ∶ S ] ∃̃[ c ∶ S ]
            Entry a c p ∧̃ (Model._≈ˢ_ (embed a) x ∧̃ Model._≈ˢ_ (embed c) y))

          forward : ⟨ Codes.Entry x y graph ⟩♯ → ⟨ target ⟩♯
          forward = recΩ target
            (λ { (q , hq , pair) → recΩ target
              (λ { (p , hp , rest) → recΩ target
                (λ { (a , ha , equal) → recΩ target
                  (λ { (i , rest) → map♯ (λ { (c , hi , hc , original) →
                    let same = Pairing.kPair-injective q (embed i) (embed c) x y
                          (subst (λ v → ⟨ Codes.KPair v (embed i) (embed c) ⟩♯) equal (Ground.image-kpair a i c original)) pair
                    in p , hp , ∣ i , ∣ c , ∣ a , ha , original ∣♯ , fst same , snd same ∣♯ ∣♯ }) rest })
                  (fst (conditions p hp) a ha) }) rest }) (subst ⟨_⟩♯ (member-reading q) hq) })

          backward : ⟨ target ⟩♯ → ⟨ Codes.Entry x y graph ⟩♯
          backward = recΩ (Codes.Entry x y graph)
            (λ { (p , hp , rest) → recΩ (Codes.Entry x y graph)
              (λ { (a , rest) → recΩ (Codes.Entry x y graph)
                (λ { (c , entry , equalX , equalY) → map♯
                  (λ { (q , hq , pair) → embed q , subst ⟨_⟩♯ (sym (member-reading (embed q)))
                      ∣ p , hp , ∣ q , hq , refl ∣♯ ∣♯ ,
                    subst2 (λ u v → ⟨ Codes.KPair (embed q) u v ⟩♯) equalX equalY (Ground.image-kpair q a c pair) }) entry }) rest }) rest })

        function : ⟨ Functions.Function (embed X) (embed Y) graph ⟩♯
        function = relation , coverage , functional
          where
          relation : ⟨ Functions.Relation (embed X) (embed Y) graph ⟩♯
          relation q hq = recΩ (∃̃[ x ∶ Extension.Carrier ] ∃̃[ y ∶ Extension.Carrier ]
            Extension.membership x (embed X) ∧̃ (Extension.membership y (embed Y) ∧̃ Codes.KPair q x y))
            (λ { (p , hp , rest) → recΩ (∃̃[ x ∶ Extension.Carrier ] ∃̃[ y ∶ Extension.Carrier ]
              Extension.membership x (embed X) ∧̃ (Extension.membership y (embed Y) ∧̃ Codes.KPair q x y))
              (λ { (a , ha , equal) → map♯ (λ { (x , rest) → embed x , map♯
                (λ { (y , hx , hy , pair) → embed y ,
                  subst ⟨_⟩♯ (sym (Ground.ground-membership x X)) hx ,
                  subst ⟨_⟩♯ (sym (Ground.ground-membership y Y)) hy ,
                  subst (λ v → ⟨ Codes.KPair v (embed x) (embed y) ⟩♯) equal (Ground.image-kpair a x y pair) }) rest })
                (fst (conditions p hp) a ha) }) rest }) (subst ⟨_⟩♯ (member-reading q) hq)

          coverage : (x : Extension.Carrier) → ⟨ Extension.membership x (embed X) ⟩♯
            → ⟨ ∃̃[ y ∶ Extension.Carrier ] Codes.Entry x y graph ⟩♯
          coverage x hx = recΩ (∃̃[ y ∶ Extension.Carrier ] Codes.Entry x y graph)
            (λ { (a , ha , equal) → recΩ (∃̃[ y ∶ Extension.Carrier ] Codes.Entry x y graph)
              (λ { (p , hp , rest) → map♯ (λ { (c , entry) → embed c , subst ⟨_⟩♯ (sym (entry-reading x (embed c)))
                ∣ p , hp , ∣ a , ∣ c , entry , equal , refl ∣♯ ∣♯ ∣♯ }) rest }) (input a ha) })
            (subst ⟨_⟩♯ (Ground.membership-reading X x) hx)

          functional : ⟨ Functions.Functional graph ⟩♯
          functional x y z (first , second) = recΩ (Model._≈ˢ_ y z)
            (λ { (p , hp , rest) → recΩ (Model._≈ˢ_ y z)
              (λ { (a , rest) → recΩ (Model._≈ˢ_ y z)
                (λ { (c , entryP , ax , cy) → recΩ (Model._≈ˢ_ y z)
                  (λ { (q , hq , rest) → recΩ (Model._≈ˢ_ y z)
                    (λ { (d , rest) → recΩ (Model._≈ˢ_ y z)
                      (λ { (f , entryQ , dx , fz) → recΩ (Model._≈ˢ_ y z)
                        (λ { (r , hr , hrp , hrq) → sym cy ∙ cong embed (reflect c f
                          (snd (conditions r hr) a c f
                            (extend-entry r p (snd (snd hrp)) a c entryP ,
                              extend-entry r q (snd (snd hrq)) a f
                                (subst (λ v → ⟨ Entry v f q ⟩♯) (sym (Ground.injective a d (ax ∙ sym dx))) entryQ)))) ∙ fz })
                        (directed p q hp hq) }) rest }) rest }) (subst ⟨_⟩♯ (entry-reading x z) second) }) rest }) rest })
            (subst ⟨_⟩♯ (entry-reading x y) first)
            where
            extend-entry : (r p : S) → ⟨ Entry r p R ⟩♯ → (a c : S) → ⟨ Entry a c p ⟩♯ → ⟨ Entry a c r ⟩♯
            extend-entry r p hrp a c = map♯ (λ { (v , hv , pair) → v , monotone r p hrp v hv , pair })

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) sheafS nr public
