{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( NullResizing )
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.InternalGenericRealization {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf
  using ( null∥∥♯; isSheaf; sepSheaf; extract; ⟨_⟩♯; Ω♯⁺≡; ∥_∥♯[_]; ∥_∥♯ₚ[_]; ∣_∣♯; rec♯; map♯; recΩ; module Connectives )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _⇒̇_; ∀̇_ )
open import Forcing.Coding 𝒮 using ( Entry )
open import Forcing.Names 𝒮 using ( Support )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Generic )
open import Forcing.OrdinaryTheory 𝒮 using ( OrdinaryZFC )
open import Forcing.FunctionSyntax 𝒮 using ( Relation )
import FOL.Semantics
import Forcing.Coding
import Forcing.OrdinaryTheory
import Forcing.OrdinaryOperations
import Forcing.OrdinaryInduction
import Forcing.EntryInduction
import Forcing.Names
import Forcing.GraphOperations
import Forcing.GroundFunctions
import K11.SemanticTransport
import Forcing.InternalNameValues
import Forcing.NameValueGraphs

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}

module FromZFC (model : OrdinaryZFC) (sheafS : isSheaf ℓ S) (nr : NullResizing ℓ) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes )
  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model sheafS using ( hasPair; hasSeparation; hasUnion )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 equality-reflects equality-realizes Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( entry-range; range )
  private module Names = Forcing.Names.WithEquality 𝒮 equality-reflects equality-realizes using ( support-entry )
  private module Values = Forcing.InternalNameValues.FromZFC 𝒮 model sheafS nr using ( module AtSupport )
  private module Sequences = Forcing.NameValueGraphs.FromZFC 𝒮 model sheafS nr using ( module AtGeneric )

  module AtGeneric (B R z : S) (order : ConditionOrder B R z)
    (U : S → Ω♯⁺ ℓ) (generic : Generic B R z U) where

    private module Graphs = Sequences.AtGeneric B R z order U generic using ( Value; value-intro; module AtBase; module Extension )
    module Extension = Graphs.Extension using ( Carrier; ValidName; extensional; membership; modelsZF; representative; sheafQ; structure; value; value-entry-reading )
    private module Model = ZFStructure Extension.structure using ( _∈ˢ_; _≈ˢ_; isSetS )
    private module Codes = Forcing.Coding Extension.structure using ( Entry; entryAt; unary; unary-reading )
    private module Semantics = FOL.Semantics.At Extension.structure (sheafTruth _) Extension.Carrier id using ( _⊨_ )

    abstract
      target-ZF : Forcing.OrdinaryTheory.ModelsZF Extension.structure
      target-ZF = Extension.modelsZF

    private module Induction = Forcing.OrdinaryInduction.FromTheory Extension.structure (λ x y equal → equal) (λ x y equal → equal) target-ZF Extension.sheafQ nr using ( membership-induction )
    private module Entries = Forcing.EntryInduction.WithInduction Extension.structure Induction.membership-induction using ( entry-induction )

    module AtBase (b : S) (hb : ⟨ U b ⟩♯) where

      module Ground = Graphs.AtBase.Ground b hb
      open Ground using ( embed )
      private module Maps = Forcing.GroundFunctions.WithEmbedding 𝒮 Extension.structure equality-reflects (λ x y equal → equal) (λ x y equal → equal) embed Ground.injective Ground.membership-reading Ground.image-kpair using ( entry-reading; image-entry; image-member )

      module AtInternal (C : S) (readingU : (p : S) → U p ≡ (p ∈ˢ C)) where

        private
          boundSchema : Formula Extension.Carrier 4
          boundSchema = (var zero ∈̇ var (suc zero)) ⇒̇ ∀̇ (∀̇
            (Codes.entryAt (suc (suc zero)) (suc zero) (suc (suc (suc (suc zero)))) ⇒̇
              (Codes.entryAt (suc (suc zero)) zero (suc (suc (suc (suc (suc zero))))) ⇒̇
                (var (suc zero) ≐ var zero))))

          Bound : (A F : S) → Extension.Carrier → Extension.Carrier → Ω♯⁺ ℓ
          Bound A F V a = Model._∈ˢ_ a (embed A) ⇒̃ (∀̃[ y ∶ Extension.Carrier ] ∀̃[ r ∶ Extension.Carrier ]
            Codes.Entry a y V ⇒̃ (Codes.Entry a r (embed F) ⇒̃ Model._≈ˢ_ y r))

          boundFormula : (A F : S) → Extension.Carrier → Formula Extension.Carrier 1
          boundFormula A F V = Codes.unary boundSchema (embed A ∷ V ∷ embed F ∷ [])

          bound-reading : (A F : S) (V a : Extension.Carrier)
            → Semantics._⊨_ (a ∷ []) (boundFormula A F V) ≡ Bound A F V a
          bound-reading A F V a = Codes.unary-reading boundSchema (embed A ∷ V ∷ embed F ∷ []) a

        module AtSupport (A : S) (supported : ⟨ Support B A ⟩♯) where

          private module Source = Values.AtSupport B A C supported using ( CompleteGraph; output-reading )

          module AtGraphs (F : S) (complete : ⟨ Source.CompleteGraph F ⟩♯)
            (V : Extension.Carrier) (reading : Graphs.AtBase.AtSupport.GraphReading b hb A supported V) where

            private
              typed : ⟨ Relation A (Operations.range F) F ⟩♯
              typed q hq = map♯ (λ { (x , rest) → x , map♯ (λ { (r , hx , pair) → r , hx ,
                Operations.entry-range F x r ∣ q , hq , pair ∣♯ , pair }) rest }) (fst (fst complete) q hq)

              value-entry : (s : S) → ⟨ s ∈ˢ A ⟩♯ → (y : Extension.Carrier)
                → ⟨ Graphs.Value s y ⟩♯ → ⟨ Codes.Entry (embed s) y V ⟩♯
              value-entry s hs y valued = subst ⟨_⟩♯ (sym (reading (embed s) y)) ∣ s , hs , refl , valued ∣♯

              recover-value : (s : S) (y : Extension.Carrier)
                → ⟨ Codes.Entry (embed s) y V ⟩♯ → ⟨ Graphs.Value s y ⟩♯
              recover-value s y entry = recΩ (Graphs.Value s y)
                (λ { (t , ht , same , valued) → subst (λ t → ⟨ Graphs.Value t y ⟩♯)
                  (Ground.injective t s same) valued }) (subst ⟨_⟩♯ (reading (embed s) y) entry)

              step : (a : Extension.Carrier)
                → ((v c : Extension.Carrier) → ⟨ Codes.Entry v c a ⟩♯ → ⟨ Bound A F V v ⟩♯)
                → ⟨ Bound A F V a ⟩♯
              step a ih ha y r ay ar = recΩ (Model._≈ˢ_ y r)
                (λ { (s , hs , same) → recΩ (Model._≈ˢ_ y r)
                  (λ { (t , rest) → recΩ (Model._≈ˢ_ y r)
                    (λ { (β , output , input , equal) → bound s hs β
                      (subst (λ t → ⟨ Entry t β F ⟩♯) (Ground.injective t s (input ∙ sym same)) output)
                      (λ v c edge → ih v c (subst (λ s → ⟨ Codes.Entry v c s ⟩♯) same edge))
                      y (recover-value s y (subst (λ a → ⟨ Codes.Entry a y V ⟩♯) (sym same) ay)) ∙ equal }) rest })
                  (subst ⟨_⟩♯ (Maps.entry-reading A (Operations.range F) F typed a r) ar) })
                (subst ⟨_⟩♯ (Ground.membership-reading A a) ha)
                where
                bound : (s : S) → ⟨ s ∈ˢ A ⟩♯ → (β : S) → ⟨ Entry s β F ⟩♯
                  → ((v c : Extension.Carrier) → ⟨ Codes.Entry v c (embed s) ⟩♯ → ⟨ Bound A F V v ⟩♯)
                  → (y : Extension.Carrier) → ⟨ Graphs.Value s y ⟩♯ → y ≡ embed β
                bound s hs β output below y = recΩ (Model._≈ˢ_ y (embed β))
                  (λ { (d , code , same) → sym same ∙ root-equal d code })
                  where
                  child-equal : (v : Extension.ValidName) (c : S) → ⟨ Entry (fst v) c s ⟩♯
                    → (α : S) → ⟨ Entry (fst v) α F ⟩♯ → Extension.value v ≡ embed α
                  child-equal v c edge α found = below (embed (fst v)) (embed c)
                    (Maps.image-entry (fst v) c s edge)
                    (subst ⟨_⟩♯ (sym (Ground.membership-reading A (embed (fst v)))) ∣ fst v , child , refl ∣♯)
                    (Extension.value v) (embed α) (value-entry (fst v) child (Extension.value v) (Graphs.value-intro v))
                    (Maps.image-entry (fst v) α F found)
                    where
                    child = fst (Names.support-entry B A s (fst v) c supported hs edge)

                  root-equal : (d : Extension.ValidName) → fst d ≡ s → Extension.value d ≡ embed β
                  root-equal d code = Extension.extensional (Extension.value d) (embed β)
                    (λ δ → Ω♯⁺≡ (forward δ) (backward δ))
                    where
                    forward : (δ : Extension.Carrier) → ⟨ Extension.membership δ (Extension.value d) ⟩♯
                      → ⟨ Extension.membership δ (embed β) ⟩♯
                    forward δ member = recΩ (Extension.membership δ (embed β))
                      (λ { (v , rest) → recΩ (Extension.membership δ (embed β))
                        (λ { (c , edge , accepted , same) → include v c
                          (subst (λ s → ⟨ Entry (fst v) c s ⟩♯) code edge) accepted same }) rest })
                      (subst ⟨_⟩♯ (Extension.value-entry-reading d δ) member)
                      where
                      include : (v : Extension.ValidName) (c : S) → ⟨ Entry (fst v) c s ⟩♯
                        → ⟨ U c ⟩♯ → Extension.value v ≡ δ → ⟨ Extension.membership δ (embed β) ⟩♯
                      include v c edge accepted same = recΩ (Extension.membership δ (embed β))
                        (λ { (α , found) → subst (λ u → ⟨ Extension.membership u (embed β) ⟩♯)
                          same (subst (λ u → ⟨ Extension.membership u (embed β) ⟩♯)
                            (sym (child-equal v c edge α found))
                            (Maps.image-member α β (subst ⟨_⟩♯ (sym (Source.output-reading F complete s β α output))
                              ∣ fst v , ∣ c , edge , subst ⟨_⟩♯ (readingU c) accepted , found ∣♯ ∣♯))) })
                        (snd complete (fst v) (fst (Names.support-entry B A s (fst v) c supported hs edge)))

                    backward : (δ : Extension.Carrier) → ⟨ Extension.membership δ (embed β) ⟩♯
                      → ⟨ Extension.membership δ (Extension.value d) ⟩♯
                    backward δ member = recΩ (Extension.membership δ (Extension.value d))
                      (λ { (α , hα , same) → recΩ (Extension.membership δ (Extension.value d))
                        (λ { (a , rest) → recΩ (Extension.membership δ (Extension.value d))
                          (λ { (c , edge , accepted , found) → include a c edge accepted α found same }) rest })
                        (subst ⟨_⟩♯ (Source.output-reading F complete s β α output) hα) })
                      (subst ⟨_⟩♯ (Ground.membership-reading β δ) member)
                      where
                      include : (a c : S) → ⟨ Entry a c s ⟩♯ → ⟨ c ∈ˢ C ⟩♯ → (α : S)
                        → ⟨ Entry a α F ⟩♯ → embed α ≡ δ → ⟨ Extension.membership δ (Extension.value d) ⟩♯
                      include a c edge accepted α found same = subst ⟨_⟩♯ (sym (Extension.value-entry-reading d δ))
                        ∣ v , ∣ c , subst (λ s → ⟨ Entry a c s ⟩♯) (sym code) edge ,
                          subst ⟨_⟩♯ (sym (readingU c)) accepted , child-equal v c edge α found ∙ same ∣♯ ∣♯
                        where
                        child = fst (Names.support-entry B A s a c supported hs edge)
                        v : Extension.ValidName
                        v = a , ∣ A , child , supported ∣♯

            all : (a : Extension.Carrier) → ⟨ Bound A F V a ⟩♯
            all a = subst ⟨_⟩♯ (bound-reading A F V a)
              (Entries.entry-induction (boundFormula A F V)
                (λ x ih → subst ⟨_⟩♯ (sym (bound-reading A F V x))
                  (step x (λ v c edge → subst ⟨_⟩♯ (bound-reading A F V v) (ih v c edge)))) a)

            value-reading : (s : S) → ⟨ s ∈ˢ A ⟩♯ → (r : S) → ⟨ Entry s r F ⟩♯
              → (y : Extension.Carrier) → ⟨ Graphs.Value s y ⟩♯ → y ≡ embed r
            value-reading s hs r found y valued = all (embed s)
              (subst ⟨_⟩♯ (sym (Ground.membership-reading A (embed s))) ∣ s , hs , refl ∣♯)
              y (embed r) (value-entry s hs y valued) (Maps.image-entry s r F found)

        onto : (y : Extension.Carrier) → ∥ Σ[ r ∶ S ] (embed r ≡ y) ∥♯[ ℓ ]
        onto y = rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _) (λ { (t , same) → rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
          (λ { (A , ht , supported) → with-support t same A ht supported }) (snd t) })
          (Extension.representative y)
          where
          with-support : (t : Extension.ValidName) → Extension.value t ≡ y
            → (A : S) → ⟨ fst t ∈ˢ A ⟩♯ → ⟨ Support B A ⟩♯ → ∥ Σ[ r ∶ S ] (embed r ≡ y) ∥♯[ ℓ ]
          with-support t same A ht supported = rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
            (λ { (F , complete) → rec♯ ∥ _ ∥♯ₚ[ ℓ ] (null∥∥♯ _)
              (λ { (V , reading) → map♯ (λ { (r , found) → r , sym
                (AtSupport.AtGraphs.value-reading A supported F complete V reading (fst t) ht r found
                  y ∣ t , refl , same ∣♯) }) (snd complete (fst t) ht) })
              (Graphs.AtBase.AtSupport.exists b hb A supported) }) (Values.AtSupport.exists B A C supported)

        private
          fiber : (y : Extension.Carrier) → Σ[ a ∶ S ] (embed a ≡ y)
          fiber y = extract sheafS (λ a → (embed a ≡ y) , Model.isSetS (embed a) y)
            (λ a P d f → sepSheaf Extension.sheafQ P d _ _ f)
            (λ a c first second → Ground.injective a c (first ∙ sym second))
            (onto y)

        inverse : Extension.Carrier → S
        inverse y = fst (fiber y)

        target-roundtrip : (y : Extension.Carrier) → embed (inverse y) ≡ y
        target-roundtrip y = snd (fiber y)

        source-roundtrip : (a : S) → inverse (embed a) ≡ a
        source-roundtrip a = Ground.injective (inverse (embed a)) a (target-roundtrip (embed a))

        isomorphism : Iso S Extension.Carrier
        isomorphism = iso embed inverse target-roundtrip source-roundtrip

        private
          equality-reading : (a c : S) → (a ≈ˢ c) ≡ Model._≈ˢ_ (embed a) (embed c)
          equality-reading a c = Ω♯⁺≡ (λ equal → cong embed (equality-reflects a c equal))
            (λ equal → equality-realizes a c (Ground.injective a c equal))

        module Transport = K11.SemanticTransport 𝒮 Extension.structure embed onto equality-reading
          (λ a c → sym (Ground.ground-membership a c))
