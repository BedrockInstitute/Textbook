{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import FOL.ZFStructure using ( ZFStructure; ZFStructureₕ )

module Forcing.OrdinaryChoice {ℓ} (𝒮 : ZFStructureₕ ℓ) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ∃̇_; ∀̇_; ∃̇∈; ∀̇∈ )
open import FOL.Semantics 𝒮 using ( module At )
open import FOL.ZFModel 𝒮 using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; unary; unary-reading; binary; binary-reading )
open import Forcing.Choice 𝒮 using ( HasChoice; NonemptyCells; DisjointCells; Transversal )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
import Forcing.Products
import Forcing.GraphOperations
import Forcing.BinaryRelations

open hPropView 𝒮
open At S id using ( _⊨_ )

Row : S → S → hProp ℓ
Row T r = ∀[ p ∶ S ]
  ((p ∈ˢ r) ⇒ (∃[ x ∶ S ] (x ∈ˢ T) ⊓ KPair p T x))
  ⊓ ((∃[ x ∶ S ] (x ∈ˢ T) ⊓ KPair p T x) ⇒ (p ∈ˢ r))

rowAt : ∀ {n} → Fin n → Fin n → Formula S n
rowAt T r = ∀̇
  (((var zero ∈̇ var (suc r)) ⇒̇
    ∃̇∈ (var (suc T)) (kPairAt (suc zero) (suc (suc T)) zero))
  ∧̇ ((∃̇∈ (var (suc T)) (kPairAt (suc zero) (suc (suc T)) zero))
    ⇒̇ (var zero ∈̇ var (suc r))))

row-reading : ∀ {n} (T r : Fin n) (γ : Vec S n)
  → (γ ⊨ rowAt T r) ≡ Row (lookup T γ) (lookup r γ)
row-reading T r γ = refl

Selected : S → S → hProp ℓ
Selected A C = ∀[ T ∶ S ] ((T ⊆ˢ A) ⊓ (∃[ x ∶ S ] x ∈ˢ T)) ⇒
  (∃[ x ∶ S ] (x ∈ˢ T) ⊓ (Entry T x C
    ⊓ (∀[ y ∶ S ] Entry T y C ⇒ (y ≈ˢ x))))

Legal : S → S → hProp ℓ
Legal A C = ∀[ T ∶ S ] ∀[ x ∶ S ] Entry T x C ⇒ ((T ⊆ˢ A) ⊓ (x ∈ˢ T))

selectedAt : ∀ {n} → Fin n → Fin n → Formula S n
selectedAt A C = ∀̇
  (((∀̇∈ (var zero) (var zero ∈̇ var (suc (suc A))))
    ∧̇ (∃̇ (var zero ∈̇ var (suc zero)))) ⇒̇
  ∃̇ ((var zero ∈̇ var (suc zero)) ∧̇
    (entryAt (suc zero) zero (suc (suc C)) ∧̇
      ∀̇ (entryAt (suc (suc zero)) zero (suc (suc (suc C)))
        ⇒̇ (var zero ≐ var (suc zero))))))

selected-reading : ∀ {n} (A C : Fin n) (γ : Vec S n)
  → (γ ⊨ selectedAt A C) ≡ Selected (lookup A γ) (lookup C γ)
selected-reading A C γ = refl

legalAt : ∀ {n} → Fin n → Fin n → Formula S n
legalAt A C = ∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc C)) ⇒̇
  ((∀̇∈ (var (suc zero)) (var zero ∈̇ var (suc (suc (suc A)))))
    ∧̇ (var zero ∈̇ var (suc zero)))))

legal-reading : ∀ {n} (A C : Fin n) (γ : Vec S n)
  → (γ ⊨ legalAt A C) ≡ Legal (lookup A γ) (lookup C γ)
legal-reading A C γ = refl

HasSelectors : Type ℓ
HasSelectors = (A : S) → ⟨ ∃[ C ∶ S ] Legal A C ⊓ Selected A C ⟩

FamilySelected : S → S → hProp ℓ
FamilySelected A F = ∀[ a ∶ S ] (a ∈ˢ A) ⇒
  (∃[ x ∶ S ] (x ∈ˢ a) ⊓ (Entry a x F
    ⊓ (∀[ y ∶ S ] Entry a y F ⇒ (y ≈ˢ x))))

FamilyLegal : S → S → hProp ℓ
FamilyLegal A F = ∀[ a ∶ S ] ∀[ x ∶ S ] Entry a x F ⇒ ((a ∈ˢ A) ⊓ (x ∈ˢ a))

FamilyChoice : S → S → hProp ℓ
FamilyChoice A F = FamilyLegal A F ⊓ FamilySelected A F

familySelectedAt : ∀ {n} → Fin n → Fin n → Formula S n
familySelectedAt A F = ∀̇∈ (var A) (∃̇
  ((var zero ∈̇ var (suc zero)) ∧̇
    (entryAt (suc zero) zero (suc (suc F)) ∧̇
      ∀̇ (entryAt (suc (suc zero)) zero (suc (suc (suc F)))
        ⇒̇ (var zero ≐ var (suc zero))))))

familyLegalAt : ∀ {n} → Fin n → Fin n → Formula S n
familyLegalAt A F = ∀̇ (∀̇ (entryAt (suc zero) zero (suc (suc F)) ⇒̇
  ((var (suc zero) ∈̇ var (suc (suc A))) ∧̇ (var zero ∈̇ var (suc zero)))))

familyChoiceAt : ∀ {n} → Fin n → Fin n → Formula S n
familyChoiceAt A F = familyLegalAt A F ∧̇ familySelectedAt A F

family-choice-reading : ∀ {n} (A F : Fin n) (γ : Vec S n)
  → (γ ⊨ familyChoiceAt A F) ≡ FamilyChoice (lookup A γ) (lookup F γ)
family-choice-reading A F γ = refl

HasFamilyChoice : Type ℓ
HasFamilyChoice = (A : S) → ⟨ NonemptyCells A ⟩ → ⟨ ∃[ F ∶ S ] FamilyChoice A F ⟩

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩)
  (models : ModelsZF) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairs = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair; unordered; unordered-singleton )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-reading )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading; range )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )

  private
    row : S → S
    row T = Products.cartesian (Pairs.unordered T T) T

    row-spec : (T : S) → ⟨ Row T (row T) ⟩
    row-spec T p = forward , backward
      where
      forward : ⟨ p ∈ˢ row T ⟩ → ⟨ ∃[ x ∶ S ] (x ∈ˢ T) ⊓ KPair p T x ⟩
      forward hp = rec₁ ⟨ ∃[ x ∶ S ] (x ∈ˢ T) ⊓ KPair p T x ⟩isProp
        (λ { (u , hu , values) → map₁
          (λ { (x , hx , pair) → x , hx , subst (λ v → ⟨ KPair p v x ⟩)
            (reflect u T (snd (Pairs.unordered-singleton T) u hu)) pair }) values })
        (subst ⟨_⟩ (Products.cartesian-reading (Pairs.unordered T T) T p) hp)

      backward : ⟨ ∃[ x ∶ S ] (x ∈ˢ T) ⊓ KPair p T x ⟩ → ⟨ p ∈ˢ row T ⟩
      backward = rec₁ ⟨ p ∈ˢ row T ⟩isProp (λ { (x , hx , pair) →
        subst ⟨_⟩ (sym (Products.cartesian-reading (Pairs.unordered T T) T p))
          ∣ T , fst (Pairs.unordered-singleton T) , ∣ x , hx , pair ∣₁ ∣₁ })

    row-unique : (T r s : S) → ⟨ Row T r ⟩ → ⟨ Row T s ⟩ → r ≡ s
    row-unique T r s hr hs = Sets.extensional
      (λ p → ⇔toPath (λ hp → snd (hs p) (fst (hr p) hp))
        (λ hp → snd (hr p) (fst (hs p) hp)))

  module AtSet (A : S) where

    P : S
    P = ℩ (Sets.hasPower A)

    private
      X = Products.cartesian P A
      Q = ℩ (Sets.hasPower X)

      rowsSchema : Formula S 2
      rowsSchema = ∃̇∈ (var (suc zero))
        ((∃̇ (var zero ∈̇ var (suc zero))) ∧̇ rowAt zero (suc zero))

      rowsFormula : Formula S 1
      rowsFormula = unary rowsSchema (P ∷ [])

      rows-reading : (r : S) → ((r ∷ []) ⊨ rowsFormula)
        ≡ (∃[ T ∶ S ] (T ∈ˢ P) ⊓ ((∃[ x ∶ S ] x ∈ˢ T) ⊓ Row T r))
      rows-reading r = unary-reading rowsSchema (P ∷ []) r

      rowsSupplier = Sets.hasSeparation Q rowsFormula
      rows = ℩ rowsSupplier

      rows-spec : (r : S) → (r ∈ˢ rows)
        ≡ ((r ∈ˢ Q) ⊓ (∃[ T ∶ S ] (T ∈ˢ P)
          ⊓ ((∃[ x ∶ S ] x ∈ˢ T) ⊓ Row T r)))
      rows-spec r = ℩-spec rowsSupplier r ∙ cong ((r ∈ˢ Q) ⊓_) (rows-reading r)

      row-in : (T : S) → ⟨ T ⊆ˢ A ⟩ → ⟨ ∃[ x ∶ S ] x ∈ˢ T ⟩ → ⟨ row T ∈ˢ rows ⟩
      row-in T subset nonempty = subst ⟨_⟩ (sym (rows-spec (row T)))
        (subst ⟨_⟩ (sym (℩-spec (Sets.hasPower X) (row T)))
          (λ p hp → rec₁ ⟨ p ∈ˢ X ⟩isProp (λ { (x , hx , pair) →
            subst ⟨_⟩ (sym (Products.cartesian-reading P A p))
              ∣ T , subst ⟨_⟩ (sym (℩-spec (Sets.hasPower A) T)) subset ,
                ∣ x , subset x hx , pair ∣₁ ∣₁ }) (fst (row-spec T p) hp)) ,
          ∣ T , subst ⟨_⟩ (sym (℩-spec (Sets.hasPower A) T)) subset , nonempty , row-spec T ∣₁)

      inhabited : ⟨ NonemptyCells rows ⟩
      inhabited r hr = rec₁ ⟨ ∃[ p ∶ S ] p ∈ˢ r ⟩isProp
        (λ { (T , hT , nonempty , reading) → map₁ (λ { (x , hx) →
          Pairs.ordered T x , snd (reading (Pairs.ordered T x))
            ∣ x , hx , Pairs.ordered-pair T x ∣₁ }) nonempty })
        (snd (subst ⟨_⟩ (rows-spec r) hr))

      disjoint : ⟨ DisjointCells rows ⟩
      disjoint r hr s hs p hp hq = rec₁ ⟨ r ≈ˢ s ⟩isProp
        (λ { (T , hT , nonemptyT , readingT) → rec₁ ⟨ r ≈ˢ s ⟩isProp
          (λ { (U , hU , nonemptyU , readingU) → rec₁ ⟨ r ≈ˢ s ⟩isProp
            (λ { (x , hx , pairT) → rec₁ ⟨ r ≈ˢ s ⟩isProp
              (λ { (y , hy , pairU) → realize r s (row-unique T r s readingT
                (subst (λ v → ⟨ Row v s ⟩)
                  (sym (fst (Equality.kPair-injective p T x U y pairT pairU))) readingU)) })
              (fst (readingU p) hq) }) (fst (readingT p) hp) })
          (snd (subst ⟨_⟩ (rows-spec s) hs)) }) (snd (subst ⟨_⟩ (rows-spec r) hr))

    hasSelector : ⟨ ∃[ C ∶ S ] Legal A C ⊓ Selected A C ⟩
    hasSelector = map₁ normalize (choice rows inhabited disjoint)
      where
      normalize : Σ[ C ∶ S ] ⟨ Transversal rows C ⟩
        → Σ[ B ∶ S ] ⟨ Legal A B ⊓ Selected A B ⟩
      normalize (C , transversal) = B , legal , selected
        where
        supplier = Sets.hasSeparation (Graphs.union rows) (var zero ∈̇ con C)
        B = ℩ supplier

        legal : ⟨ Legal A B ⟩
        legal T x = rec₁ ⟨ (T ⊆ˢ A) ⊓ (x ∈ˢ T) ⟩isProp
          (λ { (p , hp , pair) → rec₁ ⟨ (T ⊆ˢ A) ⊓ (x ∈ˢ T) ⟩isProp
            (λ { (r , hr , hp) → rec₁ ⟨ (T ⊆ˢ A) ⊓ (x ∈ˢ T) ⟩isProp
              (λ { (U , hU , nonempty , reading) → rec₁ ⟨ (T ⊆ˢ A) ⊓ (x ∈ˢ T) ⟩isProp
                (λ { (y , hy , pairU) →
                  let equal = Equality.kPair-injective p T x U y pair pairU
                  in subst (λ v → ⟨ v ⊆ˢ A ⟩) (sym (fst equal))
                       (subst ⟨_⟩ (℩-spec (Sets.hasPower A) U) hU) ,
                     subst2 (λ v w → ⟨ w ∈ˢ v ⟩) (sym (fst equal)) (sym (snd equal)) hy })
                (fst (reading p) hp) }) (snd (subst ⟨_⟩ (rows-spec r) hr)) })
            (subst ⟨_⟩ (Graphs.union-reading rows p) (fst (subst ⟨_⟩ (℩-spec supplier p) hp))) })

        selected : ⟨ Selected A B ⟩
        selected T (subset , nonempty) = rec₁ ⟨ Target ⟩isProp from-point
          (transversal (row T) (row-in T subset nonempty))
          where
          Target = ∃[ x ∶ S ] (x ∈ˢ T) ⊓ (Entry T x B
            ⊓ (∀[ y ∶ S ] Entry T y B ⇒ (y ≈ˢ x)))

          from-point : Σ[ p ∶ S ] ⟨ ((p ∈ˢ C) ⊓ (p ∈ˢ row T))
              ⊓ (∀[ q ∶ S ] ((q ∈ˢ C) ⊓ (q ∈ˢ row T)) ⇒ (q ≈ˢ p)) ⟩
            → ⟨ Target ⟩
          from-point (p , (hpC , hpRow) , unique) = map₁ build (fst (row-spec T p) hpRow)
            where
            build : Σ[ x ∶ S ] ⟨ (x ∈ˢ T) ⊓ KPair p T x ⟩
              → Σ[ x ∶ S ] ⟨ (x ∈ˢ T) ⊓ (Entry T x B
                ⊓ (∀[ y ∶ S ] Entry T y B ⇒ (y ≈ˢ x))) ⟩
            build (x , hx , pair) = x , hx , entry , unique-output
              where
              entry : ⟨ Entry T x B ⟩
              entry = ∣ p , subst ⟨_⟩ (sym (℩-spec supplier p))
                (subst ⟨_⟩ (sym (Graphs.union-reading rows p))
                  ∣ row T , row-in T subset nonempty , hpRow ∣₁ , hpC) , pair ∣₁

              unique-output : (y : S) → ⟨ Entry T y B ⟩ → ⟨ y ≈ˢ x ⟩
              unique-output y = rec₁ ⟨ y ≈ˢ x ⟩isProp
                (λ { (q , hq , pairY) → extract q hq pairY })
                where
                extract : (q : S) → ⟨ q ∈ˢ B ⟩ → ⟨ KPair q T y ⟩ → ⟨ y ≈ˢ x ⟩
                extract q hq pairY = realize y x (snd (Equality.kPair-injective p T y T x
                  (subst (λ v → ⟨ KPair v T y ⟩) equal pairY) pair))
                  where
                  qC = snd (subst ⟨_⟩ (℩-spec supplier q) hq)
                  qRow = snd (row-spec T q) ∣ y , snd (legal T y ∣ q , hq , pairY ∣₁) , pairY ∣₁
                  equal = reflect q p (unique q (qC , qRow))

  hasSelectors : HasSelectors
  hasSelectors A = AtSet.hasSelector A

  hasFamilyChoice : HasFamilyChoice
  hasFamilyChoice A nonempty = map₁ build (hasSelectors (Graphs.union A))
    where
    U = Graphs.union A

    build : Σ[ C ∶ S ] ⟨ Legal U C ⊓ Selected U C ⟩
      → Σ[ F ∶ S ] ⟨ FamilyChoice A F ⟩
    build (C , legalC , selectedC) = F , legal , selected
      where
      φ = binary (entryAt zero (suc zero) (suc (suc zero))) (C ∷ [])
      module Relation = Relations.FromFormula A U φ using ( entry-reading; relation )
      F = Relation.relation

      reading : (a x : S) → Entry a x F ≡ ((a ∈ˢ A) ⊓ ((x ∈ˢ U) ⊓ Entry a x C))
      reading a x = Relation.entry-reading a x ∙ cong ((a ∈ˢ A) ⊓_)
        (cong ((x ∈ˢ U) ⊓_)
          (binary-reading (entryAt zero (suc zero) (suc (suc zero))) (C ∷ []) a x))

      member : (a x : S) → ⟨ a ∈ˢ A ⟩ → ⟨ x ∈ˢ a ⟩ → ⟨ x ∈ˢ U ⟩
      member a x ha hx = subst ⟨_⟩ (sym (Graphs.union-reading A x)) ∣ a , ha , hx ∣₁

      legal : ⟨ FamilyLegal A F ⟩
      legal a x entry = fst cell , snd (legalC a x (snd (snd cell)))
        where
        cell = subst ⟨_⟩ (reading a x) entry

      selected : ⟨ FamilySelected A F ⟩
      selected a ha = map₁ (λ { (x , hx , entry , unique) → x , hx ,
        subst ⟨_⟩ (sym (reading a x)) (ha , member a x ha hx , entry) ,
          λ y ey → unique y (snd (snd (subst ⟨_⟩ (reading a y) ey))) })
        (selectedC a ((λ x hx → member a x ha hx) , nonempty a ha))

module FromZFC (model : OrdinaryZFC) where

  private module Sets = Forcing.OrdinaryOperations.FromZFC 𝒮 model using ( extensional; hasChoice; hasPair; hasPower; hasSeparation; hasUnion )
  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) Sets.hasChoice public
