{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.SetFunctions {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _≐_; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Relation; Function; Injection )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.BinaryRelations
import Forcing.Products
import Forcing.PairProperties
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian-reading; cartesian )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective )

  entry-bounds : (A B F x y : S) → ⟨ Relation A B F ⟩♯ → ⟨ Entry x y F ⟩♯
    → ⟨ (x ∈ˢ A) ∧̃ (y ∈ˢ B) ⟩♯
  entry-bounds A B F x y typed = rec¬¬ ((x ∈ˢ A) ∧̃ (y ∈ˢ B))
    (λ { (p , hp , pair) → rec¬¬ ((x ∈ˢ A) ∧̃ (y ∈ˢ B))
      (λ { (u , values) → rec¬¬ ((x ∈ˢ A) ∧̃ (y ∈ˢ B))
        (λ { (v , hu , hv , pairUV) →
          let equal = Equality.kPair-injective p x y u v pair pairUV
          in subst (λ a → ⟨ a ∈ˢ A ⟩♯) (sym (fst equal)) hu ,
             subst (λ b → ⟨ b ∈ˢ B ⟩♯) (sym (snd equal)) hv }) values }) (typed p hp) })

  module Defined (A B : S) (φ : Formula S 2) where

    private module Built = Relations.FromFormula A B φ using ( bounded; entry-reading; relation )
    graph : S
    graph = Built.relation

    entry-reading : (x y : S) → Entry x y graph
      ≡ ((x ∈ˢ A) ∧̃ ((y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ φ)))
    entry-reading = Built.entry-reading

    typed : ⟨ Relation A B graph ⟩♯
    typed p hp = map¬¬ (λ { (x , hx , values) → x , map¬¬
      (λ { (y , hy , pair) → y , hx , hy , pair }) values })
      (subst ⟨_⟩♯ (Products.cartesian-reading A B p) (Built.bounded p hp))

    function : ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ B) ∧̃ ((x ∷ y ∷ []) ⊨ φ) ⟩♯)
      → ((x y z : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ φ ⟩♯ → ⟨ (x ∷ z ∷ []) ⊨ φ ⟩♯ → ⟨ y ≈ˢ z ⟩♯)
      → ⟨ Function A B graph ⟩♯
    function total unique = typed ,
      (λ x hx → map¬¬ (λ { (y , hy , body) → y , subst ⟨_⟩♯ (sym (entry-reading x y)) (hx , hy , body) })
        (total x hx)) ,
      λ x y z (hy , hz) → unique x y z (fst (subst ⟨_⟩♯ (entry-reading x y) hy))
        (snd (snd (subst ⟨_⟩♯ (entry-reading x y) hy)))
        (snd (snd (subst ⟨_⟩♯ (entry-reading x z) hz)))

  private
    identityFormula : Formula S 2
    identityFormula = var zero ≐ var (suc zero)

  inclusion : (A B : S) → ⟨ A ⊆ˢ B ⟩♯ → ⟨ ∃̄[ F ∶ S ] Injection A B F ⟩♯
  inclusion A B subset = ∣ Graph.graph , Graph.function
    (λ x hx → ∣ x , subset x hx , realize x x refl ∣¬¬)
    (λ x y z hx xy xz → realize y z (sym (reflect x y xy) ∙ reflect x z xz)) ,
    (λ x y t (hx , hy) → realize x y
      (reflect x t (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx)))
        ∙ sym (reflect y t (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy)))))) ∣¬¬
    where
    module Graph = Defined A B identityFormula

  private
    restrictionFormula : S → Formula S 2
    restrictionFormula F = binary (entryAt zero (suc zero) (suc (suc zero))) (F ∷ [])

    restriction-reading : (F x y : S) → ((x ∷ y ∷ []) ⊨ restrictionFormula F) ≡ Entry x y F
    restriction-reading F x y = binary-reading (entryAt zero (suc zero) (suc (suc zero))) (F ∷ []) x y

  restrict : (A B C F : S) → ⟨ A ⊆ˢ B ⟩♯ → ⟨ Injection B C F ⟩♯
    → ⟨ ∃̄[ G ∶ S ] Injection A C G ⟩♯
  restrict A B C F subset injection = ∣ Graph.graph , Graph.function total unique , injective ∣¬¬
    where
    module Graph = Defined A C (restrictionFormula F)
    original = fst injection

    total : (x : S) → ⟨ x ∈ˢ A ⟩♯
      → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ C) ∧̃ ((x ∷ y ∷ []) ⊨ restrictionFormula F) ⟩♯
    total x hx = map¬¬ (λ { (y , entry) → y , snd (entry-bounds B C F x y (fst original) entry) ,
      subst ⟨_⟩♯ (sym (restriction-reading F x y)) entry }) (fst (snd original) x (subset x hx))

    unique : (x y z : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∷ y ∷ []) ⊨ restrictionFormula F ⟩♯
      → ⟨ (x ∷ z ∷ []) ⊨ restrictionFormula F ⟩♯ → ⟨ y ≈ˢ z ⟩♯
    unique x y z hx hy hz = snd (snd original) x y z
      (subst ⟨_⟩♯ (restriction-reading F x y) hy , subst ⟨_⟩♯ (restriction-reading F x z) hz)

    injective : (x y t : S) → ⟨ Entry x t Graph.graph ⟩♯ × ⟨ Entry y t Graph.graph ⟩♯ → ⟨ x ≈ˢ y ⟩♯
    injective x y t (hx , hy) = snd injection x y t
      (subst ⟨_⟩♯ (restriction-reading F x t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx))) ,
        subst ⟨_⟩♯ (restriction-reading F y t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy))))

  private
    compositionSchema : Formula S 4
    compositionSchema = ∃̇ (entryAt (suc zero) zero (suc (suc (suc zero)))
      ∧̇ entryAt zero (suc (suc zero)) (suc (suc (suc (suc zero)))))

    compositionFormula : S → S → Formula S 2
    compositionFormula F G = binary compositionSchema (F ∷ G ∷ [])

    composition-reading : (F G x z : S) → ((x ∷ z ∷ []) ⊨ compositionFormula F G)
      ≡ (∃̄[ y ∶ S ] Entry x y F ∧̃ Entry y z G)
  composition-reading F G x z = binary-reading compositionSchema (F ∷ G ∷ []) x z

  module Composition (A B C F G : S) (first : ⟨ Injection A B F ⟩♯) (second : ⟨ Injection B C G ⟩♯) where

    private module Graph = Defined A C (compositionFormula F G) using ( entry-reading; function; graph )
    private
      functionF = fst first
      functionG = fst second

    graph : S
    graph = Graph.graph

    entry-reading : (x z : S) → Entry x z graph ≡
      ((x ∈ˢ A) ∧̃ ((z ∈ˢ C) ∧̃ (∃̄[ y ∶ S ] Entry x y F ∧̃ Entry y z G)))
    entry-reading x z = Graph.entry-reading x z
      ∙ cong (λ P → (x ∈ˢ A) ∧̃ ((z ∈ˢ C) ∧̃ P)) (composition-reading F G x z)

    private
      total : (x : S) → ⟨ x ∈ˢ A ⟩♯
        → ⟨ ∃̄[ z ∶ S ] (z ∈ˢ C) ∧̃ ((x ∷ z ∷ []) ⊨ compositionFormula F G) ⟩♯
      total x hx = rec¬¬ (∃̄[ z ∶ S ] (z ∈ˢ C) ∧̃ ((x ∷ z ∷ []) ⊨ compositionFormula F G))
        (λ { (y , xy) → map¬¬ (λ { (z , yz) → z , snd (entry-bounds B C G y z (fst functionG) yz) ,
          subst ⟨_⟩♯ (sym (composition-reading F G x z)) ∣ y , xy , yz ∣¬¬ })
          (fst (snd functionG) y (snd (entry-bounds A B F x y (fst functionF) xy))) }) (fst (snd functionF) x hx)

      unique : (x z t : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∷ z ∷ []) ⊨ compositionFormula F G ⟩♯
        → ⟨ (x ∷ t ∷ []) ⊨ compositionFormula F G ⟩♯ → ⟨ z ≈ˢ t ⟩♯
      unique x z t hx hz ht = rec¬¬ (z ≈ˢ t)
        (λ { (y , xy , yz) → rec¬¬ (z ≈ˢ t)
          (λ { (v , xv , vt) → snd (snd functionG) y z t
            (yz , subst (λ a → ⟨ Entry a t G ⟩♯)
              (sym (reflect y v (snd (snd functionF) x y v (xy , xv)))) vt) })
          (subst ⟨_⟩♯ (composition-reading F G x t) ht) }) (subst ⟨_⟩♯ (composition-reading F G x z) hz)

      injective : (x y t : S) → ⟨ Entry x t Graph.graph ⟩♯ × ⟨ Entry y t Graph.graph ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective x y t (hx , hy) = rec¬¬ (x ≈ˢ y)
        (λ { (u , xu , ut) → rec¬¬ (x ≈ˢ y)
          (λ { (v , yv , vt) → snd first x y u (xu , subst (λ a → ⟨ Entry y a F ⟩♯)
            (sym (reflect u v (snd second u v t (ut , vt)))) yv) })
          (subst ⟨_⟩♯ (composition-reading F G y t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy)))) })
          (subst ⟨_⟩♯ (composition-reading F G x t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx))))

    injection : ⟨ Injection A C graph ⟩♯
    injection = Graph.function total unique , injective

  compose : (A B C F G : S) → ⟨ Injection A B F ⟩♯ → ⟨ Injection B C G ⟩♯
    → ⟨ ∃̄[ H ∶ S ] Injection A C H ⟩♯
  compose A B C F G first second = ∣ Composition.graph A B C F G first second ,
    Composition.injection A B C F G first second ∣¬¬

  retarget : (A B C F : S) → ⟨ Injection A B F ⟩♯
    → ((x y : S) → ⟨ Entry x y F ⟩♯ → ⟨ y ∈ˢ C ⟩♯) → ⟨ Injection A C F ⟩♯
  retarget A B C F injection outputs =
    ((λ p hp → map¬¬ (λ { (x , values) → x , map¬¬
      (λ { (y , hx , hy , pair) → y , hx , outputs x y ∣ p , hp , pair ∣¬¬ , pair }) values })
      (fst (fst injection) p hp)) , snd (fst injection)) , snd injection

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
