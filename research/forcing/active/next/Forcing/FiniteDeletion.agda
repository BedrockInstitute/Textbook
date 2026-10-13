{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.FiniteDeletion {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∀̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.GraphOperations
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Erase : S → S → S → Ω♯ (ℓ-suc ℓ)
Erase a X Y = ∀̃[ x ∶ S ]
  (((x ∈ˢ Y) ⇒̃ ((x ∈ˢ X) ∧̃ ((x ≈ˢ a) ⇒̃ ⊥̃))) ∧̃
    (((x ∈ˢ X) ∧̃ ((x ≈ˢ a) ⇒̃ ⊥̃)) ⇒̃ (x ∈ˢ Y)))

eraseAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Formula K n
eraseAt a X Y = ∀̇
  (((var zero ∈̇ var (suc Y)) ⇒̇ ((var zero ∈̇ var (suc X)) ∧̇ ((var zero ≐ var (suc a)) ⇒̇ ⊥̇)))
    ∧̇ (((var zero ∈̇ var (suc X)) ∧̇ ((var zero ≐ var (suc a)) ⇒̇ ⊥̇)) ⇒̇ (var zero ∈̇ var (suc Y))))

erase-at-reading : ∀ {n} (a X Y : Fin n) (γ : Vec S n)
  → (γ ⊨ eraseAt a X Y) ≡ Erase (lookup a γ) (lookup X γ) (lookup Y γ)
erase-at-reading a X Y γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  erase-constant-reading : ∀ {n} (a X Y : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (eraseAt a X Y) ≡ Erase (lookup a γ) (lookup X γ) (lookup Y γ)
  erase-constant-reading a X Y γ = Ω♯≡ (λ h → h) (λ h → h)

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasReplacement; hasSeparation; hasUnion )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( successor; successor-spec; natural-unique )
  private module Operations = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( insert; insert-reading )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds; module Defined )

  private
    exclusionSchema : Formula S 2
    exclusionSchema = (var zero ≐ var (suc zero)) ⇒̇ ⊥̇

    exclusionFormula : S → Formula S 1
    exclusionFormula a = unary exclusionSchema (a ∷ [])

    exclusion-reading : (a x : S) → ((x ∷ []) ⊨ exclusionFormula a) ≡ ((x ≈ˢ a) ⇒̃ ⊥̃)
    exclusion-reading a x = unary-reading exclusionSchema (a ∷ []) x

  erase : S → S → S
  erase X a = ℩ (Sets.hasSeparation X (exclusionFormula a))

  erase-reading : (X a x : S) → (x ∈ˢ erase X a) ≡ ((x ∈ˢ X) ∧̃ ((x ≈ˢ a) ⇒̃ ⊥̃))
  erase-reading X a x = ℩-spec (Sets.hasSeparation X (exclusionFormula a)) x
    ∙ cong ((x ∈ˢ X) ∧̃_) (exclusion-reading a x)

  erase-law : (X a : S) → ⟨ Erase a X (erase X a) ⟩♯
  erase-law X a x = subst ⟨_⟩♯ (erase-reading X a x) , subst ⟨_⟩♯ (sym (erase-reading X a x))

  erase-unique : (a X Y : S) → ⟨ Erase a X Y ⟩♯ → Y ≡ erase X a
  erase-unique a X Y law = Sets.extensional (λ x → Ω♯≡
    (λ hy → snd (erase-law X a x) (fst (law x) hy))
    (λ hy → snd (law x) (fst (erase-law X a x) hy)))

  erase-subset : (X a : S) → ⟨ erase X a ⊆ˢ X ⟩♯
  erase-subset X a x hx = fst (fst (erase-law X a x) hx)

  reinsert : (X a : S) → ⟨ a ∈ˢ X ⟩♯ → Operations.insert (erase X a) a ≡ X
  reinsert X a ha = Sets.extensional (λ x → Operations.insert-reading (erase X a) a x
    ∙ Ω♯≡
      (rec¬¬ (x ∈ˢ X)
        (λ { (inl member) → erase-subset X a x member
           ; (inr same) → subst (λ v → ⟨ v ∈ˢ X ⟩♯) (sym (reflect x a same)) ha }))
      (backward x))
    where
    backward : (x : S) → ⟨ x ∈ˢ X ⟩♯ → ⟨ (x ∈ˢ erase X a) ∨̄ (x ≈ˢ a) ⟩♯
    backward x hx = byCases (x ≈ˢ a) ((x ∈ˢ erase X a) ∨̄ (x ≈ˢ a)) (λ same → ∣ inr same ∣¬¬)
      λ different → ∣ inl (snd (erase-law X a x) (hx , different)) ∣¬¬

  private
    movedSchema : Formula S 5
    movedSchema = (entryAt zero (suc (suc zero)) (suc (suc (suc (suc zero))))
      ∧̇ (var (suc zero) ≐ var (suc (suc (suc zero)))))
      ∨̇ (entryAt zero (suc zero) (suc (suc (suc (suc zero))))
        ∧̇ ((var (suc zero) ≐ var (suc (suc zero))) ⇒̇ ⊥̇))

    movedFormula : S → S → S → Formula S 2
    movedFormula n k F = binary movedSchema (n ∷ k ∷ F ∷ [])

    Moved : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
    Moved n k F x y = (Entry x n F ∧̃ (y ≈ˢ k)) ∨̄ (Entry x y F ∧̃ ((y ≈ˢ n) ⇒̃ ⊥̃))

    moved-reading : (n k F x y : S) → ((x ∷ y ∷ []) ⊨ movedFormula n k F) ≡ Moved n k F x y
    moved-reading n k F x y = binary-reading movedSchema (n ∷ k ∷ F ∷ []) x y

  module AtValue (X Y a n F k : S)
    (injection : ⟨ Injection X (Naturals.successor n) F ⟩♯)
    (incoming : ⟨ Entry a k F ⟩♯) (erased : ⟨ Erase a X Y ⟩♯) where

    private module Graph = Functions.Defined Y n (movedFormula n k F) using ( entry-reading; function; graph )
    private
      original = fst injection

      before : (x y : S) → ⟨ Entry x y F ⟩♯ → ⟨ (y ≈ˢ n) ⇒̃ ⊥̃ ⟩♯ → ⟨ y ∈ˢ n ⟩♯
      before x y entry different = rec¬¬ (y ∈ˢ n)
        (λ { (inl member) → member ; (inr same) → ⊥*-rec (different same) })
        (subst ⟨_⟩♯ (Naturals.successor-spec n y)
          (snd (Functions.entry-bounds X (Naturals.successor n) F x y (fst original) entry)))

      moved-before : (x : S) → ⟨ x ∈ˢ Y ⟩♯ → ⟨ Entry x n F ⟩♯ → ⟨ k ∈ˢ n ⟩♯
      moved-before x hx xn = before a k incoming (λ same → snd (fst (erased x) hx)
        (snd injection x a n (xn , subst (λ v → ⟨ Entry a v F ⟩♯) (reflect k n same) incoming)))

      total : (x : S) → ⟨ x ∈ˢ Y ⟩♯ → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ n) ∧̃ ((x ∷ y ∷ []) ⊨ movedFormula n k F) ⟩♯
      total x hx = rec¬¬ Goal pick (fst (snd original) x (fst (fst (erased x) hx)))
        where
        Goal = ∃̄[ y ∶ S ] (y ∈ˢ n) ∧̃ ((x ∷ y ∷ []) ⊨ movedFormula n k F)
        pick : Σ[ y ∶ S ] ⟨ Entry x y F ⟩♯ → ⟨ Goal ⟩♯
        pick (y , entry) = byCases (y ≈ˢ n) Goal
          (λ same → let xn = subst (λ v → ⟨ Entry x v F ⟩♯) (reflect y n same) entry in
            ∣ k , moved-before x hx xn ,
              subst ⟨_⟩♯ (sym (moved-reading n k F x k)) ∣ inl (xn , realize k k refl) ∣¬¬ ∣¬¬)
          λ different → ∣ y , before x y entry different ,
            subst ⟨_⟩♯ (sym (moved-reading n k F x y)) ∣ inr (entry , different) ∣¬¬ ∣¬¬

      unique-selected : (x y z : S) → ⟨ Moved n k F x y ⟩♯ → ⟨ Moved n k F x z ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique-selected x y z first second = rec¬¬ (y ≈ˢ z)
        (λ { (inl (xn , yk)) → rec¬¬ (y ≈ˢ z)
          (λ { (inl (other , zk)) → realize y z (reflect y k yk ∙ sym (reflect z k zk))
             ; (inr (xz , different)) → ⊥*-rec (different (snd (snd original) x z n (xz , xn))) }) second
           ; (inr (xy , different)) → rec¬¬ (y ≈ˢ z)
             (λ { (inl (xn , zk)) → ⊥*-rec (different (snd (snd original) x y n (xy , xn)))
                ; (inr (xz , other)) → snd (snd original) x y z (xy , xz) }) second }) first

      injective-selected : (x y t : S) → ⟨ x ∈ˢ Y ⟩♯ → ⟨ y ∈ˢ Y ⟩♯
        → ⟨ Moved n k F x t ⟩♯ → ⟨ Moved n k F y t ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective-selected x y t hx hy first second = rec¬¬ (x ≈ˢ y)
        (λ { (inl (xn , tk)) → rec¬¬ (x ≈ˢ y)
          (λ { (inl (yn , other)) → snd injection x y n (xn , yn)
             ; (inr (yt , different)) → ⊥*-rec (snd (fst (erased y) hy)
               (snd injection y a k (subst (λ v → ⟨ Entry y v F ⟩♯) (reflect t k tk) yt , incoming))) }) second
           ; (inr (xt , different)) → rec¬¬ (x ≈ˢ y)
             (λ { (inl (yn , tk)) → ⊥*-rec (snd (fst (erased x) hx)
               (snd injection x a k (subst (λ v → ⟨ Entry x v F ⟩♯) (reflect t k tk) xt , incoming)))
                ; (inr (yt , other)) → snd injection x y t (xt , yt) }) second }) first

    graph : S
    graph = Graph.graph

    graph-injection : ⟨ Injection Y n graph ⟩♯
    graph-injection = Graph.function total (λ x y z hx hy hz → unique-selected x y z
      (subst ⟨_⟩♯ (moved-reading n k F x y) hy) (subst ⟨_⟩♯ (moved-reading n k F x z) hz)) ,
      λ x y t (hx , hy) → injective-selected x y t
        (fst (subst ⟨_⟩♯ (Graph.entry-reading x t) hx)) (fst (subst ⟨_⟩♯ (Graph.entry-reading y t) hy))
        (subst ⟨_⟩♯ (moved-reading n k F x t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x t) hx))))
        (subst ⟨_⟩♯ (moved-reading n k F y t) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y t) hy))))

  delete-bound : (X Y a n : S) → ⟨ CardinalLE X (Naturals.successor n) ⟩♯
    → ⟨ a ∈ˢ X ⟩♯ → ⟨ Erase a X Y ⟩♯ → ⟨ CardinalLE Y n ⟩♯
  delete-bound X Y a n graphs ha erased = rec¬¬ (CardinalLE Y n)
    (λ { (F , injection) → map¬¬ (λ { (k , incoming) → AtValue.graph X Y a n F k injection incoming erased ,
      AtValue.graph-injection X Y a n F k injection incoming erased })
      (fst (snd (fst injection)) a ha) }) graphs

  module FamilyImage (A a : S) (contains : (X : S) → ⟨ X ∈ˢ A ⟩♯ → ⟨ a ∈ˢ X ⟩♯) where

    private
      imageFormula : Formula S 2
      imageFormula = binary (eraseAt (suc (suc zero)) (suc zero) zero) (a ∷ [])

      image-formula-reading : (X Y : S) → ((Y ∷ X ∷ []) ⊨ imageFormula) ≡ Erase a X Y
      image-formula-reading X Y = binary-reading (eraseAt (suc (suc zero)) (suc zero) zero) (a ∷ []) Y X

      functional : (X Y Z : S) → ⟨ (Y ∷ X ∷ []) ⊨ imageFormula ⟩♯
        → ⟨ (Z ∷ X ∷ []) ⊨ imageFormula ⟩♯ → ⟨ Y ≈ˢ Z ⟩♯
      functional X Y Z first second = realize Y Z
        (erase-unique a X Y (subst ⟨_⟩♯ (image-formula-reading X Y) first)
          ∙ sym (erase-unique a X Z (subst ⟨_⟩♯ (image-formula-reading X Z) second)))

      supplier = Sets.hasReplacement A imageFormula functional

    image : S
    image = ℩ supplier

    image-reading : (Y : S) → (Y ∈ˢ image) ≡ (∃̄[ X ∶ S ] (X ∈ˢ A) ∧̃ Erase a X Y)
    image-reading Y = ℩-spec supplier Y ∙ cong (λ P → ∃̄[ X ∶ S ] (X ∈ˢ A) ∧̃ P X)
      (funExt (λ X → image-formula-reading X Y))

    private
      relationFormula : Formula S 2
      relationFormula = binary (eraseAt (suc (suc zero)) zero (suc zero)) (a ∷ [])

      relation-reading : (X Y : S) → ((X ∷ Y ∷ []) ⊨ relationFormula) ≡ Erase a X Y
      relation-reading X Y = binary-reading (eraseAt (suc (suc zero)) zero (suc zero)) (a ∷ []) X Y

    private module Graph = Functions.Defined A image relationFormula using ( entry-reading; function; graph )
    private
      total : (X : S) → ⟨ X ∈ˢ A ⟩♯
        → ⟨ ∃̄[ Y ∶ S ] (Y ∈ˢ image) ∧̃ ((X ∷ Y ∷ []) ⊨ relationFormula) ⟩♯
      total X hX = ∣ erase X a , subst ⟨_⟩♯ (sym (image-reading (erase X a))) ∣ X , hX , erase-law X a ∣¬¬ ,
        subst ⟨_⟩♯ (sym (relation-reading X (erase X a))) (erase-law X a) ∣¬¬

      unique : (X Y Z : S) → ⟨ X ∈ˢ A ⟩♯ → ⟨ (X ∷ Y ∷ []) ⊨ relationFormula ⟩♯
        → ⟨ (X ∷ Z ∷ []) ⊨ relationFormula ⟩♯ → ⟨ Y ≈ˢ Z ⟩♯
      unique X Y Z hX first second = realize Y Z
        (erase-unique a X Y (subst ⟨_⟩♯ (relation-reading X Y) first)
          ∙ sym (erase-unique a X Z (subst ⟨_⟩♯ (relation-reading X Z) second)))

      injective : (X Y Z : S) → ⟨ Entry X Z Graph.graph ⟩♯ × ⟨ Entry Y Z Graph.graph ⟩♯ → ⟨ X ≈ˢ Y ⟩♯
      injective X Y Z (first , second) = realize X Y (sym (restore X first) ∙ restore Y second)
        where
        restore : (T : S) → ⟨ Entry T Z Graph.graph ⟩♯ → Operations.insert Z a ≡ T
        restore T entry = cong (λ V → Operations.insert V a)
          (erase-unique a T Z (subst ⟨_⟩♯ (relation-reading T Z)
            (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading T Z) entry)))))
          ∙ reinsert T a (contains T (fst (subst ⟨_⟩♯ (Graph.entry-reading T Z) entry)))

    graph : S
    graph = Graph.graph

    graph-injection : ⟨ Injection A image graph ⟩♯
    graph-injection = Graph.function total unique , injective

    family-bound : ⟨ CardinalLE A image ⟩♯
    family-bound = ∣ graph , graph-injection ∣¬¬

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
