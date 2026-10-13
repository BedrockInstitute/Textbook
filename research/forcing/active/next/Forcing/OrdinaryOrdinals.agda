{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryOrdinals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( con; var; _∈̇_; _⇒̇_; ⊥̇ )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Transitivity 𝒮 using ( Transitive )
open import Forcing.Infinity 𝒮 using ( Empty )
open import Forcing.OrdinalSyntax 𝒮 public
  using ( Ordinal; Comparable; Minimum; ordinalAt; ordinal-transitive; ordinal-irreflexive
        ; ordinal-relation-transitive; ordinal-comparable; ordinal-minimum )
open import Forcing.Coding 𝒮 using ( Entry )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.GraphOperations
import Forcing.BinaryRelations
import Forcing.WellOrder
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬; map¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasFoundation; hasPair; hasPower; hasSeparation; hasUnion; hasReplacement )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( formula-induction; natural-transitive; no-self-member; omega-transitive; successor; successor-spec; successor-transitive; zero-empty; zero-set; ω; natural-unique )
  private module Graphs = Forcing.GraphOperations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion using ( union; union-reading; range )
  private module Relations = Forcing.BinaryRelations.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( module FromFormula )
  private module Orders = Forcing.WellOrder 𝒮 using ( WellOrder )
  open Graphs public using ( union; union-reading )

  private
    from-members : (A : S) → ⟨ Transitive A ⟩♯
      → ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ Transitive x ⟩♯)
      → ⟨ Comparable A ⟩♯ → ⟨ Ordinal A ⟩♯
    from-members A trans hereditary comparable = trans ,
      ((λ x hx → Naturals.no-self-member x) ,
        (λ x hx y hy z hz xy yz → hereditary z hz y yz x xy) , comparable) ,
      λ D body → Sets.hasFoundation D (snd body)

  transitive-subset : (A B : S) → ⟨ Ordinal A ⟩♯ → ⟨ B ⊆ˢ A ⟩♯
    → ⟨ Transitive B ⟩♯ → ⟨ Ordinal B ⟩♯
  transitive-subset A B ordinal subset trans = trans ,
    ((λ x hx → ordinal-irreflexive A ordinal x (subset x hx)) ,
      (λ x hx y hy z hz → ordinal-relation-transitive A ordinal
        x (subset x hx) y (subset y hy) z (subset z hz)) ,
      (λ x hx y hy → ordinal-comparable A ordinal x (subset x hx) y (subset y hy))) ,
    λ D body → ordinal-minimum A ordinal D
      ((λ x hx → subset x (fst body x hx)) , snd body)

  member-transitive : (A x : S) → ⟨ Ordinal A ⟩♯ → ⟨ x ∈ˢ A ⟩♯ → ⟨ Transitive x ⟩♯
  member-transitive A x ordinal hx y hy z hz = ordinal-relation-transitive A ordinal
    z (ordinal-transitive A ordinal y (ordinal-transitive A ordinal x hx y hy) z hz)
    y (ordinal-transitive A ordinal x hx y hy) x hx hz hy

  member-ordinal : (A x : S) → ⟨ Ordinal A ⟩♯ → ⟨ x ∈ˢ A ⟩♯ → ⟨ Ordinal x ⟩♯
  member-ordinal A x ordinal hx = transitive-subset A x ordinal
    (ordinal-transitive A ordinal x hx) (member-transitive A x ordinal hx)

  empty-ordinal : (e : S) → ⟨ Empty e ⟩♯ → ⟨ Ordinal e ⟩♯
  empty-ordinal e empty = from-members e (λ x hx → ⊥*-rec (empty x hx))
    (λ x hx → ⊥*-rec (empty x hx)) (λ x hx → ⊥*-rec (empty x hx))

  zero-ordinal : ⟨ Ordinal Naturals.zero-set ⟩♯
  zero-ordinal = empty-ordinal Naturals.zero-set Naturals.zero-empty

  private
    difference : S → S → S
    difference A B = ℩ (Sets.hasSeparation B ((var zero ∈̇ con A) ⇒̇ ⊥̇))

    difference-reading : (A B x : S)
      → (x ∈ˢ difference A B) ≡ ((x ∈ˢ B) ∧̃ ((x ∈ˢ A) ⇒̃ ⊥̃))
    difference-reading A B x = ℩-spec (Sets.hasSeparation B ((var zero ∈̇ con A) ⇒̇ ⊥̇)) x

    proper-nonempty : (A B : S) → ⟨ A ⊆ˢ B ⟩♯
      → (⟨ A ≈ˢ B ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ ∃̄[ x ∶ S ] x ∈ˢ difference A B ⟩♯
    proper-nonempty A B subset different = byCases Target Target (λ nonempty → nonempty)
      λ absent → ⊥*-rec (different (realize A B (Sets.extensional
        (λ x → Ω♯≡ (subset x) (reverse absent x)))))
      where
      Target = ∃̄[ x ∶ S ] x ∈ˢ difference A B
      reverse : ⟨ ¬̃ Target ⟩♯ → (x : S) → ⟨ x ∈ˢ B ⟩♯ → ⟨ x ∈ˢ A ⟩♯
      reverse absent x hx = byCases (x ∈ˢ A) (x ∈ˢ A) (λ member → member)
        λ absentA → ⊥*-rec (absent ∣ x , subst ⟨_⟩♯ (sym (difference-reading A B x)) (hx , absentA) ∣¬¬)

  proper-subset-member : (A B : S) → ⟨ Ordinal A ⟩♯ → ⟨ Ordinal B ⟩♯
    → ⟨ A ⊆ˢ B ⟩♯ → (⟨ A ≈ˢ B ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯) → ⟨ A ∈ˢ B ⟩♯
  proper-subset-member A B ordinalA ordinalB subset different = rec¬¬ (A ∈ˢ B)
    identify (ordinal-minimum B ordinalB D
      ((λ x hx → fst (subst ⟨_⟩♯ (difference-reading A B x) hx)) , proper-nonempty A B subset different))
    where
    D = difference A B

    identify : Σ[ x ∶ S ] ⟨ (x ∈ˢ D)
        ∧̃ (∀̃[ y ∶ S ] (y ∈ˢ D) ⇒̃ ((y ∈ˢ x) ⇒̃ ⊥̃)) ⟩♯ → ⟨ A ∈ˢ B ⟩♯
    identify (x , hx , minimum) = subst (λ v → ⟨ v ∈ˢ B ⟩♯) (sym equal) (fst cell)
      where
      cell = subst ⟨_⟩♯ (difference-reading A B x) hx

      into : (y : S) → ⟨ y ∈ˢ A ⟩♯ → ⟨ y ∈ˢ x ⟩♯
      into y hy = rec¬¬ (y ∈ˢ x)
        (λ { (inl same) → ⊥*-rec (snd cell
            (subst (λ z → ⟨ z ∈ˢ A ⟩♯) (reflect y x same) hy))
           ; (inr lower) → rec¬¬ (y ∈ˢ x)
             (λ { (inl member) → member
                ; (inr upper) → ⊥*-rec (snd cell (ordinal-transitive A ordinalA y hy x upper)) }) lower })
        (ordinal-comparable B ordinalB y (subset y hy) x (fst cell))

      out : (y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ y ∈ˢ A ⟩♯
      out y hy = byCases (y ∈ˢ A) (y ∈ˢ A) (λ member → member)
        λ absent → ⊥*-rec (minimum y
        (subst ⟨_⟩♯ (sym (difference-reading A B y))
          (ordinal-transitive B ordinalB x (fst cell) y hy , absent)) hy)

      equal : A ≡ x
      equal = Sets.extensional (λ y → Ω♯≡ (into y) (out y))

  trichotomy : (A B : S) → ⟨ Ordinal A ⟩♯ → ⟨ Ordinal B ⟩♯
    → ⟨ (A ≈ˢ B) ∨̄ ((A ∈ˢ B) ∨̄ (B ∈ˢ A)) ⟩♯
  trichotomy A B ordinalA ordinalB = compare
    where
    supplier = Sets.hasSeparation A (var zero ∈̇ con B)
    I = ℩ supplier

    subsetA : ⟨ I ⊆ˢ A ⟩♯
    subsetA x hx = fst (subst ⟨_⟩♯ (℩-spec supplier x) hx)

    subsetB : ⟨ I ⊆ˢ B ⟩♯
    subsetB x hx = snd (subst ⟨_⟩♯ (℩-spec supplier x) hx)

    trans : ⟨ Transitive I ⟩♯
    trans x hx y hy = subst ⟨_⟩♯ (sym (℩-spec supplier y))
      (ordinal-transitive A ordinalA x (subsetA x hx) y hy ,
        ordinal-transitive B ordinalB x (subsetB x hx) y hy)

    ordinalI = transitive-subset A I ordinalA subsetA trans

    compare : ⟨ (A ≈ˢ B) ∨̄ ((A ∈ˢ B) ∨̄ (B ∈ˢ A)) ⟩♯
    compare = byCases (I ≈ˢ A) Goal
      (λ sameI → byCases (A ≈ˢ B) Goal (λ same → ∣ inl same ∣¬¬)
        λ different → ∣ inr ∣ inl (proper-subset-member A B ordinalA ordinalB
          (subst (λ v → ⟨ v ⊆ˢ B ⟩♯) (reflect I A sameI) subsetB) different) ∣¬¬ ∣¬¬)
      λ differentA → byCases (I ≈ˢ B) Goal
        (λ sameB → ∣ inr ∣ inr (subst (λ v → ⟨ v ∈ˢ A ⟩♯) (reflect I B sameB)
          (proper-subset-member I A ordinalI ordinalA subsetA differentA)) ∣¬¬ ∣¬¬)
        λ differentB → ⊥*-rec (Naturals.no-self-member I
          (subst ⟨_⟩♯ (sym (℩-spec supplier I))
            (proper-subset-member I A ordinalI ordinalA subsetA differentA ,
              proper-subset-member I B ordinalI ordinalB subsetB differentB)))
      where Goal = (A ≈ˢ B) ∨̄ ((A ∈ˢ B) ∨̄ (B ∈ˢ A))

  from-ordinal-members : (A : S) → ⟨ Transitive A ⟩♯
    → ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ Ordinal x ⟩♯) → ⟨ Ordinal A ⟩♯
  from-ordinal-members A trans ordinals = from-members A trans
    (λ x hx → ordinal-transitive x (ordinals x hx))
    (λ x hx y hy → trichotomy x y (ordinals x hx) (ordinals y hy))

  successor-ordinal : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Ordinal (Naturals.successor A) ⟩♯
  successor-ordinal A ordinal = from-members (Naturals.successor A)
    (Naturals.successor-transitive A (ordinal-transitive A ordinal)) hereditary comparable
    where
    hereditary : (x : S) → ⟨ x ∈ˢ Naturals.successor A ⟩♯ → ⟨ Transitive x ⟩♯
    hereditary x hx = rec¬¬ (Transitive x)
      (λ { (inl member) → member-transitive A x ordinal member
         ; (inr same) → subst (λ v → ⟨ Transitive v ⟩♯) (sym (reflect x A same))
           (ordinal-transitive A ordinal) }) (subst ⟨_⟩♯ (Naturals.successor-spec A x) hx)

    comparable : ⟨ Comparable (Naturals.successor A) ⟩♯
    comparable x hx y hy = rec¬¬ ((x ≈ˢ y) ∨̄ ((x ∈ˢ y) ∨̄ (y ∈ˢ x)))
      (λ { (inl memberX) → rec¬¬ ((x ≈ˢ y) ∨̄ ((x ∈ˢ y) ∨̄ (y ∈ˢ x)))
        (λ { (inl memberY) → ordinal-comparable A ordinal x memberX y memberY
           ; (inr sameY) → ∣ inr ∣ inl (subst (λ v → ⟨ x ∈ˢ v ⟩♯)
             (sym (reflect y A sameY)) memberX) ∣¬¬ ∣¬¬ }) (subst ⟨_⟩♯ (Naturals.successor-spec A y) hy)
         ; (inr sameX) → rec¬¬ ((x ≈ˢ y) ∨̄ ((x ∈ˢ y) ∨̄ (y ∈ˢ x)))
           (λ { (inl memberY) → ∣ inr ∣ inr (subst (λ v → ⟨ y ∈ˢ v ⟩♯)
               (sym (reflect x A sameX)) memberY) ∣¬¬ ∣¬¬
              ; (inr sameY) → ∣ inl (realize x y (reflect x A sameX ∙ sym (reflect y A sameY))) ∣¬¬ })
           (subst ⟨_⟩♯ (Naturals.successor-spec A y) hy) }) (subst ⟨_⟩♯ (Naturals.successor-spec A x) hx)

  successor-injective : (A B : S) → ⟨ Ordinal A ⟩♯ → ⟨ Ordinal B ⟩♯
    → Naturals.successor A ≡ Naturals.successor B → A ≡ B
  successor-injective A B ordinalA ordinalB equal = reflect A B
    (rec¬¬ (A ≈ˢ B)
      (λ { (inl same) → same
         ; (inr lower) → rec¬¬ (A ≈ˢ B)
           (λ { (inl member) → ⊥*-rec (strict-impossible A B ordinalB member equal)
              ; (inr member) → ⊥*-rec (strict-impossible B A ordinalA member (sym equal)) }) lower })
      (trichotomy A B ordinalA ordinalB))
    where
    strict-impossible : (X Y : S) → ⟨ Ordinal Y ⟩♯ → ⟨ X ∈ˢ Y ⟩♯
      → Naturals.successor X ≡ Naturals.successor Y → ⟨ ⊥̃ {ℓ} ⟩♯
    strict-impossible X Y ordinal member same = rec¬¬ ⊥̃
      (λ { (inl reverse) → Naturals.no-self-member Y (ordinal-transitive Y ordinal X member Y reverse)
         ; (inr equalYX) → Naturals.no-self-member X
           (subst (λ a → ⟨ X ∈ˢ a ⟩♯) (reflect Y X equalYX) member) })
      (subst ⟨_⟩♯ (Naturals.successor-spec X Y)
        (subst (λ a → ⟨ Y ∈ˢ a ⟩♯) (sym same)
          (subst ⟨_⟩♯ (sym (Naturals.successor-spec Y Y)) ∣ inr (realize Y Y refl) ∣¬¬)))

  union-ordinal : (A : S) → ((x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ Ordinal x ⟩♯)
    → ⟨ Ordinal (union A) ⟩♯
  union-ordinal A ordinals = from-members (union A) trans hereditary comparable
    where
    member : (x : S) → ⟨ x ∈ˢ union A ⟩♯ → ⟨ Ordinal x ⟩♯
    member x hx = rec¬¬ (Ordinal x)
      (λ { (B , hB , hx) → member-ordinal B x (ordinals B hB) hx })
      (subst ⟨_⟩♯ (union-reading A x) hx)

    trans : ⟨ Transitive (union A) ⟩♯
    trans x hx y hy = rec¬¬ (y ∈ˢ union A)
      (λ { (B , hB , hx) → subst ⟨_⟩♯ (sym (union-reading A y))
        ∣ B , hB , ordinal-transitive B (ordinals B hB) x hx y hy ∣¬¬ })
      (subst ⟨_⟩♯ (union-reading A x) hx)

    hereditary : (x : S) → ⟨ x ∈ˢ union A ⟩♯ → ⟨ Transitive x ⟩♯
    hereditary x hx = ordinal-transitive x (member x hx)

    comparable : ⟨ Comparable (union A) ⟩♯
    comparable x hx y hy = trichotomy x y (member x hx) (member y hy)

  natural-ordinal : (x : S) → ⟨ x ∈ˢ Naturals.ω ⟩♯ → ⟨ Ordinal x ⟩♯
  natural-ordinal = Naturals.formula-induction (ordinalAt zero) zero-ordinal
    (λ x hx → successor-ordinal x)

  omega-ordinal : ⟨ Ordinal Naturals.ω ⟩♯
  omega-ordinal = from-members Naturals.ω Naturals.omega-transitive Naturals.natural-transitive
    (λ x hx y hy → trichotomy x y (natural-ordinal x hx) (natural-ordinal y hy))

  private module MembershipGraph (A : S) = Relations.FromFormula A A (var zero ∈̇ var (suc zero))

  membership-graph : S → S
  membership-graph A = MembershipGraph.relation A

  membership-reading : (A x y : S)
    → Entry x y (membership-graph A) ≡ ((x ∈ˢ A) ∧̃ ((y ∈ˢ A) ∧̃ (x ∈ˢ y)))
  membership-reading A = MembershipGraph.entry-reading A

  coded-well-order : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Orders.WellOrder A (membership-graph A) ⟩♯
  coded-well-order A ordinal =
    (λ x hx entry → ordinal-irreflexive A ordinal x hx
      (snd (snd (subst ⟨_⟩♯ (membership-reading A x x) entry)))) ,
    (λ x hx y hy z hz xy yz → subst ⟨_⟩♯ (sym (membership-reading A x z))
      (hx , hz , ordinal-relation-transitive A ordinal x hx y hy z hz
        (snd (snd (subst ⟨_⟩♯ (membership-reading A x y) xy)))
        (snd (snd (subst ⟨_⟩♯ (membership-reading A y z) yz))))) ,
    (λ x hx y hy → rec¬¬ ((x ≈ˢ y) ∨̄ (Entry x y (membership-graph A) ∨̄ Entry y x (membership-graph A)))
      (λ { (inl equal) → ∣ inl equal ∣¬¬
         ; (inr comparison) → map¬¬
           (λ { (inl xy) → inr ∣ inl (subst ⟨_⟩♯ (sym (membership-reading A x y)) (hx , hy , xy)) ∣¬¬
              ; (inr yx) → inr ∣ inr (subst ⟨_⟩♯ (sym (membership-reading A y x)) (hy , hx , yx)) ∣¬¬ }) comparison })
      (ordinal-comparable A ordinal x hx y hy)) ,
    λ D body → map¬¬ (λ { (x , hx , minimum) → x , hx , λ y hy entry → minimum y hy
      (snd (snd (subst ⟨_⟩♯ (membership-reading A y x) entry))) }) (ordinal-minimum A ordinal D body)

  omega-coded-well-order : ⟨ Orders.WellOrder Naturals.ω (membership-graph Naturals.ω) ⟩♯
  omega-coded-well-order = coded-well-order Naturals.ω omega-ordinal

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
