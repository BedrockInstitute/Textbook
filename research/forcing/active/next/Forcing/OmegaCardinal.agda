{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OmegaCardinal {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; unary; unary-reading; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE; cardinalLEAt )
open import Forcing.CardinalSyntax 𝒮 using ( Cardinal )
open import Forcing.Infinity 𝒮 using ( Successor; successorAt )
open import Forcing.OrdinalSyntax 𝒮 using ( Ordinal; ordinal-transitive )
open import Forcing.OrdinaryNaturals 𝒮 using ( NaturalNumbers )
open import Forcing.FiniteSets 𝒮 using ( Finite )
import Forcing.AxiomSyntax
import Forcing.OrdinaryNaturals
import Forcing.OrdinaryOrdinals
import Forcing.SetFunctions
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ¬̃_; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; byCases; rec¬¬; ∣_∣¬¬ )


open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Skip : S → S → S → Ω♯ (ℓ-suc ℓ)
Skip i x y = ((x ∈ˢ i) ∧̃ (y ≈ˢ x)) ∨̄ (((x ∈ˢ i) ⇒̃ ⊥̃) ∧̃ Successor x y)

private
  skipSchema : Formula S 3
  skipSchema = ((var zero ∈̇ var (suc (suc zero))) ∧̇ (var (suc zero) ≐ var zero))
    ∨̇ (((var zero ∈̇ var (suc (suc zero))) ⇒̇ ⊥̇) ∧̇ successorAt zero (suc zero))

skipFormula : S → Formula S 2
skipFormula i = binary skipSchema (i ∷ [])

skip-reading : (i x y : S) → ((x ∷ y ∷ []) ⊨ skipFormula i) ≡ Skip i x y
skip-reading i x y = binary-reading skipSchema (i ∷ []) x y

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( formula-induction; no-self-member; omega-natural; omega-successor; omega-zero; successor; successor-law; successor-spec; successor-unique; zero-empty; zero-set; ω; natural-unique )
  private module Ordinals = Forcing.OrdinaryOrdinals.FromTheory 𝒮 reflect realize models describes using ( natural-ordinal; omega-ordinal; successor-injective; trichotomy )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( compose; entry-bounds; inclusion; retarget; module Composition; module Defined )

  private
    predecessor-member : (x y : S) → ⟨ Successor x y ⟩♯ → ⟨ x ∈ˢ y ⟩♯
    predecessor-member x y law = snd (law x) ∣ inr (realize x x refl) ∣¬¬

  module AtIndex (i : S) (hi : ⟨ i ∈ˢ Naturals.ω ⟩♯) where

    private module Graph = Functions.Defined Naturals.ω Naturals.ω (skipFormula i) using ( entry-reading; function; graph )

    private
      total : (x : S) → ⟨ x ∈ˢ Naturals.ω ⟩♯
        → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ Naturals.ω) ∧̃ ((x ∷ y ∷ []) ⊨ skipFormula i) ⟩♯
      total x hx = byCases (x ∈ˢ i) (∃̄[ y ∶ S ] (y ∈ˢ Naturals.ω) ∧̃ ((x ∷ y ∷ []) ⊨ skipFormula i))
        (λ before → ∣ x , hx , subst ⟨_⟩♯ (sym (skip-reading i x x))
          ∣ inl (before , realize x x refl) ∣¬¬ ∣¬¬)
        λ after → ∣ Naturals.successor x , Naturals.omega-successor x hx ,
          subst ⟨_⟩♯ (sym (skip-reading i x (Naturals.successor x)))
            ∣ inr (after , Naturals.successor-law x) ∣¬¬ ∣¬¬

      unique-selected : (x y z : S) → ⟨ Skip i x y ⟩♯ → ⟨ Skip i x z ⟩♯ → ⟨ y ≈ˢ z ⟩♯
      unique-selected x y z first second = rec¬¬ (y ≈ˢ z)
        (λ { (inl (before , yx)) → rec¬¬ (y ≈ˢ z)
          (λ { (inl (other , zx)) → realize y z (reflect y x yx ∙ sym (reflect z x zx))
             ; (inr (after , law)) → ⊥*-rec (after before) }) second
           ; (inr (after , lawY)) → rec¬¬ (y ≈ˢ z)
             (λ { (inl (before , zx)) → ⊥*-rec (after before)
                ; (inr (other , lawZ)) → realize y z
                  (Naturals.successor-unique x y lawY ∙ sym (Naturals.successor-unique x z lawZ)) }) second }) first

      injective-selected : (x y z : S) → ⟨ x ∈ˢ Naturals.ω ⟩♯ → ⟨ y ∈ˢ Naturals.ω ⟩♯
        → ⟨ Skip i x z ⟩♯ → ⟨ Skip i y z ⟩♯ → ⟨ x ≈ˢ y ⟩♯
      injective-selected x y z hx hy first second = rec¬¬ (x ≈ˢ y)
        (λ { (inl (before , zx)) → rec¬¬ (x ≈ˢ y)
          (λ { (inl (other , zy)) → realize x y (sym (reflect z x zx) ∙ reflect z y zy)
             ; (inr (after , law)) → ⊥*-rec (after
               (ordinal-transitive i (Ordinals.natural-ordinal i hi) x before y
                 (subst (λ a → ⟨ y ∈ˢ a ⟩♯) (reflect z x zx) (predecessor-member y z law)))) }) second
           ; (inr (after , lawX)) → rec¬¬ (x ≈ˢ y)
             (λ { (inl (before , zy)) → ⊥*-rec (after
               (ordinal-transitive i (Ordinals.natural-ordinal i hi) y before x
                 (subst (λ a → ⟨ x ∈ˢ a ⟩♯) (reflect z y zy) (predecessor-member x z lawX))))
                ; (inr (other , lawY)) → realize x y
                  (Ordinals.successor-injective x y (Ordinals.natural-ordinal x hx) (Ordinals.natural-ordinal y hy)
                    (sym (Naturals.successor-unique x z lawX) ∙ Naturals.successor-unique y z lawY)) }) second }) first

    graph : S
    graph = Graph.graph

    injection : ⟨ Injection Naturals.ω Naturals.ω graph ⟩♯
    injection = Graph.function total
      (λ x y z hx hy hz → unique-selected x y z
        (subst ⟨_⟩♯ (skip-reading i x y) hy) (subst ⟨_⟩♯ (skip-reading i x z) hz)) ,
      λ x y z (hx , hy) → injective-selected x y z
        (fst (subst ⟨_⟩♯ (Graph.entry-reading x z) hx)) (fst (subst ⟨_⟩♯ (Graph.entry-reading y z) hy))
        (subst ⟨_⟩♯ (skip-reading i x z) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x z) hx))))
        (subst ⟨_⟩♯ (skip-reading i y z) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading y z) hy))))

    skipped : (x : S) → ⟨ Entry x i graph ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    skipped x entry = rec¬¬ ⊥̃
      (λ { (inl (before , equal)) → Naturals.no-self-member i
        (subst (λ a → ⟨ a ∈ˢ i ⟩♯) (sym (reflect i x equal)) before)
         ; (inr (after , law)) → after (predecessor-member x i law) })
      (subst ⟨_⟩♯ (skip-reading i x i) (snd (snd (subst ⟨_⟩♯ (Graph.entry-reading x i) entry))))

  private
    excludedSchema : Formula S 2
    excludedSchema = cardinalLEAt (suc zero) zero ⇒̇ ⊥̇

    excludedFormula : Formula S 1
    excludedFormula = unary excludedSchema (Naturals.ω ∷ [])

    excluded-reading : (n : S) → ((n ∷ []) ⊨ excludedFormula) ≡ (CardinalLE Naturals.ω n ⇒̃ ⊥̃)
    excluded-reading n = unary-reading excludedSchema (Naturals.ω ∷ []) n

    empty-excluded : ⟨ CardinalLE Naturals.ω Naturals.zero-set ⇒̃ ⊥̃ ⟩♯
    empty-excluded = rec¬¬ ⊥̃
      (λ { (F , injection) → rec¬¬ ⊥̃
        (λ { (y , entry) → Naturals.zero-empty y
          (snd (Functions.entry-bounds Naturals.ω Naturals.zero-set F Naturals.zero-set y (fst (fst injection)) entry)) })
        (fst (snd (fst injection)) Naturals.zero-set Naturals.omega-zero) })

    successor-excluded : (n : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯
      → ⟨ CardinalLE Naturals.ω n ⇒̃ ⊥̃ ⟩♯ → ⟨ CardinalLE Naturals.ω (Naturals.successor n) ⇒̃ ⊥̃ ⟩♯
    successor-excluded n hn excluded = rec¬¬ ⊥̃ reduce
      where
      reduce : Σ[ F ∶ S ] ⟨ Injection Naturals.ω (Naturals.successor n) F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      reduce (F , injection) = byCases (∃̄[ i ∶ S ] Entry i n F) (⊥̃)
        (λ hit → rec¬¬ ⊥̃ remove-hit hit)
        λ missing → excluded ∣ F , Functions.retarget Naturals.ω (Naturals.successor n) n F injection (outputs missing) ∣¬¬
        where
        outputs : ⟨ ¬̃ (∃̄[ i ∶ S ] Entry i n F) ⟩♯ → (x y : S) → ⟨ Entry x y F ⟩♯ → ⟨ y ∈ˢ n ⟩♯
        outputs missing x y entry = rec¬¬ (y ∈ˢ n)
          (λ { (inl member) → member
             ; (inr same) → ⊥*-rec (missing ∣ x , subst (λ a → ⟨ Entry x a F ⟩♯) (reflect y n same) entry ∣¬¬) })
          (subst ⟨_⟩♯ (Naturals.successor-spec n y)
            (snd (Functions.entry-bounds Naturals.ω (Naturals.successor n) F x y (fst (fst injection)) entry)))
        remove-hit : Σ[ i ∶ S ] ⟨ Entry i n F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        remove-hit (i , incoming) = excluded ∣ Combined.graph ,
          Functions.retarget Naturals.ω (Naturals.successor n) n Combined.graph Combined.injection outputs′ ∣¬¬
          where
          module Skipped = AtIndex i (fst (Functions.entry-bounds Naturals.ω (Naturals.successor n) F i n (fst (fst injection)) incoming)) using ( graph; injection; skipped )
          module Combined = Functions.Composition Naturals.ω Naturals.ω (Naturals.successor n)
            Skipped.graph F Skipped.injection injection using ( entry-reading; graph; injection )

          outputs′ : (x y : S) → ⟨ Entry x y Combined.graph ⟩♯ → ⟨ y ∈ˢ n ⟩♯
          outputs′ x y entry = rec¬¬ (y ∈ˢ n)
            (λ { (inl member) → member
               ; (inr same) → rec¬¬ (y ∈ˢ n)
                 (λ { (a , xa , ay) → ⊥*-rec (Skipped.skipped x
                   (subst (λ v → ⟨ Entry x v Skipped.graph ⟩♯)
                     (reflect a i (snd injection a i n
                       (subst (λ v → ⟨ Entry a v F ⟩♯) (reflect y n same) ay , incoming))) xa)) })
                 (snd (snd (subst ⟨_⟩♯ (Combined.entry-reading x y) entry))) })
            (subst ⟨_⟩♯ (Naturals.successor-spec n y)
              (fst (snd (subst ⟨_⟩♯ (Combined.entry-reading x y) entry))))

  omega-not-le-finite : (n : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ CardinalLE Naturals.ω n ⇒̃ ⊥̃ ⟩♯
  omega-not-le-finite n hn = subst ⟨_⟩♯ (excluded-reading n)
    (Naturals.formula-induction excludedFormula
      (subst ⟨_⟩♯ (sym (excluded-reading Naturals.zero-set)) empty-excluded)
      (λ x hx excluded → subst ⟨_⟩♯ (sym (excluded-reading (Naturals.successor x)))
        (successor-excluded x hx (subst ⟨_⟩♯ (excluded-reading x) excluded))) n hn)

  omega-cardinal : ⟨ Cardinal Naturals.ω ⟩♯
  omega-cardinal = Ordinals.omega-ordinal , omega-not-le-finite

  module OnNaturals (ω : S) (natural : ⟨ NaturalNumbers ω ⟩♯) where

    private
      same : Naturals.ω ≡ ω
      same = Naturals.natural-unique Naturals.ω ω Naturals.omega-natural natural

    no-finite-injection : (n : S) → ⟨ n ∈ˢ ω ⟩♯ → ⟨ CardinalLE ω n ⇒̃ ⊥̃ ⟩♯
    no-finite-injection n hn = subst (λ a → ⟨ CardinalLE a n ⇒̃ ⊥̃ ⟩♯) same
      (omega-not-le-finite n (subst (λ a → ⟨ n ∈ˢ a ⟩♯) (sym same) hn))

    cardinal : ⟨ Cardinal ω ⟩♯
    cardinal = subst (λ a → ⟨ Cardinal a ⟩♯) same omega-cardinal

    finite-ordinal-member : (A : S) → ⟨ Ordinal A ⟩♯ → ⟨ Finite ω A ⟩♯ → ⟨ A ∈ˢ ω ⟩♯
    finite-ordinal-member A ordinal finite = rec¬¬ (A ∈ˢ ω)
      (λ { (inl equal) → ⊥*-rec (exclude
            (subst (λ a → ⟨ CardinalLE ω a ⟩♯) (sym (reflect A ω equal))
              (Functions.inclusion ω ω (λ x hx → hx))))
         ; (inr comparison) → rec¬¬ (A ∈ˢ ω)
           (λ { (inl member) → member
              ; (inr above) → ⊥*-rec (exclude
                (Functions.inclusion ω A (ordinal-transitive A ordinal ω above))) }) comparison })
      (Ordinals.trichotomy A ω ordinal (fst cardinal))
      where
      exclude : ⟨ CardinalLE ω A ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
      exclude toA = rec¬¬ ⊥̃
        (λ { (n , hn , toN) → no-finite-injection n hn
          (rec¬¬ (CardinalLE ω n)
            (λ { (F , first) → rec¬¬ (CardinalLE ω n)
              (λ { (G , second) → Functions.compose ω A n F G first second }) toN }) toA) }) finite

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
