{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.ProductBounds {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; Ω♯≡ )
open import FOL.Syntax using ( Formula; _∧̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Coding 𝒮 using ( Entry; KPair; entryAt; kPairAt; binary; binary-reading )
open import Forcing.FunctionSyntax 𝒮 using ( Injection; CardinalLE )
open import Forcing.Products 𝒮 using ( Product )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.SetFunctions
import Forcing.Products
import Forcing.PairProperties
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( _∧̃_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

Mapped : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Mapped F G p q = ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] ∃̄[ c ∶ S ] ∃̄[ d ∶ S ]
  KPair p a b ∧̃ (Entry a c F ∧̃ (Entry b d G ∧̃ KPair q c d))

mappedAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Formula K n
mappedAt F G p q = ∃̇ (∃̇ (∃̇ (∃̇
  (kPairAt (suc (suc (suc (suc p)))) (suc (suc (suc zero))) (suc (suc zero))
    ∧̇ (entryAt (suc (suc (suc zero))) (suc zero) (suc (suc (suc (suc F))))
      ∧̇ (entryAt (suc (suc zero)) zero (suc (suc (suc (suc G))))
        ∧̇ kPairAt (suc (suc (suc (suc q)))) (suc zero) zero))))))

mapped-at-reading : ∀ {n} (F G p q : Fin n) (γ : Vec S n)
  → (γ ⊨ mappedAt F G p q) ≡ Mapped (lookup F γ) (lookup G γ) (lookup p γ) (lookup q γ)
mapped-at-reading F G p q γ = Ω♯≡ (λ h → h) (λ h → h)

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  mapped-constant-reading : ∀ {n} (F G p q : Fin n) (γ : Vec S n)
    → At._⊨_ K ι γ (mappedAt F G p q)
      ≡ Mapped (lookup F γ) (lookup G γ) (lookup p γ) (lookup q γ)
  mapped-constant-reading F G p q γ = Ω♯≡ (λ h → h) (λ h → h)

private
  schema : Formula S 4
  schema = mappedAt (suc (suc zero)) (suc (suc (suc zero))) zero (suc zero)

  foldMapped : (F G p q : S) (P : Ω♯ (ℓ-suc ℓ))
    → ((a b c d : S) → ⟨ KPair p a b ⟩♯ → ⟨ Entry a c F ⟩♯ → ⟨ Entry b d G ⟩♯ → ⟨ KPair q c d ⟩♯ → ⟨ P ⟩♯)
    → ⟨ Mapped F G p q ⟩♯ → ⟨ P ⟩♯
  foldMapped F G p q P use = rec¬¬ P
    (λ { (a , restA) → rec¬¬ P
      (λ { (b , restB) → rec¬¬ P
        (λ { (c , restC) → rec¬¬ P
          (λ { (d , pair , left , right , output) → use a b c d pair left right output }) restC }) restB }) restA })

mappedFormula : S → S → Formula S 2
mappedFormula F G = binary schema (F ∷ G ∷ [])

mapped-formula-reading : (F G p q : S)
  → ((p ∷ q ∷ []) ⊨ mappedFormula F G) ≡ Mapped F G p q
mapped-formula-reading F G p q = binary-reading schema (F ∷ G ∷ []) p q

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasPair; hasPower; hasSeparation; hasUnion )
  private module Functions = Forcing.SetFunctions.FromTheory 𝒮 reflect realize models describes using ( entry-bounds; module Defined )
  private module Products = Forcing.Products.WithOperations 𝒮 reflect realize Sets.hasPair Sets.hasSeparation Sets.hasUnion Sets.hasPower using ( cartesian; cartesian-law; cartesian-reading )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair; unordered-singleton; module WithExtensionality; unordered )
  private module Unique = Pairing.WithExtensionality Sets.extensional using ( ordered-unique )
  open Products public using ( cartesian; cartesian-reading; cartesian-law )

  module AtGraphs (X Y A B F G : S)
    (left : ⟨ Injection X A F ⟩♯) (right : ⟨ Injection Y B G ⟩♯) where

    private
      source = cartesian X Y
      target = cartesian A B
    private module Built = Functions.Defined source target (mappedFormula F G) using ( entry-reading; function; graph )

    private
      total : (p : S) → ⟨ p ∈ˢ source ⟩♯
        → ⟨ ∃̄[ q ∶ S ] (q ∈ˢ target) ∧̃ ((p ∷ q ∷ []) ⊨ mappedFormula F G) ⟩♯
      total p hp = rec¬¬ (∃̄[ q ∶ S ] (q ∈ˢ target) ∧̃ ((p ∷ q ∷ []) ⊨ mappedFormula F G))
        (λ { (a , ha , values) → rec¬¬ (∃̄[ q ∶ S ] (q ∈ˢ target) ∧̃ ((p ∷ q ∷ []) ⊨ mappedFormula F G))
          (λ { (b , hb , pair) → rec¬¬ (∃̄[ q ∶ S ] (q ∈ˢ target) ∧̃ ((p ∷ q ∷ []) ⊨ mappedFormula F G))
            (λ { (c , ac) → map¬¬ (λ { (d , bd) →
              let q = Pairing.ordered c d
                  output = Pairing.ordered-pair c d
              in q , subst ⟨_⟩♯ (sym (cartesian-reading A B q))
                ∣ c , snd (Functions.entry-bounds X A F a c (fst (fst left)) ac) ,
                  ∣ d , snd (Functions.entry-bounds Y B G b d (fst (fst right)) bd) , output ∣¬¬ ∣¬¬ ,
                subst ⟨_⟩♯ (sym (mapped-formula-reading F G p q))
                  ∣ a , ∣ b , ∣ c , ∣ d , pair , ac , bd , output ∣¬¬ ∣¬¬ ∣¬¬ ∣¬¬ })
              (fst (snd (fst right)) b hb) }) (fst (snd (fst left)) a ha) }) values })
        (subst ⟨_⟩♯ (cartesian-reading X Y p) hp)

      unique-mapped : (p q r : S) → ⟨ Mapped F G p q ⟩♯ → ⟨ Mapped F G p r ⟩♯ → ⟨ q ≈ˢ r ⟩♯
      unique-mapped p q r first second = foldMapped F G p q (q ≈ˢ r)
        (λ a b c d pair ac bd output → foldMapped F G p r (q ≈ˢ r)
          (λ a′ b′ c′ d′ other ac′ bd′ output′ →
            let same = Equality.kPair-injective p a b a′ b′ pair other
            in realize q r
            (Unique.ordered-unique q c d output ∙ cong₂ Pairing.ordered
              (reflect c c′ (snd (snd (fst left)) a c c′
                (ac , subst (λ x → ⟨ Entry x c′ F ⟩♯) (sym (fst same)) ac′)))
              (reflect d d′ (snd (snd (fst right)) b d d′
                (bd , subst (λ y → ⟨ Entry y d′ G ⟩♯) (sym (snd same)) bd′)))
              ∙ sym (Unique.ordered-unique r c′ d′ output′))) second) first

      injective-mapped : (p r q : S) → ⟨ Mapped F G p q ⟩♯ → ⟨ Mapped F G r q ⟩♯ → ⟨ p ≈ˢ r ⟩♯
      injective-mapped p r q first second = foldMapped F G p q (p ≈ˢ r)
        (λ a b c d pair ac bd output → foldMapped F G r q (p ≈ˢ r)
          (λ a′ b′ c′ d′ other ac′ bd′ output′ →
            let same = Equality.kPair-injective q c d c′ d′ output output′
            in realize p r
            (Unique.ordered-unique p a b pair ∙ cong₂ Pairing.ordered
              (reflect a a′ (snd left a a′ c
                (ac , subst (λ x → ⟨ Entry a′ x F ⟩♯) (sym (fst same)) ac′)))
              (reflect b b′ (snd right b b′ d
                (bd , subst (λ y → ⟨ Entry b′ y G ⟩♯) (sym (snd same)) bd′)))
              ∙ sym (Unique.ordered-unique r a′ b′ other))) second) first

    graph : S
    graph = Built.graph

    entry-reading : (p q : S) → Entry p q graph ≡
      ((p ∈ˢ source) ∧̃ ((q ∈ˢ target) ∧̃ Mapped F G p q))
    entry-reading p q = Built.entry-reading p q
      ∙ cong (λ P → (p ∈ˢ source) ∧̃ ((q ∈ˢ target) ∧̃ P)) (mapped-formula-reading F G p q)

    graph-injection : ⟨ Injection source target graph ⟩♯
    graph-injection = Built.function total
      (λ p q r hp hq hr → unique-mapped p q r
        (subst ⟨_⟩♯ (mapped-formula-reading F G p q) hq)
        (subst ⟨_⟩♯ (mapped-formula-reading F G p r) hr)) ,
      λ p r q (hp , hr) → injective-mapped p r q
        (snd (snd (subst ⟨_⟩♯ (entry-reading p q) hp)))
        (snd (snd (subst ⟨_⟩♯ (entry-reading r q) hr)))

  product-bound : (X Y A B : S) → ⟨ CardinalLE X A ⟩♯ → ⟨ CardinalLE Y B ⟩♯
    → ⟨ CardinalLE (cartesian X Y) (cartesian A B) ⟩♯
  product-bound X Y A B first second = rec¬¬ (CardinalLE (cartesian X Y) (cartesian A B))
    (λ { (F , left) → map¬¬ (λ { (G , right) → AtGraphs.graph X Y A B F G left right ,
      AtGraphs.graph-injection X Y A B F G left right }) second }) first

  module Row (a B : S) where

    singleton : S
    singleton = Pairing.unordered a a

    row : S
    row = cartesian singleton B

    row-reading : (q : S) → (q ∈ˢ row) ≡ (∃̄[ b ∶ S ] (b ∈ˢ B) ∧̃ KPair q a b)
    row-reading q = cartesian-reading singleton B q ∙ Ω♯≡
      (rec¬¬ (∃̄[ b ∶ S ] (b ∈ˢ B) ∧̃ KPair q a b)
        (λ { (x , hx , values) → map¬¬ (λ { (b , hb , pair) → b , hb ,
          subst (λ t → ⟨ KPair q t b ⟩♯) (reflect x a (snd (Pairing.unordered-singleton a) x hx)) pair }) values }))
      (map¬¬ (λ { (b , hb , pair) → a , fst (Pairing.unordered-singleton a) , ∣ b , hb , pair ∣¬¬ }))

    private
      rowSchema : Formula S 3
      rowSchema = kPairAt zero (suc (suc zero)) (suc zero)

      formula : Formula S 2
      formula = binary rowSchema (a ∷ [])

      reading : (q b : S) → ((q ∷ b ∷ []) ⊨ formula) ≡ KPair q a b
      reading q b = binary-reading rowSchema (a ∷ []) q b

    private module Built = Functions.Defined row B formula using ( entry-reading; function; graph )

    graph : S
    graph = Built.graph

    graph-injection : ⟨ Injection row B graph ⟩♯
    graph-injection = Built.function
      (λ q hq → map¬¬ (λ { (b , hb , pair) → b , hb , subst ⟨_⟩♯ (sym (reading q b)) pair })
        (subst ⟨_⟩♯ (row-reading q) hq))
      (λ q b c hq hb hc → realize b c (snd (Equality.kPair-injective q a b a c
        (subst ⟨_⟩♯ (reading q b) hb) (subst ⟨_⟩♯ (reading q c) hc)))) ,
      λ p q b (hp , hq) → realize p q
        (Unique.ordered-unique p a b
          (subst ⟨_⟩♯ (reading p b) (snd (snd (subst ⟨_⟩♯ (Built.entry-reading p b) hp))))
          ∙ sym (Unique.ordered-unique q a b
            (subst ⟨_⟩♯ (reading q b) (snd (snd (subst ⟨_⟩♯ (Built.entry-reading q b) hq))))))

    bound : ⟨ CardinalLE row B ⟩♯
    bound = ∣ graph , graph-injection ∣¬¬

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
