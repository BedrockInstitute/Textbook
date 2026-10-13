{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.CohenCoordinates {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( Ω♯≡; ⟨_⟩♯ )
open import FOL.Syntax using ( Formula; var; _∈̇_; _∧̇_; _∨̇_; ∃̇_ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Choice 𝒮 using ( HasChoice )
open import Forcing.Coding 𝒮 using ( Entry; KPair; kPairAt; entryAt; unary; unary-reading; binary; binary-reading )
open import Forcing.FiniteSets 𝒮 using ( Finite )
open import Forcing.AtomicSyntax 𝒮 using ( Below )
open import Forcing.Generic 𝒮 using ( GlobalDense; Generic )
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.OrdinaryNaturals
import Forcing.PairProperties
import Forcing.FiniteAvoidance
import Forcing.Cohen
open import Forcing.Extraction 𝒮 using ( DefinableDescription )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

RowSupport : S → S → S → S → Ω♯ (ℓ-suc ℓ)
RowSupport i j n s = ∃̄[ a ∶ S ] ∃̄[ c ∶ S ] KPair s a c ∧̃ (KPair a i n ∨̄ KPair a j n)

private
  rowSchema : Formula S 4
  rowSchema = ∃̇ (∃̇ (kPairAt (suc (suc (suc zero))) (suc zero) zero ∧̇
    (kPairAt (suc zero) (suc (suc (suc (suc zero)))) (suc (suc zero))
      ∨̇ kPairAt (suc zero) (suc (suc (suc (suc (suc zero))))) (suc (suc zero)))))

rowFormula : S → S → Formula S 2
rowFormula i j = binary rowSchema (i ∷ j ∷ [])

row-reading : (i j n s : S) → ((n ∷ s ∷ []) ⊨ rowFormula i j) ≡ RowSupport i j n s
row-reading i j n s = binary-reading rowSchema (i ∷ j ∷ []) n s

Split : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Split ω i j o l F = ∃̄[ n ∶ S ] ∃̄[ a ∶ S ] ∃̄[ b ∶ S ]
  (n ∈ˢ ω) ∧̃ (KPair a i n ∧̃ (KPair b j n ∧̃ (Entry a o F ∧̃ Entry b l F)))

splitAt : ∀ {κ} {K : Type κ} {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula K n
splitAt ω i j o l F = ∃̇ (∃̇ (∃̇
  ((var (suc (suc zero)) ∈̇ var (suc (suc (suc ω)))) ∧̇
    (kPairAt (suc zero) (suc (suc (suc i))) (suc (suc zero)) ∧̇
      (kPairAt zero (suc (suc (suc j))) (suc (suc zero)) ∧̇
        (entryAt (suc zero) (suc (suc (suc o))) (suc (suc (suc F))) ∧̇
          entryAt zero (suc (suc (suc l))) (suc (suc (suc F)))))))))

split-reading : ∀ {n} (ω i j o l F : Fin n) (γ : Vec S n)
  → (γ ⊨ splitAt ω i j o l F) ≡ Split (lookup ω γ) (lookup i γ) (lookup j γ) (lookup o γ) (lookup l γ) (lookup F γ)
split-reading ω i j o l F γ = Ω♯≡ (λ h → h) (λ h → h)

splitFormula : S → S → S → S → S → Formula S 1
splitFormula ω i j o l = unary
  (splitAt (suc zero) (suc (suc zero)) (suc (suc (suc zero)))
    (suc (suc (suc (suc zero)))) (suc (suc (suc (suc (suc zero))))) zero) (ω ∷ i ∷ j ∷ o ∷ l ∷ [])

split-formula-reading : (ω i j o l F : S)
  → ((F ∷ []) ⊨ splitFormula ω i j o l) ≡ Split ω i j o l F
split-formula-reading ω i j o l F = unary-reading
  (splitAt (suc zero) (suc (suc zero)) (suc (suc (suc zero)))
    (suc (suc (suc (suc zero)))) (suc (suc (suc (suc (suc zero))))) zero) (ω ∷ i ∷ j ∷ o ∷ l ∷ []) F

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : DefinableDescription) (choice : HasChoice) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( hasPair; hasSeparation )
  private module Naturals = Forcing.OrdinaryNaturals.FromTheory 𝒮 reflect realize models describes using ( omega-natural; ω; natural-unique )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( kPair-injective; module WithPairing )
  private module Pairing = Equality.WithPairing Sets.hasPair using ( ordered; ordered-pair )
  private module Avoidance = Forcing.FiniteAvoidance.FromTheory 𝒮 reflect realize models describes choice using ( avoid )
  private module Application = Forcing.Cohen.FromTheory 𝒮 reflect realize models describes using ( one-bit; one-member; zero-bit; zero-member; module OnCardinal )

  fresh-rows : (F i j : S) → ⟨ Finite Naturals.ω F ⟩♯
    → ⟨ ∃̄[ n ∶ S ] (n ∈ˢ Naturals.ω) ∧̃
      ((∀̃[ c ∶ S ] Entry (Pairing.ordered i n) c F ⇒̃ ⊥̃) ∧̃
        (∀̃[ c ∶ S ] Entry (Pairing.ordered j n) c F ⇒̃ ⊥̃)) ⟩♯
  fresh-rows F i j finite = map¬¬ (λ { (n , hn , excluded) → n , hn ,
    exclude i n (λ pair → ∣ inl pair ∣¬¬) excluded , exclude j n (λ pair → ∣ inr pair ∣¬¬) excluded })
    (Avoidance.avoid Naturals.ω F Naturals.omega-natural finite (rowFormula i j) unique)
    where
    match : (a n m u : S) → ⟨ KPair a u n ⟩♯ → ⟨ KPair a i m ∨̄ KPair a j m ⟩♯ → ⟨ n ≈ˢ m ⟩♯
    match a n m u pair = rec¬¬ (n ≈ˢ m)
      (λ { (inl other) → realize n m (snd (Equality.kPair-injective a u n i m pair other))
         ; (inr other) → realize n m (snd (Equality.kPair-injective a u n j m pair other)) })

    unique : (n m s : S) → ⟨ n ∈ˢ Naturals.ω ⟩♯ → ⟨ m ∈ˢ Naturals.ω ⟩♯ → ⟨ s ∈ˢ F ⟩♯
      → ⟨ (n ∷ s ∷ []) ⊨ rowFormula i j ⟩♯ → ⟨ (m ∷ s ∷ []) ⊨ rowFormula i j ⟩♯ → ⟨ n ≈ˢ m ⟩♯
    unique n m s hn hm hs first second = rec¬¬ (n ≈ˢ m)
      (λ { (a , values) → rec¬¬ (n ≈ˢ m)
        (λ { (c , pair , rows) → rec¬¬ (n ≈ˢ m)
          (λ { (b , others) → rec¬¬ (n ≈ˢ m)
            (λ { (d , incoming , otherRows) →
              let aligned = subst (λ r → ⟨ KPair r i m ∨̄ KPair r j m ⟩♯)
                    (sym (fst (Equality.kPair-injective s a c b d pair incoming))) otherRows
              in rec¬¬ (n ≈ˢ m)
                (λ { (inl row) → match a n m i row aligned
                   ; (inr row) → match a n m j row aligned }) rows }) others })
          (subst ⟨_⟩♯ (row-reading i j m s) second) }) values })
      (subst ⟨_⟩♯ (row-reading i j n s) first)

    exclude : (u n : S) → (⟨ KPair (Pairing.ordered u n) u n ⟩♯
        → ⟨ KPair (Pairing.ordered u n) i n ∨̄ KPair (Pairing.ordered u n) j n ⟩♯)
      → ((s : S) → ⟨ s ∈ˢ F ⟩♯ → ⟨ (n ∷ s ∷ []) ⊨ rowFormula i j ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯)
      → (c : S) → ⟨ Entry (Pairing.ordered u n) c F ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
    exclude u n row excluded c = rec¬¬ ⊥̃
      (λ { (s , hs , pair) → excluded s hs (subst ⟨_⟩♯ (sym (row-reading i j n s))
        ∣ Pairing.ordered u n , ∣ c , pair , row (Pairing.ordered-pair u n) ∣¬¬ ∣¬¬) })

  module OnCardinal (κ : S) where

    module Cohen = Application.OnCardinal κ

    split-set : S → S → S
    split-set i j = ℩ (Sets.hasSeparation Cohen.carrier
      (splitFormula Naturals.ω i j Application.zero-bit Application.one-bit))

    split-set-reading : (i j F : S) → (F ∈ˢ split-set i j) ≡
      ((F ∈ˢ Cohen.carrier) ∧̃ Split Naturals.ω i j Application.zero-bit Application.one-bit F)
    split-set-reading i j F = ℩-spec (Sets.hasSeparation Cohen.carrier
      (splitFormula Naturals.ω i j Application.zero-bit Application.one-bit)) F
      ∙ cong ((F ∈ˢ Cohen.carrier) ∧̃_) (split-formula-reading Naturals.ω i j Application.zero-bit Application.one-bit F)

    split-dense : (i j : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ j ∈ˢ κ ⟩♯ → ⟨ (i ≈ˢ j) ⇒̃ ⊥̃ ⟩♯
      → ⟨ GlobalDense Cohen.carrier Cohen.relation Cohen.carrier (split-set i j) ⟩♯
    split-dense i j hi hj different F positive = map¬¬ build
      (fresh-rows F i j (snd (subst ⟨_⟩♯ (Cohen.carrier-reading F) (fst positive))))
      where
      build : Σ[ n ∶ S ] ⟨ (n ∈ˢ Naturals.ω) ∧̃
          ((∀̃[ c ∶ S ] Entry (Pairing.ordered i n) c F ⇒̃ ⊥̃) ∧̃
            (∀̃[ c ∶ S ] Entry (Pairing.ordered j n) c F ⇒̃ ⊥̃)) ⟩♯
        → Σ[ H ∶ S ] ⟨ Below Cohen.carrier Cohen.relation Cohen.carrier H F ∧̃ (H ∈ˢ split-set i j) ⟩♯
      build (n , hn , freshI , freshJ) = Last.graph ,
        (Last.member , snd (Cohen.positive Last.graph Last.member) ,
          subst ⟨_⟩♯ (sym (Cohen.entry-reading Last.graph F))
            (Last.member , fst positive , λ p hp → Last.extends p (First.extends p hp))) ,
        subst ⟨_⟩♯ (sym (split-set-reading i j Last.graph))
          (Last.member , ∣ n , ∣ Cohen.coordinate i n , ∣ Cohen.coordinate j n , hn ,
            Pairing.ordered-pair i n , Pairing.ordered-pair j n ,
            map¬¬ (λ { (p , hp , pair) → p , Last.extends p hp , pair }) First.inserted , Last.inserted ∣¬¬ ∣¬¬ ∣¬¬)
        where
        module First = Cohen.Order.Maps.Insert F (Cohen.coordinate i n) Application.zero-bit
          (subst ⟨_⟩♯ (Cohen.carrier-reading F) (fst positive))
          (Cohen.coordinate-member i n hi hn) Application.zero-member freshI using ( entry-reading; extends; finite-function; graph; inserted )

        fresh-next : (c : S) → ⟨ Entry (Cohen.coordinate j n) c First.graph ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
        fresh-next c entry = rec¬¬ ⊥̃
          (λ { (inl old) → freshJ c old
             ; (inr (same , value)) → different (realize i j
               (sym (fst (Equality.kPair-injective (Cohen.coordinate i n) j n i n
                 (subst (λ a → ⟨ KPair a j n ⟩♯) (reflect (Cohen.coordinate j n) (Cohen.coordinate i n) same)
                   (Pairing.ordered-pair j n)) (Pairing.ordered-pair i n))))) })
          (subst ⟨_⟩♯ (First.entry-reading (Cohen.coordinate j n) c) entry)

        module Last = Cohen.Order.Maps.Insert First.graph (Cohen.coordinate j n) Application.one-bit First.finite-function
          (Cohen.coordinate-member j n hj hn) Application.one-member fresh-next using ( extends; graph; inserted; member )

    module AtGeneric (U : S → Ω♯ (ℓ-suc ℓ)) (generic : Generic Cohen.carrier Cohen.relation Cohen.carrier U) where

      rows-split : (i j : S) → ⟨ i ∈ˢ κ ⟩♯ → ⟨ j ∈ˢ κ ⟩♯ → ⟨ (i ≈ˢ j) ⇒̃ ⊥̃ ⟩♯
        → ⟨ ∃̄[ F ∶ S ] U F ∧̃ Split Naturals.ω i j Application.zero-bit Application.one-bit F ⟩♯
      rows-split i j hi hj different = map¬¬ (λ { (F , hF , split) → F , hF ,
        snd (subst ⟨_⟩♯ (split-set-reading i j F) split) })
        (Generic.meets generic (split-set i j) (split-dense i j hi hj different))

module FromZFC (model : OrdinaryZFC) (describes : DefinableDescription) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes (axioms Forcing.AxiomSyntax.choice) public
