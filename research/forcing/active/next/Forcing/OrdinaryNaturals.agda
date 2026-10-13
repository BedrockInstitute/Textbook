{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.OrdinaryNaturals {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf
  using ( isSheaf; ⟨_⟩♯; Ω♯≡; extract )
open import FOL.Syntax using ( Formula; con; var; _∈̇_; _⇒̇_; _∧̇_; _∨̇_; ∀̇_; ∃̇∈; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( ℩; ℩-spec; _⊆ˢ_ )
open import Forcing.Infinity 𝒮
  using ( Empty; Successor; Inductive; emptyAt; successorAt; inductiveAt )
open import Forcing.OrdinaryTheory 𝒮 using ( ModelsZF; OrdinaryZFC )
open import Forcing.Transitivity 𝒮 public using ( Transitive; transitiveAt )
import Forcing.Transitivity
import Forcing.AxiomSyntax
import Forcing.OrdinaryOperations
import Forcing.PairProperties
open import Forcing.Extraction 𝒮 using ( extracts )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; _∨̄_; ∃̄[]-syntax; ∃̄[∶]-syntax; rec¬¬; ∣_∣¬¬; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
private module Literal = At S id using ( _⊨_ )

NaturalNumbers : S → Ω♯ (ℓ-suc ℓ)
NaturalNumbers ω = Inductive ω ∧̃ (∀̃[ A ∶ S ] Inductive A ⇒̃ (ω ⊆ˢ A))

naturalAt : ∀ {κ} {K : Type κ} {n} → Fin n → Formula K n
naturalAt ω = inductiveAt ω ∧̇ ∀̇ (inductiveAt zero ⇒̇
  ∀̇∈ (var (suc ω)) (var zero ∈̇ var (suc zero)))

module WithConstants {κ} (K : Type κ) (ι : K → S) where

  open At K ι using ( _⊨_ )

  natural-reading : ∀ {n} (ω : Fin n) (γ : Vec S n)
    → (γ ⊨ naturalAt ω) ≡ NaturalNumbers (lookup ω γ)
  natural-reading ω γ = Ω♯≡ (λ h → h) (λ h → h)

  open Forcing.Transitivity.WithConstants 𝒮 K ι public using ( transitive-reading )

module FromTheory
  (reflect : (x y : S) → ⟨ x ≈ˢ y ⟩♯ → x ≡ y)
  (realize : (x y : S) → x ≡ y → ⟨ x ≈ˢ y ⟩♯)
  (models : ModelsZF) (describes : isSheaf (ℓ-suc ℓ) S) where

  private module Sets = Forcing.OrdinaryOperations.FromTheory 𝒮 reflect models describes using ( extensional; hasEmpty; hasFoundation; hasInfinity; hasPair; hasSeparation; hasUnion; separateWithConstants; hasReplacement )
  private module Equality = Forcing.PairProperties.WithEquality 𝒮 reflect realize using ( module WithPairing )
  private module Pairs = Equality.WithPairing Sets.hasPair using ( unordered; unordered-pair; unordered-singleton )

  zero-set : S
  zero-set = ℩ Sets.hasEmpty

  zero-empty : ⟨ Empty zero-set ⟩♯
  zero-empty x hx = subst ⟨_⟩♯ (℩-spec Sets.hasEmpty x) hx

  empty-unique : (e : S) → ⟨ Empty e ⟩♯ → e ≡ zero-set
  empty-unique e empty = Sets.extensional (λ x → Ω♯≡
    (λ hx → ⊥*-rec (empty x hx)) (λ hx → ⊥*-rec (zero-empty x hx)))

  successor : S → S
  successor x = ℩ (Sets.hasUnion (Pairs.unordered x (Pairs.unordered x x)))

  successor-spec : (x y : S)
    → (y ∈ˢ successor x) ≡ ((y ∈ˢ x) ∨̄ (y ≈ˢ x))
  successor-spec x y = Ω♯≡ forward backward
    where
    singleton = Pairs.unordered x x
    pair = Pairs.unordered x singleton
    outer = Pairs.unordered-pair x singleton
    inner = Pairs.unordered-singleton x

    forward : ⟨ y ∈ˢ successor x ⟩♯ → ⟨ (y ∈ˢ x) ∨̄ (y ≈ˢ x) ⟩♯
    forward hy = rec¬¬ ((y ∈ˢ x) ∨̄ (y ≈ˢ x))
      (λ { (a , ha , hya) → map¬¬ (λ
        { (inl equal) → inl (subst (λ b → ⟨ y ∈ˢ b ⟩♯) (reflect a x equal) hya)
        ; (inr equal) → inr (snd inner y
          (subst (λ b → ⟨ y ∈ˢ b ⟩♯) (reflect a singleton equal) hya)) })
        (snd (snd outer) a ha) })
      (subst ⟨_⟩♯ (℩-spec (Sets.hasUnion pair) y) hy)

    backward : ⟨ (y ∈ˢ x) ∨̄ (y ≈ˢ x) ⟩♯ → ⟨ y ∈ˢ successor x ⟩♯
    backward = rec¬¬ (y ∈ˢ successor x) (λ
      { (inl hy) → subst ⟨_⟩♯ (sym (℩-spec (Sets.hasUnion pair) y)) ∣ x , fst outer , hy ∣¬¬
      ; (inr equal) → subst ⟨_⟩♯ (sym (℩-spec (Sets.hasUnion pair) y))
        ∣ singleton , fst (snd outer) ,
          subst (λ a → ⟨ a ∈ˢ singleton ⟩♯) (sym (reflect y x equal)) (fst inner) ∣¬¬ })

  successor-law : (x : S) → ⟨ Successor x (successor x) ⟩♯
  successor-law x y = subst ⟨_⟩♯ (successor-spec x y) , subst ⟨_⟩♯ (sym (successor-spec x y))

  successor-unique : (x s : S) → ⟨ Successor x s ⟩♯ → s ≡ successor x
  successor-unique x s law = Sets.extensional (λ y → Ω♯≡
    (λ hy → snd (successor-law x y) (fst (law y) hy))
    (λ hy → snd (law y) (fst (successor-law x y) hy)))

  inductive-zero : (A : S) → ⟨ Inductive A ⟩♯ → ⟨ zero-set ∈ˢ A ⟩♯
  inductive-zero A h = rec¬¬ (zero-set ∈ˢ A)
    (λ { (e , he , empty) → subst (λ x → ⟨ x ∈ˢ A ⟩♯) (empty-unique e empty) he }) (fst h)

  inductive-successor : (A : S) → ⟨ Inductive A ⟩♯
    → (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ successor x ∈ˢ A ⟩♯
  inductive-successor A h x hx = rec¬¬ (successor x ∈ˢ A)
    (λ { (s , hs , law) → subst (λ y → ⟨ y ∈ˢ A ⟩♯) (successor-unique x s law) hs }) (snd h x hx)

  natural-unique : (A B : S) → ⟨ NaturalNumbers A ⟩♯ → ⟨ NaturalNumbers B ⟩♯ → A ≡ B
  natural-unique A B h k = Sets.extensional (λ x → Ω♯≡
    (snd h B (fst k) x) (snd k A (fst h) x))

  private
    universal : S → Ω♯ (ℓ-suc ℓ)
    universal x = ∀̃[ A ∶ S ] Inductive A ⇒̃ (x ∈ˢ A)

    universal-formula : Formula S 1
    universal-formula = ∀̇ (inductiveAt zero ⇒̇ (var (suc zero) ∈̇ var zero))

    universal-reading : (x : S) → Literal._⊨_ (x ∷ []) universal-formula ≡ universal x
    universal-reading x = Ω♯≡ (λ h → h) (λ h → h)

    on-inductive : (I : S) → ⟨ Inductive I ⟩♯ → Σ[ A ∶ S ] ⟨ NaturalNumbers A ⟩♯
    on-inductive I hI = A , inductiveness , least
      where
      supplier = Sets.hasSeparation I universal-formula
      A = ℩ supplier

      reading : (x : S) → (x ∈ˢ A) ≡ ((x ∈ˢ I) ∧̃ universal x)
      reading x = ℩-spec supplier x ∙ cong ((x ∈ˢ I) ∧̃_) (universal-reading x)

      first : ⟨ zero-set ∈ˢ A ⟩♯
      first = subst ⟨_⟩♯ (sym (reading zero-set))
        (inductive-zero I hI , λ J hJ → inductive-zero J hJ)

      next : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ successor x ∈ˢ A ⟩♯
      next x hx = subst ⟨_⟩♯ (sym (reading (successor x)))
        (inductive-successor I hI x (fst cell) ,
          λ J hJ → inductive-successor J hJ x (snd cell J hJ))
        where cell = subst ⟨_⟩♯ (reading x) hx

      inductiveness : ⟨ Inductive A ⟩♯
      inductiveness = ∣ zero-set , first , zero-empty ∣¬¬ ,
        λ x hx → ∣ successor x , next x hx , successor-law x ∣¬¬

      least : (J : S) → ⟨ Inductive J ⟩♯ → ⟨ A ⊆ˢ J ⟩♯
      least J hJ x hx = snd (subst ⟨_⟩♯ (reading x) hx) J hJ

    unique : isProp (Σ[ A ∶ S ] ⟨ NaturalNumbers A ⟩♯)
    unique (A , h) (B , k) = Σ≡Prop (λ _ → snd (fst (NaturalNumbers _))) (natural-unique A B h k)

  abstract

    hasNaturals : isContr (Σ[ A ∶ S ] ⟨ NaturalNumbers A ⟩♯)
    hasNaturals = h , unique h
      where
      h : Σ[ A ∶ S ] ⟨ NaturalNumbers A ⟩♯
      h = extracts describes (λ A → NaturalNumbers A)
        natural-unique (map¬¬ (λ { (I , hI) → on-inductive I hI }) Sets.hasInfinity)

  ω : S
  ω = fst (fst hasNaturals)

  omega-natural : ⟨ NaturalNumbers ω ⟩♯
  omega-natural = snd (fst hasNaturals)

  omega-zero : ⟨ zero-set ∈ˢ ω ⟩♯
  omega-zero = inductive-zero ω (fst omega-natural)

  omega-successor : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ successor x ∈ˢ ω ⟩♯
  omega-successor = inductive-successor ω (fst omega-natural)

  omega-least : (A : S) → ⟨ Inductive A ⟩♯ → ⟨ ω ⊆ˢ A ⟩♯
  omega-least = snd omega-natural

  inductionWithConstants : ∀ {κ} {K : Type κ} (ι : K → S) (φ : Formula K 1)
    → ⟨ At._⊨_ K ι (zero-set ∷ []) φ ⟩♯
    → ((x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ At._⊨_ K ι (x ∷ []) φ ⟩♯
      → ⟨ At._⊨_ K ι (successor x ∷ []) φ ⟩♯)
    → (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ At._⊨_ K ι (x ∷ []) φ ⟩♯
  inductionWithConstants ι φ base step x hx = snd
    (subst ⟨_⟩♯ (℩-spec supplier x) (omega-least A inductiveness x hx))
    where
    supplier = Sets.separateWithConstants ι ω φ
    A = ℩ supplier

    inductiveness : ⟨ Inductive A ⟩♯
    inductiveness = ∣ zero-set , subst ⟨_⟩♯ (sym (℩-spec supplier zero-set)) (omega-zero , base) , zero-empty ∣¬¬ ,
      λ x hx → ∣ successor x , subst ⟨_⟩♯ (sym (℩-spec supplier (successor x)))
        (omega-successor x (fst (cell x hx)) , step x (fst (cell x hx)) (snd (cell x hx))) , successor-law x ∣¬¬
      where
      cell : (x : S) → ⟨ x ∈ˢ A ⟩♯ → ⟨ (x ∈ˢ ω) ∧̃ At._⊨_ _ ι (x ∷ []) φ ⟩♯
      cell x hx = subst ⟨_⟩♯ (℩-spec supplier x) hx

  formula-induction : (φ : Formula S 1) → ⟨ Literal._⊨_ (zero-set ∷ []) φ ⟩♯
    → ((x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ Literal._⊨_ (x ∷ []) φ ⟩♯
      → ⟨ Literal._⊨_ (successor x ∷ []) φ ⟩♯)
    → (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ Literal._⊨_ (x ∷ []) φ ⟩♯
  formula-induction = inductionWithConstants id

  omega-transitive : ⟨ Transitive ω ⟩♯
  omega-transitive = formula-induction (∀̇∈ (var zero) (var zero ∈̇ con ω))
    (λ y hy → ⊥*-rec (zero-empty y hy)) step
    where
    step : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ((y : S) → ⟨ y ∈ˢ x ⟩♯ → ⟨ y ∈ˢ ω ⟩♯)
      → (y : S) → ⟨ y ∈ˢ successor x ⟩♯ → ⟨ y ∈ˢ ω ⟩♯
    step x hx contained y hy = rec¬¬ (y ∈ˢ ω)
      (λ { (inl h) → contained y h
         ; (inr equal) → subst (λ a → ⟨ a ∈ˢ ω ⟩♯) (sym (reflect y x equal)) hx })
      (subst ⟨_⟩♯ (successor-spec x y) hy)

  successor-transitive : (x : S) → ⟨ Transitive x ⟩♯ → ⟨ Transitive (successor x) ⟩♯
  successor-transitive x trans y hy z hz = rec¬¬ (z ∈ˢ successor x)
    (λ { (inl h) → snd (successor-law x z) ∣ inl (trans y h z hz) ∣¬¬
       ; (inr equal) → snd (successor-law x z)
         ∣ inl (subst (λ a → ⟨ z ∈ˢ a ⟩♯) (reflect y x equal) hz) ∣¬¬ })
    (subst ⟨_⟩♯ (successor-spec x y) hy)

  natural-transitive : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ Transitive x ⟩♯
  natural-transitive = formula-induction (transitiveAt zero)
    (λ y hy → ⊥*-rec (zero-empty y hy)) (λ x hx → successor-transitive x)

  zero-or-successor : (x : S) → ⟨ x ∈ˢ ω ⟩♯
    → ⟨ Empty x ∨̄ (∃̄[ y ∶ S ] (y ∈ˢ ω) ∧̃ Successor y x) ⟩♯
  zero-or-successor = formula-induction
    (emptyAt zero ∨̇ ∃̇∈ (con ω) (successorAt zero (suc zero)))
    ∣ inl zero-empty ∣¬¬ (λ x hx _ → ∣ inr ∣ x , hx , successor-law x ∣¬¬ ∣¬¬)

  predecessor : (x : S) → ⟨ x ∈ˢ ω ⟩♯ → ⟨ ∃̄[ y ∶ S ] y ∈ˢ x ⟩♯
    → ⟨ ∃̄[ y ∶ S ] (y ∈ˢ ω) ∧̃ Successor y x ⟩♯
  predecessor x hx inhabited = rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ ω) ∧̃ Successor y x)
    (λ { (inl empty) → rec¬¬ (∃̄[ y ∶ S ] (y ∈ˢ ω) ∧̃ Successor y x)
      (λ { (y , hy) → ⊥*-rec (empty y hy) }) inhabited
       ; (inr pred) → pred }) (zero-or-successor x hx)

  no-self-member : (x : S) → ⟨ x ∈ˢ x ⟩♯ → ⟨ ⊥̃ {ℓ} ⟩♯
  no-self-member x self = rec¬¬ ⊥̃
    (λ { (m , hm , minimum) → minimum x (fst singleton)
      (subst (λ a → ⟨ x ∈ˢ a ⟩♯) (sym (reflect m x (snd singleton m hm))) self) })
    (Sets.hasFoundation (Pairs.unordered x x) ∣ x , fst singleton ∣¬¬)
    where singleton = Pairs.unordered-singleton x

  numeral : ℕ → S
  numeral zero = zero-set
  numeral (suc n) = successor (numeral n)

  numeral-member : (n : ℕ) → ⟨ numeral n ∈ˢ ω ⟩♯
  numeral-member zero = omega-zero
  numeral-member (suc n) = omega-successor (numeral n) (numeral-member n)

module FromZFC (model : OrdinaryZFC) (describes : isSheaf (ℓ-suc ℓ) S) where

  open OrdinaryZFC model using ( equality-reflects; equality-realizes; axioms )
  open FromTheory equality-reflects equality-realizes
    (λ axiom → axioms (Forcing.AxiomSyntax.zf axiom)) describes public
