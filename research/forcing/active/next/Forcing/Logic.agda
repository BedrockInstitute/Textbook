{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯⁺ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.Logic {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)) where

open import FOL.ZFStructure using ( sheafTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯; Ω♯⁺≡; ∣_∣♯; map♯; recΩ; absurd♯; module Connectives )
open import Base.Resizing using ( NullResizing )
open import FOL.Syntax using ( Formula; Term; con; var; _∧̇_; _⇒̇_; ⊥̇ )
open import FOL.Hyperdoctrine using ( Subst )
open import FOL.Semantics 𝒮 (sheafTruth _) using ( module At )
open import FOL.ZFModel 𝒮 using ( SetOf )
open import Forcing.Coding 𝒮 using ( instantiate; instantiate-reading; Fits )
open import Forcing.AtomicSyntax 𝒮 using ( Below; EqForce; MemForce )
open import Forcing.Names 𝒮 using ( Name )
open import Forcing.ConditionOrder 𝒮 using ( ConditionOrder )
open import Forcing.Generic 𝒮 using ( Positive )
open import Forcing.Definability 𝒮 using ( Defined; defined-disjunction; defined-congr )
open import Forcing.ClassicalSheaf using ( stable♯ )
open import Forcing.Doctrine.Frame using ( NegLogic; Site; Frame; Filter; Env; cons; term; env )
open import Forcing.Doctrine.Realize using ( sheafLogic )
import Forcing.ConditionOrder
import Forcing.Generic
import Forcing.Definability
import Forcing.FormulaCode
open import Forcing.FormulaCode 𝒮 using ( negCode; impCode; allCode; someCode )
import Forcing.Doctrine.Generic

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open Connectives {ℓ} {ℓ-suc ℓ}
open At S id using ( _⊨_; ⟦_⟧ )

ValidName : S → Type (ℓ-suc ℓ)
ValidName B = Σ[ x ∶ S ] ⟨ Name B x ⟩♯

module AtOrder (B R z : S) (order : ConditionOrder B R z) where

  module Conditions = Forcing.ConditionOrder.AtOrder 𝒮 B R z order using ( Dense; Neg; Lower; below-refl; below-trans; neg-lower )
  open Conditions using ( Dense; Lower; below-refl; below-trans )
  module Codes = Forcing.FormulaCode.Parameters 𝒮 B R z using ( Imp; Neg; All; Code; frame; imp-reading; neg-reading; all-reading; some-reading; defined-code; module WithConstants )
  open Codes using ( Imp; Neg; All; Code )

  record Regular (P : S → Ω♯⁺ ℓ) : Type (ℓ-suc ℓ) where
    field
      lower : ⟨ Lower P ⟩♯
      closed : (p : S) → ⟨ Positive B z p ⟩♯ → ⟨ Dense P p ⟩♯ → ⟨ P p ⟩♯

  implication-regular : (P Q : S → Ω♯⁺ ℓ) → ⟨ Lower P ⟩♯ → Regular Q → Regular (Imp P Q)
  implication-regular P Q lowerP regular = record
    { lower = λ p q hp hq h r hr → h r (below-trans p q r hp hr hq)
    ; closed = λ p hp dense q hq hP → Regular.closed regular q (fst hq , fst (snd hq)) λ r hr → map♯
        (λ { (s , hs , h) → s , hs , h s (below-refl s (fst hs) (fst (snd hs)))
            (lowerP q s (fst hq) (below-trans q r s (fst hq) hs hr) hP) })
        (dense r (below-trans p q r (fst hp) hr hq)) }

  negative-regular : (P : S → Ω♯⁺ ℓ) → ⟨ Lower P ⟩♯ → Regular (Neg P)
  negative-regular P lowerP = implication-regular P (λ _ → ⊥̃) lowerP record
    { lower = λ p q hp hq h → h
    ; closed = λ p hp dense → recΩ ⊥̃ (λ { (r , hr , h) → h }) (dense p (below-refl p (fst hp) (snd hp))) }

  false-regular : Regular (λ p → ⊥̃)
  false-regular = record
    { lower = λ p q hp hq h → h
    ; closed = λ p hp dense → recΩ ⊥̃ (λ { (r , hr , h) → h }) (dense p (below-refl p (fst hp) (snd hp))) }

  conjunction-regular : (P Q : S → Ω♯⁺ ℓ) → Regular P → Regular Q → Regular (λ p → P p ∧̃ Q p)
  conjunction-regular P Q left right = record
    { lower = λ p q hp hq h → Regular.lower left p q hp hq (fst h) , Regular.lower right p q hp hq (snd h)
    ; closed = λ p hp dense →
        Regular.closed left p hp (λ q hq → map♯ (λ { (r , hr , hP , hQ) → r , hr , hP }) (dense q hq)) ,
        Regular.closed right p hp (λ q hq → map♯ (λ { (r , hr , hP , hQ) → r , hr , hQ }) (dense q hq)) }

  AllNames : (S → S → Ω♯⁺ ℓ) → S → Ω♯⁺ ℓ
  AllNames P p = All (λ x → P x p)

  all-regular : (P : S → S → Ω♯⁺ ℓ) → ((x : S) → ⟨ Name B x ⟩♯ → Regular (P x)) → Regular (AllNames P)
  all-regular P family = record
    { lower = λ p q hp hq all x hx → Regular.lower (family x hx) p q hp hq (all x hx)
    ; closed = λ p hp dense x hx → Regular.closed (family x hx) p hp
        (λ q hq → map♯ (λ { (r , hr , all) → r , hr , all x hx }) (dense q hq)) }

  Cond : Type (ℓ-suc ℓ)
  Cond = Σ[ p ∶ S ] ⟨ Positive B z p ⟩♯

  Name♯ : Type (ℓ-suc ℓ)
  Name♯ = ValidName B

  Below♯ : Cond → Cond → Ω♯⁺ ℓ
  Below♯ q p = Below B R z (fst q) (fst p)

  memF eqF : Name♯ → Name♯ → Cond → Ω♯⁺ ℓ
  memF x y c = MemForce B R z (fst c) (fst x) (fst y)
  eqF x y c = EqForce B R z (fst c) (fst x) (fst y)

  site : Site (sheafLogic ℓ)
  site = record
    { C = Cond ; Below = Below♯
    ; below-trans = λ {p} {q} {r} rq qp → below-trans (fst p) (fst q) (fst r) (fst (snd p)) rq qp
    ; below-refl = λ {p} {q} qp → below-refl (fst q) (fst qp) (fst (snd qp))
    ; N = Name♯ ; memF = memF ; eqF = eqF }

  vec : ∀ {n} → (Fin n → Name♯) → Vec S n
  vec {zero} ρ = []
  vec {suc n} ρ = fst (ρ zero) ∷ vec (λ i → ρ (suc i))

  lookup-vec : ∀ {n} (i : Fin n) (ρ : Fin n → Name♯) → lookup i (vec ρ) ≡ fst (ρ i)
  lookup-vec zero ρ = refl
  lookup-vec (suc i) ρ = lookup-vec i (λ j → ρ (suc j))

  kripke≡ : (P Q : S → Ω♯⁺ ℓ) (f g : Cond → Ω♯⁺ ℓ) → ((c : Cond) → P (fst c) ≡ f c) → ((c : Cond) → Q (fst c) ≡ g c)
    → (c : Cond) → Imp P Q (fst c) ≡ (∀̃[ d ∶ Cond ] Below♯ d c ⇒̃ (f d ⇒̃ g d))
  kripke≡ P Q f g e e' c = Ω♯⁺≡
    (λ h d b x → subst ⟨_⟩♯ (e' d) (h (fst d) b (subst ⟨_⟩♯ (sym (e d)) x)))
    (λ h q b x → subst ⟨_⟩♯ (sym (e' (q , fst b , fst (snd b))))
      (h (q , fst b , fst (snd b)) b (subst ⟨_⟩♯ (e (q , fst b , fst (snd b))) x)))

  all≡ : (P : S → Ω♯⁺ ℓ) (f : Name♯ → Ω♯⁺ ℓ) → ((x : Name♯) → P (fst x) ≡ f x) → All P ≡ (∀̃[ x ∶ Name♯ ] f x)
  all≡ P f e = Ω♯⁺≡ (λ h x → subst ⟨_⟩♯ (e x) (h (fst x) (snd x))) (λ h x hx → subst ⟨_⟩♯ (sym (e (x , hx))) (h (x , hx)))

  module Ground {κ} (K : Type κ) (ν : K → Name♯) where

    private module Compiled = Codes.WithConstants K (λ k → fst (ν k)) using ( termCode; term-reading; memCode; eqCode; code-mem-reading; code-eq-reading )
    private module Source = At K (λ k → fst (ν k)) using ( ⟦_⟧ )

    private variable n m : ℕ

    Fam : ℕ → Type (ℓ-suc (ℓ-suc ℓ))
    Fam n = Env ν n → Cond → Ω♯⁺ ℓ

    Adm : Fam n → Type (ℓ-suc (ℓ-suc ℓ))
    Adm {n} a = ∥ Σ[ C ∶ Formula S (4 + n) ] ((ρ : Env ν n) (c : Cond) → Code C (vec ρ) (fst c) ≡ a ρ c) ∥₁

    term-vec : (t : Term K n) (ρ : Env ν n) → Source.⟦ t ⟧ (vec ρ) ≡ fst (term ν t ρ)
    term-vec (con k) ρ = refl
    term-vec (var i) ρ = lookup-vec i ρ

    private
      shift : Subst {K = K} n m → Fin (4 + n) → Term S (4 + m)
      shift σ zero = var zero
      shift σ (suc zero) = var (suc zero)
      shift σ (suc (suc zero)) = var (suc (suc zero))
      shift σ (suc (suc (suc zero))) = var (suc (suc (suc zero)))
      shift σ (suc (suc (suc (suc i)))) = Compiled.termCode (σ i)

      shift-fits : (σ : Subst {K = K} n m) (ρ : Env ν m) (p : S) → Fits (shift σ) (Codes.frame (vec ρ) p) (Codes.frame (vec (env ν σ ρ)) p)
      shift-fits σ ρ p zero = refl
      shift-fits σ ρ p (suc zero) = refl
      shift-fits σ ρ p (suc (suc zero)) = refl
      shift-fits σ ρ p (suc (suc (suc zero))) = refl
      shift-fits σ ρ p (suc (suc (suc (suc i)))) =
        Compiled.term-reading (σ i) (vec ρ) p ∙ term-vec (σ i) ρ ∙ sym (lookup-vec i (env ν σ ρ))

    private
      Reads : (n : ℕ) → Formula S (4 + n) → Fam n → Type (ℓ-suc (ℓ-suc ℓ))
      Reads n C a = (ρ : Env ν n) (c : Cond) → Code C (vec ρ) (fst c) ≡ a ρ c

      reads-⊤ : (n : ℕ) → Reads n (⊥̇ ⇒̇ ⊥̇) (λ _ _ → ⊤̃)
      reads-⊤ n ρ c = Ω♯⁺≡ (λ _ → tt*) (λ _ x → x)

      reads-neg : (n : ℕ) (C : Formula S (4 + n)) (a : Fam n) → Reads n C a
        → Reads n (negCode C) (λ ρ p → ∀̃[ q ∶ Cond ] Below♯ q p ⇒̃ (a ρ q ⇒̃ ⊥̃))
      reads-neg n C a e ρ c = Codes.neg-reading C (vec ρ) (Code C (vec ρ)) (λ _ → refl) (fst c)
        ∙ kripke≡ (Code C (vec ρ)) (λ _ → ⊥̃) (a ρ) (λ _ → ⊥̃) (e ρ) (λ _ → refl) c

      reads-∧ : (n : ℕ) (C D : Formula S (4 + n)) (a b : Fam n) → Reads n C a → Reads n D b
        → Reads n (C ∧̇ D) (λ ρ p → a ρ p ∧̃ b ρ p)
      reads-∧ n C D a b e f ρ c = cong₂ _∧̃_ (e ρ c) (f ρ c)

      reads-⇒ : (n : ℕ) (C D : Formula S (4 + n)) (a b : Fam n) → Reads n C a → Reads n D b
        → Reads n (impCode C D) (λ ρ p → ∀̃[ q ∶ Cond ] Below♯ q p ⇒̃ (a ρ q ⇒̃ b ρ q))
      reads-⇒ n C D a b e f ρ c = Codes.imp-reading C D (vec ρ) (Code C (vec ρ)) (Code D (vec ρ)) (λ _ → refl) (λ _ → refl) (fst c)
        ∙ kripke≡ (Code C (vec ρ)) (Code D (vec ρ)) (a ρ) (b ρ) (e ρ) (f ρ) c

      reads-∀ : (n : ℕ) (C : Formula S (5 + n)) (a : Fam (suc n)) → Reads (suc n) C a
        → Reads n (allCode C) (λ ρ p → ∀̃[ x ∶ Name♯ ] a (cons ν x ρ) p)
      reads-∀ n C a e ρ c = Codes.all-reading C (vec ρ) (λ x → Code C (x ∷ vec ρ)) (λ _ _ → refl) (fst c)
        ∙ all≡ (λ x → Code C (x ∷ vec ρ) (fst c)) (λ x → a (cons ν x ρ) c) (λ x → e (cons ν x ρ) c)

      reads-sub : (n m : ℕ) (C : Formula S (4 + n)) (a : Fam n) (σ : Subst {K = K} n m) → Reads n C a
        → Reads m (instantiate (shift σ) C) (λ ρ → a (env ν σ ρ))
      reads-sub n m C a σ e ρ c = instantiate-reading (shift σ) C (Codes.frame (vec ρ) (fst c))
        (Codes.frame (vec (env ν σ ρ)) (fst c)) (shift-fits σ ρ (fst c)) ∙ e (env ν σ ρ) c

    private
      module L = NegLogic (sheafLogic ℓ) using ( Π; _⇒_; _∧_; ⊥; ⊤ )

      adm-⊤′ : {n : ℕ} → Adm {n} (λ _ _ → L.⊤)
      adm-⊤′ {n} = ∣ (⊥̇ ⇒̇ ⊥̇) , reads-⊤ n ∣₁

      adm-neg′ : {n : ℕ} {a : Fam n} → Adm a → Adm (λ ρ p → L.Π (λ q → Below♯ q p L.⇒ (a ρ q L.⇒ L.⊥)))
      adm-neg′ {n} {a} = map₁ λ w → negCode (fst w) , reads-neg n (fst w) a (snd w)

      adm-∧′ : {n : ℕ} {a b : Fam n} → Adm a → Adm b → Adm (λ ρ p → a ρ p L.∧ b ρ p)
      adm-∧′ {n} {a} {b} = map2 λ w v → (fst w ∧̇ fst v) , reads-∧ n (fst w) (fst v) a b (snd w) (snd v)
        where open import Cubical.HITs.PropositionalTruncation using ( map2 )

      adm-⇒′ : {n : ℕ} {a b : Fam n} → Adm a → Adm b → Adm (λ ρ p → L.Π (λ q → Below♯ q p L.⇒ (a ρ q L.⇒ b ρ q)))
      adm-⇒′ {n} {a} {b} = map2 λ w v → impCode (fst w) (fst v) , reads-⇒ n (fst w) (fst v) a b (snd w) (snd v)
        where open import Cubical.HITs.PropositionalTruncation using ( map2 )

      adm-∀′ : {n : ℕ} {a : Fam (suc n)} → Adm a → Adm (λ ρ p → L.Π (λ x → a (cons ν x ρ) p))
      adm-∀′ {n} {a} = map₁ λ w → allCode (fst w) , reads-∀ n (fst w) a (snd w)

      adm-sub′ : {n m : ℕ} {a : Fam n} → Adm a → (σ : Subst {K = K} n m) → Adm (λ ρ → a (env ν σ ρ))
      adm-sub′ {n} {m} {a} h σ = map₁ (λ w → instantiate (shift σ) (fst w) , reads-sub n m (fst w) a σ (snd w)) h

      reads-∈ : Reads 2 (Compiled.memCode (var zero) (var (suc zero))) (λ ρ → memF (ρ zero) (ρ (suc zero)))
      reads-∈ ρ c = Compiled.code-mem-reading (var zero) (var (suc zero)) (vec ρ) (fst c)

      reads-≈ : Reads 2 (Compiled.eqCode (var zero) (var (suc zero))) (λ ρ → eqF (ρ zero) (ρ (suc zero)))
      reads-≈ ρ c = Compiled.code-eq-reading (var zero) (var (suc zero)) (vec ρ) (fst c)

      adm-∈′ : Adm {2} (λ ρ → memF (ρ zero) (ρ (suc zero)))
      adm-∈′ = ∣ Compiled.memCode (var zero) (var (suc zero)) , reads-∈ ∣₁

      adm-≈′ : Adm {2} (λ ρ → eqF (ρ zero) (ρ (suc zero)))
      adm-≈′ = ∣ Compiled.eqCode (var zero) (var (suc zero)) , reads-≈ ∣₁

    frame : Frame (sheafLogic ℓ) site K ν (ℓ-suc (ℓ-suc ℓ))
    frame = record
      { Adm = Adm ; isPropAdm = λ _ → squash₁ ; adm-⊤ = adm-⊤′ ; adm-neg = adm-neg′ ; adm-∧ = adm-∧′
      ; adm-⇒ = adm-⇒′ ; adm-∀ = adm-∀′ ; adm-sub = adm-sub′ ; adm-∈ = adm-∈′ ; adm-≈ = adm-≈′ }

  filter : (U : S → Ω♯⁺ ℓ) → Forcing.Generic.Filter 𝒮 B R z U → Filter (sheafLogic ℓ) Below♯
  filter U 𝒻 = record
    { G = λ c → U (fst c)
    ; G-pos = λ {c} _ → below-refl (fst c) (fst (snd c)) (snd (snd c))
    ; G-inh = λ h → absurd♯ (λ { (p , hp) → h (p , proper p hp) hp }) inhabited
    ; G-dir = λ {p} {q} gp gq h → absurd♯ (λ { (r , hr , hrp , hrq) → h (r , proper r hr) hr hrp hrq })
        (directed (fst p) (fst q) gp gq) }
    where open Forcing.Generic.Filter 𝒻

  module WithSeparation
    (separate : (a : S) (φ : Formula S 1) → isContr (SetOf (λ x → (x ∈ˢ a) ∧̃ ((x ∷ []) ⊨ φ))))
    (nr : NullResizing ℓ) (U : S → Ω♯⁺ ℓ) (𝒢 : Forcing.Generic.Generic 𝒮 B R z U) where

    open Forcing.Generic.Generic 𝒢 using ( proper )
    private module Decisions = Forcing.Definability.AtOrder.WithSeparation.AtGeneric 𝒮 B R z order separate nr U 𝒢 using ( generic-pick )

    meet : (P : S → Ω♯⁺ ℓ) → Defined P → (p : S) → ⟨ U p ⟩♯
      → ((q : S) → ⟨ Below B R z q p ⟩♯ → ((r : S) → ⟨ Below B R z r q ⟩♯ → ⟨ P r ⟩♯ → ⊥₀) → ⊥₀)
      → ((r : S) → ⟨ U r ⟩♯ → ⟨ P r ⟩♯ → ⊥₀) → ⊥₀
    meet P h p hp dense none = absurd♯ (λ { (r , hr , hP) → none r hr hP })
      (Decisions.generic-pick P h p hp λ q hq → stable♯ nr (∃̃[ r ∶ S ] Below B R z r q ∧̃ P r)
        λ k → dense q hq λ r hr hP → k ∣ r , hr , hP ∣♯)

    module _ {κ} (K : Type κ) (ν : K → Name♯) where

      open Ground K ν using ( frame; Adm )
      private module GP = Forcing.Doctrine.Generic frame using ( Meets )

      meets : GP.Meets (filter U (Forcing.Generic.Generic.filter 𝒢))
      meets = record
        { G-meets₂ = λ d e hd he ρ c g z nd ne → rec₁ isProp⊥ (λ { (Cd , ed) → rec₁ isProp⊥ (λ { (Ce , ee) →
            meet (λ q → Code Cd (vec ρ) q ∨̃ Code Ce (vec ρ) q)
              (defined-disjunction _ _ (Codes.defined-code Cd (vec ρ)) (Codes.defined-code Ce (vec ρ))) (fst c) g
              (λ q hq k → ⊥*-rec (z (q , fst hq , fst (snd hq)) hq (
                (λ r b x → ⊥₀-rec (k (fst r) b ∣ inl (subst ⟨_⟩♯ (sym (ed ρ r)) x) ∣♯)) ,
                (λ r b x → ⊥₀-rec (k (fst r) b ∣ inr (subst ⟨_⟩♯ (sym (ee ρ r)) x) ∣♯)))))
              (λ r hr → absurd♯ (⊎-rec
                (λ x → nd (r , proper r hr) hr (subst ⟨_⟩♯ (ed ρ (r , proper r hr)) x))
                (λ x → ne (r , proper r hr) hr (subst ⟨_⟩♯ (ee ρ (r , proper r hr)) x)))) }) he }) hd
        ; G-meets = λ a ha ρ c g z none → rec₁ isProp⊥ (λ { (Ca , ea) →
            meet (λ q → ∃̃[ x ∶ S ] Name B x ∧̃ Code Ca (x ∷ vec ρ) q)
              (defined-congr _ _ (Codes.defined-code (someCode Ca) (vec ρ)) (Codes.some-reading Ca (vec ρ))) (fst c) g
              (λ q hq k → ⊥*-rec (z (q , fst hq , fst (snd hq)) hq λ x r b y →
                ⊥₀-rec (k (fst r) b ∣ fst x , snd x , subst ⟨_⟩♯ (sym (ea (cons ν x ρ) r)) y ∣♯)))
              (λ r hr → absurd♯ λ { (x , hx , y) →
                none (x , hx) (r , proper r hr) hr (subst ⟨_⟩♯ (ea (cons ν (x , hx) ρ) (r , proper r hr)) y) }) }) ha }
