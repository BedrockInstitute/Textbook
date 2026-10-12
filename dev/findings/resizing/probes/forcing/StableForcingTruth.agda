{-# OPTIONS --cubical --safe --guardedness #-}
-- NOT CHECKED IN THIS TREE. Needs the forcing doctrine modules Forcing.Doctrine.Frame,
-- Forcing.Doctrine.Regular and Forcing.Doctrine.Generic of branch research/forcing (staging
-- tree research/forcing/active/next/, src at ff21a89c), which this branch does not have.
-- Last checked 2026-10-12 against a copy of that src (round 3 of the stable-truth study).
-- Probe B (2026-10-12): the truth lemma of the D3 doctrine in the stable reading.
-- Given a site over the stable logic (names, atomic forcing memF/eqF, conditions), a
-- frame, the atomic regularities, a filter that meets the ground-definable dense sets
-- (D3's `Meets`) and the congruence of forced equality at the filter, the truth lemma
--     U ⊩ φ[γ]  ≡  (classes of γ) ⊨ φ   in the extension Q = N / ≈ᴳ
-- holds for every formula, with no resizing atom and no extraction principle:
--   (B1) Truth⁺ U f ≡ Gt f: "some condition of U forces" is the negative form, as ∃ = ¬¬Σ;
--   (B2) Generic.truth (D3, atom-free): the forcing predicate at the filter is the
--        one-point doctrine;
--   (B3) realization: the stable semantics of the name structure is that one-point
--        doctrine (the counterpart of Doctrine.Realize.WithResizing, now without nr);
--   (B4) quotient: satisfaction over names equals satisfaction in the extension along
--        cls, by ¬¬-surjectivity of classes.
open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
module StableForcingTruth {ℓ : Level} where

open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import StableLogic {ℓ}
open import FOL.Syntax using ( Formula; Term; con; var; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism )
open import FOL.ZFStructure using ( ZFStructure )
import FOL.Semantics
open import Forcing.Doctrine.Frame using ( NegLogic; Site; Frame; Filter; Env; cons; term )
import Forcing.Doctrine.Regular
import Forcing.Doctrine.Generic
open import Cubical.Relation.Binary.Base using ( module BinaryRelation )
open import Cubical.Data.Unit using ( tt; tt* )

private variable n : ℕ

------------------------------------------------------------------------
-- (B1) truth at a filter: the stable existential is the negative form Gt

module AtFilter {C : Type (ℓ-suc ℓ)} {Below : C → C → Ω⁺} (𝒻 : Filter stableLogic Below) where
  open Filter 𝒻 using ( G; Gt; gt-in; gt-out )

  Truth⁺ : (C → Ω⁺) → Ω⁺
  Truth⁺ f = ∃⁺ λ p → G p ∧⁺ f p

  truth⁺≡gt : (f : C → Ω⁺) → Truth⁺ f ≡ Gt f
  truth⁺≡gt f = Ω⁺≡
    (λ nn → gt-in {f = f} λ H → nn (rec₁ isProp⊥ λ { (p , g , x) → H p g x }))
    (λ t k → gt-out {f = f} t λ p g x → k ∣ p , g , x ∣₁)

------------------------------------------------------------------------
-- the truth lemma

module AtGeneric {ℓK ℓA : Level} {𝔖 : Site stableLogic} {K : Type ℓK} {ι : K → Site.N 𝔖}
  (F : Frame stableLogic 𝔖 K ι ℓA) (isSetN : isSet (Site.N 𝔖))
  (memReg : (x y : Site.N 𝔖) → Forcing.Doctrine.Regular.Reg F (Site.memF 𝔖 x y))
  (eqReg : (x y : Site.N 𝔖) → Forcing.Doctrine.Regular.Reg F (Site.eqF 𝔖 x y))
  (𝒻 : Filter stableLogic (Site.Below 𝔖))
  (𝓂 : Forcing.Doctrine.Generic.Meets F memReg eqReg 𝒻) where

  open Site 𝔖 using ( N; C; memF; eqF )
  open Filter 𝒻 using ( Gt )
  open AtFilter 𝒻 using ( Truth⁺; truth⁺≡gt )
  module GP = Forcing.Doctrine.Generic F using ( module AtGeneric )
  open GP.AtGeneric memReg eqReg 𝒻 𝓂 using ( truth; module H₁; module H₂; module T )

  -- the forcing predicate of φ in the D3 doctrine: p ⊩ φ[ρ]
  ⟦_⟧ᴰ : Formula K n → Env ι n → C → Ω⁺
  ⟦ φ ⟧ᴰ = Hyperdoctrine.⟦_⟧ H₁.forcing φ .fst

  -- (B3) the name structure read at the filter, in the stable reading
  infix 20 _∈ᴳ_ _≈ᴳ_
  _∈ᴳ_ _≈ᴳ_ : N → N → Ω⁺
  x ∈ᴳ y = Gt (memF x y)
  x ≈ᴳ y = Gt (eqF x y)

  𝒩 : ZFStructure (ℓ-suc ℓ) Ω⁺
  𝒩 = record { S = N ; isSetS = isSetN ; _≈ˢ_ = _≈ᴳ_ ; _∈ˢ_ = _∈ᴳ_ }

  module Agree𝒩 = FOL.Semantics.Agree 𝒩 (stableTruth N) K ι using ( agree; module H )
  module Sem = Agree𝒩.H
  module H = Hyperdoctrine Sem.hyperdoctrine
  module D = Hyperdoctrine H₂.forcing

  private
    cons-agree : (x : N) (ρ : Sem.Env n) → Sem.cons x ρ ≡ cons ι x ρ
    cons-agree x ρ = funExt λ { zero → refl ; (suc i) → refl }

    term-agree : (t : Term K n) (ρ : Sem.Env n) → Sem.⟦ t ⟧ₜ ρ ≡ term ι t ρ
    term-agree (con c) ρ = refl
    term-agree (var i) ρ = refl

    NegOr : Ω⁺ → Ω⁺ → Ω⁺
    NegOr A B = T.Neg (λ q → T.Neg (λ _ → A) q T.∧ T.Neg (λ _ → B) q) tt*

    ∨⁺→NegOr : (A B : Ω⁺) → ⟨ A ∨⁺ B ⟩♯ → ⟨ NegOr A B ⟩♯
    ∨⁺→NegOr A B nn q _ y = ⊥₀-rec (nn (rec₁ isProp⊥
      (⊎-rec (λ a → ⊥*-rec (y .fst q tt* a)) (λ b → ⊥*-rec (y .snd q tt* b)))))

    NegOr→∨⁺ : (A B : Ω⁺) → ⟨ NegOr A B ⟩♯ → ⟨ A ∨⁺ B ⟩♯
    NegOr→∨⁺ A B h k = ⊥*-rec (h tt* tt*
      ((λ _ _ a → ⊥₀-rec (k ∣ inl a ∣₁)) , (λ _ _ b → ⊥₀-rec (k ∣ inr b ∣₁))))

    -- every stable truth value is a regular predicate over the one-point site
    reg : (A : Ω⁺) → T.Reg (λ _ → A)
    reg A = (λ _ _ _ x → x) , λ _ h → stable A λ na → ⊥*-rec (h tt* tt* λ _ _ a → ⊥₀-rec (na a))

    realizeAct : H.Pred n → T.Pred n
    realizeAct P = (λ ρ _ → P ρ) , (λ ρ → reg (P ρ)) , tt

    morphism : Morphism Sem.hyperdoctrine H₂.forcing
    morphism = record
      { act    = realizeAct
      ; act-[] = λ P σ → T.Pred≡' (funExt λ ρ → funExt λ _ → cong P (funExt λ i → term-agree (σ i) ρ))
      ; act-⊤  = T.Pred≡' refl
      ; act-⊥  = T.Pred≡ (λ ρ p x → ⊥*-rec x) (λ ρ p x → x tt* tt* tt*)
      ; act-∧  = λ a b → T.Pred≡' refl
      ; act-∨  = λ a b → T.Pred≡ (λ ρ _ → ∨⁺→NegOr (a ρ) (b ρ)) (λ ρ _ → NegOr→∨⁺ (a ρ) (b ρ))
      ; act-⇒  = λ a b → T.Pred≡ (λ ρ _ f _ _ → f) (λ ρ _ h → h tt* tt*)
      ; act-∈  = T.Pred≡' refl
      ; act-≈  = T.Pred≡' refl
      }

    open Morphism morphism using ( module Elementary ) renaming ( act to act′ )

    ∃-obligation : (P : H.Pred (suc n)) → act′ H.∃[ P ] ≡ D.∃[ act′ P ]
    ∃-obligation P = T.Pred≡ fwd bwd
      where
      move : (x : N) (ρ : Sem.Env _) → ⟨ P (Sem.cons x ρ) ⟩♯ → ⟨ P (cons ι x ρ) ⟩♯
      move x ρ = subst (λ r → ⟨ P r ⟩♯) (cons-agree x ρ)
      back : (x : N) (ρ : Sem.Env _) → ⟨ P (cons ι x ρ) ⟩♯ → ⟨ P (Sem.cons x ρ) ⟩♯
      back x ρ = subst (λ r → ⟨ P r ⟩♯) (sym (cons-agree x ρ))
      fwd : (ρ : Sem.Env _) (p : _) → ⟨ act′ H.∃[ P ] .fst ρ p ⟩♯ → ⟨ T.∃ᶠ (act′ P) .fst ρ p ⟩♯
      fwd ρ p nn q _ y = ⊥₀-rec (nn (rec₁ isProp⊥ λ w →
        ⊥*-rec (y (w .fst) q tt* (move (w .fst) ρ (w .snd)))))
      bwd : (ρ : Sem.Env _) (p : _) → ⟨ T.∃ᶠ (act′ P) .fst ρ p ⟩♯ → ⟨ act′ H.∃[ P ] .fst ρ p ⟩♯
      bwd ρ p h k = ⊥*-rec (h tt* tt* λ x _ _ px → ⊥₀-rec (k ∣ x , back x ρ px ∣₁))

    -- the realization theorem of the stable reading: no resizing atom is consumed
    realize : (φ : Formula K n) → act′ H.⟦ φ ⟧ ≡ D.⟦ φ ⟧
    realize = Elementary.elementary (Sem.boolean (classical N)) H₂.boolean (λ ψ → ∃-obligation H.⟦ ψ ⟧)

  -- (B2)+(B3): the forcing predicate at the filter is the stable semantics of the names
  gt-semantics : (φ : Formula K n) (ρ : Env ι n) → Gt (⟦ φ ⟧ᴰ ρ) ≡ H.⟦ φ ⟧ ρ
  gt-semantics φ ρ = cong (λ P → P .fst ρ tt*) (truth φ) ∙ sym (cong (λ P → P .fst ρ tt*) (realize φ))

  ----------------------------------------------------------------------
  -- (B4) the extension and the truth lemma

  module Extension (equiv : BinaryRelation.isEquivRel (λ x y → ⟨ x ≈ᴳ y ⟩♯))
    (∈-left  : {x x' y : N} → ⟨ x ≈ᴳ x' ⟩♯ → ⟨ x ∈ᴳ y ⟩♯ → ⟨ x' ∈ᴳ y ⟩♯)
    (∈-right : {x y y' : N} → ⟨ y ≈ᴳ y' ⟩♯ → ⟨ x ∈ᴳ y ⟩♯ → ⟨ x ∈ᴳ y' ⟩♯) where

    open Quotient N isSetN _≈ᴳ_ equiv using ( Q; cls; related; effective⁺; representative; _≈Q_; module Membership )
    open Membership _∈ᴳ_ ∈-left ∈-right using ( _∈Q_; 𝒬 )

    module Names = FOL.Semantics.At 𝒩 (stableTruth N) K ι using ( _⊨_; ⟦_⟧ )
    module Model = FOL.Semantics.At 𝒬 (stableTruth Q) K (λ c → cls (ι c)) using ( _⊨_; ⟦_⟧ )

    values : Vec N n → Vec Q n
    values [] = []
    values (x ∷ γ) = cls x ∷ values γ

    private
      lookup-values : (i : Fin n) (γ : Vec N n) → lookup i (values γ) ≡ cls (lookup i γ)
      lookup-values zero (x ∷ γ) = refl
      lookup-values (suc i) (x ∷ γ) = lookup-values i γ

      ev : (t : Term K n) (γ : Vec N n) → Model.⟦ t ⟧ (values γ) ≡ cls (Names.⟦ t ⟧ γ)
      ev (con c) γ = refl
      ev (var i) γ = lookup-values i γ

      -- atomic truth values are preserved: membership by construction, equality by effectiveness
      eq-class : (x y : N) → (cls x ≈Q cls y) ≡ (x ≈ᴳ y)
      eq-class x y = Ω⁺≡ (effective⁺ x y) (related x y)

      bound-fwd : (t : Term K n) (γ : Vec N n) (x : N)
        → ⟨ x ∈ᴳ Names.⟦ t ⟧ γ ⟩♯ → ⟨ cls x ∈Q Model.⟦ t ⟧ (values γ) ⟩♯
      bound-fwd t γ x = subst (λ u → ⟨ cls x ∈Q u ⟩♯) (sym (ev t γ))

      bound-back : (t : Term K n) (γ : Vec N n) {q : Q} (v : Σ[ x ∶ N ] (cls x ≡ q))
        → ⟨ q ∈Q Model.⟦ t ⟧ (values γ) ⟩♯ → ⟨ v .fst ∈ᴳ Names.⟦ t ⟧ γ ⟩♯
      bound-back t γ v m = subst (λ u → ⟨ cls (v .fst) ∈Q u ⟩♯) (ev t γ)
        (subst (λ q → ⟨ q ∈Q Model.⟦ t ⟧ (values γ) ⟩♯) (sym (v .snd)) m)

    -- satisfaction over names is satisfaction in the extension at their classes
    agree : (φ : Formula K n) (γ : Vec N n) → (γ Names.⊨ φ) ≡ (values γ Model.⊨ φ)
    agree (t ∈̇ u) γ = sym (cong₂ _∈Q_ (ev t γ) (ev u γ))
    agree (t ≐ u) γ = sym (cong₂ _≈Q_ (ev t γ) (ev u γ) ∙ eq-class _ _)
    agree (φ ∧̇ ψ) γ = cong₂ _∧⁺_ (agree φ γ) (agree ψ γ)
    agree (φ ∨̇ ψ) γ = cong₂ _∨⁺_ (agree φ γ) (agree ψ γ)
    agree (φ ⇒̇ ψ) γ = cong₂ _⇒⁺_ (agree φ γ) (agree ψ γ)
    agree ⊥̇ γ = refl
    agree (∃̇ φ) γ = Ω⁺≡
      (λ nn k → nn (rec₁ isProp⊥ λ w →
        k ∣ cls (w .fst) , subst ⟨_⟩♯ (agree φ (w .fst ∷ γ)) (w .snd) ∣₁))
      (λ nn k → nn (rec₁ isProp⊥ λ w → representative (w .fst) λ v →
        k ∣ v .fst , subst ⟨_⟩♯ (sym (agree φ (v .fst ∷ γ)))
              (subst (λ q → ⟨ (q ∷ values γ) Model.⊨ φ ⟩♯) (sym (v .snd)) (w .snd)) ∣₁))
    agree (∀̇ φ) γ = Ω⁺≡
      (λ h q → stable ((q ∷ values γ) Model.⊨ φ) λ k → representative q λ v →
        k (subst (λ q → ⟨ (q ∷ values γ) Model.⊨ φ ⟩♯) (v .snd)
            (subst ⟨_⟩♯ (agree φ (v .fst ∷ γ)) (h (v .fst)))))
      (λ h x → subst ⟨_⟩♯ (sym (agree φ (x ∷ γ))) (h (cls x)))
    agree (∀̇∈ t φ) γ = Ω⁺≡
      (λ h q m → stable ((q ∷ values γ) Model.⊨ φ) λ k → representative q λ v →
        k (subst (λ q → ⟨ (q ∷ values γ) Model.⊨ φ ⟩♯) (v .snd)
            (subst ⟨_⟩♯ (agree φ (v .fst ∷ γ)) (h (v .fst) (bound-back t γ v m)))))
      (λ h x m → subst ⟨_⟩♯ (sym (agree φ (x ∷ γ))) (h (cls x) (bound-fwd t γ x m)))
    agree (∃̇∈ t φ) γ = Ω⁺≡
      (λ nn k → nn (rec₁ isProp⊥ λ w →
        k ∣ cls (w .fst) , bound-fwd t γ (w .fst) (w .snd .fst)
          , subst ⟨_⟩♯ (agree φ (w .fst ∷ γ)) (w .snd .snd) ∣₁))
      (λ nn k → nn (rec₁ isProp⊥ λ w → representative (w .fst) λ v →
        k ∣ v .fst , bound-back t γ v (w .snd .fst)
          , subst ⟨_⟩♯ (sym (agree φ (v .fst ∷ γ)))
              (subst (λ q → ⟨ (q ∷ values γ) Model.⊨ φ ⟩♯) (sym (v .snd)) (w .snd .snd)) ∣₁))

    -- the truth lemma: some condition of the filter forces φ at the names γ exactly when
    -- the extension satisfies φ at their classes
    truth-lemma : (φ : Formula K n) (γ : Vec N n)
      → Truth⁺ (⟦ φ ⟧ᴰ (λ i → lookup i γ)) ≡ (values γ Model.⊨ φ)
    truth-lemma φ γ = truth⁺≡gt (⟦ φ ⟧ᴰ (λ i → lookup i γ)) ∙ gt-semantics φ (λ i → lookup i γ)
                    ∙ Agree𝒩.agree φ γ ∙ agree φ γ
