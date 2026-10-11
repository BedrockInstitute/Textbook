{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import Base.DoubleNegationSheaf using ( Ω♯⁺; ⟨_⟩♯; Ω♯⁺≡; isSetHProp♯; ∣_∣♯; rec♯; module Connectives )
open import Base.InternalLEM using ( null→stableˢ )
open import Base.Resizing using ( NullResizing )
open import Base.ResizedLEM using ( module Classical )
open import FOL.Syntax using ( Term; con; var; Formula; _∈̇_; _≐_; _∧̇_; _∨̇_; _⇒̇_; ⊥̇; ∃̇_; ∀̇_; ∀̇∈; ∃̇∈ )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module Semantic )
open import Forcing.Doctrine.Frame using ( NegLogic; oneFrame; cons; term )
import Forcing.Doctrine.Regular
open import Cubical.Data.Unit using ( tt; tt* )

module Forcing.Doctrine.Realize where

sheafLogic : (ℓ : Level) → NegLogic (ℓ-suc (ℓ-suc ℓ)) (ℓ-suc ℓ) (ℓ-suc ℓ)
sheafLogic ℓ = record
  { Ω = Ω♯⁺ ℓ ; isSetΩ = isSetHProp♯ ℓ (ℓ-suc ℓ) ; ⟨_⟩ = ⟨_⟩♯ ; ⟨_⟩isProp = λ a → a .fst .snd
  ; Ω-ext = Ω♯⁺≡ ; ⊤ = ⊤̃ ; ⊥ = ⊥̃ ; _∧_ = _∧̃_ ; _⇒_ = _⇒̃_
  ; ⊤-in = tt* ; ⊥-out = ⊥*-rec ; ∧-in = _,_ ; ∧-fst = fst ; ∧-snd = snd
  ; ⇒-intro = λ f → f ; ⇒-elim = λ f → f
  ; Π = λ f → ∀̃[ x ∶ _ ] f x ; Π-intro = λ f → f ; Π-elim = λ f → f }
  where open Connectives {ℓ} {ℓ-suc ℓ}

module Names {ℓ : Level} (S : Type (ℓ-suc ℓ)) (isSetN : isSet S) (_∈ˢ_ _≈ˢ_ : S → S → Ω♯⁺ ℓ) where

  𝒩 : ZFStructure (ℓ-suc ℓ) (Ω♯⁺ ℓ)
  𝒩 = record { S = S ; isSetS = isSetN ; _≈ˢ_ = _≈ˢ_ ; _∈ˢ_ = _∈ˢ_ }

  module WithConstants {ℓK : Level} {K : Type ℓK} (ι : K → S) where

    open Connectives {ℓ} {ℓ-suc ℓ} using ( _∨̃_; ∃̃[]-syntax )
    module Sem = Semantic 𝒩 (sheafTruth (ZFStructure.S 𝒩)) ι
    module H = Hyperdoctrine Sem.hyperdoctrine
    module T = Forcing.Doctrine.Regular (oneFrame (sheafLogic ℓ) S ι _∈ˢ_ _≈ˢ_)

    private variable n : ℕ

    cons-agree : (x : S) (ρ : Sem.Env n) → Sem.cons x ρ ≡ cons ι x ρ
    cons-agree x ρ = funExt λ { zero → refl ; (suc i) → refl }

    term-agree : (t : Term K n) (ρ : Sem.Env n) → Sem.⟦ t ⟧ₜ ρ ≡ term ι t ρ
    term-agree (con c) ρ = refl
    term-agree (var i) ρ = refl

    NegOr : Ω♯⁺ ℓ → Ω♯⁺ ℓ → Ω♯⁺ ℓ
    NegOr A B = T.Neg (λ q → T.Neg (λ _ → A) q T.∧ T.Neg (λ _ → B) q) tt*

    NegEx : (S → Ω♯⁺ ℓ) → Ω♯⁺ ℓ
    NegEx f = T.Neg (λ q → T.Π (λ x → T.Neg (λ _ → f x) q)) tt*

    ∨̃→NegOr : (A B : Ω♯⁺ ℓ) → ⟨ A ∨̃ B ⟩♯ → ⟨ NegOr A B ⟩♯
    ∨̃→NegOr A B = rec♯ (NegOr A B .fst) (NegOr A B .snd) (⊎-rec
      (λ a q _ y → y .fst q tt* a) (λ b q _ y → y .snd q tt* b))

    ∃̃→NegEx : (f : S → Ω♯⁺ ℓ) → ⟨ ∃̃[]-syntax f ⟩♯ → ⟨ NegEx f ⟩♯
    ∃̃→NegEx f = rec♯ (NegEx f .fst) (NegEx f .snd) λ w q _ y → y (w .fst) q tt* (w .snd)

    module WithResizing (nr : NullResizing ℓ)
      (memReg : (x y : S) → T.Reg (λ _ → x ∈ˢ y)) (eqReg : (x y : S) → T.Reg (λ _ → x ≈ˢ y)) where

      stable : (A : Ω♯⁺ ℓ) → ((⟨ A ⟩♯ → ⊥₀) → ⊥₀) → ⟨ A ⟩♯
      stable A = null→stableˢ (A .fst) (nr (A .fst) (A .snd)) (A .snd)

      reg : (A : Ω♯⁺ ℓ) → T.Reg (λ _ → A)
      reg A = (λ _ _ _ x → x) , λ _ h → stable A λ na → ⊥*-rec (h tt* tt* λ _ _ a → ⊥₀-rec (na a))

      NegOr→∨̃ : (A B : Ω♯⁺ ℓ) → ⟨ NegOr A B ⟩♯ → ⟨ A ∨̃ B ⟩♯
      NegOr→∨̃ A B h = stable (A ∨̃ B) λ k → ⊥*-rec (h tt* tt*
        ((λ _ _ a → ⊥₀-rec (k ∣ inl a ∣♯)) , (λ _ _ b → ⊥₀-rec (k ∣ inr b ∣♯))))

      module D = T.Doctrine memReg eqReg

      act : H.Pred n → T.Pred n
      act P = (λ ρ _ → P ρ) , (λ ρ → reg (P ρ)) , tt

      morphism : Morphism Sem.hyperdoctrine D.forcing
      morphism = record
        { act    = act
        ; act-[] = λ P σ → T.Pred≡' (funExt λ ρ → funExt λ _ → cong P (funExt λ i → term-agree (σ i) ρ))
        ; act-⊤  = T.Pred≡' refl
        ; act-⊥  = T.Pred≡ (λ ρ p x → ⊥*-rec x) (λ ρ p x → x tt* tt* tt*)
        ; act-∧  = λ a b → T.Pred≡' refl
        ; act-∨  = λ a b → T.Pred≡ (λ ρ _ → ∨̃→NegOr (a ρ) (b ρ)) (λ ρ _ → NegOr→∨̃ (a ρ) (b ρ))
        ; act-⇒  = λ a b → T.Pred≡ (λ ρ _ f _ _ → f) (λ ρ _ h → h tt* tt*)
        ; act-∈  = T.Pred≡' refl
        ; act-≈  = T.Pred≡' refl
        }

      open Morphism morphism using ( module Elementary ) renaming ( act to act′ )
      private module D′ = Hyperdoctrine D.forcing using ( ∃[_] )

      ∃-obligation : (P : H.Pred (suc n)) → act′ H.∃[ P ] ≡ D′.∃[ act′ P ]
      ∃-obligation P = T.Pred≡ fwd bwd
        where
        move : (x : S) (ρ : Sem.Env _) → ⟨ P (Sem.cons x ρ) ⟩♯ → ⟨ P (cons ι x ρ) ⟩♯
        move x ρ = subst (λ r → ⟨ P r ⟩♯) (cons-agree x ρ)
        back : (x : S) (ρ : Sem.Env _) → ⟨ P (cons ι x ρ) ⟩♯ → ⟨ P (Sem.cons x ρ) ⟩♯
        back x ρ = subst (λ r → ⟨ P r ⟩♯) (sym (cons-agree x ρ))
        fwd : (ρ : Sem.Env _) (p : _) → ⟨ act H.∃[ P ] .fst ρ p ⟩♯ → ⟨ T.∃ᶠ (act P) .fst ρ p ⟩♯
        fwd ρ p = rec♯ (T.∃ᶠ (act P) .fst ρ p .fst) (T.∃ᶠ (act P) .fst ρ p .snd) λ w q _ y →
          y (w .fst) q tt* (move (w .fst) ρ (w .snd))
        bwd : (ρ : Sem.Env _) (p : _) → ⟨ T.∃ᶠ (act P) .fst ρ p ⟩♯ → ⟨ act H.∃[ P ] .fst ρ p ⟩♯
        bwd ρ p h = stable (H.∃[ P ] ρ) λ k → ⊥*-rec (h tt* tt* λ x _ _ px → ⊥₀-rec (k ∣ x , back x ρ px ∣♯))

      realize : (φ : Formula K n) → act H.⟦ φ ⟧ ≡ Hyperdoctrine.⟦_⟧ D.forcing φ
      realize = Elementary.elementary (Sem.boolean (Classical.excluded-middle nr)) D.boolean (λ ψ → ∃-obligation H.⟦ ψ ⟧)
