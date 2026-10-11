{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
  hiding ( ⟨_⟩; ⟨_⟩isProp; ⊤; ⊥; _∧_; _∨_; _⇒_; ¬_
         ; ∀[]-syntax; ∀[∶]-syntax; ∃[]-syntax; ∃[∶]-syntax )
open import FOL.Syntax using ( Formula )
open import FOL.Hyperdoctrine using ( Hyperdoctrine; Morphism )
open import Forcing.Doctrine.Frame using ( NegLogic; Site; Frame; Filter; oneFrame; Env; cons )
import Forcing.Doctrine.Regular
open import Cubical.Data.Unit using ( tt; tt* )

module Forcing.Doctrine.Generic {ℓΩ ℓT ℓX ℓK ℓA : Level} {L : NegLogic ℓΩ ℓT ℓX} {𝔖 : Site L} {K : Type ℓK} {ι : K → Site.N 𝔖}
  (F : Frame L 𝔖 K ι ℓA) where

open NegLogic L
open Site 𝔖
open Frame F

private variable n : ℕ

module S = Forcing.Doctrine.Regular F

module _ (memReg : (x y : N) → S.Reg (memF x y)) (eqReg : (x y : N) → S.Reg (eqF x y)) where
  private module H = Hyperdoctrine (S.Doctrine.forcing memReg eqReg) using ( ⟦_⟧ )

  record Meets (𝒻 : Filter L Below) : Type (ℓ-max (ℓ-max (ℓ-suc ℓX) ℓΩ) (ℓ-max ℓT (ℓ-max ℓK ℓA))) where
    open Filter 𝒻 using ( G )
    field
      G-meets₂ : {n : ℕ} (a b : S.Pred n) (ρ : Env ι n) (p : C) → ⟨ G p ⟩
               → ⟨ S.Neg (λ q → S.Neg (a .fst ρ) q ∧ S.Neg (b .fst ρ) q) p ⟩
               → ((q : C) → ⟨ G q ⟩ → ⟨ a .fst ρ q ⟩ → ⊥₀) → ((q : C) → ⟨ G q ⟩ → ⟨ b .fst ρ q ⟩ → ⊥₀) → ⊥₀
      G-meets  : {n : ℕ} (ψ : Formula K (suc n)) (ρ : Env ι n) (p : C) → ⟨ G p ⟩
               → ⟨ S.Neg (λ q → Π (λ x → S.Neg (H.⟦ ψ ⟧ .fst (cons ι x ρ)) q)) p ⟩
               → ((x : N) (q : C) → ⟨ G q ⟩ → ⟨ H.⟦ ψ ⟧ .fst (cons ι x ρ) q ⟩ → ⊥₀) → ⊥₀

module _ (𝒻 : Filter L Below) where
  open Filter 𝒻 using ( G; G-dir )

  Decides : Type (ℓ-max (ℓ-max (ℓ-max ℓX ℓΩ) ℓT) ℓA)
  Decides = {n : ℕ} (a : S.Pred n) (ρ : Env ι n) → ((p : C) → ⟨ G p ⟩ → ⟨ a .fst ρ p ⟩ → ⊥₀)
          → ((p : C) → ⟨ G p ⟩ → ⟨ S.Neg (a .fst ρ) p ⟩ → ⊥₀) → ⊥₀

  meets₂ : Decides → {n : ℕ} (a b : S.Pred n) (ρ : Env ι n) (p : C) → ⟨ G p ⟩
         → ⟨ S.Neg (λ q → S.Neg (a .fst ρ) q ∧ S.Neg (b .fst ρ) q) p ⟩
         → ((q : C) → ⟨ G q ⟩ → ⟨ a .fst ρ q ⟩ → ⊥₀) → ((q : C) → ⟨ G q ⟩ → ⟨ b .fst ρ q ⟩ → ⊥₀) → ⊥₀
  meets₂ dec a b ρ p g z na nb = dec a ρ na λ q gq x → dec b ρ nb λ r gr y →
    G-dir g gq λ s gs sp sq → G-dir gs gr λ t gt ts tr → S.neg-out z t (below-trans ts sp)
      (∧-in (S.neg-lower (a .fst ρ) q t (below-trans ts sq) x) (S.neg-lower (b .fst ρ) r t tr y))

module AtFilter (𝒻 : Filter L Below) where
  open Filter 𝒻

  module T = Forcing.Doctrine.Regular (oneFrame L N ι (λ x y → Gt (memF x y)) (λ x y → Gt (eqF x y)))

  gt-reg : (f : C → Ω) → T.Reg (λ _ → Gt f)
  gt-reg f = (λ p q c x → x) , λ p h → gt-in λ H → T.neg-out h tt* ⊤-in (T.neg-in λ q _ y → gt-out y H)

  act : S.Pred n → T.Pred n
  act a = (λ ρ _ → Gt (a .fst ρ)) , (λ ρ → gt-reg (a .fst ρ)) , tt

module AtGeneric
  (memReg : (x y : N) → S.Reg (memF x y)) (eqReg : (x y : N) → S.Reg (eqF x y))
  (𝒻 : Filter L Below) (𝓂 : Meets memReg eqReg 𝒻) where

  open Filter 𝒻
  open Meets 𝓂
  open AtFilter 𝒻 public using ( module T; gt-reg; act )

  module H₁ = S.Doctrine memReg eqReg
  module H₂ = T.Doctrine (λ x y → gt-reg (memF x y)) (λ x y → gt-reg (eqF x y))

  generic : Morphism H₁.forcing H₂.forcing
  generic = record
    { act    = act
    ; act-[] = λ a σ → T.Pred≡' refl
    ; act-⊤  = T.Pred≡ (λ ρ p _ → ⊤-in) (λ ρ p _ → gt-in λ H → G-inh λ p g → H p g ⊤-in)
    ; act-⊥  = T.Pred≡ (λ ρ p x → T.neg-in λ q _ _ → gt-out x λ p g y → S.neg-out y p (G-pos g) ⊤-in)
                       (λ ρ p x → ⊥₀-rec (T.neg-out x tt* ⊤-in ⊤-in))
    ; act-∧  = λ a b → T.Pred≡
        (λ ρ _ x → ∧-in (gt-in λ H → gt-out x λ p g y → H p g (∧-fst y))
                         (gt-in λ H → gt-out x λ p g y → H p g (∧-snd y)))
        (λ ρ _ x → gt-in λ H → gt-out (∧-fst x) λ p g ya → gt-out (∧-snd x) λ q h yb →
           G-dir g h λ r gr rp rq → H r gr (∧-in (S.lowerᶠ a ρ p r rp ya) (S.lowerᶠ b ρ q r rq yb)))
    ; act-∨  = λ a b → T.Pred≡
        (λ ρ _ x → T.neg-in λ q _ y → gt-out x λ p g z →
           G-meets₂ a b ρ p g z
             (λ q gq aq → T.neg-out (∧-fst y) tt* ⊤-in (gt-in λ H → H q gq aq))
             (λ q gq bq → T.neg-out (∧-snd y) tt* ⊤-in (gt-in λ H → H q gq bq)))
        (λ ρ _ x → gt-in λ H → T.neg-out x tt* ⊤-in (∧-in
           (T.neg-in λ _ _ ga → gt-out ga λ p g ap → H p g
              (S.neg-in λ q c y → S.neg-out (∧-fst y) q (below-refl c) (S.lowerᶠ a ρ p q c ap)))
           (T.neg-in λ _ _ gb → gt-out gb λ p g bp → H p g
              (S.neg-in λ q c y → S.neg-out (∧-snd y) q (below-refl c) (S.lowerᶠ b ρ p q c bp)))))
    ; act-⇒  = λ a b → T.Pred≡ (λ ρ _ x → Π-intro λ _ → ⇒-intro λ _ → ⇒-intro λ ga →
          gt-in λ H → gt-out x λ p g yi → gt-out ga λ q h ya →
          G-dir g h λ r gr rp rq → H r gr (⇒-elim (⇒-elim (Π-elim yi r) rp) (S.lowerᶠ a ρ q r rq ya)))
        (λ ρ _ x → implication-back a b ρ (⇒-elim (⇒-elim (Π-elim x tt*) ⊤-in)))
    ; act-∈  = T.Pred≡' refl
    ; act-≈  = T.Pred≡' refl
    }
    where
    implication-back : (a b : S.Pred n) (ρ : Env ι n) → (⟨ Gt (a .fst ρ) ⟩ → ⟨ Gt (b .fst ρ) ⟩)
                     → ⟨ Gt ((a S.⇒ᶠ b) .fst ρ) ⟩
    implication-back a b ρ f = gt-in λ H → G-inh λ p₀ g₀ →
      G-meets₂ (a S.⇒ᶠ b) (a S.∧ᶠ (b S.⇒ᶠ S.⊥ᶠ)) ρ p₀ g₀ (dense p₀) H second
      where
      dense : (p₀ : C) → ⟨ S.Neg (λ q → S.Neg ((a S.⇒ᶠ b) .fst ρ) q ∧ S.Neg ((a S.∧ᶠ (b S.⇒ᶠ S.⊥ᶠ)) .fst ρ) q) p₀ ⟩
      dense p₀ = S.neg-in λ q c y → S.neg-out (∧-fst y) q (below-refl c)
        (Π-intro λ r → ⇒-intro λ rq → ⇒-intro λ ar → S.closed b ρ r (S.neg-in λ s sr nb →
          S.neg-out (∧-snd y) s (below-trans sr rq)
            (∧-in (S.lowerᶠ a ρ r s sr ar)
                  (Π-intro λ t → ⇒-intro λ ts → ⇒-intro λ bt → ⊥₀-rec (S.neg-out nb t ts bt)))))
      second : (q : C) → ⟨ G q ⟩ → ⟨ (a S.∧ᶠ (b S.⇒ᶠ S.⊥ᶠ)) .fst ρ q ⟩ → ⊥₀
      second q gq y = gt-out (f (gt-in λ H' → H' q gq (∧-fst y))) λ p gp yb →
        G-dir gq gp λ r gr rq rp →
          S.neg-out (⇒-elim (⇒-elim (Π-elim (∧-snd y) r) rq) (S.lowerᶠ b ρ p r rp yb)) r (G-pos gr) ⊤-in

  open Morphism generic using ( module Elementary ) renaming ( act to act′ )
  private
    module H₁′ = Hyperdoctrine H₁.forcing using ( ∃[_] )
    module H₂′ = Hyperdoctrine H₂.forcing using ( ∃[_] )
    module D₁ = Hyperdoctrine H₁.forcing using ( ⟦_⟧ )

  tarski-vaught : (ψ : Formula K (suc n)) → act′ (H₁′.∃[ D₁.⟦ ψ ⟧ ]) ≡ H₂′.∃[ act′ D₁.⟦ ψ ⟧ ]
  tarski-vaught ψ = T.Pred≡
    (λ ρ _ x → T.neg-in λ q _ y → gt-out x λ p g z → G-meets ψ ρ p g z
       (λ w q gq aw → T.neg-out (Π-elim y w) tt* ⊤-in (gt-in λ H → H q gq aw)))
    (λ ρ _ y → gt-in λ H → T.neg-out y tt* ⊤-in (Π-intro λ w → T.neg-in λ _ _ ga →
       gt-out ga λ p g ap → H p g (S.neg-in λ q c z →
         S.neg-out (Π-elim z w) q (below-refl c) (S.lowerᶠ D₁.⟦ ψ ⟧ _ p q c ap))))

  truth : (φ : Formula K n) → act (Hyperdoctrine.⟦_⟧ H₁.forcing φ) ≡ Hyperdoctrine.⟦_⟧ H₂.forcing φ
  truth = Elementary.elementary H₁.boolean H₂.boolean tarski-vaught
