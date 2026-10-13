{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.DoubleNegationSheaf using ( Ω♯ )
open import FOL.ZFStructure using ( ZFStructure )

module Forcing.AtomicSyntax {ℓ} (𝒮 : ZFStructure (ℓ-suc ℓ) (Ω♯ (ℓ-suc ℓ))) where

open import FOL.ZFStructure using ( stableTruth )
open import Base.DoubleNegationSheaf using ( ⟨_⟩♯ )
open import FOL.Syntax
  using ( Formula; var; _∈̇_; _≐_; _∧̇_; _⇒̇_; ¬̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import FOL.Semantics 𝒮 (stableTruth _) using ( module At )
open import FOL.ZFModel 𝒮 stableTruth using ( _⊆ˢ_ )
open import Forcing.Coding 𝒮 using ( KPair; kPairAt; Entry; entryAt; entry-reading )
open import Forcing.Stable using ( ⊥̃; _∧̃_; _⇒̃_; ∀̃[]-syntax; ∀̃[∶]-syntax; ∃̄[]-syntax; ∃̄[∶]-syntax; map¬¬ )

open ZFStructure 𝒮 using ( S; isSetS; _∈ˢ_; _≈ˢ_ )
open At S id using ( _⊨_ )

private
  shift₂ : ∀ {n} → Fin n → Fin (suc (suc n))
  shift₂ i = suc (suc i)

  shift₃ : ∀ {n} → Fin n → Fin (suc (suc (suc n)))
  shift₃ i = suc (shift₂ i)

  shift₄ : ∀ {n} → Fin n → Fin (suc (suc (suc (suc n))))
  shift₄ i = suc (shift₃ i)

Triple : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Triple q p s t = ∃̄[ a ∶ S ] KPair a s t ∧̃ KPair q p a

tripleAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
tripleAt q p s t = ∃̇ (kPairAt zero (suc s) (suc t)
  ∧̇ kPairAt (suc q) (suc p) zero)

triple-reading : ∀ {n} (q p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ tripleAt q p s t)
    ≡ Triple (lookup q γ) (lookup p γ) (lookup s γ) (lookup t γ)
triple-reading q p s t γ = refl

Rel : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Rel F p s t = ∃̄[ q ∶ S ] Triple q p s t ∧̃ (q ∈ˢ F)

relAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
relAt F p s t = ∃̇ (tripleAt zero (suc p) (suc s) (suc t)
  ∧̇ (var zero ∈̇ var (suc F)))

rel-reading : ∀ {n} (F p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ relAt F p s t)
    ≡ Rel (lookup F γ) (lookup p γ) (lookup s γ) (lookup t γ)
rel-reading F p s t γ = refl

Below : S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Below B R z q p = (q ∈ˢ B) ∧̃ (((q ≈ˢ z) ⇒̃ ⊥̃) ∧̃ Entry q p R)

belowAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
belowAt B R z q p = (var q ∈̇ var B)
  ∧̇ ((¬̇ (var q ≐ var z)) ∧̇ entryAt q p R)

below-reading : ∀ {n} (B R z q p : Fin n) (γ : Vec S n)
  → (γ ⊨ belowAt B R z q p)
    ≡ Below (lookup B γ) (lookup R γ) (lookup z γ) (lookup q γ) (lookup p γ)
below-reading B R z q p γ = refl

OrientedRel : Bool → S → S → S → S → Ω♯ (ℓ-suc ℓ)
OrientedRel false F r a d = Rel F r a d
OrientedRel true F r a d = Rel F r d a

orientedRelAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n → Formula S n
orientedRelAt false F r a d = relAt F r a d
orientedRelAt true F r a d = relAt F r d a

MatchWitness : Bool → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
MatchWitness k B R z F q a t = ∃̄[ r ∶ S ] ∃̄[ d ∶ S ] ∃̄[ c ∶ S ]
  Below B R z r q ∧̃ (Entry d c t ∧̃ (Entry r c R ∧̃ OrientedRel k F r a d))

matchWitnessAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n
  → Fin n → Fin n → Fin n → Formula S n
matchWitnessAt k B R z F q a t = ∃̇ (∃̇ (∃̇
  (belowAt (shift₃ B) (shift₃ R) (shift₃ z) (suc (suc zero)) (shift₃ q)
  ∧̇ (entryAt (suc zero) zero (shift₃ t)
  ∧̇ (entryAt (suc (suc zero)) zero (shift₃ R)
  ∧̇ orientedRelAt k (shift₃ F) (suc (suc zero)) (shift₃ a) (suc zero))))))

matchWitness-reading : ∀ {n} (k : Bool) (B R z F q a t : Fin n) (γ : Vec S n)
  → (γ ⊨ matchWitnessAt k B R z F q a t)
    ≡ MatchWitness k (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup F γ) (lookup q γ) (lookup a γ) (lookup t γ)
matchWitness-reading false B R z F q a t γ = refl
matchWitness-reading true B R z F q a t γ = refl

Match : Bool → S → S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Match k B R z F p s t = ∀̃[ a ∶ S ] ∀̃[ b ∶ S ] Entry a b s
  ⇒̃ (∀̃[ q ∶ S ] Below B R z q p ⇒̃ (Entry q b R ⇒̃ MatchWitness k B R z F q a t))

matchAt : ∀ {n} → Bool → Fin n → Fin n → Fin n → Fin n
  → Fin n → Fin n → Fin n → Formula S n
matchAt k B R z F p s t = ∀̇ (∀̇
  (entryAt (suc zero) zero (shift₂ s) ⇒̇ (∀̇
    (belowAt (shift₃ B) (shift₃ R) (shift₃ z) zero (shift₃ p) ⇒̇
    (entryAt zero (suc zero) (shift₃ R) ⇒̇
      matchWitnessAt k (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F)
        zero (suc (suc zero)) (shift₃ t))))))

match-reading : ∀ {n} (k : Bool) (B R z F p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ matchAt k B R z F p s t)
    ≡ Match k (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup F γ) (lookup p γ) (lookup s γ) (lookup t γ)
match-reading false B R z F p s t γ = refl
match-reading true B R z F p s t γ = refl

Bisim : S → S → S → S → Ω♯ (ℓ-suc ℓ)
Bisim B R z F = ∀̃[ p ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] Rel F p s t
  ⇒̃ (Match false B R z F p s t ∧̃ Match true B R z F p t s)

bisimAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
bisimAt B R z F = ∀̇ (∀̇ (∀̇
  (relAt (shift₃ F) (suc (suc zero)) (suc zero) zero ⇒̇
    (matchAt false (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F)
      (suc (suc zero)) (suc zero) zero ∧̇
    matchAt true (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F)
      (suc (suc zero)) zero (suc zero)))))

private
  matches-reading : ∀ {n} (B R z F : Fin n) (γ : Vec S n) (p s t : S)
    → ((t ∷ s ∷ p ∷ γ) ⊨ (matchAt false (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F) (suc (suc zero)) (suc zero) zero
        ∧̇ matchAt true (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F) (suc (suc zero)) zero (suc zero)))
      ≡ (Match false (lookup B γ) (lookup R γ) (lookup z γ) (lookup F γ) p s t
        ∧̃ Match true (lookup B γ) (lookup R γ) (lookup z γ) (lookup F γ) p t s)
  matches-reading B R z F γ p s t = cong₂ _∧̃_
    (match-reading false (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F) (suc (suc zero)) (suc zero) zero (t ∷ s ∷ p ∷ γ))
    (match-reading true (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F) (suc (suc zero)) zero (suc zero) (t ∷ s ∷ p ∷ γ))

bisim-reading : ∀ {n} (B R z F : Fin n) (γ : Vec S n)
  → (γ ⊨ bisimAt B R z F)
    ≡ Bisim (lookup B γ) (lookup R γ) (lookup z γ) (lookup F γ)
bisim-reading B R z F γ = cong (λ P → ∀̃[ p ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] P p s t)
  (funExt λ p → funExt λ s → funExt λ t → cong₂ _⇒̃_
    (rel-reading (shift₃ F) (suc (suc zero)) (suc zero) zero (t ∷ s ∷ p ∷ γ))
    (matches-reading B R z F γ p s t))

EqForce : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
EqForce B R z p s t = (p ∈ˢ B) ∧̃ (∃̄[ F ∶ S ] Bisim B R z F ∧̃ Rel F p s t)

eqForceAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
eqForceAt B R z p s t = (var p ∈̇ var B) ∧̇ (∃̇
  (bisimAt (suc B) (suc R) (suc z) zero ∧̇ relAt zero (suc p) (suc s) (suc t)))

eqForce-reading : ∀ {n} (B R z p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ eqForceAt B R z p s t)
    ≡ EqForce (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup p γ) (lookup s γ) (lookup t γ)
eqForce-reading B R z p s t γ = cong (λ P → (lookup p γ ∈ˢ lookup B γ) ∧̃ (∃̄[ F ∶ S ] P F))
  (funExt λ F → cong₂ _∧̃_ (bisim-reading (suc B) (suc R) (suc z) zero (F ∷ γ))
    (rel-reading zero (suc p) (suc s) (suc t) (F ∷ γ)))

MemForce : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
MemForce B R z p s t = (p ∈ˢ B) ∧̃ (∀̃[ q ∶ S ] Below B R z q p
  ⇒̃ (∃̄[ r ∶ S ] ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] Below B R z r q
    ∧̃ (Entry a b t ∧̃ (Entry r b R ∧̃ EqForce B R z r s a))))

memForceAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
memForceAt B R z p s t = (var p ∈̇ var B) ∧̇ (∀̇
  (belowAt (suc B) (suc R) (suc z) zero (suc p) ⇒̇ (∃̇ (∃̇ (∃̇
    (belowAt (shift₄ B) (shift₄ R) (shift₄ z) (suc (suc zero)) (suc (suc (suc zero)))
    ∧̇ (entryAt (suc zero) zero (shift₄ t)
    ∧̇ (entryAt (suc (suc zero)) zero (shift₄ R)
    ∧̇ eqForceAt (shift₄ B) (shift₄ R) (shift₄ z)
      (suc (suc zero)) (shift₄ s) (suc zero)))))))))

memForce-reading : ∀ {n} (B R z p s t : Fin n) (γ : Vec S n)
  → (γ ⊨ memForceAt B R z p s t)
    ≡ MemForce (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup p γ) (lookup s γ) (lookup t γ)
memForce-reading B R z p s t γ = cong ((lookup p γ ∈ˢ lookup B γ) ∧̃_) (cong (λ P → ∀̃[ q ∶ S ] P q)
  (funExt λ q → cong₂ _⇒̃_ (below-reading (suc B) (suc R) (suc z) zero (suc p) (q ∷ γ))
    (cong (λ P → ∃̄[ r ∶ S ] ∃̄[ a ∶ S ] ∃̄[ b ∶ S ] P r a b) (funExt λ r → funExt λ a → funExt λ b → cong₂ _∧̃_
      (below-reading (shift₄ B) (shift₄ R) (shift₄ z) (suc (suc zero)) (suc (suc (suc zero))) (b ∷ a ∷ r ∷ q ∷ γ))
      (cong₂ _∧̃_ (entry-reading (suc zero) zero (shift₄ t) (b ∷ a ∷ r ∷ q ∷ γ))
        (cong₂ _∧̃_ (entry-reading (suc (suc zero)) zero (shift₄ R) (b ∷ a ∷ r ∷ q ∷ γ))
          (eqForce-reading (shift₄ B) (shift₄ R) (shift₄ z) (suc (suc zero)) (shift₄ s) (suc zero)
            (b ∷ a ∷ r ∷ q ∷ γ))))))))

Step : S → S → S → S → S → S → Ω♯ (ℓ-suc ℓ)
Step B R z X F q = (q ∈ˢ X) ∧̃ (∀̃[ p ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] Triple q p s t
  ⇒̃ (Match false B R z F p s t ∧̃ Match true B R z F p t s))

stepAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
stepAt B R z X F q = (var q ∈̇ var X) ∧̇ (∀̇ (∀̇ (∀̇
  (tripleAt (shift₃ q) (suc (suc zero)) (suc zero) zero ⇒̇
    (matchAt false (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F)
      (suc (suc zero)) (suc zero) zero ∧̇
    matchAt true (shift₃ B) (shift₃ R) (shift₃ z) (shift₃ F)
      (suc (suc zero)) zero (suc zero))))))

step-reading : ∀ {n} (B R z X F q : Fin n) (γ : Vec S n)
  → (γ ⊨ stepAt B R z X F q)
    ≡ Step (lookup B γ) (lookup R γ) (lookup z γ)
      (lookup X γ) (lookup F γ) (lookup q γ)
step-reading B R z X F q γ = cong (λ P → (lookup q γ ∈ˢ lookup X γ) ∧̃ (∀̃[ p ∶ S ] ∀̃[ s ∶ S ] ∀̃[ t ∶ S ] P p s t))
  (funExt λ p → funExt λ s → funExt λ t → cong₂ _⇒̃_
    (triple-reading (shift₃ q) (suc (suc zero)) (suc zero) zero (t ∷ s ∷ p ∷ γ))
    (matches-reading B R z F γ p s t))

postAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Fin n → Formula S n
postAt B R z X F = ∀̇∈ (var F) (stepAt (suc B) (suc R) (suc z) (suc X) (suc F) zero)

post-reading : ∀ {n} (B R z X F : Fin n) (γ : Vec S n)
  → (γ ⊨ postAt B R z X F)
    ≡ (∀̃[ q ∶ S ] (q ∈ˢ lookup F γ)
      ⇒̃ Step (lookup B γ) (lookup R γ) (lookup z γ) (lookup X γ) (lookup F γ) q)
post-reading B R z X F γ = cong (λ P → ∀̃[ q ∶ S ] (q ∈ˢ lookup F γ) ⇒̃ P q)
  (funExt λ q → step-reading (suc B) (suc R) (suc z) (suc X) (suc F) zero (q ∷ γ))

rel-monotone : (F G : S) → ⟨ F ⊆ˢ G ⟩♯ → (p s t : S)
  → ⟨ Rel F p s t ⟩♯ → ⟨ Rel G p s t ⟩♯
rel-monotone F G sub p s t = map¬¬ (λ { (q , htr , hq) → q , htr , sub q hq })

orientedRel-monotone : (k : Bool) (F G : S) → ⟨ F ⊆ˢ G ⟩♯ → (r a d : S)
  → ⟨ OrientedRel k F r a d ⟩♯ → ⟨ OrientedRel k G r a d ⟩♯
orientedRel-monotone false F G sub r a d = rel-monotone F G sub r a d
orientedRel-monotone true F G sub r a d = rel-monotone F G sub r d a

matchWitness-monotone : (k : Bool) (B R z F G : S) → ⟨ F ⊆ˢ G ⟩♯ → (q a t : S)
  → ⟨ MatchWitness k B R z F q a t ⟩♯ → ⟨ MatchWitness k B R z G q a t ⟩♯
matchWitness-monotone k B R z F G sub q a t = map¬¬ (λ { (r , hd) → r ,
  map¬¬ (λ { (d , hc) → d , map¬¬ (λ { (c , hr , hdc , hrc , hF) →
    c , hr , hdc , hrc , orientedRel-monotone k F G sub r a d hF }) hc }) hd })

match-monotone : (k : Bool) (B R z F G : S) → ⟨ F ⊆ˢ G ⟩♯ → (p s t : S)
  → ⟨ Match k B R z F p s t ⟩♯ → ⟨ Match k B R z G p s t ⟩♯
match-monotone k B R z F G sub p s t h a b hab q hq hqb =
  matchWitness-monotone k B R z F G sub q a t (h a b hab q hq hqb)

step-monotone : (B R z X F G : S) → ⟨ F ⊆ˢ G ⟩♯ → (q : S)
  → ⟨ Step B R z X F q ⟩♯ → ⟨ Step B R z X G q ⟩♯
step-monotone B R z X F G sub q (hq , h) = hq , λ p s t htr →
  match-monotone false B R z F G sub p s t (fst (h p s t htr)) ,
  match-monotone true B R z F G sub p t s (snd (h p s t htr))
