{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Resizing using ( Ω♯Resizing )
open import V.Description using ( Description )

module K15.InjectionComparison {ℓ : Level} (ds : Description ℓ) (Ω♯r : Ω♯Resizing ℓ) where

open import FOL.ZFStructure using ( ZFStructure; stableTruth )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
open import Base.DoubleNegationSheaf using ( Ω♯; Ω♯⁺; ⟨_⟩♯; ∣_∣♯; map♯; recΩ; null∧ )
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( V♯; _∈_; ∈-irrefl )
open import V.Description using ( ∈→; ∈←; ≈→; ≈←; stable∈ )
open import V.Coding {ℓ} Ω♯r using ( pr )
open import V.Ordinal {ℓ} Ω♯r using ( IsOrd )
open import V.Ordinal.Linear {ℓ} Ω♯r using ( ord-tri )
open import L.Constructible {ℓ} Ω♯r using ( 𝒮̄ʟ; _⊨̃_ )
open import L.Stage {ℓ} Ω♯r using ( stable∃L )
open import L.Coding.Model {ℓ} Ω♯r
  using ( prʟ; prʟ-fst; appC; appC-adequate; svAt; svAt-in; svAt-out; domAt; domAt-in; domAt-intro )
open import L.Coding.Injection {ℓ} Ω♯r using ( injAt; injAt-in; injAt-out )
open import L.Cardinal {ℓ} Ω♯r using ( InjCode; InjL; IsCardinalL; SuccCardL )
open import L.InjectionComposition {ℓ} ds Ω♯r using ( module Relation )
open import Forcing.Stable using ( ¬¬♯; _∧̃_; _∨̄_; rec¬¬; ∣_∣¬¬; map¬¬; bind¬¬; absurd¬¬; strong→weak )

open ZFStructure 𝒮̄ʟ using ( S; _∈ˢ_; _≈ˢ_ )
open FOL.ZFModel 𝒮̄ʟ stableTruth using ( _⊆ˢ_ )

open import Compatibility.CardinalSyntax 𝒮̄ʟ
  using ( Ω; ⋁; isKPair; isRelation; isInjection; injectable; isOrdinal; isCardinal; isSuccCardinal )

module Compare
  (pair-to-pr : (p x y : S) → ⟨ isKPair p x y ⟩♯ → fst p ≡ pr (fst x) (fst y))
  (pr-to-pair : (p x y : S) → fst p ≡ pr (fst x) (fst y) → ⟨ isKPair p x y ⟩♯)
  (ord-to     : (α : S) → ⟨ isOrdinal α ⟩♯ → IsOrd (fst α))
  (ord-from   : (α : S) → IsOrd (fst α) → ⟨ isOrdinal α ⟩♯)
  where

  kpair : (x y : S) → ⟨ isKPair (prʟ x y) x y ⟩♯
  kpair x y = pr-to-pair (prʟ x y) x y (prʟ-fst x y)

  in-graph : (F x y : S) → ⟨ pr (fst x) (fst y) ∈ fst F ⟩♯ → ⟨ prʟ x y ∈ˢ F ⟩♯
  in-graph F x y h = ∈← (subst (λ v → ⟨ v ∈ fst F ⟩♯) (sym (prʟ-fst x y)) h)

  out-graph : (F p x y : S) → ⟨ p ∈ˢ F ⟩♯ → ⟨ isKPair p x y ⟩♯ → ⟨ pr (fst x) (fst y) ∈ fst F ⟩♯
  out-graph F p x y m k = subst (λ v → ⟨ v ∈ fst F ⟩♯) (pair-to-pr p x y k) (∈→ m)

  inj-from : (F a b : S) → ⟨ isRelation F ⟩♯ → InjCode F a b → ⟨ isInjection F a b ⟩♯
  inj-from F a b rel (sv , dm , ij , rn) = (rel , fn) , tot , ran , injc
    where
    γ : Vec S 2
    γ = F ∷ a ∷ []

    fn : (p : S) → ⟨ p ∈ˢ F ⟩♯ → (q : S) → ⟨ q ∈ˢ F ⟩♯ → (x y z : S)
       → ⟨ isKPair p x y ⟩♯ × ⟨ isKPair q x z ⟩♯ → ⟨ y ≈ˢ z ⟩♯
    fn p mp q mq x y z (k1 , k2) =
      ≈← (svAt-out zero γ sv x y z (out-graph F p x y mp k1) (out-graph F q x z mq k2))

    tot : (x : S) → ⟨ x ∈ˢ a ⟩♯
        → ⟨ ⋁ S (λ y → ⋁ S (λ p → (p ∈ˢ F) ∧̃ isKPair p x y)) ⟩♯
    tot x m = map¬¬ (λ { (y , h) → y , ∣ prʟ x y , in-graph F x y h , kpair x y ∣¬¬ })
      (strong→weak (domAt-in zero (suc zero) γ dm x (∈→ m)))

    ran : (p : S) → ⟨ p ∈ˢ F ⟩♯ → (x y : S) → ⟨ isKPair p x y ⟩♯ → ⟨ y ∈ˢ b ⟩♯
    ran p mp x y k = ∈← (rn x y (out-graph F p x y mp k))

    injc : (p : S) → ⟨ p ∈ˢ F ⟩♯ → (q : S) → ⟨ q ∈ˢ F ⟩♯ → (x y z : S)
         → ⟨ isKPair p x y ⟩♯ × ⟨ isKPair q z y ⟩♯ → ⟨ x ≈ˢ z ⟩♯
    injc p mp q mq x y z (k1 , k2) =
      ≈← (injAt-out zero γ ij y x z (out-graph F p x y mp k1) (out-graph F q z y mq k2))

  module Repair (F a b : S) where

    P : S → S → Ω♯⁺ ℓ
    P x y = ((pr (fst x) (fst y) ∈ fst F) .fst ∧ (fst x ∈ fst a) .fst)
          , null∧ ℓ ((pr (fst x) (fst y) ∈ fst F) .fst) ((fst x ∈ fst a) .fst)
              ((pr (fst x) (fst y) ∈ fst F) .snd) ((fst x ∈ fst a) .snd)

    φ : Formula S 3
    φ = appC F (suc zero) zero ∧̇ (var (suc zero) ∈̇ con a)

    read : (x y e : S) → ⟨ (y ∷ x ∷ e ∷ []) ⊨̃ φ ⟩♯ → ⟨ P x y ⟩♯
    read x y e (h , m) = subst ⟨_⟩♯ (appC-adequate F (suc zero) zero (y ∷ x ∷ e ∷ [])) h , m

    fill : (x y e : S) → ⟨ P x y ⟩♯ → ⟨ (y ∷ x ∷ e ∷ []) ⊨̃ φ ⟩♯
    fill x y e (h , m) = subst ⟨_⟩♯ (sym (appC-adequate F (suc zero) zero (y ∷ x ∷ e ∷ []))) h , m

    private module R = Relation a b φ P read fill using ( into; out; pair-out; rel )

    G : S
    G = R.rel

    mem-out : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩♯
            → ⟨ pr (fst x) (fst y) ∈ fst F ⟩♯ × ⟨ fst x ∈ fst a ⟩♯
    mem-out x y h = R.pair-out x y h

    mem-in : (x y : S) → ⟨ fst x ∈ fst a ⟩♯ → ⟨ fst y ∈ fst b ⟩♯
           → ⟨ pr (fst x) (fst y) ∈ fst F ⟩♯ → ⟨ pr (fst x) (fst y) ∈ fst G ⟩♯
    mem-in x y mx my h = R.into x y mx my (h , mx)

    G-rel : ⟨ isRelation G ⟩♯
    G-rel p mp = map¬¬ (λ { (x , y , e , _) → x , ∣ y , pr-to-pair p x y e ∣¬¬ }) (strong→weak (R.out p (∈→ mp)))

    from-injection : ⟨ isInjection F a b ⟩♯ → InjCode G a b
    from-injection (fn , tot , ran , injc) = sv , dm , ij , rn
      where
      γ : Vec S 2
      γ = G ∷ a ∷ []

      sv : ⟨ γ ⊨̃ svAt zero ⟩♯
      sv = svAt-in zero γ (λ x y y' p q → ≈→
             (fn .snd (prʟ x y) (in-graph F x y (mem-out x y p .fst))
                      (prʟ x y') (in-graph F x y' (mem-out x y' q .fst))
                      x y y' (kpair x y , kpair x y')))

      image : (x : S) → ⟨ fst x ∈ fst a ⟩♯ → ⟨ ¬¬♯ (Σ[ y ∶ S ] ⟨ pr (fst x) (fst y) ∈ fst G ⟩♯) ⟩♯
      image x m = bind¬¬ (tot x (∈← m)) λ { (y , hy) → map¬¬
        (λ { (p , mp , k) → y , mem-in x y m (∈→ (ran p mp x y k)) (out-graph F p x y mp k) }) hy }

      dm : ⟨ γ ⊨̃ domAt zero (suc zero) ⟩♯
      dm = domAt-intro zero (suc zero) γ (λ x →
             recΩ (fst x ∈ fst a) (λ { (y , h) → mem-out x y h .snd })
           , λ m → stable∃L ds (λ y → pr (fst x) (fst y) ∈ fst G) (λ y → stable∈ (pr (fst x) (fst y)) (fst G))
               λ k → absurd¬¬ (λ s → k ∣ s ∣♯) (image x m))

      ij : ⟨ γ ⊨̃ injAt zero ⟩♯
      ij = injAt-in zero γ (λ y x x' p q → ≈→
             (injc (prʟ x y) (in-graph F x y (mem-out x y p .fst))
                   (prʟ x' y) (in-graph F x' y (mem-out x' y q .fst))
                   x y x' (kpair x y , kpair x' y)))

      rn : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩♯ → ⟨ fst y ∈ fst b ⟩♯
      rn x y h = ∈→ (ran (prʟ x y) (in-graph F x y (mem-out x y h .fst)) x y (kpair x y))

    to-code : InjCode F a b → InjCode G a b
    to-code (sv , dm , ij , rn) = sv' , dm' , ij' , rn'
      where
      γF : Vec S 2
      γF = F ∷ a ∷ []

      γG : Vec S 2
      γG = G ∷ a ∷ []

      sv' : ⟨ γG ⊨̃ svAt zero ⟩♯
      sv' = svAt-in zero γG (λ x y y' p q →
              svAt-out zero γF sv x y y' (mem-out x y p .fst) (mem-out x y' q .fst))

      dm' : ⟨ γG ⊨̃ domAt zero (suc zero) ⟩♯
      dm' = domAt-intro zero (suc zero) γG (λ x →
              recΩ (fst x ∈ fst a) (λ { (y , h) → mem-out x y h .snd })
            , λ m → map♯ (λ { (y , h) → y , mem-in x y m (rn x y h) h })
                         (domAt-in zero (suc zero) γF dm x m))

      ij' : ⟨ γG ⊨̃ injAt zero ⟩♯
      ij' = injAt-in zero γG (λ y x x' p q →
              injAt-out zero γF ij y x x' (mem-out x y p .fst) (mem-out x' y q .fst))

      rn' : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩♯ → ⟨ fst y ∈ fst b ⟩♯
      rn' x y h = rn x y (mem-out x y h .fst)

  injectable-to : (a b : S) → ⟨ injectable a b ⟩♯ → ⟨ ¬¬♯ (Σ[ F ∶ S ] InjCode F a b) ⟩♯
  injectable-to a b = map¬¬ (λ { (F , h) → Repair.G F a b , Repair.from-injection F a b h })

  injectable-from : (a b : S) → InjL a b → ⟨ injectable a b ⟩♯
  injectable-from a b i = map¬¬ (λ { (F , code) → Repair.G F a b
    , inj-from (Repair.G F a b) a b (Repair.G-rel F a b) (Repair.to-code F a b code) }) (strong→weak i)

  cardinal-to : (κ : S) → ⟨ isCardinal κ ⟩♯ → IsOrd (fst κ) × IsCardinalL κ
  cardinal-to κ (oκ , nc) = ord-to κ oκ , λ δ m t → lower (nc δ (∈← m) (injectable-from κ δ t))

  cardinal-from : (κ : S) → IsOrd (fst κ) → IsCardinalL κ → ⟨ isCardinal κ ⟩♯
  cardinal-from κ oκ cκ = ord-from κ oκ , λ β m t →
    ⊥₀-rec (absurd¬¬ (λ c → cκ β (∈→ m) ∣ c ∣♯) (injectable-to κ β t))

  ∈→⊆ : (δ c : S) → IsOrd (fst c) → ⟨ δ ∈ˢ c ⟩♯ → ⟨ δ ⊆ˢ c ⟩♯
  ∈→⊆ δ c oc m x hx = ∈← (oc .fst (∈→ hx) (∈→ m))

  ≡→⊆ : (δ c : S) → ⟨ δ ≈ˢ c ⟩♯ → ⟨ δ ⊆ˢ c ⟩♯
  ≡→⊆ δ c e x hx = ∈← (subst (λ v → ⟨ fst x ∈ v ⟩♯) (≈→ e) (∈→ hx))

  ⊆→tri : (δ c : S) → IsOrd (fst δ) → IsOrd (fst c) → ⟨ δ ⊆ˢ c ⟩♯ → ⟨ (δ ≈ˢ c) ∨̄ (δ ∈ˢ c) ⟩♯
  ⊆→tri δ c oδ oc sub = map¬¬
    (⊎-rec (λ m → inr (∈← m)) (⊎-rec (λ e → inl (≈← e)) (λ m → ⊥₀-rec (∈-irrefl (fst c) (∈→ (sub c (∈← m)))))))
    (strong→weak (ord-tri (fst δ) oδ (fst c) oc))

  succ-to : (δ κ : S) → ⟨ isSuccCardinal δ κ ⟩♯ → SuccCardL δ κ
  succ-to δ κ (cδ , mκ , minimal) = cardinal-to δ cδ .fst , cardinal-to δ cδ .snd , ∈→ mκ , least
    where
    least : (c : S) → IsOrd (fst c) → IsCardinalL c → ⟨ fst κ ∈ fst c ⟩♯
          → (x : S) → ⟨ fst x ∈ fst δ ⟩♯ → ⟨ fst x ∈ fst c ⟩♯
    least c oc cc mc x hx = ∈→ (rec¬¬ (δ ⊆ˢ c) (⊎-rec (≡→⊆ δ c) (∈→⊆ δ c oc))
      (minimal c (cardinal-from c oc cc , ∈← mc)) x (∈← hx))

  succ-from : (δ κ : S) → SuccCardL δ κ → ⟨ isSuccCardinal δ κ ⟩♯
  succ-from δ κ (oδ , cδ , mκ , least) = cardinal-from δ oδ cδ , ∈← mκ , minimal
    where
    minimal : (μ : S) → ⟨ isCardinal μ ⟩♯ × ⟨ κ ∈ˢ μ ⟩♯ → ⟨ (δ ≈ˢ μ) ∨̄ (δ ∈ˢ μ) ⟩♯
    minimal μ (cμ , mμ) = ⊆→tri δ μ oδ (cardinal-to μ cμ .fst) λ x hx →
      ∈← (least μ (cardinal-to μ cμ .fst) (cardinal-to μ cμ .snd) (∈→ mμ) x (∈→ hx))
