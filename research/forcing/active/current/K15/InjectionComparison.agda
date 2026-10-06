{-# OPTIONS --cubical --safe --guardedness #-}

open import Base.Prelude
open import Base.Classical using ( LEM )

module K15.InjectionComparison {ℓ : Level} (lem : LEM (ℓ-suc ℓ)) where

open import FOL.ZFStructure using ( module hPropView )
open import FOL.Syntax using ( Formula; var; con; _∈̇_; _∧̇_ )
import FOL.Absoluteness
import FOL.ZFModel
open import V.Hierarchy {ℓ} using ( 𝒮ᵥ; ∈-irrefl )
open import V.Coding {ℓ} using ( pr )
open import L.Constructible {ℓ} using ( 𝒮ʟ; isL; isL-trans; IsOrd )
open import L.Ordinal.Linear {ℓ} lem using ( ord-tri )
open import L.Coding.Model {ℓ}
  using ( prʟ; prʟ-fst; appC; appC-adequate
        ; svAt; svAt-in; svAt-out
        ; domAt; domAt-in; domAt-out; domAt-intro )
open import L.Coding.Injection {ℓ} lem using ( injAt; injAt-in; injAt-out )
open import L.Cardinal {ℓ} lem
  using ( InjCode; InjL; IsCardinalL; SuccCardL )
open import L.InjectionComposition {ℓ} lem using ( module Relation )

open import Cubical.HITs.CumulativeHierarchy.Base using ( _∈_ )
import Cubical.Data.Empty as Empty
import Cubical.Data.Sum as Sum
open Sum using ( inl; inr )
import Cubical.HITs.PropositionalTruncation as PT
open PT using ( ∣_∣₁; ∥_∥₁; squash₁ )

open hPropView 𝒮ʟ using ( S; _∈ˢ_; _≈ˢ_ )

module ModelL = FOL.ZFModel 𝒮ʟ using ( _⊆ˢ_; module isZFModel; isZFModel )
open ModelL using ( _⊆ˢ_ )

module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using ( _⊨ᵐ_ )
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )

open import Compatibility.CardinalSyntax 𝒮ʟ
  using ( Ω; isKPair; isRelation; isFunction; isInjection; injectable
        ; isOrdinal; isCardinal; isSuccCardinal )

module Compare
  (pair-to-pr : (p x y : S) → ⟨ isKPair p x y ⟩ → fst p ≡ pr (fst x) (fst y))
  (pr-to-pair : (p x y : S) → fst p ≡ pr (fst x) (fst y) → ⟨ isKPair p x y ⟩)
  (ord-to     : (α : S) → ⟨ isOrdinal α ⟩ → IsOrd (fst α))
  (ord-from   : (α : S) → IsOrd (fst α) → ⟨ isOrdinal α ⟩)
  where

  kpair : (x y : S) → ⟨ isKPair (prʟ x y) x y ⟩
  kpair x y = pr-to-pair (prʟ x y) x y (prʟ-fst x y)

  in-graph : (F x y : S) → ⟨ pr (fst x) (fst y) ∈ fst F ⟩ → ⟨ prʟ x y ∈ˢ F ⟩
  in-graph F x y h = subst (λ w → ⟨ w ∈ fst F ⟩) (sym (prʟ-fst x y)) h

  out-graph : (F p x y : S) → ⟨ p ∈ˢ F ⟩ → ⟨ isKPair p x y ⟩
            → ⟨ pr (fst x) (fst y) ∈ fst F ⟩
  out-graph F p x y m k = subst (λ w → ⟨ w ∈ fst F ⟩) (pair-to-pr p x y k) m

  inj-to : (F a b : S)
         → ((x y : S) → ⟨ pr (fst x) (fst y) ∈ fst F ⟩ → ⟨ fst x ∈ fst a ⟩)
         → ⟨ isInjection F a b ⟩
         → InjCode F a b
  inj-to F a b dom⊆ (fn , tot , ran , injc) = sv , dm , ij , rn
    where
    γ : Vec S 2
    γ = F ∷ a ∷ []

    sv : ⟨ γ ⊨ svAt zero ⟩
    sv = svAt-in zero γ (λ x y y' p q →
           fn .snd (prʟ x y) (in-graph F x y p)
                   (prʟ x y') (in-graph F x y' q)
                   x y y' (kpair x y , kpair x y'))

    dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩
    dm = domAt-intro zero (suc zero) γ (λ x →
           PT.rec (snd (fst x ∈ fst a)) (λ { (y , h) → dom⊆ x y h })
         , λ m → PT.rec squash₁
             (λ { (y , hy) → PT.map
                (λ { (p , mp , k) → y , out-graph F p x y mp k }) hy })
             (tot x m))

    ij : ⟨ γ ⊨ injAt zero ⟩
    ij = injAt-in zero γ (λ y x x' p q →
           injc (prʟ x y) (in-graph F x y p)
                (prʟ x' y) (in-graph F x' y q)
                x y x' (kpair x y , kpair x' y))

    rn : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst F ⟩ → ⟨ fst y ∈ fst b ⟩
    rn x y h = ran (prʟ x y) (in-graph F x y h) x y (kpair x y)

  inj-from : (F a b : S) → ⟨ isRelation F ⟩ → InjCode F a b
           → ⟨ isInjection F a b ⟩
  inj-from F a b rel (sv , dm , ij , rn) = (rel , fn) , tot , ran , injc
    where
    γ : Vec S 2
    γ = F ∷ a ∷ []

    fn : (p : S) → ⟨ p ∈ˢ F ⟩ → (q : S) → ⟨ q ∈ˢ F ⟩ → (x y z : S)
       → (⟨ isKPair p x y ⟩ × ⟨ isKPair q x z ⟩) → ⟨ y ≈ˢ z ⟩
    fn p mp q mq x y z (k1 , k2) =
      svAt-out zero γ sv x y z (out-graph F p x y mp k1)
                               (out-graph F q x z mq k2)

    tot : (x : S) → ⟨ x ∈ˢ a ⟩
        → ∥ Σ[ y ∶ S ] ∥ Σ[ p ∶ S ] (⟨ p ∈ˢ F ⟩ × ⟨ isKPair p x y ⟩) ∥₁ ∥₁
    tot x m = PT.map
      (λ { (y , h) → y , ∣ prʟ x y , in-graph F x y h , kpair x y ∣₁ })
      (domAt-in zero (suc zero) γ dm x m)

    ran : (p : S) → ⟨ p ∈ˢ F ⟩ → (x y : S) → ⟨ isKPair p x y ⟩ → ⟨ y ∈ˢ b ⟩
    ran p mp x y k = rn x y (out-graph F p x y mp k)

    injc : (p : S) → ⟨ p ∈ˢ F ⟩ → (q : S) → ⟨ q ∈ˢ F ⟩ → (x y z : S)
         → (⟨ isKPair p x y ⟩ × ⟨ isKPair q z y ⟩) → ⟨ x ≈ˢ z ⟩
    injc p mp q mq x y z (k1 , k2) =
      injAt-out zero γ ij y x z (out-graph F p x y mp k1)
                                (out-graph F q z y mq k2)

  module Repair (F a b : S) where

    P : S → S → Ω
    P x y = (pr (fst x) (fst y) ∈ fst F) ⊓ (x ∈ˢ a)

    φ : Formula S 3
    φ = appC F (suc zero) zero ∧̇ (var (suc zero) ∈̇ con a)

    read : (x y e : S) → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩ → ⟨ P x y ⟩
    read x y e (h , m) =
      subst ⟨_⟩ (appC-adequate F (suc zero) zero (y ∷ x ∷ e ∷ [])) h , m

    fill : (x y e : S) → ⟨ P x y ⟩ → ⟨ (y ∷ x ∷ e ∷ []) ⊨ φ ⟩
    fill x y e (h , m) =
      subst ⟨_⟩ (sym (appC-adequate F (suc zero) zero (y ∷ x ∷ e ∷ []))) h , m

    module R = Relation a b φ P read fill using ( into; out; pair-out; rel )

    G : S
    G = R.rel

    mem-out : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩
            → ⟨ pr (fst x) (fst y) ∈ fst F ⟩ × ⟨ fst x ∈ fst a ⟩
    mem-out x y h = R.pair-out x y h

    mem-in : (x y : S) → ⟨ fst x ∈ fst a ⟩ → ⟨ fst y ∈ fst b ⟩
           → ⟨ pr (fst x) (fst y) ∈ fst F ⟩ → ⟨ pr (fst x) (fst y) ∈ fst G ⟩
    mem-in x y mx my h = R.into x y mx my (h , mx)

    G-rel : ⟨ isRelation G ⟩
    G-rel p mp = PT.map (λ { (x , y , e , _) → x , ∣ y , pr-to-pair p x y e ∣₁ })
                        (R.out p mp)

    from-injection : ⟨ isInjection F a b ⟩ → InjCode G a b
    from-injection (fn , tot , ran , injc) = sv , dm , ij , rn
      where
      γ : Vec S 2
      γ = G ∷ a ∷ []

      sv : ⟨ γ ⊨ svAt zero ⟩
      sv = svAt-in zero γ (λ x y y' p q →
             fn .snd (prʟ x y) (in-graph F x y (mem-out x y p .fst))
                     (prʟ x y') (in-graph F x y' (mem-out x y' q .fst))
                     x y y' (kpair x y , kpair x y'))

      dm : ⟨ γ ⊨ domAt zero (suc zero) ⟩
      dm = domAt-intro zero (suc zero) γ (λ x →
             PT.rec (snd (fst x ∈ fst a)) (λ { (y , h) → mem-out x y h .snd })
           , λ m → PT.rec squash₁
               (λ { (y , hy) → PT.map
                  (λ { (p , mp , k) →
                       y , mem-in x y m (ran p mp x y k)
                                        (out-graph F p x y mp k) }) hy })
               (tot x m))

      ij : ⟨ γ ⊨ injAt zero ⟩
      ij = injAt-in zero γ (λ y x x' p q →
             injc (prʟ x y) (in-graph F x y (mem-out x y p .fst))
                  (prʟ x' y) (in-graph F x' y (mem-out x' y q .fst))
                  x y x' (kpair x y , kpair x' y))

      rn : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩ → ⟨ fst y ∈ fst b ⟩
      rn x y h = ran (prʟ x y) (in-graph F x y (mem-out x y h .fst))
                     x y (kpair x y)

    to-code : InjCode F a b → InjCode G a b
    to-code (sv , dm , ij , rn) = sv' , dm' , ij' , rn'
      where
      γF : Vec S 2
      γF = F ∷ a ∷ []

      γG : Vec S 2
      γG = G ∷ a ∷ []

      sv' : ⟨ γG ⊨ svAt zero ⟩
      sv' = svAt-in zero γG (λ x y y' p q →
              svAt-out zero γF sv x y y'
                (mem-out x y p .fst) (mem-out x y' q .fst))

      dm' : ⟨ γG ⊨ domAt zero (suc zero) ⟩
      dm' = domAt-intro zero (suc zero) γG (λ x →
              PT.rec (snd (fst x ∈ fst a)) (λ { (y , h) → mem-out x y h .snd })
            , λ m → PT.map (λ { (y , h) → y , mem-in x y m (rn x y h) h })
                           (domAt-in zero (suc zero) γF dm x m))

      ij' : ⟨ γG ⊨ injAt zero ⟩
      ij' = injAt-in zero γG (λ y x x' p q →
              injAt-out zero γF ij y x x'
                (mem-out x y p .fst) (mem-out x' y q .fst))

      rn' : (x y : S) → ⟨ pr (fst x) (fst y) ∈ fst G ⟩ → ⟨ fst y ∈ fst b ⟩
      rn' x y h = rn x y (mem-out x y h .fst)

  injectable-to : (a b : S) → ⟨ injectable a b ⟩ → InjL a b
  injectable-to a b = PT.map
    (λ { (F , h) → Repair.G F a b , Repair.from-injection F a b h })

  injectable-from : (a b : S) → InjL a b → ⟨ injectable a b ⟩
  injectable-from a b = PT.map
    (λ { (F , code) → Repair.G F a b
       , inj-from (Repair.G F a b) a b (Repair.G-rel F a b)
                  (Repair.to-code F a b code) })

  cardinal-to : (κ : S) → ⟨ isCardinal κ ⟩ → IsOrd (fst κ) × IsCardinalL κ
  cardinal-to κ (oκ , nc) =
    ord-to κ oκ , λ δ m t → nc δ m (injectable-from κ δ t)

  cardinal-from : (κ : S) → IsOrd (fst κ) → IsCardinalL κ → ⟨ isCardinal κ ⟩
  cardinal-from κ oκ cκ =
    ord-from κ oκ , λ β m t → cκ β m (injectable-to κ β t)

  ∈→⊆ : (δ c : S) → IsOrd (fst c) → ⟨ δ ∈ˢ c ⟩ → ⟨ δ ⊆ˢ c ⟩
  ∈→⊆ δ c oc m x hx = oc .fst hx m

  ≡→⊆ : (δ c : S) → ⟨ δ ≈ˢ c ⟩ → ⟨ δ ⊆ˢ c ⟩
  ≡→⊆ δ c e x hx = subst (λ w → ⟨ fst x ∈ w ⟩) e hx

  ⊆→tri : (δ c : S) → IsOrd (fst δ) → IsOrd (fst c) → ⟨ δ ⊆ˢ c ⟩
        → ⟨ (δ ≈ˢ c) ⊔ (δ ∈ˢ c) ⟩
  ⊆→tri δ c oδ oc sub = Sum.rec
    (λ m → ∣ inr m ∣₁)
    (Sum.rec (λ e → ∣ inl e ∣₁)
             (λ m → Empty.rec (∈-irrefl (fst c) (sub c m))))
    (ord-tri (fst δ) oδ (fst c) oc)

  succ-to : (δ κ : S) → ⟨ isSuccCardinal δ κ ⟩ → SuccCardL δ κ
  succ-to δ κ (cδ , mκ , minimal) =
      cardinal-to δ cδ .fst , cardinal-to δ cδ .snd , mκ , least
    where
    least : (c : S) → IsOrd (fst c) → IsCardinalL c → ⟨ fst κ ∈ fst c ⟩
          → ⟨ δ ⊆ˢ c ⟩
    least c oc cc mc = PT.rec (snd (δ ⊆ˢ c))
      (Sum.rec (≡→⊆ δ c) (∈→⊆ δ c oc))
      (minimal c (cardinal-from c oc cc , mc))

  succ-from : (δ κ : S) → SuccCardL δ κ → ⟨ isSuccCardinal δ κ ⟩
  succ-from δ κ (oδ , cδ , mκ , least) =
      cardinal-from δ oδ cδ , mκ , minimal
    where
    minimal : (μ : S) → (⟨ isCardinal μ ⟩ × ⟨ κ ∈ˢ μ ⟩)
            → ⟨ (δ ≈ˢ μ) ⊔ (δ ∈ˢ μ) ⟩
    minimal μ (cμ , mμ) = ⊆→tri δ μ oδ (cardinal-to μ cμ .fst)
      (least μ (cardinal-to μ cμ .fst) (cardinal-to μ cμ .snd) mμ)
