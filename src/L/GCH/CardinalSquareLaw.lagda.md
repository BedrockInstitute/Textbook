```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The square law for infinite L-cardinals
<!--zh-->
# L 中无穷基数的平方律
<!--ja-->
# L の無限基数における平方律
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter proves the square law for the infinite cardinals of the constructible universe: the set of ordered pairs of elements of an infinite cardinal injects into the cardinal by an internal coded injection (`square-law-L`{.Agda}). The proof orders the pairs by the Gödel order, collapses it to its order type and compares that order type with the cardinal, by induction on the cardinal. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明可构造宇宙中无穷基数的平方律：一个无穷基数的元素的有序对所成之集，经内部编码单射注入该基数自身 (`square-law-L`{.Agda})。证明按 Gödel 序排列这些有序对，把这条序塌缩到序型，再对基数作归纳，将序型与该基数比较。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、構成可能宇宙の無限基数に対する平方律を証明する。無限基数の要素の順序対からなる集合は、内部の符号化された単射によってその基数自身へ注入される (`square-law-L`{.Agda})。証明では、順序対を Gödel 順序で並べ、その順序を順序型へ崩壊させ、基数に関する帰納法によって順序型とその基数を比較する。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.GCH.CardinalSquareLaw {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null∧; Ω♯; ⟨_⟩♯; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯
        ; module Connectives; absurd♯ )
open import Base.InternalClassical using ( module Classical )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax
  using ( Formula; var; con; _∈̇_; _≐_; _∧̇_; _∨̇_; ¬̇_; ∃̇_ )
import FOL.Absoluteness
open import V.Hierarchy {ℓ} using ( V♯; _∈_; trunc; 𝒮ᵥ; foundationV; ∈-irrefl; nullPath )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; member; ∈-asFiber; ↪-inj; extract⟪⟫ )
open import V.Constructions {ℓ} Ωr
  using ( ∅; ∅-empty; ω; sucV; ∈sucV→; ∈sucV-inl; self∈sucV )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj )
open import L.Choice.FirstIntersectionStage {ℓ} Ωr using ( ord-suc-inj )
open import L.Constructible {ℓ} Ωr using ( 𝒮ʟ; isL; isL-trans; IsOrd; isSheafL; nullPathL; L≡ )
open import L.Ordinal {ℓ} Ωr using ( mem-ord; suc-ord; ω-ord; #∈ω; ω-mem-ord )
open import L.Ordinal.Stages {ℓ} Ωr using ( ordL )
open import L.Ordinal.Linear {ℓ} Ωr using ( ord-tri )
import L.Ordinal.SquareLaw {ℓ} Ωr as SQ
open import L.WellOrder.Base {ℓ} using ( lt; eq; gt ) renaming ( Tri to TriW )
open import L.Axioms.Basic {ℓ} Ωr using ( ∅ʟ )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Axioms.Numerals {ℓ} Ωr using ( sucʟ; sucʟ-fst )
open import L.Coding.Model {ℓ} Ωr
  using ( prAtL; prAtL-adequate; prʟ; prʟ-fst; svAt; svAt-out; domAt; appC; appC-adequate )
open import L.Coding.Expressions {ℓ} Ωr using ( sucAtL; sucAtL-adequate )
open import L.Coding.Injection {ℓ} Ωr using ( injAt; module Extract; module Small )
open import L.Cardinal {ℓ} Ωr using ( InjCode; InjL; IsCardinalL; _↪_ )
open import L.InjectionComposition {ℓ} Ωr
  using ( inclusion-coded; injl-trans; ω-limit; finite-excl-ω )
open import L.GCH.CardinalRepresentative {ℓ} Ωr using ( cardOf )
open import L.DefinableInjection {ℓ} Ωr using ( DefinableMap; module Inj )
open import L.GCH.OrderType {ℓ} Ωr using ( Holds; module Code )
open import L.InjectionComposition {ℓ} Ωr public using ( module Relation )
```

```agda
open ZFStructure 𝒮ʟ using ( S; isSetS )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ} using ( _∧̃_ )
open Classical (ΩResizing→Resizing Ωr) using ( byCases; extract )
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans using (_⊨ᵐ_)
open AbsL using () renaming ( _⊨ᵐ_ to _⊨_ )
```

```agda
isPropInjL : (x y : S) → isProp (InjL x y)
isPropInjL x y = ∥ Σ[ F ∶ S ] InjCode F x y ∥♯ₚ[ ℓ ] .snd
```

```agda
opaque
  pair≡ : {A : Type ℓ} {B : Type ℓ} {a a' : A} {b b' : B}
        → a ≡ a' → b ≡ b' → (a , b) ≡ (a' , b')
  pair≡ e1 e2 = λ i → e1 i , e2 i

private module Product (K : S) = Relation K K
          ((var (suc zero) ∈̇ con K) ∧̇ (var zero ∈̇ con K))
          (λ x y → (x .fst ∈ K .fst) ∧̃ (y .fst ∈ K .fst))
          (λ x y e h → h) (λ x y e h → h)

prodL : S → S
prodL = Product.rel

InProd : S → V♯ → Type (ℓ-suc ℓ)
InProd K e = ∥ Σ[ a ∶ S ] Σ[ b ∶ S ]
               ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst)
                × (e ≡ pr (a .fst) (b .fst))) ∥♯[ ℓ ]

prodL-in : (K a b : S) → a .fst ∈ᵗ K .fst → b .fst ∈ᵗ K .fst
         → pr (a .fst) (b .fst) ∈ᵗ (prodL K) .fst
prodL-in K a b ma mb = Product.into K a b ma mb (ma , mb)

prodL-out : (K e : S) → e .fst ∈ᵗ (prodL K) .fst → InProd K (e .fst)
prodL-out K e h = map♯ (λ { (a , b , q , ma , mb) → a , b , ma , mb , q }) (Product.out K e h)
```

`-- perf:` `decomp` and `prodL-fst` are sealed extractions, so consumers never meet the glued element.

```agda
opaque
  decomp : (K : S) (e : V♯) → InProd K e
         → Σ[ a ∶ S ] Σ[ b ∶ S ]
             ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst)))
  decomp K e t = a₀ , second .fst , first .snd .fst , second .snd .fst , second .snd .snd
    where
    A : S → hProp (ℓ-suc ℓ)
    A a = (a .fst ∈ K .fst) .fst
        ∧ ∥ Σ[ b ∶ S ] ((b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst))) ∥♯ₚ[ ℓ ]

    nA : (a : S) → isNull ℓ (A a)
    nA a = null∧ ℓ ((a .fst ∈ K .fst) .fst)
      ∥ Σ[ b ∶ S ] ((b .fst ∈ᵗ K .fst) × (e ≡ pr (a .fst) (b .fst))) ∥♯ₚ[ ℓ ]
      ((a .fst ∈ K .fst) .snd) (isNull∥∥♯ _)

    uA : (a a' : S) → ⟨ A a ⟩ → ⟨ A a' ⟩ → a ≡ a'
    uA a a' h h' = rec♯ ((a ≡ a') , isSetS a a') (nullPathL a a')
      (λ s → rec♯ ((a ≡ a') , isSetS a a') (nullPathL a a')
        (λ s' → Σ≡Prop (λ v → (isL v) .snd) (pr-inj (sym (s .snd .snd) ∙ s' .snd .snd) .fst))
        (h' .snd))
      (h .snd)

    first : Σ[ a ∶ S ] ⟨ A a ⟩
    first = extract isSheafL A nA uA
      (map♯ (λ s → s .fst , (s .snd .snd .fst
                            , ∣ s .snd .fst , (s .snd .snd .snd .fst , s .snd .snd .snd .snd) ∣♯)) t)

    a₀ : S
    a₀ = first .fst

    B : S → hProp (ℓ-suc ℓ)
    B b = (b .fst ∈ K .fst) .fst ∧ ((e ≡ pr (a₀ .fst) (b .fst)) , trunc _ _)

    nB : (b : S) → isNull ℓ (B b)
    nB b = null∧ ℓ ((b .fst ∈ K .fst) .fst) ((e ≡ pr (a₀ .fst) (b .fst)) , trunc _ _)
      ((b .fst ∈ K .fst) .snd) (nullPath _ _)

    uB : (b b' : S) → ⟨ B b ⟩ → ⟨ B b' ⟩ → b ≡ b'
    uB b b' h h' = Σ≡Prop (λ v → (isL v) .snd) (pr-inj (sym (h .snd) ∙ h' .snd) .snd)

    second : Σ[ b ∶ S ] ⟨ B b ⟩
    second = extract isSheafL B nB uB (first .snd .snd)

opaque
  prodL-fst : (K e : S) → e .fst ∈ᵗ (prodL K) .fst
            → Σ[ a ∶ ⟪ K .fst ⟫ ] Σ[ b ∶ ⟪ K .fst ⟫ ]
                (e .fst ≡ pr (⟪ K .fst ⟫↪ a) (⟪ K .fst ⟫↪ b))
  prodL-fst K e h = ∈-asFiber {v = K .fst} ma .fst , ∈-asFiber {v = K .fst} mb .fst
    , q ∙ cong₂ pr (sym (∈-asFiber {v = K .fst} ma .snd)) (sym (∈-asFiber {v = K .fst} mb .snd))
    where
    d : Σ[ a ∶ S ] Σ[ b ∶ S ]
          ((a .fst ∈ᵗ K .fst) × (b .fst ∈ᵗ K .fst) × (e .fst ≡ pr (a .fst) (b .fst)))
    d = decomp K (e .fst) (prodL-out K e h)

    ma : d .fst .fst ∈ᵗ K .fst
    ma = d .snd .snd .fst

    mb : d .snd .fst .fst ∈ᵗ K .fst
    mb = d .snd .snd .snd .fst

    q : e .fst ≡ pr (d .fst .fst) (d .snd .fst .fst)
    q = d .snd .snd .snd .snd
```

```agda
MaxIs₀ : S → S → S → Type (ℓ-suc ℓ)
MaxIs₀ m a b =
    ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
  ⊎ ((a .fst ∈ᵗ b .fst → ⊥₀) × (m .fst ≡ a .fst))

MaxIs : S → S → S → Type (ℓ-suc ℓ)
MaxIs m a b = ∥ MaxIs₀ m a b ∥♯[ ℓ ]

OrdIs₀ : S → S → S → S → S → S → Type (ℓ-suc ℓ)
OrdIs₀ m n a b c d =
    (m .fst ∈ᵗ n .fst)
  ⊎ ((m .fst ≡ n .fst)
     × ∥ (a .fst ∈ᵗ c .fst) ⊎ ((a .fst ≡ c .fst) × (b .fst ∈ᵗ d .fst)) ∥♯[ ℓ ])

OrdIs : S → S → S → S → S → S → Type (ℓ-suc ℓ)
OrdIs m n a b c d = ∥ OrdIs₀ m n a b c d ∥♯[ ℓ ]

maxAt : ∀ {k} → Fin k → Fin k → Fin k → Formula S k
maxAt m a b = ((var a ∈̇ var b) ∧̇ (var m ≐ var b))
            ∨̇ ((¬̇ (var a ∈̇ var b)) ∧̇ (var m ≐ var a))

ordAt : ∀ {k} → Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → Formula S k
ordAt m n a b c d =
    (var m ∈̇ var n)
  ∨̇ ((var m ≐ var n)
     ∧̇ ((var a ∈̇ var c) ∨̇ ((var a ≐ var c) ∧̇ (var b ∈̇ var d))))

LtWit : V♯ → V♯ → Type (ℓ-suc ℓ)
LtWit p q = Σ[ a ∶ S ] Σ[ b ∶ S ] Σ[ c ∶ S ] Σ[ d ∶ S ] Σ[ m ∶ S ] Σ[ n ∶ S ]
              ( (p ≡ pr (a .fst) (b .fst)) × (q ≡ pr (c .fst) (d .fst))
              × MaxIs m a b × MaxIs n c d × OrdIs m n a b c d )

LtP : V♯ → V♯ → Ω♯ ℓ
LtP p q = ∥ LtWit p q ∥♯ₚ[ ℓ ] , isNull∥∥♯ _

Lt : V♯ → V♯ → Type (ℓ-suc ℓ)
Lt p q = ⟨ LtP p q ⟩♯

private
  ↑6 : ∀ {k} → Fin k → Fin (suc (suc (suc (suc (suc (suc k))))))
  ↑6 i = suc (suc (suc (suc (suc (suc i)))))
  i0 : ∀ {k} → Fin (suc k)
  i0 = zero
  i1 : ∀ {k} → Fin (suc (suc k))
  i1 = suc zero
  i2 : ∀ {k} → Fin (suc (suc (suc k)))
  i2 = suc (suc zero)
  i3 : ∀ {k} → Fin (suc (suc (suc (suc k))))
  i3 = suc (suc (suc zero))
  i4 : ∀ {k} → Fin (suc (suc (suc (suc (suc k)))))
  i4 = suc (suc (suc (suc zero)))
  i5 : ∀ {k} → Fin (suc (suc (suc (suc (suc (suc k))))))
  i5 = suc (suc (suc (suc (suc zero))))
```

```agda
opaque
  ltAt : ∀ {k} → Fin k → Fin k → Formula S k
  ltAt p q = ∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (∃̇ (
        prAtL (↑6 p) i5 i4
     ∧̇ (prAtL (↑6 q) i3 i2
     ∧̇ (maxAt i1 i5 i4
     ∧̇ (maxAt i0 i3 i2
     ∧̇ ordAt i1 i0 i5 i4 i3 i2)))))))))

  private
    env : ∀ {k} → Vec S k → S → S → S → S → S → S
        → Vec S (suc (suc (suc (suc (suc (suc k))))))
    env γ a b c d m n = n ∷ m ∷ d ∷ c ∷ b ∷ a ∷ γ

    atP : ∀ {k} (p : Fin k) (γ : Vec S k) (a b c d m n : S)
        → ⟨ env γ a b c d m n ⊨ prAtL (↑6 p) i5 i4 ⟩♯
        ≡ ((lookup p γ) .fst ≡ pr (a .fst) (b .fst))
    atP p γ a b c d m n = cong ⟨_⟩♯ (prAtL-adequate (↑6 p) i5 i4 (env γ a b c d m n))

    atQ : ∀ {k} (q : Fin k) (γ : Vec S k) (a b c d m n : S)
        → ⟨ env γ a b c d m n ⊨ prAtL (↑6 q) i3 i2 ⟩♯
        ≡ ((lookup q γ) .fst ≡ pr (c .fst) (d .fst))
    atQ q γ a b c d m n = cong ⟨_⟩♯ (prAtL-adequate (↑6 q) i3 i2 (env γ a b c d m n))

    maxRead : (m a b : S)
            → ∥ ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
              ⊎ ((a .fst ∈ᵗ b .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × (m .fst ≡ a .fst)) ∥♯[ ℓ ]
            → MaxIs m a b
    maxRead m a b = map♯ (λ { (inl h) → inl h
                            ; (inr (n , e)) → inr ((λ k → lower (n k)) , e) })

    maxFill : (m a b : S) → MaxIs m a b
            → ∥ ((a .fst ∈ᵗ b .fst) × (m .fst ≡ b .fst))
              ⊎ ((a .fst ∈ᵗ b .fst → Lift {j = ℓ-suc ℓ} ⊥₀) × (m .fst ≡ a .fst)) ∥♯[ ℓ ]
    maxFill m a b = map♯ (λ { (inl h) → inl h
                            ; (inr (n , e)) → inr ((λ k → lift (n k)) , e) })

  lt-out : ∀ {k} (p q : Fin k) (γ : Vec S k) → ⟨ γ ⊨ ltAt p q ⟩♯
         → Lt ((lookup p γ) .fst) ((lookup q γ) .fst)
  lt-out p q γ = rec♯ G (isNull∥∥♯ _) (λ { (a , ha) → rec♯ G (isNull∥∥♯ _) (λ { (b , hb) →
    rec♯ G (isNull∥∥♯ _) (λ { (c , hc) → rec♯ G (isNull∥∥♯ _) (λ { (d , hd) →
    rec♯ G (isNull∥∥♯ _) (λ { (m , hm) → rec♯ G (isNull∥∥♯ _) (λ { (n , (hp , (hq , (hM , (hN , hO))))) →
      ∣ a , b , c , d , m , n
      , ( transport (atP p γ a b c d m n) hp
        , transport (atQ q γ a b c d m n) hq
        , maxRead m a b hM
        , maxRead n c d hN
        , hO ) ∣♯ }) hm }) hd }) hc }) hb }) ha })
    where
    G : hProp (ℓ-suc ℓ)
    G = LtP ((lookup p γ) .fst) ((lookup q γ) .fst) .fst

  lt-in : ∀ {k} (p q : Fin k) (γ : Vec S k)
        → Lt ((lookup p γ) .fst) ((lookup q γ) .fst) → ⟨ γ ⊨ ltAt p q ⟩♯
  lt-in p q γ = rec♯ ((γ ⊨ ltAt p q) .fst) ((γ ⊨ ltAt p q) .snd)
    (λ { (a , b , c , d , m , n , (ep , eq' , hM , hN , hO)) →
      ∣ a , ∣ b , ∣ c , ∣ d , ∣ m , ∣ n
      , ( transport (sym (atP p γ a b c d m n)) ep
        , ( transport (sym (atQ q γ a b c d m n)) eq'
        , ( maxFill m a b hM
          , ( maxFill n c d hN
            , hO )))) ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ ∣♯ })

private module Godel (P : S) = Relation P P
          ((var (suc zero) ∈̇ con P) ∧̇ ((var zero ∈̇ con P) ∧̇ ltAt (suc zero) zero))
          (λ p q → (p .fst ∈ P .fst) ∧̃ ((q .fst ∈ P .fst) ∧̃ LtP (p .fst) (q .fst)))
          (λ p q e h → h .fst , h .snd .fst , lt-out (suc zero) zero (q ∷ p ∷ e ∷ []) (h .snd .snd))
          (λ p q e h → h .fst , h .snd .fst , lt-in (suc zero) zero (q ∷ p ∷ e ∷ []) (h .snd .snd))

godel : S → S
godel = Godel.rel

godel-in : (P p q : S) → p .fst ∈ᵗ P .fst → q .fst ∈ᵗ P .fst
         → Lt (p .fst) (q .fst) → pr (p .fst) (q .fst) ∈ᵗ (godel P) .fst
godel-in P p q mp mq l = Godel.into P p q mp mq (mp , mq , l)

godel-out : (P p q : S) → pr (p .fst) (q .fst) ∈ᵗ (godel P) .fst
          → (p .fst ∈ᵗ P .fst) × (q .fst ∈ᵗ P .fst) × Lt (p .fst) (q .fst)
godel-out = Godel.pair-out
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Order (κ : S) (oκ : IsOrd (κ .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  K : V♯
  K = κ .fst

  ↑ : ⟪ K ⟫ → V♯
  ↑ = ⟪ K ⟫↪

  upK : ⟪ K ⟫ → S
  upK m = ↑ m , isL-trans {x = K} {y = ↑ m} (member K m) (κ .snd)

  Pair : Type ℓ
  Pair = ⟪ K ⟫ × ⟪ K ⟫

  private module O = SQ.OnOrdinal K oκ

  _≺₁_ : ⟪ K ⟫ → ⟪ K ⟫ → Type (ℓ-suc ℓ)
  _≺₁_ = O._≺₁_

  _≺ₚ_ : Pair → Pair → Type (ℓ-suc ℓ)
  _≺ₚ_ = O._≺_

  maxOrd : ⟪ K ⟫ → ⟪ K ⟫ → ⟪ K ⟫
  maxOrd = O.maxOrd

  ord↑ : (m : ⟪ K ⟫) → IsOrd (↑ m)
  ord↑ m = mem-ord {A = K} oκ (↑ m) (member K m)

  max-out : (a b m : S) (a' b' : ⟪ K ⟫) → a .fst ≡ ↑ a' → b .fst ≡ ↑ b'
          → MaxIs m a b → m .fst ≡ ↑ (maxOrd a' b')
  max-out a b m a' b' ea eb = rec♯ ((m .fst ≡ ↑ (maxOrd a' b')) , trunc _ _) (nullPath _ _) go
    where
    go : MaxIs₀ m a b → m .fst ≡ ↑ (maxOrd a' b')
    go (inl (a∈b , e)) = e ∙ eb ∙ cong ↑ (sym (O.max-lt a' b' (subst2 _∈ᵗ_ ea eb a∈b)))
    go (inr (na , e))  = e ∙ ea ∙ cong ↑ (sym (O.max-nlt a' b'
      (λ h → na (subst2 _∈ᵗ_ (sym ea) (sym eb) h))))

  max-in : (a' b' : ⟪ K ⟫) → MaxIs (upK (maxOrd a' b')) (upK a') (upK b')
  max-in a' b' = byCases ((↑ a' ∈ ↑ b') .fst)
    ∥ MaxIs₀ (upK (maxOrd a' b')) (upK a') (upK b') ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    (λ h → ∣ inl (h , cong ↑ (O.max-lt a' b' h)) ∣♯)
    (λ nh → ∣ inr (nh , cong ↑ (O.max-nlt a' b' nh)) ∣♯)

  code : Pair → V♯
  code p = pr (↑ (p .fst)) (↑ (p .snd))

  lt→≺ : (p q : Pair) → Lt (code p) (code q) → ∥ p ≺ₚ q ∥♯[ ℓ ]
  lt→≺ (a' , b') (c' , d') = rec♯ ∥ (a' , b') ≺ₚ (c' , d') ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) read
    where
    read : LtWit (code (a' , b')) (code (c' , d')) → ∥ (a' , b') ≺ₚ (c' , d') ∥♯[ ℓ ]
    read (a , b , c , d , m , n , (ep , eq' , hM , hN , hO)) =
      rec♯ ∥ (a' , b') ≺ₚ (c' , d') ∥♯ₚ[ ℓ ] (isNull∥∥♯ _) outer hO
      where
      ea : a .fst ≡ ↑ a'
      ea = sym (pr-inj ep .fst)
      eb : b .fst ≡ ↑ b'
      eb = sym (pr-inj ep .snd)
      ec : c .fst ≡ ↑ c'
      ec = sym (pr-inj eq' .fst)
      ed : d .fst ≡ ↑ d'
      ed = sym (pr-inj eq' .snd)
      em : m .fst ≡ ↑ (maxOrd a' b')
      em = max-out a b m a' b' ea eb hM
      en : n .fst ≡ ↑ (maxOrd c' d')
      en = max-out c d n c' d' ec ed hN

      inner : (a .fst ∈ᵗ c .fst) ⊎ ((a .fst ≡ c .fst) × (b .fst ∈ᵗ d .fst))
            → (a' ≺₁ c') ⊎ ((a' ≡ c') × (b' ≺₁ d'))
      inner (inl h)       = inl (subst2 _∈ᵗ_ ea ec h)
      inner (inr (e , h)) =
        inr ( ↪-inj {v = K} (sym ea ∙ e ∙ ec)
            , subst2 _∈ᵗ_ eb ed h )

      outer : OrdIs₀ m n a b c d → ∥ (a' , b') ≺ₚ (c' , d') ∥♯[ ℓ ]
      outer (inl h)       = ∣ inl (subst2 _∈ᵗ_ em en h) ∣♯
      outer (inr (e , h)) = map♯ (λ w → inr (↪-inj {v = K} (sym em ∙ e ∙ en) , inner w)) h

  ≺→lt : (p q : Pair) → p ≺ₚ q → Lt (code p) (code q)
  ≺→lt (a' , b') (c' , d') k =
    ∣ upK a' , upK b' , upK c' , upK d' , upK (maxOrd a' b') , upK (maxOrd c' d')
    , ( refl , refl , max-in a' b' , max-in c' d' , ord k ) ∣♯
    where
    ord : (a' , b') ≺ₚ (c' , d')
        → OrdIs (upK (maxOrd a' b')) (upK (maxOrd c' d')) (upK a') (upK b') (upK c') (upK d')
    ord (inl h)                 = ∣ inl h ∣♯
    ord (inr (e , inl h))       = ∣ inr (cong ↑ e , ∣ inl h ∣♯) ∣♯
    ord (inr (e , inr (f , h))) = ∣ inr (cong ↑ e , ∣ inr (cong ↑ f , h) ∣♯) ∣♯

  private
    ≤→≺ : (x y z : ⟪ K ⟫) → x O.≤₁ y → y ≺₁ z → x ≺₁ z
    ≤→≺ x y z nle h' = rec♯ ((↑ x ∈ ↑ z) .fst) ((↑ x ∈ ↑ z) .snd) go (O.tri₁ x y)
      where
      go : TriW (x ≺₁ y) (x ≡ y) (y ≺₁ x) → x ≺₁ z
      go (lt h) = O.trans₁ x y z h h'
      go (eq e) = subst (_≺₁ z) (sym e) h'
      go (gt h) = ⊥₀-rec (nle h)

    ≤→∈suc : (x y y' : ⟪ K ⟫) → x O.≤₁ y → y ≡ y' → ↑ x ∈ᵗ sucV (↑ y')
    ≤→∈suc x y y' nle e =
      rec♯ ((↑ x ∈ sucV (↑ y')) .fst) ((↑ x ∈ sucV (↑ y')) .snd) go (O.tri₁ x y)
      where
      go : TriW (x ≺₁ y) (x ≡ y) (y ≺₁ x) → ↑ x ∈ᵗ sucV (↑ y')
      go (lt h) = ∈sucV-inl (subst (x ≺₁_) e h)
      go (eq q) = subst (λ w → ↑ w ∈ᵗ sucV (↑ y')) (sym (q ∙ e)) (self∈sucV (↑ y'))
      go (gt h) = ⊥₀-rec (nle h)

  fst∈suc : (r p : Pair) → r ≺ₚ p
          → ↑ (r .fst) ∈ᵗ sucV (↑ (maxOrd (p .fst) (p .snd)))
  fst∈suc (a , b) (c , d) (inl h) =
    ∈sucV-inl (≤→≺ a (maxOrd a b) (maxOrd c d) (O.max-spec a b .fst) h)
  fst∈suc (a , b) (c , d) (inr (e , _)) =
    ≤→∈suc a (maxOrd a b) (maxOrd c d) (O.max-spec a b .fst) e

  snd∈suc : (r p : Pair) → r ≺ₚ p
          → ↑ (r .snd) ∈ᵗ sucV (↑ (maxOrd (p .fst) (p .snd)))
  snd∈suc (a , b) (c , d) (inl h) =
    ∈sucV-inl (≤→≺ b (maxOrd a b) (maxOrd c d) (O.max-spec a b .snd) h)
  snd∈suc (a , b) (c , d) (inr (e , _)) =
    ≤→∈suc b (maxOrd a b) (maxOrd c d) (O.max-spec a b .snd) e
```

</div>
</details>

`-- perf:` `wf`, `≺-trans` and `tri` are sealed: transparent, the well-founded proof was unfolded while solving path endpoints over `C.col`, and `seg` alone ran past 40 s; sealed, the whole module checks in 6.6 s.

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Coll (κ : S) (oκ : IsOrd (κ .fst)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Order κ oκ

  P : S
  P = prodL κ

  R : S
  R = godel P

  Rsub : (y x : S) → Holds R y x → (y .fst ∈ᵗ P .fst) × (x .fst ∈ᵗ P .fst)
  Rsub y x h = godel-out P y x h .fst , godel-out P y x h .snd .fst

  module OT = Code P R Rsub
    using (Dom; Dom≡; isProp≺; toDom; up; up-mem; up-toDom; ↪; _≺_; ≺-in; ≺-out; null≺; module Conjuncts)

  φ : OT.Dom → Pair
  φ m = prodL-fst κ (OT.up m) (OT.up-mem m) .fst
      , prodL-fst κ (OT.up m) (OT.up-mem m) .snd .fst

  φ-eq : (m : OT.Dom) → OT.↪ m ≡ code (φ m)
  φ-eq m = prodL-fst κ (OT.up m) (OT.up-mem m) .snd .snd

  φ-inj : (m n : OT.Dom) → φ m ≡ φ n → m ≡ n
  φ-inj m n e = OT.Dom≡ (φ-eq m ∙ cong code e ∙ sym (φ-eq n))

  ≺-fwd : (m n : OT.Dom) → m OT.≺ n → ∥ φ m ≺ₚ φ n ∥♯[ ℓ ]
  ≺-fwd m n k = lt→≺ (φ m) (φ n)
    (subst2 Lt (φ-eq m) (φ-eq n) (godel-out P (OT.up m) (OT.up n) (OT.≺-out m n k) .snd .snd))

  ≺-bwd : (m n : OT.Dom) → φ m ≺ₚ φ n → m OT.≺ n
  ≺-bwd m n k = OT.≺-in m n
    (godel-in P (OT.up m) (OT.up n) (OT.up-mem m) (OT.up-mem n)
      (subst2 Lt (sym (φ-eq m)) (sym (φ-eq n)) (≺→lt (φ m) (φ n) k)))

  bwd♯ : (m n : OT.Dom) → ∥ φ m ≺ₚ φ n ∥♯[ ℓ ] → m OT.≺ n
  bwd♯ m n t = OT.≺-in m n
    (rec♯ ((pr (OT.↪ m) (OT.↪ n) ∈ R .fst) .fst) ((pr (OT.↪ m) (OT.↪ n) ∈ R .fst) .snd)
      (λ k → OT.≺-out m n (≺-bwd m n k)) t)

  private module WD = Sheafified OT._≺_ ℓ

  opaque
    wf : WD.WellFounded♯
    wf m = Sheafified.induction _≺ₚ_ ℓ (SQ.wf≺ K oκ) Z nZ step (φ m) m refl
      where
      Z : Pair → hProp (ℓ-suc ℓ)
      Z t = ((n : OT.Dom) → φ n ≡ t → WD.Acc♯ n) , isPropΠ λ _ → isPropΠ λ _ → WD.isPropAcc♯

      nZ : (t : Pair) → isNull ℓ (Z t)
      nZ t P' d g n e = WD.isNullAcc♯ n P' d λ p → g p n e

      step : (t : Pair) → ((s : Pair) → s ≺ₚ t → ⟨ Z s ⟩) → ⟨ Z t ⟩
      step t ih n e = WD.acc λ n' k → rec♯ (WD.Acc♯ n' , WD.isPropAcc♯) (WD.isNullAcc♯ n')
        (λ k' → ih (φ n') (subst (φ n' ≺ₚ_) e k') n' refl) (≺-fwd n' n k)

  opaque
    ≺-trans : {a b c : OT.Dom} → a OT.≺ b → b OT.≺ c → a OT.≺ c
    ≺-trans {a} {b} {c} k k' = bwd♯ a c
      (rec♯ ∥ φ a ≺ₚ φ c ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
        (λ x → map♯ (λ y → SQ.trans≺ K oκ (φ a) (φ b) (φ c) x y) (≺-fwd b c k'))
        (≺-fwd a b k))

    tri : (a b : OT.Dom) → ∥ (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a)) ∥♯[ ℓ ]
    tri a b = map♯ go (SQ.tri≺ K oκ (φ a) (φ b))
      where
      go : TriW (φ a ≺ₚ φ b) (φ a ≡ φ b) (φ b ≺ₚ φ a)
         → (a OT.≺ b) ⊎ ((a ≡ b) ⊎ (b OT.≺ a))
      go (lt h) = inl (≺-bwd a b h)
      go (eq e) = inr (inl (φ-inj a b e))
      go (gt h) = inr (inr (≺-bwd b a h))

  module C = OT.Conjuncts wf ≺-trans
    using (module Inj; col; col-ord; col-out; colTable; colTable-in; colTable-pair; colʟ; otL; otL-out)
  module I = C.Inj tri using (code; col-inj; module Inverse)

  injL-ot : InjL P C.otL
  injL-ot = ∣ C.colTable , I.code ∣♯
```

</div>
</details>

```agda
incl : (a b : V♯) → ((z : V♯) → z ∈ᵗ a → z ∈ᵗ b) → ⟪ a ⟫ ↪ ⟪ b ⟫
incl a b sub = ι , ι-inj
  where
  ι : ⟪ a ⟫ → ⟪ b ⟫
  ι m = ∈-asFiber {v = b} (sub (⟪ a ⟫↪ m) (member a m)) .fst

  ι-inj : (m n : ⟪ a ⟫) → ι m ≡ ι n → m ≡ n
  ι-inj m n e = ↪-inj {v = a}
    (sym (∈-asFiber {v = b} (sub (⟪ a ⟫↪ m) (member a m)) .snd)
     ∙ cong ⟪ b ⟫↪ e
     ∙ ∈-asFiber {v = b} (sub (⟪ a ⟫↪ n) (member a n)) .snd)

opaque
  coded→ambient : (a b : S) → Σ[ F ∶ S ] InjCode F a b → ⟪ a .fst ⟫ ↪ ⟪ b .fst ⟫
  coded→ambient a b (F , sv , dm , ij , ran) = Sm.small , Sm.small-inj
    where module Sm = Small F a b sv dm ij ran

ω⊆ : (a : V♯) → IsOrd a → (a ∈ᵗ ω → ⊥₀)
   → (z : V♯) → z ∈ᵗ ω → z ∈ᵗ a
ω⊆ a oa a∉ω z z∈ω = rec♯ ((z ∈ a) .fst) ((z ∈ a) .snd) go (ord-tri a oa ω ω-ord)
  where
  go : (a ∈ᵗ ω) ⊎ ((a ≡ ω) ⊎ (ω ∈ᵗ a)) → z ∈ᵗ a
  go (inl h)         = ⊥₀-rec (a∉ω h)
  go (inr (inl e))   = subst (z ∈ᵗ_) (sym e) z∈ω
  go (inr (inr ω∈a)) = oa .fst z∈ω ω∈a

no-fin : (a b : S) → IsOrd (a .fst) → (a .fst ∈ᵗ ω → ⊥₀)
       → IsOrd (b .fst) → b .fst ∈ᵗ ω → InjL a b → ⊥₀
no-fin a b oa a∉ω ob b∈ω = absurd♯ (λ c →
  finite-excl-ω (b .fst) ob b∈ω (λ x → h c x , h c x)
    (λ x y e → ι .snd x y
       (coded→ambient a b c .snd (ι .fst x) (ι .fst y) (cong (λ p → p .fst) e))))
  where
  ι : ⟪ ω ⟫ ↪ ⟪ a .fst ⟫
  ι = incl ω (a .fst) (ω⊆ (a .fst) oa a∉ω)

  h : Σ[ F ∶ S ] InjCode F a b → ⟪ ω ⟫ → ⟪ b .fst ⟫
  h c x = coded→ambient a b c .fst (ι .fst x)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module ProdMap (a b F : S)
               (sv : ⟨ (F ∷ a ∷ []) ⊨ svAt zero ⟩♯)
               (dm : ⟨ (F ∷ a ∷ []) ⊨ domAt zero (suc zero) ⟩♯)
               (ij : ⟨ (F ∷ a ∷ []) ⊨ injAt zero ⟩♯)
               (ran : (x y : S) → pr (x .fst) (y .fst) ∈ᵗ F .fst
                    → y .fst ∈ᵗ b .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
  module E = Extract F a sv dm using (toFun; toFun-graph; toFun-inj)

  Mem : S → Type (ℓ-suc ℓ)
  Mem p = p .fst ∈ᵗ (prodL a) .fst

  Comp : S → Type (ℓ-suc ℓ)
  Comp p = Σ[ x ∶ S ] Σ[ y ∶ S ]
             ((x .fst ∈ᵗ a .fst) × (y .fst ∈ᵗ a .fst) × (p .fst ≡ pr (x .fst) (y .fst)))

  comp : (p : S) → Mem p → Comp p
  comp p mp = decomp a (p .fst) (prodL-out a p mp)

  opaque
    val : (x : S) → x .fst ∈ᵗ a .fst → S
    val x mx = E.toFun (x , mx)

    val-graph : (x : S) (mx : x .fst ∈ᵗ a .fst)
              → pr (x .fst) ((val x mx) .fst) ∈ᵗ F .fst
    val-graph x mx = E.toFun-graph (x , mx)

    val-inj : (x : S) (mx : x .fst ∈ᵗ a .fst) (x' : S) (mx' : x' .fst ∈ᵗ a .fst)
            → (val x mx) .fst ≡ (val x' mx') .fst → x .fst ≡ x' .fst
    val-inj x mx x' mx' = E.toFun-inj ij (x , mx) (x' , mx')

  fn : (p : S) → Mem p → S
  fn p mp = prʟ (val (comp p mp .fst) (comp p mp .snd .snd .fst))
                (val (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst))

  into : (p : S) (mp : Mem p) → (fn p mp) .fst ∈ᵗ (prodL b) .fst
  into p mp =
    subst (_∈ᵗ (prodL b) .fst) (sym (prʟ-fst (val x mx) (val y my)))
      (prodL-in b (val x mx) (val y my)
        (ran x (val x mx) (val-graph x mx)) (ran y (val y my) (val-graph y my)))
    where
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst

  Chain : S → S → S → S → S → S → Type (ℓ-suc ℓ)
  Chain q p x y x' y' =
      (p .fst ≡ pr (x .fst) (y .fst)) × (q .fst ≡ pr (x' .fst) (y' .fst))
    × (pr (x .fst) (x' .fst) ∈ᵗ F .fst) × (pr (y .fst) (y' .fst) ∈ᵗ F .fst)

  opaque
    mapFo : Formula S 2
    mapFo = ∃̇ (∃̇ (∃̇ (∃̇ (
          prAtL i5 i3 i2
       ∧̇ (prAtL i4 i1 i0
       ∧̇ (appC F i3 i1
       ∧̇ appC F i2 i0))))))

    private
      env₄ : S → S → S → S → S → S → Vec S 6
      env₄ q p x y x' y' = y' ∷ x' ∷ y ∷ x ∷ q ∷ p ∷ []

      at1 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨ prAtL i5 i3 i2 ⟩♯ ≡ (p .fst ≡ pr (x .fst) (y .fst))
      at1 q p x y x' y' = cong ⟨_⟩♯ (prAtL-adequate i5 i3 i2 (env₄ q p x y x' y'))

      at2 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨ prAtL i4 i1 i0 ⟩♯ ≡ (q .fst ≡ pr (x' .fst) (y' .fst))
      at2 q p x y x' y' = cong ⟨_⟩♯ (prAtL-adequate i4 i1 i0 (env₄ q p x y x' y'))

      at3 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨ appC F i3 i1 ⟩♯ ≡ (pr (x .fst) (x' .fst) ∈ᵗ F .fst)
      at3 q p x y x' y' = cong ⟨_⟩♯ (appC-adequate F i3 i1 (env₄ q p x y x' y'))

      at4 : (q p x y x' y' : S)
          → ⟨ env₄ q p x y x' y' ⊨ appC F i2 i0 ⟩♯ ≡ (pr (y .fst) (y' .fst) ∈ᵗ F .fst)
      at4 q p x y x' y' = cong ⟨_⟩♯ (appC-adequate F i2 i0 (env₄ q p x y x' y'))

    mapFo-out : (q p : S) → ⟨ (q ∷ p ∷ []) ⊨ mapFo ⟩♯
              → ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] Σ[ x' ∶ S ] Σ[ y' ∶ S ] Chain q p x y x' y' ∥♯[ ℓ ]
    mapFo-out q p = rec♯ G (isNull∥∥♯ _) (λ { (x , hx) → rec♯ G (isNull∥∥♯ _) (λ { (y , hy) →
      rec♯ G (isNull∥∥♯ _) (λ { (x' , hx') → map♯ (λ { (y' , (h1 , (h2 , (h3 , h4)))) →
        x , y , x' , y'
        , ( transport (at1 q p x y x' y') h1 , transport (at2 q p x y x' y') h2
          , transport (at3 q p x y x' y') h3 , transport (at4 q p x y x' y') h4 ) })
        hx' }) hy }) hx })
      where
      G : hProp (ℓ-suc ℓ)
      G = ∥ Σ[ x ∶ S ] Σ[ y ∶ S ] Σ[ x' ∶ S ] Σ[ y' ∶ S ] Chain q p x y x' y' ∥♯ₚ[ ℓ ]

    mapFo-in : (q p x y x' y' : S) → Chain q p x y x' y' → ⟨ (q ∷ p ∷ []) ⊨ mapFo ⟩♯
    mapFo-in q p x y x' y' (h1 , h2 , h3 , h4) =
      ∣ x , ∣ y , ∣ x' , ∣ y'
      , ( transport (sym (at1 q p x y x' y')) h1
        , ( transport (sym (at2 q p x y x' y')) h2
        , ( transport (sym (at3 q p x y x' y')) h3
          , transport (sym (at4 q p x y x' y')) h4 ))) ∣♯ ∣♯ ∣♯ ∣♯

  only : (p : S) (mp : Mem p) (q : S) → ⟨ (q ∷ p ∷ []) ⊨ mapFo ⟩♯ → q ≡ fn p mp
  only p mp q h = rec♯ ((q ≡ fn p mp) , isSetS q (fn p mp)) (nullPathL q (fn p mp))
    step (mapFo-out q p h)
    where
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst
    e = comp p mp .snd .snd .snd .snd

    step : Σ[ x₁ ∶ S ] Σ[ y₁ ∶ S ] Σ[ x₁' ∶ S ] Σ[ y₁' ∶ S ] Chain q p x₁ y₁ x₁' y₁'
         → q ≡ fn p mp
    step (x₁ , y₁ , x₁' , y₁' , (e₁ , e₂ , h3 , h4)) =
      Σ≡Prop (λ v → (isL v) .snd)
        (e₂ ∙ cong₂ pr ex ey ∙ sym (prʟ-fst (val x mx) (val y my)))
      where
      x₁≡x : x₁ .fst ≡ x .fst
      x₁≡x = pr-inj (sym e₁ ∙ e) .fst
      y₁≡y : y₁ .fst ≡ y .fst
      y₁≡y = pr-inj (sym e₁ ∙ e) .snd
      ex : x₁' .fst ≡ (val x mx) .fst
      ex = svAt-out zero (F ∷ a ∷ []) sv x x₁' (val x mx)
             (subst (λ w → pr w (x₁' .fst) ∈ᵗ F .fst) x₁≡x h3) (val-graph x mx)
      ey : y₁' .fst ≡ (val y my) .fst
      ey = svAt-out zero (F ∷ a ∷ []) sv y y₁' (val y my)
             (subst (λ w → pr w (y₁' .fst) ∈ᵗ F .fst) y₁≡y h4) (val-graph y my)

  M : DefinableMap
  M = record
    { dom = prodL a ; cod = prodL b ; fn = fn ; into = into ; graph = mapFo
    ; defines = λ p mp →
        mapFo-in (fn p mp) p (comp p mp .fst) (comp p mp .snd .fst)
          (val (comp p mp .fst) (comp p mp .snd .snd .fst))
          (val (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst))
          ( comp p mp .snd .snd .snd .snd
          , prʟ-fst _ _
          , val-graph (comp p mp .fst) (comp p mp .snd .snd .fst)
          , val-graph (comp p mp .snd .fst) (comp p mp .snd .snd .snd .fst) )
    ; only = only }

  inj : (p : S) (mp : Mem p) (p' : S) (mp' : Mem p')
      → (fn p mp) .fst ≡ (fn p' mp') .fst → p .fst ≡ p' .fst
  inj p mp p' mp' e = e₀ ∙ cong₂ pr ex ey ∙ sym e₀'
    where
    x = comp p mp .fst
    y = comp p mp .snd .fst
    mx = comp p mp .snd .snd .fst
    my = comp p mp .snd .snd .snd .fst
    e₀ = comp p mp .snd .snd .snd .snd
    x' = comp p' mp' .fst
    y' = comp p' mp' .snd .fst
    mx' = comp p' mp' .snd .snd .fst
    my' = comp p' mp' .snd .snd .snd .fst
    e₀' = comp p' mp' .snd .snd .snd .snd
    q : ((val x mx) .fst ≡ (val x' mx') .fst) × ((val y my) .fst ≡ (val y' my') .fst)
    q = pr-inj (sym (prʟ-fst (val x mx) (val y my)) ∙ e ∙ prʟ-fst (val x' mx') (val y' my'))
    ex : x .fst ≡ x' .fst
    ex = val-inj x mx x' mx' (q .fst)
    ey : y .fst ≡ y' .fst
    ey = val-inj y my y' my' (q .snd)

  injL : InjL (prodL a) (prodL b)
  injL = Inj.injL M inj
```

</div>
</details>

```agda
prod-inj : (a b : S) → InjL a b → InjL (prodL a) (prodL b)
prod-inj a b = rec♯ ∥ Σ[ F ∶ S ] InjCode F (prodL a) (prodL b) ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
  (λ { (F , sv , dm , ij , ran) → ProdMap.injL a b F sv dm ij ran })
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Shift (mL : S) (om : IsOrd (mL .fst)) (m∉ω : mL .fst ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    m : V♯
    m = mL .fst

    D : S
    D = sucʟ mL

    ω⊆m : (z : V♯) → z ∈ᵗ ω → z ∈ᵗ m
    ω⊆m = ω⊆ m om m∉ω

    Mem : S → Type (ℓ-suc ℓ)
    Mem x = x .fst ∈ᵗ D .fst

    not-both : (x : S) → x .fst ∈ᵗ m → x .fst ≡ m → ⊥₀
    not-both x k q = ∈-irrefl m (subst (_∈ᵗ m) q k)

    ω-fin : (x : S) → x .fst ∈ᵗ ω → x .fst ≡ m → ⊥₀
    ω-fin x k q = m∉ω (subst (_∈ᵗ ω) q k)

    suc≢∅ : (a : V♯) → sucV a ≡ ∅ → ⊥₀
    suc≢∅ a e = ∅-empty a (subst (a ∈ᵗ_) e (self∈sucV a))

    Wit₀ : (y x : S) → Type (ℓ-suc ℓ)
    Wit₀ y x = ((x .fst ∈ᵗ ω) × (y .fst ≡ sucV (x .fst)))
             ⊎ ( ((x .fst ∈ᵗ ω → ⊥₀) × (x .fst ∈ᵗ m) × (y .fst ≡ x .fst))
               ⊎ ((x .fst ≡ m) × (y .fst ≡ ∅)) )

  opaque
    graph : Formula S 2
    graph = ((var (suc zero) ∈̇ con ωʟ) ∧̇ sucAtL (suc zero) zero)
          ∨̇ ( ( (¬̇ (var (suc zero) ∈̇ con ωʟ))
              ∧̇ ((var (suc zero) ∈̇ con mL) ∧̇ (var zero ≐ var (suc zero))) )
            ∨̇ ((var (suc zero) ≐ con mL) ∧̇ (var zero ≐ con ∅ʟ)) )

    private
      sa : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨ sucAtL (suc zero) zero ⟩♯ ≡ (y .fst ≡ sucV (x .fst))
      sa y x = cong ⟨_⟩♯ (sucAtL-adequate (suc zero) zero (y ∷ x ∷ []))

    graph-out : (y x : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → ∥ Wit₀ y x ∥♯[ ℓ ]
    graph-out y x = rec♯ ∥ Wit₀ y x ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (λ { (inl (k , e)) → ∣ inl (k , transport (sa y x) e) ∣♯
         ; (inr h) → map♯ (λ { (inl (n , (k , e))) →
                                  inr (inl ((λ hx → lower (n hx)) , k , e))
                              ; (inr (q , e)) → inr (inr (q , e)) }) h })

    in-fin : (y x : S) → x .fst ∈ᵗ ω → y .fst ≡ sucV (x .fst) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
    in-fin y x k e = ∣ inl (k , transport (sym (sa y x)) e) ∣♯

    in-mid : (y x : S) → (x .fst ∈ᵗ ω → ⊥₀) → x .fst ∈ᵗ m → y .fst ≡ x .fst
           → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
    in-mid y x n k e = ∣ inr ∣ inl ((λ hx → lift (n hx)) , (k , e)) ∣♯ ∣♯

    in-top : (y x : S) → x .fst ≡ m → y .fst ≡ ∅ → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯
    in-top y x q e = ∣ inr ∣ inr (q , e) ∣♯ ∣♯

  private
    Sat : S → S → hProp (ℓ-suc ℓ)
    Sat x y = ((y ∷ x ∷ []) ⊨ graph) .fst

    uniq : (x y y' : S) → ⟨ Sat x y ⟩ → ⟨ Sat x y' ⟩ → y ≡ y'
    uniq x y y' h h' = rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y')
      (λ w → rec♯ ((y ≡ y') , isSetS y y') (nullPathL y y') (go w) (graph-out y' x h'))
      (graph-out y x h)
      where
      go : Wit₀ y x → Wit₀ y' x → y ≡ y'
      go (inl (_ , e))           (inl (_ , e'))           = L≡ (e ∙ sym e')
      go (inl (k , _))           (inr (inl (n , _ , _)))  = ⊥₀-rec (n k)
      go (inl (k , _))           (inr (inr (q , _)))      = ⊥₀-rec (ω-fin x k q)
      go (inr (inl (n , _ , _))) (inl (k , _))            = ⊥₀-rec (n k)
      go (inr (inl (_ , _ , e))) (inr (inl (_ , _ , e'))) = L≡ (e ∙ sym e')
      go (inr (inl (_ , k , _))) (inr (inr (q , _)))      = ⊥₀-rec (not-both x k q)
      go (inr (inr (q , _)))     (inl (k , _))            = ⊥₀-rec (ω-fin x k q)
      go (inr (inr (q , _)))     (inr (inl (_ , k , _)))  = ⊥₀-rec (not-both x k q)
      go (inr (inr (_ , e)))     (inr (inr (_ , e')))     = L≡ (e ∙ sym e')

    exists : (x : S) → Mem x → ∥ Σ[ y ∶ S ] ⟨ Sat x y ⟩ ∥♯[ ℓ ]
    exists x h = byCases ((x .fst ∈ ω) .fst) ∥ Σ[ y ∶ S ] ⟨ Sat x y ⟩ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
      (λ k → ∣ sucʟ x , in-fin (sucʟ x) x k (sucʟ-fst x) ∣♯)
      (λ n → map♯ (⊎-rec (λ k → x , in-mid x x n k refl) (λ q → ∅ʟ , in-top ∅ʟ x q refl))
         (∈sucV→ (subst (x .fst ∈ᵗ_) (sucʟ-fst mL) h)))

  opaque
    choose : (x : S) → Mem x → Σ[ y ∶ S ] ⟨ Sat x y ⟩
    choose x h = extract isSheafL (Sat x) (λ y → ((y ∷ x ∷ []) ⊨ graph) .snd) (uniq x) (exists x h)

  private
    fn : (x : S) → Mem x → S
    fn x h = choose x h .fst

    defines : (x : S) (h : Mem x) → ⟨ (fn x h ∷ x ∷ []) ⊨ graph ⟩♯
    defines x h = choose x h .snd

    only : (x : S) (h : Mem x) (y : S) → ⟨ (y ∷ x ∷ []) ⊨ graph ⟩♯ → y ≡ fn x h
    only x h y hy = uniq x y (fn x h) hy (defines x h)

    into : (x : S) (h : Mem x) → (fn x h) .fst ∈ᵗ m
    into x h = rec♯ ((fn x h .fst ∈ m) .fst) ((fn x h .fst ∈ m) .snd) go
      (graph-out (fn x h) x (defines x h))
      where
      go : Wit₀ (fn x h) x → (fn x h) .fst ∈ᵗ m
      go (inl (k , e))           = subst (_∈ᵗ m) (sym e) (ω⊆m (sucV (x .fst)) (ω-limit (x .fst) k))
      go (inr (inl (_ , k , e))) = subst (_∈ᵗ m) (sym e) k
      go (inr (inr (_ , e)))     = subst (_∈ᵗ m) (sym e) (ω⊆m ∅ (#∈ω zero))

    M : DefinableMap
    M = record
      { dom = D ; cod = mL ; fn = fn ; into = into
      ; graph = graph ; defines = defines ; only = only }

    inj : (x : S) (h : Mem x) (x' : S) (h' : Mem x')
        → (fn x h) .fst ≡ (fn x' h') .fst → x .fst ≡ x' .fst
    inj x h x' h' e = rec♯ ((x .fst ≡ x' .fst) , trunc _ _) (nullPath _ _)
      (λ w → rec♯ ((x .fst ≡ x' .fst) , trunc _ _) (nullPath _ _) (go w)
        (graph-out (fn x' h') x' (defines x' h')))
      (graph-out (fn x h) x (defines x h))
      where
      y y' : S
      y = fn x h
      y' = fn x' h'

      go : Wit₀ y x → Wit₀ y' x' → x .fst ≡ x' .fst
      go (inl (k , ey)) (inl (_ , ey')) =
        ord-suc-inj (x .fst) (x' .fst) (mem-ord {A = ω} ω-ord (x .fst) k) (sym ey ∙ e ∙ ey')
      go (inl (k , ey)) (inr (inl (n' , _ , ey'))) =
        ⊥₀-rec (n' (subst (_∈ᵗ ω) (sym ey ∙ e ∙ ey') (ω-limit (x .fst) k)))
      go (inl (_ , ey)) (inr (inr (_ , ey'))) =
        ⊥₀-rec (suc≢∅ (x .fst) (sym ey ∙ e ∙ ey'))
      go (inr (inl (n , _ , ey))) (inl (k' , ey')) =
        ⊥₀-rec (n (subst (_∈ᵗ ω) (sym ey' ∙ sym e ∙ ey) (ω-limit (x' .fst) k')))
      go (inr (inl (_ , _ , ey))) (inr (inl (_ , _ , ey'))) = sym ey ∙ e ∙ ey'
      go (inr (inl (n , _ , ey))) (inr (inr (_ , ey'))) =
        ⊥₀-rec (n (subst (_∈ᵗ ω) (sym ey' ∙ sym e ∙ ey) (#∈ω zero)))
      go (inr (inr (_ , ey))) (inl (_ , ey')) =
        ⊥₀-rec (suc≢∅ (x' .fst) (sym ey' ∙ sym e ∙ ey))
      go (inr (inr (_ , ey))) (inr (inl (n' , _ , ey'))) =
        ⊥₀-rec (n' (subst (_∈ᵗ ω) (sym ey ∙ e ∙ ey') (#∈ω zero)))
      go (inr (inr (q , _))) (inr (inr (q' , _))) = q ∙ sym q'

  injL : InjL (sucʟ mL) mL
  injL = Inj.injL M inj
```

</div>
</details>

```agda
opaque
  fiber-inj : (g : V♯) {x y : V♯} (mx : x ∈ᵗ g) (my : y ∈ᵗ g)
            → ∈-asFiber {v = g} mx .fst ≡ ∈-asFiber {v = g} my .fst → x ≡ y
  fiber-inj g mx my e = sym (∈-asFiber {v = g} mx .snd) ∙ cong ⟪ g ⟫↪ e ∙ ∈-asFiber {v = g} my .snd

Goal : V♯ → Type (ℓ-suc ℓ)
Goal a = (la : ⟨ isL a ⟩) → IsOrd a → IsCardinalL (a , la)
       → (a ∈ᵗ ω → ⊥₀) → InjL (prodL (a , la)) (a , la)
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Step (a : V♯) (ih : (a' : V♯) → a' ∈ᵗ a → Goal a')
            (la : ⟨ isL a ⟩) (oa : IsOrd a) (carda : IsCardinalL (a , la))
            (a∉ω : a ∈ᵗ ω → ⊥₀) where
```
</summary>
<div class="submodule-fold-content">

```agda
  κ : S
  κ = a , la

  open Order κ oa
  open Coll κ oa

  ω⊆a : (z : V♯) → z ∈ᵗ ω → z ∈ᵗ a
  ω⊆a = ω⊆ a oa a∉ω

  suc∈ : (m : V♯) → m ∈ᵗ a → sucV m ∈ᵗ a
  suc∈ m m∈a = rec♯ ((sucV m ∈ a) .fst) ((sucV m ∈ a) .snd) go
    (ord-tri (sucV m) (suc-ord om) a oa)
    where
    om : IsOrd m
    om = mem-ord {A = a} oa m m∈a

    mL : S
    mL = ordL m om

    go : (sucV m ∈ᵗ a) ⊎ ((sucV m ≡ a) ⊎ (a ∈ᵗ sucV m)) → sucV m ∈ᵗ a
    go (inl h) = h
    go (inr (inl e)) = ⊥₀-rec (absurd♯ fin (ord-tri m om ω ω-ord))
      where
      fin : (m ∈ᵗ ω) ⊎ ((m ≡ ω) ⊎ (ω ∈ᵗ m)) → ⊥₀
      fin (inl m∈ω) = a∉ω (subst (_∈ᵗ ω) e (ω-limit m m∈ω))
      fin (inr r) =
        carda mL m∈a (subst (λ w → InjL w mL) sucL≡κ (Shift.injL mL om m∉ω))
        where
        m∉ω : m ∈ᵗ ω → ⊥₀
        m∉ω h = rr r
          where
          rr : (m ≡ ω) ⊎ (ω ∈ᵗ m) → ⊥₀
          rr (inl e')  = ∈-irrefl ω (subst (_∈ᵗ ω) e' h)
          rr (inr ω∈m) = ∈-irrefl ω (ω-ord .fst ω∈m h)

        sucL≡κ : sucʟ mL ≡ κ
        sucL≡κ = Σ≡Prop (λ v → (isL v) .snd) (sucʟ-fst mL ∙ e)
    go (inr (inr h)) = ⊥₀-rec (absurd♯
      (⊎-rec (λ a∈m → ∈-irrefl a (oa .fst a∈m m∈a))
             (λ a≡m → ∈-irrefl m (subst (m ∈ᵗ_) a≡m m∈a)))
      (∈sucV→ h))

  prod-into : (γ : S) → IsOrd (γ .fst) → γ .fst ∈ᵗ a
            → (γ .fst ∈ᵗ ω → ⊥₀) → InjL (prodL γ) γ
  prod-into γ oγ γ∈a γ∉ω = rec♯ ∥ Σ[ F ∶ S ] InjCode F (prodL γ) γ ∥♯ₚ[ ℓ ] (isNull∥∥♯ _)
    build (cardOf γ oγ)
    where
    build : Σ[ μ ∶ S ]
              ( IsOrd (μ .fst) × IsCardinalL μ
              × ((z : V♯) → z ∈ᵗ μ .fst → z ∈ᵗ γ .fst)
              × InjL γ μ × InjL μ γ )
          → InjL (prodL γ) γ
    build (μ , oμ , cardμ , μ⊆γ , γ↪μ , μ↪γ) =
      injl-trans (prodL γ) (prodL μ) γ (prod-inj γ μ γ↪μ)
        (injl-trans (prodL μ) μ γ (ih (μ .fst) μ∈a (μ .snd) oμ cardμ μ∉ω) μ↪γ)
      where
      μ∈a : μ .fst ∈ᵗ a
      μ∈a = rec♯ ((μ .fst ∈ a) .fst) ((μ .fst ∈ a) .snd) go (ord-tri (μ .fst) oμ (γ .fst) oγ)
        where
        go : (μ .fst ∈ᵗ γ .fst) ⊎ ((μ .fst ≡ γ .fst) ⊎ (γ .fst ∈ᵗ μ .fst)) → μ .fst ∈ᵗ a
        go (inl h)       = oa .fst h γ∈a
        go (inr (inl e)) = subst (_∈ᵗ a) (sym e) γ∈a
        go (inr (inr h)) = ⊥₀-rec (∈-irrefl (γ .fst) (μ⊆γ (γ .fst) h))

      μ∉ω : μ .fst ∈ᵗ ω → ⊥₀
      μ∉ω h = no-fin γ μ oγ γ∉ω oμ h γ↪μ

  Seg : OT.Dom → V♯ → Type (ℓ-suc ℓ)
  Seg p b = Σ[ r ∶ OT.Dom ] ((r OT.≺ p) × (C.col r ≡ b))

  seg : (p : OT.Dom) (b : V♯) → b ∈ᵗ C.col p → Seg p b
  seg p b h = extract⟪⟫ (P .fst) Φ nΦ uΦ (C.col-out p b h)
    where
    Below : OT.Dom → hProp ℓ
    Below r = (r OT.≺ p) , OT.isProp≺ r p

    Hits : OT.Dom → hProp (ℓ-suc ℓ)
    Hits r = (C.col r ≡ b) , trunc (C.col r) b

    Φ : OT.Dom → hProp (ℓ-suc ℓ)
    Φ r = Below r ∧ Hits r

    nΦ : (r : OT.Dom) → isNull ℓ (Φ r)
    nΦ r = null∧ ℓ (Below r) (Hits r) (OT.null≺ r p) (nullPath (C.col r) b)

    uΦ : (r r' : OT.Dom) → ⟨ Φ r ⟩ → ⟨ Φ r' ⟩ → r ≡ r'
    uΦ r r' u u' = I.col-inj r r' (u .snd ∙ sym (u' .snd))

  mx : OT.Dom → ⟪ K ⟫
  mx p = maxOrd (φ p .fst) (φ p .snd)

  mV : OT.Dom → V♯
  mV p = ↑ (mx p)

  opaque
    seg-fst : (p r : OT.Dom) → r OT.≺ p → ↑ (φ r .fst) ∈ᵗ sucV (mV p)
    seg-fst p r k = rec♯ ((↑ (φ r .fst) ∈ sucV (mV p)) .fst) ((↑ (φ r .fst) ∈ sucV (mV p)) .snd)
      (fst∈suc (φ r) (φ p)) (≺-fwd r p k)

    seg-snd : (p r : OT.Dom) → r OT.≺ p → ↑ (φ r .snd) ∈ᵗ sucV (mV p)
    seg-snd p r k = rec♯ ((↑ (φ r .snd) ∈ sucV (mV p)) .fst) ((↑ (φ r .snd) ∈ sucV (mV p)) .snd)
      (snd∈suc (φ r) (φ p)) (≺-fwd r p k)

  gfin : OT.Dom → V♯
  gfin p = sucV (mV p)

  opaque
    h : (p r : OT.Dom) (k : r OT.≺ p) → ⟪ gfin p ⟫ × ⟪ gfin p ⟫
    h p r k = ∈-asFiber {v = gfin p} (seg-fst p r k) .fst , ∈-asFiber {v = gfin p} (seg-snd p r k) .fst

    h-fst : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k'
          → ∈-asFiber {v = gfin p} (seg-fst p r k) .fst ≡ ∈-asFiber {v = gfin p} (seg-fst p r' k') .fst
    h-fst p r r' k k' e = cong (λ p → p .fst) e

    h-snd : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k'
          → ∈-asFiber {v = gfin p} (seg-snd p r k) .fst ≡ ∈-asFiber {v = gfin p} (seg-snd p r' k') .fst
    h-snd p r r' k k' e = cong (λ p → p .snd) e

  step-e1 : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k' → φ r .fst ≡ φ r' .fst
  step-e1 p r r' k k' e =
    ↪-inj {v = K} (fiber-inj (gfin p) (seg-fst p r k) (seg-fst p r' k') (h-fst p r r' k k' e))

  step-e2 : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
          → h p r k ≡ h p r' k' → φ r .snd ≡ φ r' .snd
  step-e2 p r r' k k' e =
    ↪-inj {v = K} (fiber-inj (gfin p) (seg-snd p r k) (seg-snd p r' k') (h-snd p r r' k k' e))

  step-inj : (p r r' : OT.Dom) (k : r OT.≺ p) (k' : r' OT.≺ p)
           → h p r k ≡ h p r' k' → r ≡ r'
  step-inj p r r' k k' e =
    φ-inj r r' (pair≡ (step-e1 p r r' k k' e) (step-e2 p r r' k k' e))

  col-fin : (p : OT.Dom) → mV p ∈ᵗ ω → C.col p ∈ᵗ ω
  col-fin p m∈ω = rec♯ ((C.col p ∈ ω) .fst) ((C.col p ∈ ω) .snd) go
    (ord-tri (C.col p) (C.col-ord p) ω ω-ord)
    where
    g : V♯
    g = sucV (mV p)

    og : IsOrd g
    og = suc-ord (ω-mem-ord (mV p) m∈ω)

    g∈ω : g ∈ᵗ ω
    g∈ω = ω-limit (mV p) m∈ω

    refute : ((z : V♯) → z ∈ᵗ ω → z ∈ᵗ C.col p) → ⊥₀
    refute sub = finite-excl-ω g og g∈ω f f-inj
      where
      s : (x : ⟪ ω ⟫) → Seg p (⟪ ω ⟫↪ x)
      s x = seg p (⟪ ω ⟫↪ x) (sub (⟪ ω ⟫↪ x) (member ω x))

      f : ⟪ ω ⟫ → ⟪ g ⟫ × ⟪ g ⟫
      f x = h p (s x .fst) (s x .snd .fst)

      f-inj : (x y : ⟪ ω ⟫) → f x ≡ f y → x ≡ y
      f-inj x y e = ↪-inj {v = ω}
        (sym (s x .snd .snd)
         ∙ cong C.col (step-inj p (s x .fst) (s y .fst) (s x .snd .fst) (s y .snd .fst) e)
         ∙ s y .snd .snd)

    go : (C.col p ∈ᵗ ω) ⊎ ((C.col p ≡ ω) ⊎ (ω ∈ᵗ C.col p)) → C.col p ∈ᵗ ω
    go (inl k)         = k
    go (inr (inl e))   = ⊥₀-rec (refute (λ z z∈ω → subst (z ∈ᵗ_) (sym e) z∈ω))
    go (inr (inr ω∈c)) = ⊥₀-rec (refute (λ z z∈ω → C.col-ord p .fst z∈ω ω∈c))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Inv (p : OT.Dom) (g : S)
             (bfst : (r : OT.Dom) → r OT.≺ p → ↑ (φ r .fst) ∈ᵗ g .fst)
             (bsnd : (r : OT.Dom) → r OT.≺ p → ↑ (φ r .snd) ∈ᵗ g .fst) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      pre : (x : S) → x .fst ∈ᵗ C.col p → Σ[ r ∶ OT.Dom ] (C.col r ≡ x .fst)
      pre x mx = seg p (x .fst) mx .fst , seg p (x .fst) mx .snd .snd

      bound : (x : S) (mx : x .fst ∈ᵗ C.col p) → OT.↪ (pre x mx .fst) ∈ᵗ (prodL g) .fst
      bound x mx = subst (_∈ᵗ (prodL g) .fst) (sym (φ-eq (seg p (x .fst) mx .fst)))
        (prodL-in g (upK (φ (seg p (x .fst) mx .fst) .fst))
                    (upK (φ (seg p (x .fst) mx .fst) .snd))
                    (bfst _ (seg p (x .fst) mx .snd .fst))
                    (bsnd _ (seg p (x .fst) mx .snd .fst)))

    open I.Inverse (C.colʟ p) (prodL g) pre bound public
      using ( fn; graph; at; only; M; inj; injL ) renaming ( SourceMem to Mem )
```

</div>
</details>

```agda
  colIn : (p : OT.Dom) → C.col p ∈ᵗ a
  colIn p = rec♯ ((C.col p ∈ a) .fst) ((C.col p ∈ a) .snd) go (ord-tri (mV p) (ord↑ (mx p)) ω ω-ord)
    where
    go : (mV p ∈ᵗ ω) ⊎ ((mV p ≡ ω) ⊎ (ω ∈ᵗ mV p)) → C.col p ∈ᵗ a
    go (inl m∈ω) = ω⊆a (C.col p) (col-fin p m∈ω)
    go (inr inf) = rec♯ ((C.col p ∈ a) .fst) ((C.col p ∈ a) .snd) go'
      (ord-tri (C.col p) (C.col-ord p) a oa)
      where
      m∉ω : mV p ∈ᵗ ω → ⊥₀
      m∉ω h = rr inf
        where
        rr : (mV p ≡ ω) ⊎ (ω ∈ᵗ mV p) → ⊥₀
        rr (inl e)   = ∈-irrefl ω (subst (_∈ᵗ ω) e h)
        rr (inr ω∈m) = ∈-irrefl ω (ω-ord .fst ω∈m h)

      g : V♯
      g = sucV (mV p)

      og : IsOrd g
      og = suc-ord (ord↑ (mx p))

      gL : S
      gL = ordL g og

      g∈a : g ∈ᵗ a
      g∈a = suc∈ (mV p) (member K (mx p))

      g∉ω : g ∈ᵗ ω → ⊥₀
      g∉ω h = m∉ω (ω-ord .fst (self∈sucV (mV p)) h)

      module IV = Inv p gL (seg-fst p) (seg-snd p) using (injL)

      col↪g : InjL (C.colʟ p) gL
      col↪g = injl-trans (C.colʟ p) (prodL gL) gL IV.injL (prod-into gL og g∈a g∉ω)

      absurd : ((z : V♯) → z ∈ᵗ a → z ∈ᵗ C.col p) → ⊥₀
      absurd sub = carda gL g∈a
        (injl-trans κ (C.colʟ p) gL (inclusion-coded κ (C.colʟ p) sub) col↪g)

      go' : (C.col p ∈ᵗ a) ⊎ ((C.col p ≡ a) ⊎ (a ∈ᵗ C.col p)) → C.col p ∈ᵗ a
      go' (inl h)       = h
      go' (inr (inl e)) = ⊥₀-rec (absurd (λ z z∈a → subst (z ∈ᵗ_) (sym e) z∈a))
      go' (inr (inr h)) = ⊥₀-rec (absurd (λ z z∈a → C.col-ord p .fst z∈a h))

  result : InjL (prodL κ) κ
  result = injl-trans P C.otL κ injL-ot (inclusion-coded C.otL κ ot⊆a)
    where
    ot⊆a : (z : V♯) → z ∈ᵗ C.otL .fst → z ∈ᵗ a
    ot⊆a z hz = rec♯ ((z ∈ a) .fst) ((z ∈ a) .snd)
      (λ { (b , e) → subst (_∈ᵗ a) e (colIn b) }) (C.otL-out z hz)
```

</div>
</details>

```agda
private
  GoalP : V♯ → hProp (ℓ-suc ℓ)
  GoalP a = Goal a , isPropΠ λ la → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ →
    isPropInjL (prodL (a , la)) (a , la)

  nullGoal : (a : V♯) → isNull ℓ (GoalP a)
  nullGoal a P d f la oa ca n = isNull∥∥♯ _ P d (λ p → f p la oa ca n)

pair-law : (κ : S) → IsOrd (κ .fst) → IsCardinalL κ → (κ .fst ∈ᵗ ω → ⊥₀)
         → InjL (prodL κ) κ
pair-law κ oκ cκ κ∉ω =
  Sheafified.induction _∈ᵗ_ ℓ foundationV GoalP nullGoal
    (λ a ih la oa ca a∉ω → Step.result a ih la oa ca a∉ω)
    (κ .fst) (κ .snd) oκ cκ κ∉ω

square-law-L :
    (κ : S) → IsOrd (κ .fst) → IsCardinalL κ → ω ∈ᵗ κ .fst
  → InjL (prodL κ) κ
square-law-L κ oκ cκ ω∈κ = pair-law κ oκ cκ (λ κ∈ω → ∈-irrefl ω (ω-ord .fst ω∈κ κ∈ω))
```
