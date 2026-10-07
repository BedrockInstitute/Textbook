```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# The order on the limit stage, said inside
<!--zh-->
# 极限层上的序，在内部说出
<!--ja-->
# 極限段階上の順序を内部で述べる
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing )
```

<!--en-->
This chapter describes the well-order of the limit stage by formulas and realizes it as a set inside the constructible universe (`codeOrder`{.Agda}). The construction takes place in the module `Described`{.Agda}, whose parameters are a formula for the order of the finite stages and the two directions of its correctness. The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章用公式描述极限层的良序，并把它实现为可构造宇宙内部的集合 (`codeOrder`{.Agda})。该构造在模块 `Described`{.Agda} 中进行，其参数是描述有限层之序的公式及其两个方向的正确性。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、極限段階の整列順序を論理式で記述し、それを構成可能宇宙の内部の集合として実現する (`codeOrder`{.Agda})。この構成はモジュール `Described`{.Agda} の中で行われ、その引数は有限段階の順序を表す論理式と、その正しさの二つの方向である。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.LimitStageOrder {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( ⟨_⟩♯; isNull∥∥♯; ∥_∥♯[_]; ∣_∣♯; rec♯; map♯; module Connectives; recΩ; absurd♯ )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import FOL.Syntax using
  ( Formula; var; con; _∈̇_; _∧̇_; _∨̇_; ¬̇_; _⇒̇_; ∃̇_; ∀̇_; ∀̇∈ )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; trunc; sep )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber; member )
open import V.Constructions {ℓ} Ωr using ( #_; ω; ω→ )
open import V.Coding {ℓ} Ωr using ( pr; pr-inj; #mono; #-inj′ )
open import L.Constructible {ℓ} Ωr
  using ( 𝒮ʟ; isL; isL-trans; Lset; Lset→isL; IsOrd )
open import L.Ordinal {ℓ} Ωr using ( numeral-ord; #∈ω; ∈#-elim; #∈#-elim; ω-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( LsetS )
open import L.Axioms.Infinity {ℓ} Ωr using ( ωʟ )
open import L.Axioms.Full {ℓ} Ωr using ( hasSeparationL )
open import L.Recursion {ℓ} Ωr using ( smallDom )
open import L.Coding.Model {ℓ} Ωr using ( appAt; appAt-adequate; prAtL; prAtL-adequate; prʟ; prʟ-fst )
open import L.Coding.Expressions {ℓ} Ωr using ( numL )
open import L.Coding.HierarchySequence {ℓ} Ωr using ( LsetGraphAt )
open import L.Hierarchy {ℓ} Ωr using ( Lset-only; Lset-defines )
open import L.Choice.FiniteStageOrders {ℓ} Ωr
  using ( Limit; IsLevel; levelExists; ≺-at; limitOrder
        ; before; precedes; Agrees; Witness; finiteStage )
open import L.Choice.FiniteStageOrders {ℓ} Ωr using () renaming ( ≺ₚ to limit≺ₚ )
open import L.Choice.NameComparison {ℓ} Ωr using ( module Adequacy )
open import L.WellOrder.Base {ℓ} using ( SWO♯; module SWO♯ )
import FOL.Absoluteness
```

```agda
open ZFStructure 𝒮ʟ using ( S; _∈ˢ_ )
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Connectives {ℓ}
```

```agda
open import Cubical.Data.Nat.Order using ( _<_; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
```

```agda
module AbsL = FOL.Absoluteness.Single 𝒮ᵥ isL isL-trans
open AbsL renaming ( _⊨ᵐ_ to _⊨_ )

open SWO♯ limitOrder using () renaming ( _<∙_ to _≺ˡ_ )

private
  recP : ∀ {ℓx} {X : Type ℓx} (u v : V♯) → (X → u ≡ v) → ∥ X ∥♯[ ℓ ] → u ≡ v
  recP u v f t = rec♯ ((u ≡ v) , trunc u v) (λ P d g → sep P d u v g) f t

  recL : ∀ {ℓx} {X : Type ℓx} (a b : Limit) → (X → a ≺ˡ b) → ∥ X ∥♯[ ℓ ] → a ≺ˡ b
  recL a b f t = rec♯ (limit≺ₚ a b) (isNull∥∥♯ _) f t

  sh2 : ∀ {n} → Fin n → Fin (suc (suc n))
  sh2 i = suc (suc i)

opaque
  towerS : ℕ → S
  towerS k = LsetS (# k) (numeral-ord k)

  towerS-fst : (k : ℕ) → (towerS k) .fst ≡ Lset (# k)
  towerS-fst k = refl

  numS : ℕ → S
  numS k = # k , numL k

  numS-fst : (k : ℕ) → (numS k) .fst ≡ # k
  numS-fst k = refl

towerGraph : ∀ {n} (j : ℕ) (δ : Vec S n) (i : Fin n) → (lookup i δ) .fst ≡ # j
           → ⟨ (towerS j ∷ δ) ⊨ LsetGraphAt zero (suc i) ⟩♯
towerGraph j δ i q = Lset-defines zero (suc i) (towerS j ∷ δ)
  (subst IsOrd (sym q) (numeral-ord j))
  (towerS-fst j ∙ cong Lset (sym q))
```

```agda
LevelAt : ∀ {n} → Fin n → Fin n → Formula S n
LevelAt b x =
  (var b ∈̇ con ωʟ)
  ∧̇ ( ∃̇ ( LsetGraphAt zero (suc b) ∧̇ (var (suc x) ∈̇ var zero) )
    ∧̇ ∀̇∈ (var b) (∀̇ ( LsetGraphAt zero (suc zero)
                     ⇒̇ ¬̇ (var (sh2 x) ∈̇ var zero) )) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Level (a : Limit) (k : ℕ) (lk : IsLevel a k) where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    aIn : a .fst ∈ᵗ Lset (# k)
    aIn = lk .fst

    aMin : (m : ℕ) → a .fst ∈ᵗ Lset (# m) → m < k → ⊥₀
    aMin m h hm = lk .snd m hm h
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ {n : ℕ} (b x : Fin n) (γ : Vec S n) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private
      Body : S → Type (ℓ-suc ℓ)
      Body c = ⟨ (c ∷ γ) ⊨ LsetGraphAt zero (suc b) ⟩♯
             × ((lookup x γ) .fst ∈ᵗ c .fst)

    LevelAt-in : (lookup b γ) .fst ≡ # k → (lookup x γ) .fst ≡ a .fst
               → ⟨ γ ⊨ LevelAt b x ⟩♯
    LevelAt-in qb qx = hω , (hex , hmin)
      where
      hω : (lookup b γ) .fst ∈ᵗ ω
      hω = subst (λ u → u ∈ᵗ ω) (sym qb) (#∈ω k)

      hex : ⟨ γ ⊨ ∃̇ ( LsetGraphAt zero (suc b) ∧̇ (var (suc x) ∈̇ var zero) ) ⟩♯
      hex = ∣ towerS k , (towerGraph k γ b qb , hm) ∣♯
        where
        hm : (lookup x γ) .fst ∈ᵗ (towerS k) .fst
        hm = subst (λ u → (lookup x γ) .fst ∈ᵗ u) (sym (towerS-fst k))
          (subst (λ u → u ∈ᵗ Lset (# k)) (sym qx) aIn)

      hmin : ⟨ γ ⊨ ∀̇∈ (var b) (∀̇ ( LsetGraphAt zero (suc zero)
                                  ⇒̇ ¬̇ (var (sh2 x) ∈̇ var zero) )) ⟩♯
      hmin u u∈ c hg hmem = lift (absurd♯ step
        (∈#-elim k (u .fst) (subst (λ w → u .fst ∈ᵗ w) qb u∈)))
        where
        step : Σ[ m ∶ ℕ ] ((m < k) × (u .fst ≡ # m)) → ⊥₀
        step (m , (hm , qu)) = aMin m inStage hm
          where
          qc : c .fst ≡ Lset (u .fst)
          qc = Lset-only zero (suc zero) (c ∷ u ∷ γ) hg
            (subst IsOrd (sym qu) (numeral-ord m))
          inStage : a .fst ∈ᵗ Lset (# m)
          inStage = subst (λ w → a .fst ∈ᵗ Lset w) qu
            (subst (λ w → w ∈ᵗ Lset (u .fst)) qx
              (subst (λ w → (lookup x γ) .fst ∈ᵗ w) qc hmem))

    LevelAt-out : ⟨ γ ⊨ LevelAt b x ⟩♯ → (lookup x γ) .fst ≡ a .fst
                → (lookup b γ) .fst ≡ # k
    LevelAt-out (hω , (hex , hmin)) qx =
      recP ((lookup b γ) .fst) (# k) named (ω→ hω)
      where
      notAbove : (m : ℕ) → (lookup b γ) .fst ≡ # m → k < m → ⊥₀
      notAbove m qb hk = lower (hmin (numS k)
        (subst (λ w → w ∈ᵗ (lookup b γ) .fst) (sym (numS-fst k))
          (subst (λ w → # k ∈ᵗ w) (sym qb) (#mono k m hk)))
        (towerS k) (towerGraph k (numS k ∷ γ) zero (numS-fst k))
        (subst (λ w → (lookup x γ) .fst ∈ᵗ w) (sym (towerS-fst k))
          (subst (λ w → w ∈ᵗ Lset (# k)) (sym qx) aIn)))

      notBelow : (m : ℕ) → (lookup b γ) .fst ≡ # m → m < k → ⊥₀
      notBelow m qb hm = absurd♯ atTower hex
        where
        atTower : Σ[ c ∶ S ] Body c → ⊥₀
        atTower (c , (hg , hmem)) = aMin m inStage hm
          where
          qc : c .fst ≡ Lset (# m)
          qc = Lset-only zero (suc b) (c ∷ γ) hg
                 (subst IsOrd (sym qb) (numeral-ord m))
             ∙ cong Lset qb
          inStage : a .fst ∈ᵗ Lset (# m)
          inStage = subst (λ w → w ∈ᵗ Lset (# m)) qx
            (subst (λ w → (lookup x γ) .fst ∈ᵗ w) qc hmem)

      named : Σ[ j ∶ ℕ ] ((lookup b γ) .fst ≡ # j)
            → (lookup b γ) .fst ≡ # k
      named (j , qb) = qb ∙ cong #_ (decide (j ≟ k))
        where
        decide : NatOrder.Trichotomy j k → j ≡ k
        decide (NatOrder.lt h) = ⊥₀-rec (notBelow j qb h)
        decide (NatOrder.eq e) = e
        decide (NatOrder.gt h) = ⊥₀-rec (notAbove j qb h)
```

</div>
</details>

</div>
</details>

```agda
opaque
  memS : (A : S) (z : V♯) → z ∈ᵗ A .fst → S
  memS A z h = z , isL-trans h (A .snd)

  memS-fst : (A : S) (z : V♯) (h : z ∈ᵗ A .fst) → (memS A z h) .fst ≡ z
  memS-fst A z h = refl

PrecedesAt : ∀ {n} → Fin n → Fin n → Fin n → Fin n → Formula S n
PrecedesAt r A x y =
  ∃̇ ( (var zero ∈̇ var (suc A))
    ∧̇ ( (var zero ∈̇ var (suc y))
      ∧̇ ( ¬̇ (var zero ∈̇ var (suc x))
        ∧̇ ∀̇∈ (var (suc A))
             ( appAt (sh2 r) zero (suc zero)
             ⇒̇ ( ((var zero ∈̇ var (sh2 x)) ⇒̇ (var zero ∈̇ var (sh2 y)))
               ∧̇ ((var zero ∈̇ var (sh2 y)) ⇒̇ (var zero ∈̇ var (sh2 x))) ) ) ) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Precedes {n : ℕ} (r A x y : Fin n) (γ : Vec S n)
                (R : V♯ → V♯ → hProp (ℓ-suc ℓ))
                (Rrep : (u v : S) → pr (u .fst) (v .fst) ∈ᵗ (lookup r γ) .fst
                      → ⟨ R (u .fst) (v .fst) ⟩)
                (Rfill : (u v : S) → ⟨ R (u .fst) (v .fst) ⟩
                       → pr (u .fst) (v .fst) ∈ᵗ (lookup r γ) .fst)
                where
```
</summary>
<div class="submodule-fold-content">

```agda
  private
    Aʟ : S
    Aʟ = lookup A γ

    xv : V♯
    xv = (lookup x γ) .fst

    yv : V♯
    yv = (lookup y γ) .fst

    Both : V♯ → Type (ℓ-suc ℓ)
    Both w = ((w ∈ᵗ xv) → (w ∈ᵗ yv)) × ((w ∈ᵗ yv) → (w ∈ᵗ xv))

    Agreeing : S → Type (ℓ-suc ℓ)
    Agreeing z = (w : S) → w .fst ∈ᵗ Aʟ .fst
               → ⟨ (w ∷ z ∷ γ) ⊨ appAt (sh2 r) zero (suc zero) ⟩♯
               → Both (w .fst)

    Body : S → Type (ℓ-suc ℓ)
    Body z = (z .fst ∈ᵗ Aʟ .fst)
           × ( (z .fst ∈ᵗ yv)
             × ( ((z .fst ∈ᵗ xv) → Lift {j = ℓ-suc ℓ} ⊥₀) × Agreeing z ) )

  PrecedesAt-out : ⟨ γ ⊨ PrecedesAt r A x y ⟩♯
                 → ⟨ precedes R (Aʟ .fst) xv yv ⟩
  PrecedesAt-out = map♯ atZ
    where
    atZ : Σ[ z ∶ S ] Body z → Σ[ z ∶ V♯ ] Witness R (Aʟ .fst) xv yv z
    atZ (z , (z∈A , (z∈y , (z∉x , hag)))) =
      z .fst , (z∈A , (z∈y , ((λ h → lower (z∉x h)) , ag)))
      where
      ag : Agrees R (Aʟ .fst) xv yv (z .fst)
      ag w w∈A hR = subst Both (memS-fst Aʟ w w∈A) (hag wS w∈A' happ)
        where
        wS : S
        wS = memS Aʟ w w∈A
        w∈A' : wS .fst ∈ᵗ Aʟ .fst
        w∈A' = subst (λ u → u ∈ᵗ Aʟ .fst) (sym (memS-fst Aʟ w w∈A)) w∈A
        hp : pr (wS .fst) (z .fst) ∈ᵗ (lookup r γ) .fst
        hp = Rfill wS z
          (subst (λ u → ⟨ R u (z .fst) ⟩) (sym (memS-fst Aʟ w w∈A)) hR)
        happ : ⟨ (wS ∷ z ∷ γ) ⊨ appAt (sh2 r) zero (suc zero) ⟩♯
        happ = subst ⟨_⟩♯
          (sym (appAt-adequate (sh2 r) zero (suc zero) (wS ∷ z ∷ γ))) hp

  PrecedesAt-in : ⟨ precedes R (Aʟ .fst) xv yv ⟩
                → ⟨ γ ⊨ PrecedesAt r A x y ⟩♯
  PrecedesAt-in = map♯ atZ
    where
    atZ : Σ[ z ∶ V♯ ] Witness R (Aʟ .fst) xv yv z
        → Σ[ z ∶ S ] Body z
    atZ (z , (z∈A , (z∈y , (z∉x , ag)))) =
      zS , (z∈A' , (z∈y' , (z∉x' , hag)))
      where
      zS : S
      zS = memS Aʟ z z∈A
      qz : zS .fst ≡ z
      qz = memS-fst Aʟ z z∈A
      z∈A' : zS .fst ∈ᵗ Aʟ .fst
      z∈A' = subst (λ u → u ∈ᵗ Aʟ .fst) (sym qz) z∈A
      z∈y' : zS .fst ∈ᵗ yv
      z∈y' = subst (λ u → u ∈ᵗ yv) (sym qz) z∈y
      z∉x' : (zS .fst ∈ᵗ xv) → Lift {j = ℓ-suc ℓ} ⊥₀
      z∉x' h = lift (z∉x (subst (λ u → u ∈ᵗ xv) qz h))
      hag : Agreeing zS
      hag w w∈A happ = ag (w .fst) w∈A hR
        where
        hp : pr (w .fst) (zS .fst) ∈ᵗ (lookup r γ) .fst
        hp = subst ⟨_⟩♯ (appAt-adequate (sh2 r) zero (suc zero) (w ∷ zS ∷ γ)) happ
        hR : ⟨ R (w .fst) z ⟩
        hR = subst (λ u → ⟨ R (w .fst) u ⟩) qz (Rrep w zS hp)
```

</div>
</details>

```agda
opaque
  limitEl : Limit → S
  limitEl a = a .fst , Lset→isL ω ω-ord (a .fst) (a .snd)

  limitEl-fst : (a : Limit) → (limitEl a) .fst ≡ a .fst
  limitEl-fst a = refl

  prS : S → S → S
  prS a b = prʟ a b

  prS-fst : (a b : S) → (prS a b) .fst ≡ pr (a .fst) (b .fst)
  prS-fst a b = prʟ-fst a b

pairsBound : Σ[ D ∶ S ] ((u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ D .fst)
pairsBound = d .fst , onPair
  where
  ixL : ⟪ Lset ω ⟫ → S
  ixL m = ⟪ Lset ω ⟫↪ m , Lset→isL ω ω-ord (⟪ Lset ω ⟫↪ m) (member (Lset ω) m)

  d : Σ[ D ∶ S ] ((p : ⟪ Lset ω ⟫ × ⟪ Lset ω ⟫)
                  → ⟨ prʟ (ixL (p .fst)) (ixL (p .snd)) ∈ˢ D ⟩♯)
  d = smallDom (⟪ Lset ω ⟫ × ⟪ Lset ω ⟫) (λ p → prʟ (ixL (p .fst)) (ixL (p .snd)))

  onPair : (u v : Limit) → pr (u .fst) (v .fst) ∈ᵗ (d .fst) .fst
  onPair u v = subst (λ t → t ∈ᵗ (d .fst) .fst)
    (prʟ-fst (ixL (fu .fst)) (ixL (fv .fst)) ∙ cong₂ pr (fu .snd) (fv .snd))
    (d .snd (fu .fst , fv .fst))
    where
    fu = ∈-asFiber {z = u .fst} {v = Lset ω} (u .snd)
    fv = ∈-asFiber {z = v .fst} {v = Lset ω} (v .snd)

strictLimit : (a b : Limit) → ∥ a ≺ˡ b ∥♯[ ℓ ] → a ≺ˡ b
strictLimit a b h = recL a b (λ k → k) h

levelStage : (a : Limit) (k : ℕ) → IsLevel a k → a .fst ∈ᵗ finiteStage k
levelStage a k lk = lk .fst
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Described
  (BeforeAt : ∀ {n} → Fin n → Fin n → Fin n → Formula S n)
  (BeforeAt-in : ∀ {n} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
               → (lookup b γ) .fst ≡ # m
               → (lookup x γ) .fst ∈ᵗ finiteStage m
               → (lookup y γ) .fst ∈ᵗ finiteStage m
               → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩
               → ⟨ γ ⊨ BeforeAt b x y ⟩♯)
  (BeforeAt-out : ∀ {n} (b x y : Fin n) (γ : Vec S n) (m : ℕ)
                → (lookup b γ) .fst ≡ # m
                → (lookup x γ) .fst ∈ᵗ finiteStage m
                → (lookup y γ) .fst ∈ᵗ finiteStage m
                → ⟨ γ ⊨ BeforeAt b x y ⟩♯
                → ⟨ before m ((lookup x γ) .fst) ((lookup y γ) .fst) ⟩)
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  opaque
    LimitOrdAt : ∀ {n} → Fin n → Fin n → Formula S n
    LimitOrdAt x y =
      ∃̇ ( ∃̇ ( LevelAt (suc zero) (sh2 x)
             ∧̇ ( LevelAt zero (sh2 y) ∧̇ (var (suc zero) ∈̇ var zero) ) ) )
      ∨̇ ∃̇ ( LevelAt zero (suc x)
           ∧̇ ( LevelAt zero (suc y) ∧̇ BeforeAt zero (suc x) (suc y) ) )
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Order {n : ℕ} (x y : Fin n) (γ : Vec S n)
               (u v : Limit) (ku kv : ℕ)
               (lu : IsLevel u ku) (lv : IsLevel v kv)
               (qx : (lookup x γ) .fst ≡ u .fst)
               (qy : (lookup y γ) .fst ≡ v .fst)
               where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module Lu = Level u ku lu
    private module Lv = Level v kv lv

    private
      Split : S → S → Type (ℓ-suc ℓ)
      Split c d = ⟨ (d ∷ c ∷ γ) ⊨ LevelAt (suc zero) (sh2 x) ⟩♯
                × ( ⟨ (d ∷ c ∷ γ) ⊨ LevelAt zero (sh2 y) ⟩♯
                  × (c .fst ∈ᵗ d .fst) )

      Same : S → Type (ℓ-suc ℓ)
      Same c = ⟨ (c ∷ γ) ⊨ LevelAt zero (suc x) ⟩♯
             × ( ⟨ (c ∷ γ) ⊨ LevelAt zero (suc y) ⟩♯
               × ⟨ (c ∷ γ) ⊨ BeforeAt zero (suc x) (suc y) ⟩♯ )

      split-in : ku < kv → Split (numS ku) (numS kv)
      split-in hlt =
          Lu.LevelAt-in (suc zero) (sh2 x) (numS kv ∷ numS ku ∷ γ)
            (numS-fst ku) qx
        , ( Lv.LevelAt-in zero (sh2 y) (numS kv ∷ numS ku ∷ γ)
              (numS-fst kv) qy
          , subst2 (λ s t → s ∈ᵗ t) (sym (numS-fst ku)) (sym (numS-fst kv))
              (#mono ku kv hlt) )

      same-in : (e : kv ≡ ku)
              → ⟨ before ku (u .fst) (v .fst) ⟩ → Same (numS ku)
      same-in e h =
          Lu.LevelAt-in zero (suc x) (numS ku ∷ γ) (numS-fst ku) qx
        , ( Level.LevelAt-in v ku lv' zero (suc y) (numS ku ∷ γ)
              (numS-fst ku) qy
          , BeforeAt-in zero (suc x) (suc y) (numS ku ∷ γ) ku (numS-fst ku)
              (subst (λ t → t ∈ᵗ finiteStage ku) (sym qx)
                (levelStage u ku lu))
              (subst (λ t → t ∈ᵗ finiteStage ku) (sym qy)
                (levelStage v ku lv'))
              (subst2 (λ s t → ⟨ before ku s t ⟩) (sym qx) (sym qy) h) )
        where
        lv' : IsLevel v ku
        lv' = subst (IsLevel v) e lv

      split-out : (c d : S) → Split c d → ku < kv
      split-out c d (hx , (hy , hlt)) =
        #∈#-elim ku kv (subst2 (λ s t → s ∈ᵗ t) qc qd hlt)
        where
        qc : c .fst ≡ # ku
        qc = Lu.LevelAt-out (suc zero) (sh2 x) (d ∷ c ∷ γ) hx qx
        qd : d .fst ≡ # kv
        qd = Lv.LevelAt-out zero (sh2 y) (d ∷ c ∷ γ) hy qy

      same-out : (c : S) → Same c
               → (kv ≡ ku) × ⟨ before ku (u .fst) (v .fst) ⟩
      same-out c (hx , (hy , hb)) = e , below
        where
        qc : c .fst ≡ # ku
        qc = Lu.LevelAt-out zero (suc x) (c ∷ γ) hx qx
        qc' : c .fst ≡ # kv
        qc' = Lv.LevelAt-out zero (suc y) (c ∷ γ) hy qy
        e : kv ≡ ku
        e = sym (#-inj′ (sym qc ∙ qc'))
        xIn : (lookup x γ) .fst ∈ᵗ finiteStage ku
        xIn = subst (λ t → t ∈ᵗ finiteStage ku) (sym qx) (levelStage u ku lu)
        yIn : (lookup y γ) .fst ∈ᵗ finiteStage ku
        yIn = subst (λ t → t ∈ᵗ finiteStage ku) (sym qy)
          (levelStage v ku (subst (IsLevel v) e lv))
        below : ⟨ before ku (u .fst) (v .fst) ⟩
        below = subst2 (λ s t → ⟨ before ku s t ⟩) qx qy
          (BeforeAt-out zero (suc x) (suc y) (c ∷ γ) ku qc xIn yIn hb)

    opaque
      unfolding LimitOrdAt

      LimitOrdAt-in : u ≺ˡ v → ⟨ γ ⊨ LimitOrdAt x y ⟩♯
      LimitOrdAt-in h = recΩ (γ ⊨ LimitOrdAt x y) decide-in (≺-at u v lu lv h)
        where
        lower-in : ku < kv → ⟨ γ ⊨ LimitOrdAt x y ⟩♯
        lower-in hlt = ∣ inl ∣ numS ku , ∣ numS kv , split-in hlt ∣♯ ∣♯ ∣♯

        inner-in : (e : kv ≡ ku)
                 → ⟨ before ku (u .fst) (v .fst) ⟩
                 → ⟨ γ ⊨ LimitOrdAt x y ⟩♯
        inner-in e k = ∣ inr ∣ numS ku , same-in e k ∣♯ ∣♯

        decide-in : Lift {ℓ-zero} {ℓ-suc ℓ} (ku < kv)
                  ⊎ ((kv ≡ ku) × ⟨ before ku (u .fst) (v .fst) ⟩)
                  → ⟨ γ ⊨ LimitOrdAt x y ⟩♯
        decide-in (inl k)       = lower-in (lower k)
        decide-in (inr (e , k)) = inner-in e k

      LimitOrdAt-out : ⟨ γ ⊨ LimitOrdAt x y ⟩♯ → u ≺ˡ v
      LimitOrdAt-out h = recL u v decide h
        where
        atSplit : (c : S) → Σ[ d ∶ S ] Split c d → u ≺ˡ v
        atSplit c (d , hs) = ∣ ku , kv , lu , lv , inl (lift (split-out c d hs)) ∣♯

        atSame : Σ[ c ∶ S ] Same c → u ≺ˡ v
        atSame (c , hs) = ∣ ku , kv , lu , lv , inr (same-out c hs) ∣♯

        decide : ⟨ γ ⊨ ∃̇ ( ∃̇ ( LevelAt (suc zero) (sh2 x)
                            ∧̇ ( LevelAt zero (sh2 y)
                              ∧̇ (var (suc zero) ∈̇ var zero) ) ) ) ⟩♯
               ⊎ ⟨ γ ⊨ ∃̇ ( LevelAt zero (suc x)
                         ∧̇ ( LevelAt zero (suc y)
                           ∧̇ BeforeAt zero (suc x) (suc y) ) ) ⟩♯
               → u ≺ˡ v
        decide (inl h) = recL u v
          (λ { (c , hd) → recL u v (atSplit c) hd }) h
        decide (inr h) = recL u v atSame h
```

</div>
</details>

```agda
  Cond₀ : Formula S 1
  Cond₀ = ∃̇ ( ∃̇ ( prAtL (sh2 zero) (suc zero) zero
                 ∧̇ LimitOrdAt (suc zero) zero ) )

  opaque
    codeOrder : S
    codeOrder = hasSeparationL (pairsBound .fst) Cond₀ .fst .fst

    codeOrder-mem : (z : S) → (z ∈ˢ codeOrder)
                  ≡ ((z ∈ˢ pairsBound .fst) ∧̃ ((z ∷ []) ⊨ Cond₀))
    codeOrder-mem = hasSeparationL (pairsBound .fst) Cond₀ .fst .snd

  private
    Inner : S → S → S → Type (ℓ-suc ℓ)
    Inner z c d = ⟨ (d ∷ c ∷ z ∷ []) ⊨ prAtL (sh2 zero) (suc zero) zero ⟩♯
                × ⟨ (d ∷ c ∷ z ∷ []) ⊨ LimitOrdAt (suc zero) zero ⟩♯

    Outer : S → Type (ℓ-suc ℓ)
    Outer z = Σ[ c ∶ S ] ∥ (Σ[ d ∶ S ] Inner z c d) ∥♯[ ℓ ]

    cond-in : (z c d : S) → Inner z c d → ⟨ (z ∷ []) ⊨ Cond₀ ⟩♯
    cond-in z c d hi = ∣ c , ∣ d , hi ∣♯ ∣♯

    cond-out : (z : S) → ⟨ (z ∷ []) ⊨ Cond₀ ⟩♯ → ∥ Outer z ∥♯[ ℓ ]
    cond-out z h = h

  codeOrder-fill : (u v : Limit) → u ≺ˡ v
                 → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
  codeOrder-fill u v h =
    recΩ (pr (u .fst) (v .fst) ∈ codeOrder .fst) atU (levelExists u)
    where
    qz : (prS (limitEl u) (limitEl v)) .fst ≡ pr (u .fst) (v .fst)
    qz = prS-fst (limitEl u) (limitEl v)
       ∙ cong₂ pr (limitEl-fst u) (limitEl-fst v)

    inBound : (prS (limitEl u) (limitEl v)) .fst ∈ᵗ (pairsBound .fst) .fst
    inBound = subst (λ t → t ∈ᵗ (pairsBound .fst) .fst) (sym qz)
      (pairsBound .snd u v)

    hpr : ⟨ (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
          ⊨ prAtL (sh2 zero) (suc zero) zero ⟩♯
    hpr = subst ⟨_⟩♯ (sym (prAtL-adequate (sh2 zero) (suc zero) zero
      (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])))
      (prS-fst (limitEl u) (limitEl v))

    hord : (ku kv : ℕ) → IsLevel u ku → IsLevel v kv
         → ⟨ (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
             ⊨ LimitOrdAt (suc zero) zero ⟩♯
    hord ku kv lu lv = Order.LimitOrdAt-in (suc zero) zero
      (limitEl v ∷ limitEl u ∷ prS (limitEl u) (limitEl v) ∷ [])
      u v ku kv lu lv (limitEl-fst u) (limitEl-fst v) h

    atV : (ku : ℕ) → IsLevel u ku → Σ[ kv ∶ ℕ ] IsLevel v kv
        → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
    atV ku lu (kv , lv) =
      subst (λ t → t ∈ᵗ codeOrder .fst) qz
        (subst ⟨_⟩♯ (sym (codeOrder-mem (prS (limitEl u) (limitEl v))))
          (inBound , cond-in (prS (limitEl u) (limitEl v))
                       (limitEl u) (limitEl v) (hpr , hord ku kv lu lv)))

    atU : Σ[ ku ∶ ℕ ] IsLevel u ku → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst
    atU (ku , lu) =
      recΩ (pr (u .fst) (v .fst) ∈ codeOrder .fst) (atV ku lu) (levelExists v)

  codeOrder-rep : (u v : Limit)
                → pr (u .fst) (v .fst) ∈ᵗ codeOrder .fst → u ≺ˡ v
  codeOrder-rep u v h = recL u v atC
    (cond-out (prS (limitEl u) (limitEl v))
      (subst ⟨_⟩♯ (codeOrder-mem (prS (limitEl u) (limitEl v))) inSet .snd))
    where
    qz : (prS (limitEl u) (limitEl v)) .fst ≡ pr (u .fst) (v .fst)
    qz = prS-fst (limitEl u) (limitEl v)
       ∙ cong₂ pr (limitEl-fst u) (limitEl-fst v)

    inSet : (prS (limitEl u) (limitEl v)) .fst ∈ᵗ codeOrder .fst
    inSet = subst (λ t → t ∈ᵗ codeOrder .fst) (sym qz) h

    atD : (c d : S) → Inner (prS (limitEl u) (limitEl v)) c d → u ≺ˡ v
    atD c d (hpr , hord) =
      recL u v (λ lu → recL u v (λ lv →
        Order.LimitOrdAt-out (suc zero) zero
          (d ∷ c ∷ prS (limitEl u) (limitEl v) ∷ []) u v (lu .fst) (lv .fst)
          (lu .snd) (lv .snd) (sym (split .fst)) (sym (split .snd)) hord)
        (levelExists v)) (levelExists u)
      where
      qcd : pr (u .fst) (v .fst) ≡ pr (c .fst) (d .fst)
      qcd = sym qz
        ∙ subst ⟨_⟩♯ (prAtL-adequate (sh2 zero) (suc zero) zero
            (d ∷ c ∷ prS (limitEl u) (limitEl v) ∷ [])) hpr
      split : (u .fst ≡ c .fst) × (v .fst ≡ d .fst)
      split = pr-inj qcd

    atC : Outer (prS (limitEl u) (limitEl v)) → u ≺ˡ v
    atC (c , hd) = recL u v (λ { (d , hi) → atD c d hi }) hd
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module CodeKeys (A : V♯) (pA : ⟨ isL A ⟩) (w : SWO♯ ⟪ A ⟫) where
```
</summary>
<div class="submodule-fold-content">

```agda
    private module Ad = Adequacy A pA w

    open SWO♯ w using () renaming ( _<∙_ to _≺ₚ_ )

    module AtParams (Ps : S)
      (Prep : (a b : ⟪ A ⟫) → pr (Ad.ix a) (Ad.ix b) ∈ᵗ Ps .fst → a ≺ₚ b)
      (Pfill : (a b : ⟪ A ⟫) → a ≺ₚ b → pr (Ad.ix a) (Ad.ix b) ∈ᵗ Ps .fst)
      where
      open Ad.Keys codeOrder Ps codeOrder-rep codeOrder-fill Prep Pfill public
```

</div>
</details>

</div>
</details>

