```agda
{-# OPTIONS --cubical --safe --guardedness #-}
```

<!--en-->
# Well-orders on finite stages
<!--zh-->
# 有限层上的良序
<!--ja-->
# 有限段階上の整列順序
<!--/-->

```agda
open import Base.Prelude
open import Base.Impredicativity using ( ΩResizing; ΩResizing→Resizing )
```

<!--en-->
This chapter proves that every stage indexed by a numeral is finite, in the sense that it comes with a finite list of sets containing all its members, and equips each such stage with a well-order that compares two sets at their earliest disagreement (`stageOrder`{.Agda}). It then combines the stage number with this local order into a well-order on the limit stage (`limitOrder`{.Agda}). The chapter is parameterized by a universe level `ℓ`{.Agda} and by `Ωr`{.Agda}, an instance of Ω-resizing, the one principle the development assumes beyond Cubical Agda.
<!--zh-->
本章证明每个以数码为索引的层都是有限的，即它附带一个包含其全部元素的有限列表，并在每个这样的层上给出一个良序，按两个集合最早出现分歧之处比较它们 (`stageOrder`{.Agda})。随后把层的编号与这条局部的序合成极限层上的良序 (`limitOrder`{.Agda})。本章以宇宙层级 `ℓ`{.Agda} 和命题宇宙换级 `Ωr`{.Agda} 为参数；后者是本书在 Cubical Agda 之外唯一假设的原理。
<!--ja-->
本章は、数項で添字づけられた各段階が有限であること、すなわちその全要素を含む集合の有限な一覧をもつことを示し、各段階に、二つの集合を最初に相違する箇所で比較する整列順序を与える (`stageOrder`{.Agda})。続いて、段階の番号とこの局所的な順序を組み合わせ、極限段階上の整列順序を得る (`limitOrder`{.Agda})。本章は宇宙レベル `ℓ`{.Agda} と命題宇宙リサイズ `Ωr`{.Agda} を引数にとる。後者は、本書が Cubical Agda に加えて仮定する唯一の原理である。
<!--/-->

```agda
module L.Choice.FiniteStageOrders {ℓ : Level} (Ωr : ΩResizing (ℓ-suc ℓ) ℓ) where
```

```agda
open import Base.DoubleNegationSheaf
  using ( isNull; null⊥; ∥_∥♯[_]; ∥_∥♯ₚ[_]; isNull∥∥♯; ∣_∣♯; rec♯; map♯; bind♯; absurd♯ )
open import Base.InternalClassical using ( module Classical )
open import Base.SheafAccessibility using ( module Sheafified )
open import FOL.ZFStructure using ( ZFStructure; sheafTruth; module TruthView )
open import V.Hierarchy {ℓ} using ( V♯; _∈_; 𝒮ᵥ; extensionality )
open import V.Presentation {ℓ} Ωr using ( ⟪_⟫; ⟪_⟫↪; ∈-asFiber )
open import V.Constructions {ℓ} Ωr using ( ∅-empty; #_; ω; ω→ )
open import L.Constructible {ℓ} Ωr using ( IsOrd; Lset; Lset-out; 𝒟ₒ; 𝒟ₒ∋⊆ )
open import L.Ordinal {ℓ} Ωr using ( numeral-ord )
open import L.Axioms.Basic {ℓ} Ωr using ( finSet; finSet-in; finSet-out; Lset-suc; module FinOf )
open import L.WellOrder.Base {ℓ} using ( Tri; lt; eq; gt; SWO♯ )
```

```agda
open ZFStructure 𝒮ᵥ
open TruthView 𝒮ᵥ (sheafTruth V♯) using ( _∈ᵗ_ )
open Classical (ΩResizing→Resizing Ωr) using ( null→stable; byCases; excluded-middle )
```

```agda
open import Cubical.Data.Bool using ( false≢true )
open import Cubical.Data.Nat.Order using ( _<_; <-trans; ¬m<m; <-wellfounded; _≟_ )
import Cubical.Data.Nat.Order as NatOrder
open import Cubical.Induction.WellFounded using ( module WFI )
```

```agda
record Tally (A : S) : Type (ℓ-suc ℓ) where
  field
    size   : ℕ
    item   : Fin size → S
    inside : (i : Fin size) → item i ∈ᵗ A
    onto   : (x : S) → x ∈ᵗ A → ∥ Σ[ i ∶ Fin size ] (item i ≡ x) ∥♯[ ℓ ]
```

```agda
bumpLeft : {a b : ℕ} → Fin a ⊎ Fin b → Fin (suc a) ⊎ Fin b
bumpLeft (inl i) = inl (suc i)
bumpLeft (inr j) = inr j

joinFin : (a : ℕ) {b : ℕ} → Fin a ⊎ Fin b → Fin (a + b)
joinFin 0    (inr j)       = j

joinFin (suc a) (inl zero)    = zero
joinFin (suc a) (inl (suc i)) = suc (joinFin a (inl i))
joinFin (suc a) (inr j)       = suc (joinFin a (inr j))

splitFin : (a : ℕ) {b : ℕ} → Fin (a + b) → Fin a ⊎ Fin b
splitFin 0    j       = inr j

splitFin (suc a) zero    = inl zero
splitFin (suc a) (suc i) = bumpLeft (splitFin a i)

split-join : (a : ℕ) {b : ℕ} (x : Fin a ⊎ Fin b) → splitFin a (joinFin a x) ≡ x
split-join 0    (inr j)       = refl
split-join (suc a) (inl zero)    = refl

split-join (suc a) (inl (suc i)) = cong bumpLeft (split-join a (inl i))
split-join (suc a) (inr j)       = cong bumpLeft (split-join a (inr j))

maskCount : ℕ → ℕ
maskCount 0    = 1
maskCount (suc n) = maskCount n + maskCount n

maskCons : (n : ℕ) → (Fin (maskCount n) → Vec Bool n)
         → Fin (maskCount n) ⊎ Fin (maskCount n) → Vec Bool (suc n)

maskCons n r (inl j) = false ∷ r j
maskCons n r (inr j) = true  ∷ r j

maskAt : (n : ℕ) → Fin (maskCount n) → Vec Bool n
maskAt 0    j = []
maskAt (suc n) j = maskCons n (maskAt n) (splitFin (maskCount n) j)

mask-onto : (n : ℕ) (v : Vec Bool n) → Σ[ j ∶ Fin (maskCount n) ] (maskAt n j ≡ v)
mask-onto 0    []          = zero , refl
mask-onto (suc n) (false ∷ v) =
  joinFin (maskCount n) (inl (mask-onto n v .fst))
  , (cong (maskCons n (maskAt n)) (split-join (maskCount n) (inl (mask-onto n v .fst)))

     ∙ cong (false ∷_) (mask-onto n v .snd))
mask-onto (suc n) (true ∷ v)  =
  joinFin (maskCount n) (inr (mask-onto n v .fst))
  , (cong (maskCons n (maskAt n)) (split-join (maskCount n) (inr (mask-onto n v .fst)))
     ∙ cong (true ∷_) (mask-onto n v .snd))

selectStep : {ℓ' : Level} {X : Type ℓ'} → X → Σ[ k ∶ ℕ ] (Fin k → X)
           → Σ[ k ∶ ℕ ] (Fin k → X)
selectStep {X = X} x (k , g) = suc k , h
  where
  h : Fin (suc k) → X

  h zero    = x
  h (suc i) = g i

select : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) → (Fin n → X) → Vec Bool n
       → Σ[ k ∶ ℕ ] (Fin k → X)
select 0    f v           = zero , λ ()

select (suc n) f (false ∷ v) = select n (λ i → f (suc i)) v
select (suc n) f (true ∷ v)  = selectStep (f zero) (select n (λ i → f (suc i)) v)

select-out : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (v : Vec Bool n)
             (j : Fin (select n f v .fst))
           → Σ[ i ∶ Fin n ] ((lookup i v ≡ true) × (select n f v .snd j ≡ f i))

select-out 0    f []          ()
select-out (suc n) f (false ∷ v) j       = step (select-out n (λ i → f (suc i)) v j)
  where
  step : Σ[ i ∶ Fin n ] ((lookup i v ≡ true)
           × (select n (λ i → f (suc i)) v .snd j ≡ f (suc i)))

       → Σ[ i ∶ Fin (suc n) ] ((lookup i (false ∷ v) ≡ true)
           × (select (suc n) f (false ∷ v) .snd j ≡ f i))
  step (i , e , q) = suc i , (e , q)
select-out (suc n) f (true ∷ v)  zero    = zero , (refl , refl)
select-out (suc n) f (true ∷ v)  (suc j) = step (select-out n (λ i → f (suc i)) v j)

  where
  step : Σ[ i ∶ Fin n ] ((lookup i v ≡ true)
           × (select n (λ i → f (suc i)) v .snd j ≡ f (suc i)))
       → Σ[ i ∶ Fin (suc n) ] ((lookup i (true ∷ v) ≡ true)
           × (select (suc n) f (true ∷ v) .snd (suc j) ≡ f i))

  step (i , e , q) = suc i , (e , q)

select-in : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (v : Vec Bool n)
            (i : Fin n) → lookup i v ≡ true
          → Σ[ j ∶ Fin (select n f v .fst) ] (select n f v .snd j ≡ f i)
select-in 0    f []          ()      e

select-in (suc n) f (false ∷ v) zero    e = ⊥₀-rec (false≢true e)
select-in (suc n) f (false ∷ v) (suc i) e = select-in n (λ i → f (suc i)) v i e
select-in (suc n) f (true ∷ v)  zero    e = zero , refl
select-in (suc n) f (true ∷ v)  (suc i) e = step (select-in n (λ i → f (suc i)) v i e)
  where

  step : Σ[ j ∶ Fin (select n (λ i → f (suc i)) v .fst) ]
           (select n (λ i → f (suc i)) v .snd j ≡ f (suc i))
       → Σ[ j ∶ Fin (select (suc n) f (true ∷ v) .fst) ]
           (select (suc n) f (true ∷ v) .snd j ≡ f (suc i))
  step (j , q) = suc j , q

marks : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) → (Fin n → X) → (X → Bool) → Vec Bool n
marks 0    f d = []
marks (suc n) f d = d (f zero) ∷ marks n (λ i → f (suc i)) d

marks-lookup : {ℓ' : Level} {X : Type ℓ'} (n : ℕ) (f : Fin n → X) (d : X → Bool)
               (i : Fin n) → lookup i (marks n f d) ≡ d (f i)

marks-lookup (suc n) f d zero    = refl
marks-lookup (suc n) f d (suc i) = marks-lookup n (λ i → f (suc i)) d i
```

```agda
Dec′ : ∀ {ℓx} → Type ℓx → Type ℓx
Dec′ X = X ⊎ (X → ⊥₀)

toBool : ∀ {ℓx} {X : Type ℓx} → Dec′ X → Bool
toBool (inl _) = true
toBool (inr _) = false

toBool-sound : ∀ {ℓx} {X : Type ℓx} (d : Dec′ X) → toBool d ≡ true → X
toBool-sound (inl x) _ = x
toBool-sound (inr _) e = ⊥₀-rec (false≢true e)

toBool-true : ∀ {ℓx} {X : Type ℓx} (d : Dec′ X) → X → toBool d ≡ true
toBool-true (inl _) _ = refl
toBool-true (inr n) x = ⊥₀-rec (n x)

finChoice : ∀ {ℓb} (n : ℕ) (B : Fin n → Type ℓb)
          → ((i : Fin n) → ∥ B i ∥♯[ ℓ ]) → ∥ ((i : Fin n) → B i) ∥♯[ ℓ ]
finChoice zero    B h = ∣ (λ ()) ∣♯
finChoice (suc n) B h =
  bind♯ (h zero) λ b₀ → map♯ (λ g → cons b₀ g) (finChoice n (λ i → B (suc i)) (λ i → h (suc i)))
  where
  cons : B zero → ((i : Fin n) → B (suc i)) → (i : Fin (suc n)) → B i
  cons b₀ g zero    = b₀
  cons b₀ g (suc i) = g i

decisions : (n : ℕ) (Q : Fin n → hProp (ℓ-suc ℓ)) → ∥ ((i : Fin n) → Dec′ ⟨ Q i ⟩) ∥♯[ ℓ ]
decisions n Q = finChoice n (λ i → Dec′ ⟨ Q i ⟩) (λ i → excluded-middle (Q i))
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module PowerStep (σ : S) (oσ : IsOrd σ) (t : Tally (Lset σ)) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open Tally t
  open FinOf σ oσ using ( finSet∈𝒟ₒ )

  index : Fin size → ⟪ Lset σ ⟫
  index i = ∈-asFiber (inside i) .fst

  index-eq : (i : Fin size) → ⟪ Lset σ ⟫↪ (index i) ≡ item i
  index-eq i = ∈-asFiber (inside i) .snd

  chosen : Vec Bool size → Σ[ k ∶ ℕ ] (Fin k → ⟪ Lset σ ⟫)
  chosen v = select size index v

  part : Vec Bool size → S
  part v = finSet (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j))

  part-def : (v : Vec Bool size) → part v ∈ᵗ 𝒟ₒ (Lset σ)
  part-def v = finSet∈𝒟ₒ (chosen v .fst) (chosen v .snd)

  part-out : (v : Vec Bool size) (y : S) → y ∈ᵗ part v
           → ∥ Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (item i ≡ y)) ∥♯[ ℓ ]
  part-out v y y∈ = map♯ step
    (finSet-out (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j)) y y∈)
    where
    step : Σ[ j ∶ Fin (chosen v .fst) ] (⟪ Lset σ ⟫↪ (chosen v .snd j) ≡ y)
         → Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (item i ≡ y))
    step (j , q) = out .fst
                 , ( out .snd .fst
                   , (sym (index-eq (out .fst)) ∙ cong ⟪ Lset σ ⟫↪ (sym (out .snd .snd)) ∙ q) )
      where
      out : Σ[ i ∶ Fin size ] ((lookup i v ≡ true) × (chosen v .snd j ≡ index i))
      out = select-out size index v j

  part-mem : (v : Vec Bool size) (i : Fin size) → lookup i v ≡ true → item i ∈ᵗ part v
  part-mem v i e = subst (_∈ᵗ part v) path
    (finSet-in (chosen v .fst) (λ j → ⟪ Lset σ ⟫↪ (chosen v .snd j))
      (⟪ Lset σ ⟫↪ (chosen v .snd (ins .fst))) ∣ ins .fst , refl ∣♯)
    where
    ins : Σ[ j ∶ Fin (chosen v .fst) ] (chosen v .snd j ≡ index i)
    ins = select-in size index v i e
    path : ⟪ Lset σ ⟫↪ (chosen v .snd (ins .fst)) ≡ item i
    path = cong ⟪ Lset σ ⟫↪ (ins .snd) ∙ index-eq i
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module _ (x : S) (d : (i : Fin size) → Dec′ (item i ∈ᵗ x)) where
```
</summary>
<div class="submodule-fold-content">

```agda
    maskOf : Vec Bool size
    maskOf = marks size (λ i → i) (λ i → toBool (d i))

    mask-lookup : (i : Fin size) → lookup i maskOf ≡ toBool (d i)
    mask-lookup = marks-lookup size (λ i → i) (λ i → toBool (d i))

    part-mask : x ∈ᵗ 𝒟ₒ (Lset σ) → part maskOf ≡ x
    part-mask x∈ = extensionality (part maskOf) x fwd bwd
      where
      fwd : (y : S) → y ∈ᵗ part maskOf → y ∈ᵗ x
      fwd y y∈ = rec♯ ((y ∈ x) .fst) ((y ∈ x) .snd)
        (λ t → subst (_∈ᵗ x) (t .snd .snd)
                 (toBool-sound (d (t .fst)) (sym (mask-lookup (t .fst)) ∙ t .snd .fst)))
        (part-out maskOf y y∈)
      bwd : (y : S) → y ∈ᵗ x → y ∈ᵗ part maskOf
      bwd y y∈x = rec♯ ((y ∈ part maskOf) .fst) ((y ∈ part maskOf) .snd)
        (λ t → subst (_∈ᵗ part maskOf) (t .snd)
                 (part-mem maskOf (t .fst)
                   (mask-lookup (t .fst) ∙ toBool-true (d (t .fst)) (subst (_∈ᵗ x) (sym (t .snd)) y∈x))))
        (onto y (𝒟ₒ∋⊆ (Lset σ) x x∈ y y∈x))
```

</div>
</details>

```agda
  powerTally : Tally (𝒟ₒ (Lset σ))
  powerTally = record
    { size   = maskCount size
    ; item   = λ j → part (maskAt size j)
    ; inside = λ j → part-def (maskAt size j)
    ; onto   = cover }
    where
    cover : (x : S) → x ∈ᵗ 𝒟ₒ (Lset σ)
          → ∥ Σ[ j ∶ Fin (maskCount size) ] (part (maskAt size j) ≡ x) ∥♯[ ℓ ]
    cover x x∈ = map♯
      (λ d → mask-onto size (maskOf x d) .fst
           , (cong part (mask-onto size (maskOf x d) .snd) ∙ part-mask x d x∈))
      (decisions size (λ i → (item i ∈ x) .fst))
```

</div>
</details>

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Search {A : Type (ℓ-suc ℓ)} (_≺_ : A → A → Type (ℓ-suc ℓ))
              (tri : (a b : A) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ])
              (irr : (a : A) → a ≺ a → ⊥₀)
              (trans : (a b c : A) → a ≺ b → b ≺ c → a ≺ c) where
```
</summary>
<div class="submodule-fold-content">

```agda
  Least : (P : A → hProp (ℓ-suc ℓ)) → A → Type (ℓ-suc ℓ)
  Least P m = ⟨ P m ⟩ × ((b : A) → ⟨ P b ⟩ → b ≺ m → ⊥₀)

  Found : (P : A → hProp (ℓ-suc ℓ)) (n : ℕ) (f : Fin n → A) → Type (ℓ-suc ℓ)
  Found P n f =
    (Σ[ i ∶ Fin n ] (⟨ P (f i) ⟩ × ((j : Fin n) → ⟨ P (f j) ⟩ → f j ≺ f i → ⊥₀)))
    ⊎ ((i : Fin n) → ⟨ P (f i) ⟩ → ⊥₀)

  scan : (P : A → hProp (ℓ-suc ℓ)) (n : ℕ) (f : Fin n → A)
       → ((i : Fin n) → Dec′ ⟨ P (f i) ⟩) → ∥ Found P n f ∥♯[ ℓ ]
  scan P 0       f dec = ∣ inr (λ ()) ∣♯
  scan P (suc n) f dec =
    bind♯ (scan P n (λ i → f (suc i)) (λ i → dec (suc i))) λ fd → combine fd (dec zero)
    where
    combine : Found P n (λ i → f (suc i)) → Dec′ ⟨ P (f zero) ⟩ → ∥ Found P (suc n) f ∥♯[ ℓ ]
    combine (inl (i , pi , mi)) (inl p₀) = map♯ decide (tri (f zero) (f (suc i)))
      where
      decide : Tri (f zero ≺ f (suc i)) (f zero ≡ f (suc i)) (f (suc i) ≺ f zero)
             → Found P (suc n) f
      decide (lt h) = inl (zero , (p₀ , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f zero → ⊥₀
        minAt zero    pj hj = irr (f zero) hj
        minAt (suc j) pj hj = mi j pj (trans (f (suc j)) (f zero) (f (suc i)) hj h)
      decide (eq h) = inl (suc i , (pi , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
        minAt zero    pj hj = irr (f (suc i)) (subst (λ w → w ≺ f (suc i)) h hj)
        minAt (suc j) pj hj = mi j pj hj
      decide (gt h) = inl (suc i , (pi , minAt))
        where
        minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
        minAt zero    pj hj = irr (f (suc i)) (trans (f (suc i)) (f zero) (f (suc i)) h hj)
        minAt (suc j) pj hj = mi j pj hj
    combine (inl (i , pi , mi)) (inr n₀) = ∣ inl (suc i , (pi , minAt)) ∣♯
      where
      minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f (suc i) → ⊥₀
      minAt zero    pj hj = ⊥₀-rec (n₀ pj)
      minAt (suc j) pj hj = mi j pj hj
    combine (inr none) (inl p₀) = ∣ inl (zero , (p₀ , minAt)) ∣♯
      where
      minAt : (j : Fin (suc n)) → ⟨ P (f j) ⟩ → f j ≺ f zero → ⊥₀
      minAt zero    pj hj = irr (f zero) hj
      minAt (suc j) pj hj = ⊥₀-rec (none j pj)
    combine (inr none) (inr n₀) = ∣ inr atAll ∣♯
      where
      atAll : (i : Fin (suc n)) → ⟨ P (f i) ⟩ → ⊥₀
      atAll zero    p = n₀ p
      atAll (suc i) p = none i p
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
  module Over (n : ℕ) (f : Fin n → A)
              (cov : (a : A) → ∥ Σ[ i ∶ Fin n ] (f i ≡ a) ∥♯[ ℓ ]) where
```
</summary>
<div class="submodule-fold-content">

```agda
    least : (P : A → hProp (ℓ-suc ℓ)) → ∥ Σ[ a ∶ A ] ⟨ P a ⟩ ∥♯[ ℓ ]
          → ∥ Σ[ m ∶ A ] Least P m ∥♯[ ℓ ]
    least P h = bind♯ (decisions n (λ i → P (f i))) λ dec →
      bind♯ (scan P n f dec) λ fd → ∣ decide fd ∣♯
      where
      nowhere : ((i : Fin n) → ⟨ P (f i) ⟩ → ⊥₀) → ⊥₀
      nowhere none = absurd♯ (λ a → absurd♯ (λ t → none (t .fst) (subst (λ w → ⟨ P w ⟩) (sym (t .snd)) (a .snd)))
                                            (cov (a .fst))) h
      decide : Found P n f → Σ[ m ∶ A ] Least P m
      decide (inl (i , pi , mi)) = f i , (pi , everywhere)
        where
        everywhere : (b : A) → ⟨ P b ⟩ → b ≺ f i → ⊥₀
        everywhere b pb hb = absurd♯
          (λ t → mi (t .fst) (subst (λ w → ⟨ P w ⟩) (sym (t .snd)) pb) (subst (λ w → w ≺ f i) (sym (t .snd)) hb))
          (cov b)
      decide (inr none) = ⊥₀-rec (nowhere none)

    private module W = Sheafified _≺_ ℓ

    wellFounded : W.WellFounded♯
    wellFounded a = null→stable (W.Acc♯ a , W.isPropAcc♯) (W.isNullAcc♯ a) λ nh →
      absurd♯ (λ found → found .snd .fst (W.acc (below found))) (least NotAcc ∣ a , nh ∣♯)
      where
      NotAcc : A → hProp (ℓ-suc ℓ)
      NotAcc b = (W.Acc♯ b → ⊥₀) , isProp→ isProp⊥
      below : (found : Σ[ m ∶ A ] Least NotAcc m) (b : A) → b ≺ found .fst → W.Acc♯ b
      below found b hb = null→stable (W.Acc♯ b , W.isPropAcc♯) (W.isNullAcc♯ b)
        (λ nb → found .snd .snd b nb hb)
```

</div>
</details>

</div>
</details>

```agda
Agrees : (R : S → S → hProp (ℓ-suc ℓ)) (A x y z : S) → Type (ℓ-suc ℓ)
Agrees R A x y z = (w : S) → w ∈ᵗ A → ⟨ R w z ⟩ → (w ∈ᵗ x → w ∈ᵗ y) × (w ∈ᵗ y → w ∈ᵗ x)

Witness : (R : S → S → hProp (ℓ-suc ℓ)) (A x y z : S) → Type (ℓ-suc ℓ)
Witness R A x y z = (z ∈ᵗ A) × (z ∈ᵗ y) × (z ∈ᵗ x → ⊥₀) × Agrees R A x y z

precedes : (R : S → S → hProp (ℓ-suc ℓ)) (A : S) → S → S → hProp (ℓ-suc ℓ)
precedes R A x y = ∥ Σ[ z ∶ S ] Witness R A x y z ∥♯ₚ[ ℓ ]

nullPrecedes : (R : S → S → hProp (ℓ-suc ℓ)) (A x y : S) → isNull ℓ (precedes R A x y)
nullPrecedes R A x y = isNull∥∥♯ _

precedes-irrefl : (R : S → S → hProp (ℓ-suc ℓ)) (A x : S) → ⟨ precedes R A x x ⟩ → ⊥₀
precedes-irrefl R A x h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (t .snd .snd .snd .fst (t .snd .snd .fst))) h .lower

Tri♯ : (R : S → S → hProp (ℓ-suc ℓ)) (x y : S) → hProp (ℓ-suc ℓ)
Tri♯ R x y = ∥ Tri ⟨ R x y ⟩ (x ≡ y) ⟨ R y x ⟩ ∥♯ₚ[ ℓ ]
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Difference (R : S → S → hProp (ℓ-suc ℓ)) (A : S)
  (baseTri : (a b : S) → a ∈ᵗ A → b ∈ᵗ A → ⟨ Tri♯ R a b ⟩)
  (baseTrans : (a b c : S) → ⟨ R a b ⟩ → ⟨ R b c ⟩ → ⟨ R a c ⟩)
  (baseLeast : (P : S → hProp (ℓ-suc ℓ)) → ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × ⟨ P a ⟩) ∥♯[ ℓ ]
             → ∥ Σ[ m ∶ S ] ((m ∈ᵗ A) × ⟨ P m ⟩ × ((b : S) → b ∈ᵗ A → ⟨ P b ⟩ → ⟨ R b m ⟩ → ⊥₀)) ∥♯[ ℓ ])
  where
```
</summary>
<div class="submodule-fold-content">

```agda
  precedes-trans : (x y z : S) → ⟨ precedes R A x y ⟩ → ⟨ precedes R A y z ⟩ → ⟨ precedes R A x z ⟩
  precedes-trans x y z hxy hyz =
    rec♯ (precedes R A x z) (nullPrecedes R A x z)
      (λ wp → rec♯ (precedes R A x z) (nullPrecedes R A x z) (both wp) hyz) hxy
    where
    both : Σ[ p ∶ S ] Witness R A x y p → Σ[ q ∶ S ] Witness R A y z q → ⟨ precedes R A x z ⟩
    both (p , p∈A , p∈y , p∉x , agp) (q , q∈A , q∈z , q∉y , agq) =
      rec♯ (precedes R A x z) (nullPrecedes R A x z) decide (baseTri p q p∈A q∈A)
      where
      decide : Tri ⟨ R p q ⟩ (p ≡ q) ⟨ R q p ⟩ → ⟨ precedes R A x z ⟩
      decide (lt h) = ∣ p , (p∈A , (agq p p∈A h .fst p∈y , (p∉x , ag))) ∣♯
        where
        ag : Agrees R A x z p
        ag w w∈A hw =
            (λ wx → agq w w∈A (baseTrans w p q hw h) .fst (agp w w∈A hw .fst wx))
          , (λ wz → agp w w∈A hw .snd (agq w w∈A (baseTrans w p q hw h) .snd wz))
      decide (eq h) = ⊥₀-rec (q∉y (subst (_∈ᵗ y) h p∈y))
      decide (gt h) = ∣ q , (q∈A , (q∈z , (q∉x , ag))) ∣♯
        where
        q∉x : q ∈ᵗ x → ⊥₀
        q∉x qx = q∉y (agp q q∈A h .fst qx)
        ag : Agrees R A x z q
        ag w w∈A hw =
            (λ wx → agq w w∈A hw .fst (agp w w∈A (baseTrans w q p hw h) .fst wx))
          , (λ wz → agp w w∈A (baseTrans w q p hw h) .snd (agq w w∈A hw .snd wz))

  precedes-tri : (x y : S) → ((w : S) → w ∈ᵗ x → w ∈ᵗ A) → ((w : S) → w ∈ᵗ y → w ∈ᵗ A)
               → ⟨ Tri♯ (precedes R A) x y ⟩
  precedes-tri x y x⊆ y⊆ = byCases Some (Tri♯ (precedes R A) x y) (isNull∥∥♯ _) present absent
    where
    Apart : S → hProp (ℓ-suc ℓ)
    Apart w = ∥ ((w ∈ᵗ x) × (w ∈ᵗ y → ⊥₀)) ⊎ ((w ∈ᵗ x → ⊥₀) × (w ∈ᵗ y)) ∥♯ₚ[ ℓ ]

    Some : hProp (ℓ-suc ℓ)
    Some = ∥ Σ[ a ∶ S ] ((a ∈ᵗ A) × ⟨ Apart a ⟩) ∥♯ₚ[ ℓ ]

    agree : (w : S) → (⟨ Apart w ⟩ → ⊥₀) → (w ∈ᵗ x → w ∈ᵗ y) × (w ∈ᵗ y → w ∈ᵗ x)
    agree w na = fwd , bwd
      where
      fwd : w ∈ᵗ x → w ∈ᵗ y
      fwd wx = null→stable ((w ∈ y) .fst) ((w ∈ y) .snd) λ nh → na ∣ inl (wx , nh) ∣♯
      bwd : w ∈ᵗ y → w ∈ᵗ x
      bwd wy = null→stable ((w ∈ x) .fst) ((w ∈ x) .snd) λ nh → na ∣ inr (nh , wy) ∣♯

    absent : (⟨ Some ⟩ → ⊥₀) → ⟨ Tri♯ (precedes R A) x y ⟩
    absent ns = ∣ eq (extensionality x y (λ w → agree w (nApart w) .fst) (λ w → agree w (nApart w) .snd)) ∣♯
      where
      nApart : (w : S) → ⟨ Apart w ⟩ → ⊥₀
      nApart w ha = ns ∣ w , (inA , ha) ∣♯
        where
        inA : w ∈ᵗ A
        inA = rec♯ ((w ∈ A) .fst) ((w ∈ A) .snd) (⊎-rec (λ u → x⊆ w (u .fst)) (λ u → y⊆ w (u .snd))) ha

    present : ⟨ Some ⟩ → ⟨ Tri♯ (precedes R A) x y ⟩
    present hs = bind♯ (baseLeast Apart hs) λ found →
      byCases ((found .fst ∈ x) .fst) (Tri♯ (precedes R A) x y) (isNull∥∥♯ _)
        (λ mx → ∣ gt ∣ found .fst , (found .snd .fst , (mx , (m∉y found mx , agYX found))) ∣♯ ∣♯)
        (λ nmx → ∣ lt ∣ found .fst , (found .snd .fst , (my found nmx , (nmx , agXY found))) ∣♯ ∣♯)
      where
      Found : Type (ℓ-suc ℓ)
      Found = Σ[ m ∶ S ] ((m ∈ᵗ A) × ⟨ Apart m ⟩ × ((b : S) → b ∈ᵗ A → ⟨ Apart b ⟩ → ⟨ R b m ⟩ → ⊥₀))
      belowM : (f : Found) (w : S) → w ∈ᵗ A → ⟨ R w (f .fst) ⟩ → ⟨ Apart w ⟩ → ⊥₀
      belowM f w w∈A hw ha = f .snd .snd .snd w w∈A ha hw
      m∉y : (f : Found) → f .fst ∈ᵗ x → f .fst ∈ᵗ y → ⊥₀
      m∉y f mx my = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ)
        (⊎-rec (λ u → lift (u .snd my)) (λ u → lift (u .fst mx))) (f .snd .snd .fst) .lower
      my : (f : Found) → (f .fst ∈ᵗ x → ⊥₀) → f .fst ∈ᵗ y
      my f nmx = rec♯ ((f .fst ∈ y) .fst) ((f .fst ∈ y) .snd)
        (⊎-rec (λ u → ⊥₀-rec (nmx (u .fst))) (λ u → u .snd)) (f .snd .snd .fst)
      agYX : (f : Found) → Agrees R A y x (f .fst)
      agYX f w w∈A hw = agree w (belowM f w w∈A hw) .snd , agree w (belowM f w w∈A hw) .fst
      agXY : (f : Found) → Agrees R A x y (f .fst)
      agXY f w w∈A hw = agree w (belowM f w w∈A hw)
```

</div>
</details>

```agda
Tri-map : {ℓ₁ ℓ₂ ℓ₃ ℓ₄ ℓ₅ ℓ₆ : Level}
          {A₁ : Type ℓ₁} {B₁ : Type ℓ₂} {C₁ : Type ℓ₃}
          {A₂ : Type ℓ₄} {B₂ : Type ℓ₅} {C₂ : Type ℓ₆}
        → (A₁ → A₂) → (B₁ → B₂) → (C₁ → C₂) → Tri A₁ B₁ C₁ → Tri A₂ B₂ C₂
Tri-map f g h (lt a) = lt (f a)
Tri-map f g h (eq b) = eq (g b)
Tri-map f g h (gt c) = gt (h c)

finiteStage : ℕ → S
finiteStage n = Lset (# n)

before : ℕ → S → S → hProp (ℓ-suc ℓ)
before 0       x y = ⊥
before (suc n) = precedes (before n) (finiteStage n)

nullBefore : (n : ℕ) (x y : S) → isNull ℓ (before n x y)
nullBefore 0       x y = null⊥ ℓ
nullBefore (suc n) x y = nullPrecedes (before n) (finiteStage n) x y

before-irrefl : (n : ℕ) (x : S) → ⟨ before n x x ⟩ → ⊥₀
before-irrefl 0       x h = ⊥*-rec h
before-irrefl (suc n) x h = precedes-irrefl (before n) (finiteStage n) x h

zero-empty : (x : S) → x ∈ᵗ finiteStage zero → ⊥₀
zero-empty x h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (∅-empty (t .fst) (t .snd .fst)))
  (Lset-out (# zero) x h) .lower

Point : ℕ → Type (ℓ-suc ℓ)
Point n = Σ[ x ∶ S ] (x ∈ᵗ finiteStage n)

Below : (n : ℕ) → Point n → Point n → Type (ℓ-suc ℓ)
Below n a b = ⟨ before n (a .fst) (b .fst) ⟩

record StageOrder (n : ℕ) : Type (ℓ-suc ℓ) where
  field
    tally : Tally (finiteStage n)
    tri   : (x y : S) → x ∈ᵗ finiteStage n → y ∈ᵗ finiteStage n → ⟨ Tri♯ (before n) x y ⟩
    trans : (x y z : S) → ⟨ before n x y ⟩ → ⟨ before n y z ⟩ → ⟨ before n x z ⟩
```

<details open class="submodule-fold">
<summary class="submodule-fold-heading">
```agda
module Ordered (n : ℕ) (r : StageOrder n) where
```
</summary>
<div class="submodule-fold-content">

```agda
  open StageOrder r public
  open Tally tally

  triPoint : (a b : Point n) → ∥ Tri (Below n a b) (a ≡ b) (Below n b a) ∥♯[ ℓ ]
  triPoint a b = map♯ (Tri-map (λ h → h) (Σ≡Prop (λ z → (z ∈ finiteStage n) .fst .snd)) (λ h → h))
    (tri (a .fst) (b .fst) (a .snd) (b .snd))

  points : Fin size → Point n
  points i = item i , inside i

  covers : (a : Point n) → ∥ Σ[ i ∶ Fin size ] (points i ≡ a) ∥♯[ ℓ ]
  covers a = map♯ (λ t → t .fst , Σ≡Prop (λ z → (z ∈ finiteStage n) .fst .snd) (t .snd))
    (onto (a .fst) (a .snd))

  open Search (Below n) triPoint (λ a → before-irrefl n (a .fst))
              (λ a b c → trans (a .fst) (b .fst) (c .fst)) public
  open Over size points covers public

  order : SWO♯ (Point n)
  order = record
    { _<∙_   = Below n
    ; tri∙   = triPoint
    ; irr∙   = λ a → before-irrefl n (a .fst)
    ; trans∙ = λ a b c → trans (a .fst) (b .fst) (c .fst)
    ; wf∙    = wellFounded }

  leastMem : (P : S → hProp (ℓ-suc ℓ)) → ∥ Σ[ a ∶ S ] ((a ∈ᵗ finiteStage n) × ⟨ P a ⟩) ∥♯[ ℓ ]
           → ∥ Σ[ m ∶ S ] ((m ∈ᵗ finiteStage n) × ⟨ P m ⟩
               × ((b : S) → b ∈ᵗ finiteStage n → ⟨ P b ⟩ → ⟨ before n b m ⟩ → ⊥₀)) ∥♯[ ℓ ]
  leastMem P h = map♯ (λ found → found .fst .fst , (found .fst .snd , (found .snd .fst
                                , (λ b b∈ pb hb → found .snd .snd (b , b∈) pb hb))))
    (least (λ a → P (a .fst)) (map♯ (λ t → (t .fst , t .snd .fst) , t .snd .snd) h))
```

</div>
</details>

```agda
stageOrder : (n : ℕ) → StageOrder n
stageOrder 0 = record { tally = empty ; tri = triZero ; trans = transZero }
  where
  empty : Tally (finiteStage zero)
  empty = record
    { size   = zero
    ; item   = λ ()
    ; inside = λ ()
    ; onto   = λ x x∈ → ⊥₀-rec (zero-empty x x∈) }
  triZero : (x y : S) → x ∈ᵗ finiteStage zero → y ∈ᵗ finiteStage zero → ⟨ Tri♯ (before zero) x y ⟩
  triZero x y x∈ y∈ = ⊥₀-rec (zero-empty x x∈)
  transZero : (x y z : S) → ⟨ before zero x y ⟩ → ⟨ before zero y z ⟩ → ⟨ before zero x z ⟩
  transZero x y z h k = ⊥*-rec h
stageOrder (suc n) = record { tally = raised ; tri = triSuc ; trans = transSuc }
  where
  module Prev = Ordered n (stageOrder n)
  module Diff = Difference (before n) (finiteStage n) Prev.tri Prev.trans Prev.leastMem
  module Power = PowerStep (# n) (numeral-ord n) Prev.tally

  step : finiteStage (suc n) ≡ 𝒟ₒ (finiteStage n)
  step = Lset-suc (# n)

  raised : Tally (finiteStage (suc n))
  raised = record
    { size   = Tally.size Power.powerTally
    ; item   = Tally.item Power.powerTally
    ; inside = λ i → subst (Tally.item Power.powerTally i ∈ᵗ_) (sym step) (Tally.inside Power.powerTally i)
    ; onto   = λ x x∈ → Tally.onto Power.powerTally x (subst (x ∈ᵗ_) step x∈) }

  members : (x : S) → x ∈ᵗ finiteStage (suc n) → (w : S) → w ∈ᵗ x → w ∈ᵗ finiteStage n
  members x x∈ = 𝒟ₒ∋⊆ (finiteStage n) x (subst (x ∈ᵗ_) step x∈)

  triSuc : (x y : S) → x ∈ᵗ finiteStage (suc n) → y ∈ᵗ finiteStage (suc n)
         → ⟨ Tri♯ (before (suc n)) x y ⟩
  triSuc x y x∈ y∈ = Diff.precedes-tri x y (members x x∈) (members y y∈)

  transSuc : (x y z : S) → ⟨ before (suc n) x y ⟩ → ⟨ before (suc n) y z ⟩ → ⟨ before (suc n) x z ⟩
  transSuc = Diff.precedes-trans
```

```agda
Limit : Type (ℓ-suc ℓ)
Limit = Σ[ x ∶ S ] (x ∈ᵗ Lset ω)

inSome : (x : S) → x ∈ᵗ Lset ω → ∥ Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n) ∥♯[ ℓ ]
inSome x h = bind♯ (Lset-out ω x h) atStage
  where
  atStage : Σ[ δ ∶ S ] ((δ ∈ᵗ ω) × (x ∈ᵗ 𝒟ₒ (Lset δ))) → ∥ Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n) ∥♯[ ℓ ]
  atStage (δ , δ∈ω , x∈) = map♯ named (ω→ δ∈ω)
    where
    named : Σ[ k ∶ ℕ ] (δ ≡ # k) → Σ[ n ∶ ℕ ] (x ∈ᵗ finiteStage n)
    named (k , q) = suc k
      , subst (x ∈ᵗ_) (sym (Lset-suc (# k))) (subst (λ w → x ∈ᵗ 𝒟ₒ (Lset w)) q x∈)
```

```agda
IsLevel : Limit → ℕ → Type (ℓ-suc ℓ)
IsLevel a k = (a .fst ∈ᵗ finiteStage k) × ((m : ℕ) → m < k → a .fst ∈ᵗ finiteStage m → ⊥₀)

isPropIsLevel : (a : Limit) (k : ℕ) → isProp (IsLevel a k)
isPropIsLevel a k = isProp× ((a .fst ∈ finiteStage k) .fst .snd)
  (isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isProp⊥)

IsLevelₚ : Limit → ℕ → hProp (ℓ-suc ℓ)
IsLevelₚ a k = IsLevel a k , isPropIsLevel a k

nullIsLevel : (a : Limit) (k : ℕ) → isNull ℓ (IsLevelₚ a k)
nullIsLevel a k P d f = (a .fst ∈ finiteStage k) .snd P d (λ p → f p .fst)
                      , λ m m<k m∈ → d λ p → f p .snd m m<k m∈

level-unique : (a : Limit) {k k' : ℕ} → IsLevel a k → IsLevel a k' → k ≡ k'
level-unique a {k} {k'} l l' = byNat (k ≟ k')
  where
  byNat : NatOrder.Trichotomy k k' → k ≡ k'
  byNat (NatOrder.lt h) = ⊥₀-rec (l' .snd k h (l .fst))
  byNat (NatOrder.eq p) = p
  byNat (NatOrder.gt h) = ⊥₀-rec (l .snd k' h (l' .fst))

levelExists : (a : Limit) → ∥ Σ[ k ∶ ℕ ] IsLevel a k ∥♯[ ℓ ]
levelExists a = bind♯ (inSome (a .fst) (a .snd)) λ t → descend (t .fst) (t .snd)
  where
  Goal : hProp (ℓ-suc ℓ)
  Goal = ∥ Σ[ k ∶ ℕ ] IsLevel a k ∥♯ₚ[ ℓ ]
  P : ℕ → Type (ℓ-suc ℓ)
  P n = a .fst ∈ᵗ finiteStage n → ⟨ Goal ⟩
  descend : (n : ℕ) → P n
  descend = WFI.induction <-wellfounded step
    where
    step : (n : ℕ) → ((m : ℕ) → m < n → P m) → P n
    step n ih a∈ = byCases Earlier Goal (isNull∥∥♯ _)
      (rec♯ Goal (isNull∥∥♯ _) (λ u → ih (u .fst) (u .snd .fst) (u .snd .snd)))
      (λ ne → ∣ n , (a∈ , λ m m<n m∈ → ne ∣ m , (m<n , m∈) ∣♯) ∣♯)
      where
      Earlier : hProp (ℓ-suc ℓ)
      Earlier = ∥ Σ[ m ∶ ℕ ] ((m < n) × (a .fst ∈ᵗ finiteStage m)) ∥♯ₚ[ ℓ ]
```

```agda
LimitLt : Limit → Limit → ℕ → ℕ → Type (ℓ-suc ℓ)
LimitLt a b ka kb = Lift {ℓ-zero} {ℓ-suc ℓ} (ka < kb) ⊎ ((kb ≡ ka) × ⟨ before ka (a .fst) (b .fst) ⟩)

_≺_ : Limit → Limit → Type (ℓ-suc ℓ)
a ≺ b = ∥ Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsLevel a ka × IsLevel b kb × LimitLt a b ka kb) ∥♯[ ℓ ]

≺ₚ : Limit → Limit → hProp (ℓ-suc ℓ)
≺ₚ a b = ∥ Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsLevel a ka × IsLevel b kb × LimitLt a b ka kb) ∥♯ₚ[ ℓ ]

≺-at : (a b : Limit) {ka kb : ℕ} → IsLevel a ka → IsLevel b kb → a ≺ b
     → ∥ LimitLt a b ka kb ∥♯[ ℓ ]
≺-at a b {ka} {kb} la lb = map♯ λ t →
  subst2 (LimitLt a b) (level-unique a (t .snd .snd .fst) la) (level-unique b (t .snd .snd .snd .fst) lb)
    (t .snd .snd .snd .snd)

limit-irrefl : (a : Limit) → a ≺ a → ⊥₀
limit-irrefl a h = rec♯ (⊥ {ℓ-zero}) (null⊥ ℓ) (λ t → lift (go t)) h .lower
  where
  go : Σ[ ka ∶ ℕ ] Σ[ kb ∶ ℕ ] (IsLevel a ka × IsLevel a kb × LimitLt a a ka kb) → ⊥₀
  go (ka , kb , la , lb , inl h) =
    ¬m<m (subst (ka <_) (sym (level-unique a la lb)) (lower h))
  go (ka , kb , la , lb , inr (_ , h)) = before-irrefl ka (a .fst) h

limit-trans : (a b c : Limit) → a ≺ b → b ≺ c → a ≺ c
limit-trans a b c h k = rec♯ (≺ₚ a c) (isNull∥∥♯ _)
  (λ s → rec♯ (≺ₚ a c) (isNull∥∥♯ _) (λ t → ∣ join s t ∣♯) k) h
  where
  Rec : Limit → Limit → Type (ℓ-suc ℓ)
  Rec u v = Σ[ ku ∶ ℕ ] Σ[ kv ∶ ℕ ] (IsLevel u ku × IsLevel v kv × LimitLt u v ku kv)
  join : Rec a b → Rec b c → Rec a c
  join (ka , kb , la , lb , r) (kb' , kc , lb' , lc , r') =
    ka , kc , la , lc , combine r (subst (λ j → LimitLt b c j kc) (level-unique b lb' lb) r')
    where
    combine : LimitLt a b ka kb → LimitLt b c kb kc → LimitLt a c ka kc
    combine (inl h) (inl k) = inl (lift (<-trans (lower h) (lower k)))
    combine (inl h) (inr (q , _)) = inl (lift (subst (ka <_) (sym q) (lower h)))
    combine (inr (q , _)) (inl k) = inl (lift (subst (_< kc) q (lower k)))
    combine (inr (q , hab)) (inr (p , hbc)) = inr (p ∙ q , joined)
      where
      moved : ⟨ before ka (b .fst) (c .fst) ⟩
      moved = subst (λ j → ⟨ before j (b .fst) (c .fst) ⟩) q hbc
      joined : ⟨ before ka (a .fst) (c .fst) ⟩
      joined = StageOrder.trans (stageOrder ka) (a .fst) (b .fst) (c .fst) hab moved

limit-tri : (a b : Limit) → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
limit-tri a b = bind♯ (levelExists a) λ s → bind♯ (levelExists b) λ t →
  byLevel (s .fst) (t .fst) (s .snd) (t .snd) (s .fst ≟ t .fst)
  where
  byLevel : (ka kb : ℕ) → IsLevel a ka → IsLevel b kb → NatOrder.Trichotomy ka kb
          → ∥ Tri (a ≺ b) (a ≡ b) (b ≺ a) ∥♯[ ℓ ]
  byLevel ka kb la lb (NatOrder.lt h) = ∣ lt ∣ ka , kb , la , lb , inl (lift h) ∣♯ ∣♯
  byLevel ka kb la lb (NatOrder.gt h) = ∣ gt ∣ kb , ka , lb , la , inl (lift h) ∣♯ ∣♯
  byLevel ka kb la lb (NatOrder.eq p) = map♯ same
    (StageOrder.tri (stageOrder ka) (a .fst) (b .fst) (la .fst) b∈)
    where
    b∈ : b .fst ∈ᵗ finiteStage ka
    b∈ = subst (λ j → b .fst ∈ᵗ finiteStage j) (sym p) (lb .fst)
    same : Tri ⟨ before ka (a .fst) (b .fst) ⟩ (a .fst ≡ b .fst) ⟨ before ka (b .fst) (a .fst) ⟩
         → Tri (a ≺ b) (a ≡ b) (b ≺ a)
    same (lt h) = lt ∣ ka , kb , la , lb , inr (sym p , h) ∣♯
    same (eq q) = eq (Σ≡Prop (λ z → (z ∈ Lset ω) .fst .snd) q)
    same (gt h) = gt ∣ kb , ka , lb , la , inr (p , subst (λ j → ⟨ before j (b .fst) (a .fst) ⟩) p h) ∣♯
```

```agda
private module WL = Sheafified _≺_ ℓ

accByLevel : (k : ℕ) (b : Limit) → IsLevel b k → WL.Acc♯ b
accByLevel = WFI.induction <-wellfounded outer
  where
  Motive : ℕ → Type (ℓ-suc ℓ)
  Motive k = (b : Limit) → IsLevel b k → WL.Acc♯ b
  outer : (k : ℕ) → ((m : ℕ) → m < k → Motive m) → Motive k
  outer k ih b lb = inside (b .fst , lb .fst) b lb refl
    where
    module Ok = Ordered k (stageOrder k)
    module WP = Sheafified (Below k) ℓ
    Z : Point k → hProp (ℓ-suc ℓ)
    Z u = ((c : Limit) → IsLevel c k → c .fst ≡ u .fst → WL.Acc♯ c)
        , isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → WL.isPropAcc♯
    nZ : (u : Point k) → isNull ℓ (Z u)
    nZ u P d f c lc e = WL.isNullAcc♯ c P d λ p → f p c lc e
    step : (u : Point k) → ((v : Point k) → Below k v u → ⟨ Z v ⟩) → ⟨ Z u ⟩
    step u ihu c lc e = WL.acc λ d d≺c → rec♯ (WL.Acc♯ d , WL.isPropAcc♯) (WL.isNullAcc♯ d)
      (λ t → descend d (t .fst) (t .snd .snd .fst)
               (subst2 (LimitLt d c) refl (level-unique c (t .snd .snd .snd .fst) lc) (t .snd .snd .snd .snd)))
      d≺c
      where
      descend : (d : Limit) (kd : ℕ) → IsLevel d kd → LimitLt d c kd k → WL.Acc♯ d
      descend d kd ld (inl h) = ih kd (lower h) d ld
      descend d kd ld (inr (q , h)) =
        ihu (d .fst , subst (λ j → d .fst ∈ᵗ finiteStage j) (sym q) (ld .fst))
            (subst (λ v → ⟨ before k (d .fst) v ⟩) e
              (subst (λ j → ⟨ before j (d .fst) (c .fst) ⟩) (sym q) h))
            d (subst (IsLevel d) (sym q) ld) refl
    inside : (u : Point k) → ⟨ Z u ⟩
    inside = Sheafified.induction (Below k) ℓ Ok.wellFounded Z nZ step

limit-wf : WL.WellFounded♯
limit-wf a = rec♯ (WL.Acc♯ a , WL.isPropAcc♯) (WL.isNullAcc♯ a)
  (λ t → accByLevel (t .fst) a (t .snd)) (levelExists a)

limitOrder : SWO♯ Limit
limitOrder = record
  { _<∙_   = _≺_
  ; tri∙   = limit-tri
  ; irr∙   = limit-irrefl
  ; trans∙ = limit-trans
  ; wf∙    = limit-wf }
```
